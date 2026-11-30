-- 7.3. Worked Example: Typed Queries
inductive DBType where
  | int | string | bool
abbrev DBType.asType : DBType → Type
  | .int => Int
  | .string => String
  | .bool => Bool
#eval ("Mount Hood" : DBType.string.asType)

def DBType.beq (t : DBType) (x y : t.asType) :=
  match t with
  | .int => x == y
  | .string => x == y
  | .bool => x == y
instance {t : DBType} : BEq t.asType where
  beq := t.beq
-- beq instance for the type codes themselves
instance : BEq DBType where
  beq
    | .int, .int => true
    | .string, .string => true
    | .bool, .bool => true
    | _, _ => false

instance {t : DBType} : Repr t.asType where
  reprPrec :=
    match t with
    | .int => reprPrec
    | .string => reprPrec
    | .bool => reprPrec

-- Schemas and Tables
structure Column where
  name : String
  contains : DBType
abbrev Schema := List Column

abbrev Row : Schema → Type
  | [] => Unit
  | [col] => col.contains.asType
  | col1 :: col2 :: cols => col1.contains.asType × Row (col2::cols)
abbrev Table (s : Schema) := List (Row s)

abbrev peak : Schema := [
  ⟨"name", DBType.string⟩,
  ⟨"location", DBType.string⟩,
  ⟨"elevation", DBType.int⟩,
  ⟨"lastVisited", .int⟩
]
def mountainDiary : Table peak := [
  ("Mount Nebo",       "USA",     3637, 2013),
  ("Moscow Mountain",  "USA",     1519, 2015),
  ("Himmelbjerget",    "Denmark",  147, 2004),
  ("Mount St. Helens", "USA",     2549, 2010)
]
#eval mountainDiary

abbrev waterfall : Schema := [
  ⟨"name", .string⟩,
  ⟨"location", .string⟩,
  ⟨"lastVisited", .int⟩
]
def waterfallDiary : Table waterfall := [
  ("Multnomah Falls", "USA", 2018),
  ("Shoshone Falls",  "USA", 2014)
]
#eval waterfallDiary

-- Recursion and Universes, Revisited
def Row.bEq (r1 r2 : Row s) : Bool :=
  match s with
  | [] => true
  | [_] => r1 == r2
  | _::_::_ => r1.fst == r2.fst && (bEq r1.snd r2.snd)
instance : BEq (Row s) where
  beq := Row.bEq
-- Column Pointers
inductive HasCol : Schema → String → DBType → Type where
  | here : HasCol (⟨n, t⟩::_) name t
  | there : HasCol s name t → HasCol (_::s) name t
def Row.get (row : Row s) (col : HasCol s n t) : t.asType :=
  match s, col, row with
  | [_], .here, v => v
  | _::_::_, .here, (v, _) => v
  | _::_::_, .there next, (_, r) => Row.get r next
-- Subschemas
inductive Subschema : Schema → Schema → Type where
  | nil : Subschema [] bigger
  | cons :
    HasCol bigger n t →
    Subschema smaller bigger →
    Subschema (⟨n, t⟩::smaller) bigger

abbrev travelDiary : Schema :=
  [⟨"name", .string⟩, ⟨"location", .string⟩, ⟨"lastVisited", .int⟩]
example : Subschema travelDiary peak :=
  .cons .here
    (.cons (.there .here)
      (.cons (.there (.there (.there .here))) .nil))
-- Code like this is difficult to read and difficult to maintain.
-- One way to improve it is to instruct Lean to write the Subschema and
-- HasCol constructors automatically.
-- This can be done using the tactic feature.

-- `by constructor` has the same effect as just writing .nil would have:
example : Subschema [] peak := by constructor
-- However, attempting that same tactic with a slightly more complicated type fails:
example : Subschema [⟨"location", .string⟩] peak := by
  constructor   -- cause .cons to be applied\
  constructor   -- addressed with 1. HasCol.there 2. HasCol.here
  constructor
example : Subschema [⟨"location", .string⟩] peak :=
  .cons (.there .here) .nil
example : Subschema [⟨"location", .string⟩] peak := by repeat constructor
example : Subschema [⟨"location", .string⟩] waterfall := by repeat constructor
-- The approach of blindly trying constructors unitl something works is not
-- very useful for types like `Nat` or `List Bool`. Just because an expression
-- has type `Nat` doesn't mean that it's the correct `Nat`, after all.
-- But types like HasCol and Subschema are sufficiently constrained by their
-- indices that only one constructor will ever be applicable.

-- from the view of proof, I conceive this as the types choosed to make up
-- the HasCol/Subschema propositions has already determined the proof construction
-- of it.

-- if one schema is a subschema of another, then it is also a subschema of the
-- larger schema extended with an additional column.
def Subschema.addColumn (sub : Subschema smaller bigger) : Subschema smaller (c :: bigger) :=
  match sub with
  | .nil => .nil
  | .cons col sub' => .cons (.there col) sub'.addColumn
-- Another way to consider `Subschema`
-- the existence of an expression with type `Subschema bigger smaller` means
-- that `(bigger, smaller)` is in the relation defined by Subschema.
def Subschema.reflexive : (s : Schema) -> Subschema s s
  | [] => .nil
  | _ :: cs => .cons .here (reflexive cs).addColumn
-- Projecting Rows
def Row.project (row : Row s) : (s' : Schema) → Subschema s' s → Row s'
  | [], .nil => ()
  -- base case
  | [_], .cons col .nil => row.get col
  | _::_::_, .cons col cols => (row.get col , row.project _ cols)
#eval (mountainDiary[0]!).project travelDiary
        (.cons .here (.cons (.there .here)
          (.cons (.there (.there (.there .here))) .nil)))

-- Conditions and Selection
