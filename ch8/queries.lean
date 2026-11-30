-- 8.3. Worked Example: Typed Queries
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
  | here : HasCol (⟨name, t⟩::_) name t
  | there : HasCol s name t → HasCol (_::s) name t
def Row.get (row : Row s) (col : HasCol s n t) : t.asType :=
  match s, col, row with
  | [_], .here, v => v
  | _::_::_, .here, (v, _) => v
  | _::_::_, .there next, (_, r) => Row.get r next
#eval Row.get (mountainDiary[0]!) (.here)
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
  constructor   -- cause .cons to be applied
  constructor   -- addressed with HasCol.there
  constructor   -- addressed with HasCol.here
  constructor   -- .nil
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
inductive DBExpr (s : Schema) : DBType → Type where
  | col (n : String) (loc : HasCol s n t) : DBExpr s t
  | eq (e1 e2 : DBExpr s t) : DBExpr s .bool
  | lt (e1 e2 : DBExpr s .int) : DBExpr s .bool
  | and (e1 e2 : DBExpr s .bool) : DBExpr s .bool
  | const : t.asType → DBExpr s t
def tallInDenmark : DBExpr peak .bool :=
  .and (.lt (.const 1000) (.col "elevation" (by repeat constructor))) -- t is inferred
       (.eq (.col "location" (by repeat constructor)) (.const "Denmark"))

-- `c!` keyword instucts Lean to replace any instance of `c!` followed
-- by an expression with the corresponding `DBExpr.col` construction.
macro "c!" n:term : term => `(DBExpr.col $n (by repeat constructor))
def tallInDenmark' : DBExpr peak .bool :=
  .and (.lt (.const 1000) (c! "elevation")) -- t is inferred
       (.eq (c! "location") (.const "Denmark"))

-- evaluate the opeartion on a given row
def DBExpr.evaluate (row : Row s) : DBExpr s t → t.asType
  | .col _ loc => row.get loc
  | .eq e1 e2 => evaluate row e1 == evaluate row e2
  | .lt e1 e2  => evaluate row e1 < evaluate row e2
  | .and e1 e2 => evaluate row e1 && evaluate row e2
  | .const v => v
#eval tallInDenmark.evaluate ("Valby Bakke", "Denmark", 31, 2023)
#eval tallInDenmark.evaluate ("Fictional mountain", "Denmark", 1230, 2023)
#eval tallInDenmark.evaluate ("Mount Borah", "USA", 3859, 1996)

-- Queries
-- The query language is based on relational algebra. In addition to tables,
-- it includes the following operators:

-- 1. The union of two expressions that have the same schema combines
--    the rows that result from two queries
-- 2. The difference of two expressions that have the same schema removes
--    rows found in the second result from the rows in the first result
-- 3. Selection by some criterion filters the result of a query according
--    to an expression
-- 4. Projection into a subschema, removing columns from the result of a query
-- 5. Cartesian product, combining every row from one query with every row
--    from another
-- 6. Renaming a column in the result of a query, which modifies its schema
-- 7. Prefixing all columns in a query with a name

-- helpers
def disjoint [BEq α] (xs ys : List α) : Bool :=
  not (xs.any ys.contains)
def Schema.renameColumn : (s : Schema) → HasCol s n t → String → Schema
  | c :: cs, .here, n' => {c with name := n'} :: cs
  | c :: cs, .there next, n' => c :: renameColumn cs next n'

inductive Query : Schema → Type where
  | table : Table s → Query s
  | union : Query s → Query s → Query s
  | diff : Query s → Query s → Query s
  | select : Query s → DBExpr s .bool → Query s
  | project : Query s → (s' : Schema) → Subschema s' s → Query s'
  | product :
    Query s1 → Query s2 →
    disjoint (s1.map Column.name) (s2.map Column.name) →
    Query (s1 ++ s2)
  | renameColumn :
    -- use of an expression of type `Bool`, coerced to `Prop`
    Query s → (c : HasCol s n t) → (n' : String) →
    !((s.map Column.name).contains n') → Query (s.renameColumn c n')
  | prefixWith :
    (n : String) → Query s →
    Query (s.map fun c => {c with name := n ++ "." ++ c.name})

-- Executing Queries
-- Cartesian Product
def addVal (v : c.contains.asType) (row : Row s) : Row (c::s) :=
  match s, row with
  | [], _ => v
  | _::_, v' => (v, v')
def Row.append (r1 : Row s1) (r2 : Row s2) : Row (s1 ++ s2) :=
  match s1, r1 with
  | [], _ => r2
  | [_], v => addVal v r2
  | _::_::_, (v, r') => addVal v (r'.append r2)

-- dot notation can see through definitions created with `abbrev`
def Table.cartesianProduct (table1 : Table s1) (table2 : Table s2) : Table (s1 ++ s2) :=
  table1.flatMap fun r1 => table2.map r1.append

def Table.cartesianProduct' (table1 : Table s1) (table2 : Table s2) : Table (s1 ++ s2) := Id.run do
  let mut out : Table (s1 ++ s2) := []
  for r1 in table1 do
    for r2 in table2 do
      out := (r1.append r2) :: out
  pure out.reverse

-- Difference
def List.without [BEq α] (source banned : List α) : List α :=
  source.filter fun r => !(banned.contains r)

-- Renaming Columns
def Row.rename (c : HasCol s n t) (row : Row s) : Row (s.renameColumn c n') :=
  -- switching the position of 's' and 'c' cannot pass the compiler
  match s, row, c with
  | [_], v, .here => v
  | _::_::_, (v, r), .here => (v, r)
  -- r.Rename next : Row (Schema.renameColumn tail next n')
  -- but we finally expect Row (head :: Schema.renameColumn tail next n')
  -- so we cannot write `(v, r.Rename next)` here
  | _::_::_, (v, r), .there next => addVal v (r.rename next)
-- While this function changes the type of its argument, the actual return
-- value contains precisely the same data as the original argument.
-- From a run-time perspective, `renameRow` is nothing but a slow identity
-- function.

-- Prefixing Column Names
def prefixRow (row : Row s) : Row (s.map fun c => {c with name := n ++ "." ++ c.name}) :=
  match s, row with
  | [], _ => ()
  | [_], v => v
  | _::_::_, (v, r) =>  (v, prefixRow r)

def Query.exec : Query s → Table s
  | .table t => t
  | .union q1 q2 => exec q1 ++ exec q2
  | .diff q1 q2 => exec q1 |>.without (exec q2)
  | .select q e => exec q |>.filter e.evaluate
  | .project q _ sub => exec q |>.map (·.project _ sub)
  | .product q1 q2 _ => exec q1 |>.cartesianProduct (exec q2)
  | .renameColumn q c _ _ => exec q |>.map (·.rename c)
  | .prefixWith _ q => exec q |>.map prefixRow

open Query in
def example1 :=
  table mountainDiary |>.select
  (.lt (.const 500) (c! "elevation")) |>.project
  [⟨"elevation", .int⟩] (by repeat constructor)
#eval example1.exec
open Query in
def example2 :=
  let mountain := table mountainDiary |>.prefixWith "mountain"
  let waterfall := table waterfallDiary |>.prefixWith "waterfall"
  mountain.product waterfall (by decide)
    |>.select (.eq (c! "mountain.location") (c! "waterfall.location"))
    |>.project [⟨"mountain.name", .string⟩, ⟨"waterfall.name", .string⟩] (by repeat constructor)
#eval example2.exec
