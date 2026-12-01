-- 8.4. Indices, Parameters, and Universe Levels
-- An inductive type may have the same universe level as a parameter,
-- but it must be in a larger universe than its indices. This restriction
-- is necessary to ensure that lean can be used as a theorem prover as well
-- as a programming language--without it, Lean's logic would be inconsistent.

-- conclusions:
-- 1. Parameters must be used identically in each constructor's type.
-- 2. All parameters must come before all indices.
-- 3. The universe level of the datatype being defined must be at least
--    as large as the largest parameter, and strictly larger than the
--    largest index.
-- 4. Named arguments written before the colon are always parameters,
--    while arguments after the colon are typically indices. Lean may
--    determine that the usage of arguments after the colon makes them
--    into parameters if they are used consistently in all constructors
--    and don't come after any indices.
inductive Vect (α : Type u) : Nat → Type u where
   | nil : Vect α 0
   | cons : α → Vect α n → Vect α (n + 1)
#print Vect
#print Vector
