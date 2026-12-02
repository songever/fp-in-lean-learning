-- ch9. Interlude: Tactics, Induction, and Proofs
import BinTree

def Nat.plusR : Nat → Nat → Nat
  | n, 0 => n
  | n, k + 1 => plusR n k + 1

theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    unfold Nat.plusR
    rw [←ih]

theorem plusR_zero_left1 (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
  -- simp takes the definition of `Nat.plusR` into account
    simp [Nat.plusR]
    exact ih
theorem plusR_zero_left2 (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
  -- simp takes the definition of `Nat.plusR` into account
    simp [Nat.plusR]
    -- the use of `exact` is somewhat fragile
    assumption

-- use `case` tatic to select one of the goals
theorem plusR_zero_left3 (k : Nat) : k = Nat.plusR 0 k := by
  induction k
  case zero => rfl
  case succ n ih =>
    simp [Nat.plusR]
    assumption

-- `<;>` enables a general tactic that can solve many kinds of
-- goals to be used on multiple new goals all at once. One such
-- general tactic is `simp`.
theorem plusR_zero_left4 (k : Nat) : k = Nat.plusR 0 k := by
  -- simp can both completet the proof of the base case and make
  -- progress on the proof of the induction step.
  induction k <;> simp [Nat.plusR] <;> assumption

-- Introduction on Other Datatypes
def BinTree.count : BinTree α → Nat
  | .leaf => 0
  | .branch l _ r =>
    1 + l.count + r.count

def BinTree.mirror : BinTree α → BinTree α
  | .leaf => .leaf
  | .branch l x r => .branch (mirror r) x (mirror l)

theorem BinTree.mirror_count (t : BinTree α) : t.mirror.count = t.count := by
  induction t with
  | leaf => rfl
  | branch l _ r ihl ihr =>
    simp +arith [BinTree.mirror, BinTree.count, ihl, ihr]
theorem BinTree.mirror_count' (t : BinTree α) : t.mirror.count = t.count := by
  induction t <;> simp +arith [BinTree.mirror, BinTree.count, *]
