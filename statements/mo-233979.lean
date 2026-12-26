import Mathlib.Init

namespace OMA.S_mo_233979

/-- A finite-dimensional bi-filtered basis (modeling a mixed Hodge structure with weight
    filtration degree `wt` and Hodge filtration degree `hodge`). -/
structure BiFilteredBasis (n : Nat) where
  wt : Fin n → Int
  hodge : Fin n → Int

/-- The Tate twist `V(r)` shifts weight degrees by `-2r` and Hodge degrees by `-r`. -/
def tateTwist {n : Nat} (B : BiFilteredBasis n) (r : Int) : BiFilteredBasis n where
  wt := fun i => B.wt i - 2 * r
  hodge := fun i => B.hodge i - r

/-- An `n × n` integer matrix (linear map between finite-dimensional spaces). -/
abbrev IntMat (n : Nat) := Fin n → Fin n → Int

/-- Matrix multiplication. -/
def matMul {n : Nat} (A B : IntMat n) : IntMat n :=
  fun i j => ((List.finRange n).map (fun k => A i k * B k j)).foldr (· + ·) 0

/-- A linear map `M : A → B` preserves the mixed Hodge filtrations if every nonzero entry
    `M i j` satisfies `B.wt i ≤ A.wt j` (increasing weight filtration `W_m`) and
    `A.hodge j ≤ B.hodge i` (decreasing Hodge filtration `F^p`). -/
def isMHSMorphism {n : Nat} (A B : BiFilteredBasis n) (M : IntMat n) : Prop :=
  ∀ i j : Fin n, M i j ≠ 0 → B.wt i ≤ A.wt j ∧ A.hodge j ≤ B.hodge i

theorem main :
    (∀ {n : Nat} (B : BiFilteredBasis n), tateTwist B 0 = B) ∧
    (∀ {n : Nat} (B : BiFilteredBasis n) (r s : Int),
      tateTwist (tateTwist B r) s = tateTwist B (r + s)) ∧
    (∀ {n : Nat} (A B : BiFilteredBasis n) (M : IntMat n),
      isMHSMorphism A (tateTwist B 1) M ↔
        ∀ i j : Fin n, M i j ≠ 0 → B.wt i ≤ A.wt j + 2 ∧ A.hodge j + 1 ≤ B.hodge i) ∧
    (∀ {n : Nat} (A B C : BiFilteredBasis n) (M N : IntMat n),
      isMHSMorphism B C M →
      isMHSMorphism A B N →
      isMHSMorphism A C (matMul M N)) := by
  sorry

end OMA.S_mo_233979
