import OMAReductions.R_mo_497324_R1

/-!
Split H2 at N = 300.
-/

namespace OMA.R_mo_497324_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → Odd N → ∃ q : ℕ, N < q ∧ q.Prime ∧ 5 ≤ q ∧ q % 24 ≠ 5 ∧ q % 24 ≠ 19 ∧
    (IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q)) ∧
    Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → Odd N → ∃ q : ℕ, N < q ∧ q.Prime ∧ 5 ≤ q ∧ q % 24 ≠ 5 ∧ q % 24 ≠ 19 ∧
    (IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q)) ∧
    Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))

theorem main : H1 → H2 → OMA.R_mo_497324_R1.H2 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_mo_497324_R1_H2_R1
