import OMAReductions.R_mo_199861_R1_H1_R1

/-!
Split H1 at t = 300.
-/

namespace OMA.R_mo_199861_R1_H1_R1_H1_R1

open OMA.S_mo_199861

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → (∀ q, (st 0 (1, 0) t).black ((-1, 0) - q) = (st 0 (1, 0) t).black q) →
    ∀ q, (st 0 (1, 0) t).black q = false

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → (∀ q, (st 0 (1, 0) t).black ((-1, 0) - q) = (st 0 (1, 0) t).black q) →
    ∀ q, (st 0 (1, 0) t).black q = false

theorem main : H1 → H2 → OMA.R_mo_199861_R1_H1_R1.H1 := by
  intro h1 h2 t
  by_cases hle : t ≤ 300
  · exact h1 t hle
  · exact h2 t (by omega)

end OMA.R_mo_199861_R1_H1_R1_H1_R1
