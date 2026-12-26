import OMAReductions.R_mo_445673_R2_H2_R1

/-!
Split H1 interval 4 ≤ n at n = 304.
-/

namespace OMA.R_mo_445673_R2_H2_R1_H1_R1

open Polynomial
open OMA.S_mo_445673 (f U)

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → Even n → (f n).coeff 0 ≠ 0 →
    ∀ g : ℚ[X], g ∣ f n → 1 ≤ g.natDegree → 2 * g.natDegree ≤ n + 1 → False

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → Even n → (f n).coeff 0 ≠ 0 →
    ∀ g : ℚ[X], g ∣ f n → 1 ≤ g.natDegree → 2 * g.natDegree ≤ n + 1 → False

theorem main : H1 → H2 → OMA.R_mo_445673_R2_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_445673_R2_H2_R1_H1_R1
