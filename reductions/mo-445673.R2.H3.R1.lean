import OMAReductions.R_mo_445673_R2

/-!
Split H3 interval 4 ≤ n at n = 304.
-/

namespace OMA.R_mo_445673_R2_H3_R1

open Polynomial
open OMA.S_mo_445673 (f U)

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → (f n).coeff 0 = 0 → Irreducible (f n /ₘ X)

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → (f n).coeff 0 = 0 → Irreducible (f n /ₘ X)

theorem main : H1 → H2 → OMA.R_mo_445673_R2.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_445673_R2_H3_R1
