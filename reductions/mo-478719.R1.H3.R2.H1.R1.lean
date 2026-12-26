import OMAReductions.R_mo_478719_R1_H3_R2

/-!
Split H1 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_mo_478719_R1_H3_R2_H1_R1

open OMA.S_mo_478719 Classical

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → Even n → ∀ (X : Type), Cardinal.mk X = Cardinal.aleph n →
    ∀ p ∈ guarantees X n, p ≤ 0

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → Even n → ∀ (X : Type), Cardinal.mk X = Cardinal.aleph n →
    ∀ p ∈ guarantees X n, p ≤ 0

theorem main : H1 → H2 → OMA.R_mo_478719_R1_H3_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_478719_R1_H3_R2_H1_R1
