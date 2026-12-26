import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1

open RamanujanTau

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 3316799 ≤ p → p % 331680 = 331679 → τ p = 0 →
  1213229187071999 ≤ p ∧ p % 3094972416000 = 3094972415999 ∧
  (p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48) ∧ (p % 23)^11 % 23 = 22

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 3316799 ≤ p → p % 331680 = 331679 → τ p = 0 →
  1213229187071999 ≤ p ∧ p % 3094972416000 = 3094972415999 ∧
  (p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48) ∧ (p % 23)^11 % 23 = 22

theorem main : H1 → H2 → OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1
