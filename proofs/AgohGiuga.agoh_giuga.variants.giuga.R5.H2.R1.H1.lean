import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R5_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R5_H2_R1.H1 := by
  intro n hn _ _ hodd hcard
  have key : ∀ n : ℕ, n ≤ 300 → Odd n → n.primeFactors.card < 4 := by
    intro n hn ho
    rcases ho with ⟨m, rfl⟩
    have hm : m ≤ 150 := by omega
    interval_cases m <;> simp [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
  have := key n hn hodd
  omega
