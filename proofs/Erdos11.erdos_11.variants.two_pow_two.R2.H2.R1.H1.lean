import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R2_H2_R1

/-!
Proof of `Erdos11.erdos_11.variants.two_pow_two.R2.H2.R1.H1`.

The hypothesis `H1` quantifies over `n : ℕ` satisfying both `n ≤ 300` and `1000 ≤ n`.
Since no natural number satisfies both bounds, the claim holds vacuously.
-/

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2_H2_R1.H1 := by
  intro n hle _ hge
  omega
