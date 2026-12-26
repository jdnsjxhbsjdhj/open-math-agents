import OMAReductions.R_Erdos971_erdos_971_R1

-- Credit: @Oceanswave
/-! Dirichlet existence and `sInf`-elimination bridge (`Erdos971.erdos_971.R1.H1`). -/

open Filter Finset Real
open scoped Classical

theorem OMA.solution : OMA.R_Erdos971_erdos_971_R1.H1 := by
  rintro ⟨m, M, hm1, hM1, hev⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine ⟨(1 : ℝ) / m, div_pos one_pos hm_pos, (1 : ℝ) / M, div_pos one_pos hM_pos, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with d hd hd1
  let S1 := (Finset.range d).filter (fun a =>
    a.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD d] →
      (1 + (1 : ℝ) / m) * (d.totient : ℝ) * Real.log d < (p : ℝ))
  let S2 := (Finset.range d).filter (fun a =>
    a.Coprime d ∧ (Erdos971.leastCongruentPrime a d : ℝ) >
      (1 + (1 : ℝ) / m) * (d.totient : ℝ) * Real.log d)
  have hsub : S1 ⊆ S2 := by
    intro a ha
    obtain ⟨ha_lt, hcop, hall⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨ha_lt, hcop, ?_⟩
    obtain ⟨p0, _, hp0_prime, hp0_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 0 (by omega : d ≠ 0) hcop
    have hmem := Nat.sInf_mem
      (show ({p : ℕ | p.Prime ∧ p ≡ a [MOD d]}).Nonempty from ⟨p0, hp0_prime, hp0_mod⟩)
    exact hall _ hmem.1 hmem.2
  have hnat : d.totient ≤ M * S2.card :=
    hd.trans (Nat.mul_le_mul_left M (Finset.card_le_card hsub))
  have hreal : (d.totient : ℝ) ≤ (M : ℝ) * (S2.card : ℝ) := by
    exact_mod_cast hnat
  rw [one_div_mul_eq_div, div_le_iff₀ hM_pos]
  nlinarith [hreal]
