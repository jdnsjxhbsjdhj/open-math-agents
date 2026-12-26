import OMAStatements.S_mo_383643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383643.main := by
  intro p _
  let P_pred : PowerSeries ℤ_[p] → Prop := fun f ↦
    Filter.Tendsto (fun n ↦ ‖PowerSeries.coeff n f‖) Filter.atTop (nhds 0)
  have hzero : P_pred 0 := by
    change Filter.Tendsto (fun n ↦ ‖PowerSeries.coeff n (0 : PowerSeries ℤ_[p])‖) Filter.atTop (nhds 0)
    simp
  have hone : P_pred 1 := by
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    rw [PowerSeries.coeff_one, if_neg (by omega), norm_zero]
  have hadd : ∀ {f g : PowerSeries ℤ_[p]}, P_pred f → P_pred g → P_pred (f + g) := by
    intro f g hf hg
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) (by
      simpa using hf.max hg)
    rw [map_add]
    exact PadicInt.nonarchimedean _ _
  have hneg : ∀ {f : PowerSeries ℤ_[p]}, P_pred f → P_pred (-f) := by
    intro f hf
    simpa [P_pred, map_neg, norm_neg] using hf
  have hmul : ∀ {f g : PowerSeries ℤ_[p]}, P_pred f → P_pred g → P_pred (f * g) := by
    intro f g hf hg
    dsimp only [P_pred] at hf hg ⊢
    rw [Metric.tendsto_atTop] at hf hg ⊢
    intro ε hε
    obtain ⟨Nf, hNf⟩ := hf ε hε
    obtain ⟨Ng, hNg⟩ := hg ε hε
    refine ⟨Nf + Ng, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), PowerSeries.coeff_mul]
    have hult : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℤ_[p]),
        (∀ ij ∈ s, ‖F ij‖ < ε) → ‖∑ ij ∈ s, F ij‖ < ε := by
      intro s F
      induction s using Finset.cons_induction with
      | empty => intro _; simpa using hε
      | cons a s ha ih =>
        intro hall
        rw [Finset.sum_cons]
        exact lt_of_le_of_lt (PadicInt.nonarchimedean _ _)
          (max_lt (hall a (Finset.mem_cons_self a s))
            (ih fun ij hij ↦ hall ij (Finset.mem_cons_of_mem hij)))
    refine hult _ _ fun ij hij ↦ ?_
    have hsum_ij : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [norm_mul]
    by_cases h1 : Nf ≤ ij.1
    · have hf1 : ‖PowerSeries.coeff ij.1 f‖ < ε := by
        have := hNf ij.1 h1
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
      calc ‖PowerSeries.coeff ij.1 f‖ * ‖PowerSeries.coeff ij.2 g‖
          ≤ ‖PowerSeries.coeff ij.1 f‖ * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
        _ = ‖PowerSeries.coeff ij.1 f‖ := mul_one _
        _ < ε := hf1
    · have h2 : Ng ≤ ij.2 := by omega
      have hg2 : ‖PowerSeries.coeff ij.2 g‖ < ε := by
        have := hNg ij.2 h2
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
      calc ‖PowerSeries.coeff ij.1 f‖ * ‖PowerSeries.coeff ij.2 g‖
          ≤ 1 * ‖PowerSeries.coeff ij.2 g‖ :=
            mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
        _ = ‖PowerSeries.coeff ij.2 g‖ := one_mul _
        _ < ε := hg2
  let T : Subring (PowerSeries ℤ_[p]) :=
    { carrier := {f | P_pred f}
      mul_mem' := hmul
      one_mem' := hone
      add_mem' := hadd
      zero_mem' := hzero
      neg_mem' := hneg }
  refine ⟨T, fun _ ↦ Iff.rfl, fun P ↦ ?_⟩
  change Filter.Tendsto (fun n ↦ ‖PowerSeries.coeff n (P : PowerSeries ℤ_[p])‖) Filter.atTop (nhds 0)
  refine tendsto_atTop_of_eventually_const (i₀ := P.natDegree + 1) fun n hn ↦ ?_
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
