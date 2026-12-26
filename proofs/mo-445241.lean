import OMAStatements.S_mo_445241

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_445241
open Filter
open scoped Topology ENat

namespace OMA.P_mo_445241

private theorem contact_iff_analytic_order {f : ℝ → ℝ} {t₀ : ℝ} {k : ℕ}
    (hf : AnalyticAt ℝ f t₀) :
    HasContactOrder f t₀ k ↔ analyticOrderAt f t₀ = (k : ℕ∞) := by
  have hbase := natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := k) hf
  have hnext : (k : ℕ∞) + 1 ≤ analyticOrderAt f t₀ ↔
      ∀ i < k + 1, iteratedDeriv i f t₀ = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := k + 1) hf)
  unfold HasContactOrder
  constructor
  · rintro ⟨hprev, hk⟩
    refine le_antisymm (le_of_not_gt ?_) (hbase.mpr hprev)
    intro hgt
    exact hk (hnext.mp (ENat.natCast_add_one_le_iff.mpr hgt) k (Nat.lt_succ_self k))
  · intro horder
    refine ⟨hbase.mp horder.ge, fun hk => ?_⟩
    have hgt : (k : ℕ∞) < analyticOrderAt f t₀ := by
      apply ENat.natCast_add_one_le_iff.mp
      apply hnext.mpr
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact hbase.mp horder.ge i hlt
      · exact hk
    exact (ne_of_gt hgt) horder

private theorem separates_iff_factor (t₀ : ℝ) (n : ℕ) (f : ℝ → ℝ)
    (hf : AnalyticAt ℝ f t₀) :
    SeparatesAfter t₀ n f ↔
      ∃ u : ℝ → ℝ, AnalyticAt ℝ u t₀ ∧ u t₀ ≠ 0 ∧
        ∀ᶠ t in 𝓝 t₀, f t = (t - t₀) ^ n * u t := by
  induction n generalizing f with
  | zero =>
    simp only [SeparatesAfter, pow_zero, one_mul]
    constructor
    · intro h
      exact ⟨f, hf, h, Eventually.of_forall fun _ => rfl⟩
    · rintro ⟨u, _, hu, heq⟩
      rwa [heq.self_of_nhds]
  | succ n ih =>
    simp only [SeparatesAfter]
    constructor
    · rintro ⟨g, hg, heq, hsep⟩
      obtain ⟨u, hu, hu₀, hgu⟩ := (ih g hg).mp hsep
      refine ⟨u, hu, hu₀, ?_⟩
      filter_upwards [heq, hgu] with t hfg hgt
      rw [hfg, hgt, pow_succ]
      ac_rfl
    · rintro ⟨u, hu, hu₀, heq⟩
      let g : ℝ → ℝ := fun t => (t - t₀) ^ n * u t
      have hg : AnalyticAt ℝ g t₀ := by
        dsimp [g]
        fun_prop
      refine ⟨g, hg, ?_, (ih g hg).mpr ⟨u, hu, hu₀, Eventually.of_forall fun _ => rfl⟩⟩
      filter_upwards [heq] with t ht
      rw [ht, pow_succ]
      dsimp [g]
      ac_rfl

theorem contact_iff_separates {f : ℝ → ℝ} {t₀ : ℝ} {k : ℕ} (hf : AnalyticAt ℝ f t₀) :
    HasContactOrder f t₀ k ↔ SeparatesAfter t₀ k f := by
  rw [contact_iff_analytic_order hf, separates_iff_factor t₀ k f hf,
    hf.analyticOrderAt_eq_natCast]
  simp only [smul_eq_mul]

end OMA.P_mo_445241

theorem OMA.solution : type_of% @OMA.S_mo_445241.main := by
  intro γ C t₀ k _ _ h
  exact OMA.P_mo_445241.contact_iff_separates h
