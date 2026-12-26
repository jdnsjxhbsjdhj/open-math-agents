import OMAStatements.S_mo_102369
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Filter

theorem OMA.part1_102369 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (I_mol : ℕ → ℝ) (I : ℝ) (ε δ : ℕ → ℝ)
    (hs : (∑' i : ℕ, μ {ω | ε i < |X i ω - I_mol i|}) ≠ ⊤)
    (hε : Tendsto ε atTop (nhds 0)) (hδ : Tendsto δ atTop (nhds 0))
    (hb : ∀ i, |I_mol i - I| ≤ δ i) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) atTop (nhds I) := by
  filter_upwards [ae_eventually_notMem hs] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun i => ε i + δ i) atTop (nhds 0) := by simpa using hε.add hδ
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hsum
  filter_upwards [hω] with i hi
  simp only [not_lt] at hi
  rw [Real.norm_eq_abs]
  calc |X i ω - I| = |(X i ω - I_mol i) + (I_mol i - I)| := by ring_nf
    _ ≤ |X i ω - I_mol i| + |I_mol i - I| := abs_add_le _ _
    _ ≤ ε i + δ i := add_le_add hi (hb i)

theorem OMA.solution : type_of% @OMA.S_mo_102369.main := by
  refine ⟨fun μ X I_mol I ε δ hs hε hδ hb => OMA.part1_102369 μ X I_mol I ε δ hs hε hδ hb, ?_⟩
  intro Ω _ μ X I_mol I ε δ hle hε hδ hb
  apply OMA.part1_102369 μ X I_mol I ε δ _ hε hδ hb
  have hsumm : Summable (fun i : ℕ => ((i + 1 : ℝ) ^ 2)⁻¹) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa [Nat.cast_add, Nat.cast_one] using this
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hsumm]
  exact ENNReal.ofReal_ne_top
