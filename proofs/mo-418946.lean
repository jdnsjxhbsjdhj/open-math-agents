import OMAStatements.S_mo_418946
import Mathlib

open OMA.S_mo_418946 Set

theorem OMA.solution : type_of% @OMA.S_mo_418946.main := by
  have hf : MapsTo f (Ico 0 1) (Ici 0) := fun t h => div_nonneg h.1 (by linarith [h.2])
  have hi : InvOn g f (Ico 0 1) (Ici 0) := ⟨fun t h => by
    have : 1 - t ≠ 0 := by linarith [h.2]
    simp only [f, g]
    field_simp
    ring, fun s (h : 0 ≤ s) => by
    have : 1 + s ≠ 0 := by linarith
    simp only [f, g]
    field_simp
    ring⟩
  have hg : ∀ s : ℝ, 0 ≤ s → HasDerivAt g ((1 + s)⁻¹ ^ 2) s := fun s hs => by
    have h : 1 + s ≠ 0 := by linarith
    refine ((hasDerivAt_id' s).div ((hasDerivAt_id' s).const_add 1) h).congr_deriv ?_
    field_simp
    ring
  refine ⟨hi.bijOn hf fun s (h : 0 ≤ s) => ⟨div_nonneg h (by linarith),
    (div_lt_one (by linarith)).2 (by linarith)⟩, hi, fun a ha b hb h =>
    (div_lt_div_iff₀ (by linarith [ha.2]) (by linarith [hb.2])).2 (by nlinarith), fun t ht => ?_,
    hg, fun t ht => ?_⟩
  · have h : 1 - t ≠ 0 := by linarith
    refine ((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_sub 1) h).congr_deriv ?_
    field_simp
    ring
  · have h : 1 - t ≠ 0 := by linarith [ht.2]
    rw [(hg _ (hf ht)).deriv]
    simp only [f]
    field_simp
    ring
