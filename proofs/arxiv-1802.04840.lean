import OMAStatements.S_arxiv_1802_04840
import Mathlib

open scoped Manifold

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_04840.main := by
  intro E H M _ _ _ I _ _ h κ hpos hd x
  have key : ∀ p c : ℝ, c = -(p * h x ^ p) →
      HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => h y ^ p) x (c • κ x) := by
    intro p c hc
    have h1 := (Real.hasDerivAt_rpow_const (x := h x) (p := p)
      (Or.inl (hpos x).ne')).hasFDerivAt.hasMFDerivAt
    have h2 := HasMFDerivAt.comp x h1 (hd x)
    have e : h x ^ p = h x ^ (p - 1) * h x := by
      rw [Real.rpow_sub_one (hpos x).ne']
      field_simp [(hpos x).ne']
    refine HasMFDerivAt.congr_mfderiv h2 ?_
    refine ContinuousLinearMap.ext fun v => ?_
    change ((-h x) * (κ x : E →L[ℝ] ℝ) v) * (p * h x ^ (p - 1)) = c * (κ x : E →L[ℝ] ℝ) v
    rw [hc, e]
    ring
  exact ⟨key _ _ (by ring), key _ _ (by ring)⟩
