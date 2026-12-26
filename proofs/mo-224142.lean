import OMAStatements.S_mo_224142

open OMA.S_mo_224142 Filter Topology Module

theorem OMA.solution : type_of% @OMA.S_mo_224142.main := by
  intro E L _ _ _ _ _ _ B A μ D x hB hs hD hham horb
  have vel (γ : ℝ → E) (v : E) (h0 : γ 0 = x) (hv : HasDerivAt γ v 0)
      (hc : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ η, μ η (γ t) = μ η x) : v ∈ linearFiber D := by
    rw [linearFiber, Submodule.mem_iInf]
    intro η
    have h := (hD η).comp_hasDerivAt_of_eq 0 hv h0.symm
    have he : μ η ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun _ => μ η x := hc.mono (fun _ he => he η)
    exact h.unique ((hasDerivAt_const (0 : ℝ) (μ η x)).congr_of_eventuallyEq he)
  have orth : linearFiber D = B.orthogonal A.range := by
    ext v
    rw [linearFiber, Submodule.mem_iInf, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · rintro h _ ⟨ξ, rfl⟩
      rw [← hham]
      exact h ξ
    · intro h ξ
      change D ξ v = 0
      rw [hham]
      exact h _ ⟨ξ, rfl⟩
  refine ⟨vel, orth, ?_, ?_, ?_⟩
  · rw [orth, LinearMap.BilinForm.orthogonal_orthogonal hB hs]
  · rintro _ ⟨ξ, rfl⟩
    obtain ⟨γ,h0,hv,hc⟩ := horb ξ
    exact vel γ (A ξ) h0 hv hc
  · rw [orth, LinearMap.BilinForm.finrank_orthogonal hB]
    have hdim := A.finrank_range_add_finrank_ker
    have hle := A.range.finrank_le
    omega
