import OMAStatements.S_mo_432497
import Mathlib

namespace OMA_Helpers

theorem rigid (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E) (f : E → ℂ) (c : E)
    (ho : IsOpen U) (hp : IsPreconnected U) (hd : DifferentiableOn ℂ f U)
    (hr : ∀ z ∈ U, 0 ≤ (f z).re) (hc : c ∈ U) (h0 : (f c).re = 0) : ∀ z ∈ U, f z = f c := by
  have hre : ∀ z ∈ U, 1 ≤ ‖1 + (f z - f c)‖ := by
    intro z hz
    have h1 := Complex.re_le_norm (1 + (f z - f c))
    have h2 := hr z hz
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, h0] at h1
    linarith
  have hne : ∀ z ∈ U, 1 + (f z - f c) ≠ 0 := by
    intro z hz h
    have := hre z hz
    rw [h, norm_zero] at this
    linarith
  have hg : DifferentiableOn ℂ (fun z => (1 + (f z - f c))⁻¹) U :=
    ((hd.sub_const (f c)).const_add 1).inv hne
  have hm : IsMaxOn (norm ∘ fun z => (1 + (f z - f c))⁻¹) U c := by
    intro z hz
    simp only [Set.mem_setOf_eq, Function.comp_apply, sub_self, add_zero, inv_one, norm_one,
      norm_inv]
    exact inv_le_one_of_one_le₀ (hre z hz)
  intro z hz
  have h := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hp ho hg hc hm hz
  simp only [Function.const_apply, sub_self, add_zero, inv_one] at h
  have h' := inv_eq_one.mp h
  linear_combination h'

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_432497.main := by
  refine ⟨OMA_Helpers.rigid, ?_⟩
  intro E _ _ n U φ c ho hp hd hr hc i h0
  have key : ∀ z ∈ U, φ z i = φ c i :=
    OMA_Helpers.rigid E U (fun z => φ z i) c ho hp (differentiableOn_pi.mp hd i)
      (fun z hz => hr z hz i) hc h0
  refine ⟨key, fun hint => ?_⟩
  have hop : IsOpen ((fun w : Fin n → ℂ => w i) '' interior (φ '' U)) :=
    isOpenMap_eval i _ isOpen_interior
  have heq : (fun w : Fin n → ℂ => w i) '' interior (φ '' U) = {φ c i} := by
    ext a
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := interior_subset hw
      exact key z hz
    · rintro rfl
      exact ⟨φ c, hint, rfl⟩
  rw [heq] at hop
  exact not_isOpen_singleton _ hop
