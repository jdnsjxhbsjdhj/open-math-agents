import OMAStatements.S_mo_96482

/-!
Source: https://mathoverflow.net/questions/96482
Credit: @Kay0k1

Smooth transfer criterion for a change of smoothing along an invariant set.
Assume a homeomorphism smooth in both directions off that set, and smooth
local models for the conjugated action near it. Then the transported action
is smooth and faithful, with smooth inverses given by inverse group elements.
No existence of such models for arbitrary exotic spheres is assumed globally
or deduced here.
-/

open OMA.S_mo_96482

theorem OMA.solution : type_of% @OMA.S_mo_96482.main := by
  intro E _ _ M N _ _ _ _ G _ _ _ _ h S n hi ha hf hr hb
  refine ⟨fun g y => h (g • h.symm y), ?_, ?_, ?_, ?_⟩
  · intro g k he
    apply eq_of_smul_eq_smul (α := M)
    intro x
    exact h.injective (by simpa using congrFun he (h x))
  · intro y
    simp
  · intro g k y
    simp [mul_smul]
  · intro g y
    by_cases hy : h.symm y ∈ S
    · obtain ⟨b,hb',he⟩ := hb g y hy
      exact hb'.congr_of_eventuallyEq he
    · exact (hf _ (hi g _ hy)).comp y ((ha g _).comp y (hr y hy))
