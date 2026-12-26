import OMAStatements.S_mo_281416
import Mathlib

open OMA.S_mo_281416 in
theorem OMA.solution : type_of% @OMA.S_mo_281416.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ x y z t
    have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact CharTwo.neg_eq y
    · exact CharTwo.neg_eq x
    · simp [dFdz, h2]
    · simp [dFdt, h2, CharTwo.neg_eq]
  · intro R _ _ x y t c h hc
    have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
    refine ⟨?_, fun h => by simpa using h⟩
    unfold onSurface at *
    linear_combination h + hc + t * c * h2
  · intro R _ _ _ x y z t
    have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
    constructor
    · rintro ⟨h, hy, hx, -, hz⟩
      have hy' : y = 0 := neg_eq_zero.mp hy
      have hx' : x = 0 := neg_eq_zero.mp hx
      have hz' : z ^ 2 = 0 := by
        unfold dFdt at hz
        linear_combination t * h2 - hz
      have ht : t ^ 2 = 0 := by
        unfold homF at h
        linear_combination h + t * hz' + x * hy'
      exact ⟨hx', hy', pow_eq_zero_iff two_ne_zero |>.mp hz',
        pow_eq_zero_iff two_ne_zero |>.mp ht⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      simp [homF, dFdx, dFdy, dFdz, dFdt]
  · intro K _ _ e0 e2 L
    refine ⟨?_, e0, Submodule.subset_span (by simp), e2, Submodule.subset_span (by simp), ?_⟩
    · have hli : LinearIndependent K ![e0, e2] := by
        rw [LinearIndependent.pair_iff]
        intro s t h
        have h0 := congrFun h 0
        have h1 := congrFun h 2
        simp [e0, e2] at h0 h1
        exact ⟨h0, h1⟩
      have h := finrank_span_eq_card hli
      rw [Matrix.range_cons_cons_empty] at h
      simpa using h
    · simp [symplForm, e0, e2]
