import OMAStatements.S_mo_239598
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_239598

theorem comp {R : Type*} [CommRing R] (k d m : ℕ) (F : MvPolynomial (Fin m) R)
    (hF : F.IsHomogeneous k) (u : Fin m → MvPolynomial (Fin 2) R)
    (hu : ∀ i, (u i).IsHomogeneous d) : (MvPolynomial.aeval u F).IsHomogeneous (k * d) := by
  rw [mul_comm]
  exact hF.aeval u hu

theorem fermat (R : Type*) [CommRing R] : (fermatQuintic R).IsHomogeneous 5 := by
  unfold fermatQuintic
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_X R i).pow 5

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_239598.main := by
  refine ⟨fun m d => ?_, fun d => ?_, ?_, ?_, ?_⟩
  · have h : OMA.S_mo_239598.virDimHyp m (m + 1) d = m - 4 := by
      unfold OMA.S_mo_239598.virDimHyp OMA.S_mo_239598.dimM0 OMA.S_mo_239598.rkObs
      ring
    exact ⟨h, by rw [h]; omega⟩
  · unfold OMA.S_mo_239598.virDimHyp OMA.S_mo_239598.dimM0 OMA.S_mo_239598.rkObs
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · refine ⟨by norm_num, by decide, ?_, ?_⟩ <;>
      norm_num [OMA.S_mo_239598.dimM0, OMA.S_mo_239598.rkObs]
  · intro R _ k d m F hF u hu
    exact OMA_Helpers.comp k d m F hF u hu
  · intro R _
    exact ⟨OMA_Helpers.fermat R, fun u d hu =>
      OMA_Helpers.comp 5 d 5 _ (OMA_Helpers.fermat R) u hu⟩
