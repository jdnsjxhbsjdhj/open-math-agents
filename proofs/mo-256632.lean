import OMAStatements.S_mo_256632
import Mathlib

namespace OMA_Helpers

theorem ev {R ι : Type} [CommRing R] (σ : R ≃+* R) (f : MvPolynomial ι R) (x : ι → R) :
    MvPolynomial.eval (fun i ↦ σ (x i)) (MvPolynomial.map σ.toRingHom f) = 0 ↔
      MvPolynomial.eval x f = 0 := by
  have h : MvPolynomial.eval (fun i ↦ σ (x i)) (MvPolynomial.map σ.toRingHom f)
      = σ (MvPolynomial.eval x f) :=
    (MvPolynomial.map_eval σ.toRingHom x f).symm
  rw [h]
  exact map_eq_zero_iff σ σ.injective

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_256632.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ ι σ f j x
    refine ⟨MvPolynomial.pderiv_map, OMA_Helpers.ev σ f x, ?_⟩
    refine forall_congr' fun i => ?_
    rw [MvPolynomial.pderiv_map]
    exact OMA_Helpers.ev σ _ x
  · intro K _ _ ι σ f
    rw [MvPolynomial.map_map]
    congr 2
    exact Subsingleton.elim _ _
  · intro s hs h0
    constructor
    · rintro ⟨x, y, h⟩
      nlinarith [sq_nonneg x, sq_nonneg y]
    · exact ⟨√(1 + s), 0, by rw [Real.sq_sqrt (by linarith)]; ring⟩
