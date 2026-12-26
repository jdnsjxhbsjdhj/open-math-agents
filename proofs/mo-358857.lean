import OMAStatements.S_mo_358857
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_358857

theorem gen_mul (m n : ℤ) : laurentGen m * laurentGen n = laurentGen (m + n) := by
  unfold laurentGen
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

theorem gen_zero : laurentGen 0 = 1 := rfl

theorem gen_inj (m n : ℤ) : laurentGen m = laurentGen n ↔ m = n := by
  constructor
  · intro h
    exact AddMonoidAlgebra.of_injective (R := ℂ) (M := ℤ) h
  · rintro rfl; rfl

theorem ev (lam : ℂˣ) (n : ℤ) : charEval lam (laurentGen n) = ((lam ^ n : ℂˣ) : ℂ) := by
  unfold charEval laurentGen
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

theorem hom_gen {B : Type*} [CommRing B] [Algebra ℂ B] (u : Bˣ)
    (f : AddMonoidAlgebra ℂ ℤ →ₐ[ℂ] B) (h : f (laurentGen 1) = (u : B)) (n : ℤ) :
    f (laurentGen n) = ((u ^ n : Bˣ) : B) := by
  let g : Multiplicative ℤ →* B := (f : AddMonoidAlgebra ℂ ℤ →* B).comp (AddMonoidAlgebra.of ℂ ℤ)
  have hg : g = (Units.coeHom B).comp (zpowersHom Bˣ u) := by
    apply MonoidHom.ext_mint
    refine Eq.trans (show _ = f (laurentGen 1) from rfl) (h.trans ?_)
    simp
  exact DFunLike.congr_fun hg (Multiplicative.ofAdd n)

end OMA_Helpers

open OMA.S_mo_358857 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_358857.main := by
  refine ⟨fun m n => ⟨gen_mul m n, gen_zero, ?_, gen_inj m n⟩, fun lam => ⟨ev lam, ?_⟩, ?_, ?_⟩
  · rw [gen_mul, add_neg_cancel, gen_zero]
  · rw [map_sub, ev, AlgHom.commutes]; simp
  · intro a b
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have := DFunLike.congr_fun h (laurentGen 1)
    rw [ev, ev, zpow_one, zpow_one] at this
    exact Units.ext this
  · intro B _ _ u
    let F : AddMonoidAlgebra ℂ ℤ →ₐ[ℂ] B :=
      AddMonoidAlgebra.lift ℂ B ℤ ((Units.coeHom B).comp (zpowersHom Bˣ u))
    have hF : F (laurentGen 1) = (u : B) := by
      unfold F laurentGen
      rw [AddMonoidAlgebra.lift_single, one_smul]
      simp
    refine ⟨F, ⟨hF, ?_⟩, ?_⟩
    · rw [hom_gen u F hF]; simp
    · rintro G ⟨hG, -⟩
      apply (AddMonoidAlgebra.lift ℂ B ℤ).symm.injective
      apply MonoidHom.ext
      intro n
      exact (hom_gen u G hG n.toAdd).trans (hom_gen u F hF n.toAdd).symm
