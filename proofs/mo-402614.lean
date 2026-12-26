import OMAStatements.S_mo_402614
import Mathlib

open CategoryTheory MonoidalCategory

namespace OMA_Helpers

theorem part1 (R : Type) [CommRing R] :
    ∃ e : End (ModuleCat.of R R) ≃+* R, ∀ f, e f = f.hom (1 : R) := by
  refine ⟨{ toFun := fun f => f.hom (1 : R)
            invFun := fun r => ModuleCat.ofHom (LinearMap.lsmul R R r)
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_
            map_add' := ?_ }, fun f => rfl⟩
  · intro f
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change f.hom (1 : R) * (1 : R) = f.hom (1 : R)
    exact mul_one _
  · intro r
    change r * (1 : R) = r
    exact mul_one _
  · intro f g
    change f.hom (g.hom (1 : R)) = (f.hom (1 : R) : R) * (g.hom (1 : R) : R)
    have h := f.hom.map_smul (g.hom (1 : R) : R) (1 : R)
    have h1 : (g.hom (1 : R) : R) • (1 : R) = (g.hom (1 : R) : R) := mul_one _
    rw [h1] at h
    refine h.trans ?_
    exact mul_comm (g.hom (1 : R) : R) (f.hom (1 : R) : R)
  · intro f g
    rfl

theorem part2 (R S : Type) [CommRing R] [CommRing S] (E : ModuleCat.{0} R ≌ ModuleCat.{0} S)
    (i : E.functor.obj (ModuleCat.of R R) ≅ ModuleCat.of S S) : Nonempty (R ≃+* S) := by
  obtain ⟨eR, -⟩ := part1 R
  obtain ⟨eS, -⟩ := part1 S
  haveI : E.functor.Additive := Functor.additive_of_preserves_binary_products E.functor
  let m : End (ModuleCat.of R R) ≃* End (ModuleCat.of S S) :=
    (E.fullyFaithfulFunctor.mulEquivEnd (ModuleCat.of R R)).trans i.conj
  let M : End (ModuleCat.of R R) ≃+* End (ModuleCat.of S S) :=
    { m with
      map_add' := by
        intro f g
        change i.inv ≫ E.functor.map (f + g) ≫ i.hom =
          i.inv ≫ E.functor.map f ≫ i.hom + i.inv ≫ E.functor.map g ≫ i.hom
        rw [E.functor.map_add, Preadditive.add_comp, Preadditive.comp_add] }
  exact ⟨(eR.symm.trans M).trans eS⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_402614.main := by
  refine ⟨fun R _ => OMA_Helpers.part1 R, fun R S _ _ E ⟨i⟩ => OMA_Helpers.part2 R S E i,
    fun R S _ _ E h => ?_⟩
  letI := h
  exact OMA_Helpers.part2 R S E (Functor.Monoidal.εIso E.functor).symm
