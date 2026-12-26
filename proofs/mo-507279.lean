import OMAStatements.S_mo_507279
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_507279

theorem cup_heq {Λ : Type*} [CommRing Λ] {S : Type*} [SemilatticeInf S]
    (C : SupportedCohomology Λ S) {p p' q q' : ℕ} {Z₁ Z₁' Z₂ Z₂' : S}
    (hp : p = p') (hq : q = q') (h₁ : Z₁ = Z₁') (h₂ : Z₂ = Z₂')
    {x : C.H p Z₁} {x' : C.H p' Z₁'} {y : C.H q Z₂} {y' : C.H q' Z₂'}
    (hx : HEq x x') (hy : HEq y y') : HEq (C.cup x y) (C.cup x' y') := by
  subst hp hq h₁ h₂
  cases hx
  cases hy
  rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_507279.main := by
  intro Λ _ S T _ _ C D L K
  refine ⟨fun {Z} => map_zero _, fun {Z} t₁ t₂ => map_add _ _ _, ?_, ?_, ?_, ?_⟩
  · intro Z₁ Z₂ x y
    exact C.cup_even_comm even_two even_two x y
  · intro Z₁ Z₂ t₁ t₂
    exact L.map_cup _ _
  · intro Z₁ Z₂ Z₃ x y z
    apply eq_of_heq
    refine HEq.trans ?_ (cast_heq _ _).symm
    rw [L.map_cup]
    refine (cast_heq _ _).trans ?_
    refine HEq.trans (OMA_Helpers.cup_heq D rfl rfl (L.mapSupp_inf _ _) rfl
      (x' := D.cup (L.mapH x) (L.mapH y)) ?_ HEq.rfl) ?_
    · rw [L.map_cup]
      exact cast_heq _ _
    · rw [D.cup_assoc]
      exact cast_heq _ _
  · intro Z α
    apply eq_of_heq
    refine HEq.trans ?_ (cast_heq _ _).symm
    unfold OMA.S_mo_507279.iterCup
    refine (cast_heq _ _).trans ?_
    refine OMA_Helpers.cup_heq C rfl rfl rfl ?_ HEq.rfl ?_
    · simp
    · unfold OMA.S_mo_507279.iterCup
      exact cast_heq _ _
