import OMAStatements.S_mo_492568
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic

-- Problem: Composition of morphisms of 2-algebras
-- Upstream: formal-conjectures statements/mo-492568.lean:0 (declaration OMA.S_mo_492568.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/492568 (Domenico Fiorenza, CC BY-SA 4.0).
-- Theo Johnson-Freyd suggested in the comments that the colimit may not exist.
-- Crux: on the alleged regular module, quotient by elements of bounded-above
-- support. The quotient kills every coefficient, so it vanishes. The unit
-- would then bound all degrees at once, contradicting the pure weights.

open CategoryTheory CategoryTheory.Limits OMA.S_mo_492568

namespace OMA.MO492568

universe u

noncomputable section

private def nullMap (W Y : Bal.{u}) : W ⟶ Y :=
  ⟨0, fun i _ => (map_zero (coeff Y i)).symm⟩

private def projector (W : Bal.{u}) (i : ℤ) : W ⟶ W := by
  refine ⟨coeff W i, ?_⟩
  intro j x
  change W.beta (Finsupp.single 0 (W.beta (Finsupp.single 0 x) j)) i =
    W.beta (Finsupp.single 0 (W.beta (Finsupp.single 0 x) i)) j
  rw [W.diagonal, W.diagonal]
  by_cases h : i = j
  · subst j
    rfl
  · simp [h, Ne.symm h]

private lemma joint {W Y : Bal.{u}} {f g : W ⟶ Y}
    (h : ∀ i, projector W i ≫ f = projector W i ≫ g) : f = g := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change f.val x = g.val x
  rw [← W.counit x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (congrArg Subtype.val (h i)) x

private def weight (V : ModuleCat.{u} ℂ) (n : ℤ) : Bal where
  V := V
  beta := Finsupp.domLCongr (Equiv.addRight n)
  regular i j x := by
    rw [Finsupp.domLCongr_single, Finsupp.domLCongr_single]
    change Finsupp.single (i+n) x (j+i) = Finsupp.single (0+n) x j
    simp [Finsupp.single_apply, add_comm i n]
  counit x := by
    rw [Finsupp.domLCongr_single]
    by_cases h : x = 0
    · simp [h]
    · simp [Finsupp.support_single _ h]
  diagonal i j x := by
    simp only [Finsupp.domLCongr_single]
    by_cases h : (Equiv.addRight n) 0 = i
    · rw [← h]
      simp [Finsupp.single_apply]
    · have h' : n ≠ i := by simpa using h
      simp [Finsupp.single_apply, h']

private lemma pureCoeff (V : ModuleCat.{u} ℂ) (n : ℤ) (x : V) :
    coeff (weight V n) n x = x := by
  change (Finsupp.domLCongr (Equiv.addRight n) : (ℤ →₀ V) ≃ₗ[ℂ] _)
    (Finsupp.single 0 x) n = x
  rw [Finsupp.domLCongr_single]
  change Finsupp.single (0+n) x n = x
  simp

variable {R : Type u} [Ring R]

private abbrev freeOne (R : Type u) [Ring R] := ModuleCat.of R R

private lemma allDegrees (E : ModuleCat.{u} R ≌ Bal.{u}) (i : ℤ) :
    projector (E.functor.obj (freeOne R)) i ≠ nullMap _ _ := by
  intro hz
  let V := ModuleCat.of ℂ (ULift.{u} ℂ)
  let Y := weight V i
  have vanish (f : E.functor.obj (freeOne R) ⟶ Y) : f = nullMap _ _ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun (congrArg Subtype.val hz) x
    change coeff _ i x = 0 at h
    change f.val x = 0
    calc
      _ = coeff Y i (f.val x) := (pureCoeff V i _).symm
      _ = f.val (coeff _ i x) := (f.property i x).symm
      _ = 0 := by rw [h, map_zero]
  let D := E.inverse.obj Y
  have one (f g : freeOne R ⟶ D) : f = g := by
    apply E.functor.map_injective
    apply (cancel_mono (E.counitIso.app Y).hom).mp
    exact (vanish _).trans (vanish _).symm
  have trivial (x : D) : x = 0 := by
    have h := one (ModuleCat.ofHom (LinearMap.toSpanSingleton R D x)) 0
    have hx := congrArg (fun f : freeOne R ⟶ D => f.hom (1 : R)) h
    exact (LinearMap.toSpanSingleton_apply_one R D x).symm.trans hx
  have he : 𝟙 Y = nullMap Y Y := by
    apply E.inverse.map_injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (trivial _).trans (trivial _).symm
  have h := LinearMap.congr_fun (congrArg Subtype.val he) (ULift.up (1 : ℂ))
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg ULift.down h)

private def bounded (p : ℤ → (freeOne R ⟶ freeOne R)) : Submodule R R where
  carrier := {x | ∃ b : ℤ, ∀ j > b, (p j).hom x = 0}
  zero_mem' := ⟨0, fun j _ => map_zero (p j).hom⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨max a b, fun j hj => ?_⟩
    rw [map_add, ha j (lt_of_le_of_lt (le_max_left _ _) hj),
      hb j (lt_of_le_of_lt (le_max_right _ _) hj), add_zero]
  smul_mem' := by
    rintro r x ⟨b,hb⟩
    refine ⟨b, fun j hj => ?_⟩
    rw [map_smul, hb j hj, smul_zero]

private lemma mapsZero (E : ModuleCat.{u} R ≌ Bal.{u}) (X : ModuleCat.{u} R) :
    E.functor.map (0 : X ⟶ X) = nullMap _ _ := by
  let f : X ⟶ X := E.functor.preimage (nullMap _ _)
  have he : E.functor.map f = nullMap _ _ := E.functor.map_preimage _
  calc
    _ = E.functor.map (0 ≫ f) := by rw [zero_comp]
    _ = nullMap _ _ := by rw [Functor.map_comp, he]; exact Subtype.ext rfl

private lemma impossible (E : ModuleCat.{u} R ≌ Bal.{u}) : False := by
  let X := freeOne R
  let W := E.functor.obj X
  let p : ℤ → (X ⟶ X) := fun i => E.functor.preimage (projector W i)
  have coord (i : ℤ) : E.functor.map (p i) = projector W i := E.functor.map_preimage _
  have orth (i j : ℤ) (h : i < j) : p i ≫ p j = 0 := by
    apply E.functor.map_injective
    rw [Functor.map_comp, coord, coord, mapsZero]
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact (W.diagonal i j x).trans (if_neg h.ne)
  let S := bounded p
  let Q := ModuleCat.of R (R ⧸ S)
  let q : X ⟶ Q := ModuleCat.ofHom S.mkQ
  have kill (i : ℤ) : p i ≫ q = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine (Submodule.Quotient.mk_eq_zero S).mpr ?_
    exact ⟨i, fun j hj => congrArg (fun f : X ⟶ X => f.hom x) (orth i j hj)⟩
  have eq : q = 0 := by
    apply E.functor.map_injective
    apply joint
    intro i
    rw [← coord, ← Functor.map_comp, ← Functor.map_comp, kill, comp_zero]
  have h1 : (1 : R) ∈ S :=
    (Submodule.Quotient.mk_eq_zero S).mp (congrArg (fun f : X ⟶ Q => f.hom (1 : R)) eq)
  obtain ⟨b,hb⟩ := h1
  let j := b + 1
  have hj : (p j).hom (1 : R) = 0 := hb _ (lt_add_one b)
  have hp : p j = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := (p j).hom.map_smul (x : R) (1 : R)
    rw [hj, smul_zero] at hx
    simpa using hx
  exact allDegrees E j ((coord j).symm.trans (by rw [hp, mapsZero]))

end
end OMA.MO492568

theorem OMA.solution : type_of% @OMA.S_mo_492568.main := by
  rintro R _ ⟨E⟩
  exact OMA.MO492568.impossible E
