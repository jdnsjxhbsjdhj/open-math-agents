import OMAStatements.S_mo_279547
import Mathlib

open OMA.S_mo_279547

namespace OMA279547

lemma part1 (R : Type u) [CommRing R] :
    (∀ a b c : Rˣ, milnorSym R (a * b) c = milnorSym R a c + milnorSym R b c ∧
      milnorSym R a (b * c) = milnorSym R a b + milnorSym R a c) ∧
    (∀ a : Rˣ, milnorSym R 1 a = 0 ∧ milnorSym R a 1 = 0) ∧
    (∀ a b : Rˣ, (a : R) + (b : R) = 1 → milnorSym R a b = 0) ∧
    (∀ a : Rˣ, IsUnit (1 - (a : R)) → milnorSym R a (-a) = 0) ∧
    (∀ a b : Rˣ, IsUnit (1 - (a : R)) → IsUnit (1 - (b : R)) →
      IsUnit (1 - ((a * b : Rˣ) : R)) → milnorSym R a b = -milnorSym R b a) ∧
    (∀ (S : Type u) [Ring S] (f : Additive Rˣ →+ S),
      (∀ a b : Rˣ, (a : R) + (b : R) = 1 → f (Additive.ofMul a) * f (Additive.ofMul b) = 0) →
      ∃! Φ : MilnorK R →+* S, ∀ a : Rˣ, Φ (milnorGen R a) = f (Additive.ofMul a)) := by
  have hgen_mul : ∀ a b : Rˣ, milnorGen R (a * b) = milnorGen R a + milnorGen R b := fun a b => by
    unfold milnorGen
    rw [ofMul_mul, map_add, map_add]
  have hgen_one : milnorGen R 1 = 0 := by
    unfold milnorGen; rw [ofMul_one, map_zero, map_zero]
  have hgen_inv : ∀ a : Rˣ, milnorGen R a⁻¹ = -milnorGen R a := fun a =>
    eq_neg_of_add_eq_zero_left (by rw [← hgen_mul, inv_mul_cancel, hgen_one])
  have hbilin : ∀ a b c : Rˣ, milnorSym R (a * b) c = milnorSym R a c + milnorSym R b c ∧
      milnorSym R a (b * c) = milnorSym R a b + milnorSym R a c := fun a b c => by
    unfold milnorSym
    rw [hgen_mul, hgen_mul, add_mul, mul_add]; exact ⟨rfl, rfl⟩
  have hunit1 : ∀ a : Rˣ, milnorSym R 1 a = 0 ∧ milnorSym R a 1 = 0 := fun a => by
    unfold milnorSym; rw [hgen_one, zero_mul, mul_zero]; exact ⟨rfl, rfl⟩
  have hstein : ∀ a b : Rˣ, (a : R) + (b : R) = 1 → milnorSym R a b = 0 := fun a b hab => by
    unfold milnorSym milnorGen
    rw [← map_mul]
    have hq := RingQuot.mkRingHom_rel (r := SteinbergRel R) ⟨a, b, hab, rfl, rfl⟩
    rwa [map_zero] at hq
  have hanti : ∀ a : Rˣ, IsUnit (1 - (a : R)) → milnorSym R a (-a) = 0 := by
    intro a hu
    obtain ⟨u, hu_eq⟩ := hu
    have hv_eq : ((-a⁻¹ * u : Rˣ) : R) = 1 - ((a⁻¹ : Rˣ) : R) := by
      simp only [Units.val_mul, Units.val_neg, hu_eq]
      calc -((a⁻¹ : Rˣ) : R) * (1 - (a : R))
          = -((a⁻¹ : Rˣ) : R) + ((a⁻¹ : Rˣ) : R) * (a : R) := by ring
        _ = 1 - ((a⁻¹ : Rˣ) : R) := by rw [Units.inv_mul]; ring
    let v : Rˣ := -a⁻¹ * u
    have hna : (-a : Rˣ) = u * v⁻¹ := by
      apply Units.ext
      have hunit : (-a : Rˣ) = u * v⁻¹ := by
        simp only [v, mul_inv_rev, inv_neg, inv_inv]
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      exact congrArg Units.val hunit
    have h1 : milnorSym R a u = 0 := hstein a u (by rw [hu_eq]; ring)
    have h2 : milnorSym R a⁻¹ v = 0 := hstein a⁻¹ v (by rw [hv_eq]; ring)
    have hneg_mul : ∀ x y : MilnorK R, (-x) * y = -(x * y) := fun x y =>
      eq_neg_of_add_eq_zero_left (by rw [← add_mul, neg_add_cancel, zero_mul])
    have hmul_neg : ∀ x y : MilnorK R, x * (-y) = -(x * y) := fun x y =>
      eq_neg_of_add_eq_zero_left (by rw [← mul_add, neg_add_cancel, mul_zero])
    have h3 : milnorSym R a v = 0 := by
      have : milnorSym R a⁻¹ v = -milnorSym R a v := by
        unfold milnorSym; rw [hgen_inv]; exact hneg_mul _ _
      rw [this] at h2
      exact neg_eq_zero.mp h2
    calc milnorSym R a (-a)
        = milnorSym R a (u * v⁻¹) := by rw [hna]
      _ = milnorSym R a u + milnorSym R a v⁻¹ := (hbilin a u v⁻¹).2
      _ = 0 + (-milnorSym R a v) := by
          rw [h1]; congr 1
          unfold milnorSym; rw [hgen_inv]; exact hmul_neg _ _
      _ = 0 := by rw [h3, neg_zero, add_zero]
  have hskew : ∀ a b : Rˣ, IsUnit (1 - (a : R)) → IsUnit (1 - (b : R)) →
      IsUnit (1 - ((a * b : Rˣ) : R)) → milnorSym R a b = -milnorSym R b a := by
    intro a b ha hb hab
    have h0 := hanti (a * b) hab
    have hneg_ab : -(a * b : Rˣ) = (-a) * b := by apply Units.ext; simp
    have hneg_ab' : -(a * b : Rˣ) = a * (-b) := by apply Units.ext; simp
    have hexpand : milnorSym R (a * b) (-(a * b)) =
        milnorSym R a (-a) + milnorSym R a b + milnorSym R b a + milnorSym R b (-b) := by
      have ha1 : milnorGen R (-(a * b)) = milnorGen R (-a) + milnorGen R b := by
        rw [hneg_ab, hgen_mul]
      have hb1 : milnorGen R (-(a * b)) = milnorGen R a + milnorGen R (-b) := by
        rw [hneg_ab', hgen_mul]
      unfold milnorSym
      rw [hgen_mul, add_mul]
      have ht1 : milnorGen R a * milnorGen R (-(a * b)) = milnorGen R a * milnorGen R (-a) +
          milnorGen R a * milnorGen R b := by rw [ha1, mul_add]
      have ht2 : milnorGen R b * milnorGen R (-(a * b)) = milnorGen R b * milnorGen R a +
          milnorGen R b * milnorGen R (-b) := by rw [hb1, mul_add]
      rw [ht1, ht2]; abel
    rw [hexpand, hanti a ha, hanti b hb, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  refine ⟨hbilin, hunit1, hstein, hanti, hskew, fun S _ f hf => ?_⟩
  let g0 : TensorAlgebra ℤ (Additive Rˣ) →ₐ[ℤ] S :=
    TensorAlgebra.lift ℤ (f.toIntLinearMap)
  have hrel : ∀ x y, SteinbergRel R x y → g0 x = g0 y := by
    rintro x y ⟨a, b, hab, rfl, rfl⟩
    simp only [g0, map_mul, map_zero, TensorAlgebra.lift_ι_apply, AddMonoidHom.coe_toIntLinearMap]
    exact hf a b hab
  let Φalg : RingQuot (SteinbergRel R) →ₐ[ℤ] S :=
    RingQuot.liftAlgHom ℤ (s := SteinbergRel R) ⟨g0, fun _ _ h => hrel _ _ h⟩
  let Φ : MilnorK R →+* S := Φalg.toRingHom
  have hΦ_mk : ∀ x : TensorAlgebra ℤ (Additive Rˣ),
      Φ (RingQuot.mkRingHom (SteinbergRel R) x) = g0 x := fun x => by
    rw [← RingQuot.mkAlgHom_coe ℤ (SteinbergRel R)]
    exact RingQuot.liftAlgHom_mkAlgHom_apply ℤ g0 (fun _ _ h => hrel _ _ h) x
  refine ⟨Φ, fun a => ?_, fun Φ' hΦ' => ?_⟩
  · unfold milnorGen
    rw [hΦ_mk]
    simp [g0]
  · have hsub : (Φ'.comp (RingQuot.mkRingHom (SteinbergRel R))).toIntAlgHom = g0 := by
      apply TensorAlgebra.hom_ext
      apply LinearMap.ext; intro u
      change Φ' (RingQuot.mkRingHom (SteinbergRel R) (TensorAlgebra.ι ℤ u)) =
        g0 (TensorAlgebra.ι ℤ u)
      simp only [g0, TensorAlgebra.lift_ι_apply, AddMonoidHom.coe_toIntLinearMap]
      exact hΦ' (Additive.toMul u)
    have hΦsub : (Φ.comp (RingQuot.mkRingHom (SteinbergRel R))).toIntAlgHom = g0 := by
      apply TensorAlgebra.hom_ext
      apply LinearMap.ext; intro u
      change Φ (RingQuot.mkRingHom (SteinbergRel R) (TensorAlgebra.ι ℤ u)) =
        g0 (TensorAlgebra.ι ℤ u)
      exact hΦ_mk (TensorAlgebra.ι ℤ u)
    apply RingHom.ext; intro y
    obtain ⟨x, rfl⟩ := RingQuot.mkRingHom_surjective (SteinbergRel R) y
    exact congrArg (fun h : TensorAlgebra ℤ (Additive Rˣ) →ₐ[ℤ] S => h x) (hsub.trans hΦsub.symm)

lemma part2 (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Free A B] :
    (∀ b : Bˣ, (normUnits A B b : A) = LinearMap.det (Algebra.lmul A B (b : B))) ∧
    (∀ a : Aˣ, (normUnits A B (Units.map (algebraMap A B).toMonoidHom a) : A) =
      (a : A) ^ (Module.finrank A B)) ∧
    (∀ a : Aˣ, normUnits A A a = a) := by
  refine ⟨fun b => ?_, fun a => ?_, fun a => ?_⟩
  · exact Algebra.norm_apply A (b : B)
  · change Algebra.norm A (algebraMap A B (a : A)) = (a : A) ^ Module.finrank A B
    exact Algebra.norm_algebraMap (a : A)
  · rcases subsingleton_or_nontrivial A with _ | _
    · exact Subsingleton.elim _ _
    apply Units.ext
    change Algebra.norm A (a : A) = (a : A)
    rw [show (a : A) = algebraMap A A (a : A) from rfl, Algebra.norm_algebraMap,
      Module.finrank_self, pow_one]
    rfl

end OMA279547

theorem OMA.solution : type_of% @OMA.S_mo_279547.main :=
  ⟨OMA279547.part1, OMA279547.part2⟩
