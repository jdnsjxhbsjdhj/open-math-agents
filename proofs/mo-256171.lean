import OMAStatements.S_mo_256171
import Mathlib

namespace OMA_H_S
open OMA.S_mo_256171 Polynomial

lemma smoothCore {G : Type*} [Group G] [Finite G] {A B : Type*} [CommRing A] [CommRing B]
    (ρ : G →* (A ≃+* A)) (σ : G →* (B ≃+* B)) (f : A →+* B)
    (h : ∀ g a, f (ρ g a) = σ g (f a)) (hf : Function.Surjective f) (b : inv σ) :
    ∃ a : inv ρ, invMap ρ σ f h a = b ^ Nat.card G := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨a, ha⟩ := hf (b : B)
  refine ⟨⟨∏ g : G, ρ g a, fun g => ?_⟩, ?_⟩
  · rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun x => ?_)
    simp [map_mul]
  · apply Subtype.ext
    change f (∏ g : G, ρ g a) = (b : B) ^ Nat.card G
    rw [map_prod, Nat.card_eq_fintype_card]
    have : ∀ g : G, f (ρ g a) = b := fun g => by rw [h, ha]; exact b.2 g
    simp [this]

lemma surj {G : Type*} [Group G] [Finite G] {A B : Type*} [CommRing A] [CommRing B]
    (ρ : G →* (A ≃+* A)) (σ : G →* (B ≃+* B)) (f : A →+* B)
    (h : ∀ g a, f (ρ g a) = σ g (f a)) (hf : Function.Surjective f)
    (hu : IsUnit (Nat.card G : B)) : Function.Surjective (invMap ρ σ f h) := by
  classical
  have := Fintype.ofFinite G
  intro b
  obtain ⟨u, hu'⟩ := hu
  obtain ⟨a, ha⟩ := hf ((↑u⁻¹ : B) * b)
  refine ⟨⟨∑ g : G, ρ g a, fun g => ?_⟩, ?_⟩
  · rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun x => ?_)
    simp [map_mul]
  · apply Subtype.ext
    change f (∑ g : G, ρ g a) = (b : B)
    rw [map_sum]
    have hfix : ∀ g : G, σ g (↑u⁻¹ : B) = ↑u⁻¹ := by
      intro g
      have h1 : (u : B) * σ g (↑u⁻¹ : B) = 1 := by
        have : σ g (u : B) = u := by rw [hu', map_natCast]
        rw [← this, ← map_mul, Units.mul_inv, map_one]
      exact (Units.inv_eq_of_mul_eq_one_right h1).symm
    have : ∀ g : G, f (ρ g a) = (↑u⁻¹ : B) * b := fun g => by
      rw [h, ha, map_mul, hfix, b.2 g]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ← hu', ← mul_assoc, Units.mul_inv, one_mul]

lemma fu_of_surj {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Surjective f) :
    f.FormallyUnramified := by
  algebraize [f]
  change Algebra.FormallyUnramified R S
  exact Algebra.FormallyUnramified.of_surjective (Algebra.ofId R S) hf

lemma notFU {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (ψ : S →+* T)
    (D : S →+ T) (hm : ∀ x y, D (x * y) = ψ x * D y + ψ y * D x)
    (h0 : ∀ r, D (f r) = 0) (s : S) (hs : D s ≠ 0) : ¬ f.FormallyUnramified := by
  intro hfu
  algebraize [f]
  have hfu' : Algebra.FormallyUnramified R S := hfu
  letI : Algebra S T := ψ.toAlgebra
  letI : Algebra R T := (ψ.comp f).toAlgebra
  haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let L : S →ₗ[R] T :=
    { toFun := D
      map_add' := map_add D
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        change D (f r * x) = ψ (f r) * D x
        rw [hm, h0, mul_zero, add_zero] }
  let d : Derivation R S T := Derivation.mk' L (fun a b => hm a b)
  have e := Derivation.liftKaehlerDifferential_comp_D d s
  have z : KaehlerDifferential.D R S s = 0 := Subsingleton.elim _ _
  rw [z, map_zero] at e
  exact hs e.symm

end OMA_H_S

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_256171.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ A B _ _ ρ σ f h hf
    refine ⟨fun hu => ?_, OMA_H_S.smoothCore ρ σ f h hf⟩
    have := OMA_H_S.surj ρ σ f h hf hu
    exact ⟨this, OMA_H_S.fu_of_surj _ this⟩
  · intro p _ k _ _
    have hp : p.Prime := Fact.out
    let ρ : Multiplicative (ZMod p) →* (MvPolynomial (ZMod p) k ≃+* MvPolynomial (ZMod p) k) :=
      { toFun := fun g => (MvPolynomial.renameEquiv k (Equiv.addLeft g.toAdd)).toRingEquiv
        map_one' := by
          refine RingEquiv.ext (fun a => ?_)
          change MvPolynomial.rename (Equiv.addLeft (0 : ZMod p)) a = a
          have : (Equiv.addLeft (0 : ZMod p) : ZMod p → ZMod p) = id := by
            funext i; simp
          rw [this, MvPolynomial.rename_id]; rfl
        map_mul' := fun g g' => by
          refine RingEquiv.ext (fun a => ?_)
          change MvPolynomial.rename (Equiv.addLeft (g.toAdd + g'.toAdd)) a =
            MvPolynomial.rename (Equiv.addLeft g.toAdd) (MvPolynomial.rename (Equiv.addLeft g'.toAdd) a)
          rw [MvPolynomial.rename_rename]
          congr 2
          funext i; simp [add_assoc] }
    let f : MvPolynomial (ZMod p) k →+* k[X] :=
      (MvPolynomial.aeval (fun _ : ZMod p => (X : k[X]))).toRingHom
    have hX : ∀ i, f (MvPolynomial.X i) = X := fun i => by simp [f]
    have hC : ∀ c, f (MvPolynomial.C c) = C c := fun c => by simp [f]
    have h : ∀ g a, f (ρ g a) = (1 : Multiplicative (ZMod p) →* (k[X] ≃+* k[X])) g (f a) := by
      intro g a
      change MvPolynomial.aeval (fun _ : ZMod p => (X : k[X]))
        (MvPolynomial.rename (Equiv.addLeft g.toAdd) a) = f a
      rw [MvPolynomial.aeval_rename]
      rfl
    have hder : ∀ a : MvPolynomial (ZMod p) k, derivative (f a) =
        ∑ i : ZMod p, f (MvPolynomial.pderiv i a) := by
      intro a
      induction a using MvPolynomial.induction_on with
      | C c => simp [hC]
      | add a b ha hb => simp [ha, hb, Finset.sum_add_distrib]
      | mul_X a n ha =>
        simp only [map_mul, derivative_mul, ha, hX, derivative_X, mul_one,
          MvPolynomial.pderiv_mul, map_add, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        rw [Finset.sum_eq_single n]
        · simp
        · intro i _ hi
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hi)]
          simp
        · simp
    have hsurj : Function.Surjective f := by
      intro q
      refine ⟨Polynomial.aeval (MvPolynomial.X 0) q, ?_⟩
      change MvPolynomial.aeval (fun _ : ZMod p => (X : k[X])) (Polynomial.aeval (MvPolynomial.X 0) q) = q
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.aeval_X_left_apply]
    refine ⟨ρ, f, h, ?_, ?_, hX, hC, hsurj, ?_⟩
    · intro g i
      change MvPolynomial.rename _ (MvPolynomial.X i) = _
      simp
    · intro g c
      change MvPolynomial.rename _ (MvPolynomial.C c) = _
      simp
    · refine OMA_H_S.notFU _ (OMA.S_mo_256171.inv
          (1 : Multiplicative (ZMod p) →* (k[X] ≃+* k[X]))).subtype
        ((derivative : k[X] →ₗ[k] k[X]).toAddMonoidHom.comp
          (OMA.S_mo_256171.inv (1 : Multiplicative (ZMod p) →* (k[X] ≃+* k[X]))).subtype.toAddMonoidHom)
        ?_ ?_ ⟨X, fun _ => rfl⟩ ?_
      · intro x y
        change derivative ((x : k[X]) * (y : k[X])) =
          (x : k[X]) * derivative (y : k[X]) + (y : k[X]) * derivative (x : k[X])
        rw [derivative_mul]; ring
      · intro a
        change derivative (f a.1) = 0
        have key : ∀ i : ZMod p, f (MvPolynomial.pderiv i a.1) = f (MvPolynomial.pderiv 0 a.1) := by
          intro i
          have ha : MvPolynomial.rename (Equiv.addLeft i) a.1 = a.1 := a.2 (Multiplicative.ofAdd i)
          have e := MvPolynomial.pderiv_rename (Equiv.addLeft i).injective 0 a.1
          rw [ha] at e
          have e0 : (Equiv.addLeft i) 0 = i := by simp
          rw [e0] at e
          rw [e]
          exact h (Multiplicative.ofAdd i) _
        rw [hder, Finset.sum_congr rfl (fun i _ => key i), Finset.sum_const, Finset.card_univ,
          ZMod.card, nsmul_eq_mul, ← map_natCast (C : k →+* k[X]), CharP.cast_eq_zero, map_zero,
          zero_mul]
      · change derivative (X : k[X]) ≠ 0
        simp
  · intro k _ h2
    let τ : k[X] ≃ₐ[k] k[X] := algEquivOfCompEqX (-X) (-X) (by simp) (by simp)
    have hτX : τ X = -X := by
      change aeval (-X : k[X]) X = -X
      simp
    have hττ : ∀ a, τ (τ a) = a := by
      have : (τ.toAlgHom.comp τ.toAlgHom) = AlgHom.id k k[X] := by
        apply Polynomial.algHom_ext
        change τ (τ X) = X
        rw [hτX, map_neg, hτX, neg_neg]
      exact fun a => AlgHom.congr_fun this a
    let r : ℤˣ →* (k[X] ≃+* k[X]) :=
      { toFun := fun g => if g = 1 then RingEquiv.refl _ else τ.toRingEquiv
        map_one' := by simp; rfl
        map_mul' := fun g g' => by
          rcases Int.units_eq_one_or g with rfl | rfl <;>
            rcases Int.units_eq_one_or g' with rfl | rfl
          all_goals refine RingEquiv.ext (fun a => ?_)
          all_goals simp [show (-1 : ℤˣ) ≠ 1 by decide, RingAut.mul_apply, hττ] }
    have hr : r (-1) = τ.toRingEquiv := by simp [r, show (-1 : ℤˣ) ≠ 1 by decide]
    let σ : ℤˣ →* ((ℤˣ → k[X]) ≃+* (ℤˣ → k[X])) :=
      { toFun := fun g =>
          { toFun := fun F u => r g (F (g * u))
            invFun := fun F u => r g⁻¹ (F (g⁻¹ * u))
            left_inv := fun F => by
              funext u
              change r g⁻¹ (r g (F (g * (g⁻¹ * u)))) = F u
              rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, mul_inv_cancel_left]; rfl
            right_inv := fun F => by
              funext u
              change r g (r g⁻¹ (F (g⁻¹ * (g * u)))) = F u
              rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, inv_mul_cancel_left]; rfl
            map_mul' := fun a b => by funext u; simp
            map_add' := fun a b => by funext u; simp }
        map_one' := by
          refine RingEquiv.ext (fun F => ?_)
          funext u
          change r 1 (F (1 * u)) = F u
          rw [map_one, one_mul]; rfl
        map_mul' := fun g g' => by
          refine RingEquiv.ext (fun F => ?_)
          funext u
          change r (g * g') (F (g * g' * u)) = r g (r g' (F (g' * (g * u))))
          rw [map_mul, mul_comm g g', mul_assoc]; rfl }
    let f : k[X] →+* (ℤˣ → k[X]) := algebraMap k[X] (ℤˣ → k[X])
    have h : ∀ g a, f (r g a) = σ g (f a) := fun g a => rfl
    refine ⟨r, σ, f, h, ?_, ?_, fun _ _ => rfl, ?_, ?_⟩
    · rw [hr]; exact hτX
    · intro g c
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [map_one]; rfl
      · rw [hr]; exact τ.commutes c
    · change (algebraMap k[X] (ℤˣ → k[X])).Etale
      rw [RingHom.etale_algebraMap]
      infer_instance
    · let ev : OMA.S_mo_256171.inv σ →+* k[X] :=
        (Pi.evalRingHom (fun _ : ℤˣ => k[X]) 1).comp (OMA.S_mo_256171.inv σ).subtype
      let F0 : ℤˣ → k[X] := fun u => r u X
      have hF0 : F0 ∈ OMA.S_mo_256171.inv σ := by
        intro g
        funext u
        change r g (r (g * u) X) = r u X
        rw [← RingAut.mul_apply, ← map_mul, ← mul_assoc, Int.units_mul_self, one_mul]
      refine OMA_H_S.notFU _ ((evalRingHom (0 : k)).comp ev)
        ((evalRingHom (0 : k)).toAddMonoidHom.comp
          ((derivative : k[X] →ₗ[k] k[X]).toAddMonoidHom.comp ev.toAddMonoidHom))
        ?_ ?_ ⟨F0, hF0⟩ ?_
      · intro x y
        change (derivative (ev (x * y))).eval 0 = (ev x).eval 0 * (derivative (ev y)).eval 0
          + (ev y).eval 0 * (derivative (ev x)).eval 0
        rw [map_mul, derivative_mul, eval_add, eval_mul, eval_mul]; ring
      · intro a
        change (derivative (a.1 : k[X])).eval 0 = 0
        have ha : τ a.1 = a.1 := by
          have := a.2 (-1)
          rw [hr] at this
          exact this
        have hc : (a.1 : k[X]).comp (-X) = a.1 := by
          rw [comp_eq_aeval]; exact ha
        have e := congrArg (fun q : k[X] => (derivative q).eval 0) hc
        simp [derivative_comp] at e
        have : (2 : k) * (derivative (a.1 : k[X])).eval 0 = 0 := by linear_combination -e
        exact (mul_eq_zero.1 this).resolve_left h2
      · change (derivative (r 1 X)).eval 0 ≠ 0
        rw [map_one]
        change (derivative (X : k[X])).eval 0 ≠ 0
        simp
