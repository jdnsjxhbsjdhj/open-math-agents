import OMAStatements.S_mo_441758
import Mathlib.Algebra.Algebra.Prod

-- Credit: @pankajarm

open OMA.S_mo_441758 Polynomial

namespace OMA.P_mo_441758

theorem annihilate {A : Type} [CommRing A] (n : Nat) (D : A → A)
    (h : orderLE n D) (hz : D 0 = 0) (a x : A) (hx : a * x = 0) :
    a ^ (n + 1) * D x = 0 := by
  induction n generalizing D with
  | zero =>
    rw [pow_one, ← h a x, hx, hz]
  | succ n ih =>
    have hc := ih (fun t => D (a * t) - a * D t) (h a)
      (by simp [hz])
    rw [hx, hz, zero_sub, mul_neg, ← mul_assoc, ← pow_succ] at hc
    exact neg_eq_zero.mp hc

theorem preserve {A B : Type} [CommRing A] [CommRing B] [IsDomain B]
    (p : A →+* B) (a : A) (ha : p a ≠ 0)
    (hk : ∀ x, p x = 0 → a * x = 0) (n : Nat) (D : A → A)
    (h : orderLE n D) (hz : D 0 = 0) (x : A) (hx : p x = 0) :
    p (D x) = 0 := by
  have he := congrArg p (annihilate n D h hz a x (hk x hx))
  rw [map_mul, map_pow, map_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ha)

theorem pushOrder {A B : Type} [CommRing A] [CommRing B]
    (p : A →+* B) (hp : Function.Surjective p) (n : Nat)
    (D : A → A) (L : B → B) (h : ∀ x, p (D x) = L (p x))
    (ho : orderLE n D) : orderLE n L := by
  induction n generalizing D L with
  | zero =>
    intro a x
    obtain ⟨a, rfl⟩ := hp a
    obtain ⟨x, rfl⟩ := hp x
    simpa only [map_mul, h] using congrArg p (ho a x)
  | succ n ih =>
    intro a
    obtain ⟨a, rfl⟩ := hp a
    exact ih _ _ (fun x => by rw [map_sub, map_mul, h, h, map_mul]) (ho a)

theorem pullOrder {A B : Type} [CommRing A] [CommRing B]
    (p q : A →+* B) (hj : ∀ {x y}, p x = p y → q x = q y → x = y)
    (n : Nat) (D : A → A) (L R : B → B)
    (hl : ∀ x, p (D x) = L (p x)) (hr : ∀ x, q (D x) = R (q x))
    (hL : orderLE n L) (hR : orderLE n R) : orderLE n D := by
  induction n generalizing D L R with
  | zero =>
    intro a x
    apply hj
    · rw [map_mul, hl, hl, map_mul, hL]
    · rw [map_mul, hr, hr, map_mul, hR]
  | succ n ih =>
    intro a
    exact ih _ _ _ (fun x => by rw [map_sub, map_mul, hl, hl, map_mul])
      (fun x => by rw [map_sub, map_mul, hr, hr, map_mul]) (hL (p a)) (hR (q a))

variable (K : Type) [Field K]

noncomputable def projL : node K →ₐ[K] K[X] := (AlgHom.fst K K[X] K[X]).comp (node K).val

noncomputable def projR : node K →ₐ[K] K[X] := (AlgHom.snd K K[X] K[X]).comp (node K).val

theorem joint {x y : node K} (hl : projL K x = projL K y)
    (hr : projR K x = projR K y) : x = y :=
  Subtype.ext (Prod.ext hl hr)

noncomputable def diagonal : K[X] →ₗ[K] node K where
  toFun x := ⟨(x, x), rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def axisL : node K :=
  ⟨(X, 0), by change (X : K[X]).coeff 0 = (0 : K[X]).coeff 0; simp⟩

noncomputable def axisR : node K :=
  ⟨(0, X), by change (0 : K[X]).coeff 0 = (X : K[X]).coeff 0; simp⟩

theorem killL (x : node K) (h : projL K x = 0) : axisL K * x = 0 := by
  apply joint K
  · rw [map_mul, h, mul_zero, map_zero]
  · change (0 : K[X]) * right K x = 0
    exact zero_mul _

theorem killR (x : node K) (h : projR K x = 0) : axisR K * x = 0 := by
  apply joint K
  · change (0 : K[X]) * left K x = 0
    exact zero_mul _
  · rw [map_mul, h, mul_zero, map_zero]

theorem factor (p : node K →ₐ[K] K[X]) (hp : ∀ x, p (diagonal K x) = x)
    (D : node K →ₗ[K] node K) (hk : ∀ x, p x = 0 → p (D x) = 0)
    (x : node K) : p (D x) = p (D (diagonal K (p x))) := by
  have h : p (x - diagonal K (p x)) = 0 := by rw [map_sub, hp, sub_self]
  have he := hk _ h
  rwa [map_sub, map_sub, sub_eq_zero] at he

end OMA.P_mo_441758

open OMA.P_mo_441758

theorem OMA.solution : type_of% @OMA.S_mo_441758.main := by
  intro K _ n
  constructor
  · intro D hD
    let L := (projL K).toLinearMap.comp (D.comp (diagonal K))
    let R := (projR K).toLinearMap.comp (D.comp (diagonal K))
    have hL : ∀ x, projL K (D x) = L (projL K x) :=
      factor K _ (fun _ => rfl) D
        (preserve (projL K).toRingHom (axisL K) X_ne_zero (killL K) n D hD (map_zero D))
    have hR : ∀ x, projR K (D x) = R (projR K x) :=
      factor K _ (fun _ => rfl) D
        (preserve (projR K).toRingHom (axisR K) X_ne_zero (killR K) n D hD (map_zero D))
    refine ⟨L, R, fun x => ⟨hL x, hR x⟩, ?_, ?_, ?_⟩
    · exact pushOrder (projL K).toRingHom (fun x => ⟨diagonal K x, rfl⟩) n D L hL hD
    · exact pushOrder (projR K).toRingHom (fun x => ⟨diagonal K x, rfl⟩) n D R hR hD
    · intro x y h
      let z : node K := ⟨(x, y), h⟩
      have hz : (projL K (D z)).coeff 0 = (projR K (D z)).coeff 0 := (D z).property
      rw [hL, hR] at hz
      exact hz
  · intro L R hL hR hc
    let D : node K →ₗ[K] node K :=
      { toFun := fun x => ⟨(L (left K x), R (right K x)), hc _ _ x.property⟩
        map_add' := fun x y =>
          joint K (by change L (left K x + left K y) = _; exact map_add L _ _)
            (by change R (right K x + right K y) = _; exact map_add R _ _)
        map_smul' := fun c x =>
          joint K (by change L (c • left K x) = _; exact map_smul L _ _)
            (by change R (c • right K x) = _; exact map_smul R _ _) }
    refine ⟨D, ⟨fun _ => ⟨rfl, rfl⟩, ?_⟩, ?_⟩
    · exact pullOrder (projL K).toRingHom (projR K).toRingHom (joint K) n D L R
        (fun _ => rfl) (fun _ => rfl) hL hR
    · intro E hE
      apply LinearMap.ext
      intro x
      exact joint K (hE.1 x).1 (hE.1 x).2
