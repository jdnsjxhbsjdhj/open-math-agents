import OMAReductions.R_oeis_a371512_R1_H2_R1

import Mathlib

/-! Lean-checked certificates for A371512 prime witnesses.

The generic certificate verifier is reused from the merged companion proof
`proofs/oeis-a113889.R1.H1.R1.H2.lean`. -/

/-
Portions adapted from HexECPP and HexECPPTheory.
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0.
Authors of the original proofs: Kim Morrison and contributors.
-/

namespace Hex.ECPP

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n



/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)



/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne



/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




end Hex.ECPP

open WeierstrassCurve
open Hex.ECPP (shortCurve)

namespace FastJacobian

noncomputable section

abbrev Raw (n : ℕ) := Fin 3 → ZMod n
abbrev Curve (n a b : ℕ) := (shortCurve n a b).toJacobian

def good {n : ℕ} (v : ZMod n) : Bool := v.val.gcd n == 1

def dx {n : ℕ} (P Q : Raw n) : ZMod n := P 0 * Q 2 ^ 2 - Q 0 * P 2 ^ 2
def dy {n : ℕ} (P Q : Raw n) : ZMod n := P 1 * Q 2 ^ 3 - Q 1 * P 2 ^ 3

def forceNat (n : ℕ) (next : ℕ → α) : α :=
  match n with
  | 0 => next 0
  | k+1 => next (k+1)

theorem forceNat_eq (n : ℕ) (next : ℕ → α) : forceNat n next = next n := by
  cases n <;> rfl

def freeze {n : ℕ} (P : Raw n) : Option (Option (Raw n)) :=
  forceNat (P 0).val fun x =>
    forceNat (P 1).val fun y =>
      forceNat (P 2).val fun z =>
        some (some ![(x : ZMod n), (y : ZMod n), (z : ZMod n)])

theorem freeze_eq {n : ℕ} [NeZero n] (P : Raw n) : freeze P = some (some P) := by
  simp only [freeze, forceNat_eq, ZMod.natCast_zmod_val, Option.some.injEq]
  funext i
  fin_cases i <;> rfl

def finish {n : ℕ} (P : Raw n) : Option (Option (Raw n)) :=
  if P 2 = 0 then some none
  else if good (P 2) then freeze P
  else none

def liftRaw {n : ℕ} (P : Raw n) : Fin 3 → ℤ := fun i => (P i).val

def reduceRaw (n : ℕ) (P : Fin 3 → ℤ) : Raw n := fun i => (P i : ZMod n)

theorem reduce_lift {n : ℕ} [NeZero n] (P : Raw n) : reduceRaw n (liftRaw P) = P := by
  funext i
  simp [reduceRaw, liftRaw]

def dblFormula {R : Type*} [CommRing R] (a : R) (P : Fin 3 → R) : Fin 3 → R :=
  let t := 2 * P 1
  let u := 3 * P 0 ^ 2 + a * P 2 ^ 4
  let x := u ^ 2 - 2 * P 0 * t ^ 2
  ![x, u * (P 0 * t ^ 2 - x) - P 1 * t ^ 3, P 2 * t]

def double (n a : ℕ) (P : Raw n) : Raw n := reduceRaw n (dblFormula (a : ℤ) (liftRaw P))

theorem double_eq (n a b : ℕ) [NeZero n] (P : Raw n) :
    double n a P = (Curve n a b).dblXYZ P := by
  have h : double n a P = dblFormula (a : ZMod n) (reduceRaw n (liftRaw P)) := by
    funext i
    fin_cases i <;> simp [double, dblFormula, reduceRaw, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [h, reduce_lift]
  funext i
  fin_cases i <;> simp [dblFormula, Jacobian.dblXYZ, Jacobian.dblY, Jacobian.negDblY,
    Jacobian.dblX, Jacobian.dblZ, Jacobian.dblU_eq, Jacobian.negY, Jacobian.negY_eq,
    shortCurve] <;> ring

def integerCurve (a b : ℕ) : WeierstrassCurve.Jacobian ℤ :=
  (⟨0, 0, 0, (a : ℤ), (b : ℤ)⟩ : WeierstrassCurve ℤ).toJacobian

def other (n a b : ℕ) (P Q : Raw n) : Raw n :=
  reduceRaw n ((integerCurve a b).addXYZ (liftRaw P) (liftRaw Q))

theorem other_eq (n a b : ℕ) [NeZero n] (P Q : Raw n) :
    other n a b P Q = (Curve n a b).addXYZ P Q := by
  have hmap : (integerCurve a b).map (Int.castRingHom (ZMod n)) = Curve n a b := by
    change (⟨0, 0, 0, (a : ℤ), (b : ℤ)⟩ : WeierstrassCurve ℤ).map _ = shortCurve n a b
    simp [WeierstrassCurve.map, shortCurve]
  have h := Jacobian.map_addXYZ (W' := integerCurve a b) (Int.castRingHom (ZMod n)) (liftRaw P) (liftRaw Q)
  change ((integerCurve a b).map (Int.castRingHom (ZMod n))).addXYZ
    (reduceRaw n (liftRaw P)) (reduceRaw n (liftRaw Q)) = other n a b P Q at h
  rw [hmap, reduce_lift, reduce_lift] at h
  exact h.symm

def add (n a b : ℕ) (P Q : Option (Raw n)) : Option (Option (Raw n)) :=
  match P, Q with
  | none, Q => some Q
  | P, none => some P
  | some P, some Q =>
    if dx P Q = 0 ∧ dy P Q = 0 then finish (double n a P)
    else if good (dx P Q) || good (dy P Q) then finish (other n a b P Q)
    else none

def replay (n a b q : ℕ) (Q : Raw n) :
    ℕ → Option (Raw n) → Option (Option (Raw n))
  | 0, R => some R
  | k+1, R => do
    let D ← add n a b R R
    let S ← if q.testBit k then add n a b D (some Q) else some D
    replay n a b q Q k S

def reachesInfinity (n a b q x y : ℕ) : Bool :=
  match replay n a b q ![(x : ZMod n), (y : ZMod n), 1] (q.log2+1) none with
  | some none => true
  | _ => false

end

end FastJacobian

open WeierstrassCurve
open scoped WeierstrassCurve.Jacobian
open Hex.ECPP (shortCurve)

namespace FastJacobian

noncomputable section

def reduce {n p : ℕ} (h : p ∣ n) (P : Raw n) : Raw p :=
  ZMod.castHom h (ZMod p) ∘ P

theorem good_ne_zero {n p : ℕ} [NeZero n] [Fact p.Prime]
    (h : p ∣ n) (v : ZMod n) (hv : good v = true) : ZMod.castHom h (ZMod p) v ≠ 0 := by
  intro hz
  have hcast : ZMod.castHom h (ZMod p) v = (v.val : ZMod p) := by
    calc
      _ = (ZMod.castHom h (ZMod p)) (v.val : ZMod n) :=
        congrArg _ (ZMod.natCast_zmod_val v).symm
      _ = _ := map_natCast _ _
  rw [hcast, ZMod.natCast_eq_zero_iff] at hz
  have hd := Nat.dvd_gcd hz h
  simp only [good, beq_iff_eq] at hv
  rw [hv] at hd
  exact (Fact.out : p.Prime).not_dvd_one hd

theorem curve_map {n p : ℕ} (h : p ∣ n) (a b : ℕ) :
    (Curve n a b).map (ZMod.castHom h (ZMod p)) = Curve p a b := by
  change (shortCurve n a b).map (ZMod.castHom h (ZMod p)) = shortCurve p a b
  simp [shortCurve, WeierstrassCurve.map]

def Represents {n p : ℕ} [Fact p.Prime] (h : p ∣ n) (a b : ℕ)
    (P : Option (Raw n)) (V : (Curve p a b).toAffine.Point) : Prop :=
  match P with
  | none => V = 0
  | some P => reduce h P 2 ≠ 0 ∧ (Curve p a b).Nonsingular (reduce h P) ∧
      (Jacobian.Point.toAffine (Curve p a b) (reduce h P)) = V

theorem finish_rep {n p a b : ℕ} [NeZero n] [Fact p.Prime]
    (hp : p ∣ n) (P : Raw n) (hP : (Curve p a b).Nonsingular (reduce hp P))
    {R : Option (Raw n)} (h : finish P = some R) :
    Represents hp a b R ((Jacobian.Point.toAffine (Curve p a b) (reduce hp P))) := by
  unfold finish at h
  split at h
  · next hz =>
    cases h
    exact Jacobian.Point.toAffine_of_Z_eq_zero (by simp [reduce, hz])
  · split at h
    · next hgood =>
      rw [freeze_eq] at h
      cases h
      exact ⟨good_ne_zero hp _ hgood, hP, rfl⟩
    · contradiction

theorem add_rep {n p a b : ℕ} [NeZero n] [Fact p.Prime]
    (hp : p ∣ n) {P Q R : Option (Raw n)} {U V : (Curve p a b).toAffine.Point}
    (hP : Represents hp a b P U) (hQ : Represents hp a b Q V) (h : add n a b P Q = some R) :
    Represents hp a b R (U + V) := by
  classical
  cases P with
  | none =>
    change U = 0 at hP
    subst U
    simp [add] at h
    subst R
    simpa using hQ
  | some P =>
    cases Q with
    | none =>
      change V = 0 at hQ
      subst V
      simp [add] at h
      subst R
      simpa using hP
    | some Q =>
      obtain ⟨hPz, hPn, rfl⟩ := hP
      obtain ⟨hQz, hQn, rfl⟩ := hQ
      let W := Curve p a b
      have hx : ZMod.castHom hp (ZMod p) (dx P Q) =
          reduce hp P 0 * reduce hp Q 2 ^ 2 - reduce hp Q 0 * reduce hp P 2 ^ 2 := by
        simp only [dx, reduce, Function.comp_apply, map_sub, map_mul, map_pow]
      have hy : ZMod.castHom hp (ZMod p) (dy P Q) =
          reduce hp P 1 * reduce hp Q 2 ^ 3 - reduce hp Q 1 * reduce hp P 2 ^ 3 := by
        simp only [dy, reduce, Function.comp_apply, map_sub, map_mul, map_pow]
      have hadd := Jacobian.Point.toAffine_add hPn hQn
      have hnon := Jacobian.nonsingular_add hPn hQn
      simp only [add] at h
      split at h
      · next he =>
        rw [double_eq n a b] at h
        have hxx : reduce hp P 0 * reduce hp Q 2 ^ 2 =
            reduce hp Q 0 * reduce hp P 2 ^ 2 := by
          rw [← sub_eq_zero, ← hx, he.1, map_zero]
        have hyy : reduce hp P 1 * reduce hp Q 2 ^ 3 =
            reduce hp Q 1 * reduce hp P 2 ^ 3 := by
          rw [← sub_eq_zero, ← hy, he.2, map_zero]
        have heq := Jacobian.equiv_of_X_eq_of_Y_eq hPz hQz hxx hyy
        have hmap : (Curve p a b).add (reduce hp P) (reduce hp Q) =
            reduce hp ((Curve n a b).dblXYZ P) := by
          rw [Jacobian.add_of_equiv heq, ← curve_map hp a b]
          exact Jacobian.map_dblXYZ _ _
        rw [hmap] at hadd hnon
        rw [← hadd]
        exact finish_rep hp _ hnon h
      · split at h
        · next he =>
          rw [other_eq n a b] at h
          have hneq : ¬ reduce hp P ≈ reduce hp Q := by
            simp only [Bool.or_eq_true] at he
            rcases he with hxg | hyg
            · apply Jacobian.not_equiv_of_X_ne
              exact sub_ne_zero.mp (hx ▸ good_ne_zero hp _ hxg)
            · apply Jacobian.not_equiv_of_Y_ne
              exact sub_ne_zero.mp (hy ▸ good_ne_zero hp _ hyg)
          have hmap : (Curve p a b).add (reduce hp P) (reduce hp Q) =
              reduce hp ((Curve n a b).addXYZ P Q) := by
            rw [Jacobian.add_of_not_equiv hneq, ← curve_map hp a b]
            exact Jacobian.map_addXYZ _ _ _
          rw [hmap] at hadd hnon
          rw [← hadd]
          exact finish_rep hp _ hnon h
        · contradiction

private theorem fiber_card (p a b : ℕ) [Fact p.Prime] (x : ZMod p) :
    letI := Fintype.ofFinite {y : ZMod p // (shortCurve p a b).toAffine.Equation x y}
    Fintype.card {y : ZMod p // (shortCurve p a b).toAffine.Equation x y} ≤ 2 := by
  classical
  let S := {y : ZMod p // (shortCurve p a b).toAffine.Equation x y}
  by_cases h : Nonempty S
  · letI := h
    let z : S := Classical.choice h
    let f (y : S) : Bool := decide (y = z)
    have hf : Function.Injective f := by
      intro u v huv
      have hz (y : S) : y.val = z.val ∨ y.val = -z.val := by
        have he := y.property
        have hze := z.property
        rw [Affine.equation_iff] at he hze
        simp [shortCurve] at he hze
        have hsq : y.val ^ 2 = z.val ^ 2 := he.trans hze.symm
        have hprod : (y.val - z.val) * (y.val + z.val) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp hprod with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      by_cases hu : u = z
      · have hv : v = z := by simpa [f, hu] using huv.symm
        exact hu.trans hv.symm
      · have hv : v ≠ z := by simpa [f, hu] using huv.symm
        apply Subtype.ext
        rcases hz u with e | e
        · exact (hu (Subtype.ext e)).elim
        · rcases hz v with d | d
          · exact (hv (Subtype.ext d)).elim
          · exact e.trans d.symm
    simpa using @Fintype.card_le_of_injective S Bool (Fintype.ofFinite S) _ f hf
  · letI : IsEmpty S := not_nonempty_iff.mp h
    simp [S, Fintype.card_of_isEmpty]

private theorem card_bound (p a b : ℕ) [Fact p.Prime]
    [(shortCurve p a b).toAffine.IsElliptic] [Fintype (shortCurve p a b).toAffine.Point] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let W := (shortCurve p a b).toAffine
  let S := Σ x : ZMod p, {y : ZMod p // W.Equation x y}
  let e : W.Point ≃ Option S := W.pointEquiv.trans
    (Equiv.optionCongr
      { toFun := fun xy => ⟨xy.val.1, xy.val.2, xy.property⟩
        invFun := fun xy => ⟨(xy.1, xy.2.val), xy.2.property⟩
        left_inv := by rintro ⟨⟨x,y⟩, h⟩; rfl
        right_inv := by rintro ⟨x,y,h⟩; rfl })
  letI (x : ZMod p) := Fintype.ofFinite {y : ZMod p // W.Equation x y}
  rw [Fintype.card_congr e, Fintype.card_option, Fintype.card_sigma]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => fiber_card p a b x)
  simpa [W, ZMod.card, mul_comm] using Nat.succ_le_succ hsum



theorem replay_rep {n p a b q : ℕ} [NeZero n] [Fact p.Prime]
    (hp : p ∣ n) (Q : Raw n) (V : (Curve p a b).toAffine.Point)
    (hQ : Represents hp a b (some Q) V) :
    ∀ (k : ℕ) {R S : Option (Raw n)} (U : (Curve p a b).toAffine.Point),
      Represents hp a b R U → replay n a b q Q k R = some S →
      Represents hp a b S ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, U, hR, h => by
      simp only [replay, Option.some.injEq] at h
      subst S
      simpa [Nat.mod_one] using hR
  | k+1, R, S, U, hR, h => by
      cases hD : add n a b R R with
      | none => simp [replay, hD] at h
      | some D =>
        have hDrep := add_rep hp hR hR hD
        cases hbit : q.testBit k with
        | false =>
          have hrec : replay n a b q Q k D = some S := by
            simpa [replay, hD, hbit] using h
          have hrecRep := replay_rep hp Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [Hex.ECPP.bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : add n a b D (some Q) with
          | none => simp [replay, hD, hbit, hT] at h
          | some T =>
            have hrec : replay n a b q Q k T = some S := by
              simpa [replay, hD, hbit, hT] using h
            have hTrep := add_rep hp hDrep hQ hT
            have hrecRep := replay_rep hp Q V hQ k ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [Hex.ECPP.bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

open Hex.ECPP (onCurve onCurve_reduced shortCurve_elliptic
  prime_divisor_gt_three prime_order_le_card)

def check (n a b x y d q : ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y &&
  ((4 * a * a * a + 27 * b * b) * d % n == 1) &&
  (4 * n < (q-1)^2) &&
  reachesInfinity n a b q x y

theorem checkPrime {n q a b x y d : ℕ} (hq : q.Prime)
    (h : check n a b x y d q = true) : n.Prime := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn3,hmod⟩,hcurve⟩,hdisc⟩,hsize⟩,hreplay⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hpPrime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hp : p ∣ n := Nat.minFac_dvd n
  have hpSq : p * p ≤ n := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  letI : NeZero n := ⟨by omega⟩
  letI : Fact p.Prime := ⟨hpPrime⟩
  have hp3 : 3 < p := prime_divisor_gt_three hpPrime hp hmod
  letI : (shortCurve p a b).toAffine.IsElliptic := shortCurve_elliptic hpPrime hp3 hp hdisc
  let W := Curve p a b
  let Q : Raw n := ![(x : ZMod n), (y : ZMod n), 1]
  have hQeq : reduce hp Q = ![(x : ZMod p), (y : ZMod p), 1] := by
    funext i
    fin_cases i
    · exact map_natCast (ZMod.castHom hp (ZMod p)) x
    · exact map_natCast (ZMod.castHom hp (ZMod p)) y
    · exact map_one (ZMod.castHom hp (ZMod p))
  have hqn : W.Nonsingular (reduce hp Q) := by
    rw [hQeq, Jacobian.nonsingular_some]
    exact Affine.equation_iff_nonsingular.mp (onCurve_reduced hp hcurve)
  let V := Jacobian.Point.toAffine W (reduce hp Q)
  have hV0 : V ≠ 0 := by
    unfold V
    rw [hQeq]
    exact (Jacobian.Point.toAffine_some (hQeq ▸ hqn)).trans_ne
      (Affine.Point.some_ne_zero _)
  have hQrep : Represents hp a b (some Q) V := ⟨by simp [hQeq], hqn, rfl⟩
  have hEnd : replay n a b q Q (q.log2+1) none = some none := by
    unfold reachesInfinity at hreplay
    split at hreplay <;> simp_all [Q]
  have hkill := replay_rep hp Q V hQrep (q.log2+1) (U := 0) (by rfl) hEnd
  have hzero : q • V = 0 := by
    have hqmod := Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))
    simpa [Represents, hqmod] using hkill
  classical
  letI : Fintype (shortCurve p a b).toAffine.Point := Fintype.ofEquiv
    (Option {xy : ZMod p × ZMod p // (shortCurve p a b).toAffine.Nonsingular xy.1 xy.2})
    (shortCurve p a b).toAffine.nonsingularPointEquiv.symm
  have horder : q ≤ Fintype.card (shortCurve p a b).toAffine.Point :=
    prime_order_le_card hq hV0 hzero
  have guard := card_bound p a b
  have hsmall : q - 1 ≤ 2 * p := by omega
  have hsq := Nat.mul_self_le_mul_self hsmall
  rw [pow_two] at hsize
  nlinarith only [hsize, hsq, hpSq]

end
end FastJacobian

namespace FastJacobian

noncomputable section

def slice (n a b q low : ℕ) (Q : Raw n) :
    ℕ → Option (Raw n) → Option (Option (Raw n))
  | 0, R => some R
  | k + 1, R => do
    let D ← add n a b R R
    let S ← if q.testBit (low + k) then add n a b D (some Q) else some D
    slice n a b q low Q k S

theorem replay_slice (n a b q low : ℕ) (Q : Raw n) (len : ℕ) (R : Option (Raw n)) :
    replay n a b q Q (low + len) R =
      (slice n a b q low Q len R).bind (replay n a b q Q low) := by
  induction len generalizing R with
  | zero => simp [slice]
  | succ k ih =>
    rw [Nat.add_succ, replay, slice]
    cases hD : add n a b R R with
    | none => rfl
    | some D =>
      by_cases bit : q.testBit (low + k) = true
      · cases hS : add n a b D (some Q) with
        | none => simp [bit, hS]
        | some S => simpa [bit, hS] using ih S
      · simpa [bit] using ih D

def same {n : ℕ} (u v : Option (Raw n)) : Bool :=
  match u, v with
  | none, none => true
  | some P, some Q => (P 0 == Q 0) && (P 1 == Q 1) && (P 2 == Q 2)
  | _, _ => false

theorem same_sound {n : ℕ} {u v : Option (Raw n)} (h : same u v = true) : u = v := by
  cases u <;> cases v <;> simp [same] at h ⊢
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

def sliceCheck (n a b q low len : ℕ) (Q : Raw n) (u v : Option (Raw n)) : Bool :=
  match slice n a b q low Q len u with
  | some S => same S v
  | none => false

theorem slice_step {n a b q low len : ℕ} {Q : Raw n} {u v : Option (Raw n)}
    (h : sliceCheck n a b q low len Q u v = true) :
    replay n a b q Q (low + len) u = replay n a b q Q low v := by
  rw [replay_slice]
  unfold sliceCheck at h
  split at h
  · rename_i S hS
    rw [hS, same_sound h]
    rfl
  · contradiction

theorem checkedFromReplay (n a b x y d q : ℕ)
    (hr : replay n a b q ![(x : ZMod n), (y : ZMod n), 1] (q.log2 + 1) none = some none)
    (ha : (3 < n && (n % 6 == 1 || n % 6 == 5) && Hex.ECPP.onCurve n a b x y &&
      ((4 * a * a * a + 27 * b * b) * d % n == 1) && (4 * n < (q - 1)^2)) = true) :
    check n a b x y d q = true := by
  unfold check
  rw [Bool.and_eq_true]
  refine ⟨ha, ?_⟩
  unfold reachesInfinity
  rw [hr]

end

end FastJacobian

namespace OMA.A371512OrderedWitnesses


def bitExponent (e : ℕ) (bit : Bool) : ℕ :=
  if bit then e + e + 1 else e + e

def bitRemainder (a m r : ℕ) (bit : Bool) : ℕ :=
  if bit then ((r * r) % m * (a % m)) % m else (r * r) % m

private theorem checkedBit {a m e r : ℕ} (h : a ^ e % m = r) (bit : Bool) :
    a ^ bitExponent e bit % m = bitRemainder a m r bit := by
  have hdouble : a ^ (e + e) % m = (r * r) % m := by
    rw [pow_add, Nat.mul_mod (a ^ e) (a ^ e) m, h]
  cases bit
  · exact hdouble
  · change a ^ (e + e + 1) % m = ((r * r) % m * (a % m)) % m
    rw [pow_succ, Nat.mul_mod (a ^ (e + e)) a m, hdouble]

def chunkExponent (e : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl bitExponent e

def chunkRemainder (a m r : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl (bitRemainder a m) r

theorem checkedChunk {a m e r e' r' : ℕ} (bits : List Bool)
    (h : a ^ e % m = r) (he : chunkExponent e bits = e')
    (hr : chunkRemainder a m r bits = r') : a ^ e' % m = r' := by
  rw [← he, ← hr]
  clear he hr
  induction bits generalizing e r with
  | nil => exact h
  | cons bit rest ih =>
    exact ih (checkedBit h bit)

theorem remainderNotOne {a m e r : ℕ} (h : a ^ e % m = r) (hr : r ≠ 1) :
    a ^ e % m ≠ 1 := fun t => hr (h.symm.trans t)

def powerBits (e : ℕ) : List Bool :=
  (Nat.digits 2 e).reverse.map (fun bit => bit != 0)

theorem certifyPower (a e m r : ℕ)
    (he : chunkExponent 0 (powerBits e) = e)
    (hr : chunkRemainder a m (1 % m) (powerBits e) = r) : a ^ e % m = r :=
  checkedChunk (powerBits e) (by simp) he hr

theorem remainderAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) : a ^ e % m = r :=
  he.symm ▸ h

theorem remainderNotOneAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) (hr : r ≠ 1) : a ^ e % m ≠ 1 :=
  remainderNotOne (remainderAtExponent a m e e' r he h) hr

theorem primeFromResidues (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : (factors.map (fun qk => qk.1 ^ qk.2)).prod = p - 1)
    (hpow : a ^ (p - 1) % p = 1)
    (hall : ∀ qk ∈ factors, a ^ ((p - 1) / qk.1) % p ≠ 1)
    (hp : 1 < p)
    (hL : ∀ qk ∈ factors, qk.1.Prime) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2



private theorem prime_2 : Nat.Prime 2 := by decide +kernel

private theorem prime_3 : Nat.Prime 3 := by decide +kernel

private theorem prime_29 : Nat.Prime 29 := by decide +kernel

private theorem prime_61 : Nat.Prime 61 := by decide +kernel

private theorem prime_7 : Nat.Prime 7 := by decide +kernel

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

private theorem prime_277 : Nat.Prime 277 := by
  refine primeFromResidues 277 5 [(2, 2), (3, 1), (23, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 277 (277 - 1) 276 1 (by decide +kernel)
      (certifyPower 5 276 277 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 277
        ((277 - 1) / ((2, 2) : ℕ × ℕ).1) 138 276 (by decide +kernel)
        (certifyPower 5 138 277 276 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 277
        ((277 - 1) / ((3, 1) : ℕ × ℕ).1) 92 116 (by decide +kernel)
        (certifyPower 5 92 277 116 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 277
        ((277 - 1) / ((23, 1) : ℕ × ℕ).1) 12 27 (by decide +kernel)
        (certifyPower 5 12 277 27 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23

private theorem prime_151243 : Nat.Prime 151243 := by
  refine primeFromResidues 151243 2 [(2, 1), (3, 1), (7, 1), (13, 1), (277, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 151243 (151243 - 1) 151242 1 (by decide +kernel)
      (certifyPower 2 151242 151243 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 151243
        ((151243 - 1) / ((2, 1) : ℕ × ℕ).1) 75621 151242 (by decide +kernel)
        (certifyPower 2 75621 151243 151242 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 151243
        ((151243 - 1) / ((3, 1) : ℕ × ℕ).1) 50414 104758 (by decide +kernel)
        (certifyPower 2 50414 151243 104758 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 151243
        ((151243 - 1) / ((7, 1) : ℕ × ℕ).1) 21606 54631 (by decide +kernel)
        (certifyPower 2 21606 151243 54631 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 151243
        ((151243 - 1) / ((13, 1) : ℕ × ℕ).1) 11634 86466 (by decide +kernel)
        (certifyPower 2 11634 151243 86466 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 151243
        ((151243 - 1) / ((277, 1) : ℕ × ℕ).1) 546 117509 (by decide +kernel)
        (certifyPower 2 546 151243 117509 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_277

private theorem prime_79 : Nat.Prime 79 := by decide +kernel

private theorem prime_3529 : Nat.Prime 3529 := by
  refine primeFromResidues 3529 17 [(2, 3), (3, 2), (7, 2)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 17 3529 (3529 - 1) 3528 1 (by decide +kernel)
      (certifyPower 17 3528 3529 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 17 3529
        ((3529 - 1) / ((2, 3) : ℕ × ℕ).1) 1764 3528 (by decide +kernel)
        (certifyPower 17 1764 3529 3528 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 3529
        ((3529 - 1) / ((3, 2) : ℕ × ℕ).1) 1176 3080 (by decide +kernel)
        (certifyPower 17 1176 3529 3080 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 3529
        ((3529 - 1) / ((7, 2) : ℕ × ℕ).1) 504 2047 (by decide +kernel)
        (certifyPower 17 504 3529 2047 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7

private theorem prime_3345493 : Nat.Prime 3345493 := by
  refine primeFromResidues 3345493 2 [(2, 2), (3, 1), (79, 1), (3529, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 3345493 (3345493 - 1) 3345492 1 (by decide +kernel)
      (certifyPower 2 3345492 3345493 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 3345493
        ((3345493 - 1) / ((2, 2) : ℕ × ℕ).1) 1672746 3345492 (by decide +kernel)
        (certifyPower 2 1672746 3345493 3345492 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3345493
        ((3345493 - 1) / ((3, 1) : ℕ × ℕ).1) 1115164 863721 (by decide +kernel)
        (certifyPower 2 1115164 3345493 863721 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3345493
        ((3345493 - 1) / ((79, 1) : ℕ × ℕ).1) 42348 2355144 (by decide +kernel)
        (certifyPower 2 42348 3345493 2355144 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3345493
        ((3345493 - 1) / ((3529, 1) : ℕ × ℕ).1) 948 940141 (by decide +kernel)
        (certifyPower 2 948 3345493 940141 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_3529

private theorem prime_5370497170238587 : Nat.Prime 5370497170238587 := by
  refine primeFromResidues 5370497170238587 2 [(2, 1), (3, 1), (29, 1), (61, 1), (151243, 1), (3345493, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 5370497170238587 (5370497170238587 - 1) 5370497170238586 1 (by decide +kernel)
      (certifyPower 2 5370497170238586 5370497170238587 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 5370497170238587
        ((5370497170238587 - 1) / ((2, 1) : ℕ × ℕ).1) 2685248585119293 5370497170238586 (by decide +kernel)
        (certifyPower 2 2685248585119293 5370497170238587 5370497170238586 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 5370497170238587
        ((5370497170238587 - 1) / ((3, 1) : ℕ × ℕ).1) 1790165723412862 5118904315935861 (by decide +kernel)
        (certifyPower 2 1790165723412862 5370497170238587 5118904315935861 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 5370497170238587
        ((5370497170238587 - 1) / ((29, 1) : ℕ × ℕ).1) 185189557594434 3334968145883902 (by decide +kernel)
        (certifyPower 2 185189557594434 5370497170238587 3334968145883902 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 5370497170238587
        ((5370497170238587 - 1) / ((61, 1) : ℕ × ℕ).1) 88040937217026 4253134391525516 (by decide +kernel)
        (certifyPower 2 88040937217026 5370497170238587 4253134391525516 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 5370497170238587
        ((5370497170238587 - 1) / ((151243, 1) : ℕ × ℕ).1) 35509062702 947833378490856 (by decide +kernel)
        (certifyPower 2 35509062702 5370497170238587 947833378490856 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 5370497170238587
        ((5370497170238587 - 1) / ((3345493, 1) : ℕ × ℕ).1) 1605293202 932044067605817 (by decide +kernel)
        (certifyPower 2 1605293202 5370497170238587 932044067605817 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_61
    · exact prime_151243
    · exact prime_3345493

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case41prime6 : Nat.Prime 2960756000837146266700988551 :=
  FastJacobian.checkPrime (n := 2960756000837146266700988551) (a := 0) (b := 84343806666730262608037746)
    (x := 2079301387552911544348275735) (y := 1818352777790104449942345333) (d := 1207972721659998740031976394) (q := 5370497170238587) prime_5370497170238587 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case41prime5 : Nat.Prime 9181884666772154843495440609086631 :=
  FastJacobian.checkPrime (n := 9181884666772154843495440609086631) (a := 0) (b := 1)
    (x := 3499373195092339181683880309919002) (y := 4584511507488829733936366891052474) (d := 5781186642041727123682314457573064) (q := 2960756000837146266700988551) case41prime6 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case41prime4 : Nat.Prime 120383689866049722147107728223874530293 :=
  FastJacobian.checkPrime (n := 120383689866049722147107728223874530293) (a := 0) (b := 33377700053581194185200859716147930504)
    (x := 21695483409899797652023091831561462564) (y := 3595988159447817158319233398418319980) (d := 114923500862930591313023488644178819234) (q := 9181884666772154843495440609086631) case41prime5 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case41prime3 : Nat.Prime 96665721652668686554573099866578273024687223319 :=
  FastJacobian.checkPrime (n := 96665721652668686554573099866578273024687223319) (a := 0) (b := 95973697432058027170781603379017994734071572896)
    (x := 76611071954652528799033296938594372400194764283) (y := 41670119088454554084644724701793017442993900777) (d := 37286450986886084427734408046681446318584566261) (q := 120383689866049722147107728223874530293) case41prime4 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case41prime2 : Nat.Prime 54809464177063145276442933033354399407889556516783 :=
  FastJacobian.checkPrime (n := 54809464177063145276442933033354399407889556516783) (a := 54809464177063145276442933033354399405536696676271) (b := 1390483697106419712)
    (x := 42224304760897985145021059972227740681574216086485) (y := 11639873868625519469764078917357029342353698889004) (d := 13066516066169533669952421881341223794401748945203) (q := 96665721652668686554573099866578273024687223319) case41prime3 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case41prime1 : Nat.Prime 304082907254346329993705393380205464665597705906102391 :=
  FastJacobian.checkPrime (n := 304082907254346329993705393380205464665597705906102391) (a := 0) (b := 304082907254346329993705393380205464665597705906102390)
    (x := 147607682719193489607343962826901259328487612422870692) (y := 156980545018653578348400042684030175914560739017183541) (d := 259033587661109836661304594360915766196620267994087222) (q := 54809464177063145276442933033354399407889556516783) case41prime2 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case41prime0 : Nat.Prime 812005574014084023605252883113046998093710734233815170174959341 :=
  FastJacobian.checkPrime (n := 812005574014084023605252883113046998093710734233815170174959341) (a := 0) (b := 1)
    (x := 6899339786839887147022477843913116863004472855993260391916124) (y := 565263035225634215595956254894224818026836686226703349020248142) (d := 421039927266562086313834828280839184196738899232348606757386325) (q := 304082907254346329993705393380205464665597705906102391) case41prime1 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem good41 : OMA.S_oeis_a371512.Good 41 812005574014084023605252883113046998093710734233815170174959341 := by
  refine ⟨case41prime0, ?_⟩
  rw [show Nat.digits 41 812005574014084023605252883113046998093710734233815170174959341 = [39, 36, 38, 35, 37, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1] by decide +kernel]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem witness41 : ∃ p : Nat, OMA.S_oeis_a371512.Good 41 p ∧
    (if 41 % 4 = 3 then p / 41 ^ (41 - 4) < 41 ^ 2 + 2 * 41 + 3
     else p / 41 ^ (41 - 3) < 41 + 2) :=
  ⟨812005574014084023605252883113046998093710734233815170174959341, good41, by decide +kernel⟩

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

private theorem prime_139 : Nat.Prime 139 := by
  refine primeFromResidues 139 2 [(2, 1), (3, 1), (23, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 139 (139 - 1) 138 1 (by decide +kernel)
      (certifyPower 2 138 139 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 139
        ((139 - 1) / ((2, 1) : ℕ × ℕ).1) 69 138 (by decide +kernel)
        (certifyPower 2 69 139 138 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 139
        ((139 - 1) / ((3, 1) : ℕ × ℕ).1) 46 96 (by decide +kernel)
        (certifyPower 2 46 139 96 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 139
        ((139 - 1) / ((23, 1) : ℕ × ℕ).1) 6 64 (by decide +kernel)
        (certifyPower 2 6 139 64 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23

private theorem prime_43 : Nat.Prime 43 := by decide +kernel

private theorem prime_379 : Nat.Prime 379 := by
  refine primeFromResidues 379 2 [(2, 1), (3, 3), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 379 (379 - 1) 378 1 (by decide +kernel)
      (certifyPower 2 378 379 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 379
        ((379 - 1) / ((2, 1) : ℕ × ℕ).1) 189 378 (by decide +kernel)
        (certifyPower 2 189 379 378 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 379
        ((379 - 1) / ((3, 3) : ℕ × ℕ).1) 126 327 (by decide +kernel)
        (certifyPower 2 126 379 327 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 379
        ((379 - 1) / ((7, 1) : ℕ × ℕ).1) 54 125 (by decide +kernel)
        (certifyPower 2 54 379 125 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7

private theorem prime_586693 : Nat.Prime 586693 := by
  refine primeFromResidues 586693 2 [(2, 2), (3, 2), (43, 1), (379, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 586693 (586693 - 1) 586692 1 (by decide +kernel)
      (certifyPower 2 586692 586693 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 586693
        ((586693 - 1) / ((2, 2) : ℕ × ℕ).1) 293346 586692 (by decide +kernel)
        (certifyPower 2 293346 586693 586692 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 586693
        ((586693 - 1) / ((3, 2) : ℕ × ℕ).1) 195564 203674 (by decide +kernel)
        (certifyPower 2 195564 586693 203674 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 586693
        ((586693 - 1) / ((43, 1) : ℕ × ℕ).1) 13644 197621 (by decide +kernel)
        (certifyPower 2 13644 586693 197621 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 586693
        ((586693 - 1) / ((379, 1) : ℕ × ℕ).1) 1548 242978 (by decide +kernel)
        (certifyPower 2 1548 586693 242978 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_379

private theorem prime_7556779501129 : Nat.Prime 7556779501129 := by
  refine primeFromResidues 7556779501129 7 [(2, 3), (3, 4), (11, 1), (13, 1), (139, 1), (586693, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 7556779501129 (7556779501129 - 1) 7556779501128 1 (by decide +kernel)
      (certifyPower 7 7556779501128 7556779501129 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 7556779501129
        ((7556779501129 - 1) / ((2, 3) : ℕ × ℕ).1) 3778389750564 7556779501128 (by decide +kernel)
        (certifyPower 7 3778389750564 7556779501129 7556779501128 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 7556779501129
        ((7556779501129 - 1) / ((3, 4) : ℕ × ℕ).1) 2518926500376 2600254253680 (by decide +kernel)
        (certifyPower 7 2518926500376 7556779501129 2600254253680 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 7556779501129
        ((7556779501129 - 1) / ((11, 1) : ℕ × ℕ).1) 686979954648 4044172551239 (by decide +kernel)
        (certifyPower 7 686979954648 7556779501129 4044172551239 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 7556779501129
        ((7556779501129 - 1) / ((13, 1) : ℕ × ℕ).1) 581290730856 3635078930376 (by decide +kernel)
        (certifyPower 7 581290730856 7556779501129 3635078930376 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 7556779501129
        ((7556779501129 - 1) / ((139, 1) : ℕ × ℕ).1) 54365320152 6060410147971 (by decide +kernel)
        (certifyPower 7 54365320152 7556779501129 6060410147971 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 7556779501129
        ((7556779501129 - 1) / ((586693, 1) : ℕ × ℕ).1) 12880296 6299643661401 (by decide +kernel)
        (certifyPower 7 12880296 7556779501129 6299643661401 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_139
    · exact prime_586693

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case42prime5 : Nat.Prime 131178058409407449096781 :=
  FastJacobian.checkPrime (n := 131178058409407449096781) (a := 0) (b := 87269865002554252308653)
    (x := 47596630333772790110930) (y := 99155563462706387490265) (d := 8161068426121011076095) (q := 7556779501129) prime_7556779501129 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case42prime4 : Nat.Prime 73272018289707835569992746995361 :=
  FastJacobian.checkPrime (n := 73272018289707835569992746995361) (a := 0) (b := 63423880587989064319576411948198)
    (x := 59705261351959856272005732922476) (y := 54623975576502254546039096658776) (d := 28794611790789694644362812626725) (q := 131178058409407449096781) case42prime5 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case42prime3 : Nat.Prime 41666792648606968080296772584271399637 :=
  FastJacobian.checkPrime (n := 41666792648606968080296772584271399637) (a := 0) (b := 4141148203801782584345682749200187684)
    (x := 17780557235336061046733590175845106823) (y := 7655582726567821726488517332418331877) (d := 25183286916425270658241725244755750909) (q := 73272018289707835569992746995361) case42prime4 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case42prime2 : Nat.Prime 1641949972821698973983256144009014178403686202549 :=
  FastJacobian.checkPrime (n := 1641949972821698973983256144009014178403686202549) (a := 0) (b := 1216002048265716963659577211141294026947984892074)
    (x := 1320466406427681785486519374620561492089986041510) (y := 1376943615464652032534616328989911517116481897795) (d := 1443838423430409633570108349940414011821485749097) (q := 41666792648606968080296772584271399637) case42prime3 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case42prime1 : Nat.Prime 12414783744504865942287399482416673575649860029604249 :=
  FastJacobian.checkPrime (n := 12414783744504865942287399482416673575649860029604249) (a := 0) (b := 1109287943489953753593462577728132715174997732246567)
    (x := 6724792418995383080398546143117795333831939636266151) (y := 1814370660551829749775162542623412833149099107306527) (d := 1970637279267717359985226976491250567304801165730977) (q := 1641949972821698973983256144009014178403686202549) case42prime2 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case42prime0 : Nat.Prime 87234681531531547794652420489575511422718583882669219264486122861 :=
  FastJacobian.checkPrime (n := 87234681531531547794652420489575511422718583882669219264486122861) (a := 0) (b := 1)
    (x := 50162602407422750409508871215972665548555633614946436067492176070) (y := 81289126741176937335433522589899968571159597093472875413241754554) (d := 54925540223556900463299672160103099784674663926125063981343114394) (q := 12414783744504865942287399482416673575649860029604249) case42prime1 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem good42 : OMA.S_oeis_a371512.Good 42 87234681531531547794652420489575511422718583882669219264486122861 := by
  refine ⟨case42prime0, ?_⟩
  rw [show Nat.digits 42 87234681531531547794652420489575511422718583882669219264486122861 = [37, 36, 40, 38, 39, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1] by decide +kernel]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem witness42 : ∃ p : Nat, OMA.S_oeis_a371512.Good 42 p ∧
    (if 42 % 4 = 3 then p / 42 ^ (42 - 4) < 42 ^ 2 + 2 * 42 + 3
     else p / 42 ^ (42 - 3) < 42 + 2) :=
  ⟨87234681531531547794652420489575511422718583882669219264486122861, good42, by decide +kernel⟩

private theorem prime_5 : Nat.Prime 5 := by decide +kernel

private theorem prime_131 : Nat.Prime 131 := by
  refine primeFromResidues 131 2 [(2, 1), (5, 1), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 131 (131 - 1) 130 1 (by decide +kernel)
      (certifyPower 2 130 131 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 131
        ((131 - 1) / ((2, 1) : ℕ × ℕ).1) 65 130 (by decide +kernel)
        (certifyPower 2 65 131 130 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 131
        ((131 - 1) / ((5, 1) : ℕ × ℕ).1) 26 53 (by decide +kernel)
        (certifyPower 2 26 131 53 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 131
        ((131 - 1) / ((13, 1) : ℕ × ℕ).1) 10 107 (by decide +kernel)
        (certifyPower 2 10 131 107 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13

private theorem prime_1049 : Nat.Prime 1049 := by
  refine primeFromResidues 1049 3 [(2, 3), (131, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1049 (1049 - 1) 1048 1 (by decide +kernel)
      (certifyPower 3 1048 1049 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact remainderNotOneAtExponent 3 1049
        ((1049 - 1) / ((2, 3) : ℕ × ℕ).1) 524 1048 (by decide +kernel)
        (certifyPower 3 524 1049 1048 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1049
        ((1049 - 1) / ((131, 1) : ℕ × ℕ).1) 8 267 (by decide +kernel)
        (certifyPower 3 8 1049 267 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact prime_2
    · exact prime_131

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

private theorem prime_17 : Nat.Prime 17 := by decide +kernel

private theorem prime_137 : Nat.Prime 137 := by
  refine primeFromResidues 137 3 [(2, 3), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 137 (137 - 1) 136 1 (by decide +kernel)
      (certifyPower 3 136 137 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact remainderNotOneAtExponent 3 137
        ((137 - 1) / ((2, 3) : ℕ × ℕ).1) 68 136 (by decide +kernel)
        (certifyPower 3 68 137 136 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 137
        ((137 - 1) / ((17, 1) : ℕ × ℕ).1) 8 122 (by decide +kernel)
        (certifyPower 3 8 137 122 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact prime_2
    · exact prime_17

private theorem prime_327979 : Nat.Prime 327979 := by
  refine primeFromResidues 327979 2 [(2, 1), (3, 2), (7, 1), (19, 1), (137, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 327979 (327979 - 1) 327978 1 (by decide +kernel)
      (certifyPower 2 327978 327979 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 327979
        ((327979 - 1) / ((2, 1) : ℕ × ℕ).1) 163989 327978 (by decide +kernel)
        (certifyPower 2 163989 327979 327978 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 327979
        ((327979 - 1) / ((3, 2) : ℕ × ℕ).1) 109326 169055 (by decide +kernel)
        (certifyPower 2 109326 327979 169055 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 327979
        ((327979 - 1) / ((7, 1) : ℕ × ℕ).1) 46854 305909 (by decide +kernel)
        (certifyPower 2 46854 327979 305909 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 327979
        ((327979 - 1) / ((19, 1) : ℕ × ℕ).1) 17262 170929 (by decide +kernel)
        (certifyPower 2 17262 327979 170929 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 327979
        ((327979 - 1) / ((137, 1) : ℕ × ℕ).1) 2394 245804 (by decide +kernel)
        (certifyPower 2 2394 327979 245804 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_137

private theorem prime_886855217 : Nat.Prime 886855217 := by
  refine primeFromResidues 886855217 3 [(2, 4), (13, 2), (327979, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 886855217 (886855217 - 1) 886855216 1 (by decide +kernel)
      (certifyPower 3 886855216 886855217 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 886855217
        ((886855217 - 1) / ((2, 4) : ℕ × ℕ).1) 443427608 886855216 (by decide +kernel)
        (certifyPower 3 443427608 886855217 886855216 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 886855217
        ((886855217 - 1) / ((13, 2) : ℕ × ℕ).1) 68219632 322465724 (by decide +kernel)
        (certifyPower 3 68219632 886855217 322465724 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 886855217
        ((886855217 - 1) / ((327979, 1) : ℕ × ℕ).1) 2704 222646382 (by decide +kernel)
        (certifyPower 3 2704 886855217 222646382 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_327979

private theorem prime_62846237578349683 : Nat.Prime 62846237578349683 := by
  refine primeFromResidues 62846237578349683 3 [(2, 1), (3, 5), (139, 1), (1049, 1), (886855217, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 62846237578349683 (62846237578349683 - 1) 62846237578349682 1 (by decide +kernel)
      (certifyPower 3 62846237578349682 62846237578349683 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 62846237578349683
        ((62846237578349683 - 1) / ((2, 1) : ℕ × ℕ).1) 31423118789174841 62846237578349682 (by decide +kernel)
        (certifyPower 3 31423118789174841 62846237578349683 62846237578349682 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 62846237578349683
        ((62846237578349683 - 1) / ((3, 5) : ℕ × ℕ).1) 20948745859449894 4578751107155866 (by decide +kernel)
        (certifyPower 3 20948745859449894 62846237578349683 4578751107155866 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 62846237578349683
        ((62846237578349683 - 1) / ((139, 1) : ℕ × ℕ).1) 452131205599638 26790305463307377 (by decide +kernel)
        (certifyPower 3 452131205599638 62846237578349683 26790305463307377 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 62846237578349683
        ((62846237578349683 - 1) / ((1049, 1) : ℕ × ℕ).1) 59910617329218 31480257613827379 (by decide +kernel)
        (certifyPower 3 59910617329218 62846237578349683 31480257613827379 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 62846237578349683
        ((62846237578349683 - 1) / ((886855217, 1) : ℕ × ℕ).1) 70864146 49186293825220485 (by decide +kernel)
        (certifyPower 3 70864146 62846237578349683 49186293825220485 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_139
    · exact prime_1049
    · exact prime_886855217

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case43prime5 : Nat.Prime 1823043659697055987381 :=
  FastJacobian.checkPrime (n := 1823043659697055987381) (a := 0) (b := 288959578677521833242)
    (x := 1613131745212091551966) (y := 858878710543019439257) (d := 67520135544335406940) (q := 62846237578349683) prime_62846237578349683 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case43prime4 : Nat.Prime 4989040229969868863294656759909273 :=
  FastJacobian.checkPrime (n := 4989040229969868863294656759909273) (a := 0) (b := 1)
    (x := 3965406381981334788346620759809815) (y := 2152361772208853642307086924933300) (d := 2032571945543279907268193494777852) (q := 1823043659697055987381) case43prime5 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case43prime3 : Nat.Prime 6032283714790189730183237078246683842673817 :=
  FastJacobian.checkPrime (n := 6032283714790189730183237078246683842673817) (a := 411389195557387479868943571859604600363295) (b := 0)
    (x := 4295116052503054819297605734396711743547833) (y := 3976515355065597503814443592768549973676731) (d := 4421365487203295427670191915720111731914539) (q := 4989040229969868863294656759909273) case43prime4 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case43prime2 : Nat.Prime 1984952170701742659605657522267586849038263411922447 :=
  FastJacobian.checkPrime (n := 1984952170701742659605657522267586849038263411922447) (a := 854040233409103489279345702408896614221742917072874) (b := 120958197499544070420826571977513273787547561781098)
    (x := 556621162655105453248303814398072403776088424783833) (y := 11391597794964994084213920066142090712986960628632) (d := 1386519341745693930622502228418087344833016280985488) (q := 6032283714790189730183237078246683842673817) case43prime3 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case43prime1 : Nat.Prime 8686150698990825878434357320409355576519294440112148323 :=
  FastJacobian.checkPrime (n := 8686150698990825878434357320409355576519294440112148323) (a := 8686150698990825878434357320409355576519294440060480448) (b := 8686150698990825878434357320409355576519294264338037573)
    (x := 8535422847967855132143238928728931323312985775451801840) (y := 5811044129420485305843115537599255508468249487714039459) (d := 6078792559907387545396266335206726528805769415848591038) (q := 1984952170701742659605657522267586849038263411922447) case43prime2 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case43prime0 : Nat.Prime 9826877225367456546126744584729644560025977188039461314215953190627 :=
  FastJacobian.checkPrime (n := 9826877225367456546126744584729644560025977188039461314215953190627) (a := 9826877225367456546126744584729644560025977188039461314215901522752) (b := 175774110750)
    (x := 8707861954771546261034693919392317513163138850446990382504201197206) (y := 5597373007561189057248127181441264007220086495130611267617971172398) (d := 7847331246282658855656332086740812681167439541209241191600569565563) (q := 8686150698990825878434357320409355576519294440112148323) case43prime1 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem good43 : OMA.S_oeis_a371512.Good 43 9826877225367456546126744584729644560025977188039461314215953190627 := by
  refine ⟨case43prime0, ?_⟩
  rw [show Nat.digits 43 9826877225367456546126744584729644560025977188039461314215953190627 = [38, 40, 41, 39, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 2, 1] by decide +kernel]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem witness43 : ∃ p : Nat, OMA.S_oeis_a371512.Good 43 p ∧
    (if 43 % 4 = 3 then p / 43 ^ (43 - 4) < 43 ^ 2 + 2 * 43 + 3
     else p / 43 ^ (43 - 3) < 43 + 2) :=
  ⟨9826877225367456546126744584729644560025977188039461314215953190627, good43, by decide +kernel⟩

private theorem prime_191 : Nat.Prime 191 := by
  refine primeFromResidues 191 19 [(2, 1), (5, 1), (19, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 19 191 (191 - 1) 190 1 (by decide +kernel)
      (certifyPower 19 190 191 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 19 191
        ((191 - 1) / ((2, 1) : ℕ × ℕ).1) 95 190 (by decide +kernel)
        (certifyPower 19 95 191 190 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 19 191
        ((191 - 1) / ((5, 1) : ℕ × ℕ).1) 38 39 (by decide +kernel)
        (certifyPower 19 38 191 39 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 19 191
        ((191 - 1) / ((19, 1) : ℕ × ℕ).1) 10 52 (by decide +kernel)
        (certifyPower 19 10 191 52 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_19

private theorem prime_1249 : Nat.Prime 1249 := by
  refine primeFromResidues 1249 7 [(2, 5), (3, 1), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 1249 (1249 - 1) 1248 1 (by decide +kernel)
      (certifyPower 7 1248 1249 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 1249
        ((1249 - 1) / ((2, 5) : ℕ × ℕ).1) 624 1248 (by decide +kernel)
        (certifyPower 7 624 1249 1248 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1249
        ((1249 - 1) / ((3, 1) : ℕ × ℕ).1) 416 1155 (by decide +kernel)
        (certifyPower 7 416 1249 1155 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1249
        ((1249 - 1) / ((13, 1) : ℕ × ℕ).1) 96 994 (by decide +kernel)
        (certifyPower 7 96 1249 994 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13

private theorem prime_27479 : Nat.Prime 27479 := by
  refine primeFromResidues 27479 7 [(2, 1), (11, 1), (1249, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 27479 (27479 - 1) 27478 1 (by decide +kernel)
      (certifyPower 7 27478 27479 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 27479
        ((27479 - 1) / ((2, 1) : ℕ × ℕ).1) 13739 27478 (by decide +kernel)
        (certifyPower 7 13739 27479 27478 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 27479
        ((27479 - 1) / ((11, 1) : ℕ × ℕ).1) 2498 14339 (by decide +kernel)
        (certifyPower 7 2498 27479 14339 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 27479
        ((27479 - 1) / ((1249, 1) : ℕ × ℕ).1) 22 19255 (by decide +kernel)
        (certifyPower 7 22 27479 19255 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_1249

private theorem prime_71 : Nat.Prime 71 := by decide +kernel

private theorem prime_47 : Nat.Prime 47 := by decide +kernel

private theorem prime_37 : Nat.Prime 37 := by decide +kernel

private theorem prime_149 : Nat.Prime 149 := by
  refine primeFromResidues 149 2 [(2, 2), (37, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 149 (149 - 1) 148 1 (by decide +kernel)
      (certifyPower 2 148 149 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact remainderNotOneAtExponent 2 149
        ((149 - 1) / ((2, 2) : ℕ × ℕ).1) 74 148 (by decide +kernel)
        (certifyPower 2 74 149 148 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 149
        ((149 - 1) / ((37, 1) : ℕ × ℕ).1) 4 16 (by decide +kernel)
        (certifyPower 2 4 149 16 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact prime_2
    · exact prime_37

private theorem prime_1193 : Nat.Prime 1193 := by
  refine primeFromResidues 1193 3 [(2, 3), (149, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1193 (1193 - 1) 1192 1 (by decide +kernel)
      (certifyPower 3 1192 1193 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact remainderNotOneAtExponent 3 1193
        ((1193 - 1) / ((2, 3) : ℕ × ℕ).1) 596 1192 (by decide +kernel)
        (certifyPower 3 596 1193 1192 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1193
        ((1193 - 1) / ((149, 1) : ℕ × ℕ).1) 8 596 (by decide +kernel)
        (certifyPower 3 8 1193 596 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact prime_2
    · exact prime_149

private theorem prime_59651 : Nat.Prime 59651 := by
  refine primeFromResidues 59651 2 [(2, 1), (5, 2), (1193, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 59651 (59651 - 1) 59650 1 (by decide +kernel)
      (certifyPower 2 59650 59651 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 59651
        ((59651 - 1) / ((2, 1) : ℕ × ℕ).1) 29825 59650 (by decide +kernel)
        (certifyPower 2 29825 59651 59650 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 59651
        ((59651 - 1) / ((5, 2) : ℕ × ℕ).1) 11930 35031 (by decide +kernel)
        (certifyPower 2 11930 59651 35031 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 59651
        ((59651 - 1) / ((1193, 1) : ℕ × ℕ).1) 50 32334 (by decide +kernel)
        (certifyPower 2 50 59651 32334 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1193

private theorem prime_16821583 : Nat.Prime 16821583 := by
  refine primeFromResidues 16821583 3 [(2, 1), (3, 1), (47, 1), (59651, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 16821583 (16821583 - 1) 16821582 1 (by decide +kernel)
      (certifyPower 3 16821582 16821583 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 16821583
        ((16821583 - 1) / ((2, 1) : ℕ × ℕ).1) 8410791 16821582 (by decide +kernel)
        (certifyPower 3 8410791 16821583 16821582 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 16821583
        ((16821583 - 1) / ((3, 1) : ℕ × ℕ).1) 5607194 3607683 (by decide +kernel)
        (certifyPower 3 5607194 16821583 3607683 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 16821583
        ((16821583 - 1) / ((47, 1) : ℕ × ℕ).1) 357906 7596833 (by decide +kernel)
        (certifyPower 3 357906 16821583 7596833 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 16821583
        ((16821583 - 1) / ((59651, 1) : ℕ × ℕ).1) 282 2448581 (by decide +kernel)
        (certifyPower 3 282 16821583 2448581 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_59651

private theorem prime_269145329 : Nat.Prime 269145329 := by
  refine primeFromResidues 269145329 3 [(2, 4), (16821583, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 269145329 (269145329 - 1) 269145328 1 (by decide +kernel)
      (certifyPower 3 269145328 269145329 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact remainderNotOneAtExponent 3 269145329
        ((269145329 - 1) / ((2, 4) : ℕ × ℕ).1) 134572664 269145328 (by decide +kernel)
        (certifyPower 3 134572664 269145329 269145328 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 269145329
        ((269145329 - 1) / ((16821583, 1) : ℕ × ℕ).1) 16 43046721 (by decide +kernel)
        (certifyPower 3 16 269145329 43046721 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact prime_2
    · exact prime_16821583

private theorem prime_458623640617 : Nat.Prime 458623640617 := by
  refine primeFromResidues 458623640617 5 [(2, 3), (3, 1), (71, 1), (269145329, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 458623640617 (458623640617 - 1) 458623640616 1 (by decide +kernel)
      (certifyPower 5 458623640616 458623640617 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 458623640617
        ((458623640617 - 1) / ((2, 3) : ℕ × ℕ).1) 229311820308 458623640616 (by decide +kernel)
        (certifyPower 5 229311820308 458623640617 458623640616 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 458623640617
        ((458623640617 - 1) / ((3, 1) : ℕ × ℕ).1) 152874546872 444566347802 (by decide +kernel)
        (certifyPower 5 152874546872 458623640617 444566347802 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 458623640617
        ((458623640617 - 1) / ((71, 1) : ℕ × ℕ).1) 6459487896 238518391866 (by decide +kernel)
        (certifyPower 5 6459487896 458623640617 238518391866 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 458623640617
        ((458623640617 - 1) / ((269145329, 1) : ℕ × ℕ).1) 1704 234375594799 (by decide +kernel)
        (certifyPower 5 1704 458623640617 234375594799 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_71
    · exact prime_269145329

private theorem prime_14442486797509666279 : Nat.Prime 14442486797509666279 := by
  refine primeFromResidues 14442486797509666279 6 [(2, 1), (3, 1), (191, 1), (27479, 1), (458623640617, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 14442486797509666279 (14442486797509666279 - 1) 14442486797509666278 1 (by decide +kernel)
      (certifyPower 6 14442486797509666278 14442486797509666279 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 14442486797509666279
        ((14442486797509666279 - 1) / ((2, 1) : ℕ × ℕ).1) 7221243398754833139 14442486797509666278 (by decide +kernel)
        (certifyPower 6 7221243398754833139 14442486797509666279 14442486797509666278 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 14442486797509666279
        ((14442486797509666279 - 1) / ((3, 1) : ℕ × ℕ).1) 4814162265836555426 10111829482657749381 (by decide +kernel)
        (certifyPower 6 4814162265836555426 14442486797509666279 10111829482657749381 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 14442486797509666279
        ((14442486797509666279 - 1) / ((191, 1) : ℕ × ℕ).1) 75615114123087258 10777877710442280069 (by decide +kernel)
        (certifyPower 6 75615114123087258 14442486797509666279 10777877710442280069 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 14442486797509666279
        ((14442486797509666279 - 1) / ((27479, 1) : ℕ × ℕ).1) 525582692147082 12267432049936772085 (by decide +kernel)
        (certifyPower 6 525582692147082 14442486797509666279 12267432049936772085 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 14442486797509666279
        ((14442486797509666279 - 1) / ((458623640617, 1) : ℕ × ℕ).1) 31490934 13803841798757882412 (by decide +kernel)
        (certifyPower 6 31490934 14442486797509666279 13803841798757882412 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_191
    · exact prime_27479
    · exact prime_458623640617

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case44prime4 : Nat.Prime 124782752179055411005379528743 :=
  FastJacobian.checkPrime (n := 124782752179055411005379528743) (a := 0) (b := 85887074059583540752877521981)
    (x := 58079844081400973748423807400) (y := 81631838189048899947835825631) (d := 49171054327767119821341204518) (q := 14442486797509666279) prime_14442486797509666279 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case44prime3 : Nat.Prime 2620437795760166012813299525081 :=
  FastJacobian.checkPrime (n := 2620437795760166012813299525081) (a := 0) (b := 2593736128810665034538946611179)
    (x := 2376101687637140475628715446418) (y := 908060935389506194176294662071) (d := 155177976838233018060387737688) (q := 124782752179055411005379528743) case44prime4 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case44prime2 : Nat.Prime 39730872488698109332453204189508187308012833 :=
  FastJacobian.checkPrime (n := 39730872488698109332453204189508187308012833) (a := 0) (b := 1)
    (x := 4830463237873361882925538351099416825039445) (y := 11432267044753990299507248813141955184678502) (d := 16186651754654785283592046151281113347708932) (q := 2620437795760166012813299525081) case44prime3 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case44prime1 : Nat.Prime 22722777730507349450011574523584301076891083885953611 :=
  FastJacobian.checkPrime (n := 22722777730507349450011574523584301076891083885953611) (a := 0) (b := 5397042067349413768703911705059253627708785888466206)
    (x := 21425462810946634624934204101078996571711344121641035) (y := 16178335258477329966066846251715157333554560834099785) (d := 4966283933492059600129493647747307426610807087105257) (q := 39730872488698109332453204189508187308012833) case44prime2 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case44prime0 : Nat.Prime 1084491407014802180190759305388245331175031631609422025930165393823471 :=
  FastJacobian.checkPrime (n := 1084491407014802180190759305388245331175031631609422025930165393823471) (a := 829546463700687211327882672044334244678030141681896901484257775411550) (b := 1080836021069750104361895026516514327471475521990487616637991257724092)
    (x := 530762170721032912032656840653441418113353579870507138557915087881457) (y := 6113535646604572703416996339595177382955102673229346390442533024299) (d := 521069541386149004598483006919473294291224342448442309649734371641625) (q := 22722777730507349450011574523584301076891083885953611) case44prime1 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem good44 : OMA.S_oeis_a371512.Good 44 1084491407014802180190759305388245331175031631609422025930165393823471 := by
  refine ⟨case44prime0, ?_⟩
  rw [show Nat.digits 44 1084491407014802180190759305388245331175031631609422025930165393823471 = [39, 42, 41, 38, 37, 40, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1] by decide +kernel]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem witness44 : ∃ p : Nat, OMA.S_oeis_a371512.Good 44 p ∧
    (if 44 % 4 = 3 then p / 44 ^ (44 - 4) < 44 ^ 2 + 2 * 44 + 3
     else p / 44 ^ (44 - 3) < 44 + 2) :=
  ⟨1084491407014802180190759305388245331175031631609422025930165393823471, good44, by decide +kernel⟩

end OMA.A371512OrderedWitnesses

open OMA.A371512OrderedWitnesses in
theorem OMA.solution : OMA.R_oeis_a371512_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n

  · exact witness41

  · exact witness42

  · exact witness43

  · exact witness44
