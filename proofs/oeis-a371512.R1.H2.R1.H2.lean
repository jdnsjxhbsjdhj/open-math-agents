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

private theorem prime_5 : Nat.Prime 5 := by decide +kernel

private theorem prime_7 : Nat.Prime 7 := by decide +kernel

private theorem prime_109 : Nat.Prime 109 := by
  refine primeFromResidues 109 6 [(2, 2), (3, 3)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 109 (109 - 1) 108 1 (by decide +kernel)
      (certifyPower 6 108 109 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact remainderNotOneAtExponent 6 109
        ((109 - 1) / ((2, 2) : ℕ × ℕ).1) 54 108 (by decide +kernel)
        (certifyPower 6 54 109 108 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 109
        ((109 - 1) / ((3, 3) : ℕ × ℕ).1) 36 63 (by decide +kernel)
        (certifyPower 6 36 109 63 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact prime_2
    · exact prime_3

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

private theorem prime_113 : Nat.Prime 113 := by
  refine primeFromResidues 113 3 [(2, 4), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 113 (113 - 1) 112 1 (by decide +kernel)
      (certifyPower 3 112 113 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact remainderNotOneAtExponent 3 113
        ((113 - 1) / ((2, 4) : ℕ × ℕ).1) 56 112 (by decide +kernel)
        (certifyPower 3 56 113 112 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 113
        ((113 - 1) / ((7, 1) : ℕ × ℕ).1) 16 49 (by decide +kernel)
        (certifyPower 3 16 113 49 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact prime_2
    · exact prime_7

private theorem prime_227 : Nat.Prime 227 := by
  refine primeFromResidues 227 2 [(2, 1), (113, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 227 (227 - 1) 226 1 (by decide +kernel)
      (certifyPower 2 226 227 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact remainderNotOneAtExponent 2 227
        ((227 - 1) / ((2, 1) : ℕ × ℕ).1) 113 226 (by decide +kernel)
        (certifyPower 2 113 227 226 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 227
        ((227 - 1) / ((113, 1) : ℕ × ℕ).1) 2 4 (by decide +kernel)
        (certifyPower 2 2 227 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact prime_2
    · exact prime_113

private theorem prime_59021 : Nat.Prime 59021 := by
  refine primeFromResidues 59021 2 [(2, 2), (5, 1), (13, 1), (227, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 59021 (59021 - 1) 59020 1 (by decide +kernel)
      (certifyPower 2 59020 59021 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 59021
        ((59021 - 1) / ((2, 2) : ℕ × ℕ).1) 29510 59020 (by decide +kernel)
        (certifyPower 2 29510 59021 59020 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 59021
        ((59021 - 1) / ((5, 1) : ℕ × ℕ).1) 11804 54543 (by decide +kernel)
        (certifyPower 2 11804 59021 54543 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 59021
        ((59021 - 1) / ((13, 1) : ℕ × ℕ).1) 4540 36517 (by decide +kernel)
        (certifyPower 2 4540 59021 36517 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 59021
        ((59021 - 1) / ((227, 1) : ℕ × ℕ).1) 260 12344 (by decide +kernel)
        (certifyPower 2 260 59021 12344 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_227

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

private theorem prime_95267 : Nat.Prime 95267 := by
  refine primeFromResidues 95267 2 [(2, 1), (19, 1), (23, 1), (109, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 95267 (95267 - 1) 95266 1 (by decide +kernel)
      (certifyPower 2 95266 95267 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 95267
        ((95267 - 1) / ((2, 1) : ℕ × ℕ).1) 47633 95266 (by decide +kernel)
        (certifyPower 2 47633 95267 95266 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 95267
        ((95267 - 1) / ((19, 1) : ℕ × ℕ).1) 5014 69997 (by decide +kernel)
        (certifyPower 2 5014 95267 69997 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 95267
        ((95267 - 1) / ((23, 1) : ℕ × ℕ).1) 4142 93697 (by decide +kernel)
        (certifyPower 2 4142 95267 93697 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 95267
        ((95267 - 1) / ((109, 1) : ℕ × ℕ).1) 874 60744 (by decide +kernel)
        (certifyPower 2 874 95267 60744 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_23
    · exact prime_109

private theorem prime_128704830064231 : Nat.Prime 128704830064231 := by
  refine primeFromResidues 128704830064231 3 [(2, 1), (3, 1), (5, 1), (7, 1), (109, 1), (59021, 1), (95267, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 128704830064231 (128704830064231 - 1) 128704830064230 1 (by decide +kernel)
      (certifyPower 3 128704830064230 128704830064231 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 128704830064231
        ((128704830064231 - 1) / ((2, 1) : ℕ × ℕ).1) 64352415032115 128704830064230 (by decide +kernel)
        (certifyPower 3 64352415032115 128704830064231 128704830064230 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 128704830064231
        ((128704830064231 - 1) / ((3, 1) : ℕ × ℕ).1) 42901610021410 101754138303674 (by decide +kernel)
        (certifyPower 3 42901610021410 128704830064231 101754138303674 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 128704830064231
        ((128704830064231 - 1) / ((5, 1) : ℕ × ℕ).1) 25740966012846 81323988694054 (by decide +kernel)
        (certifyPower 3 25740966012846 128704830064231 81323988694054 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 128704830064231
        ((128704830064231 - 1) / ((7, 1) : ℕ × ℕ).1) 18386404294890 65845319446680 (by decide +kernel)
        (certifyPower 3 18386404294890 128704830064231 65845319446680 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 128704830064231
        ((128704830064231 - 1) / ((109, 1) : ℕ × ℕ).1) 1180778257470 6844465877495 (by decide +kernel)
        (certifyPower 3 1180778257470 128704830064231 6844465877495 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 128704830064231
        ((128704830064231 - 1) / ((59021, 1) : ℕ × ℕ).1) 2180661630 20348387585319 (by decide +kernel)
        (certifyPower 3 2180661630 128704830064231 20348387585319 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 128704830064231
        ((128704830064231 - 1) / ((95267, 1) : ℕ × ℕ).1) 1350990690 66192994625016 (by decide +kernel)
        (certifyPower 3 1350990690 128704830064231 66192994625016 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_109
    · exact prime_59021
    · exact prime_95267

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case45prime5 : Nat.Prime 23668587095091407429239 :=
  FastJacobian.checkPrime (n := 23668587095091407429239) (a := 0) (b := 23668587095091407429238)
    (x := 14460013458441896309496) (y := 21739602090873764030518) (d := 22791972758236170117045) (q := 128704830064231) prime_128704830064231 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case45prime4 : Nat.Prime 10798957738405156993306440837545397003019 :=
  FastJacobian.checkPrime (n := 10798957738405156993306440837545397003019) (a := 0) (b := 10798957738405156993306440837545397003018)
    (x := 6548408625040766309374795492007162991513) (y := 8669118485645679003450326610615281436165) (d := 1999806988593547591353044599545443889448) (q := 23668587095091407429239) case45prime5 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case45prime3 : Nat.Prime 1674853097923984405703273031873784374960125213987 :=
  FastJacobian.checkPrime (n := 1674853097923984405703273031873784374960125213987) (a := 1674853097923984405703273031873784374959974685987) (b := 1674853097923984405703273031873784374330717469987)
    (x := 16096459424900794180128532072451351378287879209) (y := 1122384042828940763866082856666457092138302236907) (d := 1458384692639892515053269824057445348854148086647) (q := 10798957738405156993306440837545397003019) case45prime4 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case45prime2 : Nat.Prime 4773719381172217155439351490072722127974057942335934573119751 :=
  FastJacobian.checkPrime (n := 4773719381172217155439351490072722127974057942335934573119751) (a := 4773719381172217155439351490072722127909056230353877477951751) (b := 6378745995050415640528904257536000)
    (x := 3199598984915218895599373417130648087387467702680476559871658) (y := 2549478267650753987069784215962763796249470038555723716468029) (d := 1864121726842271625449972104507936920322065139466344367981680) (q := 1674853097923984405703273031873784374960125213987) case45prime3 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case45prime1 : Nat.Prime 531135355932751164729926415245279947919934818461780565788765860759131 :=
  FastJacobian.checkPrime (n := 531135355932751164729926415245279947919934818461780565788765860759131) (a := 531135355932751164729926415245279947919934818461780565786413000918619) (b := 1390483697106419712)
    (x := 180339213025675158705450134659884912307056408318984411945918667900480) (y := 26376385627110910176269955007412254140837022506760887145177799572648) (d := 378342505994297707086844569469045086430121538699170396309361914852053) (q := 4773719381172217155439351490072722127974057942335934573119751) case45prime2 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case45prime0 : Nat.Prime 125347944000129274876262633997886067335964463303986302296022984607435891 :=
  FastJacobian.checkPrime (n := 125347944000129274876262633997886067335964463303986302296022984607435891) (a := 93875543795221814058958386900405059170272264409113792524169732842455135) (b := 26799155670719628042471469127248466337119126038634717754433610351620577)
    (x := 80964882277204349812493670174277367949574982698537957345837313078605480) (y := 67010990004614652911667929064709596135425853441305914362245765572386037) (d := 20370440667363400992312107367174517719712713221046745408742363082111944) (q := 531135355932751164729926415245279947919934818461780565788765860759131) case45prime1 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem good45 : OMA.S_oeis_a371512.Good 45 125347944000129274876262633997886067335964463303986302296022984607435891 := by
  refine ⟨case45prime0, ?_⟩
  rw [show Nat.digits 45 125347944000129274876262633997886067335964463303986302296022984607435891 = [41, 40, 42, 43, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1] by decide +kernel]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem witness45 : ∃ p : Nat, OMA.S_oeis_a371512.Good 45 p ∧
    (if 45 % 4 = 3 then p / 45 ^ (45 - 4) < 45 ^ 2 + 2 * 45 + 3
     else p / 45 ^ (45 - 3) < 45 + 2) :=
  ⟨125347944000129274876262633997886067335964463303986302296022984607435891, good45, by decide +kernel⟩

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

private theorem prime_3851 : Nat.Prime 3851 := by
  refine primeFromResidues 3851 2 [(2, 1), (5, 2), (7, 1), (11, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 3851 (3851 - 1) 3850 1 (by decide +kernel)
      (certifyPower 2 3850 3851 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 3851
        ((3851 - 1) / ((2, 1) : ℕ × ℕ).1) 1925 3850 (by decide +kernel)
        (certifyPower 2 1925 3851 3850 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3851
        ((3851 - 1) / ((5, 2) : ℕ × ℕ).1) 770 2809 (by decide +kernel)
        (certifyPower 2 770 3851 2809 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3851
        ((3851 - 1) / ((7, 1) : ℕ × ℕ).1) 550 1192 (by decide +kernel)
        (certifyPower 2 550 3851 1192 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3851
        ((3851 - 1) / ((11, 1) : ℕ × ℕ).1) 350 9 (by decide +kernel)
        (certifyPower 2 350 3851 9 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_11

private theorem prime_41 : Nat.Prime 41 := by decide +kernel

private theorem prime_73 : Nat.Prime 73 := by decide +kernel

private theorem prime_5987 : Nat.Prime 5987 := by
  refine primeFromResidues 5987 2 [(2, 1), (41, 1), (73, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 5987 (5987 - 1) 5986 1 (by decide +kernel)
      (certifyPower 2 5986 5987 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 5987
        ((5987 - 1) / ((2, 1) : ℕ × ℕ).1) 2993 5986 (by decide +kernel)
        (certifyPower 2 2993 5987 5986 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 5987
        ((5987 - 1) / ((41, 1) : ℕ × ℕ).1) 146 4248 (by decide +kernel)
        (certifyPower 2 146 5987 4248 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 5987
        ((5987 - 1) / ((73, 1) : ℕ × ℕ).1) 82 746 (by decide +kernel)
        (certifyPower 2 82 5987 746 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_73

private theorem prime_35923 : Nat.Prime 35923 := by
  refine primeFromResidues 35923 2 [(2, 1), (3, 1), (5987, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 35923 (35923 - 1) 35922 1 (by decide +kernel)
      (certifyPower 2 35922 35923 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 35923
        ((35923 - 1) / ((2, 1) : ℕ × ℕ).1) 17961 35922 (by decide +kernel)
        (certifyPower 2 17961 35923 35922 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 35923
        ((35923 - 1) / ((3, 1) : ℕ × ℕ).1) 11974 29470 (by decide +kernel)
        (certifyPower 2 11974 35923 29470 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 35923
        ((35923 - 1) / ((5987, 1) : ℕ × ℕ).1) 6 64 (by decide +kernel)
        (certifyPower 2 6 35923 64 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5987

private theorem prime_2848686428017 : Nat.Prime 2848686428017 := by
  refine primeFromResidues 2848686428017 5 [(2, 4), (3, 2), (11, 1), (13, 1), (3851, 1), (35923, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 2848686428017 (2848686428017 - 1) 2848686428016 1 (by decide +kernel)
      (certifyPower 5 2848686428016 2848686428017 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 2848686428017
        ((2848686428017 - 1) / ((2, 4) : ℕ × ℕ).1) 1424343214008 2848686428016 (by decide +kernel)
        (certifyPower 5 1424343214008 2848686428017 2848686428016 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 2848686428017
        ((2848686428017 - 1) / ((3, 2) : ℕ × ℕ).1) 949562142672 162390593014 (by decide +kernel)
        (certifyPower 5 949562142672 2848686428017 162390593014 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 2848686428017
        ((2848686428017 - 1) / ((11, 1) : ℕ × ℕ).1) 258971493456 2418338446192 (by decide +kernel)
        (certifyPower 5 258971493456 2848686428017 2418338446192 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 2848686428017
        ((2848686428017 - 1) / ((13, 1) : ℕ × ℕ).1) 219129725232 1003637991822 (by decide +kernel)
        (certifyPower 5 219129725232 2848686428017 1003637991822 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 2848686428017
        ((2848686428017 - 1) / ((3851, 1) : ℕ × ℕ).1) 739726416 1430082439905 (by decide +kernel)
        (certifyPower 5 739726416 2848686428017 1430082439905 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 2848686428017
        ((2848686428017 - 1) / ((35923, 1) : ℕ × ℕ).1) 79299792 1838288716346 (by decide +kernel)
        (certifyPower 5 79299792 2848686428017 1838288716346 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_3851
    · exact prime_35923

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case46prime9 : Nat.Prime 25464205730517497821 :=
  FastJacobian.checkPrime (n := 25464205730517497821) (a := 0) (b := 24749033546457733440)
    (x := 14018466827803349955) (y := 5663465883978356618) (d := 10405325237339008821) (q := 2848686428017) prime_2848686428017 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case46prime8 : Nat.Prime 8859404600932822340763343 :=
  FastJacobian.checkPrime (n := 8859404600932822340763343) (a := 0) (b := 1)
    (x := 3120120309043250231762751) (y := 4075453757561842432949031) (d := 3609387059639297990681362) (q := 25464205730517497821) case46prime9 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case46prime7 : Nat.Prime 18244268755537138142759244202465689199 :=
  FastJacobian.checkPrime (n := 18244268755537138142759244202465689199) (a := 0) (b := 8312929911062902428183722920398642556)
    (x := 16168736517724055595032460505687870603) (y := 7954947027568603151859977056011279071) (d := 14560045539301383090388023870781779671) (q := 8859404600932822340763343) case46prime8 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case46prime6 : Nat.Prime 40754521288167544895324263043074920181551007590727 :=
  FastJacobian.checkPrime (n := 40754521288167544895324263043074920181551007590727) (a := 0) (b := 25373681238663826513375522002138897967227596891190)
    (x := 30460756721879923272036269070632892521832129210237) (y := 5829202950939700941391432189627014738060456620929) (d := 14769558473596764301640680379147564840538515123191) (q := 18244268755537138142759244202465689199) case46prime7 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case46prime5 : Nat.Prime 326036170305340359162594105039695655469783403011991 :=
  FastJacobian.checkPrime (n := 326036170305340359162594105039695655469783403011991) (a := 326036170305340359162594105039695655469783351344116) (b := 175774110750)
    (x := 127112681366125537859982549502416466310277496630019) (y := 143112968736503156569070071466065254385237540420897) (d := 176623927090550393605956562588018022628416329928864) (q := 40754521288167544895324263043074920181551007590727) case46prime6 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case46prime4 : Nat.Prime 5216578724885445746601505587192252546668550821361331 :=
  FastJacobian.checkPrime (n := 5216578724885445746601505587192252546668550821361331) (a := 5216578724885445746601505587192252546668550769693456) (b := 175774110750)
    (x := 422735878932771889665488207925061400332416935771777) (y := 1787893829178418641565808082521442657378226315189719) (d := 3415960987423631748561615907213967822374306031781109) (q := 326036170305340359162594105039695655469783403011991) case46prime5 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case46prime3 : Nat.Prime 81877275651946028520455378478304767644765044062278728723057 :=
  FastJacobian.checkPrime (n := 81877275651946028520455378478304767644765044062278728723057) (a := 0) (b := 76390315606732969195135998055145081591377978719389965744676)
    (x := 19670182630602128101385778173401497030464102675831001465242) (y := 77843489153069090476736433971670495218186160789402914375593) (d := 1359918530516701073598401266817728223196363158970073570603) (q := 5216578724885445746601505587192252546668550821361331) case46prime4 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case46prime2 : Nat.Prime 102762186012527548522942922701130456649575806309713389655186166419253 :=
  FastJacobian.checkPrime (n := 102762186012527548522942922701130456649575806309713389655186166419253) (a := 102762186012527548522942922701130456649575806309713389652833306578741) (b := 102762186012527548522942922701130456649575806309711999171489059999541)
    (x := 65073328951835255060902038083143604409023100161247569303266792663110) (y := 48841658127370074402405182168174608597798142499996160682913923874796) (d := 32034192370705133966543153350583948099039748910418838191297212962809) (q := 81877275651946028520455378478304767644765044062278728723057) case46prime3 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case46prime1 : Nat.Prime 4007725254488574392394773985344087884817420701741451862423760382180929 :=
  FastJacobian.checkPrime (n := 4007725254488574392394773985344087884817420701741451862423760382180929) (a := 0) (b := 2153284116144796772831288798128026155059006688764412545394341892626565)
    (x := 5992546737529863479742670573764541981386558005221450073759467893995) (y := 3062832198959344945442287320372581071305834632680487767949529738345002) (d := 257068175044357238800527324121841467494492191171547918998297792996548) (q := 102762186012527548522942922701130456649575806309713389655186166419253) case46prime2 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case46prime0 : Nat.Prime 14828583441607725251860663745773125172223692829694579836880951329396213641 :=
  FastJacobian.checkPrime (n := 14828583441607725251860663745773125172223692829694579836880951329396213641) (a := 11685855996250269737355141425286266282452130589510632286644356283072020712) (b := 0)
    (x := 5409620565602126072447028911493474581279904612764669959620198760859819890) (y := 526537989306629433913199092119253688464961832586510155611116955069180450) (d := 2921463999062567434338785356321566570613032647377658071661089070768005178) (q := 4007725254488574392394773985344087884817420701741451862423760382180929) case46prime1 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem good46 : OMA.S_oeis_a371512.Good 46 14828583441607725251860663745773125172223692829694579836880951329396213641 := by
  refine ⟨case46prime0, ?_⟩
  rw [show Nat.digits 46 14828583441607725251860663745773125172223692829694579836880951329396213641 = [43, 41, 40, 44, 42, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1] by decide +kernel]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem witness46 : ∃ p : Nat, OMA.S_oeis_a371512.Good 46 p ∧
    (if 46 % 4 = 3 then p / 46 ^ (46 - 4) < 46 ^ 2 + 2 * 46 + 3
     else p / 46 ^ (46 - 3) < 46 + 2) :=
  ⟨14828583441607725251860663745773125172223692829694579836880951329396213641, good46, by decide +kernel⟩

private theorem prime_67 : Nat.Prime 67 := by decide +kernel

private theorem prime_641 : Nat.Prime 641 := by
  refine primeFromResidues 641 3 [(2, 7), (5, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 641 (641 - 1) 640 1 (by decide +kernel)
      (certifyPower 3 640 641 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact remainderNotOneAtExponent 3 641
        ((641 - 1) / ((2, 7) : ℕ × ℕ).1) 320 640 (by decide +kernel)
        (certifyPower 3 320 641 640 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 641
        ((641 - 1) / ((5, 1) : ℕ × ℕ).1) 128 357 (by decide +kernel)
        (certifyPower 3 128 641 357 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact prime_2
    · exact prime_5

private theorem prime_2531 : Nat.Prime 2531 := by
  refine primeFromResidues 2531 2 [(2, 1), (5, 1), (11, 1), (23, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 2531 (2531 - 1) 2530 1 (by decide +kernel)
      (certifyPower 2 2530 2531 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 2531
        ((2531 - 1) / ((2, 1) : ℕ × ℕ).1) 1265 2530 (by decide +kernel)
        (certifyPower 2 1265 2531 2530 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2531
        ((2531 - 1) / ((5, 1) : ℕ × ℕ).1) 506 232 (by decide +kernel)
        (certifyPower 2 506 2531 232 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2531
        ((2531 - 1) / ((11, 1) : ℕ × ℕ).1) 230 1055 (by decide +kernel)
        (certifyPower 2 230 2531 1055 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2531
        ((2531 - 1) / ((23, 1) : ℕ × ℕ).1) 110 217 (by decide +kernel)
        (certifyPower 2 110 2531 217 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_23

private theorem prime_460643 : Nat.Prime 460643 := by
  refine primeFromResidues 460643 2 [(2, 1), (7, 1), (13, 1), (2531, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 460643 (460643 - 1) 460642 1 (by decide +kernel)
      (certifyPower 2 460642 460643 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 460643
        ((460643 - 1) / ((2, 1) : ℕ × ℕ).1) 230321 460642 (by decide +kernel)
        (certifyPower 2 230321 460643 460642 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 460643
        ((460643 - 1) / ((7, 1) : ℕ × ℕ).1) 65806 1018 (by decide +kernel)
        (certifyPower 2 65806 460643 1018 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 460643
        ((460643 - 1) / ((13, 1) : ℕ × ℕ).1) 35434 426561 (by decide +kernel)
        (certifyPower 2 35434 460643 426561 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 460643
        ((460643 - 1) / ((2531, 1) : ℕ × ℕ).1) 182 208409 (by decide +kernel)
        (certifyPower 2 182 460643 208409 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_2531

private theorem prime_1181088653 : Nat.Prime 1181088653 := by
  refine primeFromResidues 1181088653 2 [(2, 2), (641, 1), (460643, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 1181088653 (1181088653 - 1) 1181088652 1 (by decide +kernel)
      (certifyPower 2 1181088652 1181088653 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 1181088653
        ((1181088653 - 1) / ((2, 2) : ℕ × ℕ).1) 590544326 1181088652 (by decide +kernel)
        (certifyPower 2 590544326 1181088653 1181088652 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1181088653
        ((1181088653 - 1) / ((641, 1) : ℕ × ℕ).1) 1842572 712810071 (by decide +kernel)
        (certifyPower 2 1842572 1181088653 712810071 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1181088653
        ((1181088653 - 1) / ((460643, 1) : ℕ × ℕ).1) 2564 877936793 (by decide +kernel)
        (certifyPower 2 2564 1181088653 877936793 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_641
    · exact prime_460643

private theorem prime_949595277013 : Nat.Prime 949595277013 := by
  refine primeFromResidues 949595277013 5 [(2, 2), (3, 1), (67, 1), (1181088653, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 949595277013 (949595277013 - 1) 949595277012 1 (by decide +kernel)
      (certifyPower 5 949595277012 949595277013 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 949595277013
        ((949595277013 - 1) / ((2, 2) : ℕ × ℕ).1) 474797638506 949595277012 (by decide +kernel)
        (certifyPower 5 474797638506 949595277013 949595277012 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 949595277013
        ((949595277013 - 1) / ((3, 1) : ℕ × ℕ).1) 316531759004 285130333266 (by decide +kernel)
        (certifyPower 5 316531759004 949595277013 285130333266 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 949595277013
        ((949595277013 - 1) / ((67, 1) : ℕ × ℕ).1) 14173063836 454865089612 (by decide +kernel)
        (certifyPower 5 14173063836 949595277013 454865089612 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 949595277013
        ((949595277013 - 1) / ((1181088653, 1) : ℕ × ℕ).1) 804 327120476557 (by decide +kernel)
        (certifyPower 5 804 949595277013 327120476557 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_1181088653

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case47prime7 : Nat.Prime 47823793668824129329 :=
  FastJacobian.checkPrime (n := 47823793668824129329) (a := 0) (b := 21347139131606867577)
    (x := 42207743982634075553) (y := 36807024403254750018) (d := 30477948689445570151) (q := 949595277013) prime_949595277013 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case47prime6 : Nat.Prime 41172269150177916586073923 :=
  FastJacobian.checkPrime (n := 41172269150177916586073923) (a := 0) (b := 1)
    (x := 37902887222580541618604858) (y := 15853971791062406974400627) (d := 3049797714827993821190661) (q := 47823793668824129329) case47prime7 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case47prime5 : Nat.Prime 7540188952299197779193130742742591941 :=
  FastJacobian.checkPrime (n := 7540188952299197779193130742742591941) (a := 0) (b := 2295596940589137933327266299424312712)
    (x := 5640900592853781475365613306430240304) (y := 557555790038768366623598167667381544) (d := 6929951745938710167815532197518344425) (q := 41172269150177916586073923) case47prime6 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case47prime4 : Nat.Prime 81415490688980337143868975363150829862664550693 :=
  FastJacobian.checkPrime (n := 81415490688980337143868975363150829862664550693) (a := 71883325917312445177526937824039169793467206727) (b := 0)
    (x := 3311766188054358232326459537419730746146375415) (y := 22811916918231730382974747770353845948467256621) (d := 38324704151573195580348978296797499914032939355) (q := 7540188952299197779193130742742591941) case47prime5 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case47prime3 : Nat.Prime 53334312746403595808615478400976356522316011975433831721313 :=
  FastJacobian.checkPrime (n := 53334312746403595808615478400976356522316011975433831721313) (a := 0) (b := 26230715648787716128603786674919392756071467466200794117239)
    (x := 35871956290869891983256516010735325386336422945108551673032) (y := 32680678805166429982932342128451127709699306185507172220110) (d := 10629412305318653149483352398903621784011795381852524248370) (q := 81415490688980337143868975363150829862664550693) case47prime4 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case47prime2 : Nat.Prime 27360502438905044649819740419701066859726924142656119974212519 :=
  FastJacobian.checkPrime (n := 27360502438905044649819740419701066859726924142656119974212519) (a := 0) (b := 1100141449248427420170911803699795799469039389172378077387123)
    (x := 6399748548518578952032356840685488054937640032843082051810659) (y := 19063574923759805198862703477902119361684573323776343980655318) (d := 4800412030390199840791297941819068908942173260704903424460295) (q := 53334312746403595808615478400976356522316011975433831721313) case47prime3 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case47prime1 : Nat.Prime 1643189694973320266534224150385985117873599025468696632291047742989 :=
  FastJacobian.checkPrime (n := 1643189694973320266534224150385985117873599025468696632291047742989) (a := 0) (b := 933668591150549671396259622703036341005806523412182286229647742399)
    (x := 1317888442815773957642121008729942696584079008651867706547232374040) (y := 1156444323652700567887907674603665590265079262039647282312699747986) (d := 1601619496948586902886920783931124794460445072309264339107969371636) (q := 27360502438905044649819740419701066859726924142656119974212519) case47prime2 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case47prime0 : Nat.Prime 1831855436463390610579824194460418934380074782769275300512665571593201040391 :=
  FastJacobian.checkPrime (n := 1831855436463390610579824194460418934380074782769275300512665571593201040391) (a := 1831855436463390610579824194460418934380074782769275235510953589536105872391) (b := 6378745995050415640528904257536000)
    (x := 1789177125984125748916925693067895943040509433636564715093518905211177518933) (y := 372378639998165989329752234414690633761080157306413886592467318176269053353) (d := 54938092222401463750162213622480063519708583654050446253239215134123953693) (q := 1643189694973320266534224150385985117873599025468696632291047742989) case47prime1 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem good47 : OMA.S_oeis_a371512.Good 47 1831855436463390610579824194460418934380074782769275300512665571593201040391 := by
  refine ⟨case47prime0, ?_⟩
  rw [show Nat.digits 47 1831855436463390610579824194460418934380074782769275300512665571593201040391 = [44, 43, 45, 42, 40, 41, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 2, 1] by decide +kernel]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem witness47 : ∃ p : Nat, OMA.S_oeis_a371512.Good 47 p ∧
    (if 47 % 4 = 3 then p / 47 ^ (47 - 4) < 47 ^ 2 + 2 * 47 + 3
     else p / 47 ^ (47 - 3) < 47 + 2) :=
  ⟨1831855436463390610579824194460418934380074782769275300512665571593201040391, good47, by decide +kernel⟩

private theorem prime_5741 : Nat.Prime 5741 := by
  refine primeFromResidues 5741 2 [(2, 2), (5, 1), (7, 1), (41, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 5741 (5741 - 1) 5740 1 (by decide +kernel)
      (certifyPower 2 5740 5741 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 5741
        ((5741 - 1) / ((2, 2) : ℕ × ℕ).1) 2870 5740 (by decide +kernel)
        (certifyPower 2 2870 5741 5740 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 5741
        ((5741 - 1) / ((5, 1) : ℕ × ℕ).1) 1148 1229 (by decide +kernel)
        (certifyPower 2 1148 5741 1229 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 5741
        ((5741 - 1) / ((7, 1) : ℕ × ℕ).1) 820 457 (by decide +kernel)
        (certifyPower 2 820 5741 457 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 5741
        ((5741 - 1) / ((41, 1) : ℕ × ℕ).1) 140 371 (by decide +kernel)
        (certifyPower 2 140 5741 371 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_41

private theorem prime_2251 : Nat.Prime 2251 := by
  refine primeFromResidues 2251 7 [(2, 1), (3, 2), (5, 3)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 2251 (2251 - 1) 2250 1 (by decide +kernel)
      (certifyPower 7 2250 2251 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 2251
        ((2251 - 1) / ((2, 1) : ℕ × ℕ).1) 1125 2250 (by decide +kernel)
        (certifyPower 7 1125 2251 2250 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 2251
        ((2251 - 1) / ((3, 2) : ℕ × ℕ).1) 750 708 (by decide +kernel)
        (certifyPower 7 750 2251 708 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 2251
        ((2251 - 1) / ((5, 3) : ℕ × ℕ).1) 450 2014 (by decide +kernel)
        (certifyPower 7 450 2251 2014 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5

private theorem prime_53 : Nat.Prime 53 := by decide +kernel

private theorem prime_61 : Nat.Prime 61 := by decide +kernel

private theorem prime_1842811 : Nat.Prime 1842811 := by
  refine primeFromResidues 1842811 11 [(2, 1), (3, 1), (5, 1), (19, 1), (53, 1), (61, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 1842811 (1842811 - 1) 1842810 1 (by decide +kernel)
      (certifyPower 11 1842810 1842811 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 1842811
        ((1842811 - 1) / ((2, 1) : ℕ × ℕ).1) 921405 1842810 (by decide +kernel)
        (certifyPower 11 921405 1842811 1842810 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1842811
        ((1842811 - 1) / ((3, 1) : ℕ × ℕ).1) 614270 1831212 (by decide +kernel)
        (certifyPower 11 614270 1842811 1831212 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1842811
        ((1842811 - 1) / ((5, 1) : ℕ × ℕ).1) 368562 549927 (by decide +kernel)
        (certifyPower 11 368562 1842811 549927 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1842811
        ((1842811 - 1) / ((19, 1) : ℕ × ℕ).1) 96990 1809661 (by decide +kernel)
        (certifyPower 11 96990 1842811 1809661 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1842811
        ((1842811 - 1) / ((53, 1) : ℕ × ℕ).1) 34770 142511 (by decide +kernel)
        (certifyPower 11 34770 1842811 142511 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1842811
        ((1842811 - 1) / ((61, 1) : ℕ × ℕ).1) 30210 949295 (by decide +kernel)
        (certifyPower 11 30210 1842811 949295 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_53
    · exact prime_61

private theorem prime_190815707807 : Nat.Prime 190815707807 := by
  refine primeFromResidues 190815707807 5 [(2, 1), (23, 1), (2251, 1), (1842811, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 190815707807 (190815707807 - 1) 190815707806 1 (by decide +kernel)
      (certifyPower 5 190815707806 190815707807 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 190815707807
        ((190815707807 - 1) / ((2, 1) : ℕ × ℕ).1) 95407853903 190815707806 (by decide +kernel)
        (certifyPower 5 95407853903 190815707807 190815707806 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 190815707807
        ((190815707807 - 1) / ((23, 1) : ℕ × ℕ).1) 8296335122 186819859634 (by decide +kernel)
        (certifyPower 5 8296335122 190815707807 186819859634 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 190815707807
        ((190815707807 - 1) / ((2251, 1) : ℕ × ℕ).1) 84769306 82538755807 (by decide +kernel)
        (certifyPower 5 84769306 190815707807 82538755807 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 190815707807
        ((190815707807 - 1) / ((1842811, 1) : ℕ × ℕ).1) 103546 101853792700 (by decide +kernel)
        (certifyPower 5 103546 190815707807 101853792700 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_2251
    · exact prime_1842811

private theorem prime_2944631366261725057 : Nat.Prime 2944631366261725057 := by
  refine primeFromResidues 2944631366261725057 5 [(2, 7), (3, 1), (7, 1), (5741, 1), (190815707807, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 2944631366261725057 (2944631366261725057 - 1) 2944631366261725056 1 (by decide +kernel)
      (certifyPower 5 2944631366261725056 2944631366261725057 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 2944631366261725057
        ((2944631366261725057 - 1) / ((2, 7) : ℕ × ℕ).1) 1472315683130862528 2944631366261725056 (by decide +kernel)
        (certifyPower 5 1472315683130862528 2944631366261725057 2944631366261725056 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 2944631366261725057
        ((2944631366261725057 - 1) / ((3, 1) : ℕ × ℕ).1) 981543788753908352 1763499805989704678 (by decide +kernel)
        (certifyPower 5 981543788753908352 2944631366261725057 1763499805989704678 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 2944631366261725057
        ((2944631366261725057 - 1) / ((7, 1) : ℕ × ℕ).1) 420661623751675008 1373835848024111776 (by decide +kernel)
        (certifyPower 5 420661623751675008 2944631366261725057 1373835848024111776 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 2944631366261725057
        ((2944631366261725057 - 1) / ((5741, 1) : ℕ × ℕ).1) 512912622585216 504960712367345027 (by decide +kernel)
        (certifyPower 5 512912622585216 2944631366261725057 504960712367345027 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 2944631366261725057
        ((2944631366261725057 - 1) / ((190815707807, 1) : ℕ × ℕ).1) 15431808 1629150577280321115 (by decide +kernel)
        (certifyPower 5 15431808 2944631366261725057 1629150577280321115 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_5741
    · exact prime_190815707807

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case48prime7 : Nat.Prime 1014391284175546727902164434329 :=
  FastJacobian.checkPrime (n := 1014391284175546727902164434329) (a := 0) (b := 761629179072892322498751548079)
    (x := 763361917055352127999966679386) (y := 885890341875008767880370094856) (d := 190805179878570336284119443246) (q := 2944631366261725057) prime_2944631366261725057 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case48prime6 : Nat.Prime 1625950707673339021187947283598802006174101121 :=
  FastJacobian.checkPrime (n := 1625950707673339021187947283598802006174101121) (a := 0) (b := 328375278623218250096281732744240740206218078)
    (x := 221744592265854397121927274508926749973009713) (y := 1433963102090258350950627141192685680330079576) (d := 452125231716623117695342779513105952762316305) (q := 1014391284175546727902164434329) case48prime7 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case48prime5 : Nat.Prime 50345937712397269452063592950146800321856152364569 :=
  FastJacobian.checkPrime (n := 50345937712397269452063592950146800321856152364569) (a := 0) (b := 37862049698896570619917846818844655679865041893219)
    (x := 24864409074711355050898465213045214201337367099109) (y := 11042252472323674782462822842582654427064395621282) (d := 21043555393299788960758102615364372863019677391859) (q := 1625950707673339021187947283598802006174101121) case48prime6 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case48prime4 : Nat.Prime 19905776852727632395956903384090183777689912625939535549 :=
  FastJacobian.checkPrime (n := 19905776852727632395956903384090183777689912625939535549) (a := 1) (b := 0)
    (x := 17686832782939482516770468685289055590517663798181507008) (y := 8231031448805936404493815909734223930763274054639995778) (d := 14929332639545724296967677538067637833267434469454651662) (q := 50345937712397269452063592950146800321856152364569) case48prime5 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case48prime3 : Nat.Prime 9829315692637974825197341562794298902098805218066200741590627939 :=
  FastJacobian.checkPrime (n := 9829315692637974825197341562794298902098805218066200741590627939) (a := 0) (b := 6027921289414986373050069205201781938356412439743621226385658008)
    (x := 1271448621653684456181291320889371097397619512902632462467716600) (y := 5498146577254648682619869824548883381561341876499759450141862145) (d := 7866010189828674481244590377055732300689136573519205991330185069) (q := 19905776852727632395956903384090183777689912625939535549) case48prime4 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case48prime2 : Nat.Prime 506075873061806281642569077494479570968726023663711946464671877911065683 :=
  FastJacobian.checkPrime (n := 506075873061806281642569077494479570968726023663711946464671877911065683) (a := 0) (b := 255671094848084996667852820404989216882342063976760142828443345121245865)
    (x := 323584594396588980891027367452020665909032807426108948566260115476163431) (y := 489153312830393268669907292250995430611432593294942253710038981455007471) (d := 28513645908243423889074650615425510595220320596694661129722809372595569) (q := 9829315692637974825197341562794298902098805218066200741590627939) case48prime3 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case48prime1 : Nat.Prime 341601214316719240108734127308773710419124593761760340929588309381852478717 :=
  FastJacobian.checkPrime (n := 341601214316719240108734127308773710419124593761760340929588309381852478717) (a := 3391094784) (b := 328040194004349111445098337447323555907508234612397082362905063635335494530)
    (x := 112649443415552291816974033535663180665096663855892917376095300643102524977) (y := 334295021698619881882579044056605323801374662461063414955104520379254971136) (d := 170353652972913502176008422807352739404761288245321664959166573892293249806) (q := 506075873061806281642569077494479570968726023663711946464671877911065683) case48prime2 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem case48prime0 : Nat.Prime 222040789305867506070677182750702911772865811202984378803682442098541773730873 :=
  FastJacobian.checkPrime (n := 222040789305867506070677182750702911772865811202984378803682442098541773730873) (a := 112301630820887287934333847903670561726109722959397881217455156534753136084599) (b := 0)
    (x := 48520481099710709377318852936819913578800141287126133794694081524210216619890) (y := 59720464489150880614105016143709987709233759645061290787725862087633890119199) (d := 138455184274178807569424425087109543398121927662388813798398042440218046277005) (q := 341601214316719240108734127308773710419124593761760340929588309381852478717) case48prime1 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem good48 : OMA.S_oeis_a371512.Good 48 222040789305867506070677182750702911772865811202984378803682442098541773730873 := by
  refine ⟨case48prime0, ?_⟩
  rw [show Nat.digits 48 222040789305867506070677182750702911772865811202984378803682442098541773730873 = [41, 43, 44, 46, 45, 42, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1] by decide +kernel]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem witness48 : ∃ p : Nat, OMA.S_oeis_a371512.Good 48 p ∧
    (if 48 % 4 = 3 then p / 48 ^ (48 - 4) < 48 ^ 2 + 2 * 48 + 3
     else p / 48 ^ (48 - 3) < 48 + 2) :=
  ⟨222040789305867506070677182750702911772865811202984378803682442098541773730873, good48, by decide +kernel⟩

end OMA.A371512OrderedWitnesses

open OMA.A371512OrderedWitnesses in
theorem OMA.solution : OMA.R_oeis_a371512_R1_H2_R1.H2 := by
  intro n hlo hhi
  interval_cases n

  · exact witness45

  · exact witness46

  · exact witness47

  · exact witness48
