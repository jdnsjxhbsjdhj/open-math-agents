import OMAReductions.R_OeisA69922_conjecture_R1_H2_R3
import Mathlib

-- Step OeisA69922.conjecture.R1.H2.R3.H1: hypothesis H1 of reduction OeisA69922.conjecture.R1.H2.R3
-- Credit: @mattdax
-- H1 := ∀ n : ℕ, 9 < n → n ≤ 76 → 1 ≤ OeisA69922.a n

/-!
# Explicit primes in the intervals of OEIS A069922

For each n the certificate proves a prime lies between n^n and n^n + n², endpoints included.
-/

-- Each interval contains the displayed witness. The remaining primes are
-- auxiliary factors in the certificates. No prime tables are assumed.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/208838 (via LTS Wiki)
-- Credit: @thread3d
-- Reuse the Pocklington verifier from oeis-a056826.R1.H1, itself adapted from OeisA38771.
-- The certificate data and the interval proofs below are new.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/244043 (via LTS Wiki)
-- Credit: @scsa007316
-- The elliptic curve and point-count lemmas are adapted from the HexECPP and
-- HexECPPTheory development, Copyright (c) 2026 Lean FRO, LLC, Apache 2.0, via
-- OeisA231577.conjecture.R1.H1.R1.H2.R1.H1 through H4 and oeis-a113890.R1.H1.R1.H4.R1.H2.
-- The Jacobian verifier certifies prime orders for the extra chains obtained from PARI/GP.

namespace Hex.ECPP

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

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm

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

theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

end Hex.ECPP

namespace JacECPP

open WeierstrassCurve Hex.ECPP

/-- Jacobian doubling on `y^2 = x^3 + a x + b` modulo `n`; no division. -/
def jdbl (n a X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let YY := Y*Y % n
  let S := X*(4*YY) % n
  let ZZ := Z*Z % n
  let M := (3*(X*X % n) + a*(ZZ*ZZ % n)) % n
  let X3 := (M*M + 2*(n - S)) % n
  (X3, (M*(S + n - X3) + 8*(n - YY*YY % n)) % n, Y*(2*Z) % n)

/-- Mixed addition of the Jacobian point `(X, Y, Z)` and the affine point `(x, y)`. -/
def jadd (n x y X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let ZZ := Z*Z % n
  let H := x*ZZ % n + (n - X)
  let r := (y*Z % n)*ZZ % n + (n - Y)
  let HH := H*H % n
  let HHH := H*HH % n
  let V := X*HH % n
  let X3 := (r*r + (n - HHH) + 2*(n - V)) % n
  (X3, (r*(V + n - X3) + (n - Y*HHH % n)) % n, Z*H % n)

/-- One binary digit of the scalar: double, then add the base point if the digit is set. -/
def jstep (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let d := jdbl n a s.1 s.2.1 s.2.2
  cond (q.testBit k) (jadd n x y d.1 d.2.1 d.2.2) d

/-- Process the digits `k-1, ..., 0` of `q`. Stops early when the third coordinate vanishes. -/
def lad (n a x y q : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, s => s
  | k+1, s =>
    let t := jstep n a x y q k s
    cond (Nat.beq t.2.2 0) t (lad n a x y q k t)

section field

variable {p n a b : ℕ} [Fact p.Prime]

theorem cast_n (hp : p ∣ n) : ((n : ℕ) : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff n p).mpr hp

theorem cast_nsub (hp : p ∣ n) {t : ℕ} (h : t ≤ n) : (((n - t : ℕ)) : ZMod p) = -(t : ZMod p) := by
  rw [Nat.cast_sub h, cast_n hp, zero_sub]

theorem cast_addnsub (hp : p ∣ n) {t : ℕ} (u : ℕ) (h : t ≤ n) :
    (((u + n - t : ℕ)) : ZMod p) = (u : ZMod p) - t := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, cast_n hp, add_zero]

/-- The Jacobian triple `s` represents the affine point `V` over `ZMod p`; coordinates are reduced. -/
def Inv (p n a b : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point) : Prop :=
  s.1 < n ∧ s.2.1 < n ∧
  ∃ (x y : ZMod p) (h : (shortCurve p a b).toAffine.Nonsingular x y),
    V = .some _ _ h ∧ (s.2.2 : ZMod p) ≠ 0 ∧
      (s.1 : ZMod p) = x * (s.2.2 : ZMod p)^2 ∧ (s.2.1 : ZMod p) = y * (s.2.2 : ZMod p)^3

theorem jdbl_Z (hp : p ∣ n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.2 : ZMod p) = 2 * (Y : ZMod p) * Z := by
  simp only [jdbl, cast_mod hp, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem jdbl_X (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1]
  ring

theorem jdbl_Y (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4) *
        (4 * X * (Y : ZMod p)^2 - ((3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2))
        - 8 * (Y : ZMod p)^4 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1,
    cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem two_ne (hp3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  omega

theorem jdbl_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hz : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jdbl n a X Y Z) (V + V) := by
  obtain ⟨-, -, x, y, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY
  have h2 := two_ne (p := p) hp3
  rw [jdbl_Z hp] at hz
  have hYne : (Y : ZMod p) ≠ 0 := by
    intro h0; apply hz; rw [h0]; ring
  have hy : y ≠ 0 := by
    intro h0; apply hYne; rw [hY, h0]; ring
  have hneg : y ≠ (shortCurve p a b).toAffine.negY x y := by
    intro e
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero] at e
    have : (2 : ZMod p) * y = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact h2 h
    · exact hy h
  have hxy' : ¬(x = x ∧ y = (shortCurve p a b).toAffine.negY x y) := fun e => hneg e.2
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x x y y := ⟨_, rfl⟩
  have hℓ : ℓ * (2 * y) = 3 * x^2 + a := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hneg]
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero, mul_zero, add_zero]
    have hd : y - -y = 2 * y := by ring
    rw [hd, div_mul_cancel₀ _ (mul_ne_zero h2 hy)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hxy hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jdbl_Z hp]; exact hz
  · rw [jdbl_X hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^8) * (3 * x^2 + a + 2 * y * ℓ)) * hℓ
  · rw [jdbl_Y hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^12) *
      (12 * x * y^2 - (3 * x^2 + a)^2 - (3 * x^2 + a) * (2 * y * ℓ) - (2 * y * ℓ)^2)) * hℓ

theorem jdbl_X_lt (hn : 0 < n) (X Y Z : ℕ) : (jdbl n a X Y Z).1 < n := Nat.mod_lt _ hn

theorem jadd_Z (hp : p ∣ n) (x y : ℕ) {X : ℕ} (Y Z : ℕ) (hX : X ≤ n) :
    ((jadd n x y X Y Z).2.2 : ZMod p) = (Z : ZMod p) * ((x : ZMod p) * (Z : ZMod p)^2 - X) := by
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, cast_nsub hp hX]
  ring

theorem jadd_X (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
        - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _)]
  ring

theorem jadd_Y (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).2.1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y) *
        (X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 -
          (((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
            - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2))
        - Y * ((x : ZMod p) * (Z : ZMod p)^2 - X)^3 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem jadd_inv (hp : p ∣ n) (hn : 0 < n) {x y X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jadd n x y X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jadd n x y X Y Z) (V + .some _ _ hW) := by
  obtain ⟨hXn, hYn, x₁, y₁, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY hXn hYn
  rw [jadd_Z hp x y Y Z hXn.le] at hz
  have hne : x₁ ≠ (x : ZMod p) := by
    intro e
    apply hz
    rw [hX, e]; ring
  have hxy' : ¬(x₁ = (x : ZMod p) ∧ y₁ = (shortCurve p a b).toAffine.negY x y) := fun e => hne e.1
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x₁ x y₁ y := ⟨_, rfl⟩
  have hℓ : ℓ * (x₁ - x) = y₁ - y := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_neg hne, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hW hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jadd_Z hp x y Y Z hXn.le]; exact hz
  · rw [jadd_X hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^6) * ((y₁ - y) + ℓ * (x₁ - x))) * hℓ
  · rw [jadd_Y hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^9) *
      ((y₁ - y)^2 + (y₁ - y) * (ℓ * (x₁ - x)) + (ℓ * (x₁ - x))^2 - 3 * x₁ * (x₁ - x)^2
        + (x₁ - x)^3)) * hℓ

theorem jstep_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b s V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jstep n a x y q k s)
      (V + V + (if q.testBit k then .some _ _ hW else 0)) := by
  obtain ⟨X, Y, Z⟩ := s
  unfold jstep at hz ⊢
  cases hb : q.testBit k
  · simp only [hb, cond_false, Bool.false_eq_true, if_false, add_zero] at hz ⊢
    exact jdbl_inv hp hn hp3 h hz
  · simp only [hb, cond_true, if_true] at hz ⊢
    have hd : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0 := by
      intro h0
      apply hz
      rw [jadd_Z hp x y _ _ (jdbl_X_lt hn X Y Z).le, h0, zero_mul]
    exact jadd_inv hp hn (jdbl_inv hp hn hp3 h hd) hW hz

theorem jstep_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    (h0 : (s.2.2 : ZMod p) = 0) : ((jstep n a x y q k s).2.2 : ZMod p) = 0 := by
  have hd : ((jdbl n a s.1 s.2.1 s.2.2).2.2 : ZMod p) = 0 := by
    rw [jdbl_Z hp, h0, mul_zero]
  unfold jstep
  cases hb : q.testBit k
  · simpa only [hb, cond_false] using hd
  · simp only [hb, cond_true]
    rw [jadd_Z hp x y _ _ (jdbl_X_lt hn _ _ _).le, hd, zero_mul]

theorem lad_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q : ℕ} :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ), (s.2.2 : ZMod p) = 0 →
      ((lad n a x y q k s).2.2 : ZMod p) = 0
  | 0, s, h0 => by simpa only [lad] using h0
  | k+1, s, h0 => by
    have ht := jstep_Z0 (a := a) (x := x) (y := y) (q := q) (k := k) hp hn h0
    unfold lad
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false]
      exact lad_Z0 hp hn k _ ht
    · simpa only [hb, cond_true] using ht

theorem lad_rep (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q : ℕ}
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p)) :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point),
      Inv p n a b s V → ((lad n a x y q k s).2.2 : ZMod p) ≠ 0 →
      Inv p n a b (lad n a x y q k s)
        ((2^k) • V + (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point))
  | 0, s, V, h, _ => by
    simpa only [lad, pow_zero, one_nsmul, Nat.mod_one, zero_nsmul, add_zero] using h
  | k+1, s, V, h, hz => by
    unfold lad at hz ⊢
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false] at hz ⊢
      have ht : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0 := fun h0 => hz (lad_Z0 hp hn k _ h0)
      have hstep := jstep_inv hp hn hp3 h hW ht
      have hrec := lad_rep hp hn hp3 hW k _ _ hstep hz
      have hscalar : (2^k) • (V + V + (if q.testBit k then
            (.some _ _ hW : (shortCurve p a b).toAffine.Point) else 0)) +
          (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) =
          (2^(k+1)) • V + (q % 2^(k+1)) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) := by
        rw [bit_mod_succ]
        cases hbit : q.testBit k
        · simp [pow_succ, mul_nsmul, nsmul_add, two_nsmul]
        · simp [pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
          abel
      rw [← hscalar]
      exact hrec
    · simp only [hb, cond_true] at hz
      exact absurd (by rw [Nat.eq_of_beq_eq_true hb, Nat.cast_zero]) hz

end field

/-- One ECPP link: `(x, y)` lies on `y^2 = x^3 + a x + b` modulo `n` (with `b` recovered from the
point), the curve is nonsingular, and `(q - 1) • (x, y) = -(x, y)` modulo every prime factor of `n`. -/
def jcheck (n a x y q : ℕ) : Bool :=
  let b := (y*y + (n - (x*x*x + a*x) % n)) % n
  let s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1)
  let ZZ := s.2.2*s.2.2 % n
  decide (3 < n) && (n % 6 == 1 || n % 6 == 5) && decide (x < n) && decide (y < n) &&
  decide (2 < q) &&
  (Nat.gcd ((4*a*a*a + 27*b*b) % n) n == 1) && decide (4*n < (q-1)*(q-1)) &&
  (Nat.gcd s.2.2 n == 1) && ((x*ZZ + (n - s.1)) % n == 0) &&
  (Nat.gcd ((y*s.2.2 % n)*ZZ + (n - s.2.1)) n == 1)

theorem cast_ne_zero_of_gcd {p n t : ℕ} (hpp : p.Prime) (hp : p ∣ n) (h : Nat.gcd t n = 1) :
    (t : ZMod p) ≠ 0 := by
  intro h0
  have hd : p ∣ t := (ZMod.natCast_eq_zero_iff t p).mp h0
  have := Nat.dvd_gcd hd hp
  rw [h] at this
  exact hpp.one_lt.ne' (Nat.dvd_one.mp this)

theorem log2_split {e : ℕ} (he : e ≠ 0) : 2 ^ Nat.log2 e + e % 2 ^ Nat.log2 e = e := by
  have h1 := Nat.log2_self_le he
  have h2 := Nat.lt_log2_self (n := e)
  have h3 : e - 2 ^ Nat.log2 e < 2 ^ Nat.log2 e := by
    rw [pow_succ] at h2; omega
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h3]
  omega

theorem jsound (n a x y q : ℕ) (hq : q.Prime) (h : jcheck n a x y q = true) : n.Prime := by
  simp only [jcheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn3, hm⟩, hxn⟩, hyn⟩, hq2⟩, hdisc⟩, hsize⟩, hgZ⟩, hH⟩, hgr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hp : p ∣ n := Nat.minFac_dvd n
  haveI : Fact p.Prime := ⟨hpp⟩
  have hn : 0 < n := by omega
  have hp3 := prime_divisor_gt_three hpp hp hm
  set b := (y*y + (n - (x*x*x + a*x) % n)) % n with hb
  set s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1) with hs
  have hbcast : (b : ZMod p) = (y : ZMod p)^2 - ((x : ZMod p)^3 + a * x) := by
    rw [hb, cast_mod hp, Nat.cast_add, cast_nsub hp (Nat.mod_lt _ hn).le, cast_mod hp]
    push_cast
    ring
  -- the curve is elliptic modulo p
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    have := cast_ne_zero_of_gcd hpp hp hdisc
    rw [cast_mod hp] at this
    intro h0
    apply this
    push_cast
    linear_combination h0
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hz' : ((16 : ℕ) : ZMod p) = 0 := by exact_mod_cast hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz'
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  haveI : (shortCurve p a b).toAffine.IsElliptic := by
    apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
    rw [WeierstrassCurve.Δ_of_isShortNF]
    dsimp [shortCurve]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr h16) hD)
  -- the base point
  have heq : (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [shortCurve]
    simp only [zero_mul, add_zero]
    rw [hbcast]
    ring
  have hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  let W : (shortCurve p a b).toAffine.Point := .some _ _ hW
  have hW0 : W ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hW
  have hinit : Inv p n a b (x, y, 1) W :=
    ⟨hxn, hyn, _, _, hW, rfl, by simp, by simp, by simp⟩
  have hZ : (s.2.2 : ZMod p) ≠ 0 := cast_ne_zero_of_gcd hpp hp hgZ
  have hrep := lad_rep hp hn hp3 hW (Nat.log2 (q-1)) _ _ hinit hZ
  have he : q - 1 ≠ 0 := by omega
  have hscal : (2 ^ Nat.log2 (q-1)) • W + ((q-1) % 2 ^ Nat.log2 (q-1)) • W = (q-1) • W := by
    rw [← add_nsmul, log2_split he]
  rw [hscal] at hrep
  obtain ⟨hXn, hYn, x₁, y₁, h₁, hV, -, hX, hY⟩ := hrep
  -- the final point has the abscissa of the base point and a different ordinate
  have hHc := congrArg (fun t : ℕ => (t : ZMod p)) hH
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at hHc
  rw [cast_nsub hp hXn.le, hX] at hHc
  have hx : x₁ = (x : ZMod p) := by
    have h0 : ((x : ZMod p) - x₁) * (s.2.2 : ZMod p)^2 = 0 := by linear_combination hHc
    rcases mul_eq_zero.mp h0 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hZ
  have hrc := cast_ne_zero_of_gcd hpp hp hgr
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul] at hrc
  rw [cast_nsub hp hYn.le, hY] at hrc
  have hy : y₁ ≠ (y : ZMod p) := by
    intro e
    apply hrc
    rw [e]; ring
  have hneg : y₁ = (shortCurve p a b).toAffine.negY x y :=
    (WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.left hW.left hx).resolve_left hy
  have hsum : (q - 1) • W + W = 0 := by
    rw [hV]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx hneg
  have hzero : q • W = 0 := by
    have e : q = (q - 1) + 1 := by omega
    rw [e, succ_nsmul]
    exact hsum
  have hl := prime_order_le_card hq hW0 hzero
  have hu := card_short_le p a b
  have hpn : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [pow_two] using this
  have hq1 : q - 1 ≤ 2 * p := by omega
  have : (q - 1) * (q - 1) ≤ 4 * n := by
    calc (q - 1) * (q - 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hq1 hq1
      _ = 4 * (p * p) := by ring
      _ ≤ 4 * n := by omega
  omega

end JacECPP

namespace PrimeIntervals69922

open Finset

private def pm (k b e m : ℕ) : ℕ :=
  match k with
  | 0 => 1 % m
  | d+1 =>
    let r := pm d b (e/128) m
    (r^128 % m * (b^(e%128) % m)) % m

private theorem pm_eq (k : ℕ) (b e m : ℕ) (he : e < 128^k) :
    pm k b e m = b^e % m := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp [pm]
  | succ k ih =>
    have hdiv : e / 128 < 128^k := by rw [pow_succ] at he; omega
    rw [pm,ih _ hdiv,← Nat.pow_mod,Nat.mod_mul_mod,Nat.mul_mod_mod,← pow_mul,← pow_add]
    rw [show e / 128 * 128 + e % 128 = e by omega]

-- Pocklington's criterion

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  set F := fprod fs with hFdef
  by_contra hN
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hsq; simp at hsq; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hFp : F ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfer
  have hFle : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
    omega
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

-- The kernel-checkable form

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 128 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (128 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

private theorem apEmpty : AllPrime [] := by simp [AllPrime]
private theorem apCons {q e : ℕ} {fs : List (ℕ × ℕ)} (hq : q.Prime) (ht : AllPrime fs) :
    AllPrime ((q,e)::fs) := ⟨hq,ht⟩

private theorem c0 : Nat.Prime 2 := by decide +kernel
private theorem c1 : Nat.Prime 3 := by decide +kernel
private theorem c2 : Nat.Prime 5 := by decide +kernel
private theorem c3 : Nat.Prime 7 := by decide +kernel
private theorem c4 : Nat.Prime 11 := by decide +kernel
private theorem c5 : Nat.Prime 13 := by decide +kernel
private theorem c6 : Nat.Prime 17 := by decide +kernel
private theorem c7 : Nat.Prime 19 := by decide +kernel
private theorem c8 : Nat.Prime 23 := by decide +kernel
private theorem c9 : Nat.Prime 29 := by decide +kernel
private theorem c10 : Nat.Prime 31 := by decide +kernel
private theorem c11 : Nat.Prime 37 := by decide +kernel
private theorem c12 : Nat.Prime 41 := by decide +kernel
private theorem c13 : Nat.Prime 43 := by decide +kernel
private theorem c14 : Nat.Prime 47 := by decide +kernel
private theorem c15 : Nat.Prime 59 := by decide +kernel
private theorem c16 : Nat.Prime 61 := by decide +kernel
private theorem c17 : Nat.Prime 67 := by decide +kernel
private theorem c18 : Nat.Prime 71 := by decide +kernel
private theorem c19 : Nat.Prime 73 := by decide +kernel
private theorem c20 : Nat.Prime 83 := by decide +kernel
private theorem c21 : Nat.Prime 89 := by decide +kernel
private theorem c22 : Nat.Prime 97 := by decide +kernel
private theorem c23 : Nat.Prime 101 := by decide +kernel
private theorem c24 : Nat.Prime 103 := by decide +kernel
private theorem c25 : Nat.Prime 107 := by decide +kernel
private theorem c26 : Nat.Prime 109 := by decide +kernel
private theorem c27 : Nat.Prime 113 := by decide +kernel
private theorem c28 : Nat.Prime 127 := by decide +kernel
private theorem c29 : Nat.Prime 131 := by decide +kernel
private theorem c30 : Nat.Prime 137 := by decide +kernel
private theorem c31 : Nat.Prime 139 := by decide +kernel
private theorem c32 : Nat.Prime 149 := by decide +kernel
private theorem c33 : Nat.Prime 151 := by decide +kernel
private theorem c34 : Nat.Prime 163 := by decide +kernel
private theorem c35 : Nat.Prime 167 := by decide +kernel
private theorem c36 : Nat.Prime 173 := by decide +kernel
private theorem c37 : Nat.Prime 193 := by decide +kernel
private theorem c38 : Nat.Prime 197 := by decide +kernel
private theorem c39 : Nat.Prime 199 := by decide +kernel
private theorem c40 : Nat.Prime 223 := by decide +kernel
private theorem c41 : Nat.Prime 233 := by decide +kernel
private theorem c42 : Nat.Prime 241 := by decide +kernel
private theorem c43 : Nat.Prime 269 := by decide +kernel
private theorem c44 : Nat.Prime 271 := by decide +kernel
private theorem c45 : Nat.Prime 283 := by decide +kernel
private theorem c46 : Nat.Prime 307 := by decide +kernel
private theorem c47 : Nat.Prime 311 := by decide +kernel
private theorem c48 : Nat.Prime 331 := by decide +kernel
private theorem c49 : Nat.Prime 347 := by decide +kernel
private theorem c50 : Nat.Prime 353 := by decide +kernel
private theorem c51 : Nat.Prime 373 := by decide +kernel
private theorem c52 : Nat.Prime 383 := by decide +kernel
private theorem c53 : Nat.Prime 401 := by decide +kernel
private theorem c54 : Nat.Prime 433 := by decide +kernel
private theorem c55 : Nat.Prime 443 := by decide +kernel
private theorem c56 : Nat.Prime 461 := by decide +kernel
private theorem c57 : Nat.Prime 487 := by decide +kernel
private theorem c58 : Nat.Prime 521 := by decide +kernel
private theorem c59 : Nat.Prime 523 := by decide +kernel
private theorem c60 : Nat.Prime 557 := by decide +kernel
private theorem c61 : Nat.Prime 563 := by decide +kernel
private theorem c62 : Nat.Prime 599 := by decide +kernel
private theorem c63 : Nat.Prime 631 := by decide +kernel
private theorem c64 : Nat.Prime 661 := by decide +kernel
private theorem c65 : Nat.Prime 709 := by decide +kernel
private theorem c66 : Nat.Prime 743 := by decide +kernel
private theorem c67 : Nat.Prime 751 := by decide +kernel
private theorem c68 : Nat.Prime 761 := by decide +kernel
private theorem c69 : Nat.Prime 929 := by decide +kernel
private theorem c70 : Nat.Prime 947 := by decide +kernel
private theorem c71 : Nat.Prime 971 := by decide +kernel
private theorem c72 : Nat.Prime 1013 := by decide +kernel
private theorem c73 : Nat.Prime 1033 := by decide +kernel
private theorem c74 : Nat.Prime 1061 := by decide +kernel
private theorem c75 : Nat.Prime 1093 := by decide +kernel
private theorem c76 : Nat.Prime 1103 := by decide +kernel
private theorem c77 : Nat.Prime 1117 := by decide +kernel
private theorem c78 : Nat.Prime 1123 := by decide +kernel
private theorem c79 : Nat.Prime 1129 := by decide +kernel
private theorem c80 : Nat.Prime 1217 := by decide +kernel
private theorem c81 : Nat.Prime 1231 := by decide +kernel
private theorem c82 : Nat.Prime 1277 := by decide +kernel
private theorem c83 : Nat.Prime 1321 := by decide +kernel
private theorem c84 : Nat.Prime 1381 := by decide +kernel
private theorem c85 : Nat.Prime 1481 := by decide +kernel
private theorem c86 : Nat.Prime 1553 := by decide +kernel
private theorem c87 : Nat.Prime 1783 := by decide +kernel
private theorem c88 : Nat.Prime 1801 := by decide +kernel
private theorem c89 : Nat.Prime 1823 := by decide +kernel
private theorem c90 : Nat.Prime 1873 := by decide +kernel
private theorem c91 : Nat.Prime 1931 := by decide +kernel
private theorem c92 : Nat.Prime 1949 := by decide +kernel
private theorem c93 : Nat.Prime 2003 := by decide +kernel

private theorem c94 : Nat.Prime 2207 :=
  pock_of _ 2 2 2 [(1103, 1)]
    (apCons c76 apEmpty) (by decide +kernel)

private theorem c95 : Nat.Prime 2411 :=
  pock_of _ 10 2 2 [(241, 1)]
    (apCons c42 apEmpty) (by decide +kernel)

private theorem c96 : Nat.Prime 2609 :=
  pock_of _ 16 2 2 [(163, 1)]
    (apCons c34 apEmpty) (by decide +kernel)

private theorem c97 : Nat.Prime 2659 :=
  pock_of _ 6 2 2 [(443, 1)]
    (apCons c55 apEmpty) (by decide +kernel)

private theorem c98 : Nat.Prime 2663 :=
  pock_of _ 2 2 2 [(11, 3)]
    (apCons c4 apEmpty) (by decide +kernel)

private theorem c99 : Nat.Prime 2963 :=
  pock_of _ 2 2 2 [(1481, 1)]
    (apCons c85 apEmpty) (by decide +kernel)

private theorem c100 : Nat.Prime 3011 :=
  pock_of _ 35 2 2 [(2, 1), (43, 1)]
    (apCons c0 (apCons c13 apEmpty)) (by decide +kernel)

private theorem c101 : Nat.Prime 3041 :=
  pock_of _ 19 3 2 [(2, 5), (5, 1)]
    (apCons c0 (apCons c2 apEmpty)) (by decide +kernel)

private theorem c102 : Nat.Prime 3257 :=
  pock_of _ 37 3 2 [(2, 3), (11, 1)]
    (apCons c0 (apCons c4 apEmpty)) (by decide +kernel)

private theorem c103 : Nat.Prime 3461 :=
  pock_of _ 20 2 2 [(173, 1)]
    (apCons c36 apEmpty) (by decide +kernel)

private theorem c104 : Nat.Prime 3719 :=
  pock_of _ 22 2 2 [(13, 2)]
    (apCons c5 apEmpty) (by decide +kernel)

private theorem c105 : Nat.Prime 3863 :=
  pock_of _ 2 2 2 [(1931, 1)]
    (apCons c91 apEmpty) (by decide +kernel)

private theorem c106 : Nat.Prime 3967 :=
  pock_of _ 6 2 2 [(661, 1)]
    (apCons c64 apEmpty) (by decide +kernel)

private theorem c107 : Nat.Prime 4007 :=
  pock_of _ 2 2 2 [(2003, 1)]
    (apCons c93 apEmpty) (by decide +kernel)

private theorem c108 : Nat.Prime 4051 :=
  pock_of _ 50 3 2 [(3, 4)]
    (apCons c1 apEmpty) (by decide +kernel)

private theorem c109 : Nat.Prime 4373 :=
  pock_of _ 4 2 2 [(1093, 1)]
    (apCons c75 apEmpty) (by decide +kernel)

private theorem c110 : Nat.Prime 4493 :=
  pock_of _ 4 2 2 [(1123, 1)]
    (apCons c78 apEmpty) (by decide +kernel)

private theorem c111 : Nat.Prime 4751 :=
  pock_of _ 38 3 2 [(5, 3)]
    (apCons c2 apEmpty) (by decide +kernel)

private theorem c112 : Nat.Prime 4943 :=
  pock_of _ 14 2 2 [(353, 1)]
    (apCons c50 apEmpty) (by decide +kernel)

private theorem c113 : Nat.Prime 5209 :=
  pock_of _ 21 11 2 [(2, 3), (31, 1)]
    (apCons c0 (apCons c10 apEmpty)) (by decide +kernel)

private theorem c114 : Nat.Prime 5683 :=
  pock_of _ 6 2 2 [(947, 1)]
    (apCons c70 apEmpty) (by decide +kernel)

private theorem c115 : Nat.Prime 5791 :=
  pock_of _ 30 2 2 [(193, 1)]
    (apCons c37 apEmpty) (by decide +kernel)

private theorem c116 : Nat.Prime 6367 :=
  pock_of _ 6 2 2 [(1061, 1)]
    (apCons c74 apEmpty) (by decide +kernel)

private theorem c117 : Nat.Prime 6949 :=
  pock_of _ 36 2 2 [(193, 1)]
    (apCons c37 apEmpty) (by decide +kernel)

private theorem c118 : Nat.Prime 7151 :=
  pock_of _ 26 3 2 [(5, 2), (11, 1)]
    (apCons c2 (apCons c4 apEmpty)) (by decide +kernel)

private theorem c119 : Nat.Prime 8011 :=
  pock_of _ 90 2 2 [(89, 1)]
    (apCons c21 apEmpty) (by decide +kernel)

private theorem c120 : Nat.Prime 9151 :=
  pock_of _ 75 3 2 [(2, 1), (61, 1)]
    (apCons c0 (apCons c16 apEmpty)) (by decide +kernel)

private theorem c121 : Nat.Prime 9203 :=
  pock_of _ 86 2 2 [(107, 1)]
    (apCons c25 apEmpty) (by decide +kernel)

private theorem c122 : Nat.Prime 11171 :=
  pock_of _ 10 2 2 [(1117, 1)]
    (apCons c77 apEmpty) (by decide +kernel)

private theorem c123 : Nat.Prime 11239 :=
  pock_of _ 6 2 2 [(1873, 1)]
    (apCons c90 apEmpty) (by decide +kernel)

private theorem c124 : Nat.Prime 11491 :=
  pock_of _ 30 2 2 [(383, 1)]
    (apCons c52 apEmpty) (by decide +kernel)

private theorem c125 : Nat.Prime 13451 :=
  pock_of _ 50 2 2 [(269, 1)]
    (apCons c43 apEmpty) (by decide +kernel)

private theorem c126 : Nat.Prime 18701 :=
  pock_of _ 68 2 3 [(5, 2), (11, 1)]
    (apCons c2 (apCons c4 apEmpty)) (by decide +kernel)

private theorem c127 : Nat.Prime 19211 :=
  pock_of _ 85 2 3 [(2, 1), (113, 1)]
    (apCons c0 (apCons c27 apEmpty)) (by decide +kernel)

private theorem c128 : Nat.Prime 19289 :=
  pock_of _ 8 2 3 [(2411, 1)]
    (apCons c95 apEmpty) (by decide +kernel)

private theorem c129 : Nat.Prime 19543 :=
  pock_of _ 6 2 3 [(3257, 1)]
    (apCons c102 apEmpty) (by decide +kernel)

private theorem c130 : Nat.Prime 21397 :=
  pock_of _ 12 2 3 [(1783, 1)]
    (apCons c87 apEmpty) (by decide +kernel)

private theorem c131 : Nat.Prime 22343 :=
  pock_of _ 2 2 3 [(11171, 1)]
    (apCons c122 apEmpty) (by decide +kernel)

private theorem c132 : Nat.Prime 23873 :=
  pock_of _ 64 2 3 [(373, 1)]
    (apCons c51 apEmpty) (by decide +kernel)

private theorem c133 : Nat.Prime 24107 :=
  pock_of _ 34 2 3 [(709, 1)]
    (apCons c65 apEmpty) (by decide +kernel)

private theorem c134 : Nat.Prime 25469 :=
  pock_of _ 4 2 3 [(6367, 1)]
    (apCons c116 apEmpty) (by decide +kernel)

private theorem c135 : Nat.Prime 25951 :=
  pock_of _ 150 2 3 [(173, 1)]
    (apCons c36 apEmpty) (by decide +kernel)

private theorem c136 : Nat.Prime 29131 :=
  pock_of _ 30 2 3 [(971, 1)]
    (apCons c71 apEmpty) (by decide +kernel)

private theorem c137 : Nat.Prime 30703 :=
  pock_of _ 102 2 3 [(7, 1), (43, 1)]
    (apCons c3 (apCons c13 apEmpty)) (by decide +kernel)

private theorem c138 : Nat.Prime 36161 :=
  pock_of _ 113 3 3 [(2, 6), (5, 1)]
    (apCons c0 (apCons c2 apEmpty)) (by decide +kernel)

private theorem c139 : Nat.Prime 36493 :=
  pock_of _ 12 2 3 [(3041, 1)]
    (apCons c101 apEmpty) (by decide +kernel)

private theorem c140 : Nat.Prime 37171 :=
  pock_of _ 70 3 3 [(3, 2), (59, 1)]
    (apCons c1 (apCons c15 apEmpty)) (by decide +kernel)

private theorem c141 : Nat.Prime 39301 :=
  pock_of _ 75 2 3 [(2, 2), (131, 1)]
    (apCons c0 (apCons c29 apEmpty)) (by decide +kernel)

private theorem c142 : Nat.Prime 39563 :=
  pock_of _ 151 2 3 [(2, 1), (131, 1)]
    (apCons c0 (apCons c29 apEmpty)) (by decide +kernel)

private theorem c143 : Nat.Prime 39623 :=
  pock_of _ 22 2 3 [(1801, 1)]
    (apCons c88 apEmpty) (by decide +kernel)

private theorem c144 : Nat.Prime 52181 :=
  pock_of _ 20 2 3 [(2609, 1)]
    (apCons c96 apEmpty) (by decide +kernel)

private theorem c145 : Nat.Prime 57037 :=
  pock_of _ 147 2 3 [(2, 2), (97, 1)]
    (apCons c0 (apCons c22 apEmpty)) (by decide +kernel)

private theorem c146 : Nat.Prime 63337 :=
  pock_of _ 168 2 3 [(13, 1), (29, 1)]
    (apCons c5 (apCons c9 apEmpty)) (by decide +kernel)

private theorem c147 : Nat.Prime 65447 :=
  pock_of _ 86 2 3 [(761, 1)]
    (apCons c68 apEmpty) (by decide +kernel)

private theorem c148 : Nat.Prime 67307 :=
  pock_of _ 146 2 3 [(461, 1)]
    (apCons c56 apEmpty) (by decide +kernel)

private theorem c149 : Nat.Prime 71347 :=
  pock_of _ 138 2 3 [(11, 1), (47, 1)]
    (apCons c4 (apCons c14 apEmpty)) (by decide +kernel)

private theorem c150 : Nat.Prime 71483 :=
  pock_of _ 206 2 3 [(347, 1)]
    (apCons c49 apEmpty) (by decide +kernel)

private theorem c151 : Nat.Prime 80111 :=
  pock_of _ 10 2 3 [(8011, 1)]
    (apCons c119 apEmpty) (by decide +kernel)

private theorem c152 : Nat.Prime 80251 :=
  pock_of _ 214 2 3 [(3, 1), (5, 3)]
    (apCons c1 (apCons c2 apEmpty)) (by decide +kernel)

private theorem c153 : Nat.Prime 104869 :=
  pock_of _ 108 2 3 [(971, 1)]
    (apCons c71 apEmpty) (by decide +kernel)

private theorem c154 : Nat.Prime 117259 :=
  pock_of _ 6 2 3 [(19543, 1)]
    (apCons c129 apEmpty) (by decide +kernel)

private theorem c155 : Nat.Prime 117937 :=
  pock_of _ 91 5 3 [(2, 4), (3, 4)]
    (apCons c0 (apCons c1 apEmpty)) (by decide +kernel)

private theorem c156 : Nat.Prime 126691 :=
  pock_of _ 246 2 3 [(5, 1), (103, 1)]
    (apCons c2 (apCons c24 apEmpty)) (by decide +kernel)

private theorem c157 : Nat.Prime 129221 :=
  pock_of _ 260 2 3 [(7, 1), (71, 1)]
    (apCons c3 (apCons c18 apEmpty)) (by decide +kernel)

private theorem c158 : Nat.Prime 131671 :=
  pock_of _ 315 3 3 [(2, 1), (11, 1), (19, 1)]
    (apCons c0 (apCons c4 (apCons c7 apEmpty))) (by decide +kernel)

private theorem c159 : Nat.Prime 144061 :=
  pock_of _ 60 2 3 [(7, 4)]
    (apCons c3 apEmpty) (by decide +kernel)

private theorem c160 : Nat.Prime 154057 :=
  pock_of _ 393 5 3 [(2, 3), (7, 2)]
    (apCons c0 (apCons c3 apEmpty)) (by decide +kernel)

private theorem c161 : Nat.Prime 160031 :=
  pock_of _ 130 2 3 [(1231, 1)]
    (apCons c81 apEmpty) (by decide +kernel)

private theorem c162 : Nat.Prime 169649 :=
  pock_of _ 368 2 3 [(461, 1)]
    (apCons c56 apEmpty) (by decide +kernel)

private theorem c163 : Nat.Prime 189041 :=
  pock_of _ 85 3 3 [(2, 4), (139, 1)]
    (apCons c0 (apCons c31 apEmpty)) (by decide +kernel)

private theorem c164 : Nat.Prime 237379 :=
  pock_of _ 6 2 3 [(39563, 1)]
    (apCons c142 apEmpty) (by decide +kernel)

private theorem c165 : Nat.Prime 255713 :=
  pock_of _ 131 3 3 [(2, 5), (61, 1)]
    (apCons c0 (apCons c16 apEmpty)) (by decide +kernel)

private theorem c166 : Nat.Prime 328213 :=
  pock_of _ 324 2 3 [(1013, 1)]
    (apCons c72 apEmpty) (by decide +kernel)

private theorem c167 : Nat.Prime 428083 :=
  pock_of _ 6 2 3 [(71347, 1)]
    (apCons c149 apEmpty) (by decide +kernel)

private theorem c168 : Nat.Prime 463363 :=
  pock_of _ 174 2 3 [(2663, 1)]
    (apCons c98 apEmpty) (by decide +kernel)

private theorem c169 : Nat.Prime 487649 :=
  pock_of _ 311 3 3 [(2, 5), (7, 2)]
    (apCons c0 (apCons c3 apEmpty)) (by decide +kernel)

private theorem c170 : Nat.Prime 508957 :=
  pock_of _ 84 2 3 [(73, 1), (83, 1)]
    (apCons c19 (apCons c20 apEmpty)) (by decide +kernel)

private theorem c171 : Nat.Prime 513529 :=
  pock_of _ 24 2 3 [(21397, 1)]
    (apCons c130 apEmpty) (by decide +kernel)

private theorem c172 : Nat.Prime 618269 :=
  pock_of _ 497 2 3 [(2, 2), (311, 1)]
    (apCons c0 (apCons c47 apEmpty)) (by decide +kernel)

private theorem c173 : Nat.Prime 681493 :=
  pock_of _ 732 2 3 [(7, 2), (19, 1)]
    (apCons c3 (apCons c7 apEmpty)) (by decide +kernel)

private theorem c174 : Nat.Prime 726629 :=
  pock_of _ 28 2 3 [(25951, 1)]
    (apCons c135 apEmpty) (by decide +kernel)

private theorem c175 : Nat.Prime 741457 :=
  pock_of _ 171 5 3 [(2, 4), (271, 1)]
    (apCons c0 (apCons c44 apEmpty)) (by decide +kernel)

private theorem c176 : Nat.Prime 888659 :=
  pock_of _ 886 3 3 [(17, 1), (59, 1)]
    (apCons c6 (apCons c15 apEmpty)) (by decide +kernel)

private theorem c177 : Nat.Prime 897497 :=
  pock_of _ 344 2 3 [(2609, 1)]
    (apCons c96 apEmpty) (by decide +kernel)

private theorem c178 : Nat.Prime 943153 :=
  pock_of _ 147 5 3 [(2, 4), (401, 1)]
    (apCons c0 (apCons c53 apEmpty)) (by decide +kernel)

private theorem c179 : Nat.Prime 1020853 :=
  pock_of _ 252 2 3 [(4051, 1)]
    (apCons c108 apEmpty) (by decide +kernel)

private theorem c180 : Nat.Prime 1115131 :=
  pock_of _ 30 2 3 [(37171, 1)]
    (apCons c140 apEmpty) (by decide +kernel)

private theorem c181 : Nat.Prime 1122241 :=
  pock_of _ 105 11 3 [(2, 6), (167, 1)]
    (apCons c0 (apCons c35 apEmpty)) (by decide +kernel)

private theorem c182 : Nat.Prime 1188601 :=
  pock_of _ 525 11 3 [(2, 3), (283, 1)]
    (apCons c0 (apCons c45 apEmpty)) (by decide +kernel)

private theorem c183 : Nat.Prime 1312853 :=
  pock_of _ 4 2 3 [(328213, 1)]
    (apCons c166 apEmpty) (by decide +kernel)

private theorem c184 : Nat.Prime 1349993 :=
  pock_of _ 56 2 3 [(24107, 1)]
    (apCons c133 apEmpty) (by decide +kernel)

private theorem c185 : Nat.Prime 1350773 :=
  pock_of _ 508 2 3 [(2659, 1)]
    (apCons c97 apEmpty) (by decide +kernel)

private theorem c186 : Nat.Prime 1731893 :=
  pock_of _ 68 2 3 [(25469, 1)]
    (apCons c134 apEmpty) (by decide +kernel)

private theorem c187 : Nat.Prime 1924889 :=
  pock_of _ 259 3 3 [(2, 3), (929, 1)]
    (apCons c0 (apCons c69 apEmpty)) (by decide +kernel)

private theorem c188 : Nat.Prime 2661089 :=
  pock_of _ 607 3 4 [(2, 5), (137, 1)]
    (apCons c0 (apCons c30 apEmpty)) (by decide +kernel)

private theorem c189 : Nat.Prime 2678681 :=
  pock_of _ 835 3 4 [(2, 3), (401, 1)]
    (apCons c0 (apCons c53 apEmpty)) (by decide +kernel)

private theorem c190 : Nat.Prime 2804293 :=
  pock_of _ 549 2 4 [(2, 2), (1277, 1)]
    (apCons c0 (apCons c82 apEmpty)) (by decide +kernel)

private theorem c191 : Nat.Prime 3298921 :=
  pock_of _ 555 7 4 [(2, 3), (743, 1)]
    (apCons c0 (apCons c66 apEmpty)) (by decide +kernel)

private theorem c192 : Nat.Prime 3782087 :=
  pock_of _ 902 2 4 [(7, 1), (599, 1)]
    (apCons c3 (apCons c62 apEmpty)) (by decide +kernel)

private theorem c193 : Nat.Prime 3930593 :=
  pock_of _ 1087 3 4 [(2, 5), (113, 1)]
    (apCons c0 (apCons c27 apEmpty)) (by decide +kernel)

private theorem c194 : Nat.Prime 4083463 :=
  pock_of _ 1098 2 4 [(3719, 1)]
    (apCons c104 apEmpty) (by decide +kernel)

private theorem c195 : Nat.Prime 5035073 :=
  pock_of _ 448 2 4 [(11239, 1)]
    (apCons c123 apEmpty) (by decide +kernel)

private theorem c196 : Nat.Prime 6253391 :=
  pock_of _ 1430 2 4 [(4373, 1)]
    (apCons c109 apEmpty) (by decide +kernel)

private theorem c197 : Nat.Prime 6418927 :=
  pock_of _ 162 2 4 [(39623, 1)]
    (apCons c143 apEmpty) (by decide +kernel)

private theorem c198 : Nat.Prime 6827087 :=
  pock_of _ 14 2 4 [(487649, 1)]
    (apCons c169 apEmpty) (by decide +kernel)

private theorem c199 : Nat.Prime 7208209 :=
  pock_of _ 1008 2 4 [(7151, 1)]
    (apCons c118 apEmpty) (by decide +kernel)

private theorem c200 : Nat.Prime 8719549 :=
  pock_of _ 12 2 4 [(726629, 1)]
    (apCons c174 apEmpty) (by decide +kernel)

private theorem c201 : Nat.Prime 9398113 :=
  pock_of _ 1317 5 4 [(2, 5), (223, 1)]
    (apCons c0 (apCons c40 apEmpty)) (by decide +kernel)

private theorem c202 : Nat.Prime 9605501 :=
  pock_of _ 500 2 4 [(19211, 1)]
    (apCons c127 apEmpty) (by decide +kernel)

private theorem c203 : Nat.Prime 12506783 :=
  pock_of _ 2 2 4 [(6253391, 1)]
    (apCons c196 apEmpty) (by decide +kernel)

private theorem c204 : Nat.Prime 14071081 :=
  pock_of _ 120 2 4 [(117259, 1)]
    (apCons c154 apEmpty) (by decide +kernel)

private theorem c205 : Nat.Prime 20714893 :=
  pock_of _ 1668 3 4 [(11, 1), (1129, 1)]
    (apCons c4 (apCons c79 apEmpty)) (by decide +kernel)

private theorem c206 : Nat.Prime 25209539 :=
  pock_of _ 34 2 4 [(741457, 1)]
    (apCons c175 apEmpty) (by decide +kernel)

private theorem c207 : Nat.Prime 30195173 :=
  pock_of _ 196 2 4 [(154057, 1)]
    (apCons c160 apEmpty) (by decide +kernel)

private theorem c208 : Nat.Prime 33002153 :=
  pock_of _ 2872 2 4 [(11491, 1)]
    (apCons c124 apEmpty) (by decide +kernel)

private theorem c209 : Nat.Prime 33922729 :=
  pock_of _ 504 2 4 [(67307, 1)]
    (apCons c148 apEmpty) (by decide +kernel)

private theorem c210 : Nat.Prime 34214071 :=
  pock_of _ 330 2 4 [(199, 1), (521, 1)]
    (apCons c39 (apCons c58 apEmpty)) (by decide +kernel)

private theorem c211 : Nat.Prime 38584187 :=
  pock_of _ 5926 3 4 [(17, 1), (383, 1)]
    (apCons c6 (apCons c52 apEmpty)) (by decide +kernel)

private theorem c212 : Nat.Prime 42705847 :=
  pock_of _ 2214 2 4 [(19289, 1)]
    (apCons c128 apEmpty) (by decide +kernel)

private theorem c213 : Nat.Prime 45751907 :=
  pock_of _ 74 2 4 [(618269, 1)]
    (apCons c172 apEmpty) (by decide +kernel)

private theorem c214 : Nat.Prime 48221479 :=
  pock_of _ 4842 2 4 [(23, 1), (433, 1)]
    (apCons c8 (apCons c54 apEmpty)) (by decide +kernel)

private theorem c215 : Nat.Prime 60361793 :=
  pock_of _ 64 2 4 [(943153, 1)]
    (apCons c178 apEmpty) (by decide +kernel)

private theorem c216 : Nat.Prime 65335409 :=
  pock_of _ 16 2 4 [(4083463, 1)]
    (apCons c194 apEmpty) (by decide +kernel)

private theorem c217 : Nat.Prime 83566933 :=
  pock_of _ 9132 2 4 [(9151, 1)]
    (apCons c120 apEmpty) (by decide +kernel)

private theorem c218 : Nat.Prime 109464259 :=
  pock_of _ 8574 2 4 [(17, 1), (751, 1)]
    (apCons c6 (apCons c67 apEmpty)) (by decide +kernel)

private theorem c219 : Nat.Prime 116298901 :=
  pock_of _ 900 2 4 [(129221, 1)]
    (apCons c157 apEmpty) (by decide +kernel)

private theorem c220 : Nat.Prime 122959189 :=
  pock_of _ 8613 2 4 [(2, 2), (43, 1), (83, 1)]
    (apCons c0 (apCons c13 (apCons c20 apEmpty))) (by decide +kernel)

private theorem c221 : Nat.Prime 128979197 :=
  pock_of _ 10709 2 4 [(2, 2), (3011, 1)]
    (apCons c0 (apCons c100 apEmpty)) (by decide +kernel)

private theorem c222 : Nat.Prime 213126269 :=
  pock_of _ 76 2 4 [(2804293, 1)]
    (apCons c190 apEmpty) (by decide +kernel)

private theorem c223 : Nat.Prime 217578523 :=
  pock_of _ 9114 2 4 [(23873, 1)]
    (apCons c132 apEmpty) (by decide +kernel)

private theorem c224 : Nat.Prime 236522999 :=
  pock_of _ 10586 2 4 [(22343, 1)]
    (apCons c131 apEmpty) (by decide +kernel)

private theorem c225 : Nat.Prime 279031453 :=
  pock_of _ 9948 2 5 [(7, 1), (4007, 1)]
    (apCons c3 (apCons c107 apEmpty)) (by decide +kernel)

private theorem c226 : Nat.Prime 282611083 :=
  pock_of _ 4398 2 5 [(13, 1), (4943, 1)]
    (apCons c5 (apCons c112 apEmpty)) (by decide +kernel)

private theorem c227 : Nat.Prime 309563783 :=
  pock_of _ 22 2 5 [(14071081, 1)]
    (apCons c204 apEmpty) (by decide +kernel)

private theorem c228 : Nat.Prime 313601459 :=
  pock_of _ 6178 2 5 [(23, 1), (2207, 1)]
    (apCons c8 (apCons c94 apEmpty)) (by decide +kernel)

private theorem c229 : Nat.Prime 394776097 :=
  pock_of _ 13728 2 5 [(149, 1), (193, 1)]
    (apCons c32 (apCons c37 apEmpty)) (by decide +kernel)

private theorem c230 : Nat.Prime 437857037 :=
  pock_of _ 4 2 5 [(109464259, 1)]
    (apCons c218 apEmpty) (by decide +kernel)

private theorem c231 : Nat.Prime 486531151 :=
  pock_of _ 1050 2 5 [(463363, 1)]
    (apCons c168 apEmpty) (by decide +kernel)

private theorem c232 : Nat.Prime 500471141 :=
  pock_of _ 260 2 5 [(1924889, 1)]
    (apCons c187 apEmpty) (by decide +kernel)

private theorem c233 : Nat.Prime 565430531 :=
  pock_of _ 7910 2 5 [(71483, 1)]
    (apCons c150 apEmpty) (by decide +kernel)

private theorem c234 : Nat.Prime 582020519 :=
  pock_of _ 1894 2 5 [(487, 1), (631, 1)]
    (apCons c57 (apCons c63 apEmpty)) (by decide +kernel)

private theorem c235 : Nat.Prime 588795773 :=
  pock_of _ 20212 2 5 [(29131, 1)]
    (apCons c136 apEmpty) (by decide +kernel)

private theorem c236 : Nat.Prime 867678731 :=
  pock_of _ 730 2 5 [(1188601, 1)]
    (apCons c182 apEmpty) (by decide +kernel)

private theorem c237 : Nat.Prime 1297367681 :=
  pock_of _ 2555 3 5 [(2, 7), (3967, 1)]
    (apCons c0 (apCons c106 apEmpty)) (by decide +kernel)

private theorem c238 : Nat.Prime 2099112271 :=
  pock_of _ 45618 2 5 [(5, 1), (9203, 1)]
    (apCons c2 (apCons c121 apEmpty)) (by decide +kernel)

private theorem c239 : Nat.Prime 2487927217 :=
  pock_of _ 31056 2 5 [(80111, 1)]
    (apCons c151 apEmpty) (by decide +kernel)

private theorem c240 : Nat.Prime 2517591161 :=
  pock_of _ 14840 2 5 [(169649, 1)]
    (apCons c162 apEmpty) (by decide +kernel)

private theorem c241 : Nat.Prime 3086174657 :=
  pock_of _ 64 2 5 [(48221479, 1)]
    (apCons c214 apEmpty) (by decide +kernel)

private theorem c242 : Nat.Prime 3532774639 :=
  pock_of _ 6 2 5 [(588795773, 1)]
    (apCons c235 apEmpty) (by decide +kernel)

private theorem c243 : Nat.Prime 3869375911 :=
  pock_of _ 30 2 5 [(128979197, 1)]
    (apCons c221 apEmpty) (by decide +kernel)

private theorem c244 : Nat.Prime 4417376459 :=
  pock_of _ 8602 2 5 [(513529, 1)]
    (apCons c171 apEmpty) (by decide +kernel)

private theorem c245 : Nat.Prime 4668164099 :=
  pock_of _ 11674 2 5 [(89, 1), (4493, 1)]
    (apCons c21 (apCons c110 apEmpty)) (by decide +kernel)

private theorem c246 : Nat.Prime 4799009801 :=
  pock_of _ 59800 2 5 [(80251, 1)]
    (apCons c152 apEmpty) (by decide +kernel)

private theorem c247 : Nat.Prime 5035182323 :=
  pock_of _ 2 2 5 [(2517591161, 1)]
    (apCons c240 apEmpty) (by decide +kernel)

private theorem c248 : Nat.Prime 5238525667 :=
  pock_of _ 44418 2 5 [(117937, 1)]
    (apCons c155 apEmpty) (by decide +kernel)

private theorem c249 : Nat.Prime 5242345331 :=
  pock_of _ 1970 2 5 [(2661089, 1)]
    (apCons c188 apEmpty) (by decide +kernel)

private theorem c250 : Nat.Prime 5904242093 :=
  pock_of _ 25879 2 5 [(2, 2), (57037, 1)]
    (apCons c0 (apCons c145 apEmpty)) (by decide +kernel)

private theorem c251 : Nat.Prime 7121710493 :=
  pock_of _ 988 2 5 [(7208209, 1)]
    (apCons c199 apEmpty) (by decide +kernel)

private theorem c252 : Nat.Prime 8450651021 :=
  pock_of _ 140 2 5 [(60361793, 1)]
    (apCons c215 apEmpty) (by decide +kernel)

private theorem c253 : Nat.Prime 8735962693 :=
  pock_of _ 46212 2 5 [(189041, 1)]
    (apCons c163 apEmpty) (by decide +kernel)

private theorem c254 : Nat.Prime 9153144643 :=
  pock_of _ 84374 2 5 [(3, 1), (36161, 1)]
    (apCons c1 (apCons c138 apEmpty)) (by decide +kernel)

private theorem c255 : Nat.Prime 9598019603 :=
  pock_of _ 2 2 5 [(4799009801, 1)]
    (apCons c246 apEmpty) (by decide +kernel)

private theorem c256 : Nat.Prime 10000000019 :=
  pock_of _ 73259 2 5 [(2, 1), (131, 1), (521, 1)]
    (apCons c0 (apCons c29 (apCons c58 apEmpty))) (by decide +kernel)

private theorem c257 : Nat.Prime 10177749559 :=
  pock_of _ 18 2 5 [(565430531, 1)]
    (apCons c233 apEmpty) (by decide +kernel)

private theorem c258 : Nat.Prime 11808484187 :=
  pock_of _ 2 2 5 [(5904242093, 1)]
    (apCons c250 apEmpty) (by decide +kernel)

private theorem c259 : Nat.Prime 11883929597 :=
  pock_of _ 308 2 5 [(38584187, 1)]
    (apCons c211 apEmpty) (by decide +kernel)

private theorem c260 : Nat.Prime 12443101613 :=
  pock_of _ 1324 2 5 [(9398113, 1)]
    (apCons c201 apEmpty) (by decide +kernel)

private theorem c261 : Nat.Prime 13860904261 :=
  pock_of _ 420 2 5 [(33002153, 1)]
    (apCons c208 apEmpty) (by decide +kernel)

private theorem c262 : Nat.Prime 16015076513 :=
  pock_of _ 32 2 5 [(500471141, 1)]
    (apCons c232 apEmpty) (by decide +kernel)

private theorem c263 : Nat.Prime 20748552821 :=
  pock_of _ 81140 2 5 [(255713, 1)]
    (apCons c165 apEmpty) (by decide +kernel)

private theorem c264 : Nat.Prime 38435107289 :=
  pock_of _ 136 2 6 [(282611083, 1)]
    (apCons c226 apEmpty) (by decide +kernel)

private theorem c265 : Nat.Prime 52943969011 :=
  pock_of _ 30570 2 6 [(1731893, 1)]
    (apCons c186 apEmpty) (by decide +kernel)

private theorem c266 : Nat.Prime 64091878943 :=
  pock_of _ 3094 2 6 [(20714893, 1)]
    (apCons c205 apEmpty) (by decide +kernel)

private theorem c267 : Nat.Prime 81845467499 :=
  pock_of _ 56114 2 6 [(307, 1), (4751, 1)]
    (apCons c46 (apCons c111 apEmpty)) (by decide +kernel)

private theorem c268 : Nat.Prime 105870813787 :=
  pock_of _ 342 2 6 [(309563783, 1)]
    (apCons c227 apEmpty) (by decide +kernel)

private theorem c269 : Nat.Prime 157981018963 :=
  pock_of _ 2418 2 6 [(65335409, 1)]
    (apCons c216 apEmpty) (by decide +kernel)

private theorem c270 : Nat.Prime 158749471753 :=
  pock_of _ 123999 5 6 [(2, 3), (160031, 1)]
    (apCons c0 (apCons c161 apEmpty)) (by decide +kernel)

private theorem c271 : Nat.Prime 163730757139 :=
  pock_of _ 78 2 6 [(2099112271, 1)]
    (apCons c238 apEmpty) (by decide +kernel)

private theorem c272 : Nat.Prime 167860305443 :=
  pock_of _ 38 2 6 [(4417376459, 1)]
    (apCons c244 apEmpty) (by decide +kernel)

private theorem c273 : Nat.Prime 215195214673 :=
  pock_of _ 65232 2 6 [(3298921, 1)]
    (apCons c191 apEmpty) (by decide +kernel)

private theorem c274 : Nat.Prime 240112015697 :=
  pock_of _ 7952 2 6 [(30195173, 1)]
    (apCons c207 apEmpty) (by decide +kernel)

private theorem c275 : Nat.Prime 274556317019 :=
  pock_of _ 12674 2 6 [(331, 1), (65447, 1)]
    (apCons c48 (apCons c147 apEmpty)) (by decide +kernel)

private theorem c276 : Nat.Prime 285311670673 :=
  pock_of _ 106512 2 6 [(2678681, 1)]
    (apCons c189 apEmpty) (by decide +kernel)

private theorem c277 : Nat.Prime 624417662263 :=
  pock_of _ 462534 2 6 [(1349993, 1)]
    (apCons c184 apEmpty) (by decide +kernel)

private theorem c278 : Nat.Prime 648380243243 :=
  pock_of _ 297434 2 6 [(71, 1), (30703, 1)]
    (apCons c18 (apCons c137 apEmpty)) (by decide +kernel)

private theorem c279 : Nat.Prime 691965887803 :=
  pock_of _ 512274 2 6 [(1350773, 1)]
    (apCons c185 apEmpty) (by decide +kernel)

private theorem c280 : Nat.Prime 1097976261607 :=
  pock_of _ 43554 2 6 [(25209539, 1)]
    (apCons c206 apEmpty) (by decide +kernel)

private theorem c281 : Nat.Prime 1222722787877 :=
  pock_of _ 316 2 6 [(3869375911, 1)]
    (apCons c243 apEmpty) (by decide +kernel)

private theorem c282 : Nat.Prime 1442082050923 :=
  pock_of _ 1662 2 6 [(867678731, 1)]
    (apCons c236 apEmpty) (by decide +kernel)

private theorem c283 : Nat.Prime 1476620220863 :=
  pock_of _ 75074 2 6 [(3461, 1), (5683, 1)]
    (apCons c103 (apCons c114 apEmpty)) (by decide +kernel)

private theorem c284 : Nat.Prime 1700421722929 :=
  pock_of _ 144 2 6 [(11808484187, 1)]
    (apCons c258 apEmpty) (by decide +kernel)

private theorem c285 : Nat.Prime 1963828343303 :=
  pock_of _ 693658 2 6 [(1553, 1), (1823, 1)]
    (apCons c86 (apCons c89 apEmpty)) (by decide +kernel)

private theorem c286 : Nat.Prime 2297369487277 :=
  pock_of _ 18684 2 6 [(122959189, 1)]
    (apCons c220 apEmpty) (by decide +kernel)

private theorem c287 : Nat.Prime 2975681448169 :=
  pock_of _ 435864 2 6 [(6827087, 1)]
    (apCons c198 apEmpty) (by decide +kernel)

private theorem c288 : Nat.Prime 3927656686607 :=
  pock_of _ 2 2 6 [(1963828343303, 1)]
    (apCons c285 apEmpty) (by decide +kernel)

private theorem c289 : Nat.Prime 3969501450379 :=
  pock_of _ 14226 2 6 [(279031453, 1)]
    (apCons c225 apEmpty) (by decide +kernel)

private theorem c290 : Nat.Prime 4959716155379 :=
  pock_of _ 799798 2 7 [(71, 1), (167, 1), (523, 1)]
    (apCons c18 (apCons c35 (apCons c59 apEmpty))) (by decide +kernel)

private theorem c291 : Nat.Prime 5126585774953 :=
  pock_of _ 1093656 2 7 [(37, 1), (126691, 1)]
    (apCons c11 (apCons c156 apEmpty)) (by decide +kernel)

private theorem c292 : Nat.Prime 7050015049507 :=
  pock_of _ 555594 2 7 [(11, 2), (104869, 1)]
    (apCons c4 (apCons c153 apEmpty)) (by decide +kernel)

private theorem c293 : Nat.Prime 7488267070307 :=
  pock_of _ 2021206 2 7 [(71, 1), (52181, 1)]
    (apCons c18 (apCons c144 apEmpty)) (by decide +kernel)

private theorem c294 : Nat.Prime 8482873407733 :=
  pock_of _ 612 2 7 [(13860904261, 1)]
    (apCons c261 apEmpty) (by decide +kernel)

private theorem c295 : Nat.Prime 8916100448291 :=
  pock_of _ 2944130 2 7 [(23, 1), (131671, 1)]
    (apCons c8 (apCons c158 apEmpty)) (by decide +kernel)

private theorem c296 : Nat.Prime 11848952952301 :=
  pock_of _ 2634900 2 7 [(71, 1), (63337, 1)]
    (apCons c18 (apCons c146 apEmpty)) (by decide +kernel)

private theorem c297 : Nat.Prime 12438901563917 :=
  pock_of _ 58364 2 7 [(213126269, 1)]
    (apCons c222 apEmpty) (by decide +kernel)

private theorem c298 : Nat.Prime 13353207421409 :=
  pock_of _ 1312 2 7 [(10177749559, 1)]
    (apCons c257 apEmpty) (by decide +kernel)

private theorem c299 : Nat.Prime 15215666227631 :=
  pock_of _ 356290 2 7 [(42705847, 1)]
    (apCons c212 apEmpty) (by decide +kernel)

private theorem c300 : Nat.Prime 21941437126151 :=
  pock_of _ 2516350 2 7 [(8719549, 1)]
    (apCons c200 apEmpty) (by decide +kernel)

private theorem c301 : Nat.Prime 28346685428011 :=
  pock_of _ 1770 2 7 [(16015076513, 1)]
    (apCons c262 apEmpty) (by decide +kernel)

private theorem c302 : Nat.Prime 50054084799811 :=
  pock_of _ 5019690 2 7 [(7, 2), (197, 1), (1033, 1)]
    (apCons c3 (apCons c38 (apCons c73 apEmpty))) (by decide +kernel)

private theorem c303 : Nat.Prime 73380341049247 :=
  pock_of _ 1386 2 7 [(52943969011, 1)]
    (apCons c265 apEmpty) (by decide +kernel)

private theorem c304 : Nat.Prime 107835257881049 :=
  pock_of _ 3564013 3 7 [(2, 3), (3782087, 1)]
    (apCons c0 (apCons c192 apEmpty)) (by decide +kernel)

private theorem c305 : Nat.Prime 119959514223823 :=
  pock_of _ 2701062 2 7 [(1217, 1), (36493, 1)]
    (apCons c80 (apCons c139 apEmpty)) (by decide +kernel)

private theorem c306 : Nat.Prime 142428000399827 :=
  pock_of _ 602174 2 7 [(236522999, 1)]
    (apCons c224 apEmpty) (by decide +kernel)

private theorem c307 : Nat.Prime 212437125475973 :=
  pock_of _ 17876 2 7 [(11883929597, 1)]
    (apCons c259 apEmpty) (by decide +kernel)

private theorem c308 : Nat.Prime 239168457308699 :=
  pock_of _ 2056498 2 7 [(116298901, 1)]
    (apCons c219 apEmpty) (by decide +kernel)

private theorem c309 : Nat.Prime 302875106592269 :=
  pock_of _ 31556 2 7 [(9598019603, 1)]
    (apCons c255 apEmpty) (by decide +kernel)

private theorem c310 : Nat.Prime 339142151681581 :=
  pock_of _ 64740 2 7 [(5238525667, 1)]
    (apCons c248 apEmpty) (by decide +kernel)

private theorem c311 : Nat.Prime 601278410801743 :=
  pock_of _ 10851234 2 8 [(2963, 1), (18701, 1)]
    (apCons c99 (apCons c126 apEmpty)) (by decide +kernel)

private theorem c312 : Nat.Prime 2318645840080487 :=
  pock_of _ 52906 2 8 [(39301, 1), (1115131, 1)]
    (apCons c141 (apCons c180 apEmpty)) (by decide +kernel)

private theorem c313 : Nat.Prime 3044814868222541 :=
  pock_of _ 19180 2 8 [(158749471753, 1)]
    (apCons c270 apEmpty) (by decide +kernel)

private theorem c314 : Nat.Prime 3845723737365793 :=
  pock_of _ 288 2 8 [(13353207421409, 1)]
    (apCons c298 apEmpty) (by decide +kernel)

private theorem c315 : Nat.Prime 4044080011230269 :=
  pock_of _ 8312068 2 8 [(486531151, 1)]
    (apCons c231 apEmpty) (by decide +kernel)

private theorem c316 : Nat.Prime 4399055397172301 :=
  pock_of _ 32419675 2 8 [(2, 2), (33922729, 1)]
    (apCons c0 (apCons c209 apEmpty)) (by decide +kernel)

private theorem c317 : Nat.Prime 5241531459266923 :=
  pock_of _ 13277226 2 8 [(394776097, 1)]
    (apCons c229 apEmpty) (by decide +kernel)

private theorem c318 : Nat.Prime 5567192501780747 :=
  pock_of _ 1061966 2 8 [(5242345331, 1)]
    (apCons c249 apEmpty) (by decide +kernel)

private theorem c319 : Nat.Prime 6173372868560767 :=
  pock_of _ 706662 2 8 [(8735962693, 1)]
    (apCons c253 apEmpty) (by decide +kernel)

private theorem c320 : Nat.Prime 10399928889409987 :=
  pock_of _ 1230666 2 8 [(8450651021, 1)]
    (apCons c252 apEmpty) (by decide +kernel)

private theorem c321 : Nat.Prime 11112006825558043 :=
  pock_of _ 222 2 8 [(50054084799811, 1)]
    (apCons c302 apEmpty) (by decide +kernel)

private theorem c322 : Nat.Prime 12255411287204989 :=
  pock_of _ 36663459 2 8 [(2, 2), (83566933, 1)]
    (apCons c0 (apCons c217 apEmpty)) (by decide +kernel)

private theorem c323 : Nat.Prime 22724411056747451 :=
  pock_of _ 30744550 2 8 [(563, 1), (1312853, 1)]
    (apCons c61 (apCons c183 apEmpty)) (by decide +kernel)

private theorem c324 : Nat.Prime 31557536530513051 :=
  pock_of _ 7950 2 8 [(3969501450379, 1)]
    (apCons c289 apEmpty) (by decide +kernel)

private theorem c325 : Nat.Prime 43434822967493119 :=
  pock_of _ 180894 2 8 [(240112015697, 1)]
    (apCons c274 apEmpty) (by decide +kernel)

private theorem c326 : Nat.Prime 95403726647872303 :=
  pock_of _ 217887846 2 9 [(437857037, 1)]
    (apCons c230 apEmpty) (by decide +kernel)

private theorem c327 : Nat.Prime 122554112872049891 :=
  pock_of _ 10 2 9 [(12255411287204989, 1)]
    (apCons c322 apEmpty) (by decide +kernel)

private theorem c328 : Nat.Prime 276582697290742487 :=
  pock_of _ 4252058 2 9 [(7, 3), (443, 1), (428083, 1)]
    (apCons c3 (apCons c55 (apCons c167 apEmpty))) (by decide +kernel)

private theorem c329 : Nat.Prime 437893890380859403 :=
  pock_of _ 47840814 2 9 [(9153144643, 1)]
    (apCons c254 apEmpty) (by decide +kernel)

private theorem c330 : Nat.Prime 658812288346769701 :=
  pock_of _ 399129588 2 9 [(5, 2), (151, 1), (331, 1), (1321, 1)]
    (apCons c2 (apCons c33 (apCons c48 (apCons c83 apEmpty)))) (by decide +kernel)

private theorem c331 : Nat.Prime 713257438446741751 :=
  pock_of _ 95250 2 9 [(7488267070307, 1)]
    (apCons c293 apEmpty) (by decide +kernel)

private theorem c332 : Nat.Prime 783311546898168683 :=
  pock_of _ 152794 2 9 [(5126585774953, 1)]
    (apCons c291 apEmpty) (by decide +kernel)

private theorem c333 : Nat.Prime 1058286560289500167 :=
  pock_of _ 9996018 2 9 [(105870813787, 1)]
    (apCons c268 apEmpty) (by decide +kernel)

private theorem c334 : Nat.Prime 1582596581918972623 :=
  pock_of _ 253755174 2 9 [(6949, 1), (897497, 1)]
    (apCons c117 (apCons c177 apEmpty)) (by decide +kernel)

private theorem c335 : Nat.Prime 1693169913972486259 :=
  pock_of _ 336267846 2 9 [(5035182323, 1)]
    (apCons c247 apEmpty) (by decide +kernel)

private theorem c336 : Nat.Prime 1825054493353310077 :=
  pock_of _ 2637492 2 9 [(691965887803, 1)]
    (apCons c279 apEmpty) (by decide +kernel)

private theorem c337 : Nat.Prime 2215917093278475893 :=
  pock_of _ 78172 2 9 [(28346685428011, 1)]
    (apCons c301 apEmpty) (by decide +kernel)

private theorem c338 : Nat.Prime 2442041816975613761 :=
  pock_of _ 1264926235 3 9 [(2, 6), (5209, 1), (5791, 1)]
    (apCons c0 (apCons c113 (apCons c115 apEmpty))) (by decide +kernel)

private theorem c339 : Nat.Prime 4279544630680450507 :=
  pock_of _ 6 2 9 [(713257438446741751, 1)]
    (apCons c331 apEmpty) (by decide +kernel)

private theorem c340 : Nat.Prime 6582952003274308873 :=
  pock_of _ 2565726408 2 9 [(37, 6)]
    (apCons c11 apEmpty) (by decide +kernel)

private theorem c341 : Nat.Prime 13422232256194680203 :=
  pock_of _ 2697472853 2 10 [(2, 1), (2487927217, 1)]
    (apCons c0 (apCons c239 apEmpty)) (by decide +kernel)

private theorem c342 : Nat.Prime 18446744073709551629 :=
  pock_of _ 28 2 10 [(658812288346769701, 1)]
    (apCons c330 apEmpty) (by decide +kernel)

private theorem c343 : Nat.Prime 23136174310761185087 :=
  pock_of _ 126822554 2 10 [(7, 3), (521, 1), (1020853, 1)]
    (apCons c3 (apCons c58 (apCons c179 apEmpty))) (by decide +kernel)

private theorem c344 : Nat.Prime 28555276678221992827 :=
  pock_of _ 445536582 2 10 [(64091878943, 1)]
    (apCons c266 apEmpty) (by decide +kernel)

private theorem c345 : Nat.Prime 98400226787509534081 :=
  pock_of _ 249095355 7 10 [(2, 7), (3086174657, 1)]
    (apCons c0 (apCons c241 apEmpty)) (by decide +kernel)

private theorem c346 : Nat.Prime 108191243117328813227 :=
  pock_of _ 7595874841 2 10 [(2, 1), (7121710493, 1)]
    (apCons c0 (apCons c251 apEmpty)) (by decide +kernel)

private theorem c347 : Nat.Prime 827240261886336764251 :=
  pock_of _ 6750 2 10 [(122554112872049891, 1)]
    (apCons c327 apEmpty) (by decide +kernel)

private theorem c348 : Nat.Prime 832604021052320352701 :=
  pock_of _ 9878987497 2 10 [(2, 2), (5, 2), (751, 1), (1122241, 1)]
    (apCons c0 (apCons c2 (apCons c67 (apCons c181 apEmpty)))) (by decide +kernel)

private theorem c349 : Nat.Prime 879956280863631027073 :=
  pock_of _ 13281559771 7 10 [(2, 7), (3, 2), (113, 1), (508957, 1)]
    (apCons c0 (apCons c1 (apCons c27 (apCons c170 apEmpty)))) (by decide +kernel)

private theorem c350 : Nat.Prime 1506382699594252594259 :=
  pock_of _ 32301515629 2 11 [(2, 1), (19, 1), (1381, 1), (888659, 1)]
    (apCons c0 (apCons c7 (apCons c84 (apCons c176 apEmpty)))) (by decide +kernel)

private theorem c351 : Nat.Prime 1763140970404499109649 :=
  pock_of _ 9390056001 17 11 [(2, 4), (7, 3), (34214071, 1)]
    (apCons c0 (apCons c3 (apCons c210 apEmpty))) (by decide +kernel)

private theorem c352 : Nat.Prime 8115831526139311658797 :=
  pock_of _ 38203452 2 11 [(212437125475973, 1)]
    (apCons c307 apEmpty) (by decide +kernel)

private theorem c353 : Nat.Prime 13713676655526602461871 :=
  pock_of _ 315730 2 11 [(43434822967493119, 1)]
    (apCons c325 apEmpty) (by decide +kernel)

private theorem c354 : Nat.Prime 39346408075296537575531 :=
  pock_of _ 124528909655 2 11 [(2, 1), (157981018963, 1)]
    (apCons c0 (apCons c269 apEmpty)) (by decide +kernel)

private theorem c355 : Nat.Prime 55622520338981484313339 :=
  pock_of _ 150510425298 2 11 [(19, 1), (3863, 1), (5035073, 1)]
    (apCons c7 (apCons c105 (apCons c195 apEmpty))) (by decide +kernel)

private theorem c356 : Nat.Prime 85441751160828564564833 :=
  pock_of _ 46816 2 11 [(1825054493353310077, 1)]
    (apCons c336 apEmpty) (by decide +kernel)

private theorem c357 : Nat.Prime 95028799631001193963739 :=
  pock_of _ 323581442 2 11 [(6418927, 1), (45751907, 1)]
    (apCons c197 (apCons c213 apEmpty)) (by decide +kernel)

private theorem c358 : Nat.Prime 189435705483324700414319 :=
  pock_of _ 6634 2 12 [(28555276678221992827, 1)]
    (apCons c344 apEmpty) (by decide +kernel)

private theorem c359 : Nat.Prime 216294315560034175621753 :=
  pock_of _ 16406762376 2 12 [(7, 3), (38435107289, 1)]
    (apCons c3 (apCons c264 apEmpty)) (by decide +kernel)

private theorem c360 : Nat.Prime 240594095634408767969903 :=
  pock_of _ 3278726866 2 12 [(73380341049247, 1)]
    (apCons c303 apEmpty) (by decide +kernel)

private theorem c361 : Nat.Prime 1043652035955633219140149 :=
  pock_of _ 538865780564 2 12 [(3, 2), (215195214673, 1)]
    (apCons c1 (apCons c273 apEmpty)) (by decide +kernel)

private theorem c362 : Nat.Prime 1677677762501920399795261 :=
  pock_of _ 338260841940 2 12 [(4959716155379, 1)]
    (apCons c290 apEmpty) (by decide +kernel)

private theorem c363 : Nat.Prime 1783898086038437104872289 :=
  pock_of _ 40374624 2 12 [(12506783, 1), (3532774639, 1)]
    (apCons c203 (apCons c242 apEmpty)) (by decide +kernel)

private theorem c364 : Nat.Prime 1885345881192044050537427 :=
  pock_of _ 59743126 2 12 [(31557536530513051, 1)]
    (apCons c324 apEmpty) (by decide +kernel)

private theorem c365 : Nat.Prime 1978419655660313589124001 :=
  pock_of _ 8272076000 2 12 [(239168457308699, 1)]
    (apCons c308 apEmpty) (by decide +kernel)

private theorem c366 : Nat.Prime 3596007246294492965031931 :=
  pock_of _ 510070860990 2 12 [(7050015049507, 1)]
    (apCons c292 apEmpty) (by decide +kernel)

private theorem c367 : Nat.Prime 4454777818839823143761503 :=
  pock_of _ 192546 2 12 [(23136174310761185087, 1)]
    (apCons c343 apEmpty) (by decide +kernel)

private theorem c368 : Nat.Prime 5988865505204244296546123 :=
  pock_of _ 2027896347547 2 12 [(2, 1), (1476620220863, 1)]
    (apCons c0 (apCons c283 apEmpty)) (by decide +kernel)

private theorem c369 : Nat.Prime 14963836150639465391339987 :=
  pock_of _ 561875078102 2 12 [(97, 1), (274556317019, 1)]
    (apCons c22 (apCons c275 apEmpty)) (by decide +kernel)

private theorem c370 : Nat.Prime 92881194615670989028023839 :=
  pock_of _ 7838768116438 2 13 [(11848952952301, 1)]
    (apCons c296 apEmpty) (by decide +kernel)

private theorem c371 : Nat.Prime 104857600000000000000000103 :=
  pock_of _ 7715988128246 2 13 [(83, 1), (163730757139, 1)]
    (apCons c20 (apCons c271 apEmpty)) (by decide +kernel)

private theorem c372 : Nat.Prime 138928287387507245982418459 :=
  pock_of _ 1626 2 13 [(85441751160828564564833, 1)]
    (apCons c356 apEmpty) (by decide +kernel)

private theorem c373 : Nat.Prime 208705110273531971851125919 :=
  pock_of _ 1935406975182 2 13 [(107835257881049, 1)]
    (apCons c304 apEmpty) (by decide +kernel)

private theorem c374 : Nat.Prime 427834238446330594411588369 :=
  pock_of _ 11331761860176 2 13 [(3930593, 1), (9605501, 1)]
    (apCons c193 (apCons c202 apEmpty)) (by decide +kernel)

private theorem c375 : Nat.Prime 474672956510873071384214893 :=
  pock_of _ 132 2 13 [(3596007246294492965031931, 1)]
    (apCons c366 apEmpty) (by decide +kernel)

private theorem c376 : Nat.Prime 535834362708346241135772773 :=
  pock_of _ 8803991141303 2 13 [(2, 2), (15215666227631, 1)]
    (apCons c0 (apCons c299 apEmpty)) (by decide +kernel)

private theorem c377 : Nat.Prime 538698101423020754088239533 :=
  pock_of _ 36 2 13 [(14963836150639465391339987, 1)]
    (apCons c369 apEmpty) (by decide +kernel)

private theorem c378 : Nat.Prime 842759662099198845512679037 :=
  pock_of _ 7025367412932 2 13 [(119959514223823, 1)]
    (apCons c305 apEmpty) (by decide +kernel)

private theorem c379 : Nat.Prime 911272700043196792622341079 :=
  pock_of _ 575808586 2 13 [(1582596581918972623, 1)]
    (apCons c334 apEmpty) (by decide +kernel)

private theorem c380 : Nat.Prime 2929490458864542551665787183 :=
  pock_of _ 1661518 2 14 [(1763140970404499109649, 1)]
    (apCons c351 apEmpty) (by decide +kernel)

private theorem c381 : Nat.Prime 4644059730783549451401191951 :=
  pock_of _ 50 2 14 [(92881194615670989028023839, 1)]
    (apCons c370 apEmpty) (by decide +kernel)

private theorem c382 : Nat.Prime 5842587018385982521381124453 :=
  pock_of _ 24284 2 14 [(240594095634408767969903, 1)]
    (apCons c360 apEmpty) (by decide +kernel)

private theorem c383 : Nat.Prime 7618907339510914529741671471 :=
  pock_of _ 555570 2 14 [(13713676655526602461871, 1)]
    (apCons c353 apEmpty) (by decide +kernel)

private theorem c384 : Nat.Prime 7805429268465192268973940931 :=
  pock_of _ 19676230401990 2 14 [(101, 1), (3927656686607, 1)]
    (apCons c23 (apCons c288 apEmpty)) (by decide +kernel)

private theorem c385 : Nat.Prime 16000393123231576161461345941 :=
  pock_of _ 10884056330820 2 14 [(67, 1), (21941437126151, 1)]
    (apCons c17 (apCons c300 apEmpty)) (by decide +kernel)

private theorem c386 : Nat.Prime 23597270538777567674355013037 :=
  pock_of _ 28 2 14 [(842759662099198845512679037, 1)]
    (apCons c378 apEmpty) (by decide +kernel)

private theorem c387 : Nat.Prime 50467380290737951388043902627 :=
  pock_of _ 83933464737982 2 14 [(601278410801743, 1)]
    (apCons c311 apEmpty) (by decide +kernel)

private theorem c388 : Nat.Prime 171329485421139157272254749873 :=
  pock_of _ 205775472 2 14 [(832604021052320352701, 1)]
    (apCons c348 apEmpty) (by decide +kernel)

private theorem c389 : Nat.Prime 313771889844022369983350238277 :=
  pock_of _ 302835401548188 2 14 [(11, 1), (41, 1), (2297369487277, 1)]
    (apCons c4 (apCons c12 (apCons c286 apEmpty))) (by decide +kernel)

private theorem c390 : Nat.Prime 341427877364219557396646724019 :=
  pock_of _ 55306537387854 2 15 [(6173372868560767, 1)]
    (apCons c319 apEmpty) (by decide +kernel)

private theorem c391 : Nat.Prime 608813286353393924869598874971 :=
  pock_of _ 199950838623170 2 15 [(3044814868222541, 1)]
    (apCons c313 apEmpty) (by decide +kernel)

private theorem c392 : Nat.Prime 945416122166497928944555461551 :=
  pock_of _ 180370208499850 2 15 [(5241531459266923, 1)]
    (apCons c317 apEmpty) (by decide +kernel)

private theorem c393 : Nat.Prime 4458297341552207473345144272961 :=
  pock_of _ 960 2 15 [(4644059730783549451401191951, 1)]
    (apCons c381 apEmpty) (by decide +kernel)

private theorem c394 : Nat.Prime 8005365378862692842568445228621 :=
  pock_of _ 14940 2 15 [(535834362708346241135772773, 1)]
    (apCons c376 apEmpty) (by decide +kernel)

private theorem c395 : Nat.Prime 20880467999847912034355032910963 :=
  pock_of _ 4879133132566 2 15 [(4279544630680450507, 1)]
    (apCons c339 apEmpty) (by decide +kernel)

private theorem c396 : Nat.Prime 26683030926507198208603458259121 :=
  pock_of _ 4455440 2 15 [(5988865505204244296546123, 1)]
    (apCons c368 apEmpty) (by decide +kernel)

private theorem c397 : Nat.Prime 1333735776850284124449081472843871 :=
  pock_of _ 1277950630 2 16 [(1043652035955633219140149, 1)]
    (apCons c361 apEmpty) (by decide +kernel)

private theorem c398 : Nat.Prime 2717324183567075629279861903902899 :=
  pock_of _ 9824635489437854 2 16 [(276582697290742487, 1)]
    (apCons c328 apEmpty) (by decide +kernel)

private theorem c399 : Nat.Prime 6153659338678633963553522457175597 :=
  pock_of _ 34153448806149372 2 17 [(13, 2), (971, 1), (1097976261607, 1)]
    (apCons c5 (apCons c71 (apCons c280 apEmpty))) (by decide +kernel)

private theorem c400 : Nat.Prime 36628106468453837632278726971878147 :=
  pock_of _ 153901424943014938 3 17 [(3, 1), (557, 1), (142428000399827, 1)]
    (apCons c1 (apCons c60 (apCons c306 apEmpty))) (by decide +kernel)

private theorem c401 : Nat.Prime 88817841970012523233890533447265721 :=
  pock_of _ 13193624850360 2 17 [(4668164099, 1), (1442082050923, 1)]
    (apCons c245 (apCons c282 apEmpty)) (by decide +kernel)

private theorem c402 : Nat.Prime 105001514800729192468353120936876941 :=
  pock_of _ 194917180 2 17 [(538698101423020754088239533, 1)]
    (apCons c377 apEmpty) (by decide +kernel)

private theorem c403 : Nat.Prime 162849970405230472624207026159407237 :=
  pock_of _ 91288830724 2 17 [(1783898086038437104872289, 1)]
    (apCons c363 apEmpty) (by decide +kernel)

private theorem c404 : Nat.Prime 193376922959680287063356481195207067 :=
  pock_of _ 79186573143604506 2 17 [(2442041816975613761, 1)]
    (apCons c338 apEmpty) (by decide +kernel)

private theorem c405 : Nat.Prime 231610353346642536665526203714032313 :=
  pock_of _ 104521217896276184 2 17 [(2215917093278475893, 1)]
    (apCons c337 apEmpty) (by decide +kernel)

private theorem c406 : Nat.Prime 529002090971392558633517100667729037 :=
  pock_of _ 2792515221044 2 17 [(189435705483324700414319, 1)]
    (apCons c358 apEmpty) (by decide +kernel)

private theorem c407 : Nat.Prime 1513261728196682547033171159534336583 :=
  pock_of _ 7250717178 2 18 [(208705110273531971851125919, 1)]
    (apCons c373 apEmpty) (by decide +kernel)

private theorem c408 : Nat.Prime 2635074252396430899455350459066995091 :=
  pock_of _ 2994551331357330 2 18 [(879956280863631027073, 1)]
    (apCons c349 apEmpty) (by decide +kernel)

private theorem c409 : Nat.Prime 6156119580207157310796674288400203819 :=
  pock_of _ 35931466 2 18 [(171329485421139157272254749873, 1)]
    (apCons c388 apEmpty) (by decide +kernel)

private theorem c410 : Nat.Prime 10287614994722657945056283278848560891 :=
  pock_of _ 1285090 2 18 [(8005365378862692842568445228621, 1)]
    (apCons c394 apEmpty) (by decide +kernel)

private theorem c411 : Nat.Prime 41380050990192113533740888407233304903 :=
  pock_of _ 435447476458418 2 18 [(95028799631001193963739, 1)]
    (apCons c357 apEmpty) (by decide +kernel)

private theorem c412 : Nat.Prime 78622947664171586917679061206751389357 :=
  pock_of _ 9687602239024348 2 18 [(8115831526139311658797, 1)]
    (apCons c352 apEmpty) (by decide +kernel)

private theorem c413 : Nat.Prime 328432611046458318567642391242135600727 :=
  pock_of _ 360410896794 2 19 [(911272700043196792622341079, 1)]
    (apCons c379 apEmpty) (by decide +kernel)

private theorem c414 : Nat.Prime 443426488243037769948249630619149893027 :=
  pock_of _ 240249571668404014 2 19 [(217578523, 1), (8482873407733, 1)]
    (apCons c223 (apCons c294 apEmpty)) (by decide +kernel)

private theorem c415 : Nat.Prime 481562694404942748856924336621400984647 :=
  pock_of _ 18047526 2 19 [(26683030926507198208603458259121, 1)]
    (apCons c396 apEmpty) (by decide +kernel)

private theorem c416 : Nat.Prime 767223222278383010904226355784053367811 :=
  pock_of _ 13793391913970790 2 19 [(55622520338981484313339, 1)]
    (apCons c355 apEmpty) (by decide +kernel)

private theorem c417 : Nat.Prime 1324161631686147633079708429031465756897 :=
  pock_of _ 32 2 19 [(41380050990192113533740888407233304903, 1)]
    (apCons c411 apEmpty) (by decide +kernel)

private theorem c418 : Nat.Prime 4032745077931281914462063045308635869273 :=
  pock_of _ 392 2 19 [(10287614994722657945056283278848560891, 1)]
    (apCons c410 apEmpty) (by decide +kernel)

private theorem c419 : Nat.Prime 12683442680225364289531761418335711081187 :=
  pock_of _ 26720381909802 2 20 [(474672956510873071384214893, 1)]
    (apCons c375 apEmpty) (by decide +kernel)

private theorem c420 : Nat.Prime 33145523113253374862572728253364605812871 :=
  pock_of _ 238580088594930 2 20 [(138928287387507245982418459, 1)]
    (apCons c372 apEmpty) (by decide +kernel)

private theorem c421 : Nat.Prime 39748904803572783095075199102197531033561 :=
  pock_of _ 787615774280 2 20 [(50467380290737951388043902627, 1)]
    (apCons c387 apEmpty) (by decide +kernel)

private theorem c422 : Nat.Prime 63563640423182193042502030879843532314757 :=
  pock_of _ 68018102869636 2 20 [(167860305443, 1), (5567192501780747, 1)]
    (apCons c272 (apCons c318 apEmpty)) (by decide +kernel)

private theorem c423 : Nat.Prime 172985886889155400067490883005010637802821 :=
  pock_of _ 28111060 2 20 [(6153659338678633963553522457175597, 1)]
    (apCons c399 apEmpty) (by decide +kernel)

private theorem c424 : Nat.Prime 2567686153161211134561828214731016126483687 :=
  pock_of _ 7818 2 21 [(328432611046458318567642391242135600727, 1)]
    (apCons c413 apEmpty) (by decide +kernel)

private theorem c425 : Nat.Prime 5970185368673162889534558965303591556548809 :=
  pock_of _ 56858088 2 21 [(105001514800729192468353120936876941, 1)]
    (apCons c402 apEmpty) (by decide +kernel)

private theorem c426 : Nat.Prime 7269464463555605175878226069525139368041429 :=
  pock_of _ 1242199010847338238491 2 21 [(2, 2), (109, 1), (13422232256194680203, 1)]
    (apCons c0 (apCons c26 (apCons c341 apEmpty))) (by decide +kernel)

private theorem c427 : Nat.Prime 9335013812645868117095376403895083355753633 :=
  pock_of _ 736 2 21 [(12683442680225364289531761418335711081187, 1)]
    (apCons c419 apEmpty) (by decide +kernel)

private theorem c428 : Nat.Prime 11824291855329657590798531759171191406766283 :=
  pock_of _ 830648503939018012146 2 21 [(13451, 1), (1058286560289500167, 1)]
    (apCons c125 (apCons c333 apEmpty)) (by decide +kernel)

private theorem c429 : Nat.Prime 13828718137961522807141514574311460812040487 :=
  pock_of _ 376770588566704188622 2 21 [(373, 1), (98400226787509534081, 1)]
    (apCons c51 (apCons c345 apEmpty)) (by decide +kernel)

private theorem c430 : Nat.Prime 17666518747935434676876690171579068089702133 :=
  pock_of _ 3965746321448732044 2 21 [(4454777818839823143761503, 1)]
    (apCons c367 apEmpty) (by decide +kernel)

private theorem c431 : Nat.Prime 47353391046749869764190418996626709923208221 :=
  pock_of _ 17970420 2 21 [(2635074252396430899455350459066995091, 1)]
    (apCons c408 apEmpty) (by decide +kernel)

private theorem c432 : Nat.Prime 205891132094649000000000000000000000000000019 :=
  pock_of _ 888954786 2 22 [(231610353346642536665526203714032313, 1)]
    (apCons c405 apEmpty) (by decide +kernel)

private theorem c433 : Nat.Prime 1891886696852745214527765081467390625082605281 :=
  pock_of _ 160 2 22 [(11824291855329657590798531759171191406766283, 1)]
    (apCons c428 apEmpty) (by decide +kernel)

private theorem c434 : Nat.Prime 15528677392611836489601154752789464980530935011 :=
  pock_of _ 5714694435990 2 22 [(2717324183567075629279861903902899, 1)]
    (apCons c398 apEmpty) (by decide +kernel)

private theorem c435 : Nat.Prime 16379354757431473299899436165327392704778289793 :=
  pock_of _ 1023684520204048512 2 22 [(16000393123231576161461345941, 1)]
    (apCons c385 apEmpty) (by decide +kernel)

private theorem c436 : Nat.Prime 17069174130723235958610643029059314756044734489 :=
  pock_of _ 2240370353660052328 2 22 [(7618907339510914529741671471, 1)]
    (apCons c383 apEmpty) (by decide +kernel)

private theorem c437 : Nat.Prime 139903414925996900856235484354462205481020838207 :=
  pock_of _ 11001956902848316194 2 23 [(1222722787877, 1), (10399928889409987, 1)]
    (apCons c281 (apCons c320 apEmpty)) (by decide +kernel)

private theorem c438 : Nat.Prime 158635630803576072402017094414464845265610238933 :=
  pock_of _ 67397331960328461327612 2 23 [(582020519, 1), (4044080011230269, 1)]
    (apCons c234 (apCons c315 apEmpty)) (by decide +kernel)

private theorem c439 : Nat.Prime 451853424504645165508165367505990279324035000143 :=
  pock_of _ 494982260420856329958323 6 23 [(2, 1), (3, 1), (101, 1), (1506382699594252594259, 1)]
    (apCons c0 (apCons c1 (apCons c23 (apCons c350 apEmpty)))) (by decide +kernel)

private theorem c440 : Nat.Prime 1461501637330902918203684832716283019655932542983 :=
  pock_of _ 61935198603974411486 2 23 [(23597270538777567674355013037, 1)]
    (apCons c386 apEmpty) (by decide +kernel)

private theorem c441 : Nat.Prime 19336376336418338463534552525355653124959671129147 :=
  pock_of _ 61625585217434714098 2 24 [(313771889844022369983350238277, 1)]
    (apCons c389 apEmpty) (by decide +kernel)

private theorem c442 : Nat.Prime 128780728812494413097741538438559614934225533513101 :=
  pock_of _ 167853012100 2 24 [(767223222278383010904226355784053367811, 1)]
    (apCons c416 apEmpty) (by decide +kernel)

private theorem c443 : Nat.Prime 129110040087761027839616029934664535539337183380571 :=
  pock_of _ 3524889832865310 2 24 [(36628106468453837632278726971878147, 1)]
    (apCons c400 apEmpty) (by decide +kernel)

private theorem c444 : Nat.Prime 154691010691346707708276420202845224999677369033177 :=
  pock_of _ 8 2 24 [(19336376336418338463534552525355653124959671129147, 1)]
    (apCons c441 apEmpty) (by decide +kernel)

private theorem c445 : Nat.Prime 1419822533684321625156242442198408692811573673059179 :=
  pock_of _ 18058627612754 2 25 [(78622947664171586917679061206751389357, 1)]
    (apCons c412 apEmpty) (by decide +kernel)

private theorem c446 : Nat.Prime 4864243766952084250430919056667263867324497927312531 :=
  pock_of _ 28119309930 2 25 [(172985886889155400067490883005010637802821, 1)]
    (apCons c423 apEmpty) (by decide +kernel)

private theorem c447 : Nat.Prime 11756638905368616011414050501310355554617941909569599 :=
  pock_of _ 60796493839235994 2 25 [(193376922959680287063356481195207067, 1)]
    (apCons c404 apEmpty) (by decide +kernel)

private theorem c448 : Nat.Prime 34465684852683971807310143446257658134687906950839241 :=
  pock_of _ 11765078376818717368516280 2 25 [(2929490458864542551665787183, 1)]
    (apCons c380 apEmpty) (by decide +kernel)

private theorem c449 : Nat.Prime 89864601984551651889336623260997397999865201195136257 :=
  pock_of _ 22283729878272 2 26 [(4032745077931281914462063045308635869273, 1)]
    (apCons c418 apEmpty) (by decide +kernel)

private theorem c450 : Nat.Prime 1102507499354148695951786433413508348166942596435547243 :=
  pock_of _ 858983378981758046800653806 5 26 [(3, 1), (427834238446330594411588369, 1)]
    (apCons c1 (apCons c374 apEmpty)) (by decide +kernel)

private theorem c451 : Nat.Prime 1184131993092724235380306196793472849804852443331355287 :=
  pock_of _ 834 2 26 [(1419822533684321625156242442198408692811573673059179, 1)]
    (apCons c445 apEmpty) (by decide +kernel)

private theorem c452 : Nat.Prime 3166105129916729609821546149082415031100481129972555069 :=
  pock_of _ 405628572243700759128939028 2 26 [(7805429268465192268973940931, 1)]
    (apCons c384 apEmpty) (by decide +kernel)

private theorem c453 : Nat.Prime 6221155945379251558815767665032063647011173543155320183 :=
  pock_of _ 1395410729427320923420662 2 27 [(4458297341552207473345144272961, 1)]
    (apCons c393 apEmpty) (by decide +kernel)

private theorem c454 : Nat.Prime 33761664046179888354367484756783247409597722127838626373 :=
  pock_of _ 849373440929252 2 27 [(39748904803572783095075199102197531033561, 1)]
    (apCons c421 apEmpty) (by decide +kernel)

private theorem c455 : Nat.Prime 37696910556349226478851178878556546236169271726322140867 :=
  pock_of _ 3864113777287178788483667206 2 27 [(3, 4), (127, 1), (144061, 1), (6582952003274308873, 1)]
    (apCons c1 (apCons c28 (apCons c159 (apCons c340 apEmpty)))) (by decide +kernel)

private theorem c456 : Nat.Prime 60288046795149138213609406267296135669586620759970850593 :=
  pock_of _ 63768794905881418775392992 2 27 [(945416122166497928944555461551, 1)]
    (apCons c392 apEmpty) (by decide +kernel)

private theorem c457 : Nat.Prime 106387358923716524807713475752456393740167855629859291539 :=
  pock_of _ 262609053836988548674901514 2 27 [(31, 2), (1949, 1), (216294315560034175621753, 1)]
    (apCons c10 (apCons c92 (apCons c359 apEmpty))) (by decide +kernel)

private theorem c458 : Nat.Prime 291121112423229767396396332616085904757167654713377529433 :=
  pock_of _ 550321288690280529336 2 27 [(529002090971392558633517100667729037, 1)]
    (apCons c406 apEmpty) (by decide +kernel)

private theorem c459 : Nat.Prime 1210567282240474528113933975291782550282317878845496967653 :=
  pock_of _ 2513831109231473916 2 28 [(481562694404942748856924336621400984647, 1)]
    (apCons c415 apEmpty) (by decide +kernel)

private theorem c460 : Nat.Prime 10555134955777783414078330085995832946127396083370199442761 :=
  pock_of _ 280 2 28 [(37696910556349226478851178878556546236169271726322140867, 1)]
    (apCons c455 apEmpty) (by decide +kernel)

private theorem c461 : Nat.Prime 10693973578339144739666226906341210840150997269601505895249 :=
  pock_of _ 5652544413008 2 28 [(1891886696852745214527765081467390625082605281, 1)]
    (apCons c433 apEmpty) (by decide +kernel)

private theorem c462 : Nat.Prime 304237397804847458919407183877094698607466627804608553327693 :=
  pock_of _ 1971636854741352418273804 2 29 [(81845467499, 1), (1885345881192044050537427, 1)]
    (apCons c267 (apCons c364 apEmpty)) (by decide +kernel)

private theorem c463 : Nat.Prime 975338451150978703398088091350551472309909937500720685047799 :=
  pock_of _ 6305075174 2 29 [(154691010691346707708276420202845224999677369033177, 1)]
    (apCons c444 apEmpty) (by decide +kernel)

private theorem c464 : Nat.Prime 1075911801979993982060429252856123779115487368830416064610497 :=
  pock_of _ 908608 2 29 [(1184131993092724235380306196793472849804852443331355287, 1)]
    (apCons c451 apEmpty) (by decide +kernel)

private theorem c465 : Nat.Prime 112595147462071192539789448988889059930192105219196517009952641 :=
  pock_of _ 7250787985050240 2 30 [(15528677392611836489601154752789464980530935011, 1)]
    (apCons c434 apEmpty) (by decide +kernel)

private theorem c466 : Nat.Prime 8645217379561536038944151609140420949889427323616818405494786513 :=
  pock_of _ 2730552848 2 31 [(3166105129916729609821546149082415031100481129972555069, 1)]
    (apCons c452 apEmpty) (by decide +kernel)

private theorem c467 : Nat.Prime 12089258196146291747061760000000000000000000000000000000000000583 :=
  pock_of _ 85223547962327571488204350914274 2 31 [(233, 1), (608813286353393924869598874971, 1)]
    (apCons c41 (apCons c391 apEmpty)) (by decide +kernel)

private theorem c468 : Nat.Prime 70295485888615512803910212250646455581833881583904143112583866179 :=
  pock_of _ 3979023082678949743866 2 31 [(17666518747935434676876690171579068089702133, 1)]
    (apCons c430 apEmpty) (by decide +kernel)

private theorem c469 : Nat.Prime 130661841881239957484877048871482915887822692404244477288612040113 :=
  pock_of _ 52199878316749096184653236967056 2 31 [(1297367681, 1), (648380243243, 1), (2975681448169, 1)]
    (apCons c237 (apCons c278 (apCons c287 apEmpty))) (by decide +kernel)

private theorem c470 : Nat.Prime 235888238329678208145935740406050646533745466548963350268575431847 :=
  pock_of _ 1831704483309246 2 32 [(128780728812494413097741538438559614934225533513101, 1)]
    (apCons c442 apEmpty) (by decide +kernel)

private theorem c471 : Nat.Prime 962377804777542130492128026693938832141333144671402418178804698821 :=
  pock_of _ 715107703454726018256706933177980 2 32 [(12438901563917, 1), (108191243117328813227, 1)]
    (apCons c297 (apCons c346 apEmpty)) (by decide +kernel)

private theorem c472 : Nat.Prime 1074966920527420433212725742481690737765444389443046872636573720093 :=
  pock_of _ 811809445919823139312129436 2 32 [(1324161631686147633079708429031465756897, 1)]
    (apCons c417 apEmpty) (by decide +kernel)

private theorem c473 : Nat.Prime 1330877630632711998713399240963346255985889330161650994325137953751 :=
  pock_of _ 8172415551080544764408680998750 2 32 [(162849970405230472624207026159407237, 1)]
    (apCons c403 apEmpty) (by decide +kernel)

private theorem c474 : Nat.Prime 9367311117172872165425609625075523777192191889903428492164072683381 :=
  pock_of _ 20730862286685123660 2 32 [(451853424504645165508165367505990279324035000143, 1)]
    (apCons c439 apEmpty) (by decide +kernel)

private theorem c475 : Nat.Prime 150130937545296572356771972164254457814047970568738777235893533016077 :=
  pock_of _ 156 2 33 [(962377804777542130492128026693938832141333144671402418178804698821, 1)]
    (apCons c471 apEmpty) (by decide +kernel)

private theorem c476 : Nat.Prime 13867073274803723588444162078013810517174232623815304657011800989199701 :=
  pock_of _ 12900 2 34 [(1074966920527420433212725742481690737765444389443046872636573720093, 1)]
    (apCons c472 apEmpty) (by decide +kernel)

private theorem c477 : Nat.Prime 17343773367030267519903781288812032158308062539012091953077767198995511 :=
  pock_of _ 287681792478070 2 34 [(60288046795149138213609406267296135669586620759970850593, 1)]
    (apCons c456 apEmpty) (by decide +kernel)

private theorem c478 : Nat.Prime 135142710284213624988664986780146526213068146576581000586945803671907149 :=
  pock_of _ 2126100855528185646962754291164 2 34 [(63563640423182193042502030879843532314757, 1)]
    (apCons c422 apEmpty) (by decide +kernel)

private theorem c479 : Nat.Prime 1770233475834649679601391043378725622116790493060876801056747470998246101 :=
  pock_of _ 243516353193478804596242240900 2 35 [(7269464463555605175878226069525139368041429, 1)]
    (apCons c426 apEmpty) (by decide +kernel)

private theorem c480 : Nat.Prime 2050773823560610053645205609172376035486179836520607547294916966189367699 :=
  pock_of _ 219686212009936952575612532306 2 35 [(9335013812645868117095376403895083355753633, 1)]
    (apCons c427 apEmpty) (by decide +kernel)

private theorem c481 : Nat.Prime 37457467533064103601722710015050795538230477744013974303169072377994264501 :=
  pock_of _ 225940105547718452053692522436433028 2 35 [(5, 3), (1693169913972486259, 1), (783311546898168683, 1)]
    (apCons c2 (apCons c335 (apCons c332 apEmpty))) (by decide +kernel)

private theorem c482 : Nat.Prime 71292222608527750146200283139640723249805508301861210333154406456151857963 :=
  pock_of _ 1869997258942627551910188454649142 2 36 [(22724411056747451, 1), (1677677762501920399795261, 1)]
    (apCons c323 (apCons c362 apEmpty)) (by decide +kernel)

private theorem c483 : Nat.Prime 205626468715079836805887282144773375470271321471577636832973543510946483501 :=
  pock_of _ 5966121653870659543500 2 36 [(34465684852683971807310143446257658134687906950839241, 1)]
    (apCons c448 apEmpty) (by decide +kernel)

private theorem c484 : Nat.Prime 248063644451341145494649182395412689744530581492654164321720600128173828841 :=
  pock_of _ 378583058105332087126705117119497560 2 36 [(433, 1), (1513261728196682547033171159534336583, 1)]
    (apCons c54 (apCons c407 apEmpty)) (by decide +kernel)

private theorem c485 : Nat.Prime 2531282156308386829416872184173845140273071084428332844414050670944188240903 :=
  pock_of _ 8694945327868997494 2 36 [(291121112423229767396396332616085904757167654713377529433, 1)]
    (apCons c458 apEmpty) (by decide +kernel)

private theorem c486 : Nat.Prime 30680346300794274230660433647640397899788170645078853280082659754365153183017 :=
  pock_of _ 5138926918715221261945776099432424 2 37 [(5970185368673162889534558965303591556548809, 1)]
    (apCons c425 apEmpty) (by decide +kernel)

private theorem c487 : Nat.Prime 3877924263464448622666648186154330754898344901344205917642325627886496385063397 :=
  pock_of _ 1532 2 38 [(2531282156308386829416872184173845140273071084428332844414050670944188240903, 1)]
    (apCons c485 apEmpty) (by decide +kernel)

private theorem c488 : Nat.Prime 14034197543132483267903937241154000627563440286684587185020366620329429691163753 :=
  pock_of _ 46129100644407609864 2 38 [(304237397804847458919407183877094698607466627804608553327693, 1)]
    (apCons c462 apEmpty) (by decide +kernel)

private theorem c489 : Nat.Prime 22003241562073183614589440606123923883382334686426023135604730145521710609775021 :=
  pock_of _ 1591126620888424510344418934098873460 2 38 [(13828718137961522807141514574311460812040487, 1)]
    (apCons c429 apEmpty) (by decide +kernel)

private theorem c490 : Nat.Prime 39702076892899611733220878547754082782173398559158724654848420133314737687333227 :=
  pock_of _ 564788426895694 2 38 [(70295485888615512803910212250646455581833881583904143112583866179, 1)]
    (apCons c468 apEmpty) (by decide +kernel)

private theorem c491 : Nat.Prime 376784255649285000242037595832458597897041996775412680993307513699528326229716429 :=
  pock_of _ 77459986320828759063342982788 2 39 [(4864243766952084250430919056667263867324497927312531, 1)]
    (apCons c446 apEmpty) (by decide +kernel)

private theorem c492 : Nat.Prime 440064831241463672291788812122478477667646693728520462712094602910434212195500421 :=
  pock_of _ 20 2 39 [(22003241562073183614589440606123923883382334686426023135604730145521710609775021, 1)]
    (apCons c489 apEmpty) (by decide +kernel)

private theorem c493 : Nat.Prime 500485058122842995295112885587375702351759060997446656813497797959325600037794341 :=
  pock_of _ 513139882399007153660 2 39 [(975338451150978703398088091350551472309909937500720685047799, 1)]
    (apCons c463 apEmpty) (by decide +kernel)

private theorem c494 : Nat.Prime 500702078263459319174537025249570888246709955377400223021257741084821677152403713 :=
  pock_of _ 5571738673582880585012674816 2 39 [(89864601984551651889336623260997397999865201195136257, 1)]
    (apCons c449 apEmpty) (by decide +kernel)

private theorem c495 : Nat.Prime 2552125102651402221482471378623133248261004636134269919602251482291458864006288463 :=
  pock_of _ 12411462 2 39 [(205626468715079836805887282144773375470271321471577636832973543510946483501, 1)]
    (apCons c483 apEmpty) (by decide +kernel)

private theorem c496 : Nat.Prime 10168329851051656685674180013434579738294620021221683707852288782040833647299020567 :=
  pock_of _ 72681069696763878796801751388364138 2 39 [(139903414925996900856235484354462205481020838207, 1)]
    (apCons c437 apEmpty) (by decide +kernel)

private theorem c497 : Nat.Prime 66009724686219550843768321818371771650147004059278069406814190436565131829325063151 :=
  pock_of _ 150 2 40 [(440064831241463672291788812122478477667646693728520462712094602910434212195500421, 1)]
    (apCons c492 apEmpty) (by decide +kernel)

private theorem c498 : Nat.Prime 327946519496786546635328162691454895422447400421041274363484837035797898521870976739 :=
  pock_of _ 270903174328183465331909946 2 40 [(1210567282240474528113933975291782550282317878845496967653, 1)]
    (apCons c459 apEmpty) (by decide +kernel)

private theorem c499 : Nat.Prime 858941629553278995123607522902050984003492456938168911929993322272716022699236787761 :=
  pock_of _ 138067850588322866348858832720 2 40 [(6221155945379251558815767665032063647011173543155320183, 1)]
    (apCons c453 apEmpty) (by decide +kernel)

private theorem c500 : Nat.Prime 8881784197001252323389053344726562500000000000000000000000000000000000000000000000931 :=
  pock_of _ 237116515930 2 41 [(37457467533064103601722710015050795538230477744013974303169072377994264501, 1)]
    (apCons c481 apEmpty) (by decide +kernel)

private theorem c501 : Nat.Prime 23587176102698973131406910542169002083909254544233350240131131587446568907204895948911 :=
  pock_of _ 2728349683660037261070 2 41 [(8645217379561536038944151609140420949889427323616818405494786513, 1)]
    (apCons c466 apEmpty) (by decide +kernel)

private theorem c502 : Nat.Prime 33062641827785168911141181299540691923789946277246381758902248106191889439626260065323 :=
  pock_of _ 463762253694 2 41 [(71292222608527750146200283139640723249805508301861210333154406456151857963, 1)]
    (apCons c482 apEmpty) (by decide +kernel)

private theorem c503 : Nat.Prime 321885964161590226738061262139749508216129136562385822436287481761944341013107354825469 :=
  pock_of _ 643148 2 42 [(500485058122842995295112885587375702351759060997446656813497797959325600037794341, 1)]
    (apCons c493 apEmpty) (by decide +kernel)

private theorem c504 : Nat.Prime 489716491021788475415415579921560456680650264927026565898972828251753289812305977479227 :=
  pock_of _ 10341740690509649984708819447915315932411906 2 42 [(47353391046749869764190418996626709923208221, 1)]
    (apCons c431 apEmpty) (by decide +kernel)

private theorem c505 : Nat.Prime 1219211305094648479473193481872927834667576992593770717189298225284399541977208231316787 :=
  pock_of _ 3235834 2 42 [(376784255649285000242037595832458597897041996775412680993307513699528326229716429, 1)]
    (apCons c491 apEmpty) (by decide +kernel)

private theorem c506 : Nat.Prime 14919862596875933196400788751000126159639133298431190896856680866994067537604778116053169 :=
  pock_of _ 63249709703727924897744 2 42 [(235888238329678208145935740406050646533745466548963350268575431847, 1)]
    (apCons c470 apEmpty) (by decide +kernel)

private theorem c507 : Nat.Prime 170676555274132171974277914691501574771358362295975962674353045737940041855191232907575549 :=
  pock_of _ 96414714558292748 2 43 [(1770233475834649679601391043378725622116790493060876801056747470998246101, 1)]
    (apCons c479 apEmpty) (by decide +kernel)

private theorem c508 : Nat.Prime 354346719375151061217634369426508398178323581482219687277650995378903825412469582819638693 :=
  pock_of _ 2233714567025021318227787621369154975567124 2 43 [(158635630803576072402017094414464845265610238933, 1)]
    (apCons c438 apEmpty) (by decide +kernel)

private theorem c509 : Nat.Prime 5087053753476703246161649117525379537953138719463776753874204142233256475579554148004305763 :=
  pock_of _ 150675444981578159748516221959967994 2 44 [(33761664046179888354367484756783247409597722127838626373, 1)]
    (apCons c454 apEmpty) (by decide +kernel)

private theorem c510 : Nat.Prime 12681883207344543216940670438350107235693263303666512262328178736944957406964061398645193651 :=
  pock_of _ 850 2 44 [(14919862596875933196400788751000126159639133298431190896856680866994067537604778116053169, 1)]
    (apCons c506 apEmpty) (by decide +kernel)

private theorem c511 : Nat.Prime 18448531484430412710044173632986045378332336656441731631307863246159126998492489417981165569 :=
  pock_of _ 281474976710656 5 44 [(3, 161)]
    (apCons c1 apEmpty) (by decide +kernel)

private theorem c512 : Nat.Prime 24356848165022712132477606520104725518533453128685640844505130879576720609150223301256150529 :=
  pock_of _ 186411333365106930057043456 2 44 [(130661841881239957484877048871482915887822692404244477288612040113, 1)]
    (apCons c469 apEmpty) (by decide +kernel)

private theorem c513 : Nat.Prime 333843767538888366782369740578444967925704821930375014948393262621776316526781487729349203649 :=
  pock_of _ 8408723010624 2 44 [(39702076892899611733220878547754082782173398559158724654848420133314737687333227, 1)]
    (apCons c490 apEmpty) (by decide +kernel)

private theorem c514 : Nat.Prime 440103266884974401768775615363494086903626467858471498837182223177447536868418969144650000653 :=
  pock_of _ 41154325252534033224152943833046348 2 44 [(10693973578339144739666226906341210840150997269601505895249, 1)]
    (apCons c461 apEmpty) (by decide +kernel)

private theorem c515 : Nat.Prime 3542118045010639240328481337533320712639808638036812473211109743262552383710557968252383789249 :=
  pock_of _ 192 2 45 [(18448531484430412710044173632986045378332336656441731631307863246159126998492489417981165569, 1)]
    (apCons c511 apEmpty) (by decide +kernel)

private theorem c516 : Nat.Prime 524744532468751923546122657597368049278513737089035272057324643668607677682302892208099365234877 :=
  pock_of _ 3882891880480872011191724 2 46 [(135142710284213624988664986780146526213068146576581000586945803671907149, 1)]
    (apCons c478 apEmpty) (by decide +kernel)

private theorem c517 : Nat.Prime 6519542401479519437193229910692400254776827172735642048531394395589504266288191697505947728566993 :=
  pock_of _ 470145521861879532985544592 2 46 [(13867073274803723588444162078013810517174232623815304657011800989199701, 1)]
    (apCons c476 apEmpty) (by decide +kernel)

private theorem c518 : Nat.Prime 79164324866862966607842406018063254671922245312646690223362402918484170424104310169552592050324339 :=
  pock_of _ 2412969173790266778911561244443187040848983014022 2 47 [(2003, 1), (16379354757431473299899436165327392704778289793, 1)]
    (apCons c93 (apCons c435 apEmpty)) (by decide +kernel)

private theorem c519 : Nat.Prime 12158129736671364080886280192352136280305445908985401876990335800107686586023081377754367704855688449 :=
  pock_of _ 34311393536 2 48 [(354346719375151061217634369426508398178323581482219687277650995378903825412469582819638693, 1)]
    (apCons c508 apEmpty) (by decide +kernel)

private theorem c520 : Nat.Prime 1900306380941594479763883944859394903933421733915497351026033862324967197615194912638195921621021099043 :=
  pock_of _ 5692202658 2 49 [(333843767538888366782369740578444967925704821930375014948393262621776316526781487729349203649, 1)]
    (apCons c513 apEmpty) (by decide +kernel)

private theorem c521 : Nat.Prime 25181838877952687967894558444449960370773575877690227054594865055319634855344704999729538613191629369239 :=
  pock_of _ 29317287707954423158 2 50 [(858941629553278995123607522902050984003492456938168911929993322272716022699236787761, 1)]
    (apCons c499 apEmpty) (by decide +kernel)

private theorem c522 : Nat.Prime 302182066535432255614734701333399524449282910532282724655138380663835618264136459996754463358299552430869 :=
  pock_of _ 12 2 50 [(25181838877952687967894558444449960370773575877690227054594865055319634855344704999729538613191629369239, 1)]
    (apCons c521 apEmpty) (by decide +kernel)

private theorem c523 : Nat.Prime 48873677980689257489322752273774603865660850176000000000000000000000000000000000000000000000000000000000257 :=
  pock_of _ 3482470431991687437095786752 2 51 [(14034197543132483267903937241154000627563440286684587185020366620329429691163753, 1)]
    (apCons c488 apEmpty) (by decide +kernel)

private theorem c524 : Nat.Prime 8037480562545943774063961638435258139453693382991023311670379647429452389091570630196571368048020948560434907 :=
  pock_of _ 24969962836003131275874 2 52 [(321885964161590226738061262139749508216129136562385822436287481761944341013107354825469, 1)]
    (apCons c503 apEmpty) (by decide +kernel)

private theorem c525 : Nat.Prime 24061864454098019745201137675273543362463183737365201587557274150619759743820677106148175380661181662120334691 :=
  pock_of _ 1897341590416391190 2 52 [(12681883207344543216940670438350107235693263303666512262328178736944957406964061398645193651, 1)]
    (apCons c510 apEmpty) (by decide +kernel)

private theorem c526 : Nat.Prime 1343645645152250046583026779322969373035290953763411540290906502671301148502338015157014479136799509522304469963 :=
  pock_of _ 526481105395788346804820189974 2 53 [(2552125102651402221482471378623133248261004636134269919602251482291458864006288463, 1)]
    (apCons c495 apEmpty) (by decide +kernel)

private theorem c527 : Nat.Prime 21760375341395153068381051655907727095967382639030964563274077189539362958706352952546198966967479080690964643657 :=
  pock_of _ 922551103474621212827306296 2 54 [(23587176102698973131406910542169002083909254544233350240131131587446568907204895948911, 1)]
    (apCons c501 apEmpty) (by decide +kernel)

private theorem c528 : Nat.Prime 228273036346967044979900512337165522400819024722490933829954793073267717315004135590642802687246850771579138344829 :=
  pock_of _ 18809159619191625443907361911340266703562936684139301364 2 54 [(681493, 1), (237379, 1), (95403726647872303, 1), (339142151681581, 1), (2318645840080487, 1)]
    (apCons c173 (apCons c164 (apCons c326 (apCons c310 (apCons c312 apEmpty))))) (by decide +kernel)

private theorem c529 : Nat.Prime 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990307651 :=
  pock_of _ 2602362054648510915299344235578941545247341165127763408702 2 55 [(5, 2), (313601459, 1), (20748552821, 1), (12443101613, 1), (4399055397172301, 1), (1700421722929, 1)]
    (apCons c2 (apCons c228 (apCons c263 (apCons c260 (apCons c316 (apCons c284 apEmpty)))))) (by decide +kernel)

private theorem c530 : Nat.Prime 6908252164760920851405538694468286082230378724259454186289117297729987129104901877330036086277686990797519683837892641 :=
  pock_of _ 737485077451541445273576184020713762008745946305440 2 56 [(9367311117172872165425609625075523777192191889903428492164072683381, 1)]
    (apCons c474 apEmpty) (by decide +kernel)

private theorem c531 : Nat.Prime 12103172569284339801440245074543539980381129340038482040254860663816334464268775601717863310567320052167522024505681719 :=
  pock_of _ 36905933893904110480696739459550162 2 57 [(327946519496786546635328162691454895422447400421041274363484837035797898521870976739, 1)]
    (apCons c498 apEmpty) (by decide +kernel)

private theorem c532 : Nat.Prime 30625747253709548364642140925381769778761724854769008015370572297336808441587616023171225585323934868011288892601297637 :=
  pock_of _ 926294620170741948446379525225132 2 57 [(33062641827785168911141181299540691923789946277246381758902248106191889439626260065323, 1)]
    (apCons c502 apEmpty) (by decide +kernel)

private theorem c533 : Nat.Prime 1229984803535237425357460579824952453848609953896821302286319065669207712270213276022808840210306942692366529569453245201 :=
  pock_of _ 188661216967637097936400 2 57 [(6519542401479519437193229910692400254776827172735642048531394395589504266288191697505947728566993, 1)]
    (apCons c517 apEmpty) (by decide +kernel)

private theorem c534 : Nat.Prime 222337020242360576812569226538683753874082408437758291741262115823894811650848346334502642370010973465496690788650052282107 :=
  pock_of _ 9240224117566 2 59 [(24061864454098019745201137675273543362463183737365201587557274150619759743820677106148175380661181662120334691, 1)]
    (apCons c525 apEmpty) (by decide +kernel)

private theorem c535 : Nat.Prime 40794917954274783314474389422963594412010553412954188046665939634971631296545460720786532465498226465248060567545587093733409 :=
  pock_of _ 1874734112544 2 60 [(21760375341395153068381051655907727095967382639030964563274077189539362958706352952546198966967479080690964643657, 1)]
    (apCons c527 apEmpty) (by decide +kernel)

private theorem c536 : Nat.Prime 7596040312163297274222442578208043236112279041839441308045514203595638030283176823539793587591372230230103933110810192201744487 :=
  pock_of _ 15511097648180555358199996020883251499218 2 61 [(489716491021788475415415579921560456680650264927026565898972828251753289812305977479227, 1)]
    (apCons c504 apEmpty) (by decide +kernel)

private theorem c537 : Nat.Prime 1435036016098684342856030763566710717400773837392460666392490000000000000000000000000000000000000000000000000000000000000000004819 :=
  pock_of _ 282095705223857972559457244169895108486 2 62 [(5087053753476703246161649117525379537953138719463776753874204142233256475579554148004305763, 1)]
    (apCons c509 apEmpty) (by decide +kernel)

private theorem c538 : Nat.Prime 275006373483461607657434076627252658495183350017755660813753981774508905998081919405140568848353397233796618192645698819765129996699 :=
  pock_of _ 27045382822137614860705510198871476972661608850294 2 63 [(10168329851051656685674180013434579738294620021221683707852288782040833647299020567, 1)]
    (apCons c496 apEmpty) (by decide +kernel)

private theorem c539 : Nat.Prime 10533405146807286720373659460502060785759379112212598116064998418834781689316645387966435364502141349866164216580595609788325190062016237 :=
  pock_of _ 23933939916788444284219392156819849057062812 2 65 [(440103266884974401768775615363494086903626467858471498837182223177447536868418969144650000653, 1)]
    (apCons c514 apEmpty) (by decide +kernel)

private theorem c540 : Nat.Prime 2104491907585431988618502284342828809117486560121225263528600151456547899286616078556844571139130505063616644582773621942951905668236317143 :=
  pock_of _ 173879360600562809818 2 66 [(12103172569284339801440245074543539980381129340038482040254860663816334464268775601717863310567320052167522024505681719, 1)]
    (apCons c531 apEmpty) (by decide +kernel)

private theorem c541 : Nat.Prime 87464740776733097769356125936571978049204087241719881761346374524717952404307119962211675102409649648957510056235276523073007403698815894553791 :=
  pock_of _ 2855921850727704857501670 2 68 [(30625747253709548364642140925381769778761724854769008015370572297336808441587616023171225585323934868011288892601297637, 1)]
    (apCons c532 apEmpty) (by decide +kernel)

-- Certificate of the interval witness at n = 72.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step0 : Nat.Prime 53226147145568966538773 :=
  JacECPP.jsound _ 1183557378716908847497
    25180835478898378611740
    39493933291678703994828
    _ c314 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step1 : Nat.Prime 1341813649341212884128133195148171346583217 :=
  JacECPP.jsound _ 113574258926500682709135013645289392351566
    50794769622411738405628442232753490070405
    524665412636667758097978477275871944203145
    _ ec72step0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step2 : Nat.Prime 6550111634550506977535313887336592591205775195579 :=
  JacECPP.jsound _ 6550111634550506977535313887336592591205723527704
    5759979064766877448492622058541835892772535761944
    4628140836261706348610763964594028671730595368603
    _ ec72step1 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step3 : Nat.Prime 435320419232226693726996960333575760451188717346334743 :=
  JacECPP.jsound _ 435320419232226693726996960333575760451186364486494231
    388619968799582738085232499169194986432289631804052466
    30987890920717966495510393651235794956291773977387781
    _ ec72step2 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step4 : Nat.Prime 1574985197394547552707928086798352844400668314256249804024760703 :=
  JacECPP.jsound _ 0
    695068049052134774178804664626336363504278238314582810669817839
    1029295343123506369163453907456894447353475577252287688841111287
    _ ec72step3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step5 : Nat.Prime 12617206416327720444743211903341605507693716246732372929471964007141 :=
  JacECPP.jsound _ 0
    3236874308324618730859208974504432063072305739541586303453614836428
    11048536325451401090580850643970813199711704576011510243626301436938
    _ ec72step4 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step6 : Nat.Prime 3785161924898316133422963571002481578180818670205993135447157839452631 :=
  JacECPP.jsound _ 0
    3690995735197086216552485370418595102420150307348703197104093700066563
    3623864214133987595088649646583690152935506308179137868269886600698860
    _ ec72step5 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step7 : Nat.Prime 318623575352165557163144804516275891842196355385627217478619757827681825367 :=
  JacECPP.jsound _ 318623575352165557163144804516275891842196355385627152476907775770586657367
    299874576135946862598049734117698384663668536087204039407314506834556188585
    65568924462792389808501040003584954185738999921697606840081986261652554812
    _ ec72step6 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step8 : Nat.Prime 34948545486077631302996701028172237472612657134712621950470876785390152376758079 :=
  JacECPP.jsound _ 18296470653613135549039095385329715139065209844609273924661270844964966631956278
    15418411517248436241166007729548802158778359953123496353263643017208353856981413
    29532880154830714549110468410235130112129445645871620935565211525372124656207332
    _ ec72step7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step9 : Nat.Prime 104845636458232893908990103084516712417858282622115240284524573942133328170709217 :=
  JacECPP.jsound _ 0
    53679472961207651969992136388849220706452695103026724219791359529558130400506668
    50049170021355173403349093882943396550261592246390071002048365215601218418101256
    _ ec72step8 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step10 : Nat.Prime 1828719478325954383752695739821996019293107723318409273611729720798226857187151139191539 :=
  JacECPP.jsound _ 1828719478325954383752695739821996019293107723318409273611729720798226857187150988663539
    1261726308649170091727315289606943845159196111205996008188695943931280013575362289358266
    1413938811737358279066212478924606429027930522315411584765478034887373767550267039121786
    _ ec72step9 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step11 : Nat.Prime 61605901785844751279860814083123401897946212972678817956415328472877391717148539225331188339 :=
  JacECPP.jsound _ 61605901785844751279860814083123401897946212972678817956415328472877391717148539225279520464
    56889073502552821887450432055381345646411791517399737565386560760052960756533373649294976195
    51841392668462270008629100880744722694341889108217408322835235933564096457744301390725949977
    _ ec72step10 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step12 : Nat.Prime 400315149804419193816535569912135865532854491895830693126998000233433899229318963095992617385403 :=
  JacECPP.jsound _ 400315149804419193816535569912135865532854491895830693126998000233433899229318963095992466857403
    148670653038655829266367024406921986919360395793808965062328316790087275368600102960328925413434
    150452002026600733368480744471894736560771529544083714124105410322676207865959814852542842040724
    _ ec72step11 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step13 : Nat.Prime 2235413708950676688426461864317244590033150119925014566874446791325840482782854973266023989546865000304371 :=
  JacECPP.jsound _ 0
    454547648055628987746573849927108039487246834668204837485156393815032665253257328880394067209638396854578
    1288571396665158893953428403351099090682035240694230850881347072145531406939900123009891244166974113283268
    _ ec72step12 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step14 : Nat.Prime 387110047758467736629824212364605732241634484215977452491874773237949955643376816263888297522793217582321078929302877571 :=
  JacECPP.jsound _ 0
    235280432862007939982098943977989721654761192066138854956771712460092065098800348405800007450931486992736881991355388029
    339891201897329872505713997515894565808448967313265701833628961659787354597433853113287082105277259056025861438440420868
    _ ec72step13 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step15 : Nat.Prime 69083659122976152278958428938587538975842090053183336171699972490662755075848386590520422317882127178459150982057716188045967 :=
  JacECPP.jsound _ 21662398188056362258586765808352352919934155750688772869596111490475282247275872509646660559989435116215380015029735503915278
    15865206742056498106482897473447896291465572741804285680708668136168824853873354866495824201774950300418103520926916306474556
    55164173109103611736300465499194866305666327691279482813787016154303564300271339446628351819791239518735655336662296867991633
    _ ec72step14 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step16 : Nat.Prime 12570324446698494716374717812807511416966275021897133483130183594606411567923339960484482490364683701689303937494932420259007644923 :=
  JacECPP.jsound _ 9045277432425565435820124812572345236391492471473045244800567682376372264203723309114003149817263792296092815141269943767357863100
    809200544872119139931678876181229263197265769488090540269697101074706364381178090554254371376486681938202701851947183316435123013
    8048444740423997698539973983539470168634655421172022471604850501145020087898524120995754369471159659448303820540089063044537835416
    _ ec72step15 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec72step17 : Nat.Prime 53449019547361999534025300140057538544940601393106611570269540644280818850419033099696863861289188541180498511377339362341642322313421 :=
  JacECPP.jsound _ 23359974619928887248444623539175661227082157519321981074606675349268180055952757936135362791835414213800329199175440231452808408098751
    33997255287181865516999963877130039342639563360413366853023063581002357598306119650282583914093069376423904515867508675930834832660230
    50921604552484066459246199864249827518413767821897579238216681574439967377634110912913050510004954130428138315798478216759480625976254
    _ ec72step16 (by decide +kernel)


-- Certificate of the interval witness at n = 75.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step0 : Nat.Prime 67289572008802678807 :=
  JacECPP.jsound _ 0
    39683557836087189631
    64251046220805113261
    _ c277 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step1 : Nat.Prime 15465698530398609108738009665429941 :=
  JacECPP.jsound _ 0
    12293689831241422184997921781281365
    6273759376304276067769636792888155
    _ ec75step0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step2 : Nat.Prime 7237946912226549067957333193621698819 :=
  JacECPP.jsound _ 0
    5964570845954554689765208509456320003
    3840086781370700573650708465632992474
    _ ec75step1 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step3 : Nat.Prime 24601575620592493612212729077542000558045505839 :=
  JacECPP.jsound _ 0
    3535818622817459495240017119257770972684071801
    6538561314810155503014487603178500975243459878
    _ ec75step2 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step4 : Nat.Prime 2617583315072752554363251894364070881913997148596768383 :=
  JacECPP.jsound _ 0
    1577101442040998691837397702050957036954732171047673829
    279358396569166611160295966394225892711909956417331904
    _ ec75step3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step5 : Nat.Prime 359965794631349919490080249902163788719990807860653347848948958963 :=
  JacECPP.jsound _ 0
    41104089065461518860741988870849598431801841202317293383590662154
    155833053603163178187100485071939274910063972224174517246222520692
    _ ec75step4 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step6 : Nat.Prime 33502759115774061481825676893949931968738507170418104463410095133992776071 :=
  JacECPP.jsound _ 0
    32697976186849247679531037022588823466280424785151104991036727837472624818
    28785557069628721433945687924530057811462196866891899297187404222332342462
    _ ec75step5 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step7 : Nat.Prime 44549317142094959648472428054515791741824118197546086277455106648948056787301782237191 :=
  JacECPP.jsound _ 0
    12059092347220737772709736080955364278332940001992575378141766433974359679005711050316
    5772235012342399035378287561733350156108307523034875547869845452058731228314939567989
    _ ec75step6 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step8 : Nat.Prime 206129690416473378293481924608244568389420194061764101489790657525029342834490921689635427 :=
  JacECPP.jsound _ 0
    139733052620018871307520336600726199013187613421429058265751758462845875536983885114676808
    11069372703268485866861615637650248948332940827723281143696888470212781670800029413699567
    _ ec75step7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step9 : Nat.Prime 14781064455153068215526227544152003586109781840408508925746050691648994156727090183718827656712601221 :=
  JacECPP.jsound _ 0
    4217901700411732862734175584703775863524636538404801819756380847032088091709430137545831551581430070
    12678679985612684701017057943739078152861956207488921589927159861500586129231187366949744778844201094
    _ ec75step8 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step10 : Nat.Prime 320879775673137146818215554170567463529662481568331037137687713070015717517701000142391791250373842527449482937 :=
  JacECPP.jsound _ 57695204350857256719009696674787033532239078671022248711664499676248736743780426189623229085664862276796014126
    57858965844374006142288359766289549552942547766392293411157014605378197554855007962093520911377422464333271608
    261750791685656005755131887032089362846254156644646268164708765661906742850696488894991525493817110043148738391
    _ ec75step9 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step11 : Nat.Prime 940334346171530460723053322911682288569081941591364473366115405412614429438066398476990852070745430496327296856162304681 :=
  JacECPP.jsound _ 834258448322079577340656294587881687749581577430729548060120046968318411943925627333536846227225763356067019627743849921
    792289142025148985062584745193681979455204364308794385328549825560638423303486631217278077141352462232883444657766410744
    627021320948952730630280757556094767655507201275386092518178512378859355590778694855477664853169628868826874456981367396
    _ ec75step10 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step12 : Nat.Prime 3404084980642676748591547067805275905606872396561590682462691463347187725433808034289745102595439279747752026010937097246982857473 :=
  JacECPP.jsound _ 3404084980642676748591547067805275905606872396561590682462691463347187725433808034289745102595439279747752026010937097246832329473
    383385419213210187281822457786358039797424111663285174445705597793229821830852500251565464750604338406950461734131852565511586190
    1258480000701551320096801348804223861091753813642978137044500645931160600934689955734138190482867955512725732595442112857844696296
    _ ec75step11 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ec75step13 : Nat.Prime 426181657761258833198605424151960757395791315610122269092300199179088043392834051588896184557263865748388820264835885609500110149383544922131 :=
  JacECPP.jsound _ 106476565307755484260269872108393933429645450840296829392200228059025541449165581136770755342298939725660632902794953350966869162947803005341
    13071203153098551655575822673131262312570039164470994407768038579094153913557931490541321111548733097915296738777606236552582581122438893337
    265775033384219580589157928036390293872922417972646306020927335441752272293088365613653358508655283236843520307758724879396211076838840394655
    _ ec75step12 (by decide +kernel)


private lemma hit (n : ℕ) {p : ℕ} (hp : Nat.Prime p)
    (bounds : n ^ n ≤ p ∧ p ≤ n ^ n + n ^ 2) : 1 ≤ OeisA69922.a n := by
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr bounds, hp⟩⟩

private lemma at10 : 1 ≤ OeisA69922.a 10 := hit 10 c256 (by decide +kernel)
private lemma at11 : 1 ≤ OeisA69922.a 11 := hit 11 c276 (by decide +kernel)
private lemma at12 : 1 ≤ OeisA69922.a 12 := hit 12 c295 (by decide +kernel)
private lemma at13 : 1 ≤ OeisA69922.a 13 := hit 13 c309 (by decide +kernel)
private lemma at14 : 1 ≤ OeisA69922.a 14 := hit 14 c321 (by decide +kernel)
private lemma at15 : 1 ≤ OeisA69922.a 15 := hit 15 c329 (by decide +kernel)
private lemma at16 : 1 ≤ OeisA69922.a 16 := hit 16 c342 (by decide +kernel)
private lemma at17 : 1 ≤ OeisA69922.a 17 := hit 17 c347 (by decide +kernel)
private lemma at18 : 1 ≤ OeisA69922.a 18 := hit 18 c354 (by decide +kernel)
private lemma at19 : 1 ≤ OeisA69922.a 19 := hit 19 c365 (by decide +kernel)
private lemma at20 : 1 ≤ OeisA69922.a 20 := hit 20 c371 (by decide +kernel)
private lemma at21 : 1 ≤ OeisA69922.a 21 := hit 21 c382 (by decide +kernel)
private lemma at22 : 1 ≤ OeisA69922.a 22 := hit 22 c390 (by decide +kernel)
private lemma at23 : 1 ≤ OeisA69922.a 23 := hit 23 c395 (by decide +kernel)
private lemma at24 : 1 ≤ OeisA69922.a 24 := hit 24 c397 (by decide +kernel)
private lemma at25 : 1 ≤ OeisA69922.a 25 := hit 25 c401 (by decide +kernel)
private lemma at26 : 1 ≤ OeisA69922.a 26 := hit 26 c409 (by decide +kernel)
private lemma at27 : 1 ≤ OeisA69922.a 27 := hit 27 c414 (by decide +kernel)
private lemma at28 : 1 ≤ OeisA69922.a 28 := hit 28 c420 (by decide +kernel)
private lemma at29 : 1 ≤ OeisA69922.a 29 := hit 29 c424 (by decide +kernel)
private lemma at30 : 1 ≤ OeisA69922.a 30 := hit 30 c432 (by decide +kernel)
private lemma at31 : 1 ≤ OeisA69922.a 31 := hit 31 c436 (by decide +kernel)
private lemma at32 : 1 ≤ OeisA69922.a 32 := hit 32 c440 (by decide +kernel)
private lemma at33 : 1 ≤ OeisA69922.a 33 := hit 33 c443 (by decide +kernel)
private lemma at34 : 1 ≤ OeisA69922.a 34 := hit 34 c447 (by decide +kernel)
private lemma at35 : 1 ≤ OeisA69922.a 35 := hit 35 c450 (by decide +kernel)
private lemma at36 : 1 ≤ OeisA69922.a 36 := hit 36 c457 (by decide +kernel)
private lemma at37 : 1 ≤ OeisA69922.a 37 := hit 37 c460 (by decide +kernel)
private lemma at38 : 1 ≤ OeisA69922.a 38 := hit 38 c464 (by decide +kernel)
private lemma at39 : 1 ≤ OeisA69922.a 39 := hit 39 c465 (by decide +kernel)
private lemma at40 : 1 ≤ OeisA69922.a 40 := hit 40 c467 (by decide +kernel)
private lemma at41 : 1 ≤ OeisA69922.a 41 := hit 41 c473 (by decide +kernel)
private lemma at42 : 1 ≤ OeisA69922.a 42 := hit 42 c475 (by decide +kernel)
private lemma at43 : 1 ≤ OeisA69922.a 43 := hit 43 c477 (by decide +kernel)
private lemma at44 : 1 ≤ OeisA69922.a 44 := hit 44 c480 (by decide +kernel)
private lemma at45 : 1 ≤ OeisA69922.a 45 := hit 45 c484 (by decide +kernel)
private lemma at46 : 1 ≤ OeisA69922.a 46 := hit 46 c486 (by decide +kernel)
private lemma at47 : 1 ≤ OeisA69922.a 47 := hit 47 c487 (by decide +kernel)
private lemma at48 : 1 ≤ OeisA69922.a 48 := hit 48 c494 (by decide +kernel)
private lemma at49 : 1 ≤ OeisA69922.a 49 := hit 49 c497 (by decide +kernel)
private lemma at50 : 1 ≤ OeisA69922.a 50 := hit 50 c500 (by decide +kernel)
private lemma at51 : 1 ≤ OeisA69922.a 51 := hit 51 c505 (by decide +kernel)
private lemma at52 : 1 ≤ OeisA69922.a 52 := hit 52 c507 (by decide +kernel)
private lemma at53 : 1 ≤ OeisA69922.a 53 := hit 53 c512 (by decide +kernel)
private lemma at54 : 1 ≤ OeisA69922.a 54 := hit 54 c515 (by decide +kernel)
private lemma at55 : 1 ≤ OeisA69922.a 55 := hit 55 c516 (by decide +kernel)
private lemma at56 : 1 ≤ OeisA69922.a 56 := hit 56 c518 (by decide +kernel)
private lemma at57 : 1 ≤ OeisA69922.a 57 := hit 57 c519 (by decide +kernel)
private lemma at58 : 1 ≤ OeisA69922.a 58 := hit 58 c520 (by decide +kernel)
private lemma at59 : 1 ≤ OeisA69922.a 59 := hit 59 c522 (by decide +kernel)
private lemma at60 : 1 ≤ OeisA69922.a 60 := hit 60 c523 (by decide +kernel)
private lemma at61 : 1 ≤ OeisA69922.a 61 := hit 61 c524 (by decide +kernel)
private lemma at62 : 1 ≤ OeisA69922.a 62 := hit 62 c526 (by decide +kernel)
private lemma at63 : 1 ≤ OeisA69922.a 63 := hit 63 c528 (by decide +kernel)
private lemma at64 : 1 ≤ OeisA69922.a 64 := hit 64 c529 (by decide +kernel)
private lemma at65 : 1 ≤ OeisA69922.a 65 := hit 65 c530 (by decide +kernel)
private lemma at66 : 1 ≤ OeisA69922.a 66 := hit 66 c533 (by decide +kernel)
private lemma at67 : 1 ≤ OeisA69922.a 67 := hit 67 c534 (by decide +kernel)
private lemma at68 : 1 ≤ OeisA69922.a 68 := hit 68 c535 (by decide +kernel)
private lemma at69 : 1 ≤ OeisA69922.a 69 := hit 69 c536 (by decide +kernel)
private lemma at70 : 1 ≤ OeisA69922.a 70 := hit 70 c537 (by decide +kernel)
private lemma at71 : 1 ≤ OeisA69922.a 71 := hit 71 c538 (by decide +kernel)
private lemma at72 : 1 ≤ OeisA69922.a 72 := hit 72 ec72step17 (by decide +kernel)
private lemma at73 : 1 ≤ OeisA69922.a 73 := hit 73 c539 (by decide +kernel)
private lemma at74 : 1 ≤ OeisA69922.a 74 := hit 74 c540 (by decide +kernel)
private lemma at75 : 1 ≤ OeisA69922.a 75 := hit 75 ec75step13 (by decide +kernel)
private lemma at76 : 1 ≤ OeisA69922.a 76 := hit 76 c541 (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem checked (n : ℕ) (hn : 9 < n) (hn' : n ≤ 76) : 1 ≤ OeisA69922.a n := by
  interval_cases n
  · exact at10
  · exact at11
  · exact at12
  · exact at13
  · exact at14
  · exact at15
  · exact at16
  · exact at17
  · exact at18
  · exact at19
  · exact at20
  · exact at21
  · exact at22
  · exact at23
  · exact at24
  · exact at25
  · exact at26
  · exact at27
  · exact at28
  · exact at29
  · exact at30
  · exact at31
  · exact at32
  · exact at33
  · exact at34
  · exact at35
  · exact at36
  · exact at37
  · exact at38
  · exact at39
  · exact at40
  · exact at41
  · exact at42
  · exact at43
  · exact at44
  · exact at45
  · exact at46
  · exact at47
  · exact at48
  · exact at49
  · exact at50
  · exact at51
  · exact at52
  · exact at53
  · exact at54
  · exact at55
  · exact at56
  · exact at57
  · exact at58
  · exact at59
  · exact at60
  · exact at61
  · exact at62
  · exact at63
  · exact at64
  · exact at65
  · exact at66
  · exact at67
  · exact at68
  · exact at69
  · exact at70
  · exact at71
  · exact at72
  · exact at73
  · exact at74
  · exact at75
  · exact at76

end PrimeIntervals69922

theorem OMA.solution : OMA.R_OeisA69922_conjecture_R1_H2_R3.H1 := by
  exact PrimeIntervals69922.checked
