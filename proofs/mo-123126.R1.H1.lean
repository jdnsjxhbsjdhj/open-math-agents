import OMAReductions.R_mo_123126_R1

/-
Proof of OMA.R_mo_123126_R1.H1:
For d = -75/2, the elliptic curve E(-75/2) : y^2 - (73/2)xy - (75/2)y = x^3 - (75/2)x^2
over Q has Mordell-Weil rank 1.

Outline:
1. Explicit AddEquiv to E1 : y^2 = x^3 + 4654 x^2 - 59375 x (u=1/4, r=-25/16, s=73/4, t=-625/64).
2. Lower bound rank >= 1: P0 = (100, 6450) on E1 has 2*P0 = (855625/29584, -7547236875/5088448)
   with v_43(x(2*P0)) = -2; an elementary 43-adic formal-group filtration in (t, w) = (-x/y, -1/y)
   shows 2*P0 has infinite order.
3. 2-descent by 2-isogeny phi : E1 -> E2 (y^2 = x^3 - 9308 x^2 + 21897216 x) and dual phiHat:
   - Every point on E1 has x = b1 * square with b1 in {1, -95} (all other squarefree divisors of
     B = -5^5 * 19 fail mod 3 or mod 16).
   - Every point on E2 has X = b1 * square with b1 in {1, 6, 11, 66} (negative divisors fail in R,
     and {2, 3, 22, 33} fail mod 5).
   - Together with Q0 = (864, 112320) on E2 and R0 = phiHat(Q0) = (4225, -397800), every P in E1
     lies in {0, T, R0, T + R0} + 2 * E1.
4. Naive Nat-height descent: H(Q)^4 <= K_dup * H(2*Q) via explicit Bezout polynomial identity,
   and H(P - R) <= K_R * H(P)^2 for each coset rep R, proving Module.Finite Z E1.Point.
5. Quotient by torsion is free of rank r = finrank Z E1.Point; the surjective homomorphism
   (alpha1, pi) : E1.Point -> ZMod 2 x (Fin r -> ZMod 2) vanishes on 2*E1.Point, so 2^(r+1) <= 4,
   hence r <= 1, and therefore r = 1.
-/

namespace MO123126R1H1Proof

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

abbrev d0 : ℚ := -75 / 2

def W1 : WeierstrassCurve ℚ := ⟨0, 4654, 0, -59375, 0⟩
def W2 : WeierstrassCurve ℚ := ⟨0, -9308, 0, 21897216, 0⟩

abbrev E0 : Affine ℚ := (OMA.S_mo_123126.E d0).toAffine.baseChange ℚ
abbrev E1 : Affine ℚ := W1.toAffine
abbrev E2 : Affine ℚ := W2.toAffine

private lemma E_d0_isElliptic : (OMA.S_mo_123126.E d0).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [OMA.S_mo_123126.E, d0, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/- Section 1: Explicit isomorphism E0.Point ≃+ E1.Point -/

private lemma E0_a₁ : E0.a₁ = -73 / 2 := by
  change (OMA.S_mo_123126.E d0).a₁ = -73 / 2
  norm_num [OMA.S_mo_123126.E, d0]

private lemma E0_a₂ : E0.a₂ = -75 / 2 := rfl
private lemma E0_a₃ : E0.a₃ = -75 / 2 := rfl
private lemma E0_a₄ : E0.a₄ = 0 := rfl
private lemma E0_a₆ : E0.a₆ = 0 := rfl

private lemma E0_eq_iff (x y : ℚ) :
    E0.Equation x y ↔ y ^ 2 + (-73 / 2) * x * y + (-75 / 2) * y = x ^ 3 + (-75 / 2) * x ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff, E0_a₁, E0_a₂, E0_a₃, E0_a₄, E0_a₆]
  simp only [zero_mul, add_zero]

private lemma E1_eq_iff (x y : ℚ) :
    E1.Equation x y ↔ y ^ 2 = x ^ 3 + 4654 * x ^ 2 - 59375 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [E1, W1, sub_eq_add_neg]

private lemma E2_eq_iff (x y : ℚ) :
    E2.Equation x y ↔ y ^ 2 = x ^ 3 - 9308 * x ^ 2 + 21897216 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [E2, W2, sub_eq_add_neg]

private lemma E0_negY (x y : ℚ) : E0.negY x y = -y + (73 / 2) * x + (75 / 2) := by
  rw [WeierstrassCurve.Affine.negY, E0_a₁, E0_a₃]
  ring

private lemma E1_negY (x y : ℚ) : E1.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY]; simp [E1, W1]

private lemma E2_negY (x y : ℚ) : E2.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY]; simp [E2, W2]

private lemma E1_nonsingular_of_eq {x y : ℚ} (h : E1.Equation x y) : E1.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨h, ?_⟩
  rw [E1_eq_iff] at h
  by_contra hbad
  push Not at hbad
  simp only [E1, W1, zero_mul, zero_sub, add_zero, neg_eq_zero] at hbad
  rcases hbad with ⟨h1, h2⟩
  have hy0 : y = 0 := by linarith
  subst hy0
  have hcubic : x ^ 3 + 4654 * x ^ 2 - 59375 * x = 0 := by linarith
  rcases mul_eq_zero.mp (by linear_combination hcubic : x * (x ^ 2 + 4654 * x - 59375) = 0) with rfl | hq
  · norm_num at h1
  · have hlin : -4654 * x + 2 * 59375 = 0 := by linear_combination h1 - 3 * hq
    have hx : x = 59375 / 2327 := by linarith
    rw [hx] at hq
    norm_num at hq

private lemma E2_nonsingular_of_eq {x y : ℚ} (h : E2.Equation x y) : E2.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨h, ?_⟩
  rw [E2_eq_iff] at h
  by_contra hbad
  push Not at hbad
  simp only [E2, W2, zero_mul, zero_sub, add_zero, neg_eq_zero] at hbad
  rcases hbad with ⟨h1, h2⟩
  have hy0 : y = 0 := by linarith
  subst hy0
  have hcubic : x ^ 3 - 9308 * x ^ 2 + 21897216 * x = 0 := by linarith
  rcases mul_eq_zero.mp (by linear_combination hcubic : x * (x ^ 2 - 9308 * x + 21897216) = 0) with rfl | hq
  · norm_num at h1
  · have hlin : 9308 * x - 2 * 21897216 = 0 := by linear_combination h1 - 3 * hq
    have hx : x = 21897216 / 4654 := by linarith
    rw [hx] at hq
    norm_num at hq

private lemma E0_nonsingular_of_eq {x y : ℚ} (h : E0.Equation x y) : E0.Nonsingular x y := by
  have h1 : E1.Equation (16 * x + 25) (64 * y - 1168 * x - 1200) := by
    rw [E0_eq_iff] at h
    rw [E1_eq_iff]
    linear_combination 4096 * h
  have hns := E1_nonsingular_of_eq h1
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at hns ⊢
  refine ⟨h, ?_⟩
  by_contra hbad
  push Not at hbad
  rcases hbad with ⟨hdx, hdy⟩
  have hdy' : 2 * y + (-73 / 2) * x + (-75 / 2) = 0 := by
    rw [E0_a₁, E0_a₃] at hdy; exact hdy
  have hdx' : (-73 / 2) * y - (3 * x ^ 2 + 2 * (-75 / 2) * x) = 0 := by
    rw [E0_a₁, E0_a₂, E0_a₄] at hdx; linarith
  rcases hns.2 with hx1 | hy1
  · apply hx1
    simp only [E1, W1, zero_mul, zero_sub, neg_eq_zero]
    linear_combination -256 * hdx' - 4672 * hdy'
  · apply hy1
    simp only [E1, W1]
    linear_combination 64 * hdy'

private def toE1Fun : E0.Point → E1.Point
  | 0 => 0
  | Point.some x y h => Point.some (16 * x + 25) (64 * y - 1168 * x - 1200) (by
      apply E1_nonsingular_of_eq
      rw [E1_eq_iff]
      have heq := (E0_eq_iff x y).mp h.1
      linear_combination 4096 * heq)

private def toE0Fun : E1.Point → E0.Point
  | 0 => 0
  | Point.some X Y h => Point.some ((X - 25) / 16) ((Y + 73 * X - 625) / 64) (by
      apply E0_nonsingular_of_eq
      rw [E0_eq_iff]
      have heq := (E1_eq_iff X Y).mp h.1
      linear_combination (1 / 4096 : ℚ) * heq)

private lemma toE1Fun_zero : toE1Fun 0 = 0 := rfl

private lemma toE1Fun_some (x y : ℚ) (h : E0.Nonsingular x y) :
    toE1Fun (Point.some x y h) = Point.some (16 * x + 25) (64 * y - 1168 * x - 1200)
      (E1_nonsingular_of_eq (by rw [E1_eq_iff]; linear_combination 4096 * (E0_eq_iff x y).mp h.1)) := rfl

private lemma toE1Fun_add (P Q : E0.Point) : toE1Fun (P + Q) = toE1Fun P + toE1Fun Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change toE1Fun (0 + Q) = toE1Fun 0 + toE1Fun Q
    rw [zero_add, toE1Fun_zero, zero_add]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change toE1Fun (Point.some x₁ y₁ h₁ + 0) = toE1Fun (Point.some x₁ y₁ h₁) + toE1Fun 0
    rw [add_zero, toE1Fun_zero, add_zero]
  have heq₁ := (E0_eq_iff x₁ y₁).mp h₁.1
  have heq₂ := (E0_eq_iff x₂ y₂).mp h₂.1
  have hneg_iff : (x₁ = x₂ ∧ y₁ = E0.negY x₂ y₂) ↔
      (16 * x₁ + 25 = 16 * x₂ + 25 ∧
       64 * y₁ - 1168 * x₁ - 1200 = E1.negY (16 * x₂ + 25) (64 * y₂ - 1168 * x₂ - 1200)) := by
    rw [E0_negY, E1_negY]
    constructor <;> rintro ⟨hx, hy⟩ <;> refine ⟨by linarith, by linarith⟩
  by_cases hxy : x₁ = x₂ ∧ y₁ = E0.negY x₂ y₂
  · have hxy' := hneg_iff.mp hxy
    rw [Point.add_of_Y_eq hxy.1 hxy.2, toE1Fun_zero, toE1Fun_some, toE1Fun_some,
      Point.add_of_Y_eq hxy'.1 hxy'.2]
  · have hxy' : ¬ (16 * x₁ + 25 = 16 * x₂ + 25 ∧
        64 * y₁ - 1168 * x₁ - 1200 = E1.negY (16 * x₂ + 25) (64 * y₂ - 1168 * x₂ - 1200)) :=
      fun hc => hxy (hneg_iff.mpr hc)
    rw [Point.add_some hxy, toE1Fun_some, toE1Fun_some, toE1Fun_some, Point.add_some hxy',
      Point.some.injEq]
    have hslope : E1.slope (16 * x₁ + 25) (16 * x₂ + 25)
        (64 * y₁ - 1168 * x₁ - 1200) (64 * y₂ - 1168 * x₂ - 1200) =
        4 * E0.slope x₁ x₂ y₁ y₂ - 73 := by
      simp only [WeierstrassCurve.Affine.slope, E0_negY, E1_negY]
      by_cases hx : x₁ = x₂
      · subst hx
        have hy : y₁ ≠ -y₂ + (73 / 2) * x₁ + (75 / 2) := by
          intro h0; exact hxy ⟨rfl, by rw [E0_negY]; exact h0⟩
        have hy12 : y₁ = y₂ := by
          have hfac : (y₁ - y₂) * (y₁ + y₂ + (-73 / 2) * x₁ + (-75 / 2)) = 0 := by
            linear_combination heq₁ - heq₂
          rcases mul_eq_zero.mp hfac with h1 | h2
          · linarith
          · exact absurd (by linarith) hy
        subst hy12
        have hden : 2 * y₁ + (-73 / 2) * x₁ + (-75 / 2) ≠ 0 := fun h0 => hy (by linarith)
        have hne1 : 64 * y₁ - 1168 * x₁ - 1200 ≠ -(64 * y₁ - 1168 * x₁ - 1200) := by
          intro h0; apply hy; linarith
        simp only [ite_true, if_neg hy, if_neg hne1]
        set d := 4 * y₁ - 73 * x₁ - 75
        have hd : d ≠ 0 := fun h0 => hden (by dsimp only [d] at h0; linarith)
        rw [E0_a₁, E0_a₂, E0_a₄]
        simp only [E1, W1]
        rw [show 64 * y₁ - 1168 * x₁ - 1200 - -(64 * y₁ - 1168 * x₁ - 1200) = 32 * d by
              dsimp only [d]; ring,
          show y₁ - (-y₁ + 73 / 2 * x₁ + 75 / 2) = d / 2 by dsimp only [d]; ring]
        field_simp [hd]
        dsimp only [d]
        ring
      · have hx' : 16 * x₁ + 25 ≠ 16 * x₂ + 25 := fun h => hx (by linarith)
        simp only [if_neg hx, if_neg hx']
        have h2 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        rw [show (16 * x₁ + 25) - (16 * x₂ + 25) = 16 * (x₁ - x₂) by ring]
        field_simp [h2]
        ring
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, E0_negY, E1_negY, hslope]
    rw [E0_a₁, E0_a₂]
    simp only [E1, W1]
    constructor <;> ring

private def isoE0E1 : E0.Point ≃+ E1.Point where
  toFun := toE1Fun
  invFun := toE0Fun
  left_inv := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [toE1Fun, toE0Fun, Point.some.injEq]
      constructor <;> ring
  right_inv := by
    rintro (_ | ⟨X, Y, h⟩)
    · rfl
    · simp only [toE1Fun, toE0Fun, Point.some.injEq]
      constructor <;> ring
  map_add' := toE1Fun_add

/- Section 2: Infinite-order point P0 = (100, 6450) via 43-adic filtration -/

private def P0 : E1.Point :=
  Point.some 100 6450 (E1_nonsingular_of_eq (by rw [E1_eq_iff]; norm_num))

private def T1 : E1.Point :=
  Point.some 0 0 (E1_nonsingular_of_eq (by rw [E1_eq_iff]; norm_num))

private def T2 : E2.Point :=
  Point.some 0 0 (E2_nonsingular_of_eq (by rw [E2_eq_iff]; norm_num))

private def Q0 : E2.Point :=
  Point.some 864 112320 (E2_nonsingular_of_eq (by rw [E2_eq_iff]; norm_num))

private def R0 : E1.Point :=
  Point.some 4225 (-397800) (E1_nonsingular_of_eq (by rw [E1_eq_iff]; norm_num))

private lemma two_P0_eq :
    P0 + P0 = Point.some (855625 / 29584) (-7547236875 / 5088448)
      (E1_nonsingular_of_eq (by rw [E1_eq_iff]; norm_num)) := by
  have hne : ¬ ((100 : ℚ) = 100 ∧ (6450 : ℚ) = E1.negY 100 6450) := by
    rw [E1_negY]; norm_num
  rw [P0, Point.add_some hne, Point.some.injEq]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.slope, E1, W1]
  norm_num

-- 43-adic divisibility predicate on Q: q = a / b with 43^r | a and ¬ 43 | b
private def Div43 (r : ℕ) (q : ℚ) : Prop :=
  ((43 : ℤ) ^ r ∣ q.num) ∧ ¬ ((43 : ℕ) ∣ q.den)

private lemma div43_zero (r : ℕ) : Div43 r 0 := by
  refine ⟨dvd_zero _, by norm_num⟩

private lemma div43_of_dvd {r : ℕ} {a b : ℤ} (hb : b ≠ 0) (ha : (43 : ℤ) ^ r ∣ a)
    (hb43 : ¬ (43 : ℤ) ∣ b) : Div43 r ((a : ℚ) / (b : ℚ)) := by
  have hp43 : Nat.Prime 43 := by decide
  have h43z : Prime (43 : ℤ) := Nat.prime_iff_prime_int.mp hp43
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hmul : q.num * b = a * (q.den : ℤ) := by
    have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
    have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have h := (div_eq_div_iff hqden hb').mp hq
    exact_mod_cast h
  have hcop : IsCoprime (q.num) (q.den : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact q.reduced
  have hden_ndvd : ¬ (43 : ℕ) ∣ q.den := by
    intro hd
    have hdz : (43 : ℤ) ∣ (q.den : ℤ) := Int.ofNat_dvd.mpr hd
    have h43_dvd_qb : (43 : ℤ) ∣ q.num * b := by
      rw [hmul]; exact dvd_mul_of_dvd_right hdz a
    rcases h43z.dvd_or_dvd h43_dvd_qb with hnum | hb'
    · exact absurd (isUnit_of_dvd_one (by
        obtain ⟨u, v, huv⟩ := hcop
        have : (43 : ℤ) ∣ u * q.num + v * (q.den : ℤ) :=
          dvd_add (dvd_mul_of_dvd_right hnum u) (dvd_mul_of_dvd_right hdz v)
        rwa [huv] at this)) h43z.not_isUnit
    · exact hb43 hb'
  refine ⟨?_, hden_ndvd⟩
  have hcop43 : IsCoprime ((43 : ℤ) ^ r) b := by
    refine IsCoprime.pow_left ?_
    rw [Int.isCoprime_iff_nat_coprime]
    have hp_cop : Nat.Coprime 43 b.natAbs :=
      hp43.coprime_iff_not_dvd.mpr (fun h => hb43 (Int.natCast_dvd.mpr h))
    simpa using hp_cop
  have hdvd_qb : (43 : ℤ) ^ r ∣ q.num * b := by
    rw [hmul]; exact dvd_mul_of_dvd_left ha _
  exact hcop43.dvd_of_dvd_mul_right hdvd_qb

private lemma div43_mono {r s : ℕ} (hrs : r ≤ s) {q : ℚ} (h : Div43 s q) : Div43 r q :=
  ⟨dvd_trans (pow_dvd_pow (43 : ℤ) hrs) h.1, h.2⟩

private lemma div43_add {r : ℕ} {x y : ℚ} (hx : Div43 r x) (hy : Div43 r y) :
    Div43 r (x + y) := by
  have hp43 : Prime (43 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 43)
  have heq : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
      (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ℚ) := by
    have hx' := (Rat.num_div_den x).symm
    have hy' := (Rat.num_div_den y).symm
    have hdx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hdy : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    conv_lhs => rw [hx', hy']
    push_cast
    field_simp [hdx, hdy]
  rw [heq]
  apply div43_of_dvd (mul_ne_zero (Int.natCast_ne_zero.mpr x.den_nz) (Int.natCast_ne_zero.mpr y.den_nz))
  · exact dvd_add (dvd_mul_of_dvd_left hx.1 _) (dvd_mul_of_dvd_left hy.1 _)
  · intro h
    rcases hp43.dvd_or_dvd h with h1 | h2
    · exact hx.2 (Int.ofNat_dvd.mp h1)
    · exact hy.2 (Int.ofNat_dvd.mp h2)

private lemma div43_neg {r : ℕ} {x : ℚ} (hx : Div43 r x) : Div43 r (-x) := by
  have heq : -x = ((-x.num : ℤ) : ℚ) / ((x.den : ℤ) : ℚ) := by
    have hx' := (Rat.num_div_den x).symm
    conv_lhs => rw [hx']
    push_cast
    ring
  rw [heq]
  exact div43_of_dvd (Int.natCast_ne_zero.mpr x.den_nz) (dvd_neg.mpr hx.1)
    (fun h => hx.2 (Int.ofNat_dvd.mp h))

private lemma div43_sub {r : ℕ} {x y : ℚ} (hx : Div43 r x) (hy : Div43 r y) :
    Div43 r (x - y) := by
  rw [sub_eq_add_neg]; exact div43_add hx (div43_neg hy)

private lemma div43_mul {r s : ℕ} {x y : ℚ} (hx : Div43 r x) (hy : Div43 s y) :
    Div43 (r + s) (x * y) := by
  have hp43 : Prime (43 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 43)
  have heq : x * y = ((x.num * y.num : ℤ) : ℚ) / (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ℚ) := by
    have hx' := (Rat.num_div_den x).symm
    have hy' := (Rat.num_div_den y).symm
    conv_lhs => rw [hx', hy']
    push_cast
    ring
  rw [heq]
  apply div43_of_dvd (mul_ne_zero (Int.natCast_ne_zero.mpr x.den_nz) (Int.natCast_ne_zero.mpr y.den_nz))
  · rw [pow_add]; exact mul_dvd_mul hx.1 hy.1
  · intro h
    rcases hp43.dvd_or_dvd h with h1 | h2
    · exact hx.2 (Int.ofNat_dvd.mp h1)
    · exact hy.2 (Int.ofNat_dvd.mp h2)

private lemma div43_int (n : ℤ) : Div43 0 (n : ℚ) := by
  refine ⟨by simp, by simp⟩

private lemma div43_div_one_sub {r : ℕ} {x y : ℚ} (hx : Div43 r x) (hy : Div43 1 y) :
    Div43 r (x / (1 - y)) := by
  have hp43 : Prime (43 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 43)
  have h1y_ne : (y.den : ℤ) - y.num ≠ 0 := by
    intro h0
    have h1 : (43 : ℤ) ∣ y.num := by simpa using hy.1
    have h2 : (43 : ℤ) ∣ (y.den : ℤ) := by
      have : (y.den : ℤ) = y.num := by omega
      rwa [this]
    exact hy.2 (Int.ofNat_dvd.mp h2)
  have heq : x / (1 - y) = ((x.num * (y.den : ℤ) : ℤ) : ℚ) /
      (((x.den : ℤ) * ((y.den : ℤ) - y.num) : ℤ) : ℚ) := by
    have hx' := (Rat.num_div_den x).symm
    have hy' := (Rat.num_div_den y).symm
    have hdx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hdy : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    have h1y' : ((y.den : ℤ) - y.num : ℚ) ≠ 0 := by exact_mod_cast h1y_ne
    conv_lhs => rw [hx', hy']
    push_cast
    have hsub : 1 - (y.num : ℚ) / (y.den : ℚ) = ((y.den : ℚ) - (y.num : ℚ)) / (y.den : ℚ) := by
      field_simp [hdy]
    rw [hsub]
    field_simp [hdx, hdy, h1y']
  rw [heq]
  apply div43_of_dvd (mul_ne_zero (Int.natCast_ne_zero.mpr x.den_nz) h1y_ne)
  · exact dvd_mul_of_dvd_left hx.1 _
  · intro h
    rcases hp43.dvd_or_dvd h with h1 | h2
    · exact hx.2 (Int.ofNat_dvd.mp h1)
    · have hyn : (43 : ℤ) ∣ y.num := by simpa using hy.1
      have hyd : (43 : ℤ) ∣ (y.den : ℤ) := by
        have : (y.den : ℤ) = ((y.den : ℤ) - y.num) + y.num := by ring
        rw [this]
        exact dvd_add h2 hyn
      exact hy.2 (Int.ofNat_dvd.mp hyd)

private def coordT : E1.Point → ℚ
  | 0 => 0
  | Point.some x y _ => if y = 0 then 0 else -x / y

private def coordW : E1.Point → ℚ
  | 0 => 0
  | Point.some _ y _ => if y = 0 then 0 else -1 / y

private def InFiltration (r : ℕ) (P : E1.Point) : Prop :=
  match P with
  | 0 => True
  | Point.some x y _ => y ≠ 0 ∧ Div43 r (-x / y) ∧ Div43 (3 * r) (-1 / y)

private lemma coordT_neg (P : E1.Point) : coordT (-P) = -coordT P := by
  rcases P with _ | ⟨x, y, h⟩
  · change coordT (-0) = -coordT 0
    simp [coordT]
  · rw [Point.neg_some]
    simp only [coordT, E1_negY]
    by_cases hy : y = 0
    · simp [hy]
    · simp only [if_neg hy, if_neg (neg_ne_zero.mpr hy)]
      ring

private lemma inFiltration_neg {r : ℕ} {P : E1.Point} (h : InFiltration r P) :
    InFiltration r (-P) := by
  rcases P with _ | ⟨x, y, hp⟩
  · trivial
  · rcases h with ⟨hy, ht, hw⟩
    rw [Point.neg_some]
    simp only [InFiltration, E1_negY]
    refine ⟨neg_ne_zero.mpr hy, ?_, ?_⟩
    · rw [show -x / -y = -(-x / y) by ring]; exact div43_neg ht
    · rw [show (-1 : ℚ) / -y = -(-1 / y) by ring]; exact div43_neg hw

private lemma inFiltration_vieta {x₁ y₁ x₂ y₂ x₃ y₃ lam nu : ℚ}
    (h₁ : E1.Equation x₁ y₁) (h₂ : E1.Equation x₂ y₂) (h₃ : E1.Equation x₃ y₃)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hnu_ne : nu ≠ 0)
    (hneg : ¬ (x₁ = x₂ ∧ y₁ = E1.negY x₂ y₂))
    (hs_eq : E1.slope x₁ x₂ y₁ y₂ = lam / nu)
    (hx3_def : x₃ = E1.addX x₁ x₂ (E1.slope x₁ x₂ y₁ y₂))
    (hy3_def : y₃ = E1.addY x₁ x₂ y₁ (E1.slope x₁ x₂ y₁ y₂))
    (hline1 : nu * y₁ = lam * x₁ - 1) (hline2 : nu * y₂ = lam * x₂ - 1)
    (hdv_ne : 1 - (-(4654 * lam - 59375 * lam ^ 2)) ≠ 0) :
    let t₁ := -x₁ / y₁
    let t₂ := -x₂ / y₂
    let err := (4654 * nu - 2 * 59375 * lam * nu) / (1 - (-(4654 * lam - 59375 * lam ^ 2)))
    let t₃ := -(t₁ + t₂ + err)
    let w₃ := lam * t₃ + nu
    y₃ ≠ 0 ∧ -x₃ / y₃ = -t₃ ∧ -1 / y₃ = -w₃ := by
  intro t₁ t₂ err t₃ w₃
  set denom_vieta_sub := -(4654 * lam - 59375 * lam ^ 2)
  have hline3 : nu * (-y₃) = lam * x₃ - 1 := by
    have hy3 : y₃ = -(E1.slope x₁ x₂ y₁ y₂ * (x₃ - x₁) + y₁) := by
      rw [hy3_def, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, E1_negY, hx3_def]
    rw [hy3, hs_eq]
    field_simp [hnu_ne]
    linear_combination hline1
  have hy₃_ne : y₃ ≠ 0 := by
    intro hy0
    have hx3 : lam * x₃ = 1 := by rw [hy0, neg_zero, mul_zero] at hline3; linarith
    have heq3 : (0 : ℚ) ^ 2 = x₃ ^ 3 + 4654 * x₃ ^ 2 - 59375 * x₃ := by
      have h := (E1_eq_iff x₃ y₃).mp h₃
      rwa [hy0] at h
    have hlam_ne : lam ≠ 0 := by intro hl; rw [hl, zero_mul] at hx3; norm_num at hx3
    have hx3_eq : x₃ = 1 / lam := by field_simp [hlam_ne]; linarith
    rw [hx3_eq] at heq3
    have hpoly : 1 + 4654 * lam - 59375 * lam ^ 2 = 0 := by
      field_simp [hlam_ne] at heq3
      linarith
    have h1 : 1 - denom_vieta_sub = 0 := by dsimp only [denom_vieta_sub]; linarith
    exact hdv_ne h1
  have hx3_sum : x₁ + x₂ + x₃ = (lam / nu) ^ 2 - 4654 := by
    rw [hx3_def, hs_eq, WeierstrassCurve.Affine.addX]
    simp only [E1, W1]; ring
  have hpoly_x : ∀ x y : ℚ, E1.Equation x y → nu * y = lam * x - 1 →
      nu ^ 2 * x ^ 3 + (4654 * nu ^ 2 - lam ^ 2) * x ^ 2 + (2 * lam - 59375 * nu ^ 2) * x - 1 = 0 := by
    intro x y heq hlin
    rw [E1_eq_iff] at heq
    linear_combination -nu ^ 2 * heq + (nu * y + lam * x - 1) * hlin
  have hp1 := hpoly_x x₁ y₁ h₁ hline1
  have hp2 := hpoly_x x₂ y₂ h₂ hline2
  have hx3' : nu ^ 2 * x₃ = lam ^ 2 - 4654 * nu ^ 2 - nu ^ 2 * (x₁ + x₂) := by
    field_simp [hnu_ne] at hx3_sum; linarith
  have he2 : nu ^ 2 * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) = 2 * lam - 59375 * nu ^ 2 := by
    by_cases hx12 : x₁ = x₂
    · subst hx12
      have hy12 : y₁ = y₂ := by
        have e1 := (E1_eq_iff x₁ y₁).mp h₁
        have e2 := (E1_eq_iff x₁ y₂).mp h₂
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : y₁ ^ 2 = y₂ ^ 2) with h | h
        · exact h
        · exact absurd ⟨rfl, by rw [E1_negY]; exact h⟩ hneg
      subst hy12
      have hder : 3 * nu ^ 2 * x₁ ^ 2 + 2 * (4654 * nu ^ 2 - lam ^ 2) * x₁ +
          (2 * lam - 59375 * nu ^ 2) = 0 := by
        have hs1 : 2 * y₁ * (lam / nu) = 3 * x₁ ^ 2 + 2 * 4654 * x₁ - 59375 := by
          have hs' := hs_eq
          have hy_n : y₁ ≠ -y₁ := fun h0 => hy₁ (by linarith)
          simp only [WeierstrassCurve.Affine.slope, E1_negY, ite_true, if_neg hy_n] at hs'
          simp only [E1, W1] at hs'
          rw [show y₁ - -y₁ = 2 * y₁ by ring] at hs'
          have := (div_eq_iff (mul_ne_zero (by norm_num) hy₁)).mp hs'
          linarith
        have hs1' : 2 * (nu * y₁) * lam = nu ^ 2 * (3 * x₁ ^ 2 + 2 * 4654 * x₁ - 59375) := by
          field_simp [hnu_ne] at hs1; linear_combination nu * hs1
        linear_combination -hs1' + 2 * lam * hline1
      linear_combination -hder + 2 * x₁ * hx3'
    · have hdiff : nu ^ 2 * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) +
          (4654 * nu ^ 2 - lam ^ 2) * (x₁ + x₂) + (2 * lam - 59375 * nu ^ 2) = 0 := by
        have hfac : (x₁ - x₂) * (nu ^ 2 * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) +
            (4654 * nu ^ 2 - lam ^ 2) * (x₁ + x₂) + (2 * lam - 59375 * nu ^ 2)) = 0 := by
          linear_combination hp1 - hp2
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hx12)
      linear_combination -hdiff + (x₁ + x₂) * hx3'
  have he3 : nu ^ 2 * (x₁ * x₂ * x₃) = 1 := by
    linear_combination hp1 + x₁ * he2 - x₁ ^ 2 * hx3'
  have hnu2 : nu ^ 2 ≠ 0 := pow_ne_zero 2 hnu_ne
  have hden_eq : (nu * y₁) * (nu * y₂) * (nu * (-y₃)) = -(1 - denom_vieta_sub) := by
    apply mul_left_cancel₀ hnu2
    rw [hline1, hline2, hline3]
    dsimp only [denom_vieta_sub]
    have hx3s : nu ^ 2 * (x₁ + x₂ + x₃) = lam ^ 2 - 4654 * nu ^ 2 := by
      field_simp [hnu_ne] at hx3_sum; linarith
    linear_combination lam ^ 3 * he3 - lam ^ 2 * he2 + lam * hx3s
  have hnum_eq : nu ^ 3 * (x₁ * y₂ * (-y₃) + x₂ * y₁ * (-y₃) + x₃ * y₁ * y₂) =
      -(4654 * nu - 2 * 59375 * lam * nu) := by
    apply mul_left_cancel₀ hnu2
    have hx3s : nu ^ 2 * (x₁ + x₂ + x₃) = lam ^ 2 - 4654 * nu ^ 2 := by
      field_simp [hnu_ne] at hx3_sum; linarith
    rw [show nu ^ 2 * (nu ^ 3 * (x₁ * y₂ * (-y₃) + x₂ * y₁ * (-y₃) + x₃ * y₁ * y₂)) =
      nu ^ 3 * (x₁ * (nu * y₂) * (nu * (-y₃)) + x₂ * (nu * y₁) * (nu * (-y₃)) +
        x₃ * (nu * y₁) * (nu * y₂)) by ring]
    rw [hline1, hline2, hline3]
    linear_combination 3 * nu * lam ^ 2 * he3 - 2 * nu * lam * he2 + nu * hx3s
  have hy_prod_ne : y₁ * y₂ * (-y₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hy₁ hy₂) (neg_ne_zero.mpr hy₃_ne)
  have hprod_sum : (1 - denom_vieta_sub) * (t₁ + t₂ + x₃ / y₃) = -(4654 * nu - 2 * 59375 * lam * nu) := by
    have hsum_frac : t₁ + t₂ + x₃ / y₃ =
        -(x₁ * y₂ * (-y₃) + x₂ * y₁ * (-y₃) + x₃ * y₁ * y₂) / (y₁ * y₂ * (-y₃)) := by
      dsimp only [t₁, t₂]
      field_simp [hy₁, hy₂, hy₃_ne]
    rw [hsum_frac]
    have hden_eq' : nu ^ 3 * (y₁ * y₂ * (-y₃)) = -(1 - denom_vieta_sub) := by
      linear_combination hden_eq
    have hmul : (1 - denom_vieta_sub) * (-(x₁ * y₂ * (-y₃) + x₂ * y₁ * (-y₃) + x₃ * y₁ * y₂)) =
        -(4654 * nu - 2 * 59375 * lam * nu) * (y₁ * y₂ * (-y₃)) := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hnu_ne)
      have h1 : nu ^ 3 * ((1 - denom_vieta_sub) *
          (-(x₁ * y₂ * (-y₃) + x₂ * y₁ * (-y₃) + x₃ * y₁ * y₂))) =
          -(1 - denom_vieta_sub) * (nu ^ 3 * (x₁ * y₂ * (-y₃) + x₂ * y₁ * (-y₃) + x₃ * y₁ * y₂)) := by ring
      have h2 : nu ^ 3 * (-(4654 * nu - 2 * 59375 * lam * nu) * (y₁ * y₂ * (-y₃))) =
          -(4654 * nu - 2 * 59375 * lam * nu) * (nu ^ 3 * (y₁ * y₂ * (-y₃))) := by ring
      rw [h1, h2, hnum_eq, hden_eq']
      ring
    field_simp [hy_prod_ne]
    linarith
  have h1 : t₁ + t₂ + x₃ / y₃ = -err := by
    dsimp only [err]
    rw [← neg_div, eq_div_iff hdv_ne]
    linear_combination hprod_sum
  have h2' : x₃ / y₃ = t₃ := by dsimp only [t₃]; linarith
  have ht'_eq : -x₃ / y₃ = -t₃ := by rw [neg_div, h2']
  have hw'_eq : -1 / y₃ = -w₃ := by
    have h1' : 1 / y₃ = lam * (x₃ / y₃) + nu := by
      field_simp [hy₃_ne]; linear_combination hline3
    have h3' : 1 / y₃ = w₃ := by dsimp only [w₃]; rw [← h2']; exact h1'
    rw [neg_div, h3']
  exact ⟨hy₃_ne, ht'_eq, hw'_eq⟩

private lemma inFiltration_add {r : ℕ} (hr : 1 ≤ r) {P Q : E1.Point}
    (hP : InFiltration r P) (hQ : InFiltration r Q) :
    InFiltration r (P + Q) ∧ Div43 (3 * r) (coordT (P + Q) - (coordT P + coordT Q)) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change InFiltration r (0 + Q) ∧ Div43 (3 * r) (coordT (0 + Q) - (coordT 0 + coordT Q))
    refine ⟨by simpa using hQ, ?_⟩
    simp [coordT, div43_zero]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change InFiltration r (Point.some x₁ y₁ h₁ + 0) ∧
      Div43 (3 * r) (coordT (Point.some x₁ y₁ h₁ + 0) - (coordT (Point.some x₁ y₁ h₁) + coordT 0))
    refine ⟨by simpa using hP, ?_⟩
    simp [coordT, div43_zero]
  rcases hP with ⟨hy₁, ht₁, hw₁⟩
  rcases hQ with ⟨hy₂, ht₂, hw₂⟩
  set t₁ : ℚ := -x₁ / y₁
  set w₁ : ℚ := -1 / y₁
  set t₂ : ℚ := -x₂ / y₂
  set w₂ : ℚ := -1 / y₂
  have hw₁_ne : w₁ ≠ 0 := by positivity
  have hw₂_ne : w₂ ≠ 0 := by positivity
  have hcoordT1 : coordT (Point.some x₁ y₁ h₁) = t₁ := by simp [coordT, hy₁, t₁]
  have hcoordT2 : coordT (Point.some x₂ y₂ h₂) = t₂ := by simp [coordT, hy₂, t₂]
  have heq₁ : w₁ = t₁ ^ 3 + 4654 * t₁ ^ 2 * w₁ - 59375 * t₁ * w₁ ^ 2 := by
    have h := (E1_eq_iff x₁ y₁).mp h₁.1
    dsimp only [t₁, w₁]
    field_simp [hy₁]
    linear_combination -h
  have heq₂ : w₂ = t₂ ^ 3 + 4654 * t₂ ^ 2 * w₂ - 59375 * t₂ * w₂ ^ 2 := by
    have h := (E1_eq_iff x₂ y₂).mp h₂.1
    dsimp only [t₂, w₂]
    field_simp [hy₂]
    linear_combination -h
  have hxy_neg : (x₁ = x₂ ∧ y₁ = E1.negY x₂ y₂) ↔ (t₁ = -t₂ ∧ w₁ = -w₂) := by
    simp only [E1_negY, t₁, w₁, t₂, w₂]
    constructor
    · rintro ⟨rfl, rfl⟩; constructor <;> ring
    · rintro ⟨ht, hw⟩
      have hy : y₁ = -y₂ := by
        field_simp [hy₁, hy₂] at hw
        linarith
      subst hy
      have hx : x₁ = x₂ := by
        have h1 : x₁ / y₂ = x₂ / y₂ := by
          have : -x₁ / -y₂ = -(-x₂ / y₂) := ht
          have : x₁ / y₂ = x₂ / y₂ := by field_simp [hy₂] at this ⊢; linarith
          exact this
        exact (div_left_inj' hy₂).mp h1
      exact ⟨hx, rfl⟩
  by_cases hneg : x₁ = x₂ ∧ y₁ = E1.negY x₂ y₂
  · rw [Point.add_of_Y_eq hneg.1 hneg.2]
    have htw := hxy_neg.mp hneg
    refine ⟨trivial, ?_⟩
    rw [hcoordT1, hcoordT2, htw.1]
    simp [coordT, div43_zero]
  · -- Nonzero sum! Define formal-group slope lam in (t, w)
    let lam_num : ℚ := t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 + 4654 * (t₁ + t₂) * w₁ - 59375 * w₁ ^ 2
    let lam_den_sub : ℚ := 4654 * t₂ ^ 2 - 59375 * t₂ * (w₁ + w₂)
    have hlam_num : Div43 (2 * r) lam_num := by
      have h1 : Div43 (2 * r) (t₂ ^ 2) := by
        rw [sq, show 2 * r = r + r by omega]; exact div43_mul ht₂ ht₂
      have h2 : Div43 (2 * r) (t₁ * t₂) := by
        rw [show 2 * r = r + r by omega]; exact div43_mul ht₁ ht₂
      have h3 : Div43 (2 * r) (t₁ ^ 2) := by
        rw [sq, show 2 * r = r + r by omega]; exact div43_mul ht₁ ht₁
      have h4 : Div43 (2 * r) (4654 * (t₁ + t₂) * w₁) := by
        have h0 := div43_mul (div43_int 4654) (div43_add ht₁ ht₂)
        have h5 := div43_mul h0 hw₁
        exact div43_mono (by omega) h5
      have h5 : Div43 (2 * r) (59375 * w₁ ^ 2) := by
        have hsq : Div43 (3 * r + 3 * r) (w₁ ^ 2) := by rw [sq]; exact div43_mul hw₁ hw₁
        have h0 := div43_mul (div43_int 59375) hsq
        exact div43_mono (by omega) h0
      exact div43_sub (div43_add (div43_add (div43_add h1 h2) h3) h4) h5
    have hlam_den : Div43 1 lam_den_sub := by
      have h1 : Div43 (2 * r) (4654 * t₂ ^ 2) := by
        have hsq : Div43 (r + r) (t₂ ^ 2) := by rw [sq]; exact div43_mul ht₂ ht₂
        exact div43_mono (by omega) (div43_mul (div43_int 4654) hsq)
      have h2 : Div43 (4 * r) (59375 * t₂ * (w₁ + w₂)) := by
        have h0 := div43_mul (div43_int 59375) ht₂
        have h3 := div43_mul h0 (div43_add hw₁ hw₂)
        exact div43_mono (by omega) h3
      exact div43_sub (div43_mono (by omega) h1) (div43_mono (by omega) h2)
    have h1_sub_den_ne : 1 - lam_den_sub ≠ 0 := by
      intro h0
      have h1 : lam_den_sub = 1 := by linarith
      have hd := hlam_den.1
      rw [h1] at hd
      norm_num at hd
    let lam : ℚ := lam_num / (1 - lam_den_sub)
    have hlam : Div43 (2 * r) lam := div43_div_one_sub hlam_num hlam_den
    let nu : ℚ := w₁ - lam * t₁
    have hnu : Div43 (3 * r) nu :=
      div43_sub hw₁ (by rw [show 3 * r = 2 * r + r by omega]; exact div43_mul hlam ht₁)
    let denom_vieta_sub : ℚ := -(4654 * lam - 59375 * lam ^ 2)
    have hdv : Div43 1 denom_vieta_sub := by
      have h1 := div43_mul (div43_int 4654) hlam
      have hlsq : Div43 (2 * r + 2 * r) (lam ^ 2) := by rw [sq]; exact div43_mul hlam hlam
      have h2 := div43_mul (div43_int 59375) hlsq
      exact div43_neg (div43_sub (div43_mono (by omega) h1) (div43_mono (by omega) h2))
    have hdv_ne : 1 - denom_vieta_sub ≠ 0 := by
      intro h0
      have h1 : denom_vieta_sub = 1 := by linarith
      have hd := hdv.1
      rw [h1] at hd
      norm_num at hd
    let err : ℚ := (4654 * nu - 2 * 59375 * lam * nu) / (1 - denom_vieta_sub)
    have herr : Div43 (3 * r) err := by
      have hnum : Div43 (3 * r) (4654 * nu - 2 * 59375 * lam * nu) := by
        have h1 : Div43 (3 * r) (4654 * nu) := by
          simpa using div43_mul (div43_int 4654) hnu
        have h2 : Div43 (3 * r) (2 * 59375 * lam * nu) := by
          have hc : Div43 0 (2 * 59375 : ℚ) := by
            rw [show (2 * 59375 : ℚ) = ((118750 : ℤ) : ℚ) by norm_num]
            exact div43_int 118750
          exact div43_mono (by omega) (div43_mul (div43_mul hc hlam) hnu)
        exact div43_sub h1 h2
      exact div43_div_one_sub hnum hdv
    let t₃ : ℚ := -(t₁ + t₂ + err)
    let w₃ : ℚ := lam * t₃ + nu
    have ht₃ : Div43 r t₃ :=
      div43_neg (div43_add (div43_add ht₁ ht₂) (div43_mono (by omega) herr))
    have hw₃ : Div43 (3 * r) w₃ :=
      div43_add (by rw [show 3 * r = 2 * r + r by omega]; exact div43_mul hlam ht₃) hnu
    have hlam_eq : lam * (t₂ - t₁) = w₂ - w₁ := by
      have hfac : w₂ - w₁ - lam_num * (t₂ - t₁) = lam_den_sub * (w₂ - w₁) := by
        dsimp only [lam_num, lam_den_sub]
        linear_combination heq₂ - heq₁
      dsimp only [lam]
      field_simp [h1_sub_den_ne]
      linarith
    have hnu_eq2 : w₂ - lam * t₂ = nu := by
      dsimp only [nu]
      linarith
    have hnu_ne : nu ≠ 0 := by
      intro h0
      have hw1' : w₁ = lam * t₁ := by linarith
      have hw2' : w₂ = lam * t₂ := by linarith
      have ht1_ne : t₁ ≠ 0 := by
        intro ht0; rw [ht0, mul_zero] at hw1'; exact hw₁_ne hw1'
      have ht2_ne : t₂ ≠ 0 := by
        intro ht0; rw [ht0, mul_zero] at hw2'; exact hw₂_ne hw2'
      have hx_eq : x₁ = x₂ := by
        have h1 : x₁ = t₁ / w₁ := by dsimp only [t₁, w₁]; field_simp [hy₁]
        have h2 : x₂ = t₂ / w₂ := by dsimp only [t₂, w₂]; field_simp [hy₂]
        have hlam_ne : lam ≠ 0 := by intro hl; rw [hl, zero_mul] at hw1'; exact hw₁_ne hw1'
        rw [h1, h2, hw1', hw2']
        field_simp [ht1_ne, ht2_ne, hlam_ne]
      have hy_sq : y₁ ^ 2 = y₂ ^ 2 := by
        have e1 := (E1_eq_iff x₁ y₁).mp h₁.1
        have e2 := (E1_eq_iff x₂ y₂).mp h₂.1
        rw [hx_eq] at e1
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with rfl | hy_neg
      · have h1 : (1 - lam_den_sub) * w₁ = lam_num * t₁ := by
          dsimp only [lam] at hw1'
          field_simp [h1_sub_den_ne] at hw1'
          linarith
        have ht12 : t₂ = t₁ := by simp [t₁, t₂, hx_eq]
        have hw12 : w₂ = w₁ := by simp [w₁, w₂]
        have h2 : -2 * w₁ = 0 := by
          dsimp only [lam_num, lam_den_sub] at h1
          rw [ht12, hw12] at h1
          linear_combination h1 - 3 * heq₁
        exact hw₁_ne (by linarith)
      · exact hneg ⟨hx_eq, by rw [E1_negY]; exact hy_neg⟩
    have hs_eq : E1.slope x₁ x₂ y₁ y₂ = lam / nu := by
      simp only [WeierstrassCurve.Affine.slope, E1_negY]
      by_cases hx : x₁ = x₂
      · subst hx
        have hy : y₁ ≠ -y₂ := fun hy => hneg ⟨rfl, by rw [E1_negY]; exact hy⟩
        have hy12 : y₁ = y₂ := by
          have e1 := (E1_eq_iff x₁ y₁).mp h₁.1
          have e2 := (E1_eq_iff x₁ y₂).mp h₂.1
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : y₁ ^ 2 = y₂ ^ 2) with h | h
          · exact h
          · exact absurd h hy
        subst hy12
        rw [if_pos rfl, if_neg hy]
        have ht12 : t₂ = t₁ := rfl
        have hw12 : w₂ = w₁ := rfl
        have h1_sub' : 1 - (4654 * t₁ ^ 2 - 59375 * t₁ * (w₁ + w₁)) ≠ 0 := h1_sub_den_ne
        have hlam_d : lam * (1 - (4654 * t₁ ^ 2 - 59375 * t₁ * (w₁ + w₁))) =
            3 * t₁ ^ 2 + 2 * 4654 * t₁ * w₁ - 59375 * w₁ ^ 2 := by
          dsimp only [lam, lam_num, lam_den_sub]
          rw [ht12, hw12, div_mul_cancel₀ _ h1_sub']
          ring
        have hlam_xy : lam * (y₁ ^ 2 - 4654 * x₁ ^ 2 + 2 * 59375 * x₁) =
            3 * x₁ ^ 2 + 2 * 4654 * x₁ - 59375 := by
          have h1 := hlam_d
          dsimp only [t₁, w₁] at h1
          field_simp [hy₁] at h1
          linear_combination h1
        have hnu_xy : nu * y₁ = lam * x₁ - 1 := by
          have : nu = w₁ - lam * t₁ := rfl
          dsimp only [t₁, w₁] at this
          field_simp [hy₁] at this
          linarith
        have he1 := (E1_eq_iff x₁ y₁).mp h₁.1
        have hmain : (3 * x₁ ^ 2 + 2 * 4654 * x₁ - 59375) * nu = 2 * y₁ * lam := by
          apply mul_left_cancel₀ hy₁
          linear_combination (3 * x₁ ^ 2 + 2 * 4654 * x₁ - 59375) * hnu_xy + hlam_xy - 3 * lam * he1
        simp only [E1, W1]
        rw [show y₁ - -y₁ = 2 * y₁ by ring]
        field_simp [hy₁, hnu_ne]
        linear_combination hmain
      · rw [if_neg hx]
        have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        have h1 : nu * y₁ = lam * x₁ - 1 := by
          have : nu = w₁ - lam * t₁ := rfl
          dsimp only [t₁, w₁] at this
          field_simp [hy₁] at this
          linarith
        have h2 : nu * y₂ = lam * x₂ - 1 := by
          have : nu = w₂ - lam * t₂ := hnu_eq2.symm
          dsimp only [t₂, w₂] at this
          field_simp [hy₂] at this
          linarith
        field_simp [hdx, hnu_ne]
        linear_combination h1 - h2
    have hline1 : nu * y₁ = lam * x₁ - 1 := by
      have : nu = w₁ - lam * t₁ := rfl
      dsimp only [t₁, w₁] at this
      field_simp [hy₁] at this
      linarith
    have hline2 : nu * y₂ = lam * x₂ - 1 := by
      have : nu = w₂ - lam * t₂ := hnu_eq2.symm
      dsimp only [t₂, w₂] at this
      field_simp [hy₂] at this
      linarith
    rw [Point.add_some hneg]
    obtain ⟨hy₃_ne, ht'_eq, hw'_eq⟩ := inFiltration_vieta h₁.1 h₂.1
      (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hneg).1 hy₁ hy₂ hnu_ne hneg hs_eq rfl rfl
      hline1 hline2 hdv_ne
    refine ⟨⟨hy₃_ne, ?_, ?_⟩, ?_⟩
    · rw [ht'_eq]; exact div43_neg ht₃
    · rw [hw'_eq]; exact div43_neg hw₃
    · rw [hcoordT1, hcoordT2]
      simp only [coordT, if_neg hy₃_ne, ht'_eq]
      have hdiff : -t₃ - (t₁ + t₂) = err := by dsimp only [t₃]; ring
      rwa [hdiff]

private lemma inFiltration_nsmul {r : ℕ} (hr : 1 ≤ r) {P : E1.Point}
    (hP : InFiltration r P) (m : ℕ) :
    InFiltration r (m • P) ∧ Div43 (3 * r) (coordT (m • P) - (m : ℚ) * coordT P) := by
  induction m with
  | zero =>
    refine ⟨trivial, ?_⟩
    simp [coordT, div43_zero]
  | succ m ih =>
    rw [succ_nsmul]
    obtain ⟨h1, h2⟩ := inFiltration_add hr ih.1 hP
    refine ⟨h1, ?_⟩
    have hsplit : coordT (m • P + P) - ((m + 1 : ℕ) : ℚ) * coordT P =
        (coordT (m • P + P) - (coordT (m • P) + coordT P)) +
          (coordT (m • P) - (m : ℚ) * coordT P) := by
      push_cast; ring
    rw [hsplit]
    exact div43_add h2 ih.2

private lemma inFiltration_exact_43 {r : ℕ} (hr : 1 ≤ r) {P : E1.Point}
    (hP : InFiltration r P) (hnot : ¬ Div43 (r + 1) (coordT P)) :
    InFiltration (r + 1) (43 • P) ∧ ¬ Div43 (r + 2) (coordT (43 • P)) := by
  obtain ⟨h43, herr⟩ := inFiltration_nsmul hr hP 43
  have htP : Div43 r (coordT P) := by
    rcases P with _ | ⟨x, y, hp⟩
    · exact absurd (div43_zero (r + 1)) hnot
    · simp only [coordT, if_neg hP.1]; exact hP.2.1
  have h43t : Div43 (r + 1) ((43 : ℚ) * coordT P) := by
    have h43_1 : Div43 1 (43 : ℚ) := ⟨by simp, by simp⟩
    rw [show r + 1 = 1 + r by omega]
    exact div43_mul h43_1 htP
  have ht43 : Div43 (r + 1) (coordT (43 • P)) := by
    have hsplit : coordT (43 • P) =
        (coordT (43 • P) - (43 : ℚ) * coordT P) + (43 : ℚ) * coordT P := by ring
    rw [hsplit]
    exact div43_add (div43_mono (by omega) herr) h43t
  have hnot43 : ¬ Div43 (r + 2) (coordT (43 • P)) := by
    intro hdiv
    have h43t_div : Div43 (r + 2) ((43 : ℚ) * coordT P) := by
      have hsplit : (43 : ℚ) * coordT P =
          coordT (43 • P) - (coordT (43 • P) - (43 : ℚ) * coordT P) := by ring
      rw [hsplit]
      exact div43_sub hdiv (div43_mono (by omega) herr)
    apply hnot
    refine ⟨?_, htP.2⟩
    have hnum : ((43 : ℚ) * coordT P).num = 43 * (coordT P).num := by
      have hcop : Nat.Coprime 43 (coordT P).den :=
        (by decide : Nat.Prime 43).coprime_iff_not_dvd.mpr htP.2
      have h1 : (43 : ℚ) * coordT P = (((43 * (coordT P).num : ℤ) : ℚ) / ((coordT P).den : ℚ)) := by
        conv_lhs => rw [← Rat.num_div_den (coordT P)]
        push_cast; ring
      have hmul : ((43 : ℚ) * coordT P).num * ((coordT P).den : ℤ) =
          43 * (coordT P).num * (((43 : ℚ) * coordT P).den : ℤ) := by
        have hq := (Rat.num_div_den ((43 : ℚ) * coordT P)).trans h1
        have h2 := (div_eq_div_iff (Nat.cast_ne_zero.mpr ((43 : ℚ) * coordT P).den_nz)
          (Nat.cast_ne_zero.mpr (coordT P).den_nz)).mp hq
        exact_mod_cast h2
      have hden_eq : ((43 : ℚ) * coordT P).den = (coordT P).den := by
        have hcop_tot : Nat.Coprime (43 * (coordT P).num).natAbs (coordT P).den := by
          rw [Int.natAbs_mul, show (43 : ℤ).natAbs = 43 by decide]
          exact hcop.mul_left (coordT P).reduced
        have hnat_mul : ((43 : ℚ) * coordT P).num.natAbs * (coordT P).den =
            (43 * (coordT P).num).natAbs * ((43 : ℚ) * coordT P).den := by
          have := congrArg Int.natAbs hmul
          simpa [Int.natAbs_mul] using this
        have h1d : ((43 : ℚ) * coordT P).den ∣ (coordT P).den :=
          ((43 : ℚ) * coordT P).reduced.symm.dvd_of_dvd_mul_left ⟨(43 * (coordT P).num).natAbs, by linarith⟩
        have h2d : (coordT P).den ∣ ((43 : ℚ) * coordT P).den :=
          hcop_tot.symm.dvd_of_dvd_mul_left ⟨((43 : ℚ) * coordT P).num.natAbs, by linarith⟩
        exact Nat.dvd_antisymm h1d h2d
      rw [hden_eq] at hmul
      exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr (coordT P).den_nz) hmul
    have hd := h43t_div.1
    rw [hnum, pow_succ', show (43 : ℤ) ^ (r + 1) = (43 : ℤ) ^ (r + 1) by rfl] at hd
    exact (mul_dvd_mul_iff_left (by norm_num : (43 : ℤ) ≠ 0)).mp hd
  refine ⟨?_, hnot43⟩
  rcases hq : (43 • P) with _ | ⟨x, y, hp⟩
  · exact absurd (div43_zero (r + 2)) (by simpa [hq, coordT] using hnot43)
  · rw [hq] at h43 ht43
    have hy : y ≠ 0 := h43.1
    have ht : Div43 (r + 1) (-x / y) := by simpa [coordT, hy] using ht43
    have hw_old : Div43 (3 * r) (-1 / y) := h43.2.2
    -- Bootstrap w = t^3 + 4654 t^2 w - 59375 t w^2 -> Div43 (3*(r+1)) w!
    have heq : (-1 / y) = (-x / y) ^ 3 + 4654 * (-x / y) ^ 2 * (-1 / y) -
        59375 * (-x / y) * (-1 / y) ^ 2 := by
      have h := (E1_eq_iff x y).mp hp.1
      field_simp [hy]
      linear_combination -h
    have hstep : ∀ k : ℕ, k ≤ 3 * (r + 1) → Div43 k (-1 / y) →
        Div43 (min (3 * (r + 1)) (k + 1)) (-1 / y) := by
      intro k _ hk
      rw [heq]
      have h1 : Div43 (3 * (r + 1)) ((-x / y) ^ 3) := by
        rw [pow_succ, pow_two, show 3 * (r + 1) = (r + 1) + (r + 1) + (r + 1) by omega]
        exact div43_mul (div43_mul ht ht) ht
      have h2 : Div43 (2 * (r + 1) + k) (4654 * (-x / y) ^ 2 * (-1 / y)) := by
        have hsq : Div43 ((r + 1) + (r + 1)) ((-x / y) ^ 2) := by rw [sq]; exact div43_mul ht ht
        have h0 := div43_mul (div43_int 4654) hsq
        have h3 := div43_mul h0 hk
        exact div43_mono (by omega) h3
      have h3 : Div43 ((r + 1) + 2 * k) (59375 * (-x / y) * (-1 / y) ^ 2) := by
        have h0 := div43_mul (div43_int 59375) ht
        have hsq : Div43 (k + k) ((-1 / y) ^ 2) := by rw [sq]; exact div43_mul hk hk
        have h4 := div43_mul h0 hsq
        exact div43_mono (by omega) h4
      exact div43_sub (div43_add (div43_mono (min_le_left _ _) h1)
        (div43_mono (by omega) h2)) (div43_mono (by omega) h3)
    have hw1 : Div43 (min (3 * (r + 1)) (3 * r + 1)) (-1 / y) := hstep (3 * r) (by omega) hw_old
    have hw2 : Div43 (min (3 * (r + 1)) (3 * r + 2)) (-1 / y) := by
      have := hstep (3 * r + 1) (by omega) (by simpa [show min (3 * (r + 1)) (3 * r + 1) = 3 * r + 1 by omega] using hw1)
      simpa [show min (3 * (r + 1)) (3 * r + 1 + 1) = 3 * r + 2 by omega] using this
    have hw3 : Div43 (3 * (r + 1)) (-1 / y) := by
      have := hstep (3 * r + 2) (by omega) (by simpa [show min (3 * (r + 1)) (3 * r + 2) = 3 * r + 2 by omega] using hw2)
      simpa [show min (3 * (r + 1)) (3 * r + 2 + 1) = 3 * (r + 1) by omega] using this
    exact ⟨hy, ht, hw3⟩

private lemma infinite_order_of_filtration :
    ∀ m : ℕ, 0 < m → ∀ r : ℕ, 1 ≤ r → ∀ P : E1.Point,
      InFiltration r P → ¬ Div43 (r + 1) (coordT P) → m • P ≠ 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm r hr P hP hnot
    by_cases h43 : 43 ∣ m
    · obtain ⟨k, rfl⟩ := h43
      have hk_pos : 0 < k := by omega
      have hk_lt : k < 43 * k := by omega
      obtain ⟨h43P, hnot43⟩ := inFiltration_exact_43 hr hP hnot
      rw [mul_nsmul]
      exact ih k hk_lt hk_pos (r + 1) (by omega) (43 • P) h43P hnot43
    · intro h0
      obtain ⟨_, herr⟩ := inFiltration_nsmul hr hP m
      rw [h0] at herr
      have hmt : Div43 (r + 1) ((m : ℚ) * coordT P) := by
        have : (m : ℚ) * coordT P = -(coordT 0 - (m : ℚ) * coordT P) := by simp [coordT]
        rw [this]
        exact div43_neg (div43_mono (by omega) herr)
      have htP : Div43 r (coordT P) := by
        rcases P with _ | ⟨x, y, hp⟩
        · exact absurd (div43_zero (r + 1)) hnot
        · simp only [coordT, if_neg hP.1]; exact hP.2.1
      have hp43 : Nat.Prime 43 := by decide
      have hcop_m : IsCoprime ((43 : ℤ) ^ (r + 1)) (m : ℤ) := by
        refine IsCoprime.pow_left ?_
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
        have h43abs : (43 : ℤ).natAbs = 43 := by decide
        rw [h43abs]
        exact hp43.coprime_iff_not_dvd.mpr h43
      have hnum_dvd : (43 : ℤ) ^ (r + 1) ∣ (m : ℤ) * (coordT P).num := by
        have hq : ((m : ℚ) * coordT P).num * ((coordT P).den : ℤ) =
            (m : ℤ) * (coordT P).num * (((m : ℚ) * coordT P).den : ℤ) := by
          have h1 : (m : ℚ) * coordT P = (((m : ℤ) * (coordT P).num : ℤ) : ℚ) / ((coordT P).den : ℚ) := by
            conv_lhs => rw [← Rat.num_div_den (coordT P)]
            push_cast; ring
          have h2 := (div_eq_div_iff (Nat.cast_ne_zero.mpr ((m : ℚ) * coordT P).den_nz)
            (Nat.cast_ne_zero.mpr (coordT P).den_nz)).mp ((Rat.num_div_den _).trans h1)
          exact_mod_cast h2
        have hcop_d : IsCoprime ((43 : ℤ) ^ (r + 1)) (((m : ℚ) * coordT P).den : ℤ) := by
          refine IsCoprime.pow_left ?_
          rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
          have h43abs : (43 : ℤ).natAbs = 43 := by decide
          rw [h43abs]
          exact hp43.coprime_iff_not_dvd.mpr hmt.2
        have hd1 : (43 : ℤ) ^ (r + 1) ∣ ((m : ℤ) * (coordT P).num) * (((m : ℚ) * coordT P).den : ℤ) := by
          rw [← hq]; exact dvd_mul_of_dvd_left hmt.1 _
        exact hcop_d.dvd_of_dvd_mul_right hd1
      exact hnot ⟨hcop_m.dvd_of_dvd_mul_left hnum_dvd, htP.2⟩

private lemma P0_infinite_order : ∀ z : ℤ, z ≠ 0 → z • P0 ≠ 0 := by
  have hQ_inf : ∀ m : ℕ, 0 < m → m • (P0 + P0) ≠ 0 := by
    intro m hm
    refine infinite_order_of_filtration m hm 1 le_rfl (P0 + P0) ?_ ?_
    · rw [two_P0_eq]
      refine ⟨by norm_num, ?_, ?_⟩
      · have hval : -(855625 / 29584 : ℚ) / (-7547236875 / 5088448) =
            ((6364 : ℤ) : ℚ) / ((326367 : ℤ) : ℚ) := by norm_num
        rw [hval]
        exact div43_of_dvd (by norm_num) (by decide) (by decide)
      · have hval : (-1 : ℚ) / (-7547236875 / 5088448) =
            ((5088448 : ℤ) : ℚ) / ((7547236875 : ℤ) : ℚ) := by norm_num
        rw [hval]
        exact div43_of_dvd (by norm_num) (by decide) (by decide)
    · rw [two_P0_eq]
      simp only [coordT, if_neg (by norm_num : (-7547236875 / 5088448 : ℚ) ≠ 0)]
      have hval : -(855625 / 29584 : ℚ) / (-7547236875 / 5088448) = 6364 / 326367 := by norm_num
      rw [hval]
      intro h
      have hq : ((6364 / 326367 : ℚ).num : ℚ) / ((6364 / 326367 : ℚ).den : ℚ) = 6364 / 326367 :=
        Rat.num_div_den _
      have hmul : (6364 / 326367 : ℚ).num * 326367 = 6364 * ((6364 / 326367 : ℚ).den : ℤ) := by
        have h' : ((6364 / 326367 : ℚ).num : ℚ) * 326367 = 6364 * ((6364 / 326367 : ℚ).den : ℚ) := by
          field_simp [Nat.cast_ne_zero.mpr (6364 / 326367 : ℚ).den_nz] at hq; linarith
        exact_mod_cast h'
      have hdvd : (43 : ℤ) ^ 2 ∣ 6364 * ((6364 / 326367 : ℚ).den : ℤ) := by
        rw [← hmul]; exact dvd_mul_of_dvd_left h.1 _
      have hdvd' : (43 : ℤ) * 43 ∣ 43 * (148 * ((6364 / 326367 : ℚ).den : ℤ)) := by
        convert hdvd using 1 <;> ring
      have hdvd1 : (43 : ℤ) ∣ 148 * ((6364 / 326367 : ℚ).den : ℤ) :=
        (mul_dvd_mul_iff_left (by norm_num : (43 : ℤ) ≠ 0)).mp hdvd'
      have hp43 : Prime (43 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 43)
      rcases hp43.dvd_or_dvd hdvd1 with hbad | hden
      · norm_num at hbad
      · exact h.2 (Int.ofNat_dvd.mp hden)
  intro z hz h0
  have h2z : z.natAbs • (P0 + P0) = 0 := by
    have h1 : z.natAbs • P0 = 0 := by
      rcases Int.natAbs_eq z with h | h
      · have h' : (z.natAbs : ℤ) • P0 = 0 := by rw [← h]; exact h0
        simpa using h'
      · have h' : -((z.natAbs : ℤ) • P0) = 0 := by
          rw [← neg_zsmul, ← h]; exact h0
        have h'' : (z.natAbs : ℤ) • P0 = 0 := neg_eq_zero.mp h'
        simpa using h''
    rw [nsmul_add, h1, add_zero]
  exact hQ_inf z.natAbs (Int.natAbs_pos.mpr hz) h2z

private lemma one_le_finrank_E1 [Module.Finite ℤ E1.Point] : 1 ≤ Module.finrank ℤ E1.Point := by
  have hli : LinearIndependent ℤ (fun _ : Fin 1 => P0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hg
    by_contra hne
    exact P0_infinite_order (g 0) hne hg
  have h1 := hli.cardinal_le_rank
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_one] at h1
  have hfin : Module.rank ℤ E1.Point < Cardinal.aleph0 := Module.rank_lt_aleph0 ℤ E1.Point
  have h2 := Cardinal.toNat_le_toNat h1 hfin
  simpa [Module.finrank] using h2

/- Section 3: Reduced integer coordinates and local obstructions on E1 and E2 -/

private lemma rat_coords_of_eq {A B : ℤ} {x y : ℚ}
    (h : y ^ 2 = x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x) :
    ∃ (m n : ℤ) (e : ℕ), 0 < e ∧ Nat.Coprime m.natAbs e ∧
      x = (m : ℚ) / (e : ℚ) ^ 2 ∧ y = (n : ℚ) / (e : ℚ) ^ 3 ∧
      n ^ 2 = m * (m ^ 2 + A * m * (e : ℤ) ^ 2 + B * (e : ℤ) ^ 4) := by
  let a : ℤ := x.num
  let b : ℕ := x.den
  let c : ℤ := y.num
  let d : ℕ := y.den
  have hb_pos : 0 < b := x.pos
  have hd_pos : 0 < d := y.pos
  have hx_eq : x = (a : ℚ) / (b : ℚ) := (Rat.num_div_den x).symm
  have hy_eq : y = (c : ℚ) / (d : ℚ) := (Rat.num_div_den y).symm
  have hq : ((c ^ 2 * (b : ℤ) ^ 3 : ℤ) : ℚ) =
      (((d : ℤ) ^ 2 * (a ^ 3 + A * a ^ 2 * (b : ℤ) + B * a * (b : ℤ) ^ 2) : ℤ) : ℚ) := by
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [hx_eq, hy_eq] at h
    push_cast
    field_simp [hb0, hd0] at h
    linarith
  have hint : c ^ 2 * (b : ℤ) ^ 3 = (d : ℤ) ^ 2 * (a ^ 3 + A * a ^ 2 * (b : ℤ) + B * a * (b : ℤ) ^ 2) := by
    exact_mod_cast hq
  have hdvd1 : d ^ 2 ∣ b ^ 3 := by
    have hcop_cd : IsCoprime (c ^ 2) ((d : ℤ) ^ 2) := by
      refine (Int.isCoprime_iff_nat_coprime.mpr ?_).pow
      simpa using y.reduced
    have hdvd_z : (d : ℤ) ^ 2 ∣ (b : ℤ) ^ 3 :=
      hcop_cd.symm.dvd_of_dvd_mul_left ⟨_, hint⟩
    exact_mod_cast hdvd_z
  have hdvd2 : b ^ 3 ∣ d ^ 2 := by
    have hcop_ab : IsCoprime a (b : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]; simpa using x.reduced
    have hcop_poly : IsCoprime (a ^ 3 + A * a ^ 2 * (b : ℤ) + B * a * (b : ℤ) ^ 2) (b : ℤ) := by
      have h1 : IsCoprime (a ^ 3) (b : ℤ) := hcop_ab.pow_left
      obtain ⟨u, v, huv⟩ := h1
      refine ⟨u, v - u * (A * a ^ 2 + B * a * (b : ℤ)), ?_⟩
      linear_combination huv
    have hcop_poly3 : IsCoprime (a ^ 3 + A * a ^ 2 * (b : ℤ) + B * a * (b : ℤ) ^ 2) ((b : ℤ) ^ 3) :=
      hcop_poly.pow_right
    have hdvd_z : (b : ℤ) ^ 3 ∣ (d : ℤ) ^ 2 :=
      hcop_poly3.symm.dvd_of_dvd_mul_right ⟨c ^ 2, by linarith⟩
    exact_mod_cast hdvd_z
  have hbd_eq : b ^ 3 = d ^ 2 := Nat.dvd_antisymm hdvd2 hdvd1
  have hb_dvd_d : b ∣ d := by
    have h1 : b ^ 2 ∣ d ^ 2 := by rw [← hbd_eq]; exact ⟨b, by ring⟩
    exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h1
  obtain ⟨e, he_eq⟩ := hb_dvd_d
  have he_pos : 0 < e := by
    by_contra h0; have : e = 0 := by omega
    rw [this, mul_zero] at he_eq; omega
  have hb_eq : b = e ^ 2 := by
    have h1 : b ^ 2 * b = b ^ 2 * e ^ 2 := by
      calc b ^ 2 * b = b ^ 3 := by ring
        _ = d ^ 2 := hbd_eq
        _ = (b * e) ^ 2 := by rw [he_eq]
        _ = b ^ 2 * e ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hb_pos.ne') h1
  have hd_eq : d = e ^ 3 := by rw [he_eq, hb_eq]; ring
  have hcop_ae : Nat.Coprime a.natAbs e := by
    have h1 : Nat.Coprime a.natAbs (e ^ 2) := by simpa [a, b, hb_eq] using x.reduced
    exact h1.coprime_dvd_right ⟨e, by ring⟩
  refine ⟨a, c, e, he_pos, hcop_ae, ?_, ?_, ?_⟩
  · rw [hx_eq, hb_eq]; push_cast; rfl
  · rw [hy_eq, hd_eq]; push_cast; rfl
  · have hmul : (e : ℤ) ^ 6 * c ^ 2 = (e : ℤ) ^ 6 * (a * (a ^ 2 + A * a * (e : ℤ) ^ 2 + B * (e : ℤ) ^ 4)) := by
      have hb_z : (b : ℤ) = (e : ℤ) ^ 2 := by exact_mod_cast hb_eq
      have hd_z : (d : ℤ) = (e : ℤ) ^ 3 := by exact_mod_cast hd_eq
      rw [hb_z, hd_z] at hint
      linear_combination hint
    exact mul_left_cancel₀ (pow_ne_zero 6 (Int.natCast_ne_zero.mpr he_pos.ne')) hmul

private lemma exists_sq_mul_sqfree_nat :
    ∀ n : ℕ, 0 < n → ∃ c M : ℕ, 0 < c ∧ 0 < M ∧ Squarefree c ∧ n = c * M ^ 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, hn, one_pos, hsf, by ring⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      obtain ⟨x, hx_dvd, hx_nu⟩ := hsf
      have hx2 : 2 ≤ x := by
        rcases eq_or_ne x 0 with rfl | hx0
        · simp at hx_dvd; omega
        · have hx1 : x ≠ 1 := fun h => hx_nu (h ▸ isUnit_one)
          omega
      obtain ⟨m, hm⟩ := hx_dvd
      have hm_pos : 0 < m := by
        by_contra h; have : m = 0 := by omega
        rw [this, mul_zero] at hm; omega
      have hm_lt : m < n := by
        have : 4 ≤ x * x := by nlinarith
        nlinarith
      obtain ⟨c, M, hc, hM, hcsf, hmeq⟩ := ih m hm_lt hm_pos
      refine ⟨c, x * M, hc, by positivity, hcsf, ?_⟩
      rw [hm, hmeq]; ring

private lemma exists_sqfree_descent {A B : ℤ} {m n : ℤ} {e : ℕ}
    (_he : 0 < e) (hcop : Nat.Coprime m.natAbs e) (hm0 : m ≠ 0) (hB0 : B ≠ 0)
    (h : n ^ 2 = m * (m ^ 2 + A * m * (e : ℤ) ^ 2 + B * (e : ℤ) ^ 4)) :
    ∃ (b₁ M N : ℤ), Squarefree b₁.natAbs ∧ b₁ ∣ B ∧ m = b₁ * M ^ 2 ∧
      Nat.Coprime M.natAbs e ∧
      N ^ 2 = b₁ * M ^ 4 + A * M ^ 2 * (e : ℤ) ^ 2 + (B / b₁) * (e : ℤ) ^ 4 := by
  obtain ⟨c, M₀, hc_pos, hM₀_pos, hcsf, hmeq⟩ := exists_sq_mul_sqfree_nat m.natAbs (Int.natAbs_pos.mpr hm0)
  let b₁ : ℤ := if 0 ≤ m then (c : ℤ) else -(c : ℤ)
  let M : ℤ := (M₀ : ℤ)
  have hb₁_abs : b₁.natAbs = c := by
    dsimp only [b₁]; split_ifs <;> simp
  have hm_eq : m = b₁ * M ^ 2 := by
    dsimp only [b₁, M]
    split_ifs with hnonneg
    · have h1 : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hnonneg
      rw [← h1, hmeq]; push_cast; ring
    · have h1 : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnonneg)
      have h2 : -m = (c : ℤ) * (M₀ : ℤ) ^ 2 := by rw [← h1, hmeq]; push_cast; ring
      linarith
  have hcop_Me : Nat.Coprime M.natAbs e := by
    have h1 : M₀ ∣ m.natAbs := ⟨c * M₀, by rw [hmeq]; ring⟩
    simpa [M] using hcop.coprime_dvd_left h1
  have hb₁_dvd_B : b₁ ∣ B := by
    rw [← Int.natAbs_dvd_natAbs, hb₁_abs]
    have hprod_c : c = ∏ p ∈ c.primeFactors, p :=
      (Nat.prod_primeFactors_of_squarefree hcsf).symm
    rw [hprod_c]
    have hsub : c.primeFactors ⊆ B.natAbs.primeFactors := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_c : p ∣ c := Nat.dvd_of_mem_primeFactors hp
      refine Nat.mem_primeFactors.mpr ⟨hp_prime, ?_, Int.natAbs_ne_zero.mpr hB0⟩
      -- Show p | m^2 + A*m*e^2 + B*e^4 by comparing padicValNat p of n^2 and m*(...)
      have hp_dvd_m : (p : ℤ) ∣ m := by
        rw [hm_eq]
        have : (p : ℤ) ∣ b₁ := Int.natCast_dvd.mpr (hb₁_abs ▸ hp_dvd_c)
        exact dvd_mul_of_dvd_left this _
      have hp_dvd_Q : (p : ℤ) ∣ (m ^ 2 + A * m * (e : ℤ) ^ 2 + B * (e : ℤ) ^ 4) := by
        by_contra hndvd
        have hcop_pQ : Nat.Coprime p (m ^ 2 + A * m * (e : ℤ) ^ 2 + B * (e : ℤ) ^ 4).natAbs :=
          hp_prime.coprime_iff_not_dvd.mpr (fun hdv => hndvd (Int.natCast_dvd.mpr hdv))
        have hQ_ne0 : m ^ 2 + A * m * (e : ℤ) ^ 2 + B * (e : ℤ) ^ 4 ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
        have hn_ne0 : n ≠ 0 := by
          intro h0; rw [h0, zero_pow (by norm_num)] at h
          rcases mul_eq_zero.mp h.symm with h1 | h2
          · exact hm0 h1
          · exact hQ_ne0 h2
        have hnat_eq : n.natAbs ^ 2 = m.natAbs * (m ^ 2 + A * m * (e : ℤ) ^ 2 + B * (e : ℤ) ^ 4).natAbs := by
          have := congrArg Int.natAbs h
          simpa [Int.natAbs_pow, Int.natAbs_mul] using this
        have : Fact p.Prime := ⟨hp_prime⟩
        have hv1 : padicValNat p (n.natAbs ^ 2) = 2 * padicValNat p n.natAbs :=
          padicValNat.pow n.natAbs 2
        have hv2 : padicValNat p (m.natAbs * (m ^ 2 + A * m * (e : ℤ) ^ 2 + B * (e : ℤ) ^ 4).natAbs) =
            padicValNat p m.natAbs + padicValNat p (m ^ 2 + A * m * (e : ℤ) ^ 2 + B * (e : ℤ) ^ 4).natAbs :=
          padicValNat.mul (Int.natAbs_ne_zero.mpr hm0) (Int.natAbs_ne_zero.mpr hQ_ne0)
        have hvQ : padicValNat p (m ^ 2 + A * m * (e : ℤ) ^ 2 + B * (e : ℤ) ^ 4).natAbs = 0 :=
          padicValNat.eq_zero_of_not_dvd (fun hdv => hndvd (Int.natCast_dvd.mpr hdv))
        have hvm : padicValNat p m.natAbs = 1 + 2 * padicValNat p M₀ := by
          rw [hmeq, padicValNat.mul hc_pos.ne' (pow_ne_zero 2 hM₀_pos.ne'), padicValNat.pow M₀ 2]
          have hvc : padicValNat p c = 1 := by
            have h1 : 1 ≤ padicValNat p c := one_le_padicValNat_of_dvd hc_pos.ne' hp_dvd_c
            have h2 : ¬ p ^ 2 ∣ c := fun hsq => hp_prime.not_isUnit (hcsf p (by simpa [sq] using hsq))
            have hlt : padicValNat p c < 2 := by
              by_contra hge
              exact h2 (dvd_trans (pow_dvd_pow p (by omega : 2 ≤ padicValNat p c))
                (pow_padicValNat_dvd))
            omega
          omega
        have hval_eq := congrArg (padicValNat p) hnat_eq
        omega
      have hp_dvd_Be4 : (p : ℤ) ∣ B * (e : ℤ) ^ 4 := by
        have h1 : (p : ℤ) ∣ m ^ 2 + A * m * (e : ℤ) ^ 2 :=
          dvd_add (dvd_pow hp_dvd_m (by norm_num)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_dvd_m A) _)
        have h2 := dvd_sub hp_dvd_Q h1
        simpa [add_sub_cancel_left] using h2
      have hp_ndvd_e : ¬ p ∣ e := by
        intro hpe
        have hpm : p ∣ m.natAbs := dvd_trans hp_dvd_c ⟨M₀ ^ 2, hmeq⟩
        exact hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpe)
      have hp_dvd_Be4_nat : p ∣ B.natAbs * e ^ 4 := by
        have := Int.natCast_dvd.mp hp_dvd_Be4
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      rcases hp_prime.dvd_mul.mp hp_dvd_Be4_nat with hB | he4
      · exact hB
      · exact absurd (hp_prime.dvd_of_dvd_pow he4) hp_ndvd_e
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd B.natAbs)
  have hb₁_ne0 : b₁ ≠ 0 := by intro h0; rw [h0] at hb₁_abs; simp at hb₁_abs; omega
  have hM_ne0 : M ≠ 0 := Int.natCast_ne_zero.mpr hM₀_pos.ne'
  have hB_eq : b₁ * (B / b₁) = B := Int.mul_ediv_cancel' hb₁_dvd_B
  have hfac : n ^ 2 = (b₁ * M) ^ 2 * (b₁ * M ^ 4 + A * M ^ 2 * (e : ℤ) ^ 2 + (B / b₁) * (e : ℤ) ^ 4) := by
    rw [hm_eq] at h
    linear_combination h - (b₁ * M ^ 2 * (e : ℤ) ^ 4) * hB_eq
  have hdvd_n : b₁ * M ∣ n := by
    rw [← Int.natAbs_dvd_natAbs]
    have hsq : (b₁ * M).natAbs ^ 2 ∣ n.natAbs ^ 2 := by
      rw [← Int.natAbs_pow, ← Int.natAbs_pow, Int.natAbs_dvd_natAbs]
      exact ⟨_, hfac⟩
    exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hsq
  obtain ⟨N, hN⟩ := hdvd_n
  have hN_eq : N ^ 2 = b₁ * M ^ 4 + A * M ^ 2 * (e : ℤ) ^ 2 + (B / b₁) * (e : ℤ) ^ 4 := by
    have h1 : (b₁ * M) ^ 2 * N ^ 2 =
        (b₁ * M) ^ 2 * (b₁ * M ^ 4 + A * M ^ 2 * (e : ℤ) ^ 2 + (B / b₁) * (e : ℤ) ^ 4) := by
      calc (b₁ * M) ^ 2 * N ^ 2 = (b₁ * M * N) ^ 2 := by ring
        _ = n ^ 2 := by rw [← hN]
        _ = _ := hfac
    exact mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hb₁_ne0 hM_ne0)) h1
  exact ⟨b₁, M, N, hb₁_abs.symm ▸ hcsf, hb₁_dvd_B, hm_eq, hcop_Me, hN_eq⟩

private lemma no_sol_mod {q p : ℕ} [NeZero q] (hp : p.Prime) (hpq : p ∣ q) {b₁ A b₂ M N : ℤ} {e : ℕ}
    (hcop : Nat.Coprime M.natAbs e)
    (hmod : ∀ m₀ e₀ n₀ : ZMod q, ¬ (m₀.val % p = 0 ∧ e₀.val % p = 0) →
      n₀ ^ 2 ≠ (b₁ : ZMod q) * m₀ ^ 4 + (A : ZMod q) * m₀ ^ 2 * e₀ ^ 2 + (b₂ : ZMod q) * e₀ ^ 4)
    (heq : N ^ 2 = b₁ * M ^ 4 + A * M ^ 2 * (e : ℤ) ^ 2 + b₂ * (e : ℤ) ^ 4) : False := by
  have hcast : (N : ZMod q) ^ 2 =
      (b₁ : ZMod q) * (M : ZMod q) ^ 4 + (A : ZMod q) * (M : ZMod q) ^ 2 * ((e : ℤ) : ZMod q) ^ 2 +
        (b₂ : ZMod q) * ((e : ℤ) : ZMod q) ^ 4 := by
    have := congrArg (Int.cast (R := ZMod q)) heq
    simpa using this
  apply hmod (M : ZMod q) ((e : ℤ) : ZMod q) (N : ZMod q) ?_ hcast
  rintro ⟨hm, he⟩
  have hpe : p ∣ e := by
    have h1 : p ∣ (e : ZMod q).val := Nat.dvd_of_mod_eq_zero (by simpa using he)
    rw [ZMod.val_natCast] at h1
    have h2 : e % q % p = 0 := Nat.mod_eq_zero_of_dvd h1
    rw [Nat.mod_mod_of_dvd e hpq] at h2
    exact Nat.dvd_of_mod_eq_zero h2
  have hpm : p ∣ M.natAbs := by
    have h1 : p ∣ (M : ZMod q).val := Nat.dvd_of_mod_eq_zero hm
    have h2 : (p : ℤ) ∣ ((M : ZMod q).val : ℤ) := Int.ofNat_dvd.mpr h1
    have h3 : (q : ℤ) ∣ M - ((M : ZMod q).val : ℤ) := by
      have : ((M - ((M : ZMod q).val : ℤ) : ℤ) : ZMod q) = 0 := by simp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp this
    have h4 : (p : ℤ) ∣ M := by
      have hpq_z : (p : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr hpq
      have := dvd_add (dvd_trans hpq_z h3) h2
      simpa [sub_add_cancel] using this
    exact Int.natCast_dvd.mp h4
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpe)

private lemma sqfree_dvd_59375 {c : ℕ} (hsf : Squarefree c) (hdvd : c ∣ 59375) :
    c = 1 ∨ c = 5 ∨ c = 19 ∨ c = 95 := by
  have hsub : c.primeFactors ⊆ {5, 19} := by
    intro p hp
    have hp_p := Nat.prime_of_mem_primeFactors hp
    have hp_d : p ∣ 59375 := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdvd
    have hfac : 59375 = 5 ^ 5 * 19 := by norm_num
    rw [hfac] at hp_d
    rcases hp_p.dvd_mul.mp hp_d with h5 | h19
    · have := (Nat.prime_dvd_prime_iff_eq hp_p (by decide : Nat.Prime 5)).mp (hp_p.dvd_of_dvd_pow h5)
      simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hp_p (by decide : Nat.Prime 19)).mp h19
      simp [this]
  have hc_dvd : c ∣ 95 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    have hprod : ∏ p ∈ ({5, 19} : Finset ℕ), p = 95 := by decide
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hc_le : c ≤ 95 := Nat.le_of_dvd (by norm_num) hc_dvd
  have hdec : ∀ k : ℕ, k ≤ 95 → k ∣ 95 → k = 1 ∨ k = 5 ∨ k = 19 ∨ k = 95 := by decide
  exact hdec c hc_le hc_dvd

private lemma sqfree_dvd_21897216 {c : ℕ} (hsf : Squarefree c) (hdvd : c ∣ 21897216) :
    c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 6 ∨ c = 11 ∨ c = 22 ∨ c = 33 ∨ c = 66 := by
  have hsub : c.primeFactors ⊆ {2, 3, 11} := by
    intro p hp
    have hp_p := Nat.prime_of_mem_primeFactors hp
    have hp_d : p ∣ 21897216 := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdvd
    have hfac : 21897216 = 2 ^ 13 * 3 ^ 5 * 11 := by norm_num
    rw [hfac] at hp_d
    rcases hp_p.dvd_mul.mp hp_d with h23 | h11
    · rcases hp_p.dvd_mul.mp h23 with h2 | h3
      · have := (Nat.prime_dvd_prime_iff_eq hp_p Nat.prime_two).mp (hp_p.dvd_of_dvd_pow h2)
        simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hp_p (by decide : Nat.Prime 3)).mp (hp_p.dvd_of_dvd_pow h3)
        simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hp_p (by decide : Nat.Prime 11)).mp h11
      simp [this]
  have hc_dvd : c ∣ 66 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    have hprod : ∏ p ∈ ({2, 3, 11} : Finset ℕ), p = 66 := by decide
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hc_le : c ≤ 66 := Nat.le_of_dvd (by norm_num) hc_dvd
  have hdec : ∀ k : ℕ, k ≤ 66 → k ∣ 66 →
      k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 11 ∨ k = 22 ∨ k = 33 ∨ k = 66 := by decide
  exact hdec c hc_le hc_dvd

private lemma E1_x_class {x y : ℚ} (h : E1.Equation x y) (hx : x ≠ 0) :
    (∃ r : ℚ, r ≠ 0 ∧ x = r ^ 2) ∨ (∃ r : ℚ, r ≠ 0 ∧ x = -95 * r ^ 2) := by
  have heq : y ^ 2 = x ^ 3 + (4654 : ℤ) * x ^ 2 + (-59375 : ℤ) * x := by
    rw [E1_eq_iff] at h; push_cast; linarith
  obtain ⟨m, n, e, he_pos, hcop, hx_eq, _, hn_eq⟩ := rat_coords_of_eq heq
  have hm0 : m ≠ 0 := by intro h0; rw [h0] at hx_eq; simp at hx_eq; exact hx hx_eq
  obtain ⟨b₁, M, N, hsf, hdvd, hm_eq, hcopM, hN_eq⟩ :=
    exists_sqfree_descent he_pos hcop hm0 (by norm_num : (-59375 : ℤ) ≠ 0) hn_eq
  have hM0 : M ≠ 0 := by intro h0; rw [h0] at hm_eq; simp at hm_eq; exact hm0 hm_eq
  have hdvd_nat : b₁.natAbs ∣ 59375 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  have hcases : b₁ = 1 ∨ b₁ = -1 ∨ b₁ = 5 ∨ b₁ = -5 ∨ b₁ = 19 ∨ b₁ = -19 ∨ b₁ = 95 ∨ b₁ = -95 := by
    rcases sqfree_dvd_59375 hsf hdvd_nat with h1 | h5 | h19 | h95 <;> omega
  have hr_ne : (M : ℚ) / (e : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hM0) (Nat.cast_ne_zero.mpr he_pos.ne')
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; refine ⟨(M : ℚ) / (e : ℚ), hr_ne, ?_⟩
    rw [hx_eq, hm_eq]; push_cast; ring
  · exfalso
    exact no_sol_mod Nat.prime_two (by decide : 2 ∣ 16) hcopM (by decide) hN_eq
  · exfalso
    exact no_sol_mod (by decide : Nat.Prime 3) (by decide : 3 ∣ 3) hcopM (by decide) hN_eq
  · exfalso
    exact no_sol_mod Nat.prime_two (by decide : 2 ∣ 16) hcopM (by decide) hN_eq
  · exfalso
    exact no_sol_mod Nat.prime_two (by decide : 2 ∣ 16) hcopM (by decide) hN_eq
  · exfalso
    exact no_sol_mod (by decide : Nat.Prime 3) (by decide : 3 ∣ 3) hcopM (by decide) hN_eq
  · exfalso
    exact no_sol_mod Nat.prime_two (by decide : 2 ∣ 16) hcopM (by decide) hN_eq
  · right; refine ⟨(M : ℚ) / (e : ℚ), hr_ne, ?_⟩
    rw [hx_eq, hm_eq]; push_cast; ring

private lemma E2_x_class {X Y : ℚ} (h : E2.Equation X Y) (hX : X ≠ 0) :
    (∃ r : ℚ, r ≠ 0 ∧ X = r ^ 2) ∨ (∃ r : ℚ, r ≠ 0 ∧ X = 6 * r ^ 2) ∨
    (∃ r : ℚ, r ≠ 0 ∧ X = 11 * r ^ 2) ∨ (∃ r : ℚ, r ≠ 0 ∧ X = 66 * r ^ 2) := by
  have heq : Y ^ 2 = X ^ 3 + (-9308 : ℤ) * X ^ 2 + (21897216 : ℤ) * X := by
    rw [E2_eq_iff] at h; push_cast; linarith
  obtain ⟨m, n, e, he_pos, hcop, hX_eq, _, hn_eq⟩ := rat_coords_of_eq heq
  have hm0 : m ≠ 0 := by intro h0; rw [h0] at hX_eq; simp at hX_eq; exact hX hX_eq
  obtain ⟨b₁, M, N, hsf, hdvd, hm_eq, hcopM, hN_eq⟩ :=
    exists_sqfree_descent he_pos hcop hm0 (by norm_num : (21897216 : ℤ) ≠ 0) hn_eq
  have hM0 : M ≠ 0 := by intro h0; rw [h0] at hm_eq; simp at hm_eq; exact hm0 hm_eq
  have hb₁_pos : 0 < b₁ := by
    by_contra hle
    push Not at hle
    have hb₁_neg : b₁ < 0 := by
      have hb₁_ne0 : b₁ ≠ 0 := by intro h0; rw [h0] at hm_eq; simp at hm_eq; exact hm0 hm_eq
      omega
    have hb₂_neg : 21897216 / b₁ < 0 := by
      have hmul : b₁ * (21897216 / b₁) = 21897216 := Int.mul_ediv_cancel' hdvd
      nlinarith
    have he4 : (0 : ℤ) < (e : ℤ) ^ 4 := pow_pos (Int.natCast_pos.mpr he_pos) 4
    have hM2 : (0 : ℤ) ≤ M ^ 2 := sq_nonneg M
    have hM4 : (0 : ℤ) ≤ M ^ 4 := by positivity
    have hN2 : (0 : ℤ) ≤ N ^ 2 := sq_nonneg N
    nlinarith
  have hdvd_nat : b₁.natAbs ∣ 21897216 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  have hcases : b₁ = 1 ∨ b₁ = 2 ∨ b₁ = 3 ∨ b₁ = 6 ∨ b₁ = 11 ∨ b₁ = 22 ∨ b₁ = 33 ∨ b₁ = 66 := by
    rcases sqfree_dvd_21897216 hsf hdvd_nat with h1 | h2 | h3 | h6 | h11 | h22 | h33 | h66 <;> omega
  have hr_ne : (M : ℚ) / (e : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hM0) (Nat.cast_ne_zero.mpr he_pos.ne')
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; refine ⟨(M : ℚ) / (e : ℚ), hr_ne, ?_⟩
    rw [hX_eq, hm_eq]; push_cast; ring
  · exfalso
    exact no_sol_mod (by decide : Nat.Prime 5) (by decide : 5 ∣ 5) hcopM (by decide) hN_eq
  · exfalso
    exact no_sol_mod (by decide : Nat.Prime 5) (by decide : 5 ∣ 5) hcopM (by decide) hN_eq
  · right; left; refine ⟨(M : ℚ) / (e : ℚ), hr_ne, ?_⟩
    rw [hX_eq, hm_eq]; push_cast; ring
  · right; right; left; refine ⟨(M : ℚ) / (e : ℚ), hr_ne, ?_⟩
    rw [hX_eq, hm_eq]; push_cast; ring
  · exfalso
    exact no_sol_mod (by decide : Nat.Prime 5) (by decide : 5 ∣ 5) hcopM (by decide) hN_eq
  · exfalso
    exact no_sol_mod (by decide : Nat.Prime 5) (by decide : 5 ∣ 5) hcopM (by decide) hN_eq
  · right; right; right; refine ⟨(M : ℚ) / (e : ℚ), hr_ne, ?_⟩
    rw [hX_eq, hm_eq]; push_cast; ring

/- Section 4: 2-isogeny phi, dual phiHat, alpha1 : E1 ->+ ZMod 2, and 4 cosets of E1 / 2*E1 -/

private def phi : E1.Point → E2.Point
  | 0 => 0
  | Point.some x y h =>
    if hx : x = 0 then 0
    else Point.some (y ^ 2 / x ^ 2) (y * (x ^ 2 + 59375) / x ^ 2) (by
      apply E2_nonsingular_of_eq
      rw [E2_eq_iff]
      have heq := (E1_eq_iff x y).mp h.1
      rw [div_pow, mul_pow, heq]
      field_simp [hx]
      ring)

private def phiHatFun : E2.Point → E1.Point
  | 0 => 0
  | Point.some X Y h =>
    if hX : X = 0 then 0
    else Point.some (Y ^ 2 / (4 * X ^ 2)) (Y * (X ^ 2 - 21897216) / (8 * X ^ 2)) (by
      apply E1_nonsingular_of_eq
      rw [E1_eq_iff]
      have heq := (E2_eq_iff X Y).mp h.1
      rw [div_pow, mul_pow, heq]
      field_simp [hX]
      ring)

private lemma phiHatFun_Q0 : phiHatFun Q0 = R0 := by
  simp only [phiHatFun, Q0, R0, dif_neg (by norm_num : (864 : ℚ) ≠ 0), Point.some.injEq]
  norm_num

private lemma phiHatFun_neg (Q : E2.Point) : phiHatFun (-Q) = -phiHatFun Q := by
  rcases Q with _ | ⟨X, Y, h⟩
  · change phiHatFun (-0) = -phiHatFun 0
    simp [phiHatFun]
  · rw [Point.neg_some]
    simp only [E2_negY, phiHatFun]
    by_cases hX : X = 0
    · simp [hX]
    · simp only [dif_neg hX, Point.neg_some, E1_negY, Point.some.injEq]
      constructor <;> ring

private lemma E2_add_T2 {X Y : ℚ} (h : E2.Nonsingular X Y) (hX : X ≠ 0) :
    Point.some X Y h + T2 = Point.some (21897216 / X) (-21897216 * Y / X ^ 2)
      (E2_nonsingular_of_eq (by
        rw [E2_eq_iff]
        have heq := (E2_eq_iff X Y).mp h.1
        rw [div_pow, mul_pow, heq]
        field_simp [hX]
        ring)) := by
  rw [T2, Point.add_of_X_ne hX, Point.some.injEq]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, E2_negY, WeierstrassCurve.Affine.slope, if_neg hX]
  simp only [E2, W2, zero_mul, sub_zero, add_zero]
  have heq := (E2_eq_iff X Y).mp h.1
  constructor
  · field_simp [hX]; linear_combination heq
  · field_simp [hX]; linear_combination -Y * heq

private lemma E1_add_T1 {x y : ℚ} (h : E1.Nonsingular x y) (hx : x ≠ 0) :
    Point.some x y h + T1 = Point.some (-59375 / x) (59375 * y / x ^ 2)
      (E1_nonsingular_of_eq (by
        rw [E1_eq_iff]
        have heq := (E1_eq_iff x y).mp h.1
        rw [div_pow, mul_pow, heq]
        field_simp [hx]
        ring)) := by
  rw [T1, Point.add_of_X_ne hx, Point.some.injEq]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, E1_negY, WeierstrassCurve.Affine.slope, if_neg hx]
  simp only [E1, W1, zero_mul, sub_zero, add_zero]
  have heq := (E1_eq_iff x y).mp h.1
  constructor
  · field_simp [hx]; linear_combination heq
  · field_simp [hx]; linear_combination -y * heq

private lemma T1_add_T1 : T1 + T1 = 0 := by
  rw [T1]
  exact Point.add_self_of_Y_eq (by rw [E1_negY]; norm_num)

private lemma T2_add_T2 : T2 + T2 = 0 := by
  rw [T2]
  exact Point.add_self_of_Y_eq (by rw [E2_negY]; norm_num)

private lemma phiHatFun_add_T2 (Q : E2.Point) : phiHatFun (Q + T2) = phiHatFun Q := by
  rcases Q with _ | ⟨X, Y, h⟩
  · change phiHatFun (0 + T2) = phiHatFun 0
    simp [phiHatFun, T2]
  · by_cases hX : X = 0
    · subst hX
      have hY : Y = 0 := by
        have heq := (E2_eq_iff 0 Y).mp h.1
        nlinarith
      subst hY
      have hQ : Point.some 0 0 h = T2 := rfl
      rw [hQ, T2_add_T2]; simp [phiHatFun, T2]
    · rw [E2_add_T2 h hX]
      have hX' : (21897216 : ℚ) / X ≠ 0 := div_ne_zero (by norm_num) hX
      simp only [phiHatFun, dif_neg hX, dif_neg hX', Point.some.injEq]
      constructor
      · field_simp [hX]
      · field_simp [hX]; ring

private lemma E2_Y_ne_zero_of_X_ne {X Y : ℚ} (h : E2.Equation X Y) (hX : X ≠ 0) : Y ≠ 0 := by
  intro hY
  rw [E2_eq_iff, hY] at h
  have hq : X ^ 2 - 9308 * X + 21897216 = 0 :=
    (mul_eq_zero.mp (by linear_combination -h : X * (X ^ 2 - 9308 * X + 21897216) = 0)).resolve_left hX
  nlinarith [sq_nonneg (2 * X - 9308)]

private lemma E1_Y_ne_zero_of_X_ne {x y : ℚ} (h : E1.Equation x y) (hx : x ≠ 0) : y ≠ 0 := by
  intro hy
  rw [E1_eq_iff, hy] at h
  have hq : x ^ 2 + 4654 * x - 59375 = 0 :=
    (mul_eq_zero.mp (by linear_combination -h : x * (x ^ 2 + 4654 * x - 59375) = 0)).resolve_left hx
  have hsq : (2 * x + 4654) ^ 2 = 21897216 := by linear_combination 4 * hq
  let u : ℚ := 2 * x + 4654
  have hu : u ^ 2 = 21897216 := hsq
  have hnum : u.num ^ 2 = 21897216 * (u.den : ℤ) ^ 2 := by
    have h1 : (u.num : ℚ) ^ 2 / (u.den : ℚ) ^ 2 = 21897216 := by
      have := Rat.num_div_den u
      rw [← div_pow, this, hu]
    have h2 : (u.num : ℚ) ^ 2 = 21897216 * (u.den : ℚ) ^ 2 := by
      field_simp [Nat.cast_ne_zero.mpr u.den_nz] at h1; linarith
    exact_mod_cast h2
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hnat : u.num.natAbs ^ 2 = 21897216 * u.den ^ 2 := by
    have := congrArg Int.natAbs hnum
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have hu0 : u.num.natAbs ≠ 0 := by
    intro h0; rw [h0] at hnat; simp at hnat
  have hv := congrArg (padicValNat 11) hnat
  rw [padicValNat.pow u.num.natAbs 2, padicValNat.mul (by norm_num) (pow_ne_zero 2 u.den_nz),
    padicValNat.pow u.den 2] at hv
  have hv11 : padicValNat 11 21897216 = 1 := by
    have hfac : 21897216 = 11 * 1990656 := by norm_num
    have hndvd : ¬ (11 ∣ 1990656) := by decide
    rw [hfac, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.self (by norm_num : 1 < 11), padicValNat.eq_zero_of_not_dvd hndvd]
  omega

private lemma phiHat_comp_phi (P : E1.Point) : phiHatFun (phi P) = P + P := by
  rcases P with _ | ⟨x, y, h⟩
  · change phiHatFun (phi 0) = 0 + 0
    simp [phi, phiHatFun]
  · by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by have := (E1_eq_iff 0 y).mp h.1; nlinarith
      subst hy
      have hP : Point.some 0 0 h = T1 := rfl
      rw [hP, T1_add_T1]; simp [phi, phiHatFun, T1]
    · have hy : y ≠ 0 := E1_Y_ne_zero_of_X_ne h.1 hx
      have hX_ne : y ^ 2 / x ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
      have hne : ¬ (x = x ∧ y = E1.negY x y) := by
        rw [E1_negY]; rintro ⟨_, h0⟩; apply hy; linarith
      rw [phi, dif_neg hx, phiHatFun, dif_neg hX_ne, Point.add_some hne, Point.some.injEq]
      have hy_n : y ≠ -y := fun h0 => hy (by linarith)
      simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, E1_negY, WeierstrassCurve.Affine.slope,
        ite_true, if_neg hy_n]
      simp only [E1, W1, zero_mul, sub_zero, add_zero]
      rw [show y - -y = 2 * y by ring]
      have heq := (E1_eq_iff x y).mp h.1
      have hx_eq : (y * (x ^ 2 + 59375) / x ^ 2) ^ 2 / (4 * (y ^ 2 / x ^ 2) ^ 2) =
          ((3 * x ^ 2 + 2 * 4654 * x + -59375) / (2 * y)) ^ 2 - 4654 - x - x := by
        have h1 : (y * (x ^ 2 + 59375) / x ^ 2) ^ 2 / (4 * (y ^ 2 / x ^ 2) ^ 2) =
            (x ^ 2 + 59375) ^ 2 / (4 * y ^ 2) := by
          field_simp [hx, hy]
        rw [h1]
        field_simp [hy]
        rw [heq]; ring
      refine ⟨hx_eq, ?_⟩
      rw [← hx_eq]
      have h1 : (y * (x ^ 2 + 59375) / x ^ 2) ^ 2 / (4 * (y ^ 2 / x ^ 2) ^ 2) =
          (x ^ 2 + 59375) ^ 2 / (4 * y ^ 2) := by
        field_simp [hx, hy]
      have h2 : y * (x ^ 2 + 59375) / x ^ 2 * ((y ^ 2 / x ^ 2) ^ 2 - 21897216) /
          (8 * (y ^ 2 / x ^ 2) ^ 2) =
          (x ^ 2 + 59375) * (y ^ 4 - 21897216 * x ^ 4) / (8 * x ^ 2 * y ^ 3) := by
        field_simp [hx, hy]
      rw [h1, h2]
      field_simp [hx, hy]
      have h4 : y ^ 4 = (x ^ 3 + 4654 * x ^ 2 - 59375 * x) ^ 2 := by
        rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, heq]
      rw [h4, heq]; ring

private lemma phiHatFun_add_negQ0 (Q : E2.Point) :
    phiHatFun (Q + (-Q0)) = phiHatFun Q + (-R0) := by
  rcases Q with _ | ⟨X, Y, h⟩
  · change phiHatFun (0 + (-Q0)) = phiHatFun 0 + (-R0)
    rw [zero_add, phiHatFun_neg, phiHatFun_Q0]
    change -R0 = 0 + (-R0)
    rw [zero_add]
  by_cases hX : X = 0
  · subst hX
    have hY : Y = 0 := by have := (E2_eq_iff 0 Y).mp h.1; nlinarith
    subst hY
    have hQ : Point.some 0 0 h = T2 := rfl
    rw [hQ, add_comm, phiHatFun_add_T2, phiHatFun_neg, phiHatFun_Q0]
    simp [phiHatFun, T2]
  have hY : Y ≠ 0 := E2_Y_ne_zero_of_X_ne h.1 hX
  have heq := (E2_eq_iff X Y).mp h.1
  have hnegQ0_ns : E2.Nonsingular 864 (-112320) := E2_nonsingular_of_eq (by rw [E2_eq_iff]; norm_num)
  have hnegR0_ns : E1.Nonsingular 4225 397800 := E1_nonsingular_of_eq (by rw [E1_eq_iff]; norm_num)
  have h2Q0_eq : phiHatFun (Q0 + Q0) = R0 + R0 := by
    have hneQ : ¬ ((864 : ℚ) = 864 ∧ (112320 : ℚ) = E2.negY 864 112320) := by
      rw [E2_negY]; norm_num
    have hneR : ¬ ((4225 : ℚ) = 4225 ∧ (-397800 : ℚ) = E1.negY 4225 (-397800)) := by
      rw [E1_negY]; norm_num
    have hQ2 : Q0 + Q0 = Point.some (1498176 / 169) (-876873600 / 2197)
        (E2_nonsingular_of_eq (by rw [E2_eq_iff]; norm_num)) := by
      rw [Q0, Point.add_some hneQ, Point.some.injEq]
      simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, E2_negY, WeierstrassCurve.Affine.slope,
        ite_true, if_neg (by norm_num : (112320 : ℚ) ≠ -112320)]
      simp only [E2, W2]; norm_num
    have hR2 : R0 + R0 = Point.some (24750625 / 48841) (-388461930000 / 10793861)
        (E1_nonsingular_of_eq (by rw [E1_eq_iff]; norm_num)) := by
      rw [R0, Point.add_some hneR, Point.some.injEq]
      simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, E1_negY, WeierstrassCurve.Affine.slope,
        ite_true, if_neg (by norm_num : (-397800 : ℚ) ≠ -(-397800))]
      simp only [E1, W1]; norm_num
    rw [hQ2, hR2, phiHatFun, dif_neg (by norm_num), Point.some.injEq]
    norm_num
  by_cases hX864 : X = 864
  · subst hX864
    have hYsq : Y ^ 2 = 112320 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYsq with rfl | rfl
    · have hQ : Point.some 864 112320 h = Q0 := rfl
      rw [hQ, add_neg_cancel, phiHatFun_Q0, add_neg_cancel]; rfl
    · have hQ : Point.some 864 (-112320) h = -Q0 := by
        rw [Q0, Point.neg_some, Point.some.injEq]; rw [E2_negY]; norm_num
      rw [hQ, phiHatFun_neg, phiHatFun_Q0]
      have h2Q0 : (-Q0) + (-Q0) = -(Q0 + Q0) := by abel
      have h2R0 : (-R0) + (-R0) = -(R0 + R0) := by abel
      rw [h2Q0, h2R0, phiHatFun_neg, h2Q0_eq]
  by_cases hX25344 : X = 25344
  · subst hX25344
    have hYsq : Y ^ 2 = (-3294720 : ℚ) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYsq with rfl | rfl
    · have hQ : Point.some 25344 (-3294720) h = Q0 + T2 := by
        rw [Q0, E2_add_T2 _ (by norm_num : (864 : ℚ) ≠ 0), Point.some.injEq]; norm_num
      rw [hQ, show Q0 + T2 + -Q0 = T2 by abel, phiHatFun_add_T2, phiHatFun_Q0, add_neg_cancel]
      simp [phiHatFun, T2]
    · have hQ : Point.some 25344 (-(-3294720)) h = (-Q0) + T2 := by
        have h1 : (-Q0) + T2 = -(Q0 + T2) := by
          have hT : -T2 = T2 := by
            rw [T2, Point.neg_some, Point.some.injEq, E2_negY]; norm_num
          rw [neg_add, hT]
        rw [h1, Q0, E2_add_T2 _ (by norm_num : (864 : ℚ) ≠ 0), Point.neg_some, Point.some.injEq, E2_negY]
        norm_num
      rw [hQ, show -Q0 + T2 + -Q0 = (-(Q0 + Q0)) + T2 by abel, phiHatFun_add_T2, phiHatFun_add_T2,
        phiHatFun_neg, phiHatFun_neg, phiHatFun_Q0, h2Q0_eq]
      abel
  -- Generic case: X ≠ 0, X ≠ 864, X ≠ 25344
  have hnegQ0 : -Q0 = Point.some 864 (-112320) hnegQ0_ns := by
    rw [Q0, Point.neg_some, Point.some.injEq, E2_negY]; norm_num
  have hnegR0 : -R0 = Point.some 4225 397800 hnegR0_ns := by
    rw [R0, Point.neg_some, Point.some.injEq, E1_negY]; norm_num
  have hx1_eq : Y ^ 2 / (4 * X ^ 2) = (X ^ 2 - 9308 * X + 21897216) / (4 * X) := by
    field_simp [hX]; linear_combination heq
  have hx1_ne : Y ^ 2 / (4 * X ^ 2) ≠ 4225 := by
    rw [hx1_eq]
    intro h0
    have hfac : (X - 864) * (X - 25344) = 0 := by
      field_simp [hX] at h0; linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hX864 (sub_eq_zero.mp h1)
    · exact hX25344 (sub_eq_zero.mp h2)
  have hXp_ne : E2.addX X 864 (E2.slope X 864 Y (-112320)) ≠ 0 := by
    intro h0
    have hsum : Point.some X Y h + (-Q0) = T2 := by
      rw [hnegQ0, Point.add_of_X_ne hX864]
      have hY0 : E2.addY X 864 Y (E2.slope X 864 Y (-112320)) = 0 := by
        have hns := (WeierstrassCurve.Affine.nonsingular_add h hnegQ0_ns (fun hc => hX864 hc.1)).1
        rw [E2_eq_iff, h0] at hns; nlinarith
      simp only [T2, Point.some.injEq]
      exact ⟨h0, hY0⟩
    have hQ : Point.some X Y h = Q0 + T2 := by
      calc Point.some X Y h = (Point.some X Y h + (-Q0)) + Q0 := by abel
        _ = T2 + Q0 := by rw [hsum]
        _ = Q0 + T2 := by abel
    rw [Q0, E2_add_T2 _ (by norm_num : (864 : ℚ) ≠ 0), Point.some.injEq] at hQ
    apply hX25344
    linarith [hQ.1]
  rw [hnegQ0, Point.add_of_X_ne hX864, phiHatFun, dif_neg hXp_ne,
    phiHatFun, dif_neg hX, hnegR0, Point.add_of_X_ne hx1_ne, Point.some.injEq]
  have hXsub : X - 864 ≠ 0 := sub_ne_zero.mpr hX864
  have hXsub' : (864 : ℚ) - X ≠ 0 := sub_ne_zero.mpr (Ne.symm hX864)
  have hX25 : X - 25344 ≠ 0 := sub_ne_zero.mpr hX25344
  set Xp_num := (X * 864 + 21897216) * (X + 864) + 2 * (-9308) * X * 864 - 2 * Y * (-112320)
  set Xp := Xp_num / (X - 864) ^ 2
  set Yp_num := 112320 * X ^ 3 - 1799815680 * X ^ 2 + 5571905863680 * X +
      Y * (8052480 * X + 43505786880) + 2125003940167680
  set Yp := Yp_num / (-(X - 864) ^ 3)
  set x1 := (X ^ 2 - 9308 * X + 21897216) / (4 * X)
  set y1 := Y * (X ^ 2 - 21897216) / (8 * X ^ 2)
  set xp_num := 4225 * X ^ 4 + 149817600 * X ^ 3 - 1579533696000 * X ^ 2 +
      3280588347801600 * X + Y * (34842850099200 - 1591200 * X ^ 2) + 2025837089626521600
  set xp := xp_num / ((X - 864) ^ 2 * (X - 25344) ^ 2)
  set yp_num := -3182400 * X ^ 8 - 190969459200 * X ^ 7 + 2179826480332800 * X ^ 6 -
      11436259630959820800 * X ^ 5 + 47732131282367073484800 * X ^ 4 -
      91567577143971304125235200 * X ^ 3 - 33413461793730881619650150400 * X ^ 2 +
      Y * (1485100800 * X ^ 6 + 1589157273600 * X ^ 5 - 34798120077990297600 * X ^ 3 -
        712088114195034066124800 * X ^ 2)
  set yp := yp_num / (-8 * X ^ 2 * (X - 25344) ^ 3 * (X - 864) ^ 3)
  have hXp_eq : E2.addX X 864 (E2.slope X 864 Y (-112320)) = Xp := by
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, E2, W2,
      if_neg hX864, zero_mul, sub_zero, add_zero, Xp, Xp_num]
    field_simp [hXsub, hXsub']
    linear_combination heq
  have hYp_eq : E2.addY X 864 Y (E2.slope X 864 Y (-112320)) = Yp := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, E2_negY]
    rw [hXp_eq]
    simp only [WeierstrassCurve.Affine.slope, E2, W2, if_neg hX864, Xp, Xp_num, Yp, Yp_num]
    field_simp [hXsub, hXsub']
    linear_combination -224640 * heq
  have hXp_ne' : Xp ≠ 0 := hXp_eq ▸ hXp_ne
  have hXp_num_ne : Xp_num ≠ 0 := by
    intro h0; apply hXp_ne'; dsimp only [Xp]; rw [h0, zero_div]
  have hYp_sq : Yp ^ 2 = Xp ^ 3 - 9308 * Xp ^ 2 + 21897216 * Xp := by
    rw [← hXp_eq, ← hYp_eq]
    exact (E2_eq_iff _ _).mp (WeierstrassCurve.Affine.nonsingular_add h hnegQ0_ns (fun hc => hX864 hc.1)).1
  have hx1_sub : x1 - 4225 ≠ 0 := by
    have : x1 = Y ^ 2 / (4 * X ^ 2) := hx1_eq.symm
    rw [this]; exact sub_ne_zero.mpr hx1_ne
  have hx1_fac : x1 - 4225 = (X - 864) * (X - 25344) / (4 * X) := by
    dsimp only [x1]; field_simp [hX]; ring
  have hxp_eq : E1.addX (Y ^ 2 / (4 * X ^ 2)) 4225
      (E1.slope (Y ^ 2 / (4 * X ^ 2)) 4225 (Y * (X ^ 2 - 21897216) / (8 * X ^ 2)) 397800) = xp := by
    rw [hx1_eq]
    change E1.addX x1 4225 (E1.slope x1 4225 y1 397800) = xp
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, E1, W1,
      if_neg (sub_ne_zero.mp hx1_sub), zero_mul, sub_zero, add_zero]
    have hxp1 : ((y1 - 397800) / (x1 - 4225)) ^ 2 - 4654 - x1 - 4225 =
        ((x1 * 4225 + (-59375)) * (x1 + 4225) + 2 * 4654 * x1 * 4225 - 2 * y1 * 397800) /
          (x1 - 4225) ^ 2 := by
      have hy1_sq : y1 ^ 2 = x1 ^ 3 + 4654 * x1 ^ 2 - 59375 * x1 := by
        dsimp only [x1, y1]
        rw [div_pow, mul_pow, heq]
        field_simp [hX]; ring
      field_simp [hx1_sub]
      linear_combination hy1_sq
    rw [hxp1, hx1_fac]
    dsimp only [x1, y1, xp, xp_num]
    field_simp [hX, hXsub, hX25]
    ring
  have hyp_eq : E1.addY (Y ^ 2 / (4 * X ^ 2)) 4225 (Y * (X ^ 2 - 21897216) / (8 * X ^ 2))
      (E1.slope (Y ^ 2 / (4 * X ^ 2)) 4225 (Y * (X ^ 2 - 21897216) / (8 * X ^ 2)) 397800) = yp := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, E1_negY]
    rw [hxp_eq, hx1_eq]
    change -(E1.slope x1 4225 y1 397800 * (xp - x1) + y1) = yp
    simp only [WeierstrassCurve.Affine.slope, E1, W1, if_neg (sub_ne_zero.mp hx1_sub)]
    rw [hx1_fac]
    have hden_ne : (8 : ℚ) * X ^ 2 * (X - 25344) ^ 3 * (X - 864) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))
        (pow_ne_zero 3 hX25)) (pow_ne_zero 3 hXsub)
    have h_clr : (-((y1 - 397800) / ((X - 864) * (X - 25344) / (4 * X)) * (xp - x1) + y1) - yp) *
        (8 * X ^ 2 * (X - 25344) ^ 3 * (X - 864) ^ 3) = 0 := by
      dsimp only [xp, xp_num, x1, y1, yp, yp_num]
      have hlhs_expand : (-((Y * (X ^ 2 - 21897216) / (8 * X ^ 2) - 397800) /
          ((X - 864) * (X - 25344) / (4 * X)) *
          ((4225 * X ^ 4 + 149817600 * X ^ 3 - 1579533696000 * X ^ 2 +
            3280588347801600 * X + Y * (34842850099200 - 1591200 * X ^ 2) + 2025837089626521600) /
            ((X - 864) ^ 2 * (X - 25344) ^ 2) - (X ^ 2 - 9308 * X + 21897216) / (4 * X)) +
          Y * (X ^ 2 - 21897216) / (8 * X ^ 2)) -
          (-3182400 * X ^ 8 - 190969459200 * X ^ 7 + 2179826480332800 * X ^ 6 -
            11436259630959820800 * X ^ 5 + 47732131282367073484800 * X ^ 4 -
            91567577143971304125235200 * X ^ 3 - 33413461793730881619650150400 * X ^ 2 +
            Y * (1485100800 * X ^ 6 + 1589157273600 * X ^ 5 - 34798120077990297600 * X ^ 3 -
              712088114195034066124800 * X ^ 2)) /
            (-8 * X ^ 2 * (X - 25344) ^ 3 * (X - 864) ^ 3)) *
          (8 * X ^ 2 * (X - 25344) ^ 3 * (X - 864) ^ 3) =
          -(Y * (X ^ 2 - 21897216) - 3182400 * X ^ 2) *
            (4 * X * (4225 * X ^ 4 + 149817600 * X ^ 3 - 1579533696000 * X ^ 2 +
              3280588347801600 * X + Y * (34842850099200 - 1591200 * X ^ 2) + 2025837089626521600) -
              (X ^ 2 - 9308 * X + 21897216) * (X - 864) ^ 2 * (X - 25344) ^ 2) -
            Y * (X ^ 2 - 21897216) * (X - 25344) ^ 3 * (X - 864) ^ 3 +
            (-3182400 * X ^ 8 - 190969459200 * X ^ 7 + 2179826480332800 * X ^ 6 -
              11436259630959820800 * X ^ 5 + 47732131282367073484800 * X ^ 4 -
              91567577143971304125235200 * X ^ 3 - 33413461793730881619650150400 * X ^ 2 +
              Y * (1485100800 * X ^ 6 + 1589157273600 * X ^ 5 - 34798120077990297600 * X ^ 3 -
                712088114195034066124800 * X ^ 2)) := by
        field_simp [hX, hXsub, hX25]; ring
      rw [hlhs_expand]
      linear_combination 6364800 * X * (X ^ 2 - 21897216) ^ 2 * heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h_clr).resolve_right hden_ne)
  rw [hXp_eq, hYp_eq, hxp_eq, hyp_eq]
  constructor
  · have hlhs : Yp ^ 2 / (4 * Xp ^ 2) = (Xp ^ 2 - 9308 * Xp + 21897216) / (4 * Xp) := by
      field_simp [hXp_ne']; linear_combination hYp_sq
    rw [hlhs]
    have hlhs2 : (Xp ^ 2 - 9308 * Xp + 21897216) / (4 * Xp) =
        (Xp_num ^ 2 - 9308 * Xp_num * (X - 864) ^ 2 + 21897216 * (X - 864) ^ 4) /
          (4 * Xp_num * (X - 864) ^ 2) := by
      dsimp only [Xp]; field_simp [hXsub, hXp_num_ne]
    rw [hlhs2]
    dsimp only [xp]
    have hd1 : 4 * Xp_num * (X - 864) ^ 2 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) hXp_num_ne) (pow_ne_zero 2 hXsub)
    have hd2 : (X - 864) ^ 2 * (X - 25344) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hXsub) (pow_ne_zero 2 hX25)
    rw [div_eq_div_iff hd1 hd2]
    have hpoly : (Xp_num ^ 2 - 9308 * Xp_num * (X - 864) ^ 2 + 21897216 * (X - 864) ^ 4) *
        (X - 25344) ^ 2 = 4 * Xp_num * xp_num := by
      dsimp only [Xp_num, xp_num]
      linear_combination 1480251801600 * (X - 864) ^ 2 * heq
    linear_combination (X - 864) ^ 2 * hpoly
  · have hlhs2 : Yp * (Xp ^ 2 - 21897216) / (8 * Xp ^ 2) =
        Yp_num * (Xp_num ^ 2 - 21897216 * (X - 864) ^ 4) /
          (-8 * (X - 864) ^ 3 * Xp_num ^ 2) := by
      dsimp only [Xp, Yp]; field_simp [hXsub, hXp_num_ne]
    rw [hlhs2]
    dsimp only [yp]
    have hd1 : -8 * (X - 864) ^ 3 * Xp_num ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hXsub)) (pow_ne_zero 2 hXp_num_ne)
    have hd2 : -8 * X ^ 2 * (X - 25344) ^ 3 * (X - 864) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))
        (pow_ne_zero 3 hX25)) (pow_ne_zero 3 hXsub)
    rw [div_eq_div_iff hd1 hd2]
    have hpoly : Yp_num * (Xp_num ^ 2 - 21897216 * (X - 864) ^ 4) * X ^ 2 * (X - 25344) ^ 3 =
        yp_num * Xp_num ^ 2 := by
      dsimp only [Xp_num, Yp_num, yp_num]
      linear_combination -196759624089600 * X ^ 2 * (X - 864) ^ 3 *
        (2069 * X ^ 3 - 14583128 * X ^ 2 + 378820 * X * Y +
          496637171712 * X + 1535339520 * Y - 210330993033216) * heq
    linear_combination (-8 * (X - 864) ^ 3) * hpoly

private lemma preimage_phiHat {x y : ℚ} (h : E1.Nonsingular x y) {r : ℚ} (hr : r ≠ 0)
    (hx : x = r ^ 2) : ∃ Q : E2.Point, phiHatFun Q = Point.some x y h := by
  have heq := (E1_eq_iff x y).mp h.1
  rw [hx] at heq
  let X : ℚ := 2 * r ^ 2 + 4654 + 2 * y / r
  let Y : ℚ := 2 * r * X
  have hX_ne : X ≠ 0 := by
    intro hX0
    have h1 : (2 * r ^ 2 + 4654) ^ 2 - (2 * y / r) ^ 2 = 21897216 := by
      field_simp [hr]; linear_combination -4 * heq
    have h2 : 2 * r ^ 2 + 4654 = -(2 * y / r) := by dsimp only [X] at hX0; linarith
    rw [h2] at h1; norm_num at h1
  have hE2_eq : E2.Equation X Y := by
    rw [E2_eq_iff]
    dsimp only [Y, X]
    field_simp [hr]
    linear_combination -8 * (r ^ 3 + 2327 * r + y) * heq
  refine ⟨Point.some X Y (E2_nonsingular_of_eq hE2_eq), ?_⟩
  simp only [phiHatFun, dif_neg hX_ne, Point.some.injEq]
  constructor
  · dsimp only [Y]; field_simp [hX_ne]; linarith [hx]
  · have h1 : Y * (X ^ 2 - 21897216) / (8 * X ^ 2) = r * (X ^ 2 - 21897216) / (4 * X) := by
      dsimp only [Y]; field_simp [hX_ne]; ring
    rw [h1, div_eq_iff (mul_ne_zero (by norm_num) hX_ne)]
    dsimp only [X]
    field_simp [hr]
    linear_combination -4 * heq

private lemma preimage_phi {X Y : ℚ} (h : E2.Nonsingular X Y) {s : ℚ} (hs : s ≠ 0)
    (hX : X = s ^ 2) : ∃ P : E1.Point, phi P = Point.some X Y h := by
  have heq := (E2_eq_iff X Y).mp h.1
  rw [hX] at heq
  let x : ℚ := (s ^ 2 - 4654 + Y / s) / 2
  let y : ℚ := s * x
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h1 : (s ^ 2 - 4654) ^ 2 - (Y / s) ^ 2 = -237500 := by
      field_simp [hs]
      linear_combination -heq
    have h2 : s ^ 2 - 4654 = -(Y / s) := by dsimp only [x] at hx0; linarith
    rw [h2] at h1; norm_num at h1
  have hE1_eq : E1.Equation x y := by
    rw [E1_eq_iff]
    dsimp only [y, x]
    field_simp [hs]
    linear_combination -(Y + s ^ 3 - 4654 * s) * heq
  refine ⟨Point.some x y (E1_nonsingular_of_eq hE1_eq), ?_⟩
  simp only [phi, dif_neg hx_ne, Point.some.injEq]
  constructor
  · dsimp only [y]; field_simp [hx_ne]; linarith [hX]
  · have h1 : y * (x ^ 2 + 59375) / x ^ 2 = s * (x ^ 2 + 59375) / x := by
      dsimp only [y]; field_simp [hx_ne]
    rw [h1, div_eq_iff hx_ne]
    dsimp only [x]
    field_simp [hs]
    linear_combination -heq

private lemma E1_mul_x_sq {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : E1.Equation x₁ y₁) (h₂ : E1.Equation x₂ y₂) (hne : x₁ ≠ x₂) :
    x₁ * x₂ * E1.addX x₁ x₂ (E1.slope x₁ x₂ y₁ y₂) =
      ((x₁ * y₂ - x₂ * y₁) / (x₂ - x₁)) ^ 2 := by
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, if_neg hne]
  simp only [E1, W1]
  have heq₁ := (E1_eq_iff x₁ y₁).mp h₁
  have heq₂ := (E1_eq_iff x₂ y₂).mp h₂
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  rw [show x₂ - x₁ = -(x₁ - x₂) by ring]
  field_simp [hsub]
  linear_combination x₂ * (x₁ - x₂) * heq₁ - x₁ * (x₁ - x₂) * heq₂

private lemma E2_mul_x_sq {X₁ Y₁ X₂ Y₂ : ℚ}
    (h₁ : E2.Equation X₁ Y₁) (h₂ : E2.Equation X₂ Y₂) (hne : X₁ ≠ X₂) :
    X₁ * X₂ * E2.addX X₁ X₂ (E2.slope X₁ X₂ Y₁ Y₂) =
      ((X₁ * Y₂ - X₂ * Y₁) / (X₂ - X₁)) ^ 2 := by
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, if_neg hne]
  simp only [E2, W2]
  have heq₁ := (E2_eq_iff X₁ Y₁).mp h₁
  have heq₂ := (E2_eq_iff X₂ Y₂).mp h₂
  have hsub : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hne
  rw [show X₂ - X₁ = -(X₁ - X₂) by ring]
  field_simp [hsub]
  linear_combination X₂ * (X₁ - X₂) * heq₁ - X₁ * (X₁ - X₂) * heq₂

private lemma E1_double_x_sq {x y : ℚ} (h : E1.Equation x y) (hy : y ≠ 0) :
    E1.addX x x (E1.slope x x y y) = ((x ^ 2 + 59375) / (2 * y)) ^ 2 := by
  have hy_n : y ≠ -y := fun h0 => hy (by linarith)
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, E1_negY,
    ite_true, if_neg hy_n]
  simp only [E1, W1, zero_mul, sub_zero, add_zero]
  rw [show y - -y = 2 * y by ring]
  have heq := (E1_eq_iff x y).mp h
  field_simp [hy]
  rw [heq]; ring

/- Homomorphism alpha1 : E1.Point ->+ ZMod 2 detecting v_19(x) mod 2 -/

private def alpha1Fun : E1.Point → ZMod 2
  | 0 => 0
  | Point.some x _ _ => if x = 0 then 1 else (padicValRat 19 x : ZMod 2)

private lemma alpha1Fun_sq {q : ℚ} :
    (padicValRat 19 (q ^ 2) : ZMod 2) = 0 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [padicValRat.pow q]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma alpha1Fun_mul {q₁ q₂ : ℚ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    (padicValRat 19 (q₁ * q₂) : ZMod 2) =
      (padicValRat 19 q₁ : ZMod 2) + (padicValRat 19 q₂ : ZMod 2) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [padicValRat.mul hq₁ hq₂]
  push_cast; rfl

private lemma alpha1Fun_neg59375 : (padicValRat 19 (-59375 : ℚ) : ZMod 2) = 1 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [padicValRat.neg]
  have h59 : (59375 : ℚ) = ((59375 : ℕ) : ℚ) := by norm_num
  rw [h59, padicValRat.of_nat]
  have hfac : 59375 = 19 * 3125 := by norm_num
  have hndvd : ¬ (19 ∣ 3125) := by decide
  rw [hfac, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.self (by norm_num : 1 < 19), padicValNat.eq_zero_of_not_dvd hndvd]
  simp

private lemma alpha1Fun_add_ne {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : E1.Nonsingular x₁ y₁) (h₂ : E1.Nonsingular x₂ y₂)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxeq : x₁ ≠ x₂) :
    alpha1Fun (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) =
      alpha1Fun (Point.some x₁ y₁ h₁) + alpha1Fun (Point.some x₂ y₂ h₂) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  set x₃ := E1.addX x₁ x₂ (E1.slope x₁ x₂ y₁ y₂)
  set y₃ := E1.addY x₁ x₂ y₁ (E1.slope x₁ x₂ y₁ y₂)
  have hadd_eq : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
      Point.some x₃ y₃ (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hc => hxeq hc.1)) :=
    Point.add_of_X_ne hxeq
  rw [hadd_eq]
  by_cases hx₃ : x₃ = 0
  · have hsumT : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = T1 := by
      rw [hadd_eq]
      have hy₃ : y₃ = 0 := by
        have hns := (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hc => hxeq hc.1)).1
        rw [E1_eq_iff] at hns
        change y₃ ^ 2 = x₃ ^ 3 + 4654 * x₃ ^ 2 - 59375 * x₃ at hns
        rw [hx₃] at hns; nlinarith
      simp only [T1, Point.some.injEq]
      exact ⟨hx₃, hy₃⟩
    have hP1 : Point.some x₁ y₁ h₁ = (-Point.some x₂ y₂ h₂) + T1 := by
      set A : E1.Point := Point.some x₁ y₁ h₁
      set B : E1.Point := Point.some x₂ y₂ h₂
      calc A = (A + B) + (-B) := (add_neg_cancel_right A B).symm
        _ = T1 + (-B) := by rw [hsumT]
        _ = (-B) + T1 := add_comm _ _
    rw [Point.neg_some, E1_add_T1 _ hx₂, Point.some.injEq] at hP1
    simp only [alpha1Fun, if_pos hx₃, if_neg hx₁, if_neg hx₂]
    rw [hP1.1, padicValRat.div (by norm_num) hx₂]
    push_cast
    rw [alpha1Fun_neg59375]
    have hchar : ∀ a : ZMod 2, (1 : ZMod 2) = 1 - a + a := by decide
    exact hchar _
  · simp only [alpha1Fun, if_neg hx₁, if_neg hx₂, if_neg hx₃]
    have hmul := E1_mul_x_sq h₁.1 h₂.1 hxeq
    have hv : (padicValRat 19 (x₁ * x₂ * x₃) : ZMod 2) = 0 := by
      rw [hmul]; exact alpha1Fun_sq
    rw [alpha1Fun_mul (mul_ne_zero hx₁ hx₂) hx₃, alpha1Fun_mul hx₁ hx₂] at hv
    have hchar : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b := by decide
    exact hchar _ _ _ hv

private def alpha1 : E1.Point →+ ZMod 2 where
  toFun := alpha1Fun
  map_zero' := rfl
  map_add' P₁ P₂ := by
    have : Fact (Nat.Prime 19) := ⟨by decide⟩
    rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
    · change alpha1Fun (0 + P₂) = alpha1Fun 0 + alpha1Fun P₂
      simp [alpha1Fun]
    rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
    · change alpha1Fun (Point.some x₁ y₁ h₁ + 0) = alpha1Fun (Point.some x₁ y₁ h₁) + alpha1Fun 0
      simp [alpha1Fun]
    by_cases hx₁ : x₁ = 0
    · subst hx₁
      have hy₁ : y₁ = 0 := by have := (E1_eq_iff 0 y₁).mp h₁.1; nlinarith
      subst hy₁
      have hP₁ : Point.some 0 0 h₁ = T1 := rfl
      by_cases hx₂ : x₂ = 0
      · subst hx₂
        have hy₂ : y₂ = 0 := by have := (E1_eq_iff 0 y₂).mp h₂.1; nlinarith
        subst hy₂
        rw [hP₁, T1_add_T1]
        simp only [alpha1Fun, T1, ite_true]; decide
      · rw [hP₁, add_comm, E1_add_T1 h₂ hx₂]
        have hdiv_ne : (-59375 : ℚ) / x₂ ≠ 0 := div_ne_zero (by norm_num) hx₂
        simp only [alpha1Fun, T1, ite_true, if_neg hx₂, if_neg hdiv_ne]
        rw [padicValRat.div (by norm_num) hx₂]
        push_cast
        rw [alpha1Fun_neg59375]
        have hchar : ∀ a : ZMod 2, 1 - a = 1 + a := by decide
        exact hchar _
    by_cases hx₂ : x₂ = 0
    · subst hx₂
      have hy₂ : y₂ = 0 := by have := (E1_eq_iff 0 y₂).mp h₂.1; nlinarith
      subst hy₂
      have hP₂ : Point.some 0 0 h₂ = T1 := rfl
      rw [hP₂, E1_add_T1 h₁ hx₁]
      have hdiv_ne : (-59375 : ℚ) / x₁ ≠ 0 := div_ne_zero (by norm_num) hx₁
      simp only [alpha1Fun, T1, ite_true, if_neg hx₁, if_neg hdiv_ne]
      rw [padicValRat.div (by norm_num) hx₁]
      push_cast
      rw [alpha1Fun_neg59375]
      have hchar : ∀ a : ZMod 2, 1 - a = a + 1 := by decide
      exact hchar _
    by_cases hxeq : x₁ = x₂
    · subst hxeq
      have hy₁ : y₁ ≠ 0 := E1_Y_ne_zero_of_X_ne h₁.1 hx₁
      have heq₁ := (E1_eq_iff x₁ y₁).mp h₁.1
      have heq₂ := (E1_eq_iff x₁ y₂).mp h₂.1
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : y₁ ^ 2 = y₂ ^ 2) with rfl | hyn
      · have hne : ¬ (x₁ = x₁ ∧ y₁ = E1.negY x₁ y₁) := by
          rw [E1_negY]; rintro ⟨_, h0⟩; apply hy₁; linarith
        rw [Point.add_some hne]
        have hxd := E1_double_x_sq h₁.1 hy₁
        have hxd_ne : E1.addX x₁ x₁ (E1.slope x₁ x₁ y₁ y₁) ≠ 0 := by
          rw [hxd]
          have hnum : x₁ ^ 2 + 59375 ≠ 0 := by positivity
          exact pow_ne_zero 2 (div_ne_zero hnum (mul_ne_zero (by norm_num) hy₁))
        simp only [alpha1Fun, if_neg hx₁, if_neg hxd_ne]
        rw [hxd, alpha1Fun_sq]
        have hchar : ∀ a : ZMod 2, (0 : ZMod 2) = a + a := by decide
        exact hchar _
      · have hneg : Point.some x₁ y₁ h₁ = -Point.some x₁ y₂ h₂ := by
          rw [Point.neg_some, Point.some.injEq, E1_negY]; exact ⟨rfl, hyn⟩
        rw [hneg, neg_add_cancel]
        simp only [alpha1Fun, Point.neg_some, E1_negY, if_neg hx₁]
        have hchar : ∀ a : ZMod 2, (0 : ZMod 2) = a + a := by decide
        exact hchar _
    · exact alpha1Fun_add_ne h₁ h₂ hx₁ hx₂ hxeq

private lemma alpha1_T1 : alpha1 T1 = 1 := by
  change alpha1Fun T1 = 1
  simp [alpha1Fun, T1]

private lemma phiHat_coset_6 {X Y : ℚ} (h : E2.Nonsingular X Y) {s : ℚ} (hs : s ≠ 0)
    (hX : X = 6 * s ^ 2) :
    ∃ P : E1.Point, phiHatFun (Point.some X Y h) = R0 + (P + P) := by
  by_cases hX864 : X = 864
  · subst hX864
    have heq := (E2_eq_iff 864 Y).mp h.1
    have hYsq : Y ^ 2 = 112320 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYsq with rfl | rfl
    · refine ⟨0, ?_⟩
      have hQ : Point.some 864 112320 h = Q0 := rfl
      rw [hQ, phiHatFun_Q0]; abel
    · refine ⟨-R0, ?_⟩
      have hQ : Point.some 864 (-112320) h = -Q0 := by
        rw [Q0, Point.neg_some, Point.some.injEq, E2_negY]; norm_num
      rw [hQ, phiHatFun_neg, phiHatFun_Q0]; abel
  · have hadd := phiHatFun_add_negQ0 (Point.some X Y h)
    have hnegQ0_ns : E2.Nonsingular 864 (-112320) :=
      E2_nonsingular_of_eq (by rw [E2_eq_iff]; norm_num)
    have hnegQ0 : -Q0 = Point.some 864 (-112320) hnegQ0_ns := by
      rw [Q0, Point.neg_some, Point.some.injEq, E2_negY]; norm_num
    set X' := E2.addX X 864 (E2.slope X 864 Y (-112320))
    set Y' := E2.addY X 864 Y (E2.slope X 864 Y (-112320))
    have hsum_eq : Point.some X Y h + (-Q0) =
        Point.some X' Y' (WeierstrassCurve.Affine.nonsingular_add h hnegQ0_ns (fun hc => hX864 hc.1)) := by
      rw [hnegQ0]; exact Point.add_of_X_ne hX864
    by_cases hX' : X' = 0
    · refine ⟨0, ?_⟩
      have h0 : phiHatFun (Point.some X Y h + (-Q0)) = 0 := by
        rw [hsum_eq]; simp [phiHatFun, hX']
      rw [h0] at hadd
      set A : E1.Point := phiHatFun (Point.some X Y h)
      calc A = (A + (-R0)) + R0 := (neg_add_cancel_right A R0).symm
        _ = 0 + R0 := by rw [← hadd]
        _ = R0 + (0 + 0) := by rw [zero_add, add_zero, add_zero]
    · have hmul := E2_mul_x_sq h.1 (by rw [E2_eq_iff]; norm_num : E2.Equation 864 (-112320)) hX864
      have hX'_sq : X' = (((X * (-112320) - 864 * Y) / (864 - X)) / (72 * s)) ^ 2 := by
        have h72 : 72 * s ≠ 0 := mul_ne_zero (by norm_num) hs
        have hX864_mul : X * 864 = (72 * s) ^ 2 := by rw [hX]; ring
        have h1 : (72 * s) ^ 2 * X' = ((X * (-112320) - 864 * Y) / (864 - X)) ^ 2 := by
          rw [← hX864_mul]; exact hmul
        rw [div_pow, ← h1]; field_simp [h72]
      have hs'_ne : ((X * (-112320) - 864 * Y) / (864 - X)) / (72 * s) ≠ 0 := by
        intro h0; rw [h0, zero_pow (by norm_num)] at hX'_sq; exact hX' hX'_sq
      obtain ⟨P, hP⟩ := preimage_phi (WeierstrassCurve.Affine.nonsingular_add h hnegQ0_ns
        (fun hc => hX864 hc.1)) hs'_ne hX'_sq
      refine ⟨P, ?_⟩
      have h1 : phiHatFun (Point.some X Y h + (-Q0)) = P + P := by
        rw [hsum_eq, ← hP, phiHat_comp_phi]
      rw [h1] at hadd
      set A : E1.Point := phiHatFun (Point.some X Y h)
      calc A = (A + (-R0)) + R0 := (neg_add_cancel_right A R0).symm
        _ = (P + P) + R0 := by rw [← hadd]
        _ = R0 + (P + P) := add_comm _ _

private lemma phiHat_coset (Q : E2.Point) :
    (∃ P : E1.Point, phiHatFun Q = P + P) ∨
      (∃ P : E1.Point, phiHatFun Q = R0 + (P + P)) := by
  rcases Q with _ | ⟨X, Y, h⟩
  · left; exact ⟨0, by change phiHatFun 0 = 0 + 0; simp [phiHatFun]⟩
  by_cases hX : X = 0
  · left; exact ⟨0, by simp [phiHatFun, hX]⟩
  rcases E2_x_class h.1 hX with ⟨s, hs, hsq⟩ | ⟨s, hs, hsq⟩ | ⟨s, hs, hsq⟩ | ⟨s, hs, hsq⟩
  · left
    obtain ⟨P, hP⟩ := preimage_phi h hs hsq
    exact ⟨P, by rw [← hP, phiHat_comp_phi]⟩
  · right
    exact phiHat_coset_6 h hs hsq
  · right
    rw [← phiHatFun_add_T2, E2_add_T2 h hX]
    refine phiHat_coset_6 _ (div_ne_zero (by norm_num : (576 : ℚ) ≠ 0) hs) ?_
    rw [hsq]; field_simp [hs]; ring
  · left
    rw [← phiHatFun_add_T2, E2_add_T2 h hX]
    have hns' : E2.Nonsingular (21897216 / X) (-21897216 * Y / X ^ 2) := by
      apply E2_nonsingular_of_eq; rw [E2_eq_iff]
      have heq := (E2_eq_iff X Y).mp h.1
      rw [div_pow, mul_pow, heq]; field_simp [hX]; ring
    obtain ⟨P, hP⟩ := preimage_phi hns'
      (div_ne_zero (by norm_num : (576 : ℚ) ≠ 0) hs)
      (by rw [hsq]; field_simp [hs]; ring)
    exact ⟨P, by rw [← hP, phiHat_comp_phi]⟩

private lemma exists_coset_rep (P : E1.Point) :
    ∃ R ∈ ({0, T1, R0, T1 + R0} : Finset E1.Point), ∃ Q : E1.Point, P = R + (Q + Q) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, by simp, 0, by change (0 : E1.Point) = 0 + (0 + 0); abel⟩
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := by have := (E1_eq_iff 0 y).mp h.1; nlinarith
    subst hy
    have hP : Point.some 0 0 h = T1 := rfl
    exact ⟨T1, by simp, 0, by rw [hP]; abel⟩
  rcases E1_x_class h.1 hx with ⟨r, hr, hsq⟩ | ⟨r, hr, hsq⟩
  · obtain ⟨Q, hQ⟩ := preimage_phiHat h hr hsq
    rcases phiHat_coset Q with ⟨S, hS⟩ | ⟨S, hS⟩
    · exact ⟨0, by simp, S, by rw [← hQ, hS]; abel⟩
    · exact ⟨R0, by simp, S, by rw [← hQ, hS]⟩
  · have hT1 := E1_add_T1 h hx
    have hx' : (-59375 : ℚ) / x = (25 / r) ^ 2 := by
      rw [hsq]; field_simp [hr]; ring
    have hns' : E1.Nonsingular (-59375 / x) (59375 * y / x ^ 2) := by
      apply E1_nonsingular_of_eq; rw [E1_eq_iff]
      have heq := (E1_eq_iff x y).mp h.1
      rw [div_pow, mul_pow, heq]; field_simp [hx]; ring
    obtain ⟨Q, hQ⟩ := preimage_phiHat hns' (div_ne_zero (by norm_num : (25 : ℚ) ≠ 0) hr) hx'
    have hP_eq : Point.some x y h = T1 + phiHatFun Q := by
      rw [hQ, ← hT1]
      set A : E1.Point := Point.some x y h
      calc A = A + (T1 + T1) := by rw [T1_add_T1, add_zero]
        _ = T1 + (A + T1) := by rw [← add_assoc, add_comm A T1, add_assoc, add_comm T1 A]
    rcases phiHat_coset Q with ⟨S, hS⟩ | ⟨S, hS⟩
    · exact ⟨T1, by simp, S, by rw [hP_eq, hS]⟩
    · exact ⟨T1 + R0, by simp, S, by rw [hP_eq, hS]; abel⟩

/- Section 5: Naive height descent proving Module.Finite Z E1.Point -/

private def height : E1.Point → ℕ
  | 0 => 1
  | Point.some x _ _ => max x.num.natAbs x.den

private lemma height_pos (P : E1.Point) : 1 ≤ height P := by
  rcases P with _ | ⟨x, y, _⟩
  · exact le_rfl
  · exact le_trans x.pos (le_max_right _ _)

private lemma height_neg (P : E1.Point) : height (-P) = height P := by
  rcases P with _ | ⟨x, y, _⟩
  · change height (-0) = height 0; simp [height]
  · rw [Point.neg_some]; rfl

private lemma rat_height_le_of_div {q : ℚ} {N D : ℤ} (hD : D ≠ 0)
    (hq : q = (N : ℚ) / (D : ℚ)) :
    max q.num.natAbs q.den ≤ max N.natAbs D.natAbs := by
  have hmul : q.num * D = N * (q.den : ℤ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (N : ℚ) / (D : ℚ) := (Rat.num_div_den q).trans hq
    have h2 : (q.num : ℚ) * (D : ℚ) = (N : ℚ) * (q.den : ℚ) := by
      field_simp [Nat.cast_ne_zero.mpr q.den_nz, Int.cast_ne_zero.mpr hD] at h1
      linarith
    exact_mod_cast h2
  have hnat : q.num.natAbs * D.natAbs = N.natAbs * q.den := by
    have := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul] using this
  have hden_dvd : q.den ∣ D.natAbs :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨N.natAbs, by linarith⟩
  have hden_le : q.den ≤ D.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) hden_dvd
  have hnum_le : q.num.natAbs ≤ N.natAbs := by
    rcases eq_or_ne N.natAbs 0 with hN0 | hN0
    · rw [hN0, zero_mul] at hnat
      have : q.num.natAbs = 0 := (mul_eq_zero.mp hnat).resolve_right (Int.natAbs_ne_zero.mpr hD)
      omega
    · have hdvd : q.num.natAbs ∣ N.natAbs :=
        q.reduced.dvd_of_dvd_mul_right ⟨D.natAbs, by linarith⟩
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd
  exact max_le (le_trans hnum_le (le_max_left _ _)) (le_trans hden_le (le_max_right _ _))

private lemma finite_height_le (M : ℕ) : Set.Finite {P : E1.Point | height P ≤ M} := by
  let Sx : Set ℚ := {x : ℚ | x.num.natAbs ≤ M ∧ x.den ≤ M}
  have hSx_fin : Sx.Finite := by
    let f : ℤ × ℕ → ℚ := fun p => (p.1 : ℚ) / (p.2 : ℚ)
    have hsub : Sx ⊆ f '' ((Set.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Set.Icc 0 M)) := by
      intro x hx
      refine ⟨(x.num, x.den), ⟨⟨?_, ?_⟩, ⟨Nat.zero_le _, hx.2⟩⟩, ?_⟩
      · have h1 : -(M : ℤ) ≤ x.num := (abs_le.mp (show |x.num| ≤ (M : ℤ) by
          rw [← Int.natCast_natAbs]; exact_mod_cast hx.1)).1
        exact h1
      · have h1 : x.num ≤ (M : ℤ) := (abs_le.mp (show |x.num| ≤ (M : ℤ) by
          rw [← Int.natCast_natAbs]; exact_mod_cast hx.1)).2
        exact h1
      · exact Rat.num_div_den x
    exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image f |>.subset hsub
  have hfib : ∀ x : ℚ, Set.Finite {P : E1.Point | ∃ y h, P = Point.some x y h} := by
    intro x
    by_cases hne : ∃ y, E1.Nonsingular x y
    · obtain ⟨y₀, h₀⟩ := hne
      have hsub : {P : E1.Point | ∃ y h, P = Point.some x y h} ⊆
          {Point.some x y₀ h₀, -Point.some x y₀ h₀} := by
        rintro P ⟨y, h, rfl⟩
        have e1 := (E1_eq_iff x y).mp h.1
        have e0 := (E1_eq_iff x y₀).mp h₀.1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : y ^ 2 = y₀ ^ 2) with rfl | rfl
        · left; rfl
        · right; simp only [Set.mem_singleton_iff, Point.neg_some, E1_negY]
      exact (Set.toFinite _).subset hsub
    · have hempty : {P : E1.Point | ∃ y h, P = Point.some x y h} = ∅ := by
        ext P; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨y, h, rfl⟩; exact hne ⟨y, h⟩
      rw [hempty]; exact Set.finite_empty
  have hsub : {P : E1.Point | height P ≤ M} ⊆
      ({0} : Set E1.Point) ∪ ⋃ x ∈ Sx, {P : E1.Point | ∃ y h, P = Point.some x y h} := by
    intro P hP
    rcases P with _ | ⟨x, y, h⟩
    · left; exact Set.mem_singleton _
    · right
      refine Set.mem_biUnion ?_ ⟨y, h, rfl⟩
      exact ⟨le_trans (le_max_left _ _) hP, le_trans (le_max_right _ _) hP⟩
  exact ((Set.finite_singleton 0).union (hSx_fin.biUnion fun x _ => hfib x)).subset hsub

private def K_dup : ℕ := 308784960000000000

private lemma K_dup_pos : 0 < K_dup := by dsimp only [K_dup]; norm_num

private lemma height_double_bezout (u : ℤ) (v : ℕ) (hv : 0 < v) (hcop : Nat.Coprime u.natAbs v)
    (_hg_pos : 0 < 4 * u * (v : ℤ) * (u ^ 2 + 4654 * u * (v : ℤ) - 59375 * (v : ℤ) ^ 2)) :
    let f : ℤ := (u ^ 2 + 59375 * (v : ℤ) ^ 2) ^ 2
    let g : ℤ := 4 * u * (v : ℤ) * (u ^ 2 + 4654 * u * (v : ℤ) - 59375 * (v : ℤ) ^ 2)
    Nat.gcd f.natAbs g.natAbs ≤ K_dup := by
  intro f g
  have hf_pos : 0 < f := by
    have hvz : (0 : ℤ) < (v : ℤ) := Int.natCast_pos.mpr hv
    dsimp only [f]; positivity
  let Pv : ℤ := (4 * 4654 ^ 2 + 16 * 59375) * (v : ℤ) ^ 2 - 8 * 4654 * u * (v : ℤ) - 12 * u ^ 2
  let Qv : ℤ := -2 * 4654 * 59375 * (v : ℤ) ^ 3 + 5 * 59375 * u * (v : ℤ) ^ 2 -
    4654 * u ^ 2 * (v : ℤ) + 3 * u ^ 3
  have hbez : (v : ℤ) * Pv * f + Qv * g = (K_dup : ℤ) * (v : ℤ) ^ 7 := by
    dsimp only [Pv, Qv, f, g, K_dup]; ring
  let d : ℕ := Nat.gcd f.natAbs g.natAbs
  have hd_dvd_f : (d : ℤ) ∣ f := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd_dvd_g : (d : ℤ) ∣ g := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hd_dvd_rhs : d ∣ K_dup * v ^ 7 := by
    have h1 : (d : ℤ) ∣ (K_dup : ℤ) * (v : ℤ) ^ 7 := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right hd_dvd_f _) (dvd_mul_of_dvd_right hd_dvd_g _)
    exact_mod_cast h1
  have hcop_fv : Nat.Coprime f.natAbs v := by
    rw [show v = (v : ℤ).natAbs from rfl, ← Int.isCoprime_iff_nat_coprime]
    have hcop_uv : IsCoprime u (v : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]; exact hcop
    have h1 : IsCoprime (u ^ 2 + 59375 * (v : ℤ) ^ 2) (v : ℤ) := by
      obtain ⟨a, b, hab⟩ := hcop_uv.pow_left (m := 2)
      exact ⟨a, b - a * 59375 * (v : ℤ), by linear_combination hab⟩
    exact h1.pow_left (m := 2)
  have hcop_dv7 : Nat.Coprime d (v ^ 7) :=
    (hcop_fv.coprime_dvd_left (Nat.gcd_dvd_left _ _)).pow_right 7
  exact Nat.le_of_dvd K_dup_pos (hcop_dv7.dvd_of_dvd_mul_right hd_dvd_rhs)

private lemma height_double_ge (Q : E1.Point) : height Q ^ 4 ≤ K_dup * height (Q + Q) := by
  rcases Q with _ | ⟨x, y, h⟩
  · change height 0 ^ 4 ≤ K_dup * height (0 + 0)
    rw [add_zero]; change 1 ^ 4 ≤ K_dup * 1; have := K_dup_pos; omega
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := by have := (E1_eq_iff 0 y).mp h.1; nlinarith
    subst hy
    have hQ : Point.some 0 0 h = T1 := rfl
    rw [hQ, T1_add_T1]
    have h1 : height T1 = 1 := by simp [height, T1]
    rw [h1]; change 1 ^ 4 ≤ K_dup * 1; have := K_dup_pos; omega
  have hy : y ≠ 0 := E1_Y_ne_zero_of_X_ne h.1 hx
  have hne : ¬ (x = x ∧ y = E1.negY x y) := by
    rw [E1_negY]; rintro ⟨_, h0⟩; apply hy; linarith
  set x2 := E1.addX x x (E1.slope x x y y)
  set y2 := E1.addY x x y (E1.slope x x y y)
  have hadd_eq : Point.some x y h + Point.some x y h =
      Point.some x2 y2 (WeierstrassCurve.Affine.nonsingular_add h h hne) :=
    Point.add_some hne
  rw [hadd_eq]
  have hx2_sq := E1_double_x_sq h.1 hy
  let u : ℤ := x.num
  let v : ℕ := x.den
  have hv_pos : 0 < v := x.pos
  have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
  let f : ℤ := (u ^ 2 + 59375 * (v : ℤ) ^ 2) ^ 2
  let g : ℤ := 4 * u * (v : ℤ) * (u ^ 2 + 4654 * u * (v : ℤ) - 59375 * (v : ℤ) ^ 2)
  have hf_pos : 0 < f := by dsimp only [f]; positivity
  have hq_g : (g : ℚ) = 4 * y ^ 2 * (v : ℚ) ^ 4 := by
    have heq := (E1_eq_iff x y).mp h.1
    have hx_eq : x = (u : ℚ) / (v : ℚ) := (Rat.num_div_den x).symm
    rw [hx_eq] at heq
    have h1 : y ^ 2 * (v : ℚ) ^ 3 = (u : ℚ) ^ 3 + 4654 * (u : ℚ) ^ 2 * (v : ℚ) -
        59375 * (u : ℚ) * (v : ℚ) ^ 2 := by
      field_simp [hv0] at heq; linarith
    dsimp only [g]; push_cast
    linear_combination -4 * (v : ℚ) * h1
  have hg_pos : 0 < g := by
    have hq_pos : (0 : ℚ) < (g : ℚ) := by rw [hq_g]; positivity
    exact_mod_cast hq_pos
  have hx2_eq : x2 = (f : ℚ) / (g : ℚ) := by
    change E1.addX x x (E1.slope x x y y) = (f : ℚ) / (g : ℚ)
    rw [hx2_sq, hq_g]
    have hx_eq : x = (u : ℚ) / (v : ℚ) := (Rat.num_div_den x).symm
    rw [hx_eq]; dsimp only [f]; push_cast
    field_simp [hv0, hy]
    norm_num
  let d : ℕ := Nat.gcd f.natAbs g.natAbs
  have hd_le_K : d ≤ K_dup := height_double_bezout u v hv_pos x.reduced hg_pos
  have hmul_x2 : x2.num.natAbs * g.natAbs = f.natAbs * x2.den := by
    have h1 : (x2.num : ℚ) / (x2.den : ℚ) = (f : ℚ) / (g : ℚ) := (Rat.num_div_den x2).trans hx2_eq
    have h2 : (x2.num : ℚ) * (g : ℚ) = (f : ℚ) * (x2.den : ℚ) := by
      field_simp [Nat.cast_ne_zero.mpr x2.den_nz, Int.cast_ne_zero.mpr hg_pos.ne'] at h1
      linarith
    have h3 : x2.num * g = f * (x2.den : ℤ) := by exact_mod_cast h2
    have h4 := congrArg Int.natAbs h3
    simpa [Int.natAbs_mul] using h4
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hf_pos.ne')
  have hcop_fg : Nat.Coprime (f.natAbs / d) (g.natAbs / d) :=
    Nat.coprime_div_gcd_div_gcd hd_pos
  have hmul_div : x2.num.natAbs * (g.natAbs / d) = (f.natAbs / d) * x2.den := by
    apply mul_left_cancel₀ hd_pos.ne'
    calc d * (x2.num.natAbs * (g.natAbs / d))
        = x2.num.natAbs * (d * (g.natAbs / d)) := by ring
      _ = x2.num.natAbs * g.natAbs := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      _ = f.natAbs * x2.den := hmul_x2
      _ = (d * (f.natAbs / d)) * x2.den := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      _ = d * ((f.natAbs / d) * x2.den) := by ring
  have hfd_dvd : (f.natAbs / d) ∣ x2.num.natAbs :=
    hcop_fg.dvd_of_dvd_mul_right ⟨x2.den, by linarith⟩
  have hx2_num_pos : 0 < x2.num.natAbs := by
    have h1 : 0 < f.natAbs * x2.den := Nat.mul_pos (Int.natAbs_pos.mpr hf_pos.ne') x2.pos
    rw [← hmul_x2] at h1
    exact Nat.pos_of_mul_pos_right h1
  have hfd_le : f.natAbs / d ≤ x2.num.natAbs := Nat.le_of_dvd hx2_num_pos hfd_dvd
  have hf_le : f.natAbs ≤ K_dup * height (Point.some x2 y2 (WeierstrassCurve.Affine.nonsingular_add h h hne)) := by
    calc f.natAbs = d * (f.natAbs / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ ≤ K_dup * x2.num.natAbs := Nat.mul_le_mul hd_le_K hfd_le
      _ ≤ K_dup * max x2.num.natAbs x2.den := Nat.mul_le_mul_left _ (le_max_left _ _)
  have hH4_le_f : (max u.natAbs v) ^ 4 ≤ f.natAbs := by
    have hf_val : f.natAbs = (u.natAbs ^ 2 + 59375 * v ^ 2) ^ 2 := by
      have h1 : (f.natAbs : ℤ) = f := Int.natAbs_of_nonneg hf_pos.le
      have h2 : (u.natAbs : ℤ) ^ 2 = u ^ 2 := Int.natAbs_sq u
      have h3 : ((u.natAbs ^ 2 + 59375 * v ^ 2) ^ 2 : ℕ) = f.natAbs := by
        zify; rw [abs_of_nonneg hf_pos.le, sq_abs]
      exact h3.symm
    rw [hf_val]
    rcases le_total u.natAbs v with hle | hle
    · rw [max_eq_right hle]
      have h1 : v ^ 2 ≤ u.natAbs ^ 2 + 59375 * v ^ 2 := by nlinarith
      calc v ^ 4 = (v ^ 2) ^ 2 := by ring
        _ ≤ (u.natAbs ^ 2 + 59375 * v ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    · rw [max_eq_left hle]
      have h1 : u.natAbs ^ 2 ≤ u.natAbs ^ 2 + 59375 * v ^ 2 := by nlinarith
      calc u.natAbs ^ 4 = (u.natAbs ^ 2) ^ 2 := by ring
        _ ≤ (u.natAbs ^ 2 + 59375 * v ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
  exact le_trans hH4_le_f hf_le

private lemma height_add_le (R : E1.Point) :
    ∃ K : ℕ, 0 < K ∧ ∀ P : E1.Point, height (P + R) ≤ K * height P ^ 2 := by
  rcases R with _ | ⟨x₀, y₀, h₀⟩
  · refine ⟨1, one_pos, fun P => ?_⟩
    change height (P + 0) ≤ 1 * height P ^ 2
    rw [add_zero, one_mul]
    exact le_self_pow₀ (height_pos P) (by norm_num)
  have heq₀ : y₀ ^ 2 = x₀ ^ 3 + (4654 : ℤ) * x₀ ^ 2 + (-59375 : ℤ) * x₀ := by
    have h₀' := (E1_eq_iff x₀ y₀).mp h₀.1; push_cast; linarith
  obtain ⟨a, c, e₀, he₀_pos, _, hx₀_eq, hy₀_eq, _⟩ := rat_coords_of_eq heq₀
  let C_D : ℕ := (e₀ ^ 2 + a.natAbs) ^ 2
  let C_N : ℕ := (a.natAbs + 59375 * e₀ ^ 2) * (e₀ ^ 2 + a.natAbs) +
    9308 * a.natAbs * e₀ ^ 2 + 508 * c.natAbs * e₀
  let K : ℕ := max (height (Point.some x₀ y₀ h₀ + Point.some x₀ y₀ h₀))
    (max (height (Point.some x₀ y₀ h₀)) (max 1 (max C_D C_N)))
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨K, hK_pos, fun P => ?_⟩
  rcases P with _ | ⟨x, y, h⟩
  · change height (0 + Point.some x₀ y₀ h₀) ≤ K * height 0 ^ 2
    rw [zero_add]
    have h1 : height (Point.some x₀ y₀ h₀) ≤ K :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    simpa [height] using h1
  by_cases hxeq : x = x₀
  · subst hxeq
    have e1 := (E1_eq_iff x y).mp h.1
    have e0 := (E1_eq_iff x y₀).mp h₀.1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : y ^ 2 = y₀ ^ 2) with rfl | hyn
    · have h1 : height (Point.some x y h + Point.some x y h₀) ≤ K := le_max_left _ _
      have hH : 1 ≤ height (Point.some x y h) ^ 2 := one_le_pow₀ (height_pos _)
      calc height (Point.some x y h + Point.some x y h₀) ≤ K := h1
        _ = K * 1 := (mul_one K).symm
        _ ≤ K * height (Point.some x y h) ^ 2 := Nat.mul_le_mul_left K hH
    · have hneg : Point.some x y h = -Point.some x y₀ h₀ := by
        rw [Point.neg_some, Point.some.injEq, E1_negY]; exact ⟨rfl, hyn⟩
      rw [hneg, neg_add_cancel]
      have hH : 1 ≤ height (-Point.some x y₀ h₀) ^ 2 := one_le_pow₀ (height_pos _)
      have : 1 ≤ K * height (-Point.some x y₀ h₀) ^ 2 := Nat.mul_pos hK_pos hH
      simpa [height] using this
  · rw [Point.add_of_X_ne hxeq]
    have heq : y ^ 2 = x ^ 3 + (4654 : ℤ) * x ^ 2 + (-59375 : ℤ) * x := by
      have h' := (E1_eq_iff x y).mp h.1; push_cast; linarith
    obtain ⟨u, w, e, he_pos, hcop, hx_eq, hy_eq, hw_eq⟩ := rat_coords_of_eq heq
    have hcop_e2 : Nat.Coprime u.natAbs (e ^ 2) := hcop.pow_right 2
    have hH_eq : height (Point.some x y h) = max u.natAbs (e ^ 2) := by
      have hmul : x.num * ((e ^ 2 : ℕ) : ℤ) = u * (x.den : ℤ) := by
        have h1 : (x.num : ℚ) / (x.den : ℚ) = (u : ℚ) / ((e ^ 2 : ℕ) : ℚ) := by
          rw [Rat.num_div_den, hx_eq]; push_cast; rfl
        have h2 : (x.num : ℚ) * ((e ^ 2 : ℕ) : ℚ) = (u : ℚ) * (x.den : ℚ) := by
          field_simp [Nat.cast_ne_zero.mpr x.den_nz,
            Nat.cast_ne_zero.mpr (pow_ne_zero 2 he_pos.ne')] at h1
          linarith
        exact_mod_cast h2
      have hnat : x.num.natAbs * (e ^ 2) = u.natAbs * x.den := by
        have := congrArg Int.natAbs hmul
        simpa [Int.natAbs_mul] using this
      have hden : x.den = e ^ 2 := by
        have hd1 : x.den ∣ e ^ 2 := x.reduced.symm.dvd_of_dvd_mul_left ⟨u.natAbs, by linarith⟩
        have hd2 : e ^ 2 ∣ x.den := hcop_e2.symm.dvd_of_dvd_mul_left ⟨x.num.natAbs, by linarith⟩
        exact Nat.dvd_antisymm hd1 hd2
      have hnum : x.num = u := by
        rw [hden] at hmul
        exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr (pow_ne_zero 2 he_pos.ne')) hmul
      simp [height, hnum, hden]
    set H : ℕ := height (Point.some x y h)
    have hu_le : u.natAbs ≤ H := hH_eq ▸ le_max_left _ _
    have he2_le : e ^ 2 ≤ H := hH_eq ▸ le_max_right _ _
    have hwe_le : (w * (e : ℤ)).natAbs ≤ 254 * H ^ 2 := by
      have hsq : (w * (e : ℤ)).natAbs ^ 2 ≤ (254 * H ^ 2) ^ 2 := by
        have h1 : ((w * (e : ℤ)).natAbs : ℤ) ^ 2 =
            u * (u ^ 2 + 4654 * u * (e : ℤ) ^ 2 - 59375 * (e : ℤ) ^ 4) * (e : ℤ) ^ 2 := by
          rw [Int.natAbs_sq]; linear_combination (e : ℤ) ^ 2 * hw_eq
        have h2 : ((w * (e : ℤ)).natAbs : ℤ) ^ 2 ≤
            (H : ℤ) * ((H : ℤ) ^ 2 + 4654 * (H : ℤ) ^ 2 + 59375 * (H : ℤ) ^ 2) * (H : ℤ) := by
          rw [h1]
          have htri : |u ^ 2 + 4654 * u * (e : ℤ) ^ 2 - 59375 * (e : ℤ) ^ 4| ≤
              (H : ℤ) ^ 2 + 4654 * (H : ℤ) ^ 2 + 59375 * (H : ℤ) ^ 2 := by
            have habs_u : |u| ≤ (H : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hu_le
            have habs_e2 : (e : ℤ) ^ 2 ≤ (H : ℤ) := by exact_mod_cast he2_le
            have hu2 : |u ^ 2| ≤ (H : ℤ) ^ 2 := by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) habs_u 2
            have hue : |4654 * u * (e : ℤ) ^ 2| ≤ 4654 * (H : ℤ) ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4654),
                abs_of_nonneg (sq_nonneg (e : ℤ))]
              nlinarith [abs_nonneg u]
            have he4 : |59375 * (e : ℤ) ^ 4| ≤ 59375 * (H : ℤ) ^ 2 := by
              rw [abs_of_nonneg (by positivity)]
              nlinarith [sq_nonneg (e : ℤ)]
            calc |u ^ 2 + 4654 * u * (e : ℤ) ^ 2 - 59375 * (e : ℤ) ^ 4|
                ≤ |u ^ 2 + 4654 * u * (e : ℤ) ^ 2| + |59375 * (e : ℤ) ^ 4| := abs_sub _ _
              _ ≤ |u ^ 2| + |4654 * u * (e : ℤ) ^ 2| + |59375 * (e : ℤ) ^ 4| := by
                  linarith [abs_add_le (u ^ 2) (4654 * u * (e : ℤ) ^ 2)]
              _ ≤ _ := by linarith
          have habs_prod : |u * (u ^ 2 + 4654 * u * (e : ℤ) ^ 2 - 59375 * (e : ℤ) ^ 4) * (e : ℤ) ^ 2| ≤
              (H : ℤ) * ((H : ℤ) ^ 2 + 4654 * (H : ℤ) ^ 2 + 59375 * (H : ℤ) ^ 2) * (H : ℤ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (e : ℤ))]
            have habs_u : |u| ≤ (H : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hu_le
            have habs_e2 : (e : ℤ) ^ 2 ≤ (H : ℤ) := by exact_mod_cast he2_le
            have h1' : |u| * |u ^ 2 + 4654 * u * (e : ℤ) ^ 2 - 59375 * (e : ℤ) ^ 4| ≤
                (H : ℤ) * ((H : ℤ) ^ 2 + 4654 * (H : ℤ) ^ 2 + 59375 * (H : ℤ) ^ 2) :=
              mul_le_mul habs_u htri (abs_nonneg _) (Nat.cast_nonneg _)
            exact mul_le_mul h1' habs_e2 (sq_nonneg (e : ℤ)) (by positivity)
          exact le_trans (le_abs_self _) habs_prod
        have h3 : ((w * (e : ℤ)).natAbs : ℤ) ^ 2 ≤ ((254 * H ^ 2 : ℕ) : ℤ) ^ 2 := by
          push_cast at h2 ⊢; nlinarith [sq_nonneg (H : ℤ)]
        exact_mod_cast h3
      exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
    let D : ℤ := ((e₀ : ℤ) ^ 2 * u - a * (e : ℤ) ^ 2) ^ 2
    let N : ℤ := (a * u - 59375 * (e₀ : ℤ) ^ 2 * (e : ℤ) ^ 2) * ((e₀ : ℤ) ^ 2 * u + a * (e : ℤ) ^ 2) +
      9308 * a * (e₀ : ℤ) ^ 2 * u * (e : ℤ) ^ 2 - 2 * c * (e₀ : ℤ) * (w * (e : ℤ))
    have hD_ne : D ≠ 0 := by
      intro hD0
      have h1 : (e₀ : ℤ) ^ 2 * u = a * (e : ℤ) ^ 2 :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hD0)
      apply hxeq
      rw [hx_eq, hx₀_eq]
      have he0 : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
      have he₀0 : (e₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he₀_pos.ne'
      field_simp [he0, he₀0]
      have h1q : ((e₀ : ℤ) ^ 2 * u : ℚ) = (a * (e : ℤ) ^ 2 : ℚ) := by exact_mod_cast h1
      push_cast at h1q; linear_combination h1q
    have hx_add_eq : E1.addX x x₀ (E1.slope x x₀ y y₀) = (N : ℚ) / (D : ℚ) := by
      simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, if_neg hxeq]
      simp only [E1, W1, zero_mul, add_zero]
      have hclean : ((y - y₀) / (x - x₀)) ^ 2 - 4654 - x - x₀ =
          ((x * x₀ - 59375) * (x + x₀) + 9308 * x * x₀ - 2 * y * y₀) / (x - x₀) ^ 2 := by
        have hsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hxeq
        have e1 := (E1_eq_iff x y).mp h.1
        have e0 := (E1_eq_iff x₀ y₀).mp h₀.1
        field_simp [hsub]
        linear_combination e1 + e0
      rw [hclean, hx_eq, hy_eq, hx₀_eq, hy₀_eq]
      have he0 : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
      have he₀0 : (e₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he₀_pos.ne'
      have hD0 : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
      have hsub : (u : ℚ) / (e : ℚ) ^ 2 - (a : ℚ) / (e₀ : ℚ) ^ 2 ≠ 0 := by
        rw [← hx_eq, ← hx₀_eq]; exact sub_ne_zero.mpr hxeq
      dsimp only [N, D]; push_cast
      field_simp [he0, he₀0, hD0, hsub]
    have hD_le : D.natAbs ≤ C_D * H ^ 2 := by
      have h1 : ((e₀ : ℤ) ^ 2 * u - a * (e : ℤ) ^ 2).natAbs ≤ (e₀ ^ 2 + a.natAbs) * H := by
        have htri := Int.natAbs_sub_le ((e₀ : ℤ) ^ 2 * u) (a * (e : ℤ) ^ 2)
        have hleft : ((e₀ : ℤ) ^ 2 * u).natAbs ≤ e₀ ^ 2 * H := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ hu_le
        have hright : (a * (e : ℤ) ^ 2).natAbs ≤ a.natAbs * H := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ he2_le
        calc ((e₀ : ℤ) ^ 2 * u - a * (e : ℤ) ^ 2).natAbs
            ≤ ((e₀ : ℤ) ^ 2 * u).natAbs + (a * (e : ℤ) ^ 2).natAbs := htri
          _ ≤ e₀ ^ 2 * H + a.natAbs * H := Nat.add_le_add hleft hright
          _ = (e₀ ^ 2 + a.natAbs) * H := by ring
      calc D.natAbs = ((e₀ : ℤ) ^ 2 * u - a * (e : ℤ) ^ 2).natAbs ^ 2 := Int.natAbs_pow _ 2
        _ ≤ ((e₀ ^ 2 + a.natAbs) * H) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = C_D * H ^ 2 := by dsimp only [C_D]; ring
    have hN_le : N.natAbs ≤ C_N * H ^ 2 := by
      have ht1a : (a * u - 59375 * (e₀ : ℤ) ^ 2 * (e : ℤ) ^ 2).natAbs ≤ (a.natAbs + 59375 * e₀ ^ 2) * H := by
        have h1 : (a * u).natAbs ≤ a.natAbs * H := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hu_le
        have h2 : (59375 * (e₀ : ℤ) ^ 2 * (e : ℤ) ^ 2).natAbs ≤ 59375 * e₀ ^ 2 * H := by
          have heq_abs : (59375 * (e₀ : ℤ) ^ 2 * (e : ℤ) ^ 2).natAbs = 59375 * e₀ ^ 2 * e ^ 2 := by
            simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
            have : (59375 : ℤ).natAbs = 59375 := by decide
            rw [this]
          rw [heq_abs]
          exact Nat.mul_le_mul_left (59375 * e₀ ^ 2) he2_le
        calc _ ≤ (a * u).natAbs + (59375 * (e₀ : ℤ) ^ 2 * (e : ℤ) ^ 2).natAbs := Int.natAbs_sub_le _ _
          _ ≤ a.natAbs * H + 59375 * e₀ ^ 2 * H := Nat.add_le_add h1 h2
          _ = (a.natAbs + 59375 * e₀ ^ 2) * H := by ring
      have ht1b : ((e₀ : ℤ) ^ 2 * u + a * (e : ℤ) ^ 2).natAbs ≤ (e₀ ^ 2 + a.natAbs) * H := by
        have h1 : ((e₀ : ℤ) ^ 2 * u).natAbs ≤ e₀ ^ 2 * H := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ hu_le
        have h2 : (a * (e : ℤ) ^ 2).natAbs ≤ a.natAbs * H := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ he2_le
        calc _ ≤ ((e₀ : ℤ) ^ 2 * u).natAbs + (a * (e : ℤ) ^ 2).natAbs := Int.natAbs_add_le _ _
          _ ≤ e₀ ^ 2 * H + a.natAbs * H := Nat.add_le_add h1 h2
          _ = (e₀ ^ 2 + a.natAbs) * H := by ring
      have ht2 : (9308 * a * (e₀ : ℤ) ^ 2 * u * (e : ℤ) ^ 2).natAbs ≤ 9308 * a.natAbs * e₀ ^ 2 * H ^ 2 := by
        have : (9308 * a * (e₀ : ℤ) ^ 2 * u * (e : ℤ) ^ 2).natAbs =
            9308 * a.natAbs * e₀ ^ 2 * (u.natAbs * e ^ 2) := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have : (9308 : ℤ).natAbs = 9308 := by decide
          rw [this]; ring
        rw [this]
        have hprod : u.natAbs * e ^ 2 ≤ H ^ 2 := by
          have : H ^ 2 = H * H := by ring
          rw [this]; exact Nat.mul_le_mul hu_le he2_le
        exact Nat.mul_le_mul_left _ hprod
      have ht3 : (2 * c * (e₀ : ℤ) * (w * (e : ℤ))).natAbs ≤ 508 * c.natAbs * e₀ * H ^ 2 := by
        have : (2 * c * (e₀ : ℤ) * (w * (e : ℤ))).natAbs = 2 * c.natAbs * e₀ * (w * (e : ℤ)).natAbs := by
          simp only [Int.natAbs_mul, Int.natAbs_natCast]
          have : (2 : ℤ).natAbs = 2 := by decide
          rw [this]
        rw [this]
        calc 2 * c.natAbs * e₀ * (w * (e : ℤ)).natAbs
            ≤ 2 * c.natAbs * e₀ * (254 * H ^ 2) := Nat.mul_le_mul_left _ hwe_le
          _ = 508 * c.natAbs * e₀ * H ^ 2 := by ring
      dsimp only [N]
      calc _ ≤ ((a * u - 59375 * (e₀ : ℤ) ^ 2 * (e : ℤ) ^ 2) * ((e₀ : ℤ) ^ 2 * u + a * (e : ℤ) ^ 2) +
              9308 * a * (e₀ : ℤ) ^ 2 * u * (e : ℤ) ^ 2).natAbs +
              (2 * c * (e₀ : ℤ) * (w * (e : ℤ))).natAbs := Int.natAbs_sub_le _ _
        _ ≤ ((a * u - 59375 * (e₀ : ℤ) ^ 2 * (e : ℤ) ^ 2) * ((e₀ : ℤ) ^ 2 * u + a * (e : ℤ) ^ 2)).natAbs +
              (9308 * a * (e₀ : ℤ) ^ 2 * u * (e : ℤ) ^ 2).natAbs +
              (2 * c * (e₀ : ℤ) * (w * (e : ℤ))).natAbs :=
            Nat.add_le_add_right (Int.natAbs_add_le _ _) _
        _ ≤ ((a.natAbs + 59375 * e₀ ^ 2) * H) * ((e₀ ^ 2 + a.natAbs) * H) +
              9308 * a.natAbs * e₀ ^ 2 * H ^ 2 + 508 * c.natAbs * e₀ * H ^ 2 := by
            rw [Int.natAbs_mul]
            exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ht1a ht1b) ht2) ht3
        _ = C_N * H ^ 2 := by dsimp only [C_N]; ring
    have hmax : max N.natAbs D.natAbs ≤ K * H ^ 2 := by
      have hCN_le : C_N ≤ K :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hCD_le : C_D ≤ K :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))
      exact max_le (le_trans hN_le (Nat.mul_le_mul_right _ hCN_le))
        (le_trans hD_le (Nat.mul_le_mul_right _ hCD_le))
    exact le_trans (rat_height_le_of_div hD_ne hx_add_eq) hmax

private lemma E1_finite : Module.Finite ℤ E1.Point := by
  let reps : Finset E1.Point := {0, T1, R0, T1 + R0}
  have hK : ∀ R ∈ reps, ∃ K : ℕ, 0 < K ∧ ∀ P : E1.Point, height (P + (-R)) ≤ K * height P ^ 2 :=
    fun R _ => height_add_le (-R)
  choose Kf hKf_pos hKf_le using hK
  let Kmax : ℕ := reps.attach.sup (fun r => Kf r.1 r.2)
  let M : ℕ := max 1 (K_dup * Kmax)
  have hS_fin : Set.Finite {P : E1.Point | height P ≤ M} := finite_height_le M
  let S : Finset E1.Point := hS_fin.toFinset ∪ reps
  rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
  -- Prove Submodule.span Z (S : Set E1.Point) = top by strong induction on height P
  have hspan : Submodule.span ℤ (S : Set E1.Point) = ⊤ := by
    rw [eq_top_iff]
    intro P _
    suffices ∀ n : ℕ, ∀ P : E1.Point, height P ≤ n → P ∈ Submodule.span ℤ (S : Set E1.Point) from
      this (height P) P le_rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro P hPn
      by_cases hM : height P ≤ M
      · exact Submodule.subset_span (by simp [S, hM])
      · push Not at hM
        obtain ⟨R, hR_mem, Q, hP_eq⟩ := exists_coset_rep P
        have h2Q : Q + Q = P + (-R) := by rw [hP_eq]; abel
        have hK_le : Kf R hR_mem ≤ Kmax :=
          Finset.le_sup (f := fun r : {x // x ∈ reps} => Kf r.1 r.2) (Finset.mem_attach _ ⟨R, hR_mem⟩)
        have hQ4 : height Q ^ 4 ≤ M * height P ^ 2 := by
          calc height Q ^ 4 ≤ K_dup * height (Q + Q) := height_double_ge Q
            _ = K_dup * height (P + (-R)) := by rw [h2Q]
            _ ≤ K_dup * (Kf R hR_mem * height P ^ 2) := Nat.mul_le_mul_left _ (hKf_le R hR_mem P)
            _ = (K_dup * Kf R hR_mem) * height P ^ 2 := by ring
            _ ≤ (K_dup * Kmax) * height P ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK_le)
            _ ≤ M * height P ^ 2 := Nat.mul_le_mul_right _ (le_max_right _ _)
        have hQ_lt : height Q < height P := by
          by_contra hge
          push Not at hge
          have h1 : height P ^ 4 ≤ height Q ^ 4 := Nat.pow_le_pow_left hge 4
          have h2 : height P ^ 4 ≤ M * height P ^ 2 := le_trans h1 hQ4
          have h3 : height P ^ 2 * height P ^ 2 ≤ M * height P ^ 2 := by
            simpa [show height P ^ 4 = height P ^ 2 * height P ^ 2 by ring] using h2
          have hP2_pos : 0 < height P ^ 2 := pow_pos (height_pos P) 2
          have h4 : height P ^ 2 ≤ M := Nat.le_of_mul_le_mul_right h3 hP2_pos
          have h5 : height P ≤ height P ^ 2 := le_self_pow₀ (height_pos P) (by norm_num)
          omega
        have hQ_mem : Q ∈ Submodule.span ℤ (S : Set E1.Point) :=
          ih (height Q) (lt_of_lt_of_le hQ_lt hPn) Q le_rfl
        have hR_span : R ∈ Submodule.span ℤ (S : Set E1.Point) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ hR_mem))
        rw [hP_eq]
        exact Submodule.add_mem _ hR_span (Submodule.add_mem _ hQ_mem hQ_mem)
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨S.card, fun i => (e i).1, ?_⟩
  have hrange : Set.range (fun i : Fin S.card => (e i).1) = (S : Set E1.Point) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  rw [hrange, hspan]

/- Section 6: Final rank = 1 squeeze and main theorem -/

private lemma finrank_E1_le_one : Module.finrank ℤ E1.Point ≤ 1 := by
  have : Module.Finite ℤ E1.Point := E1_finite
  let tor : Submodule ℤ E1.Point := (AddCommGroup.torsion E1.Point).toIntSubmodule
  let Q := E1.Point ⧸ tor
  have : Module.Finite ℤ Q := Module.Finite.quotient ℤ tor
  have : Module.IsTorsionFree ℤ Q := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr ?_
    intro a q hq
    rcases Submodule.Quotient.mk_surjective tor q with ⟨P, rfl⟩
    by_cases ha : a = 0
    · left; exact ha
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
      change a • P ∈ AddCommGroup.torsion E1.Point at hq
      rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hq
      obtain ⟨n, hn_pos, hn_eq⟩ := hq
      rw [Submodule.Quotient.mk_eq_zero]
      change P ∈ AddCommGroup.torsion E1.Point
      rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
      refine ⟨n * a.natAbs, Nat.mul_pos hn_pos (Int.natAbs_pos.mpr ha), ?_⟩
      have hza : (n : ℤ) • (a • P) = 0 := by simpa using hn_eq
      rw [smul_smul] at hza
      rcases le_total 0 a with hpos | hneg
      · have h1 : ((n * a.natAbs : ℕ) : ℤ) • P = 0 := by
          rw [Nat.cast_mul, Int.natAbs_of_nonneg hpos]; exact hza
        rwa [← natCast_zsmul]
      · have h1 : -(((n * a.natAbs : ℕ) : ℤ) • P) = 0 := by
          rw [← neg_zsmul, Nat.cast_mul, Int.ofNat_natAbs_of_nonpos hneg]
          have h2 : -((n : ℤ) * -a) = (n : ℤ) * a := by ring
          rwa [h2]
        have h2 : ((n * a.natAbs : ℕ) : ℤ) • P = 0 := neg_eq_zero.mp h1
        rwa [← natCast_zsmul]
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  set r : ℕ := Module.finrank ℤ Q
  have hr_eq : r = Module.finrank ℤ E1.Point := finrank_quotient_torsion_eq
  let b : Module.Basis (Fin r) ℤ Q := Module.finBasis ℤ Q
  let qmap : E1.Point →ₗ[ℤ] Q := Submodule.mkQ tor
  let mod2 : (Fin r →₀ ℤ) →+ (Fin r → ZMod 2) :=
    { toFun := fun f i => (f i : ZMod 2)
      map_zero' := by ext i; simp
      map_add' := fun f g => by ext i; simp }
  let π : E1.Point →+ (Fin r → ZMod 2) :=
    mod2.comp ((b.repr.toLinearMap.comp qmap).toAddMonoidHom)
  let Ψ : E1.Point →+ ZMod 2 × (Fin r → ZMod 2) :=
    { toFun := fun P => (alpha1 P, π P)
      map_zero' := by ext <;> simp
      map_add' := fun P₁ P₂ => by ext <;> simp }
  have hπ_T1 : π T1 = 0 := by
    have hT1_tor : T1 ∈ tor := by
      change T1 ∈ AddCommGroup.torsion E1.Point
      rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
      exact ⟨2, by norm_num, by simpa [two_nsmul] using T1_add_T1⟩
    have hq0 : qmap T1 = 0 := (Submodule.Quotient.mk_eq_zero tor).mpr hT1_tor
    simp [π, hq0]
  have hπ_surj : Function.Surjective π := by
    intro v
    let zvec : Fin r → ℤ := fun i => ((v i).val : ℤ)
    obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective tor
      (b.repr.symm (Finsupp.equivFunOnFinite.symm zvec))
    refine ⟨P, ?_⟩
    ext i
    have hqP : qmap P = b.repr.symm (Finsupp.equivFunOnFinite.symm zvec) := hP
    change (b.repr (qmap P) i : ZMod 2) = v i
    rw [hqP, LinearEquiv.apply_symm_apply]
    simp [zvec]
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨a, v⟩
    obtain ⟨P, hP⟩ := hπ_surj v
    by_cases ha : alpha1 P = a
    · refine ⟨P, Prod.ext ha hP⟩
    · refine ⟨P + T1, Prod.ext ?_ ?_⟩
      · change alpha1 (P + T1) = a
        rw [map_add, alpha1_T1]
        have h2 : ∀ x y : ZMod 2, x ≠ y → x + 1 = y := by decide
        exact h2 (alpha1 P) a ha
      · change π (P + T1) = v
        rw [map_add, hP, hπ_T1, add_zero]
  have hΨ_double : ∀ P : E1.Point, Ψ (P + P) = 0 := by
    intro P
    rw [map_add]
    ext
    · have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
      exact h2 _
    · have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
      exact h2 _
  let reps : Finset E1.Point := {0, T1, R0, T1 + R0}
  have hsub : (Finset.univ : Finset (ZMod 2 × (Fin r → ZMod 2))) ⊆ reps.image Ψ := by
    intro y _
    obtain ⟨P, rfl⟩ := hΨ_surj y
    obtain ⟨R, hR, S, hP_eq⟩ := exists_coset_rep P
    rw [Finset.mem_image]
    refine ⟨R, hR, ?_⟩
    rw [hP_eq, map_add, hΨ_double S, add_zero]
  have hcard : Fintype.card (ZMod 2 × (Fin r → ZMod 2)) ≤ reps.card :=
    le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hreps_le : reps.card ≤ 4 := by
    have h1 := Finset.card_insert_le (0 : E1.Point) ({T1, R0, T1 + R0} : Finset E1.Point)
    have h2 := Finset.card_insert_le T1 ({R0, T1 + R0} : Finset E1.Point)
    have h3 := Finset.card_insert_le R0 ({T1 + R0} : Finset E1.Point)
    have h4 : ({T1 + R0} : Finset E1.Point).card = 1 := Finset.card_singleton _
    change (insert (0 : E1.Point) ({T1, R0, T1 + R0} : Finset E1.Point)).card ≤ 4
    omega
  have hcard_eq : Fintype.card (ZMod 2 × (Fin r → ZMod 2)) = 2 * 2 ^ r := by
    simp [Fintype.card_prod, Fintype.card_pi, ZMod.card]
  rw [hcard_eq] at hcard
  have h2r : 2 ^ r ≤ 2 := by omega
  have hr_le : r ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hgt
    omega
  omega

private lemma finrank_E1_eq_one : Module.finrank ℤ E1.Point = 1 := by
  have : Module.Finite ℤ E1.Point := E1_finite
  exact le_antisymm finrank_E1_le_one one_le_finrank_E1

end MO123126R1H1Proof

theorem OMA.solution : OMA.R_mo_123126_R1.H1 := by
  refine ⟨MO123126R1H1Proof.d0, by norm_num [MO123126R1H1Proof.d0],
    MO123126R1H1Proof.E_d0_isElliptic, ?_⟩
  rw [MO123126R1H1Proof.isoE0E1.toIntLinearEquiv.finrank_eq]
  exact MO123126R1H1Proof.finrank_E1_eq_one


