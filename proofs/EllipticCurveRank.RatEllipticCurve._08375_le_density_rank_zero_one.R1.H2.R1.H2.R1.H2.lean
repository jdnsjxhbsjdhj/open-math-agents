import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R1.H2.R1.H2`:
rational elliptic curves with a nontrivial rational 5-torsion point have asymptotic density 0
when ordered by naive height.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H2

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Finset Filter
open scoped BigOperators Classical Topology

/- Part 1: Division polynomials and algebraic identities -/

def psi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

def psi4f {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 - 4 * a * b * x - a ^ 3 - 8 * b ^ 2

def psi5 {R : Type*} [CommRing R] (a b x : R) : R :=
  5 * x ^ 12 + 62 * a * x ^ 10 + 380 * b * x ^ 9 - 105 * a ^ 2 * x ^ 8 + 240 * a * b * x ^ 7 +
    (-300 * a ^ 3 - 240 * b ^ 2) * x ^ 6 - 696 * a ^ 2 * b * x ^ 5 +
    (-125 * a ^ 4 - 1920 * a * b ^ 2) * x ^ 4 + (-80 * a ^ 3 * b - 1600 * b ^ 3) * x ^ 3 +
    (-50 * a ^ 5 - 240 * a ^ 2 * b ^ 2) * x ^ 2 + (-100 * a ^ 4 * b - 640 * a * b ^ 3) * x +
    (a ^ 6 - 32 * a ^ 3 * b ^ 2 - 256 * b ^ 4)

lemma double_x_sub_x_num {R : Type*} [CommRing R] (a b x : R) :
    (x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2) - x * (4 * (x ^ 3 + a * x + b)) =
      -psi3 a b x := by
  dsimp [psi3]
  ring

lemma double_y_sq_num {R : Type*} [CommRing R] (a b x : R) :
    let N1 := x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2
    let D1 := 4 * (x ^ 3 + a * x + b)
    N1 ^ 3 + a * N1 * D1 ^ 2 + b * D1 ^ 3 = (psi4f a b x) ^ 2 := by
  dsimp [psi4f]
  ring

lemma quad_x_sub_x_num {R : Type*} [CommRing R] (a b x : R) :
    let N1 := x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2
    let D1 := 4 * (x ^ 3 + a * x + b)
    (N1 ^ 4 - 2 * a * N1 ^ 2 * D1 ^ 2 - 8 * b * N1 * D1 ^ 3 + a ^ 2 * D1 ^ 4) -
      x * (4 * D1 * (N1 ^ 3 + a * N1 * D1 ^ 2 + b * D1 ^ 3)) =
      -(psi3 a b x) * (psi5 a b x) := by
  dsimp [psi3, psi5]
  ring

lemma bezout_f {R : Type*} [CommRing R] (a b x : R) :
    (64 * a ^ 3 + 63 * a ^ 2 * x ^ 2 - 54 * a * b * x + 27 * b ^ 2) * psi5 a b x +
      (3137 * a ^ 7 * x + 3317 * a ^ 6 * b + 8013 * a ^ 6 * x ^ 3 - 2610 * a ^ 5 * b * x ^ 2 +
        19062 * a ^ 5 * x ^ 5 + 15936 * a ^ 4 * b ^ 2 * x + 26382 * a ^ 4 * b * x ^ 4 +
        6558 * a ^ 4 * x ^ 7 + 25996 * a ^ 3 * b ^ 3 + 94737 * a ^ 3 * b ^ 2 * x ^ 3 -
        20652 * a ^ 3 * b * x ^ 6 - 3911 * a ^ 3 * x ^ 9 + 11187 * a ^ 2 * b ^ 3 * x ^ 2 +
        32751 * a ^ 2 * b ^ 2 * x ^ 5 - 20547 * a ^ 2 * b * x ^ 8 - 315 * a ^ 2 * x ^ 11 -
        23139 * a * b ^ 4 * x - 28026 * a * b ^ 3 * x ^ 4 + 18711 * a * b ^ 2 * x ^ 7 +
        270 * a * b * x ^ 10 + 26595 * b ^ 5 + 16605 * b ^ 4 * x ^ 3 - 10125 * b ^ 3 * x ^ 6 -
        135 * b ^ 2 * x ^ 9) * (x ^ 3 + a * x + b) =
      (4 * a ^ 3 + 27 * b ^ 2) ^ 3 := by
  dsimp [psi5]
  ring

lemma bezout_psi3 {R : Type*} [CommRing R] (a b x : R) :
    (-1404 * a ^ 3 - 648 * a ^ 2 * x ^ 2 - 9396 * a * b * x - 19683 * b ^ 2 - 4860 * b * x ^ 3) *
        psi5 a b x +
      (-17788 * a ^ 7 - 37176 * a ^ 6 * x ^ 2 - 82452 * a ^ 5 * b * x - 68520 * a ^ 5 * x ^ 4 -
        306531 * a ^ 4 * b ^ 2 - 298764 * a ^ 4 * b * x ^ 3 - 20448 * a ^ 4 * x ^ 6 -
        547164 * a ^ 3 * b ^ 2 * x ^ 2 - 415656 * a ^ 3 * b * x ^ 5 + 13572 * a ^ 3 * x ^ 8 -
        510840 * a ^ 2 * b ^ 3 * x - 1238490 * a ^ 2 * b ^ 2 * x ^ 4 - 95256 * a ^ 2 * b * x ^ 7 +
        1080 * a ^ 2 * x ^ 10 - 1250208 * a * b ^ 4 - 2984688 * a * b ^ 3 * x ^ 3 +
        354132 * a * b ^ 2 * x ^ 6 + 99900 * a * b * x ^ 9 - 2728080 * b ^ 4 * x ^ 2 -
        359640 * b ^ 3 * x ^ 5 + 616005 * b ^ 2 * x ^ 8 + 8100 * b * x ^ 11) * psi3 a b x =
      256 * (4 * a ^ 3 + 27 * b ^ 2) ^ 3 := by
  dsimp [psi3, psi5]
  ring

lemma bezout_psi4f {R : Type*} [CommRing R] (a b x : R) :
    (3932 * a ^ 6 - 3312 * a ^ 5 * x ^ 2 + 34956 * a ^ 4 * b * x - 684 * a ^ 4 * x ^ 4 +
        22005 * a ^ 3 * b ^ 2 - 36828 * a ^ 3 * b * x ^ 3 - 123444 * a ^ 2 * b ^ 2 * x ^ 2 -
        7776 * a ^ 2 * b * x ^ 5 + 125145 * a * b ^ 3 * x + 7047 * a * b ^ 2 * x ^ 4 -
        74358 * b ^ 4 - 3645 * b ^ 3 * x ^ 3) * psi5 a b x +
      (-28836 * a ^ 9 - 55732 * a ^ 8 * x ^ 2 - 242900 * a ^ 7 * b * x - 192104 * a ^ 7 * x ^ 4 -
        757867 * a ^ 6 * b ^ 2 - 907280 * a ^ 6 * b * x ^ 3 - 78376 * a ^ 6 * x ^ 6 -
        350199 * a ^ 5 * b ^ 2 * x ^ 2 - 1963512 * a ^ 5 * b * x ^ 5 + 41868 * a ^ 5 * x ^ 8 -
        735759 * a ^ 4 * b ^ 3 * x - 4148118 * a ^ 4 * b ^ 2 * x ^ 4 - 681264 * a ^ 4 * b * x ^ 7 +
        3420 * a ^ 4 * x ^ 10 - 4680126 * a ^ 3 * b ^ 4 - 9878868 * a ^ 3 * b ^ 3 * x ^ 3 +
        2017818 * a ^ 3 * b ^ 2 * x ^ 6 + 471852 * a ^ 3 * b * x ^ 9 -
        2506302 * a ^ 2 * b ^ 4 * x ^ 2 - 2884410 * a ^ 2 * b ^ 3 * x ^ 5 +
        2533761 * a ^ 2 * b ^ 2 * x ^ 8 + 38880 * a ^ 2 * b * x ^ 11 + 5005800 * a * b ^ 5 * x +
        1730646 * a * b ^ 4 * x ^ 4 - 2464020 * a * b ^ 3 * x ^ 7 - 35235 * a * b ^ 2 * x ^ 10 -
        6123600 * b ^ 6 - 320760 * b ^ 5 * x ^ 3 + 1392390 * b ^ 4 * x ^ 6 +
        18225 * b ^ 3 * x ^ 9) * psi4f a b x =
      128 * (4 * a ^ 3 + 27 * b ^ 2) ^ 4 := by
  dsimp [psi4f, psi5]
  ring

/- Part 2: Short Weierstrass doubling and rational 5-torsion integrality -/

def shortW {F : Type*} [Field F] (a b : F) : WeierstrassCurve.Affine F :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

lemma shortW_equation_iff {F : Type*} [Field F] (a b x y : F) :
    (shortW a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp [shortW, WeierstrassCurve.Affine.equation_iff]

lemma shortW_negY {F : Type*} [Field F] (a b x y : F) :
    (shortW a b).negY x y = -y := by
  simp [shortW, WeierstrassCurve.Affine.negY]

lemma shortW_double_coord {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (a b x y : F) (hns : (shortW a b).Nonsingular x y) (hy : y ≠ 0) :
    ∃ (y2 : F) (hns2 : (shortW a b).Nonsingular
      ((x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2) / (4 * (x ^ 3 + a * x + b))) y2),
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns =
        WeierstrassCurve.Affine.Point.some _ y2 hns2 := by
  have hyneg : y ≠ (shortW a b).negY x y := by
    rw [shortW_negY]
    intro h
    apply hy
    have : (2 : F) * y = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left h2
  have hxy : ¬ (x = x ∧ y = (shortW a b).negY x y) := fun h => hyneg h.2
  have hadd := WeierstrassCurve.Affine.Point.add_some hxy (h₁ := hns) (h₂ := hns)
  rw [← two_nsmul] at hadd
  have heq : y ^ 2 = x ^ 3 + a * x + b := (shortW_equation_iff a b x y).mp hns.1
  have hslope : (shortW a b).slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, shortW_negY]
    simp [shortW]
    ring
  have hx2 : (shortW a b).addX x x ((shortW a b).slope x x y y) =
      (x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2) / (4 * (x ^ 3 + a * x + b)) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, shortW, zero_mul, add_zero, sub_zero]
    have h4y : 4 * (x ^ 3 + a * x + b) = (2 * y) ^ 2 := by linear_combination -4 * heq
    rw [h4y]
    have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
    field_simp [h2y]
    linear_combination -8 * x * heq
  refine ⟨(shortW a b).addY x x y ((shortW a b).slope x x y y), ?_, ?_⟩
  · rw [← hx2]
    exact WeierstrassCurve.Affine.nonsingular_add hns hns hxy
  · rw [hadd]
    simp only [hx2]

lemma rat_five_torsion_psi5 (E : RatEllipticCurve)
    (P : E.toWeierstrass.Point) (hP : P ≠ 0) (h5 : (5 : ℕ) • P = 0) :
    ∃ x y : ℚ, y ^ 2 = x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ) ∧ psi5 (E.A : ℚ) (E.B : ℚ) x = 0 := by
  have h2P : (2 : ℕ) • P ≠ 0 := by
    intro h
    apply hP
    have h1 : P = (5 : ℕ) • P - (2 : ℕ) • ((2 : ℕ) • P) := by
      rw [← mul_nsmul]
      change P = (5 : ℕ) • P - (4 : ℕ) • P
      have : (5 : ℕ) • P = (4 : ℕ) • P + P := by rw [succ_nsmul]
      rw [this, add_sub_cancel_left]
    rw [h1, h5, h]
    simp
  have h3P : (3 : ℕ) • P ≠ 0 := by
    intro h
    apply h2P
    have h1 : (2 : ℕ) • P = (5 : ℕ) • P - (3 : ℕ) • P := by
      have : (5 : ℕ) • P = (3 : ℕ) • P + (2 : ℕ) • P := by rw [← add_nsmul]
      rw [this, add_sub_cancel_left]
    rw [h1, h5, h, sub_zero]
  have h4P : (2 : ℕ) • ((2 : ℕ) • P) = -P := by
    rw [← mul_nsmul]
    have : (4 : ℕ) • P + P = 0 := by
      rw [← succ_nsmul]
      exact h5
    exact eq_neg_of_add_eq_zero_left this
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hns =>
    have hns' : (shortW (E.A : ℚ) (E.B : ℚ)).Nonsingular x y := hns
    have hP' : WeierstrassCurve.Affine.Point.some x y hns' ≠ 0 := hP
    have h2P' : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns' ≠ 0 := h2P
    have h3P' : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns' ≠ 0 := h3P
    have h4P' : (2 : ℕ) • ((2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns') =
        -WeierstrassCurve.Affine.Point.some x y hns' := h4P
    have heq : y ^ 2 = x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ) :=
      (shortW_equation_iff _ _ x y).mp hns'.1
    have hy : y ≠ 0 := by
      intro hy0
      apply h2P'
      rw [two_nsmul]
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by rw [shortW_negY, hy0, neg_zero])
    obtain ⟨y2, hns2, h2eq⟩ :=
      shortW_double_coord (by norm_num : (2 : ℚ) ≠ 0) (E.A : ℚ) (E.B : ℚ) x y hns' hy
    let N1 : ℚ := x ^ 4 - 2 * (E.A : ℚ) * x ^ 2 - 8 * (E.B : ℚ) * x + (E.A : ℚ) ^ 2
    let D1 : ℚ := 4 * (x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ))
    let x2 : ℚ := N1 / D1
    have hy2 : y2 ≠ 0 := by
      intro hy20
      have h40 : (2 : ℕ) • ((2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns') = 0 := by
        rw [h2eq, two_nsmul]
        exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by rw [shortW_negY, hy20, neg_zero])
      rw [h4P'] at h40
      exact hP' (neg_eq_zero.mp h40)
    obtain ⟨y4, hns4, h4eq⟩ :=
      shortW_double_coord (by norm_num : (2 : ℚ) ≠ 0) (E.A : ℚ) (E.B : ℚ) x2 y2 hns2 hy2
    have h4neg : WeierstrassCurve.Affine.Point.some
        ((x2 ^ 4 - 2 * (E.A : ℚ) * x2 ^ 2 - 8 * (E.B : ℚ) * x2 + (E.A : ℚ) ^ 2) /
          (4 * (x2 ^ 3 + (E.A : ℚ) * x2 + (E.B : ℚ)))) y4 hns4 =
        -WeierstrassCurve.Affine.Point.some x y hns' := by
      rw [← h4eq, ← h2eq, h4P']
    have hx4 : (x2 ^ 4 - 2 * (E.A : ℚ) * x2 ^ 2 - 8 * (E.B : ℚ) * x2 + (E.A : ℚ) ^ 2) /
        (4 * (x2 ^ 3 + (E.A : ℚ) * x2 + (E.B : ℚ))) = x := by
      exact WeierstrassCurve.Affine.Point.X_eq_iff.mpr (Or.inr h4neg)
    have hx2_ne : x2 ≠ x := by
      intro hxx
      have hcases := WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns2) (h₂ := hns').mp hxx
      rcases hcases with he | hne
      · apply hP'
        have : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns' =
            WeierstrassCurve.Affine.Point.some x y hns' := by rw [h2eq, he]
        rw [two_nsmul] at this
        have hzero : WeierstrassCurve.Affine.Point.some x y hns' +
            WeierstrassCurve.Affine.Point.some x y hns' =
            0 + WeierstrassCurve.Affine.Point.some x y hns' := by
          rw [zero_add]
          exact this
        exact add_right_cancel hzero
      · apply h3P'
        have : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns' =
            -WeierstrassCurve.Affine.Point.some x y hns' := by rw [h2eq, hne]
        have h3eq : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns' =
            (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns' +
              WeierstrassCurve.Affine.Point.some x y hns' := by rw [succ_nsmul]
        rw [h3eq, this, neg_add_cancel]
    have hD1_ne : D1 ≠ 0 := by
      dsimp [D1]
      rw [← heq]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
    have hpsi3_ne : psi3 (E.A : ℚ) (E.B : ℚ) x ≠ 0 := by
      intro h0
      apply hx2_ne
      dsimp [x2]
      rw [div_eq_iff hD1_ne]
      have hid := double_x_sub_x_num (E.A : ℚ) (E.B : ℚ) x
      rw [h0, neg_zero] at hid
      dsimp [N1, D1]
      linarith
    have heq2 : y2 ^ 2 = x2 ^ 3 + (E.A : ℚ) * x2 + (E.B : ℚ) :=
      (shortW_equation_iff _ _ x2 y2).mp hns2.1
    have hD2_ne : 4 * (x2 ^ 3 + (E.A : ℚ) * x2 + (E.B : ℚ)) ≠ 0 := by
      rw [← heq2]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy2)
    have hprod0 : -(psi3 (E.A : ℚ) (E.B : ℚ) x) * psi5 (E.A : ℚ) (E.B : ℚ) x = 0 := by
      have hclear : (x2 ^ 4 - 2 * (E.A : ℚ) * x2 ^ 2 - 8 * (E.B : ℚ) * x2 + (E.A : ℚ) ^ 2) -
          x * (4 * (x2 ^ 3 + (E.A : ℚ) * x2 + (E.B : ℚ))) = 0 := by
        rw [div_eq_iff hD2_ne] at hx4
        linarith
      have hmul : D1 ^ 4 *
          ((x2 ^ 4 - 2 * (E.A : ℚ) * x2 ^ 2 - 8 * (E.B : ℚ) * x2 + (E.A : ℚ) ^ 2) -
            x * (4 * (x2 ^ 3 + (E.A : ℚ) * x2 + (E.B : ℚ)))) = 0 := by
        rw [hclear, mul_zero]
      have hx2_mul : x2 * D1 = N1 := div_mul_cancel₀ N1 hD1_ne
      have hident :
          (N1 ^ 4 - 2 * (E.A : ℚ) * N1 ^ 2 * D1 ^ 2 - 8 * (E.B : ℚ) * N1 * D1 ^ 3 + (E.A : ℚ) ^ 2 * D1 ^ 4) -
            x * (4 * D1 * (N1 ^ 3 + (E.A : ℚ) * N1 * D1 ^ 2 + (E.B : ℚ) * D1 ^ 3)) =
          D1 ^ 4 * ((x2 ^ 4 - 2 * (E.A : ℚ) * x2 ^ 2 - 8 * (E.B : ℚ) * x2 + (E.A : ℚ) ^ 2) -
            x * (4 * (x2 ^ 3 + (E.A : ℚ) * x2 + (E.B : ℚ)))) := by
        rw [← hx2_mul]
        ring
      rw [← quad_x_sub_x_num (E.A : ℚ) (E.B : ℚ) x]
      change (N1 ^ 4 - 2 * (E.A : ℚ) * N1 ^ 2 * D1 ^ 2 - 8 * (E.B : ℚ) * N1 * D1 ^ 3 + (E.A : ℚ) ^ 2 * D1 ^ 4) -
        x * (4 * D1 * (N1 ^ 3 + (E.A : ℚ) * N1 * D1 ^ 2 + (E.B : ℚ) * D1 ^ 3)) = 0
      rw [hident, hmul]
    have hpsi5 : psi5 (E.A : ℚ) (E.B : ℚ) x = 0 := by
      rcases mul_eq_zero.mp hprod0 with h3 | h5z
      · exact (hpsi3_ne (neg_eq_zero.mp h3)).elim
      · exact h5z
    exact ⟨x, y, heq, hpsi5⟩

lemma rat_five_torsion_int (A B : ℤ) (x y : ℚ)
    (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ))
    (hpsi : psi5 (A : ℚ) (B : ℚ) x = 0) :
    ∃ x0 y0 : ℤ, y0 ^ 2 = x0 ^ 3 + A * x0 + B ∧ psi5 A B x0 = 0 := by
  have hd_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hmul : (x.den : ℚ) ^ 12 * psi5 (A : ℚ) (B : ℚ) ((x.num : ℚ) / (x.den : ℚ)) = 0 := by
    rw [← hx_eq, hpsi, mul_zero]
  have hint_q :
      ((5 * x.num ^ 12 + (x.den : ℤ) ^ 2 * (
        62 * A * x.num ^ 10 + 380 * B * x.num ^ 9 * x.den - 105 * A ^ 2 * x.num ^ 8 * x.den ^ 2 +
        240 * A * B * x.num ^ 7 * x.den ^ 3 + (-300 * A ^ 3 - 240 * B ^ 2) * x.num ^ 6 * x.den ^ 4 -
        696 * A ^ 2 * B * x.num ^ 5 * x.den ^ 5 +
        (-125 * A ^ 4 - 1920 * A * B ^ 2) * x.num ^ 4 * x.den ^ 6 +
        (-80 * A ^ 3 * B - 1600 * B ^ 3) * x.num ^ 3 * x.den ^ 7 +
        (-50 * A ^ 5 - 240 * A ^ 2 * B ^ 2) * x.num ^ 2 * x.den ^ 8 +
        (-100 * A ^ 4 * B - 640 * A * B ^ 3) * x.num * x.den ^ 9 +
        (A ^ 6 - 32 * A ^ 3 * B ^ 2 - 256 * B ^ 4) * x.den ^ 10) : ℤ) : ℚ) = 0 := by
    dsimp [psi5] at hmul
    field_simp [hd_ne] at hmul
    push_cast
    linear_combination hmul
  have hint : 5 * x.num ^ 12 + (x.den : ℤ) ^ 2 * (
      62 * A * x.num ^ 10 + 380 * B * x.num ^ 9 * x.den - 105 * A ^ 2 * x.num ^ 8 * x.den ^ 2 +
      240 * A * B * x.num ^ 7 * x.den ^ 3 + (-300 * A ^ 3 - 240 * B ^ 2) * x.num ^ 6 * x.den ^ 4 -
      696 * A ^ 2 * B * x.num ^ 5 * x.den ^ 5 +
      (-125 * A ^ 4 - 1920 * A * B ^ 2) * x.num ^ 4 * x.den ^ 6 +
      (-80 * A ^ 3 * B - 1600 * B ^ 3) * x.num ^ 3 * x.den ^ 7 +
      (-50 * A ^ 5 - 240 * A ^ 2 * B ^ 2) * x.num ^ 2 * x.den ^ 8 +
      (-100 * A ^ 4 * B - 640 * A * B ^ 3) * x.num * x.den ^ 9 +
      (A ^ 6 - 32 * A ^ 3 * B ^ 2 - 256 * B ^ 4) * x.den ^ 10) = 0 :=
    Int.cast_injective (α := ℚ) (by rw [Int.cast_zero]; exact hint_q)
  have hdvdZ : (x.den : ℤ) ^ 2 ∣ 5 * x.num ^ 12 := by
    refine ⟨-(62 * A * x.num ^ 10 + 380 * B * x.num ^ 9 * x.den -
      105 * A ^ 2 * x.num ^ 8 * x.den ^ 2 + 240 * A * B * x.num ^ 7 * x.den ^ 3 +
      (-300 * A ^ 3 - 240 * B ^ 2) * x.num ^ 6 * x.den ^ 4 -
      696 * A ^ 2 * B * x.num ^ 5 * x.den ^ 5 +
      (-125 * A ^ 4 - 1920 * A * B ^ 2) * x.num ^ 4 * x.den ^ 6 +
      (-80 * A ^ 3 * B - 1600 * B ^ 3) * x.num ^ 3 * x.den ^ 7 +
      (-50 * A ^ 5 - 240 * A ^ 2 * B ^ 2) * x.num ^ 2 * x.den ^ 8 +
      (-100 * A ^ 4 * B - 640 * A * B ^ 3) * x.num * x.den ^ 9 +
      (A ^ 6 - 32 * A ^ 3 * B ^ 2 - 256 * B ^ 4) * x.den ^ 10), ?_⟩
    linarith
  have hdvdN : x.den ^ 2 ∣ 5 * x.num.natAbs ^ 12 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvdZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hcop : Nat.Coprime (x.den ^ 2) (x.num.natAbs ^ 12) :=
    (x.reduced.symm.pow_left 2).pow_right 12
  have hdvd5 : x.den ^ 2 ∣ 5 := hcop.dvd_of_dvd_mul_right hdvdN
  have hxden1 : x.den = 1 := by
    have hle : x.den ^ 2 ≤ 5 := Nat.le_of_dvd (by decide) hdvd5
    have hpos : 0 < x.den := x.den_pos
    have hle2 : x.den ≤ 2 := by nlinarith
    interval_cases h : x.den
    · rfl
    · norm_num [h] at hdvd5
  have hx_int : x = (x.num : ℚ) := by
    rw [hx_eq, hxden1]
    simp
  have hyd_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hy_eq : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
  have hy_int_q : ((y.num ^ 2 : ℤ) : ℚ) =
      (((y.den : ℤ) ^ 2 * (x.num ^ 3 + A * x.num + B) : ℤ) : ℚ) := by
    rw [hx_int, hy_eq] at heq
    field_simp [hyd_ne] at heq
    push_cast
    linear_combination heq
  have hy_intZ : y.num ^ 2 = (y.den : ℤ) ^ 2 * (x.num ^ 3 + A * x.num + B) :=
    Int.cast_injective hy_int_q
  have hydvd : y.den ^ 2 ∣ y.num.natAbs ^ 2 := by
    have : (y.den : ℤ) ^ 2 ∣ y.num ^ 2 := ⟨x.num ^ 3 + A * x.num + B, hy_intZ⟩
    have := Int.natAbs_dvd_natAbs.mpr this
    simpa [Int.natAbs_pow] using this
  have hycop : Nat.Coprime (y.den ^ 2) (y.num.natAbs ^ 2) :=
    (y.reduced.symm.pow_left 2).pow_right 2
  have hyden1 : y.den = 1 := by
    have h1 : y.den ^ 2 ∣ 1 := by
      rw [← mul_one (y.num.natAbs ^ 2)] at hydvd
      exact hycop.dvd_of_dvd_mul_left hydvd
    have hle : y.den ^ 2 ≤ 1 := Nat.le_of_dvd (by decide) h1
    have hpos : 0 < y.den := y.den_pos
    nlinarith
  have hy_int : y = (y.num : ℚ) := by
    rw [hy_eq, hyden1]
    simp
  refine ⟨x.num, y.num, ?_, ?_⟩
  · apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← hx_int, ← hy_int]
    exact heq
  · apply Int.cast_injective (α := ℚ)
    dsimp [psi5]
    push_cast
    rw [← hx_int]
    exact hpsi

/- Part 3: Reduction mod p and finite-field point counts -/

def shortWCard (p : ℕ) [Fact p.Prime] (a b : ZMod p) : ℕ :=
  1 + ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).card

lemma zmod_nat_ne_zero_of_lt {p n : ℕ} [Fact p.Prime] (hn0 : 0 < n) (hlt : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
  have hle : p ≤ n := Nat.le_of_dvd hn0 hdvd
  omega

lemma shortW_isElliptic_zmod {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (a b : ZMod p) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (shortW a b).IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr <| by
    have h16 : (-16 : ZMod p) ≠ 0 := by
      intro h
      have h16' : (16 : ZMod p) = 0 := by linear_combination -h
      have h2 : (2 : ZMod p) ≠ 0 := zmod_nat_ne_zero_of_lt (n := 2) (by decide) (by omega)
      have : (2 : ZMod p) ^ 4 = 0 := by
        simpa [show (2 : ZMod p) ^ 4 = (16 : ZMod p) by norm_num] using h16'
      exact pow_ne_zero 4 h2 this
    convert mul_ne_zero h16 hD
    simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
    ring

lemma natCard_shortW_eq_shortWCard {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (a b : ZMod p) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    Nat.card (shortW a b).Point = shortWCard p a b := by
  have : (shortW a b).IsElliptic := shortW_isElliptic_zmod hp7 a b hD
  have heq := (shortW a b).pointEquiv
  rw [Nat.card_congr heq]
  change Nat.card (Option {xy : ZMod p × ZMod p // (shortW a b).Equation xy.1 xy.2}) = shortWCard p a b
  rw [Nat.card_eq_fintype_card, Fintype.card_option]
  dsimp [shortWCard]
  rw [Nat.add_comm 1]
  congr 1
  have hsub : Fintype.card {xy : ZMod p × ZMod p // (shortW a b).Equation xy.1 xy.2} =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext xy
    simp [shortW_equation_iff]
  rw [hsub]
  have hprod : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b) =
      Finset.univ.biUnion fun x : ZMod p =>
        (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).map
          ⟨fun y => (x, y), fun y1 y2 h => by simpa using h⟩ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    exact ⟨fun h => ⟨x, y, h, rfl⟩, by rintro ⟨_, _, h, heq⟩; cases heq; exact h⟩
  rw [hprod, Finset.card_biUnion]
  · simp
  · intro x1 _ x2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro xy h1 h2
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨y1, _, rfl⟩
    rcases h2 with ⟨y2, _, h2'⟩
    exact hne (Prod.mk.inj h2').1.symm

lemma five_dvd_shortWCard_of_int_psi5 {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (A B x0 y0 : ℤ)
    (heq : y0 ^ 2 = x0 ^ 3 + A * x0 + B)
    (hpsi : psi5 A B x0 = 0)
    (hD : 4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2 ≠ 0) :
    5 ∣ shortWCard p (A : ZMod p) (B : ZMod p) := by
  let a : ZMod p := (A : ZMod p)
  let b : ZMod p := (B : ZMod p)
  let x : ZMod p := (x0 : ZMod p)
  let y : ZMod p := (y0 : ZMod p)
  have h2 : (2 : ZMod p) ≠ 0 := zmod_nat_ne_zero_of_lt (n := 2) (by decide) (by omega)
  have heq_p : y ^ 2 = x ^ 3 + a * x + b := by
    have := congrArg (Int.cast : ℤ → ZMod p) heq
    simpa [a, b, x, y] using this
  have hpsi_p : psi5 a b x = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hpsi
    simpa [psi5, a, b, x] using this
  have hf_ne : x ^ 3 + a * x + b ≠ 0 := by
    intro hf0
    have hbez := bezout_f a b x
    rw [hpsi_p, hf0, mul_zero, mul_zero, add_zero] at hbez
    exact pow_ne_zero 3 hD hbez.symm
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hf_ne
    rw [← heq_p, hy0, zero_pow (by decide : 2 ≠ 0)]
  have hpsi3_ne : psi3 a b x ≠ 0 := by
    intro h30
    have hbez := bezout_psi3 a b x
    rw [hpsi_p, h30, mul_zero, mul_zero, add_zero] at hbez
    have h256 : (256 : ZMod p) ≠ 0 := by
      have : (256 : ZMod p) = (2 : ZMod p) ^ 8 := by norm_num
      rw [this]
      exact pow_ne_zero 8 h2
    exact mul_ne_zero h256 (pow_ne_zero 3 hD) hbez.symm
  have hpsi4f_ne : psi4f a b x ≠ 0 := by
    intro h40
    have hbez := bezout_psi4f a b x
    rw [hpsi_p, h40, mul_zero, mul_zero, add_zero] at hbez
    have h128 : (128 : ZMod p) ≠ 0 := by
      have : (128 : ZMod p) = (2 : ZMod p) ^ 7 := by norm_num
      rw [this]
      exact pow_ne_zero 7 h2
    exact mul_ne_zero h128 (pow_ne_zero 4 hD) hbez.symm
  have : (shortW a b).IsElliptic := shortW_isElliptic_zmod hp7 a b hD
  have hns : (shortW a b).Nonsingular x y :=
    (shortW a b).equation_iff_nonsingular.mp ((shortW_equation_iff a b x y).mpr heq_p)
  let P : (shortW a b).Point := WeierstrassCurve.Affine.Point.some x y hns
  have hP_ne : P ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hns
  obtain ⟨y2, hns2, h2eq⟩ := shortW_double_coord h2 a b x y hns hy_ne
  let N1 : ZMod p := x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2
  let D1 : ZMod p := 4 * (x ^ 3 + a * x + b)
  let x2 : ZMod p := N1 / D1
  have hD1_ne : D1 ≠ 0 := mul_ne_zero (by
    have : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h2) hf_ne
  have heq2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b := (shortW_equation_iff a b x2 y2).mp hns2.1
  have hf2_ne : x2 ^ 3 + a * x2 + b ≠ 0 := by
    have hnum : N1 ^ 3 + a * N1 * D1 ^ 2 + b * D1 ^ 3 = (psi4f a b x) ^ 2 :=
      double_y_sq_num a b x
    have hfrac : x2 ^ 3 + a * x2 + b = (psi4f a b x) ^ 2 / D1 ^ 3 := by
      dsimp [x2]
      rw [← hnum]
      field_simp [hD1_ne]
    rw [hfrac]
    exact div_ne_zero (pow_ne_zero 2 hpsi4f_ne) (pow_ne_zero 3 hD1_ne)
  have hy2_ne : y2 ≠ 0 := by
    intro hy20
    apply hf2_ne
    rw [← heq2, hy20, zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨y4, hns4, h4eq⟩ := shortW_double_coord h2 a b x2 y2 hns2 hy2_ne
  have hD2_ne : 4 * (x2 ^ 3 + a * x2 + b) ≠ 0 :=
    mul_ne_zero (by
      have : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
      rw [this]
      exact pow_ne_zero 2 h2) hf2_ne
  have hx4 : (x2 ^ 4 - 2 * a * x2 ^ 2 - 8 * b * x2 + a ^ 2) /
      (4 * (x2 ^ 3 + a * x2 + b)) = x := by
    rw [div_eq_iff hD2_ne]
    have hquad := quad_x_sub_x_num a b x
    rw [hpsi_p, mul_zero] at hquad
    have hmul : D1 ^ 4 * ((x2 ^ 4 - 2 * a * x2 ^ 2 - 8 * b * x2 + a ^ 2) -
        x * (4 * (x2 ^ 3 + a * x2 + b))) = 0 := by
      have hx2_mul : x2 * D1 = N1 := div_mul_cancel₀ N1 hD1_ne
      have hident :
          D1 ^ 4 * ((x2 ^ 4 - 2 * a * x2 ^ 2 - 8 * b * x2 + a ^ 2) -
            x * (4 * (x2 ^ 3 + a * x2 + b))) =
          (N1 ^ 4 - 2 * a * N1 ^ 2 * D1 ^ 2 - 8 * b * N1 * D1 ^ 3 + a ^ 2 * D1 ^ 4) -
            x * (4 * D1 * (N1 ^ 3 + a * N1 * D1 ^ 2 + b * D1 ^ 3)) := by
        rw [← hx2_mul]
        ring
      rw [hident]
      exact hquad
    have hsub0 : (x2 ^ 4 - 2 * a * x2 ^ 2 - 8 * b * x2 + a ^ 2) -
        x * (4 * (x2 ^ 3 + a * x2 + b)) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hD1_ne)
    linear_combination hsub0
  have h4cases := WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns4) (h₂ := hns).mp hx4
  have h4eq' : (2 : ℕ) • ((2 : ℕ) • P) = WeierstrassCurve.Affine.Point.some _ y4 hns4 := by
    dsimp [P]
    rw [h2eq]
    exact h4eq
  have hx2_ne : x2 ≠ x := by
    intro hxx
    apply hpsi3_ne
    dsimp [x2] at hxx
    rw [div_eq_iff hD1_ne] at hxx
    have hid := double_x_sub_x_num a b x
    have : -psi3 a b x = 0 := by linear_combination hxx - hid
    exact neg_eq_zero.mp this
  have h5P : (5 : ℕ) • P = 0 := by
    rcases h4cases with hpos | hneg
    · exfalso
      have h4P_eq : (4 : ℕ) • P = P := by
        have : (4 : ℕ) • P = (2 : ℕ) • ((2 : ℕ) • P) := by rw [← mul_nsmul]
        rw [this, h4eq', hpos]
      have h3P0 : (3 : ℕ) • P = 0 := by
        have : (3 : ℕ) • P + P = 0 + P := by
          rw [← succ_nsmul, h4P_eq, zero_add]
        exact add_right_cancel this
      have h2neg : (2 : ℕ) • P = -P := by
        have : (2 : ℕ) • P + P = 0 := by rw [← succ_nsmul]; exact h3P0
        exact eq_neg_of_add_eq_zero_left this
      have : WeierstrassCurve.Affine.Point.some x2 y2 hns2 = -P := by
        rw [← h2eq]; exact h2neg
      exact hx2_ne (WeierstrassCurve.Affine.Point.X_eq_iff.mpr (Or.inr this))
    · have h4P_neg : (4 : ℕ) • P = -P := by
        have : (4 : ℕ) • P = (2 : ℕ) • ((2 : ℕ) • P) := by rw [← mul_nsmul]
        rw [this, h4eq', hneg]
      rw [succ_nsmul, h4P_neg, neg_add_cancel]
  have hord : addOrderOf P = 5 := by
    have hdvd : addOrderOf P ∣ 5 := addOrderOf_dvd_of_nsmul_eq_zero h5P
    have hne1 : addOrderOf P ≠ 1 := by
      intro h1
      have h1P := addOrderOf_nsmul_eq_zero P
      rw [h1, one_nsmul] at h1P
      exact hP_ne h1P
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h1 | h5'
    · exact (hne1 h1).elim
    · exact h5'
  rw [← natCard_shortW_eq_shortWCard hp7 a b hD, ← hord]
  exact addOrderOf_dvd_natCard P

/- Part 4: Quadratic twist pairing for primes p ≡ 11 [MOD 20] -/

lemma sq_filter_add_neg_eq_two {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (c : ZMod p) :
    (Finset.univ.filter fun y : ZMod p => y ^ 2 = c).card +
      (Finset.univ.filter fun y : ZMod p => y ^ 2 = -c).card = 2 := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hnot_sq_neg1 : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hcard_sq : ∀ (u : ZMod p), u ≠ 0 →
      (Finset.univ.filter fun y : ZMod p => y ^ 2 = u ^ 2).card = 2 := by
    intro u hu
    have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = u ^ 2) = ({u, -u} : Finset (ZMod p)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg
    rw [hset, Finset.card_pair]
    intro h
    have : (2 : ZMod p) * u = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).elim h2 hu
  have hcard_nsq : ∀ (z : ZMod p), ¬ IsSquare z →
      (Finset.univ.filter fun y : ZMod p => y ^ 2 = z).card = 0 := by
    intro z hz
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy
    exact hz ⟨y, by linear_combination hy.symm⟩
  by_cases hc : c = 0
  · subst hc
    have h0 : (Finset.univ.filter fun y : ZMod p => y ^ 2 = (0 : ZMod p)) = {0} := by
      ext y
      simp
    simp only [neg_zero, h0, Finset.card_singleton]
  · by_cases hsq : IsSquare c
    · rcases hsq with ⟨u, hu⟩
      have hu0 : u ≠ 0 := fun h => hc (by simp [h] at hu; exact hu)
      have hsq_eq : c = u ^ 2 := by linear_combination hu
      have hneg_nsq : ¬ IsSquare (-c) := by
        rintro ⟨v, hv⟩
        apply hnot_sq_neg1
        refine ⟨v / u, ?_⟩
        field_simp [hu0]
        linear_combination hv + hu
      rw [hsq_eq, hcard_sq u hu0, ← hsq_eq, hcard_nsq (-c) hneg_nsq]
    · have hneg_sq : IsSquare (-c) := by
        have hc_int : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
        have hc_ne : (c.val : ZMod p) ≠ 0 := by rwa [hc_int]
        have hleg_c : legendreSym p (c.val : ℤ) = -1 := by
          rw [legendreSym.eq_neg_one_iff]
          simpa [hc_int] using hsq
        have hleg_n1 : legendreSym p (-1 : ℤ) = -1 := by
          rw [legendreSym.eq_neg_one_iff]
          simpa using hnot_sq_neg1
        have hleg_prod : legendreSym p ((-1 : ℤ) * (c.val : ℤ)) = 1 := by
          rw [legendreSym.mul, hleg_n1, hleg_c]
          norm_num
        have hne_prod : (((-1 : ℤ) * (c.val : ℤ) : ℤ) : ZMod p) ≠ 0 := by
          push_cast
          exact mul_ne_zero (by simp) hc_ne
        have := (legendreSym.eq_one_iff p hne_prod).mp hleg_prod
        simpa [hc_int] using this
      rcases hneg_sq with ⟨v, hv⟩
      have hv0 : v ≠ 0 := fun h => hc (by
        have : -c = 0 := by rw [hv, h, mul_zero]
        exact neg_eq_zero.mp this)
      have hneg_eq : -c = v ^ 2 := by linear_combination hv
      rw [hcard_nsq c hsq, hneg_eq, hcard_sq v hv0]

lemma shortWCard_add_neg_twist {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (a b : ZMod p) :
    shortWCard p a b + shortWCard p a (-b) = 2 * (p + 1) := by
  dsimp [shortWCard]
  have hsum2 : (∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + (-b)).card) =
      ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = -(x ^ 3 + a * x + b)).card := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun x => ?_
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.neg_apply]
    have : x ^ 3 + a * x + (-b) = -((-x) ^ 3 + a * (-x) + b) := by ring
    rw [this]
  rw [hsum2]
  have hcomb : (∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).card) +
      (∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = -(x ^ 3 + a * x + b)).card) =
      2 * p := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x : ZMod p,
        (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).card +
        (Finset.univ.filter fun y : ZMod p => y ^ 2 = -(x ^ 3 + a * x + b)).card = 2 :=
      fun x => sq_filter_add_neg_eq_two hp3 (x ^ 3 + a * x + b)
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul, mul_comm]
  omega

def badModP (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun ab =>
    4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0 ∨ 5 ∣ shortWCard p ab.1 ab.2

lemma card_badModP_le {p : ℕ} [Fact p.Prime] (hp : p ≡ 11 [MOD 20]) :
    3 * (badModP p).card ≤ 2 * p ^ 2 := by
  have hpmod : p % 20 = 11 := by
    change p % 20 = 11 % 20 at hp
    simpa using hp
  have hp11 : 11 ≤ p := by omega
  have hp3 : p % 4 = 3 := by omega
  have hp5 : p % 5 = 1 := by omega
  let Sing : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun ab => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0
  let S5 : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun ab => 5 ∣ shortWCard p ab.1 ab.2
  have hsub : badModP p ⊆ Sing ∪ S5 := by
    intro ab hab
    simp only [badModP, Sing, S5, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at hab ⊢
    exact hab
  have hSing_le : Sing.card ≤ p := by
    have h2 : (2 : ZMod p) ≠ 0 := zmod_nat_ne_zero_of_lt (n := 2) (by decide) (by omega)
    have h3 : (3 : ZMod p) ≠ 0 := zmod_nat_ne_zero_of_lt (n := 3) (by decide) (by omega)
    have himg : Sing ⊆ Finset.univ.image (fun t : ZMod p => (-3 * t ^ 2, 2 * t ^ 3)) := by
      intro ⟨a, b⟩ hab
      simp only [Sing, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      by_cases ha : a = 0
      · refine ⟨0, ?_⟩
        have h27 : (27 : ZMod p) ≠ 0 := by
          have : (27 : ZMod p) = (3 : ZMod p) ^ 3 := by norm_num
          rw [this]; exact pow_ne_zero 3 h3
        have hb0 : b = 0 := by
          rw [ha] at hab
          have : (27 : ZMod p) * b ^ 2 = 0 := by linear_combination hab
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left h27)
        simp [ha, hb0]
      · refine ⟨-3 * b / (2 * a), ?_⟩
        have h2a : (2 : ZMod p) * a ≠ 0 := mul_ne_zero h2 ha
        ext
        · dsimp
          field_simp [h2a]
          linear_combination -hab
        · dsimp
          field_simp [h2a]
          linear_combination -b * hab
    calc Sing.card ≤ (Finset.univ.image (fun t : ZMod p => (-3 * t ^ 2, 2 * t ^ 3))).card :=
          Finset.card_le_card himg
      _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_image_le
      _ = p := by simp [ZMod.card]
  have hS5_le : 2 * S5.card ≤ p ^ 2 := by
    let S5' : Finset (ZMod p × ZMod p) := S5.image fun ab => (ab.1, -ab.2)
    have hcard_eq : S5'.card = S5.card := by
      refine Finset.card_image_of_injective S5 ?_
      intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      simp only [Prod.mk.injEq, neg_inj] at h
      exact Prod.ext h.1 h.2
    have hdisj : Disjoint S5 S5' := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [S5', Finset.mem_image, S5, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h2 with ⟨⟨a', b'⟩, h5', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hsum := shortWCard_add_neg_twist hp3 a' b'
      have hdvd_sum : 5 ∣ 2 * (p + 1) := by
        rw [← hsum]
        exact Nat.dvd_add h5' h1
      omega
    have htot : S5.card + S5'.card ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have huniv : (Finset.univ : Finset (ZMod p × ZMod p)).card = p ^ 2 := by
      simp [ZMod.card, sq]
    omega
  have hbad_le : (badModP p).card ≤ Sing.card + S5.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le Sing S5)
  nlinarith

/- Part 5: CRT counting, interval residue bound, and heightLE lower bound -/

lemma card_Icc_zmod_le (X M : ℕ) (hM : 0 < M) (r : ZMod M) :
    ((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter fun z : ℤ => (z : ZMod M) = r).card ≤
      (2 * X) / M + 1 := by
  let S := (Finset.Icc (-(X : ℤ)) (X : ℤ)).filter fun z : ℤ => (z : ZMod M) = r
  have hmaps : ∀ z ∈ S, (z + X).toNat / M ∈ Finset.range ((2 * X) / M + 1) := by
    intro z hz
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hz
    rw [Finset.mem_range]
    have hle : (z + X).toNat ≤ 2 * X := by omega
    have hdiv : (z + X).toNat / M ≤ (2 * X) / M := Nat.div_le_div_right hle
    omega
  have hinj : Set.InjOn (fun z : ℤ => (z + X).toNat / M) (S : Set ℤ) := by
    intro z1 hz1 z2 hz2 hdiv
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hz1 hz2
    have hmod_eq : ((z1 + X).toNat : ZMod M) = ((z2 + X).toNat : ZMod M) := by
      have h1 : (((z1 + X).toNat : ℕ) : ℤ) = z1 + X := by omega
      have h2 : (((z2 + X).toNat : ℕ) : ℤ) = z2 + X := by omega
      have hc1 : ((z1 + X).toNat : ZMod M) = ((z1 + X : ℤ) : ZMod M) := by
        rw [← h1]; simp
      have hc2 : ((z2 + X).toNat : ZMod M) = ((z2 + X : ℤ) : ZMod M) := by
        rw [← h2]; simp
      rw [hc1, hc2]
      push_cast
      rw [hz1.2, hz2.2]
    have hval := congrArg ZMod.val hmod_eq
    have : NeZero M := ⟨hM.ne'⟩
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    have hdiv' : (z1 + X).toNat / M = (z2 + X).toNat / M := hdiv
    have hnat : (z1 + X).toNat = (z2 + X).toNat := by
      rw [← Nat.div_add_mod (z1 + X).toNat M, ← Nat.div_add_mod (z2 + X).toNat M, hdiv', hval]
    omega
  calc S.card ≤ (Finset.range ((2 * X) / M + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = (2 * X) / M + 1 := Finset.card_range _

lemma exists_cube_floor (H : ℕ) : ∃ X : ℕ, 4 * X ^ 3 ≤ H ∧ H < 4 * (X + 1) ^ 3 := by
  induction H with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ H ih =>
    rcases ih with ⟨X, hle, hlt⟩
    by_cases h : 4 * (X + 1) ^ 3 ≤ H + 1
    · refine ⟨X + 1, h, ?_⟩
      have hcube : (X + 1 + 1) ^ 3 = (X + 1) ^ 3 + 3 * (X + 1) ^ 2 + 3 * (X + 1) + 1 := by ring
      omega
    · exact ⟨X, by omega, by omega⟩

lemma exists_sq_floor (H : ℕ) : ∃ Y : ℕ, 27 * Y ^ 2 ≤ H ∧ H < 27 * (Y + 1) ^ 2 := by
  induction H with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ H ih =>
    rcases ih with ⟨Y, hle, hlt⟩
    by_cases h : 27 * (Y + 1) ^ 2 ≤ H + 1
    · refine ⟨Y + 1, h, ?_⟩
      nlinarith
    · exact ⟨Y, by omega, by omega⟩

lemma telescope_inv_sum (n : ℕ) :
    (∑ d ∈ Finset.Icc 2 n, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ))) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    by_cases hn1 : n = 1
    · subst hn1; simp
    have h2 : 2 ≤ n := by omega
    have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 2 n := by simp
    have hsum_exact : ∀ m : ℕ, 1 ≤ m →
        (∑ d ∈ Finset.Icc 2 m, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ))) = 1 - 1 / (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        have hm1 : 1 ≤ m := by omega
        have hI : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ihm hm1]
        have : m + 1 - 1 = m := by omega
        rw [this]
        ring
    rw [hsum_exact (n + 1) (by omega)]
    have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith

lemma heightLE_card_lower_bound (H X Y : ℕ)
    (hX : 4 * X ^ 3 ≤ H) (hY : 27 * Y ^ 2 ≤ H)
    (T : Finset RatEllipticCurve) (hT : (T : Set RatEllipticCurve) = heightLE H) :
    (1 / 2 : ℝ) * (X : ℝ) * (Y : ℝ) ≤ (T.card : ℝ) := by
  let Box : Finset (ℕ × ℕ) := Finset.Icc 1 X ×ˢ Finset.Icc 1 Y
  let GoodBox : Finset (ℕ × ℕ) :=
    Box.filter fun ab => ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ ab.1 ∧ p ^ 6 ∣ ab.2)
  let BadBox : Finset (ℕ × ℕ) :=
    Box.filter fun ab => ∃ p : ℕ, p.Prime ∧ p ^ 4 ∣ ab.1 ∧ p ^ 6 ∣ ab.2
  have hGood_le_T : GoodBox.card ≤ T.card := by
    have hinj : ∀ ab ∈ GoodBox, ∃ E ∈ T, E.A = (ab.1 : ℤ) ∧ E.B = (ab.2 : ℤ) := by
      intro ⟨a, b⟩ hab
      simp only [GoodBox, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
      rcases hab with ⟨⟨⟨ha1, haX⟩, ⟨hb1, hbY⟩⟩, hred⟩
      let E : RatEllipticCurve :=
        { A := (a : ℤ)
          B := (b : ℤ)
          reduced := by
            intro p hp ⟨hA, hB⟩
            apply hred p hp
            exact ⟨by exact_mod_cast hA, by exact_mod_cast hB⟩
          Δ_ne_zero := by
            have ha_pos : (0 : ℤ) < (a : ℤ) := by omega
            have hb_pos : (0 : ℤ) < (b : ℤ) := by omega
            have : (0 : ℤ) < 4 * (a : ℤ) ^ 3 + 27 * (b : ℤ) ^ 2 := by positivity
            linarith }
      have hmem : E ∈ heightLE H := by
        change max (4 * E.A.natAbs ^ 3) (27 * E.B.natAbs ^ 2) ≤ H
        have h1 : 4 * a ^ 3 ≤ H := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left haX 3)).trans hX
        have h2 : 27 * b ^ 2 ≤ H := (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hbY 2)).trans hY
        simpa [E] using max_le h1 h2
      exact ⟨E, Finset.mem_coe.mp (hT.symm ▸ hmem), rfl, rfl⟩
    let f : ℕ × ℕ → RatEllipticCurve := fun ab =>
      if h : ab ∈ GoodBox then (hinj ab h).choose else
        { A := 1, B := 0,
          reduced := by
            intro p hp ⟨hA, _⟩
            have hle : p ^ 4 ≤ 1 := by exact_mod_cast Int.le_of_dvd (by norm_num) hA
            have h1lt : 1 < p ^ 4 := one_lt_pow₀ hp.one_lt (by decide : 4 ≠ 0)
            omega
          Δ_ne_zero := by norm_num }
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro ab hab
      have hab' : ab ∈ GoodBox := Finset.mem_coe.mp hab
      simp only [f, dif_pos hab', Finset.mem_coe]
      exact (hinj ab hab').choose_spec.1
    · intro ab1 hab1 ab2 hab2 heq
      have hab1' : ab1 ∈ GoodBox := Finset.mem_coe.mp hab1
      have hab2' : ab2 ∈ GoodBox := Finset.mem_coe.mp hab2
      have h1 := (hinj ab1 hab1').choose_spec.2
      have h2 := (hinj ab2 hab2').choose_spec.2
      simp only [f, dif_pos hab1', dif_pos hab2'] at heq
      have hA : (ab1.1 : ℤ) = (ab2.1 : ℤ) := by rw [← h1.1, ← h2.1, heq]
      have hB : (ab1.2 : ℤ) = (ab2.2 : ℤ) := by rw [← h1.2, ← h2.2, heq]
      exact Prod.ext (by omega) (by omega)
  have hpart : Box.card ≤ GoodBox.card + BadBox.card := by
    have hsub : Box ⊆ GoodBox ∪ BadBox := by
      intro ab hab
      by_cases h : ∃ p : ℕ, p.Prime ∧ p ^ 4 ∣ ab.1 ∧ p ^ 6 ∣ ab.2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hab, h⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hab, fun p hp ⟨h1, h2⟩ => h ⟨p, hp, h1, h2⟩⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hBad_sub : BadBox ⊆ (Finset.Icc 2 X).biUnion fun d =>
      ((Finset.Icc 1 X).filter fun a => d ^ 4 ∣ a) ×ˢ
        ((Finset.Icc 1 Y).filter fun b => d ^ 6 ∣ b) := by
    intro ⟨a, b⟩ hab
    simp only [BadBox, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
    rcases hab with ⟨⟨⟨ha1, haX⟩, ⟨hb1, hbY⟩⟩, p, hp, hp4, hp6⟩
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have hle : p ^ 4 ≤ a := Nat.le_of_dvd (by omega) hp4
      have hp_le : p ≤ p ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) p
      exact ⟨hp.two_le, by omega⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨ha1, haX⟩, hp4⟩, ⟨⟨hb1, hbY⟩, hp6⟩⟩
  have hdiv_card : ∀ (N k : ℕ), 0 < k →
      ((Finset.Icc 1 N).filter fun a => k ∣ a).card ≤ N / k := by
    intro N k hk
    have hsub : ((Finset.Icc 1 N).filter fun a => k ∣ a) ⊆
        (Finset.Icc 1 (N / k)).image (fun m => k * m) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      rcases ha with ⟨⟨ha1, haN⟩, m, rfl⟩
      rw [Finset.mem_image]
      refine ⟨m, ?_, rfl⟩
      rw [Finset.mem_Icc]
      have hm1 : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this; omega
      have hmN : m ≤ N / k := (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact haN)
      exact ⟨hm1, hmN⟩
    calc ((Finset.Icc 1 N).filter fun a => k ∣ a).card
        ≤ ((Finset.Icc 1 (N / k)).image (fun m => k * m)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (N / k)).card := Finset.card_image_le
      _ = N / k := by simp
  have hBad_card : (BadBox.card : ℝ) ≤ (1 / 512 : ℝ) * (X : ℝ) * (Y : ℝ) := by
    have h1 : BadBox.card ≤ ∑ d ∈ Finset.Icc 2 X, (X / d ^ 4) * (Y / d ^ 6) := by
      calc BadBox.card
          ≤ ((Finset.Icc 2 X).biUnion fun d =>
              ((Finset.Icc 1 X).filter fun a => d ^ 4 ∣ a) ×ˢ
                ((Finset.Icc 1 Y).filter fun b => d ^ 6 ∣ b)).card := Finset.card_le_card hBad_sub
        _ ≤ ∑ d ∈ Finset.Icc 2 X,
              (((Finset.Icc 1 X).filter fun a => d ^ 4 ∣ a) ×ˢ
                ((Finset.Icc 1 Y).filter fun b => d ^ 6 ∣ b)).card := Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.Icc 2 X, (X / d ^ 4) * (Y / d ^ 6) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.card_product]
            have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
            exact Nat.mul_le_mul
              (hdiv_card X (d ^ 4) (pow_pos (by omega) 4))
              (hdiv_card Y (d ^ 6) (pow_pos (by omega) 6))
    have h1R : (BadBox.card : ℝ) ≤ ∑ d ∈ Finset.Icc 2 X,
        ((X / d ^ 4 : ℕ) : ℝ) * ((Y / d ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2R : (∑ d ∈ Finset.Icc 2 X, ((X / d ^ 4 : ℕ) : ℝ) * ((Y / d ^ 6 : ℕ) : ℝ)) ≤
        ∑ d ∈ Finset.Icc 2 X,
          ((1 / 512 : ℝ) * (X : ℝ) * (Y : ℝ)) * (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hdm1pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
      have hXdiv : ((X / d ^ 4 : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) ^ 4 := by
        rw [le_div_iff₀ (pow_pos hdpos 4)]
        exact_mod_cast Nat.div_mul_le_self X (d ^ 4)
      have hYdiv : ((Y / d ^ 6 : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) ^ 6 := by
        rw [le_div_iff₀ (pow_pos hdpos 6)]
        exact_mod_cast Nat.div_mul_le_self Y (d ^ 6)
      have hprod : ((X / d ^ 4 : ℕ) : ℝ) * ((Y / d ^ 6 : ℕ) : ℝ) ≤
          (X : ℝ) * (Y : ℝ) / (d : ℝ) ^ 10 := by
        have := mul_le_mul hXdiv hYdiv (by positivity) (by positivity)
        calc ((X / d ^ 4 : ℕ) : ℝ) * ((Y / d ^ 6 : ℕ) : ℝ)
            ≤ ((X : ℝ) / (d : ℝ) ^ 4) * ((Y : ℝ) / (d : ℝ) ^ 6) := this
          _ = (X : ℝ) * (Y : ℝ) / (d : ℝ) ^ 10 := by ring
      have hd10 : (512 : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 10 := by
        have hnat : 512 * d * (d - 1) ≤ d ^ 10 := by
          by_cases hd2eq : d = 2
          · subst hd2eq; norm_num
          · have hd3 : 3 ≤ d := by omega
            have h512 : 512 ≤ d ^ 8 :=
              (show 512 ≤ 3 ^ 8 by norm_num).trans (Nat.pow_le_pow_left hd3 8)
            have hdm1 : d - 1 ≤ d := Nat.sub_le d 1
            calc 512 * d * (d - 1) ≤ d ^ 8 * d * d :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right d h512) hdm1
              _ = d ^ 10 := by ring
        exact_mod_cast hnat
      have hdiff : 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) =
          1 / ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) := by
        have hsub : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
          have : (d - 1 : ℕ) + 1 = d := by omega
          have hR : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast this
          linarith
        field_simp [hdpos.ne', hdm1pos.ne']
        linarith
      rw [hdiff]
      have hinv : 1 / (d : ℝ) ^ 10 ≤ (1 / 512 : ℝ) * (1 / ((d : ℝ) * ((d - 1 : ℕ) : ℝ))) := by
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (pow_pos hdpos 10) (by positivity)]
        linarith
      have hXY0 : (0 : ℝ) ≤ (X : ℝ) * (Y : ℝ) := by positivity
      calc ((X / d ^ 4 : ℕ) : ℝ) * ((Y / d ^ 6 : ℕ) : ℝ)
          ≤ (X : ℝ) * (Y : ℝ) / (d : ℝ) ^ 10 := hprod
        _ = (X : ℝ) * (Y : ℝ) * (1 / (d : ℝ) ^ 10) := by ring
        _ ≤ (X : ℝ) * (Y : ℝ) * ((1 / 512 : ℝ) * (1 / ((d : ℝ) * ((d - 1 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left hinv hXY0
        _ = (1 / 512 : ℝ) * (X : ℝ) * (Y : ℝ) * (1 / ((d : ℝ) * ((d - 1 : ℕ) : ℝ))) := by ring
    calc (BadBox.card : ℝ)
        ≤ ∑ d ∈ Finset.Icc 2 X,
            ((1 / 512 : ℝ) * (X : ℝ) * (Y : ℝ)) * (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) :=
          h1R.trans h2R
      _ = ((1 / 512 : ℝ) * (X : ℝ) * (Y : ℝ)) *
            ∑ d ∈ Finset.Icc 2 X, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((1 / 512 : ℝ) * (X : ℝ) * (Y : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (telescope_inv_sum X) (by positivity)
      _ = (1 / 512 : ℝ) * (X : ℝ) * (Y : ℝ) := mul_one _
  have hBox_card : Box.card = X * Y := by simp [Box]
  have hpartR : (X : ℝ) * (Y : ℝ) ≤ (GoodBox.card : ℝ) + (BadBox.card : ℝ) := by
    have : X * Y ≤ GoodBox.card + BadBox.card := hBox_card ▸ hpart
    exact_mod_cast this
  have hGT : (GoodBox.card : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hGood_le_T
  have hXY0 : (0 : ℝ) ≤ (X : ℝ) * (Y : ℝ) := by positivity
  linarith

lemma exists_finset_primes_mod20 (k : ℕ) :
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ≡ 11 [MOD 20] := by
  have hinf : Set.Infinite {p : ℕ | p.Prime ∧ p ≡ 11 [MOD 20]} :=
    Nat.infinite_setOfPred_prime_and_modEq (by decide : 20 ≠ 0) (by decide : Nat.Coprime 11 20)
  obtain ⟨P, hPsub, hPcard⟩ := hinf.exists_subset_card_eq k
  exact ⟨P, hPcard, fun p hp => hPsub hp⟩

theorem sparsity_five_torsion :
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1.H2 := by
  intro ε hε
  have htend : Tendsto (fun k : ℕ => (18 : ℝ) * (2 / 3 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)).const_mul 18
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (18 : ℝ) * (2 / 3 : ℝ) ^ k ≤ ε := by
    have hev : ∀ᶠ k : ℕ in atTop, (18 : ℝ) * (2 / 3 : ℝ) ^ k < ε :=
      (tendsto_order.mp htend).2 ε hε
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨k, hk.le⟩
  obtain ⟨P, hPcard, hPspec⟩ := exists_finset_primes_mod20 k
  let M : ℕ := ∏ p ∈ P, p
  have hMpos : 0 < M := Finset.prod_pos fun p hp => (hPspec p hp).1.pos
  have : NeZero M := ⟨hMpos.ne'⟩
  have hcop : Pairwise (Function.onFun Nat.Coprime fun i : P => (i : ℕ)) := by
    intro i j hij
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Subtype.ext h)
    exact ((hPspec i.1 i.2).1.coprime_iff_not_dvd).mpr fun hdvd =>
      hne (((Nat.dvd_prime (hPspec j.1 j.2).1).mp hdvd).resolve_left (hPspec i.1 i.2).1.ne_one)
  let e : ZMod M ≃+* (∀ i : P, ZMod i.1) := by
    have hprod : M = ∏ i : P, (i : ℕ) := (Finset.prod_coe_sort P id).symm
    exact (ZMod.ringEquivCongr hprod).trans (ZMod.prodEquivPi (fun i : P => (i : ℕ)) hcop)
  let BadM : Finset (ZMod M × ZMod M) :=
    Finset.univ.filter fun ab =>
      ∀ i : P,
        letI : Fact (i.1.Prime) := ⟨(hPspec i.1 i.2).1⟩
        ((e ab.1 i), (e ab.2 i)) ∈ badModP i.1
  have hBadM_card : BadM.card = ∏ i : P,
      (letI : Fact (i.1.Prime) := ⟨(hPspec i.1 i.2).1⟩
       (badModP i.1).card) := by
    let ePair : (ZMod M × ZMod M) ≃ (∀ i : P, ZMod i.1 × ZMod i.1) :=
      (e.toEquiv.prodCongr e.toEquiv).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
    let target : Finset (∀ i : P, ZMod i.1 × ZMod i.1) :=
      Fintype.piFinset fun i : P =>
        letI : Fact (i.1.Prime) := ⟨(hPspec i.1 i.2).1⟩
        badModP i.1
    have hbij : BadM.card = target.card := by
      refine Finset.card_bij (fun ab _ => ePair ab) ?_ ?_ ?_
      · intro ab hab
        simp only [BadM, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        simp only [target, Fintype.mem_piFinset]
        intro i
        exact hab i
      · intro ab1 _ ab2 _ h
        exact ePair.injective h
      · intro f hf
        refine ⟨ePair.symm f, ?_, ePair.apply_symm_apply f⟩
        simp only [BadM, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [target, Fintype.mem_piFinset] at hf
        intro i
        have hi := ePair.apply_symm_apply f
        have hfi : ePair (ePair.symm f) i = f i := congrFun hi i
        simpa [ePair] using (hfi.symm ▸ hf i)
    rw [hbij, Fintype.card_piFinset]
  have hBadM_bound : (BadM.card : ℝ) ≤ (2 / 3 : ℝ) ^ k * (M : ℝ) ^ 2 := by
    rw [hBadM_card, Nat.cast_prod]
    have hprod_le : (∏ i : P,
        (letI : Fact (i.1.Prime) := ⟨(hPspec i.1 i.2).1⟩
         ((badModP i.1).card : ℝ))) ≤
        ∏ i : P, ((2 / 3 : ℝ) * ((i : ℕ) : ℝ) ^ 2) := by
      refine Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
      have : Fact (i.1.Prime) := ⟨(hPspec i.1 i.2).1⟩
      have h3 : (3 : ℝ) * ((badModP i.1).card : ℝ) ≤ 2 * ((i : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast card_badModP_le (hPspec i.1 i.2).2
      linarith
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hPcard] at hprod_le
    have hMprod : (∏ i : P, ((i : ℕ) : ℝ) ^ 2) = (M : ℝ) ^ 2 := by
      rw [Finset.prod_pow, ← Nat.cast_prod]
      congr 1
      exact_mod_cast Finset.prod_coe_sort P (fun x => x)
    rwa [hMprod] at hprod_le
  refine Filter.eventually_atTop.mpr ⟨max (4 * M ^ 3) (27 * M ^ 2), fun H hH T hT => ?_⟩
  obtain ⟨X, hXle, hXlt⟩ := exists_cube_floor H
  obtain ⟨Y, hYle, hYlt⟩ := exists_sq_floor H
  have hXM : M ≤ X := by
    by_contra hlt
    have h1 : X + 1 ≤ M := by omega
    have h2 : 4 * (X + 1) ^ 3 ≤ 4 * M ^ 3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 3)
    have h3 : 4 * M ^ 3 ≤ H := (le_max_left _ _).trans hH
    omega
  have hYM : M ≤ Y := by
    by_contra hlt
    have h1 : Y + 1 ≤ M := by omega
    have h2 : 27 * (Y + 1) ^ 2 ≤ 27 * M ^ 2 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h1 2)
    have h3 : 27 * M ^ 2 ≤ H := (le_max_right _ _).trans hH
    omega
  let Tors := T.filter fun E => ∃ P : E.toWeierstrass.Point, P ≠ 0 ∧ (5 : ℕ) • P = 0
  let BoxZ : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(Y : ℤ)) (Y : ℤ))
  let BadZ : Finset (ℤ × ℤ) := BoxZ.filter fun ab => ((ab.1 : ZMod M), (ab.2 : ZMod M)) ∈ BadM
  have hTors_le_BadZ : Tors.card ≤ BadZ.card := by
    refine Finset.card_le_card_of_injOn (fun E : RatEllipticCurve => (E.A, E.B)) ?_ ?_
    · intro E hE
      simp only [Tors, Finset.mem_coe, Finset.mem_filter] at hE
      rcases hE with ⟨hET, pt, hpt_ne, hpt5⟩
      have hmemH : E ∈ heightLE H := hT ▸ Finset.mem_coe.mpr hET
      have hA_le : E.A.natAbs ≤ X := by
        have h1 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hmemH
        by_contra hgt
        have h2 : X + 1 ≤ E.A.natAbs := by omega
        have h3 : 4 * (X + 1) ^ 3 ≤ 4 * E.A.natAbs ^ 3 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h2 3)
        omega
      have hB_le : E.B.natAbs ≤ Y := by
        have h1 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hmemH
        by_contra hgt
        have h2 : Y + 1 ≤ E.B.natAbs := by omega
        have h3 : 27 * (Y + 1) ^ 2 ≤ 27 * E.B.natAbs ^ 2 :=
          Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h2 2)
        omega
      obtain ⟨xq, yq, hqeq, hqpsi⟩ := rat_five_torsion_psi5 E pt hpt_ne hpt5
      obtain ⟨x0, y0, hieq, hipsi⟩ := rat_five_torsion_int E.A E.B xq yq hqeq hqpsi
      simp only [BadZ, BoxZ, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      simp only [BadM, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have : Fact (i.1.Prime) := ⟨(hPspec i.1 i.2).1⟩
      have heA : e (E.A : ZMod M) i = (E.A : ZMod i.1) := by
        have := map_intCast e E.A
        exact congrFun this i
      have heB : e (E.B : ZMod M) i = (E.B : ZMod i.1) := by
        have := map_intCast e E.B
        exact congrFun this i
      rw [heA, heB]
      simp only [badModP, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hD : 4 * (E.A : ZMod i.1) ^ 3 + 27 * (E.B : ZMod i.1) ^ 2 = 0
      · exact Or.inl hD
      · refine Or.inr ?_
        have hpmod : i.1 % 20 = 11 := by
          have h := (hPspec i.1 i.2).2
          change i.1 % 20 = 11 % 20 at h
          simpa using h
        have hp7 : 7 ≤ i.1 := by omega
        exact five_dvd_shortWCard_of_int_psi5 hp7 E.A E.B x0 y0 hieq hipsi hD
    · intro E1 _ E2 _ h
      rcases Prod.mk.inj h with ⟨hA, hB⟩
      cases E1; cases E2
      simp only at hA hB
      subst hA; subst hB; rfl
  have hBadZ_le : BadZ.card ≤ BadM.card * (((2 * X) / M + 1) * ((2 * Y) / M + 1)) := by
    have hsub : BadZ ⊆ BadM.biUnion fun r =>
        ((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter fun a : ℤ => (a : ZMod M) = r.1) ×ˢ
          ((Finset.Icc (-(Y : ℤ)) (Y : ℤ)).filter fun b : ℤ => (b : ZMod M) = r.2) := by
      intro ⟨a, b⟩ hab
      simp only [BadZ, BoxZ, Finset.mem_filter, Finset.mem_product] at hab
      rw [Finset.mem_biUnion]
      exact ⟨((a : ZMod M), (b : ZMod M)), hab.2, by
        simp [hab.1.1, hab.1.2]⟩
    calc BadZ.card
        ≤ (BadM.biUnion fun r =>
            ((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter fun a : ℤ => (a : ZMod M) = r.1) ×ˢ
              ((Finset.Icc (-(Y : ℤ)) (Y : ℤ)).filter fun b : ℤ => (b : ZMod M) = r.2)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ r ∈ BadM,
            (((Finset.Icc (-(X : ℤ)) (X : ℤ)).filter fun a : ℤ => (a : ZMod M) = r.1) ×ˢ
              ((Finset.Icc (-(Y : ℤ)) (Y : ℤ)).filter fun b : ℤ => (b : ZMod M) = r.2)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ BadM, (((2 * X) / M + 1) * ((2 * Y) / M + 1)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [Finset.card_product]
          exact Nat.mul_le_mul (card_Icc_zmod_le X M hMpos r.1) (card_Icc_zmod_le Y M hMpos r.2)
      _ = BadM.card * (((2 * X) / M + 1) * ((2 * Y) / M + 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hTorsR : (Tors.card : ℝ) ≤ (9 : ℝ) * (2 / 3 : ℝ) ^ k * (X : ℝ) * (Y : ℝ) := by
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
    have hXbound : (((2 * X) / M + 1 : ℕ) : ℝ) ≤ 3 * (X : ℝ) / (M : ℝ) := by
      have hdiv : (((2 * X) / M : ℕ) : ℝ) ≤ (2 * (X : ℝ)) / (M : ℝ) := by
        rw [le_div_iff₀ hMposR]
        exact_mod_cast Nat.div_mul_le_self (2 * X) M
      have h1le : (1 : ℝ) ≤ (X : ℝ) / (M : ℝ) := (one_le_div hMposR).mpr (Nat.cast_le.mpr hXM)
      have hsum : 2 * (X : ℝ) / (M : ℝ) + (X : ℝ) / (M : ℝ) = 3 * (X : ℝ) / (M : ℝ) := by ring
      push_cast
      linarith
    have hYbound : (((2 * Y) / M + 1 : ℕ) : ℝ) ≤ 3 * (Y : ℝ) / (M : ℝ) := by
      have hdiv : (((2 * Y) / M : ℕ) : ℝ) ≤ (2 * (Y : ℝ)) / (M : ℝ) := by
        rw [le_div_iff₀ hMposR]
        exact_mod_cast Nat.div_mul_le_self (2 * Y) M
      have h1le : (1 : ℝ) ≤ (Y : ℝ) / (M : ℝ) := (one_le_div hMposR).mpr (Nat.cast_le.mpr hYM)
      have hsum : 2 * (Y : ℝ) / (M : ℝ) + (Y : ℝ) / (M : ℝ) = 3 * (Y : ℝ) / (M : ℝ) := by ring
      push_cast
      linarith
    have hprod_xy : (((2 * X) / M + 1 : ℕ) : ℝ) * (((2 * Y) / M + 1 : ℕ) : ℝ) ≤
        9 * (X : ℝ) * (Y : ℝ) / (M : ℝ) ^ 2 := by
      calc (((2 * X) / M + 1 : ℕ) : ℝ) * (((2 * Y) / M + 1 : ℕ) : ℝ)
          ≤ (3 * (X : ℝ) / (M : ℝ)) * (3 * (Y : ℝ) / (M : ℝ)) :=
            mul_le_mul hXbound hYbound (by positivity) (by positivity)
        _ = 9 * (X : ℝ) * (Y : ℝ) / (M : ℝ) ^ 2 := by ring
    have hle1 : (Tors.card : ℝ) ≤ (BadM.card : ℝ) *
        ((((2 * X) / M + 1 : ℕ) : ℝ) * (((2 * Y) / M + 1 : ℕ) : ℝ)) := by
      exact_mod_cast hTors_le_BadZ.trans hBadZ_le
    calc (Tors.card : ℝ)
        ≤ ((2 / 3 : ℝ) ^ k * (M : ℝ) ^ 2) * (9 * (X : ℝ) * (Y : ℝ) / (M : ℝ) ^ 2) :=
          hle1.trans (mul_le_mul hBadM_bound hprod_xy (by positivity) (by positivity))
      _ = 9 * (2 / 3 : ℝ) ^ k * (X : ℝ) * (Y : ℝ) := by
          field_simp [hMposR.ne']
  have hTlow : (1 / 2 : ℝ) * (X : ℝ) * (Y : ℝ) ≤ (T.card : ℝ) :=
    heightLE_card_lower_bound H X Y hXle hYle T hT
  have hTnonneg : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg T.card
  have hstep1 : (Tors.card : ℝ) ≤ (18 : ℝ) * (2 / 3 : ℝ) ^ k * (T.card : ℝ) := by
    have hpow0 : (0 : ℝ) ≤ (18 : ℝ) * (2 / 3 : ℝ) ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_left hTlow hpow0
    linarith
  have hstep2 : (18 : ℝ) * (2 / 3 : ℝ) ^ k * (T.card : ℝ) ≤ ε * (T.card : ℝ) :=
    mul_le_mul_of_nonneg_right hk hTnonneg
  exact hstep1.trans hstep2

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1.H2 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H2.sparsity_five_torsion
