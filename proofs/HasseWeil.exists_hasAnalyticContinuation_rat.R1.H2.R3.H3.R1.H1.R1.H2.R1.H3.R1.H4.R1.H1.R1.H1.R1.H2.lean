import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Integral lifting by changing only a₄ and a₆

An increment u of a₄ changes −27 c₄ by 1296 u. An increment v of a₆
then changes −54 c₆ by 46656 v in addition to the term −3888 b₂ u.
Both required adjustments vanish at zero. Factoring out X and clearing
the remaining denominators gives a common dilation for the family.
-/

open Polynomial WeierstrassCurve

private lemma dilate (f : ℚ[X]) (h : f.eval 0 = 0) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ m : ℤ, d ∣ m →
      ∃ g : ℤ[X], g.eval 0 = 0 ∧ g.map (Int.castRingHom ℚ) = f.comp (C (m : ℚ) * X) := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero f).trans h)
  let p := IsLocalization.integerNormalization (nonZeroDivisors ℤ) u
  obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) u
  have hp : p.map (Int.castRingHom ℚ) = C (d : ℚ) * u := by
    rw [map_intCast]
    rw [zsmul_eq_mul] at he
    exact he
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rintro m ⟨k, rfl⟩
  refine ⟨C k * X * p.comp (C (d * k) * X), by simp, ?_⟩
  rw [hu, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, hp, mul_comp,
    C_comp, mul_comp, X_comp]
  simp only [Int.coe_castRingHom, Int.cast_mul, C_mul]
  ring

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro W a b ha hb
  let u := C (1 / 1296 : ℚ) * (a - C (a.eval 0))
  let v := C (1 / 46656 : ℚ) * (b - C (b.eval 0) + 3888 * C (W.b₂ : ℚ) * u)
  have h0 : u.eval 0 = 0 := by simp [u]
  have h1 : v.eval 0 = 0 := by simp [v, h0]
  obtain ⟨j, hj, hu⟩ := dilate u h0
  obtain ⟨k, hk, hv⟩ := dilate v h1
  let n := j * k
  let m := (n : ℚ)
  let q := C m * X
  obtain ⟨r, hr, hrm⟩ := hu n (dvd_mul_right _ _)
  obtain ⟨s, hs, hsm⟩ := hv n (dvd_mul_left _ _)
  let F : WeierstrassCurve ℤ[X] :=
    ⟨C W.a₁, C W.a₂, C W.a₃, C W.a₄ + r, C W.a₆ + s⟩
  have hm : m ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero hj hk)
  refine ⟨m, F, hm, ?_, ?_, ?_⟩
  · ext <;> simp [F, hr, hs, WeierstrassCurve.map]
  · have hc : F.c₄ = C W.c₄ - 48 * r := by
      simp only [F, c₄, b₂, b₄, map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    have he : 1296 * u = a + 27 * C (W.c₄ : ℚ) := by
      have e : (1296 : ℚ[X]) * C (1 / 1296 : ℚ) = 1 := by
        rw [← C_ofNat, ← C_mul]; norm_num
      unfold u
      rw [← mul_assoc, e, one_mul, ha, map_mul, map_neg, map_ofNat]
      ring
    have he' := congrArg (fun g : ℚ[X] => g.comp q) he
    simp only [mul_comp, ofNat_comp, add_comp, C_comp] at he'
    rw [hc, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_ofNat, hrm]
    change a.comp q = -27 * (C (W.c₄ : ℚ) - 48 * u.comp q)
    linear_combination -he'
  · have hc : F.c₆ = C W.c₆ + 72 * C W.b₂ * r - 864 * s := by
      simp only [F, c₆, b₂, b₄, b₆, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
      ring
    have he : 46656 * v = b + 54 * C (W.c₆ : ℚ) + 3888 * C (W.b₂ : ℚ) * u := by
      have e : (46656 : ℚ[X]) * C (1 / 46656 : ℚ) = 1 := by
        rw [← C_ofNat, ← C_mul]; norm_num
      unfold v
      rw [← mul_assoc, e, one_mul, hb, map_mul, map_neg, map_ofNat]
      ring
    have he' := congrArg (fun g : ℚ[X] => g.comp q) he
    simp only [mul_comp, ofNat_comp, add_comp, C_comp] at he'
    simp only [hc, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_ofNat, hrm, hsm]
    change b.comp q =
      -54 * (C (W.c₆ : ℚ) + 72 * C (W.b₂ : ℚ) * u.comp q - 864 * v.comp q)
    linear_combination -he'
