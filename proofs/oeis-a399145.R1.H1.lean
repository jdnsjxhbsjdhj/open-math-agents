import OMAReductions.R_oeis_a399145_R1

/-
Problem: oeis-a399145, step R1.H1 (no three sides of distinct aligned regular polygons
inscribed in the unit circle, all with a vertex at 1, pass through a common interior point
of the three sides).
Source: https://oeis.org/A399145 and https://lefttosolve.com/p/oeis-a399145
Credit: @JinhyeokYun

Proof outline.
Put all vertices on the grid of N-th roots of unity, N = lcm(m, k, l); the side arcs are
a = N/m > b = N/k > c = N/l and gcd(a, b, c) = 1.
1. Geometry. A point of an open side satisfies the complex equation of the chord line,
   z + A * B * conj z = A + B, and has norm < 1. Conversely a point of the open disc on a
   chord line lies on the open chord. A line through two vertices of a regular polygon that
   meets an open side is the line of that side (lemma side_unique). Two crossing chords have
   properly overlapping arcs (lemma interlace).
2. Galois conjugation. Three concurrent chord lines give a vanishing 3 x 3 determinant, an
   integer polynomial relation in the primitive root. It survives the substitution of the
   root by its s-th power for s prime to N (equality of minimal polynomials). Taking
   s = 1 mod N/q for a prime q dividing two of the arcs, two chords stay fixed, so the common
   point lies on the conjugated chord of the third polygon; by step 1 this forces s = 1 or
   s = -1 modulo the size of that polygon (lemma galois_side).
3. Arithmetic (lemmas nt_core, nt_apply). Hence a prime q dividing two arcs is 2 with N/2
   odd, or q = 3 and the third polygon is the triangle. The triangle case forces the arcs
   b = 6 and c = 3, and two such sides cannot cross (lemma tri_contra). Otherwise the arcs
   are pairwise coprime (a*b*c <= N) or exactly one pair has gcd 2 (a*b*c <= 2N and exactly
   one of the six chord endpoints is odd).
4. Analysis. For three concurrent chords with endpoints p1 < p2 < p3 < q1 < q2 < q3 the
   determinant factors, and taking norms gives
   sin(u t) sin(v t) sin(w t) = sin(x t) sin(y t) sin(z t), t = pi/N, with the six gaps
   u, x, v, y, w and z = u+x+v+y+w. Bounds for sin(s)/s and a polynomial inequality
   (lemma pi_poly) give 0 < x*y*z - u*v*w < kappa with kappa = 1 or 4 (lemma al_int).
   For kappa = 1 this is impossible for integers; for kappa = 4 both products are multiples
   of 4, because exactly one endpoint is odd. Lemma triple_contra assembles the cases.
-/

namespace OMA.P_oeis_a399145_R1_H1

section

/-- Polynomial inequality behind the size estimate (all coefficients of the difference are
positive after the shift to natural-number variables). -/
theorem pi_poly (W D X V Y : ℕ) :
    2 * ((X+1)*(Y+1)*((W+1+D)+((X+1)+(V+1)+(Y+1)+(W+1)))*
        (((X+1)+(V+1)+(Y+1)+(W+1))*(2*(W+1+D)+((X+1)+(V+1)+(Y+1)+(W+1))) + (X+1)*(X+1) + (Y+1)*(Y+1))
      + 4*((W+1+D)*(W+1+D) + (V+1)*(V+1) + (W+1)*(W+1)))
    < (((W+1+D)+(X+1)+(V+1))*((X+1)+(V+1)+(Y+1))*((V+1)+(Y+1)+(W+1)))^2 := by
  have key : (((W+1+D)+(X+1)+(V+1))*((X+1)+(V+1)+(Y+1))*((V+1)+(Y+1)+(W+1)))^2
      = 2 * ((X+1)*(Y+1)*((W+1+D)+((X+1)+(V+1)+(Y+1)+(W+1)))*
        (((X+1)+(V+1)+(Y+1)+(W+1))*(2*(W+1+D)+((X+1)+(V+1)+(Y+1)+(W+1))) + (X+1)*(X+1) + (Y+1)*(Y+1))
      + 4*((W+1+D)*(W+1+D) + (V+1)*(V+1) + (W+1)*(W+1)))
      + (D*(D*(V*(V*(V*(V + 4*Y + 12) + Y*(6*Y + 36) + 54) + Y*(Y*(4*Y + 36) + 104) + 104) + X*(V*(V*(2*V +
      6*Y + 18) + Y*(6*Y + 32) + 50) + X*(V*(V + 2*Y + 6) + Y*(Y + 2) + 5) + Y*(Y*(2*Y + 14) + 30) + 34)
      + Y*(Y*(Y*(Y + 12) + 50) + 88) + 57) + V*(V*(V*(V*(2*V + 8*Y + 30) + Y*(12*Y + 96) + 180) +
      Y*(Y*(8*Y + 108) + 426) + 534) + Y*(Y*(Y*(2*Y + 48) + 312) + 796) + 754) + X*(V*(V*(V*(6*V + 20*Y +
      72) + Y*(24*Y + 174) + 318) + Y*(Y*(12*Y + 132) + 460) + 580) + X*(V*(V*(6*V + 16*Y + 54) + Y*(14*Y
      + 84) + 150) + X*(V*(2*V + 4*Y + 12) + Y*(2*Y + 4) + 10) + Y*(Y*(4*Y + 30) + 64) + 94) +
      Y*(Y*(Y*(2*Y + 28) + 136) + 276) + 294) + Y*(Y*(Y*(6*Y + 64) + 256) + 456) + 338) +
      V*(V*(V*(V*(V*(V + 4*Y + 18) + Y*(6*Y + 60) + 135) + Y*(Y*(4*Y + 72) + 358) + 538) + Y*(Y*(Y*(Y +
      36) + 318) + 1044) + 1177) + Y*(Y*(Y*(6*Y + 100) + 576) + 1404) + 1290) + W*(D*(D*(V*(V*(2*V + 6*Y
      + 18) + Y*(6*Y + 36) + 54) + X*(V*(4*V + 8*Y + 24) + X*(2*V + 2*Y + 6) + Y*(4*Y + 20) + 32) +
      Y*(Y*(2*Y + 18) + 50) + 50) + V*(V*(V*(6*V + 20*Y + 72) + Y*(24*Y + 180) + 324) + Y*(Y*(12*Y + 144)
      + 520) + 628) + X*(V*(V*(16*V + 40*Y + 144) + Y*(32*Y + 220) + 412) + X*(V*(14*V + 24*Y + 84) +
      X*(4*V + 4*Y + 12) + Y*(10*Y + 52) + 106) + Y*(Y*(8*Y + 76) + 232) + 324) + Y*(Y*(Y*(2*Y + 36) +
      196) + 432) + 382) + V*(V*(V*(V*(4*V + 14*Y + 60) + Y*(18*Y + 168) + 360) + Y*(Y*(10*Y + 162) +
      744) + 1068) + Y*(Y*(Y*(2*Y + 60) + 462) + 1372) + 1504) + W*(D*(D*(V*(V + 2*Y + 6) + X*(2*V + X +
      2*Y + 6) + Y*(Y + 6) + 9) + V*(V*(6*V + 16*Y + 54) + Y*(14*Y + 96) + 162) + X*(V*(14*V + 24*Y + 84)
      + X*(10*V + 2*X + 8*Y + 30) + Y*(10*Y + 58) + 112) + Y*(Y*(4*Y + 42) + 130) + 148) + V*(V*(V*(6*V +
      18*Y + 72) + Y*(19*Y + 162) + 324) + Y*(Y*(8*Y + 114) + 464) + 626) + W*(D*(V*(2*V + 4*Y + 12) +
      X*(4*V + 2*X + 4*Y + 12) + Y*(2*Y + 12) + 18) + V*(V*(4*V + 10*Y + 36) + Y*(8*Y + 60) + 108) +
      W*(V*(V + 2*Y + 6) + X*(2*V + X + 2*Y + 6) + Y*(Y + 6) + 9) + X*(V*(10*V + 16*Y + 60) + X*(8*V +
      2*X + 6*Y + 24) + Y*(6*Y + 36) + 78) + Y*(Y*(2*Y + 24) + 78) + 96) + X*(V*(V*(18*V + 40*Y + 162) +
      Y*(28*Y + 218) + 464) + X*(V*(19*V + 28*Y + 114) + X*(8*V + X + 6*Y + 24) + Y*(10*Y + 62) + 149) +
      Y*(Y*(6*Y + 62) + 214) + 362) + Y*(Y*(Y*(Y + 24) + 149) + 362) + 368) + X*(V*(V*(V*(14*V + 40*Y +
      168) + Y*(40*Y + 348) + 744) + Y*(Y*(16*Y + 216) + 916) + 1372) + X*(V*(V*(18*V + 40*Y + 162) +
      Y*(28*Y + 216) + 462) + X*(V*(10*V + 16*Y + 60) + X*(2*V + 2*Y + 6) + Y*(6*Y + 32) + 74) +
      Y*(Y*(6*Y + 60) + 196) + 346) + Y*(Y*(Y*(2*Y + 32) + 196) + 524) + 726) + Y*(Y*(Y*(6*Y + 74) + 346)
      + 726) + 656) + X*(V*(V*(V*(V*(4*V + 14*Y + 60) + Y*(18*Y + 166) + 358) + Y*(Y*(10*Y + 156) + 714)
      + 1044) + Y*(Y*(Y*(2*Y + 52) + 402) + 1220) + 1404) + X*(V*(V*(V*(6*V + 18*Y + 72) + Y*(19*Y + 156)
      + 318) + Y*(Y*(8*Y + 102) + 402) + 576) + X*(V*(V*(4*V + 10*Y + 36) + Y*(8*Y + 52) + 100) + X*(V*(V
      + 2*Y + 6) + Y*(Y + 2) + 5) + Y*(Y*(2*Y + 16) + 34) + 60) + Y*(Y*(Y*(Y + 16) + 87) + 194) + 270) +
      Y*(Y*(Y*(2*Y + 34) + 194) + 462) + 540) + Y*(Y*(Y*(5*Y + 60) + 270) + 540) + 445) := by
    ring
  rw [key]
  have hpos : 0 < D*(D*(V*(V*(V*(V + 4*Y + 12) + Y*(6*Y + 36) + 54) + Y*(Y*(4*Y + 36) + 104) + 104) + X*(V*(V*(2*V +
      6*Y + 18) + Y*(6*Y + 32) + 50) + X*(V*(V + 2*Y + 6) + Y*(Y + 2) + 5) + Y*(Y*(2*Y + 14) + 30) + 34)
      + Y*(Y*(Y*(Y + 12) + 50) + 88) + 57) + V*(V*(V*(V*(2*V + 8*Y + 30) + Y*(12*Y + 96) + 180) +
      Y*(Y*(8*Y + 108) + 426) + 534) + Y*(Y*(Y*(2*Y + 48) + 312) + 796) + 754) + X*(V*(V*(V*(6*V + 20*Y +
      72) + Y*(24*Y + 174) + 318) + Y*(Y*(12*Y + 132) + 460) + 580) + X*(V*(V*(6*V + 16*Y + 54) + Y*(14*Y
      + 84) + 150) + X*(V*(2*V + 4*Y + 12) + Y*(2*Y + 4) + 10) + Y*(Y*(4*Y + 30) + 64) + 94) +
      Y*(Y*(Y*(2*Y + 28) + 136) + 276) + 294) + Y*(Y*(Y*(6*Y + 64) + 256) + 456) + 338) +
      V*(V*(V*(V*(V*(V + 4*Y + 18) + Y*(6*Y + 60) + 135) + Y*(Y*(4*Y + 72) + 358) + 538) + Y*(Y*(Y*(Y +
      36) + 318) + 1044) + 1177) + Y*(Y*(Y*(6*Y + 100) + 576) + 1404) + 1290) + W*(D*(D*(V*(V*(2*V + 6*Y
      + 18) + Y*(6*Y + 36) + 54) + X*(V*(4*V + 8*Y + 24) + X*(2*V + 2*Y + 6) + Y*(4*Y + 20) + 32) +
      Y*(Y*(2*Y + 18) + 50) + 50) + V*(V*(V*(6*V + 20*Y + 72) + Y*(24*Y + 180) + 324) + Y*(Y*(12*Y + 144)
      + 520) + 628) + X*(V*(V*(16*V + 40*Y + 144) + Y*(32*Y + 220) + 412) + X*(V*(14*V + 24*Y + 84) +
      X*(4*V + 4*Y + 12) + Y*(10*Y + 52) + 106) + Y*(Y*(8*Y + 76) + 232) + 324) + Y*(Y*(Y*(2*Y + 36) +
      196) + 432) + 382) + V*(V*(V*(V*(4*V + 14*Y + 60) + Y*(18*Y + 168) + 360) + Y*(Y*(10*Y + 162) +
      744) + 1068) + Y*(Y*(Y*(2*Y + 60) + 462) + 1372) + 1504) + W*(D*(D*(V*(V + 2*Y + 6) + X*(2*V + X +
      2*Y + 6) + Y*(Y + 6) + 9) + V*(V*(6*V + 16*Y + 54) + Y*(14*Y + 96) + 162) + X*(V*(14*V + 24*Y + 84)
      + X*(10*V + 2*X + 8*Y + 30) + Y*(10*Y + 58) + 112) + Y*(Y*(4*Y + 42) + 130) + 148) + V*(V*(V*(6*V +
      18*Y + 72) + Y*(19*Y + 162) + 324) + Y*(Y*(8*Y + 114) + 464) + 626) + W*(D*(V*(2*V + 4*Y + 12) +
      X*(4*V + 2*X + 4*Y + 12) + Y*(2*Y + 12) + 18) + V*(V*(4*V + 10*Y + 36) + Y*(8*Y + 60) + 108) +
      W*(V*(V + 2*Y + 6) + X*(2*V + X + 2*Y + 6) + Y*(Y + 6) + 9) + X*(V*(10*V + 16*Y + 60) + X*(8*V +
      2*X + 6*Y + 24) + Y*(6*Y + 36) + 78) + Y*(Y*(2*Y + 24) + 78) + 96) + X*(V*(V*(18*V + 40*Y + 162) +
      Y*(28*Y + 218) + 464) + X*(V*(19*V + 28*Y + 114) + X*(8*V + X + 6*Y + 24) + Y*(10*Y + 62) + 149) +
      Y*(Y*(6*Y + 62) + 214) + 362) + Y*(Y*(Y*(Y + 24) + 149) + 362) + 368) + X*(V*(V*(V*(14*V + 40*Y +
      168) + Y*(40*Y + 348) + 744) + Y*(Y*(16*Y + 216) + 916) + 1372) + X*(V*(V*(18*V + 40*Y + 162) +
      Y*(28*Y + 216) + 462) + X*(V*(10*V + 16*Y + 60) + X*(2*V + 2*Y + 6) + Y*(6*Y + 32) + 74) +
      Y*(Y*(6*Y + 60) + 196) + 346) + Y*(Y*(Y*(2*Y + 32) + 196) + 524) + 726) + Y*(Y*(Y*(6*Y + 74) + 346)
      + 726) + 656) + X*(V*(V*(V*(V*(4*V + 14*Y + 60) + Y*(18*Y + 166) + 358) + Y*(Y*(10*Y + 156) + 714)
      + 1044) + Y*(Y*(Y*(2*Y + 52) + 402) + 1220) + 1404) + X*(V*(V*(V*(6*V + 18*Y + 72) + Y*(19*Y + 156)
      + 318) + Y*(Y*(8*Y + 102) + 402) + 576) + X*(V*(V*(4*V + 10*Y + 36) + Y*(8*Y + 52) + 100) + X*(V*(V
      + 2*Y + 6) + Y*(Y + 2) + 5) + Y*(Y*(2*Y + 16) + 34) + 60) + Y*(Y*(Y*(Y + 16) + 87) + 194) + 270) +
      Y*(Y*(Y*(2*Y + 34) + 194) + 462) + 540) + Y*(Y*(Y*(5*Y + 60) + 270) + 540) + 445 := by
    positivity
  omega

end

section
open Real

/-- The quotient `sin t / t`. -/
noncomputable def sc (t : ℝ) : ℝ := Real.sin t / t

theorem sc_lt_one {t : ℝ} (ht : 0 < t) : sc t < 1 := by
  unfold sc
  rw [div_lt_one ht]
  exact Real.sin_lt ht

theorem sc_pos {t : ℝ} (ht : 0 < t) (ht' : t < π) : 0 < sc t :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi ht ht') ht

theorem sc_ge {t : ℝ} (ht : 0 < t) : 1 - t ^ 2 / 6 ≤ sc t := by
  unfold sc
  rw [le_div_iff₀ ht]
  have h := Real.sin_ge_sub_cube ht.le
  have e : (1 - t ^ 2 / 6) * t = t - t ^ 3 / 6 := by ring
  rw [e]
  exact h

theorem sc_mul_self {t : ℝ} (ht : 0 < t) : sc t * t = Real.sin t := by
  unfold sc
  field_simp

theorem deriv_aux : deriv (fun t : ℝ => Real.sin t + t ^ 3 / 6) = fun t => Real.cos t + t ^ 2 / 2 := by
  funext t
  simp (disch := fun_prop)
  ring

theorem convex_aux : ConvexOn ℝ (Set.Ici (0:ℝ)) (fun t : ℝ => Real.sin t + t ^ 3 / 6) := by
  apply convexOn_of_deriv2_nonneg (convex_Ici 0)
  · fun_prop
  · fun_prop
  · rw [deriv_aux]
    fun_prop
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : (0:ℝ) < x := hx
    have hd2 : deriv (fun t : ℝ => Real.cos t + t ^ 2 / 2) x = - Real.sin x + x := by
      simp (disch := fun_prop)
      ring
    have e : deriv^[2] (fun t : ℝ => Real.sin t + t ^ 3 / 6) x
        = deriv (deriv (fun t : ℝ => Real.sin t + t ^ 3 / 6)) x := rfl
    rw [e, deriv_aux, hd2]
    have := Real.sin_lt hx0
    linarith

theorem sin_two_point {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (a + d) * Real.sin a - a * Real.sin (a + d) ≤ a * (a + d) * ((a + d) ^ 2 - a ^ 2) / 6 := by
  have hpos : 0 < a + d := by linarith
  have h := convex_aux.2 (show (0:ℝ) ∈ Set.Ici (0:ℝ) by simp)
    (show a + d ∈ Set.Ici (0:ℝ) from hpos.le)
    (show 0 ≤ d / (a + d) by positivity) (show 0 ≤ a / (a + d) by positivity) (by field_simp; ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at h
  have e : a / (a + d) * (a + d) = a := by field_simp
  rw [e] at h
  have h2 : (a + d) * (Real.sin a + a ^ 3 / 6) ≤ a * (Real.sin (a + d) + (a + d) ^ 3 / 6) := by
    have h3 := mul_le_mul_of_nonneg_left h hpos.le
    have e2 : (a + d) * (d / (a + d) * (0 ^ 3 / 6) + a / (a + d) * (Real.sin (a + d) + (a + d) ^ 3 / 6))
        = a * (Real.sin (a + d) + (a + d) ^ 3 / 6) := by
      field_simp
      ring
    rw [e2] at h3
    exact h3
  nlinarith [h2]

theorem sc_sub_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    sc a - sc (a + d) ≤ ((a + d) ^ 2 - a ^ 2) / 6 := by
  have hpos : 0 < a + d := by linarith
  have h := sin_two_point ha hd
  unfold sc
  rw [div_sub_div _ _ ha.ne' hpos.ne', div_le_iff₀ (by positivity)]
  nlinarith [h]

theorem mul_cos_le_sin {t : ℝ} (h1 : 0 < t) (h2 : t < π / 2) : t * Real.cos t ≤ Real.sin t := by
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have h := Real.lt_tan h1 h2
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at h
  exact h.le

theorem sc_add_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < π / 2) :
    sc (a + b) ≤ sc a * sc b := by
  have hpos : 0 < a + b := by linarith
  have h1 := mul_cos_le_sin ha (by linarith)
  have h2 := mul_cos_le_sin hb (by linarith)
  have hsa : 0 ≤ Real.sin a := (Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])).le
  have hsb : 0 ≤ Real.sin b := (Real.sin_pos_of_pos_of_lt_pi hb (by linarith [Real.pi_pos])).le
  unfold sc
  rw [div_mul_div_comm, div_le_div_iff₀ hpos (by positivity), Real.sin_add]
  nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg ha.le hsa),
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hb.le hsb)]

end

section
open Real

theorem unit_mul_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  have h := mul_le_mul ha1 hb1 hb0 (by norm_num : (0:ℝ) ≤ 1)
  have := mul_nonneg ha0 hb0
  linarith

theorem unit_one_sub_mul {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ 1 - a * b ∧ 1 - a * b ≤ (1 - a) + (1 - b) := by
  have h1 := unit_mul_le ha0 ha1 hb0 hb1
  have h2 : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
  constructor
  · linarith
  · nlinarith

theorem unit_one_sub_mul3 {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 1 - a * b * c ≤ (1 - a) + (1 - b) + (1 - c) := by
  have h1 := unit_one_sub_mul ha0 ha1 hb0 hb1
  have h2 := unit_mul_le ha0 ha1 hb0 hb1
  have h3 : 0 ≤ a * b := mul_nonneg ha0 hb0
  have h4 := unit_one_sub_mul h3 h2 hc0 hc1
  linarith [h1.2, h4.2]

theorem unit_mul3_le {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : a * b * c ≤ a := by
  have h2 := unit_mul_le hb0 hb1 hc0 hc1
  have : a * b * c = a * (b * c) := by ring
  rw [this]
  exact mul_le_of_le_one_right ha0 h2

theorem unit_mul_le_of {s t r : ℝ} (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (htr : t ≤ r) :
    s * t ≤ r := by
  have : s * t ≤ 1 * t := mul_le_mul_of_nonneg_right hs1 ht0
  linarith

set_option maxHeartbeats 1000000 in
/-- Real-variable core: the product equation forces `uvw < xyz` and bounds the difference. -/
theorem al_real {θ u v w x y : ℝ} (hθ : 0 < θ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hx : 0 < x) (hy : 0 < y) (hz : (u + x + v + y + w) * θ < π / 2)
    (heq : Real.sin (u * θ) * Real.sin (v * θ) * Real.sin (w * θ)
      = Real.sin (x * θ) * Real.sin (y * θ) * Real.sin ((u + x + v + y + w) * θ)) :
    u * v * w < x * y * (u + x + v + y + w) ∧
    (x * y * (u + x + v + y + w) - u * v * w) * (1 - θ ^ 2 * (u ^ 2 + v ^ 2 + w ^ 2) / 6)
      ≤ x * y * (u + x + v + y + w) * (θ ^ 2 * ((u + x + v + y + w) ^ 2 - u ^ 2 + x ^ 2 + y ^ 2) / 6) := by
  have hpi := Real.pi_pos
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = u + x + v + y + w := ⟨_, rfl⟩
  rw [← hzdef] at hz heq ⊢
  have hzpos : 0 < z := by rw [hzdef]; positivity
  have hut : 0 < u * θ := mul_pos hu hθ
  have hvt : 0 < v * θ := mul_pos hv hθ
  have hwt : 0 < w * θ := mul_pos hw hθ
  have hxt : 0 < x * θ := mul_pos hx hθ
  have hyt : 0 < y * θ := mul_pos hy hθ
  have hzt : 0 < z * θ := mul_pos hzpos hθ
  have huvw : 0 < (u + v + w) * θ := mul_pos (by linarith) hθ
  have hxy : 0 < (x + y) * θ := mul_pos (by linarith) hθ
  have huv : 0 < (u + v) * θ := mul_pos (by linarith) hθ
  have hzexp : z * θ = u * θ + x * θ + v * θ + y * θ + w * θ := by rw [hzdef]; ring
  have euvw : (u + v + w) * θ = u * θ + v * θ + w * θ := by ring
  have exy : (x + y) * θ = x * θ + y * θ := by ring
  have euv : (u + v) * θ = u * θ + v * θ := by ring
  -- the equation in sinc form
  have key : (u * v * w) * (sc (u * θ) * sc (v * θ) * sc (w * θ))
      = (x * y * z) * (sc (x * θ) * sc (y * θ) * sc (z * θ)) := by
    have h3 : 0 < θ ^ 3 := pow_pos hθ 3
    apply mul_left_cancel₀ h3.ne'
    have e1 : θ ^ 3 * ((u * v * w) * (sc (u * θ) * sc (v * θ) * sc (w * θ)))
        = (sc (u * θ) * (u * θ)) * (sc (v * θ) * (v * θ)) * (sc (w * θ) * (w * θ)) := by ring
    have e2 : θ ^ 3 * ((x * y * z) * (sc (x * θ) * sc (y * θ) * sc (z * θ)))
        = (sc (x * θ) * (x * θ)) * (sc (y * θ) * (y * θ)) * (sc (z * θ) * (z * θ)) := by ring
    rw [e1, e2, sc_mul_self hut, sc_mul_self hvt, sc_mul_self hwt, sc_mul_self hxt,
      sc_mul_self hyt, sc_mul_self hzt]
    exact heq
  have su_pos := sc_pos hut (by linarith)
  have sv_pos := sc_pos hvt (by linarith)
  have sw_pos := sc_pos hwt (by linarith)
  have sx_pos := sc_pos hxt (by linarith)
  have sy_pos := sc_pos hyt (by linarith)
  have sz_pos := sc_pos hzt (by linarith)
  have su_lt := sc_lt_one hut
  have sv_lt := sc_lt_one hvt
  have sw_lt := sc_lt_one hwt
  have sx_lt := sc_lt_one hxt
  have sy_lt := sc_lt_one hyt
  have sz_lt := sc_lt_one hzt
  have su_ge := sc_ge hut
  have sv_ge := sc_ge hvt
  have sw_ge := sc_ge hwt
  have sx_ge := sc_ge hxt
  have sy_ge := sc_ge hyt
  have h1 : sc (z * θ) ≤ sc ((u + v + w) * θ) * sc ((x + y) * θ) := by
    have h := sc_add_le huvw hxy (by linarith)
    have e : (u + v + w) * θ + (x + y) * θ = z * θ := by rw [hzdef]; ring
    rw [e] at h
    exact h
  have h2 : sc ((u + v + w) * θ) ≤ sc ((u + v) * θ) * sc (w * θ) := by
    have h := sc_add_le huv hwt (by linarith)
    have e : (u + v) * θ + w * θ = (u + v + w) * θ := by ring
    rw [e] at h
    exact h
  have h3 : sc ((u + v) * θ) ≤ sc (u * θ) * sc (v * θ) := by
    have h := sc_add_le hut hvt (by linarith)
    have e : u * θ + v * θ = (u + v) * θ := by ring
    rw [e] at h
    exact h
  have h4 : sc ((x + y) * θ) < 1 := sc_lt_one hxy
  have h5 : 0 < sc ((u + v + w) * θ) := sc_pos huvw (by linarith)
  have hsub : sc (u * θ) - sc (z * θ) ≤ ((z * θ) ^ 2 - (u * θ) ^ 2) / 6 := by
    have hd : 0 < (z - u) * θ := mul_pos (by rw [hzdef]; linarith) hθ
    have h := sc_sub_le hut hd
    have e : u * θ + (z - u) * θ = z * θ := by ring
    rw [e] at h
    exact h
  generalize sc (u * θ) = su at *
  generalize sc (v * θ) = sv at *
  generalize sc (w * θ) = sw at *
  generalize sc (x * θ) = sx at *
  generalize sc (y * θ) = sy at *
  generalize sc (z * θ) = sz at *
  generalize sc ((u + v + w) * θ) = s3 at *
  generalize sc ((x + y) * θ) = s2 at *
  generalize sc ((u + v) * θ) = s1 at *
  have hSL : s3 ≤ su * sv * sw :=
    le_trans h2 (mul_le_mul_of_nonneg_right h3 sw_pos.le)
  have hSR : sx * sy * sz ≤ sz := by
    have := unit_mul3_le sz_pos.le sx_pos.le sx_lt.le sy_pos.le sy_lt.le
    linarith [show sx * sy * sz = sz * sx * sy by ring]
  have hlt : sx * sy * sz < su * sv * sw := by
    have : s3 * s2 < s3 * 1 := mul_lt_mul_of_pos_left h4 h5
    linarith
  have hSLpos : 0 < su * sv * sw := mul_pos (mul_pos su_pos sv_pos) sw_pos
  have hQpos : 0 < x * y * z := mul_pos (mul_pos hx hy) hzpos
  have hPQ : u * v * w < x * y * z := by
    by_contra hcon
    have hcon' : x * y * z ≤ u * v * w := not_lt.mp hcon
    have : (x * y * z) * (sx * sy * sz) < (u * v * w) * (su * sv * sw) :=
      calc (x * y * z) * (sx * sy * sz) < (x * y * z) * (su * sv * sw) :=
            mul_lt_mul_of_pos_left hlt hQpos
        _ ≤ (u * v * w) * (su * sv * sw) := mul_le_mul_of_nonneg_right hcon' hSLpos.le
    linarith
  refine ⟨hPQ, ?_⟩
  have hxyu := unit_one_sub_mul sx_pos.le sx_lt.le sy_pos.le sy_lt.le
  have hdiff : su * sv * sw - sx * sy * sz
      ≤ θ ^ 2 * (z ^ 2 - u ^ 2 + x ^ 2 + y ^ 2) / 6 := by
    have a1 : su * sv * sw ≤ su := unit_mul3_le su_pos.le sv_pos.le sv_lt.le sw_pos.le sw_lt.le
    have a2 : sz * (1 - sx * sy) ≤ (x * θ) ^ 2 / 6 + (y * θ) ^ 2 / 6 :=
      unit_mul_le_of sz_lt.le hxyu.1 (by linarith [hxyu.2])
    have e : θ ^ 2 * (z ^ 2 - u ^ 2 + x ^ 2 + y ^ 2) / 6
        = ((z * θ) ^ 2 - (u * θ) ^ 2) / 6 + ((x * θ) ^ 2 / 6 + (y * θ) ^ 2 / 6) := by ring
    rw [e]
    linarith [show sz * (1 - sx * sy) = sz - sx * sy * sz by ring]
  have hSLge : 1 - θ ^ 2 * (u ^ 2 + v ^ 2 + w ^ 2) / 6 ≤ su * sv * sw := by
    have b := unit_one_sub_mul3 su_pos.le su_lt.le sv_pos.le sv_lt.le sw_pos.le sw_lt.le
    have e : θ ^ 2 * (u ^ 2 + v ^ 2 + w ^ 2) / 6
        = (u * θ) ^ 2 / 6 + (v * θ) ^ 2 / 6 + (w * θ) ^ 2 / 6 := by ring
    rw [e]
    linarith
  have hid : (x * y * z - u * v * w) * (su * sv * sw)
      = x * y * z * (su * sv * sw - sx * sy * sz) := by
    linear_combination -key
  calc (x * y * z - u * v * w) * (1 - θ ^ 2 * (u ^ 2 + v ^ 2 + w ^ 2) / 6)
      ≤ (x * y * z - u * v * w) * (su * sv * sw) :=
        mul_le_mul_of_nonneg_left hSLge (by linarith)
    _ = x * y * z * (su * sv * sw - sx * sy * sz) := hid
    _ ≤ x * y * z * (θ ^ 2 * (z ^ 2 - u ^ 2 + x ^ 2 + y ^ 2) / 6) :=
        mul_le_mul_of_nonneg_left hdiff hQpos.le

end

section
open Real

theorem pi_int {u x v y w : ℤ} (hx : 1 ≤ x) (hv : 1 ≤ v) (hy : 1 ≤ y) (hw : 1 ≤ w)
    (hwu : w ≤ u) :
    2 * (x * y * (u + x + v + y + w) * ((u + x + v + y + w) ^ 2 - u ^ 2 + x ^ 2 + y ^ 2)
      + 4 * (u ^ 2 + v ^ 2 + w ^ 2)) < ((u + x + v) * (x + v + y) * (v + y + w)) ^ 2 := by
  obtain ⟨W, rfl⟩ : ∃ W : ℕ, w = W + 1 := ⟨(w - 1).toNat, by omega⟩
  obtain ⟨D, rfl⟩ : ∃ D : ℕ, u = W + 1 + D := ⟨(u - (W + 1)).toNat, by omega⟩
  obtain ⟨X, rfl⟩ : ∃ X : ℕ, x = X + 1 := ⟨(x - 1).toNat, by omega⟩
  obtain ⟨V, rfl⟩ : ∃ V : ℕ, v = V + 1 := ⟨(v - 1).toNat, by omega⟩
  obtain ⟨Y, rfl⟩ : ∃ Y : ℕ, y = Y + 1 := ⟨(y - 1).toNat, by omega⟩
  have h := pi_poly W D X V Y
  have h' := Int.ofNat_lt.mpr h
  push_cast at h'
  have e1 : (2 * (((X:ℤ) + 1) * ((Y:ℤ) + 1) * ((W:ℤ) + 1 + D + (X + 1) + (V + 1) + (Y + 1) + (W + 1))
      * (((W:ℤ) + 1 + D + (X + 1) + (V + 1) + (Y + 1) + (W + 1)) ^ 2 - ((W:ℤ) + 1 + D) ^ 2
        + ((X:ℤ) + 1) ^ 2 + ((Y:ℤ) + 1) ^ 2)
      + 4 * (((W:ℤ) + 1 + D) ^ 2 + ((V:ℤ) + 1) ^ 2 + ((W:ℤ) + 1) ^ 2)))
      = 2 * (((X:ℤ) + 1) * ((Y:ℤ) + 1) * ((W:ℤ) + 1 + D + ((X + 1) + (V + 1) + (Y + 1) + (W + 1)))
        * ((((X:ℤ) + 1) + (V + 1) + (Y + 1) + (W + 1)) * (2 * ((W:ℤ) + 1 + D) + ((X + 1) + (V + 1) + (Y + 1) + (W + 1)))
          + ((X:ℤ) + 1) * (X + 1) + ((Y:ℤ) + 1) * (Y + 1))
        + 4 * (((W:ℤ) + 1 + D) * (W + 1 + D) + ((V:ℤ) + 1) * (V + 1) + ((W:ℤ) + 1) * (W + 1))) := by
    ring
  rw [e1]
  exact h'

theorem pi_sq_le_ten : π ^ 2 ≤ 10 := by
  have h3 := Real.pi_pos
  have h4 := Real.pi_lt_d2
  nlinarith

theorem sq_lt_pi_sq {t : ℝ} (h0 : 0 < t) (h1 : t < π / 2) : t ^ 2 < π ^ 2 / 4 := by
  nlinarith

theorem sum_sq_le_sq {u v w x y : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hx : 0 < x)
    (hy : 0 < y) : u ^ 2 + v ^ 2 + w ^ 2 ≤ (u + x + v + y + w) ^ 2 := by
  nlinarith [mul_pos hu hv, mul_pos hu hw, mul_pos hv hw, mul_pos hu hx, mul_pos hu hy,
    mul_pos hv hx, mul_pos hv hy, mul_pos hw hx, mul_pos hw hy, mul_pos hx hy]

theorem al_arith {A T B Q P κ N2 L2 p2 : ℝ} (hA0 : 0 ≤ A) (hT0 : 0 ≤ T) (hB0 : 0 ≤ B)
    (hQ0 : 0 ≤ Q) (_hκ1 : 1 ≤ κ) (hκ4 : κ ≤ 4) (hN2 : 0 < N2) (hAN : A * N2 = p2)
    (hp2 : p2 ≤ 10) (hAT : A * T ≤ 5)
    (h2 : (Q - P) * (1 - A * T / 6) ≤ Q * (A * B / 6)) (hcon : P + κ ≤ Q)
    (hpir : 2 * (Q * B + 4 * T) < L2) (hsize : L2 ≤ κ * N2) : False := by
  have hc0 : 0 ≤ 1 - A * T / 6 := by linarith
  have s1 : κ * (1 - A * T / 6) ≤ (Q - P) * (1 - A * T / 6) :=
    mul_le_mul_of_nonneg_right (by linarith) hc0
  have s2 : 6 * κ ≤ A * (Q * B) + κ * (A * T) := by linarith
  have s3 : κ * (A * T) ≤ 4 * (A * T) :=
    mul_le_mul_of_nonneg_right hκ4 (mul_nonneg hA0 hT0)
  have s4 : 6 * κ ≤ A * (Q * B + 4 * T) := by linarith
  have s5 : 6 * κ * N2 ≤ p2 * (Q * B + 4 * T) := by
    have := mul_le_mul_of_nonneg_right s4 hN2.le
    have e : A * (Q * B + 4 * T) * N2 = (A * N2) * (Q * B + 4 * T) := by ring
    rw [e, hAN] at this
    exact this
  have hQB : 0 ≤ Q * B + 4 * T := by
    have := mul_nonneg hQ0 hB0
    linarith
  have s6 : p2 * (Q * B + 4 * T) ≤ 10 * (Q * B + 4 * T) :=
    mul_le_mul_of_nonneg_right hp2 hQB
  have hκN : 0 < κ * N2 := mul_pos (by linarith) hN2
  linarith

/-- Integer core (with `w ≤ u`): the sine equation pins `x*y*z - u*v*w` strictly between
`0` and `κ` as soon as `N` is large compared with the three arcs. -/
theorem al_core {N u x v y w κ : ℤ} (hu : 1 ≤ u) (hx : 1 ≤ x) (hv : 1 ≤ v) (hy : 1 ≤ y)
    (hw : 1 ≤ w) (hwu : w ≤ u) (hκ1 : 1 ≤ κ) (hκ4 : κ ≤ 4)
    (hang : 2 * (u + x + v + y + w) < N)
    (hsize : ((u + x + v) * (x + v + y) * (v + y + w)) ^ 2 ≤ κ * N ^ 2)
    (heq : Real.sin (π * (u:ℝ) / N) * Real.sin (π * (v:ℝ) / N) * Real.sin (π * (w:ℝ) / N)
      = Real.sin (π * (x:ℝ) / N) * Real.sin (π * (y:ℝ) / N)
        * Real.sin (π * ((u:ℝ) + x + v + y + w) / N)) :
    u * v * w < x * y * (u + x + v + y + w) ∧ x * y * (u + x + v + y + w) < u * v * w + κ := by
  have hNpos : 0 < N := by omega
  have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
  have hpi := Real.pi_pos
  have hur : (0:ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hxr : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hvr : (0:ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hyr : (0:ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hwr : (0:ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hθ : (0:ℝ) < π / N := div_pos hpi hNr
  have hangr : 2 * ((u:ℝ) + x + v + y + w) < N := by exact_mod_cast hang
  have hz : ((u:ℝ) + x + v + y + w) * (π / N) < π / 2 := by
    have e : ((u:ℝ) + x + v + y + w) * (π / N) = π * (((u:ℝ) + x + v + y + w) / N) := by ring
    rw [e]
    have h1 : ((u:ℝ) + x + v + y + w) / N < 1 / 2 := by
      rw [div_lt_iff₀ hNr]; linarith
    have h2 := mul_lt_mul_of_pos_left h1 hpi
    linarith
  have heq' : Real.sin ((u:ℝ) * (π / N)) * Real.sin ((v:ℝ) * (π / N)) * Real.sin ((w:ℝ) * (π / N))
      = Real.sin ((x:ℝ) * (π / N)) * Real.sin ((y:ℝ) * (π / N))
        * Real.sin (((u:ℝ) + x + v + y + w) * (π / N)) := by
    have e (t : ℝ) : t * (π / N) = π * t / N := by ring
    rw [e, e, e, e, e, e]
    exact heq
  obtain ⟨h1, h2⟩ := al_real hθ hur hvr hwr hxr hyr hz heq'
  have hPQ : u * v * w < x * y * (u + x + v + y + w) := by exact_mod_cast h1
  refine ⟨hPQ, ?_⟩
  by_contra hcon
  have hcon' : u * v * w + κ ≤ x * y * (u + x + v + y + w) := not_lt.mp hcon
  have hconr : (u:ℝ) * v * w + κ ≤ x * y * ((u:ℝ) + x + v + y + w) := by exact_mod_cast hcon'
  have hpiint := pi_int hx hv hy hw hwu
  have hpir : 2 * ((x:ℝ) * y * ((u:ℝ) + x + v + y + w)
      * (((u:ℝ) + x + v + y + w) ^ 2 - (u:ℝ) ^ 2 + (x:ℝ) ^ 2 + (y:ℝ) ^ 2)
      + 4 * ((u:ℝ) ^ 2 + (v:ℝ) ^ 2 + (w:ℝ) ^ 2))
      < (((u:ℝ) + x + v) * ((x:ℝ) + v + y) * ((v:ℝ) + y + w)) ^ 2 := by exact_mod_cast hpiint
  have hsizer : (((u:ℝ) + x + v) * ((x:ℝ) + v + y) * ((v:ℝ) + y + w)) ^ 2 ≤ (κ:ℝ) * (N:ℝ) ^ 2 := by
    exact_mod_cast hsize
  have hκ1r : (1:ℝ) ≤ κ := by exact_mod_cast hκ1
  have hκ4r : (κ:ℝ) ≤ 4 := by exact_mod_cast hκ4
  have hTz := sum_sq_le_sq hur hvr hwr hxr hyr
  have hzpos : 0 < (u:ℝ) + x + v + y + w := by positivity
  have hA0 : (0:ℝ) ≤ (π / N) ^ 2 := by positivity
  have hAN : (π / N) ^ 2 * (N:ℝ) ^ 2 = π ^ 2 := by field_simp
  have hT0 : (0:ℝ) ≤ (u:ℝ) ^ 2 + (v:ℝ) ^ 2 + (w:ℝ) ^ 2 := by positivity
  have hB0 : (0:ℝ) ≤ ((u:ℝ) + x + v + y + w) ^ 2 - (u:ℝ) ^ 2 + (x:ℝ) ^ 2 + (y:ℝ) ^ 2 := by
    have : (0:ℝ) ≤ (v:ℝ) ^ 2 + (w:ℝ) ^ 2 + (x:ℝ) ^ 2 + (y:ℝ) ^ 2 := by positivity
    linarith
  have hQ0 : (0:ℝ) ≤ (x:ℝ) * y * ((u:ℝ) + x + v + y + w) := by positivity
  have hAz := sq_lt_pi_sq (mul_pos hzpos hθ) hz
  have hAT : (π / N) ^ 2 * ((u:ℝ) ^ 2 + (v:ℝ) ^ 2 + (w:ℝ) ^ 2) ≤ 5 := by
    have h3 := mul_le_mul_of_nonneg_left hTz hA0
    have e : (π / N) ^ 2 * ((u:ℝ) + x + v + y + w) ^ 2 = (((u:ℝ) + x + v + y + w) * (π / N)) ^ 2 := by
      ring
    rw [e] at h3
    have := pi_sq_le_ten
    linarith
  have hN2 : (0:ℝ) < (N:ℝ) ^ 2 := by positivity
  have hpir' : 2 * ((x:ℝ) * y * ((u:ℝ) + x + v + y + w)
      * (((u:ℝ) + x + v + y + w) ^ 2 - (u:ℝ) ^ 2 + (x:ℝ) ^ 2 + (y:ℝ) ^ 2)
      + 4 * ((u:ℝ) ^ 2 + (v:ℝ) ^ 2 + (w:ℝ) ^ 2))
      < (((u:ℝ) + x + v) * ((x:ℝ) + v + y) * ((v:ℝ) + y + w)) ^ 2 := hpir
  exact al_arith hA0 hT0 hB0 hQ0 hκ1r hκ4r hN2 hAN pi_sq_le_ten hAT h2 hconr hpir' hsizer

/-- Integer form without the ordering assumption. -/
theorem al_int {N u x v y w κ : ℤ} (hu : 1 ≤ u) (hx : 1 ≤ x) (hv : 1 ≤ v) (hy : 1 ≤ y)
    (hw : 1 ≤ w) (hκ1 : 1 ≤ κ) (hκ4 : κ ≤ 4)
    (hang : 2 * (u + x + v + y + w) < N)
    (hsize : ((u + x + v) * (x + v + y) * (v + y + w)) ^ 2 ≤ κ * N ^ 2)
    (heq : Real.sin (π * (u:ℝ) / N) * Real.sin (π * (v:ℝ) / N) * Real.sin (π * (w:ℝ) / N)
      = Real.sin (π * (x:ℝ) / N) * Real.sin (π * (y:ℝ) / N)
        * Real.sin (π * ((u:ℝ) + x + v + y + w) / N)) :
    u * v * w < x * y * (u + x + v + y + w) ∧ x * y * (u + x + v + y + w) < u * v * w + κ := by
  rcases le_total w u with hwu | huw
  · exact al_core hu hx hv hy hw hwu hκ1 hκ4 hang hsize heq
  · have hang' : 2 * (w + y + v + x + u) < N := by linarith
    have hsize' : ((w + y + v) * (y + v + x) * (v + x + u)) ^ 2 ≤ κ * N ^ 2 := by
      have e : ((w + y + v) * (y + v + x) * (v + x + u)) ^ 2
          = ((u + x + v) * (x + v + y) * (v + y + w)) ^ 2 := by ring
      rw [e]; exact hsize
    have heq' : Real.sin (π * (w:ℝ) / N) * Real.sin (π * (v:ℝ) / N) * Real.sin (π * (u:ℝ) / N)
        = Real.sin (π * (y:ℝ) / N) * Real.sin (π * (x:ℝ) / N)
          * Real.sin (π * ((w:ℝ) + y + v + x + u) / N) := by
      have e : (w:ℝ) + y + v + x + u = (u:ℝ) + x + v + y + w := by ring
      rw [e]
      linarith [heq]
    have h := al_core hw hy hv hx hu huw hκ1 hκ4 hang' hsize' heq'
    have e1 : w * v * u = u * v * w := by ring
    have e2 : y * x * (w + y + v + x + u) = x * y * (u + x + v + y + w) := by ring
    rw [e1, e2] at h
    exact h

end

section
open Real

/-- Point of the unit circle with angle `t`. -/
noncomputable def cis (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

theorem cis_re (t : ℝ) : (cis t).re = Real.cos t := by
  unfold cis; exact Complex.exp_ofReal_mul_I_re t

theorem cis_im (t : ℝ) : (cis t).im = Real.sin t := by
  unfold cis; exact Complex.exp_ofReal_mul_I_im t

theorem cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := by
  unfold cis; exact Complex.norm_exp_ofReal_mul_I t

theorem cis_conj (t : ℝ) : (starRingEnd ℂ) (cis t) = cis (-t) := by
  apply Complex.ext
  · rw [Complex.conj_re, cis_re, cis_re, Real.cos_neg]
  · rw [Complex.conj_im, cis_im, cis_im, Real.sin_neg]

theorem cis_two_pi_add (t : ℝ) : cis (t + 2 * π) = cis t := by
  apply Complex.ext
  · rw [cis_re, cis_re, Real.cos_add_two_pi]
  · rw [cis_im, cis_im, Real.sin_add_two_pi]

/-- Projection of `z` on the direction of angle `μ`. -/
noncomputable def hfun (μ : ℝ) (z : ℂ) : ℝ := z.re * Real.cos μ + z.im * Real.sin μ

theorem hfun_cis (μ t : ℝ) : hfun μ (cis t) = Real.cos (t - μ) := by
  unfold hfun; rw [cis_re, cis_im, Real.cos_sub]

theorem hfun_combo (μ : ℝ) (a b : ℝ) (z w : ℂ) :
    hfun μ (a • z + b • w) = a * hfun μ z + b * hfun μ w := by
  unfold hfun
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

theorem seg_hfun {α β : ℝ} {p : ℂ} (hp : p ∈ openSegment ℝ (cis α) (cis β)) :
    hfun ((α + β) / 2) p = Real.cos ((β - α) / 2) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  rw [hfun_combo, hfun_cis, hfun_cis]
  have e1 : α - (α + β) / 2 = -((β - α) / 2) := by ring
  have e2 : β - (α + β) / 2 = (β - α) / 2 := by ring
  rw [e1, e2, Real.cos_neg, ← add_mul, hab, one_mul]

theorem seg_norm_lt {α β : ℝ} {p : ℂ} (hne : cis α ≠ cis β)
    (hp : p ∈ openSegment ℝ (cis α) (cis β)) : ‖p‖ < 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  exact norm_combo_lt_of_ne (norm_cis α).le (norm_cis β).le hne ha hb hab

/-- Chord length. -/
theorem norm_cis_sub {s t : ℝ} (h0 : 0 ≤ t - s) (h1 : t - s ≤ 2 * π) :
    ‖cis t - cis s‖ = 2 * Real.sin ((t - s) / 2) := by
  have hs : 0 ≤ Real.sin ((t - s) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : ‖cis t - cis s‖ ^ 2 = (2 * Real.sin ((t - s) / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, cis_re, cis_re,
      cis_im, cis_im]
    have e : Real.cos (t - s) = 1 - 2 * Real.sin ((t - s) / 2) ^ 2 := by
      have := Real.cos_two_mul ((t - s) / 2)
      have e2 : 2 * ((t - s) / 2) = t - s := by ring
      rw [e2] at this
      rw [this, Real.cos_sq']
      ring
    rw [Real.cos_sub] at e
    nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq s]
  exact (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp h2

theorem cis_ne {s t : ℝ} (h0 : 0 < t - s) (h1 : t - s < 2 * π) : cis s ≠ cis t := by
  intro h
  have h2 := norm_cis_sub h0.le h1.le
  rw [h, sub_self, norm_zero] at h2
  have := Real.sin_pos_of_pos_of_lt_pi (show 0 < (t - s) / 2 by linarith) (by linarith)
  linarith

/-- The line through two points of the unit circle, in complex form. -/
theorem line_iff (μ γ : ℝ) (p : ℂ) :
    hfun μ p = Real.cos γ ↔
      p + cis (μ - γ) * cis (μ + γ) * (starRingEnd ℂ) p = cis (μ - γ) + cis (μ + γ) := by
  have e1 : cis (μ - γ) * cis (μ + γ) = cis (2 * μ) := by
    rw [← cis_add]; congr 1; ring
  have hc2 := Real.cos_two_mul μ
  have hs2 := Real.sin_two_mul μ
  have hcs := Real.sin_sq_add_cos_sq μ
  rw [e1]
  unfold hfun
  constructor
  · intro h
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, cis_re, cis_im,
        Real.cos_sub, Real.cos_add]
      rw [hc2, hs2]
      linear_combination (2 * Real.cos μ) * h
    · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, cis_re, cis_im,
        Real.sin_sub, Real.sin_add]
      rw [hc2, hs2]
      linear_combination (2 * Real.sin μ) * h - 2 * p.im * hcs
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, cis_re, cis_im,
      Real.cos_sub, Real.cos_add] at hre
    simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, cis_re, cis_im,
      Real.sin_sub, Real.sin_add] at him
    rw [hc2, hs2] at hre him
    linear_combination (Real.cos μ / 2) * hre + (Real.sin μ / 2) * him
      - (Real.cos μ * p.re - Real.cos γ) * hcs

end

section
open Real

/-- A point of the open unit disc on the line of a chord lies on the open chord. -/
theorem to_segment {μ γ : ℝ} {p : ℂ} (hs : Real.sin γ ≠ 0) (hh : hfun μ p = Real.cos γ)
    (hn : ‖p‖ < 1) : p ∈ openSegment ℝ (cis (μ - γ)) (cis (μ + γ)) := by
  have hcs := Real.sin_sq_add_cos_sq μ
  have hcg := Real.sin_sq_add_cos_sq γ
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = -p.re * Real.sin μ + p.im * Real.cos μ := ⟨_, rfl⟩
  have hid : p.re ^ 2 + p.im ^ 2 = (hfun μ p) ^ 2 + η ^ 2 := by
    rw [hη]; unfold hfun
    linear_combination -(p.re ^ 2 + p.im ^ 2) * hcs
  have hn2 : p.re ^ 2 + p.im ^ 2 < 1 := by
    have h1 : ‖p‖ ^ 2 < 1 := by
      have := norm_nonneg p
      nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    nlinarith
  have hηs : η ^ 2 < Real.sin γ ^ 2 := by
    rw [hid, hh] at hn2
    nlinarith
  have hs2 : 0 < Real.sin γ ^ 2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = η / Real.sin γ := ⟨_, rfl⟩
  have hrs : r * Real.sin γ = -p.re * Real.sin μ + p.im * Real.cos μ := by
    rw [hr, ← hη]; field_simp
  have hr2 : r ^ 2 < 1 := by
    rw [hr, div_pow, div_lt_one hs2]; exact hηs
  have hrabs := (sq_lt_one_iff_abs_lt_one r).mp hr2
  have hr1 := abs_lt.mp hrabs
  refine ⟨(1 - r) / 2, (1 + r) / 2, by linarith [hr1.2], by linarith [hr1.1], by ring, ?_⟩
  unfold hfun at hh
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, cis_re, cis_im, Real.cos_sub, Real.cos_add]
    linear_combination (-Real.cos μ) * hh - (Real.sin μ) * hrs + p.re * hcs
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, cis_re, cis_im, Real.sin_sub, Real.sin_add]
    linear_combination (-Real.sin μ) * hh + (Real.cos μ) * hrs + p.im * hcs

/-- Comparison of cosines on `[0, 2π - β]`. -/
theorem cos_cmp {ψ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 2 * π - β) :
    (Real.cos β < Real.cos ψ ↔ ψ < β) ∧
    (Real.cos ψ = Real.cos β ↔ (ψ = β ∨ ψ = 2 * π - β)) := by
  rcases le_or_gt ψ π with h | h
  · constructor
    · constructor
      · intro hc
        by_contra hcon
        have := Real.cos_le_cos_of_nonneg_of_le_pi hβ0.le h (not_lt.mp hcon)
        linarith
      · intro hlt
        exact Real.cos_lt_cos_of_nonneg_of_le_pi hψ0 hβ1.le hlt
    · constructor
      · intro hc
        left
        exact Real.injOn_cos ⟨hψ0, h⟩ ⟨hβ0.le, hβ1.le⟩ hc
      · rintro (h1 | h1)
        · rw [h1]
        · exfalso; linarith
  · have e : Real.cos ψ = Real.cos (2 * π - ψ) := (Real.cos_two_pi_sub ψ).symm
    have h0 : 0 ≤ 2 * π - ψ := by linarith
    have h1 : 2 * π - ψ ≤ π := by linarith
    have h2 : β ≤ 2 * π - ψ := by linarith
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi hβ0.le h1 h2
    constructor
    · constructor
      · intro hc
        rw [e] at hc
        linarith
      · intro hlt
        exfalso; linarith
    · constructor
      · intro hc
        right
        rw [e] at hc
        have := Real.injOn_cos ⟨h0, h1⟩ ⟨hβ0.le, hβ1.le⟩ hc
        linarith
      · rintro (h3 | h3)
        · exfalso; linarith
        · rw [h3]
          have : 2 * π - β = 2 * π - β := rfl
          rw [Real.cos_two_pi_sub]

theorem ang_lt {N a b : ℤ} (hN : 0 < N) : π * (a:ℝ) / N < π * (b:ℝ) / N ↔ a < b := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  rw [div_lt_div_iff_of_pos_right hNr, mul_lt_mul_iff_right₀ Real.pi_pos]
  exact Int.cast_lt

theorem ang_eq {N a b : ℤ} (hN : 0 < N) : π * (a:ℝ) / N = π * (b:ℝ) / N ↔ a = b := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  rw [div_left_inj' hNr.ne', mul_right_inj' Real.pi_pos.ne']
  exact Int.cast_inj

end

section
open Real

theorem ang_le {N a b : ℤ} (hN : 0 < N) : π * (a:ℝ) / N ≤ π * (b:ℝ) / N ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, ang_lt hN]

/-- Grid point number `x` on the circle divided into `N` equal arcs. -/
noncomputable def E (N x : ℤ) : ℂ := cis (2 * π * (x:ℝ) / (N:ℝ))

theorem E_left {N s b : ℤ} (hN : 0 < N) :
    cis (π * ((2 * s + b : ℤ) : ℝ) / N - π * (b:ℝ) / N) = E N s := by
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold E; congr 1; push_cast; field_simp; ring

theorem E_right {N s b : ℤ} (hN : 0 < N) :
    cis (π * ((2 * s + b : ℤ) : ℝ) / N + π * (b:ℝ) / N) = E N (s + b) := by
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold E; congr 1; push_cast; field_simp; ring

theorem hfun_E {N s b x : ℤ} (hN : 0 < N) :
    hfun (π * ((2 * s + b : ℤ) : ℝ) / N) (E N x)
      = Real.cos (π * ((2 * (x - s) - b : ℤ) : ℝ) / N) := by
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold E; rw [hfun_cis]; congr 1; push_cast; field_simp; ring

theorem E_period {N x : ℤ} (hN : 0 < N) : E N (x + N) = E N x := by
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold E
  rw [← cis_two_pi_add (2 * π * (x:ℝ) / (N:ℝ))]
  congr 1; push_cast; field_simp

theorem E_scale {N r a x : ℤ} (hr : 0 < r) (ha : 0 < a) (hN : N = a * r) :
    E r x = E N (a * x) := by
  have hrr : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have har : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold E; congr 1; rw [hN]; push_cast; field_simp

theorem norm_E (N x : ℤ) : ‖E N x‖ = 1 := norm_cis _

/-- Position of a grid point relative to the arc `[s, s+b]`, read off from the projection. -/
theorem grid_cmp {N s b x : ℤ} (hN : 0 < N) (hb0 : 0 < b) (hbN : b < N) (hs0 : 0 ≤ s)
    (hsb : s + b ≤ N) (hx0 : 0 ≤ x) (hxN : x ≤ N) :
    (Real.cos (π * (b:ℝ) / N) < Real.cos (π * ((2 * (x - s) - b : ℤ) : ℝ) / N)
        ↔ s < x ∧ x < s + b) ∧
    (Real.cos (π * ((2 * (x - s) - b : ℤ) : ℝ) / N) = Real.cos (π * (b:ℝ) / N)
        ↔ (x = s ∨ x = s + b ∨ (x = N ∧ s = 0) ∨ (x = 0 ∧ s + b = N))) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hβ0 : 0 < π * (b:ℝ) / N := by
    have : (0:ℝ) < b := by exact_mod_cast hb0
    positivity
  have hβ1 : π * (b:ℝ) / N < π := by
    have h := (ang_lt (N := N) (a := b) (b := N) hN).mpr hbN
    have e : π * (N:ℝ) / N = π := by field_simp
    rw [e] at h; exact h
  have e2 : 2 * π - π * (b:ℝ) / N = π * ((2 * N - b : ℤ) : ℝ) / N := by
    push_cast; field_simp
  rcases le_or_gt 0 (2 * (x - s) - b) with hk | hk
  · have hψ0 : 0 ≤ π * ((2 * (x - s) - b : ℤ) : ℝ) / N := by
      have : (0:ℝ) ≤ ((2 * (x - s) - b : ℤ) : ℝ) := by exact_mod_cast hk
      positivity
    have hψ1 : π * ((2 * (x - s) - b : ℤ) : ℝ) / N ≤ 2 * π - π * (b:ℝ) / N := by
      rw [e2, ang_le hN]; omega
    obtain ⟨h1, h2⟩ := cos_cmp hβ0 hβ1 hψ0 hψ1
    constructor
    · rw [h1, ang_lt hN]; omega
    · rw [h2, e2, ang_eq hN, ang_eq hN]; omega
  · have e3 : Real.cos (π * ((2 * (x - s) - b : ℤ) : ℝ) / N)
        = Real.cos (π * ((b - 2 * (x - s) : ℤ) : ℝ) / N) := by
      rw [← Real.cos_neg]; congr 1; push_cast; ring
    rw [e3]
    have hψ0 : 0 ≤ π * ((b - 2 * (x - s) : ℤ) : ℝ) / N := by
      have : (0:ℝ) ≤ ((b - 2 * (x - s) : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ b - 2 * (x - s))
      positivity
    have hψ1 : π * ((b - 2 * (x - s) : ℤ) : ℝ) / N ≤ 2 * π - π * (b:ℝ) / N := by
      rw [e2, ang_le hN]; omega
    obtain ⟨h1, h2⟩ := cos_cmp hβ0 hβ1 hψ0 hψ1
    constructor
    · rw [h1, ang_lt hN]; omega
    · rw [h2, e2, ang_eq hN, ang_eq hN]; omega

theorem vertex_eq {r : ℕ} (j : ℕ) (hr : 0 < r) :
    OMA.S_oeis_a399145.vertex 1 r j = E r j := by
  have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold OMA.S_oeis_a399145.vertex OMA.S_oeis_a399145.root OMA.S_oeis_a399145.marker E cis
  simp only [one_mul, if_neg (by decide : ¬ (1 = 2))]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem side_iff {r j : ℕ} (hr : 0 < r) (hj : j < r) (p : ℂ) :
    OMA.S_oeis_a399145.side 1 r j p ↔ p ∈ openSegment ℝ (E r j) (E r (j + 1)) := by
  unfold OMA.S_oeis_a399145.side
  rw [vertex_eq j hr, vertex_eq _ hr]
  have e : E (r:ℤ) ((OMA.S_oeis_a399145.nextV r j : ℕ) : ℤ) = E r (j + 1) := by
    unfold OMA.S_oeis_a399145.nextV
    by_cases h : j + 1 < r
    · rw [if_pos h]; push_cast; rfl
    · rw [if_neg h]
      have hjr : (j:ℤ) + 1 = 0 + r := by omega
      rw [hjr, E_period (by exact_mod_cast hr)]
      rfl
  rw [e]

end

section
open Real

theorem cis_add_int (t : ℝ) (q : ℤ) : cis (t + q * (2 * π)) = cis t := by
  apply Complex.ext
  · rw [cis_re, cis_re, Real.cos_add_int_mul_two_pi]
  · rw [cis_im, cis_im, Real.sin_add_int_mul_two_pi]

theorem E_add_mul {N : ℤ} (hN : 0 < N) (y q : ℤ) : E N (y + N * q) = E N y := by
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold E
  rw [← cis_add_int (2 * π * (y:ℝ) / (N:ℝ)) q]
  congr 1; push_cast; field_simp

theorem E_mod {N : ℤ} (hN : 0 < N) (x : ℤ) : E N x = E N (x % N) := by
  have h := E_add_mul hN (x % N) (x / N)
  rw [Int.emod_add_mul_ediv] at h
  exact h

theorem E_ne_of_lt {N y y' : ℤ} (hN : 0 < N) (h1 : y < y') (h2 : y' < y + N) : E N y ≠ E N y' := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  unfold E
  apply cis_ne
  · have : (y:ℝ) < y' := by exact_mod_cast h1
    have e : 2 * π * (y':ℝ) / N - 2 * π * (y:ℝ) / N = 2 * π * ((y':ℝ) - y) / N := by ring
    rw [e]
    have := Real.pi_pos
    have : (0:ℝ) < (y':ℝ) - y := by linarith
    positivity
  · have h3 : (y':ℝ) < y + N := by exact_mod_cast h2
    have e : 2 * π * (y':ℝ) / N - 2 * π * (y:ℝ) / N = 2 * π * (((y':ℝ) - y) / N) := by ring
    rw [e]
    have h4 : ((y':ℝ) - y) / N < 1 := by rw [div_lt_one hNr]; linarith
    have := Real.pi_pos
    nlinarith

theorem E_ne_of_not_modEq {N x x' : ℤ} (hN : 0 < N) (h : ¬ x ≡ x' [ZMOD N]) : E N x ≠ E N x' := by
  rw [E_mod hN x, E_mod hN x']
  have h0 := Int.emod_nonneg x hN.ne'
  have h1 := Int.emod_lt_of_pos x hN
  have h0' := Int.emod_nonneg x' hN.ne'
  have h1' := Int.emod_lt_of_pos x' hN
  have hne : x % N ≠ x' % N := h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact E_ne_of_lt hN hlt (by omega)
  · exact (E_ne_of_lt hN hgt (by omega)).symm

theorem combo_cases {t1 t2 c1 c2 c0 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2) (ht : t1 + t2 = 1)
    (h : t1 * c1 + t2 * c2 = c0) :
    (c0 < c1 ∧ c2 < c0) ∨ (c1 = c0 ∧ c2 = c0) ∨ (c1 < c0 ∧ c0 < c2) := by
  have e : t1 * (c1 - c0) + t2 * (c2 - c0) = 0 := by
    have : t1 * (c1 - c0) + t2 * (c2 - c0) = t1 * c1 + t2 * c2 - (t1 + t2) * c0 := by ring
    rw [this, h, ht]; ring
  rcases lt_trichotomy c1 c0 with h1 | h1 | h1
  · right; right
    refine ⟨h1, ?_⟩
    by_contra hc
    have h2 : t2 * (c2 - c0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht2.le (by linarith)
    have h3 : t1 * (c1 - c0) < 0 := mul_neg_of_pos_of_neg ht1 (by linarith)
    linarith
  · right; left
    refine ⟨h1, ?_⟩
    rw [h1, sub_self, mul_zero, zero_add] at e
    rcases mul_eq_zero.mp e with h2 | h2
    · exfalso; linarith
    · linarith
  · left
    refine ⟨h1, ?_⟩
    by_contra hc
    have h2 : 0 ≤ t2 * (c2 - c0) := mul_nonneg ht2.le (by linarith)
    have h3 : 0 < t1 * (c1 - c0) := mul_pos ht1 (by linarith)
    linarith

/-- A point of the open chord `[s, s+b]`: projection value and position inside the disc. -/
theorem seg_facts {N s b : ℤ} (hN : 0 < N) (hb0 : 0 < b) (hbN : b < N) {p : ℂ}
    (hp : p ∈ openSegment ℝ (E N s) (E N (s + b))) :
    hfun (π * ((2 * s + b : ℤ) : ℝ) / N) p = Real.cos (π * (b:ℝ) / N) ∧ ‖p‖ < 1 := by
  have hne : E N s ≠ E N (s + b) := E_ne_of_lt hN (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · rw [← E_left hN (b := b), ← E_right hN] at hp
    have h := seg_hfun hp
    have e1 : (π * ((2 * s + b : ℤ) : ℝ) / N - π * (b:ℝ) / N
        + (π * ((2 * s + b : ℤ) : ℝ) / N + π * (b:ℝ) / N)) / 2 = π * ((2 * s + b : ℤ) : ℝ) / N := by
      ring
    have e2 : (π * ((2 * s + b : ℤ) : ℝ) / N + π * (b:ℝ) / N
        - (π * ((2 * s + b : ℤ) : ℝ) / N - π * (b:ℝ) / N)) / 2 = π * (b:ℝ) / N := by ring
    rw [e1, e2] at h
    exact h
  · unfold E at hne hp
    exact seg_norm_lt hne hp

theorem seg_line {N s b : ℤ} (hN : 0 < N) (hb0 : 0 < b) (hbN : b < N) {p : ℂ}
    (hp : p ∈ openSegment ℝ (E N s) (E N (s + b))) :
    p + E N s * E N (s + b) * (starRingEnd ℂ) p = E N s + E N (s + b) := by
  have h := (seg_facts hN hb0 hbN hp).1
  have h2 := (line_iff _ _ p).mp h
  rw [E_left hN, E_right hN] at h2
  exact h2

theorem line_to_seg {N s b : ℤ} (hN : 0 < N) (hb0 : 0 < b) (hbN : b < N) {p : ℂ}
    (hl : p + E N s * E N (s + b) * (starRingEnd ℂ) p = E N s + E N (s + b)) (hn : ‖p‖ < 1) :
    p ∈ openSegment ℝ (E N s) (E N (s + b)) := by
  rw [← E_left hN (b := b), ← E_right hN] at hl ⊢
  have h := (line_iff _ _ p).mpr hl
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hβ0 : 0 < π * (b:ℝ) / N := by
    have : (0:ℝ) < b := by exact_mod_cast hb0
    positivity
  have hβ1 : π * (b:ℝ) / N < π := by
    have h := (ang_lt (N := N) (a := b) (b := N) hN).mpr hbN
    have e : π * (N:ℝ) / N = π := by field_simp
    rw [e] at h; exact h
  exact to_segment (Real.sin_pos_of_pos_of_lt_pi hβ0 hβ1).ne' h hn

/-- Two crossing chords inside `[0, N]` have properly overlapping arcs. -/
theorem interlace {N s1 a s2 b : ℤ} (hN : 0 < N) (ha0 : 0 < a) (hs1 : 0 ≤ s1)
    (hs1a : s1 + a ≤ N) (hb0 : 0 < b) (hs2 : 0 ≤ s2) (hs2b : s2 + b ≤ N) (hab : a ≠ b)
    (habN : a + b < N) {p : ℂ}
    (hp1 : p ∈ openSegment ℝ (E N s1) (E N (s1 + a)))
    (hp2 : p ∈ openSegment ℝ (E N s2) (E N (s2 + b))) :
    (s2 < s1 ∧ s1 < s2 + b ∧ s2 + b < s1 + a) ∨ (s1 < s2 ∧ s2 < s1 + a ∧ s1 + a < s2 + b) := by
  have hK := (seg_facts hN hb0 (by omega) hp2).1
  obtain ⟨t1, t2, ht1, ht2, ht, rfl⟩ := hp1
  rw [hfun_combo, hfun_E hN, hfun_E hN] at hK
  obtain ⟨g1a, g1b⟩ := grid_cmp (x := s1) hN hb0 (by omega) hs2 hs2b hs1 (by omega)
  obtain ⟨g2a, g2b⟩ := grid_cmp (x := s1 + a) hN hb0 (by omega) hs2 hs2b (by omega) hs1a
  rcases combo_cases ht1 ht2 ht hK with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have k1 := g1a.mp h1
    have k2 : ¬ (s2 < s1 + a ∧ s1 + a < s2 + b) := fun hh => by
      have := g2a.mpr hh; linarith
    have k3 := mt g2b.mpr (ne_of_lt h2).symm.symm
    omega
  · exfalso
    have k1 := g1b.mp h1
    have k2 := g2b.mp h2
    omega
  · right
    have k1 := g2a.mp h2
    have k2 : ¬ (s2 < s1 ∧ s1 < s2 + b) := fun hh => by
      have := g1a.mpr hh; linarith
    have k3 := mt g1b.mpr (ne_of_lt h1)
    omega

end

section
open Real

theorem modEq_of_emod {r x y c : ℤ} (hy : x % r = y) (hc : r ∣ c - y) : x ≡ c [ZMOD r] := by
  rw [Int.modEq_iff_dvd]
  have hx : x % r + r * (x / r) = x := Int.emod_add_mul_ediv x r
  have e : c - x = (c - y) - r * (x / r) := by rw [← hy]; linarith
  rw [e]
  exact dvd_sub hc (dvd_mul_right _ _)

/-- Core of the convexity argument, for two grid points given in increasing order. -/
theorem side_unique_aux {r i y y' : ℤ} (hr : 3 ≤ r) (hi0 : 0 ≤ i) (hir : i < r) {p : ℂ}
    (hp : p ∈ openSegment ℝ (E r i) (E r (i + 1)))
    (hy0 : 0 ≤ y) (hyy : y < y') (hy' : y' < r)
    (hl : p + E r y * E r y' * (starRingEnd ℂ) p = E r y + E r y') :
    (y = i ∨ y = i + 1 ∨ (y = 0 ∧ i + 1 = r)) ∧ (y' = i ∨ y' = i + 1 ∨ (y' = 0 ∧ i + 1 = r)) := by
  have hr0 : 0 < r := by omega
  obtain ⟨hside, hn⟩ := seg_facts hr0 (b := 1) one_pos (by omega) hp
  have e : y' = y + (y' - y) := by ring
  rw [e] at hl
  have hseg := line_to_seg hr0 (by omega) (by omega) hl hn
  obtain ⟨t1, t2, ht1, ht2, ht, rfl⟩ := hseg
  rw [hfun_combo, hfun_E hr0, hfun_E hr0] at hside
  obtain ⟨g1a, g1b⟩ := grid_cmp (x := y) hr0 (b := 1) one_pos (by omega) hi0 (by omega) hy0
    (by omega)
  obtain ⟨g2a, g2b⟩ := grid_cmp (x := y + (y' - y)) hr0 (b := 1) one_pos (by omega) hi0 (by omega)
    (by omega) (by omega)
  rcases combo_cases ht1 ht2 ht hside with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
  · exfalso
    have := g1a.mp h1
    omega
  · have k1 := g1b.mp h1
    have k2 := g2b.mp h2
    omega
  · exfalso
    have := g2a.mp h2
    omega

/-- A line through two vertices of a regular polygon that meets the interior of a side is the
line of that side. -/
theorem side_unique {r i x x' : ℤ} (hr : 3 ≤ r) (hi0 : 0 ≤ i) (hir : i < r) {p : ℂ}
    (hp : p ∈ openSegment ℝ (E r i) (E r (i + 1)))
    (hne : ¬ x ≡ x' [ZMOD r])
    (hl : p + E r x * E r x' * (starRingEnd ℂ) p = E r x + E r x') :
    (x ≡ i [ZMOD r] ∨ x ≡ i + 1 [ZMOD r]) ∧ (x' ≡ i [ZMOD r] ∨ x' ≡ i + 1 [ZMOD r]) := by
  have hr0 : 0 < r := by omega
  rw [E_mod hr0 x, E_mod hr0 x'] at hl
  have h0 := Int.emod_nonneg x hr0.ne'
  have h1 := Int.emod_lt_of_pos x hr0
  have h0' := Int.emod_nonneg x' hr0.ne'
  have h1' := Int.emod_lt_of_pos x' hr0
  have hne' : x % r ≠ x' % r := hne
  have conv : ∀ {z : ℤ}, (z % r = i ∨ z % r = i + 1 ∨ (z % r = 0 ∧ i + 1 = r)) →
      (z ≡ i [ZMOD r] ∨ z ≡ i + 1 [ZMOD r]) := by
    intro z hz
    rcases hz with hz | hz | ⟨hz, hz2⟩
    · left; exact modEq_of_emod hz (by simp)
    · right; exact modEq_of_emod hz (by simp)
    · right; exact modEq_of_emod hz ⟨1, by linarith⟩
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · obtain ⟨k1, k2⟩ := side_unique_aux hr hi0 hir hp h0 hlt h1' hl
    exact ⟨conv k1, conv k2⟩
  · have hl' : p + E r (x' % r) * E r (x % r) * (starRingEnd ℂ) p = E r (x' % r) + E r (x % r) := by
      linear_combination hl
    obtain ⟨k1, k2⟩ := side_unique_aux hr hi0 hir hp h0' hgt h1 hl'
    exact ⟨conv k2, conv k1⟩

/-- Chord length on the grid. -/
theorem norm_E_sub {N s t : ℤ} (hN : 0 < N) (h0 : s ≤ t) (h1 : t - s ≤ N) :
    ‖E N t - E N s‖ = 2 * Real.sin (π * ((t - s : ℤ) : ℝ) / N) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hst : (0:ℝ) ≤ ((t - s : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ t - s)
  have hst2 : ((t - s : ℤ) : ℝ) ≤ N := by exact_mod_cast h1
  have e : 2 * π * (t:ℝ) / N - 2 * π * (s:ℝ) / N = 2 * π * (((t - s : ℤ) : ℝ) / N) := by
    push_cast; ring
  have hq : ((t - s : ℤ) : ℝ) / N ≤ 1 := by rw [div_le_one hNr]; exact hst2
  have hq0 : 0 ≤ ((t - s : ℤ) : ℝ) / N := by positivity
  have hpi := Real.pi_pos
  unfold E
  rw [norm_cis_sub (by rw [e]; positivity) (by rw [e]; nlinarith)]
  congr 2
  rw [e]; ring

/-- Three concurrent chords whose endpoints interlace in the order
`p1 < p2 < p3 < q1 < q2 < q3`: the product relation between the six arcs. -/
theorem sine_eq {N p1 p2 p3 q1 q2 q3 : ℤ} (hN : 0 < N) (h1 : p1 < p2) (h2 : p2 < p3)
    (h3 : p3 < q1) (h4 : q1 < q2) (h5 : q2 < q3) (h6 : q3 - p1 < N) {p w : ℂ}
    (l1 : p + E N p1 * E N q1 * w = E N p1 + E N q1)
    (l2 : p + E N p2 * E N q2 * w = E N p2 + E N q2)
    (l3 : p + E N p3 * E N q3 * w = E N p3 + E N q3) :
    Real.sin (π * ((p2 - p1 : ℤ) : ℝ) / N) * Real.sin (π * ((q1 - p3 : ℤ) : ℝ) / N)
        * Real.sin (π * ((q3 - q2 : ℤ) : ℝ) / N)
      = Real.sin (π * ((p3 - p2 : ℤ) : ℝ) / N) * Real.sin (π * ((q2 - q1 : ℤ) : ℝ) / N)
        * Real.sin (π * ((q3 - p1 : ℤ) : ℝ) / N) := by
  have key : (E N p2 - E N p1) * (E N q1 - E N p3) * (E N q3 - E N q2)
      = (E N p3 - E N p2) * (E N q2 - E N q1) * (E N q3 - E N p1) := by
    linear_combination (E N p2 * E N q2 - E N p3 * E N q3) * l1
      + (E N p3 * E N q3 - E N p1 * E N q1) * l2 + (E N p1 * E N q1 - E N p2 * E N q2) * l3
  have hn := congrArg norm key
  rw [norm_mul, norm_mul, norm_mul, norm_mul,
    norm_E_sub hN h1.le (by omega), norm_E_sub hN h3.le (by omega), norm_E_sub hN h5.le (by omega),
    norm_E_sub hN h2.le (by omega), norm_E_sub hN h4.le (by omega),
    norm_E_sub hN (by omega) (by omega)] at hn
  linarith

end

section
open Real Polynomial

theorem E_one_eq (N : ℕ) : E (N:ℤ) 1 = Complex.exp (2 * π * Complex.I / N) := by
  unfold E cis; congr 1; push_cast; ring

theorem E_pow (N : ℕ) (s : ℤ) (x : ℕ) : (E (N:ℤ) s) ^ x = E N (s * x) := by
  unfold E cis
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- Galois conjugation: an integer polynomial relation for the primitive root `E N 1` also
holds for `E N s` when `s` is prime to `N`. -/
theorem galois {N : ℕ} (hN : 0 < N) {s : ℕ} (hs : Nat.Coprime s N) (D : Polynomial ℤ)
    (h : aeval (E (N:ℤ) 1) D = 0) : aeval (E (N:ℤ) s) D = 0 := by
  have hprim : IsPrimitiveRoot (E (N:ℤ) 1) N := by
    rw [E_one_eq]; exact Complex.isPrimitiveRoot_exp N hN.ne'
  have hint := hprim.isIntegral hN
  have hdvd := minpoly.isIntegrallyClosed_dvd hint h
  rw [hprim.minpoly_eq_pow_coprime hs] at hdvd
  have e : E (N:ℤ) s = (E (N:ℤ) 1) ^ s := by rw [E_pow, one_mul]
  rw [e]
  obtain ⟨Q, hQ⟩ := hdvd
  rw [hQ, map_mul, minpoly.aeval, zero_mul]

theorem conj_line {N : ℕ} (hN : 0 < N) {s : ℕ} (hs : Nat.Coprime s N) {x1 y1 x2 y2 x3 y3 : ℕ}
    (h2x : E (N:ℤ) ((s:ℤ) * x2) = E N x2) (h2y : E (N:ℤ) ((s:ℤ) * y2) = E N y2)
    (h3x : E (N:ℤ) ((s:ℤ) * x3) = E N x3) (h3y : E (N:ℤ) ((s:ℤ) * y3) = E N y3)
    (hne : E (N:ℤ) x2 * E N y2 ≠ E N x3 * E N y3) {p w : ℂ}
    (l1 : p + E (N:ℤ) x1 * E N y1 * w = E N x1 + E N y1)
    (l2 : p + E (N:ℤ) x2 * E N y2 * w = E N x2 + E N y2)
    (l3 : p + E (N:ℤ) x3 * E N y3 * w = E N x3 + E N y3) :
    p + E (N:ℤ) ((s:ℤ) * x1) * E N ((s:ℤ) * y1) * w
      = E N ((s:ℤ) * x1) + E N ((s:ℤ) * y1) := by
  have h0 : aeval (E (N:ℤ) 1) ((X ^ x1 + X ^ y1) * (X ^ x2 * X ^ y2 - X ^ x3 * X ^ y3)
      + (X ^ x2 + X ^ y2) * (X ^ x3 * X ^ y3 - X ^ x1 * X ^ y1)
      + (X ^ x3 + X ^ y3) * (X ^ x1 * X ^ y1 - X ^ x2 * X ^ y2) : Polynomial ℤ) = 0 := by
    simp only [map_add, map_mul, map_sub, map_pow, aeval_X, E_pow, one_mul]
    linear_combination -(E (N:ℤ) x2 * E N y2 - E N x3 * E N y3) * l1
      - (E (N:ℤ) x3 * E N y3 - E N x1 * E N y1) * l2
      - (E (N:ℤ) x1 * E N y1 - E N x2 * E N y2) * l3
  have h1 := galois hN hs _ h0
  simp only [map_add, map_mul, map_sub, map_pow, aeval_X, E_pow] at h1
  rw [h2x, h2y, h3x, h3y] at h1
  have hc : E (N:ℤ) x2 * E N y2 - E N x3 * E N y3 ≠ 0 := sub_ne_zero.mpr hne
  apply mul_left_cancel₀ hc
  linear_combination -h1 - (E (N:ℤ) x3 * E N y3 - E N ((s:ℤ) * x1) * E N ((s:ℤ) * y1)) * l2
    - (E (N:ℤ) ((s:ℤ) * x1) * E N ((s:ℤ) * y1) - E N x2 * E N y2) * l3

theorem E_fix {N : ℕ} (hN : 0 < N) {s x : ℤ} (h : (N:ℤ) ∣ s * x - x) :
    E (N:ℤ) (s * x) = E N x := by
  obtain ⟨c, hc⟩ := h
  have e : s * x = x + N * c := by linarith
  rw [e, E_add_mul (by exact_mod_cast hN)]

/-- Conjugating one side while the two other chords stay fixed: the multiplier is `±1`
modulo the size of the polygon. -/
theorem galois_side {N r ar : ℕ} (hr : 3 ≤ r) (hN : N = ar * r) (har : 0 < ar) {i : ℕ}
    (hi : i < r) {x2 y2 x3 y3 : ℕ} {p : ℂ}
    (hp1 : p ∈ openSegment ℝ (E (r:ℤ) i) (E r (i + 1)))
    (l2 : p + E (N:ℤ) x2 * E N y2 * (starRingEnd ℂ) p = E N x2 + E N y2)
    (l3 : p + E (N:ℤ) x3 * E N y3 * (starRingEnd ℂ) p = E N x3 + E N y3)
    (hne : E (N:ℤ) x2 * E N y2 ≠ E N x3 * E N y3)
    {s : ℕ} (hs : Nat.Coprime s N)
    (h2x : (N:ℤ) ∣ (s:ℤ) * x2 - x2) (h2y : (N:ℤ) ∣ (s:ℤ) * y2 - y2)
    (h3x : (N:ℤ) ∣ (s:ℤ) * x3 - x3) (h3y : (N:ℤ) ∣ (s:ℤ) * y3 - y3) :
    (r:ℤ) ∣ (s:ℤ) - 1 ∨ ((r:ℤ) ∣ (s:ℤ) + 1 ∧ (r:ℤ) ∣ 2 * i + 1) := by
  have hr0 : (0:ℤ) < r := by omega
  have har0 : (0:ℤ) < ar := by exact_mod_cast har
  have hN0 : 0 < N := by rw [hN]; positivity
  have hNz : ((N:ℕ):ℤ) = (ar:ℤ) * r := by rw [hN]; push_cast; ring
  have l1 := seg_line hr0 (b := 1) one_pos (by omega) hp1
  rw [E_scale hr0 har0 hNz (x := (i:ℤ)), E_scale hr0 har0 hNz (x := (i:ℤ) + 1)] at l1
  have l1' : p + E (N:ℤ) ((ar * i : ℕ) : ℤ) * E N ((ar * (i + 1) : ℕ) : ℤ) * (starRingEnd ℂ) p
      = E N ((ar * i : ℕ) : ℤ) + E N ((ar * (i + 1) : ℕ) : ℤ) := by
    push_cast; exact l1
  have h := conj_line hN0 hs (E_fix hN0 h2x) (E_fix hN0 h2y) (E_fix hN0 h3x) (E_fix hN0 h3y) hne
    l1' l2 l3
  have e1 : (s:ℤ) * ((ar * i : ℕ) : ℤ) = ar * ((s:ℤ) * i) := by push_cast; ring
  have e2 : (s:ℤ) * ((ar * (i + 1) : ℕ) : ℤ) = ar * ((s:ℤ) * i + s) := by push_cast; ring
  rw [e1, e2, ← E_scale hr0 har0 hNz, ← E_scale hr0 har0 hNz] at h
  have hrs : ¬ (r:ℤ) ∣ (s:ℤ) := by
    intro hd
    have hd' : r ∣ s := by exact_mod_cast hd
    have hrN : r ∣ N := ⟨ar, by rw [hN]; ring⟩
    have := Nat.dvd_gcd hd' hrN
    rw [hs] at this
    have := Nat.le_of_dvd one_pos this
    omega
  have hne' : ¬ (s:ℤ) * i ≡ (s:ℤ) * i + s [ZMOD r] := by
    intro hm
    apply hrs
    have := hm.dvd
    simpa using this
  obtain ⟨k1, k2⟩ := side_unique (by omega) (by omega) (by exact_mod_cast hi) hp1 hne' h
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
  · exfalso
    apply hrs
    obtain ⟨c1, hc1⟩ := k1.dvd
    obtain ⟨c2, hc2⟩ := k2.dvd
    exact ⟨c1 - c2, by linear_combination hc1 - hc2⟩
  · left
    obtain ⟨c1, hc1⟩ := k1.dvd
    obtain ⟨c2, hc2⟩ := k2.dvd
    exact ⟨c1 - c2, by linear_combination hc1 - hc2⟩
  · right
    obtain ⟨c1, hc1⟩ := k1.dvd
    obtain ⟨c2, hc2⟩ := k2.dvd
    refine ⟨⟨c1 - c2, by linear_combination hc1 - hc2⟩, ⟨c1 + i * (c1 - c2), ?_⟩⟩
    linear_combination hc1 + (i:ℤ) * (hc1 - hc2)
  · exfalso
    apply hrs
    obtain ⟨c1, hc1⟩ := k1.dvd
    obtain ⟨c2, hc2⟩ := k2.dvd
    exact ⟨c1 - c2, by linear_combination hc1 - hc2⟩

end

section
open Real

theorem nt_not_one {N r ar q M t : ℕ} (hN : N = ar * r) (hq : q.Prime) (hM : N = q * M)
    (hM0 : 0 < M) (hqa : ¬ q ∣ ar) (ht0 : 0 < t) (htq : t < q) : ¬ r ∣ M * t := by
  intro h
  obtain ⟨c, hc⟩ := h
  have h1 : M * (ar * t) = M * (q * c) := by
    calc M * (ar * t) = ar * (M * t) := by ring
      _ = ar * (r * c) := by rw [hc]
      _ = (ar * r) * c := by ring
      _ = q * M * c := by rw [← hN, hM]
      _ = M * (q * c) := by ring
  have h2 : ar * t = q * c := Nat.eq_of_mul_eq_mul_left hM0 h1
  have h3 : q ∣ ar * t := ⟨c, h2⟩
  rcases (Nat.Prime.dvd_mul hq).mp h3 with h4 | h4
  · exact hqa h4
  · have := Nat.le_of_dvd ht0 h4; omega

theorem nt_coprime {q M t : ℕ} (hq : q.Prime) (h : ¬ q ∣ 1 + M * t) :
    Nat.Coprime (1 + M * t) (q * M) := by
  apply Nat.Coprime.mul_right
  · exact ((Nat.Prime.coprime_iff_not_dvd hq).mpr h).symm
  · have h1 : Nat.gcd (1 + M * t) M ∣ 1 + M * t := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (1 + M * t) M ∣ M * t := Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) t
    have h3 : Nat.gcd (1 + M * t) M ∣ 1 := (Nat.dvd_add_iff_left h2).mpr h1
    exact Nat.dvd_one.mp h3

theorem sub_mul_aux (c M t t' : ℕ) (h : t < t') : (c + M * t') - (c + M * t) = M * (t' - t) := by
  rw [Nat.mul_sub]
  have : M * t ≤ M * t' := Nat.mul_le_mul_left M h.le
  omega

theorem nt_core {N r ar q M : ℕ} (hr : 3 ≤ r) (hN : N = ar * r) (hq : q.Prime) (hM : N = q * M)
    (hqa : ¬ q ∣ ar)
    (H : ∀ t : ℕ, 0 < t → t < q → Nat.Coprime (1 + M * t) N →
      (r ∣ M * t ∨ (r ∣ 2 + M * t ∧ ¬ 2 ∣ r))) :
    (q = 2 ∧ ¬ 2 ∣ M) ∨ (q = 3 ∧ r = 3) := by
  have har : 0 < ar := by
    rcases Nat.eq_zero_or_pos ar with h | h
    · exfalso; apply hqa; rw [h]; exact dvd_zero q
    · exact h
  have hN0 : 0 < N := by rw [hN]; positivity
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, mul_zero] at hM; omega
    · exact h
  have hqr : q ∣ r := by
    have : q ∣ ar * r := by rw [← hN, hM]; exact dvd_mul_right q M
    rcases (Nat.Prime.dvd_mul hq).mp this with h | h
    · exact absurd h hqa
    · exact h
  have hrN : r ∣ N := ⟨ar, by rw [hN]; ring⟩
  have V : ∀ t : ℕ, 0 < t → t < q → ¬ q ∣ 1 + M * t → (r ∣ 2 + M * t ∧ ¬ 2 ∣ r) := by
    intro t ht0 htq hnd
    have hc : Nat.Coprime (1 + M * t) N := by rw [hM]; exact nt_coprime hq hnd
    rcases H t ht0 htq hc with h | h
    · exact absurd h (nt_not_one hN hq hM hM0 hqa ht0 htq)
    · exact h
  have V2 : ∀ t t' : ℕ, 0 < t → t < t' → t' < q → ¬ q ∣ 1 + M * t → ¬ q ∣ 1 + M * t' → False := by
    intro t t' ht0 htt htq h1 h2
    obtain ⟨d1, _⟩ := V t ht0 (by omega) h1
    obtain ⟨d2, _⟩ := V t' (by omega) htq h2
    have h3 : r ∣ (2 + M * t') - (2 + M * t) := Nat.dvd_sub d2 d1
    rw [sub_mul_aux 2 M t t' htt] at h3
    exact nt_not_one hN hq hM hM0 hqa (by omega) (by omega) h3
  have I2 : ∀ t t' : ℕ, 0 < t → t < t' → t' < q → q ∣ 1 + M * t → q ∣ 1 + M * t' → False := by
    intro t t' ht0 htt htq h1 h2
    have h3 : q ∣ (1 + M * t') - (1 + M * t) := Nat.dvd_sub h2 h1
    rw [sub_mul_aux 1 M t t' htt] at h3
    rcases (Nat.Prime.dvd_mul hq).mp h3 with h4 | h4
    · have h5 : q ∣ M * t := Dvd.dvd.mul_right h4 t
      have h6 : q ∣ 1 := (Nat.dvd_add_iff_left h5).mpr h1
      have := Nat.dvd_one.mp h6
      exact hq.one_lt.ne' this
    · have := Nat.le_of_dvd (by omega) h4; omega
  rcases Nat.lt_or_ge q 3 with hq3 | hq3
  · have hq2 : q = 2 := by have := hq.two_le; omega
    left; refine ⟨hq2, ?_⟩
    intro h2M
    subst hq2
    have hnd : ¬ 2 ∣ 1 + M * 1 := by omega
    obtain ⟨_, hodd⟩ := V 1 one_pos (by norm_num) hnd
    exact hodd hqr
  · rcases Nat.lt_or_ge q 4 with hq4 | hq4
    · have hq3' : q = 3 := by omega
      right; refine ⟨hq3', ?_⟩
      subst hq3'
      have r6 : r ∣ 6 → ¬ 2 ∣ r → r = 3 := by
        intro h6 h2
        have hle := Nat.le_of_dvd (by norm_num) h6
        interval_cases r <;> omega
      by_cases h1 : 3 ∣ 1 + M * 1
      · have h2 : ¬ 3 ∣ 1 + M * 2 := fun h2 => I2 1 2 one_pos (by norm_num) (by norm_num) h1 h2
        obtain ⟨d, hodd⟩ := V 2 (by norm_num) (by norm_num) h2
        apply r6 _ hodd
        have h3 : r ∣ 3 * (2 + M * 2) := Dvd.dvd.mul_left d 3
        have h4 : r ∣ 2 * N := Dvd.dvd.mul_left hrN 2
        have e : 3 * (2 + M * 2) = 6 + 2 * N := by rw [hM]; ring
        rw [e] at h3
        exact (Nat.dvd_add_iff_left h4).mpr h3
      · obtain ⟨d, hodd⟩ := V 1 one_pos (by norm_num) h1
        apply r6 _ hodd
        have h3 : r ∣ 3 * (2 + M * 1) := Dvd.dvd.mul_left d 3
        have e : 3 * (2 + M * 1) = 6 + N := by rw [hM]; ring
        rw [e] at h3
        exact (Nat.dvd_add_iff_left hrN).mpr h3
    · exfalso
      have hq5 : 5 ≤ q := by
        rcases Nat.lt_or_ge q 5 with h | h
        · have h4 : q = 4 := by omega
          rw [h4] at hq; exact absurd hq (by norm_num)
        · exact h
      by_cases h1 : q ∣ 1 + M * 1
      · by_cases h2 : q ∣ 1 + M * 2
        · exact I2 1 2 one_pos (by norm_num) (by omega) h1 h2
        · by_cases h3 : q ∣ 1 + M * 3
          · exact I2 1 3 one_pos (by norm_num) (by omega) h1 h3
          · exact V2 2 3 (by norm_num) (by norm_num) (by omega) h2 h3
      · by_cases h2 : q ∣ 1 + M * 2
        · by_cases h3 : q ∣ 1 + M * 3
          · exact I2 2 3 (by norm_num) (by norm_num) (by omega) h2 h3
          · exact V2 1 3 one_pos (by norm_num) (by omega) h1 h3
        · exact V2 1 2 one_pos (by norm_num) (by omega) h1 h2

/-- A prime dividing the two other arcs is very restricted. -/
theorem nt_apply {N r ar : ℕ} (hr : 3 ≤ r) (hN : N = ar * r) {i : ℕ} (hi : i < r)
    {x2 b x3 c : ℕ} {p : ℂ}
    (hp1 : p ∈ openSegment ℝ (E (r:ℤ) i) (E r (i + 1)))
    (l2 : p + E (N:ℤ) x2 * E N ((x2:ℤ) + b) * (starRingEnd ℂ) p = E N x2 + E N ((x2:ℤ) + b))
    (l3 : p + E (N:ℤ) x3 * E N ((x3:ℤ) + c) * (starRingEnd ℂ) p = E N x3 + E N ((x3:ℤ) + c))
    (hne : E (N:ℤ) x2 * E N ((x2:ℤ) + b) ≠ E N x3 * E N ((x3:ℤ) + c))
    {q : ℕ} (hq : q.Prime) (hqa : ¬ q ∣ ar) (hqN : q ∣ N)
    (d2x : q ∣ x2) (d2b : q ∣ b) (d3x : q ∣ x3) (d3c : q ∣ c) :
    (q = 2 ∧ ¬ 4 ∣ N) ∨ (q = 3 ∧ r = 3) := by
  obtain ⟨M, hM⟩ := hqN
  have har : 0 < ar := by
    rcases Nat.eq_zero_or_pos ar with h | h
    · exfalso; apply hqa; rw [h]; exact dvd_zero q
    · exact h
  have l2' : p + E (N:ℤ) (x2:ℕ) * E N ((x2 + b : ℕ) : ℤ) * (starRingEnd ℂ) p
      = E N x2 + E N ((x2 + b : ℕ) : ℤ) := by rw [Nat.cast_add]; exact l2
  have l3' : p + E (N:ℤ) (x3:ℕ) * E N ((x3 + c : ℕ) : ℤ) * (starRingEnd ℂ) p
      = E N x3 + E N ((x3 + c : ℕ) : ℤ) := by rw [Nat.cast_add]; exact l3
  have hne' : E (N:ℤ) (x2:ℕ) * E N ((x2 + b : ℕ) : ℤ) ≠ E N x3 * E N ((x3 + c : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add]; exact hne
  have key := nt_core hr hN hq hM hqa (fun t ht0 htq hc => ?_)
  · rcases key with ⟨h1, h2⟩ | h
    · left; refine ⟨h1, ?_⟩; intro h4; apply h2; subst h1; omega
    · right; exact h
  · have fix : ∀ x : ℕ, q ∣ x → (N:ℤ) ∣ ((1 + M * t : ℕ) : ℤ) * x - x := by
      intro x hx
      obtain ⟨x', hx'⟩ := hx
      refine ⟨t * x', ?_⟩
      rw [hM, hx']; push_cast; ring
    rcases galois_side hr hN har hi hp1 l2' l3' hne' hc (fix _ d2x) (fix _ (Nat.dvd_add d2x d2b))
      (fix _ d3x) (fix _ (Nat.dvd_add d3x d3c)) with h | ⟨h1, h2⟩
    · left
      have e : ((1 + M * t : ℕ) : ℤ) - 1 = ((M * t : ℕ) : ℤ) := by push_cast; ring
      rw [e] at h
      exact Int.natCast_dvd_natCast.mp h
    · right
      constructor
      · have e : ((1 + M * t : ℕ) : ℤ) + 1 = ((2 + M * t : ℕ) : ℤ) := by push_cast; ring
        rw [e] at h1
        exact Int.natCast_dvd_natCast.mp h1
      · intro h2r
        obtain ⟨c', hc'⟩ := h2
        obtain ⟨r', hr'⟩ := h2r
        rw [hr'] at hc'
        push_cast at hc'
        have : (2:ℤ) * (r' * c') = 2 * i + 1 := by linarith
        omega

theorem gcd_small {d N : ℕ} (hd : d ∣ N) (hN : 0 < N)
    (h : ∀ q : ℕ, q.Prime → q ∣ d → q = 2 ∧ ¬ 4 ∣ N) : d = 1 ∨ d = 2 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    have := Nat.eq_zero_of_zero_dvd hd
    omega
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hd0 (p := 2) (fun {q} hq hqd => (h q hq hqd).1)
  obtain ⟨k, hk⟩ : ∃ k, d = 2 ^ k := ⟨_, hpow⟩
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · left; simpa using hk
    · right; simpa using hk
  · exfalso
    have h4 : 4 ∣ d := by
      rw [hk]; exact pow_dvd_pow 2 hk2
    have h2 : 2 ∣ d := Dvd.dvd.trans (by norm_num) h4
    exact (h 2 Nat.prime_two h2).2 (h4.trans hd)

theorem arcs_coprime {m k l a b c N : ℕ} (hN : N = Nat.lcm m (Nat.lcm k l)) (hm : 0 < m)
    (hk : 0 < k) (hl : 0 < l) (ha : N = a * m) (hb : N = b * k) (hc : N = c * l) {q : ℕ}
    (hq : q.Prime) (h1 : q ∣ a) (h2 : q ∣ b) (h3 : q ∣ c) : False := by
  obtain ⟨a', rfl⟩ := h1
  obtain ⟨b', rfl⟩ := h2
  obtain ⟨c', rfl⟩ := h3
  have hq0 := hq.pos
  have e2 : a' * m = b' * k := by
    apply Nat.eq_of_mul_eq_mul_left hq0
    rw [← mul_assoc, ← ha, ← mul_assoc, ← hb]
  have e3 : a' * m = c' * l := by
    apply Nat.eq_of_mul_eq_mul_left hq0
    rw [← mul_assoc, ← ha, ← mul_assoc, ← hc]
  have d1 : m ∣ a' * m := dvd_mul_left m a'
  have d2 : k ∣ a' * m := by rw [e2]; exact dvd_mul_left k b'
  have d3 : l ∣ a' * m := by rw [e3]; exact dvd_mul_left l c'
  have d : N ∣ a' * m := by rw [hN]; exact Nat.lcm_dvd d1 (Nat.lcm_dvd d2 d3)
  have hN0 : 0 < N := by rw [hN]; exact Nat.lcm_pos hm (Nat.lcm_pos hk hl)
  have e : N = q * (a' * m) := by rw [ha]; ring
  have hpos : 0 < a' * m := by
    rcases Nat.eq_zero_or_pos (a' * m) with h | h
    · rw [e, h, mul_zero] at hN0; omega
    · exact h
  have hle := Nat.le_of_dvd hpos d
  have h2 := hq.two_le
  nlinarith

theorem size_one {a b c N : ℕ} (hab : Nat.Coprime a b) (hac : Nat.Coprime a c)
    (hbc : Nat.Coprime b c) (ha : a ∣ N) (hb : b ∣ N) (hc : c ∣ N) (hN : 0 < N) :
    a * b * c ≤ N := by
  have h1 : a * b ∣ N := Nat.Coprime.mul_dvd_of_dvd_of_dvd hab ha hb
  have h2 : Nat.Coprime (a * b) c := Nat.Coprime.mul_left hac hbc
  exact Nat.le_of_dvd hN (Nat.Coprime.mul_dvd_of_dvd_of_dvd h2 h1 hc)

theorem size_two {a b c N : ℕ} (hab : Nat.gcd a b = 2) (hac : Nat.Coprime a c)
    (hbc : Nat.Coprime b c) (ha : a ∣ N) (hb : b ∣ N) (hc : c ∣ N) (hN : 0 < N) :
    a * b * c ≤ 2 * N ∧ 2 ∣ a ∧ 2 ∣ b ∧ ¬ 2 ∣ c := by
  have h1 : Nat.lcm a b ∣ N := Nat.lcm_dvd ha hb
  have h2 : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
  rw [hab] at h2
  have h3 : Nat.Coprime (a * b) c := Nat.Coprime.mul_left hac hbc
  have h4 : Nat.Coprime (Nat.lcm a b) c :=
    Nat.Coprime.coprime_dvd_left ⟨2, by rw [← h2]; ring⟩ h3
  have h5 := Nat.le_of_dvd hN (Nat.Coprime.mul_dvd_of_dvd_of_dvd h4 h1 hc)
  have d2a : 2 ∣ a := by rw [← hab]; exact Nat.gcd_dvd_left a b
  have d2b : 2 ∣ b := by rw [← hab]; exact Nat.gcd_dvd_right a b
  refine ⟨?_, d2a, d2b, ?_⟩
  · calc a * b * c = 2 * Nat.lcm a b * c := by rw [h2]
      _ = 2 * (Nat.lcm a b * c) := by ring
      _ ≤ 2 * N := by omega
  · intro d2c
    have h6 := Nat.dvd_gcd d2a d2c
    rw [Nat.Coprime.gcd_eq_one hac] at h6
    omega

theorem four_dvd {X Y Z : ℤ} (h : X % 2 + Y % 2 + Z % 2 ≤ 1) : (4:ℤ) ∣ X * Y * Z := by
  have h' : ((2:ℤ) ∣ X ∧ (2:ℤ) ∣ Y) ∨ ((2:ℤ) ∣ X ∧ (2:ℤ) ∣ Z) ∨ ((2:ℤ) ∣ Y ∧ (2:ℤ) ∣ Z) := by omega
  rcases h' with ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ | ⟨⟨x, rfl⟩, ⟨z, rfl⟩⟩ | ⟨⟨y, rfl⟩, ⟨z, rfl⟩⟩
  · exact ⟨x * y * Z, by ring⟩
  · exact ⟨x * Y * z, by ring⟩
  · exact ⟨X * y * z, by ring⟩

end

section
open Real

theorem E_mul (N x y : ℤ) : E N x * E N y = E N (x + y) := by
  unfold E
  rw [← cis_add]
  congr 1; push_cast; ring

theorem prod_ne {N s2 b s3 c : ℤ} (hN : 0 < N) (hbc : b + c < N)
    (h : (s3 < s2 ∧ s2 < s3 + c ∧ s3 + c < s2 + b) ∨ (s2 < s3 ∧ s3 < s2 + b ∧ s2 + b < s3 + c)) :
    E N s2 * E N (s2 + b) ≠ E N s3 * E N (s3 + c) := by
  rw [E_mul, E_mul]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact (E_ne_of_lt hN (by omega) (by omega)).symm
  · exact E_ne_of_lt hN (by omega) (by omega)

/-- Three concurrent chords in chain position with small arcs cannot exist. -/
theorem chain_contra {N p1 p2 p3 e1 e2 e3 κ : ℤ} (hN : 0 < N)
    (h1 : p1 < p2) (h2 : p2 < p3) (h3 : p3 < p1 + e1) (h4 : p1 + e1 < p2 + e2)
    (h5 : p2 + e2 < p3 + e3) (hang : 2 * (e1 + e3) ≤ N)
    (hκ : κ = 1 ∨ (κ = 2 ∧
      p1 % 2 + (p1 + e1) % 2 + p2 % 2 + (p2 + e2) % 2 + p3 % 2 + (p3 + e3) % 2 = 1))
    (hsize : e1 * e2 * e3 ≤ κ * N) {p w : ℂ}
    (l1 : p + E N p1 * E N (p1 + e1) * w = E N p1 + E N (p1 + e1))
    (l2 : p + E N p2 * E N (p2 + e2) * w = E N p2 + E N (p2 + e2))
    (l3 : p + E N p3 * E N (p3 + e3) * w = E N p3 + E N (p3 + e3)) : False := by
  have hs := sine_eq hN h1 h2 h3 h4 h5 (by omega) l1 l2 l3
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = p2 - p1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = p3 - p2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = p1 + e1 - p3 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = p2 + e2 - (p1 + e1) := ⟨_, rfl⟩
  obtain ⟨w', hw⟩ : ∃ w' : ℤ, w' = p3 + e3 - (p2 + e2) := ⟨_, rfl⟩
  have hz : p3 + e3 - p1 = u + x + v + y + w' := by omega
  rw [← hu, ← hx, ← hv, ← hy, ← hw, hz] at hs
  push_cast at hs
  have he1 : e1 = u + x + v := by omega
  have he2 : e2 = x + v + y := by omega
  have he3 : e3 = v + y + w' := by omega
  have hprod0 : 0 ≤ e1 * e2 * e3 := by
    have g1 : 0 < e1 := by omega
    have g2 : 0 < e2 := by omega
    have g3 : 0 < e3 := by omega
    positivity
  have hsq : ((u + x + v) * (x + v + y) * (v + y + w')) ^ 2 ≤ κ ^ 2 * N ^ 2 := by
    rw [← he1, ← he2, ← he3, ← mul_pow]
    exact pow_le_pow_left₀ hprod0 hsize 2
  have hκ1 : 1 ≤ κ ^ 2 := by rcases hκ with h | ⟨h, _⟩ <;> rw [h] <;> norm_num
  have hκ4 : κ ^ 2 ≤ 4 := by rcases hκ with h | ⟨h, _⟩ <;> rw [h] <;> norm_num
  obtain ⟨r1, r2⟩ := al_int (by omega) (by omega) (by omega) (by omega) (by omega) hκ1 hκ4
    (by omega) hsq hs
  rcases hκ with h | ⟨h, hpar⟩
  · rw [h] at r2
    norm_num at r2
    linarith
  · rw [h] at r2
    have hA : (4:ℤ) ∣ u * v * w' := four_dvd (by omega)
    have hB : (4:ℤ) ∣ x * y * (u + x + v + y + w') := four_dvd (by omega)
    obtain ⟨A, hA⟩ := hA
    obtain ⟨B, hB⟩ := hB
    rw [hA, hB] at r1 r2
    norm_num at r2
    omega

theorem side_grid {N r ar i : ℕ} (hr : 0 < r) (har : 0 < ar) (hN : N = ar * r) {p : ℂ}
    (hp : p ∈ openSegment ℝ (E (r:ℤ) i) (E r (i + 1))) :
    p ∈ openSegment ℝ (E (N:ℤ) ((ar * i : ℕ) : ℤ)) (E N (((ar * i : ℕ) : ℤ) + ar)) := by
  have hNz : (N:ℤ) = (ar:ℤ) * r := by rw [hN]; push_cast; ring
  rw [E_scale (by exact_mod_cast hr) (by exact_mod_cast har) hNz (x := (i:ℤ)),
    E_scale (by exact_mod_cast hr) (by exact_mod_cast har) hNz (x := (i:ℤ) + 1)] at hp
  have e3 : (ar:ℤ) * ((i:ℤ) + 1) = ((ar * i : ℕ) : ℤ) + ar := by push_cast; ring
  have e4 : (ar:ℤ) * (i:ℤ) = ((ar * i : ℕ) : ℤ) := by push_cast; ring
  rw [e3, e4] at hp
  exact hp

theorem pos_bound {N ar r i : ℕ} (hN : N = ar * r) (hi : i < r) : ar * i + ar ≤ N := by
  rw [hN]
  calc ar * i + ar = ar * (i + 1) := by ring
    _ ≤ ar * r := Nat.mul_le_mul_left ar hi

theorem arc_lt {N a b m k : ℕ} (ha : N = a * m) (hb : N = b * k) (ha0 : 0 < a)
    (hmk : m < k) : b < a := by
  by_contra hcon
  have h1 : a * m < a * k := (Nat.mul_lt_mul_left ha0).mpr hmk
  have h2 : a * k ≤ b * k := Nat.mul_le_mul_right k (not_lt.mp hcon)
  omega

end

section
open Real

theorem arc_ge_three {x1 a x2 b x3 c : ℤ}
    (IAK : (x2 < x1 ∧ x1 < x2 + b ∧ x2 + b < x1 + a) ∨ (x1 < x2 ∧ x2 < x1 + a ∧ x1 + a < x2 + b))
    (IAL : (x3 < x1 ∧ x1 < x3 + c ∧ x3 + c < x1 + a) ∨ (x1 < x3 ∧ x3 < x1 + a ∧ x1 + a < x3 + c))
    (IKL : (x3 < x2 ∧ x2 < x3 + c ∧ x3 + c < x2 + b) ∨ (x2 < x3 ∧ x3 < x2 + b ∧ x2 + b < x3 + c)) :
    3 ≤ c := by
  omega

/-- The exceptional case of the triangle: arcs `6` and `3` of two polygons, one refining
the other, so that their sides cannot cross. -/
theorem tri_contra {x2 b x3 c j t : ℤ}
    (IKL : (x3 < x2 ∧ x2 < x3 + c ∧ x3 + c < x2 + b) ∨ (x2 < x3 ∧ x3 < x2 + b ∧ x2 + b < x3 + c))
    (hb : b = 6) (hc : c = 3) (hx2 : x2 = 6 * j) (hx3 : x3 = 3 * t) : False := by
  omega

theorem chain_cases {N x1 a x2 b x3 c κ : ℤ} (hN : 0 < N) (hba : b < a) (hcb : c < b)
    (IAK : (x2 < x1 ∧ x1 < x2 + b ∧ x2 + b < x1 + a) ∨ (x1 < x2 ∧ x2 < x1 + a ∧ x1 + a < x2 + b))
    (IAL : (x3 < x1 ∧ x1 < x3 + c ∧ x3 + c < x1 + a) ∨ (x1 < x3 ∧ x3 < x1 + a ∧ x1 + a < x3 + c))
    (IKL : (x3 < x2 ∧ x2 < x3 + c ∧ x3 + c < x2 + b) ∨ (x2 < x3 ∧ x3 < x2 + b ∧ x2 + b < x3 + c))
    (hang : 2 * (a + b) ≤ N)
    (hκ : κ = 1 ∨ (κ = 2 ∧
      x1 % 2 + (x1 + a) % 2 + x2 % 2 + (x2 + b) % 2 + x3 % 2 + (x3 + c) % 2 = 1))
    (hsize : a * b * c ≤ κ * N) {p w : ℂ}
    (l1 : p + E N x1 * E N (x1 + a) * w = E N x1 + E N (x1 + a))
    (l2 : p + E N x2 * E N (x2 + b) * w = E N x2 + E N (x2 + b))
    (l3 : p + E N x3 * E N (x3 + c) * w = E N x3 + E N (x3 + c)) : False := by
  have s1 : c * b * a ≤ κ * N := by linarith
  have s2 : b * c * a ≤ κ * N := by linarith
  have s3 : b * a * c ≤ κ * N := by linarith
  have s4 : c * a * b ≤ κ * N := by linarith
  have s5 : a * c * b ≤ κ * N := by linarith
  have q1 : κ = 1 ∨ (κ = 2 ∧
      x3 % 2 + (x3 + c) % 2 + x2 % 2 + (x2 + b) % 2 + x1 % 2 + (x1 + a) % 2 = 1) :=
    hκ.imp id (fun h => ⟨h.1, by linarith [h.2]⟩)
  have q2 : κ = 1 ∨ (κ = 2 ∧
      x2 % 2 + (x2 + b) % 2 + x3 % 2 + (x3 + c) % 2 + x1 % 2 + (x1 + a) % 2 = 1) :=
    hκ.imp id (fun h => ⟨h.1, by linarith [h.2]⟩)
  have q3 : κ = 1 ∨ (κ = 2 ∧
      x2 % 2 + (x2 + b) % 2 + x1 % 2 + (x1 + a) % 2 + x3 % 2 + (x3 + c) % 2 = 1) :=
    hκ.imp id (fun h => ⟨h.1, by linarith [h.2]⟩)
  have q4 : κ = 1 ∨ (κ = 2 ∧
      x3 % 2 + (x3 + c) % 2 + x1 % 2 + (x1 + a) % 2 + x2 % 2 + (x2 + b) % 2 = 1) :=
    hκ.imp id (fun h => ⟨h.1, by linarith [h.2]⟩)
  have q5 : κ = 1 ∨ (κ = 2 ∧
      x1 % 2 + (x1 + a) % 2 + x3 % 2 + (x3 + c) % 2 + x2 % 2 + (x2 + b) % 2 = 1) :=
    hκ.imp id (fun h => ⟨h.1, by linarith [h.2]⟩)
  have a1 : 2 * (c + a) ≤ N := by linarith
  have a2 : 2 * (b + a) ≤ N := by linarith
  have a3 : 2 * (b + c) ≤ N := by linarith
  have a4 : 2 * (c + b) ≤ N := by linarith
  have a5 : 2 * (a + c) ≤ N := by linarith
  rcases IAK with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ <;> rcases IAL with ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ <;>
    rcases IKL with ⟨n1, n2, n3⟩ | ⟨n1, n2, n3⟩
  · exact chain_contra hN n1 k1 m2 n3 k3 a1 q1 s1 l3 l2 l1
  · exact chain_contra hN n1 m1 k2 n3 m3 a2 q2 s2 l2 l3 l1
  · linarith
  · exact chain_contra hN k1 m1 n2 k3 m3 a3 q3 s3 l2 l1 l3
  · exact chain_contra hN m1 k1 n2 m3 k3 a4 q4 s4 l3 l1 l2
  · linarith
  · exact chain_contra hN m1 n1 k2 m3 n3 hang q5 s5 l1 l3 l2
  · exact chain_contra hN k1 n1 m2 k3 n3 a5 hκ hsize l1 l2 l3

end

section
open Real

set_option maxHeartbeats 1000000 in
theorem triple_contra {m k l i j t : ℕ} (hm : 3 ≤ m) (hmk : m < k) (hkl : k < l)
    (hi : i < m) (hj : j < k) (ht : t < l) {p : ℂ}
    (hp1 : p ∈ openSegment ℝ (E (m:ℤ) i) (E m (i + 1)))
    (hp2 : p ∈ openSegment ℝ (E (k:ℤ) j) (E k (j + 1)))
    (hp3 : p ∈ openSegment ℝ (E (l:ℤ) t) (E l (t + 1))) : False := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = Nat.lcm m (Nat.lcm k l) := ⟨_, rfl⟩
  have hN0 : 0 < N := by
    rw [hNdef]; exact Nat.lcm_pos (by omega) (Nat.lcm_pos (by omega) (by omega))
  obtain ⟨a, ha⟩ : ∃ a, N = a * m := by
    obtain ⟨a, h⟩ : m ∣ N := by rw [hNdef]; exact Nat.dvd_lcm_left _ _
    exact ⟨a, by rw [h]; ring⟩
  obtain ⟨b, hb⟩ : ∃ b, N = b * k := by
    obtain ⟨b, h⟩ : k ∣ N := by
      rw [hNdef]; exact (Nat.dvd_lcm_left k l).trans (Nat.dvd_lcm_right _ _)
    exact ⟨b, by rw [h]; ring⟩
  obtain ⟨c, hc⟩ : ∃ c, N = c * l := by
    obtain ⟨c, h⟩ : l ∣ N := by
      rw [hNdef]; exact (Nat.dvd_lcm_right k l).trans (Nat.dvd_lcm_right _ _)
    exact ⟨c, by rw [h]; ring⟩
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, zero_mul] at ha; omega
    · exact h
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, zero_mul] at hb; omega
    · exact h
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, zero_mul] at hc; omega
    · exact h
  have hba : b < a := arc_lt ha hb ha0 hmk
  have hcb : c < b := arc_lt hb hc hb0 hkl
  have daN : a ∣ N := ⟨m, ha⟩
  have dbN : b ∣ N := ⟨k, hb⟩
  have dcN : c ∣ N := ⟨l, hc⟩
  have h3a : a * 3 ≤ N := by rw [ha]; exact Nat.mul_le_mul_left a hm
  have h4b : b * 4 ≤ N := by rw [hb]; exact Nat.mul_le_mul_left b (by omega)
  have hNpos : (0:ℤ) < N := by exact_mod_cast hN0
  obtain ⟨x1, hx1⟩ : ∃ x1 : ℕ, x1 = a * i := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2 : ℕ, x2 = b * j := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x3 : ℕ, x3 = c * t := ⟨_, rfl⟩
  have hq1 := side_grid (by omega) ha0 ha hp1
  have hq2 := side_grid (by omega) hb0 hb hp2
  have hq3 := side_grid (by omega) hc0 hc hp3
  rw [← hx1] at hq1
  rw [← hx2] at hq2
  rw [← hx3] at hq3
  have b1 : x1 + a ≤ N := by rw [hx1]; exact pos_bound ha hi
  have b2 : x2 + b ≤ N := by rw [hx2]; exact pos_bound hb hj
  have b3 : x3 + c ≤ N := by rw [hx3]; exact pos_bound hc ht
  have za : (0:ℤ) < a := by exact_mod_cast ha0
  have zb : (0:ℤ) < b := by exact_mod_cast hb0
  have zc : (0:ℤ) < c := by exact_mod_cast hc0
  have z1 : (0:ℤ) ≤ x1 := by exact_mod_cast Nat.zero_le x1
  have z2 : (0:ℤ) ≤ x2 := by exact_mod_cast Nat.zero_le x2
  have z3 : (0:ℤ) ≤ x3 := by exact_mod_cast Nat.zero_le x3
  have y1 : (x1:ℤ) + a ≤ N := by exact_mod_cast b1
  have y2 : (x2:ℤ) + b ≤ N := by exact_mod_cast b2
  have y3 : (x3:ℤ) + c ≤ N := by exact_mod_cast b3
  have zba : (b:ℤ) < a := by exact_mod_cast hba
  have zcb : (c:ℤ) < b := by exact_mod_cast hcb
  have z3a : (a:ℤ) * 3 ≤ N := by exact_mod_cast h3a
  have z4b : (b:ℤ) * 4 ≤ N := by exact_mod_cast h4b
  have IAK := interlace hNpos za z1 y1 zb z2 y2 (by omega) (by omega) hq1 hq2
  have IAL := interlace hNpos za z1 y1 zc z3 y3 (by omega) (by omega) hq1 hq3
  have IKL := interlace hNpos zb z2 y2 zc z3 y3 (by omega) (by omega) hq2 hq3
  have l1 := seg_line hNpos za (by omega) hq1
  have l2 := seg_line hNpos zb (by omega) hq2
  have l3 := seg_line hNpos zc (by omega) hq3
  have nAK := prod_ne hNpos (by omega) IAK
  have nAL := prod_ne hNpos (by omega) IAL
  have nKL := prod_ne hNpos (by omega) IKL
  have d1 : ∀ q : ℕ, q ∣ a → q ∣ x1 := fun q h => by rw [hx1]; exact Dvd.dvd.mul_right h i
  have d2 : ∀ q : ℕ, q ∣ b → q ∣ x2 := fun q h => by rw [hx2]; exact Dvd.dvd.mul_right h j
  have d3 : ∀ q : ℕ, q ∣ c → q ∣ x3 := fun q h => by rw [hx3]; exact Dvd.dvd.mul_right h t
  have cop : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ b → q ∣ c → False := fun q hq h1 h2 h3 =>
    arcs_coprime hNdef (by omega) (by omega) (by omega) ha hb hc hq h1 h2 h3
  have R_m : ∀ q : ℕ, q.Prime → q ∣ b → q ∣ c → (q = 2 ∧ ¬ 4 ∣ N) ∨ (q = 3 ∧ m = 3) :=
    fun q hq hqb hqc => nt_apply hm ha hi hp1 l2 l3 nKL hq (fun hqa => cop q hq hqa hqb hqc)
      (hqb.trans dbN) (d2 q hqb) hqb (d3 q hqc) hqc
  have R_k : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ c → q = 2 ∧ ¬ 4 ∣ N := by
    intro q hq hqa hqc
    rcases nt_apply (by omega) hb hj hp2 l1 l3 nAL hq (fun hqb => cop q hq hqa hqb hqc)
      (hqa.trans daN) (d1 q hqa) hqa (d3 q hqc) hqc with h | ⟨_, h⟩
    · exact h
    · omega
  have R_l : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ b → q = 2 ∧ ¬ 4 ∣ N := by
    intro q hq hqa hqb
    rcases nt_apply (by omega) hc ht hp3 l1 l2 nAK hq (fun hqc => cop q hq hqa hqb hqc)
      (hqa.trans daN) (d1 q hqa) hqa (d2 q hqb) hqb with h | ⟨_, h⟩
    · exact h
    · omega
  have gAC : Nat.gcd a c = 1 ∨ Nat.gcd a c = 2 :=
    gcd_small ((Nat.gcd_dvd_left a c).trans daN) hN0 (fun q hq hqd =>
      R_k q hq (hqd.trans (Nat.gcd_dvd_left a c)) (hqd.trans (Nat.gcd_dvd_right a c)))
  have gAB : Nat.gcd a b = 1 ∨ Nat.gcd a b = 2 :=
    gcd_small ((Nat.gcd_dvd_left a b).trans daN) hN0 (fun q hq hqd =>
      R_l q hq (hqd.trans (Nat.gcd_dvd_left a b)) (hqd.trans (Nat.gcd_dvd_right a b)))
  by_cases h3 : 3 ∣ Nat.gcd b c
  · -- the exceptional triangle case
    have h3b : 3 ∣ b := h3.trans (Nat.gcd_dvd_left b c)
    have h3c : 3 ∣ c := h3.trans (Nat.gcd_dvd_right b c)
    have hm3 : m = 3 := by
      rcases R_m 3 Nat.prime_three h3b h3c with ⟨h, _⟩ | ⟨_, h⟩
      · omega
      · exact h
    obtain ⟨b', hb'⟩ := h3b
    obtain ⟨c', hc'⟩ := h3c
    rw [hm3] at ha
    have hac' : a = c' * l := by
      have e1 : N = 3 * (c' * l) := by rw [hc, hc']; ring
      omega
    have hab' : a = b' * k := by
      have e1 : N = 3 * (b' * k) := by rw [hb, hb']; ring
      omega
    have hc'g : c' ∣ Nat.gcd a c := Nat.dvd_gcd ⟨l, hac'⟩ ⟨3, by rw [hc']; ring⟩
    have hb'g : b' ∣ Nat.gcd a b := Nat.dvd_gcd ⟨k, hab'⟩ ⟨3, by rw [hb']; ring⟩
    have hc'le : c' ≤ 2 := by
      rcases gAC with h | h <;> rw [h] at hc'g
      · have := Nat.le_of_dvd one_pos hc'g
        omega
      · exact Nat.le_of_dvd (by norm_num) hc'g
    have hb'le : b' ≤ 2 := by
      rcases gAB with h | h <;> rw [h] at hb'g
      · have := Nat.le_of_dvd one_pos hb'g
        omega
      · exact Nat.le_of_dvd (by norm_num) hb'g
    clear IAK IAL gAC gAB
    have hb2 : b' = 2 := by omega
    have hc1 : c' = 1 := by omega
    have hx2e : x2 = 6 * j := by rw [hx2, hb', hb2]
    have hx3e : x3 = 3 * t := by rw [hx3, hc', hc1]
    have hb6 : b = 6 := by omega
    have hc3 : c = 3 := by omega
    exact tri_contra IKL (by exact_mod_cast hb6) (by exact_mod_cast hc3)
      (j := (j:ℤ)) (t := (t:ℤ)) (by exact_mod_cast hx2e) (by exact_mod_cast hx3e)
  · have R_m' : ∀ q : ℕ, q.Prime → q ∣ Nat.gcd b c → q = 2 ∧ ¬ 4 ∣ N := by
      intro q hq hqd
      rcases R_m q hq (hqd.trans (Nat.gcd_dvd_left b c)) (hqd.trans (Nat.gcd_dvd_right b c))
        with h | ⟨h, _⟩
      · exact h
      · exfalso; rw [h] at hqd; exact h3 hqd
    have gBC : Nat.gcd b c = 1 ∨ Nat.gcd b c = 2 :=
      gcd_small ((Nat.gcd_dvd_left b c).trans dbN) hN0 R_m'
    have hc3z : (3:ℤ) ≤ c := arc_ge_three IAK IAL IKL
    have hc3 : 3 ≤ c := by exact_mod_cast hc3z
    have hsz : ∃ κ : ℤ, (κ = 1 ∨ (κ = 2 ∧ (x1:ℤ) % 2 + ((x1:ℤ) + a) % 2 + (x2:ℤ) % 2
        + ((x2:ℤ) + b) % 2 + (x3:ℤ) % 2 + ((x3:ℤ) + c) % 2 = 1)) ∧ (a:ℤ) * b * c ≤ κ * N := by
      clear IAK IAL IKL
      rcases gAB with hAB | hAB <;> rcases gAC with hAC | hAC <;> rcases gBC with hBC | hBC
      · refine ⟨1, Or.inl rfl, ?_⟩
        have h := size_one hAB hAC hBC daN dbN dcN hN0
        rw [one_mul]
        exact_mod_cast h
      · obtain ⟨h, e1, e2, e3⟩ := size_two hBC (Nat.Coprime.symm hAB) (Nat.Coprime.symm hAC)
          dbN dcN daN hN0
        have f2 := d2 2 e1
        have f3 := d3 2 e2
        refine ⟨2, Or.inr ⟨rfl, by omega⟩, ?_⟩
        have h' : a * b * c ≤ 2 * N := by
          calc a * b * c = b * c * a := by ring
            _ ≤ 2 * N := h
        exact_mod_cast h'
      · obtain ⟨h, e1, e2, e3⟩ := size_two hAC hAB (Nat.Coprime.symm hBC) daN dcN dbN hN0
        have f1 := d1 2 e1
        have f3 := d3 2 e2
        refine ⟨2, Or.inr ⟨rfl, by omega⟩, ?_⟩
        have h' : a * b * c ≤ 2 * N := by
          calc a * b * c = a * c * b := by ring
            _ ≤ 2 * N := h
        exact_mod_cast h'
      · exfalso
        exact cop 2 Nat.prime_two (by rw [← hAC]; exact Nat.gcd_dvd_left a c)
          (by rw [← hBC]; exact Nat.gcd_dvd_left b c) (by rw [← hAC]; exact Nat.gcd_dvd_right a c)
      · obtain ⟨h, e1, e2, e3⟩ := size_two hAB hAC hBC daN dbN dcN hN0
        have f1 := d1 2 e1
        have f2 := d2 2 e2
        refine ⟨2, Or.inr ⟨rfl, by omega⟩, ?_⟩
        exact_mod_cast h
      · exfalso
        exact cop 2 Nat.prime_two (by rw [← hAB]; exact Nat.gcd_dvd_left a b)
          (by rw [← hAB]; exact Nat.gcd_dvd_right a b) (by rw [← hBC]; exact Nat.gcd_dvd_right b c)
      · exfalso
        exact cop 2 Nat.prime_two (by rw [← hAB]; exact Nat.gcd_dvd_left a b)
          (by rw [← hAB]; exact Nat.gcd_dvd_right a b) (by rw [← hAC]; exact Nat.gcd_dvd_right a c)
      · exfalso
        exact cop 2 Nat.prime_two (by rw [← hAB]; exact Nat.gcd_dvd_left a b)
          (by rw [← hAB]; exact Nat.gcd_dvd_right a b) (by rw [← hAC]; exact Nat.gcd_dvd_right a c)
    obtain ⟨κ, hκ, hsize⟩ := hsz
    have h12 : 12 * a ≤ a * b * c := by
      calc 12 * a = a * (4 * 3) := by ring
        _ ≤ a * (b * c) := Nat.mul_le_mul_left a (Nat.mul_le_mul (by omega) hc3)
        _ = a * b * c := by ring
    have h15 : 15 * b ≤ a * b * c := by
      calc 15 * b = (5 * b) * 3 := by ring
        _ ≤ (a * b) * c := Nat.mul_le_mul (Nat.mul_le_mul_right b (by omega)) hc3
    have h12z : 12 * (a:ℤ) ≤ (a:ℤ) * b * c := by exact_mod_cast h12
    have h15z : 15 * (b:ℤ) ≤ (a:ℤ) * b * c := by exact_mod_cast h15
    have hκ2 : κ * (N:ℤ) ≤ 2 * N := by
      rcases hκ with h | ⟨h, _⟩
      · rw [h]; linarith
      · rw [h]
    have hang : 2 * ((a:ℤ) + b) ≤ N := by linarith
    exact chain_cases hNpos zba zcb IAK IAL IKL hang hκ hsize l1 l2 l3

theorem no_triple : OMA.S_oeis_a399145.noTriple 1 := by
  intro m k l i j t hm hmk hkl hi hj ht p hp1 hp2 hp3
  rw [side_iff (by omega) hi] at hp1
  rw [side_iff (by omega) hj] at hp2
  rw [side_iff (by omega) ht] at hp3
  exact triple_contra hm hmk hkl hi hj ht hp1 hp2 hp3

end

end OMA.P_oeis_a399145_R1_H1

theorem OMA.solution : OMA.R_oeis_a399145_R1.H1 := OMA.P_oeis_a399145_R1_H1.no_triple
