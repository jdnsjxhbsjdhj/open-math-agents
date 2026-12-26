import OMAReductions.R_arxiv_2603_29973_R1
import Mathlib

/-! Represent Sun's third series by a three-dimensional period. The angular moments of
2 + 2 cos give the central binomial coefficients. The moments of b + 2 i sqrt(-c) cos
give the central coefficients of (X² + bX + c)^n by constant-term extraction. The
resulting w satisfies |w| ≤ 4 * 21 * 101 / 40804 < 1. Summing (16k+3) w^k gives
(3+13w)/(1-w)^2. H1 asks for this integral representation, H2 for the special value
of the resulting elementary integral. Absolute convergence of the original sum is proved below.
Credit: @jarrettbranch. -/

namespace OMA.R_arxiv_2603_29973_R1_H3_R1

open OMA.S_arxiv_2603_29973

open Polynomial

private theorem shifted_coeff_bound (P : ℤ[X]) (M : ℤ) (hM : 0 ≤ M)
    (h : ∀ i, |P.coeff i| ≤ M) (s i : ℕ) : |(P * X^s).coeff i| ≤ M := by
  rw [coeff_mul_X_pow']
  split <;> simp_all

private theorem triple_bound (x y z b c M : ℤ) (hx : |x| ≤ M) (hy : |y| ≤ M)
    (hz : |z| ≤ M) : |x + y*b + z*c| ≤ M*(1+|b|+|c|) := by
  calc
    _ ≤ |x| + |y*b| + |z*c| := (abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))
    _ ≤ M + M*|b| + M*|c| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (add_le_add hx (mul_le_mul_of_nonneg_right hy (abs_nonneg b)))
        (mul_le_mul_of_nonneg_right hz (abs_nonneg c))
    _ = _ := by ring

theorem trinomial_coeff_bound (b c : ℤ) (n i : ℕ) :
    |(((X^2 + C b * X + C c : ℤ[X])^n).coeff i)| ≤ (1+|b|+|c|)^n := by
  induction n generalizing i with
  | zero => simp [coeff_one]; split <;> norm_num
  | succ n ih =>
    let P := (X^2 + C b * X + C c : ℤ[X])^n
    let M := (1+|b|+|c|)^n
    have hm : 0 ≤ M := by dsimp [M]; positivity
    have ha := shifted_coeff_bound P M hm ih 2 i
    have hb := shifted_coeff_bound P M hm ih 1 i
    simp only [pow_one] at hb
    have he : (X^2 + C b * X + C c : ℤ[X])^(n+1) =
        P * X^2 + (P * X) * C b + P * C c := by dsimp [P]; ring
    rw [he, coeff_add, coeff_add, coeff_mul_C P i c, coeff_mul_C (P*X) i b,
      pow_succ (1+|b|+|c|) n]
    exact triple_bound _ _ _ b c M ha hb (ih i)


private theorem trinomial_bound_real (n : ℕ) (b c : ℤ) :
    |(OMA.S_arxiv_2603_29973.trinomial n b c : ℝ)| ≤ (1+|(b:ℝ)|+|(c:ℝ)|)^n := by
  unfold OMA.S_arxiv_2603_29973.trinomial
  exact_mod_cast trinomial_coeff_bound b c n n

theorem series_three_summable :
    Summable (term 16 3 19 (-20) 9 (-5) (-((202 : ℝ)^2))) := by
  let r : ℝ := 36000/40804
  have hr : ‖r‖ < 1 := by norm_num [r, Real.norm_eq_abs]
  have h0 := (summable_geometric_of_norm_lt_one hr).mul_left (3:ℝ)
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (16:ℝ)
  have hmajor : Summable (fun k : ℕ => (16*(k:ℝ)+3)*r^k) := by
    apply (h1.add h0).congr
    intro k
    ring
  apply hmajor.of_norm_bounded
  intro k
  have hc : ((Nat.choose (2*k) k : ℕ) : ℝ) ≤ (4:ℝ)^k := by
    exact_mod_cast (show (2*k).choose k ≤ 4^k by
      simpa only [pow_mul, Nat.reducePow] using Nat.choose_le_two_pow (2*k) k)
  have ha := trinomial_bound_real k 19 (-20)
  have hb := trinomial_bound_real (2*k) 9 (-5)
  norm_num at ha
  norm_num at hb
  change ‖_‖ ≤ (16*(k:ℝ)+3)*r^k
  rw [Real.norm_eq_abs]
  unfold term
  push_cast
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow]
  rw [abs_of_nonneg (by positivity : 0 ≤ 16*(k:ℝ)+3),
      abs_of_nonneg (Nat.cast_nonneg _), abs_neg, abs_of_nonneg (by positivity : 0 ≤ (202:ℝ)^2)]
  calc
    _ ≤ (16*(k:ℝ)+3)*4^k*40^k*15^(2*k)/(202^2)^k := by gcongr
    _ = _ := by
      have he : r = (4*40*15^2 : ℝ) / 202^2 := by norm_num [r]
      rw [he, div_pow, mul_pow, mul_pow, pow_mul]
      ring


/-- Constant-term integral representation of the series. -/
def H1 : Prop :=
  let w (s t v : ℝ) : ℂ :=
    (2 + 2 * (Real.cos (2 * Real.pi * s) : ℂ)) *
    (19 + 2 * Complex.I * (Real.sqrt 20 : ℂ) * (Real.cos (2 * Real.pi * t) : ℂ)) *
    (9 + 2 * Complex.I * (Real.sqrt 5 : ℂ) * (Real.cos (2 * Real.pi * v) : ℂ))^2 / (-40804)
  (∑' k, term 16 3 19 (-20) 9 (-5) (-((202 : ℝ)^2)) k) = (∫ s : ℝ in 0..1, ∫ t : ℝ in 0..1, ∫ v : ℝ in 0..1, ((3 + 13*w s t v)/(1-w s t v)^2).re)

/-- Special-value evaluation of the elementary period. -/
def H2 : Prop :=
  let w (s t v : ℝ) : ℂ :=
    (2 + 2 * (Real.cos (2 * Real.pi * s) : ℂ)) *
    (19 + 2 * Complex.I * (Real.sqrt 20 : ℂ) * (Real.cos (2 * Real.pi * t) : ℂ)) *
    (9 + 2 * Complex.I * (Real.sqrt 5 : ℂ) * (Real.cos (2 * Real.pi * v) : ℂ))^2 / (-40804)
  (∫ s : ℝ in 0..1, ∫ t : ℝ in 0..1, ∫ v : ℝ in 0..1, ((3 + 13*w s t v)/(1-w s t v)^2).re) = 43 * Real.sqrt 101 / (75 * Real.pi)

theorem main : H1 → H2 → OMA.R_arxiv_2603_29973_R1.H3 := by
  intro hrepr heval
  unfold OMA.R_arxiv_2603_29973_R1.H3
  rw [← hrepr.trans heval]
  exact series_three_summable.hasSum

end OMA.R_arxiv_2603_29973_R1_H3_R1

