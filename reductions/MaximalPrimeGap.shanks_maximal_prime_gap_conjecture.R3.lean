import FormalConjectures.Wikipedia.MaximalPrimeGap

-- Reduction MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.R3 of Shanks's asymptotic conjecture for maximal prime gaps — shanks maximal prime gap conjecture
-- Credit: @Ethant35
-- Author: Ethan

namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R3

open Filter Real

/-
A subcritical exponential-moment criterion for Shanks's conjecture.

Weight a gap g by exp(2t√g), for fixed 0 < t < 1. The motivation for the
exponent 1 + t² is the exponential model of prime gaps. Gaps of size
s²(log x)² would contribute on the scale x^(1 - s² + 2ts), whose exponent
is largest at s = t. The hypotheses allow any fixed power loss. They make
no assertion at t = 1 and impose no uniformity as t approaches 1.

The proof uses only finite sums. One term at t = 1 - 2d bounds the largest
gap from above. Comparing the sums at 1 - d and 1 - 2d gives the lower
bound via a secant slope. No distributional model is assumed in the proof.
-/

/-- Upper estimate for the weighted number of gaps at each subcritical parameter. -/
def H1 : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    (∑ i ∈ Finset.range (Nat.primeCounting' ⌈x⌉₊), exp (2 * t * √(primeGap i : ℝ))) ≤
      exp ((1 + t^2 + ε) * log x)

/-- Matching lower estimate, again only for fixed parameters strictly below one. -/
def H2 : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    exp ((1 + t^2 - ε) * log x) ≤
      ∑ i ∈ Finset.range (Nat.primeCounting' ⌈x⌉₊), exp (2 * t * √(primeGap i : ℝ))

/-- A finite estimate valid for any list of nonnegative integer observations. -/
theorem two_moments (s : Finset ℕ) (g : ℕ → ℕ) {u v A B : ℝ} (huv : u ≤ v)
    (hu : (∑ i ∈ s, exp (2 * u * √(g i : ℝ))) ≤ exp A)
    (hv : exp B ≤ ∑ i ∈ s, exp (2 * v * √(g i : ℝ))) :
    2 * u * √((s.sup g : ℕ) : ℝ) ≤ A ∧ B ≤ 2 * (v - u) * √((s.sup g : ℕ) : ℝ) + A := by
  have hs : s.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hv
    exact (exp_pos B).not_ge hv
  obtain ⟨k, hk, hmax⟩ := s.exists_mem_eq_sup hs g
  constructor
  · rw [hmax]
    apply exp_le_exp.mp
    exact le_trans (Finset.single_le_sum (f := fun i => exp (2 * u * √(g i : ℝ)))
      (fun _ _ => (exp_pos _).le) hk) hu
  · apply exp_le_exp.mp
    rw [exp_add]
    refine hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hu (exp_pos _).le))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← exp_add, exp_le_exp]
    have hgi : g i ≤ s.sup g := Finset.le_sup hi
    have hroot : √(g i : ℝ) ≤ √((s.sup g : ℕ) : ℝ) := sqrt_le_sqrt (by exact_mod_cast hgi)
    linarith only [mul_le_mul_of_nonneg_left hroot (sub_nonneg.mpr huv)]

private theorem close_to_square {d L M ε : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1 / 8) (he : 9 * d ≤ ε) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (upper : 2 * (1 - 2*d) * M ≤ (1 + (1 - 2*d)^2 + d^2) * L)
    (lower : (1 + (1-d)^2 - d^2) * L ≤
      2 * ((1-d) - (1-2*d)) * M + (1 + (1-2*d)^2 + d^2) * L) :
    |M^2 - L^2| ≤ ε * L^2 := by
  have hm : (1 - 3*d) * L ≤ M := by
    by_contra! h
    linarith only [lower, mul_lt_mul_of_pos_left h hd, mul_nonneg (sq_nonneg d) hL]
  have hM' : M ≤ (1 + 3*d) * L := by
    by_contra! h
    have hu : 0 < 1 - 2*d := by linarith
    have herr : 0 ≤ d * (6 - 17*d) * L :=
      mul_nonneg (mul_nonneg hd.le (by linarith)) hL
    linarith only [upper, herr, mul_lt_mul_of_pos_left h hu]
  have hleft := (sq_le_sq₀ (mul_nonneg (show 0 ≤ 1 - 3*d by linarith) hL) hM).mpr hm
  have hright := (sq_le_sq₀ hM (mul_nonneg (show 0 ≤ 1 + 3*d by linarith) hL)).mpr hM'
  have hlow : 1 - ε ≤ (1 - 3*d)^2 := by nlinarith
  have hhigh : (1 + 3*d)^2 ≤ 1 + ε := by nlinarith
  rw [abs_le]
  constructor
  · linarith only [hleft, mul_le_mul_of_nonneg_right hlow (sq_nonneg L)]
  · linarith only [hright, mul_le_mul_of_nonneg_right hhigh (sq_nonneg L)]

theorem main : H1 → H2 → type_of% @MaximalPrimeGap.shanks_maximal_prime_gap_conjecture := by
  intro h1 h2
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  let d := min (1/8 : ℝ) (ε/9)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd' : d ≤ 1/8 := min_le_left _ _
  have he : 9 * d ≤ ε := by linarith [show d ≤ ε/9 from min_le_right _ _]
  filter_upwards [h1 (1-2*d) (by linarith) (by linarith) (d^2) (by positivity),
    h2 (1-d) (by linarith) (by linarith) (d^2) (by positivity), eventually_gt_atTop (1 : ℝ)]
    with x hu hv hx
  obtain ⟨upper, lower⟩ := two_moments (Finset.range (Nat.primeCounting' ⌈x⌉₊)) primeGap
    (u := 1-2*d) (v := 1-d) (by linarith) hu hv
  have h := close_to_square hd hd' he (log_pos hx).le (sqrt_nonneg _) upper lower
  rw [sq_sqrt (by positivity)] at h
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log x))]
  exact h

end OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R3
