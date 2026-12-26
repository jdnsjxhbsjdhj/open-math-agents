import OMAReductions.R_oeis_a211200_R1_H2_R1
/-!
# Triangular smoothing at the record thresholds

Credit: @Genbox

Following the weighted explicit formula approach in A. Dudek,
On the Riemann Hypothesis and the Difference Between Primes
(arXiv:1402.6417). The two remaining inputs separate the explicit
formula from a one-sided estimate on the second difference of the
zero sum. The prime-power term is bounded here using Chebyshev sums.
-/
namespace OMA.R_oeis_a211200_R1_H2_R1_H2_R1
open Real Finset Chebyshev
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

lemma large (m : ℕ) (hm : 7 ≤ m) :
    28 ≤ exp ((m : ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant := by
  have he : exp eulerMascheroniConstant ≤ 2 := by
    apply (le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)).mp
    linarith [eulerMascheroniConstant_lt_two_thirds, log_two_gt_d9]
  have hdiv : 3 + 1/2 ≤ (m : ℝ) / exp eulerMascheroniConstant := by
    apply (le_div_iff₀ (exp_pos _)).mpr
    linarith [show (7:ℝ) ≤ m by exact_mod_cast hm]
  have h3 : 19.5 ≤ exp 3 := by
    rw [show (3:ℝ) = (3:ℕ) * (1:ℝ) by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (19.5:ℝ) ≤ (2.7:ℝ)^3)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have hh : 1.5 ≤ exp (1/2) := by linarith [add_one_le_exp (1/2)]
  have hp := mul_le_mul h3 hh (by norm_num) (exp_pos _).le
  rw [← exp_add] at hp
  linarith [exp_le_exp.mpr hdiv,eulerMascheroniConstant_lt_two_thirds]

lemma smaller (y : ℝ) (hy : 0 < y) (hl : 28 ≤ log y)
    (u : ℝ) (hu : u ≤ 1/3) : 4 * y^u ≤ √y := by
  rw [sqrt_eq_rpow,Real.rpow_def_of_pos hy,Real.rpow_def_of_pos hy]
  have h1 : 4 ≤ exp (log y * (1/2) - log y * u) := by
    have := add_one_le_exp (log y * (1/2) - log y * u)
    nlinarith
  rw [Real.exp_sub] at h1
  exact (le_div_iff₀ (exp_pos _)).mp h1

lemma powers (y : ℝ) (hy : 0 < y) (hl : 28 ≤ log y) :
    psi y - theta y ≤ 9 * √y := by
  have aux (u : ℝ) : psi (y^u) ≤ 6 * y^u := by
    refine (psi_le_const_mul_self (by positivity : 0 ≤ y^u)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  apply (psi_sub_theta_le_psi_add_psi_add_psi y).trans
  have ht := aux (2:ℝ)⁻¹
  rw [← one_div,← sqrt_eq_rpow] at ht
  rw [← one_div (2:ℝ),← sqrt_eq_rpow]
  linarith [aux (3:ℝ)⁻¹,aux (5:ℝ)⁻¹,
    smaller y hy hl (3:ℝ)⁻¹ (by norm_num), smaller y hy hl (5:ℝ)⁻¹ (by norm_num)]

lemma window (x : ℝ) (hx : 0 < x) :
    x + 2 * (7/4 * √x * log x) ≤ 4*x := by
  have hs := Real.sqrt_pos.mpr hx
  have he := log_le_sub_one_of_pos (div_pos hs (exp_pos 1))
  rw [log_div hs.ne' (exp_pos 1).ne', log_sqrt hx.le, log_exp] at he
  have hb : log x / 2 ≤ √x / exp 1 := by linarith
  rw [le_div_iff₀ (exp_pos _)] at hb
  by_cases h : 0 ≤ log x
  · have hw : log x ≤ 6/7 * √x := by nlinarith [exp_one_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left hw hs.le,Real.sq_sqrt hx.le]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_ge h)]

/-- The integrated explicit formula with a bounded remainder. -/
def H1 : Prop :=
  let S := (fun t : ℝ => ∑ n ∈ Ioc 0 ⌊t⌋₊, (t - (n:ℝ)) * vonMangoldt n)
  let Z := (fun t : ℝ => ∑' z : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      (analyticOrderNatAt riemannZeta z.val : ℝ) *
        ((t : ℂ) ^ (z.val + 1) / (z.val * (z.val + 1))).re)
  ∀ t : ℝ, 2 ≤ t → |S t - t^2/2 + t * log (2*π) + Z t| ≤ 4

/-- Only the upper side of the zero sum is needed, at the sampled thresholds. -/
def H2 : Prop :=
  let Z := (fun t : ℝ => ∑' z : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      (analyticOrderNatAt riemannZeta z.val : ℝ) *
        ((t : ℂ) ^ (z.val + 1) / (z.val * (z.val + 1))).re)
  ∀ m : ℕ, 7 ≤ m →
    let x := exp (exp ((m : ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant)
    let h := 7/4 * √x * log x
    Z (x+2*h) - 2*Z (x+h) + Z x ≤ h * √x * log x

lemma pad (t y : ℝ) (ht : 0 ≤ t) (hty : t ≤ y) :
    (∑ n ∈ Ioc 0 ⌊t⌋₊, (t - (n:ℝ)) * vonMangoldt n) =
    ∑ n ∈ Ioc 0 ⌊y⌋₊, max (t - (n:ℝ)) 0 * vonMangoldt n := by
  trans ∑ n ∈ Ioc 0 ⌊t⌋₊, max (t - (n:ℝ)) 0 * vonMangoldt n
  · apply sum_congr rfl
    intro n hn
    have hu := (Nat.le_floor_iff ht).mp (mem_Ioc.mp hn).2
    rw [max_eq_left (sub_nonneg.mpr hu)]
  · apply sum_subset
    · exact Ioc_subset_Ioc le_rfl (Nat.floor_mono hty)
    · intro n hn hnt
      have hh : ¬ n ≤ ⌊t⌋₊ := fun h => hnt (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,h⟩)
      rw [Nat.le_floor_iff ht] at hh
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hh)),zero_mul]

lemma noPrime (x h : ℝ) (hx : 0 < x) (hh : 0 < h)
    (none : ∀ p : ℕ, p.Prime → x ≤ p → x+2*h < p) :
    let S := (fun t : ℝ => ∑ n ∈ Ioc 0 ⌊t⌋₊, (t - (n:ℝ)) * vonMangoldt n)
    S (x+2*h) - 2*S (x+h) + S x ≤ h * (psi (x+2*h) - theta (x+2*h)) := by
  dsimp only
  rw [pad (x+2*h) (x+2*h) (by linarith) le_rfl,
    pad (x+h) (x+2*h) (by linarith) (by linarith),
    pad x (x+2*h) hx.le (by linarith),
    psi_sub_theta_eq_sum_not_prime, sum_filter,mul_sum,mul_sum,← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hn' := (Nat.le_floor_iff (by linarith : 0 ≤ x+2*h)).mp (mem_Ioc.mp hn).2
  rw [← mul_assoc,← sub_mul,← add_mul]
  by_cases hp : n.Prime
  · have hnx : (n:ℝ) < x := lt_of_not_ge (fun he => (none n hp he).not_ge hn')
    rw [if_neg (not_not.mpr hp),mul_zero,max_eq_left (by linarith),
      max_eq_left (by linarith),max_eq_left (by linarith)]
    apply le_of_eq
    ring
  · rw [if_pos hp]
    apply mul_le_mul_of_nonneg_right _ vonMangoldt_nonneg
    rw [max_eq_left (by linarith)]
    rcases le_total (n:ℝ) x with h1|h1
    · rw [max_eq_left (by linarith),max_eq_left (by linarith)]
      linarith
    · rw [max_eq_right (sub_nonpos.mpr h1)]
      linarith [le_max_left (x+h-(n:ℝ)) 0,le_max_right (x+h-(n:ℝ)) 0]

lemma combine (S Z : ℝ → ℝ) (x h : ℝ) (hx : 2 ≤ x) (hh : 0 < h)
    (formula : ∀ t : ℝ, 2 ≤ t → |S t - t^2/2 + t * log (2*π) + Z t| ≤ 4)
    (zeroBound : Z (x+2*h) - 2*Z (x+h) + Z x ≤ h * √x * log x) :
    h^2 - h * √x * log x - 16 ≤ S (x+2*h) - 2*S (x+h) + S x := by
  have ha := (abs_le.mp (formula x hx)).1
  have hb := (abs_le.mp (formula (x+h) (by linarith))).2
  have hc := (abs_le.mp (formula (x+2*h) (by linarith))).1
  linarith

lemma margin (x h : ℝ) (hx : 2 ≤ x) (hl : 28 ≤ log x)
    (he : h = 7/4 * √x * log x) :
    h * (psi (x+2*h) - theta (x+2*h)) < h^2 - h * √x * log x - 16 := by
  have hs : 1 ≤ √x := Real.one_le_sqrt.mpr (by linarith)
  have ht : 28 * √x ≤ √x * log x := by nlinarith
  have hh : 49 ≤ h := by linarith
  have hw : x+2*h ≤ 4*x := he.symm ▸ window x (by linarith)
  have hy : √(x+2*h) ≤ 2*√x := by
    refine (sqrt_le_sqrt hw).trans ?_
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by norm_num]
  have hb := powers (x+2*h) (by linarith) (hl.trans (log_le_log (by linarith) (by linarith)))
  have diff : psi (x+2*h) - theta (x+2*h) + 3 ≤ h - √x * log x := by linarith
  have hp := mul_le_mul_of_nonneg_left diff (by linarith : 0 ≤ h)
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a211200_R1_H2_R1.H2 := by
  intro formula zeroBound m hm
  let x := exp (exp ((m : ℝ) / exp eulerMascheroniConstant) - eulerMascheroniConstant)
  let h := 7/4 * √x * log x
  have hpos : 0 < x := exp_pos _
  have hl : 28 ≤ log x := by unfold x; rw [log_exp];exact large m hm
  have hx : 2 ≤ x := by linarith [log_le_sub_one_of_pos hpos]
  have hh : 0 < h := by
    have : 0 < log x := by linarith
    unfold h
    positivity
  have hlen : x + 2*h ≤ x + m / 2 * √x * log x := by
    unfold h
    have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
    have hw := mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ √x)
    linarith [mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ log x)]
  change ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p : ℝ) ≤ x + m / 2 * √x * log x
  by_contra! hbad
  have hn := noPrime x h hpos hh (fun p hp hx' => hlen.trans_lt (hbad p hp hx'))
  have hc := combine _ _ x h hx hh formula (zeroBound m hm)
  exact (margin x h hx hl rfl).not_ge (hc.trans hn)

end OMA.R_oeis_a211200_R1_H2_R1_H2_R1
