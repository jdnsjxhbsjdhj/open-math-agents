import OMAStatements.S_mo_511600
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_511600

lemma abs_lt_s (x r : ℝ) (hr : 0 < r) : |x| < Real.sqrt (x ^ 2 + r ^ 2) :=
  Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith [pow_pos hr 2])

lemma bounds (x r : ℝ) (hr : 0 < r) : 0 < meronProf x r ∧ meronProf x r < 2 := by
  have h := abs_lt.mp (abs_lt_s x r hr)
  have hs : 0 < Real.sqrt (x ^ 2 + r ^ 2) := lt_of_le_of_lt (abs_nonneg x) (abs_lt_s x r hr)
  have h1 : x / Real.sqrt (x ^ 2 + r ^ 2) < 1 := by rw [div_lt_one hs]; exact h.2
  have h2 : -1 < x / Real.sqrt (x ^ 2 + r ^ 2) := by rw [lt_div_iff₀ hs]; linarith [h.1]
  unfold meronProf
  constructor <;> linarith

lemma refl (x r : ℝ) : meronProf (-x) r + meronProf x r = 2 := by
  unfold meronProf
  rw [neg_sq, neg_div]
  ring

lemma anti (r : ℝ) (hr : 0 < r) : StrictAnti (fun x : ℝ => meronProf x r) := by
  intro x y hxy
  have ha : 0 < Real.sqrt (x ^ 2 + r ^ 2) := lt_of_le_of_lt (abs_nonneg x) (abs_lt_s x r hr)
  have hb : 0 < Real.sqrt (y ^ 2 + r ^ 2) := lt_of_le_of_lt (abs_nonneg y) (abs_lt_s y r hr)
  have ha2 : Real.sqrt (x ^ 2 + r ^ 2) ^ 2 = x ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hb2 : Real.sqrt (y ^ 2 + r ^ 2) ^ 2 = y ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have key : x / Real.sqrt (x ^ 2 + r ^ 2) < y / Real.sqrt (y ^ 2 + r ^ 2) := by
    rw [div_lt_div_iff₀ ha hb]
    generalize Real.sqrt (x ^ 2 + r ^ 2) = a at *
    generalize Real.sqrt (y ^ 2 + r ^ 2) = b at *
    have hr2 := pow_pos hr 2
    have e : (y * a) ^ 2 - (x * b) ^ 2 = r ^ 2 * (y ^ 2 - x ^ 2) := by
      rw [mul_pow, mul_pow, ha2, hb2]; ring
    rcases le_or_gt 0 x with hx | hx
    · have : 0 < r ^ 2 * (y ^ 2 - x ^ 2) := mul_pos hr2 (by nlinarith)
      exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) ha.le) (by linarith)
    · rcases le_or_gt 0 y with hy | hy
      · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos hx hb) (mul_nonneg hy ha.le)
      · have : 0 < r ^ 2 * (x ^ 2 - y ^ 2) := mul_pos hr2 (by nlinarith)
        have h3 : -y * a < -x * b :=
          lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) hb.le) (by nlinarith)
        linarith
  show 1 - _ < 1 - _
  linarith

lemma top (r : ℝ) (hr : 0 < r) :
    Filter.Tendsto (fun x : ℝ => meronProf x r) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun x : ℝ => r / x) Filter.atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop Filter.tendsto_id r
  refine squeeze_zero' (Filter.Eventually.of_forall fun x => (bounds x r hr).1.le) ?_ hlim
  filter_upwards [Filter.eventually_gt_atTop 0] with x hx
  have h1 : x < Real.sqrt (x ^ 2 + r ^ 2) := (abs_lt.mp (abs_lt_s x r hr)).2
  have h2 : Real.sqrt (x ^ 2 + r ^ 2) ≤ x + r :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_pos hx hr]⟩
  unfold meronProf
  generalize Real.sqrt (x ^ 2 + r ^ 2) = s at *
  have hs : 0 < s := hx.trans h1
  calc 1 - x / s = (s - x) / s := by field_simp
    _ ≤ r / x := div_le_div₀ hr.le (by linarith) hx h1.le

lemma skew (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (h : θ.transpose = -θ) (k p : Fin n → ℝ) :
    moyalPhi n θ p k = -moyalPhi n θ k p := by
  unfold moyalPhi
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : θ j i = -θ i j := congrFun (congrFun h i) j
  rw [e]; ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_511600.main := by
  refine ⟨fun x r hr => ⟨(bounds x r hr).1, (bounds x r hr).2, ?_, refl x r⟩,
    fun r hr => ⟨anti r hr, top r hr, ?_⟩, fun n θ k1 k2 k3 h => ⟨skew n θ h k1 k2, ?_, ?_⟩, ?_⟩
  · simp [OMA.S_mo_511600.meronProf]
  · have h := ((top r hr).comp Filter.tendsto_neg_atBot_atTop).const_sub 2
    rw [sub_zero] at h
    refine h.congr fun x => ?_
    have := refl x r
    simp only [Function.comp]
    linarith
  · linarith [skew n θ h k1 k1]
  · simp only [OMA.S_mo_511600.moyalPhi, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  · intro α
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
