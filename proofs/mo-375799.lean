import OMAStatements.S_mo_375799
import Mathlib

namespace OMA_H_S
open MeasureTheory Real

lemma scaleInt (n : ℕ) (g : (Fin n → ℝ) → ℝ) (lam : ℝ) (h : 0 < lam) :
    (∫ x : Fin n → ℝ, g (lam • x)) = lam ^ (-(n:ℝ)) * ∫ y, g y := by
  rw [Measure.integral_comp_smul_of_nonneg volume g lam (hR := h.le)]
  simp [rpow_neg h.le]

lemma sclD (A : ℝ → ℝ) (B : ℝ → ℝ → ℝ) (lam z : ℝ) :
    lam ^ 2 * deriv (fun w => A w * deriv (B w) w) (lam * z) =
      deriv (fun w => A (lam * w) * deriv (fun r => B (lam * w) (lam * r)) w) z := by
  simp_rw [deriv_comp_mul_left lam (B _), smul_eq_mul, mul_left_comm _ lam, deriv_const_mul_field]
  rw [deriv_comp_mul_left lam (fun w => A w * deriv (B w) w), smul_eq_mul]
  ring

lemma normScale (n : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (G g : (Fin n → ℝ) → F)
    (lam p k : ℝ) (h : 0 < lam) (hp : 0 < p) (hG : ∀ x, G x = lam ^ k • g (lam • x)) :
    (∫ x, ‖G x‖ ^ p) ^ (1/p) = lam ^ (k - (n:ℝ)/p) * (∫ y, ‖g y‖ ^ p) ^ (1/p) := by
  have e : ∀ x, ‖G x‖ ^ p = lam ^ (k*p) * ‖g (lam • x)‖ ^ p := by
    intro x
    rw [hG, norm_smul, norm_of_nonneg (rpow_nonneg h.le _), mul_rpow (rpow_nonneg h.le _) (norm_nonneg _),
      ← rpow_mul h.le]
  simp_rw [e]
  rw [integral_const_mul, scaleInt n (fun y => ‖g y‖ ^ p) lam h, ← mul_assoc, ← rpow_add h,
    mul_rpow (rpow_nonneg h.le _) (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _),
    ← rpow_mul h.le]
  congr 2
  field_simp
  ring

lemma expo (a b K M : ℝ) (hK : 0 < K) (H : ∀ lam : ℝ, 1 ≤ lam → K * lam ^ a ≤ M * lam ^ b) : a ≤ b := by
  by_contra hc
  push Not at hc
  have t := (tendsto_rpow_atTop (sub_pos.2 hc)).eventually_gt_atTop (M/K)
  obtain ⟨l, hl, hl1⟩ := (t.and (Filter.eventually_ge_atTop 1)).exists
  have l0 : 0 < l := by linarith
  have := H l hl1
  rw [div_lt_iff₀ hK] at hl
  have e : l ^ a = l ^ (a-b) * l ^ b := by rw [← rpow_add l0]; ring_nf
  rw [e] at this
  have := mul_lt_mul_of_pos_right hl (rpow_pos_of_pos l0 b)
  nlinarith

lemma expoI (a b K M : ℝ) (hK : 0 < K) (H : ∀ l : ℝ, 0 < l → l ≤ 1 → K * l ^ a ≤ M * l ^ b) : b ≤ a := by
  have := expo (-a) (-b) K M hK fun l hl => by
    have := H l⁻¹ (inv_pos.2 (by linarith)) (inv_le_one_of_one_le₀ hl)
    rwa [inv_rpow (by linarith), inv_rpow (by linarith), ← rpow_neg (by linarith),
      ← rpow_neg (by linarith)] at this
  linarith

lemma rhs (lam C A2 A3 s eps theta : ℝ) (h : 0 < lam) (h2 : 0 < A2) (h3 : 0 < A3) :
    C * (A2 * lam ^ s) ^ theta * (A3 * lam ^ eps) ^ (1 - theta) =
      (C * A2 ^ theta * A3 ^ (1-theta)) * lam ^ (s * theta + eps * (1-theta)) := by
  rw [mul_rpow h2.le (rpow_nonneg h.le _), mul_rpow h3.le (rpow_nonneg h.le _),
    ← rpow_mul h.le, ← rpow_mul h.le, rpow_add h]
  ring

end OMA_H_S

open MeasureTheory OMA_H_S Real in
theorem OMA.solution : type_of% @OMA.S_mo_375799.main := by
  refine ⟨?_, ?_, fun n f r lam h => scaleInt n (fun y => |f y| ^ r) lam h, ?_, ?_, ?_⟩
  · intro n a u t x lam hl _ _ _ heq
    rw [deriv_comp_mul_left (lam ^ 2) (fun s => u s (lam • x)) t, heq, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [← Function.update_smul, smul_eq_mul]
    exact sclD _ _ lam (x i)
  · intro n eps q hn he he1 hq
    let i : Fin n := ⟨0, hn⟩
    have : Nonempty (Fin n) := ⟨i⟩
    refine ⟨fun x => (3 + cos (x i)) / 4, ⟨0, fun _ => π, by norm_num⟩, fun x => ?_,
      fun x y => ?_, fun hm => ?_⟩
    · simp only [abs_le]
      constructor <;> linarith [neg_one_le_cos (x i), cos_le_one (x i)]
    · simp only [abs_le]
      obtain ⟨h1, h2⟩ := abs_le.1 ((abs_cos_sub_cos_le (x i) (y i)).trans (dist_le_pi_dist x y i))
      rcases le_total (dist x y) 1 with d | d <;>
        [have := self_le_rpow_of_le_one dist_nonneg d he1.le; have := one_le_rpow d he.le] <;>
        constructor <;> linarith [neg_one_le_cos (x i), cos_le_one (x i), neg_one_le_cos (y i), cos_le_one (y i)]
    · simpa using (memLp_const_iff (c := (1/2:ℝ)) (by simp; linarith) ENNReal.ofReal_ne_top).1
        (hm.mono' aestronglyMeasurable_const (ae_of_all _ fun x => by
          rw [norm_of_nonneg] <;> linarith [neg_one_le_cos (x i)]))
  · intro n f p lam hp h
    have e : fderiv ℝ (fun y => f (lam • y)) = lam • fun y => fderiv ℝ f (lam • y) :=
      funext fun y => fderiv_comp_smul (f := f) lam
    exact ⟨normScale n _ (fderiv ℝ f) lam _ 1 h (by linarith) fun x => by
        rw [rpow_one]; exact fderiv_comp_smul (f := f) lam,
      normScale n _ (fderiv ℝ (fderiv ℝ f)) lam p 2 h hp fun x => by
        rw [e, fderiv_const_smul_field lam (𝕜 := ℝ) (f := fun y => fderiv ℝ f (lam • y)), Pi.smul_apply,
          fderiv_comp_smul (f := fderiv ℝ f) lam, smul_smul, rpow_two, sq]⟩
  · intro n p theta eps C A1 A2 A3 hp hC h1 h2 h3 H
    set a := 1 - (n:ℝ)/(2*p) with ha
    set b := (2 - (n:ℝ)/p) * theta + eps * (1-theta) with hb
    have H' : ∀ l : ℝ, 0 < l → A1 * l ^ a ≤ (C * A2 ^ theta * A3 ^ (1-theta)) * l ^ b := by
      intro l hl
      have := H l hl
      rwa [rhs l C A2 A3 _ eps theta hl h2 h3] at this
    have main : (1 / 2 - theta) * (2 - (n : ℝ) / p) = (1 - theta) * eps := by
      linear_combination le_antisymm (expo a b A1 _ h1 fun l hl => H' l (by linarith))
        (expoI a b A1 _ h1 fun l hl _ => H' l hl) - ha + hb
    refine ⟨main, fun hn t0 t1 => ?_⟩
    have s : 0 < 2 - (n:ℝ)/p := by
      have : (n:ℝ)/p < 2 := by rw [div_lt_iff₀ hp]; linarith
      linarith
    have t : 0 < 1 - theta := by linarith
    refine ⟨⟨fun ht => ?_, fun he => ?_⟩, fun ht => ?_, fun he => ?_⟩
    · rw [ht] at main; norm_num at main; exact main
    · rw [he, mul_zero] at main
      rcases mul_eq_zero.1 main with h | h <;> linarith
    · exact pos_of_mul_pos_right (by rw [← main]; exact mul_pos (sub_pos.2 ht) s) t.le
    · nlinarith [mul_pos t he]
  · intro n p theta eps C A1 A2 A3 A4 hn t0 t1 he hC h1 h2 h3 h4 H
    have p0 : 0 < p := lt_of_le_of_lt (by positivity) hn
    have s : 0 < 2 - (n:ℝ)/p := by
      have : (n:ℝ)/p < 2 := by rw [div_lt_iff₀ p0]; linarith
      linarith
    have t : 0 < 1 - theta := by linarith
    have ea : 1 - (n:ℝ)/(2*p) = (2 - (n:ℝ)/p)/2 := by field_simp
    have A : 0 < A4 + A3 := by linarith
    have u : 1 - (n:ℝ)/(2*p) ≤ (2 - (n:ℝ)/p) * theta + eps * (1-theta) := by
      apply expo _ _ A1 _ h1
      intro l hl
      have l0 : 0 < l := by linarith
      refine (H l l0).trans ?_
      rw [← rhs l C A2 (A4+A3) _ eps theta l0 h2 A]
      have : 1 ≤ l ^ eps := one_le_rpow hl he
      have := rpow_le_rpow (by positivity) (by nlinarith : A4 + A3 * l ^ eps ≤ (A4+A3) * l^eps) t.le
      gcongr
    have v : (2 - (n:ℝ)/p) * theta + 0 * (1-theta) ≤ 1 - (n:ℝ)/(2*p) := by
      apply expoI _ _ A1 _ h1
      intro l l0 l1
      refine (H l l0).trans ?_
      rw [← rhs l C A2 (A4+A3) _ 0 theta l0 h2 A, rpow_zero, mul_one]
      have : l ^ eps ≤ 1 := rpow_le_one l0.le l1 he
      have := rpow_le_rpow (by positivity) (by nlinarith : A4 + A3 * l ^ eps ≤ A4 + A3) t.le
      gcongr
    rw [ea] at u v
    constructor
    · by_contra hc
      push Not at hc
      nlinarith [mul_pos (sub_pos.2 hc) s]
    · nlinarith
