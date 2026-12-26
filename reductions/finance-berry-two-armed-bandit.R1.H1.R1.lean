import OMAReductions.R_finance_berry_two_armed_bandit_R1

-- Reduction of the equal-mean case of Berry's two-armed bandit problem.
-- Author: GPT 6.3 Astra
-- Credit: @TommyMaHaoKun
-- SPDX-License-Identifier: Apache-2.0
-- The first step compares the costs of success at two nearby states of the
-- same horizon. The second propagates a one-step comparison with a neutral
-- observation into a comparison for every intermediate prior concentration.
-- The active-history argument was inspired by @EugeneDraitsev's desk note.

namespace OMA.R_finance_berry_two_armed_bandit_R1_H1_R1

open OMA.S_finance_berry_two_armed_bandit

/-- At a tie, compare two success perturbations at the same horizon. In the
first arm a success replaces a neutral observation. In the second arm a
success is appended in the ordinary way. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p s c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
    p ≤ c / (c + d) → s + 1 ≤ c + d →
    let g := fun (a b u v : ℝ) => pullFirst n a b u v - pullSecond n a b u v
    let a := p * (s + 1)
    let b := (1 - p) * (s + 1)
    g a b c d = 0 →
    0 ≤ p * g (p * s + 1) ((1 - p) * s) c d +
      c / (c + d) * g a b (c + 1) d

/-- A neutral observation adds one to the concentration while preserving the mean.
If a losing arm cannot become strictly preferred after a neutral observation and
one fewer available pull, its shortfall at a fixed horizon is nondecreasing
in concentration up to that of its opponent. -/
def H2 : Prop :=
  let g := fun (n : ℕ) (p s c d : ℝ) =>
    pullFirst n (p * s) ((1 - p) * s) c d - pullSecond n (p * s) ((1 - p) * s) c d
  ∀ (N : ℕ), (∀ (n : ℕ), n < N → ∀ (p s c d : ℝ),
    0 < p → p < 1 → 0 < s → 0 < c → 0 < d → p ≤ c / (c + d) → s + 1 ≤ c + d →
    g (n + 1) p s c d ≤ 0 → g n p (s + 1) c d ≤ 0) →
    ∀ (p s u c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
      s ≤ u → u ≤ c + d →
      max (-g N p s c d) 0 ≤ max (-g N p u c d) 0

lemma swap_value (n : ℕ) (a b c d : ℝ) : value n a b c d = value n c d a b := by
  induction n generalizing a b c d with
  | zero => rfl
  | succ n ih =>
    change max (pullFirst n a b c d) (pullSecond n a b c d) =
      max (pullFirst n c d a b) (pullSecond n c d a b)
    unfold pullFirst pullSecond
    rw [max_comm]
    rw [ih a b (c + 1) d, ih a b c (d + 1), ih (a + 1) b c d, ih a (b + 1) c d]

lemma equal_actions (n : ℕ) (c d : ℝ) :
    pullFirst n c d c d = pullSecond n c d c d := by
  unfold pullFirst pullSecond
  rw [swap_value n (c + 1) d c d, swap_value n c (d + 1) c d]

lemma after_first (n : ℕ) (a b c d : ℝ) :
    value (n + 1) a b c d =
      pullSecond n a b c d + max (pullFirst n a b c d - pullSecond n a b c d) 0 := by
  change max (pullFirst n a b c d) (pullSecond n a b c d) = _
  rcases le_total (pullFirst n a b c d) (pullSecond n a b c d) with hl | hr
  · rw [max_eq_right hl, max_eq_right (sub_nonpos.mpr hl), add_zero]
  · rw [max_eq_left hr, max_eq_left (sub_nonneg.mpr hr)]
    ring

lemma after_second (n : ℕ) (a b c d : ℝ) :
    value (n + 1) a b c d =
      pullFirst n a b c d + max (-(pullFirst n a b c d - pullSecond n a b c d)) 0 := by
  change max (pullFirst n a b c d) (pullSecond n a b c d) = _
  rw [neg_sub]
  rcases le_total (pullFirst n a b c d) (pullSecond n a b c d) with hl | hr
  · rw [max_eq_right hl, max_eq_left (sub_nonneg.mpr hl)]
    ring
  · rw [max_eq_left hr, max_eq_right (sub_nonpos.mpr hr), add_zero]

/-- Compare pulling the two arms once in either order before playing optimally. -/
lemma exchange (n : ℕ) (a b c d : ℝ) (hs : 0 < a + b) (ht : 0 < c + d) :
    let g := fun (i j k l : ℝ) => pullFirst n i j k l - pullSecond n i j k l
    pullFirst (n + 1) a b c d - pullSecond (n + 1) a b c d =
      a / (a + b) * max (g (a + 1) b c d) 0 +
      b / (a + b) * max (g a (b + 1) c d) 0 -
      (c / (c + d) * max (-g a b (c + 1) d) 0 +
       d / (c + d) * max (-g a b c (d + 1)) 0) := by
  have equal :
      a / (a + b) * (1 + pullSecond n (a + 1) b c d) +
      b / (a + b) * pullSecond n a (b + 1) c d =
      c / (c + d) * (1 + pullFirst n a b (c + 1) d) +
      d / (c + d) * pullFirst n a b c (d + 1) := by
    unfold pullFirst pullSecond
    field_simp
    ring
  dsimp only
  rw [pullFirst, pullSecond, after_first n (a + 1) b c d, after_first n a (b + 1) c d,
      after_second n a b (c + 1) d, after_second n a b c (d + 1)]
  linear_combination equal

lemma swap_gap (n : ℕ) (a b c d : ℝ) :
    pullFirst n a b c d - pullSecond n a b c d =
      -(pullFirst n c d a b - pullSecond n c d a b) := by
  unfold pullFirst pullSecond
  rw [swap_value n (a + 1) b c d, swap_value n a (b + 1) c d,
    swap_value n a b (c + 1) d, swap_value n a b c (d + 1)]
  ring

lemma avg_le {p q x y u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hpq : p ≤ q) (hx : x ≤ u) (hy : y ≤ v) (h : v ≤ u) :
    p * x + (1 - p) * y ≤ q * u + (1 - q) * v := by
  nlinarith only [mul_le_mul_of_nonneg_left hx hp,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp'),
    mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr h)]

/-- The first-arm advantage increases when a success parameter increases or
a failure parameter decreases. -/
lemma monotone_gap (n : ℕ) (a b u v c d : ℝ)
    (ha : 0 < a) (hv : 0 < v) (hc : 0 < c) (hd : 0 < d) (hau : a ≤ u) (hvb : v ≤ b) :
    pullFirst n a b c d - pullSecond n a b c d ≤
    pullFirst n u v c d - pullSecond n u v c d := by
  induction n generalizing a b u v c d with
  | zero =>
    have hs : 0 < a + b := by linarith
    have hr : 0 < u + v := by linarith
    have hab : a / (a + b) ≤ u / (u + v) := by
      rw [div_le_div_iff₀ hs hr]
      nlinarith only [mul_le_mul_of_nonneg_left hvb ha.le,
        mul_le_mul_of_nonneg_right hau (hv.le.trans hvb)]
    simpa [pullFirst, pullSecond, value] using (sub_le_sub hab (le_refl (c / (c + d))))
  | succ n ih =>
    have hs : 0 < a + b := by linarith
    have hr : 0 < u + v := by linarith
    have ht : 0 < c + d := by linarith
    have hab : a / (a + b) ≤ u / (u + v) := by
      rw [div_le_div_iff₀ hs hr]
      nlinarith only [mul_le_mul_of_nonneg_left hvb ha.le,
        mul_le_mul_of_nonneg_right hau (hv.le.trans hvb)]
    rw [exchange n _ _ _ _ hs ht, exchange n _ _ _ _ hr ht]
    dsimp only
    apply sub_le_sub
    · have rb : b / (a + b) = 1 - a / (a + b) := by field_simp; ring
      have rv : v / (u + v) = 1 - u / (u + v) := by field_simp; ring
      rw [rb, rv]
      apply avg_le (by positivity) ((div_le_one hs).mpr (by linarith)) hab
      · apply max_le_max_right
        apply ih <;> linarith
      · apply max_le_max_right
        apply ih <;> linarith
      · apply max_le_max_right
        apply ih <;> linarith
    · apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply max_le_max_right
        apply neg_le_neg
        apply ih <;> linarith
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply max_le_max_right
        apply neg_le_neg
        apply ih <;> linarith

/-- Extending to a zero first success parameter makes the first arm lose strictly. -/
lemma zero_loses (n : ℕ) (b c d : ℝ) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    pullFirst n 0 b c d - pullSecond n 0 b c d < 0 := by
  induction n generalizing b c d with
  | zero =>
    simp only [pullFirst, pullSecond, value, zero_div, mul_zero,
      add_zero, mul_one, zero_sub, neg_lt_zero]
    positivity
  | succ n ih =>
    rw [exchange n _ _ _ _ (by linarith) (by linarith)]
    dsimp only
    rw [zero_div, zero_mul, max_eq_right (ih (b + 1) c d (by linarith) hc hd).le,
      mul_zero, add_zero, zero_sub, neg_lt_zero]
    have m := ih b (c + 1) d hb (by linarith) hd
    apply add_pos_of_pos_of_nonneg
    · exact mul_pos (by positivity) ((neg_pos.mpr m).trans_le (le_max_left _ _))
    · exact mul_nonneg (by positivity) (le_max_right _ _)

/-- Along each line of fixed total mass all denominators are constant and positive. -/
lemma gap_cont (n : ℕ) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ x, 0 < a x + b x) :
    Continuous (fun x => pullFirst n (a x) (b x) c d - pullSecond n (a x) (b x) c d) := by
  induction n generalizing a b c d with
  | zero =>
    simp only [pullFirst, pullSecond, value, mul_zero, add_zero, mul_one]
    exact (ha.div₀ (ha.add hb) (fun x => (hab x).ne')).sub continuous_const
  | succ n ih =>
    simp_rw [fun x => exchange n (a x) (b x) c d (hab x) (add_pos hc hd)]
    have h₁ := ih c d hc hd (fun x => a x + 1) b (ha.add continuous_const) hb
      (fun x => by linarith [hab x])
    have h₂ := ih c d hc hd a (fun x => b x + 1) ha (hb.add continuous_const)
      (fun x => by linarith [hab x])
    have h₃ := ih (c + 1) d (by linarith) hd a b ha hb hab
    have h₄ := ih c (d + 1) hc (by linarith) a b ha hb hab
    exact (((ha.div₀ (ha.add hb) (fun x => (hab x).ne')).mul (h₁.max continuous_const)).add
      ((hb.div₀ (ha.add hb) (fun x => (hab x).ne')).mul (h₂.max continuous_const))).sub
      ((continuous_const.mul (h₃.neg.max continuous_const)).add
        (continuous_const.mul (h₄.neg.max continuous_const)))

lemma tie_below (n : ℕ) (p r c d : ℝ)
    (hp : 0 < p) (hr : 0 < r) (hc : 0 < c) (hd : 0 < d)
    (h : 0 < pullFirst n (p * r) ((1 - p) * r) c d -
      pullSecond n (p * r) ((1 - p) * r) c d) :
    ∃ u, 0 < u ∧ u < p ∧
      pullFirst n (u * r) ((1 - u) * r) c d - pullSecond n (u * r) ((1 - u) * r) c d = 0 := by
  let f := fun x => pullFirst n (x * r) ((1 - x) * r) c d -
      pullSecond n (x * r) ((1 - x) * r) c d
  have hcont : Continuous f :=
    gap_cont n c d hc hd (fun x => x * r) (fun x => (1 - x) * r)
      (continuous_id.mul continuous_const) ((continuous_const.sub continuous_id).mul continuous_const)
      (fun x => by nlinarith)
  have h₀ : f 0 < 0 := by simpa [f] using zero_loses n r c d hr hc hd
  have h₁ : 0 < f p := h
  obtain ⟨u, hu, hroot⟩ := intermediate_value_Icc hp.le hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f p) from ⟨h₀.le, h₁.le⟩)
  refine ⟨u, lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_, hroot⟩
  · intro he
    rw [← he] at hroot
    exact h₀.ne hroot
  · intro he
    rw [he] at hroot
    exact h₁.ne' hroot

/-- The tie test extends to strict preference by moving the first mean upward. -/
lemma above_tie (success : H1) (n : ℕ) (p s c d : ℝ)
    (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) (hc : 0 < c) (hd : 0 < d)
    (hmean : p ≤ c / (c + d)) (hmass : s + 1 ≤ c + d) :
    let g := fun (a b u v : ℝ) => pullFirst n a b u v - pullSecond n a b u v
    let a := p * (s + 1)
    let b := (1 - p) * (s + 1)
    0 < g a b c d →
    c / (c + d) * max (-g a b (c + 1) d) 0 +
      d / (c + d) * max (-g a b c (d + 1)) 0 <
      p * max (g (p * s + 1) ((1 - p) * s) c d) 0 := by
  intro g a b positive
  have hs' : 0 < s + 1 := by linarith
  obtain ⟨r, hr, hrp, tie⟩ := tie_below n p (s + 1) c d hp hs' hc hd positive
  have base := success n r s c d hr (hrp.trans hp') hs hc hd
    (hrp.le.trans hmean) hmass tie
  let a₀ := r * (s + 1)
  let b₀ := (1 - r) * (s + 1)
  have ha₀ : 0 < a₀ := mul_pos hr hs'
  have hb₀ : 0 < b₀ := mul_pos (sub_pos.mpr (hrp.trans hp')) hs'
  have ha : 0 < a := mul_pos hp hs'
  have hb : 0 < b := mul_pos (sub_pos.mpr hp') hs'
  have hb' : 0 < (1 - p) * s := mul_pos (sub_pos.mpr hp') hs
  have up : g a₀ b₀ (c + 1) d ≤ 0 := by
    have x := monotone_gap n c d (c + 1) d a₀ b₀ hc hd ha₀ hb₀ (by linarith) le_rfl
    rw [swap_gap n c d a₀ b₀, swap_gap n (c + 1) d a₀ b₀] at x
    exact (neg_le_neg_iff.mp x).trans_eq tie
  have down : 0 ≤ g a b c (d + 1) := by
    have x := monotone_gap n c (d + 1) c d a b hc hd ha hb le_rfl (by linarith)
    rw [swap_gap n c (d + 1) a b, swap_gap n c d a b] at x
    exact positive.le.trans (neg_le_neg_iff.mp x)
  have up' : g a₀ b₀ (c + 1) d ≤ g a b (c + 1) d :=
    monotone_gap n a₀ b₀ a b (c + 1) d ha₀ hb (by linarith) hd
      (mul_le_mul_of_nonneg_right hrp.le hs'.le)
      (mul_le_mul_of_nonneg_right (by linarith : 1 - p ≤ 1 - r) hs'.le)
  have next : g (r * s + 1) ((1 - r) * s) c d ≤ g (p * s + 1) ((1 - p) * s) c d :=
    monotone_gap n _ _ _ _ c d (by positivity) hb' hc hd
      (by nlinarith) (by nlinarith)
  have good : 0 < g (p * s + 1) ((1 - p) * s) c d :=
    positive.trans_le (monotone_gap n a b _ _ c d ha hb' hc hd
      (by unfold a; nlinarith) (by unfold b; nlinarith))
  have budget : c / (c + d) * (-g a₀ b₀ (c + 1) d) ≤
      r * g (r * s + 1) ((1 - r) * s) c d := by
    change 0 ≤ r * g (r * s + 1) ((1 - r) * s) c d + c / (c + d) * g a₀ b₀ (c + 1) d at base
    linarith only [base]
  rw [max_eq_right (neg_nonpos.mpr down), mul_zero, add_zero, max_eq_left good.le]
  exact (mul_le_mul_of_nonneg_left (max_le (neg_le_neg up') (neg_nonneg.mpr up))
    (by positivity : 0 ≤ c / (c + d))).trans_lt
    (budget.trans_lt ((mul_le_mul_of_nonneg_left next hr.le).trans_lt
      (mul_lt_mul_of_pos_right hrp good)))

/-- Neutral observations preserve a nonpositive gap, provided the fixed-horizon
comparison of shortfalls is already available one horizon lower. -/
lemma neutral_step (success : H1) (n : ℕ)
    (mono : ∀ (p s u c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
      s ≤ u → u ≤ c + d →
      let g := fun (r : ℝ) =>
        pullFirst n (p * r) ((1 - p) * r) c d - pullSecond n (p * r) ((1 - p) * r) c d
      max (-g s) 0 ≤ max (-g u) 0)
    (p s c d : ℝ) (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) (hc : 0 < c) (hd : 0 < d)
    (hmean : p ≤ c / (c + d)) (hmass : s + 1 ≤ c + d)
    (hx : pullFirst (n + 1) (p * s) ((1 - p) * s) c d -
      pullSecond (n + 1) (p * s) ((1 - p) * s) c d ≤ 0) :
    pullFirst n (p * (s + 1)) ((1 - p) * (s + 1)) c d -
      pullSecond n (p * (s + 1)) ((1 - p) * (s + 1)) c d ≤ 0 := by
  by_contra! hy
  have cost := above_tie success n p s c d hp hp' hs hc hd hmean hmass hy
  have up := mono p s (s + 1) (c + 1) d hp hp' hs (by linarith) hd
    (by linarith) (by linarith)
  have down := mono p s (s + 1) c (d + 1) hp hp' hs hc (by linarith)
    (by linarith) (by linarith)
  have tot : p * s + (1 - p) * s = s := by ring
  have hr : p * s / s = p := mul_div_cancel_right₀ p hs.ne'
  rw [exchange n _ _ _ _ (by linarith) (by linarith)] at hx
  dsimp only at cost up down hx
  rw [tot, hr] at hx
  have bound := add_le_add
    (mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ c / (c + d)))
    (mul_le_mul_of_nonneg_left down (by positivity : 0 ≤ d / (c + d)))
  have extra : 0 ≤ (1 - p) * s / s * max
      (pullFirst n (p * s) ((1 - p) * s + 1) c d -
       pullSecond n (p * s) ((1 - p) * s + 1) c d) 0 := by
    have h : 0 < 1 - p := by linarith
    exact mul_nonneg (by positivity) (le_max_right _ _)
  linarith only [cost, bound, extra, hx]

theorem main : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R1.H1 := by
  intro success propagate
  let g := fun (n : ℕ) (p s c d : ℝ) =>
    pullFirst n (p * s) ((1 - p) * s) c d - pullSecond n (p * s) ((1 - p) * s) c d
  have allMono : ∀ (N : ℕ) (p s u c d : ℝ),
      0 < p → p < 1 → 0 < s → 0 < c → 0 < d → s ≤ u → u ≤ c + d →
      max (-g N p s c d) 0 ≤ max (-g N p u c d) 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      apply propagate N
      intro n hn
      exact neutral_step success n (ih n hn)
  intro N a b c d ha hb hc hd hst heq
  have hs : 0 < a + b := by linarith
  have ht : 0 < c + d := by linarith
  let p := a / (a + b)
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := (div_lt_one hs).mpr (by linarith)
  have h₁ : p * (a + b) = a := div_mul_cancel₀ _ hs.ne'
  have h₂ : (1 - p) * (a + b) = b := by linarith
  have h₃ : p * (c + d) = c := by unfold p; rw [heq, div_mul_cancel₀ _ ht.ne']
  have h₄ : (1 - p) * (c + d) = d := by linarith
  have hm := allMono N p (a + b) (c + d) c d hp hp' hs hc hd hst le_rfl
  unfold g at hm
  rw [h₁, h₂, h₃, h₄, equal_actions, sub_self, neg_zero, max_self] at hm
  linarith only [(le_max_left _ _).trans hm]

end OMA.R_finance_berry_two_armed_bandit_R1_H1_R1
