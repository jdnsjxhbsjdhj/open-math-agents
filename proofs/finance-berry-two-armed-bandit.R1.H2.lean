import OMAReductions.R_finance_berry_two_armed_bandit_R1

-- Step finance-berry-two-armed-bandit.R1.H2: hypothesis H2 of reduction finance-berry-two-armed-bandit.R1
-- Credit: @chrisneeley

open OMA.S_finance_berry_two_armed_bandit

private noncomputable def adv (N : ℕ) (a b c d : ℝ) : ℝ :=
  pullFirst N a b c d - pullSecond N a b c d

private lemma value_succ_eq_second_add (N : ℕ) (a b c d : ℝ) :
    value (N + 1) a b c d = pullSecond N a b c d + max (adv N a b c d) 0 := by
  change max (pullFirst N a b c d) (pullSecond N a b c d) =
    pullSecond N a b c d + max (pullFirst N a b c d - pullSecond N a b c d) 0
  rcases le_total (pullFirst N a b c d) (pullSecond N a b c d) with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring

private lemma value_succ_eq_first_add (N : ℕ) (a b c d : ℝ) :
    value (N + 1) a b c d = pullFirst N a b c d + max (-(adv N a b c d)) 0 := by
  change max (pullFirst N a b c d) (pullSecond N a b c d) =
    pullFirst N a b c d + max (-(pullFirst N a b c d - pullSecond N a b c d)) 0
  rcases le_total (pullFirst N a b c d) (pullSecond N a b c d) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero]

private lemma pull_comm (N : ℕ) (a b c d : ℝ) (hab : a + b ≠ 0) (hcd : c + d ≠ 0) :
    a / (a + b) * (1 + pullSecond N (a + 1) b c d) + b / (a + b) * pullSecond N a (b + 1) c d =
    c / (c + d) * (1 + pullFirst N a b (c + 1) d) + d / (c + d) * pullFirst N a b c (d + 1) := by
  unfold pullFirst pullSecond
  field_simp [hab, hcd]
  ring

private lemma adv_succ (N : ℕ) (a b c d : ℝ) (hab : a + b ≠ 0) (hcd : c + d ≠ 0) :
    adv (N + 1) a b c d =
      (a / (a + b) * max (adv N (a + 1) b c d) 0 + b / (a + b) * max (adv N a (b + 1) c d) 0) -
      (c / (c + d) * max (-(adv N a b (c + 1) d)) 0 + d / (c + d) * max (-(adv N a b c (d + 1))) 0) := by
  change pullFirst (N + 1) a b c d - pullSecond (N + 1) a b c d = _
  have h1 : pullFirst (N + 1) a b c d =
      (a / (a + b) * (1 + pullSecond N (a + 1) b c d) + b / (a + b) * pullSecond N a (b + 1) c d) +
      (a / (a + b) * max (adv N (a + 1) b c d) 0 + b / (a + b) * max (adv N a (b + 1) c d) 0) := by
    unfold pullFirst
    rw [value_succ_eq_second_add, value_succ_eq_second_add]
    ring
  have h2 : pullSecond (N + 1) a b c d =
      (c / (c + d) * (1 + pullFirst N a b (c + 1) d) + d / (c + d) * pullFirst N a b c (d + 1)) +
      (c / (c + d) * max (-(adv N a b (c + 1) d)) 0 + d / (c + d) * max (-(adv N a b c (d + 1))) 0) := by
    unfold pullSecond
    rw [value_succ_eq_first_add, value_succ_eq_first_add]
    ring
  rw [h1, h2, pull_comm N a b c d hab hcd]
  ring

private lemma ratio_mono {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (hb' : 0 < b')
    (haa' : a ≤ a') (hbb' : b' ≤ b) :
    a / (a + b) ≤ a' / (a' + b') := by
  have hab : 0 < a + b := by linarith
  have hab' : 0 < a' + b' := by linarith
  rw [div_le_div_iff₀ hab hab']
  nlinarith

private lemma convex_mono {p p' x₁ y₁ x₂ y₂ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hpp' : p ≤ p') (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hyx : y₂ ≤ x₂) :
    p * x₁ + (1 - p) * y₁ ≤ p' * x₂ + (1 - p') * y₂ := by
  nlinarith

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R1.H2 := by
  intro N
  induction N with
  | zero =>
    intro a b c d a' b' c' d' ha hb hc hd hb' hc' haa' hbb' hcc' hdd'
    have h1 : pullFirst 0 a b c d = a / (a + b) := by
      unfold pullFirst value; ring
    have h2 : pullSecond 0 a b c d = c / (c + d) := by
      unfold pullSecond value; ring
    have h1' : pullFirst 0 a' b' c' d' = a' / (a' + b') := by
      unfold pullFirst value; ring
    have h2' : pullSecond 0 a' b' c' d' = c' / (c' + d') := by
      unfold pullSecond value; ring
    rw [h1, h2, h1', h2']
    have ha_le := ratio_mono ha hb hb' haa' hbb'
    have hc_le := ratio_mono hc' (by linarith : 0 < d') hd hcc' hdd'
    linarith
  | succ N ih =>
    intro a b c d a' b' c' d' ha hb hc hd hb' hc' haa' hbb' hcc' hdd'
    change adv (N + 1) a b c d ≤ adv (N + 1) a' b' c' d'
    have hd' : 0 < d' := by linarith
    have hab : a + b ≠ 0 := by linarith
    have hcd : c + d ≠ 0 := by linarith
    have hab' : a' + b' ≠ 0 := by linarith
    have hcd' : c' + d' ≠ 0 := by linarith
    rw [adv_succ N a b c d hab hcd, adv_succ N a' b' c' d' hab' hcd']
    have hba : b / (a + b) = 1 - a / (a + b) := by field_simp [hab]; ring
    have hba' : b' / (a' + b') = 1 - a' / (a' + b') := by field_simp [hab']; ring
    have hdc : d / (c + d) = 1 - c / (c + d) := by field_simp [hcd]; ring
    have hdc' : d' / (c' + d') = 1 - c' / (c' + d') := by field_simp [hcd']; ring
    rw [hba, hba', hdc, hdc']
    have hfirst :
        a / (a + b) * max (adv N (a + 1) b c d) 0 +
          (1 - a / (a + b)) * max (adv N a (b + 1) c d) 0 ≤
        a' / (a' + b') * max (adv N (a' + 1) b' c' d') 0 +
          (1 - a' / (a' + b')) * max (adv N a' (b' + 1) c' d') 0 := by
      apply convex_mono
      · positivity
      · rw [div_le_one (by linarith)]; linarith
      · exact ratio_mono ha hb hb' haa' hbb'
      · exact max_le_max_right 0 (ih (a + 1) b c d (a' + 1) b' c' d'
          (by linarith) hb hc hd hb' hc' (by linarith) hbb' hcc' hdd')
      · exact max_le_max_right 0 (ih a (b + 1) c d a' (b' + 1) c' d'
          ha (by linarith) hc hd (by linarith) hc' haa' (by linarith) hcc' hdd')
      · exact max_le_max_right 0 (ih a' (b' + 1) c' d' (a' + 1) b' c' d'
          (by linarith) (by linarith) hc' hd' hb' hc'
          (by linarith) (by linarith) le_rfl le_rfl)
    have hsecond :
        c' / (c' + d') * max (-(adv N a' b' (c' + 1) d')) 0 +
          (1 - c' / (c' + d')) * max (-(adv N a' b' c' (d' + 1))) 0 ≤
        c / (c + d) * max (-(adv N a b (c + 1) d)) 0 +
          (1 - c / (c + d)) * max (-(adv N a b c (d + 1))) 0 := by
      apply convex_mono
      · positivity
      · rw [div_le_one (by linarith)]; linarith
      · exact ratio_mono hc' hd' hd hcc' hdd'
      · exact max_le_max_right 0 (neg_le_neg (ih a b (c + 1) d a' b' (c' + 1) d'
          ha hb (by linarith) hd hb' (by linarith) haa' hbb' (by linarith) hdd'))
      · exact max_le_max_right 0 (neg_le_neg (ih a b c (d + 1) a' b' c' (d' + 1)
          ha hb hc (by linarith) hb' hc' haa' hbb' hcc' (by linarith)))
      · exact max_le_max_right 0 (neg_le_neg (ih a b (c + 1) d a b c (d + 1)
          ha hb (by linarith) hd hb hc le_rfl le_rfl (by linarith) (by linarith)))
    linarith
