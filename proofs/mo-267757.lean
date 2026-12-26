import OMAStatements.S_mo_267757

-- Disproof of MathOverflow 267757 via the reversible strictly convex Finsler metric
-- F2((x, y), (vx, vy)) = ((1 + y^2)^4 * vx^4 + vy^4)^(1/4) on ℝ^2.

namespace MO267757Proof

open OMA.S_mo_267757

-- -----------------------------------------------------------------------------
-- Part 1: The reversible Finsler metric F2 on ℝ² and its convexity properties
-- -----------------------------------------------------------------------------

private def u (y : ℝ) : ℝ := 1 + y ^ 2

private lemma u_ge_one (y : ℝ) : 1 ≤ u y := by
  dsimp [u]; nlinarith [sq_nonneg y]

private lemma u_pos (y : ℝ) : 0 < u y :=
  lt_of_lt_of_le zero_lt_one (u_ge_one y)

private noncomputable def l4 (a b : ℝ) : ℝ :=
  (a ^ 4 + b ^ 4) ^ ((1 : ℝ) / 4)

private noncomputable def L (y p : ℝ) : ℝ :=
  l4 (u y) p

private noncomputable def F2 (x v : Fin 2 → ℝ) : ℝ :=
  l4 (u (x 1) * v 0) (v 1)

private noncomputable def Ly (y p : ℝ) : ℝ :=
  2 * y * (u y) ^ 3 / (L y p) ^ 3

private noncomputable def Lp (y p : ℝ) : ℝ :=
  p ^ 3 / (L y p) ^ 3

private lemma l4_nonneg (a b : ℝ) : 0 ≤ l4 a b := by
  dsimp [l4]
  exact Real.rpow_nonneg (by positivity) _

private lemma l4_pow_four (a b : ℝ) : (l4 a b) ^ 4 = a ^ 4 + b ^ 4 := by
  have hnn : 0 ≤ a ^ 4 + b ^ 4 := by positivity
  dsimp [l4]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

private lemma l4_pos_iff (a b : ℝ) : 0 < l4 a b ↔ a ≠ 0 ∨ b ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h0 : l4 a b = 0 := by simp [l4, hc.1, hc.2]
    linarith
  · intro h
    have hp : 0 < a ^ 4 + b ^ 4 := by
      rcases h with ha | hb
      · have h1 : 0 < a ^ 4 := by positivity
        have h2 : 0 ≤ b ^ 4 := by positivity
        linarith
      · have h1 : 0 ≤ a ^ 4 := by positivity
        have h2 : 0 < b ^ 4 := by positivity
        linarith
    exact Real.rpow_pos_of_pos hp _

private lemma l4_eq_zero_iff (a b : ℝ) : l4 a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    by_contra hc
    have hne : a ≠ 0 ∨ b ≠ 0 := by tauto
    have hp := (l4_pos_iff a b).mpr hne
    linarith
  · rintro ⟨rfl, rfl⟩
    simp [l4]

private lemma L_ge_u (y p : ℝ) : u y ≤ L y p := by
  have h1 : (u y) ^ 4 ≤ (L y p) ^ 4 := by
    rw [L, l4_pow_four]
    have : 0 ≤ p ^ 4 := by positivity
    linarith
  have hu : 0 ≤ u y := (u_pos y).le
  have hL : 0 ≤ L y p := l4_nonneg _ _
  by_contra hlt
  push Not at hlt
  have h2 : (L y p) ^ 2 < (u y) ^ 2 := by nlinarith
  have h3 : (L y p) ^ 4 < (u y) ^ 4 := by nlinarith
  linarith

private lemma L_pos (y p : ℝ) : 0 < L y p :=
  lt_of_lt_of_le (u_pos y) (L_ge_u y p)

private lemma L_ge_one (y p : ℝ) : 1 ≤ L y p :=
  le_trans (u_ge_one y) (L_ge_u y p)

private lemma abs_le_l4_left (a b : ℝ) : |a| ≤ l4 a b := by
  have h1 : |a| ^ 4 ≤ (l4 a b) ^ 4 := by
    rw [l4_pow_four]
    have ha : |a| ^ 4 = a ^ 4 := by
      have : |a| ^ 2 = a ^ 2 := sq_abs a
      nlinarith
    have hb : 0 ≤ b ^ 4 := by positivity
    linarith
  have ha0 : 0 ≤ |a| := abs_nonneg a
  have hl0 : 0 ≤ l4 a b := l4_nonneg a b
  by_contra hlt
  push Not at hlt
  have h2 : (l4 a b) ^ 2 < |a| ^ 2 := by nlinarith
  have h3 : (l4 a b) ^ 4 < |a| ^ 4 := by nlinarith
  linarith

private lemma abs_le_l4_right (a b : ℝ) : |b| ≤ l4 a b := by
  have h : l4 a b = l4 b a := by dsimp [l4]; rw [add_comm]
  rw [h]
  exact abs_le_l4_left b a

private lemma abs_Lp_lt_one (y p : ℝ) : |Lp y p| < 1 := by
  dsimp [Lp]
  have hL : 0 < L y p := L_pos y p
  rw [abs_div, abs_pow, abs_pow, abs_of_pos hL, div_lt_one (by positivity)]
  have hlt : |p| < L y p := by
    by_contra hge
    push Not at hge
    have h4 : (L y p) ^ 4 ≤ |p| ^ 4 := by
      have h2 : (L y p) ^ 2 ≤ |p| ^ 2 := by nlinarith [abs_nonneg p]
      nlinarith
    have hp4 : |p| ^ 4 = p ^ 4 := by
      have : |p| ^ 2 = p ^ 2 := sq_abs p
      nlinarith
    rw [L, l4_pow_four, hp4] at h4
    have hu4 : 0 < (u y) ^ 4 := pow_pos (u_pos y) 4
    linarith
  have h2 : |p| ^ 2 < (L y p) ^ 2 := by nlinarith [abs_nonneg p]
  nlinarith [abs_nonneg p]

-- Polynomial Young inequality for (4, 4/3): s^4 + 3 t^4 - 4 s t^3 = (s - t)^2 ((s + t)^2 + 2 t^2)
private lemma abs_pow_four (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  have h : |x| ^ 2 = x ^ 2 := sq_abs x
  calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    _ = (x ^ 2) ^ 2 := by rw [h]
    _ = x ^ 4 := by ring

private lemma young4_le (s t : ℝ) : 4 * s * t ^ 3 ≤ s ^ 4 + 3 * t ^ 4 := by
  have hid : s ^ 4 + 3 * t ^ 4 - 4 * s * t ^ 3 = (s - t) ^ 2 * ((s + t) ^ 2 + 2 * t ^ 2) := by
    ring
  have hnn : 0 ≤ (s - t) ^ 2 * ((s + t) ^ 2 + 2 * t ^ 2) := by positivity
  linarith

private lemma young4_eq_iff {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    4 * s * t ^ 3 = s ^ 4 + 3 * t ^ 4 ↔ s = t := by
  constructor
  · intro heq
    have hid : (s - t) ^ 2 * ((s + t) ^ 2 + 2 * t ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hid with h1 | h2
    · have : s - t = 0 := sq_eq_zero_iff.mp h1
      linarith
    · have ht0 : t = 0 := by nlinarith [sq_nonneg (s + t)]
      have hs0 : s + t = 0 := by nlinarith
      linarith
  · rintro rfl; ring

private lemma holder4_le (a₁ b₁ a₂ b₂ : ℝ) :
    |a₁| * |a₂| ^ 3 + |b₁| * |b₂| ^ 3 ≤ l4 a₁ b₁ * (l4 a₂ b₂) ^ 3 := by
  by_cases h1 : l4 a₁ b₁ = 0
  · obtain ⟨rfl, rfl⟩ := (l4_eq_zero_iff a₁ b₁).mp h1
    simp [l4]
  · by_cases h2 : l4 a₂ b₂ = 0
    · obtain ⟨rfl, rfl⟩ := (l4_eq_zero_iff a₂ b₂).mp h2
      simp [l4]
    · have hA : 0 < l4 a₁ b₁ := lt_of_le_of_ne (l4_nonneg _ _) (Ne.symm h1)
      have hB : 0 < l4 a₂ b₂ := lt_of_le_of_ne (l4_nonneg _ _) (Ne.symm h2)
      have hy1 := young4_le (|a₁| / l4 a₁ b₁) (|a₂| / l4 a₂ b₂)
      have hy2 := young4_le (|b₁| / l4 a₁ b₁) (|b₂| / l4 a₂ b₂)
      have ha1 : |a₁| ^ 4 = a₁ ^ 4 := abs_pow_four a₁
      have hb1 : |b₁| ^ 4 = b₁ ^ 4 := abs_pow_four b₁
      have ha2 : |a₂| ^ 4 = a₂ ^ 4 := abs_pow_four a₂
      have hb2 : |b₂| ^ 4 = b₂ ^ 4 := abs_pow_four b₂
      have hsum :
          4 * (|a₁| * |a₂| ^ 3 + |b₁| * |b₂| ^ 3) / (l4 a₁ b₁ * (l4 a₂ b₂) ^ 3) ≤
            (a₁ ^ 4 + b₁ ^ 4) / (l4 a₁ b₁) ^ 4 + 3 * (a₂ ^ 4 + b₂ ^ 4) / (l4 a₂ b₂) ^ 4 := by
        have hadd :
            4 * (|a₁| / l4 a₁ b₁) * (|a₂| / l4 a₂ b₂) ^ 3 +
              4 * (|b₁| / l4 a₁ b₁) * (|b₂| / l4 a₂ b₂) ^ 3 ≤
            (|a₁| / l4 a₁ b₁) ^ 4 + 3 * (|a₂| / l4 a₂ b₂) ^ 4 +
              ((|b₁| / l4 a₁ b₁) ^ 4 + 3 * (|b₂| / l4 a₂ b₂) ^ 4) := by linarith
        have hL_eq :
            4 * (|a₁| / l4 a₁ b₁) * (|a₂| / l4 a₂ b₂) ^ 3 +
              4 * (|b₁| / l4 a₁ b₁) * (|b₂| / l4 a₂ b₂) ^ 3 =
            4 * (|a₁| * |a₂| ^ 3 + |b₁| * |b₂| ^ 3) / (l4 a₁ b₁ * (l4 a₂ b₂) ^ 3) := by ring
        have hR_eq :
            (|a₁| / l4 a₁ b₁) ^ 4 + 3 * (|a₂| / l4 a₂ b₂) ^ 4 +
              ((|b₁| / l4 a₁ b₁) ^ 4 + 3 * (|b₂| / l4 a₂ b₂) ^ 4) =
            (|a₁| ^ 4 + |b₁| ^ 4) / (l4 a₁ b₁) ^ 4 +
              3 * (|a₂| ^ 4 + |b₂| ^ 4) / (l4 a₂ b₂) ^ 4 := by ring
        rw [hL_eq, hR_eq, ha1, hb1, ha2, hb2] at hadd
        exact hadd
      rw [← l4_pow_four a₁ b₁, ← l4_pow_four a₂ b₂] at hsum
      have hA4 : 0 < (l4 a₁ b₁) ^ 4 := by positivity
      have hB4 : 0 < (l4 a₂ b₂) ^ 4 := by positivity
      rw [div_self hA4.ne', mul_div_cancel_right₀ _ hB4.ne'] at hsum
      have hden : 0 < l4 a₁ b₁ * (l4 a₂ b₂) ^ 3 := by positivity
      have hmul := (div_le_iff₀ hden).mp hsum
      linarith only [hmul]

private lemma l4_add_le (a₁ b₁ a₂ b₂ : ℝ) :
    l4 (a₁ + a₂) (b₁ + b₂) ≤ l4 a₁ b₁ + l4 a₂ b₂ := by
  by_cases hC : l4 (a₁ + a₂) (b₁ + b₂) = 0
  · rw [hC]; exact add_nonneg (l4_nonneg _ _) (l4_nonneg _ _)
  · have hCp : 0 < l4 (a₁ + a₂) (b₁ + b₂) := lt_of_le_of_ne (l4_nonneg _ _) (Ne.symm hC)
    have h1 := holder4_le a₁ b₁ (a₁ + a₂) (b₁ + b₂)
    have h2 := holder4_le a₂ b₂ (a₁ + a₂) (b₁ + b₂)
    have htri_a : |a₁ + a₂| ≤ |a₁| + |a₂| := abs_add_le a₁ a₂
    have htri_b : |b₁ + b₂| ≤ |b₁| + |b₂| := abs_add_le b₁ b₂
    have hpow : (l4 (a₁ + a₂) (b₁ + b₂)) ^ 4 = |a₁ + a₂| * |a₁ + a₂| ^ 3 +
        |b₁ + b₂| * |b₁ + b₂| ^ 3 := by
      rw [l4_pow_four]
      have ha : |a₁ + a₂| ^ 2 = (a₁ + a₂) ^ 2 := sq_abs _
      have hb : |b₁ + b₂| ^ 2 = (b₁ + b₂) ^ 2 := sq_abs _
      nlinarith
    have hle : (l4 (a₁ + a₂) (b₁ + b₂)) ^ 4 ≤
        (l4 a₁ b₁ + l4 a₂ b₂) * (l4 (a₁ + a₂) (b₁ + b₂)) ^ 3 := by
      have ha3 : 0 ≤ |a₁ + a₂| ^ 3 := by positivity
      have hb3 : 0 ≤ |b₁ + b₂| ^ 3 := by positivity
      have hm1 : |a₁ + a₂| * |a₁ + a₂| ^ 3 ≤ (|a₁| + |a₂|) * |a₁ + a₂| ^ 3 :=
        mul_le_mul_of_nonneg_right htri_a ha3
      have hm2 : |b₁ + b₂| * |b₁ + b₂| ^ 3 ≤ (|b₁| + |b₂|) * |b₁ + b₂| ^ 3 :=
        mul_le_mul_of_nonneg_right htri_b hb3
      linarith
    have hC3 : 0 < (l4 (a₁ + a₂) (b₁ + b₂)) ^ 3 := by positivity
    nlinarith

private lemma eq_mul_of_abs_ratio {A B C a₁ a₂ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (heq : C = A + B) (h1 : |a₁| / A = |a₁ + a₂| / C) (h2 : |a₂| / B = |a₁ + a₂| / C) :
    a₂ = (B / A) * a₁ := by
  have hCp : 0 < C := by linarith
  have h_abs : |a₂| = (B / A) * |a₁| := by
    have hr : |a₂| / B = |a₁| / A := h2.trans h1.symm
    rw [div_eq_iff hB.ne'] at hr
    rw [hr]; ring
  have h_sum : |a₁ + a₂| = |a₁| + |a₂| := by
    have hc1 : |a₁ + a₂| = C * (|a₁| / A) := by
      have hr := h1.symm
      rw [div_eq_iff hCp.ne'] at hr
      rw [hr]; ring
    rw [hc1, heq, h_abs]; field_simp [hA.ne']
  have hmul_nn : 0 ≤ a₁ * a₂ := by
    have hsq : (a₁ + a₂) ^ 2 = (|a₁| + |a₂|) ^ 2 := by
      rw [← sq_abs (a₁ + a₂), h_sum]
    have h1s : |a₁| ^ 2 = a₁ ^ 2 := sq_abs a₁
    have h2s : |a₂| ^ 2 = a₂ ^ 2 := sq_abs a₂
    have hprod : a₁ * a₂ = |a₁| * |a₂| := by linarith only [hsq, h1s, h2s]
    rw [hprod]; positivity
  rcases le_or_gt 0 a₁ with ha1p | ha1n
  · rcases le_or_gt 0 a₂ with ha2p | ha2n
    · rw [abs_of_nonneg ha1p, abs_of_nonneg ha2p] at h_abs; exact h_abs
    · have ha1z : a₁ = 0 := by nlinarith only [ha1p, ha2n, hmul_nn]
      subst ha1z; simp at h_abs; simp [h_abs]
  · rcases le_or_gt 0 a₂ with ha2p | ha2n
    · have ha2z : a₂ = 0 := by nlinarith only [ha1n, ha2p, hmul_nn]
      subst ha2z; simp at h_abs
      rcases h_abs with (rfl | rfl) | rfl <;> linarith only [hA, hB, ha1n]
    · rw [abs_of_neg ha1n, abs_of_neg ha2n] at h_abs; linarith only [h_abs]

private lemma l4_add_eq_iff {a₁ b₁ a₂ b₂ : ℝ}
    (heq : l4 (a₁ + a₂) (b₁ + b₂) = l4 a₁ b₁ + l4 a₂ b₂) :
    (a₁ = 0 ∧ b₁ = 0) ∨ ∃ t : ℝ, 0 ≤ t ∧ a₂ = t * a₁ ∧ b₂ = t * b₁ := by
  by_cases hA : l4 a₁ b₁ = 0
  · exact Or.inl ((l4_eq_zero_iff a₁ b₁).mp hA)
  · by_cases hB : l4 a₂ b₂ = 0
    · obtain ⟨rfl, rfl⟩ := (l4_eq_zero_iff a₂ b₂).mp hB
      exact Or.inr ⟨0, le_rfl, by simp, by simp⟩
    · right
      have hAp : 0 < l4 a₁ b₁ := lt_of_le_of_ne (l4_nonneg _ _) (Ne.symm hA)
      have hBp : 0 < l4 a₂ b₂ := lt_of_le_of_ne (l4_nonneg _ _) (Ne.symm hB)
      have hA4 : a₁ ^ 4 + b₁ ^ 4 = (l4 a₁ b₁) ^ 4 := (l4_pow_four a₁ b₁).symm
      have hB4 : a₂ ^ 4 + b₂ ^ 4 = (l4 a₂ b₂) ^ 4 := (l4_pow_four a₂ b₂).symm
      have hC4' : (a₁ + a₂) ^ 4 + (b₁ + b₂) ^ 4 = (l4 (a₁ + a₂) (b₁ + b₂)) ^ 4 :=
        (l4_pow_four (a₁ + a₂) (b₁ + b₂)).symm
      generalize hA_def : l4 a₁ b₁ = A at hA hAp heq hA4 ⊢
      generalize hB_def : l4 a₂ b₂ = B at hB hBp heq hB4 ⊢
      generalize hC_def : l4 (a₁ + a₂) (b₁ + b₂) = C at heq hC4' ⊢
      have hCp : 0 < C := by linarith
      have h1 : |a₁| * |a₁ + a₂| ^ 3 + |b₁| * |b₁ + b₂| ^ 3 ≤ A * C ^ 3 := by
        rw [← hA_def, ← hC_def]; exact holder4_le a₁ b₁ (a₁ + a₂) (b₁ + b₂)
      have h2 : |a₂| * |a₁ + a₂| ^ 3 + |b₂| * |b₁ + b₂| ^ 3 ≤ B * C ^ 3 := by
        rw [← hB_def, ← hC_def]; exact holder4_le a₂ b₂ (a₁ + a₂) (b₁ + b₂)
      have htri_a : |a₁ + a₂| ≤ |a₁| + |a₂| := abs_add_le a₁ a₂
      have htri_b : |b₁ + b₂| ≤ |b₁| + |b₂| := abs_add_le b₁ b₂
      have hpow : C ^ 4 = |a₁ + a₂| * |a₁ + a₂| ^ 3 + |b₁ + b₂| * |b₁ + b₂| ^ 3 := by
        rw [← hC4']
        have ha : |a₁ + a₂| ^ 2 = (a₁ + a₂) ^ 2 := sq_abs _
        have hb : |b₁ + b₂| ^ 2 = (b₁ + b₂) ^ 2 := sq_abs _
        nlinarith
      have hC4 : C ^ 4 = (A + B) * C ^ 3 := by rw [heq]; ring
      have ha3 : 0 ≤ |a₁ + a₂| ^ 3 := by positivity
      have hb3 : 0 ≤ |b₁ + b₂| ^ 3 := by positivity
      have hm1 : |a₁ + a₂| * |a₁ + a₂| ^ 3 ≤ (|a₁| + |a₂|) * |a₁ + a₂| ^ 3 :=
        mul_le_mul_of_nonneg_right htri_a ha3
      have hm2 : |b₁ + b₂| * |b₁ + b₂| ^ 3 ≤ (|b₁| + |b₂|) * |b₁ + b₂| ^ 3 :=
        mul_le_mul_of_nonneg_right htri_b hb3
      have h1_eq : |a₁| * |a₁ + a₂| ^ 3 + |b₁| * |b₁ + b₂| ^ 3 = A * C ^ 3 := by linarith
      have h2_eq : |a₂| * |a₁ + a₂| ^ 3 + |b₂| * |b₁ + b₂| ^ 3 = B * C ^ 3 := by linarith
      -- Extract equality in all four Young inequalities
      have hy_a1 := young4_le (|a₁| / A) (|a₁ + a₂| / C)
      have hy_b1 := young4_le (|b₁| / A) (|b₁ + b₂| / C)
      have hy_a2 := young4_le (|a₂| / B) (|a₁ + a₂| / C)
      have hy_b2 := young4_le (|b₂| / B) (|b₁ + b₂| / C)
      have hsum1 :
          4 * (|a₁| / A) * (|a₁ + a₂| / C) ^ 3 + 4 * (|b₁| / A) * (|b₁ + b₂| / C) ^ 3 =
          (|a₁| / A) ^ 4 + 3 * (|a₁ + a₂| / C) ^ 4 +
            ((|b₁| / A) ^ 4 + 3 * (|b₁ + b₂| / C) ^ 4) := by
        have hL1 :
            4 * (|a₁| / A) * (|a₁ + a₂| / C) ^ 3 + 4 * (|b₁| / A) * (|b₁ + b₂| / C) ^ 3 =
            4 * (|a₁| * |a₁ + a₂| ^ 3 + |b₁| * |b₁ + b₂| ^ 3) / (A * C ^ 3) := by ring
        have hR1 :
            (|a₁| / A) ^ 4 + 3 * (|a₁ + a₂| / C) ^ 4 +
              ((|b₁| / A) ^ 4 + 3 * (|b₁ + b₂| / C) ^ 4) =
            (|a₁| ^ 4 + |b₁| ^ 4) / A ^ 4 + 3 * (|a₁ + a₂| ^ 4 + |b₁ + b₂| ^ 4) / C ^ 4 := by
          ring
        have ha1 : |a₁| ^ 4 = a₁ ^ 4 := abs_pow_four a₁
        have hb1 : |b₁| ^ 4 = b₁ ^ 4 := abs_pow_four b₁
        have hac : |a₁ + a₂| ^ 4 = (a₁ + a₂) ^ 4 := abs_pow_four (a₁ + a₂)
        have hbc : |b₁ + b₂| ^ 4 = (b₁ + b₂) ^ 4 := abs_pow_four (b₁ + b₂)
        rw [hL1, hR1, h1_eq, ha1, hb1, hac, hbc, hA4, hC4']
        field_simp [hAp.ne', hCp.ne']
        ring
      have hsum2 :
          4 * (|a₂| / B) * (|a₁ + a₂| / C) ^ 3 + 4 * (|b₂| / B) * (|b₁ + b₂| / C) ^ 3 =
          (|a₂| / B) ^ 4 + 3 * (|a₁ + a₂| / C) ^ 4 +
            ((|b₂| / B) ^ 4 + 3 * (|b₁ + b₂| / C) ^ 4) := by
        have hL2 :
            4 * (|a₂| / B) * (|a₁ + a₂| / C) ^ 3 + 4 * (|b₂| / B) * (|b₁ + b₂| / C) ^ 3 =
            4 * (|a₂| * |a₁ + a₂| ^ 3 + |b₂| * |b₁ + b₂| ^ 3) / (B * C ^ 3) := by ring
        have hR2 :
            (|a₂| / B) ^ 4 + 3 * (|a₁ + a₂| / C) ^ 4 +
              ((|b₂| / B) ^ 4 + 3 * (|b₁ + b₂| / C) ^ 4) =
            (|a₂| ^ 4 + |b₂| ^ 4) / B ^ 4 + 3 * (|a₁ + a₂| ^ 4 + |b₁ + b₂| ^ 4) / C ^ 4 := by
          ring
        have ha2 : |a₂| ^ 4 = a₂ ^ 4 := abs_pow_four a₂
        have hb2 : |b₂| ^ 4 = b₂ ^ 4 := abs_pow_four b₂
        have hac : |a₁ + a₂| ^ 4 = (a₁ + a₂) ^ 4 := abs_pow_four (a₁ + a₂)
        have hbc : |b₁ + b₂| ^ 4 = (b₁ + b₂) ^ 4 := abs_pow_four (b₁ + b₂)
        rw [hL2, hR2, h2_eq, ha2, hb2, hac, hbc, hB4, hC4']
        field_simp [hBp.ne', hCp.ne']
        ring
      have hea1 : |a₁| / A = |a₁ + a₂| / C :=
        (young4_eq_iff (by positivity) (by positivity)).mp (by linarith only [hy_a1, hy_b1, hsum1])
      have heb1 : |b₁| / A = |b₁ + b₂| / C :=
        (young4_eq_iff (by positivity) (by positivity)).mp (by linarith only [hy_a1, hy_b1, hsum1])
      have hea2 : |a₂| / B = |a₁ + a₂| / C :=
        (young4_eq_iff (by positivity) (by positivity)).mp (by linarith only [hy_a2, hy_b2, hsum2])
      have heb2 : |b₂| / B = |b₁ + b₂| / C :=
        (young4_eq_iff (by positivity) (by positivity)).mp (by linarith only [hy_a2, hy_b2, hsum2])
      refine ⟨B / A, by positivity,
        eq_mul_of_abs_ratio hAp hBp heq hea1 hea2,
        eq_mul_of_abs_ratio hAp hBp heq heb1 heb2⟩

-- Global strict convexity of L(y, p) = ((1 + y^2)^4 + p^4)^(1/4)
private lemma L_convex_le (y p y₀ p₀ : ℝ) :
    L y₀ p₀ + Ly y₀ p₀ * (y - y₀) + Lp y₀ p₀ * (p - p₀) ≤ L y p := by
  have hL0 : 0 < L y₀ p₀ := L_pos y₀ p₀
  have hu0 : 0 < u y₀ := u_pos y₀
  have hquad : u y₀ + 2 * y₀ * (y - y₀) ≤ u y := by
    dsimp [u]; nlinarith [sq_nonneg (y - y₀)]
  have hrhs_eq :
      L y₀ p₀ + Ly y₀ p₀ * (y - y₀) + Lp y₀ p₀ * (p - p₀) =
        ((u y₀) ^ 3 * (u y₀ + 2 * y₀ * (y - y₀)) + p₀ ^ 3 * p) / (L y₀ p₀) ^ 3 := by
    dsimp [Ly, Lp]
    have h4 : (L y₀ p₀) ^ 4 = (u y₀) ^ 4 + p₀ ^ 4 := l4_pow_four (u y₀) p₀
    field_simp [hL0.ne']
    nlinarith
  rw [hrhs_eq, div_le_iff₀ (by positivity)]
  have h1 : (u y₀) ^ 3 * (u y₀ + 2 * y₀ * (y - y₀)) ≤ (u y₀) ^ 3 * u y :=
    mul_le_mul_of_nonneg_left hquad (by positivity)
  have h2 : p₀ ^ 3 * p ≤ |p₀| ^ 3 * |p| := by
    have : p₀ ^ 3 * p ≤ |p₀ ^ 3 * p| := le_abs_self _
    rwa [abs_mul, abs_pow] at this
  have h3 := holder4_le (u y) p (u y₀) p₀
  rw [abs_of_pos (u_pos y), abs_of_pos hu0] at h3
  dsimp [L]
  linarith

private lemma L_convex_eq_iff (y p y₀ p₀ : ℝ) :
    L y₀ p₀ + Ly y₀ p₀ * (y - y₀) + Lp y₀ p₀ * (p - p₀) = L y p ↔ y = y₀ ∧ p = p₀ := by
  constructor
  · intro heq
    have hL0 : 0 < L y₀ p₀ := L_pos y₀ p₀
    have hLp : 0 < L y p := L_pos y p
    have hu0 : 0 < u y₀ := u_pos y₀
    have huy : 0 < u y := u_pos y
    have hrhs_eq :
        L y₀ p₀ + Ly y₀ p₀ * (y - y₀) + Lp y₀ p₀ * (p - p₀) =
          ((u y₀) ^ 3 * (u y₀ + 2 * y₀ * (y - y₀)) + p₀ ^ 3 * p) / (L y₀ p₀) ^ 3 := by
      dsimp [Ly, Lp]
      have h4 : (L y₀ p₀) ^ 4 = (u y₀) ^ 4 + p₀ ^ 4 := l4_pow_four (u y₀) p₀
      field_simp [hL0.ne']
      nlinarith
    rw [hrhs_eq] at heq
    have hmul : (u y₀) ^ 3 * (u y₀ + 2 * y₀ * (y - y₀)) + p₀ ^ 3 * p =
        L y p * (L y₀ p₀) ^ 3 := by
      exact (div_eq_iff (by positivity)).mp heq
    have hquad : u y₀ + 2 * y₀ * (y - y₀) ≤ u y := by
      dsimp [u]; nlinarith [sq_nonneg (y - y₀)]
    have h1 : (u y₀) ^ 3 * (u y₀ + 2 * y₀ * (y - y₀)) ≤ (u y₀) ^ 3 * u y :=
      mul_le_mul_of_nonneg_left hquad (by positivity)
    have h2 : p₀ ^ 3 * p ≤ |p₀| ^ 3 * |p| := by
      have : p₀ ^ 3 * p ≤ |p₀ ^ 3 * p| := le_abs_self _
      rwa [abs_mul, abs_pow] at this
    have h3 := holder4_le (u y) p (u y₀) p₀
    rw [abs_of_pos huy, abs_of_pos hu0] at h3
    have h1_eq : (u y₀) ^ 3 * (u y₀ + 2 * y₀ * (y - y₀)) = (u y₀) ^ 3 * u y := by
      dsimp [L] at hmul; linarith
    have hy_eq : y = y₀ := by
      have hsub : u y - (u y₀ + 2 * y₀ * (y - y₀)) = (y - y₀) ^ 2 := by dsimp [u]; ring
      have hdiff : (u y₀) ^ 3 * (y - y₀) ^ 2 = 0 := by
        rw [← hsub, mul_sub]
        linarith
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exfalso; exact (pow_pos hu0 3).ne' h0
      · linarith [sq_eq_zero_iff.mp h0]
    subst hy_eq
    have h2_eq : p₀ ^ 3 * p = |p₀| ^ 3 * |p| := by dsimp [L] at hmul; linarith
    have h3_eq : u y * (u y) ^ 3 + |p| * |p₀| ^ 3 = L y p * (L y p₀) ^ 3 := by
      dsimp [L] at hmul ⊢; linarith
    -- Equality in Young for u y / L y p and u y / L y p₀
    have hyu := young4_le (u y / L y p) (u y / L y p₀)
    have hyp := young4_le (|p| / L y p) (|p₀| / L y p₀)
    have hsum :
        4 * (u y / L y p) * (u y / L y p₀) ^ 3 + 4 * (|p| / L y p) * (|p₀| / L y p₀) ^ 3 =
        (u y / L y p) ^ 4 + 3 * (u y / L y p₀) ^ 4 +
          ((|p| / L y p) ^ 4 + 3 * (|p₀| / L y p₀) ^ 4) := by
      have hp4 : |p| ^ 4 = p ^ 4 := by have := sq_abs p; nlinarith
      have hp04 : |p₀| ^ 4 = p₀ ^ 4 := by have := sq_abs p₀; nlinarith
      have hL4 : (u y) ^ 4 + p ^ 4 = (L y p) ^ 4 := (l4_pow_four (u y) p).symm
      have hL04 : (u y) ^ 4 + p₀ ^ 4 = (L y p₀) ^ 4 := (l4_pow_four (u y) p₀).symm
      have hL_eq :
          4 * (u y / L y p) * (u y / L y p₀) ^ 3 + 4 * (|p| / L y p) * (|p₀| / L y p₀) ^ 3 =
          4 * (u y * (u y) ^ 3 + |p| * |p₀| ^ 3) / (L y p * (L y p₀) ^ 3) := by ring
      have hR_eq :
          (u y / L y p) ^ 4 + 3 * (u y / L y p₀) ^ 4 +
            ((|p| / L y p) ^ 4 + 3 * (|p₀| / L y p₀) ^ 4) =
          ((u y) ^ 4 + |p| ^ 4) / (L y p) ^ 4 +
            3 * ((u y) ^ 4 + |p₀| ^ 4) / (L y p₀) ^ 4 := by ring
      rw [hL_eq, hR_eq, h3_eq, hp4, hp04, hL4, hL04]
      field_simp [hLp.ne', hL0.ne']
      ring
    have heu : u y / L y p = u y / L y p₀ :=
      (young4_eq_iff (by positivity) (by positivity)).mp (by linarith)
    have hep : |p| / L y p = |p₀| / L y p₀ :=
      (young4_eq_iff (by positivity) (by positivity)).mp (by linarith)
    have hL_eq : L y p = L y p₀ := by
      field_simp [hLp.ne', hL0.ne'] at heu
      nlinarith
    have habs_p : |p| = |p₀| := by
      rw [hL_eq] at hep
      exact (div_left_inj' hL0.ne').mp hep
    refine ⟨rfl, ?_⟩
    rcases le_or_gt 0 p₀ with hp0p | hp0n
    · rcases le_or_gt 0 p with hpp | hpn
      · rwa [abs_of_nonneg hpp, abs_of_nonneg hp0p] at habs_p
      · rw [abs_of_neg hpn, abs_of_nonneg hp0p] at habs_p
        rw [abs_of_neg hpn, abs_of_nonneg hp0p] at h2_eq
        have : p₀ ^ 3 * p = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · have hp0z : p₀ = 0 := by
            rcases eq_or_ne p₀ 0 with rfl | hne
            · rfl
            · exfalso; exact (pow_ne_zero 3 hne) h0
          linarith
        · linarith
    · rcases le_or_gt 0 p with hpp | hpn
      · rw [abs_of_nonneg hpp, abs_of_neg hp0n] at habs_p
        rw [abs_of_nonneg hpp, abs_of_neg hp0n] at h2_eq
        have : p₀ ^ 3 * p = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exfalso; exact (pow_ne_zero 3 hp0n.ne) h0
        · linarith
      · rw [abs_of_neg hpn, abs_of_neg hp0n] at habs_p; linarith
  · rintro ⟨rfl, rfl⟩; ring

private lemma isReversibleFinsler_F2 : IsReversibleFinsler F2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Continuous
    change Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      ((1 + (p.1 1) ^ 2) * p.2 0) ^ 4 + (p.2 1) ^ 4) |> fun hc => _
    have hpoly : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        (u (p.1 1) * p.2 0) ^ 4 + (p.2 1) ^ 4) := by
      dsimp [u]
      fun_prop
    exact hpoly.rpow_const (fun _ => Or.inr (by norm_num))
  · -- ContDiffOn ⊤ away from zero section
    intro p hp
    have hne : p.2 0 ≠ 0 ∨ p.2 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hp
      funext i; fin_cases i
      · exact hc.1
      · exact hc.2
    have hpos : (u (p.1 1) * p.2 0) ^ 4 + (p.2 1) ^ 4 ≠ 0 := by
      have : 0 < (u (p.1 1) * p.2 0) ^ 4 + (p.2 1) ^ 4 := by
        rcases hne with h0 | h1
        · have hu0 : u (p.1 1) * p.2 0 ≠ 0 := mul_ne_zero (u_pos _).ne' h0
          have : 0 < (u (p.1 1) * p.2 0) ^ 4 := by positivity
          have : 0 ≤ (p.2 1) ^ 4 := by positivity
          linarith
        · have : 0 ≤ (u (p.1 1) * p.2 0) ^ 4 := by positivity
          have : 0 < (p.2 1) ^ 4 := by positivity
          linarith
      exact this.ne'
    have hpoly : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (u (q.1 1) * q.2 0) ^ 4 + (q.2 1) ^ 4) p := by
      dsimp [u]
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.1 1) p :=
        ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_fst).contDiffAt
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.2 0) p :=
        ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_snd).contDiffAt
      have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.2 1) p :=
        ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_snd).contDiffAt
      exact (((contDiffAt_const.add (h1.pow 2)).mul h2).pow 4).add (h3.pow 4)
    exact (hpoly.rpow_const_of_ne hpos).contDiffWithinAt
  · -- Nonneg
    intro x v; exact l4_nonneg _ _
  · -- Definiteness
    intro x v
    rw [F2, l4_eq_zero_iff]
    constructor
    · rintro ⟨h0, h1⟩
      have hv0 : v 0 = 0 := (mul_eq_zero.mp h0).resolve_left (u_pos _).ne'
      funext i; fin_cases i
      · exact hv0
      · exact h1
    · rintro rfl; simp
  · -- Homogeneous & reversible
    intro x c v
    dsimp [F2, l4]
    have hEq :
        (u (x 1) * (c * v 0)) ^ 4 + (c * v 1) ^ 4 =
        |c| ^ 4 * ((u (x 1) * v 0) ^ 4 + (v 1) ^ 4) := by
      have hc : |c| ^ 4 = c ^ 4 := by have := sq_abs c; nlinarith
      rw [hc]; ring
    rw [hEq, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c)]
    norm_num
  · -- Triangle inequality
    intro x v w
    dsimp [F2]
    rw [mul_add]
    exact l4_add_le _ _ _ _
  · -- Strict convexity
    intro x v w heq
    dsimp [F2] at heq
    rw [mul_add] at heq
    rcases l4_add_eq_iff heq with ⟨hv0, hv1⟩ | ⟨t, ht, ha, hb⟩
    · left
      have hv0' : v 0 = 0 := (mul_eq_zero.mp hv0).resolve_left (u_pos _).ne'
      funext i; fin_cases i
      · exact hv0'
      · exact hv1
    · right
      refine ⟨t, ht, ?_⟩
      have hw0 : w 0 = t * v 0 := by
        have : u (x 1) * w 0 = u (x 1) * (t * v 0) := by linarith
        exact mul_left_cancel₀ (u_pos _).ne' this
      funext i; fin_cases i
      · simpa using hw0
      · simpa using hb
  · -- Uniform coercivity with c = 1
    refine ⟨1, zero_lt_one, fun x v => ?_⟩
    rw [one_mul]
    dsimp [F2]
    rw [pi_norm_le_iff_of_nonneg (l4_nonneg _ _)]
    intro i; fin_cases i
    · have h1 : |v 0| ≤ |u (x 1) * v 0| := by
        rw [abs_mul, abs_of_pos (u_pos (x 1))]
        nlinarith [u_ge_one (x 1), abs_nonneg (v 0)]
      exact le_trans (by simpa [Real.norm_eq_abs] using h1) (abs_le_l4_left _ _)
    · simpa [Real.norm_eq_abs] using abs_le_l4_right (u (x 1) * v 0) (v 1)

-- -----------------------------------------------------------------------------
-- Part 2: Right-derivative monotonicity, running maximum, and calibration
-- -----------------------------------------------------------------------------

private lemma monotone_of_hasRightDeriv_nonneg {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn h (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ico a b, ∃ d : ℝ, 0 ≤ d ∧ HasDerivWithinAt h d (Set.Ici t) t) :
    h a ≤ h b := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le hab with rfl | hab'
  · linarith
  set ε : ℝ := (h a - h b) / (2 * (b - a))
  have hε : 0 < ε := by positivity
  let g : ℝ → ℝ := fun t => h t + ε * (t - a)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    hcont.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  let E : Set ℝ := {t ∈ Set.Icc a b | ∀ s ∈ Set.Icc a t, g a ≤ g s}
  have haE : a ∈ E := ⟨⟨le_rfl, hab⟩, fun s hs => by
    have : s = a := le_antisymm hs.2 hs.1
    rw [this]⟩
  have hEbdd : BddAbove E := ⟨b, fun _ ht => ht.1.2⟩
  set t₀ := sSup E
  have ht₀_ge : a ≤ t₀ := le_csSup hEbdd haE
  have ht₀_le : t₀ ≤ b := csSup_le ⟨a, haE⟩ (fun _ ht => ht.1.2)
  have ht₀_mem : ∀ s ∈ Set.Ico a t₀, g a ≤ g s := by
    intro s hs
    by_contra hgs
    have hlt_t₀ : s < t₀ := hs.2
    obtain ⟨t, htE, hst⟩ := exists_lt_of_lt_csSup ⟨a, haE⟩ hlt_t₀
    exact hgs (htE.2 s ⟨hs.1, hst.le⟩)
  have hga_t₀ : g a ≤ g t₀ := by
    rcases eq_or_lt_of_le ht₀_ge with hEq | hlt'
    · rw [← hEq]
    · have htend : Filter.Tendsto g (nhdsWithin t₀ (Set.Icc a b)) (nhds (g t₀)) :=
        hg_cont t₀ ⟨ht₀_ge, ht₀_le⟩
      have hsub : Set.Ico a t₀ ⊆ Set.Icc a b := fun x hx => ⟨hx.1, hx.2.le.trans ht₀_le⟩
      have htend' : Filter.Tendsto g (nhdsWithin t₀ (Set.Ico a t₀)) (nhds (g t₀)) :=
        htend.mono_left (nhdsWithin_mono t₀ hsub)
      have : (nhdsWithin t₀ (Set.Ico a t₀)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        exact closure_Ico hlt'.ne ▸ Set.right_mem_Icc.mpr hlt'.le
      exact ge_of_tendsto htend' (Filter.eventually_of_mem self_mem_nhdsWithin ht₀_mem)
  have ht₀_lt : t₀ < b := by
    by_contra hge
    have htb : t₀ = b := le_antisymm ht₀_le (not_lt.mp hge)
    rw [htb] at hga_t₀
    have : g b - g a = h b - h a + ε * (b - a) := by dsimp [g]; ring
    have hεb : ε * (b - a) = (h a - h b) / 2 := by
      dsimp [ε]; field_simp [(sub_pos.mpr hab').ne']
    linarith
  obtain ⟨d, hd0, hd⟩ := hderiv t₀ ⟨ht₀_ge, ht₀_lt⟩
  have hg_d : HasDerivWithinAt g (d + ε) (Set.Ici t₀) t₀ := by
    have hlin : HasDerivWithinAt (fun t => ε * (t - a)) ε (Set.Ici t₀) t₀ := by
      simpa using ((hasDerivWithinAt_id t₀ (Set.Ici t₀)).sub_const a).const_mul ε
    exact hd.add hlin
  have hpos_d : 0 < d + ε := by linarith
  rw [hasDerivWithinAt_iff_tendsto_slope] at hg_d
  have hev : ∀ᶠ s in nhdsWithin t₀ (Set.Ici t₀ \ {t₀}), (0 : ℝ) < slope g t₀ s :=
    hg_d.eventually (Ioi_mem_nhds hpos_d)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set t₁ := min b (t₀ + δ / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt (by linarith)
  have ht₁_E : t₁ ∈ E := by
    refine ⟨⟨ht₀_ge.trans ht₀_lt_t₁.le, min_le_left _ _⟩, fun s hs => ?_⟩
    rcases lt_trichotomy s t₀ with hlt_s | rfl | hgt_s
    · exact ht₀_mem s ⟨hs.1, hlt_s⟩
    · exact hga_t₀
    · have hdist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt_s)]
        have : s ≤ t₀ + δ / 2 := hs.2.trans (min_le_right _ _)
        linarith
      have hmem : s ∈ Set.Ici t₀ \ {t₀} := ⟨hgt_s.le, hgt_s.ne'⟩
      have hsl : 0 < slope g t₀ s := hball hdist hmem
      rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hgt_s)] at hsl
      linarith
  exact absurd (le_csSup hEbdd ht₁_E) (not_le.mpr ht₀_lt_t₁)

private lemma strict_of_hasRightDeriv_pos {h : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ico a b)
    (hcont : ContinuousOn h (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ico a b, ∃ d : ℝ, 0 ≤ d ∧ HasDerivWithinAt h d (Set.Ici t) t)
    {d₀ : ℝ} (hd₀_pos : 0 < d₀) (hd₀ : HasDerivWithinAt h d₀ (Set.Ici t₀) t₀) :
    h a < h b := by
  have h1 : h a ≤ h t₀ :=
    monotone_of_hasRightDeriv_nonneg ht₀.1
      (hcont.mono (Set.Icc_subset_Icc_right ht₀.2.le))
      (fun t ht => hderiv t ⟨ht.1, ht.2.trans ht₀.2⟩)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd₀
  have hev : ∀ᶠ s in nhdsWithin t₀ (Set.Ici t₀ \ {t₀}), (0 : ℝ) < slope h t₀ s :=
    hd₀.eventually (Ioi_mem_nhds hd₀_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set t₁ := min b (t₀ + δ / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀.2 (by linarith)
  have ht₁_le_b : t₁ ≤ b := min_le_left _ _
  have hdist : dist t₁ t₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀_lt_t₁)]
    have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
    linarith
  have hsl : 0 < slope h t₀ t₁ := hball hdist ⟨ht₀_lt_t₁.le, ht₀_lt_t₁.ne'⟩
  rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr ht₀_lt_t₁)] at hsl
  have h2 : h t₁ ≤ h b :=
    monotone_of_hasRightDeriv_nonneg ht₁_le_b
      (hcont.mono (Set.Icc_subset_Icc_left (ht₀.1.trans ht₀_lt_t₁.le)))
      (fun t ht => hderiv t ⟨(ht₀.1.trans ht₀_lt_t₁.le).trans ht.1, ht.2⟩)
  linarith

-- Running maximum of a C¹ function x on [0, T]
private noncomputable def runMax (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (x '' Set.Icc (0 : ℝ) t)

private lemma runMax_le_of_le {x : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) t, x s ≤ M) : runMax x t ≤ M := by
  refine csSup_le ⟨x 0, 0, ⟨le_rfl, ht⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

private lemma le_runMax {x : ℝ → ℝ} {s t : ℝ} (hx : ContinuousOn x (Set.Icc 0 t))
    (hs : s ∈ Set.Icc (0 : ℝ) t) : x s ≤ runMax x t := by
  have hbdd : BddAbove (x '' Set.Icc (0 : ℝ) t) := (isCompact_Icc.image_of_continuousOn hx).bddAbove
  exact le_csSup hbdd ⟨s, hs, rfl⟩

private lemma runMax_zero (x : ℝ → ℝ) : runMax x 0 = x 0 := by
  simp [runMax]

private lemma runMax_mono {x : ℝ → ℝ} {T : ℝ} (hx : ContinuousOn x (Set.Icc 0 T)) :
    MonotoneOn (runMax x) (Set.Icc 0 T) := by
  intro a ha b hb hab
  have hbdd : BddAbove (x '' Set.Icc (0 : ℝ) b) :=
    (isCompact_Icc.image_of_continuousOn (hx.mono (Set.Icc_subset_Icc_right hb.2))).bddAbove
  exact csSup_le_csSup hbdd ⟨x 0, 0, ⟨le_rfl, ha.1⟩, rfl⟩
    (Set.image_mono (Set.Icc_subset_Icc_right hab))

private lemma runMax_eq_max {x : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : ContinuousOn x (Set.Icc 0 b)) :
    runMax x b = max (runMax x a) (sSup (x '' Set.Icc a b)) := by
  have hba : BddAbove (x '' Set.Icc 0 a) :=
    (isCompact_Icc.image_of_continuousOn (hx.mono (Set.Icc_subset_Icc_right hab))).bddAbove
  have hbab : BddAbove (x '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (hx.mono (Set.Icc_subset_Icc_left ha))).bddAbove
  have hbb : BddAbove (x '' Set.Icc 0 b) := (isCompact_Icc.image_of_continuousOn hx).bddAbove
  apply le_antisymm
  · refine runMax_le_of_le (ha.trans hab) (fun s hs => ?_)
    rcases le_or_gt s a with hsa | hsa
    · exact le_trans (le_csSup hba ⟨s, ⟨hs.1, hsa⟩, rfl⟩) (le_max_left _ _)
    · exact le_trans (le_csSup hbab ⟨s, ⟨hsa.le, hs.2⟩, rfl⟩) (le_max_right _ _)
  · refine max_le ?_ ?_
    · exact csSup_le_csSup hbb ⟨x 0, 0, ⟨le_rfl, ha⟩, rfl⟩
        (Set.image_mono (Set.Icc_subset_Icc_right hab))
    · exact csSup_le_csSup hbb ⟨x a, a, ⟨le_rfl, hab⟩, rfl⟩
        (Set.image_mono (Set.Icc_subset_Icc_left ha))

private lemma runMax_continuousOn {x : ℝ → ℝ} {T : ℝ}
    (hx : ContinuousOn x (Set.Icc 0 T)) :
    ContinuousOn (runMax x) (Set.Icc 0 T) := by
  have huc : UniformContinuousOn x (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hx
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hball⟩ := huc ε hε
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  have hle_diff : ∀ a b : ℝ, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b → dist a b < δ →
      runMax x b - runMax x a < ε := by
    intro a b ha hb hab habd
    have hcomp : IsCompact (x '' Set.Icc a b) :=
      isCompact_Icc.image_of_continuousOn (hx.mono (Set.Icc_subset_Icc ha.1 hb.2))
    obtain ⟨_, ⟨r, hr, rfl⟩, hrmax⟩ :=
      hcomp.exists_isMaxOn ⟨x a, a, ⟨le_rfl, hab⟩, rfl⟩ continuousOn_id
    have hsup : sSup (x '' Set.Icc a b) = x r :=
      le_antisymm (csSup_le ⟨x a, a, ⟨le_rfl, hab⟩, rfl⟩ (fun _ hy => hrmax hy))
        (le_csSup hcomp.bddAbove ⟨r, hr, rfl⟩)
    rw [runMax_eq_max ha.1 hab (hx.mono (Set.Icc_subset_Icc_right hb.2)), hsup]
    rcases le_or_gt (x r) (runMax x a) with hle | hgt
    · rw [max_eq_left hle]; linarith
    · rw [max_eq_right hgt.le]
      have hxa : x a ≤ runMax x a :=
        le_runMax (hx.mono (Set.Icc_subset_Icc_right ha.2)) ⟨ha.1, le_rfl⟩
      have hrd : dist r a < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at habd
        linarith [hr.2]
      have hxr := hball r ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩ a ha hrd
      rw [Real.dist_eq] at hxr
      linarith [le_abs_self (x r - x a)]
  rw [Real.dist_eq]
  rcases le_or_gt s t with hle | hgt
  · have hm := runMax_mono hx hs ht hle
    rw [abs_of_nonpos (sub_nonpos.mpr hm), neg_sub]
    exact hle_diff s t hs ht hle hst
  · have hm := runMax_mono hx ht hs hgt.le
    rw [abs_of_nonneg (sub_nonneg.mpr hm)]
    rw [dist_comm] at hst
    exact hle_diff t s ht hs hgt.le hst

private lemma runMax_hasRightDeriv_lt {x : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T)
    (hx : ContinuousOn x (Set.Icc 0 T)) (hlt : x t < runMax x t) :
    HasDerivWithinAt (runMax x) 0 (Set.Ici t) t := by
  have hev : ∀ᶠ s in nhdsWithin t (Set.Icc 0 T), x s < runMax x t :=
    (hx t ⟨ht.1, ht.2.le⟩).eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set t₁ := min T (t + δ / 2)
  have ht_lt : t < t₁ := lt_min ht.2 (by linarith)
  have hconst : ∀ s ∈ Set.Ico t t₁, runMax x s = runMax x t := by
    intro s hs
    have hs_le : s ≤ T := hs.2.le.trans (min_le_left _ _)
    rw [runMax_eq_max ht.1 hs.1 (hx.mono (Set.Icc_subset_Icc_right hs_le))]
    apply max_eq_left
    refine csSup_le ⟨x t, t, ⟨le_rfl, hs.1⟩, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    have hrd : dist r t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
      have : r ≤ t + δ / 2 := hr.2.trans (hs.2.le.trans (min_le_right _ _))
      linarith
    exact (hball hrd ⟨ht.1.trans hr.1, hr.2.trans hs_le⟩).le
  have heq : runMax x =ᶠ[nhdsWithin t (Set.Ici t)] fun _ => runMax x t := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨t₁ - t, sub_pos.mpr ht_lt, fun s hsd hsi => ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsi)] at hsd
    exact hconst s ⟨hsi, by linarith⟩
  exact (hasDerivWithinAt_const t (Set.Ici t) (runMax x t)).congr_of_eventuallyEq heq rfl

private lemma runMax_hasRightDeriv_eq_neg {x : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T)
    (hx : ContDiff ℝ 1 x) (heq : x t = runMax x t) (hneg : deriv x t < 0) :
    HasDerivWithinAt (runMax x) 0 (Set.Ici t) t := by
  have hd : HasDerivAt x (deriv x t) t := (hx.differentiable one_ne_zero t).hasDerivAt
  have hslope := hd.hasDerivWithinAt (s := Set.Ici t)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hslope
  have hev : ∀ᶠ s in nhdsWithin t (Set.Ici t \ {t}), slope x t s < 0 :=
    hslope.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set t₁ := min T (t + δ / 2)
  have ht_lt : t < t₁ := lt_min ht.2 (by linarith)
  have hconst : ∀ s ∈ Set.Ico t t₁, runMax x s = runMax x t := by
    intro s hs
    have hs_le : s ≤ T := hs.2.le.trans (min_le_left _ _)
    rw [runMax_eq_max ht.1 hs.1 (hx.continuous.continuousOn.mono (Set.Icc_subset_Icc_right hs_le))]
    apply max_eq_left
    refine csSup_le ⟨x t, t, ⟨le_rfl, hs.1⟩, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    rcases eq_or_lt_of_le hr.1 with rfl | htr
    · exact heq.le
    · have hrd : dist r t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htr)]
        have : r ≤ t + δ / 2 := hr.2.trans (hs.2.le.trans (min_le_right _ _))
        linarith
      have hsl := hball hrd ⟨htr.le, htr.ne'⟩
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr htr), zero_mul] at hsl
      linarith
  have heq' : runMax x =ᶠ[nhdsWithin t (Set.Ici t)] fun _ => runMax x t := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨t₁ - t, sub_pos.mpr ht_lt, fun s hsd hsi => ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsi)] at hsd
    exact hconst s ⟨hsi, by linarith⟩
  exact (hasDerivWithinAt_const t (Set.Ici t) (runMax x t)).congr_of_eventuallyEq heq' rfl

private lemma runMax_hasRightDeriv_eq_nonneg {x : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T)
    (hx : ContDiff ℝ 1 x) (heq : x t = runMax x t) (hnn : 0 ≤ deriv x t) :
    HasDerivWithinAt (runMax x) (deriv x t) (Set.Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hd : HasDerivAt x (deriv x t) t := (hx.differentiable one_ne_zero t).hasDerivAt
  have hdx_cont : Continuous (deriv x) := hx.continuous_deriv le_rfl
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hslope_x := (hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Set.Ici t)))
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope_x
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hslope_x ε hε
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuous_iff.mp hdx_cont t ε hε
  refine ⟨min (min δ₁ δ₂) (T - t), lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr ht.2), fun s hs hsd => ?_⟩
  have hts : t < s := lt_of_le_of_ne hs.1 (Ne.symm hs.2)
  have hsd1 : dist s t < δ₁ := lt_of_lt_of_le hsd ((min_le_left _ _).trans (min_le_left _ _))
  have hsd2 : dist s t < δ₂ := lt_of_lt_of_le hsd ((min_le_left _ _).trans (min_le_right _ _))
  have hsT : s ≤ T := by
    have hst' : dist s t < T - t := lt_of_lt_of_le hsd (min_le_right _ _)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)] at hst'
    linarith
  have hlow : deriv x t - ε < slope (runMax x) t s := by
    have h1 := hball₁ hs hsd1
    rw [Real.dist_eq, abs_lt] at h1
    have hxs : x s ≤ runMax x s :=
      le_runMax (hx.continuous.continuousOn.mono (Set.Icc_subset_Icc_right hsT))
        ⟨ht.1.trans hts.le, le_rfl⟩
    have hsl : slope x t s ≤ slope (runMax x) t s := by
      rw [slope_def_field, slope_def_field, heq]
      exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hts).le
    linarith
  have hhigh : slope (runMax x) t s < deriv x t + ε := by
    have hcomp : IsCompact (x '' Set.Icc t s) :=
      isCompact_Icc.image_of_continuousOn hx.continuous.continuousOn
    obtain ⟨_, ⟨r, hr, rfl⟩, hrmax⟩ :=
      hcomp.exists_isMaxOn ⟨x t, t, ⟨le_rfl, hts.le⟩, rfl⟩ continuousOn_id
    have hsup : sSup (x '' Set.Icc t s) = x r :=
      le_antisymm (csSup_le ⟨x t, t, ⟨le_rfl, hts.le⟩, rfl⟩ (fun _ hy => hrmax hy))
        (le_csSup hcomp.bddAbove ⟨r, hr, rfl⟩)
    have hrm_s : runMax x s = x r := by
      rw [runMax_eq_max ht.1 hts.le hx.continuous.continuousOn, hsup, ← heq]
      exact max_eq_right (hrmax ⟨t, ⟨le_rfl, hts.le⟩, rfl⟩)
    rw [slope_def_field, hrm_s, ← heq]
    rcases eq_or_lt_of_le hr.1 with rfl | htr
    · rw [sub_self, zero_div]; linarith
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope x htr
        (hx.continuous.continuousOn)
        (fun z _ => (hx.differentiable one_ne_zero z).differentiableWithinAt)
      have hξd : dist ξ t < δ₂ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)] at hsd2
        linarith [hξ.2, hr.2]
      have hdξ := hball₂ ξ hξd
      rw [Real.dist_eq, abs_lt] at hdξ
      have hxr_sub : x r - x t = deriv x ξ * (r - t) := by
        rw [hξeq]; field_simp [(sub_pos.mpr htr).ne']
      rw [hxr_sub, div_lt_iff₀ (sub_pos.mpr hts)]
      have hpos_up : 0 < deriv x t + ε := by linarith
      have h1 : deriv x ξ * (r - t) < (deriv x t + ε) * (r - t) :=
        mul_lt_mul_of_pos_right (by linarith [hdξ.2]) (sub_pos.mpr htr)
      have h2 : (deriv x t + ε) * (r - t) ≤ (deriv x t + ε) * (s - t) :=
        mul_le_mul_of_nonneg_left (by linarith [hr.2]) hpos_up.le
      linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

-- Helper: C¹ Euler-Lagrange solution on [x₀, x₁]
private structure ELSolution (x₀ x₁ : ℝ) where
  y : ℝ → ℝ
  y' : ℝ → ℝ
  hy_cont : ContinuousOn y (Set.Icc x₀ x₁)
  hy'_cont : ContinuousOn y' (Set.Icc x₀ x₁)
  hy_deriv : ∀ x ∈ Set.Icc x₀ x₁, HasDerivWithinAt y (y' x) (Set.Icc x₀ x₁) x
  hb_deriv : ∀ x ∈ Set.Icc x₀ x₁,
    HasDerivWithinAt (fun s => Lp (y s) (y' s)) (Ly (y x) (y' x)) (Set.Icc x₀ x₁) x

private noncomputable def elLength {x₀ x₁ : ℝ} (sol : ELSolution x₀ x₁) : ℝ :=
  ∫ s in x₀..x₁, L (sol.y s) (sol.y' s)

private noncomputable def elPsi {x₀ x₁ : ℝ} (sol : ELSolution x₀ x₁) (x y : ℝ) : ℝ :=
  (∫ s in x₀..x, L (sol.y s) (sol.y' s)) + Lp (sol.y x) (sol.y' x) * (y - sol.y x)

private lemma integral_hasDerivWithinAt_Icc {g : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (fun z => ∫ s in a..z, g s) (g x) (Set.Icc a b) x := by
  let clamp : ℝ → ℝ := fun s => max a (min b s)
  have hclamp_mem : ∀ s, clamp s ∈ Set.Icc a b := fun s =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc a b, clamp s = s := fun s hs => by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  let gExt : ℝ → ℝ := fun s => g (clamp s)
  have hgExt_cont : Continuous gExt :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hd : HasDerivWithinAt (fun z => ∫ s in a..z, gExt s) (gExt x) (Set.Icc a b) x :=
    (intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable a x)
      (hgExt_cont.stronglyMeasurableAtFilter _ _) hgExt_cont.continuousAt).hasDerivWithinAt
  have heq : Set.EqOn (fun z => ∫ s in a..z, gExt s) (fun z => ∫ s in a..z, g s) (Set.Icc a b) := by
    intro z hz
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hz.1] at hs
    exact congrArg g (hclamp_eq s ⟨hs.1, hs.2.trans hz.2⟩)
  simpa [gExt, hclamp_eq x hx] using hd.congr heq.symm (heq hx).symm

private lemma elPsi_cont {x₀ x₁ : ℝ} (hx : x₀ < x₁) (sol : ELSolution x₀ x₁) :
    ContinuousOn (fun p : ℝ × ℝ => elPsi sol p.1 p.2) (Set.Icc x₀ x₁ ×ˢ Set.univ) := by
  have hL_cont : ContinuousOn (fun s => L (sol.y s) (sol.y' s)) (Set.Icc x₀ x₁) := by
    have hpoly : ContinuousOn (fun s => (u (sol.y s)) ^ 4 + (sol.y' s) ^ 4) (Set.Icc x₀ x₁) :=
      ((continuousOn_const.add (sol.hy_cont.pow 2)).pow 4).add (sol.hy'_cont.pow 4)
    exact hpoly.rpow_const (fun _ _ => Or.inr (by norm_num))
  have hint_cont : ContinuousOn (fun x => ∫ s in x₀..x, L (sol.y s) (sol.y' s)) (Set.Icc x₀ x₁) :=
    fun x hx_mem => (integral_hasDerivWithinAt_Icc hx.le hL_cont hx_mem).continuousWithinAt
  have hb_cont : ContinuousOn (fun x => Lp (sol.y x) (sol.y' x)) (Set.Icc x₀ x₁) := by
    exact (sol.hy'_cont.pow 3).div (hL_cont.pow 3) (fun s _ => (pow_pos (L_pos _ _) 3).ne')
  have h1 : ContinuousOn (fun p : ℝ × ℝ => ∫ s in x₀..p.1, L (sol.y s) (sol.y' s))
      (Set.Icc x₀ x₁ ×ˢ Set.univ) :=
    hint_cont.comp continuousOn_fst (fun p hp => hp.1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => Lp (sol.y p.1) (sol.y' p.1) * (p.2 - sol.y p.1))
      (Set.Icc x₀ x₁ ×ˢ Set.univ) :=
    (hb_cont.comp continuousOn_fst (fun p hp => hp.1)).mul
      (continuousOn_snd.sub (sol.hy_cont.comp continuousOn_fst (fun p hp => hp.1)))
  exact h1.add h2

private lemma el_L_cont {x₀ x₁ : ℝ} (sol : ELSolution x₀ x₁) :
    ContinuousOn (fun s => L (sol.y s) (sol.y' s)) (Set.Icc x₀ x₁) := by
  have hpoly : ContinuousOn (fun s => (u (sol.y s)) ^ 4 + (sol.y' s) ^ 4) (Set.Icc x₀ x₁) :=
    ((continuousOn_const.add (sol.hy_cont.pow 2)).pow 4).add (sol.hy'_cont.pow 4)
  exact hpoly.rpow_const (fun _ _ => Or.inr (by norm_num))

private noncomputable def elCalibH {x₀ x₁ : ℝ} (sol : ELSolution x₀ x₁)
    (η : ℝ → Fin 2 → ℝ) (s : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..s, F2 (η r) (deriv η r)) - elPsi sol (runMax (fun r => η r 0) s) (η s 1)

private lemma F2_curve_continuous {η : ℝ → Fin 2 → ℝ} (hη : ContDiff ℝ 1 η) :
    Continuous (fun r => F2 (η r) (deriv η r)) := by
  have h0 : Continuous (fun r => deriv η r 0) :=
    (continuous_apply 0).comp (hη.continuous_deriv le_rfl)
  have h1 : Continuous (fun r => deriv η r 1) :=
    (continuous_apply 1).comp (hη.continuous_deriv le_rfl)
  have hy : Continuous (fun r => η r 1) := (continuous_apply 1).comp hη.continuous
  have hpoly : Continuous (fun r => (u (η r 1) * deriv η r 0) ^ 4 + (deriv η r 1) ^ 4) :=
    (((continuous_const.add (hy.pow 2)).mul h0).pow 4).add (h1.pow 4)
  exact hpoly.rpow_const (fun _ => Or.inr (by norm_num))

private lemma el_h_hasRightDeriv {x₀ x₁ t₁ t : ℝ} (hx : x₀ < x₁)
    (sol : ELSolution x₀ x₁) (η : ℝ → Fin 2 → ℝ) (hη : ContDiff ℝ 1 η)
    (ht : t ∈ Set.Ico (0 : ℝ) t₁)
    (hM_in : ∀ s ∈ Set.Icc (0 : ℝ) t₁, runMax (fun r => η r 0) s ∈ Set.Icc x₀ x₁) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivWithinAt (elCalibH sol η) d (Set.Ici t) t ∧
      (d = 0 →
        (F2 (η t) (deriv η t) = 0) ∨
        (η t 0 = runMax (fun r => η r 0) t ∧ 0 < deriv (fun r => η r 0) t ∧
          η t 1 = sol.y (η t 0) ∧
          deriv (fun r => η r 1) t = sol.y' (η t 0) * deriv (fun r => η r 0) t)) := by
  let fx : ℝ → ℝ := fun r => η r 0
  let fy : ℝ → ℝ := fun r => η r 1
  have hfx : ContDiff ℝ 1 fx := (contDiff_apply ℝ ℝ (0 : Fin 2)).comp hη
  have hfy : ContDiff ℝ 1 fy := (contDiff_apply ℝ ℝ (1 : Fin 2)).comp hη
  have hderiv_fx : deriv fx t = deriv η t 0 :=
    (hasDerivAt_pi.mp (hη.differentiable one_ne_zero t).hasDerivAt 0).deriv
  have hderiv_fy : deriv fy t = deriv η t 1 :=
    (hasDerivAt_pi.mp (hη.differentiable one_ne_zero t).hasDerivAt 1).deriv
  have hF_cont : Continuous (fun r => F2 (η r) (deriv η r)) := F2_curve_continuous hη
  have hL_cont : ContinuousOn (fun s => L (sol.y s) (sol.y' s)) (Set.Icc x₀ x₁) := el_L_cont sol
  have hI_deriv : HasDerivWithinAt (fun s => ∫ r in (0 : ℝ)..s, F2 (η r) (deriv η r))
      (F2 (η t) (deriv η t)) (Set.Ici t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 t)
      (hF_cont.stronglyMeasurableAtFilter _ _) hF_cont.continuousAt).hasDerivWithinAt
  have hfy_deriv : HasDerivWithinAt fy (deriv fy t) (Set.Ici t) t :=
    (hfy.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt
  have hMt : runMax fx t ∈ Set.Icc x₀ x₁ := hM_in t ⟨ht.1, ht.2.le⟩
  have hM_evt : ∀ᶠ s in nhdsWithin t (Set.Ici t), runMax fx s ∈ Set.Icc x₀ x₁ := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨t₁ - t, sub_pos.mpr ht.2, fun s hsd hsi => ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsi)] at hsd
    exact hM_in s ⟨ht.1.trans hsi, by linarith⟩
  have hMt_FTC : HasDerivWithinAt (fun x => ∫ s in x₀..x, L (sol.y s) (sol.y' s))
      (L (sol.y (runMax fx t)) (sol.y' (runMax fx t))) (Set.Icc x₀ x₁) (runMax fx t) :=
    integral_hasDerivWithinAt_Icc hx.le hL_cont hMt
  have hM_rd : ∃ m' : ℝ,
      ((m' = 0 ∧ (fx t < runMax fx t ∨ deriv fx t ≤ 0)) ∨
        (m' = deriv fx t ∧ fx t = runMax fx t ∧ 0 < deriv fx t)) ∧
      HasDerivWithinAt (runMax fx) m' (Set.Ici t) t := by
    rcases lt_or_eq_of_le (le_runMax hfx.continuous.continuousOn ⟨ht.1, le_rfl⟩) with hlt | heq
    · exact ⟨0, Or.inl ⟨rfl, Or.inl hlt⟩,
        runMax_hasRightDeriv_lt ht hfx.continuous.continuousOn hlt⟩
    · rcases lt_trichotomy (deriv fx t) 0 with hneg | hz | hpos
      · exact ⟨0, Or.inl ⟨rfl, Or.inr hneg.le⟩, runMax_hasRightDeriv_eq_neg ht hfx heq hneg⟩
      · exact ⟨0, Or.inl ⟨rfl, Or.inr hz.le⟩, by
          simpa [hz] using runMax_hasRightDeriv_eq_nonneg ht hfx heq hz.symm.le⟩
      · exact ⟨deriv fx t, Or.inr ⟨rfl, heq, hpos⟩,
          runMax_hasRightDeriv_eq_nonneg ht hfx heq hpos.le⟩
  obtain ⟨m', hm'_cases, hm'_d⟩ := hM_rd
  have hset : Set.Ico t t₁ =ᶠ[nhds t] Set.Ici t := by
    filter_upwards [Iio_mem_nhds ht.2] with s hs
    exact propext ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
  have hm'_d' : HasDerivWithinAt (runMax fx) m' (Set.Ico t t₁) t := hm'_d.congr_set hset.symm
  have hmaps : Set.MapsTo (runMax fx) (Set.Ico t t₁) (Set.Icc x₀ x₁) :=
    fun s hs => hM_in s ⟨ht.1.trans hs.1, hs.2.le⟩
  have hPsi_d1 : HasDerivWithinAt (fun s => ∫ r in x₀..runMax fx s, L (sol.y r) (sol.y' r))
      (L (sol.y (runMax fx t)) (sol.y' (runMax fx t)) * m') (Set.Ici t) t :=
    (HasDerivWithinAt.comp t hMt_FTC hm'_d' hmaps).congr_set hset
  have hb_comp : HasDerivWithinAt (fun s => Lp (sol.y (runMax fx s)) (sol.y' (runMax fx s)))
      (Ly (sol.y (runMax fx t)) (sol.y' (runMax fx t)) * m') (Set.Ici t) t :=
    (HasDerivWithinAt.comp t (sol.hb_deriv (runMax fx t) hMt) hm'_d' hmaps).congr_set hset
  have hy_comp : HasDerivWithinAt (fun s => sol.y (runMax fx s))
      (sol.y' (runMax fx t) * m') (Set.Ici t) t :=
    (HasDerivWithinAt.comp t (sol.hy_deriv (runMax fx t) hMt) hm'_d' hmaps).congr_set hset
  let psi' : ℝ :=
    L (sol.y (runMax fx t)) (sol.y' (runMax fx t)) * m' +
      (Ly (sol.y (runMax fx t)) (sol.y' (runMax fx t)) * m' * (fy t - sol.y (runMax fx t)) +
        Lp (sol.y (runMax fx t)) (sol.y' (runMax fx t)) * (deriv fy t - sol.y' (runMax fx t) * m'))
  have hPsi_d : HasDerivWithinAt (fun s => elPsi sol (runMax fx s) (fy s)) psi' (Set.Ici t) t := by
    have hmul := hb_comp.mul (hfy_deriv.sub hy_comp)
    have hadd := hPsi_d1.add hmul
    exact hadd.congr_deriv (by dsimp [psi'])
  have hh_deriv : HasDerivWithinAt (elCalibH sol η) (F2 (η t) (deriv η t) - psi') (Set.Ici t) t :=
    hI_deriv.sub hPsi_d
  have hh_nn : 0 ≤ F2 (η t) (deriv η t) - psi' := by
    rcases hm'_cases with ⟨rfl, _⟩ | ⟨rfl, hMeq, hpos⟩
    · dsimp [psi']
      simp only [mul_zero, zero_mul, sub_zero, zero_add]
      have hlt1 := (abs_Lp_lt_one (sol.y (runMax fx t)) (sol.y' (runMax fx t))).le
      have h1 : Lp (sol.y (runMax fx t)) (sol.y' (runMax fx t)) * deriv fy t ≤ |deriv fy t| := by
        have hle := le_abs_self (Lp (sol.y (runMax fx t)) (sol.y' (runMax fx t)) * deriv fy t)
        rw [abs_mul] at hle
        nlinarith only [hlt1, hle, abs_nonneg (deriv fy t)]
      have h2 : |deriv fy t| ≤ F2 (η t) (deriv η t) := by
        rw [hderiv_fy]; exact abs_le_l4_right _ _
      linarith only [h1, h2]
    · have hF_eq : F2 (η t) (deriv η t) = deriv fx t * L (fy t) (deriv fy t / deriv fx t) := by
        dsimp [F2, L, l4, fy]
        rw [← hderiv_fx, ← hderiv_fy]
        have hrew :
            (u (η t 1) * deriv fx t) ^ 4 + (deriv fy t) ^ 4 =
              (deriv fx t) ^ 4 * ((u (η t 1)) ^ 4 + (deriv fy t / deriv fx t) ^ 4) := by
          field_simp [hpos.ne']
        rw [hrew, Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        norm_num
      dsimp [psi']
      rw [hF_eq, ← hMeq]
      have hcvx := L_convex_le (fy t) (deriv fy t / deriv fx t) (sol.y (fx t)) (sol.y' (fx t))
      have hmul := mul_le_mul_of_nonneg_left hcvx hpos.le
      have hsimp :
          deriv fx t *
              (L (sol.y (fx t)) (sol.y' (fx t)) +
                Ly (sol.y (fx t)) (sol.y' (fx t)) * (fy t - sol.y (fx t)) +
                Lp (sol.y (fx t)) (sol.y' (fx t)) * (deriv fy t / deriv fx t - sol.y' (fx t))) =
          L (sol.y (fx t)) (sol.y' (fx t)) * deriv fx t +
            (Ly (sol.y (fx t)) (sol.y' (fx t)) * deriv fx t * (fy t - sol.y (fx t)) +
              Lp (sol.y (fx t)) (sol.y' (fx t)) * (deriv fy t - sol.y' (fx t) * deriv fx t)) := by
        field_simp [hpos.ne']; ring
      linarith only [hmul, hsimp]
  have hh_zero : F2 (η t) (deriv η t) - psi' = 0 →
      (F2 (η t) (deriv η t) = 0) ∨
      (fx t = runMax fx t ∧ 0 < deriv fx t ∧
        fy t = sol.y (fx t) ∧ deriv fy t = sol.y' (fx t) * deriv fx t) := by
    intro hd0
    rcases hm'_cases with ⟨rfl, _⟩ | ⟨rfl, hMeq, hpos⟩
    · left
      dsimp [psi'] at hd0
      simp only [mul_zero, zero_mul, sub_zero, zero_add] at hd0
      have hlt1 := abs_Lp_lt_one (sol.y (runMax fx t)) (sol.y' (runMax fx t))
      have h2 : |deriv fy t| ≤ F2 (η t) (deriv η t) := by
        rw [hderiv_fy]; exact abs_le_l4_right _ _
      by_cases hdy : deriv fy t = 0
      · rw [hdy, mul_zero, sub_zero] at hd0; exact hd0
      · exfalso
        have hpos_dy : 0 < |deriv fy t| := abs_pos.mpr hdy
        have hle := le_abs_self (Lp (sol.y (runMax fx t)) (sol.y' (runMax fx t)) * deriv fy t)
        rw [abs_mul] at hle
        have hlt_mul :
            |Lp (sol.y (runMax fx t)) (sol.y' (runMax fx t))| * |deriv fy t| < |deriv fy t| :=
          by nlinarith only [hlt1, hpos_dy]
        linarith only [hd0, hle, hlt_mul, h2]
    · right
      refine ⟨hMeq, hpos, ?_⟩
      have hF_eq : F2 (η t) (deriv η t) = deriv fx t * L (fy t) (deriv fy t / deriv fx t) := by
        dsimp [F2, L, l4, fy]
        rw [← hderiv_fx, ← hderiv_fy]
        have hrew :
            (u (η t 1) * deriv fx t) ^ 4 + (deriv fy t) ^ 4 =
              (deriv fx t) ^ 4 * ((u (η t 1)) ^ 4 + (deriv fy t / deriv fx t) ^ 4) := by
          field_simp [hpos.ne']
        rw [hrew, Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        norm_num
      dsimp [psi'] at hd0
      rw [hF_eq, ← hMeq] at hd0
      have hsimp :
          deriv fx t *
              (L (sol.y (fx t)) (sol.y' (fx t)) +
                Ly (sol.y (fx t)) (sol.y' (fx t)) * (fy t - sol.y (fx t)) +
                Lp (sol.y (fx t)) (sol.y' (fx t)) * (deriv fy t / deriv fx t - sol.y' (fx t))) =
          L (sol.y (fx t)) (sol.y' (fx t)) * deriv fx t +
            (Ly (sol.y (fx t)) (sol.y' (fx t)) * deriv fx t * (fy t - sol.y (fx t)) +
              Lp (sol.y (fx t)) (sol.y' (fx t)) * (deriv fy t - sol.y' (fx t) * deriv fx t)) := by
        field_simp [hpos.ne']; ring
      have hcvx_eq :
          L (sol.y (fx t)) (sol.y' (fx t)) +
            Ly (sol.y (fx t)) (sol.y' (fx t)) * (fy t - sol.y (fx t)) +
            Lp (sol.y (fx t)) (sol.y' (fx t)) * (deriv fy t / deriv fx t - sol.y' (fx t)) =
          L (fy t) (deriv fy t / deriv fx t) := by
        have hmul0 : deriv fx t *
            (L (fy t) (deriv fy t / deriv fx t) -
              (L (sol.y (fx t)) (sol.y' (fx t)) +
                Ly (sol.y (fx t)) (sol.y' (fx t)) * (fy t - sol.y (fx t)) +
                Lp (sol.y (fx t)) (sol.y' (fx t)) *
                  (deriv fy t / deriv fx t - sol.y' (fx t)))) = 0 := by
          linarith only [hd0, hsimp]
        rcases mul_eq_zero.mp hmul0 with hz | hz
        · linarith only [hpos, hz]
        · linarith only [hz]
      obtain ⟨hy_eq, hp_eq⟩ :=
        (L_convex_eq_iff (fy t) (deriv fy t / deriv fx t) (sol.y (fx t)) (sol.y' (fx t))).mp
          hcvx_eq
      refine ⟨hy_eq, ?_⟩
      rw [div_eq_iff hpos.ne'] at hp_eq
      exact hp_eq
  exact ⟨F2 (η t) (deriv η t) - psi', hh_nn, hh_deriv, hh_zero⟩

-- Calibration inequality for any C¹ curve η on [0, T] from (x₀, sol.y x₀) to (x₁, sol.y x₁)
private lemma el_calibration {x₀ x₁ T : ℝ} (hx : x₀ < x₁) (hT : 0 < T)
    (sol : ELSolution x₀ x₁) (η : ℝ → Fin 2 → ℝ) (hη : ContDiff ℝ 1 η)
    (hη0 : η 0 = ![x₀, sol.y x₀]) (hηT : η T = ![x₁, sol.y x₁]) :
    elLength sol ≤ curveLength F2 T η := by
  let fx : ℝ → ℝ := fun t => η t 0
  let fy : ℝ → ℝ := fun t => η t 1
  have hfx : ContDiff ℝ 1 fx := (contDiff_apply ℝ ℝ (0 : Fin 2)).comp hη
  have hfy : ContDiff ℝ 1 fy := (contDiff_apply ℝ ℝ (1 : Fin 2)).comp hη
  have hfx0 : fx 0 = x₀ := by simp [fx, hη0]
  have hfy0 : fy 0 = sol.y x₀ := by simp [fy, hη0]
  have hfxT : fx T = x₁ := by simp [fx, hηT]
  have hfyT : fy T = sol.y x₁ := by simp [fy, hηT]
  have hderiv_fy : ∀ t, deriv fy t = deriv η t 1 := fun t =>
    (hasDerivAt_pi.mp (hη.differentiable one_ne_zero t).hasDerivAt 1).deriv
  let hitSet : Set ℝ := {t ∈ Set.Icc (0 : ℝ) T | fx t = x₁}
  have hT_hit : T ∈ hitSet := ⟨⟨hT.le, le_rfl⟩, hfxT⟩
  set t₁ := sInf hitSet
  have ht₁_mem : t₁ ∈ hitSet :=
    (isClosed_Icc.inter (isClosed_eq hfx.continuous continuous_const)).csInf_mem
      ⟨T, hT_hit⟩ ⟨0, fun _ ht => ht.1.1⟩
  have ht₁_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁_mem.1.1 with h0 | hp
    · exfalso; have := ht₁_mem.2; rw [← h0, hfx0] at this; linarith
    · exact hp
  have ht₁_le_T : t₁ ≤ T := ht₁_mem.1.2
  have hfx_le_x₁ : ∀ t ∈ Set.Icc (0 : ℝ) t₁, fx t ≤ x₁ := by
    intro t ht
    by_contra hgt
    push Not at hgt
    have hlt_t₁ : t < t₁ := lt_of_le_of_ne ht.2 (fun hEq => by subst hEq; linarith [ht₁_mem.2])
    have hivt := intermediate_value_Icc ht.1 hfx.continuous.continuousOn
    obtain ⟨s, hs, hfs⟩ := hivt ⟨by linarith [hfx0], hgt.le⟩
    have hs_hit : s ∈ hitSet := ⟨⟨hs.1, hs.2.trans (ht.2.trans ht₁_le_T)⟩, hfs⟩
    have : t₁ ≤ s := csInf_le ⟨0, fun _ hz => hz.1.1⟩ hs_hit
    linarith [hs.2]
  have hM_in : ∀ t ∈ Set.Icc (0 : ℝ) t₁, runMax fx t ∈ Set.Icc x₀ x₁ := by
    intro t ht
    refine ⟨?_, runMax_le_of_le ht.1 (fun s hs => hfx_le_x₁ s ⟨hs.1, hs.2.trans ht.2⟩)⟩
    rw [← hfx0]
    exact le_runMax hfx.continuous.continuousOn ⟨le_rfl, ht.1⟩
  have hF_cont : Continuous (fun t => F2 (η t) (deriv η t)) := F2_curve_continuous hη
  have hh_cont : ContinuousOn (elCalibH sol η) (Set.Icc 0 t₁) := by
    have h1 : Continuous (fun t => ∫ s in (0 : ℝ)..t, F2 (η s) (deriv η s)) :=
      intervalIntegral.continuous_primitive (fun a b => hF_cont.intervalIntegrable a b) 0
    have h2 : ContinuousOn (fun t => elPsi sol (runMax fx t) (fy t)) (Set.Icc 0 t₁) :=
      (elPsi_cont hx sol).comp
        ((runMax_continuousOn hfx.continuous.continuousOn).prodMk hfy.continuous.continuousOn)
        (fun t ht => ⟨hM_in t ht, trivial⟩)
    exact h1.continuousOn.sub h2
  have hh_rderiv : ∀ t ∈ Set.Ico (0 : ℝ) t₁,
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivWithinAt (elCalibH sol η) d (Set.Ici t) t := fun t ht => by
    obtain ⟨d, hdnn, hdd, _⟩ := el_h_hasRightDeriv hx sol η hη ht hM_in
    exact ⟨d, hdnn, hdd⟩
  have hh_mono : elCalibH sol η 0 ≤ elCalibH sol η t₁ :=
    monotone_of_hasRightDeriv_nonneg ht₁_pos.le hh_cont hh_rderiv
  have hh0 : elCalibH sol η 0 = 0 := by simp [elCalibH, elPsi, runMax_zero, hη0]
  have hM_t₁ : runMax fx t₁ = x₁ :=
    le_antisymm (runMax_le_of_le ht₁_pos.le hfx_le_x₁)
      (by rw [← ht₁_mem.2]; exact le_runMax hfx.continuous.continuousOn ⟨ht₁_pos.le, le_rfl⟩)
  have hh_t₁ : elCalibH sol η t₁ = (∫ s in (0 : ℝ)..t₁, F2 (η s) (deriv η s)) -
      (elLength sol + Lp (sol.y x₁) (sol.y' x₁) * (fy t₁ - sol.y x₁)) := by
    dsimp [elCalibH, elPsi, elLength]
    change (∫ r in (0 : ℝ)..t₁, F2 (η r) (deriv η r)) -
        ((∫ s in x₀..runMax fx t₁, L (sol.y s) (sol.y' s)) +
          Lp (sol.y (runMax fx t₁)) (sol.y' (runMax fx t₁)) * (fy t₁ - sol.y (runMax fx t₁))) = _
    rw [hM_t₁]
  have htail : Lp (sol.y x₁) (sol.y' x₁) * (sol.y x₁ - fy t₁) ≤
      ∫ s in t₁..T, F2 (η s) (deriv η s) := by
    have hFTC_y : ∫ s in t₁..T, deriv fy s = fy T - fy t₁ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (hfy.differentiable one_ne_zero s).hasDerivAt)
        ((hfy.continuous_deriv le_rfl).intervalIntegrable t₁ T)
    have hsub_y : sol.y x₁ - fy t₁ = ∫ s in t₁..T, deriv fy s := by rw [hFTC_y, hfyT]
    rw [hsub_y, ← intervalIntegral.integral_const_mul]
    have hInt1 : IntervalIntegrable
        (fun s => Lp (sol.y x₁) (sol.y' x₁) * deriv fy s) MeasureTheory.volume t₁ T :=
      ((hfy.continuous_deriv le_rfl).const_mul (Lp (sol.y x₁) (sol.y' x₁))).intervalIntegrable t₁ T
    have hInt2 : IntervalIntegrable
        (fun s => F2 (η s) (deriv η s)) MeasureTheory.volume t₁ T :=
      hF_cont.intervalIntegrable t₁ T
    have hpt : ∀ s ∈ Set.Icc t₁ T,
        Lp (sol.y x₁) (sol.y' x₁) * deriv fy s ≤ F2 (η s) (deriv η s) := fun s _ => by
      have hlt1 := (abs_Lp_lt_one (sol.y x₁) (sol.y' x₁)).le
      have h1 : Lp (sol.y x₁) (sol.y' x₁) * deriv fy s ≤ |deriv fy s| := by
        have hle := le_abs_self (Lp (sol.y x₁) (sol.y' x₁) * deriv fy s)
        rw [abs_mul] at hle
        nlinarith only [hlt1, hle, abs_nonneg (deriv fy s)]
      have h2 : |deriv fy s| ≤ F2 (η s) (deriv η s) := by
        rw [hderiv_fy s]; exact abs_le_l4_right _ _
      linarith only [h1, h2]
    exact intervalIntegral.integral_mono_on ht₁_le_T hInt1 hInt2 hpt
  have hsplit : curveLength F2 T η =
      (∫ s in (0 : ℝ)..t₁, F2 (η s) (deriv η s)) + (∫ s in t₁..T, F2 (η s) (deriv η s)) := by
    dsimp [curveLength]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable 0 t₁) (hF_cont.intervalIntegrable t₁ T)).symm
  linarith only [hh_mono, hh0, hh_t₁, htail, hsplit]

private lemma elLength_pos {x₀ x₁ : ℝ} (hx : x₀ < x₁) (sol : ELSolution x₀ x₁) :
    0 < elLength sol := by
  have hL_c := el_L_cont sol
  have h1 : ∀ s ∈ Set.Icc x₀ x₁, (1 : ℝ) ≤ L (sol.y s) (sol.y' s) := fun s _ => by
    have hge : u (sol.y s) ≤ L (sol.y s) (sol.y' s) := by
      have := abs_le_l4_left (u (sol.y s)) (sol.y' s)
      rwa [abs_of_pos (u_pos _)] at this
    linarith [u_ge_one (sol.y s)]
  have hmono := intervalIntegral.integral_mono_on hx.le
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (hL_c.intervalIntegrable_of_Icc hx.le) h1
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
  dsimp [elLength]
  linarith

-- Constant-speed minimizing geodesic existence & uniqueness from any ELSolution
private lemma el_geodesic_exists_unique {x₀ x₁ T : ℝ} (hx : x₀ < x₁) (hT : 0 < T)
    (sol : ELSolution x₀ x₁) :
    ∃ γ : ℝ → Fin 2 → ℝ,
      IsMinGeodesic F2 T γ ∧
      γ 0 = ![x₀, sol.y x₀] ∧
      γ T = ![x₁, sol.y x₁] ∧
      deriv γ 0 = ![(elLength sol / T) / L (sol.y x₀) (sol.y' x₀),
        sol.y' x₀ * ((elLength sol / T) / L (sol.y x₀) (sol.y' x₀))] ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) T, γ t 0 ∈ Set.Ioc x₀ x₁ ∧ γ t 1 = sol.y (γ t 0)) ∧
      (∀ η : ℝ → Fin 2 → ℝ, IsMinGeodesic F2 T η →
        η 0 = ![x₀, sol.y x₀] → η T = ![x₁, sol.y x₁] →
        ∀ t ∈ Set.Icc (0 : ℝ) T, η t = γ t) := by
  -- Step 1: Globally C¹ linear extension of sol.y outside [x₀, x₁]
  let yExt : ℝ → ℝ := fun x =>
    if x < x₀ then sol.y x₀ + sol.y' x₀ * (x - x₀)
    else if x ≤ x₁ then sol.y x
    else sol.y x₁ + sol.y' x₁ * (x - x₁)
  let clamp : ℝ → ℝ := fun x => max x₀ (min x₁ x)
  let y'Ext : ℝ → ℝ := fun x => sol.y' (clamp x)
  have hclamp_mem : ∀ x, clamp x ∈ Set.Icc x₀ x₁ := fun x =>
    ⟨le_max_left _ _, max_le hx.le (min_le_left _ _)⟩
  have hclamp_on : ∀ x ∈ Set.Icc x₀ x₁, clamp x = x := fun x hxm => by
    simp [clamp, min_eq_right hxm.2, max_eq_right hxm.1]
  have hclamp_lt : ∀ x, x ≤ x₀ → clamp x = x₀ := fun x hle => by
    simp [clamp, min_eq_right (hle.trans hx.le), max_eq_left hle]
  have hclamp_gt : ∀ x, x₁ ≤ x → clamp x = x₁ := fun x hge => by
    simp [clamp, min_eq_left hge, max_eq_right hx.le]
  have hyExt_on : ∀ x ∈ Set.Icc x₀ x₁, yExt x = sol.y x := fun x hxm => by
    simp [yExt, not_lt.mpr hxm.1, hxm.2]
  have hy'Ext_cont : Continuous y'Ext :=
    sol.hy'_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      hclamp_mem
  have hyExt_deriv : ∀ x : ℝ, HasDerivAt yExt (y'Ext x) x := by
    intro x
    rcases lt_trichotomy x x₀ with hlt0 | hx0_eq | hgt0
    · have hd : HasDerivAt (fun z => sol.y x₀ + sol.y' x₀ * (z - x₀)) (sol.y' x₀) x :=
        ((hasDerivAt_const x (sol.y x₀)).add
          (((hasDerivAt_id x).sub_const x₀).const_mul (sol.y' x₀))).congr_deriv (by ring)
      have hev : yExt =ᶠ[nhds x] fun z => sol.y x₀ + sol.y' x₀ * (z - x₀) := by
        filter_upwards [Iio_mem_nhds hlt0] with z hz
        simp [yExt, show z < x₀ from hz]
      rw [show y'Ext x = sol.y' x₀ by dsimp [y'Ext]; rw [hclamp_lt x hlt0.le]]
      exact hd.congr_of_eventuallyEq hev
    · subst hx0_eq
      have hdL : HasDerivWithinAt yExt (sol.y' x) (Set.Iic x) x := by
        have hd : HasDerivAt (fun z => sol.y x + sol.y' x * (z - x)) (sol.y' x) x :=
          ((hasDerivAt_const x (sol.y x)).add
            (((hasDerivAt_id x).sub_const x).const_mul (sol.y' x))).congr_deriv (by ring)
        refine hd.hasDerivWithinAt.congr (fun z hz => ?_) (by simp [yExt, hx.le])
        rcases lt_or_eq_of_le (show z ≤ x from hz) with hlt | rfl
        · simp [yExt, hlt]
        · simp [yExt, hx.le]
      have hdR : HasDerivWithinAt yExt (sol.y' x) (Set.Icc x x₁) x :=
        (sol.hy_deriv x ⟨le_rfl, hx.le⟩).congr hyExt_on (hyExt_on x ⟨le_rfl, hx.le⟩)
      have hun : Set.Iic x ∪ Set.Icc x x₁ = Set.Iic x₁ := by
        ext z; constructor
        · rintro (h | h); exact h.trans hx.le; exact h.2
        · intro h; rcases le_or_gt z x with hle | hgt; exact Or.inl hle; exact Or.inr ⟨hgt.le, h⟩
      have hdU : HasDerivWithinAt yExt (sol.y' x) (Set.Iic x₁) x := by
        rw [← hun]; exact hdL.union hdR
      rw [show y'Ext x = sol.y' x by dsimp [y'Ext]; rw [hclamp_on x ⟨le_rfl, hx.le⟩]]
      exact hdU.hasDerivAt (Iic_mem_nhds hx)
    · rcases lt_trichotomy x x₁ with hlt1 | hx1_eq | hgt1
      · have hd := (sol.hy_deriv x ⟨hgt0.le, hlt1.le⟩).hasDerivAt (Icc_mem_nhds hgt0 hlt1)
        have hev : yExt =ᶠ[nhds x] sol.y := by
          filter_upwards [Ioo_mem_nhds hgt0 hlt1] with z hz
          exact hyExt_on z ⟨hz.1.le, hz.2.le⟩
        rw [show y'Ext x = sol.y' x by dsimp [y'Ext]; rw [hclamp_on x ⟨hgt0.le, hlt1.le⟩]]
        exact hd.congr_of_eventuallyEq hev
      · subst hx1_eq
        have hdL : HasDerivWithinAt yExt (sol.y' x) (Set.Icc x₀ x) x :=
          (sol.hy_deriv x ⟨hx.le, le_rfl⟩).congr hyExt_on (hyExt_on x ⟨hx.le, le_rfl⟩)
        have hdR : HasDerivWithinAt yExt (sol.y' x) (Set.Ici x) x := by
          have hd : HasDerivAt (fun z => sol.y x + sol.y' x * (z - x)) (sol.y' x) x :=
            ((hasDerivAt_const x (sol.y x)).add
              (((hasDerivAt_id x).sub_const x).const_mul (sol.y' x))).congr_deriv (by ring)
          refine hd.hasDerivWithinAt.congr (fun z hz => ?_) (by simp [yExt, not_lt.mpr hx.le])
          rcases eq_or_lt_of_le (show x ≤ z from hz) with rfl | hgt
          · simp [yExt, not_lt.mpr hx.le]
          · simp [yExt, not_lt.mpr (hx.le.trans (show x ≤ z from hz)), not_le.mpr hgt]
        have hun : Set.Icc x₀ x ∪ Set.Ici x = Set.Ici x₀ := by
          ext z; constructor
          · rintro (h | h); exact h.1; exact hx.le.trans h
          · intro h; rcases le_or_gt z x with hle | hgt; exact Or.inl ⟨h, hle⟩; exact Or.inr hgt.le
        have hdU : HasDerivWithinAt yExt (sol.y' x) (Set.Ici x₀) x := by
          rw [← hun]; exact hdL.union hdR
        rw [show y'Ext x = sol.y' x by dsimp [y'Ext]; rw [hclamp_on x ⟨hx.le, le_rfl⟩]]
        exact hdU.hasDerivAt (Ici_mem_nhds hx)
      · have hd : HasDerivAt (fun z => sol.y x₁ + sol.y' x₁ * (z - x₁)) (sol.y' x₁) x :=
          ((hasDerivAt_const x (sol.y x₁)).add
            (((hasDerivAt_id x).sub_const x₁).const_mul (sol.y' x₁))).congr_deriv (by ring)
        have hev : yExt =ᶠ[nhds x] fun z => sol.y x₁ + sol.y' x₁ * (z - x₁) := by
          filter_upwards [Ioi_mem_nhds hgt1] with z hz
          have hz1 : x₁ < z := hz
          simp [yExt, not_lt.mpr (hx.trans hz1).le, not_le.mpr hz1]
        rw [show y'Ext x = sol.y' x₁ by dsimp [y'Ext]; rw [hclamp_gt x hgt1.le]]
        exact hd.congr_of_eventuallyEq hev
  have hyExt_cont : Continuous yExt := continuous_iff_continuousAt.mpr
    (fun x => (hyExt_deriv x).continuousAt)
  -- Step 2: Global arc-length sExt : ℝ → ℝ and its C¹ inverse xOfS : ℝ → ℝ
  let gExt : ℝ → ℝ := fun r => L (yExt r) (y'Ext r)
  have hgExt_cont : Continuous gExt := by
    have hpoly : Continuous (fun r => (u (yExt r)) ^ 4 + (y'Ext r) ^ 4) :=
      ((continuous_const.add (hyExt_cont.pow 2)).pow 4).add (hy'Ext_cont.pow 4)
    exact hpoly.rpow_const (fun _ => Or.inr (by norm_num))
  have hgExt_ge1 : ∀ r, 1 ≤ gExt r := fun r => by
    have hge : u (yExt r) ≤ L (yExt r) (y'Ext r) := by
      have := abs_le_l4_left (u (yExt r)) (y'Ext r)
      rwa [abs_of_pos (u_pos _)] at this
    linarith [u_ge_one (yExt r)]
  let sExt : ℝ → ℝ := fun x => ∫ r in x₀..x, gExt r
  have hsExt_deriv : ∀ x, HasDerivAt sExt (gExt x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable x₀ x)
      (hgExt_cont.stronglyMeasurableAtFilter _ _) hgExt_cont.continuousAt
  have hsExt_cont : Continuous sExt :=
    intervalIntegral.continuous_primitive (fun a b => hgExt_cont.intervalIntegrable a b) x₀
  have hsExt_diff_ge : ∀ a b, a ≤ b → b - a ≤ sExt b - sExt a := by
    intro a b hab
    have hsplit : sExt b - sExt a = ∫ r in a..b, gExt r := by
      dsimp [sExt]
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hgExt_cont.intervalIntegrable (μ := MeasureTheory.volume) x₀ a)
        (hgExt_cont.intervalIntegrable (μ := MeasureTheory.volume) a b)
      linarith
    rw [hsplit]
    have hmono := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hgExt_cont.intervalIntegrable a b) (fun r _ => hgExt_ge1 r)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hsExt_strict : StrictMono sExt := fun a b hab => by
    have := hsExt_diff_ge a b hab.le; linarith
  have hsExt_x₀ : sExt x₀ = 0 := by simp [sExt]
  have hsExt_x₁ : sExt x₁ = elLength sol := by
    dsimp [sExt, elLength, gExt]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hx.le] at hr
    dsimp only
    rw [hyExt_on r hr]
    dsimp [y'Ext]; rw [hclamp_on r hr]
  have hsExt_surj : Function.Surjective sExt := by
    intro z
    have hlow : sExt (x₀ - |z| - 1) ≤ z := by
      have h := hsExt_diff_ge (x₀ - |z| - 1) x₀ (by linarith [abs_nonneg z])
      rw [hsExt_x₀] at h; linarith [neg_abs_le z]
    have hhigh : z ≤ sExt (x₀ + |z| + 1) := by
      have h := hsExt_diff_ge x₀ (x₀ + |z| + 1) (by linarith [abs_nonneg z])
      rw [hsExt_x₀] at h; linarith [le_abs_self z]
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc
      (by linarith [abs_nonneg z] : x₀ - |z| - 1 ≤ x₀ + |z| + 1)
      hsExt_cont.continuousOn ⟨hlow, hhigh⟩
    exact ⟨y, hy⟩
  let xOfS : ℝ → ℝ := Function.invFun sExt
  have hsx : ∀ s, sExt (xOfS s) = s := fun s => Function.invFun_eq (hsExt_surj s)
  have hxs : ∀ x, xOfS (sExt x) = x := fun x => hsExt_strict.injective (hsx (sExt x))
  have hxOfS_mono : StrictMono xOfS := by
    intro s₁ s₂ hlt
    by_contra hge; push Not at hge
    have := hsExt_strict.monotone hge; rw [hsx, hsx] at this; linarith
  have hxOfS_cont : Continuous xOfS := by
    rw [Metric.continuous_iff]
    intro s₀ ε hε
    set y₀ := xOfS s₀
    have hlow_lt : sExt (y₀ - ε / 2) < s₀ := by rw [← hsx s₀]; exact hsExt_strict (by linarith)
    have hhigh_gt : s₀ < sExt (y₀ + ε / 2) := by rw [← hsx s₀]; exact hsExt_strict (by linarith)
    refine ⟨min (s₀ - sExt (y₀ - ε / 2)) (sExt (y₀ + ε / 2) - s₀),
      lt_min (sub_pos.mpr hlow_lt) (sub_pos.mpr hhigh_gt), fun s hsd => ?_⟩
    rw [Real.dist_eq, abs_lt] at hsd
    have h1 : sExt (y₀ - ε / 2) < s := by
      linarith [hsd.1, min_le_left (s₀ - sExt (y₀ - ε / 2)) (sExt (y₀ + ε / 2) - s₀)]
    have h2 : s < sExt (y₀ + ε / 2) := by
      linarith [hsd.2, min_le_right (s₀ - sExt (y₀ - ε / 2)) (sExt (y₀ + ε / 2) - s₀)]
    have hg1 : y₀ - ε / 2 < xOfS s := by have := hxOfS_mono h1; rwa [hxs] at this
    have hg2 : xOfS s < y₀ + ε / 2 := by have := hxOfS_mono h2; rwa [hxs] at this
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hxOfS_deriv : ∀ s, HasDerivAt xOfS (gExt (xOfS s))⁻¹ s := fun s =>
    HasDerivAt.of_local_left_inverse hxOfS_cont.continuousAt (hsExt_deriv (xOfS s))
      (by linarith [hgExt_ge1 (xOfS s)]) (Filter.Eventually.of_forall hsx)
  -- Step 3: Build constant-speed C¹ geodesic γ on [0, T]
  set c := elLength sol / T
  have hLen_pos : 0 < elLength sol := elLength_pos hx sol
  have hc_pos : 0 < c := div_pos hLen_pos hT
  let xParam : ℝ → ℝ := fun t => xOfS (c * t)
  let γ : ℝ → Fin 2 → ℝ := fun t => ![xParam t, yExt (xParam t)]
  have hxParam_deriv : ∀ t, HasDerivAt xParam (c / gExt (xParam t)) t := fun t => by
    have h1 : HasDerivAt (fun r => c * r) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h2 := (hxOfS_deriv (c * t)).comp t h1
    exact h2.congr_deriv (by ring)
  have hyParam_deriv : ∀ t, HasDerivAt (fun r => yExt (xParam r))
      (y'Ext (xParam t) * (c / gExt (xParam t))) t := fun t =>
    (hyExt_deriv (xParam t)).comp t (hxParam_deriv t)
  have hγ_deriv : ∀ t, HasDerivAt γ
      ![c / gExt (xParam t), y'Ext (xParam t) * (c / gExt (xParam t))] t := fun t => by
    refine hasDerivAt_pi.mpr (fun i => ?_)
    fin_cases i
    · simpa [γ] using hxParam_deriv t
    · simpa [γ] using hyParam_deriv t
  have hxParam_cont : Continuous xParam := hxOfS_cont.comp (continuous_const.mul continuous_id)
  have hxParam_C1 : ContDiff ℝ 1 xParam := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hxParam_deriv t).differentiableAt, ?_⟩
    have heq : deriv xParam = fun t => c / gExt (xParam t) :=
      funext (fun t => (hxParam_deriv t).deriv)
    rw [heq]
    exact continuous_const.div (hgExt_cont.comp hxParam_cont)
      (fun t => (by linarith [hgExt_ge1 (xParam t)] : gExt (xParam t) ≠ 0))
  have hyParam_C1 : ContDiff ℝ 1 (fun r => yExt (xParam r)) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hyParam_deriv t).differentiableAt, ?_⟩
    have heq : deriv (fun r => yExt (xParam r)) =
        fun t => y'Ext (xParam t) * (c / gExt (xParam t)) :=
      funext (fun t => (hyParam_deriv t).deriv)
    rw [heq]
    exact (hy'Ext_cont.comp hxParam_cont).mul
      (continuous_const.div (hgExt_cont.comp hxParam_cont)
        (fun t => (by linarith [hgExt_ge1 (xParam t)] : gExt (xParam t) ≠ 0)))
  have hγ_C1 : ContDiff ℝ 1 γ := by
    refine contDiff_pi.mpr (fun i => ?_)
    fin_cases i
    · simpa [γ] using hxParam_C1
    · simpa [γ] using hyParam_C1
  have hγ0_x : xParam 0 = x₀ := by
    dsimp [xParam]; rw [mul_zero, ← hsExt_x₀, hxs]
  have hγT_x : xParam T = x₁ := by
    dsimp [xParam]
    have hcT : c * T = elLength sol := div_mul_cancel₀ _ hT.ne'
    rw [hcT, ← hsExt_x₁, hxs]
  have hγ0 : γ 0 = ![x₀, sol.y x₀] := by
    ext i; fin_cases i
    · simpa [γ] using hγ0_x
    · simp [γ, hγ0_x, hyExt_on x₀ ⟨le_rfl, hx.le⟩]
  have hγT : γ T = ![x₁, sol.y x₁] := by
    ext i; fin_cases i
    · simpa [γ] using hγT_x
    · simp [γ, hγT_x, hyExt_on x₁ ⟨hx.le, le_rfl⟩]
  have hγ_speed : ∀ t, F2 (γ t) (deriv γ t) = c := fun t => by
    rw [(hγ_deriv t).deriv]
    have hg_pos : 0 < gExt (xParam t) := by linarith [hgExt_ge1 (xParam t)]
    have hr_pos : 0 < c / gExt (xParam t) := div_pos hc_pos hg_pos
    dsimp [F2, l4, γ]
    have hrew :
        (u (yExt (xParam t)) * (c / gExt (xParam t))) ^ 4 +
          (y'Ext (xParam t) * (c / gExt (xParam t))) ^ 4 =
        (c / gExt (xParam t)) ^ 4 * ((u (yExt (xParam t))) ^ 4 + (y'Ext (xParam t)) ^ 4) := by
      ring
    rw [hrew, Real.mul_rpow (by positivity) (by positivity)]
    have h1 : ((c / gExt (xParam t)) ^ 4) ^ ((1 : ℝ) / 4) = c / gExt (xParam t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
    rw [h1]
    change (c / gExt (xParam t)) * gExt (xParam t) = c
    exact div_mul_cancel₀ c hg_pos.ne'
  have hγ_len : curveLength F2 T γ = elLength sol := by
    dsimp [curveLength]
    have hcongr : (∫ t in (0 : ℝ)..T, F2 (γ t) (deriv γ t)) = ∫ _ in (0 : ℝ)..T, c :=
      intervalIntegral.integral_congr (fun t _ => hγ_speed t)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    dsimp [c]; field_simp [hT.ne']
  have hγ_min : IsMinGeodesic F2 T γ := by
    refine ⟨hT, hγ_C1, ⟨c, fun t _ => hγ_speed t⟩, fun η hη hη0 hηT => ?_⟩
    rw [hγ_len]
    exact el_calibration hx hT sol η hη (hη0.trans hγ0) (hηT.trans hγT)
  have hγ_deriv0 : deriv γ 0 = ![c / L (sol.y x₀) (sol.y' x₀),
      sol.y' x₀ * (c / L (sol.y x₀) (sol.y' x₀))] := by
    rw [(hγ_deriv 0).deriv, hγ0_x]
    have hy0' : y'Ext x₀ = sol.y' x₀ := by dsimp [y'Ext]; rw [hclamp_on x₀ ⟨le_rfl, hx.le⟩]
    have hg0 : gExt x₀ = L (sol.y x₀) (sol.y' x₀) := by
      dsimp [gExt]; rw [hyExt_on x₀ ⟨le_rfl, hx.le⟩, hy0']
    rw [hg0, hy0']
  have hγ_interior : ∀ t ∈ Set.Ioc (0 : ℝ) T, γ t 0 ∈ Set.Ioc x₀ x₁ ∧ γ t 1 = sol.y (γ t 0) := by
    intro t ht
    have h0_lt : x₀ < xParam t := by
      rw [← hγ0_x]; exact hxOfS_mono (by nlinarith [ht.1, hc_pos])
    have h_le : xParam t ≤ x₁ := by
      rw [← hγT_x]; exact hxOfS_mono.monotone (by nlinarith [ht.2, hc_pos])
    exact ⟨⟨h0_lt, h_le⟩, by dsimp [γ]; exact hyExt_on (xParam t) ⟨h0_lt.le, h_le⟩⟩
  -- Step 4: Uniqueness of ANY constant-speed minimizing geodesic η on [0, T]
  refine ⟨γ, hγ_min, hγ0, hγT, hγ_deriv0, hγ_interior, ?_⟩
  intro η hη_geo hη0 hηT
  obtain ⟨_, hη_C1, ⟨cη, hcη⟩, hη_min⟩ := hη_geo
  have hη_len : curveLength F2 T η = elLength sol :=
    le_antisymm (by rw [← hγ_len]; exact hη_min γ hγ_C1 (hγ0.trans hη0.symm) (hγT.trans hηT.symm))
      (el_calibration hx hT sol η hη_C1 hη0 hηT)
  have hcη_eq : cη = c := by
    have hlen : curveLength F2 T η = T * cη := by
      dsimp [curveLength]
      have hcongr : (∫ t in (0 : ℝ)..T, F2 (η t) (deriv η t)) = ∫ _ in (0 : ℝ)..T, cη :=
        intervalIntegral.integral_congr
          (fun t ht => by rw [Set.uIcc_of_le hT.le] at ht; exact hcη t ht)
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [hη_len] at hlen
    dsimp [c]; field_simp [hT.ne']; linarith
  -- Repeat first-hitting-time setup on η
  let fx : ℝ → ℝ := fun t => η t 0
  let fy : ℝ → ℝ := fun t => η t 1
  have hfx : ContDiff ℝ 1 fx := (contDiff_apply ℝ ℝ (0 : Fin 2)).comp hη_C1
  have hfy : ContDiff ℝ 1 fy := (contDiff_apply ℝ ℝ (1 : Fin 2)).comp hη_C1
  have hfx0 : fx 0 = x₀ := by simp [fx, hη0]
  have hfy0 : fy 0 = sol.y x₀ := by simp [fy, hη0]
  have hfxT : fx T = x₁ := by simp [fx, hηT]
  have hfyT : fy T = sol.y x₁ := by simp [fy, hηT]
  have hderiv_fx : ∀ t, deriv fx t = deriv η t 0 := fun t =>
    (hasDerivAt_pi.mp (hη_C1.differentiable one_ne_zero t).hasDerivAt 0).deriv
  have hderiv_fy : ∀ t, deriv fy t = deriv η t 1 := fun t =>
    (hasDerivAt_pi.mp (hη_C1.differentiable one_ne_zero t).hasDerivAt 1).deriv
  let hitSet : Set ℝ := {t ∈ Set.Icc (0 : ℝ) T | fx t = x₁}
  set t₁ := sInf hitSet
  have ht₁_mem : t₁ ∈ hitSet :=
    (isClosed_Icc.inter (isClosed_eq hfx.continuous continuous_const)).csInf_mem
      ⟨T, ⟨⟨hT.le, le_rfl⟩, hfxT⟩⟩ ⟨0, fun _ ht => ht.1.1⟩
  have ht₁_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁_mem.1.1 with h0 | hp
    · exfalso; have := ht₁_mem.2; rw [← h0, hfx0] at this; linarith
    · exact hp
  have ht₁_le_T : t₁ ≤ T := ht₁_mem.1.2
  have hfx_le_x₁ : ∀ t ∈ Set.Icc (0 : ℝ) t₁, fx t ≤ x₁ := by
    intro t ht
    by_contra hgt; push Not at hgt
    have hlt_t₁ : t < t₁ := lt_of_le_of_ne ht.2 (fun hEq => by subst hEq; linarith [ht₁_mem.2])
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht.1 hfx.continuous.continuousOn
      ⟨by linarith [hfx0], hgt.le⟩
    have : t₁ ≤ s :=
      csInf_le ⟨0, fun _ hz => hz.1.1⟩ ⟨⟨hs.1, hs.2.trans (ht.2.trans ht₁_le_T)⟩, hfs⟩
    linarith [hs.2]
  have hM_in : ∀ t ∈ Set.Icc (0 : ℝ) t₁, runMax fx t ∈ Set.Icc x₀ x₁ := by
    intro t ht
    refine ⟨?_, runMax_le_of_le ht.1 (fun s hs => hfx_le_x₁ s ⟨hs.1, hs.2.trans ht.2⟩)⟩
    rw [← hfx0]; exact le_runMax hfx.continuous.continuousOn ⟨le_rfl, ht.1⟩
  have hF_cont : Continuous (fun t => F2 (η t) (deriv η t)) := F2_curve_continuous hη_C1
  have hh_cont : ContinuousOn (elCalibH sol η) (Set.Icc 0 t₁) := by
    have h1 : Continuous (fun t => ∫ s in (0 : ℝ)..t, F2 (η s) (deriv η s)) :=
      intervalIntegral.continuous_primitive (fun a b => hF_cont.intervalIntegrable a b) 0
    have h2 : ContinuousOn (fun t => elPsi sol (runMax fx t) (fy t)) (Set.Icc 0 t₁) :=
      (elPsi_cont hx sol).comp
        ((runMax_continuousOn hfx.continuous.continuousOn).prodMk hfy.continuous.continuousOn)
        (fun t ht => ⟨hM_in t ht, trivial⟩)
    exact h1.continuousOn.sub h2
  have hh_rderiv : ∀ t ∈ Set.Ico (0 : ℝ) t₁,
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivWithinAt (elCalibH sol η) d (Set.Ici t) t := fun t ht => by
    obtain ⟨d, hdnn, hdd, _⟩ := el_h_hasRightDeriv hx sol η hη_C1 ht hM_in
    exact ⟨d, hdnn, hdd⟩
  have hh0 : elCalibH sol η 0 = 0 := by simp [elCalibH, elPsi, runMax_zero, hη0]
  have hh_mono : elCalibH sol η 0 ≤ elCalibH sol η t₁ :=
    monotone_of_hasRightDeriv_nonneg ht₁_pos.le hh_cont hh_rderiv
  have hM_t₁ : runMax fx t₁ = x₁ :=
    le_antisymm (runMax_le_of_le ht₁_pos.le hfx_le_x₁)
      (by rw [← ht₁_mem.2]; exact le_runMax hfx.continuous.continuousOn ⟨ht₁_pos.le, le_rfl⟩)
  have hh_t₁ : elCalibH sol η t₁ = (∫ s in (0 : ℝ)..t₁, F2 (η s) (deriv η s)) -
      (elLength sol + Lp (sol.y x₁) (sol.y' x₁) * (fy t₁ - sol.y x₁)) := by
    dsimp [elCalibH, elPsi, elLength]
    change (∫ r in (0 : ℝ)..t₁, F2 (η r) (deriv η r)) -
        ((∫ s in x₀..runMax fx t₁, L (sol.y s) (sol.y' s)) +
          Lp (sol.y (runMax fx t₁)) (sol.y' (runMax fx t₁)) * (fy t₁ - sol.y (runMax fx t₁))) = _
    rw [hM_t₁]
  have htail_diff_pos : ∀ s ∈ Set.Icc t₁ T,
      0 < F2 (η s) (deriv η s) - Lp (sol.y x₁) (sol.y' x₁) * deriv fy s := by
    intro s hs
    have hFs : F2 (η s) (deriv η s) = c := by
      rw [hcη s ⟨ht₁_pos.le.trans hs.1, hs.2⟩, hcη_eq]
    have hlt1 := abs_Lp_lt_one (sol.y x₁) (sol.y' x₁)
    have h2 : |deriv fy s| ≤ F2 (η s) (deriv η s) := by
      rw [hderiv_fy s]; exact abs_le_l4_right _ _
    by_cases hdy : deriv fy s = 0
    · rw [hdy, mul_zero, sub_zero, hFs]; exact hc_pos
    · have hpos_dy : 0 < |deriv fy s| := abs_pos.mpr hdy
      have hle := le_abs_self (Lp (sol.y x₁) (sol.y' x₁) * deriv fy s)
      rw [abs_mul] at hle
      have hlt_mul : |Lp (sol.y x₁) (sol.y' x₁)| * |deriv fy s| < |deriv fy s| := by
        nlinarith only [hlt1, hpos_dy]
      linarith only [hle, hlt_mul, h2]
  have hFTC_y : ∫ s in t₁..T, deriv fy s = fy T - fy t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hfy.differentiable one_ne_zero s).hasDerivAt)
      ((hfy.continuous_deriv le_rfl).intervalIntegrable t₁ T)
  have htail_eq :
      (∫ s in t₁..T, (F2 (η s) (deriv η s) - Lp (sol.y x₁) (sol.y' x₁) * deriv fy s)) =
      (∫ s in t₁..T, F2 (η s) (deriv η s)) - Lp (sol.y x₁) (sol.y' x₁) * (sol.y x₁ - fy t₁) := by
    rw [intervalIntegral.integral_sub (hF_cont.intervalIntegrable t₁ T)
      (((hfy.continuous_deriv le_rfl).const_mul _).intervalIntegrable t₁ T),
      intervalIntegral.integral_const_mul, hFTC_y, hfyT]
  have htail_nn :
      0 ≤ ∫ s in t₁..T, (F2 (η s) (deriv η s) - Lp (sol.y x₁) (sol.y' x₁) * deriv fy s) :=
    intervalIntegral.integral_nonneg ht₁_le_T (fun s hs => (htail_diff_pos s hs).le)
  have hsplit : elLength sol =
      (∫ s in (0 : ℝ)..t₁, F2 (η s) (deriv η s)) + (∫ s in t₁..T, F2 (η s) (deriv η s)) := by
    rw [← hη_len]; dsimp [curveLength]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable 0 t₁) (hF_cont.intervalIntegrable t₁ T)).symm
  have hht₁_eq0 : elCalibH sol η t₁ = 0 := by
    linarith only [hh_mono, hh0, hh_t₁, htail_eq, htail_nn, hsplit]
  have htail_zero :
      ∫ s in t₁..T, (F2 (η s) (deriv η s) - Lp (sol.y x₁) (sol.y' x₁) * deriv fy s) = 0 := by
    linarith only [hh_mono, hh0, hh_t₁, htail_eq, htail_nn, hsplit]
  -- Force t₁ = T
  have ht₁_eq_T : t₁ = T := by
    by_contra hne
    have hlt : t₁ < T := lt_of_le_of_ne ht₁_le_T hne
    have hdiff_c :
        Continuous (fun s => F2 (η s) (deriv η s) - Lp (sol.y x₁) (sol.y' x₁) * deriv fy s) :=
      hF_cont.sub (continuous_const.mul (hfy.continuous_deriv le_rfl))
    have hpos := intervalIntegral.integral_pos hlt hdiff_c.continuousOn
      (fun s hs => (htail_diff_pos s ⟨hs.1.le, hs.2⟩).le)
      ⟨t₁, ⟨le_rfl, hlt.le⟩, htail_diff_pos t₁ ⟨le_rfl, hlt.le⟩⟩
    linarith only [htail_zero, hpos]
  -- Force elCalibH sol η t = 0 on all of [0, t₁], hence d = 0 at every t ∈ [0, t₁)
  have hh_all_eq0 : ∀ t ∈ Set.Ico (0 : ℝ) t₁,
      fx t = runMax fx t ∧ 0 < deriv fx t ∧ fy t = sol.y (fx t) ∧
        deriv fy t = sol.y' (fx t) * deriv fx t := by
    intro t ht
    obtain ⟨d, hdnn, hdd, hdz⟩ := el_h_hasRightDeriv hx sol η hη_C1 ht hM_in
    have hd0 : d = 0 := by
      rcases eq_or_lt_of_le hdnn with h0 | hpos
      · exact h0.symm
      · exfalso
        have hlt := strict_of_hasRightDeriv_pos ht hh_cont hh_rderiv hpos hdd
        linarith only [hh0, hht₁_eq0, hlt]
    rcases hdz hd0 with hF0 | hgood
    · exfalso
      have := hcη t ⟨ht.1, ht.2.le.trans ht₁_le_T⟩
      linarith only [hF0, this, hcη_eq, hc_pos]
    · exact hgood
  -- Compute derivative of sExt (fx t) - c * t = 0 on [0, t₁)
  let diffS : ℝ → ℝ := fun t => sExt (fx t) - c * t
  have hdiffS_cont : ContinuousOn diffS (Set.Icc 0 t₁) :=
    ((hsExt_cont.comp hfx.continuous).sub (continuous_const.mul continuous_id)).continuousOn
  have hdiffS_deriv : ∀ t ∈ Set.Ico (0 : ℝ) t₁, HasDerivAt diffS 0 t := by
    intro t ht
    obtain ⟨hMeq, hdx_pos, hfy_eq, hdy_eq⟩ := hh_all_eq0 t ht
    have hfx_mem : fx t ∈ Set.Icc x₀ x₁ := by rw [hMeq]; exact hM_in t ⟨ht.1, ht.2.le⟩
    have hd1 : HasDerivAt (fun r => sExt (fx r)) (gExt (fx t) * deriv fx t) t :=
      (hsExt_deriv (fx t)).comp t (hfx.differentiable one_ne_zero t).hasDerivAt
    have hd2 : HasDerivAt (fun r => c * r) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hg_mul : gExt (fx t) * deriv fx t = c := by
      have hF_eq : F2 (η t) (deriv η t) = deriv fx t * L (fy t) (deriv fy t / deriv fx t) := by
        dsimp [F2, L, l4, fy]
        rw [← hderiv_fx t, ← hderiv_fy t]
        have hrew :
            (u (η t 1) * deriv fx t) ^ 4 + (deriv fy t) ^ 4 =
              (deriv fx t) ^ 4 * ((u (η t 1)) ^ 4 + (deriv fy t / deriv fx t) ^ 4) := by
          field_simp [hdx_pos.ne']
        rw [hrew, Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdx_pos.le]
        norm_num
      have hp_eq : deriv fy t / deriv fx t = sol.y' (fx t) := by
        rw [hdy_eq, mul_div_cancel_right₀ _ hdx_pos.ne']
      have hg_eq : gExt (fx t) = L (sol.y (fx t)) (sol.y' (fx t)) := by
        dsimp [gExt]; rw [hyExt_on (fx t) hfx_mem]; dsimp [y'Ext]; rw [hclamp_on (fx t) hfx_mem]
      rw [hg_eq, ← hfy_eq, ← hp_eq, mul_comm, ← hF_eq,
        hcη t ⟨ht.1, ht.2.le.trans ht₁_le_T⟩, hcη_eq]
    exact (hd1.sub hd2).congr_deriv (by linarith only [hg_mul])
  have hdiffS_zero : ∀ t ∈ Set.Icc (0 : ℝ) t₁, diffS t = 0 := by
    intro t ht
    have h0 : diffS 0 = 0 := by dsimp [diffS]; rw [hfx0, hsExt_x₀]; ring
    have hle : diffS 0 ≤ diffS t := monotone_of_hasRightDeriv_nonneg ht.1
      (hdiffS_cont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun r hr => ⟨0, le_rfl, (hdiffS_deriv r ⟨hr.1, hr.2.trans_le ht.2⟩).hasDerivWithinAt⟩)
    have hge : -diffS 0 ≤ -diffS t :=
      monotone_of_hasRightDeriv_nonneg (h := fun r => -diffS r) ht.1
        ((hdiffS_cont.mono (Set.Icc_subset_Icc_right ht.2)).neg)
        (fun r hr => ⟨0, le_rfl,
          ((hdiffS_deriv r ⟨hr.1, hr.2.trans_le ht.2⟩).neg.congr_deriv neg_zero).hasDerivWithinAt⟩)
    linarith only [h0, hle, hge]
  intro t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) t₁ := ⟨ht.1, ht₁_eq_T ▸ ht.2⟩
  have hsfx : sExt (fx t) = c * t := by
    have := hdiffS_zero t ht'; dsimp [diffS] at this; linarith
  have hfx_eq : fx t = xParam t := by
    dsimp [xParam]; rw [← hsfx, hxs]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [hηT, hγT]
  · have hlt' : t < t₁ := ht₁_eq_T ▸ hlt
    have hfy_eq : fy t = yExt (xParam t) := by
      obtain ⟨hMeq, _, hfy_s, _⟩ := hh_all_eq0 t ⟨ht.1, hlt'⟩
      have hmem : xParam t ∈ Set.Icc x₀ x₁ := by
        rw [← hfx_eq, hMeq]; exact hM_in t ⟨ht.1, hlt'.le⟩
      rw [hfy_s, hfx_eq, hyExt_on _ hmem]
    ext i; fin_cases i
    · exact hfx_eq
    · exact hfy_eq

-- Vertical case (p 0 = q 0) uniqueness of minimizing geodesic on [0, 1]
private lemma unique_geodesic_vertical (x₀ y₀ y₁ : ℝ) :
    ∃ γ : ℝ → Fin 2 → ℝ,
      IsMinGeodesic F2 1 γ ∧ γ 0 = ![x₀, y₀] ∧ γ 1 = ![x₀, y₁] ∧
      ∀ η : ℝ → Fin 2 → ℝ, IsMinGeodesic F2 1 η →
        η 0 = ![x₀, y₀] → η 1 = ![x₀, y₁] → ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = γ t := by
  let γ : ℝ → Fin 2 → ℝ := fun t => ![x₀, y₀ + (y₁ - y₀) * t]
  have hγ_d : ∀ t, HasDerivAt γ ![0, y₁ - y₀] t := fun t => by
    refine hasDerivAt_pi.mpr (fun i => ?_)
    fin_cases i
    · simpa [γ] using hasDerivAt_const t x₀
    · have h : HasDerivAt (fun r => y₀ + (y₁ - y₀) * r) (y₁ - y₀) t :=
        ((hasDerivAt_const t y₀).add ((hasDerivAt_id t).const_mul (y₁ - y₀))).congr_deriv (by ring)
      simpa [γ] using h
  have hγ_C1 : ContDiff ℝ 1 γ := by
    refine contDiff_pi.mpr (fun i => ?_)
    fin_cases i
    · simpa [γ] using contDiff_const
    · simpa [γ] using contDiff_const.add (contDiff_const.mul contDiff_id)
  have hγ_speed : ∀ t, F2 (γ t) (deriv γ t) = |y₁ - y₀| := fun t => by
    rw [(hγ_d t).deriv]
    dsimp [F2, l4]
    simp only [mul_zero, zero_pow (by norm_num : 4 ≠ 0), zero_add]
    rw [← abs_pow_four (y₁ - y₀), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hγ_len : curveLength F2 1 γ = |y₁ - y₀| := by
    dsimp [curveLength]
    rw [intervalIntegral.integral_congr (fun t _ => hγ_speed t), intervalIntegral.integral_const]
    simp
  have hγ_min : IsMinGeodesic F2 1 γ := by
    refine ⟨by norm_num, hγ_C1, ⟨|y₁ - y₀|, fun t _ => hγ_speed t⟩, fun η hη hη0 hη1 => ?_⟩
    rw [hγ_len]
    let fy : ℝ → ℝ := fun t => η t 1
    have hfy : ContDiff ℝ 1 fy := (contDiff_apply ℝ ℝ (1 : Fin 2)).comp hη
    have hderiv_fy : ∀ t, deriv fy t = deriv η t 1 := fun t =>
      (hasDerivAt_pi.mp (hη.differentiable one_ne_zero t).hasDerivAt 1).deriv
    have hFTC : ∫ t in (0 : ℝ)..1, deriv fy t = y₁ - y₀ := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hfy.differentiable one_ne_zero t).hasDerivAt)
        ((hfy.continuous_deriv le_rfl).intervalIntegrable 0 1)
      have h0 : fy 0 = y₀ := by simp [fy, hη0, γ]
      have h1 : fy 1 = y₁ := by simp [fy, hη1, γ]
      rw [h0, h1] at h; exact h
    have hF_c := F2_curve_continuous hη
    have habs_le : |y₁ - y₀| ≤ ∫ t in (0 : ℝ)..1, |deriv fy t| := by
      rw [← hFTC]
      exact intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := 1) (f := deriv fy) (by norm_num)
    have hmono : (∫ t in (0 : ℝ)..1, |deriv fy t|) ≤ curveLength F2 1 η := by
      dsimp [curveLength]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((hfy.continuous_deriv le_rfl).abs.intervalIntegrable 0 1)
        (hF_c.intervalIntegrable 0 1) (fun t _ => ?_)
      rw [hderiv_fy t]; exact abs_le_l4_right _ _
    linarith
  refine ⟨γ, hγ_min, by ext i; fin_cases i <;> simp [γ], by ext i; fin_cases i <;> simp [γ], ?_⟩
  intro η hη_geo hη0 hη1
  obtain ⟨_, hη_C1, ⟨cη, hcη⟩, hη_min⟩ := hη_geo
  have hη_len : curveLength F2 1 η = |y₁ - y₀| := by
    have h1 := hη_min γ hγ_C1 (by ext i; fin_cases i <;> simp [γ, hη0])
      (by ext i; fin_cases i <;> simp [γ, hη1])
    have h2 := hγ_min.2.2.2 η hη_C1 (by ext i; fin_cases i <;> simp [γ, hη0])
      (by ext i; fin_cases i <;> simp [γ, hη1])
    linarith [hγ_len]
  have hcη_eq : cη = |y₁ - y₀| := by
    have h : curveLength F2 1 η = cη := by
      dsimp [curveLength]
      have hcongr : (∫ t in (0 : ℝ)..1, F2 (η t) (deriv η t)) = ∫ _ in (0 : ℝ)..1, cη :=
        intervalIntegral.integral_congr (fun t ht => by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht; exact hcη t ht)
      rw [hcongr, intervalIntegral.integral_const]
      simp
    linarith
  let fx : ℝ → ℝ := fun t => η t 0
  let fy : ℝ → ℝ := fun t => η t 1
  have hfx : ContDiff ℝ 1 fx := (contDiff_apply ℝ ℝ (0 : Fin 2)).comp hη_C1
  have hfy : ContDiff ℝ 1 fy := (contDiff_apply ℝ ℝ (1 : Fin 2)).comp hη_C1
  have hderiv_fx : ∀ t, deriv fx t = deriv η t 0 := fun t =>
    (hasDerivAt_pi.mp (hη_C1.differentiable one_ne_zero t).hasDerivAt 0).deriv
  have hderiv_fy : ∀ t, deriv fy t = deriv η t 1 := fun t =>
    (hasDerivAt_pi.mp (hη_C1.differentiable one_ne_zero t).hasDerivAt 1).deriv
  have hF_c := F2_curve_continuous hη_C1
  let sgn : ℝ := if y₀ ≤ y₁ then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_mul : sgn * (y₁ - y₀) = |y₁ - y₀| := by
    dsimp [sgn]; split_ifs with h
    · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [neg_one_mul, abs_of_neg (sub_neg.mpr (not_le.mp h))]
  have hFTC_y : ∫ t in (0 : ℝ)..1, deriv fy t = y₁ - y₀ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hfy.differentiable one_ne_zero t).hasDerivAt)
      ((hfy.continuous_deriv le_rfl).intervalIntegrable 0 1)
    have h0 : fy 0 = y₀ := by simp [fy, hη0]
    have h1 : fy 1 = y₁ := by simp [fy, hη1]
    rw [h0, h1] at h; exact h
  have hdiff_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F2 (η t) (deriv η t) - sgn * deriv fy t := by
    intro t _
    have h1 : sgn * deriv fy t ≤ |deriv fy t| := by
      have := le_abs_self (sgn * deriv fy t); rw [abs_mul, hsgn_abs, one_mul] at this; exact this
    have h2 : |deriv fy t| ≤ F2 (η t) (deriv η t) := by rw [hderiv_fy t]; exact abs_le_l4_right _ _
    linarith
  have hdiff_int0 : ∫ t in (0 : ℝ)..1, (F2 (η t) (deriv η t) - sgn * deriv fy t) = 0 := by
    rw [intervalIntegral.integral_sub (hF_c.intervalIntegrable 0 1)
      (((hfy.continuous_deriv le_rfl).const_mul sgn).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, hFTC_y, hsgn_mul]
    change curveLength F2 1 η - |y₁ - y₀| = 0
    linarith
  have hdiff_eq0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, F2 (η t) (deriv η t) = sgn * deriv fy t := by
    intro t ht
    by_contra hne
    have hpos : 0 < F2 (η t) (deriv η t) - sgn * deriv fy t :=
      lt_of_le_of_ne (hdiff_nn t ht) (fun h => hne (by linarith))
    have hc : Continuous (fun r => F2 (η r) (deriv η r) - sgn * deriv fy r) :=
      hF_c.sub (continuous_const.mul (hfy.continuous_deriv le_rfl))
    have hint_pos := intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hc.continuousOn
      (fun r hr => hdiff_nn r ⟨hr.1.le, hr.2⟩) ⟨t, ht, hpos⟩
    linarith
  have hdx0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv fx t = 0 := by
    intro t ht
    have hEq := hdiff_eq0 t ht
    have h4 : (u (fy t) * deriv fx t) ^ 4 + (deriv fy t) ^ 4 = (deriv fy t) ^ 4 := by
      have hF4 : (F2 (η t) (deriv η t)) ^ 4 = (u (fy t) * deriv fx t) ^ 4 + (deriv fy t) ^ 4 := by
        dsimp [F2, fy]; rw [← hderiv_fx t, ← hderiv_fy t]; exact l4_pow_four _ _
      have hs4 : sgn ^ 4 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      rw [← hF4, hEq, mul_pow, hs4, one_mul]
    have hux0 : u (fy t) * deriv fx t = 0 := by
      have h4z : (u (fy t) * deriv fx t) ^ 4 = 0 := by linarith
      have h2z : (u (fy t) * deriv fx t) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((u (fy t) * deriv fx t) ^ 2)]
      nlinarith [sq_nonneg (u (fy t) * deriv fx t)]
    rcases mul_eq_zero.mp hux0 with hu0 | hdx
    · linarith [u_pos (fy t)]
    · exact hdx
  have hdy_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv fy t = y₁ - y₀ := by
    intro t ht
    have hEq := hdiff_eq0 t ht
    rw [hcη t ht, hcη_eq] at hEq
    have hs2 : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have h1 := congrArg (sgn * ·) hEq
    rw [← mul_assoc, hs2, one_mul] at h1
    have h2 : sgn * |y₁ - y₀| = y₁ - y₀ := by
      rw [← hsgn_mul, ← mul_assoc, hs2, one_mul]
    linarith
  intro t ht
  have hfx_t : fx t = x₀ := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => (hfx.differentiable one_ne_zero r).hasDerivAt)
      ((hfx.continuous_deriv le_rfl).intervalIntegrable 0 t)
    have h0 : ∫ r in (0 : ℝ)..t, deriv fx r = 0 := by
      have hcongr : (∫ r in (0 : ℝ)..t, deriv fx r) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
        intervalIntegral.integral_congr (fun r hr => by
          rw [Set.uIcc_of_le ht.1] at hr; exact hdx0 r ⟨hr.1, hr.2.trans ht.2⟩)
      rw [hcongr]; simp
    have hfx0 : fx 0 = x₀ := by simp [fx, hη0]
    linarith
  have hfy_t : fy t = y₀ + (y₁ - y₀) * t := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => (hfy.differentiable one_ne_zero r).hasDerivAt)
      ((hfy.continuous_deriv le_rfl).intervalIntegrable 0 t)
    have h1 : ∫ r in (0 : ℝ)..t, deriv fy r = (y₁ - y₀) * t := by
      have hcongr : (∫ r in (0 : ℝ)..t, deriv fy r) = ∫ _ in (0 : ℝ)..t, (y₁ - y₀) :=
        intervalIntegral.integral_congr (fun r hr => by
          rw [Set.uIcc_of_le ht.1] at hr; exact hdy_eq r ⟨hr.1, hr.2.trans ht.2⟩)
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    have hfy0 : fy 0 = y₀ := by simp [fy, hη0]
    linarith
  ext i; fin_cases i
  · exact hfx_t
  · exact hfy_t

-- Time reversal preserves IsMinGeodesic F2 1
private lemma reverse_isMinGeodesic {γ : ℝ → Fin 2 → ℝ} (hγ : IsMinGeodesic F2 1 γ) :
    IsMinGeodesic F2 1 (fun t => γ (1 - t)) := by
  have hrev_F : ∀ (η : ℝ → Fin 2 → ℝ) (hη : ContDiff ℝ 1 η),
      curveLength F2 1 (fun t => η (1 - t)) = curveLength F2 1 η := by
    intro η hη
    have hd : ∀ t, deriv (fun s => η (1 - s)) t = -deriv η (1 - t) := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => η (1 - s)) (-deriv η (1 - t)) t :=
        (HasDerivAt.scomp t (hη.differentiable one_ne_zero (1 - t)).hasDerivAt h1).congr_deriv
          (by simp)
      exact h2.deriv
    dsimp [curveLength]
    have hcongr : (∫ t in (0 : ℝ)..1, F2 (η (1 - t)) (deriv (fun s => η (1 - s)) t)) =
        ∫ t in (0 : ℝ)..1, F2 (η (1 - t)) (deriv η (1 - t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [hd t]
      have hneg := isReversibleFinsler_F2.2.2.2.2.1 (η (1 - t)) (-1) (deriv η (1 - t))
      simpa using hneg
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_sub_left (fun t => F2 (η t) (deriv η t)) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    simpa using hsub
  obtain ⟨hT, hγ_C1, ⟨c, hc⟩, hγ_min⟩ := hγ
  have hrev_C1 : ContDiff ℝ 1 (fun t => γ (1 - t)) :=
    hγ_C1.comp (contDiff_const.sub contDiff_id)
  refine ⟨hT, hrev_C1, ⟨c, fun t ht => ?_⟩, fun η hη hη0 hη1 => ?_⟩
  · have hd : deriv (fun s => γ (1 - s)) t = -deriv γ (1 - t) := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => γ (1 - s)) (-deriv γ (1 - t)) t :=
        (HasDerivAt.scomp t (hγ_C1.differentiable one_ne_zero (1 - t)).hasDerivAt h1).congr_deriv
          (by simp)
      exact h2.deriv
    rw [hd]
    have hneg := isReversibleFinsler_F2.2.2.2.2.1 (γ (1 - t)) (-1) (deriv γ (1 - t))
    have : F2 (γ (1 - t)) (-deriv γ (1 - t)) = F2 (γ (1 - t)) (deriv γ (1 - t)) := by
      simpa using hneg
    rw [this]
    exact hc (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [hrev_F γ hγ_C1, ← hrev_F η hη]
    exact hγ_min (fun t => η (1 - t)) (hη.comp (contDiff_const.sub contDiff_id))
      (by simpa using hη1) (by simpa using hη0)


-- Generic MVT endpoint derivative extension: C¹ on (a, b) with continuous f, g on [a, b]
private lemma hasDerivWithinAt_Icc_of_Ioo {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x) :
    ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (g x) (Set.Icc a b) x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hg_a := Metric.continuousWithinAt_iff.mp (hg a ⟨le_rfl, hab.le⟩) ε hε
    obtain ⟨δ, hδ, hball⟩ := hg_a
    refine ⟨δ, hδ, fun s hs hsd => ?_⟩
    have has : a < s := lt_of_le_of_ne hs.1.1 (Ne.symm hs.2)
    have hsb : s ≤ b := hs.1.2
    obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope f has
      (hf.mono (Set.Icc_subset_Icc_right hsb))
      (fun z hz => (hd z ⟨hz.1, hz.2.trans_le hsb⟩).differentiableAt.differentiableWithinAt)
    rw [slope_def_field, ← hξeq, (hd ξ ⟨hξ.1, hξ.2.trans_le hsb⟩).deriv]
    have hξd : dist ξ a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr has)] at hsd
      linarith [hξ.2]
    exact hball ⟨hξ.1.le, hξ.2.le.trans hsb⟩ hξd
  · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
    · subst hxb_eq
      rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hg_b := Metric.continuousWithinAt_iff.mp (hg x ⟨hab.le, le_rfl⟩) ε hε
      obtain ⟨δ, hδ, hball⟩ := hg_b
      refine ⟨δ, hδ, fun s hs hsd => ?_⟩
      have hsb : s < x := lt_of_le_of_ne hs.1.2 hs.2
      have has : a ≤ s := hs.1.1
      obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope f hsb
        (hf.mono (Set.Icc_subset_Icc_left has))
        (fun z hz => (hd z ⟨has.trans_lt hz.1, hz.2⟩).differentiableAt.differentiableWithinAt)
      have hslope_sym : slope f x s = (f x - f s) / (x - s) := by
        rw [slope_def_field]
        have hne : s - x ≠ 0 := sub_ne_zero.mpr hsb.ne
        have hne' : x - s ≠ 0 := sub_ne_zero.mpr hsb.ne'
        field_simp [hne, hne']; ring
      rw [hslope_sym, ← hξeq, (hd ξ ⟨has.trans_lt hξ.1, hξ.2⟩).deriv]
      have hξd : dist ξ x < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2), neg_sub]
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsb), neg_sub] at hsd
        linarith [hξ.1]
      exact hball ⟨has.trans hξ.1.le, hξ.2.le⟩ hξd
    · exact (hd x ⟨hax, hxb⟩).hasDerivWithinAt

-- Continuity of parameter-dependent interval integrals on compact rectangles
private lemma continuousOn_intervalIntegral_param {p₁ p₂ B : ℝ} (_hp : p₁ ≤ p₂) (_hB : 0 ≤ B)
    {b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hb_cont : ContinuousOn b (Set.Icc p₁ p₂))
    (hb_mem : ∀ p ∈ Set.Icc p₁ p₂, b p ∈ Set.Icc (0 : ℝ) B)
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc p₁ p₂ ×ˢ Set.Icc 0 B)) :
    ContinuousOn (fun p => ∫ t in (0 : ℝ)..(b p), f p t) (Set.Icc p₁ p₂) := by
  have hcomp : IsCompact (Set.Icc p₁ p₂ ×ˢ Set.Icc (0 : ℝ) B) := isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hf_cont
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf_cont
  have hMnn : 0 ≤ max M 1 := by positivity
  have hMpos : 0 < max M 1 := by positivity
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hε1 : 0 < ε / (2 * (B + 1)) := div_pos hε (by linarith)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁, huc_ball⟩ := huc (ε / (2 * (B + 1))) hε1
  have hb_c := Metric.continuousWithinAt_iff.mp (hb_cont p₀ hp₀) (ε / (2 * max M 1)) (by positivity)
  obtain ⟨δ₂, hδ₂, hb_ball⟩ := hb_c
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hpd => ?_⟩
  have hpd1 : dist p p₀ < δ₁ := lt_of_lt_of_le hpd (min_le_left _ _)
  have hpd2 : dist p p₀ < δ₂ := lt_of_lt_of_le hpd (min_le_right _ _)
  have hf_p : ContinuousOn (f p) (Set.Icc 0 B) :=
    hf_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hp, ht⟩)
  have hf_p₀ : ContinuousOn (f p₀) (Set.Icc 0 B) :=
    hf_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hp₀, ht⟩)
  have hint_p0 : IntervalIntegrable (f p) MeasureTheory.volume 0 (b p₀) :=
    (hf_p.mono (Set.Icc_subset_Icc_right (hb_mem p₀ hp₀).2)).intervalIntegrable_of_Icc
      (hb_mem p₀ hp₀).1
  have hint_p0_p : IntervalIntegrable (f p) MeasureTheory.volume (b p₀) (b p) := by
    apply ContinuousOn.intervalIntegrable
    refine hf_p.mono (fun t ht => ?_)
    exact ⟨(le_min (hb_mem p₀ hp₀).1 (hb_mem p hp).1).trans ht.1,
      ht.2.trans (max_le (hb_mem p₀ hp₀).2 (hb_mem p hp).2)⟩
  have hint_p₀0 : IntervalIntegrable (f p₀) MeasureTheory.volume 0 (b p₀) :=
    (hf_p₀.mono (Set.Icc_subset_Icc_right (hb_mem p₀ hp₀).2)).intervalIntegrable_of_Icc
      (hb_mem p₀ hp₀).1
  have hsplit :
      (∫ t in (0 : ℝ)..(b p), f p t) - (∫ t in (0 : ℝ)..(b p₀), f p₀ t) =
        (∫ t in (0 : ℝ)..(b p₀), (f p t - f p₀ t)) + (∫ t in (b p₀)..(b p), f p t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hint_p0 hint_p0_p
    have h2 := intervalIntegral.integral_sub hint_p0 hint_p₀0
    linarith
  rw [Real.dist_eq, hsplit]
  have hterm1 : |∫ t in (0 : ℝ)..(b p₀), (f p t - f p₀ t)| ≤ (ε / (2 * (B + 1))) * |b p₀ - 0| := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := b p₀)
      (f := fun t => f p t - f p₀ t) (C := ε / (2 * (B + 1))) (fun t ht => by
        rw [Set.uIoc_of_le (hb_mem p₀ hp₀).1] at ht
        have htI : t ∈ Set.Icc (0 : ℝ) B := ⟨ht.1.le, ht.2.trans (hb_mem p₀ hp₀).2⟩
        have hdist : dist (p, t) (p₀, t) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hpd1
        have h := huc_ball (p, t) ⟨hp, htI⟩ (p₀, t) ⟨hp₀, htI⟩ hdist
        rw [Real.dist_eq] at h
        simpa [Real.norm_eq_abs] using h.le)
    simpa [Real.norm_eq_abs] using hnorm
  have hterm1' : |∫ t in (0 : ℝ)..(b p₀), (f p t - f p₀ t)| < ε / 2 := by
    have hb0_abs : |b p₀ - 0| = b p₀ := by rw [sub_zero, abs_of_nonneg (hb_mem p₀ hp₀).1]
    rw [hb0_abs] at hterm1
    have hlt : (ε / (2 * (B + 1))) * b p₀ < (ε / (2 * (B + 1))) * (B + 1) :=
      mul_lt_mul_of_pos_left (by linarith [(hb_mem p₀ hp₀).2]) hε1
    have heq : (ε / (2 * (B + 1))) * (B + 1) = ε / 2 := by
      have hB1 : B + 1 ≠ 0 := by linarith
      field_simp [hB1]
    linarith
  have hterm2 : |∫ t in (b p₀)..(b p), f p t| ≤ max M 1 * |b p - b p₀| := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := b p₀) (b := b p)
      (f := f p) (C := max M 1) (fun t ht => by
        have htI : t ∈ Set.Icc (0 : ℝ) B := by
          have ht' := Set.uIoc_subset_uIcc ht
          exact ⟨(le_min (hb_mem p₀ hp₀).1 (hb_mem p hp).1).trans ht'.1,
            ht'.2.trans (max_le (hb_mem p₀ hp₀).2 (hb_mem p hp).2)⟩
        exact (hM (p, t) ⟨hp, htI⟩).trans (le_max_left _ _))
    simpa [Real.norm_eq_abs] using hnorm
  have hterm2' : |∫ t in (b p₀)..(b p), f p t| < ε / 2 := by
    have hbd := hb_ball hp hpd2
    rw [Real.dist_eq] at hbd
    have hlt : max M 1 * |b p - b p₀| < max M 1 * (ε / (2 * max M 1)) :=
      mul_lt_mul_of_pos_left hbd hMpos
    have heq : max M 1 * (ε / (2 * max M 1)) = ε / 2 := by
      field_simp [hMpos.ne']
    linarith
  have htri := abs_add_le (∫ t in (0 : ℝ)..(b p₀), (f p t - f p₀ t)) (∫ t in (b p₀)..(b p), f p t)
  linarith

-- Global strictly monotone inverse of a continuous strictly increasing function on [a, b]
private lemma inv_on_Icc {a b X₁ : ℝ} (hab : a < b) (hX₁ : 0 < X₁) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hf_mono : StrictMonoOn f (Set.Icc a b))
    (hfa : f a = 0) (hfb : f b = X₁) :
    ∃ g : ℝ → ℝ,
      Continuous g ∧
      g 0 = a ∧ g X₁ = b ∧
      (∀ x ∈ Set.Icc (0 : ℝ) X₁, g x ∈ Set.Icc a b ∧ f (g x) = x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) X₁, g x ∈ Set.Ioo a b) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) X₁, ∀ d : ℝ, d ≠ 0 → HasDerivAt f d (g x) → HasDerivAt g d⁻¹ x) := by
  let fExt : ℝ → ℝ := fun y =>
    if y < a then y - a else if y ≤ b then f y else X₁ + (y - b)
  have hfExt_on : ∀ y ∈ Set.Icc a b, fExt y = f y := fun y hy => by
    simp [fExt, not_lt.mpr hy.1, hy.2]
  have hfExt_cont : Continuous fExt := by
    have h1 : ContinuousOn fExt (Set.Iic a) := by
      have hc : Continuous (fun y : ℝ => y - a) := continuous_id.sub continuous_const
      refine hc.continuousOn.congr (fun y hy => ?_)
      rcases lt_or_eq_of_le (show y ≤ a from hy) with hlt | rfl
      · simp [fExt, hlt]
      · simp [fExt, hab.le, hfa]
    have h2 : ContinuousOn fExt (Set.Icc a b) := hf_cont.congr hfExt_on
    have h3 : ContinuousOn fExt (Set.Ici b) := by
      have hc : Continuous (fun y : ℝ => X₁ + (y - b)) :=
        continuous_const.add (continuous_id.sub continuous_const)
      refine hc.continuousOn.congr (fun y hy => ?_)
      rcases eq_or_lt_of_le (show b ≤ y from hy) with rfl | hgt
      · simp [fExt, not_lt.mpr hab.le, hfb]
      · simp [fExt, not_lt.mpr (hab.le.trans (show b ≤ y from hy)), not_le.mpr hgt]
    have h12 : ContinuousOn fExt (Set.Iic b) := by
      have hun : Set.Iic a ∪ Set.Icc a b = Set.Iic b := by
        ext y; constructor
        · rintro (h | h); exact h.trans hab.le; exact h.2
        · intro h; rcases le_or_gt y a with hle | hgt; exact Or.inl hle; exact Or.inr ⟨hgt.le, h⟩
      rw [← hun]
      exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
    have hall : Set.Iic b ∪ Set.Ici b = Set.univ := Set.Iic_union_Ici
    rw [← continuousOn_univ, ← hall]
    exact h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici
  have hfExt_strict : StrictMono fExt := by
    intro y₁ y₂ hlt
    by_cases h1a : y₁ < a
    · by_cases h2a : y₂ < a
      · simp [fExt, h1a, h2a]; linarith
      · push Not at h2a
        by_cases h2b : y₂ ≤ b
        · simp [fExt, h1a, not_lt.mpr h2a, h2b]
          have h0 : 0 ≤ f y₂ := by
            rcases eq_or_lt_of_le h2a with rfl | h2ag
            · rw [hfa]
            · exact (hfa ▸ hf_mono ⟨le_rfl, hab.le⟩ ⟨h2a, h2b⟩ h2ag).le
          linarith
        · push Not at h2b
          simp [fExt, h1a, not_lt.mpr h2a, not_le.mpr h2b]; linarith
    · push Not at h1a
      by_cases h1b : y₁ ≤ b
      · by_cases h2b : y₂ ≤ b
        · simp [fExt, not_lt.mpr h1a, h1b, not_lt.mpr (h1a.trans hlt.le), h2b]
          exact hf_mono ⟨h1a, h1b⟩ ⟨h1a.trans hlt.le, h2b⟩ hlt
        · push Not at h2b
          simp [fExt, not_lt.mpr h1a, h1b, not_lt.mpr (h1a.trans hlt.le), not_le.mpr h2b]
          have hle : f y₁ ≤ X₁ := by
            rcases eq_or_lt_of_le h1b with rfl | h1bl
            · rw [hfb]
            · exact (hfb ▸ hf_mono ⟨h1a, h1b⟩ ⟨hab.le, le_rfl⟩ h1bl).le
          linarith
      · push Not at h1b
        have h2a : a ≤ y₂ := h1a.trans hlt.le
        have h2b : b < y₂ := h1b.trans hlt
        simp [fExt, not_lt.mpr h1a, not_le.mpr h1b, not_lt.mpr h2a, not_le.mpr h2b]; linarith
  have hfExt_surj : Function.Surjective fExt := by
    intro z
    have hlow : fExt (a - |z| - 1) ≤ z := by
      have hlt : a - |z| - 1 < a := by linarith [abs_nonneg z]
      simp [fExt, hlt]; linarith [neg_abs_le z]
    have hhigh : z ≤ fExt (b + |z| + 1) := by
      have hgt : b < b + |z| + 1 := by linarith [abs_nonneg z]
      have hge : ¬ b + |z| + 1 < a := not_lt.mpr (by linarith [abs_nonneg z])
      simp [fExt, hge, not_le.mpr hgt]; linarith [le_abs_self z]
    have hle_ab : a - |z| - 1 ≤ b + |z| + 1 := by linarith [abs_nonneg z]
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc hle_ab hfExt_cont.continuousOn ⟨hlow, hhigh⟩
    exact ⟨y, hy⟩
  let g : ℝ → ℝ := Function.invFun fExt
  have hfg : ∀ x, fExt (g x) = x := fun x => Function.invFun_eq (hfExt_surj x)
  have hgf : ∀ y, g (fExt y) = y := fun y => hfExt_strict.injective (hfg (fExt y))
  have hg_mono : StrictMono g := by
    intro x₁ x₂ hlt
    by_contra hge
    push Not at hge
    have hle : fExt (g x₂) ≤ fExt (g x₁) := hfExt_strict.monotone hge
    rw [hfg, hfg] at hle
    linarith
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x₀ ε hε
    set y₀ := g x₀
    have hlow_lt : fExt (y₀ - ε / 2) < x₀ := by
      rw [← hfg x₀]; exact hfExt_strict (by linarith)
    have hhigh_gt : x₀ < fExt (y₀ + ε / 2) := by
      rw [← hfg x₀]; exact hfExt_strict (by linarith)
    refine ⟨min (x₀ - fExt (y₀ - ε / 2)) (fExt (y₀ + ε / 2) - x₀),
      lt_min (sub_pos.mpr hlow_lt) (sub_pos.mpr hhigh_gt), fun x hxd => ?_⟩
    rw [Real.dist_eq, abs_lt] at hxd
    have hx_gt : fExt (y₀ - ε / 2) < x := by
      linarith [hxd.1, min_le_left (x₀ - fExt (y₀ - ε / 2)) (fExt (y₀ + ε / 2) - x₀)]
    have hx_lt : x < fExt (y₀ + ε / 2) := by
      linarith [hxd.2, min_le_right (x₀ - fExt (y₀ - ε / 2)) (fExt (y₀ + ε / 2) - x₀)]
    have hg_gt : y₀ - ε / 2 < g x := by
      have := hg_mono hx_gt; rwa [hgf] at this
    have hg_lt : g x < y₀ + ε / 2 := by
      have := hg_mono hx_lt; rwa [hgf] at this
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hg0 : g 0 = a := by
    have : fExt a = 0 := by rw [hfExt_on a ⟨le_rfl, hab.le⟩, hfa]
    rw [← this, hgf]
  have hgX : g X₁ = b := by
    have : fExt b = X₁ := by rw [hfExt_on b ⟨hab.le, le_rfl⟩, hfb]
    rw [← this, hgf]
  refine ⟨g, hg_cont, hg0, hgX, ?_, ?_, ?_⟩
  · intro x hx
    have hmem : g x ∈ Set.Icc a b :=
      ⟨hg0 ▸ hg_mono.monotone hx.1, hgX ▸ hg_mono.monotone hx.2⟩
    exact ⟨hmem, by rw [← hfExt_on _ hmem, hfg x]⟩
  · intro x hx
    exact ⟨hg0 ▸ hg_mono hx.1, hgX ▸ hg_mono hx.2⟩
  · intro x hx d hd hfd
    have hgx : g x ∈ Set.Ioo a b := ⟨hg0 ▸ hg_mono hx.1, hgX ▸ hg_mono hx.2⟩
    have hfExt_d : HasDerivAt fExt d (g x) := by
      have hev : fExt =ᶠ[nhds (g x)] f := by
        filter_upwards [Ioo_mem_nhds hgx.1 hgx.2] with y hy
        exact hfExt_on y ⟨hy.1.le, hy.2.le⟩
      exact hfd.congr_of_eventuallyEq hev
    exact HasDerivAt.of_local_left_inverse hg_cont.continuousAt hfExt_d hd
      (Filter.Eventually.of_forall hfg)

-- ELSolution combinators
private lemma L_neg_p (y p : ℝ) : L y (-p) = L y p := by
  dsimp [L, l4]; ring_nf
private lemma Ly_neg_p (y p : ℝ) : Ly y (-p) = Ly y p := by
  dsimp [Ly]; rw [L_neg_p]
private lemma Lp_neg_p (y p : ℝ) : Lp y (-p) = -Lp y p := by
  dsimp [Lp]; rw [L_neg_p]; ring
private lemma u_neg (y : ℝ) : u (-y) = u y := by dsimp [u]; ring
private lemma L_neg_neg (y p : ℝ) : L (-y) (-p) = L y p := by
  dsimp [L, l4]; rw [u_neg]; ring_nf
private lemma Ly_neg_neg (y p : ℝ) : Ly (-y) (-p) = -Ly y p := by
  dsimp [Ly]; rw [u_neg, L_neg_neg]; ring
private lemma Lp_neg_neg (y p : ℝ) : Lp (-y) (-p) = -Lp y p := by
  dsimp [Lp]; rw [L_neg_neg]; ring

private noncomputable def elZero (x₀ x₁ : ℝ) : ELSolution x₀ x₁ where
  y := fun _ => 0
  y' := fun _ => 0
  hy_cont := continuousOn_const
  hy'_cont := continuousOn_const
  hy_deriv := fun x _ => hasDerivWithinAt_const x _ 0
  hb_deriv := fun x _ => by
    have h0 : Lp 0 0 = 0 := by simp [Lp]
    have h1 : Ly 0 0 = 0 := by simp [Ly]
    simpa [h0, h1] using hasDerivWithinAt_const x (Set.Icc x₀ x₁) (0 : ℝ)

private noncomputable def elShift {a b : ℝ} (c : ℝ) (sol : ELSolution a b) :
    ELSolution (a + c) (b + c) where
  y := fun x => sol.y (x - c)
  y' := fun x => sol.y' (x - c)
  hy_cont := sol.hy_cont.comp
    ((continuous_id.sub continuous_const : Continuous (fun z => z - c)).continuousOn)
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  hy'_cont := sol.hy'_cont.comp
    ((continuous_id.sub continuous_const : Continuous (fun z => z - c)).continuousOn)
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  hy_deriv := fun x hx => by
    have hsub : HasDerivWithinAt (fun z => z - c) 1 (Set.Icc (a + c) (b + c)) x :=
      ((hasDerivAt_id x).sub_const c).hasDerivWithinAt
    have hmem : x - c ∈ Set.Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmaps : Set.MapsTo (fun z => z - c) (Set.Icc (a + c) (b + c)) (Set.Icc a b) :=
      fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hcomp := HasDerivWithinAt.comp x (sol.hy_deriv (x - c) hmem) hsub hmaps
    exact hcomp.congr_deriv (mul_one _)
  hb_deriv := fun x hx => by
    have hsub : HasDerivWithinAt (fun z => z - c) 1 (Set.Icc (a + c) (b + c)) x :=
      ((hasDerivAt_id x).sub_const c).hasDerivWithinAt
    have hmem : x - c ∈ Set.Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmaps : Set.MapsTo (fun z => z - c) (Set.Icc (a + c) (b + c)) (Set.Icc a b) :=
      fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hcomp := HasDerivWithinAt.comp x (sol.hb_deriv (x - c) hmem) hsub hmaps
    exact hcomp.congr_deriv (mul_one _)

private noncomputable def elReflect {a b : ℝ} (sol : ELSolution a b) : ELSolution a b where
  y := fun x => sol.y (a + b - x)
  y' := fun x => -sol.y' (a + b - x)
  hy_cont := sol.hy_cont.comp
    ((continuous_const.sub continuous_id : Continuous (fun z => a + b - z)).continuousOn)
    (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  hy'_cont := (sol.hy'_cont.comp
    ((continuous_const.sub continuous_id : Continuous (fun z => a + b - z)).continuousOn)
    (fun x hx => ⟨by change a ≤ a + b - x; linarith [hx.2],
      by change a + b - x ≤ b; linarith [hx.1]⟩)).neg
  hy_deriv := fun x hx => by
    have hsub : HasDerivWithinAt (fun z => a + b - z) (-1) (Set.Icc a b) x :=
      (((hasDerivAt_const x (a + b)).sub (hasDerivAt_id x)).congr_deriv (by ring)).hasDerivWithinAt
    have hmem : a + b - x ∈ Set.Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hmaps : Set.MapsTo (fun z => a + b - z) (Set.Icc a b) (Set.Icc a b) :=
      fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hcomp := HasDerivWithinAt.comp x (sol.hy_deriv (a + b - x) hmem) hsub hmaps
    exact hcomp.congr_deriv (by ring)
  hb_deriv := fun x hx => by
    have hsub : HasDerivWithinAt (fun z => a + b - z) (-1) (Set.Icc a b) x :=
      (((hasDerivAt_const x (a + b)).sub (hasDerivAt_id x)).congr_deriv (by ring)).hasDerivWithinAt
    have hmem : a + b - x ∈ Set.Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hmaps : Set.MapsTo (fun z => a + b - z) (Set.Icc a b) (Set.Icc a b) :=
      fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hcomp := (HasDerivWithinAt.comp x (sol.hb_deriv (a + b - x) hmem) hsub hmaps).neg
    have hfun : (fun s => Lp (sol.y (a + b - s)) (-sol.y' (a + b - s))) =
        fun s => -Lp (sol.y (a + b - s)) (sol.y' (a + b - s)) := by
      ext s; exact Lp_neg_p _ _
    rw [hfun, Ly_neg_p]
    exact hcomp.congr_deriv (by ring)

private noncomputable def elNegate {a b : ℝ} (sol : ELSolution a b) : ELSolution a b where
  y := fun x => -sol.y x
  y' := fun x => -sol.y' x
  hy_cont := sol.hy_cont.neg
  hy'_cont := sol.hy'_cont.neg
  hy_deriv := fun x hx => (sol.hy_deriv x hx).neg
  hb_deriv := fun x hx => by
    have hfun : (fun s => Lp (-sol.y s) (-sol.y' s)) = fun s => -Lp (sol.y s) (sol.y' s) := by
      ext s; exact Lp_neg_neg _ _
    rw [hfun, Ly_neg_neg]
    exact (sol.hb_deriv x hx).neg

private noncomputable def elGlue {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (s₁ : ELSolution a m) (s₂ : ELSolution m b)
    (hy : s₁.y m = s₂.y m) (hy' : s₁.y' m = s₂.y' m) : ELSolution a b where
  y := fun x => if x ≤ m then s₁.y x else s₂.y x
  y' := fun x => if x ≤ m then s₁.y' x else s₂.y' x
  hy_cont := by
    have hun : Set.Icc a m ∪ Set.Icc m b = Set.Icc a b := Set.Icc_union_Icc_eq_Icc ham.le hmb.le
    rw [← hun]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact s₁.hy_cont.congr (fun x hx => by simp [hx.2])
    · exact s₂.hy_cont.congr (fun x hx => by
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · simp [hy]
        · simp [not_le.mpr hgt])
  hy'_cont := by
    have hun : Set.Icc a m ∪ Set.Icc m b = Set.Icc a b := Set.Icc_union_Icc_eq_Icc ham.le hmb.le
    rw [← hun]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact s₁.hy'_cont.congr (fun x hx => by simp [hx.2])
    · exact s₂.hy'_cont.congr (fun x hx => by
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · simp [hy']
        · simp [not_le.mpr hgt])
  hy_deriv := fun x hx => by
    have hun : Set.Icc a m ∪ Set.Icc m b = Set.Icc a b := Set.Icc_union_Icc_eq_Icc ham.le hmb.le
    rcases lt_trichotomy x m with hlt | hxm | hgt
    · have hd1 : HasDerivWithinAt (fun z => if z ≤ m then s₁.y z else s₂.y z) (s₁.y' x)
          (Set.Icc a m) x :=
        (s₁.hy_deriv x ⟨hx.1, hlt.le⟩).congr (fun z hz => if_pos hz.2) (if_pos hlt.le)
      have hev : Set.Icc a m =ᶠ[nhds x] Set.Icc a b := by
        filter_upwards [Iio_mem_nhds hlt] with z hz
        have hzm : z < m := hz
        exact propext ⟨fun h => ⟨h.1, h.2.trans hmb.le⟩, fun h => ⟨h.1, hzm.le⟩⟩
      simpa [if_pos hlt.le] using hd1.congr_set hev
    · subst hxm
      have hd1 : HasDerivWithinAt (fun z => if z ≤ x then s₁.y z else s₂.y z) (s₁.y' x)
          (Set.Icc a x) x :=
        (s₁.hy_deriv x ⟨ham.le, le_rfl⟩).congr (fun z hz => if_pos hz.2) (if_pos le_rfl)
      have hd2 : HasDerivWithinAt (fun z => if z ≤ x then s₁.y z else s₂.y z) (s₁.y' x)
          (Set.Icc x b) x := by
        rw [hy']
        refine (s₂.hy_deriv x ⟨le_rfl, hmb.le⟩).congr (fun z hz => ?_) (by simp [hy])
        rcases eq_or_lt_of_le hz.1 with rfl | hgt
        · simp [hy]
        · simp [not_le.mpr hgt]
      rw [← hun]
      simpa using hd1.union hd2
    · have hd2 : HasDerivWithinAt (fun z => if z ≤ m then s₁.y z else s₂.y z) (s₂.y' x)
          (Set.Icc m b) x := by
        refine (s₂.hy_deriv x ⟨hgt.le, hx.2⟩).congr (fun z hz => ?_) (if_neg (not_le.mpr hgt))
        rcases eq_or_lt_of_le hz.1 with rfl | hzgt
        · simp [hy]
        · simp [not_le.mpr hzgt]
      have hev : Set.Icc m b =ᶠ[nhds x] Set.Icc a b := by
        filter_upwards [Ioi_mem_nhds hgt] with z hz
        have hmz : m < z := hz
        exact propext ⟨fun h => ⟨ham.le.trans h.1, h.2⟩, fun h => ⟨hmz.le, h.2⟩⟩
      simpa [if_neg (not_le.mpr hgt)] using hd2.congr_set hev
  hb_deriv := fun x hx => by
    have hun : Set.Icc a m ∪ Set.Icc m b = Set.Icc a b := Set.Icc_union_Icc_eq_Icc ham.le hmb.le
    rcases lt_trichotomy x m with hlt | hxm | hgt
    · have hd1 : HasDerivWithinAt
          (fun z => Lp (if z ≤ m then s₁.y z else s₂.y z) (if z ≤ m then s₁.y' z else s₂.y' z))
          (Ly (s₁.y x) (s₁.y' x)) (Set.Icc a m) x :=
        (s₁.hb_deriv x ⟨hx.1, hlt.le⟩).congr
          (fun z hz => by simp [if_pos hz.2]) (by simp [if_pos hlt.le])
      have hev : Set.Icc a m =ᶠ[nhds x] Set.Icc a b := by
        filter_upwards [Iio_mem_nhds hlt] with z hz
        have hzm : z < m := hz
        exact propext ⟨fun h => ⟨h.1, h.2.trans hmb.le⟩, fun h => ⟨h.1, hzm.le⟩⟩
      simpa [if_pos hlt.le] using hd1.congr_set hev
    · subst hxm
      have hd1 : HasDerivWithinAt
          (fun z => Lp (if z ≤ x then s₁.y z else s₂.y z) (if z ≤ x then s₁.y' z else s₂.y' z))
          (Ly (s₁.y x) (s₁.y' x)) (Set.Icc a x) x :=
        (s₁.hb_deriv x ⟨ham.le, le_rfl⟩).congr (fun z hz => by simp [if_pos hz.2]) (by simp)
      have hd2 : HasDerivWithinAt
          (fun z => Lp (if z ≤ x then s₁.y z else s₂.y z) (if z ≤ x then s₁.y' z else s₂.y' z))
          (Ly (s₁.y x) (s₁.y' x)) (Set.Icc x b) x := by
        rw [hy, hy']
        refine (s₂.hb_deriv x ⟨le_rfl, hmb.le⟩).congr (fun z hz => ?_) (by simp [hy, hy'])
        rcases eq_or_lt_of_le hz.1 with rfl | hgt
        · simp [hy, hy']
        · simp [not_le.mpr hgt]
      rw [← hun]
      simpa using hd1.union hd2
    · have hd2 : HasDerivWithinAt
          (fun z => Lp (if z ≤ m then s₁.y z else s₂.y z) (if z ≤ m then s₁.y' z else s₂.y' z))
          (Ly (s₂.y x) (s₂.y' x)) (Set.Icc m b) x := by
        refine (s₂.hb_deriv x ⟨hgt.le, hx.2⟩).congr (fun z hz => ?_) (by simp [not_le.mpr hgt])
        rcases eq_or_lt_of_le hz.1 with rfl | hzgt
        · simp [hy, hy']
        · simp [not_le.mpr hzgt]
      have hev : Set.Icc m b =ᶠ[nhds x] Set.Icc a b := by
        filter_upwards [Ioi_mem_nhds hgt] with z hz
        have hmz : m < z := hz
        exact propext ⟨fun h => ⟨ham.le.trans h.1, h.2⟩, fun h => ⟨hmz.le, h.2⟩⟩
      simpa [if_neg (not_le.mpr hgt)] using hd2.congr_set hev

-- Beltrami family definitions and exact identities
private noncomputable def pOfE (E y : ℝ) : ℝ :=
  u y * ((u y / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4)

private noncomputable def phiE (E y : ℝ) : ℝ := 1 / pOfE E y

private noncomputable def psiLt (E y₀ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 4 * t ^ 3 * phiE E (y₀ + t ^ 4)

private noncomputable def xM (m Y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..((Y - m) ^ ((1 : ℝ) / 4)), psiLt (u m) m t

private lemma rpow_four_thirds_sub_one_ge {z : ℝ} (hz : 0 ≤ z) :
    z ≤ (1 + z) ^ ((4 : ℝ) / 3) - 1 := by
  have h : (1 + z) ^ (1 : ℝ) ≤ (1 + z) ^ ((4 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_one] at h
  linarith

private lemma pOfE_pos {E y : ℝ} (hE : 0 < E) (hEu : E < u y) : 0 < pOfE E y := by
  dsimp [pOfE]
  have hgt : 1 < u y / E := (one_lt_div hE).mpr hEu
  have hr : 1 < (u y / E) ^ ((4 : ℝ) / 3) := Real.one_lt_rpow hgt (by norm_num)
  exact mul_pos (u_pos y) (Real.rpow_pos_of_pos (by linarith) _)

private lemma pOfE_self (y : ℝ) : pOfE (u y) y = 0 := by
  dsimp [pOfE]
  rw [div_self (u_pos y).ne', Real.one_rpow, sub_self, Real.zero_rpow (by norm_num), mul_zero]

private lemma L_pOfE_cube {E y : ℝ} (hE : 0 < E) (hEu : E < u y) :
    (L y (pOfE E y)) ^ 3 = (u y) ^ 4 / E := by
  have hu : 0 < u y := u_pos y
  have hgt : 1 < u y / E := (one_lt_div hE).mpr hEu
  have hr : 0 < (u y / E) ^ ((4 : ℝ) / 3) - 1 := by
    have := Real.one_lt_rpow hgt (by norm_num : (0 : ℝ) < 4 / 3); linarith
  have hp4 : (pOfE E y) ^ 4 = (u y) ^ 4 * ((u y / E) ^ ((4 : ℝ) / 3) - 1) := by
    dsimp [pOfE]
    rw [mul_pow, ← Real.rpow_natCast (((u y / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4)),
      ← Real.rpow_mul hr.le]
    norm_num
  have hL4 : (L y (pOfE E y)) ^ 4 = (u y) ^ 4 * (u y / E) ^ ((4 : ℝ) / 3) := by
    rw [L, l4_pow_four, hp4]; ring
  have hL4' : (L y (pOfE E y)) ^ 4 = ((u y) ^ 4 / E) ^ ((4 : ℝ) / 3) := by
    rw [hL4, Real.div_rpow hu.le hE.le, Real.div_rpow (by positivity) hE.le]
    have h1 : ((u y) ^ 4) ^ ((4 : ℝ) / 3) = (u y) ^ 4 * (u y) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (u y), ← Real.rpow_mul hu.le]
      have h2 : (u y) ^ ((4 : ℝ) + (4 : ℝ) / 3) = (u y) ^ (4 : ℝ) * (u y) ^ ((4 : ℝ) / 3) :=
        Real.rpow_add hu _ _
      rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) from by norm_num, ← h2]
      norm_num
    rw [h1]; ring
  have hLpos : 0 < L y (pOfE E y) := L_pos y _
  have hLHS : ((L y (pOfE E y)) ^ 3) ^ ((4 : ℝ) / 3) = (L y (pOfE E y)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_natCast]; norm_num
  have hpow_eq : (((L y (pOfE E y)) ^ 3) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) =
      (((u y) ^ 4 / E) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := by
    rw [hLHS, hL4']
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hpow_eq
  norm_num at hpow_eq
  exact hpow_eq

private lemma Ly_pOfE {E y : ℝ} (hE : 0 < E) (hEu : E < u y) :
    Ly y (pOfE E y) = 2 * y * E / u y := by
  dsimp [Ly]
  rw [L_pOfE_cube hE hEu]
  have hu : 0 < u y := u_pos y
  field_simp [hu.ne', hE.ne']

private lemma Lp_pOfE {E y : ℝ} (hE : 0 < E) (hEu : E < u y) :
    Lp y (pOfE E y) = (1 - (E / u y) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := by
  have hu : 0 < u y := u_pos y
  have hgt : 1 < u y / E := (one_lt_div hE).mpr hEu
  have hr : 0 < (u y / E) ^ ((4 : ℝ) / 3) - 1 := by
    have := Real.one_lt_rpow hgt (by norm_num : (0 : ℝ) < 4 / 3); linarith
  have hw : 0 < 1 - (E / u y) ^ ((4 : ℝ) / 3) := by
    have hlt : E / u y < 1 := (div_lt_one hu).mpr hEu
    have := Real.rpow_lt_one (by positivity) hlt (by norm_num : (0 : ℝ) < 4 / 3)
    linarith
  have hfac : (E / u y) ^ ((4 : ℝ) / 3) * ((u y / E) ^ ((4 : ℝ) / 3) - 1) =
      1 - (E / u y) ^ ((4 : ℝ) / 3) := by
    rw [mul_sub, mul_one, ← Real.mul_rpow (by positivity) (by positivity)]
    have : E / u y * (u y / E) = 1 := by field_simp [hE.ne', hu.ne']
    rw [this, Real.one_rpow]
  dsimp [Lp]
  rw [L_pOfE_cube hE hEu]
  dsimp [pOfE]
  have hp3 : (u y * ((u y / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4)) ^ 3 =
      (u y) ^ 3 * ((u y / E) ^ ((4 : ℝ) / 3) - 1) ^ ((3 : ℝ) / 4) := by
    rw [mul_pow, ← Real.rpow_natCast (((u y / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4)),
      ← Real.rpow_mul hr.le]
    norm_num
  rw [hp3]
  have hquot : (u y) ^ 3 * ((u y / E) ^ ((4 : ℝ) / 3) - 1) ^ ((3 : ℝ) / 4) / ((u y) ^ 4 / E) =
      (E / u y) * ((u y / E) ^ ((4 : ℝ) / 3) - 1) ^ ((3 : ℝ) / 4) := by
    field_simp [hu.ne', hE.ne']
  rw [hquot, ← hfac, Real.mul_rpow (by positivity) hr.le, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma hasDerivAt_bOfE {E y : ℝ} (hE : 0 < E) (hEu : E < u y) :
    HasDerivAt (fun s => (1 - (E / u s) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4))
      (Ly y (pOfE E y) / pOfE E y) y := by
  have hu : 0 < u y := u_pos y
  have hdiv_pos : 0 < E / u y := div_pos hE hu
  have hw_pos : 0 < 1 - (E / u y) ^ ((4 : ℝ) / 3) := by
    have hlt : E / u y < 1 := (div_lt_one hu).mpr hEu
    have := Real.rpow_lt_one (by positivity) hlt (by norm_num : (0 : ℝ) < 4 / 3)
    linarith
  have hd_u : HasDerivAt u (2 * y) y :=
    ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_pow 2 y)).congr_deriv (by ring)
  have hd_div : HasDerivAt (fun s => E / u s) (-(E * (2 * y)) / (u y) ^ 2) y :=
    ((hasDerivAt_const y E).div hd_u hu.ne').congr_deriv (by ring)
  have hd_pow : HasDerivAt (fun s => (E / u s) ^ ((4 : ℝ) / 3))
      (((4 : ℝ) / 3) * (E / u y) ^ (((4 : ℝ) / 3) - 1) * (-(E * (2 * y)) / (u y) ^ 2)) y :=
    (hd_div.rpow_const (Or.inl hdiv_pos.ne')).congr_deriv (by ring)
  have hd_w : HasDerivAt (fun s => 1 - (E / u s) ^ ((4 : ℝ) / 3))
      (-(((4 : ℝ) / 3) * (E / u y) ^ (((4 : ℝ) / 3) - 1) * (-(E * (2 * y)) / (u y) ^ 2))) y :=
    ((hasDerivAt_const y (1 : ℝ)).sub hd_pow).congr_deriv (by ring)
  have hd_b : HasDerivAt (fun s => (1 - (E / u s) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4))
      (((3 : ℝ) / 4) * (1 - (E / u y) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4 - 1) *
        (-(((4 : ℝ) / 3) * (E / u y) ^ (((4 : ℝ) / 3) - 1) * (-(E * (2 * y)) / (u y) ^ 2)))) y :=
    (hd_w.rpow_const (Or.inl hw_pos.ne')).congr_deriv (by ring)
  refine hd_b.congr_deriv ?_
  rw [Ly_pOfE hE hEu]
  have hfac : (E / u y) ^ ((4 : ℝ) / 3) * ((u y / E) ^ ((4 : ℝ) / 3) - 1) =
      1 - (E / u y) ^ ((4 : ℝ) / 3) := by
    rw [mul_sub, mul_one, ← Real.mul_rpow (by positivity) (by positivity)]
    have : E / u y * (u y / E) = 1 := by field_simp [hE.ne', hu.ne']
    rw [this, Real.one_rpow]
  have hgt : 1 < u y / E := (one_lt_div hE).mpr hEu
  have hr : 0 < (u y / E) ^ ((4 : ℝ) / 3) - 1 := by
    have := Real.one_lt_rpow hgt (by norm_num : (0 : ℝ) < 4 / 3); linarith
  have hw_rpow : (1 - (E / u y) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4 - 1) =
      (E / u y) ^ (-(1 : ℝ) / 3) * ((u y / E) ^ ((4 : ℝ) / 3) - 1) ^ (-(1 : ℝ) / 4) := by
    have heq : (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 := by norm_num
    rw [heq, ← hfac, Real.mul_rpow (by positivity) hr.le, ← Real.rpow_mul hdiv_pos.le]
    norm_num
  rw [hw_rpow]
  have hcancel : (E / u y) ^ (-(1 : ℝ) / 3) * (E / u y) ^ ((4 : ℝ) / 3 - 1) = 1 := by
    rw [← Real.rpow_add hdiv_pos]
    norm_num
  have hp_inv : ((u y / E) ^ ((4 : ℝ) / 3) - 1) ^ (-(1 : ℝ) / 4) =
      1 / ((u y / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4) := by
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg hr.le, inv_eq_one_div]
  rw [hp_inv]
  dsimp [pOfE]
  have hp_pos : 0 < ((u y / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hr _
  have hstep :
      (3 : ℝ) / 4 *
        ((E / u y) ^ (-(1 : ℝ) / 3) * (1 / ((u y / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4))) *
        -(((4 : ℝ) / 3) * (E / u y) ^ ((4 : ℝ) / 3 - 1) * (-(E * (2 * y)) / (u y) ^ 2)) =
      ((E / u y) ^ (-(1 : ℝ) / 3) * (E / u y) ^ ((4 : ℝ) / 3 - 1)) *
        ((2 * y * E / (u y) ^ 2) / ((u y / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4)) := by
    ring
  rw [hstep, hcancel, one_mul]
  field_simp [hu.ne', hp_pos.ne']

-- Key uniform bound & joint continuity of psiLt on {(E, y₀, t) | 0 < E ≤ u y₀, 0 ≤ y₀, 0 ≤ t}
private lemma psiLt_bound {E y₀ t : ℝ} (hE : 0 < E) (hy₀ : 0 ≤ y₀) (hEu : E ≤ u y₀) (ht : 0 ≤ t) :
    0 ≤ psiLt E y₀ t ∧ psiLt E y₀ t ≤ 4 * (u y₀) ^ ((1 : ℝ) / 4) * t := by
  rcases eq_or_lt_of_le ht with rfl | htp
  · simp [psiLt]
  · have hnot : ¬ t ≤ 0 := not_le.mpr htp
    simp only [psiLt, hnot, ↓reduceIte, phiE, pOfE]
    have hu0 : 0 < u y₀ := u_pos y₀
    have hu_s : 0 < u (y₀ + t ^ 4) := u_pos _
    have hdiff : u (y₀ + t ^ 4) - u y₀ = t ^ 4 * (2 * y₀ + t ^ 4) := by dsimp [u]; ring
    have hge_t8 : t ^ 8 ≤ u (y₀ + t ^ 4) - u y₀ := by
      rw [hdiff]; nlinarith [pow_pos htp 4]
    have hz : t ^ 8 / u y₀ ≤ (u (y₀ + t ^ 4) / E) ^ ((4 : ℝ) / 3) - 1 := by
      have h1 : u (y₀ + t ^ 4) / u y₀ ≤ u (y₀ + t ^ 4) / E :=
        div_le_div_of_nonneg_left hu_s.le hE hEu
      have h2 : (u (y₀ + t ^ 4) / u y₀) ^ ((4 : ℝ) / 3) ≤ (u (y₀ + t ^ 4) / E) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h3 : (u (y₀ + t ^ 4) - u y₀) / u y₀ ≤ (u (y₀ + t ^ 4) / u y₀) ^ ((4 : ℝ) / 3) - 1 := by
        have hrew : u (y₀ + t ^ 4) / u y₀ = 1 + (u (y₀ + t ^ 4) - u y₀) / u y₀ := by
          field_simp [hu0.ne']; ring
        rw [hrew]
        exact rpow_four_thirds_sub_one_ge (div_nonneg (by linarith [pow_pos htp 8]) hu0.le)
      have h4 : t ^ 8 / u y₀ ≤ (u (y₀ + t ^ 4) - u y₀) / u y₀ :=
        div_le_div_of_nonneg_right hge_t8 hu0.le
      linarith
    have hden_pos : 0 < ((u (y₀ + t ^ 4) / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le (by positivity) hz) _
    refine ⟨by positivity, ?_⟩
    have hden_ge : t ^ 2 / (u y₀) ^ ((1 : ℝ) / 4) ≤
        ((u (y₀ + t ^ 4) / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4) := by
      have hr := Real.rpow_le_rpow (by positivity) hz (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.div_rpow (by positivity) hu0.le] at hr
      have ht8 : (t ^ 8) ^ ((1 : ℝ) / 4) = t ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul htp.le, ← Real.rpow_natCast]; norm_num
      rwa [ht8] at hr
    have hu_ge1 : 1 ≤ u (y₀ + t ^ 4) := u_ge_one _
    have hprod_ge : t ^ 2 / (u y₀) ^ ((1 : ℝ) / 4) ≤
        u (y₀ + t ^ 4) * ((u (y₀ + t ^ 4) / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4) := by
      nlinarith [div_pos (pow_pos htp 2) (Real.rpow_pos_of_pos hu0 ((1 : ℝ) / 4))]
    have hdiv :
        4 * t ^ 3 * (1 / (u (y₀ + t ^ 4) *
          ((u (y₀ + t ^ 4) / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4))) ≤
        4 * t ^ 3 * (1 / (t ^ 2 / (u y₀) ^ ((1 : ℝ) / 4))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact one_div_le_one_div_of_le (by positivity) hprod_ge
    refine hdiv.trans_eq ?_
    have hu4_pos : 0 < (u y₀) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hu0 _
    field_simp [htp.ne', hu4_pos.ne']

private lemma psiLt_pos {E y₀ t : ℝ} (hE : 0 < E) (hy₀ : 0 ≤ y₀) (hEu : E ≤ u y₀) (ht : 0 < t) :
    0 < psiLt E y₀ t := by
  have hnot : ¬ t ≤ 0 := not_le.mpr ht
  simp only [psiLt, hnot, ↓reduceIte, phiE]
  have hlt : E < u (y₀ + t ^ 4) := by
    have hdiff : u (y₀ + t ^ 4) - u y₀ = t ^ 4 * (2 * y₀ + t ^ 4) := by dsimp [u]; ring
    have : 0 < t ^ 4 * (2 * y₀ + t ^ 4) := by nlinarith [pow_pos ht 4]
    linarith
  exact mul_pos (by positivity) (one_div_pos.mpr (pOfE_pos hE hlt))

-- Joint continuity of (E, t) ↦ psiLt E y₀ t on [δ, u y₀] × [0, B] (δ > 0, y₀ ≥ 0)
private lemma psiLt_continuousOn_E {δ y₀ B : ℝ} (hδ : 0 < δ) (hy₀ : 0 ≤ y₀) :
    ContinuousOn (fun q : ℝ × ℝ => psiLt q.1 y₀ q.2) (Set.Icc δ (u y₀) ×ˢ Set.Icc (0 : ℝ) B) := by
  intro ⟨E₀, t₀⟩ ⟨hE₀, ht₀⟩
  rcases eq_or_lt_of_le ht₀.1 with rfl | htp
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hC : 0 < 4 * (u y₀) ^ ((1 : ℝ) / 4) := by
      have := Real.rpow_pos_of_pos (u_pos y₀) ((1 : ℝ) / 4); positivity
    refine ⟨ε / (4 * (u y₀) ^ ((1 : ℝ) / 4)), div_pos hε hC, fun ⟨E, t⟩ ⟨hE, ht⟩ hd => ?_⟩
    have htd : |t - 0| < ε / (4 * (u y₀) ^ ((1 : ℝ) / 4)) := by
      rw [Prod.dist_eq] at hd
      have := lt_of_le_of_lt (le_max_right _ _) hd
      rwa [Real.dist_eq] at this
    rw [sub_zero, abs_of_nonneg ht.1] at htd
    have hbd := psiLt_bound (hδ.trans_le hE.1) hy₀ hE.2 ht.1
    rw [Real.dist_eq]
    have hz : psiLt E₀ y₀ 0 = 0 := by simp [psiLt]
    rw [hz, sub_zero, abs_of_nonneg hbd.1]
    have hlt := mul_lt_mul_of_pos_left htd hC
    have hu4 : 0 < (u y₀) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (u_pos y₀) _
    have heq : 4 * (u y₀) ^ ((1 : ℝ) / 4) * (ε / (4 * (u y₀) ^ ((1 : ℝ) / 4))) = ε := by
      field_simp [hu4.ne']
    linarith
  · have hopen :
        ContinuousAt (fun q : ℝ × ℝ => 4 * q.2 ^ 3 * phiE q.1 (y₀ + q.2 ^ 4)) (E₀, t₀) := by
      have hE0p : 0 < E₀ := hδ.trans_le hE₀.1
      have hEu0 : E₀ < u (y₀ + t₀ ^ 4) := by
        have hdiff : u (y₀ + t₀ ^ 4) - u y₀ = t₀ ^ 4 * (2 * y₀ + t₀ ^ 4) := by dsimp [u]; ring
        have : 0 < t₀ ^ 4 * (2 * y₀ + t₀ ^ 4) := by nlinarith [pow_pos htp 4]
        linarith [hE₀.2]
      have hu_cont : ContinuousAt (fun q : ℝ × ℝ => u (y₀ + q.2 ^ 4)) (E₀, t₀) :=
        (continuous_const.add ((continuous_const.add (continuous_snd.pow 4)).pow 2)).continuousAt
      have hdiv_cont : ContinuousAt (fun q : ℝ × ℝ => u (y₀ + q.2 ^ 4) / q.1) (E₀, t₀) :=
        hu_cont.div continuous_fst.continuousAt hE0p.ne'
      have hrpow_cont : ContinuousAt
          (fun q : ℝ × ℝ => ((u (y₀ + q.2 ^ 4) / q.1) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4))
          (E₀, t₀) := by
        have h1 : ContinuousAt (fun q : ℝ × ℝ => (u (y₀ + q.2 ^ 4) / q.1) ^ ((4 : ℝ) / 3) - 1)
            (E₀, t₀) :=
          (hdiv_cont.rpow_const (Or.inl (div_pos (u_pos _) hE0p).ne')).sub continuousAt_const
        have hgt : 1 < u (y₀ + t₀ ^ 4) / E₀ := (one_lt_div hE0p).mpr hEu0
        have hr : 0 < (u (y₀ + t₀ ^ 4) / E₀) ^ ((4 : ℝ) / 3) - 1 := by
          have := Real.one_lt_rpow hgt (by norm_num : (0 : ℝ) < 4 / 3); linarith
        exact h1.rpow_const (Or.inl hr.ne')
      have hp_cont : ContinuousAt (fun q : ℝ × ℝ => pOfE q.1 (y₀ + q.2 ^ 4)) (E₀, t₀) :=
        hu_cont.mul hrpow_cont
      exact ((continuous_const.mul (continuous_snd.pow 3)).continuousAt).mul
        (continuousAt_const.div hp_cont (pOfE_pos hE0p hEu0).ne')
    have hev : (fun q : ℝ × ℝ => psiLt q.1 y₀ q.2) =ᶠ[nhds (E₀, t₀)]
        (fun q : ℝ × ℝ => 4 * q.2 ^ 3 * phiE q.1 (y₀ + q.2 ^ 4)) := by
      have hmem : {q : ℝ × ℝ | 0 < q.2} ∈ nhds (E₀, t₀) :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds htp
      filter_upwards [hmem] with q hq
      simp [psiLt, not_le.mpr hq]
    exact (hopen.congr hev.symm).continuousWithinAt

-- Joint continuity of (m, t) ↦ psiLt (u m) m t on [0, M₀] × [0, B]
private lemma psiLt_continuousOn_m {M₀ B : ℝ} (hM₀ : 0 ≤ M₀) :
    ContinuousOn (fun q : ℝ × ℝ => psiLt (u q.1) q.1 q.2)
      (Set.Icc (0 : ℝ) M₀ ×ˢ Set.Icc (0 : ℝ) B) := by
  intro ⟨m₀, t₀⟩ ⟨hm₀, ht₀⟩
  rcases eq_or_lt_of_le ht₀.1 with rfl | htp
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hC : 0 < 4 * (u M₀) ^ ((1 : ℝ) / 4) := by
      have := Real.rpow_pos_of_pos (u_pos M₀) ((1 : ℝ) / 4); positivity
    refine ⟨ε / (4 * (u M₀) ^ ((1 : ℝ) / 4)), div_pos hε hC, fun ⟨m, t⟩ ⟨hm, ht⟩ hd => ?_⟩
    have htd : |t - 0| < ε / (4 * (u M₀) ^ ((1 : ℝ) / 4)) := by
      rw [Prod.dist_eq] at hd
      have := lt_of_le_of_lt (le_max_right _ _) hd
      rwa [Real.dist_eq] at this
    rw [sub_zero, abs_of_nonneg ht.1] at htd
    have hbd := psiLt_bound (u_pos m) hm.1 le_rfl ht.1
    have hu_le : (u m) ^ ((1 : ℝ) / 4) ≤ (u M₀) ^ ((1 : ℝ) / 4) := by
      apply Real.rpow_le_rpow (u_pos m).le _ (by norm_num)
      dsimp [u]; nlinarith [hm.1, hm.2]
    rw [Real.dist_eq]
    have hz : psiLt (u m₀) m₀ 0 = 0 := by simp [psiLt]
    rw [hz, sub_zero, abs_of_nonneg hbd.1]
    have hbd' : psiLt (u m) m t ≤ 4 * (u M₀) ^ ((1 : ℝ) / 4) * t := by
      nlinarith [ht.1, hbd.2, hu_le]
    have hlt := mul_lt_mul_of_pos_left htd hC
    have hu4 : 0 < (u M₀) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (u_pos M₀) _
    have heq : 4 * (u M₀) ^ ((1 : ℝ) / 4) * (ε / (4 * (u M₀) ^ ((1 : ℝ) / 4))) = ε := by
      field_simp [hu4.ne']
    linarith
  · have hopen : ContinuousAt
        (fun q : ℝ × ℝ => 4 * q.2 ^ 3 * phiE (u q.1) (q.1 + q.2 ^ 4)) (m₀, t₀) := by
      have hEu0 : u m₀ < u (m₀ + t₀ ^ 4) := by
        have hdiff : u (m₀ + t₀ ^ 4) - u m₀ = t₀ ^ 4 * (2 * m₀ + t₀ ^ 4) := by dsimp [u]; ring
        have : 0 < t₀ ^ 4 * (2 * m₀ + t₀ ^ 4) := by nlinarith [pow_pos htp 4, hm₀.1]
        linarith
      have hu1_cont : ContinuousAt (fun q : ℝ × ℝ => u q.1) (m₀, t₀) :=
        (continuous_const.add (continuous_fst.pow 2)).continuousAt
      have hu2_cont : ContinuousAt (fun q : ℝ × ℝ => u (q.1 + q.2 ^ 4)) (m₀, t₀) :=
        (continuous_const.add ((continuous_fst.add (continuous_snd.pow 4)).pow 2)).continuousAt
      have hdiv_cont : ContinuousAt (fun q : ℝ × ℝ => u (q.1 + q.2 ^ 4) / u q.1) (m₀, t₀) :=
        hu2_cont.div hu1_cont (u_pos m₀).ne'
      have hrpow_cont : ContinuousAt
          (fun q : ℝ × ℝ => ((u (q.1 + q.2 ^ 4) / u q.1) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4))
          (m₀, t₀) := by
        have h1 : ContinuousAt (fun q : ℝ × ℝ => (u (q.1 + q.2 ^ 4) / u q.1) ^ ((4 : ℝ) / 3) - 1)
            (m₀, t₀) :=
          (hdiv_cont.rpow_const (Or.inl (div_pos (u_pos _) (u_pos _)).ne')).sub continuousAt_const
        have hgt : 1 < u (m₀ + t₀ ^ 4) / u m₀ := (one_lt_div (u_pos m₀)).mpr hEu0
        have hr : 0 < (u (m₀ + t₀ ^ 4) / u m₀) ^ ((4 : ℝ) / 3) - 1 := by
          have := Real.one_lt_rpow hgt (by norm_num : (0 : ℝ) < 4 / 3); linarith
        exact h1.rpow_const (Or.inl hr.ne')
      have hp_cont : ContinuousAt (fun q : ℝ × ℝ => pOfE (u q.1) (q.1 + q.2 ^ 4)) (m₀, t₀) :=
        hu2_cont.mul hrpow_cont
      exact ((continuous_const.mul (continuous_snd.pow 3)).continuousAt).mul
        (continuousAt_const.div hp_cont (pOfE_pos (u_pos m₀) hEu0).ne')
    have hev : (fun q : ℝ × ℝ => psiLt (u q.1) q.1 q.2) =ᶠ[nhds (m₀, t₀)]
        (fun q : ℝ × ℝ => 4 * q.2 ^ 3 * phiE (u q.1) (q.1 + q.2 ^ 4)) := by
      have hmem : {q : ℝ × ℝ | 0 < q.2} ∈ nhds (m₀, t₀) :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds htp
      filter_upwards [hmem] with q hq
      simp [psiLt, not_le.mpr hq]
    exact (hopen.congr hev.symm).continuousWithinAt

-- Continuity of m ↦ xM m Y on [0, M₀] (for M₀ ≤ Y)
private lemma xM_continuousOn_m {M₀ Y : ℝ} (hM₀ : 0 ≤ M₀) (hMY : M₀ ≤ Y) :
    ContinuousOn (fun m => xM m Y) (Set.Icc (0 : ℝ) M₀) := by
  have hY : 0 ≤ Y := hM₀.trans hMY
  have hB : 0 ≤ Y ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hY _
  refine continuousOn_intervalIntegral_param hM₀ hB ?_ ?_ (psiLt_continuousOn_m hM₀)
  · exact ((continuousOn_const.sub continuousOn_id).rpow_const
      (fun _ _ => Or.inr (by norm_num)))
  · intro m hm
    exact ⟨Real.rpow_nonneg (by linarith [hm.2]) _,
      Real.rpow_le_rpow (by linarith [hm.2]) (by linarith [hm.1]) (by norm_num)⟩

-- Continuity of phiE E on any closed interval [y₀, y₁] where E < u y
private lemma phiE_continuousOn {E y₀ y₁ : ℝ} (hE : 0 < E)
    (hEu : ∀ y ∈ Set.Icc y₀ y₁, E < u y) :
    ContinuousOn (phiE E) (Set.Icc y₀ y₁) := by
  intro y hy
  have hlt := hEu y hy
  have hu_c : ContinuousAt u y := (continuous_const.add (continuous_id.pow 2)).continuousAt
  have hdiv_c : ContinuousAt (fun s => u s / E) y := hu_c.div_const E
  have hgt : 1 < u y / E := (one_lt_div hE).mpr hlt
  have hr : 0 < (u y / E) ^ ((4 : ℝ) / 3) - 1 := by
    have := Real.one_lt_rpow hgt (by norm_num : (0 : ℝ) < 4 / 3); linarith
  have hr_c : ContinuousAt (fun s => ((u s / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4)) y :=
    ((hdiv_c.rpow_const (Or.inl (div_pos (u_pos y) hE).ne')).sub continuousAt_const).rpow_const
      (Or.inl hr.ne')
  exact (continuousAt_const.div (hu_c.mul hr_c) (pOfE_pos hE hlt).ne').continuousWithinAt

-- Change-of-variables identity via FTC for 0 ≤ y₀ < y₁ and 0 < E < u y₀
private lemma integral_phiE_eq_psiLt {E y₀ y₁ : ℝ} (hE : 0 < E) (hy₀ : 0 ≤ y₀)
    (hy : y₀ < y₁) (hEu : E < u y₀) :
    (∫ s in y₀..y₁, phiE E s) = ∫ t in (0 : ℝ)..((y₁ - y₀) ^ ((1 : ℝ) / 4)), psiLt E y₀ t := by
  set B := (y₁ - y₀) ^ ((1 : ℝ) / 4)
  have hB : 0 < B := Real.rpow_pos_of_pos (sub_pos.mpr hy) _
  have hB4 : B ^ 4 = y₁ - y₀ := by
    dsimp [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hy).le]; norm_num
  have hEu_all : ∀ s ∈ Set.Icc y₀ y₁, E < u s := fun s hs =>
    lt_of_lt_of_le hEu (by dsimp [u]; nlinarith [hy₀, hs.1])
  have hphi_cont : ContinuousOn (phiE E) (Set.Icc y₀ y₁) := phiE_continuousOn hE hEu_all
  -- Extend phiE E continuously to ℝ by clamping to [y₀, y₁]
  let clamp : ℝ → ℝ := fun s => max y₀ (min y₁ s)
  have hclamp_mem : ∀ s, clamp s ∈ Set.Icc y₀ y₁ := fun s =>
    ⟨le_max_left _ _, max_le hy.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc y₀ y₁, clamp s = s := fun s hs => by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  let phiExt : ℝ → ℝ := fun s => phiE E (clamp s)
  have hphiExt_cont : Continuous phiExt :=
    hphi_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hpsi_cont : ContinuousOn (psiLt E y₀) (Set.Icc 0 B) :=
    (psiLt_continuousOn_E hE hy₀).comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨⟨le_rfl, hEu.le⟩, ht⟩)
  let clampT : ℝ → ℝ := fun t => max 0 (min B t)
  have hclampT_mem : ∀ t, clampT t ∈ Set.Icc 0 B := fun t =>
    ⟨le_max_left _ _, max_le hB.le (min_le_left _ _)⟩
  have hclampT_eq : ∀ t ∈ Set.Icc 0 B, clampT t = t := fun t ht => by
    simp [clampT, min_eq_right ht.2, max_eq_right ht.1]
  let psiExt : ℝ → ℝ := fun t => psiLt E y₀ (clampT t)
  have hpsiExt_cont : Continuous psiExt :=
    hpsi_cont.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) hclampT_mem
  let F : ℝ → ℝ := fun T => ∫ s in y₀..(y₀ + T ^ 4), phiExt s
  let G : ℝ → ℝ := fun T => ∫ t in (0 : ℝ)..T, psiExt t
  have hFG_diff : ∀ T ∈ Set.Ioo (0 : ℝ) B, HasDerivAt (fun r => F r - G r) 0 T := by
    intro T hT
    have hT4_mem : y₀ + T ^ 4 ∈ Set.Icc y₀ y₁ := by
      have hlt : T ^ 4 < B ^ 4 := pow_lt_pow_left₀ hT.2 hT.1.le (by norm_num)
      exact ⟨by linarith [pow_pos hT.1 4], by linarith [hB4]⟩
    have hF_d : HasDerivAt F (phiExt (y₀ + T ^ 4) * (4 * T ^ 3)) T := by
      have h1 : HasDerivAt (fun z => ∫ s in y₀..z, phiExt s) (phiExt (y₀ + T ^ 4)) (y₀ + T ^ 4) :=
        intervalIntegral.integral_hasDerivAt_right (hphiExt_cont.intervalIntegrable _ _)
          (hphiExt_cont.stronglyMeasurableAtFilter _ _) hphiExt_cont.continuousAt
      have h2 : HasDerivAt (fun r => y₀ + r ^ 4) (4 * T ^ 3) T :=
        ((hasDerivAt_const T y₀).add (hasDerivAt_pow 4 T)).congr_deriv (by ring)
      exact h1.comp T h2
    have hG_d : HasDerivAt G (psiExt T) T :=
      intervalIntegral.integral_hasDerivAt_right (hpsiExt_cont.intervalIntegrable _ _)
        (hpsiExt_cont.stronglyMeasurableAtFilter _ _) hpsiExt_cont.continuousAt
    have heq : phiExt (y₀ + T ^ 4) * (4 * T ^ 3) - psiExt T = 0 := by
      dsimp [phiExt, psiExt]
      rw [hclamp_eq _ hT4_mem, hclampT_eq T ⟨hT.1.le, hT.2.le⟩]
      simp [psiLt, not_le.mpr hT.1]
      ring
    exact heq ▸ hF_d.sub hG_d
  have hF_cont : Continuous F :=
    (intervalIntegral.continuous_primitive (fun a b => hphiExt_cont.intervalIntegrable a b) y₀).comp
      (continuous_const.add (continuous_id.pow 4))
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun a b => hpsiExt_cont.intervalIntegrable a b) 0
  have hconst : F B - G B = F 0 - G 0 := by
    by_contra hne
    obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope (fun r => F r - G r) hB
      (hF_cont.sub hG_cont).continuousOn
      (fun z hz => (hFG_diff z hz).differentiableAt.differentiableWithinAt)
    rw [(hFG_diff ξ hξ).deriv] at hξeq
    have h0 : F B - G B - (F 0 - G 0) = 0 := by
      have := congrArg (· * (B - 0)) hξeq.symm
      field_simp [hB.ne'] at this
      linarith
    exact hne (sub_eq_zero.mp h0)
  have hF0 : F 0 = 0 := by simp [F]
  have hG0 : G 0 = 0 := by simp [G]
  have hFB : F B = ∫ s in y₀..y₁, phiE E s := by
    dsimp [F]
    rw [hB4, show y₀ + (y₁ - y₀) = y₁ by ring]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hy.le] at hs
    exact congrArg (phiE E) (hclamp_eq s hs)
  have hGB : G B = ∫ t in (0 : ℝ)..B, psiLt E y₀ t := by
    dsimp [G]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hB.le] at ht
    exact congrArg (psiLt E y₀) (hclampT_eq t ht)
  linarith

private noncomputable def elCast {a b a' b' : ℝ} (ha : a = a') (hb : b = b')
    (sol : ELSolution a b) : ELSolution a' b' where
  y := sol.y
  y' := sol.y'
  hy_cont := ha ▸ hb ▸ sol.hy_cont
  hy'_cont := ha ▸ hb ▸ sol.hy'_cont
  hy_deriv := ha ▸ hb ▸ sol.hy_deriv
  hb_deriv := ha ▸ hb ▸ sol.hb_deriv

private lemma xM_self (m : ℝ) : xM m m = 0 := by
  simp [xM]

private lemma xM_pos {m Y : ℝ} (hm : 0 ≤ m) (hY : m < Y) : 0 < xM m Y := by
  set B := (Y - m) ^ ((1 : ℝ) / 4)
  have hB : 0 < B := Real.rpow_pos_of_pos (sub_pos.mpr hY) _
  have hpsi_c : ContinuousOn (psiLt (u m) m) (Set.Icc 0 B) :=
    (psiLt_continuousOn_m hm).comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨⟨hm, le_rfl⟩, ht⟩)
  dsimp [xM]
  exact intervalIntegral.integral_pos hB hpsi_c
    (fun t ht => (psiLt_bound (u_pos m) hm le_rfl ht.1.le).1)
    ⟨B, ⟨hB.le, le_rfl⟩, psiLt_pos (u_pos m) hm le_rfl hB⟩

-- Monotone ELSolution for 0 < E < u y on [y₀, y₁]
private lemma elMonotone {E y₀ y₁ : ℝ} (hE : 0 < E) (hy : y₀ < y₁)
    (hEu : ∀ y ∈ Set.Icc y₀ y₁, E < u y) :
    ∃ sol : ELSolution 0 (∫ s in y₀..y₁, phiE E s),
      sol.y 0 = y₀ ∧ sol.y (∫ s in y₀..y₁, phiE E s) = y₁ := by
  have hphi_cont : ContinuousOn (phiE E) (Set.Icc y₀ y₁) := phiE_continuousOn hE hEu
  let clamp : ℝ → ℝ := fun s => max y₀ (min y₁ s)
  have hclamp_mem : ∀ s, clamp s ∈ Set.Icc y₀ y₁ := fun s =>
    ⟨le_max_left _ _, max_le hy.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc y₀ y₁, clamp s = s := fun s hs => by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  let phiExt : ℝ → ℝ := fun s => phiE E (clamp s)
  have hphiExt_cont : Continuous phiExt :=
    hphi_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  let Xfn : ℝ → ℝ := fun Y => ∫ s in y₀..Y, phiExt s
  have hXfn_eq : ∀ Y ∈ Set.Icc y₀ y₁, Xfn Y = ∫ s in y₀..Y, phiE E s := fun Y hY => by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hY.1] at hs
    exact congrArg (phiE E) (hclamp_eq s ⟨hs.1, hs.2.trans hY.2⟩)
  have hXfn_cont : ContinuousOn Xfn (Set.Icc y₀ y₁) :=
    (intervalIntegral.continuous_primitive
      (fun a b => hphiExt_cont.intervalIntegrable (μ := MeasureTheory.volume) a b) y₀).continuousOn
  have hXfn_mono : StrictMonoOn Xfn (Set.Icc y₀ y₁) := by
    intro a ha b hb hab
    have hsplit : Xfn b - Xfn a = ∫ s in a..b, phiE E s := by
      dsimp [Xfn]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hphiExt_cont.intervalIntegrable (μ := MeasureTheory.volume) y₀ a)
        (hphiExt_cont.intervalIntegrable (μ := MeasureTheory.volume) a b)
      have h2 : ∫ s in a..b, phiExt s = ∫ s in a..b, phiE E s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le hab.le] at hs
        exact congrArg (phiE E) (hclamp_eq s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩)
      linarith
    have hpos : 0 < ∫ s in a..b, phiE E s :=
      intervalIntegral.integral_pos hab
        (hphi_cont.mono (fun s hs => ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩))
        (fun s hs =>
          (one_div_pos.mpr (pOfE_pos hE (hEu s ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩))).le)
        ⟨b, ⟨hab.le, le_rfl⟩, one_div_pos.mpr (pOfE_pos hE (hEu b hb))⟩
    linarith
  have hX0 : Xfn y₀ = 0 := by simp [Xfn]
  set X₁ := ∫ s in y₀..y₁, phiE E s
  have hX1_eq : Xfn y₁ = X₁ := hXfn_eq y₁ ⟨hy.le, le_rfl⟩
  have hX₁_pos : 0 < X₁ := by
    rw [← hX1_eq, ← hX0]; exact hXfn_mono ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩ hy
  obtain ⟨y, hy_cont, hy0, hyX, hy_Icc, hy_Ioo, hy_inv⟩ :=
    inv_on_Icc hy hX₁_pos hXfn_cont hXfn_mono hX0 hX1_eq
  let y' : ℝ → ℝ := fun x => pOfE E (y x)
  have hy_deriv_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) X₁, HasDerivAt y (y' x) x := by
    intro x hx
    have hyx : y x ∈ Set.Ioo y₀ y₁ := hy_Ioo x hx
    have hmem : y x ∈ Set.Icc y₀ y₁ := ⟨hyx.1.le, hyx.2.le⟩
    have hXd : HasDerivAt Xfn (phiE E (y x)) (y x) := by
      have h := intervalIntegral.integral_hasDerivAt_right
        (hphiExt_cont.intervalIntegrable y₀ (y x))
        (hphiExt_cont.stronglyMeasurableAtFilter _ _) hphiExt_cont.continuousAt
      simpa [Xfn, phiExt, hclamp_eq (y x) hmem] using h
    have hphi_ne : phiE E (y x) ≠ 0 := (one_div_pos.mpr (pOfE_pos hE (hEu (y x) hmem))).ne'
    have hd := hy_inv x hx (phiE E (y x)) hphi_ne hXd
    have hinv : (phiE E (y x))⁻¹ = y' x := by dsimp [phiE, y']; simp
    rwa [hinv] at hd
  have hy'_cont : ContinuousOn y' (Set.Icc 0 X₁) := by
    have hp_cont : ContinuousOn (pOfE E) (Set.Icc y₀ y₁) := by
      intro s hs
      have hlt := hEu s hs
      have hu_c : ContinuousAt u s := (continuous_const.add (continuous_id.pow 2)).continuousAt
      have hgt : 1 < u s / E := (one_lt_div hE).mpr hlt
      have hr : 0 < (u s / E) ^ ((4 : ℝ) / 3) - 1 := by
        have := Real.one_lt_rpow hgt (by norm_num : (0 : ℝ) < 4 / 3); linarith
      have hr_c : ContinuousAt (fun z => ((u z / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4)) s :=
        (((hu_c.div_const E).rpow_const (Or.inl (div_pos (u_pos s) hE).ne')).sub
          continuousAt_const).rpow_const (Or.inl hr.ne')
      exact (hu_c.mul hr_c).continuousWithinAt
    exact hp_cont.comp hy_cont.continuousOn (fun x hx => (hy_Icc x hx).1)
  have hb_cont : ContinuousOn (fun x => Lp (y x) (y' x)) (Set.Icc 0 X₁) := by
    have hL_c : ContinuousOn (fun x => L (y x) (y' x)) (Set.Icc 0 X₁) :=
      (((continuousOn_const.add (hy_cont.continuousOn.pow 2)).pow 4).add
        (hy'_cont.pow 4)).rpow_const
        (fun _ _ => Or.inr (by norm_num))
    exact (hy'_cont.pow 3).div (hL_c.pow 3) (fun x _ => (pow_pos (L_pos _ _) 3).ne')
  have hLy_cont : ContinuousOn (fun x => Ly (y x) (y' x)) (Set.Icc 0 X₁) := by
    have hL_c : ContinuousOn (fun x => L (y x) (y' x)) (Set.Icc 0 X₁) :=
      (((continuousOn_const.add (hy_cont.continuousOn.pow 2)).pow 4).add
        (hy'_cont.pow 4)).rpow_const
        (fun _ _ => Or.inr (by norm_num))
    exact ((continuousOn_const.mul hy_cont.continuousOn).mul
      ((continuousOn_const.add (hy_cont.continuousOn.pow 2)).pow 3)).div (hL_c.pow 3)
      (fun x _ => (pow_pos (L_pos _ _) 3).ne')
  have hb_deriv_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) X₁,
      HasDerivAt (fun s => Lp (y s) (y' s)) (Ly (y x) (y' x)) x := by
    intro x hx
    have hmem : y x ∈ Set.Icc y₀ y₁ := (hy_Icc x ⟨hx.1.le, hx.2.le⟩).1
    have hcomp := (hasDerivAt_bOfE hE (hEu (y x) hmem)).comp x (hy_deriv_Ioo x hx)
    have hsimp : (Ly (y x) (pOfE E (y x)) / pOfE E (y x)) * y' x = Ly (y x) (y' x) := by
      dsimp [y']
      exact div_mul_cancel₀ _ (pOfE_pos hE (hEu (y x) hmem)).ne'
    have hcomp' := hcomp.congr_deriv hsimp
    have hev : (fun s => Lp (y s) (y' s)) =ᶠ[nhds x]
        (fun s => (1 - (E / u (y s)) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
      exact Lp_pOfE hE (hEu (y s) (hy_Icc s ⟨hs.1.le, hs.2.le⟩).1)
    exact hcomp'.congr_of_eventuallyEq hev
  exact ⟨{
    y := y
    y' := y'
    hy_cont := hy_cont.continuousOn
    hy'_cont := hy'_cont
    hy_deriv := hasDerivWithinAt_Icc_of_Ioo hX₁_pos hy_cont.continuousOn hy'_cont hy_deriv_Ioo
    hb_deriv := hasDerivWithinAt_Icc_of_Ioo hX₁_pos hb_cont hLy_cont hb_deriv_Ioo
  }, hy0, hyX⟩

-- Ascending ELSolution from turning point y = m (y' = 0) up to Y₁ > m (E = u m)
private lemma elAscending {m Y₁ : ℝ} (hm : 0 ≤ m) (hY : m < Y₁) :
    ∃ sol : ELSolution 0 (xM m Y₁),
      sol.y 0 = m ∧ sol.y' 0 = 0 ∧ sol.y (xM m Y₁) = Y₁ ∧
      ∀ x ∈ Set.Ioc (0 : ℝ) (xM m Y₁), m < sol.y x := by
  set B := (Y₁ - m) ^ ((1 : ℝ) / 4)
  have hB : 0 < B := Real.rpow_pos_of_pos (sub_pos.mpr hY) _
  have hpsi_cont : ContinuousOn (psiLt (u m) m) (Set.Icc 0 B) :=
    (psiLt_continuousOn_m hm).comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨⟨hm, le_rfl⟩, ht⟩)
  let clampT : ℝ → ℝ := fun t => max 0 (min B t)
  have hclampT_mem : ∀ t, clampT t ∈ Set.Icc 0 B := fun t =>
    ⟨le_max_left _ _, max_le hB.le (min_le_left _ _)⟩
  have hclampT_eq : ∀ t ∈ Set.Icc 0 B, clampT t = t := fun t ht => by
    simp [clampT, min_eq_right ht.2, max_eq_right ht.1]
  let psiExt : ℝ → ℝ := fun t => psiLt (u m) m (clampT t)
  have hpsiExt_cont : Continuous psiExt :=
    hpsi_cont.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) hclampT_mem
  let Xfn : ℝ → ℝ := fun Y => ∫ t in (0 : ℝ)..((Y - m) ^ ((1 : ℝ) / 4)), psiExt t
  have hXfn_eq : ∀ Y ∈ Set.Icc m Y₁, Xfn Y = xM m Y := fun Y hY_mem => by
    dsimp [Xfn, xM]
    apply intervalIntegral.integral_congr
    intro t ht
    have hT_nn : 0 ≤ (Y - m) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (sub_nonneg.mpr hY_mem.1) _
    have hT_le : (Y - m) ^ ((1 : ℝ) / 4) ≤ B :=
      Real.rpow_le_rpow (sub_nonneg.mpr hY_mem.1) (by linarith [hY_mem.2]) (by norm_num)
    rw [Set.uIcc_of_le hT_nn] at ht
    exact congrArg (psiLt (u m) m) (hclampT_eq t ⟨ht.1, ht.2.trans hT_le⟩)
  have hXfn_cont : ContinuousOn Xfn (Set.Icc m Y₁) := by
    have hprim : Continuous (fun T => ∫ t in (0 : ℝ)..T, psiExt t) :=
      intervalIntegral.continuous_primitive (fun a b => hpsiExt_cont.intervalIntegrable a b) 0
    have hrp : ContinuousOn (fun Y => (Y - m) ^ ((1 : ℝ) / 4)) (Set.Icc m Y₁) :=
      (continuousOn_id.sub continuousOn_const).rpow_const (fun _ _ => Or.inr (by norm_num))
    exact hprim.continuousOn.comp hrp (fun _ _ => Set.mem_univ _)
  have hXfn_mono : StrictMonoOn Xfn (Set.Icc m Y₁) := by
    intro a ha b hb hab
    set Ta := (a - m) ^ ((1 : ℝ) / 4)
    set Tb := (b - m) ^ ((1 : ℝ) / 4)
    have hTa_nn : 0 ≤ Ta := Real.rpow_nonneg (sub_nonneg.mpr ha.1) _
    have hTb_le : Tb ≤ B :=
      Real.rpow_le_rpow (sub_nonneg.mpr hb.1) (by linarith [hb.2]) (by norm_num)
    have hTab : Ta < Tb := Real.rpow_lt_rpow (sub_nonneg.mpr ha.1) (by linarith) (by norm_num)
    have hsplit : Xfn b - Xfn a = ∫ t in Ta..Tb, psiLt (u m) m t := by
      dsimp [Xfn]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hpsiExt_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 Ta)
        (hpsiExt_cont.intervalIntegrable (μ := MeasureTheory.volume) Ta Tb)
      have h2 : ∫ t in Ta..Tb, psiExt t = ∫ t in Ta..Tb, psiLt (u m) m t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hTab.le] at ht
        exact congrArg (psiLt (u m) m) (hclampT_eq t ⟨hTa_nn.trans ht.1, ht.2.trans hTb_le⟩)
      linarith
    have hpos : 0 < ∫ t in Ta..Tb, psiLt (u m) m t :=
      intervalIntegral.integral_pos hTab
        (hpsi_cont.mono (fun t ht => ⟨hTa_nn.trans ht.1, ht.2.trans hTb_le⟩))
        (fun t ht => (psiLt_bound (u_pos m) hm le_rfl (hTa_nn.trans ht.1.le)).1)
        ⟨Tb, ⟨hTab.le, le_rfl⟩, psiLt_pos (u_pos m) hm le_rfl (hTa_nn.trans_lt hTab)⟩
    linarith
  have hX0 : Xfn m = 0 := by simp [Xfn]
  set X₁ := xM m Y₁
  have hX1_eq : Xfn Y₁ = X₁ := hXfn_eq Y₁ ⟨hY.le, le_rfl⟩
  have hX₁_pos : 0 < X₁ := xM_pos hm hY
  obtain ⟨y, hy_cont, hy0, hyX, hy_Icc, hy_Ioo, hy_inv⟩ :=
    inv_on_Icc hY hX₁_pos hXfn_cont hXfn_mono hX0 hX1_eq
  let y' : ℝ → ℝ := fun x => pOfE (u m) (y x)
  have hu_gt : ∀ z, m < z → u m < u z := fun z hz => by dsimp [u]; nlinarith
  have hy_deriv_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) X₁, HasDerivAt y (y' x) x := by
    intro x hx
    have hyx : y x ∈ Set.Ioo m Y₁ := hy_Ioo x hx
    set T := (y x - m) ^ ((1 : ℝ) / 4)
    have hT_pos : 0 < T := Real.rpow_pos_of_pos (sub_pos.mpr hyx.1) _
    have hT_le : T ≤ B :=
      Real.rpow_le_rpow (sub_pos.mpr hyx.1).le (by linarith [hyx.2]) (by norm_num)
    have hT4 : T ^ 4 = y x - m := by
      dsimp [T]; rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hyx.1).le]; norm_num
    have hd_sub : HasDerivAt (fun z => z - m) 1 (y x) := (hasDerivAt_id (y x)).sub_const m
    have hd_T : HasDerivAt (fun z => (z - m) ^ ((1 : ℝ) / 4))
        (((1 : ℝ) / 4) * (y x - m) ^ ((1 : ℝ) / 4 - 1)) (y x) :=
      (hd_sub.rpow_const (Or.inl (sub_pos.mpr hyx.1).ne')).congr_deriv (by ring)
    have hd_prim : HasDerivAt (fun r => ∫ t in (0 : ℝ)..r, psiExt t) (psiExt T) T :=
      intervalIntegral.integral_hasDerivAt_right (hpsiExt_cont.intervalIntegrable 0 T)
        (hpsiExt_cont.stronglyMeasurableAtFilter _ _) hpsiExt_cont.continuousAt
    have hXd_raw := hd_prim.comp (y x) hd_T
    have hXd_val :
        psiExt T * (((1 : ℝ) / 4) * (y x - m) ^ ((1 : ℝ) / 4 - 1)) = phiE (u m) (y x) := by
      dsimp [psiExt]
      rw [hclampT_eq T ⟨hT_pos.le, hT_le⟩]
      simp only [psiLt, not_le.mpr hT_pos, ↓reduceIte]
      rw [hT4, show m + (y x - m) = y x by ring]
      have hpow : (y x - m) ^ ((1 : ℝ) / 4 - 1) = (T ^ 3)⁻¹ := by
        rw [show (1 : ℝ) / 4 - 1 = -((3 : ℝ) / 4) by norm_num, Real.rpow_neg (sub_pos.mpr hyx.1).le]
        congr 1
        dsimp [T]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hyx.1).le]
        norm_num
      rw [hpow]
      field_simp [hT_pos.ne']
    have hXd : HasDerivAt Xfn (phiE (u m) (y x)) (y x) := hXd_raw.congr_deriv hXd_val
    have hphi_ne : phiE (u m) (y x) ≠ 0 :=
      (one_div_pos.mpr (pOfE_pos (u_pos m) (hu_gt _ hyx.1))).ne'
    have hd := hy_inv x hx (phiE (u m) (y x)) hphi_ne hXd
    have hinv : (phiE (u m) (y x))⁻¹ = y' x := by dsimp [phiE, y']; simp
    rwa [hinv] at hd
  have hy'_cont : ContinuousOn y' (Set.Icc 0 X₁) := by
    have hp_cont : ContinuousOn (pOfE (u m)) (Set.Icc m Y₁) := by
      have hu_c : ContinuousOn u (Set.Icc m Y₁) :=
        continuousOn_const.add (continuousOn_id.pow 2)
      have hdiv_c : ContinuousOn (fun s => u s / u m) (Set.Icc m Y₁) := hu_c.div_const (u m)
      have hr1 : ContinuousOn (fun s => (u s / u m) ^ ((4 : ℝ) / 3) - 1) (Set.Icc m Y₁) :=
        (hdiv_c.rpow_const (fun _ _ => Or.inr (by norm_num))).sub continuousOn_const
      exact hu_c.mul (hr1.rpow_const (fun _ _ => Or.inr (by norm_num)))
    exact hp_cont.comp hy_cont.continuousOn (fun x hx => (hy_Icc x hx).1)
  have hb_cont : ContinuousOn (fun x => Lp (y x) (y' x)) (Set.Icc 0 X₁) := by
    have hL_c : ContinuousOn (fun x => L (y x) (y' x)) (Set.Icc 0 X₁) :=
      (((continuousOn_const.add (hy_cont.continuousOn.pow 2)).pow 4).add
        (hy'_cont.pow 4)).rpow_const
        (fun _ _ => Or.inr (by norm_num))
    exact (hy'_cont.pow 3).div (hL_c.pow 3) (fun x _ => (pow_pos (L_pos _ _) 3).ne')
  have hLy_cont : ContinuousOn (fun x => Ly (y x) (y' x)) (Set.Icc 0 X₁) := by
    have hL_c : ContinuousOn (fun x => L (y x) (y' x)) (Set.Icc 0 X₁) :=
      (((continuousOn_const.add (hy_cont.continuousOn.pow 2)).pow 4).add
        (hy'_cont.pow 4)).rpow_const
        (fun _ _ => Or.inr (by norm_num))
    exact ((continuousOn_const.mul hy_cont.continuousOn).mul
      ((continuousOn_const.add (hy_cont.continuousOn.pow 2)).pow 3)).div (hL_c.pow 3)
      (fun x _ => (pow_pos (L_pos _ _) 3).ne')
  have hb_deriv_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) X₁,
      HasDerivAt (fun s => Lp (y s) (y' s)) (Ly (y x) (y' x)) x := by
    intro x hx
    have hyx : y x ∈ Set.Ioo m Y₁ := hy_Ioo x hx
    have hcomp := (hasDerivAt_bOfE (u_pos m) (hu_gt _ hyx.1)).comp x (hy_deriv_Ioo x hx)
    have hsimp : (Ly (y x) (pOfE (u m) (y x)) / pOfE (u m) (y x)) * y' x = Ly (y x) (y' x) := by
      dsimp [y']
      exact div_mul_cancel₀ _ (pOfE_pos (u_pos m) (hu_gt _ hyx.1)).ne'
    have hcomp' := hcomp.congr_deriv hsimp
    have hev : (fun s => Lp (y s) (y' s)) =ᶠ[nhds x]
        (fun s => (1 - (u m / u (y s)) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
      exact Lp_pOfE (u_pos m) (hu_gt _ (hy_Ioo s hs).1)
    exact hcomp'.congr_of_eventuallyEq hev
  refine ⟨{
    y := y
    y' := y'
    hy_cont := hy_cont.continuousOn
    hy'_cont := hy'_cont
    hy_deriv := hasDerivWithinAt_Icc_of_Ioo hX₁_pos hy_cont.continuousOn hy'_cont hy_deriv_Ioo
    hb_deriv := hasDerivWithinAt_Icc_of_Ioo hX₁_pos hb_cont hLy_cont hb_deriv_Ioo
  }, hy0, ?_, hyX, ?_⟩
  · dsimp [y']; rw [hy0]; exact pOfE_self m
  · intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · change m < y X₁; rw [hyX]; exact hY
    · exact (hy_Ioo x ⟨hx.1, hlt⟩).1

-- Small-E upper bound for ∫ y₀..y₁ phiE E s
private lemma phiE_small_E_bound {E y₀ y₁ : ℝ} (hE : 0 < E) (hE2 : E ≤ 1 / 2) (hy : y₀ < y₁) :
    (∫ s in y₀..y₁, phiE E s) ≤ (y₁ - y₀) * (2 * E) ^ ((1 : ℝ) / 4) := by
  have hEu : ∀ y ∈ Set.Icc y₀ y₁, E < u y := fun y _ => by linarith [u_ge_one y]
  have hphi_c : ContinuousOn (phiE E) (Set.Icc y₀ y₁) := phiE_continuousOn hE hEu
  have hpt : ∀ s ∈ Set.Icc y₀ y₁, phiE E s ≤ (2 * E) ^ ((1 : ℝ) / 4) := fun s _ => by
    have h1 : 1 / E ≤ u s / E := div_le_div_of_nonneg_right (u_ge_one s) hE.le
    have h2 : 1 / (2 * E) ≤ 1 / E - 1 := by
      have hge2 : 2 ≤ 1 / E := by rw [le_div_iff₀ hE]; linarith
      have h2e : 1 / (2 * E) = (1 / E) / 2 := by field_simp [hE.ne']
      linarith
    have h3 : 1 / (2 * E) ≤ (u s / E) ^ ((4 : ℝ) / 3) - 1 := by
      have hr1 : (1 / E) ^ ((4 : ℝ) / 3) ≤ (u s / E) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have hr2 : 1 / E - 1 ≤ (1 / E) ^ ((4 : ℝ) / 3) - 1 := by
        have hpos2 : 0 < 1 / (2 * E) := div_pos one_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hE)
        have := rpow_four_thirds_sub_one_ge (z := 1 / E - 1) (by linarith)
        simpa using this
      linarith
    have h4 : (1 / (2 * E)) ^ ((1 : ℝ) / 4) ≤ ((u s / E) ^ ((4 : ℝ) / 3) - 1) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    have h5 : (1 / (2 * E)) ^ ((1 : ℝ) / 4) ≤ pOfE E s := by
      dsimp [pOfE]
      have hpos4 : 0 ≤ (1 / (2 * E)) ^ ((1 : ℝ) / 4) := by positivity
      nlinarith [u_ge_one s]
    have h6 : phiE E s ≤ 1 / (1 / (2 * E)) ^ ((1 : ℝ) / 4) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _) h5
    refine h6.trans_eq ?_
    rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow, one_div_one_div]
  have hmono := intervalIntegral.integral_mono_on hy.le
    (hphi_c.intervalIntegrable_of_Icc hy.le)
    (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono

-- Symmetry of ∫ y₀..0 phiE E s for y₀ < 0
private lemma integral_phiE_neg_pos {E y₀ y₁ : ℝ} (hE : 0 < E) (hE1 : E < 1)
    (hy₀ : y₀ < 0) (hy₁ : 0 < y₁) :
    (∫ s in y₀..y₁, phiE E s) =
      (∫ t in (0 : ℝ)..((-y₀) ^ ((1 : ℝ) / 4)), psiLt E 0 t) +
      (∫ t in (0 : ℝ)..(y₁ ^ ((1 : ℝ) / 4)), psiLt E 0 t) := by
  have hEu : ∀ s ∈ Set.Icc y₀ y₁, E < u s := fun s _ => lt_of_lt_of_le hE1 (u_ge_one s)
  have hphi_c : ContinuousOn (phiE E) (Set.Icc y₀ y₁) := phiE_continuousOn hE hEu
  have hsplit : (∫ s in y₀..y₁, phiE E s) =
      (∫ s in y₀..0, phiE E s) + (∫ s in (0 : ℝ)..y₁, phiE E s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hphi_c.mono (Set.Icc_subset_Icc_right hy₁.le)).intervalIntegrable_of_Icc hy₀.le)
      ((hphi_c.mono (Set.Icc_subset_Icc_left hy₀.le)).intervalIntegrable_of_Icc hy₁.le)).symm
  have hneg : (∫ s in y₀..0, phiE E s) = ∫ s in (0 : ℝ)..(-y₀), phiE E s := by
    have heven : ∀ s, phiE E (-s) = phiE E s := fun s => by dsimp [phiE, pOfE]; rw [u_neg]
    have hcomp := intervalIntegral.integral_comp_neg (f := phiE E) (a := (0 : ℝ)) (b := -y₀)
    simp only [heven, neg_zero, neg_neg] at hcomp
    exact hcomp.symm
  have hE_u0 : E < u 0 := by simpa [u] using hE1
  rw [hsplit, hneg,
    integral_phiE_eq_psiLt hE le_rfl (neg_pos.mpr hy₀) hE_u0,
    integral_phiE_eq_psiLt hE le_rfl hy₁ hE_u0]
  simp

-- Flat-glued E = 1 solution when yA ≥ 0, yB > 0, xM 0 yA + xM 0 yB ≤ Δ
private lemma exists_elSolution_flat_pos {Δ yA yB : ℝ} (hyA : 0 ≤ yA) (hyB : 0 < yB)
    (hle : xM 0 yA + xM 0 yB ≤ Δ) :
    ∃ sol : ELSolution 0 Δ, sol.y 0 = yA ∧ sol.y Δ = yB := by
  have hXB : 0 < xM 0 yB := xM_pos le_rfl hyB
  obtain ⟨sB, hsB0, hsB0', hsB1, _⟩ := elAscending le_rfl hyB
  rcases eq_or_lt_of_le hyA with rfl | hyAp
  · rw [xM_self, zero_add] at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨sB, hsB0, hsB1⟩
    · have hmid : 0 < Δ - xM 0 yB := sub_pos.mpr hlt
      let sR := elCast (by ring : 0 + (Δ - xM 0 yB) = Δ - xM 0 yB)
        (by ring : xM 0 yB + (Δ - xM 0 yB) = Δ) (elShift (Δ - xM 0 yB) sB)
      have hsR_y : sR.y (Δ - xM 0 yB) = 0 := by
        dsimp [sR, elCast, elShift]; rw [sub_self]; exact hsB0
      have hsR_y' : sR.y' (Δ - xM 0 yB) = 0 := by
        dsimp [sR, elCast, elShift]; rw [sub_self]; exact hsB0'
      have hsR_end : sR.y Δ = yB := by
        dsimp [sR, elCast, elShift]
        rw [show Δ - (Δ - xM 0 yB) = xM 0 yB by ring]; exact hsB1
      let sol := elGlue hmid (by linarith : Δ - xM 0 yB < Δ) (elZero 0 (Δ - xM 0 yB)) sR
        (by simpa [elZero] using hsR_y.symm) (by simpa [elZero] using hsR_y'.symm)
      exact ⟨sol, by simp [sol, elGlue, elZero, hmid.le], by
        simp [sol, elGlue, not_le.mpr (by linarith : Δ - xM 0 yB < Δ), hsR_end]⟩
  · have hXA : 0 < xM 0 yA := xM_pos le_rfl hyAp
    obtain ⟨sA, hsA0, hsA0', hsA1, _⟩ := elAscending le_rfl hyAp
    let sL := elReflect sA
    have hsL0 : sL.y 0 = yA := by dsimp [sL, elReflect]; simpa using hsA1
    have hsL_end : sL.y (xM 0 yA) = 0 := by dsimp [sL, elReflect]; simpa using hsA0
    have hsL_end' : sL.y' (xM 0 yA) = 0 := by dsimp [sL, elReflect]; simpa using hsA0'
    rcases eq_or_lt_of_le hle with rfl | hlt
    · let sR := elCast (by ring : 0 + xM 0 yA = xM 0 yA)
        (by ring : xM 0 yB + xM 0 yA = xM 0 yA + xM 0 yB) (elShift (xM 0 yA) sB)
      have hsR0 : sR.y (xM 0 yA) = 0 := by
        dsimp [sR, elCast, elShift]; rw [sub_self]; exact hsB0
      have hsR0' : sR.y' (xM 0 yA) = 0 := by
        dsimp [sR, elCast, elShift]; rw [sub_self]; exact hsB0'
      have hsR1 : sR.y (xM 0 yA + xM 0 yB) = yB := by
        dsimp [sR, elCast, elShift]
        rw [show xM 0 yA + xM 0 yB - xM 0 yA = xM 0 yB by ring]; exact hsB1
      let sol := elGlue hXA (by linarith) sL sR (hsL_end.trans hsR0.symm)
        (hsL_end'.trans hsR0'.symm)
      exact ⟨sol, by simp [sol, elGlue, hXA.le, hsL0], by
        simp [sol, elGlue, not_le.mpr (by linarith : xM 0 yA < xM 0 yA + xM 0 yB), hsR1]⟩
    · have hm1 : xM 0 yA < Δ - xM 0 yB := by linarith
      have hm2 : Δ - xM 0 yB < Δ := by linarith
      let sLM := elGlue hXA hm1 sL (elZero (xM 0 yA) (Δ - xM 0 yB))
        (by simpa [elZero] using hsL_end) (by simpa [elZero] using hsL_end')
      let sR := elCast (by ring : 0 + (Δ - xM 0 yB) = Δ - xM 0 yB)
        (by ring : xM 0 yB + (Δ - xM 0 yB) = Δ) (elShift (Δ - xM 0 yB) sB)
      have hsR0 : sR.y (Δ - xM 0 yB) = 0 := by
        dsimp [sR, elCast, elShift]; rw [sub_self]; exact hsB0
      have hsR0' : sR.y' (Δ - xM 0 yB) = 0 := by
        dsimp [sR, elCast, elShift]; rw [sub_self]; exact hsB0'
      have hsR1 : sR.y Δ = yB := by
        dsimp [sR, elCast, elShift]
        rw [show Δ - (Δ - xM 0 yB) = xM 0 yB by ring]; exact hsB1
      let sol := elGlue (hXA.trans hm1) hm2 sLM sR
        (by simp [sLM, elGlue, elZero, not_le.mpr hm1, hsR0])
        (by simp [sLM, elGlue, elZero, not_le.mpr hm1, hsR0'])
      exact ⟨sol, by simp [sol, sLM, elGlue, hXA.le, (hXA.trans hm1).le, hsL0],
        by simp [sol, elGlue, not_le.mpr hm2, hsR1]⟩

-- Subcase y₀ < 0 < y₁
private lemma exists_elSolution_neg {Δ y₀ y₁ : ℝ} (hΔ : 0 < Δ) (hy₀_neg : y₀ < 0) (hy₁ : 0 < y₁) :
    ∃ sol : ELSolution 0 Δ, sol.y 0 = y₀ ∧ sol.y Δ = y₁ := by
  set B := xM 0 (-y₀) + xM 0 y₁
  have hXA : 0 < xM 0 (-y₀) := xM_pos le_rfl (neg_pos.mpr hy₀_neg)
  have hXB : 0 < xM 0 y₁ := xM_pos le_rfl hy₁
  rcases lt_or_ge Δ B with hltB | hgeB
  · let δ := min ((1 : ℝ) / 2) ((Δ / (2 * (y₁ - y₀))) ^ 4 / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by
      have hsub : 0 < y₁ - y₀ := by linarith
      positivity)
    have hδ_le2 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_lt1 : δ < 1 := by linarith
    let Mfn : ℝ → ℝ := fun E =>
      (∫ t in (0 : ℝ)..((-y₀) ^ ((1 : ℝ) / 4)), psiLt E 0 t) +
      (∫ t in (0 : ℝ)..(y₁ ^ ((1 : ℝ) / 4)), psiLt E 0 t)
    have hM_cont : ContinuousOn Mfn (Set.Icc δ 1) := by
      have hu0 : u 0 = 1 := by simp [u]
      have h1 : ContinuousOn (fun E => ∫ t in (0 : ℝ)..((-y₀) ^ ((1 : ℝ) / 4)), psiLt E 0 t)
          (Set.Icc δ 1) :=
        continuousOn_intervalIntegral_param hδ_lt1.le (Real.rpow_nonneg (by linarith) _)
          continuousOn_const (fun _ _ => ⟨Real.rpow_nonneg (by linarith) _, le_rfl⟩)
          (by rw [← hu0]; exact psiLt_continuousOn_E hδ_pos le_rfl)
      have h2 : ContinuousOn (fun E => ∫ t in (0 : ℝ)..(y₁ ^ ((1 : ℝ) / 4)), psiLt E 0 t)
          (Set.Icc δ 1) :=
        continuousOn_intervalIntegral_param hδ_lt1.le (Real.rpow_nonneg hy₁.le _)
          continuousOn_const (fun _ _ => ⟨Real.rpow_nonneg hy₁.le _, le_rfl⟩)
          (by rw [← hu0]; exact psiLt_continuousOn_E hδ_pos le_rfl)
      exact h1.add h2
    have hM_δ : Mfn δ < Δ := by
      dsimp [Mfn]
      rw [← integral_phiE_neg_pos hδ_pos hδ_lt1 hy₀_neg hy₁]
      have hbd := phiE_small_E_bound hδ_pos hδ_le2 (by linarith : y₀ < y₁)
      have h2δ : 2 * δ ≤ (Δ / (2 * (y₁ - y₀))) ^ 4 := by
        have := min_le_right ((1 : ℝ) / 2) ((Δ / (2 * (y₁ - y₀))) ^ 4 / 2); linarith
      have hrp : (2 * δ) ^ ((1 : ℝ) / 4) ≤ Δ / (2 * (y₁ - y₀)) := by
        have := Real.rpow_le_rpow (by positivity) h2δ (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have hpow : ((Δ / (2 * (y₁ - y₀))) ^ 4) ^ ((1 : ℝ) / 4) = Δ / (2 * (y₁ - y₀)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by
            have hsub : 0 < y₁ - y₀ := by linarith
            positivity)]
          norm_num
        rwa [hpow] at this
      have hmul : (y₁ - y₀) * (2 * δ) ^ ((1 : ℝ) / 4) ≤ Δ / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hrp (by linarith : 0 ≤ y₁ - y₀)
        have h2 : (y₁ - y₀) * (Δ / (2 * (y₁ - y₀))) = Δ / 2 := by
          field_simp [(by linarith : y₁ - y₀ ≠ 0)]
        linarith
      linarith
    have hM_1 : Mfn 1 = B := by dsimp [Mfn, B, xM]; simp [u]
    obtain ⟨E, hE_mem, hME⟩ := intermediate_value_Icc hδ_lt1.le hM_cont
      (⟨hM_δ.le, by rw [hM_1]; exact hltB.le⟩ : Δ ∈ Set.Icc (Mfn δ) (Mfn 1))
    have hE_pos : 0 < E := hδ_pos.trans_le hE_mem.1
    have hE_lt1 : E < 1 := lt_of_le_of_ne hE_mem.2 (fun hEq => by subst hEq; linarith [hM_1])
    have hInt_eq : (∫ s in y₀..y₁, phiE E s) = Δ := by
      rw [integral_phiE_neg_pos hE_pos hE_lt1 hy₀_neg hy₁]; exact hME
    obtain ⟨sol, hs0, hs1⟩ := elMonotone hE_pos (by linarith : y₀ < y₁)
      (fun y _ => lt_of_lt_of_le hE_lt1 (u_ge_one y))
    exact ⟨elCast rfl hInt_eq sol, hs0, by dsimp [elCast]; rw [← hInt_eq]; exact hs1⟩
  · obtain ⟨sA, hsA0, hsA0', hsA1, _⟩ := elAscending le_rfl (neg_pos.mpr hy₀_neg)
    obtain ⟨sB, hsB0, hsB0', hsB1, _⟩ := elAscending le_rfl hy₁
    let sL := elNegate (elReflect sA)
    have hsL0 : sL.y 0 = y₀ := by
      dsimp [sL, elNegate, elReflect]; rw [sub_zero, zero_add, hsA1]; ring
    have hsL_end : sL.y (xM 0 (-y₀)) = 0 := by
      dsimp [sL, elNegate, elReflect]; simpa using hsA0
    have hsL_end' : sL.y' (xM 0 (-y₀)) = 0 := by
      dsimp [sL, elNegate, elReflect]; simpa using hsA0'
    rcases eq_or_lt_of_le hgeB with hΔB | hlt
    · subst hΔB
      let sR := elCast (by ring : 0 + xM 0 (-y₀) = xM 0 (-y₀))
        (by ring : xM 0 y₁ + xM 0 (-y₀) = xM 0 (-y₀) + xM 0 y₁) (elShift (xM 0 (-y₀)) sB)
      have hsR0 : sR.y (xM 0 (-y₀)) = 0 := by
        dsimp [sR, elCast, elShift]; rw [sub_self]; exact hsB0
      have hsR0' : sR.y' (xM 0 (-y₀)) = 0 := by
        dsimp [sR, elCast, elShift]; rw [sub_self]; exact hsB0'
      have hsR1 : sR.y (xM 0 (-y₀) + xM 0 y₁) = y₁ := by
        dsimp [sR, elCast, elShift]
        rw [show xM 0 (-y₀) + xM 0 y₁ - xM 0 (-y₀) = xM 0 y₁ by ring]; exact hsB1
      have hlt_B : xM 0 (-y₀) < xM 0 (-y₀) + xM 0 y₁ := by linarith
      let sol := elGlue hXA hlt_B sL sR (hsL_end.trans hsR0.symm) (hsL_end'.trans hsR0'.symm)
      exact ⟨sol, by simp [sol, elGlue, hXA.le, hsL0],
        by simp [sol, elGlue, B, not_le.mpr hlt_B, hsR1]⟩
    · have hm1 : xM 0 (-y₀) < Δ - xM 0 y₁ := by dsimp [B] at hlt; linarith
      have hm2 : Δ - xM 0 y₁ < Δ := by linarith
      let sLM := elGlue hXA hm1 sL (elZero (xM 0 (-y₀)) (Δ - xM 0 y₁))
        (by simpa [elZero] using hsL_end) (by simpa [elZero] using hsL_end')
      let sR := elCast (by ring : 0 + (Δ - xM 0 y₁) = Δ - xM 0 y₁)
        (by ring : xM 0 y₁ + (Δ - xM 0 y₁) = Δ) (elShift (Δ - xM 0 y₁) sB)
      have hsR0 : sR.y (Δ - xM 0 y₁) = 0 := by
        dsimp [sR, elCast, elShift]; rw [sub_self]; exact hsB0
      have hsR0' : sR.y' (Δ - xM 0 y₁) = 0 := by
        dsimp [sR, elCast, elShift]; rw [sub_self]; exact hsB0'
      have hsR1 : sR.y Δ = y₁ := by
        dsimp [sR, elCast, elShift]
        rw [show Δ - (Δ - xM 0 y₁) = xM 0 y₁ by ring]; exact hsB1
      let sol := elGlue (hXA.trans hm1) hm2 sLM sR
        (by simp [sLM, elGlue, elZero, not_le.mpr hm1, hsR0])
        (by simp [sLM, elGlue, elZero, not_le.mpr hm1, hsR0'])
      exact ⟨sol, by simp [sol, sLM, elGlue, hXA.le, (hXA.trans hm1).le, hsL0],
        by simp [sol, elGlue, not_le.mpr hm2, hsR1]⟩

-- Subcase y₀ = 0 < y₁
private lemma exists_elSolution_zero {Δ y₁ : ℝ} (hΔ : 0 < Δ) (hy₁ : 0 < y₁) :
    ∃ sol : ELSolution 0 Δ, sol.y 0 = 0 ∧ sol.y Δ = y₁ := by
  rcases lt_or_ge Δ (xM 0 y₁) with hlt | hge
  · let δ := min ((1 : ℝ) / 2) ((Δ / (2 * y₁)) ^ 4 / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le2 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_lt1 : δ < 1 := by linarith
    let Mfn : ℝ → ℝ := fun E => ∫ t in (0 : ℝ)..(y₁ ^ ((1 : ℝ) / 4)), psiLt E 0 t
    have hM_cont : ContinuousOn Mfn (Set.Icc δ 1) := by
      have hu0 : u 0 = 1 := by simp [u]
      exact continuousOn_intervalIntegral_param hδ_lt1.le (Real.rpow_nonneg hy₁.le _)
        continuousOn_const (fun _ _ => ⟨Real.rpow_nonneg hy₁.le _, le_rfl⟩)
        (by rw [← hu0]; exact psiLt_continuousOn_E hδ_pos le_rfl)
    have hM_δ : Mfn δ < Δ := by
      have hE_u0 : δ < u 0 := by simpa [u] using hδ_lt1
      have hrew : Mfn δ = ∫ s in (0 : ℝ)..y₁, phiE δ s := by
        have := integral_phiE_eq_psiLt hδ_pos le_rfl hy₁ hE_u0
        rw [sub_zero] at this; exact this.symm
      rw [hrew]
      have hbd := phiE_small_E_bound hδ_pos hδ_le2 hy₁
      have h2δ : 2 * δ ≤ (Δ / (2 * y₁)) ^ 4 := by
        have := min_le_right ((1 : ℝ) / 2) ((Δ / (2 * y₁)) ^ 4 / 2); linarith
      have hrp : (2 * δ) ^ ((1 : ℝ) / 4) ≤ Δ / (2 * y₁) := by
        have := Real.rpow_le_rpow (by positivity) h2δ (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have hpow : ((Δ / (2 * y₁)) ^ 4) ^ ((1 : ℝ) / 4) = Δ / (2 * y₁) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rwa [hpow] at this
      have hmul : y₁ * (2 * δ) ^ ((1 : ℝ) / 4) ≤ Δ / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hrp hy₁.le
        have h2 : y₁ * (Δ / (2 * y₁)) = Δ / 2 := by field_simp [hy₁.ne']
        linarith
      linarith
    have hM_1 : Mfn 1 = xM 0 y₁ := by dsimp [Mfn, xM]; simp [u]
    obtain ⟨E, hE_mem, hME⟩ := intermediate_value_Icc hδ_lt1.le hM_cont
      (⟨hM_δ.le, by rw [hM_1]; exact hlt.le⟩ : Δ ∈ Set.Icc (Mfn δ) (Mfn 1))
    have hE_pos : 0 < E := hδ_pos.trans_le hE_mem.1
    have hE_lt1 : E < 1 := lt_of_le_of_ne hE_mem.2 (fun hEq => by subst hEq; linarith [hM_1])
    have hInt_eq : (∫ s in (0 : ℝ)..y₁, phiE E s) = Δ := by
      have hE_u0 : E < u 0 := by simpa [u] using hE_lt1
      have h1 := integral_phiE_eq_psiLt hE_pos le_rfl hy₁ hE_u0
      rw [sub_zero] at h1
      exact h1.trans hME
    obtain ⟨sol, hs0, hs1⟩ := elMonotone hE_pos hy₁ (fun y _ => lt_of_lt_of_le hE_lt1 (u_ge_one y))
    exact ⟨elCast rfl hInt_eq sol, hs0, by dsimp [elCast]; rw [← hInt_eq]; exact hs1⟩
  · exact exists_elSolution_flat_pos le_rfl hy₁ (by rw [xM_self, zero_add]; exact hge)

-- Subcase 0 < y₀ ≤ y₁
private lemma exists_elSolution_pos {Δ y₀ y₁ : ℝ} (hΔ : 0 < Δ) (hy₀_pos : 0 < y₀)
    (hy₀_hi : y₀ ≤ y₁) :
    ∃ sol : ELSolution 0 Δ, sol.y 0 = y₀ ∧ sol.y Δ = y₁ := by
  have hy₁ : 0 < y₁ := hy₀_pos.trans_le hy₀_hi
  set A := xM y₀ y₁
  set B := xM 0 y₀ + xM 0 y₁
  rcases lt_trichotomy Δ A with hltA | hΔA | hgtA
  · have hy_lt : y₀ < y₁ := lt_of_le_of_ne hy₀_hi (fun hEq => by
      subst hEq; dsimp [A] at hltA; rw [xM_self] at hltA; linarith)
    let δ := min ((1 : ℝ) / 2) ((Δ / (2 * (y₁ - y₀))) ^ 4 / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by
      have hsub : 0 < y₁ - y₀ := sub_pos.mpr hy_lt
      positivity)
    have hδ_le2 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_lt_u : δ < u y₀ := lt_of_le_of_lt hδ_le2 (by linarith [u_ge_one y₀])
    let Mfn : ℝ → ℝ := fun E => ∫ t in (0 : ℝ)..((y₁ - y₀) ^ ((1 : ℝ) / 4)), psiLt E y₀ t
    have hM_cont : ContinuousOn Mfn (Set.Icc δ (u y₀)) :=
      continuousOn_intervalIntegral_param hδ_lt_u.le (Real.rpow_nonneg (sub_pos.mpr hy_lt).le _)
        continuousOn_const (fun _ _ => ⟨Real.rpow_nonneg (sub_pos.mpr hy_lt).le _, le_rfl⟩)
        (psiLt_continuousOn_E hδ_pos hy₀_pos.le)
    have hM_δ : Mfn δ < Δ := by
      dsimp [Mfn]
      rw [← integral_phiE_eq_psiLt hδ_pos hy₀_pos.le hy_lt hδ_lt_u]
      have hbd := phiE_small_E_bound hδ_pos hδ_le2 hy_lt
      have h2δ : 2 * δ ≤ (Δ / (2 * (y₁ - y₀))) ^ 4 := by
        have := min_le_right ((1 : ℝ) / 2) ((Δ / (2 * (y₁ - y₀))) ^ 4 / 2); linarith
      have hrp : (2 * δ) ^ ((1 : ℝ) / 4) ≤ Δ / (2 * (y₁ - y₀)) := by
        have := Real.rpow_le_rpow (by positivity) h2δ (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have hpow : ((Δ / (2 * (y₁ - y₀))) ^ 4) ^ ((1 : ℝ) / 4) = Δ / (2 * (y₁ - y₀)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by
            have : 0 < y₁ - y₀ := sub_pos.mpr hy_lt; positivity)]
          norm_num
        rwa [hpow] at this
      have hmul : (y₁ - y₀) * (2 * δ) ^ ((1 : ℝ) / 4) ≤ Δ / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hrp (sub_pos.mpr hy_lt).le
        have h2 : (y₁ - y₀) * (Δ / (2 * (y₁ - y₀))) = Δ / 2 := by
          field_simp [(sub_pos.mpr hy_lt).ne']
        linarith
      linarith
    have hM_top : Mfn (u y₀) = A := rfl
    obtain ⟨E, hE_mem, hME⟩ := intermediate_value_Icc hδ_lt_u.le hM_cont
      (⟨hM_δ.le, by rw [hM_top]; exact hltA.le⟩ : Δ ∈ Set.Icc (Mfn δ) (Mfn (u y₀)))
    have hE_pos : 0 < E := hδ_pos.trans_le hE_mem.1
    have hE_lt : E < u y₀ := lt_of_le_of_ne hE_mem.2 (fun hEq => by subst hEq; linarith [hM_top])
    have hInt_eq : (∫ s in y₀..y₁, phiE E s) = Δ := by
      rw [integral_phiE_eq_psiLt hE_pos hy₀_pos.le hy_lt hE_lt]; exact hME
    obtain ⟨sol, hs0, hs1⟩ := elMonotone hE_pos hy_lt
      (fun y hy => lt_of_lt_of_le hE_lt (by dsimp [u]; nlinarith [hy₀_pos, hy.1]))
    exact ⟨elCast rfl hInt_eq sol, hs0, by dsimp [elCast]; rw [← hInt_eq]; exact hs1⟩
  · subst hΔA
    have hy_lt : y₀ < y₁ := lt_of_le_of_ne hy₀_hi (fun hEq => by
      subst hEq; dsimp [A] at hΔ; rw [xM_self] at hΔ; linarith)
    obtain ⟨sol, hs0, _, hs1, _⟩ := elAscending hy₀_pos.le hy_lt
    exact ⟨sol, hs0, hs1⟩
  · rcases lt_or_ge Δ B with hltB | hgeB
    · let Wfn : ℝ → ℝ := fun m => xM m y₀ + xM m y₁
      have hW_cont : ContinuousOn Wfn (Set.Icc 0 y₀) :=
        (xM_continuousOn_m hy₀_pos.le le_rfl).add (xM_continuousOn_m hy₀_pos.le hy₀_hi)
      have hW0 : Wfn 0 = B := rfl
      have hWy₀ : Wfn y₀ = A := by dsimp [Wfn, A]; rw [xM_self, zero_add]
      obtain ⟨m, hm_mem, hWm⟩ := intermediate_value_Icc' hy₀_pos.le hW_cont
        (⟨by rw [hWy₀]; exact hgtA.le, by rw [hW0]; exact hltB.le⟩ : Δ ∈ Set.Icc (Wfn y₀) (Wfn 0))
      have hm_pos : 0 < m := lt_of_le_of_ne hm_mem.1 (fun hEq => by
        rw [← hEq, hW0] at hWm; linarith)
      have hm_lt : m < y₀ := lt_of_le_of_ne hm_mem.2 (fun hEq => by
        rw [hEq, hWy₀] at hWm; linarith)
      have hXA : 0 < xM m y₀ := xM_pos hm_pos.le hm_lt
      have hXB : 0 < xM m y₁ := xM_pos hm_pos.le (hm_lt.trans_le hy₀_hi)
      obtain ⟨sA, hsA0, hsA0', hsA1, _⟩ := elAscending hm_pos.le hm_lt
      obtain ⟨sB, hsB0, hsB0', hsB1, _⟩ := elAscending hm_pos.le (hm_lt.trans_le hy₀_hi)
      let sL := elReflect sA
      have hsL0 : sL.y 0 = y₀ := by dsimp [sL, elReflect]; simpa using hsA1
      have hsL_end : sL.y (xM m y₀) = m := by dsimp [sL, elReflect]; simpa using hsA0
      have hsL_end' : sL.y' (xM m y₀) = 0 := by dsimp [sL, elReflect]; simpa using hsA0'
      let sR := elCast (by ring : 0 + xM m y₀ = xM m y₀)
        (by dsimp [Wfn] at hWm; linarith : xM m y₁ + xM m y₀ = Δ) (elShift (xM m y₀) sB)
      have hsR0 : sR.y (xM m y₀) = m := by
        dsimp [sR, elCast, elShift]; rw [sub_self]; exact hsB0
      have hsR0' : sR.y' (xM m y₀) = 0 := by
        dsimp [sR, elCast, elShift]; rw [sub_self]; exact hsB0'
      have hsR1 : sR.y Δ = y₁ := by
        dsimp [sR, elCast, elShift]
        have hsub : Δ - xM m y₀ = xM m y₁ := by dsimp [Wfn] at hWm; linarith
        rw [hsub]; exact hsB1
      have hlt_Δ : xM m y₀ < Δ := by dsimp [Wfn] at hWm; linarith
      let sol := elGlue hXA hlt_Δ sL sR (hsL_end.trans hsR0.symm) (hsL_end'.trans hsR0'.symm)
      exact ⟨sol, by simp [sol, elGlue, hXA.le, hsL0],
        by simp [sol, elGlue, not_le.mpr hlt_Δ, hsR1]⟩
    · exact exists_elSolution_flat_pos hy₀_pos.le hy₁ hgeB

-- Complete standard-case existence: Δ > 0, y₁ > 0, -y₁ ≤ y₀ ≤ y₁
private lemma exists_elSolution_std {Δ y₀ y₁ : ℝ} (hΔ : 0 < Δ) (hy₁ : 0 < y₁)
    (_hy₀_lo : -y₁ ≤ y₀) (hy₀_hi : y₀ ≤ y₁) :
    ∃ sol : ELSolution 0 Δ, sol.y 0 = y₀ ∧ sol.y Δ = y₁ := by
  rcases lt_trichotomy y₀ 0 with hy₀_neg | rfl | hy₀_pos
  · exact exists_elSolution_neg hΔ hy₀_neg hy₁
  · exact exists_elSolution_zero hΔ hy₁
  · exact exists_elSolution_pos hΔ hy₀_pos hy₀_hi


-- -----------------------------------------------------------------------------
-- Part 4: Full existence & uniqueness of minimizing geodesics and disproof
-- -----------------------------------------------------------------------------

private lemma exists_elSolution_zero_base {Δ : ℝ} (hΔ : 0 < Δ) (y₀ y₁ : ℝ) :
    ∃ sol : ELSolution 0 Δ, sol.y 0 = y₀ ∧ sol.y Δ = y₁ := by
  have hle_case : ∀ (a b : ℝ), |a| ≤ |b| →
      ∃ sol : ELSolution 0 Δ, sol.y 0 = a ∧ sol.y Δ = b := by
    intro a b hab
    rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · have hab' : |(-a)| ≤ -b := by
        rw [abs_neg]; rwa [abs_of_neg hb_neg] at hab
      obtain ⟨hlo, hhi⟩ := abs_le.mp hab'
      obtain ⟨sol, hs0, hs1⟩ := exists_elSolution_std hΔ (neg_pos.mpr hb_neg) hlo hhi
      exact ⟨elNegate sol, by dsimp [elNegate]; rw [hs0]; ring,
        by dsimp [elNegate]; rw [hs1]; ring⟩
    · simp only [abs_zero] at hab
      have ha0 : a = 0 := abs_eq_zero.mp (le_antisymm hab (abs_nonneg a))
      subst ha0
      exact ⟨elZero 0 Δ, rfl, rfl⟩
    · have hab' : |a| ≤ b := by rwa [abs_of_pos hb_pos] at hab
      obtain ⟨hlo, hhi⟩ := abs_le.mp hab'
      exact exists_elSolution_std hΔ hb_pos hlo hhi
  rcases le_or_gt |y₀| |y₁| with hle | hgt
  · exact hle_case y₀ y₁ hle
  · obtain ⟨sol, hs0, hs1⟩ := hle_case y₁ y₀ hgt.le
    exact ⟨elReflect sol, by dsimp [elReflect]; simpa using hs1,
      by dsimp [elReflect]; simpa using hs0⟩

private lemma exists_elSolution {x₀ x₁ : ℝ} (hx : x₀ < x₁) (y₀ y₁ : ℝ) :
    ∃ sol : ELSolution x₀ x₁, sol.y x₀ = y₀ ∧ sol.y x₁ = y₁ := by
  obtain ⟨sol0, hs0, hs1⟩ := exists_elSolution_zero_base (sub_pos.mpr hx) y₀ y₁
  let sol := elCast (zero_add x₀) (sub_add_cancel x₁ x₀) (elShift x₀ sol0)
  exact ⟨sol, by dsimp [sol, elCast, elShift]; rw [sub_self]; exact hs0,
    by dsimp [sol, elCast, elShift]; exact hs1⟩

private lemma hasUniqueMinGeodesics_F2 : HasUniqueMinGeodesics F2 := by
  intro p q
  have hp : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  have hq : q = ![q 0, q 1] := by ext i; fin_cases i <;> rfl
  rcases lt_trichotomy (p 0) (q 0) with hlt | heq | hgt
  · obtain ⟨sol, hs0, hs1⟩ := exists_elSolution hlt (p 1) (q 1)
    obtain ⟨γ, hγ_min, hγ0, hγ1, _, _, hγ_uniq⟩ := el_geodesic_exists_unique hlt one_pos sol
    rw [hs0, ← hp] at hγ0
    rw [hs1, ← hq] at hγ1
    refine ⟨γ, hγ_min, hγ0, hγ1, fun η hη hη0 hη1 => ?_⟩
    exact hγ_uniq η hη (by rw [hη0, hs0]; exact hp) (by rw [hη1, hs1]; exact hq)
  · obtain ⟨γ, hγ_min, hγ0, hγ1, hγ_uniq⟩ := unique_geodesic_vertical (p 0) (p 1) (q 1)
    rw [← hp] at hγ0
    rw [heq, ← hq] at hγ1
    refine ⟨γ, hγ_min, hγ0, hγ1, fun η hη hη0 hη1 => ?_⟩
    exact hγ_uniq η hη (by rw [hη0]; exact hp) (by rw [hη1, heq]; exact hq)
  · obtain ⟨sol, hs0, hs1⟩ := exists_elSolution hgt (q 1) (p 1)
    obtain ⟨γ, hγ_min, hγ0, hγ1, _, _, hγ_uniq⟩ := el_geodesic_exists_unique hgt one_pos sol
    rw [hs0, ← hq] at hγ0
    rw [hs1, ← hp] at hγ1
    refine ⟨fun t => γ (1 - t), reverse_isMinGeodesic hγ_min,
      by simpa using hγ1, by simpa using hγ0, fun η hη hη0 hη1 t ht => ?_⟩
    have hrev := hγ_uniq (fun s => η (1 - s)) (reverse_isMinGeodesic hη)
      (by rw [sub_zero, hη1, hs0]; exact hq)
      (by rw [sub_self, hη0, hs1]; exact hp)
      (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using hrev

private lemma not_expMapWellDefined_F2 : ¬ ExpMapWellDefined F2 := by
  intro hExp
  obtain ⟨sol2, hs2_0, hs2_0', _, hs2_pos⟩ := elAscending (m := 0) (Y₁ := 1) le_rfl one_pos
  have hX2 : 0 < xM 0 1 := xM_pos le_rfl one_pos
  set T := elLength sol2
  have hT : 0 < T := elLength_pos hX2 sol2
  obtain ⟨γ₂, hγ₂_min, hγ₂_0, _, hγ₂_d0, hγ₂_int, _⟩ := el_geodesic_exists_unique hX2 hT sol2
  obtain ⟨γ₁, hγ₁_min, hγ₁_0, _, hγ₁_d0, hγ₁_int, _⟩ :=
    el_geodesic_exists_unique hT hT (elZero 0 T)
  have hL00 : L 0 0 = 1 := by dsimp [L, l4, u]; norm_num
  have hLen0 : elLength (elZero 0 T) = T := by
    dsimp [elLength, elZero]
    have hcongr : (∫ _ in (0 : ℝ)..T, L 0 0) = ∫ _ in (0 : ℝ)..T, (1 : ℝ) :=
      intervalIntegral.integral_congr (fun _ _ => hL00)
    rw [hcongr, intervalIntegral.integral_const]; simp
  have hγ₁_0' : γ₁ 0 = ![0, 0] := hγ₁_0
  have hγ₂_0' : γ₂ 0 = ![0, 0] := by simpa [hs2_0] using hγ₂_0
  have hγ₁_d0' : deriv γ₁ 0 = ![1, 0] := by
    rw [hγ₁_d0, hLen0, div_self hT.ne']
    dsimp [elZero]
    rw [hL00, div_one, zero_mul]
  have hγ₂_d0' : deriv γ₂ 0 = ![1, 0] := by
    rw [hγ₂_d0, div_self hT.ne', hs2_0, hs2_0', hL00, div_one, zero_mul]
  have hv_ne : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h0 : (![(1 : ℝ), 0] : Fin 2 → ℝ) 0 = (0 : Fin 2 → ℝ) 0 := congrFun h 0
    simp at h0
  obtain ⟨ε, hε, hEq⟩ := hExp ![0, 0] ![1, 0] T hv_ne hT γ₁ γ₂
    hγ₁_min hγ₂_min hγ₁_0' hγ₂_0' hγ₁_d0' hγ₂_d0'
  set t₀ := min T ε
  have ht₀_pos : 0 < t₀ := lt_min hT hε
  have ht₀_le : t₀ ≤ T := min_le_left T ε
  have hsame : γ₁ t₀ 1 = γ₂ t₀ 1 := congrFun (hEq t₀ ⟨ht₀_pos.le, le_rfl⟩) 1
  have h1_zero : γ₁ t₀ 1 = 0 := (hγ₁_int t₀ ⟨ht₀_pos, ht₀_le⟩).2
  have h2_int := hγ₂_int t₀ ⟨ht₀_pos, ht₀_le⟩
  have h2_pos : 0 < γ₂ t₀ 1 := by
    rw [h2_int.2]
    exact hs2_pos (γ₂ t₀ 0) h2_int.1
  linarith

end MO267757Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267757.main) := by
  intro hMain
  exact MO267757Proof.not_expMapWellDefined_F2
    (hMain 2 (by norm_num) MO267757Proof.F2
      MO267757Proof.isReversibleFinsler_F2
      MO267757Proof.hasUniqueMinGeodesics_F2)
