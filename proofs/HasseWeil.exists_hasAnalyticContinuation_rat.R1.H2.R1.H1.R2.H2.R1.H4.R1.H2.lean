import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.lean#L218-L370

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical

private lemma eigenform_coeff_one_ne_zero {N : ℕ} [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (hf : f ≠ 0) (lam : ℕ → ℂ)
    (hrec : ∀ p : ℕ, p.Prime → ∀ n : ℕ,
      let c : ℕ → ℂ := fun k => (qExpansion 1 f).coeff k
      c (p * n) + (if ¬ p ∣ N ∧ p ∣ n then (p : ℂ) * c (n / p) else 0) = lam p * c n) :
    (qExpansion 1 f).coeff 1 ≠ 0 := by
  intro hc1
  let Γ := (Gamma0 N).map (mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma0 N] at h
  have hc0 : (qExpansion 1 f).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero f hh hΓ
  have hall : ∀ n : ℕ, (qExpansion 1 f).coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | m
      · exact hc0
      · exact hc1
      · have hne1 : m + 2 ≠ 1 := by omega
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
        obtain ⟨k, hk⟩ := hpdvd
        have hk_lt : k < m + 2 := by
          have hp2 : 2 ≤ p := hp.two_le
          have hk_pos : 0 < k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            rw [hk0', mul_zero] at hk
            omega
          nlinarith
        have hr := hrec p hp k
        dsimp only at hr
        have hk_zero : (qExpansion 1 f).coeff k = 0 := ih k hk_lt
        have hkdiv_zero : (qExpansion 1 f).coeff (k / p) = 0 :=
          ih (k / p) (lt_of_le_of_lt (Nat.div_le_self k p) hk_lt)
        rw [hk_zero, mul_zero, hkdiv_zero, mul_zero, ite_self, add_zero] at hr
        rwa [hk]
  have hq0 : qExpansion 1 (ModularFormClass.modularForm f) = 0 := by
    ext n
    simpa using hall n
  have hmod0 : ModularFormClass.modularForm f = 0 :=
    (ModularForm.qExpansion_eq_zero_iff hh hΓ (ModularFormClass.modularForm f)).mp hq0
  apply hf
  ext z
  exact DFunLike.congr_fun hmod0 z

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1.H2 := by
  intro N hN f lam hf hrec_f
  have : NeZero N := ⟨hN.ne'⟩
  let Γ := (Gamma0 N).map (mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma0 N] at h
  have hc1_ne : (qExpansion 1 f).coeff 1 ≠ 0 := eigenform_coeff_one_ne_zero f hf lam hrec_f
  let α : ℂ := ((qExpansion 1 f).coeff 1)⁻¹
  let g : CuspForm Γ 2 := α • f
  let c : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
  have hcoeff_g : ∀ n : ℕ, c n = α * (qExpansion 1 f).coeff n := by
    intro n
    change (qExpansion 1 (α • f)).coeff n = α * (qExpansion 1 f).coeff n
    rw [ModularForm.qExpansion_smul hh hΓ α f]
    simp
  have hc0 : c 0 = 0 := CuspFormClass.qExpansion_coeff_zero g hh hΓ
  have hc1 : c 1 = 1 := by
    rw [hcoeff_g 1]
    exact inv_mul_cancel₀ hc1_ne
  have hrec : ∀ (p : ℕ), p.Prime → ∀ n : ℕ,
      c (p * n) + (if ¬ p ∣ N ∧ p ∣ n then (p : ℂ) * c (n / p) else 0) = lam p * c n := by
    intro p hp n
    have h := hrec_f p hp n
    dsimp only at h
    rw [hcoeff_g (p * n), hcoeff_g n]
    have hmul := congrArg (fun z : ℂ => α * z) h
    by_cases hcond : ¬ p ∣ N ∧ p ∣ n
    · rw [if_pos hcond] at hmul ⊢
      rw [hcoeff_g (n / p)]
      linear_combination hmul
    · rw [if_neg hcond, add_zero] at hmul ⊢
      linear_combination hmul
  have hprime : ∀ p : ℕ, p.Prime → c p = lam p := by
    intro p hp
    have h := hrec p hp 1
    have hndvd : ¬ p ∣ 1 := Nat.Prime.not_dvd_one hp
    simp only [mul_one, hndvd, and_false, ↓reduceIte, add_zero, hc1] at h
    exact h
  have hpp : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (if p ∣ N then (0 : ℂ) else p) * c (p ^ k) := by
    intro p hp k
    have h := hrec p hp (p ^ (k + 1))
    have hpow : p * p ^ (k + 1) = p ^ (k + 2) := by
      rw [pow_succ, pow_succ]
      ring
    have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
    have hdiv : p ^ (k + 1) / p = p ^ k := by
      rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [hpow, hdiv, ← hprime p hp] at h
    by_cases hpN : p ∣ N
    · simp only [hpN, not_true_eq_false, false_and, ↓reduceIte, add_zero, zero_mul, sub_zero] at h ⊢
      exact h
    · simp only [hpN, not_false_eq_true, hdvd, and_self, ↓reduceIte] at h ⊢
      linear_combination h
  have hmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro n hcop
      rcases m with _ | _ | m'
      · simp [hc0]
      · simp [hc1]
      · have hne1 : m' + 2 ≠ 1 := by omega
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
        obtain ⟨m₁, hm₁⟩ := hpdvd
        have hm₁_lt : m₁ < m' + 2 := by
          have hp2 : 2 ≤ p := hp.two_le
          have hm₁_pos : 0 < m₁ := by
            by_contra h0
            have hm₁0 : m₁ = 0 := by omega
            rw [hm₁0, mul_zero] at hm₁
            omega
          nlinarith
        have hcop_m₁ : m₁.Coprime n := by
          rw [hm₁] at hcop
          exact (Nat.coprime_mul_iff_left.mp hcop).2
        have hcop_p : p.Coprime n := by
          rw [hm₁] at hcop
          exact (Nat.coprime_mul_iff_left.mp hcop).1
        have hp_ndvd_n : ¬ p ∣ n := by
          intro hpn
          have : p ∣ Nat.gcd p n := Nat.dvd_gcd dvd_rfl hpn
          rw [hcop_p.gcd_eq_one] at this
          exact hp.not_dvd_one this
        have h1 := hrec p hp (m₁ * n)
        have h2 := hrec p hp m₁
        have hih1 : c (m₁ * n) = c m₁ * c n := ih m₁ hm₁_lt n hcop_m₁
        rw [hm₁, mul_assoc]
        by_cases hpm₁ : p ∣ m₁
        · obtain ⟨m₂, hm₂⟩ := hpm₁
          have hm₂_lt : m₂ < m' + 2 := by
            have : m₂ ≤ m₁ := by
              rw [hm₂]
              exact Nat.le_mul_of_pos_left m₂ hp.pos
            omega
          have hcop_m₂ : m₂.Coprime n := by
            rw [hm₂] at hcop_m₁
            exact (Nat.coprime_mul_iff_left.mp hcop_m₁).2
          have hih2 : c (m₂ * n) = c m₂ * c n := ih m₂ hm₂_lt n hcop_m₂
          have hdiv1 : m₁ * n / p = m₂ * n := by
            rw [hm₂, mul_assoc, Nat.mul_div_right _ hp.pos]
          have hdiv2 : m₁ / p = m₂ := by
            rw [hm₂, Nat.mul_div_right _ hp.pos]
          have hdvd1 : p ∣ m₁ * n := by rw [hm₂, mul_assoc]; exact dvd_mul_right p (m₂ * n)
          have hdvd2 : p ∣ m₁ := by rw [hm₂]; exact dvd_mul_right p m₂
          by_cases hpN : p ∣ N
          · simp only [hpN, not_true_eq_false, false_and, ↓reduceIte, add_zero] at h1 h2
            rw [h1, hih1, ← mul_assoc, ← h2]
          · simp only [hpN, not_false_eq_true, hdvd1, hdvd2, and_self, ↓reduceIte,
              hdiv1, hdiv2] at h1 h2
            rw [hih1, hih2] at h1
            linear_combination h1 - c n * h2
        · have hndvd1 : ¬ p ∣ m₁ * n := fun h =>
            (hp.dvd_mul.mp h).elim hpm₁ hp_ndvd_n
          simp only [hpm₁, hndvd1, and_false, ↓reduceIte, add_zero] at h1 h2
          rw [h1, hih1, ← mul_assoc, ← h2]
  exact ⟨g, hc1, hmul, hpp, hprime⟩
