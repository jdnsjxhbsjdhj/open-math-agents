import OMAStatements.S_mo_31480
import Mathlib

open OMA.S_mo_31480

private lemma exp_2piI_ne_one (α : ℝ) (hα : Irrational α) (k : ℤ) (hk : k ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) ≠ 1 := by
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨n, hn⟩ := heq
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_pos.ne'
  have him := congr_arg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, sub_zero, add_zero, zero_mul, mul_one, zero_add] at him
  have hka : (k : ℝ) * α = (n : ℝ) := by
    have : (2 * Real.pi) * ((k : ℝ) * α) = (2 * Real.pi) * (n : ℝ) := by linarith
    exact mul_left_cancel₀ hpi this
  apply hα
  refine ⟨(n : ℚ) / (k : ℚ), ?_⟩
  push_cast
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  exact (eq_div_iff hk_ne).mpr (by linarith) |>.symm

theorem OMA.solution : type_of% @OMA.S_mo_31480.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Linear foliation flow group law and first integral
    intro α s t p
    refine ⟨?_, ?_, ?_⟩
    · simp [linFlow]
    · ext <;> simp [linFlow] <;> ring
    · simp [linFlow]; ring
  · -- (2) No nontrivial closed leaves on T^2 for irrational alpha
    intro α t p hα ⟨a, b, ha, hb⟩
    simp [linFlow] at ha hb
    subst ha
    by_contra hne
    have ha_ne : a ≠ 0 := by intro h0; subst h0; simp at hne
    apply hα
    refine ⟨(b : ℚ) / (a : ℚ), ?_⟩
    push_cast
    have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
    exact (eq_div_iff ha').mpr (by linarith) |>.symm
  · -- (3) Diophantine condition implies irrationality and nonzero small divisors
    intro α c τ hc hdio
    have hirr : Irrational α := by
      rintro ⟨q, hq⟩
      have hk_ne : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.pos.ne'
      have hd := hdio (q.den : ℤ) (-q.num) hk_ne
      have hval : ((q.den : ℤ) : ℝ) * α + ((-q.num : ℤ) : ℝ) = 0 := by
        rw [← hq]
        push_cast
        have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
        have hqeq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
        rw [hqeq]; field_simp [hden]; ring
      rw [hval, abs_zero] at hd
      have hpos : 0 < c / |((q.den : ℤ) : ℝ)| ^ τ :=
        div_pos hc (Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hk_ne)) τ)
      linarith
    exact ⟨hirr, fun k hk => exp_2piI_ne_one α hirr k hk⟩
  · -- (4) Fourier cohomological equation solvability and uniqueness
    intro α u f hα heq
    refine ⟨?_, ?_⟩
    · have h0 := heq 0
      simp at h0
      exact h0.symm
    · intro k hk
      have hne : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1 ≠ 0 :=
        sub_ne_zero.mpr (exp_2piI_ne_one α hα k hk)
      exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact heq k)
  · -- (5) Golden ratio Diophantine bound (tau = 1, c = 1/4)
    intro k m hk
    set φ : ℝ := (1 + Real.sqrt 5) / 2
    have hconj : (1 - Real.sqrt 5) / 2 = 1 - φ := by simp [φ]; ring
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hnorm_int : (k ^ 2 - k * m - m ^ 2 : ℤ) ≠ 0 := by
      intro h0
      have hreal : (k : ℝ) ^ 2 - (k : ℝ) * (m : ℝ) - (m : ℝ) ^ 2 = 0 := by exact_mod_cast h0
      have hdisc : (2 * (k : ℝ) - (m : ℝ)) ^ 2 = 5 * (m : ℝ) ^ 2 := by linarith
      have hm_ne : m ≠ 0 := by
        intro hm0; subst hm0; simp at h0; exact hk h0
      have hq : ((2 * k - m : ℤ) : ℝ) / (m : ℝ) = Real.sqrt 5 ∨
          ((2 * k - m : ℤ) : ℝ) / (m : ℝ) = -Real.sqrt 5 := by
        have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
        have hsq : (((2 * k - m : ℤ) : ℝ) / (m : ℝ)) ^ 2 = Real.sqrt 5 ^ 2 := by
          push_cast; rw [hs5]; field_simp [hm']; linarith
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      have hirr5 : Irrational (Real.sqrt 5) :=
        Nat.prime_five.irrational_sqrt
      rcases hq with hp | hn
      · exact hirr5 ⟨((2 * k - m : ℚ) / (m : ℚ)), by push_cast at hp ⊢; exact hp⟩
      · exact hirr5 ⟨-(((2 * k - m : ℚ) / (m : ℚ))), by push_cast at hn ⊢; linarith⟩
    have hnorm_ge1 : (1 : ℝ) ≤ |(k : ℝ) ^ 2 - (k : ℝ) * (m : ℝ) - (m : ℝ) ^ 2| := by
      have : (1 : ℤ) ≤ |k ^ 2 - k * m - m ^ 2| := Int.one_le_abs hnorm_int
      exact_mod_cast this
    have hprod : ((k : ℝ) * φ + (m : ℝ)) * ((k : ℝ) * (1 - φ) + (m : ℝ)) =
        -(k : ℝ) ^ 2 + (k : ℝ) * (m : ℝ) + (m : ℝ) ^ 2 := by
      have hphi_eq : φ ^ 2 = φ + 1 := by
        simp only [φ]
        rw [div_pow, show (1 + Real.sqrt 5) ^ 2 = 1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2 by ring, hs5]
        ring
      linear_combination -(k : ℝ) ^ 2 * hphi_eq
    have habs_prod : (1 : ℝ) ≤ |(k : ℝ) * φ + (m : ℝ)| * |(k : ℝ) * (1 - φ) + (m : ℝ)| := by
      rw [← abs_mul, hprod]
      have : |-(k : ℝ) ^ 2 + (k : ℝ) * (m : ℝ) + (m : ℝ) ^ 2| =
          |(k : ℝ) ^ 2 - (k : ℝ) * (m : ℝ) - (m : ℝ) ^ 2| := by
        rw [show -(k : ℝ) ^ 2 + (k : ℝ) * (m : ℝ) + (m : ℝ) ^ 2 =
          -((k : ℝ) ^ 2 - (k : ℝ) * (m : ℝ) - (m : ℝ) ^ 2) by ring, abs_neg]
      rwa [this]
    have hk_ge1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hk_pos : 0 < 4 * |(k : ℝ)| := by linarith
    rw [div_le_iff₀ hk_pos]
    by_cases hbig : |(k : ℝ) * φ + (m : ℝ)| ≤ 1
    · have hs5_lt : Real.sqrt 5 < 3 := by
        rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hdiff : |(k : ℝ) * (1 - φ) + (m : ℝ)| ≤
          |(k : ℝ) * φ + (m : ℝ)| + |(k : ℝ)| * Real.sqrt 5 := by
        calc |(k : ℝ) * (1 - φ) + (m : ℝ)|
            = |((k : ℝ) * φ + (m : ℝ)) - (k : ℝ) * Real.sqrt 5| := by
              congr 1; simp [φ]; ring
          _ ≤ |(k : ℝ) * φ + (m : ℝ)| + |(k : ℝ) * Real.sqrt 5| := abs_sub _ _
          _ = |(k : ℝ) * φ + (m : ℝ)| + |(k : ℝ)| * Real.sqrt 5 := by
              rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      have hfactor_le : |(k : ℝ) * (1 - φ) + (m : ℝ)| ≤ 4 * |(k : ℝ)| := by nlinarith
      have hnn : 0 ≤ |(k : ℝ) * φ + (m : ℝ)| := abs_nonneg _
      nlinarith
    · push Not at hbig
      nlinarith
