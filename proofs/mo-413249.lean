import OMAStatements.S_mo_413249

open Finset OMA.S_mo_413249

private lemma eChar_norm (x : ℝ) : ‖eChar x‖ = 1 := by
  simp only [eChar]
  have h : (2 * ↑Real.pi * Complex.I * ↑x : ℂ) = ↑(2 * Real.pi * x) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma eChar_conj (x : ℝ) : starRingEnd ℂ (eChar x) = eChar (-x) := by
  simp only [eChar, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, Complex.ofReal_ofNat, map_ofNat]
  congr 1; ring

private lemma eChar_div_zmod_eq_of_eq (c : ℕ) (hc : 1 ≤ c) (a b : ZMod c)
    (h : a = b) :
    eChar ((a.val : ℝ) / (c : ℝ)) = eChar ((b.val : ℝ) / (c : ℝ)) := by
  subst h; rfl

private lemma eChar_div_zmod_neg (c : ℕ) (hc : 1 ≤ c) (a : ZMod c) :
    eChar (-((a.val : ℝ) / (c : ℝ))) = eChar (((-a).val : ℝ) / (c : ℝ)) := by
  haveI : NeZero c := ⟨by omega⟩
  by_cases ha : a = 0
  · subst ha; simp [eChar]
  · have hpos : 0 < a.val := by
      rw [Nat.pos_iff_ne_zero]
      intro hz
      exact ha ((ZMod.val_eq_zero a).mp hz)
    have hlt : a.val < c := ZMod.val_lt a
    have hval : (-a).val = c - a.val := by
      rw [ZMod.neg_val a]
      simp [ha]
    have hdiv : (((-a).val : ℝ) / (c : ℝ)) = 1 - (a.val : ℝ) / (c : ℝ) := by
      rw [hval, Nat.cast_sub (le_of_lt hlt)]
      have hc0 : (c : ℝ) ≠ 0 := by positivity
      field_simp [hc0]
    rw [hdiv]
    have he1 : eChar (1 - (a.val : ℝ) / (c : ℝ)) =
        eChar 1 * eChar (-((a.val : ℝ) / (c : ℝ))) := by
      simp only [eChar, ← Complex.exp_add]
      congr 1
      push_cast; ring
    have h1 : eChar 1 = 1 := by
      simp only [eChar, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I]
    rw [he1, h1, one_mul]

private lemma phase_norm (t r : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (r : ℂ))‖ = 1 := by
  have h : -Complex.I * (t : ℂ) * (r : ℂ) = ↑(-(t * r)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma phase_diff_bound (t : ℝ) (c : ℕ) (hc : 1 ≤ c) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * Real.log (c : ℝ)) -
      Complex.exp (-Complex.I * (t : ℂ) * Real.log ((c + 1 : ℕ) : ℝ))‖ ≤
        |t| * ((1 : ℝ) / (c : ℝ)) := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by positivity
  have hc1pos : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
  have hθ : ‖Complex.exp (-Complex.I * (t : ℂ) * Real.log (c : ℝ)) -
      Complex.exp (-Complex.I * (t : ℂ) * Real.log ((c + 1 : ℕ) : ℝ))‖ ≤
      |t * (Real.log ((c + 1 : ℕ) : ℝ) - Real.log (c : ℝ))| := by
    have hfac : Complex.exp (-Complex.I * (t : ℂ) * Real.log (c : ℝ)) -
        Complex.exp (-Complex.I * (t : ℂ) * Real.log ((c + 1 : ℕ) : ℝ)) =
        Complex.exp (-Complex.I * (t : ℂ) * Real.log (c : ℝ)) *
          (1 - Complex.exp (↑(-(t * (Real.log ((c + 1 : ℕ) : ℝ) - Real.log (c : ℝ)))) * Complex.I)) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [hfac, norm_mul, phase_norm, one_mul, norm_sub_rev]
    let θ : ℝ := -(t * (Real.log ((c + 1 : ℕ) : ℝ) - Real.log (c : ℝ)))
    have hθ_eq : (↑θ : ℂ) * Complex.I = Complex.I * ↑θ := mul_comm _ _
    have h1 : ‖Complex.exp (Complex.I * ↑θ) - 1‖ ≤ |θ| := by
      have hre : (Complex.exp (Complex.I * ↑θ) - 1).re = Real.cos θ - 1 := by
        rw [mul_comm, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
      have him : (Complex.exp (Complex.I * ↑θ) - 1).im = Real.sin θ := by
        rw [mul_comm, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
      have hsq : ‖Complex.exp (Complex.I * ↑θ) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have := Real.cos_two_mul' (θ / 2)
          have h2 : 2 * (θ / 2) = θ := by ring
          rw [h2] at this
          nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
        have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq θ, hcos]
        have hsin_le : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
          have h := Real.abs_sin_le_abs (x := θ / 2)
          have hsq1 : Real.sin (θ / 2) ^ 2 = |Real.sin (θ / 2)| ^ 2 := (sq_abs _).symm
          have hsq2 : (θ / 2) ^ 2 = |θ / 2| ^ 2 := (sq_abs _).symm
          rw [hsq1, hsq2]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
        have hq : 4 * (θ / 2) ^ 2 = θ ^ 2 := by ring
        rw [sq_abs]
        linarith
      nlinarith [norm_nonneg (Complex.exp (Complex.I * ↑θ) - 1), abs_nonneg θ]
    calc
      ‖Complex.exp (↑θ * Complex.I) - 1‖ = ‖Complex.exp (Complex.I * ↑θ) - 1‖ := by rw [hθ_eq]
      _ ≤ |θ| := h1
      _ = |t * (Real.log ((c + 1 : ℕ) : ℝ) - Real.log (c : ℝ))| := by simp [θ, abs_neg]
  have hlog : Real.log ((c + 1 : ℕ) : ℝ) - Real.log (c : ℝ) ≤ (1 : ℝ) / (c : ℝ) := by
    rw [← Real.log_div (ne_of_gt hc1pos) (ne_of_gt hcpos)]
    have hdiv : ((c + 1 : ℕ) : ℝ) / (c : ℝ) = 1 + (1 : ℝ) / (c : ℝ) := by
      push_cast; field_simp [ne_of_gt hcpos]
    rw [hdiv]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (1 : ℝ) / (c : ℝ) by positivity)]
  have hlog_nn : 0 ≤ Real.log ((c + 1 : ℕ) : ℝ) - Real.log (c : ℝ) := by
    have : (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith [Real.log_le_log hcpos this]
  calc
    ‖Complex.exp (-Complex.I * (t : ℂ) * Real.log (c : ℝ)) -
        Complex.exp (-Complex.I * (t : ℂ) * Real.log ((c + 1 : ℕ) : ℝ))‖
        ≤ |t * (Real.log ((c + 1 : ℕ) : ℝ) - Real.log (c : ℝ))| := hθ
    _ = |t| * (Real.log ((c + 1 : ℕ) : ℝ) - Real.log (c : ℝ)) := by
        rw [abs_mul, abs_of_nonneg hlog_nn]
    _ ≤ |t| * ((1 : ℝ) / (c : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (abs_nonneg t)

private lemma abel_summation (M N : ℕ) (n m : ℤ) (t : ℝ) (hMN : M ≤ N) :
    oscKloost M N n m t =
      partialKloost M N n m * Complex.exp (-Complex.I * t * Real.log (N : ℝ)) +
      ∑ c ∈ Finset.Ico M N,
        partialKloost M c n m *
          (Complex.exp (-Complex.I * t * Real.log (c : ℝ)) -
           Complex.exp (-Complex.I * t * Real.log ((c + 1 : ℕ) : ℝ))) := by
  induction N with
  | zero =>
    have hM : M = 0 := by omega
    subst hM
    simp [oscKloost, partialKloost]
  | succ k ih =>
    by_cases hMk : M ≤ k
    · have hih := ih hMk
      have hosc : oscKloost M (k + 1) n m t = oscKloost M k n m t +
          (kloosterman (k + 1) n m / ((k + 1 : ℕ) : ℂ)) *
            Complex.exp (-Complex.I * t * Real.log ((k + 1 : ℕ) : ℝ)) := by
        unfold oscKloost
        rw [show Finset.Icc M (k + 1) = insert (k + 1) (Finset.Icc M k) by
          ext x; simp; omega]
        rw [Finset.sum_insert (by simp)]
        ring
      have hpart : partialKloost M (k + 1) n m = partialKloost M k n m +
          kloosterman (k + 1) n m / ((k + 1 : ℕ) : ℂ) := by
        unfold partialKloost
        rw [show Finset.Icc M (k + 1) = insert (k + 1) (Finset.Icc M k) by
          ext x; simp; omega]
        rw [Finset.sum_insert (by simp)]
        ring
      have hico : Finset.Ico M (k + 1) = insert k (Finset.Ico M k) := by
        ext x; simp; omega
      rw [hosc, hih, hpart, hico, Finset.sum_insert (by simp)]
      ring
    · have hM : M = k + 1 := by omega
      subst hM
      simp only [oscKloost, partialKloost, Finset.Icc_self, Finset.Ico_self,
        Finset.sum_singleton, Finset.sum_empty, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_413249.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c n m
    unfold kloosterman
    by_cases hc : 1 ≤ c
    · simp only [hc, ↓reduceDIte]
      haveI : NeZero c := ⟨by omega⟩
      refine Fintype.sum_equiv (Equiv.inv (ZMod c)ˣ) _ _ fun x => ?_
      simp [add_comm]
    · simp [hc]
  · intro c n m hc
    haveI : NeZero c := ⟨by omega⟩
    unfold kloosterman
    simp only [hc, ↓reduceDIte, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [eChar_conj, eChar_div_zmod_neg c hc]
    apply eChar_div_zmod_eq_of_eq c hc
    push_cast; ring
  · intro c n m hc
    haveI : NeZero c := ⟨by omega⟩
    unfold kloosterman
    simp only [hc, ↓reduceDIte, map_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod c)ˣ) _ _ fun x => ?_
    rw [eChar_conj, eChar_div_zmod_neg c hc]
    apply eChar_div_zmod_eq_of_eq c hc
    simp only [Equiv.neg_apply, Units.val_neg, inv_neg]
    ring
  · intro c n m hc
    haveI : NeZero c := ⟨by omega⟩
    unfold kloosterman
    simp only [hc, ↓reduceDIte]
    calc
      ‖∑ x : (ZMod c)ˣ,
          eChar ((((n : ZMod c) * (x : ZMod c) +
            (m : ZMod c) * ((x⁻¹ : (ZMod c)ˣ) : ZMod c)).val : ℝ) / (c : ℝ))‖
          ≤ ∑ x : (ZMod c)ˣ,
              ‖eChar ((((n : ZMod c) * (x : ZMod c) +
                (m : ZMod c) * ((x⁻¹ : (ZMod c)ˣ) : ZMod c)).val : ℝ) / (c : ℝ))‖ :=
            norm_sum_le _ _
      _ = ∑ _x : (ZMod c)ˣ, (1 : ℝ) := by simp [eChar_norm]
      _ = (Fintype.card (ZMod c)ˣ : ℝ) := by simp
      _ = (Nat.totient c : ℝ) := by rw [ZMod.card_units_eq_totient]
  · intro M N n m t hM
    unfold oscKloost
    calc
      ‖∑ c ∈ Finset.Icc M N,
          (kloosterman c n m / (c : ℂ)) * Complex.exp (-Complex.I * t * Real.log (c : ℝ))‖
          ≤ ∑ c ∈ Finset.Icc M N,
              ‖(kloosterman c n m / (c : ℂ)) * Complex.exp (-Complex.I * t * Real.log (c : ℝ))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _c ∈ Finset.Icc M N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hc1 : 1 ≤ c := by have := (Finset.mem_Icc.mp hc).1; omega
            rw [norm_mul, phase_norm, mul_one, norm_div, Complex.norm_natCast]
            have hkl : ‖kloosterman c n m‖ ≤ (Nat.totient c : ℝ) := by
              haveI : NeZero c := ⟨by omega⟩
              unfold kloosterman
              simp only [hc1, ↓reduceDIte]
              calc
                ‖∑ x : (ZMod c)ˣ,
                    eChar ((((n : ZMod c) * (x : ZMod c) +
                      (m : ZMod c) * ((x⁻¹ : (ZMod c)ˣ) : ZMod c)).val : ℝ) / (c : ℝ))‖
                    ≤ ∑ _x : (ZMod c)ˣ, (1 : ℝ) :=
                      le_trans (norm_sum_le _ _) (by simp [eChar_norm])
                _ = (Nat.totient c : ℝ) := by simp [ZMod.card_units_eq_totient]
            have htot : (Nat.totient c : ℝ) ≤ (c : ℝ) := by
              exact_mod_cast Nat.totient_le c
            have hcpos : (0 : ℝ) < (c : ℝ) := by positivity
            exact (div_le_one hcpos).mpr (le_trans hkl htot)
      _ = ((Finset.Icc M N).card : ℝ) := by simp
  · intro M N n m t _ hMN
    exact abel_summation M N n m t hMN
  · intro M N n m t B hM hMN hB hbound
    rw [abel_summation M N n m t hMN]
    have hAN : ‖partialKloost M N n m * Complex.exp (-Complex.I * t * Real.log (N : ℝ))‖ ≤ B := by
      rw [norm_mul, phase_norm, mul_one]
      exact hbound N (Finset.mem_Icc.mpr ⟨hMN, le_rfl⟩)
    have hsum : ‖∑ c ∈ Finset.Ico M N,
        partialKloost M c n m *
          (Complex.exp (-Complex.I * t * Real.log (c : ℝ)) -
           Complex.exp (-Complex.I * t * Real.log ((c + 1 : ℕ) : ℝ)))‖ ≤
        (|t| * ∑ c ∈ Finset.Ico M N, (1 : ℝ) / (c : ℝ)) * B := by
      calc
        ‖∑ c ∈ Finset.Ico M N,
            partialKloost M c n m *
              (Complex.exp (-Complex.I * t * Real.log (c : ℝ)) -
               Complex.exp (-Complex.I * t * Real.log ((c + 1 : ℕ) : ℝ)))‖
            ≤ ∑ c ∈ Finset.Ico M N,
                ‖partialKloost M c n m‖ *
                ‖Complex.exp (-Complex.I * t * Real.log (c : ℝ)) -
                 Complex.exp (-Complex.I * t * Real.log ((c + 1 : ℕ) : ℝ))‖ := by
              refine le_trans (norm_sum_le _ _) ?_
              refine Finset.sum_le_sum fun c _ => ?_
              rw [norm_mul]
        _ ≤ ∑ c ∈ Finset.Ico M N, B * (|t| * ((1 : ℝ) / (c : ℝ))) := by
              refine Finset.sum_le_sum fun c hc => ?_
              have hc' := Finset.mem_Ico.mp hc
              have hc1 : 1 ≤ c := by omega
              exact mul_le_mul (hbound c (Finset.mem_Icc.mpr ⟨hc'.1, le_of_lt hc'.2⟩))
                (phase_diff_bound t c hc1) (norm_nonneg _) hB
        _ = (|t| * ∑ c ∈ Finset.Ico M N, (1 : ℝ) / (c : ℝ)) * B := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              ring
    calc
      ‖partialKloost M N n m * Complex.exp (-Complex.I * t * Real.log (N : ℝ)) +
          ∑ c ∈ Finset.Ico M N,
            partialKloost M c n m *
              (Complex.exp (-Complex.I * t * Real.log (c : ℝ)) -
               Complex.exp (-Complex.I * t * Real.log ((c + 1 : ℕ) : ℝ)))‖
          ≤ ‖partialKloost M N n m * Complex.exp (-Complex.I * t * Real.log (N : ℝ))‖ +
            ‖∑ c ∈ Finset.Ico M N,
              partialKloost M c n m *
                (Complex.exp (-Complex.I * t * Real.log (c : ℝ)) -
                 Complex.exp (-Complex.I * t * Real.log ((c + 1 : ℕ) : ℝ)))‖ := norm_add_le _ _
      _ ≤ B + (|t| * ∑ c ∈ Finset.Ico M N, (1 : ℝ) / (c : ℝ)) * B := add_le_add hAN hsum
      _ = (1 + |t| * ∑ c ∈ Finset.Ico M N, (1 : ℝ) / (c : ℝ)) * B := by ring
