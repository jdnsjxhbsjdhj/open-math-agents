import OMAStatements.S_mo_377174
import Mathlib

open OMA.S_mo_377174

namespace OMAMo377174Proof

private lemma umc_gauss_sum {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) (θ : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (Θ : ℂ) (h : IsUMCDatum hn d θ S Θ) :
    S.conjTranspose * modT θ * S * modT θ * S * modT θ = Θ • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
    Θ = (totDim d : ℂ)⁻¹ * ∑ a : Fin n, (d a : ℂ) ^ 2 * θ a := by
  rcases h with ⟨hdpos, hd0, hθ0, hS0, hSsym, hSunit, hTunit, hS2_0, hST3⟩
  have hDpos : 0 < totDim d := by
    unfold totDim; apply Real.sqrt_pos.mpr
    exact Finset.sum_pos (fun a _ => sq_pos_of_pos (hdpos a)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hDne : (totDim d : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
  have hShS : S.conjTranspose * S = 1 := mul_eq_one_comm.mp hSunit
  have hThT : (modT θ).conjTranspose * modT θ = 1 := mul_eq_one_comm.mp hTunit
  have hSinv_eq : S.conjTranspose * modT θ * S * modT θ * S * modT θ = Θ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have h1 : S.conjTranspose * (S * modT θ) ^ 3 = Θ • S := by
      rw [hST3, Matrix.mul_smul, ← Matrix.mul_assoc, hShS, Matrix.one_mul]
    have h2 : S.conjTranspose * (S.conjTranspose * (S * modT θ) ^ 3) = Θ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [h1, Matrix.mul_smul, hShS]
    have hprod : S.conjTranspose * (S.conjTranspose * (S * modT θ) ^ 3) =
        S.conjTranspose * modT θ * S * modT θ * S * modT θ := by
      rw [pow_succ, pow_two]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S.conjTranspose S, hShS, Matrix.one_mul]
    rw [← hprod, h2]
  have hSTS : S * modT θ * S = Θ • ((S * S) * (modT θ).conjTranspose * S.conjTranspose * (modT θ).conjTranspose) := by
    have h := congrArg (fun M => M * (modT θ).conjTranspose * S.conjTranspose * (modT θ).conjTranspose) hST3
    simp only [pow_succ, pow_two, Matrix.smul_mul] at h
    calc S * modT θ * S
        = S * modT θ * S * (modT θ * (S * (modT θ * (modT θ).conjTranspose) * S.conjTranspose) * (modT θ).conjTranspose) := by
          rw [hTunit, Matrix.mul_one, hSunit, Matrix.mul_one, hTunit, Matrix.mul_one]
      _ = S * modT θ * (S * modT θ) * (S * modT θ) * (modT θ).conjTranspose * S.conjTranspose * (modT θ).conjTranspose := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [show S * modT θ * (S * modT θ) * (S * modT θ) = Θ • (S * S) by
            rw [pow_succ, pow_succ, pow_one] at hST3; simpa only [Matrix.mul_assoc] using hST3]
          simp only [Matrix.smul_mul]
  have h00 := congrFun (congrFun hSTS ⟨0, hn⟩) ⟨0, hn⟩
  have hLHS : (S * modT θ * S) ⟨0, hn⟩ ⟨0, hn⟩ =
      ((totDim d : ℂ)⁻¹ * ∑ a : Fin n, (d a : ℂ) ^ 2 * θ a) / (totDim d : ℂ) := by
    rw [Matrix.mul_apply]
    have hterm : ∀ a : Fin n, (S * modT θ) ⟨0, hn⟩ a = S ⟨0, hn⟩ a * θ a := fun a => by
      simp [Matrix.mul_apply, modT, Matrix.diagonal_apply]
    have hcol : ∀ a : Fin n, S a ⟨0, hn⟩ = S ⟨0, hn⟩ a := fun a => by
      have := congrFun (congrFun hSsym ⟨0, hn⟩) a
      simpa [Matrix.transpose_apply] using this
    simp_rw [hterm, hcol, hS0]
    rw [Finset.mul_sum, Finset.sum_div]
    congr 1; ext a; field_simp [hDne]
  have hRHS : (Θ • ((S * S) * (modT θ).conjTranspose * S.conjTranspose * (modT θ).conjTranspose)) ⟨0, hn⟩ ⟨0, hn⟩ =
      Θ / (totDim d : ℂ) := by
    have h1 : ∀ M : Matrix (Fin n) (Fin n) ℂ, (M * (modT θ).conjTranspose) ⟨0, hn⟩ ⟨0, hn⟩ = M ⟨0, hn⟩ ⟨0, hn⟩ := fun M => by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, modT, Matrix.diagonal_apply, hθ0]
    have h2 : ((S * S) * (modT θ).conjTranspose * S.conjTranspose) ⟨0, hn⟩ ⟨0, hn⟩ = (totDim d : ℂ)⁻¹ := by
      calc ((S * S) * (modT θ).conjTranspose * S.conjTranspose) ⟨0, hn⟩ ⟨0, hn⟩
          = ∑ a : Fin n, ((S * S) * (modT θ).conjTranspose) ⟨0, hn⟩ a * S.conjTranspose a ⟨0, hn⟩ := by
              rw [Matrix.mul_apply]
        _ = ∑ a : Fin n, (S * S) ⟨0, hn⟩ a * star (θ a) * star (S ⟨0, hn⟩ a) := by
              congr 1; ext a
              simp [Matrix.mul_apply, Matrix.conjTranspose_apply, modT, Matrix.diagonal_apply]
        _ = (totDim d : ℂ)⁻¹ := by
              simp_rw [hS2_0]
              simp [hθ0, hS0, hd0]
    simp only [Matrix.smul_apply, smul_eq_mul, h1, h2, div_eq_mul_inv]
  rw [hLHS, hRHS] at h00
  have hΘ : Θ = (totDim d : ℂ)⁻¹ * ∑ a : Fin n, (d a : ℂ) ^ 2 * θ a :=
    (mul_right_cancel₀ (inv_ne_zero hDne) (by simpa [div_eq_mul_inv] using h00)).symm
  exact ⟨hSinv_eq, hΘ⟩

private lemma root_of_unity_rat (m : ℕ) (hm : 0 < m) (Θ : ℂ) (h : Θ ^ m = 1) :
    ∃ c : ℚ, Θ = Complex.exp (2 * ↑Real.pi * Complex.I * (c : ℂ) / 8) := by
  have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  let ζ : ℕ → ℂ := fun k => Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) / (m : ℂ))
  have hpow : ∀ k : ℕ, (ζ k) ^ m = 1 := fun k => by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    have heq : (m : ℕ) * (2 * ↑Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) =
        (k : ℤ) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp [hmne]
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  have hinj : Function.Injective (fun k : Fin m => ζ k.val) := by
    intro a b hab
    have h1 : Complex.exp (2 * ↑Real.pi * Complex.I * ((a.val : ℤ) - (b.val : ℤ) : ℂ) / (m : ℂ)) = 1 := by
      have : ζ a.val / ζ b.val = 1 := by rw [show ζ a.val = ζ b.val from hab, div_self (Complex.exp_ne_zero _)]
      dsimp only [ζ] at this; rw [← Complex.exp_sub] at this
      convert this using 2; push_cast; ring
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨t, ht⟩ := h1
    have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hq : (((a.val : ℤ) - (b.val : ℤ)) : ℂ) / (m : ℂ) = (t : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination ht
    have hZ : (a.val : ℤ) - (b.val : ℤ) = (m : ℤ) * t := by
      have : (((a.val : ℤ) - (b.val : ℤ)) : ℂ) = (((m : ℤ) * t : ℤ) : ℂ) := by
        have := (div_eq_iff hmne).mp hq; push_cast at this ⊢; linear_combination this
      exact_mod_cast this
    have hlt1 := a.isLt; have hlt2 := b.isLt
    have ht0 : t = 0 := by nlinarith
    exact Fin.ext (by rw [ht0, mul_zero] at hZ; omega)
  let S : Finset ℂ := Finset.univ.image (fun k : Fin m => ζ k.val)
  have hcard : S.card = m := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hne : (Polynomial.X ^ m - 1 : Polynomial ℂ) ≠ 0 := fun hp => by
    have := congrArg (Polynomial.eval 0) hp; simp [zero_pow (ne_of_gt hm)] at this
  have hsub : S ⊆ (Polynomial.X ^ m - 1 : Polynomial ℂ).roots.toFinset := by
    intro z hz; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    simp [Polynomial.IsRoot, hpow k.val]
  have hle : (Polynomial.X ^ m - 1 : Polynomial ℂ).roots.toFinset.card ≤ m :=
    calc _ ≤ (Polynomial.X ^ m - 1 : Polynomial ℂ).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ m - 1 : Polynomial ℂ).natDegree := Polynomial.card_roots' _
      _ ≤ m := by compute_degree!
  have heq : S = (Polynomial.X ^ m - 1 : Polynomial ℂ).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : Θ ∈ (Polynomial.X ^ m - 1 : Polynomial ℂ).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    simp [Polynomial.IsRoot, h]
  rw [← heq] at hmem
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
  refine ⟨8 * (k.val : ℚ) / (m : ℚ), ?_⟩
  rw [← hk]; dsimp only [ζ]; congr 1
  have hmneQ : (m : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  push_cast; field_simp [hmne]

private lemma phase_eq_iff (N : ℚ) (hN : N ≠ 0) (s : ℚ) (hs : s = 1 ∨ s = -1) (c₁ c₂ : ℚ) :
    Complex.exp (s * 2 * ↑Real.pi * Complex.I * (c₁ : ℂ) / (N : ℂ)) =
    Complex.exp (s * 2 * ↑Real.pi * Complex.I * (c₂ : ℂ) / (N : ℂ)) ↔
      ∃ k : ℤ, c₁ - c₂ = N * k := by
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hsC : (s : ℂ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  constructor
  · intro h
    have hdiv : Complex.exp ((s : ℂ) * 2 * ↑Real.pi * Complex.I * ((c₁ - c₂ : ℚ) : ℂ) / (N : ℂ)) = 1 := by
      have : Complex.exp ((s : ℂ) * 2 * ↑Real.pi * Complex.I * (c₁ : ℂ) / (N : ℂ)) /
          Complex.exp ((s : ℂ) * 2 * ↑Real.pi * Complex.I * (c₂ : ℂ) / (N : ℂ)) = (1 : ℂ) := by
        rw [h, div_self (Complex.exp_ne_zero _)]
      rw [← Complex.exp_sub] at this
      convert this using 2; push_cast; ring
    rw [Complex.exp_eq_one_iff] at hdiv
    obtain ⟨t, ht⟩ := hdiv
    have hq : (s : ℂ) * ((c₁ - c₂ : ℚ) : ℂ) / (N : ℂ) = (t : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination ht
    have hQ : s * (c₁ - c₂) = N * (t : ℚ) := by
      have : ((s * (c₁ - c₂) : ℚ) : ℂ) = ((N * (t : ℚ) : ℚ) : ℂ) := by
        have := (div_eq_iff hNC).mp hq; push_cast at this ⊢; linear_combination this
      exact_mod_cast this
    rcases hs with rfl | rfl
    · exact ⟨t, by linarith⟩
    · exact ⟨-t, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    have h1 : (s : ℂ) * 2 * ↑Real.pi * Complex.I * (c₁ : ℂ) / (N : ℂ) =
        (s : ℂ) * 2 * ↑Real.pi * Complex.I * (c₂ : ℂ) / (N : ℂ) +
        ((s * (k : ℚ) : ℚ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have hc1 : (c₁ : ℂ) = (c₂ : ℂ) + (N : ℂ) * (k : ℂ) := by
        have : c₁ = c₂ + N * k := by linarith
        exact_mod_cast this
      rw [hc1]; push_cast; field_simp [hNC]
    rw [h1, Complex.exp_add]
    rcases hs with rfl | rfl
    · have : ((1 * (k : ℚ) : ℚ) : ℂ) = (k : ℤ) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · have : (((-1) * (k : ℚ) : ℚ) : ℂ) = ((-k : ℤ) : ℂ) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma semion_umc :
    IsUMCDatum (by omega : 0 < 2) semionD semionTh semionS
      (Complex.exp (2 * ↑Real.pi * Complex.I * ((1 : ℚ) : ℂ) / 8)) ∧
    SatisfiesVerlinde (by omega : 0 < 2) semionS z2N := by
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  have hD : totDim semionD = Real.sqrt 2 := by unfold totDim semionD; norm_num [Fin.sum_univ_two]
  have hΘ : Complex.exp (2 * ↑Real.pi * Complex.I * ((1 : ℚ) : ℂ) / 8) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [show (2 * ↑Real.pi * Complex.I * ((1 : ℚ) : ℂ) / 8) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; field_simp [hsne]; rw [hs2]
  have hS_e : ∀ i j : Fin 2, semionS i j = if i = 1 ∧ j = 1 then -(Real.sqrt 2 : ℂ)⁻¹ else (Real.sqrt 2 : ℂ)⁻¹ := by
    intro i j; fin_cases i <;> fin_cases j <;> (change (Real.sqrt 2 : ℂ)⁻¹ * _ = _; simp)
  constructor
  · refine ⟨fun a => by fin_cases a <;> norm_num [semionD], by norm_num [semionD],
      by norm_num [semionTh],
      fun a => by rw [hD]; fin_cases a <;> simp [hS_e, semionD, div_eq_mul_inv],
      by ext i j; show semionS j i = semionS i j; fin_cases i <;> fin_cases j <;> simp [hS_e],
      by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
          (simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
            hS_e, ite_true, ite_false, and_self, and_false, false_and, Fin.reduceEq,
            star_neg, star_inv₀, Complex.star_def, Complex.conj_ofReal];
           field_simp [hsne]; try rw [hs2]; try ring),
      by ext i j; fin_cases i <;> fin_cases j <;>
          simp [modT, semionTh, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply, Complex.I_sq],
      fun b => by rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases b <;>
          (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, hS_e, ite_true, ite_false,
            and_self, and_false, false_and, Fin.reduceEq];
           field_simp [hsne]; try rw [hs2]; try ring), ?_⟩
    rw [hΘ, pow_succ, pow_two]
    have hST : ∀ i j : Fin 2, (semionS * modT semionTh) i j =
        match i, j with
        | 0, 0 => (Real.sqrt 2 : ℂ)⁻¹ | 0, 1 => (Real.sqrt 2 : ℂ)⁻¹ * Complex.I
        | 1, 0 => (Real.sqrt 2 : ℂ)⁻¹ | 1, 1 => -(Real.sqrt 2 : ℂ)⁻¹ * Complex.I := by
      intro i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [hS_e, modT, semionTh, Matrix.diagonal_apply]
    have hST2 : ∀ i j : Fin 2, ((semionS * modT semionTh) * (semionS * modT semionTh)) i j =
        match i, j with
        | 0, 0 => (1 + Complex.I) / 2 | 0, 1 => (1 + Complex.I) / 2
        | 1, 0 => (1 - Complex.I) / 2 | 1, 1 => (-1 + Complex.I) / 2 := by
      intro i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, hST];
         field_simp [hsne]; ring_nf; simp only [Complex.I_sq, hs2]; ring)
    have hS2 : semionS * semionS = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
        (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.one_apply, hS_e, ite_true, ite_false,
          and_self, and_false, false_and, Fin.reduceEq];
         field_simp [hsne]; try rw [hs2]; try ring)
    rw [hS2]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, hST2, hST,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true, ite_false, Fin.reduceEq];
       field_simp [hsne]; ring_nf; try simp only [Complex.I_sq, hs2]; try simp; try ring; try norm_num)
  · intro i j k; rw [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, hS_e, z2N,
        ite_true, ite_false, and_self, and_false, false_and, Fin.reduceEq,
        star_neg, star_inv₀, Complex.star_def, Complex.conj_ofReal, Nat.cast_zero, Nat.cast_one];
       field_simp [hsne] <;> try simp only [hs2] <;> norm_num)

private lemma z22_umc :
    IsUMCDatum (by omega : 0 < 4) z22D toricTh z22S
      (Complex.exp (2 * ↑Real.pi * Complex.I * ((0 : ℚ) : ℂ) / 8)) ∧
    IsUMCDatum (by omega : 0 < 4) z22D threeFermTh z22S
      (Complex.exp (2 * ↑Real.pi * Complex.I * ((4 : ℚ) : ℂ) / 8)) ∧
    SatisfiesVerlinde (by omega : 0 < 4) z22S z22N := by
  have hD : totDim z22D = 2 := by unfold totDim z22D; rw [Fin.sum_univ_four]; simp; norm_num
  have hS_e : ∀ i j : Fin 4, z22S i j = (if (i.val / 2) * (j.val % 2) + (i.val % 2) * (j.val / 2) = 1
      then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) := by
    intro i j; fin_cases i <;> fin_cases j <;> (change (1 / 2 : ℂ) * _ = _; norm_num)
  have hS_sym : z22S.transpose = z22S := by
    ext i j; show z22S j i = z22S i j; fin_cases i <;> fin_cases j <;> simp [hS_e]
  have hS_sq : z22S * z22S = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
      simp [hS_e, Matrix.one_apply] <;> norm_num
  have hS_real : z22S.conjTranspose = z22S := by
    ext i j; show star (z22S j i) = z22S i j; fin_cases i <;> fin_cases j <;>
      simp [hS_e]
  have hS_unit : z22S * z22S.conjTranspose = 1 := by rw [hS_real, hS_sq]
  have hS0 : ∀ a : Fin 4, z22S ⟨0, by omega⟩ a = (z22D a : ℂ) / (totDim z22D : ℂ) := by
    intro a; rw [hD]; fin_cases a <;> simp [hS_e, z22D]
  have hS2_0 : ∀ b : Fin 4, (z22S * z22S) ⟨0, by omega⟩ b = if b = ⟨0, by omega⟩ then 1 else 0 := by
    intro b; rw [hS_sq]; fin_cases b <;> simp [Matrix.one_apply]
  have hΘ0 : Complex.exp (2 * ↑Real.pi * Complex.I * ((0 : ℚ) : ℂ) / 8) = 1 := by simp
  have hΘ4 : Complex.exp (2 * ↑Real.pi * Complex.I * ((4 : ℚ) : ℂ) / 8) = -1 := by
    rw [show (2 * ↑Real.pi * Complex.I * ((4 : ℚ) : ℂ) / 8) = ↑Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hT_tor : ∀ i : Fin 4, toricTh i = if i = 3 then -1 else 1 := fun i => by fin_cases i <;> rfl
  have hT_3f : ∀ i : Fin 4, threeFermTh i = if i = 0 then 1 else -1 := fun i => by fin_cases i <;> rfl
  have hST_check : ∀ (th : Fin 4 → ℂ) (Θ : ℂ),
      (∀ i, th i = if i = 3 then -1 else 1) ∧ Θ = 1 ∨ (∀ i, th i = if i = 0 then 1 else -1) ∧ Θ = -1 →
      (z22S * modT th) ^ 3 = Θ • (z22S * z22S) := by
    intro th Θ hcase
    rw [hS_sq, pow_succ, pow_two]
    have hST_e : ∀ i j : Fin 4, (z22S * modT th) i j = z22S i j * th j := fun i j => by
      simp [Matrix.mul_apply, modT, Matrix.diagonal_apply]
    rcases hcase with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · have hST2_e : ∀ i j : Fin 4, ((z22S * modT th) * (z22S * modT th)) i j =
          ∑ m : Fin 4, z22S i m * th m * (z22S m j * th j) := fun i j => by
        rw [Matrix.mul_apply]; simp only [hST_e]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        (simp only [hST2_e, hST_e, Fin.sum_univ_four, hS_e, ht, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ite_true, ite_false, Fin.reduceEq]; norm_num)
    · have hST2_e : ∀ i j : Fin 4, ((z22S * modT th) * (z22S * modT th)) i j =
          ∑ m : Fin 4, z22S i m * th m * (z22S m j * th j) := fun i j => by
        rw [Matrix.mul_apply]; simp only [hST_e]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        (simp only [hST2_e, hST_e, Fin.sum_univ_four, hS_e, ht, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ite_true, ite_false, Fin.reduceEq]; norm_num)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun a => by fin_cases a <;> norm_num [z22D], by norm_num [z22D], by norm_num [toricTh],
      hS0, hS_sym, hS_unit,
      by ext i j; fin_cases i <;> fin_cases j <;>
          simp [modT, toricTh, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply],
      hS2_0, hST_check toricTh _ (Or.inl ⟨hT_tor, hΘ0⟩)⟩
  · refine ⟨fun a => by fin_cases a <;> norm_num [z22D], by norm_num [z22D], by norm_num [threeFermTh],
      hS0, hS_sym, hS_unit,
      by ext i j; fin_cases i <;> fin_cases j <;>
          simp [modT, threeFermTh, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply],
      hS2_0, hST_check threeFermTh _ (Or.inr ⟨hT_3f, hΘ4⟩)⟩
  · intro i j k
    have hV : ∀ a b c : Fin 4,
        (∑ m : Fin 4, (if (a.val / 2) * (m.val % 2) + (a.val % 2) * (m.val / 2) = 1 then (-1 : ℤ) else 1) *
          (if (b.val / 2) * (m.val % 2) + (b.val % 2) * (m.val / 2) = 1 then (-1 : ℤ) else 1) *
          (if (c.val / 2) * (m.val % 2) + (c.val % 2) * (m.val / 2) = 1 then (-1 : ℤ) else 1)) =
        4 * (z22N a b c : ℤ) := by decide
    have hV_c : (∑ m : Fin 4, (if (i.val / 2) * (m.val % 2) + (i.val % 2) * (m.val / 2) = 1 then (-1 : ℂ) else 1) *
          (if (j.val / 2) * (m.val % 2) + (j.val % 2) * (m.val / 2) = 1 then (-1 : ℂ) else 1) *
          (if (k.val / 2) * (m.val % 2) + (k.val % 2) * (m.val / 2) = 1 then (-1 : ℂ) else 1)) =
        4 * (z22N i j k : ℂ) := by exact_mod_cast hV i j k
    have hs_eq : ∀ a b : Fin 4, z22S a b = (1 / 2 : ℂ) *
        (if (a.val / 2) * (b.val % 2) + (a.val % 2) * (b.val / 2) = 1 then (-1 : ℂ) else 1) := by
      intro a b; rw [hS_e]; split_ifs <;> ring
    have hs0_eq : ∀ m : Fin 4, z22S ⟨0, by omega⟩ m = 1 / 2 := fun m => by rw [hs_eq]; fin_cases m <;> norm_num
    have hstar : ∀ a b : Fin 4, star (z22S a b) = z22S a b := fun a b => by rw [hS_e]; split_ifs <;> norm_num
    have hstep : ∀ m ∈ (Finset.univ : Finset (Fin 4)),
        z22S i m * z22S j m * star (z22S k m) / z22S ⟨0, by omega⟩ m =
          (1 / 4 : ℂ) *
            ((if (i.val / 2) * (m.val % 2) + (i.val % 2) * (m.val / 2) = 1 then (-1 : ℂ) else 1) *
             (if (j.val / 2) * (m.val % 2) + (j.val % 2) * (m.val / 2) = 1 then (-1 : ℂ) else 1) *
             (if (k.val / 2) * (m.val % 2) + (k.val % 2) * (m.val / 2) = 1 then (-1 : ℂ) else 1)) := by
      intro m _; rw [hstar k m, hs0_eq m, hs_eq i m, hs_eq j m, hs_eq k m]; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, hV_c]; ring

private lemma fib_umc :
    IsUMCDatum (by omega : 0 < 2) fibD fibTh fibS
      (Complex.exp (2 * ↑Real.pi * Complex.I * ((14 / 5 : ℚ) : ℂ) / 8)) ∧
    SatisfiesVerlinde (by omega : 0 < 2) fibS fibN := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_pos : 0 < fibPhi := by unfold fibPhi; positivity
  have hphi_sq : fibPhi ^ 2 = fibPhi + 1 := by unfold fibPhi; nlinarith [hs5]
  have hphi_sqC : (fibPhi : ℂ) ^ 2 = (fibPhi : ℂ) + 1 := by exact_mod_cast hphi_sq
  have hD_sq : totDim fibD ^ 2 = 1 + fibPhi ^ 2 := by
    unfold totDim; rw [Real.sq_sqrt (by positivity)]; simp [fibD, Fin.sum_univ_two]
  have hD_pos : 0 < totDim fibD := by unfold totDim; apply Real.sqrt_pos.mpr; simp [fibD, Fin.sum_univ_two]; positivity
  have hDne : (totDim fibD : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hD_pos)
  have hD_sqC : (totDim fibD : ℂ) ^ 2 = 1 + (fibPhi : ℂ) ^ 2 := by exact_mod_cast hD_sq
  have hcos_pi5 : Real.cos (Real.pi / 5) = fibPhi / 2 := by
    unfold fibPhi; rw [Real.cos_pi_div_five]; ring
  have hcos_4pi5 : Real.cos (4 * Real.pi / 5) = -(fibPhi / 2) := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, hcos_pi5]
  have hsin_4pi5 : Real.sin (4 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
  have hsin_pos : 0 < Real.sin (Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_sq : Real.sin (Real.pi / 5) ^ 2 = 1 - fibPhi ^ 2 / 4 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 5), hcos_pi5]
  set ω : ℂ := Complex.exp (4 * ↑Real.pi * Complex.I / 5)
  have hω_re_im : ω = (-(fibPhi / 2) : ℝ) + (Real.sin (Real.pi / 5) : ℝ) * Complex.I := by
    dsimp only [ω]
    rw [show (4 * ↑Real.pi * Complex.I / 5) = ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_4pi5, hsin_4pi5]
  have hω_pow5 : ω ^ 5 = 1 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]
    have : (5 : ℕ) * (4 * ↑Real.pi * Complex.I / 5) = (2 : ℤ) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hω_norm : ω * star ω = 1 := by
    rw [hω_re_im]; simp only [Complex.star_def, map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hR : (-(fibPhi / 2)) ^ 2 + Real.sin (Real.pi / 5) ^ 2 = 1 := by nlinarith [hsin_sq]
    have hC : ((-(fibPhi / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (Real.pi / 5) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hR
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] at hC ⊢
    linear_combination hC - ((Real.sin (Real.pi / 5) : ℝ) : ℂ) ^ 2 * Complex.I_sq
  have hω_min : ω ^ 2 + (fibPhi : ℂ) * ω + 1 = 0 := by
    have hre : (ω + star ω) = -(fibPhi : ℂ) := by
      rw [hω_re_im]; simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have hmul : ω * (ω + star ω + (fibPhi : ℂ)) = 0 := by rw [hre]; simp
    rw [mul_add, mul_add, hω_norm] at hmul; linear_combination hmul
  have hΘ_eq : Complex.exp (2 * ↑Real.pi * Complex.I * ((14 / 5 : ℚ) : ℂ) / 8) =
      (totDim fibD : ℂ)⁻¹ * (1 + (fibPhi : ℂ) ^ 2 * ω) := by
    rw [show (2 * ↑Real.pi * Complex.I * ((14 / 5 : ℚ) : ℂ) / 8) = ((7 * Real.pi / 10 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show 7 * Real.pi / 10 = Real.pi / 5 + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hcos_pi5, hω_re_im]
    apply mul_left_cancel₀ hDne
    rw [← mul_assoc, mul_inv_cancel₀ hDne, one_mul]
    have hre_id : -Real.sin (Real.pi / 5) * totDim fibD = 1 + fibPhi ^ 2 * -(fibPhi / 2) := by
      have hrhs : 1 + fibPhi ^ 2 * -(fibPhi / 2) = -(Real.sqrt 5 / 2) := by
        unfold fibPhi; nlinarith [hs5]
      have hsq : (-Real.sin (Real.pi / 5) * totDim fibD) ^ 2 = (-(Real.sqrt 5 / 2)) ^ 2 := by
        rw [show (-Real.sin (Real.pi / 5) * totDim fibD) ^ 2 = Real.sin (Real.pi / 5) ^ 2 * totDim fibD ^ 2 by ring,
          hsin_sq, hD_sq]; unfold fibPhi; nlinarith [hs5]
      have hneg1 : -Real.sin (Real.pi / 5) * totDim fibD ≤ 0 := by nlinarith [hsin_pos, hD_pos]
      have hneg2 : -(Real.sqrt 5 / 2) ≤ 0 := by linarith [Real.sqrt_nonneg 5]
      rw [hrhs]; nlinarith [sq_nonneg ((-Real.sin (Real.pi / 5) * totDim fibD) - (-(Real.sqrt 5 / 2)))]
    have him_id : fibPhi / 2 * totDim fibD = fibPhi ^ 2 * Real.sin (Real.pi / 5) := by
      have hsq : (fibPhi / 2 * totDim fibD) ^ 2 = (fibPhi ^ 2 * Real.sin (Real.pi / 5)) ^ 2 := by
        have hLHS : (fibPhi / 2 * totDim fibD) ^ 2 = fibPhi ^ 2 / 4 * totDim fibD ^ 2 := by ring
        have hRHS : (fibPhi ^ 2 * Real.sin (Real.pi / 5)) ^ 2 = fibPhi ^ 4 * Real.sin (Real.pi / 5) ^ 2 := by ring
        rw [hLHS, hRHS, hsin_sq, hD_sq]
        linear_combination (fibPhi ^ 2 * (fibPhi ^ 2 + fibPhi - 1) / 4) * hphi_sq
      have hp1 : 0 ≤ fibPhi / 2 * totDim fibD := by positivity
      have hp2 : 0 ≤ fibPhi ^ 2 * Real.sin (Real.pi / 5) := by positivity
      nlinarith [sq_nonneg (fibPhi / 2 * totDim fibD - fibPhi ^ 2 * Real.sin (Real.pi / 5))]
    have hreC : (-(Real.sin (Real.pi / 5) : ℂ)) * (totDim fibD : ℂ) = 1 + (fibPhi : ℂ) ^ 2 * (-(fibPhi / 2 : ℝ) : ℂ) := by
      exact_mod_cast hre_id
    have himC : ((fibPhi / 2 : ℝ) : ℂ) * (totDim fibD : ℂ) = (fibPhi : ℂ) ^ 2 * (Real.sin (Real.pi / 5) : ℂ) := by
      exact_mod_cast him_id
    push_cast at hreC himC ⊢
    linear_combination hreC + Complex.I * himC
  have hFS_e : ∀ i j : Fin 2, fibS i j = (totDim fibD : ℂ)⁻¹ *
      match i, j with
      | 0, 0 => 1 | 0, 1 => (fibPhi : ℂ)
      | 1, 0 => (fibPhi : ℂ) | 1, 1 => -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [fibS]
  have hS_sq : fibS * fibS = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.one_apply, hFS_e, ite_true, ite_false, Fin.reduceEq]
    · field_simp [hDne]; rw [hD_sqC]
    · field_simp [hDne]; ring
    · field_simp [hDne]; ring
    · field_simp [hDne]; rw [hD_sqC, add_comm]
  constructor
  · refine ⟨fun a => by fin_cases a <;> simp [fibD, hphi_pos], by norm_num [fibD], by norm_num [fibTh],
      fun a => by fin_cases a <;> simp [hFS_e, fibD, div_eq_mul_inv, mul_comm],
      by ext i j; show fibS j i = fibS i j; fin_cases i <;> fin_cases j <;> simp [hFS_e],
      by rw [show fibS.conjTranspose = fibS by
          ext i j; show star (fibS j i) = fibS i j; fin_cases i <;> fin_cases j <;>
            simp [hFS_e, Complex.star_def, Complex.conj_ofReal], hS_sq],
      by ext i j; fin_cases i <;> fin_cases j <;>
          simp [modT, fibTh, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            show Complex.exp (4 * ↑Real.pi * Complex.I / 5) * (starRingEnd ℂ) (Complex.exp (4 * ↑Real.pi * Complex.I / 5)) = 1 by
              simpa [Complex.star_def] using hω_norm],
      fun b => by rw [hS_sq]; fin_cases b <;> simp [Matrix.one_apply], ?_⟩
    rw [hΘ_eq, hS_sq, pow_succ, pow_two]
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, (fibPhi : ℂ) * ω], ![(fibPhi : ℂ), -ω]]
    have hM_e : ∀ i j : Fin 2, M i j = match i, j with
        | 0, 0 => 1 | 0, 1 => (fibPhi : ℂ) * ω | 1, 0 => (fibPhi : ℂ) | 1, 1 => -ω := by
      intro i j; fin_cases i <;> fin_cases j <;> rfl
    have hST_eq : fibS * modT fibTh = (totDim fibD : ℂ)⁻¹ • M := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
        (simp [hFS_e, modT, fibTh, hM_e, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul];
         try (first | exact Or.inl rfl | (dsimp only [ω]; ring) | rfl))
    rw [hST_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hω2 : ω ^ 2 = -(fibPhi : ℂ) * ω - 1 := by linear_combination hω_min
    have hω3 : ω ^ 3 = -(fibPhi : ℂ) * ω ^ 2 - ω := by linear_combination ω * hω_min
    have hphi3 : (fibPhi : ℂ) ^ 3 = 2 * (fibPhi : ℂ) + 1 := by
      linear_combination ((fibPhi : ℂ) + 1) * hphi_sqC
    have hphi4 : (fibPhi : ℂ) ^ 4 = 3 * (fibPhi : ℂ) + 2 := by
      linear_combination (fibPhi : ℂ) * hphi3 + 2 * hphi_sqC
    have hM2_e : ∀ i j : Fin 2, (M * M) i j = match i, j with
        | 0, 0 => 1 + (fibPhi : ℂ) ^ 2 * ω | 0, 1 => (fibPhi : ℂ) * ω - (fibPhi : ℂ) * ω ^ 2
        | 1, 0 => (fibPhi : ℂ) - (fibPhi : ℂ) * ω | 1, 1 => (fibPhi : ℂ) ^ 2 * ω + ω ^ 2 := by
      intro i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
        (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, hM_e]; ring)
    have hM3 : M * (M * M) = ((1 + (fibPhi : ℂ) ^ 2) * (1 + (fibPhi : ℂ) ^ 2 * ω)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
        (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, hM_e, hM2_e, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, ite_true, ite_false, Fin.reduceEq];
         ring_nf; simp only [hω3, hω2]; ring_nf; simp only [hphi4, hphi3, hphi_sqC]; ring)
    rw [Matrix.mul_assoc, hM3, smul_smul]
    congr 1
    rw [← hD_sqC]; field_simp [hDne]
  · have hphi_ne : (fibPhi : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hphi_pos)
    intro i j k; rw [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, hFS_e, fibN,
        star_mul', star_inv₀, star_one, star_neg, Complex.star_def, Complex.conj_ofReal,
        Nat.cast_zero, Nat.cast_one];
       field_simp [hDne, hphi_ne];
       try linear_combination -hD_sqC;
       try linear_combination -(fibPhi : ℂ) * hD_sqC + (fibPhi : ℂ) * hphi_sqC;
       try linear_combination (fibPhi : ℂ) * hphi_sqC;
       try linear_combination ((fibPhi : ℂ) ^ 2 + 1) * hphi_sqC - (fibPhi : ℂ) * hD_sqC;
       try ring)

private lemma main_proof :
    (∀ (n : ℕ) (hn : 0 < n) (d : Fin n → ℝ) (θ : Fin n → ℂ) (S : Matrix (Fin n) (Fin n) ℂ) (Θ : ℂ),
      IsUMCDatum hn d θ S Θ →
      S.conjTranspose * modT θ * S * modT θ * S * modT θ = Θ • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      Θ = (totDim d : ℂ)⁻¹ * ∑ a : Fin n, (d a : ℂ) ^ 2 * θ a) ∧
    (∀ (m : ℕ), 0 < m → ∀ Θ : ℂ, Θ ^ m = 1 →
      ∃ c : ℚ, Θ = Complex.exp (2 * ↑Real.pi * Complex.I * (c : ℂ) / 8)) ∧
    (∀ c₁ c₂ : ℚ,
      Complex.exp (2 * ↑Real.pi * Complex.I * (c₁ : ℂ) / 8) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (c₂ : ℂ) / 8) ↔ ∃ k : ℤ, c₁ - c₂ = 8 * k) ∧
    (∀ c₁ c₂ : ℚ,
      Complex.exp (-2 * ↑Real.pi * Complex.I * (c₁ : ℂ) / 24) =
      Complex.exp (-2 * ↑Real.pi * Complex.I * (c₂ : ℂ) / 24) ↔ ∃ k : ℤ, c₁ - c₂ = 24 * k) ∧
    (∀ c : ℚ,
      (Complex.exp (-2 * ↑Real.pi * Complex.I * (c : ℂ) / 24))⁻¹ ^ 3 =
      Complex.exp (2 * ↑Real.pi * Complex.I * (c : ℂ) / 8)) ∧
    (Complex.exp (2 * ↑Real.pi * Complex.I * ((0 : ℚ) : ℂ) / 8) = 1 ∧
     Complex.exp (2 * ↑Real.pi * Complex.I * ((8 : ℚ) : ℂ) / 8) = 1 ∧
     Complex.exp (2 * ↑Real.pi * Complex.I * ((16 : ℚ) : ℂ) / 8) = 1 ∧
     Complex.exp (-2 * ↑Real.pi * Complex.I * ((0 : ℚ) : ℂ) / 24) ≠
       Complex.exp (-2 * ↑Real.pi * Complex.I * ((8 : ℚ) : ℂ) / 24) ∧
     Complex.exp (-2 * ↑Real.pi * Complex.I * ((0 : ℚ) : ℂ) / 24) ≠
       Complex.exp (-2 * ↑Real.pi * Complex.I * ((16 : ℚ) : ℂ) / 24) ∧
     Complex.exp (-2 * ↑Real.pi * Complex.I * ((8 : ℚ) : ℂ) / 24) ≠
       Complex.exp (-2 * ↑Real.pi * Complex.I * ((16 : ℚ) : ℂ) / 24)) ∧
    (IsUMCDatum (by omega : 0 < 2) semionD semionTh semionS
        (Complex.exp (2 * ↑Real.pi * Complex.I * ((1 : ℚ) : ℂ) / 8)) ∧
      SatisfiesVerlinde (by omega : 0 < 2) semionS z2N) ∧
    (IsUMCDatum (by omega : 0 < 4) z22D toricTh z22S
        (Complex.exp (2 * ↑Real.pi * Complex.I * ((0 : ℚ) : ℂ) / 8)) ∧
      IsUMCDatum (by omega : 0 < 4) z22D threeFermTh z22S
        (Complex.exp (2 * ↑Real.pi * Complex.I * ((4 : ℚ) : ℂ) / 8)) ∧
      SatisfiesVerlinde (by omega : 0 < 4) z22S z22N) ∧
    (IsUMCDatum (by omega : 0 < 2) fibD fibTh fibS
        (Complex.exp (2 * ↑Real.pi * Complex.I * ((14 / 5 : ℚ) : ℂ) / 8)) ∧
      SatisfiesVerlinde (by omega : 0 < 2) fibS fibN) := by
  have hmod8 := fun c₁ c₂ => by
    simpa only [Rat.cast_ofNat, one_mul, Rat.cast_one] using phase_eq_iff 8 (by norm_num) 1 (Or.inl rfl) c₁ c₂
  have hmod24 : ∀ c₁ c₂ : ℚ,
      Complex.exp (-2 * ↑Real.pi * Complex.I * (c₁ : ℂ) / 24) =
      Complex.exp (-2 * ↑Real.pi * Complex.I * (c₂ : ℂ) / 24) ↔ ∃ k : ℤ, c₁ - c₂ = 24 * k := fun c₁ c₂ => by
    have := phase_eq_iff 24 (by norm_num) (-1) (Or.inr rfl) c₁ c₂
    simpa only [Rat.cast_ofNat, Rat.cast_neg, Rat.cast_one, show ∀ x : ℂ, (-1 : ℂ) * 2 * ↑Real.pi * Complex.I * x = -2 * ↑Real.pi * Complex.I * x by intro x; ring] using this
  refine ⟨fun n => umc_gauss_sum (n := n), root_of_unity_rat, hmod8, hmod24, ?_, ?_, semion_umc, z22_umc, fib_umc⟩
  · intro c; rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  · refine ⟨by simp,
      by rw [show (2 * ↑Real.pi * Complex.I * ((8 : ℚ) : ℂ) / 8) = (1 : ℤ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I],
      by rw [show (2 * ↑Real.pi * Complex.I * ((16 : ℚ) : ℂ) / 8) = (2 : ℤ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I],
      fun h => by
        obtain ⟨k, hk⟩ := (hmod24 0 8).mp h
        norm_num at hk
        have hZ : (-8 : ℤ) = 24 * k := by exact_mod_cast hk
        omega,
      fun h => by
        obtain ⟨k, hk⟩ := (hmod24 0 16).mp h
        norm_num at hk
        have hZ : (-16 : ℤ) = 24 * k := by exact_mod_cast hk
        omega,
      fun h => by
        obtain ⟨k, hk⟩ := (hmod24 8 16).mp h
        norm_num at hk
        have hZ : (-8 : ℤ) = 24 * k := by exact_mod_cast hk
        omega⟩

end OMAMo377174Proof

theorem OMA.solution : type_of% @OMA.S_mo_377174.main :=
  OMAMo377174Proof.main_proof