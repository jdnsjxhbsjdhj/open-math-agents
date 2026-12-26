import OMAStatements.S_mo_69822
import Mathlib

open OMA.S_mo_69822
open Polynomial
open scoped ComplexConjugate

namespace OMA.P_mo_69822

lemma cancel_negative_norm (c x : ℂ) (h : x = -(c * conj c) * x) : x = 0 := by
  have hn : (1 + (Complex.normSq c : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    linarith [Complex.normSq_nonneg c]
  rw [Complex.mul_conj] at h
  have hz : (1 + (Complex.normSq c : ℂ)) * x = 0 := by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left hn

lemma antipodal_obstruction (A : Units (Matrix (Fin 2) (Fin 2) ℂ)) (c : ℂ) :
    A.val ≠ c • (A.val.map (starRingEnd ℂ) * antipodalMat) := by
  intro h
  have h₀ (i : Fin 2) : A.val i 0 = c * conj (A.val i 1) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, antipodalMat] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i 0) h
  have h₁ (i : Fin 2) : A.val i 1 = -(c * conj (A.val i 0)) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, antipodalMat] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i 1) h
  have hz (i : Fin 2) : A.val i 0 = 0 := by
    apply cancel_negative_norm c
    conv_lhs => rw [h₀ i, h₁ i]
    simp
    ring
  apply A.ne_zero
  ext i j
  fin_cases j <;> simp [hz, h₁]

lemma affine_eval (P : Polynomial ℂ) (a b x : ℂ) (ha : a ≠ 0) :
    (affineConj a b P).eval (a * x + b) = a * P.eval x + b := by
  simp [affineConj, eval_comp, ← mul_assoc, ha]

lemma conj_eval (P : Polynomial ℂ) (z : ℂ) :
    (conjPoly P).eval (conj z) = conj (P.eval z) := by
  rw [conjPoly, eval_map, eval₂_at_apply]

lemma real_coeff (P : Polynomial ℂ)
    (h : ∀ z : ℂ, P.eval (conj z) = conj (P.eval z)) :
    ∀ k : ℕ, (P.coeff k).im = 0 := by
  have he : conjPoly P = P := by
    apply eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono ?_
    intro z _
    have hz := (conj_eval P (conj z)).trans (congrArg (starRingEnd ℂ) (h z))
    simpa using hz
  intro k
  apply Complex.conj_eq_iff_im.mp
  simpa [conjPoly] using congrArg (fun Q : Polynomial ℂ => Q.coeff k) he

lemma no_period (P : Polynomial ℂ) (hd : 1 < P.natDegree) (t : ℂ)
    (h : ∀ z : ℂ, P.eval (z + t) = P.eval z + t) : t = 0 := by
  by_contra ht
  have hi : Function.Injective (fun n : ℕ => (n : ℂ) * t) := by
    intro m n hmn
    exact_mod_cast (mul_right_cancel₀ ht hmn)
  have he : P - X = C (P.eval 0) := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hi).mono ?_
    rintro z ⟨n, rfl⟩
    change (P - X).eval ((n : ℂ) * t) = (C (P.eval 0)).eval ((n : ℂ) * t)
    simp only [eval_sub, eval_X, eval_C]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, h]
      linear_combination ih
  have hdeg := congrArg natDegree he
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hd), natDegree_C] at hdeg
  omega

lemma descent (P : Polynomial ℂ) (a b : ℂ)
    (hd : 1 ≤ P.natDegree) (ha : a ≠ 0) (he : conjPoly P = affineConj a b P) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ k : ℕ, ((affineConj α β P).coeff k).im = 0 := by
  have hP : P ≠ 0 := by rintro rfl; simp at hd
  let n := P.natDegree - 1
  have hdn : P.natDegree = n + 1 := by dsimp [n]; omega
  have hlead : conj P.leadingCoeff * a ^ n = P.leadingCoeff := by
    have hq : (C a⁻¹ * (X - C b)).natDegree = 1 := by
      rw [natDegree_C_mul (inv_ne_zero ha), natDegree_X_sub_C]
    have hc : (C a * P.comp (C a⁻¹ * (X - C b))).natDegree = P.natDegree := by
      rw [natDegree_C_mul ha, natDegree_comp, hq, mul_one]
    have hlt : (C b).degree < (C a * P.comp (C a⁻¹ * (X - C b))).degree :=
      degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (hc ▸ hd))
    have hl := congrArg leadingCoeff he
    simp only [conjPoly, leadingCoeff_map, affineConj, leadingCoeff_add_of_degree_lt' hlt,
      leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hq]; decide),
      leadingCoeff_X_sub_C, mul_one] at hl
    rw [hdn, pow_succ, inv_pow] at hl
    rw [hl]
    field_simp
  by_cases hd1 : P.natDegree ≤ 1
  · have hn : n = 0 := by omega
    have hs : conj (P.coeff 1) = P.coeff 1 := by
      simpa [hn, leadingCoeff, show P.natDegree = 1 by omega] using hlead
    have hlin (x : ℂ) : P.eval x = P.coeff 1 * x + P.coeff 0 := by
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hd1]
      simp
    suffices hf : ∃ α β r : ℂ, α ≠ 0 ∧ conj r = r ∧
        α * P.coeff 0 + β = P.coeff 1 * β + r by
      obtain ⟨α, β, r, hα, hr, hb⟩ := hf
      refine ⟨α, β, hα, real_coeff _ ?_⟩
      have hform (z : ℂ) : (affineConj α β P).eval z = P.coeff 1 * z + r := by
        obtain ⟨x, rfl⟩ : ∃ x, α * x + β = z := ⟨α⁻¹ * (z - β), by field_simp; ring⟩
        rw [affine_eval _ _ _ _ hα, hlin]
        linear_combination hb
      intro z
      simp [hform, hs, hr]
    by_cases hm : P.coeff 1 = 1
    · by_cases hp : P.coeff 0 = 0
      · exact ⟨1, 0, 0, one_ne_zero, map_zero _, by simp [hp]⟩
      · exact ⟨(P.coeff 0)⁻¹, 0, 1, inv_ne_zero hp, map_one _, by simp [hp]⟩
    · refine ⟨1, P.coeff 0 / (P.coeff 1 - 1), 0, one_ne_zero, map_zero _, ?_⟩
      field_simp [sub_ne_zero.mpr hm]
      ring
  have hl := congrArg Complex.normSq hlead
  rw [Complex.normSq_mul, Complex.normSq_conj, map_pow] at hl
  have hn : Complex.normSq a = 1 := by
    apply (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg a) (by omega : n ≠ 0)).mp
    exact mul_left_cancel₀ (Complex.normSq_pos.mpr (leadingCoeff_ne_zero.mpr hP)).ne'
      (hl.trans (mul_one _).symm)
  have hunit : a * conj a = 1 := by simp [Complex.mul_conj, hn]
  have hcomm (x : ℂ) :
      P.eval (conj a * conj x + conj b) = conj a * conj (P.eval x) + conj b := by
    have h := conj_eval P (conj (a * x + b))
    rw [Complex.conj_conj, he, affine_eval _ _ _ _ ha] at h
    simpa using (congrArg (starRingEnd ℂ) h).symm
  have hsquare (x : ℂ) :
      conj a * conj (conj a * conj x + conj b) + conj b = x + (conj a * b + conj b) := by
    simp only [map_add, map_mul, Complex.conj_conj]
    calc
      _ = (a * conj a) * x + (conj a * b + conj b) := by ring
      _ = _ := by simp [hunit]
  have hshift : conj a * b + conj b = 0 := by
    apply no_period P (by omega)
    intro z
    rw [← hsquare, hcomm, hcomm, hsquare]
  obtain ⟨α, hα, hαc⟩ : ∃ α : ℂ, α ≠ 0 ∧ conj α = α * conj a := by
    by_cases hm : a = -1
    · exact ⟨Complex.I, Complex.I_ne_zero, by simp [hm, Complex.conj_I]⟩
    refine ⟨1 + a, by intro h; apply hm; linear_combination h, ?_⟩
    rw [map_add, map_one, add_mul, one_mul, hunit, add_comm]
  let β : ℂ := -(α * conj b) / 2
  have hβ : conj β = α * conj b + β := by
    dsimp [β]
    rw [map_div₀, map_neg, map_mul, Complex.conj_conj, hαc]
    simp only [map_ofNat]
    linear_combination (-α / 2) * hshift
  refine ⟨α, β, hα, real_coeff _ ?_⟩
  intro z
  obtain ⟨x, rfl⟩ : ∃ x, α * x + β = z := ⟨α⁻¹ * (z - β), by field_simp; ring⟩
  have hcoord (y : ℂ) : conj (α * y + β) = α * (conj a * conj y + conj b) + β := by
    rw [map_add, map_mul, hαc, hβ]
    ring
  rw [hcoord x, affine_eval _ _ _ _ hα, affine_eval _ _ _ _ hα, hcoord, hcomm]

lemma coeff_sum_powers (f : ℕ → ℂ) (d k : ℕ) :
    (∑ m ∈ Finset.range (d + 1), f m • X ^ m : Polynomial ℂ).coeff k =
      if k ≤ d then f k else 0 := by
  classical
  simp only [finsetSum_coeff, coeff_smul, smul_eq_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Nat.lt_succ_iff]

lemma rev_coeff (d : ℕ) (P : Polynomial ℂ) (k : ℕ) :
    (revNeg d P).coeff k = if k ≤ d then (-1 : ℂ) ^ (d-k) * P.coeff (d-k) else 0 :=
  coeff_sum_powers _ _ _

lemma partner_coeff (d : ℕ) (P : Polynomial ℂ) (k : ℕ) :
    (antipodalPartner d P).coeff k =
      if k ≤ d then (-1 : ℂ) ^ (k+1) * conj (P.coeff (d-k)) else 0 :=
  coeff_sum_powers _ _ _

lemma rev_eval (d : ℕ) (P : Polynomial ℂ) (hd : P.natDegree ≤ d) (z : ℂ) (hz : z ≠ 0) :
    (revNeg d P).eval z = z ^ d * P.eval (-z⁻¹) := by
  conv_rhs => rw [P.as_sum_range' (d+1) (by omega)]
  simp only [revNeg, eval_finsetSum, eval_smul, eval_pow, eval_X, smul_eq_mul, eval_monomial,
    Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k => z ^ d * (P.coeff k * (-z⁻¹) ^ k))]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Nat.add_sub_cancel, neg_pow (z⁻¹), inv_pow]
  have hdk : d - k + k = d := by
    have := Finset.mem_range.mp hk
    omega
  conv_rhs => lhs; rw [← hdk, pow_add]
  field_simp

lemma odd_case (d : ℕ) (P : Polynomial ℂ) (ho : d % 2 = 1) (hd : P.natDegree ≤ d) :
    let Q := antipodalPartner d P
    conjPoly Q = revNeg d P ∧ conjPoly P = -revNeg d Q ∧
      ∀ z : ℂ, z ≠ 0 → P.eval (-z⁻¹) ≠ 0 → Q.eval (-z⁻¹) ≠ 0 →
        (conjPoly P).eval z / (conjPoly Q).eval z =
          mobius antipodalMat (P.eval (-z⁻¹) / Q.eval (-z⁻¹)) := by
  intro Q
  have hc (k : ℕ) := partner_coeff d P k
  have hs (k : ℕ) (hk : k ≤ d) : (-1 : ℂ) ^ (k+1) = (-1) ^ (d-k) := by
    rw [neg_one_pow_eq_pow_mod_two (k+1), neg_one_pow_eq_pow_mod_two (d-k)]
    congr 1
    omega
  have h₁ : conjPoly Q = revNeg d P := by
    ext k
    rw [conjPoly, coeff_map, hc, rev_coeff]
    split_ifs with hk
    · simp [hs k hk]
    · simp
  have h₂ : conjPoly P = -revNeg d Q := by
    ext k
    rw [conjPoly, coeff_map, coeff_neg, rev_coeff]
    split_ifs with hk
    · rw [hc, if_pos (by omega), show d - (d - k) = k by omega, pow_succ]
      have he : (-1 : ℂ) ^ (d-k) * (-1) ^ (d-k) = 1 := by
        rw [← mul_pow]; simp
      calc
        _ = ((-1 : ℂ) ^ (d-k) * (-1) ^ (d-k)) * conj (P.coeff k) := by rw [he, one_mul]
        _ = _ := by ring
    · simp [coeff_eq_zero_of_natDegree_lt (show P.natDegree < k by omega)]
  have hQ : Q.natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [hc, if_neg (not_le.mpr hk)]
  refine ⟨h₁, h₂, fun z hz hp hq => ?_⟩
  rw [h₁, h₂, eval_neg, rev_eval _ _ hQ _ hz, rev_eval _ _ hd _ hz]
  simp [mobius, antipodalMat]
  field_simp

lemma even_case (d : ℕ) (P Q : Polynomial ℂ) (lam : ℂ) (he : d % 2 = 0)
    (h₁ : conjPoly Q = C lam * revNeg d P) (h₂ : conjPoly P = C (-lam) * revNeg d Q) :
    P = 0 ∧ Q = 0 := by
  have hcoeff₁ (k : ℕ) := congrArg (fun R : Polynomial ℂ => R.coeff k) h₁
  have hcoeff₂ (k : ℕ) := congrArg (fun R : Polynomial ℂ => R.coeff k) h₂
  simp only [conjPoly, coeff_map, coeff_C_mul, rev_coeff] at hcoeff₁ hcoeff₂
  have hP : P = 0 := by
    ext k
    rw [coeff_zero]
    by_cases hk : k ≤ d
    · have hQ := hcoeff₁ (d - k)
      have hP := hcoeff₂ k
      simp only [if_pos hk] at hP
      rw [if_pos (by omega), show d - (d - k) = k by omega] at hQ
      apply cancel_negative_norm lam
      have hh := congrArg (starRingEnd ℂ) hP
      simp only [Complex.conj_conj, map_mul, map_neg, map_pow, map_one] at hh
      rw [hQ] at hh
      calc
        _ = _ := hh
        _ = -(lam * conj lam) * ((-1 : ℂ) ^ (k + (d-k)) * P.coeff k) := by
          rw [pow_add]; ring
        _ = _ := by rw [show k + (d-k) = d by omega, neg_one_pow_eq_pow_mod_two, he, pow_zero, one_mul]
    · have h := hcoeff₂ k
      rw [if_neg hk, mul_zero] at h
      exact (starRingEnd ℂ).injective (by simpa using h)
  refine ⟨hP, ?_⟩
  rw [hP] at hcoeff₁
  ext k
  apply (starRingEnd ℂ).injective
  simp [hcoeff₁]

end OMA.P_mo_69822

open OMA.P_mo_69822

theorem OMA.solution : type_of% @OMA.S_mo_69822.main := by
  refine ⟨⟨?_, ?_, ?_, antipodal_obstruction⟩, descent, odd_case, even_case⟩
  · intro z
    simp [mobius]
  · intro c A z hc
    simp only [mobius, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_add]
    exact mul_div_mul_left _ _ hc
  · intro A B z hz
    simp only [mobius, Matrix.mul_apply, Fin.sum_univ_two]
    let t := B 1 0 * z + B 1 1
    change t ≠ 0 at hz
    generalize hu : B 0 0 * z + B 0 1 = u
    have hh (i : Fin 2) :
        (A i 0 * B 0 0 + A i 1 * B 1 0) * z + (A i 0 * B 0 1 + A i 1 * B 1 1) =
          A i 0 * u + A i 1 * t := by
      rw [← hu]
      dsimp [t]
      ring
    rw [hh 0, hh 1]
    change (A 0 0 * u + A 0 1 * t) / (A 1 0 * u + A 1 1 * t) =
      (A 0 0 * (u / t) + A 0 1) / (A 1 0 * (u / t) + A 1 1)
    rw [← div_div_div_cancel_right₀ hz]
    congr 1 <;> field_simp
