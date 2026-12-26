import OMAStatements.S_mo_417906
import Mathlib

open OMA.S_mo_417906

open Polynomial

theorem cubic_deg (a b : ℚ) (P Q : ℚ[X]) (hP : P.natDegree = Q.natDegree + 1) (hP0 : P ≠ 0) :
    (P ^ 3 + C a * P * Q ^ 2 + C b * Q ^ 3).natDegree = 3 * Q.natDegree + 3 ∧
    (P ^ 3 + C a * P * Q ^ 2 + C b * Q ^ 3).leadingCoeff = P.leadingCoeff ^ 3 := by
  have h3 : (P ^ 3).natDegree = 3 * Q.natDegree + 3 := by rw [natDegree_pow, hP]; ring
  have hr : (C a * P * Q ^ 2 + C b * Q ^ 3).natDegree < (P ^ 3).natDegree := by
    rw [h3]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · have h1 : (C a * P * Q ^ 2).natDegree ≤ (C a * P).natDegree + (Q ^ 2).natDegree :=
        natDegree_mul_le
      have h2 := natDegree_C_mul_le a P
      have h4 : (Q ^ 2).natDegree ≤ 2 * Q.natDegree := natDegree_pow_le
      omega
    · have h2 := natDegree_C_mul_le b (Q ^ 3)
      have h4 : (Q ^ 3).natDegree ≤ 3 * Q.natDegree := natDegree_pow_le
      omega
  have he : P ^ 3 + C a * P * Q ^ 2 + C b * Q ^ 3 = P ^ 3 + (C a * P * Q ^ 2 + C b * Q ^ 3) := by
    ring
  rw [he]
  constructor
  · rw [natDegree_add_eq_left_of_natDegree_lt hr, h3]
  · rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hr), leadingCoeff_pow]

theorem quartic_deg (a b : ℚ) (P Q : ℚ[X]) (hP : P.natDegree = Q.natDegree + 1) (hP0 : P ≠ 0) :
    (P ^ 4 - C (2 * a) * P ^ 2 * Q ^ 2 - C (8 * b) * P * Q ^ 3 + C (a ^ 2) * Q ^ 4).natDegree
      = 4 * Q.natDegree + 4 ∧
    (P ^ 4 - C (2 * a) * P ^ 2 * Q ^ 2 - C (8 * b) * P * Q ^ 3 + C (a ^ 2) * Q ^ 4).leadingCoeff
      = P.leadingCoeff ^ 4 := by
  have h4 : (P ^ 4).natDegree = 4 * Q.natDegree + 4 := by rw [natDegree_pow, hP]; ring
  have hr : (- (C (2 * a) * P ^ 2 * Q ^ 2) - C (8 * b) * P * Q ^ 3
      + C (a ^ 2) * Q ^ 4).natDegree < (P ^ 4).natDegree := by
    rw [h4]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
      · rw [natDegree_neg]
        have h1 : (C (2 * a) * P ^ 2 * Q ^ 2).natDegree ≤
            (C (2 * a) * P ^ 2).natDegree + (Q ^ 2).natDegree := natDegree_mul_le
        have h2 := natDegree_C_mul_le (2 * a) (P ^ 2)
        have h3 : (P ^ 2).natDegree ≤ 2 * P.natDegree := natDegree_pow_le
        have h5 : (Q ^ 2).natDegree ≤ 2 * Q.natDegree := natDegree_pow_le
        omega
      · have h1 : (C (8 * b) * P * Q ^ 3).natDegree ≤
            (C (8 * b) * P).natDegree + (Q ^ 3).natDegree := natDegree_mul_le
        have h2 := natDegree_C_mul_le (8 * b) P
        have h5 : (Q ^ 3).natDegree ≤ 3 * Q.natDegree := natDegree_pow_le
        omega
    · have h2 := natDegree_C_mul_le (a ^ 2) (Q ^ 4)
      have h5 : (Q ^ 4).natDegree ≤ 4 * Q.natDegree := natDegree_pow_le
      omega
  have he : P ^ 4 - C (2 * a) * P ^ 2 * Q ^ 2 - C (8 * b) * P * Q ^ 3 + C (a ^ 2) * Q ^ 4
      = P ^ 4 + (- (C (2 * a) * P ^ 2 * Q ^ 2) - C (8 * b) * P * Q ^ 3 + C (a ^ 2) * Q ^ 4) := by
    ring
  rw [he]
  constructor
  · rw [natDegree_add_eq_left_of_natDegree_lt hr, h4]
  · rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hr), leadingCoeff_pow]

theorem am_ne {p : ℚ[X]} (hp : p ≠ 0) : algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 :=
  RatFunc.algebraMap_ne_zero hp

theorem cubic_frac (a b : ℚ) (P Q : ℚ[X]) (hQ : Q ≠ 0) :
    cubic a b (algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q) =
      algebraMap ℚ[X] (RatFunc ℚ) (P ^ 3 + C a * P * Q ^ 2 + C b * Q ^ 3) /
        algebraMap ℚ[X] (RatFunc ℚ) Q ^ 3 := by
  have h := am_ne hQ
  simp only [cubic, map_add, map_mul, map_pow, RatFunc.algebraMap_C]
  field_simp

theorem cubic_ne (a b : ℚ) (P Q : ℚ[X]) (hP : P.natDegree = Q.natDegree + 1) (hP0 : P ≠ 0)
    (hQ : Q ≠ 0) :
    cubic a b (algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q) ≠ 0 := by
  rw [cubic_frac a b P Q hQ]
  refine div_ne_zero (am_ne ?_) (pow_ne_zero _ (am_ne hQ))
  intro h
  have := (cubic_deg a b P Q hP hP0).1
  rw [h, natDegree_zero] at this
  omega

theorem double_eq {K : Type*} [Field K] [CharZero K] (A B x y F : K) (hy : y ≠ 0) (hF : F ≠ 0)
    (h : F * y ^ 2 = x ^ 3 + A * x + B) :
    let X := (x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) / (4 * (x ^ 3 + A * x + B))
    F * (-y - (3 * x ^ 2 + A) * (X - x) / (2 * y * F)) ^ 2 = X ^ 3 + A * X + B := by
  intro X
  have hX : X = (x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) / (4 * (F * y ^ 2)) := by
    rw [h]
  have hB : B = F * y ^ 2 - x ^ 3 - A * x := by rw [h]; ring
  rw [hX, hB]
  field_simp
  ring

def Good (a b : ℚ) (n : ℕ) (P Q : ℚ[X]) : Prop :=
  P.natDegree = Q.natDegree + 1 ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P.leadingCoeff * 4 ^ n = Q.leadingCoeff ∧
    ∃ y : RatFunc ℚ, cubic a b RatFunc.X * y ^ 2 =
      cubic a b (algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q)

theorem base_ne (a b : ℚ) : cubic a b RatFunc.X ≠ 0 := by
  have h := cubic_ne a b X 1 (by simp) X_ne_zero one_ne_zero
  simpa [RatFunc.algebraMap_X] using h

theorem good (a b : ℚ) (n : ℕ) : ∃ P Q, Good a b n P Q := by
  induction n with
  | zero =>
    refine ⟨X, 1, by simp, X_ne_zero, one_ne_zero, by simp, 1, ?_⟩
    simp [RatFunc.algebraMap_X]
  | succ n ih =>
    obtain ⟨P, Q, hd, hP, hQ, hl, y, hy⟩ := ih
    have hc := cubic_deg a b P Q hd hP
    have hq := quartic_deg a b P Q hd hP
    set N := P ^ 4 - C (2 * a) * P ^ 2 * Q ^ 2 - C (8 * b) * P * Q ^ 3 + C (a ^ 2) * Q ^ 4 with hN
    set M := P ^ 3 + C a * P * Q ^ 2 + C b * Q ^ 3 with hM
    have hM0 : M ≠ 0 := by
      intro h
      have := hc.1
      rw [h, natDegree_zero] at this
      omega
    have hN0 : N ≠ 0 := by
      intro h
      have := hq.1
      rw [h, natDegree_zero] at this
      omega
    have h4 : (C (4 : ℚ)) ≠ 0 := by simp
    have h4Q : C (4 : ℚ) * Q ≠ 0 := mul_ne_zero h4 hQ
    have hD0 : C (4 : ℚ) * Q * M ≠ 0 := mul_ne_zero h4Q hM0
    have hDd : (C (4 : ℚ) * Q * M).natDegree = 4 * Q.natDegree + 3 := by
      rw [natDegree_mul h4Q hM0, natDegree_C_mul (by norm_num : (4 : ℚ) ≠ 0), hc.1]
      ring
    refine ⟨N, C 4 * Q * M, by rw [hq.1, hDd], hN0, hD0, ?_, ?_⟩
    · rw [hq.2, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hc.2, ← hl, pow_succ]
      ring
    · have hx := cubic_ne a b P Q hd hP hQ
      have hF := base_ne a b
      have hy0 : y ≠ 0 := by
        intro h
        rw [h] at hy
        apply hx
        rw [← hy]
        ring
      set x := algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q with hxdef
      have hX : algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) (C 4 * Q * M) =
          (x ^ 4 - 2 * RatFunc.C a * x ^ 2 - 8 * RatFunc.C b * x + RatFunc.C a ^ 2) /
            (4 * cubic a b x) := by
        have hQ' := am_ne hQ
        have hM' := am_ne hM0
        rw [hxdef, cubic_frac a b P Q hQ, ← hM, hN]
        simp only [map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_C, map_ofNat]
        field_simp
      refine ⟨-y - (3 * x ^ 2 + RatFunc.C a) *
        (algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) (C 4 * Q * M) - x) /
          (2 * y * cubic a b RatFunc.X), ?_⟩
      rw [hX]
      exact double_eq (RatFunc.C a) (RatFunc.C b) x y (cubic a b RatFunc.X) hy0 hF hy

theorem OMA.solution : type_of% @OMA.S_mo_417906.main := by
  intro a b
  choose P Q h using good a b
  have key : ∀ n, ∃ y : RatFunc ℚ, cubic a b RatFunc.X * y ^ 2 =
      cubic a b (algebraMap ℚ[X] (RatFunc ℚ) (P n) / algebraMap ℚ[X] (RatFunc ℚ) (Q n)) :=
    fun n => (h n).2.2.2.2
  choose y hy using key
  refine ⟨fun n => algebraMap ℚ[X] (RatFunc ℚ) (P n) / algebraMap ℚ[X] (RatFunc ℚ) (Q n), y,
    ?_, fun n => ⟨hy n, ?_, ?_⟩⟩
  · intro n m e
    obtain ⟨-, hPn, hQn, hln, -⟩ := h n
    obtain ⟨-, hPm, hQm, hlm, -⟩ := h m
    simp only at e
    rw [div_eq_div_iff (am_ne hQn) (am_ne hQm), ← map_mul, ← map_mul] at e
    have e' := congrArg leadingCoeff (RatFunc.algebraMap_injective ℚ e)
    rw [leadingCoeff_mul, leadingCoeff_mul, ← hln, ← hlm] at e'
    have hn := leadingCoeff_ne_zero.2 hPn
    have hm := leadingCoeff_ne_zero.2 hPm
    have : (4 : ℚ) ^ m = 4 ^ n := by
      apply mul_left_cancel₀ (mul_ne_zero hn hm)
      linear_combination e'
    exact ((pow_right_injective₀ (by norm_num : (0:ℚ) < 4) (by norm_num)) this).symm
  · intro h0
    obtain ⟨hd, hP, hQ, -⟩ := h n
    apply cubic_ne a b (P n) (Q n) hd hP hQ
    rw [← hy n, h0]
    ring
  · intro c e
    obtain ⟨hd, hP, hQ, -⟩ := h n
    simp only at e
    rw [div_eq_iff (am_ne hQ), ← RatFunc.algebraMap_C, ← map_mul] at e
    have e' := congrArg natDegree (RatFunc.algebraMap_injective ℚ e)
    have := natDegree_C_mul_le c (Q n)
    omega
