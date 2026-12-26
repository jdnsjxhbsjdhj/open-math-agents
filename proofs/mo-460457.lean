import OMAStatements.S_mo_460457
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_460457 Polynomial

lemma ld (p : ℕ) [Fact p.Prime] (a : ℤ → ℚ_[p]) (n : ℤ) :
    OMA.S_mo_460457.logDeriv p a n = (n : ℚ_[p]) * a n := rfl

lemma C3 {K : Type} [Field K] : (C (3 : K) : K[X]) = 3 := map_ofNat C 3

lemma coeff_diff {K : Type} [Field K] [CharZero K] (a b : K) (Q : K[X]) (k : ℕ) :
    (ellipticDiff a b Q).coeff (k + 2) = ((k : K) + 3 / 2) * Q.coeff k
      + a * ((k : K) + 5 / 2) * Q.coeff (k + 2) + b * ((k : K) + 3) * Q.coeff (k + 3) := by
  have h : ellipticDiff a b Q = derivative Q * X ^ 3 + C a * (derivative Q * X) + C b * derivative Q
      + C (3 / 2) * (Q * X ^ 2) + C (a / 2) * Q := by
    have h1 : (C (3 / 2) : K[X]) = C 2⁻¹ * 3 := by
      rw [← C3, ← C_mul]; congr 1; ring
    have h2 : (C (a / 2) : K[X]) = C 2⁻¹ * C a := by
      rw [← C_mul]; congr 1; ring
    rw [h1, h2]
    simp only [ellipticDiff, ellipticPoly, derivative_add, derivative_mul, derivative_C,
      derivative_X, derivative_X_pow]
    simp
    rw [C3]
    ring
  rw [h]
  simp only [coeff_add, coeff_C_mul, coeff_mul_X_pow]
  rw [show k + 2 = (k + 1) + 1 from rfl, coeff_mul_X]
  rcases k with _ | k
  · simp [coeff_mul_X_pow', coeff_derivative]
    ring
  · rw [show k + 1 + 1 + 1 = k + 3 from rfl, coeff_mul_X_pow]
    simp only [coeff_derivative, add_assoc, Nat.reduceAdd]
    push_cast
    ring

lemma diff_sub {K : Type} [Field K] (a b : K) (P Q : K[X]) :
    ellipticDiff a b (P - Q) = ellipticDiff a b P - ellipticDiff a b Q := by
  simp only [ellipticDiff, derivative_sub]; ring

lemma diff_add {K : Type} [Field K] (a b : K) (P Q : K[X]) :
    ellipticDiff a b (P + Q) = ellipticDiff a b P + ellipticDiff a b Q := by
  simp only [ellipticDiff, derivative_add]; ring

lemma half_ne {K : Type} [Field K] [CharZero K] (k : ℕ) : (k : K) + 3 / 2 ≠ 0 := by
  intro h
  have : ((2 * k + 3 : ℕ) : K) = 0 := by push_cast; linear_combination 2 * h
  exact absurd (Nat.cast_eq_zero.mp this) (by omega)

lemma diff_ker {K : Type} [Field K] [CharZero K] (a b c d : K) (Q : K[X])
    (h : C c + C d * X + ellipticDiff a b Q = 0) : c = 0 ∧ d = 0 ∧ Q = 0 := by
  have hQ : Q = 0 := by
    by_contra hQ
    have h1 := congrArg (fun P => coeff P (Q.natDegree + 2)) h
    simp only [coeff_add, coeff_diff, coeff_zero, coeff_C_mul] at h1
    rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < Q.natDegree + 2 by omega),
      coeff_eq_zero_of_natDegree_lt (show Q.natDegree < Q.natDegree + 3 by omega)] at h1
    simp [coeff_C, coeff_X, half_ne, hQ] at h1
  subst hQ
  have h0 := congrArg (fun P => coeff P 0) h
  have h1 := congrArg (fun P => coeff P 1) h
  simp [ellipticDiff, coeff_C] at h0 h1
  exact ⟨h0, h1, rfl⟩

lemma diff_ex {K : Type} [Field K] [CharZero K] (a b : K) (n : ℕ) :
    ∀ P : K[X], (∀ m, n + 2 ≤ m → P.coeff m = 0) →
      ∃ c d Q, P = C c + C d * X + ellipticDiff a b Q := by
  induction n with
  | zero =>
    intro P hP
    refine ⟨P.coeff 0, P.coeff 1, 0, ?_⟩
    ext m
    rcases m with _ | _ | m
    · simp [ellipticDiff]
    · simp [ellipticDiff, coeff_C]
    · rw [hP _ (by omega)]
      simp [ellipticDiff, coeff_C, coeff_X]
  | succ n ih =>
    intro P hP
    obtain ⟨c, d, Q, h⟩ := ih (P - ellipticDiff a b (C (P.coeff (n + 2) / ((n : K) + 3 / 2)) * X ^ n)) (by
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [coeff_sub, coeff_diff]
      simp only [coeff_C_mul, coeff_X_pow]
      rw [if_neg (show ¬ k + 2 = n by omega), if_neg (show ¬ k + 3 = n by omega)]
      by_cases hk : k = n
      · subst hk
        have := half_ne (K := K) k
        rw [if_pos rfl, mul_one, mul_div_cancel₀ _ this]
        ring
      · rw [if_neg hk, hP _ (by omega)]
        ring)
    refine ⟨c, d, Q + C (P.coeff (n + 2) / ((n : K) + 3 / 2)) * X ^ n, ?_⟩
    rw [diff_add]
    linear_combination h

lemma inv_norm_le (p : ℕ) [Fact p.Prime] (n : ℤ) : ‖(n : ℚ_[p])‖⁻¹ ≤ n.natAbs := by
  by_cases hn : n = 0
  · simp [hn]
  have h0 : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn
  rw [Padic.norm_eq_zpow_neg_valuation h0, Padic.valuation_intCast, zpow_neg, inv_inv, zpow_natCast]
  have : p ^ padicValInt p n ∣ n.natAbs := pow_padicValNat_dvd
  exact_mod_cast Nat.le_of_dvd (by omega) this

lemma alg_dagger (p : ℕ) [Fact p.Prime] (a : ℤ → ℚ_[p]) (h : IsAlgLaurent p a) :
    IsDaggerLaurent p a := by
  obtain ⟨N, hN⟩ := h
  have hs : ∀ n ∈ Finset.Icc (-(N : ℤ)) N, 0 ≤ ‖a n‖ * 2 ^ n.natAbs := fun n _ => by positivity
  have hS := Finset.sum_nonneg hs
  refine ⟨1 + ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖a n‖ * 2 ^ n.natAbs, 1 / 2,
    by linarith, by norm_num, by norm_num, fun n => ?_⟩
  by_cases hn : N ≤ n.natAbs
  · rw [hN n hn, norm_zero]; positivity
  · have := Finset.single_le_sum hs (show n ∈ Finset.Icc (-(N : ℤ)) N by
      rw [Finset.mem_Icc]; omega)
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith

lemma dagger_tate (p : ℕ) [Fact p.Prime] (a : ℤ → ℚ_[p]) (h : IsDaggerLaurent p a) :
    IsTateLaurent p a := by
  obtain ⟨C, r, hC, h0, h1, h⟩ := h
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) h1
  refine ⟨N, fun n hn => (h n).trans_lt ?_⟩
  have := (pow_le_pow_of_le_one h0.le h1.le hn).trans_lt hN
  rw [lt_div_iff₀ hC] at this
  linarith

lemma dagger_prim (p : ℕ) [Fact p.Prime] (g : ℤ → ℚ_[p]) (h : IsDaggerLaurent p g) :
    IsDaggerLaurent p (fun n => (n : ℚ_[p])⁻¹ * g n) := by
  obtain ⟨C, r, hC, h0, h1, h⟩ := h
  have hs0 : 0 < √r := Real.sqrt_pos.mpr h0
  have hs1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  obtain ⟨M, hM⟩ := (tendsto_self_mul_const_pow_of_lt_one hs0.le hs1).bddAbove_range
  have hM' : ∀ n : ℕ, (n : ℝ) * √r ^ n ≤ M := fun n => hM ⟨n, rfl⟩
  have hM0 : 0 ≤ M := by simpa using hM' 0
  refine ⟨C * (M + 1), √r, by positivity, hs0, hs1, fun n => ?_⟩
  rw [norm_mul, norm_inv]
  calc _ ≤ (n.natAbs : ℝ) * (C * r ^ n.natAbs) :=
        mul_le_mul (inv_norm_le p n) (h n) (norm_nonneg _) (by positivity)
    _ = C * (n.natAbs * √r ^ n.natAbs) * √r ^ n.natAbs := by
        have : r ^ n.natAbs = √r ^ n.natAbs * √r ^ n.natAbs := by
          rw [← mul_pow, Real.mul_self_sqrt h0.le]
        rw [this]; ring
    _ ≤ _ := by
        have := hM' n.natAbs
        gcongr
        linarith

lemma prim_eq (p : ℕ) [Fact p.Prime] (g : ℤ → ℚ_[p]) (n : ℤ) (hn : n ≠ 0) :
    OMA.S_mo_460457.logDeriv p (fun n => (n : ℚ_[p])⁻¹ * g n) n = g n := by
  have h0 : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn
  rw [ld, mul_inv_cancel_left₀ h0]

lemma prim_eq' (p : ℕ) [Fact p.Prime] (g : ℤ → ℚ_[p]) (h : g 0 = 0) :
    OMA.S_mo_460457.logDeriv p (fun n => (n : ℚ_[p])⁻¹ * g n) = g := by
  funext n
  by_cases hn : n = 0
  · subst hn; simp [ld, h]
  · exact prim_eq p g n hn

lemma tate_counter (p : ℕ) [Fact p.Prime] : ∃ g, IsTateLaurent p g ∧ g 0 = 0 ∧
    ¬ ∃ f, IsTateLaurent p f ∧ OMA.S_mo_460457.logDeriv p f = g := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  refine ⟨fun n => if ∃ k : ℕ, n = (p : ℤ) ^ k then (n : ℚ_[p]) else 0, ?_, by simp, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε
      (show ((p : ℝ)⁻¹) < 1 from inv_lt_one_of_one_lt₀ (by exact_mod_cast hp))
    refine ⟨p ^ N, fun n hn => ?_⟩
    dsimp only
    split_ifs with hk
    · obtain ⟨k, rfl⟩ := hk
      have hNk : N ≤ k := by
        rw [Int.natAbs_pow, Int.natAbs_natCast] at hn
        exact (Nat.pow_le_pow_iff_right hp).mp hn
      push_cast
      rw [norm_pow, Padic.norm_p]
      exact (pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hp.le)) hNk).trans_lt hN
    · simpa using hε
  · rintro ⟨f, hf, h⟩
    obtain ⟨N, hN⟩ := hf 1 one_pos
    have h1 := hN ((p : ℤ) ^ N) (by
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self hp).le)
    have h2 := congrFun h ((p : ℤ) ^ N)
    rw [ld, if_pos ⟨N, rfl⟩] at h2
    have h0 : (((p : ℤ) ^ N : ℤ) : ℚ_[p]) ≠ 0 := by
      have : (p : ℤ) ^ N ≠ 0 := pow_ne_zero _ (by omega)
      exact_mod_cast this
    rw [mul_eq_left₀ h0] at h2
    rw [h2] at h1
    simp at h1

end OMA_Helpers

open OMA_Helpers OMA.S_mo_460457 in
theorem OMA.solution : type_of% @OMA.S_mo_460457.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    refine ⟨alg_dagger p, dagger_tate p, ?_, ?_, ?_, ?_, ?_, tate_counter p⟩
    · rintro a ⟨N, h⟩
      exact ⟨N, fun n hn => by simp [ld, h n hn]⟩
    · rintro a ⟨C, r, hC, h0, h1, h⟩
      refine ⟨C, r, hC, h0, h1, fun n => le_trans ?_ (h n)⟩
      rw [ld, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one n)
    · rintro g ⟨N, h⟩
      constructor
      · intro h0
        exact ⟨_, ⟨N, fun n hn => by simp [h n hn]⟩, prim_eq' p g h0⟩
      · rintro ⟨f, _, rfl⟩
        simp [ld]
    · intro g h
      constructor
      · intro h0
        exact ⟨_, dagger_prim p g h, prim_eq' p g h0⟩
      · rintro ⟨f, _, rfl⟩
        simp [ld]
    · intro g h
      refine ⟨fun n => if n = 0 then g 0 else 0, _, ⟨1, fun n hn => ?_⟩, dagger_prim p g h,
        fun n => ?_, by simp⟩
      · exact if_neg (by omega)
      · by_cases hn : n = 0
        · subst hn; simp [ld]
        · rw [prim_eq p g n hn]; simp [hn]
  · intro K _ _ a b
    refine ⟨?_, fun P => ?_⟩
    · simp only [ellipticPoly, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_X_pow,
        map_add, map_mul, map_pow, map_ofNat]
      simp
      rw [C3]
      ring
    · obtain ⟨c, d, Q, h⟩ := diff_ex a b (P.natDegree) P
        (fun m hm => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
      refine ⟨(c, d, Q), h, ?_⟩
      rintro ⟨c', d', Q'⟩ h'
      dsimp only at h'
      obtain ⟨h1, h2, h3⟩ := diff_ker a b (c' - c) (d' - d) (Q' - Q) (by
        rw [diff_sub, Polynomial.C_sub, Polynomial.C_sub]
        linear_combination h - h')
      rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3]
  · intro K _ HB HG HT HB' HG' HT' _ _ _ _ _ _ _ _ _ _ _ _ i q i' q' fB fG fT
      hi hq hex hi' hq' hex' h1 h2 hB hT
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hqx : q x = 0 := hT.1 (by rw [← h2, hx, map_zero, map_zero])
      obtain ⟨y, rfl⟩ := (hex x).mp hqx
      have : fB y = 0 := hi' (by rw [← h1, hx, map_zero])
      rw [hB.1 (this.trans (map_zero fB).symm), map_zero]
    · intro y
      obtain ⟨t, ht⟩ := hT.2 (q' y)
      obtain ⟨x, rfl⟩ := hq t
      obtain ⟨z, hz⟩ := (hex' (y - fG x)).mp (by rw [map_sub, h2, ht, sub_self])
      obtain ⟨w, rfl⟩ := hB.2 z
      exact ⟨x + i w, by rw [map_add, h1, hz]; abel⟩
