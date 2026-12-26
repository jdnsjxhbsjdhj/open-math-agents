import OMAReductions.R_Erdos396_erdos_396_R11_H2_R4_H2_R1

/-! Count allowed cofactors by stripping digits, then sum using the factorization of T!. -/

open Finset Filter

namespace SmallPrimeTail

private lemma digits (p K d : ℕ) (hp : 3 < p) :
    ∃ Q : Finset ℕ, Q.card ≤ K * ((p + 1) / 2) ^ d ∧
      ∀ q < K * p ^ d, (∀ a : ℕ, 1 ≤ a → a ≤ d → 2 * (q % p ^ a) < p ^ a) → q ∈ Q := by
  induction d with
  | zero => exact ⟨range K, by simp, fun q h _ => mem_range.mpr (by simpa using h)⟩
  | succ d ih =>
    obtain ⟨Q, hc, hQ⟩ := ih
    refine ⟨(Q ×ˢ range ((p + 1) / 2)).image (fun x => x.2 + p * x.1), ?_, ?_⟩
    · apply card_image_le.trans
      rw [card_product, card_range, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hc
    intro q h low
    refine mem_image.mpr ⟨(q / p, q % p), mem_product.mpr ⟨hQ _ ?_ ?_, ?_⟩,
      Nat.mod_add_div q p⟩
    · rw [pow_succ, ← mul_assoc] at h
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr h
    · intro a ha hd
      have hh := low (a + 1) (by omega) (by omega)
      rw [pow_succ'] at hh
      rw [← Nat.mod_mul_right_div_self]
      apply Nat.lt_of_mul_lt_mul_left (a := p)
      nlinarith [Nat.mul_div_le (q % (p * p ^ a)) p]
    · have hh := low 1 le_rfl (by omega)
      rw [pow_one] at hh
      exact mem_range.mpr (by omega)

private lemma budget (T : ℕ) (_ht : 1 < T) :
    ∑ p ∈ T.factorial.primeFactors, (T.factorial.factorization p : ℝ) * Real.log p
      ≤ T * Real.log T := by
  have eq : ∏ p ∈ T.factorial.primeFactors, (p : ℝ) ^ T.factorial.factorization p =
      (T.factorial : ℝ) := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero T)
  have h := Real.log_le_log (by positivity : (0 : ℝ) < T.factorial)
    (show (T.factorial : ℝ) ≤ (T : ℝ) ^ T by exact_mod_cast Nat.factorial_le_pow T)
  rw [← eq, Real.log_prod (fun p hp => pow_ne_zero _ (by
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)), Real.log_pow] at h
  simpa only [Real.log_pow] using h

private lemma charge (T p d M L : ℕ) (hp : p.Prime) (hb : 3 < p)
    (decay : (6 : ℝ) * L * M * (d * (3 / 4 : ℝ) ^ d) ≤ 1) (hd : 1 ≤ d)
    (ht : T < p ^ (d + 2)) (ht' : 1 < T) :
    (↑(L * (2 * M * (T / p ^ (d + 1)) * ((p + 1) / 2) ^ d)) : ℝ) * Real.log T ≤
      T.factorial.factorization p * Real.log p := by
  have hf : T / p ^ (d + 1) * p ^ d ≤ T.factorial.factorization p := by
    apply le_trans (b := T / p)
    · apply (Nat.le_div_iff_mul_le hp.pos).mpr
      rw [mul_assoc, ← pow_succ]
      exact Nat.div_mul_le_self _ _
    rw [Nat.factorization_factorial hp (show Nat.log p T < Nat.log p T + 2 by omega)]
    simpa using (single_le_sum (f := fun j => T / p ^ j) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p T + 2) by simp))
  have hh : (↑((p + 1) / 2 : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * p := by
    have : 4 * (↑((p + 1) / 2 : ℕ) : ℝ) ≤ 3 * p := by exact_mod_cast
      (show 4 * ((p + 1) / 2) ≤ 3 * p by omega)
    linarith
  have hl : Real.log T ≤ 3 * (d : ℝ) * Real.log p := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < T)
      (show (T : ℝ) ≤ (p : ℝ) ^ (d + 2) by exact_mod_cast ht.le)
    rw [Real.log_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_cast; omega)
      (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)))
  have pos := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast hp.one_lt.le)
  push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (L : ℝ) * (2 * M * ↑(T / p ^ (d + 1)) * ((3 / 4 : ℝ) * p) ^ d) *
        (3 * d * Real.log p) := by
          have := Real.log_nonneg (show 1 ≤ (T : ℝ) by exact_mod_cast ht'.le)
          gcongr
    _ = (6 * L * M * (d * (3 / 4 : ℝ) ^ d)) *
        (↑(T / p ^ (d + 1) * p ^ d : ℕ) * Real.log p) := by
          rw [mul_pow, Nat.cast_mul, Nat.cast_pow]
          ring
    _ ≤ 1 * ((T.factorial.factorization p : ℝ) * Real.log p) := by
      apply mul_le_mul decay _ (by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) pos
    _ = _ := one_mul _

end SmallPrimeTail

open SmallPrimeTail

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R4_H2_R1.H2 := by
  intro M B L hB hM _hL _cop
  have lim := (tendsto_self_mul_const_pow_of_lt_one (r := (3 / 4 : ℝ))
    (by norm_num) (by norm_num)).const_mul (6 * (L : ℝ) * M)
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨n + 2, 2, ?_⟩
  intro T ht i _hi
  let P := T.factorial.primeFactors.filter (fun p => B < p ∧ p ^ (n + 2) ≤ T)
  let d := fun p => Nat.log p T - 1
  let K := fun p => 2 * M * (T / p ^ (d p + 1))
  have info (p : ℕ) (h : p ∈ P) :
      p.Prime ∧ 3 < p ∧ n + 1 ≤ d p ∧ d p + 1 = Nat.log p T := by
    obtain ⟨h', hb, he⟩ := mem_filter.mp h
    have hp := (Nat.mem_primeFactors.mp h').1
    have := Nat.le_log_of_pow_le hp.one_lt he
    unfold d
    exact ⟨hp, by omega, by omega, by omega⟩
  choose! Q size cover using fun p (h : p ∈ P) => digits p (K p) (d p) (info p h).2.1
  let E := fun p => (Q p).image (fun q => (p * q + i + 1) / M - 1)
  refine ⟨P.biUnion E, ?_, ?_⟩
  · have hlog := Real.log_pos (show 1 < (T : ℝ) by exact_mod_cast ht)
    suffices h : (↑(L * (P.biUnion E).card) : ℝ) * Real.log T ≤ T * Real.log T by
      exact_mod_cast le_of_mul_le_mul_right h hlog
    calc
      _ ≤ (↑(L * ∑ p ∈ P, (K p * ((p + 1) / 2) ^ d p)) : ℝ) * Real.log T := by
        apply mul_le_mul_of_nonneg_right _ hlog.le
        exact_mod_cast Nat.mul_le_mul_left L (card_biUnion_le.trans
          (sum_le_sum fun p h => (show (E p).card ≤ _ from card_image_le).trans (size p h)))
      _ ≤ ∑ p ∈ P, (T.factorial.factorization p : ℝ) * Real.log p := by
        rw [mul_sum, Nat.cast_sum, sum_mul]
        apply sum_le_sum
        intro p h
        obtain ⟨hp, hb, hd, he⟩ := info p h
        apply charge T p (d p) M L hp hb (hn _ (by omega)).le (by omega) _ ht
        rw [show d p + 2 = (Nat.log p T).succ by omega]
        exact Nat.lt_pow_succ_log_self hp.one_lt T
      _ ≤ _ := by
        apply le_trans _ (budget T ht)
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p h _
        exact mul_nonneg (by positivity) (Real.log_nonneg (by
          exact_mod_cast (Nat.mem_primeFactors.mp h).1.one_lt.le))
  intro t htk p q hp hb he eq low
  have hpt : p ≤ T := (Nat.le_self_pow (by omega : n + 2 ≠ 0) p).trans he
  have h : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp, hp.dvd_factorial.mpr hpt, Nat.factorial_ne_zero T⟩, hb, he⟩
  have hd := (info p h).2.2.2
  have hpow : p ^ (d p + 1) ≤ T := hd ▸ Nat.pow_log_le_self p (by omega : T ≠ 0)
  refine mem_biUnion.mpr ⟨p, h, mem_image.mpr ⟨q, cover p h q ?_ ?_, ?_⟩⟩
  · have hbound : T < 2 * (T / p ^ (d p + 1)) * p ^ (d p + 1) := by
      have hrem := Nat.mod_lt T (pow_pos hp.pos (d p + 1))
      have hdiv := Nat.mod_add_div T (p ^ (d p + 1))
      have hle := Nat.le_mul_of_pos_right (p ^ (d p + 1)) (Nat.div_pos hpow (pow_pos hp.pos _))
      rw [mul_assoc, mul_comm (T / _)]
      omega
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    calc
      p * q < M * (t + 1) := by omega
      _ ≤ M * T := Nat.mul_le_mul_left _ htk
      _ < _ := Nat.mul_lt_mul_of_pos_left hbound hM
      _ = _ := by unfold K; rw [pow_succ]; ring
  · intro a ha had
    exact low a ha ((Nat.pow_le_pow_right hp.pos (Nat.succ_le_succ had)).trans hpow)
  · rw [← eq, Nat.mul_div_cancel_left _ hM, Nat.add_sub_cancel]
