import OMAReductions.R_Erdos1052_erdos_1052_R18

namespace OMA.R_Erdos1052_erdos_1052_R18_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R18

/-- Products of bounded length cannot approach 2 strictly from below. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ b : ℝ, b < 2 ∧ ∀ S : Finset ℕ, S.card ≤ k →
    (∀ q ∈ S, 0 < q) → (∏ q ∈ S, (1 + (q : ℝ)⁻¹)) < 2 → (∏ q ∈ S, (1 + (q : ℝ)⁻¹)) ≤ b

/-- Only count full prime powers up to the square of the support size. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let Q := n.primeFactors.image (fun p => p ^ n.factorization p)
    (Q.filter (fun q => q ≤ Q.card ^ 2)).card ≤ k

lemma block_spec {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.image (fun p => p ^ n.factorization p)).card = n.primeFactors.card ∧
    (∀ q ∈ (n.primeFactors.image (fun p => p ^ n.factorization p)), 0 < q) ∧
    (∏ q ∈ (n.primeFactors.image (fun p => p ^ n.factorization p)), (1 + (q : ℝ)⁻¹)) = 2 := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  have hn0 : n ≠ 0 := hpos.ne'
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
    intro p hp p' hp' heq
    have e1 := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    have e2 := Nat.primeFactors_prime_pow (hexp p' hp').ne' (Nat.prime_of_mem_primeFactors hp')
    simp only at heq
    rw [heq, e2] at e1
    exact (Finset.singleton_inj.mp e1).symm
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := prod_primeFactors_pow_self hn0
  have hR : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) = n := by exact_mod_cast hself
  have hS : ∏ p ∈ n.primeFactors, ((1 : ℝ) + (p : ℝ) ^ n.factorization p) = 2 * n := by
    rw [sum_udiv_eq_prod hn0] at hs
    exact_mod_cast hs
  refine ⟨Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have : ∀ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℝ)⁻¹) =
        ((1 : ℝ) + (p : ℝ) ^ n.factorization p) / ((p : ℝ) ^ n.factorization p) := by
      intro p hp
      have : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      push_cast; field_simp; ring
    rw [Finset.prod_congr rfl this, Finset.prod_div_distrib, hS, hR]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    field_simp

lemma tail_bound (T : Finset ℕ) (m : ℕ) (hm : 0 < m) (hc : T.card ≤ m)
    (ht : ∀ q ∈ T, m ^ 2 < q) :
    (1 - (m : ℝ)⁻¹) * (∏ q ∈ T, (1 + (q : ℝ)⁻¹)) ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let x : ℝ := ((m : ℝ) ^ 2)⁻¹
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hbase : 1 - (m : ℝ)⁻¹ ≤ (1 + -x) ^ T.card := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -x) T.card)
    have hmx : (m : ℝ) * x = (m : ℝ)⁻¹ := by unfold x; field_simp
    have hc' : (T.card : ℝ) ≤ m := by exact_mod_cast hc
    linarith [mul_le_mul_of_nonneg_right hc' hx]
  have hw (q : ℕ) : 0 < (1 + (q : ℝ)⁻¹) := by positivity
  refine (mul_le_mul_of_nonneg_right hbase (prod_nonneg fun q _ => (hw q).le)).trans ?_
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_le_one (fun q _ => mul_nonneg (by linarith) (hw q).le) ?_
  intro q hq
  have hq' : (m : ℝ) ^ 2 ≤ q := by exact_mod_cast (ht q hq).le
  have hi : (q : ℝ)⁻¹ ≤ x := inv_anti₀ (by positivity) hq'
  nlinarith [mul_nonneg hx (show 0 ≤ (q : ℝ)⁻¹ by positivity)]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R18.H2 := by
  rintro gap ⟨k, small⟩
  obtain ⟨b, hb, bound⟩ := gap k
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (2 - b))
  have fin : {n | Erdos1052.IsUnitaryPerfect n}.Finite := by
    refine ((Set.finite_Iic (max k N)).biUnion fun j _ => finite_card_primeFactors j).subset ?_
    intro n hn
    change Erdos1052.IsUnitaryPerfect n at hn
    obtain ⟨hc, hp, he⟩ := block_spec hn
    refine Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr ?_) ⟨hn, rfl⟩
    rw [← hc]
    let Q := n.primeFactors.image (fun p => p ^ n.factorization p)
    let m := Q.card
    change m ≤ max k N
    by_contra! h
    have hm : 0 < m := by omega
    let S := Q.filter (fun q => q ≤ m ^ 2)
    let T := Q.filter (fun q => ¬ q ≤ m ^ 2)
    have hs : S.card ≤ k := small n hn
    have ht : T.Nonempty := by
      have hadd : S.card + T.card = m := card_filter_add_card_filter_not (fun q : ℕ => q ≤ m ^ 2)
      exact card_pos.mp (by omega)
    have split : (∏ q ∈ S, (1 + (q : ℝ)⁻¹)) * (∏ q ∈ T, (1 + (q : ℝ)⁻¹)) = 2 :=
      (prod_filter_mul_prod_filter_not _ _ _).trans he
    have ht1 : 1 < ∏ q ∈ T, (1 + (q : ℝ)⁻¹) := by
      obtain ⟨q, hq⟩ := ht
      rw [← mul_prod_erase T (fun i => 1 + (i : ℝ)⁻¹) hq]
      have hr : 1 ≤ ∏ i ∈ T.erase q, (1 + (i : ℝ)⁻¹) :=
        one_le_prod fun i _ => le_add_of_nonneg_right (by positivity)
      refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (by positivity) hr)
      have := hp q (mem_filter.mp hq).1
      exact lt_add_of_pos_right _ (by positivity)
    have hs2 : (∏ q ∈ S, (1 + (q : ℝ)⁻¹)) < 2 := by
      by_contra! hh
      nlinarith
    have hu := bound S hs (fun q hq => hp q (mem_filter.mp hq).1) hs2
    have hl := tail_bound T m hm (card_le_card (filter_subset _ _))
      (fun q hq => lt_of_not_ge (mem_filter.mp hq).2)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hlarge : 2 / (2 - b) < (m : ℝ) :=
      hN.trans (by exact_mod_cast (show N < m by omega))
    have hlow : b < (1 - (m : ℝ)⁻¹) * 2 := by
      have := (div_lt_iff₀ (by linarith : 0 < 2 - b)).mp hlarge
      field_simp
      linarith
    have hpos : 0 ≤ ∏ q ∈ S, (1 + (q : ℝ)⁻¹) := prod_nonneg fun q _ => by positivity
    have hh := mul_le_mul_of_nonneg_left hl hpos
    rw [mul_left_comm, split, mul_one] at hh
    linarith
  obtain ⟨A, hA⟩ := (fin.image (padicValNat 2)).bddAbove
  exact ⟨A, fun n hn _ _ _ _ _ => hA ⟨n, hn, rfl⟩⟩

end OMA.R_Erdos1052_erdos_1052_R18_H2_R1
