import OMAStatements.S_mo_203506
import Mathlib

open OMA.S_mo_203506

private lemma neg_one_pow_natAbs_sub (p q : ℕ) :
    (-1 : ℤ) ^ ((q : ℤ) - (p : ℤ)).natAbs = (-1 : ℤ) ^ (p + q) := by
  have hev : Even (((q : ℤ) - (p : ℤ)).natAbs) ↔ Even (p + q) := by
    have h1 : (((q : ℤ) - (p : ℤ)).natAbs : ℕ) % 2 = (p + q) % 2 := by omega
    simp only [Nat.even_iff, h1]
  by_cases h : Even (p + q)
  · rw [h.neg_one_pow, (hev.mpr h).neg_one_pow]
  · have ho1 : Odd (p + q) := Nat.not_even_iff_odd.mp h
    have ho2 : Odd ((q : ℤ) - (p : ℤ)).natAbs := Nat.not_even_iff_odd.mp (fun he => h (hev.mp he))
    rw [ho1.neg_one_pow, ho2.neg_one_pow]

theorem OMA.solution : type_of% @OMA.S_mo_203506.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n h hsym k
    unfold hhRank
    refine Finset.sum_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpq ⊢
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, by omega⟩
    · rintro ⟨p1, q1⟩ _ ⟨p2, q2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpq
      exact ⟨(q, p), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; exact ⟨⟨hpq.1.2, hpq.1.1⟩, by omega⟩, rfl⟩
    · rintro ⟨p, q⟩ _; exact hsym p q
  · intro n h
    unfold hhRank
    have hmap : ∀ pq ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (pq.2 : ℤ) - (pq.1 : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_product, Finset.mem_range] at hpq
      simp only [Finset.mem_Icc]; omega
    exact Finset.sum_fiberwise_of_maps_to hmap (fun pq => h pq.1 pq.2)
  · intro n h
    unfold hhRank
    have hmap : ∀ pq ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (pq.2 : ℤ) - (pq.1 : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_product, Finset.mem_range] at hpq
      simp only [Finset.mem_Icc]; omega
    calc ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : ℤ) ^ k.natAbs *
            ∑ pq ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
              (fun pq => (pq.2 : ℤ) - (pq.1 : ℤ) = k), h pq.1 pq.2
        = ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            ∑ pq ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
              (fun pq => (pq.2 : ℤ) - (pq.1 : ℤ) = k),
              (-1 : ℤ) ^ (pq.1 + pq.2) * h pq.1 pq.2 := by
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; rintro ⟨p, q⟩ hpq
          have heq : (q : ℤ) - (p : ℤ) = k := (Finset.mem_filter.mp hpq).2
          rw [← heq, neg_one_pow_natAbs_sub p q]
      _ = ∑ pq ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
            (-1 : ℤ) ^ (pq.1 + pq.2) * h pq.1 pq.2 :=
          Finset.sum_fiberwise_of_maps_to hmap _
  · intro n
    constructor
    · unfold hhRank hPn
      have hsum : ∑ pq ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun pq => (pq.2 : ℤ) - (pq.1 : ℤ) = 0), (if pq.1 = pq.2 ∧ pq.1 ≤ n then (1 : ℤ) else 0) =
          ∑ p ∈ Finset.range (n + 1), (1 : ℤ) := by
        refine Finset.sum_bij (fun pq _ => pq.1) ?_ ?_ ?_ ?_
        · rintro ⟨p, q⟩ hpq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpq
          exact Finset.mem_range.mpr hpq.1.1
        · rintro ⟨p1, q1⟩ h1 ⟨p2, q2⟩ h2 heq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
          exact Prod.ext heq (by omega)
        · intro p hp
          have hlt := Finset.mem_range.mp hp
          exact ⟨(p, p), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; exact ⟨⟨hlt, hlt⟩, by omega⟩, rfl⟩
        · rintro ⟨p, q⟩ hpq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpq
          simp [show p = q by omega, show q ≤ n by omega]
      rw [hsum]; simp
    · intro k hk
      unfold hhRank hPn
      apply Finset.sum_eq_zero
      rintro ⟨p, q⟩ hpq
      have hdiff : (q : ℤ) - (p : ℤ) = k := (Finset.mem_filter.mp hpq).2
      have hne : p ≠ q := by omega
      simp [hne]
  · intro g
    have hm1 : hhRank 1 (hCurve g) (-1) = g := by
      unfold hhRank
      have : (Finset.range 2 ×ˢ Finset.range 2).filter
          (fun pq : ℕ × ℕ => (pq.2 : ℤ) - (pq.1 : ℤ) = -1) = {(1, 0)} := by decide
      rw [this]; simp [hCurve]
    have h0 : hhRank 1 (hCurve g) 0 = 2 := by
      unfold hhRank
      have : (Finset.range 2 ×ˢ Finset.range 2).filter
          (fun pq : ℕ × ℕ => (pq.2 : ℤ) - (pq.1 : ℤ) = 0) = {(0, 0), (1, 1)} := by decide
      rw [this]; simp [hCurve]
    have h1 : hhRank 1 (hCurve g) 1 = g := by
      unfold hhRank
      have : (Finset.range 2 ×ˢ Finset.range 2).filter
          (fun pq : ℕ × ℕ => (pq.2 : ℤ) - (pq.1 : ℤ) = 1) = {(0, 1)} := by decide
      rw [this]; simp [hCurve]
    refine ⟨hm1, h0, h1, ?_⟩
    have hIcc : (Finset.Icc (-1 : ℤ) 1) = {-1, 0, 1} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      show (-1 : ℤ) ≠ 0 by norm_num, show (-1 : ℤ) ≠ 1 by norm_num,
      show (0 : ℤ) ≠ 1 by norm_num, or_self, not_false_eq_true, Finset.sum_singleton,
      hm1, h0, h1]
    norm_num; ring
  · intro r hr
    have hsum_all : ∑ j ∈ (Finset.range (r + 1)).filter Even, r.choose j +
        ∑ j ∈ (Finset.range (r + 1)).filter Odd, r.choose j = 2 ^ r := by
      rw [show (Finset.range (r + 1)).filter Odd = (Finset.range (r + 1)).filter (fun j => ¬ Even j) by
        ext j; simp [Nat.not_even_iff_odd]]
      rw [Finset.sum_filter_add_sum_filter_not, Nat.sum_range_choose]
    have halt : ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * (r.choose j : ℤ) = 0 := by
      have h := add_pow (-1 : ℤ) (1 : ℤ) r
      simp only [neg_add_cancel, zero_pow (by omega : r ≠ 0), one_pow, mul_one] at h
      exact h.symm
    have hdiff_z : (∑ j ∈ (Finset.range (r + 1)).filter Even, (r.choose j : ℤ)) -
        (∑ j ∈ (Finset.range (r + 1)).filter Odd, (r.choose j : ℤ)) = 0 := by
      have hsplit : ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * (r.choose j : ℤ) =
          ∑ j ∈ (Finset.range (r + 1)).filter Even, (-1 : ℤ) ^ j * (r.choose j : ℤ) +
          ∑ j ∈ (Finset.range (r + 1)).filter (fun j => ¬ Even j), (-1 : ℤ) ^ j * (r.choose j : ℤ) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit] at halt
      have hev : ∑ j ∈ (Finset.range (r + 1)).filter Even, (-1 : ℤ) ^ j * (r.choose j : ℤ) =
          ∑ j ∈ (Finset.range (r + 1)).filter Even, (r.choose j : ℤ) := by
        apply Finset.sum_congr rfl; intro j hj
        rw [(Finset.mem_filter.mp hj).2.neg_one_pow, one_mul]
      have hodd : ∑ j ∈ (Finset.range (r + 1)).filter (fun j => ¬ Even j), (-1 : ℤ) ^ j * (r.choose j : ℤ) =
          -(∑ j ∈ (Finset.range (r + 1)).filter Odd, (r.choose j : ℤ)) := by
        rw [show (Finset.range (r + 1)).filter (fun j => ¬ Even j) = (Finset.range (r + 1)).filter Odd by
          ext j; simp [Nat.not_even_iff_odd], ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro j hj
        rw [(Finset.mem_filter.mp hj).2.neg_one_pow]; ring
      rw [hev, hodd] at halt
      linarith
    have hsum_z : (∑ j ∈ (Finset.range (r + 1)).filter Even, (r.choose j : ℤ)) +
        (∑ j ∈ (Finset.range (r + 1)).filter Odd, (r.choose j : ℤ)) = (2 : ℤ) ^ r := by
      exact_mod_cast hsum_all
    have h2pow : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by
      rw [← pow_succ', show r - 1 + 1 = r by omega]
    have hev_z : ∑ j ∈ (Finset.range (r + 1)).filter Even, (r.choose j : ℤ) = (2 : ℤ) ^ (r - 1) := by
      linarith
    have hodd_z : ∑ j ∈ (Finset.range (r + 1)).filter Odd, (r.choose j : ℤ) = (2 : ℤ) ^ (r - 1) := by
      linarith
    exact ⟨by exact_mod_cast hev_z, by exact_mod_cast hodd_z⟩
