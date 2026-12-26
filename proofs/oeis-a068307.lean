import OMAStatements.S_oeis_a068307
import Mathlib

namespace OMA_H_O
open OMA.S_oeis_a068307

lemma mem_a (n p q r : ℕ) : (p, q, r) ∈ (((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
    (fun t => t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n)) ↔
    p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ p + q + r = n := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, h⟩ <;> omega

lemma pos (n p q r : ℕ) (h : p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ p + q + r = n) :
    0 < a n := by
  unfold a
  exact Finset.card_pos.mpr ⟨(p, q, r), (mem_a n p q r).2 h⟩

lemma small (n : ℕ) (hn : n < 6) : a n = 0 := by
  unfold a
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨p, q, r⟩ h
  rw [mem_a] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have := h1.two_le
  omega

lemma even (n : ℕ) (hn : Even n) : a n = goldbach2 (n - 2) := by
  unfold a goldbach2
  refine Finset.card_nbij' (fun t => (t.2.1, t.2.2)) (fun t => (2, t.1, t.2)) ?_ ?_ ?_ ?_
  all_goals
    try (rintro ⟨p, q, r⟩ h
         have h := (mem_a n p q r).1 (by simpa only [Finset.mem_coe] using h)
         obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
         have hp : p = 2 := by
           by_contra hne
           have := h1.two_le
           have o1 := h1.odd_of_ne_two hne
           have o2 := h2.odd_of_ne_two (by omega)
           have o3 := h3.odd_of_ne_two (by omega)
           rw [Nat.odd_iff] at o1 o2 o3
           rw [Nat.even_iff] at hn
           omega
         subst hp)
  · simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨?_, ?_⟩, h2, h3, h5, ?_⟩ <;> omega
  · rintro ⟨q, r⟩ h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_range] at h
    obtain ⟨_, h2, h3, h5, h6⟩ := h
    have := h2.two_le
    rw [Finset.mem_coe]
    exact (mem_a n 2 q r).2 ⟨Nat.prime_two, h2, h3, this, h5, by omega⟩
  · rfl
  · rintro ⟨q, r⟩ h
    rfl

lemma hurt (n : ℕ) : a n =
      ∑ k ∈ Finset.Icc 1 (n / 3),
        ∑ i ∈ Finset.Icc k ((n - k) / 2),
          if k.Prime ∧ i.Prime ∧ (n - i - k).Prime then 1 else 0 := by
  rw [Finset.sum_sigma', ← Finset.card_filter]
  unfold a
  refine Finset.card_bij (fun t _ => (⟨t.1, t.2.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
  · rintro ⟨p, q, r⟩ h
    rw [mem_a] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have := h1.two_le
    have e : n - q - p = r := by omega
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc]
    rw [e]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h1, h2, h3⟩ <;> omega
  · rintro ⟨p, q, r⟩ h ⟨p', q', r'⟩ h' he
    rw [mem_a] at h h'
    simp only [Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨rfl, rfl⟩ := he
    have : r = r' := by omega
    rw [this]
  · rintro ⟨k, i⟩ h
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at h
    obtain ⟨⟨⟨_, _⟩, _, _⟩, h1, h2, h3⟩ := h
    exact ⟨(k, i, n - i - k), (mem_a _ _ _ _).2 ⟨h1, h2, h3, by omega, by omega, by omega⟩, rfl⟩

lemma odds (n : ℕ) (ho : Odd n) (h7 : 7 ≤ n) (h35 : n ≤ 35) : 0 < a n := by
  rw [Nat.odd_iff] at ho
  interval_cases n <;> first
    | omega
    | (refine pos _ 2 2 3 ?_; norm_num; done)
    | (refine pos _ 3 3 3 ?_; norm_num; done)
    | (refine pos _ 3 3 5 ?_; norm_num; done)
    | (refine pos _ 3 3 7 ?_; norm_num; done)
    | (refine pos _ 3 5 7 ?_; norm_num; done)
    | (refine pos _ 3 3 11 ?_; norm_num; done)
    | (refine pos _ 3 3 13 ?_; norm_num; done)
    | (refine pos _ 3 5 13 ?_; norm_num; done)
    | (refine pos _ 3 3 17 ?_; norm_num; done)
    | (refine pos _ 3 3 19 ?_; norm_num; done)
    | (refine pos _ 3 5 19 ?_; norm_num; done)
    | (refine pos _ 3 3 23 ?_; norm_num; done)
    | (refine pos _ 3 5 23 ?_; norm_num; done)
    | (refine pos _ 5 5 23 ?_; norm_num; done)
    | (refine pos _ 3 3 29 ?_; norm_num; done)
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_oeis_a068307.main := by
  exact ⟨OMA_H_O.even, OMA_H_O.small, OMA_H_O.hurt, OMA_H_O.odds⟩
