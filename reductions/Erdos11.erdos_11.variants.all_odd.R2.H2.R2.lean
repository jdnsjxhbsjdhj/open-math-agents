import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R2

/-!
Sieve six consecutive positive exponents. Each of 9, 25 and 49
can strike at most once, since none divides 2^d - 1 for 1 ≤ d ≤ 5.
The remaining open estimate asks for a window with at most two positions
struck by squares of primes ≥ 11. This sufficient condition may be stronger
than the original conjecture.
-/

namespace OMA.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R2

open Finset

/-- Local spacing for the three small odd primes. -/
def H1 : Prop :=
  ∀ n a p : ℕ, 2 ^ (a + 5) ≤ n → p ∈ ({3, 5, 7} : Finset ℕ) →
    (((range 6).filter fun i => p * p ∣ n - 2 ^ (a + i))).card ≤ 1

/-- A sparse window for the large prime squares. The exceptional set
counts positions only once even when several squares divide a difference. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 24 ≤ n →
    ∃ a : ℕ, 0 < a ∧ 2 ^ (a + 5) ≤ n ∧
      ∃ s : Finset ℕ, s.card ≤ 2 ∧
        ∀ i : ℕ, i < 6 → ∀ p : ℕ, Nat.Prime p → 11 ≤ p →
          p * p ∣ n - 2 ^ (a + i) → i ∈ s

theorem spacing : H1 := by
  intro n a p hn hp
  simp only [mem_insert, mem_singleton] at hp
  have odd : Odd (p * p) := by rcases hp with rfl | rfl | rfl <;> decide
  have sep : ∀ i ∈ ((range 6).filter fun i => p * p ∣ n - 2 ^ (a + i)), ∀ j ∈ ((range 6).filter fun i => p * p ∣ n - 2 ^ (a + i)), i < j → False := by
    intro i hi j hj hij
    simp only [mem_filter, mem_range] at hi hj
    have hjn : 2 ^ (a + j) ≤ n :=
      le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hn
    have hd := Nat.dvd_sub hi.2 hj.2
    rw [show n - 2 ^ (a + i) - (n - 2 ^ (a + j)) =
        2 ^ (a + j) - 2 ^ (a + i) by omega,
        show a + j = a + i + (j - i) by omega, pow_add,
        ← Nat.mul_sub_one] at hd
    have hf := (odd.coprime_two_right.pow_right (a + i)).dvd_of_dvd_mul_left hd
    generalize heq : j - i = d at hf
    have hlow : 1 ≤ j - i := by omega
    have hupp : j - i ≤ 5 := by omega
    revert hf
    have test : ∀ k : Fin 6, 0 < k.val → ¬ p * p ∣ 2 ^ k.val - 1 := by
      rcases hp with rfl | rfl | rfl <;> decide
    exact test ⟨d, by omega⟩ (by change 0 < d; omega)
  apply card_le_one.mpr
  intro i hi j hj
  exact le_antisymm (le_of_not_gt (sep j hj i hi)) (le_of_not_gt (sep i hi j hj))

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_all_odd_R2.H2 := by
  intro h₁ h₂ n hn hn'
  obtain ⟨a, ha, hbound, s, hs, hlarge⟩ := h₂ n hn hn'
  let hits := fun (n a p : ℕ) => (range 6).filter fun i => p * p ∣ n - 2 ^ (a + i)
  let t := s ∪ hits n a 3 ∪ hits n a 5 ∪ hits n a 7
  have ht : t.card ≤ 5 := by
    have h3 := h₁ n a 3 hbound (by decide)
    have h5 := h₁ n a 5 hbound (by decide)
    have h7 := h₁ n a 7 hbound (by decide)
    unfold t
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add hs h3)) h5)) h7)
  obtain ⟨i, hi, hout⟩ := exists_mem_notMem_of_card_lt_card
    (show t.card < (range 6).card by rw [card_range]; omega)
  have hi' := mem_range.mp hi
  have hle : 2 ^ (a + i) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hbound
  refine ⟨n - 2 ^ (a + i), a + i, Nat.squarefree_iff_prime_squarefree.mpr ?_,
    (Nat.sub_add_cancel hle).symm⟩
  intro p hp hd
  apply hout
  simp only [t, mem_union, hits, mem_filter, hi, true_and]
  by_cases h : 11 ≤ p
  · exact Or.inl (Or.inl (Or.inl (hlarge i hi' p hp h hd)))
  have casesP : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    have hup : p ≤ 10 := by omega
    have small : ∀ q : Fin 11, Nat.Prime q.val → q.val = 2 ∨ q.val = 3 ∨ q.val = 5 ∨ q.val = 7 := by decide
    exact small ⟨p, by omega⟩ hp
  rcases casesP with rfl | rfl | rfl | rfl
  · have he : 2 ∣ (2 : ℕ) ^ (a + i) := dvd_pow_self _ (by omega)
    obtain ⟨k, hk⟩ := hn
    omega
  · exact Or.inl (Or.inl (Or.inr hd))
  · exact Or.inl (Or.inr hd)
  · exact Or.inr hd

end OMA.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R2
