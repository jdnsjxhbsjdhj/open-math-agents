import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R2

/-- Each small odd prime square removes at most one offset per six-term block. -/
def H1 : Prop := ∀ n b q : ℕ, q = 9 ∨ q = 25 ∨ q = 49 →
    ((Finset.univ : Finset (Fin 6)).filter fun i =>
      2 ^ (b + i.val) ≡ n [MOD q]).card ≤ 1

/-- A block with four or more offsets surviving the sieve by primes above seven. -/
def H2 : Prop := ∀ n : ℕ, n % 4 = 2 → 1000 < n →
    ∃ (b : ℕ) (s : Finset (Fin 6)), 2 ≤ b ∧ 2 ^ (b + 5) < n ∧ 4 ≤ s.card ∧
      ∀ i ∈ s, ∀ p : ℕ, Nat.Prime p → 7 < p →
        ¬ 2 ^ (b + i.val) ≡ n [MOD p * p]

theorem small_sieve : H1 := by
  intro n b q hq
  have hc : Nat.Coprime q 2 := by rcases hq with rfl | rfl | rfl <;> decide
  have hinj : ∀ i j : Fin 6, 2 ^ i.val ≡ 2 ^ j.val [MOD q] → i = j := by
    rcases hq with rfl | rfl | rfl <;> decide
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  have he := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  rw [pow_add, pow_add] at he
  exact hinj i j (Nat.ModEq.cancel_left_of_coprime (hc.pow_right b) he)

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1.H2 := by
  intro h1 h2 n hn hlarge
  obtain ⟨b, s, hb, hmax, hs, htail⟩ := h2 n hn hlarge
  let bad (q : ℕ) := (Finset.univ : Finset (Fin 6)).filter fun i =>
    2 ^ (b + i.val) ≡ n [MOD q]
  have h9 : (bad 9).card ≤ 1 := h1 n b 9 (by simp)
  have h25 : (bad 25).card ≤ 1 := h1 n b 25 (by simp)
  have h49 : (bad 49).card ≤ 1 := h1 n b 49 (by simp)
  have hsub : ¬ s ⊆ bad 9 ∪ bad 25 ∪ bad 49 := by
    intro h
    have := Finset.card_le_card h
    have hu := Finset.card_union_le (bad 9) (bad 25)
    have hv := Finset.card_union_le (bad 9 ∪ bad 25) (bad 49)
    omega
  obtain ⟨i, hi, hout⟩ := Finset.not_subset.mp hsub
  simp only [bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hout
  have hle : 2 ^ (b + i.val) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hmax.le
  refine ⟨n - 2 ^ (b + i.val), b + i.val, Nat.squarefree_iff_prime_squarefree.mpr ?_,
    (Nat.sub_add_cancel hle).symm⟩
  intro p hp hd
  have he := (Nat.modEq_iff_dvd' hle).mpr hd
  by_cases h : 7 < p
  · exact htail i hi p hp h he
  have hp2 := hp.two_le
  interval_cases p
  · have hd4 : 4 ∣ (2 : ℕ) ^ (b + i.val) :=
      pow_dvd_pow 2 (show 2 ≤ b + i.val by omega)
    change 4 ∣ n - 2 ^ (b + i.val) at hd
    omega
  · exact hout (.inl (.inl he))
  · norm_num at hp
  · exact hout (.inl (.inr he))
  · norm_num at hp
  · exact hout (.inr he)

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R2
