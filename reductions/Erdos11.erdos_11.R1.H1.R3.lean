import OMAReductions.R_Erdos11_erdos_11_R1

namespace OMA.R_Erdos11_erdos_11_R1_H1_R3

-- On the block 2^m < n ≤ 2^(m+1), test all m positive exponents.
-- Count each exponent just once in each sieve, even for multiple square factors.
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n ≤ 16 →
    Squarefree (n - 2) ∨ Squarefree (n - 4)

open scoped Classical

def H2 : Prop :=
  ∀ n m : ℕ, Odd n → 4 ≤ m → 2 ^ m < n → n ≤ 2 ^ (m + 1) →
    2 * (((Finset.Icc 1 m).filter fun l =>
      ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ p * p ∣ n - 2 ^ l)).card ≤ m

def H3 : Prop :=
  ∀ n m : ℕ, Odd n → 4 ≤ m → 2 ^ m < n → n ≤ 2 ^ (m + 1) →
    2 * (((Finset.Icc 1 m).filter fun l =>
      ∃ p : ℕ, p.Prime ∧ m < p ∧ p * p ∣ n - 2 ^ l)).card < m

theorem small : H1 := by
  intro n hn h lo
  interval_cases n <;> first
    | exact absurd hn (by decide)
    | exact Or.inl (squarefree_one)
    | exact Or.inl (Nat.Prime.squarefree (by decide))
    | exact Or.inr (Nat.Prime.squarefree (by decide))

theorem main : H1 → H2 → H3 → OMA.R_Erdos11_erdos_11_R1.H1 := by
  classical
  intro base left right n hn h
  by_cases low : n ≤ 16
  · rcases base n hn h low with hs | hs
    · exact ⟨n - 2, 1, hs, by norm_num; omega⟩
    · have : 4 ≤ n := by
        by_contra! ht
        interval_cases n <;> exact absurd hs (by decide)
      exact ⟨n - 4, 2, hs, by norm_num; omega⟩
  let m := Nat.log 2 (n - 1)
  have hm : 4 ≤ m := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hl : 2 ^ m < n := by
    have : 2 ^ m ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
    omega
  have hu : n ≤ 2 ^ (m + 1) := by
    have : n - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) _
    omega
  have ha := left n m hn hm hl hu
  have hb := right n m hn hm hl hu
  let A := ((Finset.Icc 1 m).filter fun l =>
      ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ p * p ∣ n - 2 ^ l)
  let B := ((Finset.Icc 1 m).filter fun l =>
      ∃ p : ℕ, p.Prime ∧ m < p ∧ p * p ∣ n - 2 ^ l)
  have hc : (A ∪ B).card < (Finset.Icc 1 m).card := by
    rw [Nat.card_Icc]
    have hd := Finset.card_union_le A B
    change 2 * A.card ≤ m at ha
    change 2 * B.card < m at hb
    omega
  obtain ⟨l, hmem, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hpow := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Finset.mem_Icc.mp hmem).2).trans hl.le
  refine ⟨n - 2 ^ l, l, Nat.squarefree_iff_prime_squarefree.mpr ?_,
    (Nat.sub_add_cancel hpow).symm⟩
  intro p hp hd
  apply hfree
  rw [Finset.mem_union]
  rcases le_or_gt p m with hpm | hpm
  · left
    exact Finset.mem_filter.mpr ⟨hmem, p, hp, hpm, hd⟩
  · right
    exact Finset.mem_filter.mpr ⟨hmem, p, hp, hpm, hd⟩

end OMA.R_Erdos11_erdos_11_R1_H1_R3
