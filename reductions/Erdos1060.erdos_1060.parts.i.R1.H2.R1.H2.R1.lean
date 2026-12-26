import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1

/-!
Separate the full 2-part and all repeated prime powers into a core a.
The residual odd primes contribute blocks p(p+1). Their product determines
the set of primes by peeling off its largest prime factor: every prime
factor of p+1 is smaller than p for odd primes p.
Thus the asymptotic estimate need only count distinct admissible cores.
-/

namespace OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Coprime factorization and multiplicativity of the divisor sum. -/
def H1 : Prop :=
  ∀ k n : ℕ, k ∈ n.divisors → k * (∑ d ∈ k.divisors, d) = n →
    ∃ a : ℕ, (a ∈ n.divisors ∧
      (∀ p : ℕ, p.Prime → p ∣ a → p = 2 ∨ p ^ 2 ∣ a)) ∧
      ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ a) ∧
        a * (∑ d ∈ a.divisors, d) * (∏ p ∈ s, p * (p + 1)) = n ∧
        k = a * ∏ p ∈ s, p

/-- Uniqueness of a product of distinct odd prime blocks. -/
def H2 : Prop :=
  ∀ s t : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ 2 < p) →
    (∀ p ∈ t, Nat.Prime p ∧ 2 < p) →
    (∏ p ∈ s, p * (p + 1)) = (∏ p ∈ t, p * (p + 1)) → s = t

/-- Count only cores whose remaining quotient admits an odd block decomposition. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n.divisors.filter fun a =>
      (∀ p : ℕ, p.Prime → p ∣ a → p = 2 ∨ p ^ 2 ∣ a) ∧
      ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ a) ∧
        a * (∑ d ∈ a.divisors, d) * (∏ p ∈ s, p * (p + 1)) = n).card ^
      (m * Nat.log 2 (Nat.log 2 n)) ≤ n

theorem main : H1 → H2 → H3 → OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1.H2 := by
  intro splitCore uniqueBlocks countCore m hm
  obtain ⟨N, bound⟩ := countCore m hm
  refine ⟨N, fun n hn => le_trans (Nat.pow_le_pow_left ?_ _) (bound n hn)⟩
  let S := n.divisors.filter fun k =>
    2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * (∑ d ∈ k.divisors, d) = n
  have decomp := fun (k : ℕ) (hk : k ∈ S) =>
    splitCore k n (mem_filter.mp hk).1 (mem_filter.mp hk).2.2.2
  choose a ha using decomp
  refine card_le_card_of_injOn (fun k => if hk : k ∈ S then a k hk else 0) ?_ ?_
  · intro k hk
    change k ∈ S at hk
    simp only [dif_pos hk, Set.mem_setOf_eq, mem_coe, mem_filter]
    obtain ⟨⟨hd, hp⟩, s, hs, he, _⟩ := ha k hk
    exact ⟨hd, hp, s, hs, he⟩
  · intro k hk l hl h
    change k ∈ S at hk
    change l ∈ S at hl
    simp only [dif_pos hk, dif_pos hl] at h
    obtain ⟨⟨hd, _⟩, s, hs, es, ks⟩ := ha k hk
    obtain ⟨_, t, ht, et, lt⟩ := ha l hl
    rw [← h] at et lt
    have pos : 0 < a k hk * (∑ d ∈ (a k hk).divisors, d) := by
      exact Nat.pos_of_ne_zero fun hz => (Nat.mem_divisors.mp hd).2
        (by rw [← es, hz, zero_mul])
    have eq := uniqueBlocks s t (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩)
      (fun p hp => ⟨(ht p hp).1, (ht p hp).2.1⟩)
      (Nat.eq_of_mul_eq_mul_left pos (es.trans et.symm))
    exact ks.trans (by rw [eq]; exact lt.symm)

end OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1_H2_R1
