import OMAReductions.R_Erdos236_erdos_236_R1

/-!
## Fixed exponent gaps

A dense set of exponents has a large overlap with a bounded translate.
The translate may depend on n, but a finite maximum of thresholds suffices.
The remaining arithmetic estimate concerns simultaneous primes whose
difference has prescribed odd part 2^d - 1.
-/

namespace OMA.R_Erdos236_erdos_236_R1_H2_R1

open Filter Finset
open scoped Classical

/-- Finite packing lemma. Partition [0,L] into blocks of length 2K.
At most L/(2K)+1 elements are last in their block. Assign each other
element its distance to the next element and pigeonhole these distances. -/
def H1 : Prop :=
  ∀ K L : ℕ, 1 ≤ K → 4 * K ≤ L →
    ∀ A : Finset ℕ, A ⊆ range (L + 1) → L < K * A.card →
      ∃ d ∈ Icc 1 (2 * K),
        L ≤ 8 * K ^ 2 * (A.filter (fun k => k + d ∈ A)).card

/-- For each fixed positive d, bound the exponents supporting a prime p
and a second prime p + (2^d - 1)2^k on the same representation line. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ B : ℕ, 1 ≤ B → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    B * ((range (Nat.log 2 n + 1)).filter (fun k =>
      ∃ p : ℕ, p.Prime ∧ (p + (2 ^ d - 1) * 2 ^ k).Prime ∧
        p + 2 ^ (k + d) = n)).card ≤ Nat.log 2 n

theorem main : H1 → H2 → OMA.R_Erdos236_erdos_236_R1.H2 := by
  intro pack pairs K hK
  let P (d n : ℕ) := (range (Nat.log 2 n + 1)).filter (fun k =>
    ∃ p : ℕ, p.Prime ∧ (p + (2 ^ d - 1) * 2 ^ k).Prime ∧
      p + 2 ^ (k + d) = n)
  have uniform : ∀ᶠ n : ℕ in atTop, ∀ d ∈ Icc 1 (2 * K),
      16 * K ^ 2 * (P d n).card ≤ Nat.log 2 n := by
    rw [eventually_all_finset]
    intro d hd
    exact eventually_atTop.2 (pairs d (mem_Icc.mp hd).1 (16 * K ^ 2) (by exact Nat.succ_le_of_lt (by positivity)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 uniform
  refine ⟨max N (2 ^ (4 * K)), ?_⟩
  intro n hn
  have hL := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_max_le_right hn)
  let A := (range (Nat.log 2 n + 1)).filter
    (fun k => ∃ p : ℕ, p.Prime ∧ p + 2 ^ k = n)
  change K * A.card ≤ Nat.log 2 n
  by_contra! dense
  obtain ⟨d, hd, many⟩ := pack K _ hK hL A (filter_subset _ _) dense
  have sub : A.filter (fun k => k + d ∈ A) ⊆ P d n := by
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := mem_filter.mp hk
    obtain ⟨hr, q, hq, eq₁⟩ := mem_filter.mp hk₁
    obtain ⟨_, p, hp, eq₂⟩ := mem_filter.mp hk₂
    refine mem_filter.mpr ⟨hr, p, hp, ?_, eq₂⟩
    have he : p + (2 ^ d - 1) * 2 ^ k = q := by
      have ht : 1 ≤ (2 : ℕ) ^ d := Nat.one_le_pow _ _ (by decide)
      rw [pow_add, mul_comm (2 ^ k)] at eq₂
      have hs := congrArg (fun a : ℕ => a * 2 ^ k) (Nat.sub_add_cancel ht)
      rw [add_mul, one_mul] at hs
      omega
    rwa [he]
  have small := (Nat.mul_le_mul_left (16 * K ^ 2) (card_le_card sub)).trans
    (hN n (le_of_max_le_left hn) d hd)
  rw [show 16 * K ^ 2 = 2 * (8 * K ^ 2) by ring, mul_assoc] at small
  omega

end OMA.R_Erdos236_erdos_236_R1_H2_R1
