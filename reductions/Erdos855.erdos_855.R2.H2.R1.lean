import OMAReductions.R_Erdos855_erdos_855_R2

/-! Extremal blocks of consecutive prime gaps, with primes indexed from zero. -/

namespace OMA.R_Erdos855_erdos_855_R2_H2_R1

open Filter
open scoped Nat.Prime

/-- Comparable indices. This follows from the two-term asymptotic
p(n) = n(log n + log log n - 1) + o(n), since the main term surplus
is at least k log 2 and all three errors are uniformly o(k). -/
def H1 : Prop := ∃ K : ℕ, ∀ k i : ℕ, K ≤ k → k ≤ i → i ≤ 2*k →
  Nat.nth Nat.Prime i + Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (i+k)

/-- Only the first globally shortest block of k gaps starting at or after
index k needs testing, and only if it lies beyond the comparable range.
Its incoming gap strictly exceeds the last gap of the block, while the
outgoing gap is at least the first gap of the block. -/
def H2 : Prop := ∃ K : ℕ, ∀ k i : ℕ, K ≤ k → 2*k < i →
  (∀ j : ℕ, k ≤ j → j < i →
      (Nat.nth Nat.Prime (i+k) - Nat.nth Nat.Prime i) < (Nat.nth Nat.Prime (j+k) - Nat.nth Nat.Prime j)) →
  (∀ j : ℕ, i < j →
      (Nat.nth Nat.Prime (i+k) - Nat.nth Nat.Prime i) ≤ (Nat.nth Nat.Prime (j+k) - Nat.nth Nat.Prime j)) →
  Nat.nth Nat.Prime k - 1 ≤ (Nat.nth Nat.Prime (i+k) - Nat.nth Nat.Prime i)

theorem minimum_block (k : ℕ) :
    ∃ i : ℕ, k ≤ i ∧ (∀ j : ℕ, k ≤ j →
      (Nat.nth Nat.Prime (i+k) - Nat.nth Nat.Prime i) ≤ (Nat.nth Nat.Prime (j+k) - Nat.nth Nat.Prime j)) ∧
      ∀ j : ℕ, k ≤ j → j < i →
      (Nat.nth Nat.Prime (i+k) - Nat.nth Nat.Prime i) < (Nat.nth Nat.Prime (j+k) - Nat.nth Nat.Prime j) := by
  classical
  have hex : ∃ d : ℕ, ∃ j : ℕ, k ≤ j ∧ (Nat.nth Nat.Prime (j+k) - Nat.nth Nat.Prime j) = d :=
    ⟨_, k, le_rfl, rfl⟩
  have hi := Nat.find_spec hex
  obtain ⟨hki, heq⟩ := Nat.find_spec hi
  refine ⟨Nat.find hi, hki, ?_, ?_⟩
  · intro j hj
    rw [heq]
    exact Nat.find_min' hex ⟨j, hj, rfl⟩
  · intro j hj hji
    have hle := Nat.find_min' hex (show ∃ t : ℕ, k ≤ t ∧ (Nat.nth Nat.Prime (t+k) - Nat.nth Nat.Prime t) =
        (Nat.nth Nat.Prime (j+k) - Nat.nth Nat.Prime j) from
      ⟨j, hj, rfl⟩)
    rw [heq]
    exact lt_of_le_of_ne hle fun he => Nat.find_min hi hji ⟨hj, he.symm⟩

theorem main : H1 → H2 → OMA.R_Erdos855_erdos_855_R2.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  obtain ⟨N, hn⟩ := eventually_atTop.mp
    (Nat.tendsto_primeCounting.eventually (eventually_ge_atTop (max A B)))
  refine ⟨N+1, ?_⟩
  intro x y hy hyx _
  have hk : max A B ≤ π y := hn y (by omega)
  obtain ⟨i, hi, hmin, hfirst⟩ := minimum_block (π y)
  have hspan : Nat.nth Nat.Prime (π y) - 1 ≤ (Nat.nth Nat.Prime (i + π y) - Nat.nth Nat.Prime i) := by
    rcases le_or_gt i (2 * π y) with h | h
    · have ht := ha (π y) i (by omega) hi h
      omega
    · exact hb (π y) i (by omega) h hfirst (fun j hj => hmin j (by omega))
  have hblock := hspan.trans (hmin (π x) (Nat.monotone_primeCounting hyx))
  have hnext (n : ℕ) : n + 1 ≤ Nat.nth Nat.Prime (π n) :=
    Nat.le_nth_count Nat.infinite_setOfPred_prime (n+1)
  rw [OMA.R_Erdos855_erdos_855_R2.interval_card]
  have hsum : π (x+y) ≤ π x + π y := by
    apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime
      (a := x+y+1) (b := π x + π y)).mpr
    change x+y+1 ≤ Nat.nth Nat.Prime (π x + π y)
    have hx := hnext x
    have hy' := hnext y
    omega
  omega

end OMA.R_Erdos855_erdos_855_R2_H2_R1
