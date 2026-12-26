import OMAReductions.R_oeis_a287238_R1

namespace OMA.R_oeis_a287238_R1_H2_R1

open OMA.S_oeis_a287238

/-- Finite composite preimage bound: for every `2 ≤ n`, every positive `m` whose proper-divisor sum equals `n` is composite and satisfies `4 ≤ m ≤ (n - 1)^2`, bounding `preimageCount n` by an explicit finite `Finset.card`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    preimageCount n ≤
      ((Finset.Icc 4 ((n - 1) ^ 2)).filter
        (fun m => ¬ m.Prime ∧ ∑ i ∈ Nat.properDivisors m, i = n)).card

/-- Finite-window integer polylogarithmic bound for `preimageCount`. -/
def H2 : Prop :=
  ∃ k : ℕ, 1 < k ∧ ∃ C : ℕ, ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, Even n → N ≤ n →
    ((Finset.Icc 4 ((n - 1) ^ 2)).filter
      (fun m => ¬ m.Prime ∧ ∑ i ∈ Nat.properDivisors m, i = n)).card ≤ C * Nat.log 3 n ^ k

theorem main : H1 → H2 → OMA.R_oeis_a287238_R1.H2 := by
  intro h1 h2
  obtain ⟨k, hk, C, N, hN2, hbound⟩ := h2
  refine ⟨k, hk, C, N, fun n heven hn => ?_⟩
  exact (h1 n (hN2.trans hn)).trans (hbound n heven hn)

end OMA.R_oeis_a287238_R1_H2_R1
