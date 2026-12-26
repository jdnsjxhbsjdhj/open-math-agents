import OMAReductions.R_Erdos1052_erdos_1052_R15

namespace OMA.R_Erdos1052_erdos_1052_R15_H2_R2

open Finset

/-- Elementary congruences for odd powers and squares of odd powers. -/
def H1 : Prop :=
  ∀ p e : ℕ, ¬ ((e % 2 = 0 ∨ (p % 3 ≠ 2 ∧ p % 5 ≠ 4)) ∧
    (e % 4 ≠ 2 ∨ (p % 5 ≠ 2 ∧ p % 5 ≠ 3))) → 3 ∣ 1 + p ^ e ∨ 5 ∣ 1 + p ^ e

/-- Control only the multiplicities of the two small odd primes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n → (3 ∣ n ∨ 5 ∣ n) →
    n.factorization 3 + n.factorization 5 ≤ B

/-- At bounded small-prime multiplicities, bound only the residual prime count. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n → (3 ∣ n ∨ 5 ∣ n) →
    n.factorization 3 + n.factorization 5 ≤ B →
    (n.primeFactors.filter fun p => ((n.factorization p % 2 = 0 ∨ (p % 3 ≠ 2 ∧ p % 5 ≠ 4)) ∧
        (n.factorization p % 4 ≠ 2 ∨ (p % 5 ≠ 2 ∧ p % 5 ≠ 3)))).card ≤ K

lemma budget {n r : ℕ} (hn : n ≠ 0) (hr : ¬ r ∣ 2)
    (he : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r =
      n.factorization r := by
  have h := congrArg (fun m : ℕ => m.factorization r) he
  rw [Nat.factorization_prod (fun _ _ => by positivity),
    Nat.factorization_mul (by decide) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hr, zero_add] at h
  simpa using h

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R15.H2 := by
  classical
  rintro hc ⟨B, hb⟩ hk
  obtain ⟨K, hK⟩ := hk B
  have hf := (Set.finite_Iic (K + B)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R15.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha hd _ _ _ he _
  have hB := hb n hn ha hd
  have hR := hK n hn ha hd hB
  apply hA
  refine ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr ?_) ⟨hn, rfl⟩, rfl⟩
  let v := fun p r : ℕ => (1 + p ^ n.factorization p).factorization r
  calc
    n.primeFactors.card = ∑ _p ∈ n.primeFactors, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ n.primeFactors, ((if ((n.factorization p % 2 = 0 ∨ (p % 3 ≠ 2 ∧ p % 5 ≠ 4)) ∧
        (n.factorization p % 4 ≠ 2 ∨ (p % 5 ≠ 2 ∧ p % 5 ≠ 3))) then 1 else 0) +
          (v p 3 + v p 5)) := by
      apply sum_le_sum
      intro p _
      split
      · omega
      next h =>
        rcases hc p (n.factorization p) h with h3 | h5
        · have hv : 0 < v p 3 := Nat.prime_three.factorization_pos_of_dvd (by positivity) h3
          omega
        · have hv : 0 < v p 5 :=
            (by decide : Nat.Prime 5).factorization_pos_of_dvd (by positivity) h5
          omega
    _ ≤ K + B := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one, v,
        budget hn.2.ne' (show ¬ 3 ∣ 2 by decide) he,
        budget hn.2.ne' (show ¬ 5 ∣ 2 by decide) he]
      exact Nat.add_le_add hR hB

end OMA.R_Erdos1052_erdos_1052_R15_H2_R2
