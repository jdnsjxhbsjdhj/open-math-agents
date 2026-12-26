import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_conjecture_R1

/-!
Write the top argument as k + d. For each prime power q = p^i with p ≤ k,
the last k % q residue classes modulo q force a carry. The open covering
problem below involves only these periodic sets, with no binomial coefficients.
-/

namespace OMA.R_Erdos1095_erdos_1095_variants_lower_conjecture_R1_H2_R1

/-- Existence alone suffices to use the minimum. Take d = (k!)². For each
prime p ≤ k the least power of p exceeding k divides d (the preceding power
and p both divide k!). Thus adding k to d produces no base-p carry. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ n : ℕ, k + 1 < n ∧ k < (n.choose k).minFac

/-- Cover each early dyadic block of offsets by terminal residue intervals. -/
def H2 : Prop :=
  ∃ C K : ℕ, 1 ≤ C ∧ ∀ k : ℕ, K ≤ k → ∀ j : ℕ, 1 ≤ j →
    C * j * Nat.log 2 k < k → ∀ d : ℕ, 2 ^ j ≤ d → d < 2 ^ (j + 1) →
      ∃ p i : ℕ, p.Prime ∧ p ≤ k ∧ 1 ≤ i ∧
        p ^ i ≤ k % (p ^ i) + d % (p ^ i)

theorem main : H1 → H2 → OMA.R_Erdos1095_erdos_1095_variants_lower_conjecture_R1.H2 := by
  intro existsGood cover
  obtain ⟨C, K, hC, blocks⟩ := cover
  refine ⟨C, max K 2, hC, ?_⟩
  intro k hk
  have hg : k + 1 < Erdos1095.g k ∧ k < ((Erdos1095.g k).choose k).minFac := by
    unfold Erdos1095.g
    exact Nat.sInf_mem (show {n : ℕ | k + 1 < n ∧ k < (n.choose k).minFac}.Nonempty
      from existsGood k (by omega))
  let d := Erdos1095.g k - k
  have hd : 2 ≤ d := by dsimp [d]; omega
  let j := Nat.log 2 d
  have hj : 1 ≤ j := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hd)
  by_contra! h
  have small : C * j * Nat.log 2 k < k :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
      (Nat.log_mono_right (show d ≤ Erdos1095.g k from Nat.sub_le _ _)))) h
  obtain ⟨p, i, hp, hpk, hi, carry⟩ := blocks k (by omega) j hj small d
    (Nat.pow_log_le_self 2 (by omega)) (Nat.lt_pow_succ_log_self (by decide) _)
  have hn : ¬ p ∣ (Erdos1095.g k).choose k :=
    fun dvd => (Nat.not_le_of_gt hg.2) ((Nat.minFac_le_of_dvd hp.two_le dvd).trans hpk)
  have hz := Nat.factorization_eq_zero_of_not_dvd hn
  rw [Nat.factorization_choose hp (by omega)
    (show Nat.log p (Erdos1095.g k) < Nat.log p (Erdos1095.g k) + i by omega)] at hz
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hi, by
      have : 1 ≤ Nat.log p (Erdos1095.g k) :=
        Nat.le_log_of_pow_le hp.one_lt (by rw [pow_one]; omega)
      omega⟩, carry⟩⟩)) hz

end OMA.R_Erdos1095_erdos_1095_variants_lower_conjecture_R1_H2_R1
