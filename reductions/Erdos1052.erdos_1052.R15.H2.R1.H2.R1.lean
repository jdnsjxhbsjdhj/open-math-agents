import OMAReductions.R_Erdos1052_erdos_1052_R15_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R15_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R15 hiding H1 H2 H3 main

-- Each factor hit consumes at least one unit of the corresponding valuation.
def H1 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ) (q : ℕ), q.Prime → (∀ p ∈ S, 0 < f p) →
    (S.filter fun p => q ∣ f p).card ≤ (∏ p ∈ S, f p).factorization q

-- Control only the two fixed odd valuations.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, (0 < n ∧ (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n ∧
    4 ≤ padicValNat 2 n ∧ (3 ∣ n ∨ 5 ∣ n)) → n.factorization 3 + n.factorization 5 ≤ B

-- With fixed odd valuation budget, count only blocks avoiding -1 mod both primes.
def H3 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, (0 < n ∧ (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n ∧
    4 ≤ padicValNat 2 n ∧ (3 ∣ n ∨ 5 ∣ n)) → n.factorization 3 + n.factorization 5 ≤ B →
    (n.primeFactors.filter fun p => ¬ 3 ∣ 1 + p ^ n.factorization p ∧
      ¬ 5 ∣ 1 + p ^ n.factorization p).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R15_H2_R1.H2 := by
  rintro hit ⟨B, budget⟩ sparse
  obtain ⟨K, bound⟩ := sparse B
  have finite := (Set.finite_Iic (B + K)).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (finite.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  rintro n ⟨hn, he⟩ ha hd _ _ _ _ _
  have act : (0 < n ∧ (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n ∧
    4 ≤ padicValNat 2 n ∧ (3 ∣ n ∨ 5 ∣ n)) := ⟨hn, he, ha, hd⟩
  have hb := budget n act
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  let T := fun q : ℕ => n.primeFactors.filter fun p => q ∣ f p
  let U := n.primeFactors.filter fun p => ¬ 3 ∣ f p ∧ ¬ 5 ∣ f p
  have hu : U.card ≤ K := bound n act hb
  have ht (q : ℕ) (hq : q.Prime) (hq2 : ¬ q ∣ 2) :
      (T q).card ≤ n.factorization q := by
    have h := hit n.primeFactors f q hq (fun p _ => by dsimp [f]; omega)
    change (T q).card ≤ (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization q at h
    rw [he, Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq2, zero_add] at h
    exact h
  have sub : n.primeFactors ⊆ T 3 ∪ T 5 ∪ U := by
    intro p hp
    simp only [T, U, mem_union, mem_filter, hp, true_and]
    tauto
  have hc : n.primeFactors.card ≤ B + K := by
    have h3 := ht 3 (by decide) (by decide)
    have h5 := ht 5 (by decide) (by decide)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans ((Nat.add_le_add h3 h5).trans hb)) hu))
  have perfect : Erdos1052.IsUnitaryPerfect n := by
    refine ⟨?_, hn⟩
    rw [← sum_udiv_eq_prod hn.ne', ← Finset.sum_erase_add _ _ (self_mem_udiv hn.ne'),
      ← proper_eq_erase] at he
    omega
  apply hA
  exact ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hc)
    ⟨perfect, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R15_H2_R1_H2_R1
