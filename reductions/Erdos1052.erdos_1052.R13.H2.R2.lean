import OMAReductions.R_Erdos1052_erdos_1052_R13

namespace OMA.R_Erdos1052_erdos_1052_R13_H2_R2

open Finset OMA.R_Erdos1052_erdos_1052_R13

/-- A local residue calculation for prime powers away from three. -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 3 → p ^ e % 3 ≠ 1 → 3 ∣ 1 + p ^ e

/-- In the regime with large ternary valuation, control that valuation alone. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    4 ≤ padicValNat 2 n → (n.primeFactors.filter fun p => p ^ n.factorization p % 3 = 1).card ≤ n.factorization 3 →
    n.factorization 3 = (∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3) →
    n.factorization 3 ≤ B

/-- In the complementary regime, control only the prime powers of residue one. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    4 ≤ padicValNat 2 n → n.factorization 3 < (n.primeFactors.filter fun p => p ^ n.factorization p % 3 = 1).card →
    (n.primeFactors.filter fun p => 3 ∣ 1 + p ^ n.factorization p).card < (n.primeFactors.filter fun p => p ^ n.factorization p % 3 = 1).card →
    (n.primeFactors.filter fun p => p ^ n.factorization p % 3 = 1).card ≤ C

theorem local_residue : H1 := by
  intro p e hp hne h
  have hn : ¬ 3 ∣ p ^ e := fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow hd)).symm
  have hz : p ^ e % 3 ≠ 0 := fun hz => hn (Nat.dvd_of_mod_eq_zero hz)
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R13.H2 := by
  rintro hres ⟨B, hb⟩ ⟨C, hc⟩
  let K := 2 * max B C + 1
  have hf := (Set.finite_Iic K).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha hd he _ _
  have hn0 : n ≠ 0 := hn.2.ne'
  let T := n.primeFactors.filter fun p => 3 ∣ 1 + p ^ n.factorization p
  have ht : 3 ^ T.card ∣ 2 * n := by
    rw [← he, ← Finset.prod_const]
    have hall : ∀ p ∈ T, 3 ∣ 1 + p ^ n.factorization p :=
      fun p hp => (Finset.mem_filter.mp hp).2
    exact (Finset.prod_dvd_prod_of_dvd _ _ hall).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have ht' : T.card ≤ n.factorization 3 := by
    have htn := ((by decide : Nat.Coprime 3 2).pow_left T.card).dvd_of_dvd_mul_left ht
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Nat.factorization_def n Nat.prime_three]
    exact (padicValNat_dvd_iff_le hn0).mp htn
  let S := n.primeFactors.filter fun p => p ^ n.factorization p % 3 = 1
  have hsub : n.primeFactors ⊆ insert 3 (S ∪ T) := by
    intro p hp
    by_cases hp3 : p = 3
    · exact Finset.mem_insert.mpr (Or.inl hp3)
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    by_cases h : p ^ n.factorization p % 3 = 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h⟩)
    exact Or.inr (Finset.mem_filter.mpr
      ⟨hp, hres p _ (Nat.prime_of_mem_primeFactors hp) hp3 h⟩)
  have hw : n.primeFactors.card ≤ (n.primeFactors.filter fun p => p ^ n.factorization p % 3 = 1).card + T.card + 1 :=
    (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le S T) 1))
  have hk : n.primeFactors.card ≤ K := by
    unfold K
    by_cases h : (n.primeFactors.filter fun p => p ^ n.factorization p % 3 = 1).card ≤ n.factorization 3
    · have hbal : n.factorization 3 =
          ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 := by
        have h := congrArg (fun m : ℕ => m.factorization 3) he
        rw [Nat.factorization_prod (fun _ _ => by positivity),
          Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add] at h
        simpa using h.symm
      have := hb n hn hd ha h hbal
      omega
    · have hlt : T.card < (n.primeFactors.filter fun p => p ^ n.factorization p % 3 = 1).card := by omega
      have := hc n hn hd ha (by omega) hlt
      omega
  exact hA ⟨n, Set.mem_biUnion (Set.mem_Iic.mpr hk) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R13_H2_R2
