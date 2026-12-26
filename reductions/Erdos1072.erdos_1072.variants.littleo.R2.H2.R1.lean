import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R2

namespace OMA.R_Erdos1072_erdos_1072_variants_littleo_R2_H2_R1

/-- Chebyshev upper bound in binary units. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ, ∀ x ≥ N,
    ({p : ℕ | p.Prime} ∩ Set.Icc 0 x).ncard * (Nat.log 2 x + 1) ≤ C * x

/-- The union of the filtered factor sets covers at least a fraction
(K-1)/K of the primes, eventually for each positive K. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ x ≥ N,
    K * ({p : ℕ | p.Prime} ∩ Set.Icc 0 x).ncard ≤
      K * ((Finset.range x).biUnion fun n =>
        (Nat.factorial n + 1).primeFactors.filter fun p => n + 1 < p ∧ p ≤ x).card +
        ({p : ℕ | p.Prime} ∩ Set.Icc 0 x).ncard

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_variants_littleo_R2.H2 := by
  rintro ⟨C, hC, A, hA⟩ hcov M
  obtain ⟨B, hB⟩ := hcov (C * M)
  refine ⟨max A B, fun x hx => ?_⟩
  let primesTo (x : ℕ) : Set ℕ := {p | p.Prime} ∩ Set.Icc 0 x

  /- Collect distinct prime factors, discarding the automatic Wilson factor n+1. -/
  let covered (x : ℕ) : Finset ℕ :=
    (Finset.range x).biUnion fun n =>
      (Nat.factorial n + 1).primeFactors.filter fun p => n + 1 < p ∧ p ≤ x
  have hf : (primesTo x).Finite := (Set.finite_Icc 0 x).subset Set.inter_subset_right
  have factor : ∀ p ∈ covered x, p ∈ primesTo x ∧ Erdos1072.f p < p - 1 := by
    intro p hp
    obtain ⟨n, _, hn⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hd, hlt, hle⟩ := Finset.mem_filter.mp hn
    refine ⟨⟨Nat.prime_of_mem_primeFactors hd, Nat.zero_le _, hle⟩, ?_⟩
    have h : Erdos1072.f p ≤ n :=
      Nat.sInf_le (show n ∈ {i : ℕ | Nat.ModEq p (Nat.factorial i + 1) 0} from
        Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors hd))
    omega
  have sub : (covered x : Set ℕ) ⊆ primesTo x := fun p hp => (factor p hp).1
  have eq := Set.ncard_sdiff_add_ncard_of_subset sub hf
  rw [Set.ncard_coe_finset] at eq
  have bound := hB x (le_trans (le_max_right A B) hx)
  change C * M * (primesTo x).ncard ≤ C * M * (covered x).card + (primesTo x).ncard at bound
  rw [← eq, Nat.mul_add] at bound
  have small : C * M * (primesTo x \ (covered x : Set ℕ)).ncard ≤ (primesTo x).ncard := by
    omega
  have inc : {p | p.Prime ∧ Erdos1072.f p = p - 1} ∩ Set.Icc 0 x ⊆
      primesTo x \ (covered x : Set ℕ) := by
    rintro p ⟨⟨hp, he⟩, hi⟩
    exact ⟨⟨hp, hi⟩, fun h => (factor p h).2.ne he⟩
  have est := (Nat.mul_le_mul_left (C * M)
    (Set.ncard_le_ncard inc (hf.subset Set.diff_subset))).trans small
  apply Nat.le_of_mul_le_mul_left _ hC
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ est).trans (hA x (le_trans (le_max_left A B) hx))

end OMA.R_Erdos1072_erdos_1072_variants_littleo_R2_H2_R1
