import OMAReductions.R_Erdos1052_erdos_1052_R14_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R14_H1_R1_H2_R1

open scoped Classical

-- On the residual primes, follow p to q when both occur once in n
-- and q divides p + 1. Such an odd q is at most (p + 1)/2.
-- Concrete local uniqueness: two different suppliers would force q² | 2n
-- by the product formula, impossible for an odd q of multiplicity one.
def H1 : Prop :=
  ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    let V := (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors
    let E := fun p q : ℕ => p ∈ V ∧ q ∈ V ∧ n.factorization p = 1 ∧
      n.factorization q = 1 ∧ q ∣ p + 1
    ∀ p r q : ℕ, E p q → E r q → p = r

-- Count only repeated primes and simple primes without a simple successor.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    let V := (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors
    let E := fun p q : ℕ => p ∈ V ∧ q ∈ V ∧ n.factorization p = 1 ∧
      n.factorization q = 1 ∧ q ∣ p + 1
    (V.filter (fun p => ¬ ∃ q : ℕ, E p q)).card ≤ B

-- Exclude uniformly long chains of successive shifted divisibilities.
def H3 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    let V := (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors
    let E := fun p q : ℕ => p ∈ V ∧ q ∈ V ∧ n.factorization p = 1 ∧
      n.factorization q = 1 ∧ q ∣ p + 1
    let step := fun A : ℕ → Prop => fun p : ℕ => ∃ q : ℕ, E p q ∧ A q
    ∀ p : ℕ, ¬ (step^[D] (fun q => q ∈ V)) p

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R14_H1_R1.H2 := by
  rintro hu ⟨B, hb⟩ ⟨D, hd⟩
  refine ⟨D * B, ?_⟩
  intro n hn
  let V := (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors
  let E := fun p q : ℕ => p ∈ V ∧ q ∈ V ∧ n.factorization p = 1 ∧
    n.factorization q = 1 ∧ q ∣ p + 1
  let step := fun A : ℕ → Prop => fun p : ℕ => ∃ q : ℕ, E p q ∧ A q
  let stops := (V.filter (fun p => ¬ ∃ q : ℕ, E p q))
  let walk := fun d : ℕ => step^[d] (fun q => q ∈ V)
  let short := fun d : ℕ => (V).filter (fun p => ¬ walk d p)
  have bound (d : ℕ) : (short d).card ≤ d * B := by
    induction d with
    | zero =>
      have he : short 0 = ∅ := by
        ext p
        simp only [short, Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun h => h.2 h.1
      simp [he]
    | succ d ih =>
      let S := short (d + 1) \ stops
      have next : ∀ p ∈ S, ∃ q : ℕ, q ∈ short d ∧ E p q := by
        intro p hp
        obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hv, hw⟩ := Finset.mem_filter.mp hs
        have hex : ∃ q : ℕ, E p q := by
          by_contra h
          exact ht (Finset.mem_filter.mpr ⟨hv, h⟩)
        obtain ⟨q, he⟩ := hex
        refine ⟨q, Finset.mem_filter.mpr ⟨he.2.1, ?_⟩, he⟩
        intro hq
        exact hw (by rw [show walk (d + 1) = step (walk d) from Function.iterate_succ_apply' _ _ _]; exact ⟨q, he, hq⟩)
      choose! f hf using next
      have hc : S.card ≤ (short d).card := by
        apply Finset.card_le_card_of_injOn f (fun p hp => (hf p hp).1)
        intro p hp r hr he
        exact hu n hn p r (f r) (he ▸ (hf p hp).2) (hf r hr).2
      have hs : short (d + 1) ⊆ S ∪ stops := by
        intro p hp
        by_cases h : p ∈ stops
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
      rw [Nat.succ_mul]
      exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (hc.trans ih) (hb n hn)))
  have he : V ⊆ short D := fun p hp => Finset.mem_filter.mpr ⟨hp, hd n hn p⟩
  exact (Finset.card_le_card he).trans (bound D)

end OMA.R_Erdos1052_erdos_1052_R14_H1_R1_H2_R1
