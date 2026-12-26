import OMAReductions.R_Erdos1052_erdos_1052_R14

/-!
# Leaves and chains among residual primes

Write R for the prime divisors of the residual and S for those members of R
occurring to exponent one in n. Draw an edge from p in S to each q in S
dividing p + 1. These edges descend strictly, since q is odd and divides
(p + 1) / 2. The unitary product identity gives an incoming degree of at
most one. Thus the children of different vertices are disjoint.

If there are t leaves, at most t vertices can have two or more children.
All other vertices lie on chains with exactly one child at each step.
We only need to bound the lengths of those chains, even when the graph
itself has long paths through branching vertices.

The resulting rank bound is 2 (L + 1) B, where B counts leaves together
with repeated residual primes and L bounds the lengths of the chains.
-/

namespace OMA.R_Erdos1052_erdos_1052_R14_H1_R2

/-- The local divisibility estimate. Each occurrence of q in a distinct
simple component p + 1 costs at least one unit of the q-adic valuation
of the product 2n. For odd q this is exactly the valuation in n. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, S ⊆ n.primeFactors.erase 2 →
    (∀ p ∈ S, n.factorization p = 1) →
    ∀ q : ℕ, q.Prime → q ≠ 2 →
      (S.filter fun p => q ∣ p + 1).card ≤ n.factorization q

/-- Bound the repeated residual primes and the simple residual primes
whose successors have no simple residual prime divisor. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let R := (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors
    let S := R.filter fun p => n.factorization p = 1
    (R \ S).card + (S.filter fun p => ∀ q ∈ S, ¬ q ∣ p + 1).card ≤ B

/-- Bound runs in which the next prime is the unique simple residual
prime divisor of the current prime plus one. -/
def H3 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let R := (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors
    let S := R.filter fun p => n.factorization p = 1
    ∀ (k : ℕ) (c : ℕ → ℕ),
      (∀ i < k, c i ∈ S ∧ (S.filter fun q => q ∣ c i + 1) = {c (i + 1)}) →
      k ≤ L

/-- An incoming degree bound controls the number of branching vertices. -/
lemma non_singleton_bound (S : Finset ℕ) (C : ℕ → Finset ℕ)
    (hsub : ∀ p ∈ S, C p ⊆ S) (hdis : (S : Set ℕ).PairwiseDisjoint C) :
    (S.filter fun p => (C p).card ≠ 1).card ≤
      2 * (S.filter fun p => C p = ∅).card := by
  have htotal : (∑ p ∈ S, (C p).card) ≤ S.card := by
    rw [← Finset.card_biUnion hdis]
    apply Finset.card_le_card
    intro q hq
    obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
    exact hsub p hp hqp
  have hlocal : ∀ p : ℕ, 1 + (if (C p).card ≠ 1 then 1 else 0) ≤
      (C p).card + 2 * (if C p = ∅ then 1 else 0) := by
    intro p
    by_cases he : C p = ∅
    · simp [he]
    have hpos : (C p).card ≠ 0 := fun hz => he (Finset.card_eq_zero.mp hz)
    rw [if_neg he]
    split <;> omega
  have hsum := Finset.sum_le_sum (s := S) (fun p _ => hlocal p)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter, ← Finset.sum_filter] at hsum
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  omega

/-- Move the vertices with one child forward simultaneously. Disjointness
preserves their cardinality, and each move reduces the allowed run length. -/
lemma count_by_runs (S : Finset ℕ) (C : ℕ → Finset ℕ)
    (hsub : ∀ p ∈ S, C p ⊆ S) (hdis : (S : Set ℕ).PairwiseDisjoint C)
    (k : ℕ) (A : Finset ℕ) (hA : A ⊆ S)
    (hstop : ∀ c : ℕ → ℕ, c 0 ∈ A →
      (∀ i < k, c i ∈ S ∧ C (c i) = {c (i + 1)}) → False) :
    A.card ≤ k * (S.filter fun p => (C p).card ≠ 1).card := by
  induction k generalizing A with
  | zero =>
    have he : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
      hstop (fun _ => p) hp (by intro i hi; omega)
    simp [he]
  | succ k ih =>
    let U := A.filter fun p => (C p).card = 1
    have hUS : U ⊆ S := (Finset.filter_subset _ _).trans hA
    have hnext : U.biUnion C ⊆ S := by
      intro q hq
      obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
      exact hsub p (hUS hp) hqp
    have hsize : (U.biUnion C).card = U.card := by
      have hd : (U : Set ℕ).PairwiseDisjoint C :=
        fun _ hp _ hq hne => hdis (hUS hp) (hUS hq) hne
      rw [Finset.card_biUnion hd]
      calc
        _ = ∑ _p ∈ U, 1 := Finset.sum_congr rfl fun _ hp => (Finset.mem_filter.mp hp).2
        _ = U.card := by simp
    have hrec : U.card ≤ k * (S.filter fun p => (C p).card ≠ 1).card := by
      rw [← hsize]
      apply ih _ hnext
      intro c hc hrun
      obtain ⟨p, hp, hcp⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hp).2
      rw [hq, Finset.mem_singleton] at hcp
      let d := fun i : ℕ => if i = 0 then p else c (i - 1)
      apply hstop d (by simpa [d] using (Finset.mem_filter.mp hp).1)
      intro i hi
      cases i with
      | zero => simpa [d, hcp] using And.intro (hUS hp) hq
      | succ i => simpa [d] using hrun i (by omega)
    have hrest : A \ U ⊆ S.filter (fun p => (C p).card ≠ 1) := by
      intro p hp
      obtain ⟨ha, hu⟩ := Finset.mem_sdiff.mp hp
      exact Finset.mem_filter.mpr ⟨hA ha, fun he => hu (Finset.mem_filter.mpr ⟨ha, he⟩)⟩
    have hsplit : (A \ U).card + U.card = A.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have := Finset.card_le_card hrest
    rw [Nat.succ_mul]
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R14.H1 := by
  rintro hval ⟨B, hB⟩ ⟨L, hL⟩
  refine ⟨(L + 1) * (2 * B), ?_⟩
  intro n hn
  let R := (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors
  let S := R.filter fun p => n.factorization p = 1
  let C := fun p : ℕ => S.filter fun q => q ∣ p + 1
  have hSR : S ⊆ R := Finset.filter_subset _ _
  have hS : S ⊆ n.primeFactors.erase 2 := hSR.trans
    (R_Erdos1052_erdos_1052_R14.residual_subset hn
      (R_Erdos1052_erdos_1052_R14.quotient_identity hn))
  have hsimp : ∀ p ∈ S, n.factorization p = 1 := fun _ hp => (Finset.mem_filter.mp hp).2
  have hsub : ∀ p ∈ S, C p ⊆ S := fun _ _ => Finset.filter_subset _ _
  have hdis : (S : Set ℕ).PairwiseDisjoint C := by
    intro p hp r hr hne
    apply Finset.disjoint_left.mpr
    intro q hqp hqr
    obtain ⟨hq, hd⟩ := Finset.mem_filter.mp hqp
    obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp (hS hq)
    have hv := hval n hn S hS hsimp q (Nat.prime_of_mem_primeFactors hqn) hq2
    rw [hsimp q hq] at hv
    exact hne (Finset.card_le_one.mp hv p (Finset.mem_filter.mpr ⟨hp, hd⟩)
      r (Finset.mem_filter.mpr ⟨hr, (Finset.mem_filter.mp hqr).2⟩))
  have hleaf : (S.filter fun p => C p = ∅) =
      S.filter fun p => ∀ q ∈ S, ¬ q ∣ p + 1 := by
    ext p
    simp [C, Finset.filter_eq_empty_iff]
  have hbranch := non_singleton_bound S C hsub hdis
  rw [hleaf] at hbranch
  have hb : (R \ S).card + (S.filter fun p => ∀ q ∈ S, ¬ q ∣ p + 1).card ≤ B := hB n hn
  have hruns := count_by_runs S C hsub hdis (L + 1) S (Finset.Subset.refl S)
    (fun c _ hc => (Nat.not_succ_le_self L) (hL n hn (L + 1) c hc))
  have hsplit : (R \ S).card + S.card = R.card := Finset.card_sdiff_add_card_eq_card hSR
  have hbudget : (R \ S).card + (S.filter fun p => (C p).card ≠ 1).card ≤ 2 * B := by
    omega
  have hm := Nat.mul_le_mul_left (L + 1) hbudget
  rw [Nat.mul_add, Nat.succ_mul L (R \ S).card] at hm
  change R.card ≤ (L + 1) * (2 * B)
  omega

end OMA.R_Erdos1052_erdos_1052_R14_H1_R2
