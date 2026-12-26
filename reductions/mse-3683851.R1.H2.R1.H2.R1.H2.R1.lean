import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1

-- Reduction mse-3683851.R1.H2.R1.H2.R1.H2.R1 of step mse-3683851.R1.H2.R1.H2.R1.H2.
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- Proved here: the smooth-number count implies the prime-factor count. Every prime p below k
-- divides some term of the window (the window has length k), and a prime q at least k divides
-- at most one term (two terms differ by less than k). So the product has at least
-- pi(k - 1) + (number of terms with a prime factor at least k) distinct prime factors.
-- Hence it suffices that at most pi(k - 1) terms are (k - 1)-smooth.
-- Left open: that smooth count, split at k = 20.
-- H1 (14 to 19) is a finite check (n at most 12252240). A Python sieve over all runs of
-- k consecutive composites confirms it, with at most 4 smooth terms against pi(k - 1) of 6 or 7.
-- H2 is the open core 20 to infinity.

namespace OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1

/-- Smooth count for `14 ≤ k ≤ 19`. -/
def H1 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id → 14 ≤ k → k ≤ 19 →
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤
      ((Finset.range k).filter Nat.Prime).card

/-- Smooth count for `20 ≤ k`. -/
def H2 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id → 20 ≤ k →
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤
      ((Finset.range k).filter Nat.Prime).card

/-- If at most `π(k - 1)` terms of the window are `(k - 1)`-smooth, the product has at least
`k` distinct prime factors. -/
lemma key (n k : ℕ) (hpos : ∀ i < k, 1 < n + i)
    (hS : ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤
      ((Finset.range k).filter Nat.Prime).card) :
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card := by
  classical
  set P := ∏ i ∈ Finset.range k, (n + i) with hP
  have hP0 : P ≠ 0 := by
    rw [hP, Finset.prod_ne_zero_iff]
    intro a ha
    have := hpos a (Finset.mem_range.mp ha)
    omega
  have hdvd : ∀ i < k, n + i ∣ P := fun i hi =>
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
  set A := (Finset.range k).filter Nat.Prime with hA
  set S := (Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k) with hSdef
  set B := (Finset.range k).filter (fun i => ¬ ∀ p ∈ (n + i).primeFactors, p < k) with hB
  have hSB : S.card + B.card = k := by
    rw [hSdef, hB, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hex : ∀ i ∈ B, ∃ q, q ∈ (n + i).primeFactors ∧ k ≤ q := by
    intro i hi
    rw [hB, Finset.mem_filter] at hi
    push_neg at hi
    obtain ⟨q, hq, hqk⟩ := hi.2
    exact ⟨q, hq, hqk⟩
  choose! f hfmem hfk using hex
  have hBk : ∀ i ∈ B, i < k := fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hinj : Set.InjOn f B := by
    intro i hi j hj hij
    have hi' : i ∈ B := hi
    have hj' : j ∈ B := hj
    have hik : i < k := hBk i hi'
    have hjk : j < k := hBk j hj'
    have hqi : f i ∣ n + i := Nat.dvd_of_mem_primeFactors (hfmem i hi')
    have hqj : f i ∣ n + j := by
      rw [hij]; exact Nat.dvd_of_mem_primeFactors (hfmem j hj')
    have hqk : k ≤ f i := hfk i hi'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have hd : f i ∣ (n + j) - (n + i) := Nat.dvd_sub hqj hqi
      have he : (n + j) - (n + i) = j - i := by omega
      rw [he] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    · have hd : f i ∣ (n + i) - (n + j) := Nat.dvd_sub hqi hqj
      have he : (n + i) - (n + j) = i - j := by omega
      rw [he] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
  have hAsub : A ⊆ P.primeFactors := by
    intro p hp
    rw [hA, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpk, hpp⟩ := hp
    have hp0 : 0 < p := hpp.pos
    have hmod := Nat.div_add_mod n p
    have hlt := Nat.mod_lt n hp0
    have hi : p - n % p < k := by omega
    have hpd : p ∣ n + (p - n % p) := ⟨n / p + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (hdvd _ hi), hP0⟩
  have hBsub : B.image f ⊆ P.primeFactors := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    exact Nat.primeFactors_mono (hdvd i (hBk i hi)) hP0 (hfmem i hi)
  have hdisj : Disjoint A (B.image f) := by
    rw [Finset.disjoint_left]
    intro q hqA hqB
    rw [hA, Finset.mem_filter, Finset.mem_range] at hqA
    rw [Finset.mem_image] at hqB
    obtain ⟨i, hi, rfl⟩ := hqB
    have := hfk i hi
    omega
  have hcard : (A ∪ B.image f).card = A.card + B.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
  have hle : (A ∪ B.image f).card ≤ P.primeFactors.card :=
    Finset.card_le_card (Finset.union_subset hAsub hBsub)
  omega

theorem main : H1 → H2 → OMA.R_mse_3683851_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n k h hsq hL hk
  apply key n k (fun i hi => (h i hi).1)
  by_cases hk19 : k ≤ 19
  · exact h1 n k h hsq hL hk hk19
  · exact h2 n k h hsq hL (by omega)

end OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1
