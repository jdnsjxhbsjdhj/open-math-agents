import OMAReductions.R_Erdos375_erdos_375_R1

namespace OMA.R_Erdos375_erdos_375_R1_H2_R2

open Finset OMA.R_Erdos375_erdos_375_R1

/-- Every position outside the divisor set has an exclusive excess prime. -/
def H1 : Prop := ∀ n k : ℕ, ∀ i : Fin k, ¬ (n + i.val + 1) ∣ (Icc 1 (k-1)).lcm id →
  ∃ p : ℕ, (p ∈ (n + i.val + 1).primeFactors ∧
      ((Icc 1 (k-1)).lcm id).factorization p < (n + i.val + 1).factorization p) ∧
    ∀ j : Fin k, (p ∈ (n + j.val + 1).primeFactors ∧
      ((Icc 1 (k-1)).lcm id).factorization p < (n + j.val + 1).factorization p) → i = j

theorem exclusive : H1 := by
  intro n k i hi
  have hz : (n + i.val + 1) ≠ 0 := by omega
  have hl : (Icc 1 (k-1)).lcm id ≠ 0 := lcm_ne_zero k
  rw [← Nat.factorization_prime_le_iff_dvd hz hl] at hi
  push Not at hi
  obtain ⟨p, pp, hp⟩ := hi
  have hd : p ∣ (n + i.val + 1) := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hp
    omega
  refine ⟨p, ⟨Nat.mem_primeFactors.mpr ⟨pp, hd, hz⟩, hp⟩, ?_⟩
  intro j hj
  by_contra hij
  let e := ((Icc 1 (k-1)).lcm id).factorization p + 1
  have di : p ^ e ∣ (n + i.val + 1) :=
    (Nat.pow_dvd_pow p hp).trans (Nat.ordProj_dvd _ p)
  have dj : p ^ e ∣ (n + j.val + 1) :=
    (Nat.pow_dvd_pow p hj.2).trans (Nat.ordProj_dvd _ p)
  have h := (pp.pow_dvd_iff_le_factorization hl).mp
    (common_dvd_lcm (n := n) hij di dj)
  exact Nat.not_succ_le_self _ h

/-- Count the divisors of the lcm in the block supported on P. Reserve primes R
whose excess powers occur at pairwise distinct P-supported positions. -/
def H2 : Prop := ∀ n : ℕ, n ≥ 1 → ∀ k : ℕ, k * k ≤ n → n < (Icc 1 (k-1)).lcm id →
    (∀ i < k, ¬ (n + i + 1).Prime) →
    ∀ P R : Finset ℕ, R ⊆ P →
    ∀ w : ℕ → Fin k, Set.InjOn w R →
    (∀ p ∈ R, (p ∈ (n + (w p).val + 1).primeFactors ∧
      ((Icc 1 (k-1)).lcm id).factorization p < (n + (w p).val + 1).factorization p) ∧
      (n + (w p).val + 1).primeFactors ⊆ P) →
    (univ.filter fun i : Fin k => (n + i.val + 1) ∣ (Icc 1 (k-1)).lcm id ∧
      (n + i.val + 1).primeFactors ⊆ P).card ≤ (P \ R).card

theorem main : H1 → H2 → OMA.R_Erdos375_erdos_375_R1.H2 := by
  classical
  intro h1 h2 n hn k hk hl hc
  let F (i : Fin k) := (n + i.val + 1).primeFactors
  suffices h : ∀ J : Finset (Fin k), J.card ≤ (J.biUnion F).card by
    obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_exists_injective F).mp h
    exact ⟨f, hf, fun i => ⟨Nat.prime_of_mem_primeFactors (hm i),
      Nat.dvd_of_mem_primeFactors (hm i)⟩⟩
  intro J
  rcases J.eq_empty_or_nonempty with he | hj
  · simp [he]
  let P := J.biUnion F
  let D (i : Fin k) := (n + i.val + 1) ∣ (Icc 1 (k-1)).lcm id
  let B := J.filter fun i => ¬ D i
  have sub : ∀ i ∈ J, F i ⊆ P := fun i hi _ hp => mem_biUnion.mpr ⟨i, hi, hp⟩
  choose! g hg hu using h1 n k
  let R := B.image g
  have rs : R ⊆ P := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact sub i (mem_filter.mp hi).1 (hg i (mem_filter.mp hi).2).1
  letI nb : Nonempty (Fin k) := ⟨hj.choose⟩
  have pre : ∀ p ∈ R, ∃ i ∈ B, g i = p := fun _ hp => mem_image.mp hp
  choose! w hw he using pre
  have wi : Set.InjOn w R := by
    intro p hp q hq eq
    exact (he p hp).symm.trans ((congrArg g eq).trans (he q hq))
  have wc : ∀ p ∈ R, (p ∈ (n + (w p).val + 1).primeFactors ∧
      ((Icc 1 (k-1)).lcm id).factorization p < (n + (w p).val + 1).factorization p) ∧ F (w p) ⊆ P := by
    intro p hp
    obtain ⟨hj', hd⟩ := mem_filter.mp (hw p hp)
    have h := hg (w p) hd
    rw [he p hp] at h
    exact ⟨h, sub _ hj'⟩
  have a : (J.filter D).card ≤ (P \ R).card := by
    apply le_trans _ (h2 n hn k hk hl hc P R rs w wi wc)
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2, sub i (mem_filter.mp hi).1⟩
  have gi : Set.InjOn g B := by
    intro i hi j hj' eq
    apply hu i (mem_filter.mp hi).2 j
    rw [eq]
    exact hg j (mem_filter.mp hj').2
  have b : R.card = B.card := card_image_of_injOn gi
  change J.card ≤ P.card
  have c : (J.filter D).card + B.card = J.card := card_filter_add_card_filter_not D
  have d := card_sdiff_add_card_eq_card rs
  omega

end OMA.R_Erdos375_erdos_375_R1_H2_R2
