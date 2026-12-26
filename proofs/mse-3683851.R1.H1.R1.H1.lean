import OMAReductions.R_mse_3683851_R1_H1_R1

open Finset

private def isPrimeB (n : ℕ) : Bool :=
  decide (Nat.Prime n)

private def divPrimes (n k : ℕ) : Finset ℕ :=
  (Finset.range 145).filter (fun p => p.Prime ∧ ∃ i ∈ Finset.range k, p ∣ n + i)

private lemma divPrimes_subset {n k : ℕ} (hpos : ∀ i < k, 1 < n + i) :
    divPrimes n k ⊆ (∏ i ∈ Finset.range k, (n + i)).primeFactors := by
  intro p hp
  simp only [divPrimes, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨_, hp_prime, i, hi, hdvd⟩ := hp
  have hprod_ne : (∏ j ∈ Finset.range k, (n + j)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have := hpos j (Finset.mem_range.mp hj)
    omega
  exact Nat.mem_primeFactors.mpr
    ⟨hp_prime, dvd_trans hdvd (Finset.dvd_prod_of_mem (fun j => n + j) (Finset.mem_range.mpr hi)), hprod_ne⟩

private lemma k_bound :
    ∀ n ∈ Finset.range 127, ∃ i ∈ Finset.range 14, n + i ≤ 1 ∨ (n + i).Prime := by
  decide +kernel

private lemma finite_check :
    ∀ n ∈ Finset.range 127, ∀ k ∈ Finset.range 15,
      (∀ i ∈ Finset.range k, 1 < n + i ∧ ¬ (n + i).Prime) →
      n ≤ k ^ 2 → k ≤ (divPrimes n k).card := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_3683851_R1_H1_R1.H1 := by
  intro n k hcomp hsq hn
  have hn_mem : n ∈ Finset.range 127 := Finset.mem_range.mpr (by omega)
  have hk_lt : k < 15 := by
    obtain ⟨i, hi, hi_ok⟩ := k_bound n hn_mem
    have hi14 : i < 14 := Finset.mem_range.mp hi
    by_contra hk15
    have hik : i < k := by omega
    have ⟨hgt, hnp⟩ := hcomp i hik
    rcases hi_ok with hle | hp
    · omega
    · exact hnp hp
  have hcomp' : ∀ i ∈ Finset.range k, 1 < n + i ∧ ¬ (n + i).Prime :=
    fun i hi => hcomp i (Finset.mem_range.mp hi)
  have hcard : k ≤ (divPrimes n k).card :=
    finite_check n hn_mem k (Finset.mem_range.mpr hk_lt) hcomp' hsq
  have hsub : divPrimes n k ⊆ (∏ i ∈ Finset.range k, (n + i)).primeFactors :=
    divPrimes_subset (fun i hi => (hcomp i hi).1)
  exact le_trans hcard (Finset.card_le_card hsub)
