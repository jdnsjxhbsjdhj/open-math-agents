-- Source: https://oeis.org/A396456
-- Credit: Sudharsan Rajendiran

import OMAReductions.R_oeis_a396456_R1_H3_R1

open OMA.S_oeis_a396456

namespace OeisA396456H1

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)

private lemma isPrimeB_iff {n : ℕ} : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.prime_def_lt']
  constructor
  · rintro ⟨hn2, hall⟩
    refine ⟨hn2, fun d hd2 hdn hdvd => ?_⟩
    have h := hall d (List.mem_range.mpr hdn)
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with hlt | hne
    · omega
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hne
  · rintro ⟨hn2, hdiv⟩
    refine ⟨hn2, fun d hd => ?_⟩
    have hdn : d < n := List.mem_range.mp hd
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    by_cases hd2 : d < 2
    · left; exact hd2
    · right
      intro hmod
      exact hdiv d (by omega) hdn (Nat.dvd_of_mod_eq_zero hmod)

private def isPC (n : ℕ) : Bool :=
  2 ≤ n && (List.range (n + 1)).all (fun p =>
    !isPrimeB p || (List.range (n + 1)).all (fun q =>
      !isPrimeB q || n % q != 0 || !(p ≤ q) || n % p == 0))

private lemma isPC_of_primeComplete {n : ℕ} (h : PrimeComplete n) : isPC n = true := by
  rcases h with ⟨hn2, hpc⟩
  unfold isPC
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hn2, List.all_eq_true.mpr fun p hp => ?_⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true]
  by_cases hpp : isPrimeB p = true
  · right
    intro q hq
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq]
    by_cases hqp : isPrimeB q = true
    · by_cases hqdiv : n % q = 0
      · by_cases hpq : p ≤ q
        · right
          exact Nat.mod_eq_zero_of_dvd
            (hpc p q (isPrimeB_iff.mp hpp) (isPrimeB_iff.mp hqp)
              (Nat.dvd_of_mod_eq_zero hqdiv) hpq)
        · left; right; exact decide_eq_false hpq
      · left; left; right; exact hqdiv
    · left; left; left; exact Bool.eq_false_iff.mpr hqp
  · left; exact Bool.eq_false_iff.mpr hpp

private def noPrimeBetween (x y : ℕ) : Bool :=
  (List.range (y + 1)).all (fun p => !(x < p) || !isPrimeB p)

private lemma noPrimeBetween_of_no_prime {x y : ℕ}
    (h : ∀ p, x < p → p ≤ y → ¬ p.Prime) : noPrimeBetween x y = true := by
  unfold noPrimeBetween
  rw [List.all_eq_true]
  intro p hp
  have hpy : p ≤ y := by have := List.mem_range.mp hp; omega
  simp only [Bool.or_eq_true, Bool.not_eq_true']
  by_cases hxp : x < p
  · right
    exact Bool.eq_false_iff.mpr fun hpr => h p hxp hpy (isPrimeB_iff.mp hpr)
  · left; exact decide_eq_false hxp

private lemma all_pairs_ok :
    (List.range 301).all (fun x =>
      !isPC x || (List.range 307).all (fun y =>
        !(x < y) || !isPC y || !noPrimeBetween x y ||
        (x == 32 && y == 36) || (x == 90 && y == 96))) = true := by
  decide +kernel

end OeisA396456H1

open OeisA396456H1

theorem OMA.solution : OMA.R_oeis_a396456_R1_H3_R1.H1 := by
  intro x y hx300 hpcx hpcy hxy hnpow hnext
  have hne_y : {p : ℕ | p.Prime ∧ y < p}.Nonempty := by
    obtain ⟨p, hpy, hp⟩ := Nat.exists_infinite_primes (y + 1)
    exact ⟨p, hp, by omega⟩
  have hny_mem : (nextPrime y).Prime ∧ y < nextPrime y := Nat.sInf_mem hne_y
  have hnx_le : nextPrime x ≤ 307 :=
    Nat.sInf_le ⟨by norm_num, by omega⟩
  have hy306 : y ≤ 306 := by omega
  have hnop : ∀ p, x < p → p ≤ y → ¬ p.Prime := by
    intro p hxp hpy hp
    have hle : nextPrime x ≤ p := Nat.sInf_le ⟨hp, hxp⟩
    omega
  have hxpc : isPC x = true := isPC_of_primeComplete hpcx
  have hypc : isPC y = true := isPC_of_primeComplete hpcy
  have hnpb : noPrimeBetween x y = true := noPrimeBetween_of_no_prime hnop
  have hrow := List.all_eq_true.mp all_pairs_ok x (List.mem_range.mpr (by omega))
  simp only [hxpc, Bool.not_true, Bool.false_or] at hrow
  have hcol := List.all_eq_true.mp hrow y (List.mem_range.mpr (by omega))
  simp only [hxy, hypc, hnpb, decide_true, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcol
  rcases hcol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (by norm_num : 36 = 32 + 2 ^ 2) (hnpow 2)
  · simp
