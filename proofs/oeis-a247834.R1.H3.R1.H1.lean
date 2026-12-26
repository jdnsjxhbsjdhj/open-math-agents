import OMAReductions.R_oeis_a247834_R1_H3_R1
import Mathlib

/-
Certifies `OMA.R_oeis_a247834_R1_H3_R1.H1`:
Every `m ≤ 300` with `OMA.S_oeis_a247834.occurs m` is a product of three primes `p ≤ q ≤ r`.
For `m ≤ 300`, `m.sqrt ≤ 17`, so the class index `k` satisfies `1 ≤ k ≤ 7`.
For every non-3-almost-prime candidate `m ≤ 300` in class `k`, we exhibit a strictly larger
candidate `witness k ∈ {27, 99, 147, 255, 315, 304}` in the same class `k`, contradicting
`IsGreatest (candidates k) m`. All finite checks are certified by `decide +kernel`.
-/

open OMA.S_oeis_a247834

private def isSemiprimeB (m : ℕ) : Bool :=
  decide (1 < m ∧ ¬ m.Prime ∧ (m / m.minFac).Prime)

private lemma semiprime_iff (m : ℕ) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q) ↔ isSemiprimeB m = true := by
  unfold isSemiprimeB
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hgt1 : 1 < p * q := by
      have := hp.two_le; have := hq.two_le; nlinarith
    have hnp : ¬ (p * q).Prime := Nat.not_prime_mul hp.ne_one hq.ne_one
    have hmf_prime : (p * q).minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : (p * q).minFac ∣ p * q := Nat.minFac_dvd (p * q)
    refine ⟨hgt1, hnp, ?_⟩
    rcases hmf_prime.dvd_mul.mp hmf_dvd with hp_dvd | hq_dvd
    · have heq : (p * q).minFac = p := (Nat.prime_dvd_prime_iff_eq hmf_prime hp).mp hp_dvd
      rw [heq, Nat.mul_div_cancel_left q hp.pos]
      exact hq
    · have heq : (p * q).minFac = q := (Nat.prime_dvd_prime_iff_eq hmf_prime hq).mp hq_dvd
      rw [heq, Nat.mul_div_cancel p hq.pos]
      exact hp
  · rintro ⟨hgt1, _, hqp⟩
    exact ⟨m.minFac, m / m.minFac, Nat.minFac_prime (by omega), hqp,
      (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm⟩

private def isThreePrimeB (m : ℕ) : Bool :=
  let p := m.minFac
  let m1 := m / p
  let q := m1.minFac
  let r := m1 / q
  decide (p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ m = p * q * r)

private lemma threePrime_of_true {m : ℕ} (h : isThreePrimeB m = true) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ m = p * q * r := by
  unfold isThreePrimeB at h
  rw [decide_eq_true_iff] at h
  exact ⟨m.minFac, (m / m.minFac).minFac, (m / m.minFac) / (m / m.minFac).minFac, h⟩

private def candCountB (m : ℕ) : ℕ :=
  ((List.range (m.sqrt + 1)).filter (fun p => decide (p.Prime ∧ m.minFac ≤ p))).length

private lemma candCountB_eq (m : ℕ) :
    candCountB m = ((Nat.primesLE m.sqrt).filter (fun p => m.minFac ≤ p)).card := by
  have hnd : ((List.range (m.sqrt + 1)).filter (fun p => decide (p.Prime ∧ m.minFac ≤ p))).Nodup :=
    List.nodup_range.filter _
  rw [candCountB, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext p
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_iff,
    Finset.mem_filter, Nat.primesLE, Nat.mem_primesBelow]
  tauto

private def isCandB (k m : ℕ) : Bool :=
  decide (1 < m ∧ ¬ m.Prime ∧ m.minFac ≤ m.sqrt ∧ candCountB m = k ∧ isSemiprimeB m = false)

private lemma mem_candidates_iff (k m : ℕ) :
    m ∈ candidates k ↔ isCandB k m = true := by
  unfold candidates isCandB
  simp only [Set.mem_ofPred_eq, decide_eq_true_iff, ← candCountB_eq]
  rw [semiprime_iff]
  simp

private def witness (k : ℕ) : ℕ :=
  match k with
  | 2 => 27
  | 3 => 99
  | 4 => 147
  | 5 => 255
  | 6 => 315
  | 7 => 304
  | _ => 0

private lemma witnesses_valid :
    ([2, 3, 4, 5, 6, 7] : List ℕ).all (fun k => isCandB k (witness k)) = true := by
  decide +kernel

private lemma check_all_300 :
    (List.range 301).all (fun m =>
      ([1, 2, 3, 4, 5, 6, 7] : List ℕ).all (fun k =>
        !isCandB k m || isThreePrimeB m ||
          decide (k ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) ∧ m < witness k))) = true := by
  decide +kernel

private lemma candCountB_le_seven {m : ℕ} (hm : m ≤ 300) : candCountB m ≤ 7 := by
  have hsq : m.sqrt ≤ 17 := by
    have hlt : m.sqrt < 18 := Nat.sqrt_lt'.mpr (by omega)
    omega
  rw [candCountB_eq]
  have hsub : (Nat.primesLE m.sqrt).filter (fun p => m.minFac ≤ p) ⊆
      (Finset.range 18).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Nat.primesLE, Nat.mem_primesBelow, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.1.2⟩
  calc ((Nat.primesLE m.sqrt).filter (fun p => m.minFac ≤ p)).card
      ≤ ((Finset.range 18).filter Nat.Prime).card := Finset.card_le_card hsub
    _ = 7 := by decide

theorem OMA.solution : OMA.R_oeis_a247834_R1_H3_R1.H1 := by
  intro m hm ⟨k, hk1, hmax⟩
  have hcand : isCandB k m = true := (mem_candidates_iff k m).mp hmax.1
  have hk_eq : candCountB m = k := by
    unfold isCandB at hcand
    rw [decide_eq_true_iff] at hcand
    exact hcand.2.2.2.1
  have hk_le : k ≤ 7 := by rw [← hk_eq]; exact candCountB_le_seven hm
  have hk_mem : k ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hchk := List.all_eq_true.mp
    (List.all_eq_true.mp check_all_300 m (List.mem_range.mpr (by omega))) k hk_mem
  rw [hcand] at hchk
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_iff] at hchk
  rcases hchk with h3 | ⟨hk27, hlt⟩
  · exact threePrime_of_true h3
  · have hw_cand : witness k ∈ candidates k :=
      (mem_candidates_iff k (witness k)).mpr (List.all_eq_true.mp witnesses_valid k hk27)
    have hle : witness k ≤ m := hmax.2 hw_cand
    omega
