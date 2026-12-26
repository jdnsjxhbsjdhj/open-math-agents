import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H1.R1.H1` (`0 sorryAx`)

Proves the principal-character prime-divisor coprimality error bound across `2 ≤ d ≤ D`:
`∑_{2 ≤ d ≤ D, gcd(d, n)=1} |μ(d)| log d * (∑_{p ≤ n, ¬ p.Coprime d} log p) / φ(d) ≤ n / 64`
for all even `n > 50,000`, where `D = Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))`.
-/

section
open Finset
open scoped BigOperators

private lemma prime_divisor_logsum {d : ℕ} (hd : 0 < d) :
    ∑ p ∈ d.primeFactors, Real.log (p : ℝ) ≤ Real.log (d : ℝ) := by
  have hp : ∀ p ∈ d.primeFactors, (0 : ℝ) < (p : ℝ) := fun p h =>
    by exact_mod_cast Nat.pos_of_mem_primeFactors h
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  apply Real.log_le_log (Finset.prod_pos hp)
  rw [← Nat.cast_prod (R := ℝ) (fun p : ℕ => p) d.primeFactors]
  exact_mod_cast Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)

private lemma size_mods (D : ℕ) {n : ℕ} (he : Even n) :
    ((Icc 2 D).filter (fun d => d.Coprime n)).card ≤ D / 2 := by
  have hs : (Icc 2 D).filter (fun d => d.Coprime n) ⊆
      (Icc 1 (D / 2)).image (fun j : ℕ => 2 * j + 1) := by
    intro d hd
    obtain ⟨⟨hlo, hhi⟩, hc⟩ := (show (2 ≤ d ∧ d ≤ D) ∧ d.Coprime n by
      simpa only [Finset.mem_filter, Finset.mem_Icc] using hd)
    have hodd : ¬ 2 ∣ d := by
      intro h
      have h2 : 2 ∣ Nat.gcd d n := Nat.dvd_gcd h he.two_dvd
      rw [Nat.coprime_iff_gcd_eq_one.mp hc] at h2
      norm_num at h2
    exact Finset.mem_image.mpr ⟨d / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

private lemma numeric_logD_sq_loss (n : ℕ) (hn : 50000 < n) :
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    (D : ℝ) / 2 * (Real.log (D : ℝ)) ^ 2 ≤ (n : ℝ) / 64 := by
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  change (D : ℝ) / 2 * (Real.log (D : ℝ)) ^ 2 ≤ (n : ℝ) / 64
  have hnR : (50000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hn0 _
  have h4 : u ^ 4 = (n : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hu : (149 : ℝ) / 10 ≤ u := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hu0.le (by norm_num : (4 : ℕ) ≠ 0)
    rw [h4] at hh; norm_num at hh; linarith
  let Q := Nat.sqrt (Nat.sqrt n)
  have hQ : 14 ≤ Q := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  have hs : D ^ 2 * Q ≤ n :=
    (Nat.mul_le_mul_right Q (Nat.sqrt_le' (n / Q))).trans (Nat.div_mul_le_self n Q)
  have hd2 : (D : ℝ) ^ 2 * 14 ≤ (n : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left (D ^ 2) hQ).trans hs
  have hD : (D : ℝ) ≤ 27 / 100 * u ^ 2 := by
    by_contra! hh
    have hpow : (27 / 100 * u ^ 2) ^ 2 < (D : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hh (by positivity) (by norm_num)
    nlinarith [sq_nonneg (u ^ 2), h4]
  have hlog2 : Real.log 2 ≤ (7 : ℝ) / 10 := by linarith [Real.log_two_lt_d9]
  have htu : Real.log (u / 15) ≤ u / 15 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow]; norm_num
  have hlogD : Real.log (D : ℝ) ≤ 3 / 10 * u := by
    by_cases hz : D = 0
    · simp [hz, hu0.le]
    have hzR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hle : (D : ℝ) ≤ (u / 15) ^ 2 * 64 := by nlinarith [sq_nonneg u]
    have hh := Real.log_le_log hzR hle
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow, hlog64] at hh
    norm_num at hh; linarith
  have hlogDSq : (Real.log (D : ℝ)) ^ 2 ≤ (9 / 100 : ℝ) * u ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.log_natCast_nonneg D) hlogD 2
    linarith [show ((3 / 10 : ℝ) * u) ^ 2 = (9 / 100 : ℝ) * u ^ 2 by ring]
  calc
    (D : ℝ) / 2 * (Real.log (D : ℝ)) ^ 2 ≤ ((27 / 200 : ℝ) * u ^ 2) * ((9 / 100 : ℝ) * u ^ 2) :=
      mul_le_mul (by linarith) hlogDSq (sq_nonneg _) (by positivity)
    _ = (243 / 20000 : ℝ) * (n : ℝ) := by rw [← h4]; ring
    _ ≤ (n : ℝ) / 64 := by linarith

end

open Finset in
open scoped BigOperators in
theorem OMA.solution :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hn he
  dsimp only
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let S := (Icc 2 D).filter (fun d => d.Coprime n)
  let P := (Icc 1 n).filter Nat.Prime
  have hTerm : ∀ d ∈ S,
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
        ((∑ p ∈ P.filter (fun p => ¬ p.Coprime d), Real.log (p : ℝ)) / (Nat.totient d : ℝ)) ≤
      (Real.log (D : ℝ)) ^ 2 := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdIcc, _hdn⟩
    rcases Finset.mem_Icc.mp hdIcc with ⟨hd2, hdD⟩
    have hmoeb : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]
    have hlogd : Real.log (d : ℝ) ≤ Real.log (D : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hdD)
    have hSub : P.filter (fun p => ¬ p.Coprime d) ⊆ d.primeFactors := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors] at hp ⊢
      have hpd : p ∣ d := by simpa only [hp.1.2.coprime_iff_not_dvd, not_not] using hp.2
      exact ⟨hp.1.2, hpd, by omega⟩
    have hSumP : ∑ p ∈ P.filter (fun p => ¬ p.Coprime d), Real.log (p : ℝ) ≤ Real.log (D : ℝ) :=
      ((Finset.sum_le_sum_of_subset_of_nonneg hSub fun p _ _ => Real.log_natCast_nonneg p).trans
        (prime_divisor_logsum (by omega))).trans hlogd
    have hPhi1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hDiv : (∑ p ∈ P.filter (fun p => ¬ p.Coprime d), Real.log (p : ℝ)) / (Nat.totient d : ℝ) ≤
        Real.log (D : ℝ) :=
      (div_le_self (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p) hPhi1).trans hSumP
    have hW : |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) ≤ Real.log (D : ℝ) :=
      (mul_le_of_le_one_left (Real.log_natCast_nonneg d) hmoeb).trans hlogd
    calc
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
          ((∑ p ∈ P.filter (fun p => ¬ p.Coprime d), Real.log (p : ℝ)) / (Nat.totient d : ℝ))
        ≤ Real.log (D : ℝ) * Real.log (D : ℝ) :=
          mul_le_mul hW hDiv
            (div_nonneg (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p) (by positivity))
            (Real.log_natCast_nonneg D)
      _ = (Real.log (D : ℝ)) ^ 2 := (pow_two _).symm
  have hcardNat := size_mods D he
  have hmul := (Nat.mul_le_mul_left 2 hcardNat).trans (Nat.mul_div_le D 2)
  have hcard : (S.card : ℝ) ≤ (D : ℝ) / 2 := by
    have : (2 : ℝ) * (S.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hmul
    linarith
  calc
    (∑ d ∈ S, |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
        ((∑ p ∈ P.filter (fun p => ¬ p.Coprime d), Real.log (p : ℝ)) / (Nat.totient d : ℝ)))
      ≤ ∑ _d ∈ S, (Real.log (D : ℝ)) ^ 2 := Finset.sum_le_sum hTerm
    _ = (S.card : ℝ) * (Real.log (D : ℝ)) ^ 2 := by simp
    _ ≤ (D : ℝ) / 2 * (Real.log (D : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ ≤ (n : ℝ) / 64 := numeric_logD_sq_loss n hn
