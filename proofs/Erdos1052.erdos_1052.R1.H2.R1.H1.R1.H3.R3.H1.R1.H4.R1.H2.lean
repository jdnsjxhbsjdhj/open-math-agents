import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H4_R1

/-! Consequences of the unitary perfect identity `∏ (1 + p ^ e_p) = 2 * n`. -/

namespace OMA.E1052S5

open Finset

theorem two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    2 ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.2 ⟨Nat.prime_two, ?_, hn.2.ne'⟩
  have h := (pow_dvd_pow 2 ha).trans (pow_padicValNat_dvd (p := 2) (n := n))
  simpa using h

theorem split {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 * n := by
  have h := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p)
    (two_mem hn ha)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at h
  simpa only [Nat.factorization_def n Nat.prime_two] using h

theorem odd_seed (a : ℕ) (ha : 1 ≤ a) : Nat.Coprime (1 + 2 ^ a) 2 := by
  rw [Nat.coprime_two_right]
  exact Even.one_add (Nat.even_pow.2 ⟨even_two, by omega⟩)

theorem seed_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n := by
  have hc := odd_seed _ ha
  have h1 : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := ⟨_, (split hn ha).symm⟩
  have h2 : 1 + 2 ^ padicValNat 2 n ∣ n := hc.dvd_of_dvd_mul_left h1
  have h3 : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  have h4 : 1 + 2 ^ padicValNat 2 n ∣ 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := by
    rw [h3]; exact h2
  exact (hc.pow_right _).dvd_of_dvd_mul_left h4

theorem dvd_two_mul_of_mem {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) : 1 + q ^ n.factorization q ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ hq

theorem closure {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∀ q ∈ n.primeFactors.erase 2, ∀ r : ℕ, r.Prime → r ≠ 2 →
      r ∣ 1 + q ^ n.factorization q → r ∈ n.primeFactors.erase 2 ∧ r ≠ q := by
  intro q hq r hr hr2 hrd
  have hq' := Finset.mem_of_mem_erase hq
  have h1 : r ∣ 2 * n := hrd.trans (dvd_two_mul_of_mem hn hq')
  have hc : Nat.Coprime r 2 := (Nat.coprime_primes hr Nat.prime_two).2 hr2
  have h2 : r ∣ n := hc.dvd_of_dvd_mul_left h1
  refine ⟨Finset.mem_erase.2 ⟨hr2, Nat.mem_primeFactors.2 ⟨hr, h2, hn.2.ne'⟩⟩, ?_⟩
  intro hrq
  rw [hrq] at hrd h2 hr
  have he : n.factorization q ≠ 0 := (Nat.Prime.factorization_pos_of_dvd hr hn.2.ne' h2).ne'
  have h5 : q ∣ 1 := (Nat.dvd_add_left (dvd_pow_self q he)).1 hrd
  exact hr.one_lt.ne' (Nat.dvd_one.1 h5)

theorem local_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    ∀ q ∈ n.primeFactors.erase 2, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r) := by
  intro q hq
  have hs := split hn ha
  rw [← Finset.mul_prod_erase _ _ hq] at hs
  have h1 : q ^ n.factorization q ∣ 2 * n := (Nat.ordProj_dvd n q).mul_left 2
  rw [← hs] at h1
  have hc : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) :=
    Nat.coprime_add_self_right.2 (Nat.coprime_one_right _)
  have e : (1 + 2 ^ padicValNat 2 n) * ((1 + q ^ n.factorization q) *
      ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) =
      (1 + q ^ n.factorization q) * ((1 + 2 ^ padicValNat 2 n) *
      ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) := by ring
  rw [e] at h1
  exact hc.dvd_of_dvd_mul_left h1

theorem v2_lower {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 + (if e = 1 ∧ p % 4 = 3 then 1 else 0) + (if e = 1 ∧ p % 8 = 7 then 1 else 0) ≤
      (1 + p ^ e).factorization 2 := by
  have hne : 1 + p ^ e ≠ 0 := by positivity
  rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne]
  have hpo : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  by_cases h1 : e = 1 ∧ p % 4 = 3
  · obtain ⟨rfl, h4⟩ := h1
    by_cases h8 : p % 8 = 7
    · rw [if_pos ⟨rfl, h4⟩, if_pos ⟨rfl, h8⟩, pow_one]
      show 8 ∣ 1 + p
      exact Nat.dvd_of_mod_eq_zero (by omega)
    · rw [if_pos ⟨rfl, h4⟩, if_neg (fun h => h8 h.2), pow_one]
      show 4 ∣ 1 + p
      exact Nat.dvd_of_mod_eq_zero (by omega)
  · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, by omega⟩)]
    show 2 ∣ 1 + p ^ e
    have h3 : p ^ e % 2 = 1 := Nat.odd_iff.1 ((hp.odd_of_ne_two hp2).pow)
    exact Nat.dvd_of_mod_eq_zero (by omega)

theorem budget_card {n : ℕ}
    (hbud : padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) :
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 4 = 3)).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 8 = 7)).card ≤
      padicValNat 2 n + 1 := by
  rw [hbud, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  exact v2_lower (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
    (Finset.ne_of_mem_erase hp)

theorem recip_prod {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    ∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      2 * (2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1) := by
  have hpos : ∀ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.2
      (Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).ne')
  have hE : ∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p ≠ 0 :=
    Finset.prod_ne_zero_iff.2 hpos
  have h1 : ∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      (∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + (p : ℚ) ^ n.factorization p)) /
        ∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hx := hpos p hp
    rw [add_div, div_self hx, add_comm]
  have hs : ((1 : ℚ) + 2 ^ padicValNat 2 n) *
      ∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
    exact_mod_cast split hn ha
  have hn' : (n : ℚ) = 2 ^ padicValNat 2 n *
      ∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p := by
    have h := Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p)
      (two_mem hn ha)
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'] at h
    simp only [Nat.factorization_def n Nat.prime_two] at h
    exact_mod_cast h.symm
  have hd : (2 : ℚ) ^ padicValNat 2 n + 1 ≠ 0 := by positivity
  rw [h1, div_eq_div_iff hE hd]
  linear_combination hs + 2 * hn'

end OMA.E1052S5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H4_R1.H2 := by
  intro n hn S hS hcard hnot ha3 hmod hbud h9 h9n h5 h3S he3
  have ha : 1 ≤ padicValNat 2 n := by omega
  refine ⟨OMA.E1052S5.seed_dvd hn ha, ?_, OMA.E1052S5.closure hn⟩
  simpa only [fun m : ℕ => Nat.factorization_def m Nat.prime_two] using hbud
