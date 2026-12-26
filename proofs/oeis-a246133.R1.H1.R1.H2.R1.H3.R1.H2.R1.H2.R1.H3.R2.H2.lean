import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R2
import Mathlib.NumberTheory.Bernoulli

-- Credit: @Pampasgras
-- Source: proofs/oeis-a246133.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.lean

/-!
# Proof of oeis-a246133.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R2.H2
(Sun 2000 / Tauraso 2010 / Mestrovic 2011 mod-p^3 Bernoulli supercongruence)

For every prime `p ≥ 11`, the mod-`p^4` positive even-power sum obstruction
  `2 * ∑_{k=1}^{p-1} (4 k^(p-3) - 6 k^(2p-4) + 4 k^(3p-5) - k^(4p-6))`
  `  + p^2 * ∑_{k=1}^{p-1} (2 k^(p-5) - k^(2p-6)) = 0`
in `ZMod (p^4)` forces the modulo-`p^3` Kummer-Bernoulli relation
  `5 * (3 * B_{p-3}/(p-3) - 3 * B_{2p-4}/(2p-4) + B_{3p-5}/(3p-5)) = 3 * p^2 * B_{p-5}`
in `ZMod (p^3)`.

Proof outline:
1. Von Staudt-Clausen (`Bernoulli.vonStaudt_clausen`) gives `p ∤ B_d.den` whenever `d` is even and
   `(p - 1) ∤ d`, and `p^2 ∤ B_i.den` for all `i`.
2. Two-term Faulhaber modulo `p^4` gives, for even `d ≥ 6` with `p ∤ (d + 1)`,
   `6 * ∑_{k=1}^{p-1} k^d = 6 * p * B_d + d * (d - 1) * p^3 * B_{d-2}` in `ZMod (p^4)`,
   while 1-term Faulhaber at `p` mod `p^2` and at `p^3` mod `p^6` gives
   `∑_{k=1}^{p-1} k^d = p * B_d` (mod `p^2`) and `∑_{k=1}^{p^3-1} k^d = p^3 * B_d` (mod `p^6`).
3. Voronoi's `a = 2` bijection at `N = p` (mod `p^2`) gives 1st-order Kummer mod `p` for
   `B_{p-5}/(p-5) = B_{2p-6}/(2p-6) = B_{3p-7}/(3p-7) = B_{4p-8}/(4p-8)` in `ZMod p`,
   and at `N = p^3` (mod `p^6`) gives 3rd-order Kummer mod `p^3`:
   `B_{4p-6}/(4p-6) - 3 * B_{3p-5}/(3p-5) + 3 * B_{2p-4}/(2p-4) - B_{p-3}/(p-3) = 0` in `ZMod (p^3)`.
4. Dividing the mod-`p^4` hypothesis by `p` into `ZMod (p^3)`, eliminating `B_{4p-6}` via
   3rd-order Kummer and `B_{2p-6}, B_{3p-7}, B_{4p-8}` via 1st-order Kummer, yields
   `24 * (5 * (3 * x0 - 3 * x1 + x2) - 3 * p^2 * B_{p-5}) = 0` in `ZMod (p^3)`; cancelling the unit `24`
   closes the goal.
-/

namespace OeisA246133R2H2

open Finset

private lemma bernoulli_den_dvd_prod_primes (m : ℕ) :
    (bernoulli (2 * m)).den ∣
      ∏ q ∈ (range (2 * m + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * m), q := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [bernoulli_zero]
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  set s := (range (2 * m + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * m
  have hb : bernoulli (2 * m) = (z : ℚ) - ∑ q ∈ s, (1 : ℚ) / q := eq_sub_of_add_eq hz.symm
  have hdvd1 : (bernoulli (2 * m)).den ∣ (∑ q ∈ s, (1 : ℚ) / q).den := by
    rw [hb]
    have h := Rat.sub_den_dvd (z : ℚ) (∑ q ∈ s, (1 : ℚ) / q)
    have hzden : ((z : ℚ)).den = 1 := by simp
    rwa [hzden, one_mul] at h
  have hdvd2 : (∑ q ∈ s, (1 : ℚ) / q).den ∣ ∏ q ∈ s, ((1 : ℚ) / q).den :=
    Rat.den_sum_dvd_prod_den s (fun q => (1 : ℚ) / q)
  have hprod : (∏ q ∈ s, ((1 : ℚ) / q).den) = ∏ q ∈ s, q := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp : q.Prime := (mem_filter.mp hq).2.1
    rw [one_div]
    simp [hqp.ne_zero]
  rw [hprod] at hdvd2
  exact hdvd1.trans hdvd2

private lemma coprime_bernoulli_den_of_not_dvd (p : ℕ) (hp : p.Prime)
    (d : ℕ) (hd_even : Even d) (hnd : ¬ (p - 1) ∣ d) :
    Nat.Coprime (bernoulli d).den p := by
  obtain ⟨m, rfl⟩ := hd_even
  rw [← two_mul] at hnd ⊢
  have hdvd := bernoulli_den_dvd_prod_primes m
  set s := (range (2 * m + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * m
  have hcop : (∏ q ∈ s, q).Coprime p := by
    refine Nat.Coprime.prod_left fun q hq => ?_
    obtain ⟨_, hqp, hqdvd⟩ := mem_filter.mp hq
    have hne : q ≠ p := by
      rintro rfl
      exact hnd hqdvd
    exact (Nat.coprime_primes hqp hp).mpr hne
  exact hcop.coprime_dvd_left hdvd

private lemma not_sq_dvd_bernoulli_den (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (i : ℕ) :
    ¬ p ^ 2 ∣ (bernoulli i).den := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [bernoulli_zero]; omega
  rcases eq_or_ne i 1 with rfl | hi1
  · rw [bernoulli_one]
    have hden : ((-1 : ℚ) / 2).den = 2 := by norm_num
    rw [hden]
    intro h
    have := Nat.le_of_dvd (by decide) h
    nlinarith
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | hodd
  · have hm2 : i = 2 * m := by omega
    subst hm2
    have hdvd := bernoulli_den_dvd_prod_primes m
    set s := (range (2 * m + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * m
    intro hsq
    have hsq_prod : p ^ 2 ∣ ∏ q ∈ s, q := hsq.trans hdvd
    by_cases hmem : p ∈ s
    · rw [← Finset.mul_prod_erase s (fun q => q) hmem, sq] at hsq_prod
      have hp_rest : p ∣ ∏ q ∈ s.erase p, q :=
        (mul_dvd_mul_iff_left hp.ne_zero).mp hsq_prod
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).mp hp_rest
      have hne : q ≠ p := (mem_erase.mp hq).1
      have hqp : q.Prime := (mem_filter.mp (mem_erase.mp hq).2).2.1
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq).symm
    · have hp_prod : p ∣ ∏ q ∈ s, q := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq_prod
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).mp hp_prod
      have hqp : q.Prime := (mem_filter.mp hq).2.1
      have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
      exact hmem (hEq ▸ hq)
  · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp only [Rat.den_zero]
    intro h
    have := Nat.le_of_dvd (by decide) h
    nlinarith

private lemma coprime_linear_sub (p a b : ℕ) (hp : p.Prime) (hb0 : 0 < b) (hbp : b < p)
    (hle : b ≤ a * p) : Nat.Coprime (a * p - b) p := by
  refine (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  have hsub : p ∣ a * p - (a * p - b) := Nat.dvd_sub (dvd_mul_left p a) hd
  rw [Nat.sub_sub_self hle] at hsub
  exact Nat.not_dvd_of_pos_of_lt hb0 hbp hsub

private lemma not_dvd_pred_linear (p a b : ℕ) (ha : 1 ≤ a) (hb0 : 0 < b) (hb : b < p - 1)
    (hle : a + b ≤ a * p) : ¬ (p - 1) ∣ (a * p - (a + b)) := by
  intro ⟨t, ht⟩
  have h1 : a * p - (a + b) = a * (p - 1) - b := by
    have : a * (p - 1) = a * p - a := by rw [Nat.mul_sub, mul_one]
    omega
  rw [h1] at ht
  have hcomm : a * (p - 1) = (p - 1) * a := mul_comm _ _
  have hlt : t < a := by
    by_contra hge
    push Not at hge
    have hmul_ge := Nat.mul_le_mul_left (p - 1) hge
    have hle_b : b ≤ a * (p - 1) := by nlinarith
    omega
  have hle' : t ≤ a - 1 := by omega
  have hmul : (p - 1) * t ≤ (p - 1) * (a - 1) := Nat.mul_le_mul_left (p - 1) hle'
  have ha1 : (p - 1) * (a - 1) + (p - 1) = (p - 1) * a := by
    have : (p - 1) * (a - 1) + (p - 1) * 1 = (p - 1) * ((a - 1) + 1) := (Nat.mul_add ..).symm
    rw [mul_one, Nat.sub_add_cancel ha] at this
    exact this
  omega

private lemma faulhaber_even_mod_p2 (p d : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd_even : Even d) (hd4 : 4 ≤ d) (hcop_d1 : Nat.Coprime (d + 1) p) :
    ((bernoulli d).den : ZMod (p ^ 2)) *
        ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ d =
      (p : ZMod (p ^ 2)) * ((bernoulli d).num : ZMod (p ^ 2)) := by
  let C : ℕ → ℕ := fun i => if p ∣ (bernoulli i).den then (bernoulli i).den / p else (bernoulli i).den
  have hC_cop : ∀ i, Nat.Coprime (C i) p := by
    intro i
    dsimp only [C]
    split_ifs with h
    · refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro h2
      have hsq : p ^ 2 ∣ (bernoulli i).den := by
        rw [sq, ← Nat.mul_div_cancel' h]
        exact mul_dvd_mul_left p h2
      exact not_sq_dvd_bernoulli_den p hp hp5 i hsq
    · exact (hp.coprime_iff_not_dvd.mpr h).symm
  have hC_dvd : ∀ i, (bernoulli i).den ∣ p * C i := by
    intro i
    dsimp only [C]
    split_ifs with h
    · rw [Nat.mul_div_cancel' h]
    · exact dvd_mul_left _ p
  let R : ℕ → ℕ := fun i => (p * C i) / (bernoulli i).den
  have hR_eq : ∀ i, (bernoulli i).den * R i = p * C i := fun i => Nat.mul_div_cancel' (hC_dvd i)
  set B := (bernoulli d).den
  set D := (d + 1) * ∏ j ∈ range d, C j
  let M : ℕ → ℕ := fun i => ∏ j ∈ (range d).erase i, C j
  have hD_cop : Nat.Coprime D p :=
    Nat.Coprime.mul_left hcop_d1 (Nat.Coprime.prod_left fun j _ => hC_cop j)
  have hf := sum_range_pow p d
  have hsum_ico : (∑ k ∈ range p, (k : ℚ) ^ d) = ∑ k ∈ Ico 1 p, (k : ℚ) ^ d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp [show d ≠ 0 by omega]
  rw [hsum_ico, Finset.sum_range_succ] at hf
  have hlast : bernoulli d * ((d + 1).choose d : ℚ) * (p : ℚ) ^ (d + 1 - d) / (d + 1) =
      bernoulli d * (p : ℚ) := by
    have hc : (d + 1).choose d = d + 1 := Nat.choose_succ_self_right d
    rw [hc, show d + 1 - d = 1 by omega, pow_one]
    have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hd1]
  rw [hlast] at hf
  have hmul := congrArg (· * ((B : ℚ) * (D : ℚ))) hf
  have hlhs : (∑ k ∈ Ico 1 p, (k : ℚ) ^ d) * ((B : ℚ) * (D : ℚ)) =
      (((B : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 p, (k : ℤ) ^ d : ℤ) : ℚ) := by
    push_cast; ring
  let termZ : ℕ → ℤ := fun i =>
    if i = d - 1 then 0
    else (B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) * (p : ℤ) ^ (d - 2 - i) *
      (R i : ℤ) * (M i : ℤ)
  have hsum_terms : (∑ i ∈ range d, bernoulli i * ((d + 1).choose i : ℚ) *
        (p : ℚ) ^ (d + 1 - i) / (d + 1)) * ((B : ℚ) * (D : ℚ)) =
      (((p : ℤ) ^ 2 * ∑ i ∈ range d, termZ i : ℤ) : ℚ) := by
    rw [Finset.sum_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    dsimp only [termZ]
    split_ifs with h1
    · subst h1
      have hodd : Odd (d - 1) := by obtain ⟨m, hm⟩ := hd_even; exact ⟨m - 1, by omega⟩
      rw [bernoulli_eq_zero_of_odd hodd (by omega)]
      simp
    · have hD_eq : (D : ℚ) = ((d + 1 : ℕ) : ℚ) * (C i : ℚ) * (M i : ℚ) := by
        have h1' : ∏ j ∈ range d, C j = C i * M i :=
          (Finset.mul_prod_erase (range d) C (mem_range.2 hi)).symm
        rw [show D = (d + 1) * ∏ j ∈ range d, C j from rfl, h1']
        push_cast; ring
      have hd1_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hden_ne : ((bernoulli i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (bernoulli i).den_nz
      have hnum_den : bernoulli i * ((bernoulli i).den : ℚ) = ((bernoulli i).num : ℚ) :=
        ((div_eq_iff hden_ne).1 (Rat.num_div_den (bernoulli i))).symm
      have hpow : (p : ℚ) ^ (d + 1 - i) = (p : ℚ) ^ 2 * (p : ℚ) ^ (d - 2 - i) * (p : ℚ) := by
        rw [← pow_add, ← pow_succ, show 2 + (d - 2 - i) + 1 = d + 1 - i by omega]
      have hC_eq : (p : ℚ) * (C i : ℚ) = ((bernoulli i).den : ℚ) * (R i : ℚ) := by
        exact_mod_cast (hR_eq i).symm
      calc
        bernoulli i * ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d + 1 - i) / (d + 1) * ((B : ℚ) * (D : ℚ))
          = (p : ℚ) ^ 2 * (B : ℚ) * (bernoulli i * ((p : ℚ) * (C i : ℚ))) *
              ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d - 2 - i) * (M i : ℚ) *
              (((d + 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ)) := by
            rw [hD_eq, hpow]; push_cast; ring
        _ = (p : ℚ) ^ 2 * (B : ℚ) * ((bernoulli i * ((bernoulli i).den : ℚ)) * (R i : ℚ)) *
              ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d - 2 - i) * (M i : ℚ) := by
            rw [hC_eq, div_self hd1_ne, mul_one]; ring
        _ = (p : ℚ) ^ 2 * ((B : ℚ) * ((bernoulli i).num : ℚ) * ((d + 1).choose i : ℚ) *
              (p : ℚ) ^ (d - 2 - i) * (R i : ℚ) * (M i : ℚ)) := by
            rw [hnum_den]; ring
        _ = (p : ℚ) ^ 2 * (((B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) *
              (p : ℤ) ^ (d - 2 - i) * (R i : ℤ) * (M i : ℤ) : ℤ) : ℚ) := by
            push_cast; ring
  have hlast_mul : bernoulli d * (p : ℚ) * ((B : ℚ) * (D : ℚ)) =
      (((p : ℤ) * (bernoulli d).num * (D : ℤ) : ℤ) : ℚ) := by
    have hnum_den : bernoulli d * (B : ℚ) = ((bernoulli d).num : ℚ) :=
      ((div_eq_iff (Nat.cast_ne_zero.2 (bernoulli d).den_nz)).1 (Rat.num_div_den (bernoulli d))).symm
    push_cast
    calc bernoulli d * (p : ℚ) * ((B : ℚ) * (D : ℚ))
        = (p : ℚ) * (bernoulli d * (B : ℚ)) * (D : ℚ) := by ring
      _ = (p : ℚ) * ((bernoulli d).num : ℚ) * (D : ℚ) := by rw [hnum_den]
  rw [hlhs, add_mul, hsum_terms, hlast_mul, ← Int.cast_add] at hmul
  have hint : (B : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 p, (k : ℤ) ^ d =
      (p : ℤ) ^ 2 * ∑ i ∈ range d, termZ i + (p : ℤ) * (bernoulli d).num * (D : ℤ) :=
    Int.cast_injective hmul
  have hzmod := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hint
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  push_cast at hzmod
  rw [hp2, zero_mul, zero_add] at hzmod
  have hD_unit : IsUnit (D : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime D (p ^ 2)).2 (hD_cop.pow_right 2)
  have hcancel : (D : ZMod (p ^ 2)) *
      ((B : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ d) =
      (D : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * ((bernoulli d).num : ZMod (p ^ 2))) := by
    linear_combination hzmod
  exact hD_unit.mul_left_cancel hcancel

private lemma faulhaber_even_2term_mod_p4 (p d : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd_even : Even d) (hd6 : 6 ≤ d) (hcop_d1 : Nat.Coprime (d + 1) p) :
    (6 : ZMod (p ^ 4)) * ((bernoulli d).den : ZMod (p ^ 4)) *
        ((bernoulli (d - 2)).den : ZMod (p ^ 4)) *
        ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 4)) ^ d =
      (6 : ZMod (p ^ 4)) * (p : ZMod (p ^ 4)) * ((bernoulli d).num : ZMod (p ^ 4)) *
          ((bernoulli (d - 2)).den : ZMod (p ^ 4)) +
        (d : ZMod (p ^ 4)) * ((d - 1 : ℕ) : ZMod (p ^ 4)) * (p : ZMod (p ^ 4)) ^ 3 *
          ((bernoulli (d - 2)).num : ZMod (p ^ 4)) * ((bernoulli d).den : ZMod (p ^ 4)) := by
  let C : ℕ → ℕ := fun i => if p ∣ (bernoulli i).den then (bernoulli i).den / p else (bernoulli i).den
  have hC_cop : ∀ i, Nat.Coprime (C i) p := by
    intro i
    dsimp only [C]
    split_ifs with h
    · refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro h2
      have hsq : p ^ 2 ∣ (bernoulli i).den := by
        rw [sq, ← Nat.mul_div_cancel' h]
        exact mul_dvd_mul_left p h2
      exact not_sq_dvd_bernoulli_den p hp hp5 i hsq
    · exact (hp.coprime_iff_not_dvd.mpr h).symm
  have hC_dvd : ∀ i, (bernoulli i).den ∣ p * C i := by
    intro i
    dsimp only [C]
    split_ifs with h
    · rw [Nat.mul_div_cancel' h]
    · exact dvd_mul_left _ p
  let R : ℕ → ℕ := fun i => (p * C i) / (bernoulli i).den
  have hR_eq : ∀ i, (bernoulli i).den * R i = p * C i := fun i => Nat.mul_div_cancel' (hC_dvd i)
  set B := (bernoulli d).den
  set B2 := (bernoulli (d - 2)).den
  set D := (d + 1) * ∏ j ∈ range (d - 3), C j
  let M : ℕ → ℕ := fun i => ∏ j ∈ (range (d - 3)).erase i, C j
  have hD_cop : Nat.Coprime D p :=
    Nat.Coprime.mul_left hcop_d1 (Nat.Coprime.prod_left fun j _ => hC_cop j)
  have hf := sum_range_pow p d
  have hsum_ico : (∑ k ∈ range p, (k : ℚ) ^ d) = ∑ k ∈ Ico 1 p, (k : ℚ) ^ d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp [show d ≠ 0 by omega]
  rw [hsum_ico] at hf
  have hsplit : (∑ i ∈ range (d + 1), bernoulli i * ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d + 1 - i) / (d + 1)) =
      (∑ i ∈ range (d - 3), bernoulli i * ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d + 1 - i) / (d + 1)) +
      bernoulli (d - 2) * ((d + 1).choose (d - 2) : ℚ) * (p : ℚ) ^ 3 / (d + 1) +
      bernoulli d * (p : ℚ) := by
    have hd_eq : d + 1 = (d - 3) + 4 := by omega
    rw [hd_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hodd3 : Odd (d - 3) := by obtain ⟨m, hm⟩ := hd_even; exact ⟨m - 2, by omega⟩
    have hodd1 : Odd (d - 1) := by obtain ⟨m, hm⟩ := hd_even; exact ⟨m - 1, by omega⟩
    have hb3 : bernoulli (d - 3) = 0 := bernoulli_eq_zero_of_odd hodd3 (by omega)
    have hb1 : bernoulli (d - 1) = 0 := bernoulli_eq_zero_of_odd hodd1 (by omega)
    have h1 : d - 3 + 1 = d - 2 := by omega
    have h2 : d - 3 + 2 = d - 1 := by omega
    have h3 : d - 3 + 3 = d := by omega
    have h4 : d - 3 + 4 = d + 1 := by omega
    rw [h1, h2, h3, h4, hb3, hb1]
    have hlast : bernoulli d * ((d + 1).choose d : ℚ) * (p : ℚ) ^ (d + 1 - d) / (d + 1) =
        bernoulli d * (p : ℚ) := by
      have hc : (d + 1).choose d = d + 1 := Nat.choose_succ_self_right d
      rw [hc, show d + 1 - d = 1 by omega, pow_one]
      have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast; field_simp [hd1]
    rw [hlast, show d + 1 - (d - 2) = 3 by omega]
    ring
  rw [hsplit] at hf
  have hch3 : 6 * (d + 1).choose (d - 2) = (d + 1) * d * (d - 1) := by
    have hsym : (d + 1).choose (d - 2) = (d + 1).choose 3 := by
      rw [← Nat.choose_symm (by omega : 3 ≤ d + 1), show d + 1 - 3 = d - 2 by omega]
    rw [hsym]
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (d + 1) 3
    have hfact3 : Nat.factorial 3 = 6 := rfl
    have hdesc3 : (d + 1).descFactorial 3 = (d + 1) * d * (d - 1) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
      have : d + 1 - 1 = d := by omega
      have : d + 1 - 2 = d - 1 := by omega
      rw [show d + 1 - 1 = d by omega, show d + 1 - 2 = d - 1 by omega]
      ring
    rw [hfact3, hdesc3] at hdesc
    exact hdesc.symm
  set W : ℚ := (6 : ℚ) * (B : ℚ) * (B2 : ℚ) * (D : ℚ)
  have hmul := congrArg (· * W) hf
  have hlhs : (∑ k ∈ Ico 1 p, (k : ℚ) ^ d) * W =
      (((6 : ℤ) * (B : ℤ) * (B2 : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 p, (k : ℤ) ^ d : ℤ) : ℚ) := by
    dsimp only [W]; push_cast; ring
  let termZ : ℕ → ℤ := fun i =>
    (6 : ℤ) * (B : ℤ) * (B2 : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) *
      (p : ℤ) ^ (d - 4 - i) * (R i : ℤ) * (M i : ℤ)
  have hsum_terms : (∑ i ∈ range (d - 3), bernoulli i * ((d + 1).choose i : ℚ) *
        (p : ℚ) ^ (d + 1 - i) / (d + 1)) * W =
      (((p : ℤ) ^ 4 * ∑ i ∈ range (d - 3), termZ i : ℤ) : ℚ) := by
    rw [Finset.sum_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    dsimp only [termZ, W]
    have hD_eq : (D : ℚ) = ((d + 1 : ℕ) : ℚ) * (C i : ℚ) * (M i : ℚ) := by
      have h1' : ∏ j ∈ range (d - 3), C j = C i * M i :=
        (Finset.mul_prod_erase (range (d - 3)) C (mem_range.2 hi)).symm
      rw [show D = (d + 1) * ∏ j ∈ range (d - 3), C j from rfl, h1']
      push_cast; ring
    have hd1_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hden_ne : ((bernoulli i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (bernoulli i).den_nz
    have hnum_den : bernoulli i * ((bernoulli i).den : ℚ) = ((bernoulli i).num : ℚ) :=
      ((div_eq_iff hden_ne).1 (Rat.num_div_den (bernoulli i))).symm
    have hpow : (p : ℚ) ^ (d + 1 - i) = (p : ℚ) ^ 4 * (p : ℚ) ^ (d - 4 - i) * (p : ℚ) := by
      rw [← pow_add, ← pow_succ, show 4 + (d - 4 - i) + 1 = d + 1 - i by omega]
    have hC_eq : (p : ℚ) * (C i : ℚ) = ((bernoulli i).den : ℚ) * (R i : ℚ) := by
      exact_mod_cast (hR_eq i).symm
    calc
      bernoulli i * ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d + 1 - i) / (d + 1) *
          ((6 : ℚ) * (B : ℚ) * (B2 : ℚ) * (D : ℚ))
        = (p : ℚ) ^ 4 * (6 : ℚ) * (B : ℚ) * (B2 : ℚ) * (bernoulli i * ((p : ℚ) * (C i : ℚ))) *
            ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d - 4 - i) * (M i : ℚ) *
            (((d + 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ)) := by
          rw [hD_eq, hpow]; push_cast; ring
      _ = (p : ℚ) ^ 4 * (6 : ℚ) * (B : ℚ) * (B2 : ℚ) *
            ((bernoulli i * ((bernoulli i).den : ℚ)) * (R i : ℚ)) *
            ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d - 4 - i) * (M i : ℚ) := by
          rw [hC_eq, div_self hd1_ne, mul_one]; ring
      _ = (p : ℚ) ^ 4 * ((6 : ℚ) * (B : ℚ) * (B2 : ℚ) * ((bernoulli i).num : ℚ) *
            ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d - 4 - i) * (R i : ℚ) * (M i : ℚ)) := by
          rw [hnum_den]; ring
      _ = (p : ℚ) ^ 4 * (((6 : ℤ) * (B : ℤ) * (B2 : ℤ) * (bernoulli i).num *
            ((d + 1).choose i : ℤ) * (p : ℤ) ^ (d - 4 - i) * (R i : ℤ) * (M i : ℤ) : ℤ) : ℚ) := by
          push_cast; ring
  have hmid_mul : (bernoulli (d - 2) * ((d + 1).choose (d - 2) : ℚ) * (p : ℚ) ^ 3 / (d + 1)) * W =
      (((d : ℤ) * ((d - 1 : ℕ) : ℤ) * (p : ℤ) ^ 3 * (bernoulli (d - 2)).num * (B : ℤ) * (D : ℤ) : ℤ) : ℚ) := by
    dsimp only [W]
    have hnum_den : bernoulli (d - 2) * (B2 : ℚ) = ((bernoulli (d - 2)).num : ℚ) :=
      ((div_eq_iff (Nat.cast_ne_zero.2 (bernoulli (d - 2)).den_nz)).1 (Rat.num_div_den (bernoulli (d - 2)))).symm
    have hd1_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hch3q : (6 : ℚ) * ((d + 1).choose (d - 2) : ℚ) = ((d + 1 : ℕ) : ℚ) * (d : ℚ) * ((d - 1 : ℕ) : ℚ) := by
      exact_mod_cast hch3
    push_cast
    calc bernoulli (d - 2) * ((d + 1).choose (d - 2) : ℚ) * (p : ℚ) ^ 3 / (d + 1) *
            ((6 : ℚ) * (B : ℚ) * (B2 : ℚ) * (D : ℚ))
        = (bernoulli (d - 2) * (B2 : ℚ)) * ((6 : ℚ) * ((d + 1).choose (d - 2) : ℚ)) /
            ((d + 1 : ℕ) : ℚ) * (p : ℚ) ^ 3 * (B : ℚ) * (D : ℚ) := by push_cast; ring
      _ = ((bernoulli (d - 2)).num : ℚ) * (((d + 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ)) *
            (d : ℚ) * ((d - 1 : ℕ) : ℚ) * (p : ℚ) ^ 3 * (B : ℚ) * (D : ℚ) := by
          rw [hnum_den, hch3q]; ring
      _ = (d : ℚ) * ((d - 1 : ℕ) : ℚ) * (p : ℚ) ^ 3 * ((bernoulli (d - 2)).num : ℚ) * (B : ℚ) * (D : ℚ) := by
          rw [div_self hd1_ne, mul_one]; ring
  have hlast_mul : bernoulli d * (p : ℚ) * W =
      (((6 : ℤ) * (p : ℤ) * (bernoulli d).num * (B2 : ℤ) * (D : ℤ) : ℤ) : ℚ) := by
    dsimp only [W]
    have hnum_den : bernoulli d * (B : ℚ) = ((bernoulli d).num : ℚ) :=
      ((div_eq_iff (Nat.cast_ne_zero.2 (bernoulli d).den_nz)).1 (Rat.num_div_den (bernoulli d))).symm
    push_cast
    calc bernoulli d * (p : ℚ) * ((6 : ℚ) * (B : ℚ) * (B2 : ℚ) * (D : ℚ))
        = (6 : ℚ) * (p : ℚ) * (bernoulli d * (B : ℚ)) * (B2 : ℚ) * (D : ℚ) := by ring
      _ = (6 : ℚ) * (p : ℚ) * ((bernoulli d).num : ℚ) * (B2 : ℚ) * (D : ℚ) := by rw [hnum_den]
  rw [hlhs, add_mul, add_mul, hsum_terms, hmid_mul, hlast_mul, ← Int.cast_add, ← Int.cast_add] at hmul
  have hint : (6 : ℤ) * (B : ℤ) * (B2 : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 p, (k : ℤ) ^ d =
      (p : ℤ) ^ 4 * ∑ i ∈ range (d - 3), termZ i +
      (d : ℤ) * ((d - 1 : ℕ) : ℤ) * (p : ℤ) ^ 3 * (bernoulli (d - 2)).num * (B : ℤ) * (D : ℤ) +
      (6 : ℤ) * (p : ℤ) * (bernoulli d).num * (B2 : ℤ) * (D : ℤ) :=
    Int.cast_injective hmul
  have hzmod := congrArg (Int.cast : ℤ → ZMod (p ^ 4)) hint
  have hp4 : (p : ZMod (p ^ 4)) ^ 4 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  push_cast at hzmod
  rw [hp4, zero_mul, zero_add] at hzmod
  have hD_unit : IsUnit (D : ZMod (p ^ 4)) :=
    (ZMod.isUnit_iff_coprime D (p ^ 4)).2 (hD_cop.pow_right 4)
  have hcancel : (D : ZMod (p ^ 4)) *
      ((6 : ZMod (p ^ 4)) * (B : ZMod (p ^ 4)) * (B2 : ZMod (p ^ 4)) *
        ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 4)) ^ d) =
      (D : ZMod (p ^ 4)) *
        ((6 : ZMod (p ^ 4)) * (p : ZMod (p ^ 4)) * ((bernoulli d).num : ZMod (p ^ 4)) * (B2 : ZMod (p ^ 4)) +
          (d : ZMod (p ^ 4)) * ((d - 1 : ℕ) : ZMod (p ^ 4)) * (p : ZMod (p ^ 4)) ^ 3 *
            ((bernoulli (d - 2)).num : ZMod (p ^ 4)) * (B : ZMod (p ^ 4))) := by
    linear_combination hzmod
  exact hD_unit.mul_left_cancel hcancel

private lemma faulhaber_even_cube_mod_p6 (p d : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd_even : Even d) (hd4 : 4 ≤ d) (hcop_d1 : Nat.Coprime (d + 1) p) :
    ((bernoulli d).den : ZMod (p ^ 6)) *
        ∑ k ∈ Ico 1 (p ^ 3), ((k : ℕ) : ZMod (p ^ 6)) ^ d =
      ((p ^ 3 : ℕ) : ZMod (p ^ 6)) * ((bernoulli d).num : ZMod (p ^ 6)) := by
  let C : ℕ → ℕ := fun i => if p ∣ (bernoulli i).den then (bernoulli i).den / p else (bernoulli i).den
  have hC_cop : ∀ i, Nat.Coprime (C i) p := by
    intro i
    dsimp only [C]
    split_ifs with h
    · refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro h2
      have hsq : p ^ 2 ∣ (bernoulli i).den := by
        rw [sq, ← Nat.mul_div_cancel' h]
        exact mul_dvd_mul_left p h2
      exact not_sq_dvd_bernoulli_den p hp hp5 i hsq
    · exact (hp.coprime_iff_not_dvd.mpr h).symm
  have hC_dvd : ∀ i, (bernoulli i).den ∣ p * C i := by
    intro i
    dsimp only [C]
    split_ifs with h
    · rw [Nat.mul_div_cancel' h]
    · exact dvd_mul_left _ p
  let R : ℕ → ℕ := fun i => (p * C i) / (bernoulli i).den
  have hR_eq : ∀ i, (bernoulli i).den * R i = p * C i := fun i => Nat.mul_div_cancel' (hC_dvd i)
  set B := (bernoulli d).den
  set D := (d + 1) * ∏ j ∈ range d, C j
  let M : ℕ → ℕ := fun i => ∏ j ∈ (range d).erase i, C j
  have hD_cop : Nat.Coprime D p :=
    Nat.Coprime.mul_left hcop_d1 (Nat.Coprime.prod_left fun j _ => hC_cop j)
  have hf := sum_range_pow (p ^ 3) d
  have hsum_ico : (∑ k ∈ range (p ^ 3), (k : ℚ) ^ d) = ∑ k ∈ Ico 1 (p ^ 3), (k : ℚ) ^ d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (pow_pos hp.pos 3)]
    simp [show d ≠ 0 by omega]
  rw [hsum_ico, Finset.sum_range_succ] at hf
  have hlast : bernoulli d * ((d + 1).choose d : ℚ) * ((p ^ 3 : ℕ) : ℚ) ^ (d + 1 - d) / (d + 1) =
      bernoulli d * ((p ^ 3 : ℕ) : ℚ) := by
    have hc : (d + 1).choose d = d + 1 := Nat.choose_succ_self_right d
    rw [hc, show d + 1 - d = 1 by omega, pow_one]
    have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast; field_simp [hd1]
  rw [hlast] at hf
  have hmul := congrArg (· * ((B : ℚ) * (D : ℚ))) hf
  have hlhs : (∑ k ∈ Ico 1 (p ^ 3), (k : ℚ) ^ d) * ((B : ℚ) * (D : ℚ)) =
      (((B : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 (p ^ 3), (k : ℤ) ^ d : ℤ) : ℚ) := by
    push_cast; ring
  let termZ : ℕ → ℤ := fun i =>
    if i = d - 1 then 0
    else (B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) * (p : ℤ) ^ (3 * (d + 1 - i) - 7) *
      (R i : ℤ) * (M i : ℤ)
  have hsum_terms : (∑ i ∈ range d, bernoulli i * ((d + 1).choose i : ℚ) *
        ((p ^ 3 : ℕ) : ℚ) ^ (d + 1 - i) / (d + 1)) * ((B : ℚ) * (D : ℚ)) =
      (((p : ℤ) ^ 6 * ∑ i ∈ range d, termZ i : ℤ) : ℚ) := by
    rw [Finset.sum_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    dsimp only [termZ]
    split_ifs with h1
    · subst h1
      have hodd : Odd (d - 1) := by obtain ⟨m, hm⟩ := hd_even; exact ⟨m - 1, by omega⟩
      rw [bernoulli_eq_zero_of_odd hodd (by omega)]
      simp
    · have hD_eq : (D : ℚ) = ((d + 1 : ℕ) : ℚ) * (C i : ℚ) * (M i : ℚ) := by
        have h1' : ∏ j ∈ range d, C j = C i * M i :=
          (Finset.mul_prod_erase (range d) C (mem_range.2 hi)).symm
        rw [show D = (d + 1) * ∏ j ∈ range d, C j from rfl, h1']
        push_cast; ring
      have hd1_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hden_ne : ((bernoulli i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (bernoulli i).den_nz
      have hnum_den : bernoulli i * ((bernoulli i).den : ℚ) = ((bernoulli i).num : ℚ) :=
        ((div_eq_iff hden_ne).1 (Rat.num_div_den (bernoulli i))).symm
      have hpow : ((p : ℚ) ^ 3) ^ (d + 1 - i) =
          (p : ℚ) ^ 6 * (p : ℚ) ^ (3 * (d + 1 - i) - 7) * (p : ℚ) := by
        rw [← pow_mul, ← pow_add, ← pow_succ, show 6 + (3 * (d + 1 - i) - 7) + 1 = 3 * (d + 1 - i) by omega]
      have hC_eq : (p : ℚ) * (C i : ℚ) = ((bernoulli i).den : ℚ) * (R i : ℚ) := by
        exact_mod_cast (hR_eq i).symm
      calc
        bernoulli i * ((d + 1).choose i : ℚ) * ((p : ℚ) ^ 3) ^ (d + 1 - i) / (d + 1) *
            ((B : ℚ) * (D : ℚ))
          = (p : ℚ) ^ 6 * (B : ℚ) * (bernoulli i * ((p : ℚ) * (C i : ℚ))) *
              ((d + 1).choose i : ℚ) * (p : ℚ) ^ (3 * (d + 1 - i) - 7) * (M i : ℚ) *
              (((d + 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ)) := by
            rw [hD_eq, hpow]; push_cast; ring
        _ = (p : ℚ) ^ 6 * (B : ℚ) * ((bernoulli i * ((bernoulli i).den : ℚ)) * (R i : ℚ)) *
              ((d + 1).choose i : ℚ) * (p : ℚ) ^ (3 * (d + 1 - i) - 7) * (M i : ℚ) := by
            rw [hC_eq, div_self hd1_ne, mul_one]; ring
        _ = (p : ℚ) ^ 6 * ((B : ℚ) * ((bernoulli i).num : ℚ) * ((d + 1).choose i : ℚ) *
              (p : ℚ) ^ (3 * (d + 1 - i) - 7) * (R i : ℚ) * (M i : ℚ)) := by
            rw [hnum_den]; ring
        _ = (p : ℚ) ^ 6 * (((B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) *
              (p : ℤ) ^ (3 * (d + 1 - i) - 7) * (R i : ℤ) * (M i : ℤ) : ℤ) : ℚ) := by
            push_cast; ring
  have hlast_mul : bernoulli d * ((p ^ 3 : ℕ) : ℚ) * ((B : ℚ) * (D : ℚ)) =
      ((((p ^ 3 : ℕ) : ℤ) * (bernoulli d).num * (D : ℤ) : ℤ) : ℚ) := by
    have hnum_den : bernoulli d * (B : ℚ) = ((bernoulli d).num : ℚ) :=
      ((div_eq_iff (Nat.cast_ne_zero.2 (bernoulli d).den_nz)).1 (Rat.num_div_den (bernoulli d))).symm
    push_cast
    calc bernoulli d * (p : ℚ) ^ 3 * ((B : ℚ) * (D : ℚ))
        = (p : ℚ) ^ 3 * (bernoulli d * (B : ℚ)) * (D : ℚ) := by ring
      _ = (p : ℚ) ^ 3 * ((bernoulli d).num : ℚ) * (D : ℚ) := by rw [hnum_den]
  rw [hlhs, add_mul, hsum_terms, hlast_mul, ← Int.cast_add] at hmul
  have hint : (B : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 (p ^ 3), (k : ℤ) ^ d =
      (p : ℤ) ^ 6 * ∑ i ∈ range d, termZ i + ((p ^ 3 : ℕ) : ℤ) * (bernoulli d).num * (D : ℤ) :=
    Int.cast_injective hmul
  have hzmod := congrArg (Int.cast : ℤ → ZMod (p ^ 6)) hint
  have hp6 : (p : ZMod (p ^ 6)) ^ 6 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  push_cast at hzmod
  rw [hp6, zero_mul, zero_add] at hzmod
  have hD_unit : IsUnit (D : ZMod (p ^ 6)) :=
    (ZMod.isUnit_iff_coprime D (p ^ 6)).2 (hD_cop.pow_right 6)
  have hcancel : (D : ZMod (p ^ 6)) *
      ((B : ZMod (p ^ 6)) * ∑ k ∈ Ico 1 (p ^ 3), ((k : ℕ) : ZMod (p ^ 6)) ^ d) =
      (D : ZMod (p ^ 6)) * (((p ^ 3 : ℕ) : ZMod (p ^ 6)) * ((bernoulli d).num : ZMod (p ^ 6))) := by
    push_cast
    linear_combination hzmod
  exact hD_unit.mul_left_cancel hcancel

private lemma add_pow_of_sq_zero {R : Type*} [CommRing R] (r ε : R) (hε : ε ^ 2 = 0) :
    ∀ d : ℕ, 1 ≤ d → (r + ε) ^ d = r ^ d + (d : R) * ε * r ^ (d - 1) := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rw [pow_succ, ih (by omega), Nat.add_sub_cancel]
      have hpow : r ^ (d - 1) * r = r ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      push_cast
      linear_combination (d : R) * r ^ (d - 1) * hε + (d : R) * ε * hpow

private lemma voronoi_two_sum (N M d : ℕ) (hM : M = N ^ 2) (hN_odd : Odd N) (hN3 : 3 ≤ N) (hd : 2 ≤ d) :
    (((2 : ZMod M) ^ d) - 1) * (∑ k ∈ Ico 1 N, ((k : ℕ) : ZMod M) ^ d) =
      (d : ZMod M) * (N : ZMod M) *
        ∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod M) ^ (d - 1) := by
  set h := N / 2
  have hN_eq : N = 2 * h + 1 := by obtain ⟨k, hk⟩ := hN_odd; omega
  have hN2 : (N : ZMod M) ^ 2 = 0 := by rw [← Nat.cast_pow, ← hM, ZMod.natCast_self]
  have hmul2 : (2 : ZMod M) ^ d * ∑ k ∈ Ico 1 N, ((k : ℕ) : ZMod M) ^ d =
      ∑ k ∈ Ico 1 N, ((2 * k : ℕ) : ZMod M) ^ d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  have hsplit : ∑ k ∈ Ico 1 N, ((2 * k : ℕ) : ZMod M) ^ d =
      (∑ k ∈ Ico 1 (h + 1), ((2 * k : ℕ) : ZMod M) ^ d) +
      (∑ k ∈ Ico (h + 1) N, ((2 * k : ℕ) : ZMod M) ^ d) :=
    (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
  have heven : ∑ k ∈ Ico 1 (h + 1), ((2 * k : ℕ) : ZMod M) ^ d =
      ∑ r ∈ (Ico 1 N).filter Even, ((r : ℕ) : ZMod M) ^ d := by
    refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨h1, h2⟩ := mem_Ico.mp hk
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ⟨k, by omega⟩⟩
    · intro _ _ _ _ heq; omega
    · intro r hr
      obtain ⟨hr_ico, ⟨k, hk⟩⟩ := mem_filter.mp hr
      obtain ⟨h1, h2⟩ := mem_Ico.mp hr_ico
      exact ⟨k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hodd : ∑ k ∈ Ico (h + 1) N, ((2 * k : ℕ) : ZMod M) ^ d =
      (∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod M) ^ d) +
      (d : ZMod M) * (N : ZMod M) *
        ∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod M) ^ (d - 1) := by
    have hbij : ∑ k ∈ Ico (h + 1) N, ((2 * k : ℕ) : ZMod M) ^ d =
        ∑ r ∈ (Ico 1 N).filter Odd, (((r + N : ℕ) : ZMod M) ^ d) := by
      refine Finset.sum_bij (fun k _ => 2 * k - N) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨h1, h2⟩ := mem_Ico.mp hk
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ⟨k - h - 1, by omega⟩⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        obtain ⟨_, _⟩ := mem_Ico.mp hk₁
        obtain ⟨_, _⟩ := mem_Ico.mp hk₂
        omega
      · intro r hr
        obtain ⟨hr_ico, ⟨m, hm⟩⟩ := mem_filter.mp hr
        obtain ⟨h1, h2⟩ := mem_Ico.mp hr_ico
        exact ⟨m + h + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        obtain ⟨h1, h2⟩ := mem_Ico.mp hk
        rw [Nat.sub_add_cancel (by omega)]
    rw [hbij]
    have hexp : ∀ r ∈ (Ico 1 N).filter Odd,
        ((r + N : ℕ) : ZMod M) ^ d =
          ((r : ℕ) : ZMod M) ^ d +
            (d : ZMod M) * (N : ZMod M) * ((r : ℕ) : ZMod M) ^ (d - 1) := fun r _ => by
      rw [Nat.cast_add]
      exact add_pow_of_sq_zero _ _ hN2 d (by omega)
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpart : (∑ r ∈ (Ico 1 N).filter Even, ((r : ℕ) : ZMod M) ^ d) +
      (∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod M) ^ d) =
      ∑ r ∈ Ico 1 N, ((r : ℕ) : ZMod M) ^ d := by
    have hnot : (Ico 1 N).filter Odd = (Ico 1 N).filter (fun r => ¬ Even r) := by
      ext r; simp [Nat.not_even_iff_odd]
    rw [hnot]
    exact Finset.sum_filter_add_sum_filter_not (Ico 1 N) Even _
  have htot : (2 : ZMod M) ^ d * (∑ k ∈ Ico 1 N, ((k : ℕ) : ZMod M) ^ d) =
      (∑ k ∈ Ico 1 N, ((k : ℕ) : ZMod M) ^ d) +
      (d : ZMod M) * (N : ZMod M) *
        ∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod M) ^ (d - 1) := by
    rw [hmul2, hsplit, heven, hodd, ← add_assoc, hpart]
  linear_combination htot

private lemma mul_pow_eq_zero_iff (p a b c : ℕ) (hp : p.Prime) (hc : a + b = c) (x : ZMod (p ^ c)) :
    (p : ZMod (p ^ c)) ^ a * x = 0 ↔
      ZMod.castHom (pow_dvd_pow p (by omega : b ≤ c)) (ZMod (p ^ b)) x = 0 := by
  have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ← Nat.cast_pow, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  have hpow : p ^ c = p ^ a * p ^ b := by rw [← hc, pow_add]
  constructor
  · intro h
    have h' : p ^ a * p ^ b ∣ p ^ a * x.val := hpow ▸ h
    exact (mul_dvd_mul_iff_left (pow_ne_zero a hp.ne_zero)).mp h'
  · intro h
    have h' : p ^ a * p ^ b ∣ p ^ a * x.val := mul_dvd_mul_left (p ^ a) h
    exact (dvd_of_eq hpow).trans h'

private lemma prod_eq_zero_of_castHom (p a b c : ℕ) (hp : p.Prime) (hc : a + b = c)
    (x y : ZMod (p ^ c))
    (hx : ZMod.castHom (pow_dvd_pow p (by omega : a ≤ c)) (ZMod (p ^ a)) x = 0)
    (hy : ZMod.castHom (pow_dvd_pow p (by omega : b ≤ c)) (ZMod (p ^ b)) y = 0) :
    x * y = 0 := by
  have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff] at hy
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  have hpow : p ^ c = p ^ a * p ^ b := by rw [← hc, pow_add]
  exact (dvd_of_eq hpow).trans (mul_dvd_mul hx hy)

private lemma pow_eq_zero_of_castHom_p (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (x : ZMod (p ^ e))
    (hx : ZMod.castHom (show p ∣ p ^ e from dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) x = 0) :
    x ^ e = 0 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow_of_dvd hx e

private lemma isUnit_of_castHom_ne_zero (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (x : ZMod (p ^ e))
    (hx : ZMod.castHom (show p ∣ p ^ e from dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) x ≠ 0) :
    IsUnit x := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hx' : ¬ p ∣ x.val := by
    intro hdvd
    apply hx
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hdvd
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.isUnit_iff_coprime x.val (p ^ e)).2 ((hp.coprime_iff_not_dvd.mpr hx').symm.pow_right e)

/-- Voronoi identity in `ZMod (p^3)` for even `d ≥ 4` with `p ∤ (d + 1)`:
`(2^d - 1) * B_d.num = d * B_d.den * ∑_{1 ≤ r < p^3, Odd r} r^(d-1)` in `ZMod (p^3)`. -/
private lemma voronoi_mod_p3 (p d : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd_even : Even d) (hd4 : 4 ≤ d) (hcop_d1 : Nat.Coprime (d + 1) p) :
    (((2 : ZMod (p ^ 3)) ^ d) - 1) * ((bernoulli d).num : ZMod (p ^ 3)) =
      (d : ZMod (p ^ 3)) * ((bernoulli d).den : ZMod (p ^ 3)) *
        ∑ r ∈ (Ico 1 (p ^ 3)).filter Odd, ((r : ℕ) : ZMod (p ^ 3)) ^ (d - 1) := by
  have hodd_p3 : Odd (p ^ 3) := (hp.odd_of_ne_two (by omega)).pow
  have hge3 : 3 ≤ p ^ 3 := by
    have : 5 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp5 3
    omega
  have hv := voronoi_two_sum (p ^ 3) (p ^ 6) d (by ring) hodd_p3 hge3 (by omega)
  have hf := faulhaber_even_cube_mod_p6 p d hp hp5 hd_even hd4 hcop_d1
  have hcomb : (p : ZMod (p ^ 6)) ^ 3 *
      ((((2 : ZMod (p ^ 6)) ^ d) - 1) * ((bernoulli d).num : ZMod (p ^ 6)) -
        (d : ZMod (p ^ 6)) * ((bernoulli d).den : ZMod (p ^ 6)) *
          ∑ r ∈ (Ico 1 (p ^ 3)).filter Odd, ((r : ℕ) : ZMod (p ^ 6)) ^ (d - 1)) = 0 := by
    have hmul := congrArg (· * ((bernoulli d).den : ZMod (p ^ 6))) hv
    push_cast at hf hv hmul ⊢
    linear_combination -((((2 : ZMod (p ^ 6)) ^ d) - 1) * hf) + hmul
  have hcast := (mul_pow_eq_zero_iff p 3 3 6 hp rfl _).mp hcomb
  simp only [map_sub, map_mul, map_pow, map_natCast, map_intCast, map_one, map_ofNat, map_sum] at hcast
  exact sub_eq_zero.mp hcast

/-- Voronoi identity in `ZMod p` for even `d ≥ 4` with `p ∤ (d + 1)`:
`(2^d - 1) * B_d.num = d * B_d.den * ∑_{1 ≤ r < p, Odd r} r^(d-1)` in `ZMod p`. -/
private lemma voronoi_mod_p (p d : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd_even : Even d) (hd4 : 4 ≤ d) (hcop_d1 : Nat.Coprime (d + 1) p) :
    (((2 : ZMod p) ^ d) - 1) * ((bernoulli d).num : ZMod p) =
      (d : ZMod p) * ((bernoulli d).den : ZMod p) *
        ∑ r ∈ (Ico 1 p).filter Odd, ((r : ℕ) : ZMod p) ^ (d - 1) := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hv := voronoi_two_sum p (p ^ 2) d rfl hodd_p (by omega) (by omega)
  have hf := faulhaber_even_mod_p2 p d hp hp5 hd_even hd4 hcop_d1
  have hcomb : (p : ZMod (p ^ 2)) ^ 1 *
      ((((2 : ZMod (p ^ 2)) ^ d) - 1) * ((bernoulli d).num : ZMod (p ^ 2)) -
        (d : ZMod (p ^ 2)) * ((bernoulli d).den : ZMod (p ^ 2)) *
          ∑ r ∈ (Ico 1 p).filter Odd, ((r : ℕ) : ZMod (p ^ 2)) ^ (d - 1)) = 0 := by
    have hmul := congrArg (· * ((bernoulli d).den : ZMod (p ^ 2))) hv
    rw [pow_one]
    linear_combination -((((2 : ZMod (p ^ 2)) ^ d) - 1) * hf) + hmul
  have hcast := (mul_pow_eq_zero_iff p 1 1 2 hp rfl _).mp hcomb
  have hcast_p : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p)
      ((((2 : ZMod (p ^ 2)) ^ d) - 1) * ((bernoulli d).num : ZMod (p ^ 2)) -
        (d : ZMod (p ^ 2)) * ((bernoulli d).den : ZMod (p ^ 2)) *
          ∑ r ∈ (Ico 1 p).filter Odd, ((r : ℕ) : ZMod (p ^ 2)) ^ (d - 1)) = 0 := by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    set X := (((2 : ZMod (p ^ 2)) ^ d) - 1) * ((bernoulli d).num : ZMod (p ^ 2)) -
      (d : ZMod (p ^ 2)) * ((bernoulli d).den : ZMod (p ^ 2)) *
        ∑ r ∈ (Ico 1 p).filter Odd, ((r : ℕ) : ZMod (p ^ 2)) ^ (d - 1)
    rw [← ZMod.natCast_zmod_val X, map_natCast, ZMod.natCast_eq_zero_iff, pow_one] at hcast
    rw [← ZMod.natCast_zmod_val X, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hcast
  simp only [map_sub, map_mul, map_pow, map_natCast, map_intCast, map_one, map_ofNat, map_sum] at hcast_p
  exact sub_eq_zero.mp hcast_p

/-- 1st-order Kummer congruence in `ZMod p` for `e = (k + 1) * p - (k + 5)` (`k ≤ 3`, `p ≥ 11`):
`(e : ZMod p) * B_{p-5} = (p - 5 : ZMod p) * B_e` (in cleared-denominator form). -/
private lemma kummer_p5_mod_p (p k : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p) (hk : k ≤ 3) :
    ((bernoulli ((k + 1) * p - (k + 5))).num : ZMod p) *
        (((bernoulli ((k + 1) * p - (k + 5))).den : ZMod p))⁻¹ *
        ((p - 5 : ℕ) : ZMod p) =
      ((bernoulli (p - 5)).num : ZMod p) *
        (((bernoulli (p - 5)).den : ZMod p))⁻¹ *
        (((k + 1) * p - (k + 5) : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hkp : k + 10 ≤ (k + 1) * p := by nlinarith
  set e0 := p - 5
  set ek := (k + 1) * p - (k + 5)
  have he0_even : Even e0 := by obtain ⟨m, hm⟩ := hodd_p; exact ⟨m - 2, by omega⟩
  have hek_even : Even ek := by
    obtain ⟨m, hm⟩ := hodd_p
    refine ⟨(k + 1) * m - 2, ?_⟩
    have hm5 : 5 ≤ m := by omega
    have hmul_m : 2 ≤ (k + 1) * m := by nlinarith
    have hmul_p : (k + 1) * p = 2 * ((k + 1) * m) + (k + 1) := by rw [hm]; ring
    omega
  have hcop0 : Nat.Coprime (e0 + 1) p := by
    have : e0 + 1 = 1 * p - 4 := by omega
    rw [this]; exact coprime_linear_sub p 1 4 hp (by omega) (by omega) (by omega)
  have hcopk : Nat.Coprime (ek + 1) p := by
    have : ek + 1 = (k + 1) * p - (k + 4) := by omega
    rw [this]; exact coprime_linear_sub p (k + 1) (k + 4) hp (by omega) (by omega) (by omega)
  have hv0 := voronoi_mod_p p e0 hp (by omega) he0_even (by omega) hcop0
  have hvk := voronoi_mod_p p ek hp (by omega) hek_even (by omega) hcopk
  have hek_eq_e0 : ek = e0 + (p - 1) * k := by
    have : (p - 1) * k = k * p - k := by rw [Nat.sub_mul, one_mul, mul_comm]
    have : (k + 1) * p = k * p + p := by ring
    have : k ≤ k * p := Nat.le_mul_of_pos_right k hp.pos
    omega
  have hsum_eq : ∑ r ∈ (Ico 1 p).filter Odd, ((r : ℕ) : ZMod p) ^ (ek - 1) =
      ∑ r ∈ (Ico 1 p).filter Odd, ((r : ℕ) : ZMod p) ^ (e0 - 1) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hr).1
    have hr_ne : ((r : ℕ) : ZMod p) ≠ 0 := by
      intro h0; have := Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff r p).mp h0); omega
    have hexp : ek - 1 = (e0 - 1) + (p - 1) * k := by omega
    rw [hexp, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hr_ne, one_pow, mul_one]
  have h2_eq : ((2 : ZMod p) ^ ek) = (2 : ZMod p) ^ e0 := by
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h2'); omega
    rw [hek_eq_e0, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one h2_ne, one_pow, mul_one]
  have h2_sub_ne : (2 : ZMod p) ^ e0 - 1 ≠ 0 := by
    intro h0
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h20
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h2'); omega
    have hpow : (2 : ZMod p) ^ e0 = 1 := sub_eq_zero.mp h0
    have h16 : (2 : ZMod p) ^ 4 * (2 : ZMod p) ^ e0 = 1 := by
      rw [← pow_add, show 4 + e0 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one h2_ne]
    rw [hpow, mul_one] at h16
    have h15 : ((15 : ℕ) : ZMod p) = 0 := by
      have h16' : (16 : ZMod p) = 1 := by norm_num at h16 ⊢; exact h16
      have : (15 : ZMod p) = 16 - 1 := by norm_num
      rw [Nat.cast_ofNat, this, h16', sub_self]
    have hdvd : p ∣ 15 := (ZMod.natCast_eq_zero_iff 15 p).mp h15
    have hle : p ≤ 15 := Nat.le_of_dvd (by decide) hdvd
    interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hdvd (by decide)
  have hden0_cop : Nat.Coprime (bernoulli e0).den p :=
    coprime_bernoulli_den_of_not_dvd p hp e0 he0_even (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hdenk_cop : Nat.Coprime (bernoulli ek).den p := by
    refine coprime_bernoulli_den_of_not_dvd p hp ek hek_even ?_
    have : ek = (k + 1) * p - ((k + 1) + 4) := by omega
    rw [this]; exact not_dvd_pred_linear p (k + 1) 4 (by omega) (by omega) (by omega) (by omega)
  have hden0_ne : ((bernoulli e0).den : ZMod p) ≠ 0 := by
    intro h0
    have := hden0_cop.gcd_eq_one
    have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp h0
    have : p ∣ Nat.gcd (bernoulli e0).den p := Nat.dvd_gcd hdvd dvd_rfl
    rw [hden0_cop.gcd_eq_one] at this
    exact hp.not_dvd_one this
  have hdenk_ne : ((bernoulli ek).den : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp h0
    have : p ∣ Nat.gcd (bernoulli ek).den p := Nat.dvd_gcd hdvd dvd_rfl
    rw [hdenk_cop.gcd_eq_one] at this
    exact hp.not_dvd_one this
  rw [h2_eq, hsum_eq] at hvk
  have hcross : (((2 : ZMod p) ^ e0) - 1) *
      (((bernoulli ek).num : ZMod p) * ((bernoulli e0).den : ZMod p) * (e0 : ZMod p) -
        ((bernoulli e0).num : ZMod p) * ((bernoulli ek).den : ZMod p) * (ek : ZMod p)) = 0 := by
    linear_combination (e0 : ZMod p) * ((bernoulli e0).den : ZMod p) * hvk -
      (ek : ZMod p) * ((bernoulli ek).den : ZMod p) * hv0
  have hrel : ((bernoulli ek).num : ZMod p) * ((bernoulli e0).den : ZMod p) * (e0 : ZMod p) =
      ((bernoulli e0).num : ZMod p) * ((bernoulli ek).den : ZMod p) * (ek : ZMod p) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left h2_sub_ne)
  have hinv0 : ((bernoulli e0).den : ZMod p) * (((bernoulli e0).den : ZMod p))⁻¹ = 1 :=
    mul_inv_cancel₀ hden0_ne
  have hinvk : ((bernoulli ek).den : ZMod p) * (((bernoulli ek).den : ZMod p))⁻¹ = 1 :=
    mul_inv_cancel₀ hdenk_ne
  calc ((bernoulli ek).num : ZMod p) * (((bernoulli ek).den : ZMod p))⁻¹ * (e0 : ZMod p)
      = (((bernoulli ek).num : ZMod p) * ((bernoulli e0).den : ZMod p) * (e0 : ZMod p)) *
          (((bernoulli ek).den : ZMod p))⁻¹ * (((bernoulli e0).den : ZMod p))⁻¹ := by
        linear_combination -((bernoulli ek).num : ZMod p) * (((bernoulli ek).den : ZMod p))⁻¹ *
          (e0 : ZMod p) * hinv0
    _ = (((bernoulli e0).num : ZMod p) * ((bernoulli ek).den : ZMod p) * (ek : ZMod p)) *
          (((bernoulli ek).den : ZMod p))⁻¹ * (((bernoulli e0).den : ZMod p))⁻¹ := by rw [hrel]
    _ = ((bernoulli e0).num : ZMod p) * (((bernoulli e0).den : ZMod p))⁻¹ * (ek : ZMod p) := by
        linear_combination ((bernoulli e0).num : ZMod p) * (((bernoulli e0).den : ZMod p))⁻¹ *
          (ek : ZMod p) * hinvk

/-- 3rd-order Kummer congruence in `ZMod (p^3)` for `d_k = (k + 1) * p - (k + 3)` (`k = 0..3`):
`x_3 - 3 * x_2 + 3 * x_1 - x_0 = 0` where `x_k = B_{d_k} / d_k`. -/
private lemma kummer3_mod_p3 (p : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p) :
    let x : ℕ → ZMod (p ^ 3) := fun k =>
      let d := (k + 1) * p - (k + 3)
      ((bernoulli d).num : ZMod (p ^ 3)) * (((d * (bernoulli d).den : ℕ) : ZMod (p ^ 3)))⁻¹
    x 3 - 3 * x 2 + 3 * x 1 - x 0 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  let d : ℕ → ℕ := fun k => (k + 1) * p - (k + 3)
  let x : ℕ → ZMod (p ^ 3) := fun k =>
    ((bernoulli (d k)).num : ZMod (p ^ 3)) * (((d k * (bernoulli (d k)).den : ℕ) : ZMod (p ^ 3)))⁻¹
  let A : ℕ → ZMod (p ^ 3) := fun k => (2 : ZMod (p ^ 3)) ^ (d k) - 1
  let S : ℕ → ZMod (p ^ 3) := fun k =>
    ∑ r ∈ (Ico 1 (p ^ 3)).filter Odd, ((r : ℕ) : ZMod (p ^ 3)) ^ (d k - 1)
  change x 3 - 3 * x 2 + 3 * x 1 - x 0 = 0
  have hkp : ∀ k ≤ 3, k + 10 ≤ (k + 1) * p := fun k hk => by nlinarith
  have hd_even : ∀ k ≤ 3, Even (d k) := by
    intro k hk
    obtain ⟨m, hm⟩ := hodd_p
    refine ⟨(k + 1) * m - 1, ?_⟩
    have hmul_m : 2 ≤ (k + 1) * m := by nlinarith
    have hmul_p : (k + 1) * p = 2 * ((k + 1) * m) + (k + 1) := by rw [hm]; ring
    dsimp only [d]; omega
  have hd_cop_d1 : ∀ k ≤ 3, Nat.Coprime (d k + 1) p := by
    intro k hk
    have := hkp k hk
    have : d k + 1 = (k + 1) * p - (k + 2) := by dsimp only [d]; omega
    rw [this]; exact coprime_linear_sub p (k + 1) (k + 2) hp (by omega) (by omega) (by omega)
  have hd_cop_d : ∀ k ≤ 3, Nat.Coprime (d k) p := by
    intro k hk
    have := hkp k hk
    exact coprime_linear_sub p (k + 1) (k + 3) hp (by omega) (by omega) (by omega)
  have hd_cop_den : ∀ k ≤ 3, Nat.Coprime (bernoulli (d k)).den p := by
    intro k hk
    have := hkp k hk
    refine coprime_bernoulli_den_of_not_dvd p hp (d k) (hd_even k hk) ?_
    have : d k = (k + 1) * p - ((k + 1) + 2) := rfl
    rw [this]; exact not_dvd_pred_linear p (k + 1) 2 (by omega) (by omega) (by omega) (by omega)
  have hv_x : ∀ k ≤ 3, A k * x k = S k := by
    intro k hk
    have := hkp k hk
    have hv := voronoi_mod_p3 p (d k) hp (by omega) (hd_even k hk) (by dsimp only [d]; omega) (hd_cop_d1 k hk)
    have hcop_prod : Nat.Coprime (d k * (bernoulli (d k)).den) (p ^ 3) :=
      ((hd_cop_d k hk).mul_left (hd_cop_den k hk)).pow_right 3
    have hu : IsUnit (((d k * (bernoulli (d k)).den : ℕ) : ZMod (p ^ 3))) :=
      (ZMod.isUnit_iff_coprime _ _).2 hcop_prod
    have hmul_inv : ((d k * (bernoulli (d k)).den : ℕ) : ZMod (p ^ 3)) *
        (((d k * (bernoulli (d k)).den : ℕ) : ZMod (p ^ 3)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hu
    apply hu.mul_left_cancel
    dsimp only [A, x, S]
    calc ((d k * (bernoulli (d k)).den : ℕ) : ZMod (p ^ 3)) *
          ((((2 : ZMod (p ^ 3)) ^ (d k) - 1) *
            (((bernoulli (d k)).num : ZMod (p ^ 3)) *
              (((d k * (bernoulli (d k)).den : ℕ) : ZMod (p ^ 3)))⁻¹)))
        = (((2 : ZMod (p ^ 3)) ^ (d k) - 1) * ((bernoulli (d k)).num : ZMod (p ^ 3))) *
            (((d k * (bernoulli (d k)).den : ℕ) : ZMod (p ^ 3)) *
              (((d k * (bernoulli (d k)).den : ℕ) : ZMod (p ^ 3)))⁻¹) := by ring
      _ = (d k : ZMod (p ^ 3)) * ((bernoulli (d k)).den : ZMod (p ^ 3)) * S k := by
            rw [hmul_inv, mul_one, hv]
      _ = ((d k * (bernoulli (d k)).den : ℕ) : ZMod (p ^ 3)) * S k := by push_cast; ring
  -- Define q = 2^(p-1) - 1 in ZMod (p^3)
  set q : ZMod (p ^ 3) := (2 : ZMod (p ^ 3)) ^ (p - 1) - 1
  have hq_p : ZMod.castHom (show p ∣ p ^ 3 from ⟨p ^ 2, by ring⟩) (ZMod p) q = 0 := by
    simp only [q, map_sub, map_pow, map_ofNat, map_one]
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h2'); omega
    rw [ZMod.pow_card_sub_one_eq_one h2_ne, sub_self]
  have hq_p1 : ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 3)) (ZMod (p ^ 1)) q = 0 := by
    have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
    rw [← ZMod.natCast_zmod_val q, map_natCast, ZMod.natCast_eq_zero_iff] at hq_p
    rw [← ZMod.natCast_zmod_val q, map_natCast, ZMod.natCast_eq_zero_iff, pow_one]
    exact hq_p
  have hq2_p2 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) (q ^ 2) = 0 := by
    have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
    rw [← ZMod.natCast_zmod_val q, map_natCast, ZMod.natCast_eq_zero_iff] at hq_p
    rw [← ZMod.natCast_zmod_val q, ← Nat.cast_pow, map_natCast, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd hq_p 2
  have hq3 : q ^ 3 = 0 := pow_eq_zero_of_castHom_p p 3 hp (by decide) q hq_p
  have hd_step : ∀ k, d (k + 1) = d k + (p - 1) := by
    intro k
    dsimp only [d]
    have h1 : (k + 1 + 1) * p = (k + 1) * p + p := by ring
    have h2 : k + 3 ≤ (k + 1) * p := by nlinarith
    omega
  have hA_step : ∀ k, A (k + 1) - A k = (2 : ZMod (p ^ 3)) ^ (d k) * q := by
    intro k
    dsimp only [A, q]
    rw [hd_step k, pow_add]; ring
  have hA_diff2 : ∀ k, A (k + 2) - 2 * A (k + 1) + A k = (2 : ZMod (p ^ 3)) ^ (d k) * q ^ 2 := by
    intro k
    have h1 := hA_step k
    have h2 := hA_step (k + 1)
    have hpow : (2 : ZMod (p ^ 3)) ^ (d (k + 1)) = (2 : ZMod (p ^ 3)) ^ (d k) * (q + 1) := by
      rw [hd_step k, pow_add]; dsimp only [q]; ring
    linear_combination h2 - h1 + q * hpow
  have hA_diff3 : A 3 - 3 * A 2 + 3 * A 1 - A 0 = 0 := by
    have h1 := hA_diff2 0
    have h2 := hA_diff2 1
    have hpow : (2 : ZMod (p ^ 3)) ^ (d 1) = (2 : ZMod (p ^ 3)) ^ (d 0) * (q + 1) := by
      rw [hd_step 0, pow_add]; dsimp only [q]; ring
    linear_combination h2 - h1 + q ^ 2 * hpow + (2 : ZMod (p ^ 3)) ^ (d 0) * hq3
  have hA_unit : ∀ k ≤ 3, IsUnit (A k) := by
    intro k hk
    refine isUnit_of_castHom_ne_zero p 3 hp (by decide) (A k) ?_
    simp only [A, map_sub, map_pow, map_ofNat, map_one]
    intro h0
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h20
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h2'); omega
    have hpow : (2 : ZMod p) ^ (d k) = 1 := sub_eq_zero.mp h0
    have hexp_k : 2 + d k = (p - 1) * (k + 1) := by
      have := hkp k hk
      have hmul : (p - 1) * (k + 1) = (k + 1) * p - (k + 1) := by rw [Nat.sub_mul, one_mul, mul_comm]
      dsimp only [d]; omega
    have h4 : (2 : ZMod p) ^ 2 * (2 : ZMod p) ^ (d k) = 1 := by
      rw [← pow_add, hexp_k, pow_mul, ZMod.pow_card_sub_one_eq_one h2_ne, one_pow]
    rw [hpow, mul_one] at h4
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      have : (3 : ZMod p) = (2 : ZMod p) ^ 2 - 1 := by norm_num
      rw [Nat.cast_ofNat, this, h4, sub_self]
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h3)
    omega
  -- Finite differences of S_k mod p, p^2, p^3
  have hS_diff1_p1 : ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 3)) (ZMod (p ^ 1)) (S 1 - S 0) = 0 := by
    have h0 : ZMod.castHom (show p ∣ p ^ 3 from ⟨p ^ 2, by ring⟩) (ZMod p) (S 1 - S 0) = 0 := by
      simp only [S, map_sub, map_sum, map_pow, map_natCast, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hpr : ((r : ℕ) : ZMod p) = 0
      · rw [hpr, zero_pow (by dsimp only [d]; omega), zero_pow (by dsimp only [d]; omega), sub_self]
      · have hexp : d 1 - 1 = (d 0 - 1) + (p - 1) := by dsimp only [d]; omega
        rw [hexp, pow_add, ZMod.pow_card_sub_one_eq_one hpr, mul_one, sub_self]
    have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
    rw [← ZMod.natCast_zmod_val (S 1 - S 0), map_natCast, ZMod.natCast_eq_zero_iff] at h0
    rw [← ZMod.natCast_zmod_val (S 1 - S 0), map_natCast, ZMod.natCast_eq_zero_iff, pow_one]
    exact h0
  have hS_diff2_p2 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) (S 2 - 2 * S 1 + S 0) = 0 := by
    simp only [S, map_add, map_sub, map_mul, map_ofNat, map_sum, map_pow, map_natCast]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hpr : p ∣ r
    · obtain ⟨t, rfl⟩ := hpr
      have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      have hpow0 : ∀ e : ℕ, 2 ≤ e → ((p * t : ℕ) : ZMod (p ^ 2)) ^ e = 0 := fun e he => by
        rw [Nat.cast_mul, mul_pow, show e = 2 + (e - 2) by omega, pow_add, hp2, zero_mul, zero_mul]
      rw [hpow0 (d 2 - 1) (by dsimp only [d]; omega),
          hpow0 (d 1 - 1) (by dsimp only [d]; omega),
          hpow0 (d 0 - 1) (by dsimp only [d]; omega)]
      ring
    · have hr_ne : ((r : ℕ) : ZMod p) ≠ 0 := fun h0 => hpr ((ZMod.natCast_eq_zero_iff r p).mp h0)
      set u : ZMod (p ^ 2) := ((r : ℕ) : ZMod (p ^ 2)) ^ (p - 1) - 1
      have hu_p : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) u = 0 := by
        simp only [u, map_sub, map_pow, map_natCast, map_one, ZMod.pow_card_sub_one_eq_one hr_ne, sub_self]
      have hu2 : u ^ 2 = 0 := pow_eq_zero_of_castHom_p p 2 hp (by decide) u hu_p
      have h1 : ((r : ℕ) : ZMod (p ^ 2)) ^ (d 1 - 1) =
          ((r : ℕ) : ZMod (p ^ 2)) ^ (d 0 - 1) * (u + 1) := by
        rw [show d 1 - 1 = (d 0 - 1) + (p - 1) by dsimp only [d]; omega, pow_add]
        dsimp only [u]; ring
      have h2 : ((r : ℕ) : ZMod (p ^ 2)) ^ (d 2 - 1) =
          ((r : ℕ) : ZMod (p ^ 2)) ^ (d 0 - 1) * (u + 1) ^ 2 := by
        rw [show d 2 - 1 = (d 0 - 1) + (p - 1) * 2 by dsimp only [d]; omega, pow_add, pow_mul]
        dsimp only [u]; ring
      rw [h1, h2]
      linear_combination ((r : ℕ) : ZMod (p ^ 2)) ^ (d 0 - 1) * hu2
  have hS_diff3 : S 3 - 3 * S 2 + 3 * S 1 - S 0 = 0 := by
    dsimp only [S]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hpr : p ∣ r
    · obtain ⟨t, rfl⟩ := hpr
      have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      have hpow0 : ∀ e : ℕ, 3 ≤ e → ((p * t : ℕ) : ZMod (p ^ 3)) ^ e = 0 := fun e he => by
        rw [Nat.cast_mul, mul_pow, show e = 3 + (e - 3) by omega, pow_add, hp3, zero_mul, zero_mul]
      rw [hpow0 (d 3 - 1) (by dsimp only [d]; omega),
          hpow0 (d 2 - 1) (by dsimp only [d]; omega),
          hpow0 (d 1 - 1) (by dsimp only [d]; omega),
          hpow0 (d 0 - 1) (by dsimp only [d]; omega)]
      ring
    · have hr_ne : ((r : ℕ) : ZMod p) ≠ 0 := fun h0 => hpr ((ZMod.natCast_eq_zero_iff r p).mp h0)
      set u : ZMod (p ^ 3) := ((r : ℕ) : ZMod (p ^ 3)) ^ (p - 1) - 1
      have hu_p : ZMod.castHom (show p ∣ p ^ 3 from ⟨p ^ 2, by ring⟩) (ZMod p) u = 0 := by
        simp only [u, map_sub, map_pow, map_natCast, map_one, ZMod.pow_card_sub_one_eq_one hr_ne, sub_self]
      have hu3 : u ^ 3 = 0 := pow_eq_zero_of_castHom_p p 3 hp (by decide) u hu_p
      have h1 : ((r : ℕ) : ZMod (p ^ 3)) ^ (d 1 - 1) =
          ((r : ℕ) : ZMod (p ^ 3)) ^ (d 0 - 1) * (u + 1) := by
        rw [show d 1 - 1 = (d 0 - 1) + (p - 1) by dsimp only [d]; omega, pow_add]
        dsimp only [u]; ring
      have h2 : ((r : ℕ) : ZMod (p ^ 3)) ^ (d 2 - 1) =
          ((r : ℕ) : ZMod (p ^ 3)) ^ (d 0 - 1) * (u + 1) ^ 2 := by
        rw [show d 2 - 1 = (d 0 - 1) + (p - 1) * 2 by dsimp only [d]; omega, pow_add, pow_mul]
        dsimp only [u]; ring
      have h3 : ((r : ℕ) : ZMod (p ^ 3)) ^ (d 3 - 1) =
          ((r : ℕ) : ZMod (p ^ 3)) ^ (d 0 - 1) * (u + 1) ^ 3 := by
        rw [show d 3 - 1 = (d 0 - 1) + (p - 1) * 3 by dsimp only [d]; omega, pow_add, pow_mul]
        dsimp only [u]; ring
      rw [h1, h2, h3]
      linear_combination ((r : ℕ) : ZMod (p ^ 3)) ^ (d 0 - 1) * hu3
  -- Cascade differences from S to x via discrete Leibniz
  have hx1_p1 : ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 3)) (ZMod (p ^ 1)) (x 1 - x 0) = 0 := by
    have hleib : A 1 * (x 1 - x 0) = (S 1 - S 0) - (A 1 - A 0) * x 0 := by
      linear_combination hv_x 1 (by decide) - hv_x 0 (by decide)
    have hc := congrArg (ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 3)) (ZMod (p ^ 1))) hleib
    simp only [map_mul, map_sub, hS_diff1_p1, hA_step 0, hq_p1, mul_zero, zero_mul, sub_zero] at hc
    rw [← map_sub] at hc
    have hu1 : IsUnit (ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 3)) (ZMod (p ^ 1)) (A 1)) :=
      (hA_unit 1 (by decide)).map (ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 3)) (ZMod (p ^ 1)))
    exact hu1.mul_left_cancel (hc.trans (mul_zero _).symm)
  have hx2_p2 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) (x 2 - 2 * x 1 + x 0) = 0 := by
    have hleib : A 2 * (x 2 - 2 * x 1 + x 0) =
        (S 2 - 2 * S 1 + S 0) - 2 * (A 2 - A 1) * (x 1 - x 0) - (A 2 - 2 * A 1 + A 0) * x 0 := by
      linear_combination hv_x 2 (by decide) - 2 * hv_x 1 (by decide) + hv_x 0 (by decide)
    have hmid : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) ((A 2 - A 1) * (x 1 - x 0)) = 0 := by
      rw [hA_step 1, mul_assoc]
      have hqx : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) (q * (x 1 - x 0)) = 0 := by
        have hq_21 : ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1))
            (ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) q) = 0 := by
          rw [← RingHom.comp_apply, ZMod.castHom_comp]; exact hq_p1
        have hx_21 : ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1))
            (ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) (x 1 - x 0)) = 0 := by
          rw [← RingHom.comp_apply, ZMod.castHom_comp]; exact hx1_p1
        rw [map_mul]
        exact prod_eq_zero_of_castHom p 1 1 2 hp rfl _ _ hq_21 hx_21
      rw [map_mul, hqx, mul_zero]
    have htail : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) ((A 2 - 2 * A 1 + A 0) * x 0) = 0 := by
      rw [hA_diff2 0, map_mul, map_mul, hq2_p2, mul_zero, zero_mul]
    have hc := congrArg (ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2))) hleib
    have hmid2 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) (2 * (A 2 - A 1) * (x 1 - x 0)) = 0 := by
      rw [mul_assoc, map_mul, hmid, mul_zero]
    simp only [map_sub, hS_diff2_p2, hmid2, htail, sub_zero] at hc
    rw [map_mul] at hc
    have hu2 : IsUnit (ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) (A 2)) :=
      (hA_unit 2 (by decide)).map (ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)))
    exact hu2.mul_left_cancel (hc.trans (mul_zero _).symm)
  have hleib3 : A 3 * (x 3 - 3 * x 2 + 3 * x 1 - x 0) =
      (S 3 - 3 * S 2 + 3 * S 1 - S 0) -
        3 * (A 3 - A 2) * (x 2 - 2 * x 1 + x 0) -
        3 * (A 3 - 2 * A 2 + A 1) * (x 1 - x 0) -
        (A 3 - 3 * A 2 + 3 * A 1 - A 0) * x 0 := by
    linear_combination hv_x 3 (by decide) - 3 * hv_x 2 (by decide) + 3 * hv_x 1 (by decide) - hv_x 0 (by decide)
  have ht1 : (A 3 - A 2) * (x 2 - 2 * x 1 + x 0) = 0 := by
    rw [hA_step 2, mul_assoc]
    have := prod_eq_zero_of_castHom p 1 2 3 hp rfl q (x 2 - 2 * x 1 + x 0) hq_p1 hx2_p2
    rw [this, mul_zero]
  have ht2 : (A 3 - 2 * A 2 + A 1) * (x 1 - x 0) = 0 := by
    rw [hA_diff2 1, mul_assoc]
    have := prod_eq_zero_of_castHom p 2 1 3 hp rfl (q ^ 2) (x 1 - x 0) hq2_p2 hx1_p1
    rw [this, mul_zero]
  have hfinal : A 3 * (x 3 - 3 * x 2 + 3 * x 1 - x 0) = 0 := by
    linear_combination hleib3 + hS_diff3 - 3 * ht1 - 3 * ht2 - x 0 * hA_diff3
  exact (hA_unit 3 (by decide)).mul_left_cancel (hfinal.trans (mul_zero _).symm)

end OeisA246133R2H2

theorem OMA.solution :
    OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R2.H2 := by
  open Finset OeisA246133R2H2 in
  intro p hp hp11 hhyp
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  let d : ℕ → ℕ := fun k => (k + 1) * p - (k + 3)
  let e : ℕ → ℕ := fun k => (k + 1) * p - (k + 5)
  have hkp : ∀ k ≤ 3, k + 10 ≤ (k + 1) * p := fun k hk => by nlinarith
  have hd_even : ∀ k ≤ 3, Even (d k) := by
    intro k hk; obtain ⟨m, hm⟩ := hodd_p; refine ⟨(k + 1) * m - 1, ?_⟩
    have hmul_m : 2 ≤ (k + 1) * m := by nlinarith
    have hmul_p : (k + 1) * p = 2 * ((k + 1) * m) + (k + 1) := by rw [hm]; ring
    dsimp only [d]; omega
  have he_even : ∀ k ≤ 3, Even (e k) := by
    intro k hk; obtain ⟨m, hm⟩ := hodd_p; refine ⟨(k + 1) * m - 2, ?_⟩
    have hmul_m : 2 ≤ (k + 1) * m := by nlinarith
    have hmul_p : (k + 1) * p = 2 * ((k + 1) * m) + (k + 1) := by rw [hm]; ring
    dsimp only [e]; omega
  have hd_cop_d1 : ∀ k ≤ 3, Nat.Coprime (d k + 1) p := by
    intro k hk; have := hkp k hk
    have : d k + 1 = (k + 1) * p - (k + 2) := by dsimp only [d]; omega
    rw [this]; exact coprime_linear_sub p (k + 1) (k + 2) hp (by omega) (by omega) (by omega)
  have he_cop_e1 : ∀ k ≤ 3, Nat.Coprime (e k + 1) p := by
    intro k hk; have := hkp k hk
    have : e k + 1 = (k + 1) * p - (k + 4) := by dsimp only [e]; omega
    rw [this]; exact coprime_linear_sub p (k + 1) (k + 4) hp (by omega) (by omega) (by omega)
  have hd_cop_den : ∀ k ≤ 3, Nat.Coprime (bernoulli (d k)).den p := by
    intro k hk; have := hkp k hk
    refine coprime_bernoulli_den_of_not_dvd p hp (d k) (hd_even k hk) ?_
    have : d k = (k + 1) * p - ((k + 1) + 2) := rfl
    rw [this]; exact not_dvd_pred_linear p (k + 1) 2 (by omega) (by omega) (by omega) (by omega)
  have he_cop_den : ∀ k ≤ 3, Nat.Coprime (bernoulli (e k)).den p := by
    intro k hk; have := hkp k hk
    refine coprime_bernoulli_den_of_not_dvd p hp (e k) (he_even k hk) ?_
    have : e k = (k + 1) * p - ((k + 1) + 4) := rfl
    rw [this]; exact not_dvd_pred_linear p (k + 1) 4 (by omega) (by omega) (by omega) (by omega)
  have hd_cop_d : ∀ k ≤ 3, Nat.Coprime (d k) p := by
    intro k hk; have := hkp k hk
    exact coprime_linear_sub p (k + 1) (k + 3) hp (by omega) (by omega) (by omega)
  -- Express ∑ k^(d k) in ZMod (p^4) via 2-term Faulhaber
  let B4 : ℕ → ZMod (p ^ 4) := fun n =>
    ((bernoulli n).num : ZMod (p ^ 4)) * (((bernoulli n).den : ZMod (p ^ 4)))⁻¹
  let B3 : ℕ → ZMod (p ^ 3) := fun n =>
    ((bernoulli n).num : ZMod (p ^ 3)) * (((bernoulli n).den : ZMod (p ^ 3)))⁻¹
  have hsum_d : ∀ k ≤ 3,
      (6 : ZMod (p ^ 4)) * ∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (d k) =
        (6 : ZMod (p ^ 4)) * (p : ZMod (p ^ 4)) * B4 (d k) +
          (d k : ZMod (p ^ 4)) * ((d k - 1 : ℕ) : ZMod (p ^ 4)) * (p : ZMod (p ^ 4)) ^ 3 * B4 (e k) := by
    intro k hk; have := hkp k hk
    have hde : d k - 2 = e k := by dsimp only [d, e]; omega
    have hf := faulhaber_even_2term_mod_p4 p (d k) hp (by omega) (hd_even k hk) (by dsimp only [d]; omega) (hd_cop_d1 k hk)
    rw [hde] at hf
    have hu1 : IsUnit (((bernoulli (d k)).den : ZMod (p ^ 4))) :=
      (ZMod.isUnit_iff_coprime _ _).2 ((hd_cop_den k hk).pow_right 4)
    have hu2 : IsUnit (((bernoulli (e k)).den : ZMod (p ^ 4))) :=
      (ZMod.isUnit_iff_coprime _ _).2 ((he_cop_den k hk).pow_right 4)
    have hinv1 := ZMod.mul_inv_of_unit _ hu1
    have hinv2 := ZMod.mul_inv_of_unit _ hu2
    apply (hu1.mul hu2).mul_left_cancel
    dsimp only [B4]
    calc (((bernoulli (d k)).den : ZMod (p ^ 4)) * ((bernoulli (e k)).den : ZMod (p ^ 4))) *
            ((6 : ZMod (p ^ 4)) * ∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (d k))
        = (6 : ZMod (p ^ 4)) * ((bernoulli (d k)).den : ZMod (p ^ 4)) *
            ((bernoulli (e k)).den : ZMod (p ^ 4)) *
            ∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (d k) := by ring
      _ = (6 : ZMod (p ^ 4)) * (p : ZMod (p ^ 4)) * ((bernoulli (d k)).num : ZMod (p ^ 4)) *
            ((bernoulli (e k)).den : ZMod (p ^ 4)) +
          (d k : ZMod (p ^ 4)) * ((d k - 1 : ℕ) : ZMod (p ^ 4)) * (p : ZMod (p ^ 4)) ^ 3 *
            ((bernoulli (e k)).num : ZMod (p ^ 4)) * ((bernoulli (d k)).den : ZMod (p ^ 4)) := hf
      _ = (((bernoulli (d k)).den : ZMod (p ^ 4)) * ((bernoulli (e k)).den : ZMod (p ^ 4))) *
            ((6 : ZMod (p ^ 4)) * (p : ZMod (p ^ 4)) *
                (((bernoulli (d k)).num : ZMod (p ^ 4)) * (((bernoulli (d k)).den : ZMod (p ^ 4)))⁻¹) +
              (d k : ZMod (p ^ 4)) * ((d k - 1 : ℕ) : ZMod (p ^ 4)) * (p : ZMod (p ^ 4)) ^ 3 *
                (((bernoulli (e k)).num : ZMod (p ^ 4)) * (((bernoulli (e k)).den : ZMod (p ^ 4)))⁻¹)) := by
          linear_combination
            -((6 : ZMod (p ^ 4)) * (p : ZMod (p ^ 4)) * ((bernoulli (d k)).num : ZMod (p ^ 4)) *
                ((bernoulli (e k)).den : ZMod (p ^ 4))) * hinv1 -
            ((d k : ZMod (p ^ 4)) * ((d k - 1 : ℕ) : ZMod (p ^ 4)) * (p : ZMod (p ^ 4)) ^ 3 *
                ((bernoulli (e k)).num : ZMod (p ^ 4)) * ((bernoulli (d k)).den : ZMod (p ^ 4))) * hinv2
  -- Express p^2 * ∑ k^(e k) in ZMod (p^4) via mod-p^2 Faulhaber
  have hsum_e : ∀ k ≤ 1,
      (p : ZMod (p ^ 4)) ^ 2 * ∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (e k) =
        (p : ZMod (p ^ 4)) ^ 3 * B4 (e k) := by
    intro k hk; have := hkp k (by omega)
    have hf := faulhaber_even_mod_p2 p (e k) hp (by omega) (he_even k (by omega)) (by dsimp only [e]; omega) (he_cop_e1 k (by omega))
    have hu : IsUnit (((bernoulli (e k)).den : ZMod (p ^ 4))) :=
      (ZMod.isUnit_iff_coprime _ _).2 ((he_cop_den k (by omega)).pow_right 4)
    have hinv := ZMod.mul_inv_of_unit _ hu
    have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 4)) (ZMod (p ^ 2))
        (((bernoulli (e k)).den : ZMod (p ^ 4)) * ∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (e k) -
          (p : ZMod (p ^ 4)) * ((bernoulli (e k)).num : ZMod (p ^ 4))) = 0 := by
      simp only [map_sub, map_mul, map_sum, map_pow, map_natCast, map_intCast]
      exact sub_eq_zero.mpr hf
    have hp2_mul := (mul_pow_eq_zero_iff p 2 2 4 hp rfl _).mpr hcast
    apply hu.mul_left_cancel
    dsimp only [B4]
    linear_combination hp2_mul - (p : ZMod (p ^ 4)) ^ 3 * ((bernoulli (e k)).num : ZMod (p ^ 4)) * hinv
  -- Substitute into 6 * hhyp in ZMod (p^4) and divide by p into ZMod (p^3)
  have hhyp_split :
      2 * (4 * (∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (d 0)) -
           6 * (∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (d 1)) +
           4 * (∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (d 2)) -
           (∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (d 3))) +
      (p : ZMod (p ^ 4)) ^ 2 *
        (2 * (∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (e 0)) -
         (∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (e 1))) = 0 := by
    have hs1 : ∑ j ∈ Ico 1 p,
        (4 * (j : ZMod (p ^ 4)) ^ (p - 3) - 6 * (j : ZMod (p ^ 4)) ^ (2 * p - 4) +
          4 * (j : ZMod (p ^ 4)) ^ (3 * p - 5) - (j : ZMod (p ^ 4)) ^ (4 * p - 6)) =
        4 * (∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (d 0)) -
        6 * (∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (d 1)) +
        4 * (∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (d 2)) -
        (∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (d 3)) := by
      simp only [d, Nat.zero_add, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs2 : ∑ j ∈ Ico 1 p,
        (2 * (j : ZMod (p ^ 4)) ^ (p - 5) - (j : ZMod (p ^ 4)) ^ (2 * p - 6)) =
        2 * (∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (e 0)) -
        (∑ j ∈ Ico 1 p, ((j : ℕ) : ZMod (p ^ 4)) ^ (e 1)) := by
      simp only [e, Nat.zero_add, one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hs1, ← hs2]
    exact hhyp
  have hp4_eq : (p : ZMod (p ^ 4)) ^ 1 *
      (12 * (4 * B4 (d 0) - 6 * B4 (d 1) + 4 * B4 (d 2) - B4 (d 3)) +
       (p : ZMod (p ^ 4)) ^ 2 *
         (2 * (4 * (d 0 : ZMod (p ^ 4)) * ((d 0 - 1 : ℕ) : ZMod (p ^ 4)) * B4 (e 0) -
               6 * (d 1 : ZMod (p ^ 4)) * ((d 1 - 1 : ℕ) : ZMod (p ^ 4)) * B4 (e 1) +
               4 * (d 2 : ZMod (p ^ 4)) * ((d 2 - 1 : ℕ) : ZMod (p ^ 4)) * B4 (e 2) -
               (d 3 : ZMod (p ^ 4)) * ((d 3 - 1 : ℕ) : ZMod (p ^ 4)) * B4 (e 3)) +
          6 * (2 * B4 (e 0) - B4 (e 1)))) = 0 := by
    have hd0 := hsum_d 0 (by decide)
    have hd1 := hsum_d 1 (by decide)
    have hd2 := hsum_d 2 (by decide)
    have hd3 := hsum_d 3 (by decide)
    have he0 := hsum_e 0 (by decide)
    have he1 := hsum_e 1 (by decide)
    linear_combination 6 * hhyp_split - 8 * hd0 + 12 * hd1 - 8 * hd2 + 2 * hd3 - 12 * he0 + 6 * he1
  have hcast3 := (mul_pow_eq_zero_iff p 1 3 4 hp rfl _).mp hp4_eq
  -- Map B4 to B3 under castHom (p^4 -> p^3)
  have hB4_cast : ∀ n, Nat.Coprime (bernoulli n).den p →
      ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 4)) (ZMod (p ^ 3)) (B4 n) = B3 n := by
    intro n hcop
    dsimp only [B4, B3]
    rw [map_mul, map_intCast]
    congr 1
    have hu4 : IsUnit (((bernoulli n).den : ZMod (p ^ 4))) :=
      (ZMod.isUnit_iff_coprime _ _).2 (hcop.pow_right 4)
    have hu3 : IsUnit (((bernoulli n).den : ZMod (p ^ 3))) :=
      (ZMod.isUnit_iff_coprime _ _).2 (hcop.pow_right 3)
    have h4 := congrArg (ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 4)) (ZMod (p ^ 3)))
      (ZMod.mul_inv_of_unit _ hu4)
    rw [map_mul, map_natCast, map_one] at h4
    have h3 := ZMod.mul_inv_of_unit _ hu3
    exact hu3.mul_left_cancel (h4.trans h3.symm)
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat,
    hB4_cast (d 0) (hd_cop_den 0 (by decide)),
    hB4_cast (d 1) (hd_cop_den 1 (by decide)),
    hB4_cast (d 2) (hd_cop_den 2 (by decide)),
    hB4_cast (d 3) (hd_cop_den 3 (by decide)),
    hB4_cast (e 0) (he_cop_den 0 (by decide)),
    hB4_cast (e 1) (he_cop_den 1 (by decide)),
    hB4_cast (e 2) (he_cop_den 2 (by decide)),
    hB4_cast (e 3) (he_cop_den 3 (by decide))] at hcast3
  -- Relate B3 (e k) to B3 (e 0) modulo p, lifted by p^2 into ZMod (p^3)
  have hp2_ek : ∀ k ≤ 3,
      (p : ZMod (p ^ 3)) ^ 2 * (5 * B3 (e k)) =
        (p : ZMod (p ^ 3)) ^ 2 * (((k + 5 : ℕ) : ZMod (p ^ 3)) * B3 (e 0)) := by
    intro k hk
    suffices h0 : (p : ZMod (p ^ 3)) ^ 2 *
        (5 * B3 (e k) - ((k + 5 : ℕ) : ZMod (p ^ 3)) * B3 (e 0)) = 0 by
      linear_combination h0
    rw [mul_pow_eq_zero_iff p 2 1 3 hp rfl]
    have hmodp : ZMod.castHom (show p ∣ p ^ 3 from ⟨p ^ 2, by ring⟩) (ZMod p)
        (5 * B3 (e k) - ((k + 5 : ℕ) : ZMod (p ^ 3)) * B3 (e 0)) = 0 := by
      have hB3_p : ∀ j ≤ 3,
          ZMod.castHom (show p ∣ p ^ 3 from ⟨p ^ 2, by ring⟩) (ZMod p) (B3 (e j)) =
            ((bernoulli (e j)).num : ZMod p) * (((bernoulli (e j)).den : ZMod p))⁻¹ := by
        intro j hj
        dsimp only [B3]
        rw [map_mul, map_intCast]
        congr 1
        have hu3 : IsUnit (((bernoulli (e j)).den : ZMod (p ^ 3))) :=
          (ZMod.isUnit_iff_coprime _ _).2 ((he_cop_den j hj).pow_right 3)
        have hup : IsUnit (((bernoulli (e j)).den : ZMod p)) :=
          (ZMod.isUnit_iff_coprime _ _).2 (he_cop_den j hj)
        have h3 := congrArg (ZMod.castHom (show p ∣ p ^ 3 from ⟨p ^ 2, by ring⟩) (ZMod p))
          (ZMod.mul_inv_of_unit _ hu3)
        rw [map_mul, map_natCast, map_one] at h3
        exact hup.mul_left_cancel (h3.trans (ZMod.mul_inv_of_unit _ hup).symm)
      simp only [map_sub, map_mul, map_natCast, map_ofNat, hB3_p k hk, hB3_p 0 (by decide)]
      have hkum := kummer_p5_mod_p p k hp hp11 hk
      have he0_p : ((e 0 : ℕ) : ZMod p) = -5 := by
        have h : e 0 + 5 = p := by dsimp only [e]; omega
        have hc := congrArg (Nat.cast : ℕ → ZMod p) h
        push_cast at hc
        rw [ZMod.natCast_self] at hc
        linear_combination hc
      have hek_p : ((e k : ℕ) : ZMod p) = -((k + 5 : ℕ) : ZMod p) := by
        have := hkp k hk
        have h : e k + (k + 5) = (k + 1) * p := by dsimp only [e]; omega
        have hc := congrArg (Nat.cast : ℕ → ZMod p) h
        push_cast at hc ⊢
        rw [ZMod.natCast_self, mul_zero] at hc
        linear_combination hc
      have he0_def : e 0 = p - 5 := by dsimp only [e]; omega
      rw [← he0_def] at hkum
      have hkum' : ((bernoulli (e k)).num : ZMod p) * (((bernoulli (e k)).den : ZMod p))⁻¹ * ((e 0 : ℕ) : ZMod p) =
          ((bernoulli (e 0)).num : ZMod p) * (((bernoulli (e 0)).den : ZMod p))⁻¹ * ((e k : ℕ) : ZMod p) := hkum
      rw [he0_p, hek_p] at hkum'
      linear_combination -hkum'
    have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
    set Y := 5 * B3 (e k) - ((k + 5 : ℕ) : ZMod (p ^ 3)) * B3 (e 0)
    rw [← ZMod.natCast_zmod_val Y, map_natCast, ZMod.natCast_eq_zero_iff] at hmodp
    rw [← ZMod.natCast_zmod_val Y, map_natCast, ZMod.natCast_eq_zero_iff, pow_one]
    exact hmodp
  -- Evaluate p^2 * (d k * (d k - 1)) mod p^3
  have hp2_dk : ∀ k ≤ 3,
      (p : ZMod (p ^ 3)) ^ 2 * ((d k : ZMod (p ^ 3)) * ((d k - 1 : ℕ) : ZMod (p ^ 3))) =
        (p : ZMod (p ^ 3)) ^ 2 * (((k + 3 : ℕ) : ZMod (p ^ 3)) * ((k + 4 : ℕ) : ZMod (p ^ 3))) := by
    intro k hk
    have hd_eq : (d k : ZMod (p ^ 3)) = ((k + 1 : ℕ) : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) - ((k + 3 : ℕ) : ZMod (p ^ 3)) := by
      have := hkp k hk
      have h : d k + (k + 3) = (k + 1) * p := by dsimp only [d]; omega
      have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) h
      push_cast at hc ⊢; linear_combination hc
    have hd1_eq : ((d k - 1 : ℕ) : ZMod (p ^ 3)) = ((k + 1 : ℕ) : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) - ((k + 4 : ℕ) : ZMod (p ^ 3)) := by
      have := hkp k hk
      have h : (d k - 1) + (k + 4) = (k + 1) * p := by dsimp only [d]; omega
      have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) h
      push_cast at hc ⊢; linear_combination hc
    have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hd_eq, hd1_eq]
    linear_combination (((k + 1 : ℕ) : ZMod (p ^ 3)) ^ 2 * (p : ZMod (p ^ 3)) -
      ((k + 1 : ℕ) : ZMod (p ^ 3)) * (((k + 3 : ℕ) : ZMod (p ^ 3)) + ((k + 4 : ℕ) : ZMod (p ^ 3)))) * hp3
  -- Relate B3 (d k) = d k * x k in ZMod (p^3)
  let x : ℕ → ZMod (p ^ 3) := fun k =>
    ((bernoulli (d k)).num : ZMod (p ^ 3)) * (((d k * (bernoulli (d k)).den : ℕ) : ZMod (p ^ 3)))⁻¹
  have hB3_x : ∀ k ≤ 3, B3 (d k) = (d k : ZMod (p ^ 3)) * x k := by
    intro k hk
    have hu_den : IsUnit (((bernoulli (d k)).den : ZMod (p ^ 3))) :=
      (ZMod.isUnit_iff_coprime _ _).2 ((hd_cop_den k hk).pow_right 3)
    have hu_d : IsUnit ((d k : ZMod (p ^ 3))) :=
      (ZMod.isUnit_iff_coprime _ _).2 ((hd_cop_d k hk).pow_right 3)
    have hu_prod : IsUnit (((d k * (bernoulli (d k)).den : ℕ) : ZMod (p ^ 3))) := by
      rw [Nat.cast_mul]; exact hu_d.mul hu_den
    have hinv_den := ZMod.mul_inv_of_unit _ hu_den
    have hinv_prod := ZMod.mul_inv_of_unit _ hu_prod
    apply hu_den.mul_left_cancel
    dsimp only [B3, x]
    have h1 : ((bernoulli (d k)).den : ZMod (p ^ 3)) *
        (((bernoulli (d k)).num : ZMod (p ^ 3)) * (((bernoulli (d k)).den : ZMod (p ^ 3)))⁻¹) =
        ((bernoulli (d k)).num : ZMod (p ^ 3)) := by
      linear_combination ((bernoulli (d k)).num : ZMod (p ^ 3)) * hinv_den
    have h2 : ((bernoulli (d k)).den : ZMod (p ^ 3)) *
        ((d k : ZMod (p ^ 3)) * (((bernoulli (d k)).num : ZMod (p ^ 3)) *
          (((d k * (bernoulli (d k)).den : ℕ) : ZMod (p ^ 3)))⁻¹)) =
        ((bernoulli (d k)).num : ZMod (p ^ 3)) := by
      have hcast_mul : ((d k * (bernoulli (d k)).den : ℕ) : ZMod (p ^ 3)) =
          (d k : ZMod (p ^ 3)) * ((bernoulli (d k)).den : ZMod (p ^ 3)) := Nat.cast_mul _ _
      rw [hcast_mul] at hinv_prod ⊢
      linear_combination ((bernoulli (d k)).num : ZMod (p ^ 3)) * hinv_prod
    exact h1.trans h2.symm
  -- Express d k as (k + 1) * p - (k + 3) in ZMod (p^3)
  have hd_val : ∀ k ≤ 3, (d k : ZMod (p ^ 3)) = ((k + 1 : ℕ) : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) - ((k + 3 : ℕ) : ZMod (p ^ 3)) := by
    intro k hk
    have hle : k + 3 ≤ (k + 1) * p := by nlinarith
    have h : d k + (k + 3) = (k + 1) * p := by dsimp only [d]; omega
    have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) h
    push_cast at hc ⊢; linear_combination hc
  have hkum3 : x 3 - 3 * x 2 + 3 * x 1 - x 0 = 0 := kummer3_mod_p3 p hp hp11
  -- Combine all identities in ZMod (p^3): 24 * (5 * (3 x0 - 3 x1 + x2) - 3 * p^2 * B3 (e 0)) = 0
  have h24 : (24 : ZMod (p ^ 3)) *
      (5 * (3 * x 0 - 3 * x 1 + x 2) - 3 * (p : ZMod (p ^ 3)) ^ 2 * B3 (e 0)) = 0 := by
    have hb0 := hB3_x 0 (by decide)
    have hb1 := hB3_x 1 (by decide)
    have hb2 := hB3_x 2 (by decide)
    have hb3 := hB3_x 3 (by decide)
    have hd0 := hd_val 0 (by decide)
    have hd1 := hd_val 1 (by decide)
    have hd2 := hd_val 2 (by decide)
    have hd3 := hd_val 3 (by decide)
    have hdk0 := hp2_dk 0 (by decide)
    have hdk1 := hp2_dk 1 (by decide)
    have hdk2 := hp2_dk 2 (by decide)
    have hdk3 := hp2_dk 3 (by decide)
    have hek0 := hp2_ek 0 (by decide)
    have hek1 := hp2_ek 1 (by decide)
    have hek2 := hp2_ek 2 (by decide)
    have hek3 := hp2_ek 3 (by decide)
    have hcomb_B : 4 * B3 (d 0) - 6 * B3 (d 1) + 4 * B3 (d 2) - B3 (d 3) =
        -2 * (3 * x 0 - 3 * x 1 + x 2) := by
      rw [hb0, hb1, hb2, hb3, hd0, hd1, hd2, hd3]
      push_cast
      linear_combination -(4 * (p : ZMod (p ^ 3)) - 6) * hkum3
    have hcomb_p2 : (p : ZMod (p ^ 3)) ^ 2 *
        (5 * (2 * (4 * (d 0 : ZMod (p ^ 3)) * ((d 0 - 1 : ℕ) : ZMod (p ^ 3)) * B3 (e 0) -
                   6 * (d 1 : ZMod (p ^ 3)) * ((d 1 - 1 : ℕ) : ZMod (p ^ 3)) * B3 (e 1) +
                   4 * (d 2 : ZMod (p ^ 3)) * ((d 2 - 1 : ℕ) : ZMod (p ^ 3)) * B3 (e 2) -
                   (d 3 : ZMod (p ^ 3)) * ((d 3 - 1 : ℕ) : ZMod (p ^ 3)) * B3 (e 3)) +
              6 * (2 * B3 (e 0) - B3 (e 1)))) =
        72 * (p : ZMod (p ^ 3)) ^ 2 * B3 (e 0) := by
      push_cast at hdk0 hdk1 hdk2 hdk3 hek0 hek1 hek2 hek3
      linear_combination
        40 * B3 (e 0) * hdk0 - 60 * B3 (e 1) * hdk1 + 40 * B3 (e 2) * hdk2 - 10 * B3 (e 3) * hdk3 +
        108 * hek0 - 246 * hek1 + 240 * hek2 - 84 * hek3
    linear_combination -5 * hcast3 + 60 * hcomb_B + hcomb_p2
  have hu24 : IsUnit (24 : ZMod (p ^ 3)) := by
    have hcop24 : Nat.Coprime 24 p := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro hdvd
      have hle : p ≤ 24 := Nat.le_of_dvd (by decide) hdvd
      interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hdvd (by decide)
    exact (ZMod.isUnit_iff_coprime 24 (p ^ 3)).2 (hcop24.pow_right 3)
  have hgoal := sub_eq_zero.mp (hu24.mul_left_cancel (h24.trans (mul_zero _).symm))
  simpa only [x, B3, d, e, Nat.zero_add, one_mul, mul_assoc] using hgoal
