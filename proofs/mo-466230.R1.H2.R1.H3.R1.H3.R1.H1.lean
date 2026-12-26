import OMAReductions.R_mo_466230_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_466230_R1_H2_R1_H3_R1_H3_R1_H1

open Finset Real Complex
open scoped Classical

private noncomputable def aLocal (N p : ℕ) : ℝ :=
  if p = 2 then 1
  else if p = 3 then 2
  else if p ∣ N + 2 then (2 : ℝ) / ((p : ℝ) - 2)
  else if p ∣ N ∨ p ∣ N + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
  else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2

private noncomputable def A (N q : ℕ) : ℝ :=
  if Squarefree q then ∏ p ∈ q.primeFactors, aLocal N p else 0

private noncomputable def s4Fac (N : ℕ) (p : Nat.Primes) : ℝ :=
  if 5 ≤ (p : ℕ) then
    (1 - (({0, (p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card : ℝ) / (p : ℝ)) /
      (1 - 1 / (p : ℝ)) ^ 4
  else 1

private noncomputable def c2Fac (p : Nat.Primes) : ℝ :=
  if 3 ≤ (p : ℕ) then ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 else 1

private def twinSet (q : ℕ) : Finset ℕ :=
  (range q).filter (fun r => Nat.Coprime r q ∧ Nat.Coprime (r + 2) q)

private def copSet (q : ℕ) : Finset ℕ :=
  (range q).filter (fun b => Nat.Coprime b q)

private def phi2 (q : ℕ) : ℕ :=
  (twinSet q).card

private noncomputable def c2 (q b : ℕ) : ℂ :=
  ∑ r ∈ twinSet q,
    Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (q : ℂ))

private noncomputable def Z (N q : ℕ) : ℂ :=
  ∑ b ∈ copSet q,
    (c2 q b / (phi2 q : ℂ)) ^ 2 *
      Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (q : ℂ))

/-! Part 1: Euler product factorization -/

private lemma prime_ge_five_of_ne_two_three {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    5 ≤ p := by
  have hp2 := hp.two_le
  by_contra hlt
  have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases this with rfl | rfl | rfl
  · exact h2 rfl
  · exact h3 rfl
  · norm_num at hp

private lemma summable_inv_prime_sq :
    Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact h.comp_injective Subtype.val_injective

private lemma multipliable_c2Fac : Multipliable c2Fac := by
  have hsum : Summable (fun p : Nat.Primes => c2Fac p - 1) := by
    refine Summable.of_norm_bounded (g := fun p : Nat.Primes => (4 : ℝ) * ((1 : ℝ) / ((p : ℕ) : ℝ) ^ 2))
      (summable_inv_prime_sq.mul_left 4) ?_
    intro p
    unfold c2Fac
    split_ifs with hp3
    · have hp : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp3
      have hsub : ((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 2) / (((p : ℕ) : ℝ) - 1) ^ 2 - 1 =
          -(1 : ℝ) / (((p : ℕ) : ℝ) - 1) ^ 2 := by
        have hne : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hne]
        ring
      rw [hsub, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
        abs_of_pos (by nlinarith : (0 : ℝ) < (((p : ℕ) : ℝ) - 1) ^ 2)]
      have hden : ((p : ℕ) : ℝ) ^ 2 ≤ 4 * (((p : ℕ) : ℝ) - 1) ^ 2 := by nlinarith
      have hpos1 : (0 : ℝ) < (((p : ℕ) : ℝ) - 1) ^ 2 := by nlinarith
      have hpos2 : (0 : ℝ) < ((p : ℕ) : ℝ) ^ 2 := by positivity
      rw [mul_one_div, div_le_div_iff₀ hpos1 hpos2]
      linarith
    · simp only [sub_self, norm_zero]
      positivity
  have h1 := Real.multipliable_one_add_of_summable hsum
  convert h1 using 1
  ext p
  ring

private lemma multipliable_one_add_aLocal (N : ℕ) (hN6 : N % 6 = 4) :
    Multipliable (fun p : Nat.Primes => 1 + aLocal N (p : ℕ)) := by
  apply Real.multipliable_one_add_of_summable
  refine Summable.of_norm_bounded_eventually
    (g := fun p : Nat.Primes => (16 : ℝ) * ((1 : ℝ) / ((p : ℕ) : ℝ) ^ 2))
    (summable_inv_prime_sq.mul_left 16) ?_
  have hmem : {p : Nat.Primes | N + 4 < (p : ℕ)} ∈ Filter.cofinite := by
    rw [Filter.mem_cofinite]
    refine Set.Finite.subset ((Set.finite_Iic (N + 4)).preimage Subtype.val_injective.injOn) ?_
    intro p hp
    exact Nat.le_of_not_lt hp
  filter_upwards [hmem] with p hgt
  have hNpos : 4 ≤ N := by omega
  have hp5 : 5 ≤ (p : ℕ) := by omega
  have hp2 : (p : ℕ) ≠ 2 := by omega
  have hp3 : (p : ℕ) ≠ 3 := by omega
  have hnd2 : ¬ (p : ℕ) ∣ N + 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd0 : ¬ (p : ℕ) ∣ N := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd4 : ¬ (p : ℕ) ∣ N + 4 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hval : aLocal N (p : ℕ) = (-4 : ℝ) / (((p : ℕ) : ℝ) - 2) ^ 2 := by
    unfold aLocal
    simp [hp2, hp3, hnd2, hnd0, hnd4]
  rw [hval, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hpR : (5 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp5
  have hpos1 : (0 : ℝ) < (((p : ℕ) : ℝ) - 2) ^ 2 := by nlinarith
  have hpos2 : (0 : ℝ) < ((p : ℕ) : ℝ) ^ 2 := by positivity
  rw [abs_of_pos hpos1, mul_one_div, div_le_div_iff₀ hpos1 hpos2]
  nlinarith

private lemma not_dvd_of_dvd_add_two {p N : ℕ} (hp5 : 5 ≤ p) (h : p ∣ N + 2) :
    ¬ p ∣ N ∧ ¬ p ∣ N + 4 := by
  constructor
  · intro h0
    have h2 : p ∣ 2 := by
      have := Nat.dvd_sub h h0
      simpa using this
    exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)
  · intro h4
    have h2 : p ∣ 2 := by
      have := Nat.dvd_sub h4 h
      have hsub : N + 4 - (N + 2) = 2 := by omega
      rwa [hsub] at this
    exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)

private lemma not_dvd_add_four_of_dvd {p N : ℕ} (hp5 : 5 ≤ p) (h0 : p ∣ N) :
    ¬ p ∣ N + 4 := by
  intro h4
  have hd : p ∣ 4 := by
    have := Nat.dvd_sub h4 h0
    simpa using this
  exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)

private lemma card_four_residues (N p : ℕ) (hp5 : 5 ≤ p) :
    ({0, p - 2, N % p, (N + 2) % p} : Finset ℕ).card =
      if p ∣ N + 2 then 2
      else if p ∣ N ∨ p ∣ N + 4 then 3
      else 4 := by
  have hp0 : 0 < p := by omega
  split_ifs with hd2 hd04
  · rcases hd2 with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      rcases k with _ | k
      · omega
      · omega
    have hN2 : (N + 2) % p = 0 := by rw [hk]; exact Nat.mul_mod_right p k
    have hN : N % p = p - 2 := by
      have hN_eq : N = p * (k - 1) + (p - 2) := by
        have : p * k = p * (k - 1) + p := by
          cases k with
          | zero => omega
          | succ m => simp [Nat.mul_succ]
        omega
      rw [hN_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hN, hN2]
    have hset : ({0, p - 2, p - 2, 0} : Finset ℕ) = {0, p - 2} := by
      ext x; simp; tauto
    rw [hset, Finset.card_pair (by omega)]
  · rcases hd04 with hd0 | hd4
    · have hN : N % p = 0 := Nat.mod_eq_zero_of_dvd hd0
      have hN2 : (N + 2) % p = 2 := by
        rw [Nat.add_mod, hN, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hN, hN2]
      have hset : ({0, p - 2, 0, 2} : Finset ℕ) = {0, p - 2, 2} := by
        ext x; simp; tauto
      rw [hset, Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_pair (by omega)]
    · rcases hd4 with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        rcases k with _ | k
        · omega
        · omega
      have hpk : p * k = p * (k - 1) + p := by
        cases k with
        | zero => omega
        | succ m => simp [Nat.mul_succ]
      have hN : N % p = p - 4 := by
        have hN_eq : N = p * (k - 1) + (p - 4) := by omega
        rw [hN_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hN2 : (N + 2) % p = p - 2 := by
        have hN2_eq : N + 2 = p * (k - 1) + (p - 2) := by omega
        rw [hN2_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hN, hN2]
      have hset : ({0, p - 2, p - 4, p - 2} : Finset ℕ) = {0, p - 2, p - 4} := by
        ext x; simp; tauto
      rw [hset, Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_pair (by omega)]
  · push Not at hd04
    rcases hd04 with ⟨hnd0, hnd4⟩
    have h1 : N % p ≠ 0 := fun h => hnd0 (Nat.dvd_of_mod_eq_zero h)
    have h2 : (N + 2) % p ≠ 0 := fun h => hd2 (Nat.dvd_of_mod_eq_zero h)
    have h3 : N % p ≠ p - 2 := by
      intro h
      apply hd2
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, h]
      have : p - 2 + 2 % p = p := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [this, Nat.mod_self]
    have h4 : (N + 2) % p ≠ p - 2 := by
      intro h
      apply hnd4
      apply Nat.dvd_of_mod_eq_zero
      have hsplit : N + 4 = (N + 2) + 2 := by omega
      rw [hsplit, Nat.add_mod, h]
      have : p - 2 + 2 % p = p := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [this, Nat.mod_self]
    have h5 : N % p ≠ (N + 2) % p := by
      intro h
      have hlt1 : N % p < p := Nat.mod_lt N hp0
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < p)] at h
      by_cases hsum : N % p + 2 < p
      · rw [Nat.mod_eq_of_lt hsum] at h; omega
      · have hsub : (N % p + 2) % p = N % p + 2 - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h; omega
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_pair h5]

private lemma euler_factor_eq (N : ℕ) (p : Nat.Primes) :
    (if (p : ℕ) = 2 then (1 / 2 : ℝ) else if (p : ℕ) = 3 then (16 / 27 : ℝ) else 1) *
      ((c2Fac p * c2Fac p) * (1 + aLocal N (p : ℕ))) = s4Fac N p := by
  by_cases h2 : (p : ℕ) = 2
  · simp [c2Fac, aLocal, s4Fac, h2]
    norm_num
  · by_cases h3 : (p : ℕ) = 3
    · simp [c2Fac, aLocal, s4Fac, h3]
      norm_num
    · have hp5 : 5 ≤ (p : ℕ) := prime_ge_five_of_ne_two_three p.prop h2 h3
      have hp3 : 3 ≤ (p : ℕ) := by omega
      have hcard := card_four_residues N (p : ℕ) hp5
      have hpR : (5 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp5
      have hp_ne : ((p : ℕ) : ℝ) ≠ 0 := by linarith
      have hp1_ne : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
      have hp2_ne : ((p : ℕ) : ℝ) - 2 ≠ 0 := by linarith
      have h1div_ne : (1 : ℝ) - 1 / ((p : ℕ) : ℝ) ≠ 0 := by
        rw [show (1 : ℝ) - 1 / ((p : ℕ) : ℝ) = (((p : ℕ) : ℝ) - 1) / ((p : ℕ) : ℝ) by
          field_simp [hp_ne]]
        exact div_ne_zero hp1_ne hp_ne
      simp only [h2, h3, ↓reduceIte, one_mul, c2Fac, hp3, s4Fac, hp5, aLocal, hcard]
      split_ifs with hd2 hd04
      · push_cast
        field_simp [hp_ne, hp1_ne, hp2_ne, h1div_ne]
        ring
      · push_cast
        field_simp [hp_ne, hp1_ne, hp2_ne, h1div_ne]
        ring
      · push_cast
        field_simp [hp_ne, hp1_ne, hp2_ne, h1div_ne]
        ring

private lemma euler_product_eq (N : ℕ) (hN6 : N % 6 = 4) :
    (27 / 2 : ℝ) * (∏' p : Nat.Primes, s4Fac N p) =
      (2 * (∏' p : Nat.Primes, c2Fac p)) ^ 2 *
        (∏' p : Nat.Primes, (1 + aLocal N (p : ℕ))) := by
  let corrInv : Nat.Primes → ℝ := fun p =>
    if (p : ℕ) = 2 then (1 / 2 : ℝ) else if (p : ℕ) = 3 then (16 / 27 : ℝ) else 1
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  have hp23 : p2 ≠ p3 := by
    intro h
    have := congrArg Subtype.val h
    norm_num [p2, p3] at this
  have hsupp : Function.mulSupport corrInv ⊆ ({p2, p3} : Finset Nat.Primes) := by
    intro p hp
    simp only [Function.mem_mulSupport, corrInv] at hp
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    by_cases h2 : (p : ℕ) = 2
    · exact Or.inl (Subtype.ext h2)
    · by_cases h3 : (p : ℕ) = 3
      · exact Or.inr (Subtype.ext h3)
      · exfalso; apply hp; simp [h2, h3]
  have hcorr_mult : Multipliable corrInv := by
    apply multipliable_of_ne_finset_one (s := ({p2, p3} : Finset Nat.Primes))
    intro p hp
    by_contra hne
    exact hp (hsupp hne)
  have hcorr_val : (∏' p : Nat.Primes, corrInv p) = (8 / 27 : ℝ) := by
    rw [tprod_eq_prod' hsupp, Finset.prod_pair hp23]
    norm_num [corrInv, p2, p3]
  have hC2 := multipliable_c2Fac
  have hF := multipliable_one_add_aLocal N hN6
  have hprod_has : HasProd
      (fun p : Nat.Primes => corrInv p * ((c2Fac p * c2Fac p) * (1 + aLocal N (p : ℕ))))
      ((∏' p : Nat.Primes, corrInv p) *
        (((∏' p : Nat.Primes, c2Fac p) * (∏' p : Nat.Primes, c2Fac p)) *
          (∏' p : Nat.Primes, (1 + aLocal N (p : ℕ))))) :=
    hcorr_mult.hasProd.mul ((hC2.hasProd.mul hC2.hasProd).mul hF.hasProd)
  have htprod : (∏' p : Nat.Primes, s4Fac N p) =
      (8 / 27 : ℝ) * (((∏' p : Nat.Primes, c2Fac p) * (∏' p : Nat.Primes, c2Fac p)) *
        (∏' p : Nat.Primes, (1 + aLocal N (p : ℕ)))) := by
    have heq : (fun p : Nat.Primes =>
        corrInv p * ((c2Fac p * c2Fac p) * (1 + aLocal N (p : ℕ)))) = s4Fac N := by
      ext p
      exact euler_factor_eq N p
    rw [← heq, hprod_has.tprod_eq, hcorr_val]
  rw [htprod]
  ring

/-! Part 2: Exact local Ramanujan-type sum evaluation -/

private lemma exp_two_pi_I_div_eq_of_dvd {q : ℕ} (hq : q ≠ 0) {a b : ℤ} (h : (q : ℤ) ∣ a - b) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (q : ℂ)) := by
  rcases h with ⟨t, ht⟩
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have ha : (a : ℂ) = (b : ℂ) + (q : ℂ) * (t : ℂ) := by
    have : a = b + (q : ℤ) * t := by omega
    exact_mod_cast this
  rw [ha]
  have harg : 2 * ↑Real.pi * Complex.I * ((b : ℂ) + (q : ℂ) * (t : ℂ)) / (q : ℂ) =
      2 * ↑Real.pi * Complex.I * (b : ℂ) / (q : ℂ) + (t : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    field_simp [hqC]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_sum_range (q : ℕ) (hq : 0 < q) (k : ℤ) :
    (∑ r ∈ range q, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (q : ℂ))) =
      if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  split_ifs with hdvd
  · rcases hdvd with ⟨t, ht⟩
    have hterm : ∀ r ∈ range q,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (q : ℂ)) = 1 := by
      intro r _
      have hk : (k : ℂ) = (q : ℂ) * (t : ℂ) := by exact_mod_cast ht
      rw [hk]
      have harg : 2 * ↑Real.pi * Complex.I * ((q : ℂ) * (t : ℂ)) * (r : ℂ) / (q : ℂ) =
          (((t * (r : ℤ) : ℤ) : ℂ)) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        field_simp [hqC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [Finset.sum_congr rfl hterm]
    simp
  · let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ))
    have hpow : ∀ r : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (q : ℂ)) = z ^ r := by
      intro r
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [hpow]
    have hz_ne : z ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero
          · norm_num
          · exact_mod_cast Real.pi_ne_zero
        · exact Complex.I_ne_zero
      have hdiv : (k : ℂ) / (q : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc
          2 * ↑Real.pi * Complex.I * ((k : ℂ) / (q : ℂ))
              = 2 * ↑Real.pi * Complex.I * (k : ℂ) / (q : ℂ) := by ring
          _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := hn
          _ = 2 * ↑Real.pi * Complex.I * (n : ℂ) := by ring
      have hmul : (k : ℂ) = (q : ℂ) * (n : ℂ) := by
        rw [div_eq_iff hqC] at hdiv
        rw [hdiv, mul_comm]
      have hint : k = (q : ℤ) * n := by exact_mod_cast hmul
      exact hdvd ⟨n, hint⟩
    rw [geom_sum_eq hz_ne q]
    have hzpow : z ^ q = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (q : ℂ) * (2 * ↑Real.pi * Complex.I * (k : ℂ) / (q : ℂ)) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        field_simp [hqC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hzpow, sub_self, zero_div]

private lemma coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) :
    Nat.Coprime a m ↔ Nat.Coprime b m := by
  have hg : Nat.gcd a m = Nat.gcd b m := by
    rw [Nat.gcd_comm a m, Nat.gcd_rec m a, h, ← Nat.gcd_rec m b, Nat.gcd_comm]
  simp only [Nat.Coprime, hg]

private lemma twinSet_mul_bijection {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) :
    (twinSet (q₁ * q₂)).image (fun r => (r % q₁, r % q₂)) = twinSet q₁ ×ˢ twinSet q₂ ∧
    Set.InjOn (fun r => (r % q₁, r % q₂)) ((twinSet (q₁ * q₂) : Finset ℕ) : Set ℕ) := by
  have hinj : Set.InjOn (fun r => (r % q₁, r % q₂)) ((twinSet (q₁ * q₂) : Finset ℕ) : Set ℕ) := by
    intro r hr r' hr' heq
    simp only [Finset.mem_coe, twinSet, Finset.mem_filter, Finset.mem_range] at hr hr'
    have h1 : r ≡ r' [MOD q₁] := congrArg Prod.fst heq
    have h2 : r ≡ r' [MOD q₂] := congrArg Prod.snd heq
    have h12 : r ≡ r' [MOD q₁ * q₂] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr.1, Nat.mod_eq_of_lt hr'.1] at h12
    exact h12
  refine ⟨?_, hinj⟩
  ext ⟨r₁, r₂⟩
  simp only [Finset.mem_image, Finset.mem_product, twinSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨r, ⟨hrlt, hrcop, hr2cop⟩, hpair⟩
    have h1 : r % q₁ = r₁ := congrArg Prod.fst hpair
    have h2 : r % q₂ = r₂ := congrArg Prod.snd hpair
    subst h1; subst h2
    refine ⟨⟨Nat.mod_lt r hq₁, ?_, ?_⟩, ⟨Nat.mod_lt r hq₂, ?_, ?_⟩⟩
    · exact (coprime_of_modEq (Nat.mod_modEq r q₁)).mpr
        (Nat.Coprime.coprime_dvd_right (dvd_mul_right q₁ q₂) hrcop)
    · exact (coprime_of_modEq ((Nat.mod_modEq r q₁).add_right 2)).mpr
        (Nat.Coprime.coprime_dvd_right (dvd_mul_right q₁ q₂) hr2cop)
    · exact (coprime_of_modEq (Nat.mod_modEq r q₂)).mpr
        (Nat.Coprime.coprime_dvd_right (dvd_mul_left q₂ q₁) hrcop)
    · exact (coprime_of_modEq ((Nat.mod_modEq r q₂).add_right 2)).mpr
        (Nat.Coprime.coprime_dvd_right (dvd_mul_left q₂ q₁) hr2cop)
  · rintro ⟨⟨hr₁lt, hr₁cop, hr₁2cop⟩, ⟨hr₂lt, hr₂cop, hr₂2cop⟩⟩
    let cr := Nat.chineseRemainder hcop r₁ r₂
    refine ⟨cr.val, ⟨Nat.chineseRemainder_lt_mul hcop r₁ r₂ hq₁.ne' hq₂.ne', ?_, ?_⟩, ?_⟩
    · exact Nat.Coprime.mul_right
        ((coprime_of_modEq cr.prop.1).mpr hr₁cop)
        ((coprime_of_modEq cr.prop.2).mpr hr₂cop)
    · exact Nat.Coprime.mul_right
        ((coprime_of_modEq (cr.prop.1.add_right 2)).mpr hr₁2cop)
        ((coprime_of_modEq (cr.prop.2.add_right 2)).mpr hr₂2cop)
    · ext
      · exact Eq.trans cr.prop.1 (Nat.mod_eq_of_lt hr₁lt)
      · exact Eq.trans cr.prop.2 (Nat.mod_eq_of_lt hr₂lt)

private lemma phi2_mul {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂) :
    phi2 (q₁ * q₂) = phi2 q₁ * phi2 q₂ := by
  have ⟨him, hinj⟩ := twinSet_mul_bijection hq₁ hq₂ hcop
  unfold phi2
  rw [← Finset.card_product, ← him, Finset.card_image_of_injOn hinj]

private lemma c2_mul {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂)
    (b₁ b₂ : ℕ) :
    c2 (q₁ * q₂) ((b₁ * q₂ + b₂ * q₁) % (q₁ * q₂)) = c2 q₁ b₁ * c2 q₂ b₂ := by
  have ⟨him, hinj⟩ := twinSet_mul_bijection hq₁ hq₂ hcop
  have hq12 : q₁ * q₂ ≠ 0 := Nat.mul_ne_zero hq₁.ne' hq₂.ne'
  have hq1C : (q₁ : ℂ) ≠ 0 := by exact_mod_cast hq₁.ne'
  have hq2C : (q₂ : ℂ) ≠ 0 := by exact_mod_cast hq₂.ne'
  unfold c2
  have hterm : ∀ r ∈ twinSet (q₁ * q₂),
      Complex.exp (2 * ↑Real.pi * Complex.I *
          ((((b₁ * q₂ + b₂ * q₁) % (q₁ * q₂) : ℕ) : ℂ)) * (r : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (b₁ : ℂ) * ((r % q₁ : ℕ) : ℂ) / (q₁ : ℂ)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (b₂ : ℂ) * ((r % q₂ : ℕ) : ℂ) / (q₂ : ℂ)) := by
    intro r _
    have h1 : Complex.exp (2 * ↑Real.pi * Complex.I *
        ((((b₁ * q₂ + b₂ * q₁) % (q₁ * q₂) : ℕ) : ℂ)) * (r : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) =
      Complex.exp (2 * ↑Real.pi * Complex.I *
        (((((b₁ * q₂ + b₂ * q₁) * r : ℕ) : ℤ) : ℂ)) / ((q₁ * q₂ : ℕ) : ℂ)) := by
      have hd : ((q₁ * q₂ : ℕ) : ℤ) ∣
          (((b₁ * q₂ + b₂ * q₁) % (q₁ * q₂) * r : ℕ) : ℤ) -
          (((b₁ * q₂ + b₂ * q₁) * r : ℕ) : ℤ) := by
        refine ⟨-((b₁ * q₂ + b₂ * q₁) / (q₁ * q₂) * r : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (b₁ * q₂ + b₂ * q₁) (q₁ * q₂)
        zify at hdiv ⊢
        nlinarith
      have he := exp_two_pi_I_div_eq_of_dvd hq12 hd
      rw [Int.cast_natCast, Nat.cast_mul] at he
      simpa only [mul_assoc] using he
    rw [h1]
    have hsplit : Complex.exp (2 * ↑Real.pi * Complex.I *
        (((((b₁ * q₂ + b₂ * q₁) * r : ℕ) : ℤ) : ℂ)) / ((q₁ * q₂ : ℕ) : ℂ)) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (((b₁ * r : ℕ) : ℤ) : ℂ) / (q₁ : ℂ)) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (((b₂ * r : ℕ) : ℤ) : ℂ) / (q₂ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hq1C, hq2C]
    rw [hsplit]
    have hr1 : ((q₁ : ℕ) : ℤ) ∣ ((b₁ * r : ℕ) : ℤ) - ((b₁ * (r % q₁) : ℕ) : ℤ) := by
      refine ⟨(b₁ * (r / q₁) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod r q₁
      zify at hdiv ⊢
      nlinarith
    have hr2 : ((q₂ : ℕ) : ℤ) ∣ ((b₂ * r : ℕ) : ℤ) - ((b₂ * (r % q₂) : ℕ) : ℤ) := by
      refine ⟨(b₂ * (r / q₂) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod r q₂
      zify at hdiv ⊢
      nlinarith
    have he1 := exp_two_pi_I_div_eq_of_dvd hq₁.ne' hr1
    have he2 := exp_two_pi_I_div_eq_of_dvd hq₂.ne' hr2
    rw [he1, he2]
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    congr 1 <;> congr 1 <;> ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← him, Finset.sum_image hinj]

private lemma copSet_card (q : ℕ) : (copSet q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  unfold copSet
  congr 1
  ext b
  simp [Nat.coprime_comm]

private lemma copSet_mul_bijection {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) :
    (copSet q₁ ×ˢ copSet q₂).image (fun p => (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)) =
      copSet (q₁ * q₂) ∧
    Set.InjOn (fun p : ℕ × ℕ => (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂))
      ((copSet q₁ ×ˢ copSet q₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂))
      ((copSet q₁ ×ˢ copSet q₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨b₁, b₂⟩ hb ⟨b₁', b₂'⟩ hb' heq
    simp only [Finset.mem_coe, Finset.mem_product, copSet, Finset.mem_filter,
      Finset.mem_range] at hb hb'
    have hmod : b₁ * q₂ + b₂ * q₁ ≡ b₁' * q₂ + b₂' * q₁ [MOD q₁ * q₂] := heq
    have hm1 : b₁ * q₂ + b₂ * q₁ ≡ b₁' * q₂ + b₂' * q₁ [MOD q₁] := hmod.of_mul_right q₂
    have hm1' : b₁ * q₂ ≡ b₁' * q₂ [MOD q₁] := by
      have ha : b₁ * q₂ + b₂ * q₁ ≡ b₁ * q₂ [MOD q₁] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      have hb1 : b₁' * q₂ + b₂' * q₁ ≡ b₁' * q₂ [MOD q₁] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      exact ha.symm.trans (hm1.trans hb1)
    have hb1_eq : b₁ = b₁' := by
      have hc := Nat.ModEq.cancel_right_of_coprime hcop hm1'
      rw [Nat.ModEq, Nat.mod_eq_of_lt hb.1.1, Nat.mod_eq_of_lt hb'.1.1] at hc
      exact hc
    have hm2 : b₁ * q₂ + b₂ * q₁ ≡ b₁' * q₂ + b₂' * q₁ [MOD q₂] := hmod.of_mul_left q₁
    have hm2' : b₂ * q₁ ≡ b₂' * q₁ [MOD q₂] := by
      have ha : b₁ * q₂ + b₂ * q₁ ≡ b₂ * q₁ [MOD q₂] := by
        rw [Nat.ModEq, add_comm, Nat.add_mul_mod_self_right]
      have hb2 : b₁' * q₂ + b₂' * q₁ ≡ b₂' * q₁ [MOD q₂] := by
        rw [Nat.ModEq, add_comm, Nat.add_mul_mod_self_right]
      exact ha.symm.trans (hm2.trans hb2)
    have hb2_eq : b₂ = b₂' := by
      have hc := Nat.ModEq.cancel_right_of_coprime hcop.symm hm2'
      rw [Nat.ModEq, Nat.mod_eq_of_lt hb.2.1, Nat.mod_eq_of_lt hb'.2.1] at hc
      exact hc
    exact Prod.ext hb1_eq hb2_eq
  refine ⟨?_, hinj⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨b₁, b₂⟩, hb, rfl⟩
    simp only [Finset.mem_product, copSet, Finset.mem_filter, Finset.mem_range] at hb ⊢
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hq₁ hq₂), ?_⟩
    have hm1 : (b₁ * q₂ + b₂ * q₁) % (q₁ * q₂) ≡ b₁ * q₂ [MOD q₁] := by
      have h1 := (Nat.mod_modEq (b₁ * q₂ + b₂ * q₁) (q₁ * q₂)).of_mul_right q₂
      have h2 : b₁ * q₂ + b₂ * q₁ ≡ b₁ * q₂ [MOD q₁] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      exact h1.trans h2
    have hm2 : (b₁ * q₂ + b₂ * q₁) % (q₁ * q₂) ≡ b₂ * q₁ [MOD q₂] := by
      have h1 := (Nat.mod_modEq (b₁ * q₂ + b₂ * q₁) (q₁ * q₂)).of_mul_left q₁
      have h2 : b₁ * q₂ + b₂ * q₁ ≡ b₂ * q₁ [MOD q₂] := by
        rw [Nat.ModEq, add_comm, Nat.add_mul_mod_self_right]
      exact h1.trans h2
    exact Nat.Coprime.mul_right
      ((coprime_of_modEq hm1).mpr (hb.1.2.mul_left hcop.symm))
      ((coprime_of_modEq hm2).mpr (hb.2.2.mul_left hcop))
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product,
      copSet_card, copSet_card, copSet_card, Nat.totient_mul hcop]

private lemma Z_mul (N : ℕ) {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂) :
    Z N (q₁ * q₂) = Z N q₁ * Z N q₂ := by
  have ⟨him, hinj⟩ := copSet_mul_bijection hq₁ hq₂ hcop
  have hq12 : q₁ * q₂ ≠ 0 := Nat.mul_ne_zero hq₁.ne' hq₂.ne'
  have hq1C : (q₁ : ℂ) ≠ 0 := by exact_mod_cast hq₁.ne'
  have hq2C : (q₂ : ℂ) ≠ 0 := by exact_mod_cast hq₂.ne'
  unfold Z
  rw [← him, Finset.sum_image hinj]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ⟨b₁, b₂⟩ _ => ?_
  rw [c2_mul hq₁ hq₂ hcop b₁ b₂, phi2_mul hq₁ hq₂ hcop, Nat.cast_mul]
  have hexp :
      Complex.exp (-2 * ↑Real.pi * Complex.I *
          ((((b₁ * q₂ + b₂ * q₁) % (q₁ * q₂) : ℕ) : ℂ)) * (N : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) =
        Complex.exp (-2 * ↑Real.pi * Complex.I * (b₁ : ℂ) * (N : ℂ) / (q₁ : ℂ)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (b₂ : ℂ) * (N : ℂ) / (q₂ : ℂ)) := by
    have hd : ((q₁ * q₂ : ℕ) : ℤ) ∣
        -(((b₁ * q₂ + b₂ * q₁) % (q₁ * q₂) * N : ℕ) : ℤ) -
        (-(((b₁ * q₂ + b₂ * q₁) * N : ℕ) : ℤ)) := by
      refine ⟨((b₁ * q₂ + b₂ * q₁) / (q₁ * q₂) * N : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod (b₁ * q₂ + b₂ * q₁) (q₁ * q₂)
      zify at hdiv ⊢
      nlinarith
    have he := exp_two_pi_I_div_eq_of_dvd hq12 hd
    have h1 : Complex.exp (-2 * ↑Real.pi * Complex.I *
          ((((b₁ * q₂ + b₂ * q₁) % (q₁ * q₂) : ℕ) : ℂ)) * (N : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) =
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (-(((b₁ * q₂ + b₂ * q₁) * N : ℕ) : ℂ)) / ((q₁ * q₂ : ℕ) : ℂ)) := by
      simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at he
      convert he using 2
      · simp only [Nat.cast_mul]; ring
      · simp only [Nat.cast_mul]
    rw [h1, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hq1C, hq2C]
    ring
  rw [hexp, mul_div_mul_comm, mul_pow]
  dsimp only
  ring

private lemma A_mul (N : ℕ) {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂) :
    A N (q₁ * q₂) = A N q₁ * A N q₂ := by
  unfold A
  by_cases h1 : Squarefree q₁ <;> by_cases h2 : Squarefree q₂
  · have h12 : Squarefree (q₁ * q₂) := Nat.squarefree_mul_iff.mpr ⟨hcop, h1, h2⟩
    simp only [h1, h2, h12, ↓reduceIte]
    rw [Nat.primeFactors_mul hq₁.ne' hq₂.ne', Finset.prod_union hcop.disjoint_primeFactors]
  · have h12 : ¬ Squarefree (q₁ * q₂) := fun h => h2 (Nat.squarefree_mul_iff.mp h).2.2
    simp [h1, h2, h12]
  · have h12 : ¬ Squarefree (q₁ * q₂) := fun h => h1 (Nat.squarefree_mul_iff.mp h).2.1
    simp [h1, h2, h12]
  · have h12 : ¬ Squarefree (q₁ * q₂) := fun h => h1 (Nat.squarefree_mul_iff.mp h).2.1
    simp [h1, h2, h12]

private lemma Z_one (N : ℕ) : Z N 1 = 1 := by
  have hcop1 : copSet 1 = {0} := by decide
  have htw1 : twinSet 1 = {0} := by decide
  have hphi1 : phi2 1 = 1 := by
    unfold phi2
    rw [htw1]
    rfl
  unfold Z c2
  rw [hcop1, htw1, hphi1]
  simp

private lemma A_one (N : ℕ) : A N 1 = 1 := by
  unfold A
  simp

private lemma c2_prime_pow_ge_two {p m b : ℕ} (hp : p.Prime)
    (hb : Nat.Coprime b (p ^ (m + 2))) : c2 (p ^ (m + 2)) b = 0 := by
  have hp_pos : 0 < p := hp.pos
  have hpm1_pos : 0 < p ^ (m + 1) := pow_pos hp_pos (m + 1)
  have hnotdvd : ¬ p ∣ b := by
    intro h
    have hd : p ∣ Nat.gcd b (p ^ (m + 2)) := Nat.dvd_gcd h (dvd_pow_self p (by omega))
    rw [hb.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  let f : ℕ × ℕ → ℕ := fun uv => uv.1 + p * uv.2
  have hinj : Set.InjOn f ((twinSet p ×ˢ range (p ^ (m + 1)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨u, v⟩ huv ⟨u', v'⟩ huv' heq
    simp only [Finset.mem_coe, Finset.mem_product, twinSet, Finset.mem_filter,
      Finset.mem_range] at huv huv'
    have hu : u = u' := by
      have hmod := congrArg (· % p) heq
      simp only [f, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt huv.1.1,
        Nat.mod_eq_of_lt huv'.1.1] at hmod
      exact hmod
    have hv : v = v' := by
      simp only [f, hu] at heq
      exact Nat.eq_of_mul_eq_mul_left hp_pos (Nat.add_left_cancel heq)
    exact Prod.ext hu hv
  have him : (twinSet p ×ˢ range (p ^ (m + 1))).image f = twinSet (p ^ (m + 2)) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_product, twinSet, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hult, huc, hu2c⟩, hvlt⟩, rfl⟩
      have hlt : u + p * v < p ^ (m + 2) := by
        calc u + p * v < p + p * v := by omega
          _ = p * (v + 1) := by ring
          _ ≤ p * p ^ (m + 1) := Nat.mul_le_mul_left p hvlt
          _ = p ^ (m + 2) := by ring
      refine ⟨hlt, ?_, ?_⟩
      · refine (Nat.Coprime.pow_right (m + 2) ?_)
        exact (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun hd => by
          have : p ∣ u := (Nat.dvd_add_left (dvd_mul_right p v)).mp hd
          exact (hp.coprime_iff_not_dvd.mp huc.symm) this))
      · refine (Nat.Coprime.pow_right (m + 2) ?_)
        exact (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun hd => by
          have hrew : u + p * v + 2 = (u + 2) + p * v := by ring
          rw [hrew] at hd
          have : p ∣ u + 2 := (Nat.dvd_add_left (dvd_mul_right p v)).mp hd
          exact (hp.coprime_iff_not_dvd.mp hu2c.symm) this))
    · rintro ⟨hrlt, hrc, hr2c⟩
      refine ⟨(r % p, r / p), ⟨⟨Nat.mod_lt r hp_pos, ?_, ?_⟩, ?_⟩, ?_⟩
      · have hrcp : Nat.Coprime r p := hrc.coprime_dvd_right (dvd_pow_self p (by omega))
        exact (coprime_of_modEq (Nat.mod_modEq r p)).mpr hrcp
      · have hr2cp : Nat.Coprime (r + 2) p := hr2c.coprime_dvd_right (dvd_pow_self p (by omega))
        exact (coprime_of_modEq ((Nat.mod_modEq r p).add_right 2)).mpr hr2cp
      · rw [Nat.div_lt_iff_lt_mul hp_pos]
        simpa [pow_succ, mul_comm] using hrlt
      · simpa [f, add_comm] using Nat.div_add_mod r p
  unfold c2
  rw [← him, Finset.sum_image hinj, Finset.sum_product]
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hpm1C : ((p ^ (m + 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpm1_pos.ne'
  have hinner : ∀ u ∈ twinSet p,
      (∑ v ∈ range (p ^ (m + 1)),
        Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * ((u + p * v : ℕ) : ℂ) /
          ((p ^ (m + 2) : ℕ) : ℂ))) = 0 := by
    intro u _
    have hfac : ∀ v ∈ range (p ^ (m + 1)),
        Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * ((u + p * v : ℕ) : ℂ) /
          ((p ^ (m + 2) : ℕ) : ℂ)) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * (u : ℂ) / ((p ^ (m + 2) : ℕ) : ℂ)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ((b : ℤ) : ℂ) * (v : ℂ) / ((p ^ (m + 1) : ℕ) : ℂ)) := by
      intro v _
      rw [← Complex.exp_add]
      congr 1
      have hpow : ((p ^ (m + 2) : ℕ) : ℂ) = (p : ℂ) * ((p ^ (m + 1) : ℕ) : ℂ) := by
        rw [pow_succ', Nat.cast_mul]
      rw [hpow]
      push_cast
      field_simp [hpC, hpm1C]
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    have hndvdZ : ¬ ((p ^ (m + 1) : ℕ) : ℤ) ∣ (b : ℤ) := by
      intro hd
      have hdN : p ^ (m + 1) ∣ b := Int.ofNat_dvd.mp hd
      exact hnotdvd (dvd_trans (dvd_pow_self p (by omega)) hdN)
    rw [exp_sum_range (p ^ (m + 1)) hpm1_pos (b : ℤ), if_neg hndvdZ, mul_zero]
  exact Finset.sum_eq_zero hinner

private lemma Z_prime_pow_ge_two (N : ℕ) {p m : ℕ} (hp : p.Prime) :
    Z N (p ^ (m + 2)) = (A N (p ^ (m + 2)) : ℂ) := by
  have hnsf : ¬ Squarefree (p ^ (m + 2)) := by
    intro hsf
    have hdd : p * p ∣ p ^ (m + 2) := by
      refine ⟨p ^ m, ?_⟩
      ring
    exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hdd))
  have hA : A N (p ^ (m + 2)) = 0 := by
    unfold A
    simp [hnsf]
  rw [hA, Complex.ofReal_zero]
  unfold Z
  refine Finset.sum_eq_zero fun b hb => ?_
  simp only [copSet, Finset.mem_filter] at hb
  rw [c2_prime_pow_ge_two hp hb.2]
  simp

private lemma Z_prime_two (N : ℕ) (hN6 : N % 6 = 4) : Z N 2 = (aLocal N 2 : ℂ) := by
  have hcop2 : copSet 2 = {1} := by decide
  have htw2 : twinSet 2 = {1} := by decide
  have hphi2 : phi2 2 = 1 := by
    unfold phi2
    rw [htw2]
    rfl
  unfold Z c2
  rw [hcop2, htw2, hphi2]
  simp only [Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat, div_one, mul_one]
  have hc2_val : Complex.exp (2 * ↑Real.pi * Complex.I / 2) = -1 := by
    have harg : 2 * ↑Real.pi * Complex.I / (2 : ℂ) = ↑Real.pi * Complex.I := by ring
    rw [harg, Complex.exp_pi_mul_I]
  have hN_even : ((2 : ℕ) : ℤ) ∣ -(N : ℤ) - 0 := by
    refine ⟨-(N / 2 : ℤ), ?_⟩
    omega
  have hexpN : Complex.exp (-2 * ↑Real.pi * Complex.I * (N : ℂ) / 2) = 1 := by
    have he := exp_two_pi_I_div_eq_of_dvd (by decide : (2 : ℕ) ≠ 0) hN_even
    simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat, Int.cast_zero,
      mul_zero, zero_div, Complex.exp_zero] at he
    have harg : -2 * ↑Real.pi * Complex.I * (N : ℂ) / 2 =
        2 * ↑Real.pi * Complex.I * -(N : ℂ) / 2 := by ring
    rw [harg, he]
  rw [hc2_val, hexpN]
  norm_num [aLocal]

private lemma Z_prime_three (N : ℕ) (hN6 : N % 6 = 4) : Z N 3 = (aLocal N 3 : ℂ) := by
  have hcop3 : copSet 3 = {1, 2} := by decide
  have htw3 : twinSet 3 = {2} := by decide
  have hphi3 : phi2 3 = 1 := by
    unfold phi2
    rw [htw3]
    rfl
  unfold Z c2
  rw [hcop3, htw3, hphi3]
  simp only [Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat, div_one]
  have hterm : ∀ b : ℕ,
      (Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * (2 : ℂ) / (3 : ℂ))) ^ 2 *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (3 : ℂ)) = 1 := by
    intro b
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]
    have hd0 : ((3 : ℕ) : ℤ) ∣ 4 - (N : ℤ) := by
      refine ⟨1 - ((N - 1) / 3 : ℤ), ?_⟩
      omega
    have hd : ((3 : ℕ) : ℤ) ∣ (b : ℤ) * (4 - (N : ℤ)) - 0 := by
      rw [sub_zero]
      exact dvd_mul_of_dvd_right hd0 (b : ℤ)
    have he := exp_two_pi_I_div_eq_of_dvd (by decide : (3 : ℕ) ≠ 0) hd
    simp only [Nat.cast_ofNat, Int.cast_zero, mul_zero, zero_div, Complex.exp_zero] at he
    have harg : 2 * ↑Real.pi * Complex.I * (b : ℂ) * 2 / 3 +
        2 * ↑Real.pi * Complex.I * (b : ℂ) * 2 / 3 +
        -2 * ↑Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / 3 =
        2 * ↑Real.pi * Complex.I * ((((b : ℤ) * (4 - (N : ℤ))) : ℤ) : ℂ) / 3 := by
      push_cast
      ring
    rw [harg, he]
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have h1 := hterm 1
  have h2 := hterm 2
  norm_num at h1 h2 ⊢
  rw [h1, h2]
  norm_num [aLocal]

private lemma ramanujan_prime (p m : ℕ) (hp : p.Prime) :
    (∑ b ∈ (range p).erase 0,
      Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (m : ℂ) / (p : ℂ))) =
    (if p ∣ m then (p : ℂ) else 0) - 1 := by
  have h0 : 0 ∈ range p := Finset.mem_range.mpr hp.pos
  rw [Finset.sum_erase_eq_sub h0]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero]
  have hrew : ∀ b ∈ range p,
      Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (m : ℂ) / (p : ℂ)) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (-(m : ℂ)) * (b : ℂ) / (p : ℂ)) := by
    intro b _
    congr 1
    ring
  have hsum := exp_sum_range p hp.pos (-(m : ℤ))
  simp only [Int.cast_neg, Int.cast_natCast] at hsum
  rw [Finset.sum_congr rfl hrew, hsum]
  have hiff : (p : ℤ) ∣ -(m : ℤ) ↔ p ∣ m := by
    rw [dvd_neg, Int.ofNat_dvd]
  simp [hiff]

private lemma Z_prime_ge_five (N p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Z N p = (aLocal N p : ℂ) := by
  have hp_pos : 0 < p := by omega
  have hcop_eq : copSet p = (range p).erase 0 := by
    ext b
    simp only [copSet, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hlt, hcop⟩
      refine ⟨fun hb0 => ?_, hlt⟩
      subst hb0
      simp only [Nat.coprime_zero_left] at hcop
      omega
    · rintro ⟨hb0, hlt⟩
      refine ⟨hlt, Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr ?_)⟩
      exact Nat.not_dvd_of_pos_of_lt (by omega) hlt
  have htw_eq : twinSet p = ((range p).erase 0).erase (p - 2) := by
    ext r
    simp only [twinSet, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hlt, hrc, hr2c⟩
      have hr0 : r ≠ 0 := by
        intro h; subst h; simp only [Nat.coprime_zero_left] at hrc; omega
      have hrp2 : r ≠ p - 2 := by
        intro h
        have hd : p ∣ r + 2 := by rw [h]; rw [Nat.sub_add_cancel (by omega)]
        exact (hp.coprime_iff_not_dvd.mp hr2c.symm) hd
      exact ⟨hrp2, hr0, hlt⟩
    · rintro ⟨hrp2, hr0, hlt⟩
      refine ⟨hlt, Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) hlt)), ?_⟩
      refine Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun hd => ?_)
      rcases hd with ⟨k, hk⟩
      have hk1 : k = 1 := by
        rcases k with _ | _ | k
        · omega
        · rfl
        · have : 2 * p ≤ p * (k + 1 + 1) := by nlinarith
          omega
      subst hk1
      omega
  have h0_mem : 0 ∈ range p := Finset.mem_range.mpr hp_pos
  have hp2_mem : p - 2 ∈ (range p).erase 0 := by
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  have hphi : phi2 p = p - 2 := by
    unfold phi2
    rw [htw_eq, Finset.card_erase_of_mem hp2_mem, Finset.card_erase_of_mem h0_mem,
      Finset.card_range]
    omega
  have hc2_eval : ∀ b ∈ (range p).erase 0,
      c2 p b = -(1 + Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (2 : ℂ) / (p : ℂ))) := by
    intro b hb
    simp only [Finset.mem_erase, Finset.mem_range] at hb
    unfold c2
    rw [htw_eq, Finset.sum_erase_eq_sub hp2_mem, Finset.sum_erase_eq_sub h0_mem]
    have hndvd : ¬ (p : ℤ) ∣ (b : ℤ) := by
      intro hd
      exact Nat.not_dvd_of_pos_of_lt (by omega) hb.2 (Int.ofNat_dvd.mp hd)
    have hsum0 : (∑ r ∈ range p,
        Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (p : ℂ))) = 0 := by
      have := exp_sum_range p hp_pos (b : ℤ)
      rw [if_neg hndvd] at this
      exact this
    have hp2val : Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * ((p - 2 : ℕ) : ℂ) / (p : ℂ)) =
        Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (2 : ℂ) / (p : ℂ)) := by
      have hd : (p : ℤ) ∣ ((b * (p - 2) : ℕ) : ℤ) - (-(2 * (b : ℤ))) := by
        refine ⟨(b : ℤ), ?_⟩
        have hsub : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
        push_cast
        rw [hsub]
        ring
      have he := exp_two_pi_I_div_eq_of_dvd hp_pos.ne' hd
      convert he using 2 <;> push_cast <;> ring
    rw [hsum0, hp2val]
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
    ring
  have hp2C_eq : ((phi2 p : ℕ) : ℂ) = (p : ℂ) - 2 := by
    rw [hphi]
    have : 2 ≤ p := by omega
    rw [Nat.cast_sub this]
    norm_num
  have hp2C_ne : (p : ℂ) - 2 ≠ 0 := by
    intro h
    have : ((p : ℝ) - 2) = 0 := by
      have := congrArg Complex.re h
      simpa using this
    have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    linarith
  unfold Z
  rw [hcop_eq]
  have hterm : ∀ b ∈ (range p).erase 0,
      (c2 p b / (phi2 p : ℂ)) ^ 2 *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (p : ℂ)) =
      (1 / ((p : ℂ) - 2) ^ 2) *
        (Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (p : ℂ)) +
         2 * Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * ((N + 2 : ℕ) : ℂ) / (p : ℂ)) +
         Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * ((N + 4 : ℕ) : ℂ) / (p : ℂ))) := by
    intro b hb
    rw [hc2_eval b hb, hp2C_eq, div_pow]
    have hexp2 : Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (2 : ℂ) / (p : ℂ)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (p : ℂ)) =
        Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * ((N + 2 : ℕ) : ℂ) / (p : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp4 : (Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (2 : ℂ) / (p : ℂ))) ^ 2 *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (p : ℂ)) =
        Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * ((N + 4 : ℕ) : ℂ) / (p : ℂ)) := by
      rw [sq, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc
      (-(1 + Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * 2 / (p : ℂ)))) ^ 2 /
          ((p : ℂ) - 2) ^ 2 *
          Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (p : ℂ))
          = (1 / ((p : ℂ) - 2) ^ 2) *
              (Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (p : ℂ)) +
               2 * (Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * 2 / (p : ℂ)) *
                    Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (p : ℂ))) +
               (Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * 2 / (p : ℂ))) ^ 2 *
                    Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (p : ℂ))) := by ring
      _ = _ := by rw [hexp2, hexp4]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ramanujan_prime p N hp, ramanujan_prime p (N + 2) hp, ramanujan_prime p (N + 4) hp]
  have hp2ne : p ≠ 2 := by omega
  have hp3ne : p ≠ 3 := by omega
  unfold aLocal
  simp only [hp2ne, hp3ne, ↓reduceIte]
  by_cases hd2 : p ∣ N + 2
  · have ⟨hnd0, hnd4⟩ := not_dvd_of_dvd_add_two hp5 hd2
    simp only [hnd0, hnd4, hd2, ↓reduceIte]
    push_cast
    field_simp [hp2C_ne]
    ring
  · by_cases hd0 : p ∣ N
    · have hnd4 := not_dvd_add_four_of_dvd hp5 hd0
      simp only [hd0, hd2, hnd4, true_or, ↓reduceIte]
      push_cast
      field_simp [hp2C_ne]
      ring
    · by_cases hd4 : p ∣ N + 4
      · simp only [hd0, hd2, hd4, or_true, ↓reduceIte]
        push_cast
        field_simp [hp2C_ne]
        ring
      · simp only [hd0, hd2, hd4, or_self, ↓reduceIte]
        push_cast
        field_simp [hp2C_ne]
        ring

private lemma Z_prime (N p : ℕ) (hN6 : N % 6 = 4) (hp : p.Prime) :
    Z N p = (A N p : ℂ) := by
  have hAp : A N p = aLocal N p := by
    unfold A
    simp [hp.squarefree, hp.primeFactors]
  rw [hAp]
  by_cases h2 : p = 2
  · subst h2; exact Z_prime_two N hN6
  · by_cases h3 : p = 3
    · subst h3; exact Z_prime_three N hN6
    · exact Z_prime_ge_five N p hp (prime_ge_five_of_ne_two_three hp h2 h3)

private lemma Z_eq_A (N : ℕ) (hN6 : N % 6 = 4) :
    ∀ q : ℕ, 1 ≤ q → Z N q = (A N q : ℂ) := by
  intro q
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; omega
  | one =>
      intro _
      rw [Z_one, A_one, Complex.ofReal_one]
  | prime_pow p k hp hk =>
      intro _
      rcases k with _ | _ | m
      · omega
      · simpa only [zero_add, pow_one] using Z_prime N p hN6 hp
      · exact Z_prime_pow_ge_two N hp
  | coprime a b ha hb hcop iha ihb =>
      intro _
      rw [Z_mul N (by omega) (by omega) hcop, iha (by omega), ihb (by omega),
        A_mul N (by omega) (by omega) hcop, Complex.ofReal_mul]

private lemma local_sum_eq (N : ℕ) (hN6 : N % 6 = 4) (q : ℕ) (hq : 1 ≤ q) :
    (∑ b ∈ copSet q,
      ((c2 q b / (phi2 q : ℂ)) ^ 2 *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (q : ℂ))).re) =
    A N q := by
  have hZ := Z_eq_A N hN6 q hq
  have hre := congrArg Complex.re hZ
  unfold Z at hre
  rw [Complex.re_sum, Complex.ofReal_re] at hre
  exact hre

end OMA.P_mo_466230_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro N hN6
  refine ⟨?_, ?_⟩
  · exact OMA.P_mo_466230_R1_H2_R1_H3_R1_H3_R1_H1.euler_product_eq N hN6
  · intro q hq
    exact OMA.P_mo_466230_R1_H2_R1_H3_R1_H3_R1_H1.local_sum_eq N hN6 q hq
