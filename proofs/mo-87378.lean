import OMAStatements.S_mo_87378
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_87378
open Finset

namespace OMA.P_mo_87378

lemma nodiv (n k : Nat) : noDivUpTo n k = true ↔ ∀ d, 2 ≤ d → d ≤ k → ¬ d ∣ n := by
  induction k using Nat.twoStepInduction with
  | zero => simp [noDivUpTo]; omega
  | one => simp [noDivUpTo]; omega
  | more k _ ih =>
    simp only [noDivUpTo, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ih]
    constructor
    · rintro ⟨h, h'⟩ d hd hk
      by_cases e : d = k + 2
      · simpa only [e, Nat.dvd_iff_mod_eq_zero] using h
      · exact h' d hd (by omega)
    · intro h
      exact ⟨fun hh => h (k + 2) (by omega) (by omega) (Nat.dvd_iff_mod_eq_zero.mpr hh), fun d hd hk => h d hd (by omega)⟩

lemma primebool (n : Nat) : isPrimeBool n = true ↔ n.Prime := by
  rw [Nat.prime_def_lt', isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, nodiv]
  exact and_congr_right fun h => forall_congr' fun d =>
    forall_congr' fun hd => by have : d ≤ n - 1 ↔ d < n := by omega
                               rw [this]

lemma om (n : Nat) (hn : 0 < n) : omega n = n.primeFactors.card := by
  have aux : ∀ k, countPrimeDivsUpTo n k = ((range (k + 1)).filter (· ∈ n.primeFactors)).card := by
    intro k
    induction k with
    | zero => simp [countPrimeDivsUpTo, range_one, Nat.mem_primeFactors, Nat.not_prime_zero, filter_singleton]
    | succ k ih =>
      rw [countPrimeDivsUpTo, ih, @range_add_one (k + 1), filter_insert]
      by_cases h : k + 1 ∈ n.primeFactors
      · obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
        simp [h, (primebool _).mpr hp, Nat.mod_eq_zero_of_dvd hd]
      · have hb : ¬ (isPrimeBool (k + 1) && (n % (k + 1) == 0)) = true := by
          simpa [Nat.mem_primeFactors, hn.ne', primebool, ← Nat.dvd_iff_mod_eq_zero] using h
        simp [h, hb]
  rw [omega, aux]
  congr 1
  ext p
  simp only [mem_filter, mem_range, and_iff_right_iff_imp]
  exact fun h => Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors h)

lemma tot (n : Nat) : totient n = n.totient := by
  have aux : ∀ k, countCoprimeUpTo n k = ((range k).filter (n.Coprime ·)).card := by
    intro k
    induction k with
    | zero => simp [countCoprimeUpTo]
    | succ k ih =>
      rw [countCoprimeUpTo, ih, range_add_one, filter_insert]
      simp [Nat.Coprime, Nat.gcd_comm k n, apply_ite]
  exact aux n

lemma bound (n : Nat) (hn : 1 ≤ n) : n ≤ 2 ^ omega n * totient n := by
  rw [om n (by omega), tot]
  have h := Nat.totient_mul_prod_primeFactors n
  have hp : (∏ p ∈ n.primeFactors, (p - 1)) > 0 :=
    prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hq : (∏ p ∈ n.primeFactors, p) ≤ 2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod' fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← h, mul_comm (2 ^ n.primeFactors.card) n.totient, mul_assoc]
  exact Nat.mul_le_mul_left _ hq

lemma sumrange (f : Nat → Nat) (n : Nat) : sumUpTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, ih, sum_range_succ]

lemma sumvals (m : Nat) [NeZero m] (f : Nat → Nat) :
    sumUpTo f m = ∑ x : ZMod m, f x.val := by
  let e : Fin m ≃ ZMod m :=
    ⟨fun x => x.val, fun x => ⟨x.val, x.val_lt⟩,
      fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt), ZMod.natCast_zmod_val⟩
  rw [sumrange, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e _ _ fun x => congrArg f (ZMod.val_natCast_of_lt x.isLt).symm

lemma countZ (m : Nat) [NeZero m] (P : Nat → Nat → Nat → Nat → Bool) :
    count4 m P = ∑ a : ZMod m, ∑ b : ZMod m, ∑ c : ZMod m, ∑ d : ZMod m,
      if P a.val b.val c.val d.val then 1 else 0 := by
  simp only [count4, sumvals m]

lemma raw (m : Nat) [NeZero m] (a b c d : ZMod m) :
    isGL2Raw m a.val b.val c.val d.val = true ↔ IsUnit (a * d - b * c) := by
  simp only [isGL2Raw, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one, ← ZMod.isUnit_iff_coprime,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  have h : ((m - (b * c).val : Nat) : ZMod m) = -(b * c) := by
    rw [← ZMod.natCast_mod (m - (b * c).val) m, ← ZMod.neg_val', ZMod.natCast_zmod_val]
  rw [← ZMod.val_mul, h, sub_eq_add_neg]

lemma valEq {m : Nat} [NeZero m] (a b : ZMod m) : a.val = b.val ↔ a = b :=
  (ZMod.val_injective m).eq_iff

lemma valZero {m : Nat} [NeZero m] (a : ZMod m) : a.val = 0 ↔ a = 0 := by
  simpa only [ZMod.val_zero] using valEq a 0

lemma pick {α : Type*} [Fintype α] [DecidableEq α] (t : α) (f : α → Nat) :
    (∑ x, if x = t then f x else 0) = f t := by simp

lemma except {α : Type*} [Fintype α] [DecidableEq α] (t : α) :
    (∑ x, if x ≠ t then 1 else 0) = Fintype.card α - 1 := by
  have h : (∑ x, if x ≠ t then 1 else 0 : Nat) + (∑ x, if x = t then 1 else 0) =
      ∑ _ : α, 1 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by by_cases hx : x = t <;> simp [hx]
  simp only [pick, sum_const, card_univ, smul_eq_mul, mul_one] at h
  omega

lemma weighted {α : Type*} [Fintype α] [DecidableEq α] (t : α) (k : Nat) :
    (∑ x, if x ≠ t then k else 0) = (Fintype.card α - 1) * k := by
  rw [← except t, sum_mul]
  exact sum_congr rfl fun x _ => by by_cases h : x ≠ t <;> simp [h]

lemma out {α : Type*} [Fintype α] (P : Prop) [Decidable P] (f : α → Nat) :
    (∑ x, if P then f x else 0) = if P then ∑ x, f x else 0 := by
  split <;> simp_all

lemma mulBoole (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] :
    (if P ∧ Q then 1 else 0 : Nat) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

lemma splitCount (m : Nat) (hm : 1 ≤ m) : countSplitCartan m = totient m * totient m := by
  letI : NeZero m := ⟨by omega⟩
  classical
  have hu : (∑ a : ZMod m, if IsUnit a then (1 : Nat) else 0) = totient m := by
    have eq := sumvals m (fun a => if Nat.Coprime a m then 1 else 0)
    simp only [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val] at eq
    rw [← eq]
    rw [tot, sumrange, Nat.totient, card_eq_sum_ones, sum_filter]
    exact sum_congr rfl fun x _ => by simp [ZMod.isUnit_iff_coprime, Nat.coprime_comm]
  rw [countSplitCartan, countZ]
  simp only [Bool.and_eq_true, beq_iff_eq, valZero, raw]
  simp_rw [and_assoc, ite_and, out]
  simp_rw [pick, zero_mul, sub_zero, IsUnit.mul_iff, mulBoole, ← mul_sum, hu, ← sum_mul, hu]

section

variable (p : Nat) [Fact p.Prime]

lemma glCount : countGL2 p = p * (p - 1) * (p * p - 1) := by
  classical
  rw [countGL2, countZ]
  simp only [raw, isUnit_iff_ne_zero]
  have h (a b c : ZMod p) :
      (∑ d : ZMod p, if a * d - b * c ≠ 0 then 1 else 0) =
      if a = 0 then (if b ≠ 0 ∧ c ≠ 0 then p else 0) else p - 1 := by
    by_cases ha : a = 0
    · simp only [ha, if_true, zero_mul, zero_sub, neg_ne_zero, mul_ne_zero_iff, out,
        sum_const, card_univ, smul_eq_mul, mul_one, ZMod.card, mul_ite, mul_zero]
    · have h' (d : ZMod p) : a * d - b * c = 0 ↔ d = (b * c) / a := by
        rw [sub_eq_zero, eq_div_iff ha, mul_comm d a]
      simp_rw [show ∀ d : ZMod p, a * d - b * c ≠ 0 ↔ d ≠ b * c / a from fun d => not_congr (h' d),
        except, ZMod.card, if_neg ha]
  simp_rw [h]
  have hzero : (∑ b : ZMod p, ∑ c : ZMod p, if b ≠ 0 ∧ c ≠ 0 then p else 0) =
      (p - 1) * (p - 1) * p := by
    simp only [ite_and, out, weighted, ZMod.card, mul_assoc]
  have hrow : (∑ b : ZMod p, ∑ c : ZMod p, (p - 1)) = p * (p * (p - 1)) := by
    simp only [sum_const, card_univ, smul_eq_mul, ZMod.card]
  have hmove (a : ZMod p) : (∑ b : ZMod p, ∑ c : ZMod p,
      if a = 0 then (if b ≠ 0 ∧ c ≠ 0 then p else 0) else p - 1) =
      if a = 0 then (p - 1) * (p - 1) * p else p * (p * (p - 1)) := by
    by_cases ha : a = 0
    · simpa only [if_pos ha] using hzero
    · simpa only [if_neg ha] using hrow
  simp_rw [hmove]
  rw [show (∑ a : ZMod p, if a = 0 then (p - 1) * (p - 1) * p else p * (p * (p - 1))) =
      (∑ a : ZMod p, if a = 0 then (p - 1) * (p - 1) * p else 0) +
      (∑ a : ZMod p, if a ≠ 0 then p * (p * (p - 1)) else 0) by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => by by_cases ha : a = 0 <;> simp [ha]]
  rw [pick]
  simp_rw [weighted, ZMod.card]
  have hp := (Fact.out : p.Prime).two_le
  have hpp : p * p - 1 = (p - 1) * (p + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    simp [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add]
  rw [hpp]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  simp only [Nat.succ_sub_one]
  ring

lemma normalCount : countNormSplitCartan p = 2 * (p - 1) * (p - 1) := by
  classical
  rw [countNormSplitCartan, countZ]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, valZero, raw, isUnit_iff_ne_zero]
  have h (a b c d : ZMod p) :
      (if ((b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0)) ∧ a * d - b * c ≠ 0 then 1 else 0 : Nat) =
      (if b = 0 ∧ c = 0 ∧ (a ≠ 0 ∧ d ≠ 0) then 1 else 0) +
      (if a = 0 ∧ d = 0 ∧ (b ≠ 0 ∧ c ≠ 0) then 1 else 0) := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
      by_cases hd : d = 0 <;> simp [ha, hb, hc, hd, mul_ne_zero_iff]
  simp_rw [h, sum_add_distrib]
  simp only [ite_and, out, pick, weighted, ZMod.card]
  ring

lemma nonsplitCount (u : Nat) (hu : IsNonSquareMod p u) :
    countNonsplitCartan p u = p * p - 1 := by
  classical
  have hn (x : ZMod p) : x * x ≠ (u : ZMod p) := by
    intro hx
    have he := congrArg ZMod.val hx
    exact hu x.val (by simpa [ZMod.val_mul, ZMod.val_natCast] using he)
  have hz (a b : ZMod p) : a * a - (u : ZMod p) * b * b = 0 ↔ a = 0 ∧ b = 0 := by
    rw [sub_eq_zero]
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, and_false, iff_false]
      intro he
      apply hn (a / b)
      field_simp
      linear_combination he
  rw [countNonsplitCartan, countZ]
  simp only [Bool.and_eq_true, beq_iff_eq, raw, isUnit_iff_ne_zero, valEq]
  have he (b c : ZMod p) : c.val = u * b.val % p ↔ c = (u : ZMod p) * b := by
    rw [← ZMod.val_natCast p (u * b.val), Nat.cast_mul, ZMod.natCast_zmod_val, valEq]
  simp_rw [he]
  have h (a b c : ZMod p) :
      (∑ d : ZMod p, if (d = a ∧ c = (u : ZMod p) * b) ∧ a * d - b * c ≠ 0 then 1 else 0) =
      if c = (u : ZMod p) * b then (if a * a - b * c ≠ 0 then 1 else 0) else 0 := by
    simp_rw [and_assoc, ite_and, pick]
  have hmul (b : ZMod p) : b * ((u : ZMod p) * b) = (u : ZMod p) * b * b := by ring
  simp_rw [h, pick]
  simp only [Ne, hmul, hz]
  have hsum : (∑ a : ZMod p, ∑ b : ZMod p, if ¬(a = 0 ∧ b = 0) then 1 else 0) +
      (∑ a : ZMod p, ∑ b : ZMod p, if a = 0 ∧ b = 0 then 1 else 0) = p * p := by
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    have hh (a b : ZMod p) : (if ¬(a = 0 ∧ b = 0) then 1 else 0) +
        (if a = 0 ∧ b = 0 then 1 else 0) = (1 : Nat) := by
      by_cases h : a = 0 ∧ b = 0 <;> simp [h]
    simp only [hh, sum_const, card_univ, smul_eq_mul, mul_one, ZMod.card]
  simp only [ite_and] at hsum
  simp_rw [out, pick] at hsum
  omega

end

lemma omPrime {p : Nat} (hp : p.Prime) : omega p = 1 := by
  rw [om p hp.pos, hp.primeFactors, card_singleton]

lemma squareBound (n : Nat) (hn : 1 ≤ n) : n * n ≤ 4 ^ omega n * (totient n * totient n) := by
  have h := Nat.mul_le_mul (bound n hn) (bound n hn)
  rw [mul_mul_mul_comm, ← mul_pow] at h
  exact h

lemma gsp1 (p : Nat) : gspOrderPrime 1 p = p * (p - 1) * (p * p - 1) := by
  simp [gspOrderPrime, spFactorProd, pow_two, mul_comm p]

lemma gspMono (p : Nat) (hp : 2 ≤ p) : Monotone (fun d => gspOrderPrime d p) := by
  apply monotone_nat_of_le_succ
  intro d
  have h : 2 ≤ p ^ (2 * (d + 1)) := by
    calc
      2 ≤ p ^ 1 := by simpa using hp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  unfold gspOrderPrime
  rw [spFactorProd]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by nlinarith)))
    (Nat.le_mul_of_pos_right _ (by omega))

end OMA.P_mo_87378

open OMA.P_mo_87378 in
theorem OMA.solution : type_of% @OMA.S_mo_87378.main := by
  classical
  refine ⟨⟨?_, ?_, ?_, bound, ?_⟩, ⟨?_, splitCount, ?_, ?_⟩, ⟨squareBound, ?_, ?_⟩, ?_, ?_⟩
  · exact fun _ hp => omPrime (Nat.prime_def.mpr hp)
  · intro a b ha hb hab
    have hc : a.Coprime b := hab
    rw [om _ (Nat.mul_pos (by omega) (by omega)), om a (by omega), om b (by omega),
      hc.primeFactors_mul, card_union_of_disjoint hc.disjoint_primeFactors]
  · intro a b _ _ h
    simpa only [tot] using Nat.totient_mul (Nat.coprime_iff_gcd_eq_one.mpr h)
  · intro a b ha hb
    obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (b + 1)
    refine ⟨p, Nat.prime_def.mp hp, ?_⟩
    rw [omPrime hp, tot, Nat.totient_prime hp, pow_one, pow_one]
    exact (Nat.mul_lt_mul_of_lt_of_le (by omega : b < p) (by omega : p - 1 ≤ p) (by omega)).trans_le
      (Nat.le_mul_of_pos_left _ (by omega))
  · intro m u M
    simp [IsGL2, IsSplitCartan, IsNormSplitCartan, IsNonsplitCartan, isGL2Raw, mat2Det, and_assoc]
  · intro p hp
    letI : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
    exact ⟨normalCount p, glCount p, (gsp1 p).trans (glCount p).symm⟩
  · intro p u hp _ hu
    letI : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
    exact nonsplitCount p u hu
  · intro p e hp he
    have hp2 : 2 ≤ p := hp.1
    nth_rw 1 [show 2 * e = (2 * e - 2) + 2 by omega, pow_add]
    rw [← mul_assoc 4, mul_comm 4, mul_assoc]
    apply Nat.mul_le_mul_left
    rw [pow_two]
    have : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
    omega
  · intro D M _ h n hn
    rw [mul_pow, mul_assoc]
    exact (squareBound n hn).trans (Nat.mul_le_mul_left _ (h n hn))
  · intro d a b hd ha hb
    obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (2 * b + 2)
    have hp2 := hp.two_le
    refine ⟨p, Nat.prime_def.mp hp, ?_⟩
    rw [omPrime hp, pow_one, pow_one]
    have hl : b * (2 * (p * p - 1)) < gspOrderPrime 1 p := by
      rw [gsp1, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by have := Nat.le_mul_of_pos_right p (by omega : 0 < p - 1); omega)
        (by have := Nat.mul_le_mul hp2 hp2; omega)
    exact hl.trans_le ((gspMono p hp2 hd).trans (Nat.le_mul_of_pos_left _ (by omega)))
  · intro d a b hd ha hb
    obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (b + 2)
    letI : Fact p.Prime := ⟨hp⟩
    have hp2 := hp.two_le
    refine ⟨p, Nat.prime_def.mp hp, ?_⟩
    rw [omPrime hp, pow_one, pow_one, glCount p]
    have h₂ : p ≤ p ^ 4 := by
      simpa using (Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 1 ≤ 4))
    have hl : b * (p * (p - 1) * (p * p - 1)) < gspOrderPrime 2 p := by
      have h₄ : 0 < p ^ 3 := pow_pos hp.pos _
      have h₅ : 0 < p * (p - 1) * (p * p - 1) := by
        have := Nat.mul_le_mul hp2 hp2
        exact Nat.mul_pos (Nat.mul_pos hp.pos (by omega)) (by omega)
      have h₆ : gspOrderPrime 2 p = (p ^ 3 * (p ^ 4 - 1)) * (p * (p - 1) * (p * p - 1)) := by
        simp [gspOrderPrime, spFactorProd, show p ^ 2 = p * p by ring]
        ring
      rw [h₆]
      exact Nat.mul_lt_mul_of_pos_right (by have := Nat.le_mul_of_pos_left (p ^ 4 - 1) h₄; omega) h₅
    exact hl.trans_le ((gspMono p hp2 hd).trans (Nat.le_mul_of_pos_left _ (by omega)))
