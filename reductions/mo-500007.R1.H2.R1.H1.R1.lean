import OMAReductions.R_mo_500007_R1_H2_R1
import Mathlib

/-! Reduce the Wieferich mass to counts of primitive square factors of cyclotomic values. -/

-- Credit: @bigdegenenergy

open Finset ArithmeticFunction Polynomial

namespace OMA.R_mo_500007_R1_H2_R1_H1_R1

noncomputable section

-- Move the divisibility test to the cyclotomic factor at the multiplicative order.
private theorem modEq_iff_int_dvd (a p n : ℕ) :
    a ^ n ≡ 1 [MOD p] ↔ (p : ℤ) ∣ (a : ℤ) ^ n - 1 := by
  rw [← Nat.ModEq.comm, Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_one]

private theorem dvd_at_order {a p : ℕ} (hp : p.Prime) (ha : (a : ZMod p) ≠ 0) :
    a ^ (p - 1) ≡ 1 [MOD p ^ 2] ↔
      (p : ℤ) ^ 2 ∣ (a : ℤ) ^ orderOf (a : ZMod p) - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let d := orderOf (a : ZMod p)
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun hd ↦ orderOf_eq_zero_iff_eq_zero.mp hd |> ha
  obtain ⟨m, hm⟩ := ZMod.orderOf_dvd_card_sub_one ha
  change p - 1 = d * m at hm
  have hmpos : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this, Nat.sub_eq_zero_iff_le, hp.one_lt.not_ge] at hm
  have hmlt : m < p := by
    have h : m ≤ d * m := Nat.le_mul_of_pos_left m hdpos
    omega
  have hmN : ¬ p ∣ m := fun h ↦ (Nat.le_of_dvd hmpos h).not_gt hmlt
  have hmI : ¬ (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hmN
  have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hmod : a ^ d ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
    exact pow_orderOf_eq_one _
  have hdvd : (p : ℤ) ∣ (a : ℤ) ^ d - 1 := (modEq_iff_int_dvd a p d).mp hmod
  have hndvd : ¬ (p : ℤ) ∣ (a : ℤ) ^ d := by
    intro h
    have hone : (p : ℤ) ∣ 1 := by simpa only [sub_sub_cancel] using dvd_sub h hdvd
    exact hprime.not_isUnit (isUnit_of_dvd_one hone)
  have hmult : emultiplicity (p : ℤ) (((a : ℤ) ^ d) ^ m - 1) =
      emultiplicity (p : ℤ) ((a : ℤ) ^ d - 1) := by
    simpa only [one_pow] using emultiplicity_pow_sub_pow_of_prime hprime hdvd hndvd hmI
  change a ^ (p - 1) ≡ 1 [MOD p ^ 2] ↔ (p : ℤ) ^ 2 ∣ (a : ℤ) ^ d - 1
  rw [modEq_iff_int_dvd, Nat.cast_pow, hm, pow_mul, pow_dvd_iff_le_emultiplicity,
    pow_dvd_iff_le_emultiplicity, hmult]

private theorem wieferich_ne_zero {a p : ℕ} (hp : p.Prime)
    (hw : a ^ (p - 1) ≡ 1 [MOD p ^ 2]) : (a : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h : a ^ (p - 1) ≡ 1 [MOD p] := hw.of_dvd (by simp [pow_two])
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at h
  intro hz
  rw [hz, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)] at h
  exact zero_ne_one h

private theorem wieferich_iff {a p : ℕ} (hp : p.Prime) :
    a ^ (p - 1) ≡ 1 [MOD p ^ 2] ↔
      (a : ZMod p) ≠ 0 ∧ (p : ℤ) ^ 2 ∣ (a : ℤ) ^ orderOf (a : ZMod p) - 1 :=
  ⟨fun h ↦ ⟨wieferich_ne_zero hp h, (dvd_at_order hp (wieferich_ne_zero hp h)).mp h⟩,
    fun ⟨ha, hdvd⟩ ↦ (dvd_at_order hp ha).mpr hdvd⟩

private theorem eval_cyclotomic_prod (a : ℤ) {n : ℕ} (hn : 0 < n) :
    (∏ r ∈ n.divisors, (cyclotomic r ℤ).eval a) = a ^ n - 1 := by
  simpa only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] using
    congrArg (eval a) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)

private theorem dvd_cyclotomic_at_order {a p : ℕ} (hp : p.Prime) (ha : (a : ZMod p) ≠ 0) :
    (p : ℤ) ^ 2 ∣ (a : ℤ) ^ orderOf (a : ZMod p) - 1 ↔
      (p : ℤ) ^ 2 ∣ (cyclotomic (orderOf (a : ZMod p)) ℤ).eval a := by
  let : Fact p.Prime := ⟨hp⟩
  let d := orderOf (a : ZMod p)
  have hd : 0 < d := Nat.pos_of_ne_zero (fun h ↦ ha (orderOf_eq_zero_iff_eq_zero.mp h))
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hrest : ¬ (p : ℤ) ∣ ∏ r ∈ d.properDivisors, (cyclotomic r ℤ).eval a := by
    apply hp'.not_dvd_finsetProd
    intro r hr hrdiv
    have hrlt := (Nat.mem_properDivisors.mp hr).2
    have hrpos := Nat.pos_of_mem_properDivisors hr
    have heval : (p : ℤ) ∣ (a : ℤ) ^ r - 1 := by
      rw [← eval_cyclotomic_prod (a : ℤ) hrpos]
      exact hrdiv.trans (dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hrpos.ne'⟩))
    have heq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr heval
    push_cast at heq
    have hdiv : d ∣ r := orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp heq)
    exact (Nat.le_of_dvd hrpos hdiv).not_gt hrlt
  change (p : ℤ) ^ 2 ∣ (a : ℤ) ^ d - 1 ↔ (p : ℤ) ^ 2 ∣ (cyclotomic d ℤ).eval a
  rw [← eval_cyclotomic_prod (a : ℤ) hd, ← Nat.cons_self_properDivisors hd.ne', prod_cons,
    pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, emultiplicity_mul hp',
    emultiplicity_eq_zero.mpr hrest, add_zero]


-- The mean of the normalized counts is small at arbitrarily large cutoffs.
open Classical in
def H1 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N,
    (∑ j ∈ range k, ((j : ℝ) + 1) / (2 : ℝ)^j *
      (((Ico (2 ^ j) (2 ^ (j + 1))).filter fun p ↦
        let d := orderOf (a : ZMod p)
        p.Prime ∧ (a : ZMod p) ≠ 0 ∧ p < (d * (Nat.log 2 d + 1)) ^ 2 ∧
          (p : ℤ) ^ 2 ∣ (cyclotomic d ℤ).eval a).card : ℝ)) ≤ ε * k

-- Uniform bound for the weighted mass of the small orders.
open Classical in
def H2 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ m : ℕ,
    (∑ p ∈ range m,
      if p.Prime ∧ (∃ d : ℕ, 0 < d ∧ (d * (Nat.log 2 d + 1)) ^ 2 ≤ p ∧ p ∣ a ^ d - 1)
      then Real.log p / p else 0) ≤ 2 * Real.log a

theorem main : H1 → H2 → OMA.R_mo_500007_R1_H2_R1.H1 := by
  classical
  let cutoff (d : ℕ) : ℕ := (d * (Nat.log 2 d + 1)) ^ 2
  let lowOrder (a p : ℕ) : Prop :=
    ∃ d : ℕ, 0 < d ∧ cutoff d ≤ p ∧ p ∣ a ^ d - 1
  let lowMass (a m : ℕ) : ℝ :=
    ∑ p ∈ range m, if p.Prime ∧ lowOrder a p then Real.log p / p else 0
  let wieferich (a : ℕ) : Set ℕ :=
    {p | p.Prime ∧ a ^ (p - 1) ≡ 1 [MOD p ^ 2]}
  have cutoff_mono : Monotone cutoff := by
    intro d e hde
    unfold cutoff
    gcongr

  have lowOrder_iff {a p : ℕ} (hp : p.Prime) (ha : (a : ZMod p) ≠ 0) :
      lowOrder a p ↔ cutoff (orderOf (a : ZMod p)) ≤ p := by
    let : Fact p.Prime := ⟨hp⟩
    have haN : 0 < a := Nat.pos_of_ne_zero fun h ↦ ha (by simp [h])
    have hmod (d : ℕ) : p ∣ a ^ d - 1 ↔ (a : ZMod p) ^ d = 1 := by
      rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow d a haN), Nat.ModEq.comm,
        ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
    constructor
    · rintro ⟨e, he, hcut, hdvd⟩
      exact (cutoff_mono (Nat.le_of_dvd he (orderOf_dvd_of_pow_eq_one ((hmod e).mp hdvd)))).trans hcut
    · intro hcut
      exact ⟨orderOf (a : ZMod p),
        Nat.pos_of_ne_zero (fun h ↦ ha (orderOf_eq_zero_iff_eq_zero.mp h)), hcut,
        (hmod _).mpr (pow_orderOf_eq_one _)⟩

  let primitiveSquare (a p : ℕ) : Prop :=
    p.Prime ∧ (a : ZMod p) ≠ 0 ∧ p < cutoff (orderOf (a : ZMod p)) ∧
      (p : ℤ) ^ 2 ∣ (cyclotomic (orderOf (a : ZMod p)) ℤ).eval a

  have primitive_square_iff (a p : ℕ) :
      primitiveSquare a p ↔ p ∈ wieferich a ∧ ¬ lowOrder a p := by
    constructor
    · rintro ⟨hp, ha, hcut, hs⟩
      exact ⟨⟨hp, (wieferich_iff hp).mpr ⟨ha, (dvd_cyclotomic_at_order hp ha).mpr hs⟩⟩,
        fun h ↦ hcut.not_ge ((lowOrder_iff hp ha).mp h)⟩
    · rintro ⟨⟨hp, hw⟩, hn⟩
      obtain ⟨ha, hd⟩ := (wieferich_iff hp).mp hw
      exact ⟨hp, ha, lt_of_not_ge (fun h ↦ hn ((lowOrder_iff hp ha).mpr h)),
        (dvd_cyclotomic_at_order hp ha).mp hd⟩

  -- The normalized counts of large-order primitive square factors on dyadic blocks.
  let block (a j : ℕ) : Finset ℕ := by
    exact (Ico (2 ^ j) (2 ^ (j + 1))).filter (primitiveSquare a)

  have block_eq (a j : ℕ) :
      block a j = (Ico (2 ^ j) (2 ^ (j + 1))).filter
        (fun p ↦ p ∈ wieferich a ∧ ¬ lowOrder a p) := by
    classical
    ext p
    simp only [block, mem_filter, primitive_square_iff]

  let blockWeight (a j : ℕ) : ℝ :=
    ((j : ℝ) + 1) / (2 : ℝ) ^ j * ((block a j).card : ℝ)

  let highWeight (a p : ℕ) : ℝ := by
    exact if p ∈ wieferich a ∧ ¬ lowOrder a p then Real.log p / p else 0

  -- Sum the contributions of the disjoint dyadic blocks.
  have dyadic_sum (a k : ℕ) :
      (∑ p ∈ range ((2 : ℕ) ^ k), highWeight a p) =
        ∑ j ∈ range k, ∑ p ∈ block a j, Real.log p / p := by
    classical
    induction k with
    | zero => simp [highWeight, wieferich]
    | succ k ih =>
        rw [sum_range_succ, ← ih, ← sum_range_add_sum_Ico _ (show (2 : ℕ) ^ k ≤ 2 ^ (k + 1) by
          exact pow_le_pow_right₀ (by decide) (Nat.le_succ k))]
        simp [block_eq, sum_filter, highWeight]

  have block_bound (a j : ℕ) :
      (∑ p ∈ block a j, Real.log p / p) ≤ Real.log 2 * blockWeight a j := by
    classical
    have hconst : 0 ≤ Real.log 2 * ((j : ℝ) + 1) := by positivity
    calc
      _ ≤ ∑ _p ∈ block a j, (Real.log 2 * ((j : ℝ) + 1)) / (2 : ℝ) ^ j := by
        apply sum_le_sum
        intro p hp
        rw [block_eq] at hp
        have hi := mem_Ico.mp (mem_filter.mp hp).1
        have hp0 : 0 < p := (by positivity : 0 < (2 : ℕ) ^ j).trans_le hi.1
        have hlog : Real.log (p : ℝ) ≤ Real.log 2 * ((j : ℝ) + 1) := by
          have h := Real.log_le_log (show (0 : ℝ) < p by exact_mod_cast hp0)
            (show (p : ℝ) ≤ (2 : ℝ) ^ (j + 1) by exact_mod_cast hi.2.le)
          rw [Real.log_pow, Nat.cast_add, Nat.cast_one, mul_comm] at h
          exact h
        have hbase : (2 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast hi.1
        exact (div_le_div_of_nonneg_right hlog p.cast_nonneg).trans
          (div_le_div_of_nonneg_left hconst (by positivity) hbase)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        unfold blockWeight
        ring

  have full_bound (a m : ℕ) :
      (∑ p ∈ range m, (wieferich a).indicator (fun p ↦ vonMangoldt p / (p : ℝ)) p) ≤
      lowMass a m + ∑ p ∈ range m, highWeight a p := by
    classical
    dsimp only [lowMass]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    by_cases hw : p ∈ wieferich a
    · have hp : p.Prime := hw.1
      rw [Set.indicator_of_mem hw, vonMangoldt_apply_prime hp]
      by_cases hl : lowOrder a p <;> simp [highWeight, hp, hw, hl]
    · rw [Set.indicator_of_notMem hw]
      simp only [highWeight, hw, false_and, if_false, add_zero]
      split_ifs with hl
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hl.1.one_le)) p.cast_nonneg
      · exact le_rfl

  intro hhigh hlow a ha η hη N
  let C := 2 * Real.log (a : ℝ)
  have hC (m : ℕ) : lowMass a m ≤ C := hlow a ha m
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscale : 0 < η / 2 * Real.log 2 := by positivity
  obtain ⟨L, hL⟩ := exists_nat_ge (C / (η / 2 * Real.log 2))
  obtain ⟨k, hk, hsum⟩ := hhigh a ha (η / 2) (by positivity) (max L N)
  change (∑ j ∈ range k, blockWeight a j) ≤ η / 2 * k at hsum
  have hNL : N ≤ k := (le_max_right L N).trans hk
  have hLk : (L : ℝ) ≤ k := by exact_mod_cast (le_max_left L N).trans hk
  have hconst : C ≤ η / 2 * Real.log 2 * k := by
    rw [mul_comm (η / 2 * Real.log 2)]
    exact (div_le_iff₀ hscale).mp (hL.trans hLk)
  refine ⟨2 ^ k, hNL.trans (Nat.lt_two_pow_self).le, ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  calc
    _ ≤ lowMass a (2 ^ k) + ∑ p ∈ range (2 ^ k), highWeight a p := full_bound a _
    _ ≤ C + Real.log 2 * (∑ j ∈ range k, blockWeight a j) := by
      rw [dyadic_sum, mul_sum]
      exact add_le_add (hC _) (sum_le_sum (fun j _ ↦ block_bound a j))
    _ ≤ η * ((k : ℝ) * Real.log 2) := by
      have hh := mul_le_mul_of_nonneg_left hsum hlog2.le
      linear_combination hconst + hh

end

end OMA.R_mo_500007_R1_H2_R1_H1_R1
