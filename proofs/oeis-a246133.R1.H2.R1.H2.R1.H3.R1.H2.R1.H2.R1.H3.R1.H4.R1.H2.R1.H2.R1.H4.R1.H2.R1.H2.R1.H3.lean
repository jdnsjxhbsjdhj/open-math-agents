import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
# Proof of oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3
(Exact base-5 mod-125 digit constraints for `centralBinom m ≡ 2 [MOD 125]`)

Proof outline:
1. Using the 5-free factorial product `prod5 n = ∏_{j < n} (5j+1)(5j+2)(5j+3)(5j+4)`, we have
   `(5 * n)! = 5 ^ n * n ! * prod5 n` and `(prod5 n : ZMod 125) = 24 ^ n`, which cancels the
   unit `24 ^ (2 * q)` to give `(centralBinom (5 * q) : ZMod 125) = (centralBinom q : ZMod 125)`.
2. For `d ∈ {0, 1, 2}`, the central binomial recurrence gives
   `(centralBinom (5 * q + d) : ZMod 125) = stepFactor d (q % 25) * (centralBinom q : ZMod 125)`.
3. Since `116 : ZMod 125` generates the order-25 subgroup `1 + 5 ZMod 125` with `116 ^ 11 = 16`,
   `116 ^ 22 = 6`, and every `stepFactor d (g1 + 5 * g2)` (`d, g1, g2 ≤ 2`) matching
   `2 ^ (if d = 1 then 1 else 0) * 116 ^ (22 * (if d = 2 then 1 else 0) + term d g1 g2)`,
   strong induction on `m` yields
     `(centralBinom m : ZMod 125) = 2 ^ w1 * 116 ^ (22 * w2 + 2 * ∑ g_i g_{i+1} + 5 * S)`.
4. Reducing `centralBinom m = 2` in `ZMod 125` to `ZMod 5` forces `w1 % 4 = 1`, so
   `2 ^ w1 = 2 * 116 ^ (11 * k)` and `116 ^ (2 * (3 * k + A) + 5 * (k + 4 * w2 + S)) = 1`,
   forcing `25 ∣ 2 * (3 * k + A) + 5 * (k + 4 * w2 + S)` and hence both divisibilities.
-/

namespace OeisA246133Base5

open Nat Finset

private def prod5 : ℕ → ℕ
  | 0 => 1
  | n + 1 => prod5 n * ((5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4))

private lemma factorial_five_mul (n : ℕ) : (5 * n)! = 5 ^ n * n ! * prod5 n := by
  induction n with
  | zero => simp [prod5]
  | succ n ih =>
    have h5 : 5 * (n + 1) = 5 * n + 5 := by ring
    rw [h5, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ, ih]
    simp only [prod5, pow_succ, Nat.factorial_succ]
    ring

private lemma prod5_zmod (n : ℕ) : (prod5 n : ZMod 125) = (24 : ZMod 125) ^ n := by
  induction n with
  | zero => simp [prod5]
  | succ n ih =>
    simp only [prod5, Nat.cast_mul, ih, pow_succ]
    congr 1
    have hid : (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) =
        24 + 125 * (5 * n ^ 4 + 10 * n ^ 3 + 7 * n ^ 2 + 2 * n) := by ring
    have hc := congrArg (Nat.cast : ℕ → ZMod 125) hid
    have h125 : ((125 : ℕ) : ZMod 125) = 0 := ZMod.natCast_self 125
    push_cast at hc ⊢
    rw [show (125 : ZMod 125) = 0 from h125, zero_mul, add_zero] at hc
    exact hc

private lemma centralBinom_mul_fact_sq (n : ℕ) :
    n ! * n ! * centralBinom n = (2 * n)! := by
  have h := Nat.add_choose_mul_factorial_mul_factorial n n
  rw [show n + n = 2 * n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  linarith

private lemma centralBinom_five_mul_zmod (q : ℕ) :
    (centralBinom (5 * q) : ZMod 125) = (centralBinom q : ZMod 125) := by
  have h1 := centralBinom_mul_fact_sq (5 * q)
  have h2 := centralBinom_mul_fact_sq q
  have hf1 := factorial_five_mul q
  have hf2 := factorial_five_mul (2 * q)
  have h10 : 2 * (5 * q) = 5 * (2 * q) := by ring
  rw [h10, hf2, ← h2, hf1] at h1
  have hnat : (5 ^ (2 * q) * q ! * q !) * (prod5 q * prod5 q * centralBinom (5 * q)) =
      (5 ^ (2 * q) * q ! * q !) * (centralBinom q * prod5 (2 * q)) := by
    have hp2 : 5 ^ (2 * q) = 5 ^ q * 5 ^ q := by rw [two_mul, pow_add]
    rw [hp2] at h1 ⊢
    linarith
  have hpos : 0 < 5 ^ (2 * q) * q ! * q ! :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (Nat.factorial_pos q)) (Nat.factorial_pos q)
  have hcancel := Nat.eq_of_mul_eq_mul_left hpos hnat
  have hz := congrArg (Nat.cast : ℕ → ZMod 125) hcancel
  push_cast at hz
  rw [prod5_zmod q, prod5_zmod (2 * q)] at hz
  have hpow : (24 : ZMod 125) ^ (2 * q) = (24 : ZMod 125) ^ q * (24 : ZMod 125) ^ q := by
    rw [two_mul, pow_add]
  rw [hpow] at hz
  have hu24 : IsUnit (24 : ZMod 125) := (ZMod.isUnit_iff_coprime 24 125).2 (by decide)
  have hu : IsUnit ((24 : ZMod 125) ^ q * (24 : ZMod 125) ^ q) := (hu24.pow q).mul (hu24.pow q)
  apply hu.mul_left_cancel
  linear_combination hz

private lemma centralBinom_five_mul_add_one (q : ℕ) :
    (centralBinom (5 * q + 1) : ZMod 125) =
      2 * (1 + 5 * (q : ZMod 125) - 25 * (q : ZMod 125) ^ 2) * (centralBinom q : ZMod 125) := by
  have hrec := Nat.succ_mul_centralBinom_succ (5 * q)
  have hz := congrArg (Nat.cast : ℕ → ZMod 125) hrec
  push_cast at hz
  rw [centralBinom_five_mul_zmod q] at hz
  have hu : IsUnit ((5 * (q : ZMod 125) + 1)) := by
    refine isUnit_iff_exists_inv.mpr ⟨1 - 5 * (q : ZMod 125) + 25 * (q : ZMod 125) ^ 2, ?_⟩
    have h125 : (125 : ZMod 125) = 0 := ZMod.natCast_self 125
    linear_combination (q : ZMod 125) ^ 3 * h125
  apply hu.mul_left_cancel
  have h125 : (125 : ZMod 125) = 0 := ZMod.natCast_self 125
  linear_combination hz + (2 * (q : ZMod 125) ^ 3 * (centralBinom q : ZMod 125)) * h125

private lemma centralBinom_five_mul_add_two (q : ℕ) :
    (centralBinom (5 * q + 2) : ZMod 125) =
      6 * (1 + 110 * (q : ZMod 125) + 50 * (q : ZMod 125) ^ 2) * (centralBinom q : ZMod 125) := by
  have hrec := Nat.succ_mul_centralBinom_succ (5 * q + 1)
  have hz := congrArg (Nat.cast : ℕ → ZMod 125) hrec
  push_cast at hz
  rw [centralBinom_five_mul_add_one q] at hz
  have hu : IsUnit ((5 * (q : ZMod 125) + 2)) := by
    refine isUnit_iff_exists_inv.mpr ⟨63 + 30 * (q : ZMod 125) + 50 * (q : ZMod 125) ^ 2, ?_⟩
    have h125 : (125 : ZMod 125) = 0 := ZMod.natCast_self 125
    linear_combination (1 + 3 * (q : ZMod 125) + 2 * (q : ZMod 125) ^ 2 + 2 * (q : ZMod 125) ^ 3) * h125
  apply hu.mul_left_cancel
  have h125 : (125 : ZMod 125) = 0 := ZMod.natCast_self 125
  linear_combination hz +
    ((-10 * (q : ZMod 125) - 32 * (q : ZMod 125) ^ 2 - 20 * (q : ZMod 125) ^ 3) * (centralBinom q : ZMod 125)) * h125

private def stepExp (d g1 g2 : ℕ) : ℕ :=
  2 * d * g1 + 5 * (2 * d * g2 + d * g1 * (3 * d * g1 + 4 * g1 + 4 * d + 1))

private lemma pow_116_25 : (116 : ZMod 125) ^ 25 = 1 := by decide

private lemma pow_116_mod (a : ℕ) : (116 : ZMod 125) ^ a = (116 : ZMod 125) ^ (a % 25) := by
  conv_lhs => rw [← Nat.div_add_mod a 25]
  rw [pow_add, pow_mul, pow_116_25, one_pow, one_mul]

private lemma pow_116_eq_one_iff (a : ℕ) : (116 : ZMod 125) ^ a = 1 ↔ 25 ∣ a := by
  rw [pow_116_mod, Nat.dvd_iff_mod_eq_zero]
  have hlt : a % 25 < 25 := Nat.mod_lt a (by decide)
  set r := a % 25
  interval_cases r <;> decide

private lemma step_one_match (g1 g2 : ℕ) (h1 : g1 ≤ 2) (h2 : g2 ≤ 2) :
    (1 + 5 * ((g1 + 5 * g2 : ℕ) : ZMod 125) - 25 * ((g1 + 5 * g2 : ℕ) : ZMod 125) ^ 2) =
      (116 : ZMod 125) ^ (stepExp 1 g1 g2) := by
  rw [pow_116_mod]
  interval_cases g1 <;> interval_cases g2 <;> decide

private lemma step_two_match (g1 g2 : ℕ) (h1 : g1 ≤ 2) (h2 : g2 ≤ 2) :
    6 * (1 + 110 * ((g1 + 5 * g2 : ℕ) : ZMod 125) + 50 * ((g1 + 5 * g2 : ℕ) : ZMod 125) ^ 2) =
      (116 : ZMod 125) ^ (22 + stepExp 2 g1 g2) := by
  rw [pow_116_mod]
  interval_cases g1 <;> interval_cases g2 <;> decide

private lemma digit_le_two_of_all (m : ℕ) (h : ∀ d ∈ digits 5 m, d ≤ 2) (i : ℕ) :
    m / 5 ^ i % 5 ≤ 2 := by
  induction i generalizing m with
  | zero =>
    simp only [pow_zero, Nat.div_one]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · exact h (m % 5) (by rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm)]; simp)
  | succ i ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hq : ∀ d ∈ digits 5 (m / 5), d ≤ 2 := fun d hd => by
        apply h d
        rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm)]
        exact List.mem_cons_of_mem _ hd
      have hdiv : m / 5 ^ (i + 1) = (m / 5) / 5 ^ i := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hdiv]
      exact ih (m / 5) hq

private lemma cast_mod25_eq (q : ℕ) :
    (5 : ZMod 125) * (q : ZMod 125) = (5 : ZMod 125) * ((q % 5 + 5 * (q / 5 % 5) : ℕ) : ZMod 125) := by
  have hdiv : q = 25 * (q / 25) + (q % 5 + 5 * (q / 5 % 5)) := by omega
  have hc := congrArg (Nat.cast : ℕ → ZMod 125) hdiv
  push_cast at hc ⊢
  have h125 : (125 : ZMod 125) = 0 := ZMod.natCast_self 125
  rw [hc]
  linear_combination ((q / 25 : ℕ) : ZMod 125) * h125

private lemma cast_mod5_sq_eq (q : ℕ) :
    (25 : ZMod 125) * (q : ZMod 125) ^ 2 =
      (25 : ZMod 125) * ((q % 5 + 5 * (q / 5 % 5) : ℕ) : ZMod 125) ^ 2 := by
  have hdiv : q = 25 * (q / 25) + (q % 5 + 5 * (q / 5 % 5)) := by omega
  have hc := congrArg (Nat.cast : ℕ → ZMod 125) hdiv
  push_cast at hc ⊢
  have h125 : (125 : ZMod 125) = 0 := ZMod.natCast_self 125
  rw [hc]
  linear_combination (125 * ((q / 25 : ℕ) : ZMod 125) ^ 2 +
    10 * ((q / 25 : ℕ) : ZMod 125) * (((q % 5 : ℕ) : ZMod 125) + 5 * ((q / 5 % 5 : ℕ) : ZMod 125))) * h125

private lemma centralBinom_zmod125_formula :
    ∀ m : ℕ, (∀ d ∈ digits 5 m, d ≤ 2) →
      let D := digits 5 m
      let g i := m / 5 ^ i % 5
      let r := range D.length
      (centralBinom m : ZMod 125) =
        (2 : ZMod 125) ^ (D.count 1) *
          (116 : ZMod 125) ^ (22 * D.count 2 + ∑ i ∈ r, stepExp (g i) (g (i + 1)) (g (i + 2))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [digits_zero, centralBinom_zero]
    · set q := m / 5
      set d := m % 5
      have hm_eq : m = 5 * q + d := (Nat.div_add_mod m 5).symm
      have hq_lt : q < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide)
      have hdig : digits 5 m = d :: digits 5 q := Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm0)
      have hd_le : d ≤ 2 := hm d (by rw [hdig]; simp)
      have hq_all : ∀ x ∈ digits 5 q, x ≤ 2 := fun x hx => hm x (by rw [hdig]; exact List.mem_cons_of_mem _ hx)
      have hih := ih q hq_lt hq_all
      dsimp only at hih ⊢
      have hg0 : m / 5 ^ 0 % 5 = d := by simp [d]
      have hg_succ : ∀ i, m / 5 ^ (i + 1) % 5 = q / 5 ^ i % 5 := fun i => by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      have hg1 : q % 5 ≤ 2 := by simpa using digit_le_two_of_all q hq_all 0
      have hg2 : q / 5 % 5 ≤ 2 := by simpa using digit_le_two_of_all q hq_all 1
      have hlen : (digits 5 m).length = (digits 5 q).length + 1 := by rw [hdig, List.length_cons]
      have hsum : ∑ i ∈ range (digits 5 m).length,
            stepExp (m / 5 ^ i % 5) (m / 5 ^ (i + 1) % 5) (m / 5 ^ (i + 2) % 5) =
          stepExp d (q % 5) (q / 5 % 5) +
            ∑ i ∈ range (digits 5 q).length,
              stepExp (q / 5 ^ i % 5) (q / 5 ^ (i + 1) % 5) (q / 5 ^ (i + 2) % 5) := by
        rw [hlen, Finset.sum_range_succ', add_comm]
        congr 1
        · rw [hg0, hg_succ 0, hg_succ 1]; simp
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [hg_succ i, hg_succ (i + 1), hg_succ (i + 2)]
      have hcnt1 : (digits 5 m).count 1 = (digits 5 q).count 1 + (if d = 1 then 1 else 0) := by
        rw [hdig, List.count_cons]; split_ifs <;> simp_all
      have hcnt2 : (digits 5 m).count 2 = (digits 5 q).count 2 + (if d = 2 then 1 else 0) := by
        rw [hdig, List.count_cons]; split_ifs <;> simp_all
      rw [hsum, hcnt1, hcnt2]
      have hq_lin := cast_mod25_eq q
      have hq_sq := cast_mod5_sq_eq q
      interval_cases d
      · -- d = 0
        have hm5 : m = 5 * q := by omega
        rw [hm5, centralBinom_five_mul_zmod q, hih]
        simp [stepExp]
      · -- d = 1
        have hm5 : m = 5 * q + 1 := by omega
        rw [hm5, centralBinom_five_mul_add_one q, hih]
        have hstep : (1 + 5 * (q : ZMod 125) - 25 * (q : ZMod 125) ^ 2) =
            (116 : ZMod 125) ^ (stepExp 1 (q % 5) (q / 5 % 5)) := by
          rw [hq_lin, hq_sq]
          exact step_one_match (q % 5) (q / 5 % 5) hg1 hg2
        rw [hstep]
        simp only [↓reduceIte, show (1 : ℕ) ≠ 2 by decide, add_zero, pow_add, pow_one]
        ring
      · -- d = 2
        have hm5 : m = 5 * q + 2 := by omega
        rw [hm5, centralBinom_five_mul_add_two q, hih]
        have hstep : 6 * (1 + 110 * (q : ZMod 125) + 50 * (q : ZMod 125) ^ 2) =
            (116 : ZMod 125) ^ (22 + stepExp 2 (q % 5) (q / 5 % 5)) := by
          have h110 : (110 : ZMod 125) * (q : ZMod 125) =
              (110 : ZMod 125) * ((q % 5 + 5 * (q / 5 % 5) : ℕ) : ZMod 125) := by
            linear_combination 22 * hq_lin
          have h50 : (50 : ZMod 125) * (q : ZMod 125) ^ 2 =
              (50 : ZMod 125) * ((q % 5 + 5 * (q / 5 % 5) : ℕ) : ZMod 125) ^ 2 := by
            linear_combination 2 * hq_sq
          rw [h110, h50]
          exact step_two_match (q % 5) (q / 5 % 5) hg1 hg2
        rw [hstep]
        simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide, add_zero, Nat.mul_add, pow_add]
        ring

end OeisA246133Base5

theorem OMA.solution :
    OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  open Nat Finset OeisA246133Base5 in
  intro m hm hcb
  dsimp only
  set D := digits 5 m
  set g : ℕ → ℕ := fun i => m / 5 ^ i % 5
  set r := range D.length
  set w1 := D.count 1
  set w2 := D.count 2
  set k := (w1 - 1) / 4
  set A := w2 + ∑ i ∈ r, g i * g (i + 1)
  set S := ∑ i ∈ r, (2 * g i * g (i + 2) +
    g i * g (i + 1) * (3 * g i * g (i + 1) + 4 * g (i + 1) + 4 * g i + 1))
  have hcb_z : (centralBinom m : ZMod 125) = 2 := by
    rw [← ZMod.natCast_eq_natCast_iff] at hcb
    simpa using hcb
  have hform := centralBinom_zmod125_formula m hm
  dsimp only at hform
  rw [hcb_z] at hform
  have hsum_step : ∑ i ∈ r, stepExp (g i) (g (i + 1)) (g (i + 2)) =
      2 * (∑ i ∈ r, g i * g (i + 1)) + 5 * S := by
    simp only [stepExp, S, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  rw [hsum_step] at hform
  -- Step 1: reduce mod 5 to get w1 % 4 = 1
  have hw1_mod4 : w1 % 4 = 1 := by
    have h5 := congrArg (ZMod.castHom (by decide : 5 ∣ 125) (ZMod 5)) hform
    simp only [map_mul, map_pow, map_ofNat] at h5
    have h116 : (116 : ZMod 5) = 1 := by decide
    rw [h116, one_pow, mul_one] at h5
    have h2_4 : (2 : ZMod 5) ^ 4 = 1 := by decide
    have h2_mod : (2 : ZMod 5) ^ w1 = (2 : ZMod 5) ^ (w1 % 4) := by
      conv_lhs => rw [← Nat.div_add_mod w1 4]
      rw [pow_add, pow_mul, h2_4, one_pow, one_mul]
    rw [h2_mod] at h5
    have hlt : w1 % 4 < 4 := Nat.mod_lt w1 (by decide)
    set rem := w1 % 4
    interval_cases rem
    · exact absurd h5 (by decide)
    · rfl
    · exact absurd h5 (by decide)
    · exact absurd h5 (by decide)
  -- Step 2: substitute w1 = 4 * k + 1 and cancel unit 2 in ZMod 125
  have hw1_eq : w1 = 4 * k + 1 := by omega
  have h16_eq : (2 : ZMod 125) ^ 4 = (116 : ZMod 125) ^ 11 := by decide
  have h2pow : (2 : ZMod 125) ^ w1 = 2 * (116 : ZMod 125) ^ (11 * k) := by
    rw [hw1_eq, pow_succ, pow_mul, h16_eq, ← pow_mul, mul_comm]
  rw [h2pow, mul_assoc, ← pow_add] at hform
  have hu2 : IsUnit (2 : ZMod 125) := (ZMod.isUnit_iff_coprime 2 125).2 (by decide)
  have h116_one : (116 : ZMod 125) ^ (11 * k + (22 * w2 + (2 * ∑ i ∈ r, g i * g (i + 1) + 5 * S))) = 1 :=
    hu2.mul_left_cancel (hform.symm.trans (mul_one _).symm)
  have hdvd25 : 25 ∣ 11 * k + (22 * w2 + (2 * ∑ i ∈ r, g i * g (i + 1) + 5 * S)) :=
    (pow_116_eq_one_iff _).mp h116_one
  have hexp_eq : 11 * k + (22 * w2 + (2 * ∑ i ∈ r, g i * g (i + 1) + 5 * S)) =
      2 * (3 * k + A) + 5 * (k + 4 * w2 + S) := by
    dsimp only [A]; ring
  rw [hexp_eq] at hdvd25
  have hdvd5_A : 5 ∣ 3 * k + A := by
    obtain ⟨t, ht⟩ := hdvd25
    omega
  have hdvd5_S : 5 ∣ 2 * ((3 * k + A) / 5) + k + 4 * w2 + S := by
    obtain ⟨t, ht⟩ := hdvd25
    obtain ⟨qA, hqA⟩ := hdvd5_A
    have hdiv : (3 * k + A) / 5 = qA := by omega
    rw [hdiv]
    omega
  exact ⟨hw1_mod4, hdvd5_A, hdvd5_S⟩
