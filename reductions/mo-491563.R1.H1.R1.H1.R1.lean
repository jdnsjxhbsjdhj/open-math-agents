import OMAReductions.R_mo_491563_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
2-adic and 3-adic digit sieves and verified small-index reduction for the square case of
Z.-W. Sun's perfect-power conjecture on central trinomial coefficients (`mo-491563`).

Proved in this reduction:
1. Every central trinomial coefficient `T n` is odd.
2. Exact second-order expansion of `(1 + X + X^2)^(2 m)` over `ZMod 8`, yielding the complete
   binary transition laws `T (2 q) ≡ T q (mod 8)` and `T (2 q + 1) ≡ T q (mod 8)` for even `q`,
   and `T (2 q) ≡ 3 T q (mod 8)` and `T (2 q + 1) ≡ 7 T q (mod 8)` for odd `q`.
3. Closed-form mod-8 formula: `T n ≡ 3^c01 * 7^c11 (mod 8)` where `c01` and `c11` count adjacent
   little-endian binary digit pairs `(0, 1)` and `(1, 1)` in `Nat.digits 2 n`.
4. Complete 2-adic square sieve: if `T n = b^2`, both `c01` and `c11` are even (eliminating 3/4
   of all indices `n`, including `2^k`, `2^k + 1`, and `4^k - 1`).

The remaining square problem splits into four hypotheses:
- `H1`: exact mod-9 valuation-one law (`v_3(T n) = 1`) for single-`2` ternary indices without an
  adjacent `(2, 1)` pair.
- `H2`: local Lucas quadratic-residue obstruction for all `13 < n ≤ 20000` (twice Sun's bound).
- `H3`: open binary-ternary (`3 ∤ b`) square case for `n > 20000` passing the 2-adic and Lucas sieves.
- `H4`: open `9 ∣ T n` (`3 ∣ b`) square case for `n > 20000` passing the 2-adic, 3-adic, and Lucas sieves.
-/

namespace OMA.R_mo_491563_R1_H1_R1_H1_R1

open Polynomial Finset OMA.S_mo_491563

/-- Single-two ternary indices ending in `2` or lacking an adjacent little-endian `(2, 1)` pair
have `3` dividing `centralTrinomial n` to exact multiplicity one. -/
def H1 : Prop :=
  ∀ n : ℕ, (Nat.digits 3 n).count 2 = 1 →
    (n % 3 = 2 ∨ (2, 1) ∉ (Nat.digits 3 n).zip (Nat.digits 3 n).tail) →
    centralTrinomial n % 3 = 0 ∧ centralTrinomial n % 9 ≠ 0

/-- Every index `13 < n ≤ 20000` fails the local Lucas square test at some prime `p ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 < n → n ≤ 20000 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Remaining binary-ternary (`3 ∤ b`) square case above `20000` passing the 2-adic pair-parity
sieve and all local Lucas square tests. -/
def H3 : Prop :=
  ∀ n b : ℕ, 20000 < n → ¬ 3 ∣ b →
    2 ∉ Nat.digits 3 n →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (0, 1) →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (1, 1) →
    (∀ p : ℕ, p.Prime → p ≤ n →
      ∃ x : ZMod p, x ^ 2 = ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)) →
    centralTrinomial n ≠ b ^ 2

/-- Remaining `3 ∣ b` (`9 ∣ T n`) square case above `20000` passing the 2-adic pair-parity sieve,
the 3-adic valuation-one sieve, and all local Lucas square tests. -/
def H4 : Prop :=
  ∀ n b : ℕ, 20000 < n → 3 ∣ b →
    2 ∈ Nat.digits 3 n →
    (2 ≤ (Nat.digits 3 n).count 2 ∨
      (n % 3 ≠ 2 ∧ (2, 1) ∈ (Nat.digits 3 n).zip (Nat.digits 3 n).tail)) →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (0, 1) →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (1, 1) →
    (∀ p : ℕ, p.Prime → p ≤ n →
      ∃ x : ZMod p, x ^ 2 = ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)) →
    centralTrinomial n ≠ b ^ 2

lemma central_odd (n : ℕ) : centralTrinomial n % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn
      decide
    have hl : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    let r := n % 2
    have hr : r < 2 := Nat.mod_lt _ (by decide)
    have heq : 2 * (n / 2) + r = n := by dsimp only [r]; omega
    have h := OMA.R_mo_491563_R1_H1_R1.central_digit_mod (m := n / 2) Nat.prime_two hr
    rw [heq] at h
    change centralTrinomial n % 2 = (centralTrinomial (n / 2) * centralTrinomial r) % 2 at h
    have hor : r = 0 ∨ r = 1 := by dsimp only [r]; omega
    have h1 : centralTrinomial r = 1 := by
      rcases hor with h0 | h1
      · rw [h0, OMA.R_mo_491563_R1_H1_R1.a_0]
      · rw [h1, OMA.R_mo_491563_R1_H1_R1.a_1]
    rw [h1, mul_one] at h
    rw [h, ih (n / 2) hl]

private lemma p_sq (R : Type*) [CommSemiring R] :
    (1 + X + X^2 : R[X]) ^ 2 =
      expand R 2 (1 + X + X^2 : R[X]) + 2 * (X + X^2 + X^3 : R[X]) := by
  simp
  ring

private lemma q_sq_eight :
    (2 * (X + X^2 + X^3) : (ZMod 8)[X]) * (2 * (X + X^2 + X^3)) =
      4 * (expand (ZMod 8) 2 (1 + X + X^2 : (ZMod 8)[X]) * X^2) := by
  have h8 : (8 : (ZMod 8)[X]) = 0 := CharP.cast_eq_zero _ 8
  simp only [map_add, map_one, expand_X, map_pow]
  linear_combination (X^3 + X^4 + X^5 : (ZMod 8)[X]) * h8

private lemma even_mul_succ (m : ℕ) : ∃ k : ℕ, m * (m + 1) = 2 * k := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + m + 1, ?_⟩
    linarith

private lemma expand_eight (m : ℕ) :
    (1 + X + X^2 : (ZMod 8)[X]) ^ (2 * (m + 1)) =
      expand (ZMod 8) 2 ((1 + X + X^2 : (ZMod 8)[X]) ^ (m + 1)) +
      ((2 * (m + 1) : ℕ) : (ZMod 8)[X]) *
        (expand (ZMod 8) 2 ((1 + X + X^2 : (ZMod 8)[X]) ^ m) * (X + X^2 + X^3)) +
      ((2 * (m * (m + 1)) : ℕ) : (ZMod 8)[X]) *
        (expand (ZMod 8) 2 ((1 + X + X^2 : (ZMod 8)[X]) ^ m) * X^2) := by
  induction m with
  | zero =>
    simp [p_sq]
  | succ m ih =>
    have h8 : (8 : (ZMod 8)[X]) = 0 := CharP.cast_eq_zero _ 8
    have hq := q_sq_eight
    obtain ⟨k, hk⟩ := even_mul_succ m
    have hk_cast : ((m : (ZMod 8)[X]) * ((m : (ZMod 8)[X]) + 1)) = 2 * (k : (ZMod 8)[X]) := by
      have hc := congrArg (Nat.cast (R := (ZMod 8)[X])) hk
      push_cast at hc
      exact hc
    rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by omega, pow_add, ih, p_sq (ZMod 8)]
    rw [pow_succ (1 + X + X^2 : (ZMod 8)[X]) (m + 1),
      pow_succ (1 + X + X^2 : (ZMod 8)[X]) m]
    simp only [map_mul]
    push_cast
    generalize expand (ZMod 8) 2 ((1 + X + X^2 : (ZMod 8)[X]) ^ m) = E at *
    generalize expand (ZMod 8) 2 (1 + X + X^2 : (ZMod 8)[X]) = G at *
    generalize (X + X^2 + X^3 : (ZMod 8)[X]) = Q at *
    linear_combination ((m : (ZMod 8)[X]) + 1) * E * hq +
      4 * (E * X^2 * Q) * hk_cast + (k : (ZMod 8)[X]) * (E * X^2 * Q) * h8

private lemma append_bit_zero_raw (m : ℕ) :
    centralTrinomial (2 * (m + 1)) ≡
      centralTrinomial (m + 1) + 2 * (m + 1) ^ 2 * centralTrinomial m [MOD 8] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 8) (2 * (m + 1)), expand_eight,
    coeff_add, coeff_add, coeff_expand_mul' (by decide : 0 < 2),
    OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 8) (m + 1)]
  rw [mul_comm (((2 * (m + 1) : ℕ) : (ZMod 8)[X])), coeff_mul_natCast,
    mul_comm (((2 * (m * (m + 1)) : ℕ) : (ZMod 8)[X])), coeff_mul_natCast]
  rw [show 2 * (m + 1) = 2 * m + 2 by omega]
  rw [OMA.R_mo_491563_R1_H1_R1.coeff_expand_mul_unique (by decide : 0 < 2),
    OMA.R_mo_491563_R1_H1_R1.coeff_expand_mul_unique (by decide : 0 < 2),
    OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 8) m]
  · have hq2 : (X + X^2 + X^3 : (ZMod 8)[X]).coeff 2 = 1 := by
      simp [coeff_X, coeff_X_pow]
    rw [hq2]
    simp only [coeff_X_pow, if_true]
    push_cast
    ring
  · intro j hj _
    simp [coeff_X_pow, hj]
  · intro j hj hr
    by_cases hle : j ≤ 3
    · have hj0 : j = 0 := by omega
      subst hj0
      simp [coeff_X, coeff_X_pow]
    · have hdeg : (X + X^2 + X^3 : (ZMod 8)[X]).natDegree ≤ 3 := by compute_degree
      exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))

private lemma two_q_mul_p (R : Type*) [CommSemiring R] :
    2 * ((X + X^2 + X^3 : R[X]) * (1 + X + X^2)) =
      2 * (expand R 2 (1 + X + X^2) * X) + 4 * (X^2 + X^3 + X^4) := by
  simp
  ring

private lemma expand_eight_one (m : ℕ) :
    (1 + X + X^2 : (ZMod 8)[X]) ^ (2 * (m + 1) + 1) =
      expand (ZMod 8) 2 ((1 + X + X^2 : (ZMod 8)[X]) ^ (m + 1)) * (1 + X + X^2) +
      ((2 * (m + 1) : ℕ) : (ZMod 8)[X]) *
        (expand (ZMod 8) 2 ((1 + X + X^2 : (ZMod 8)[X]) ^ (m + 1)) * X) +
      ((4 * (m + 1) : ℕ) : (ZMod 8)[X]) *
        (expand (ZMod 8) 2 ((1 + X + X^2 : (ZMod 8)[X]) ^ m) * (X^2 + X^3 + X^4)) +
      ((2 * (m * (m + 1)) : ℕ) : (ZMod 8)[X]) *
        (expand (ZMod 8) 2 ((1 + X + X^2 : (ZMod 8)[X]) ^ m) * (X^2 + X^3 + X^4)) := by
  have hqp := two_q_mul_p (ZMod 8)
  rw [pow_succ, expand_eight, add_mul, add_mul]
  rw [pow_succ (1 + X + X^2 : (ZMod 8)[X]) m, map_mul]
  push_cast
  generalize expand (ZMod 8) 2 ((1 + X + X^2 : (ZMod 8)[X]) ^ m) = E at *
  generalize expand (ZMod 8) 2 (1 + X + X^2 : (ZMod 8)[X]) = G at *
  linear_combination ((m : (ZMod 8)[X]) + 1) * E * hqp

private lemma append_bit_one_raw (m : ℕ) :
    centralTrinomial (2 * (m + 1) + 1) ≡
      (1 + 2 * (m + 1)) * centralTrinomial (m + 1) +
        2 * (m + 1) * (m + 2) * centralTrinomial m [MOD 8] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 8) (2 * (m + 1) + 1), expand_eight_one,
    coeff_add, coeff_add, coeff_add]
  rw [mul_comm (((2 * (m + 1) : ℕ) : (ZMod 8)[X])), coeff_mul_natCast,
    mul_comm (((4 * (m + 1) : ℕ) : (ZMod 8)[X])), coeff_mul_natCast,
    mul_comm (((2 * (m * (m + 1)) : ℕ) : (ZMod 8)[X])), coeff_mul_natCast]
  have h1 : (expand (ZMod 8) 2 ((1 + X + X^2 : (ZMod 8)[X]) ^ (m + 1)) * (1 + X + X^2)).coeff
      (2 * (m + 1) + 1) = (centralTrinomial (m + 1) : ZMod 8) := by
    rw [OMA.R_mo_491563_R1_H1_R1.coeff_expand_mul_unique (by decide : 0 < 2),
      OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 8) (m + 1)]
    · have hc : (1 + X + X^2 : (ZMod 8)[X]).coeff 1 = 1 := by simp [coeff_one, coeff_X, coeff_X_pow]
      rw [hc, mul_one]
    · intro j hj hr
      have hdeg : (1 + X + X^2 : (ZMod 8)[X]).natDegree ≤ 2 := by compute_degree
      exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))
  have h2 : (expand (ZMod 8) 2 ((1 + X + X^2 : (ZMod 8)[X]) ^ (m + 1)) * X).coeff
      (2 * (m + 1) + 1) = (centralTrinomial (m + 1) : ZMod 8) := by
    rw [OMA.R_mo_491563_R1_H1_R1.coeff_expand_mul_unique (by decide : 0 < 2),
      OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 8) (m + 1)]
    · simp [coeff_X]
    · intro j hj _
      simp [coeff_X, hj.symm]
  have h3 : (expand (ZMod 8) 2 ((1 + X + X^2 : (ZMod 8)[X]) ^ m) * (X^2 + X^3 + X^4)).coeff
      (2 * (m + 1) + 1) = (centralTrinomial m : ZMod 8) := by
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
    rw [OMA.R_mo_491563_R1_H1_R1.coeff_expand_mul_unique (by decide : 0 < 2),
      OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 8) m]
    · have hc : (X^2 + X^3 + X^4 : (ZMod 8)[X]).coeff 3 = 1 := by simp [coeff_X_pow]
      rw [hc, mul_one]
    · intro j hj hr
      by_cases hle : j ≤ 4
      · have hj1 : j = 1 := by omega
        subst hj1
        simp [coeff_X_pow]
      · have hdeg : (X^2 + X^3 + X^4 : (ZMod 8)[X]).natDegree ≤ 4 := by compute_degree
        exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))
  rw [h1, h2, h3]
  push_cast
  ring

lemma pair_mod_four (q : ℕ) :
    centralTrinomial (2 * q + 1) % 4 = centralTrinomial (2 * q) % 4 := by
  rcases q with _ | m
  · decide
  have h0 := append_bit_zero_raw m
  have h1 := append_bit_one_raw m
  unfold Nat.ModEq at h0 h1
  have hm_odd := central_odd m
  have hm1_odd := central_odd (m + 1)
  let s := m / 2
  let u := centralTrinomial m / 2
  let v := centralTrinomial (m + 1) / 2
  have hu : centralTrinomial m = 2 * u + 1 := by dsimp only [u]; omega
  have hv : centralTrinomial (m + 1) = 2 * v + 1 := by dsimp only [v]; omega
  rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hr | hr
  · have hs : m = 2 * s := by dsimp only [s]; omega
    have e0 : centralTrinomial (m + 1) + 2 * (m + 1) ^ 2 * centralTrinomial m =
        8 * ((s ^ 2 + s) * (2 * u + 1)) + (2 * v + 1) + 2 * (2 * u + 1) := by
      rw [hu, hv, hs]; ring
    have e1 : (1 + 2 * (m + 1)) * centralTrinomial (m + 1) +
          2 * (m + 1) * (m + 2) * centralTrinomial m =
        8 * (s * v + (2 * s + 1) * (s + 1) * u + s ^ 2 + 2 * s) + 3 * (2 * v + 1) + 4 := by
      rw [hu, hv, hs]; ring
    rw [e0] at h0
    rw [e1] at h1
    omega
  · have hs : m = 2 * s + 1 := by dsimp only [s]; omega
    have e0 : centralTrinomial (m + 1) + 2 * (m + 1) ^ 2 * centralTrinomial m =
        8 * ((s + 1) ^ 2 * (2 * u + 1)) + (2 * v + 1) := by
      rw [hu, hv, hs]; ring
    have e1 : (1 + 2 * (m + 1)) * centralTrinomial (m + 1) +
          2 * (m + 1) * (m + 2) * centralTrinomial m =
        8 * ((s + 1) * v + (s + 1) * (2 * s + 3) * u + (s + 1) ^ 2 + s + 1) + (2 * v + 1) := by
      rw [hu, hv, hs]; ring
    rw [e0] at h0
    rw [e1] at h1
    omega

lemma binary_step_zero (q : ℕ) :
    centralTrinomial (2 * q) ≡
      (if q % 2 = 1 then 3 else 1) * centralTrinomial q [MOD 8] := by
  rcases q with _ | m
  · decide
  have h0 := append_bit_zero_raw m
  unfold Nat.ModEq at h0 ⊢
  have hm_odd := central_odd m
  let s := m / 2
  let u := centralTrinomial m / 2
  have hu : centralTrinomial m = 2 * u + 1 := by dsimp only [u]; omega
  rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hr | hr
  · have hs : m = 2 * s := by dsimp only [s]; omega
    have h4 := pair_mod_four s
    rw [← hs] at h4
    have e0 : centralTrinomial (m + 1) + 2 * (m + 1) ^ 2 * centralTrinomial m =
        8 * ((s ^ 2 + s) * centralTrinomial m) + centralTrinomial (m + 1) +
          2 * centralTrinomial m := by
      rw [show (m + 1) ^ 2 = 4 * (s ^ 2 + s) + 1 by rw [hs]; ring]
      ring
    rw [e0] at h0
    have hpar : (m + 1) % 2 = 1 := by omega
    rw [if_pos hpar]
    omega
  · have hs : m = 2 * s + 1 := by dsimp only [s]; omega
    have e0 : centralTrinomial (m + 1) + 2 * (m + 1) ^ 2 * centralTrinomial m =
        8 * ((s + 1) ^ 2 * centralTrinomial m) + centralTrinomial (m + 1) := by
      rw [show (m + 1) ^ 2 = 4 * (s + 1) ^ 2 by rw [hs]; ring]
      ring
    rw [e0] at h0
    have hpar : (m + 1) % 2 ≠ 1 := by omega
    rw [if_neg hpar]
    omega

lemma binary_step_one (q : ℕ) :
    centralTrinomial (2 * q + 1) ≡
      (if q % 2 = 1 then 7 else 1) * centralTrinomial q [MOD 8] := by
  rcases q with _ | m
  · decide
  have h1 := append_bit_one_raw m
  unfold Nat.ModEq at h1 ⊢
  have hm_odd := central_odd m
  have hm1_odd := central_odd (m + 1)
  let s := m / 2
  let u := centralTrinomial m / 2
  let v := centralTrinomial (m + 1) / 2
  have hu : centralTrinomial m = 2 * u + 1 := by dsimp only [u]; omega
  have hv : centralTrinomial (m + 1) = 2 * v + 1 := by dsimp only [v]; omega
  rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hr | hr
  · have hs : m = 2 * s := by dsimp only [s]; omega
    have e1 : (1 + 2 * (m + 1)) * centralTrinomial (m + 1) +
          2 * (m + 1) * (m + 2) * centralTrinomial m =
        8 * (s * v + (2 * s + 1) * (s + 1) * u + s ^ 2 + 2 * s) + 3 * (2 * v + 1) + 4 := by
      rw [hu, hv, hs]; ring
    rw [e1] at h1
    have hpar : (m + 1) % 2 = 1 := by omega
    rw [if_pos hpar, hv]
    omega
  · have hs : m = 2 * s + 1 := by dsimp only [s]; omega
    have e1 : (1 + 2 * (m + 1)) * centralTrinomial (m + 1) +
          2 * (m + 1) * (m + 2) * centralTrinomial m =
        8 * ((s + 1) * v + (s + 1) * (2 * s + 3) * u + (s + 1) ^ 2 + s + 1) + (2 * v + 1) := by
      rw [hu, hv, hs]; ring
    rw [e1] at h1
    have hpar : (m + 1) % 2 ≠ 1 := by omega
    rw [if_neg hpar, hv]
    omega

private lemma pair_count_cons (a r s : ℕ) (ds : List ℕ) :
    (((r :: s :: ds).zip (r :: s :: ds).tail).count (a, 1)) =
      (((s :: ds).zip (s :: ds).tail).count (a, 1)) + (if r = a ∧ s = 1 then 1 else 0) := by
  simp only [List.tail_cons, List.zip_cons_cons, List.count_cons,
    beq_iff_eq, Prod.mk.injEq, Nat.add_comm]

theorem binary_mod_eight (n : ℕ) :
    centralTrinomial n ≡
      3 ^ (((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (0, 1)) *
        7 ^ (((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (1, 1)) [MOD 8] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 2
    · interval_cases n <;> decide
    let q := n / 2
    let r := n % 2
    have hqpos : 0 < q := by dsimp only [q]; omega
    have hqlt : q < n := Nat.div_lt_self (by omega) (by decide)
    have hrepr : 2 * q + r = n := by dsimp only [q, r]; omega
    have hdigs : Nat.digits 2 n = r :: Nat.digits 2 q :=
      Nat.digits_eq_cons_digits_div (by decide) (by omega)
    have hqdig : Nat.digits 2 q = q % 2 :: Nat.digits 2 (q / 2) :=
      Nat.digits_eq_cons_digits_div (by decide) hqpos.ne'
    have hc0 : (((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (0, 1)) =
        (((Nat.digits 2 q).zip (Nat.digits 2 q).tail).count (0, 1)) +
          (if r = 0 ∧ q % 2 = 1 then 1 else 0) := by
      rw [hdigs, hqdig, pair_count_cons]
    have hc1 : (((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (1, 1)) =
        (((Nat.digits 2 q).zip (Nat.digits 2 q).tail).count (1, 1)) +
          (if r = 1 ∧ q % 2 = 1 then 1 else 0) := by
      rw [hdigs, hqdig, pair_count_cons]
    have hib := ih q hqlt
    rw [hc0, hc1]
    rcases (by dsimp only [r]; omega : r = 0 ∨ r = 1) with hr0 | hr1
    · have hn2 : n = 2 * q := by omega
      have hstep := binary_step_zero q
      rw [← hn2] at hstep
      by_cases hq1 : q % 2 = 1
      · rw [if_pos hq1] at hstep
        simp only [hr0, hq1, and_self, ↓reduceIte, zero_ne_one, false_and, add_zero, pow_succ]
        have hmul := hib.mul_left 3
        refine hstep.trans ?_
        convert hmul using 1
        ring
      · rw [if_neg hq1, one_mul] at hstep
        simp only [hr0, hq1, and_false, ↓reduceIte, add_zero]
        exact hstep.trans hib
    · have hn2 : n = 2 * q + 1 := by omega
      have hstep := binary_step_one q
      rw [← hn2] at hstep
      by_cases hq1 : q % 2 = 1
      · rw [if_pos hq1] at hstep
        simp only [hr1, hq1, one_ne_zero, false_and, ↓reduceIte, and_self, add_zero, pow_succ]
        have hmul := hib.mul_left 7
        refine hstep.trans ?_
        convert hmul using 1
        ring
      · rw [if_neg hq1, one_mul] at hstep
        simp only [hr1, hq1, and_false, ↓reduceIte, add_zero]
        exact hstep.trans hib

private lemma pow_three_mod_eight (c : ℕ) :
    3 ^ c % 8 = if 2 ∣ c then 1 else 3 := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : 2 ∣ c
    · have hn : ¬ 2 ∣ (c + 1) := by omega
      rw [if_pos h, if_neg hn]
    · have hy : 2 ∣ (c + 1) := by omega
      rw [if_neg h, if_pos hy]

private lemma pow_seven_mod_eight (c : ℕ) :
    7 ^ c % 8 = if 2 ∣ c then 1 else 7 := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : 2 ∣ c
    · have hn : ¬ 2 ∣ (c + 1) := by omega
      rw [if_pos h, if_neg hn]
    · have hy : 2 ∣ (c + 1) := by omega
      rw [if_neg h, if_pos hy]

private lemma odd_sq_mod_eight (b : ℕ) (hb : (b ^ 2) % 2 = 1) : (b ^ 2) % 8 = 1 := by
  have hr : b % 8 < 8 := Nat.mod_lt _ (by decide)
  have hsq : (b ^ 2) % 8 = ((b % 8) * (b % 8)) % 8 := by
    rw [sq, Nat.mul_mod]
  have h2 : (b ^ 2) % 2 = ((b ^ 2) % 8) % 2 := by omega
  rw [h2, hsq] at hb
  rw [hsq]
  generalize b % 8 = r at hr hb
  interval_cases r <;> omega

theorem two_adic_square_sieve {n b : ℕ} (h : centralTrinomial n = b ^ 2) :
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (0, 1) ∧
      2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (1, 1) := by
  have hodd : (b ^ 2) % 2 = 1 := by rw [← h]; exact central_odd n
  have hsq8 : centralTrinomial n % 8 = 1 := by rw [h]; exact odd_sq_mod_eight b hodd
  have hbm := binary_mod_eight n
  unfold Nat.ModEq at hbm
  rw [hsq8, Nat.mul_mod, pow_three_mod_eight, pow_seven_mod_eight] at hbm
  generalize ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (0, 1) = c0 at hbm ⊢
  generalize ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (1, 1) = c1 at hbm ⊢
  by_cases h0 : 2 ∣ c0
  · by_cases h1 : 2 ∣ c1
    · exact ⟨h0, h1⟩
    · rw [if_pos h0, if_neg h1] at hbm
      omega
  · by_cases h1 : 2 ∣ c1
    · rw [if_neg h0, if_pos h1] at hbm
      omega
    · rw [if_neg h0, if_neg h1] at hbm
      omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_491563_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n b hn _hter hloc hsq
  by_cases hle : n ≤ 20000
  · obtain ⟨p, hp, hpn, hnox⟩ := h2 n hn hle
    obtain ⟨x, hx⟩ := hloc p hp hpn
    exact hnox x hx
  · obtain ⟨hc01, hc11⟩ := two_adic_square_sieve hsq
    by_cases h2in : 2 ∈ Nat.digits 3 n
    · have hres := OMA.R_mo_491563_R1_H1_R1.ternary_residue n
      rw [if_pos h2in] at hres
      have hd3 : 3 ∣ b ^ 2 := by
        rw [← hsq]
        exact Nat.dvd_iff_mod_eq_zero.mpr hres
      have hb3 : 3 ∣ b := Nat.prime_three.dvd_of_dvd_pow hd3
      have hd9 : 9 ∣ centralTrinomial n := by
        rw [hsq]
        exact pow_dvd_pow_of_dvd hb3 2
      have hmod9 : centralTrinomial n % 9 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd9
      have hcpos : 0 < (Nat.digits 3 n).count 2 := List.count_pos_iff.mpr h2in
      have hdisj : 2 ≤ (Nat.digits 3 n).count 2 ∨
          (n % 3 ≠ 2 ∧ (2, 1) ∈ (Nat.digits 3 n).zip (Nat.digits 3 n).tail) := by
        by_cases hc2 : 2 ≤ (Nat.digits 3 n).count 2
        · exact Or.inl hc2
        · right
          have hc1 : (Nat.digits 3 n).count 2 = 1 := by omega
          constructor
          · intro hmod3
            exact (h1 n hc1 (Or.inl hmod3)).2 hmod9
          · by_contra hnotmem
            exact (h1 n hc1 (Or.inr hnotmem)).2 hmod9
      exact h4 n b (by omega) hb3 h2in hdisj hc01 hc11 hloc hsq
    · have hres := OMA.R_mo_491563_R1_H1_R1.ternary_residue n
      rw [if_neg h2in] at hres
      have hnb3 : ¬ 3 ∣ b := by
        intro hb3
        have hd3 : 3 ∣ centralTrinomial n := by
          rw [hsq]
          exact hb3.trans (dvd_pow_self b (by decide))
        omega
      exact h3 n b (by omega) hnb3 h2in hc01 hc11 hloc hsq

end OMA.R_mo_491563_R1_H1_R1_H1_R1
