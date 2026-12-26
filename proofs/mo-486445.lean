import OMAStatements.S_mo_486445

/-!
# A fixed polynomial recurrence with undecidable universal real-rootedness

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
Source: Per Alexandersson, https://mathoverflow.net/questions/486445
SPDX-License-Identifier: Apache-2.0

The proof begins with an undecidable Diophantine family on the naturals,
using the DPRM formalization credited below. Four squares and homogenization
produce a polynomial with a gap on the pi-scaled integer lattice. At a
positive integer input j, the successive phases t arctan(1/j^b) read
signed digits of an integer. A sum of squares tests the accuracy of the
readout and the value of the polynomial simultaneously. The rational
trigonometric formula clears denominators, giving a polynomial sign test.
An amplified squared grid polynomial converts the sign to a question
about real roots. Finite matrix states and Noetherianity yield a single
recurrence over Z[t,X]. Only its initial polynomials depend on the input.
The final step encodes these integers in the statement's finite lists.
-/


section DiophantineInput
-- Source: https://github.com/davidrjones77/plus-sigma-undecidable/tree/91baa34166b18e6e073220efbec77ecb61033d7b/PlusSigmaH10/DPRM
-- Credit: David R. Jones. Apache 2.0. Adapted to Lean v4.33.1.

/-!
# DPRM, part 1: the bounded universal quantifier theorem

Binomial coefficients, factorials and products of arithmetic progressions are Diophantine; Davis's
bounded universal quantifier theorem `DPRM.forall_lt_dioph`. Built on Mathlib's `Dioph` and
`pow_dioph` (exponentiation is Diophantine, Carneiro).
-/

open ArithmeticFunction Finset

/-!
# DPRM, step 1a: binomial coefficients are Diophantine

`choose n k` is the `k`-th digit of `(u + 1)^n` in base `u = 2^n + 1`.
-/

open Finset

namespace DPRM

/-- Digit extraction: for digits `a j < u`, the `k`-th base-`u` digit of `Σ_{j<n} a j u^j` is `a k`. -/
theorem digit_extract (u : ℕ) (hu : 0 < u) :
    ∀ (k n : ℕ) (a : ℕ → ℕ), (∀ j, a j < u) →
      (∑ j ∈ range n, a j * u ^ j) / u ^ k % u = if k < n then a k else 0 := by
  intro k
  induction k with
  | zero =>
    intro n a ha
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.div_one, if_pos (Nat.succ_pos m)]
      have : ∑ j ∈ range m, a (j + 1) * u ^ (j + 1) = u * ∑ j ∈ range m, a (j + 1) * u ^ j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [this, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0)]
  | succ k ih =>
    intro n a ha
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      have : ∑ j ∈ range m, a (j + 1) * u ^ (j + 1) = u * ∑ j ∈ range m, a (j + 1) * u ^ j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [this, pow_zero, mul_one, pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (u * ∑ j ∈ range m, a (j + 1) * u ^ j + a 0) / u =
          ∑ j ∈ range m, a (j + 1) * u ^ j := by
        rw [add_comm, Nat.add_mul_div_left _ _ hu, Nat.div_eq_of_lt (ha 0), zero_add]
      rw [hdiv, ih m (fun j => a (j + 1)) (fun j => ha (j + 1))]
      by_cases h : k < m
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]

/-- `choose n k = ((u + 1)^n / u^k) % u` with `u = 2^n + 1`. -/
theorem choose_eq_digit (n k : ℕ) :
    n.choose k = ((2 ^ n + 1 + 1) ^ n / (2 ^ n + 1) ^ k) % (2 ^ n + 1) := by
  set u := 2 ^ n + 1
  have hu : 0 < u := by positivity
  have hexp : (u + 1) ^ n = ∑ j ∈ range (n + 1), n.choose j * u ^ j := by
    rw [add_pow]; apply Finset.sum_congr rfl; intro j _; simp; ring
  have hlt : ∀ j, n.choose j < u := fun j => Nat.lt_succ_of_le (Nat.choose_le_two_pow n j)
  rw [hexp, digit_extract u hu k (n + 1) (fun j => n.choose j) hlt]
  split_ifs with h
  · rfl
  · exact Nat.choose_eq_zero_of_lt (by omega)

open Dioph in
/-- **Binomial coefficients are Diophantine.** -/
theorem choose_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => (f v).choose (g v) := by
  have h2 : DiophFn fun v : α → ℕ => 2 ^ f v := pow_dioph (const_dioph 2) df
  have hu : DiophFn fun v : α → ℕ => 2 ^ f v + 1 := add_dioph h2 (const_dioph 1)
  have hu1 : DiophFn fun v : α → ℕ => 2 ^ f v + 1 + 1 := add_dioph hu (const_dioph 1)
  have hA : DiophFn fun v : α → ℕ => (2 ^ f v + 1 + 1) ^ f v := pow_dioph hu1 df
  have hB : DiophFn fun v : α → ℕ => (2 ^ f v + 1) ^ g v := pow_dioph hu dg
  have hC := mod_dioph (div_dioph hA hB) hu
  have e : (fun v => (f v).choose (g v)) =
      fun v => (2 ^ f v + 1 + 1) ^ f v / (2 ^ f v + 1) ^ g v % (2 ^ f v + 1) := by
    funext v; exact choose_eq_digit _ _
  rw [e]; exact hC


/-! ## Step 1b: factorials are Diophantine -/

theorem pow_le_desc (r : ℕ) : ∀ n, n ≤ r →
    r ^ (n + 1) ≤ r * r.descFactorial n + n ^ 2 * r ^ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h := ih (by omega)
    have hd : r.descFactorial n ≤ r ^ n := Nat.descFactorial_le_pow r n
    rw [Nat.descFactorial_succ]
    have hrn : r - n + n = r := by omega
    set d := r.descFactorial n
    set A := r ^ n
    have e1 : r ^ (n + 1 + 1) = r * r ^ (n + 1) := by ring
    have e2 : r ^ (n + 1) = r * A := by ring
    rw [e1, e2]
    rw [e2] at h
    -- r * (r * A) ≤ r * ((r - n) * d) + (n+1)^2 * (r * A)
    have key : r * d = (r - n) * d + n * d := by rw [← add_mul, hrn]
    have s1 : r * (r * A) ≤ r * (r * d) + n ^ 2 * (r * A) := by
      have := Nat.mul_le_mul_left r h; nlinarith [this]
    have s2 : r * (r * d) = r * ((r - n) * d) + n * (r * d) := by
      calc r * (r * d) = r * ((r - n) * d + n * d) := by rw [← key]
        _ = r * ((r - n) * d) + n * (r * d) := by ring
    have s3 : n * (r * d) ≤ n * (r * A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
    have s4 : n * (r * A) + n ^ 2 * (r * A) ≤ (n + 1) ^ 2 * (r * A) := by
      have : n + n ^ 2 ≤ (n + 1) ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_right (r * A) this]
    omega

/-- `n! = ⌊rⁿ / C(r, n)⌋` once `r > (n! + 1) n²` and `r ≥ n`. -/
theorem factorial_eq_div (n r : ℕ) (hr : (n.factorial + 1) * n ^ 2 < r) (hrn : n ≤ r) :
    n.factorial = r ^ n / r.choose n := by
  have hC : 0 < r.choose n := Nat.choose_pos hrn
  have hD : r.descFactorial n = n.factorial * r.choose n := Nat.descFactorial_eq_factorial_mul_choose r n
  symm
  apply Nat.div_eq_of_lt_le
  · rw [← hD]; exact Nat.descFactorial_le_pow r n
  · -- rⁿ < (n! + 1) C(r, n)
    have hP := pow_le_desc r n hrn
    set A := r ^ n
    set F := n.factorial
    set C := r.choose n
    have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hr
    have hA : 0 < A := pow_pos hr0 n
    have hF : 0 < F := Nat.factorial_pos n
    rw [hD] at hP
    have hpA : r ^ (n + 1) = r * A := by rw [pow_succ]; ring
    rw [hpA] at hP
    -- r * A ≤ r * (F * C) + n^2 * A, and r > (F+1) n^2
    have h1 : F * (r * A) ≤ F * (r * (F * C)) + F * (n ^ 2 * A) := by
      have := Nat.mul_le_mul_left F hP; nlinarith [this]
    by_contra hcon
    push Not at hcon
    -- (F+1) * C ≤ A
    have h2 : r * (F * ((F + 1) * C)) ≤ r * (F * A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcon)
    have h3 : (F + 1) * n ^ 2 * A < r * A := Nat.mul_lt_mul_of_pos_right hr hA
    nlinarith [h1, h2, h3]

open Dioph in
/-- **Factorials are Diophantine.** -/
theorem factorial_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v).factorial := by
  have hr : DiophFn fun v : α → ℕ => 2 * f v ^ (f v + 2) + 1 :=
    add_dioph (mul_dioph (const_dioph 2) (pow_dioph df (add_dioph df (const_dioph 2)))) (const_dioph 1)
  have h := div_dioph (pow_dioph hr df) (choose_dioph hr df)
  have e : (fun v => (f v).factorial) =
      fun v => (2 * f v ^ (f v + 2) + 1) ^ f v / (2 * f v ^ (f v + 2) + 1).choose (f v) := by
    funext v
    apply factorial_eq_div
    · set n := f v
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0]; simp
      · have hfl : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        have h1 : 1 ≤ n ^ n := Nat.one_le_pow _ _ h0
        have : (n.factorial + 1) * n ^ 2 ≤ 2 * n ^ n * n ^ 2 := by
          apply Nat.mul_le_mul_right; omega
        have e2 : 2 * n ^ n * n ^ 2 = 2 * n ^ (n + 2) := by ring
        omega
    · set n := f v
      have : n ≤ n ^ (n + 2) := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · rw [h0]; simp
        · calc n = n ^ 1 := (pow_one n).symm
            _ ≤ n ^ (n + 2) := Nat.pow_le_pow_right h0 (by omega)
      omega
  rw [e]; exact h


/-! ## Step 1c: products of arithmetic progressions -/

/-- `∏_{k<y} (a + b(k+1))`. -/
def prodAP (a b y : ℕ) : ℕ := ∏ k ∈ range y, (a + b * (k + 1))

theorem prod_succ_eq_desc (q y : ℕ) : ∏ k ∈ range y, (q + (k + 1)) = (q + y).descFactorial y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Finset.prod_range_succ, ih, show q + (y + 1) = (q + y) + 1 by ring,
      Nat.succ_descFactorial_succ]
    ring

theorem prodAP_lt (a b y : ℕ) (hb : 1 ≤ b) : prodAP a b y < b * (a + b * y) ^ y + 1 := by
  have h1 : prodAP a b y ≤ (a + b * y) ^ y := by
    have := Finset.prod_le_pow_card (range y) (fun k => a + b * (k + 1)) (a + b * y) (by
      intro k hk; simp only [Finset.mem_range] at hk
      have : k + 1 ≤ y := hk
      show a + b * (k + 1) ≤ a + b * y
      have := Nat.mul_le_mul_left b this; omega)
    simpa [prodAP] using this
  have h2 : (a + b * y) ^ y ≤ b * (a + b * y) ^ y := Nat.le_mul_of_pos_left _ hb
  omega

/-- `b^y · y! · C(q+y, y) = ∏_{k<y} (bq + b(k+1))`. -/
theorem prodAP_key (b q y : ℕ) :
    b ^ y * (y.factorial * (q + y).choose y) = ∏ k ∈ range y, (b * q + b * (k + 1)) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, ← prod_succ_eq_desc]
  rw [show b ^ y = ∏ _k ∈ range y, b by simp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro k _; ring

theorem prodAP_iff (a b y z : ℕ) (hb : 1 ≤ b) :
    z = prodAP a b y ↔ ∃ q : ℕ, b * q ≡ a [MOD b * (a + b * y) ^ y + 1] ∧
      z ≡ b ^ y * (y.factorial * (q + y).choose y) [MOD b * (a + b * y) ^ y + 1] ∧
      z < b * (a + b * y) ^ y + 1 := by
  set M := b * (a + b * y) ^ y + 1
  have hcong : ∀ q, b * q ≡ a [MOD M] →
      b ^ y * (y.factorial * (q + y).choose y) ≡ prodAP a b y [MOD M] := by
    intro q hq
    rw [prodAP_key]
    unfold prodAP
    unfold Nat.ModEq
    rw [Finset.prod_nat_mod, Finset.prod_nat_mod (range y) M (fun k => a + b * (k + 1))]
    congr 1; apply Finset.prod_congr rfl; intro k _
    exact Nat.ModEq.add_right _ hq
  constructor
  · intro hz
    have hcop : Nat.Coprime b M := by
      show Nat.gcd b (b * (a + b * y) ^ y + 1) = 1
      simp
    obtain ⟨q, -, hq⟩ := Nat.exists_mul_mod_eq_of_coprime a hcop (by omega)
    refine ⟨q, hq, ?_, ?_⟩
    · rw [hz]; exact (hcong q hq).symm
    · rw [hz]; exact prodAP_lt a b y hb
  · rintro ⟨q, hq, hz, hzM⟩
    have h := hz.trans (hcong q hq)
    exact Nat.ModEq.eq_of_lt_of_lt h hzM (prodAP_lt a b y hb)


/-! ## Step 1d: three facts about `Poly` -/

/-- A polynomial depends on finitely many variables. -/
theorem poly_finite_support {γ : Type*} (p : Poly γ) :
    ∃ F : Finset γ, ∀ w w' : γ → ℕ, (∀ i ∈ F, w i = w' i) → p w = p w' := by
  classical
  induction p using Poly.induction with
  | H1 i => exact ⟨{i}, fun w w' h => by simp [h i (by simp)]⟩
  | H2 n => exact ⟨∅, fun w w' _ => by simp⟩
  | H3 f g hf hg =>
    obtain ⟨F, hF⟩ := hf; obtain ⟨G, hG⟩ := hg
    refine ⟨F ∪ G, fun w w' h => ?_⟩
    simp only [Poly.sub_apply]
    rw [hF w w' (fun i hi => h i (by simp [hi])), hG w w' (fun i hi => h i (by simp [hi]))]
  | H4 f g hf hg =>
    obtain ⟨F, hF⟩ := hf; obtain ⟨G, hG⟩ := hg
    refine ⟨F ∪ G, fun w w' h => ?_⟩
    simp only [Poly.mul_apply]
    rw [hF w w' (fun i hi => h i (by simp [hi])), hG w w' (fun i hi => h i (by simp [hi]))]

/-- A monotone majorant for `|p|`. -/
theorem poly_majorant {γ : Type*} (p : Poly γ) :
    ∃ q : Poly γ, (∀ w, 0 ≤ q w) ∧ ∀ w w' : γ → ℕ, (∀ i, w i ≤ w' i) → |p w| ≤ q w' := by
  induction p using Poly.induction with
  | H1 i =>
    refine ⟨Poly.proj i, fun w => by simp, fun w w' h => ?_⟩
    simp only [Poly.proj_apply, Nat.abs_cast]; exact_mod_cast h i
  | H2 n => exact ⟨Poly.const |n|, fun w => by simp, fun w w' _ => by simp⟩
  | H3 f g hf hg =>
    obtain ⟨qf, hf0, hf⟩ := hf; obtain ⟨qg, hg0, hg⟩ := hg
    refine ⟨qf + qg, fun w => by simp only [Poly.add_apply]; linarith [hf0 w, hg0 w],
      fun w w' h => ?_⟩
    simp only [Poly.sub_apply, Poly.add_apply]
    calc |f w - g w| ≤ |f w| + |g w| := abs_sub _ _
      _ ≤ qf w' + qg w' := add_le_add (hf w w' h) (hg w w' h)
  | H4 f g hf hg =>
    obtain ⟨qf, hf0, hf⟩ := hf; obtain ⟨qg, hg0, hg⟩ := hg
    refine ⟨qf * qg, fun w => by simp only [Poly.mul_apply]; exact mul_nonneg (hf0 w) (hg0 w),
      fun w w' h => ?_⟩
    simp only [Poly.mul_apply, abs_mul]
    exact mul_le_mul (hf w w' h) (hg w w' h) (abs_nonneg _) (hf0 w')

/-- Polynomials respect congruences. -/
theorem poly_modEq {γ : Type*} (p : Poly γ) (m : ℤ) (w w' : γ → ℕ)
    (h : ∀ i, ((w i : ℕ) : ℤ) ≡ (w' i : ℤ) [ZMOD m]) : p w ≡ p w' [ZMOD m] := by
  induction p using Poly.induction with
  | H1 i => simpa using h i
  | H2 n => simp
  | H3 f g hf hg => simp only [Poly.sub_apply]; exact hf.sub hg
  | H4 f g hf hg => simp only [Poly.mul_apply]; exact hf.mul hg


/-! ## Step 1e: number theory for the bounded quantifier theorem -/

theorem prime_dvd_mod_gt {Q k p : ℕ} (hp : p.Prime) (h : p ∣ 1 + (k + 1) * Q.factorial) : Q < p := by
  by_contra hle; push Not at hle
  have h1 : p ∣ Q.factorial := Nat.dvd_factorial hp.pos hle
  have h2 : p ∣ (k + 1) * Q.factorial := Dvd.dvd.mul_left h1 _
  have : p ∣ 1 := (Nat.dvd_add_right h2).mp (by rwa [add_comm] at h)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem not_dvd_fact_of_dvd {Q k p : ℕ} (hp : p.Prime) (h : p ∣ 1 + (k + 1) * Q.factorial) :
    ¬ p ∣ Q.factorial := by
  intro h1
  have h2 : p ∣ (k + 1) * Q.factorial := Dvd.dvd.mul_left h1 _
  have : p ∣ 1 := (Nat.dvd_add_right h2).mp (by rwa [add_comm] at h)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem moduli_coprime {Q n k l : ℕ} (hQ : n ≤ Q) (hk : k < n) (hl : l < n) (hkl : k ≠ l) :
    Nat.Coprime (1 + (k + 1) * Q.factorial) (1 + (l + 1) * Q.factorial) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have ht := not_dvd_fact_of_dvd hp h1
  -- p ∣ difference = |l - k| * t
  have hd : (p : ℤ) ∣ ((l : ℤ) - k) * (Q.factorial : ℤ) := by
    have a1 : (p : ℤ) ∣ 1 + ((k : ℤ) + 1) * Q.factorial := by exact_mod_cast h1
    have a2 : (p : ℤ) ∣ 1 + ((l : ℤ) + 1) * Q.factorial := by exact_mod_cast h2
    have := dvd_sub a2 a1
    have e : 1 + ((l : ℤ) + 1) * Q.factorial - (1 + ((k : ℤ) + 1) * Q.factorial) =
      ((l : ℤ) - k) * Q.factorial := by ring
    rwa [e] at this
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hd with h | h
  · -- p ∣ l - k, so p ≤ |l - k| < n ≤ Q
    have hne : (l : ℤ) - k ≠ 0 := by omega
    have hle := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr h)
    have : p ≤ Q := by
      have : |(l : ℤ) - k| < n := by rw [abs_lt]; constructor <;> omega
      have : (p : ℤ) < n := lt_of_le_of_lt hle this
      omega
    exact ht (Nat.dvd_factorial hp.pos this)
  · exact ht (by exact_mod_cast h)

/-- If `m` divides both `1 + (c+1)t` and `1 + (k+1)t` and is coprime to `t`, then `c ≡ k (mod m)`. -/
theorem cong_of_dvd {m c k t : ℤ} (h1 : m ∣ 1 + (c + 1) * t) (h2 : m ∣ 1 + (k + 1) * t)
    (hcop : IsCoprime m t) : c ≡ k [ZMOD m] := by
  have h := dvd_sub h1 h2
  have e : 1 + (c + 1) * t - (1 + (k + 1) * t) = (c - k) * t := by ring
  rw [e] at h
  have h3 : m ∣ c - k := hcop.dvd_of_dvd_mul_right h
  exact Int.modEq_iff_dvd.mpr (by have := dvd_neg.mpr h3; rwa [neg_sub] at this)


theorem dvd_descFactorial_of_cong {m a j u : ℕ} (hj : j ≤ u) (h : (a : ℤ) ≡ j [ZMOD m]) :
    m ∣ a.descFactorial (u + 1) := by
  by_cases ha : a < u + 1
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr ha]; exact dvd_zero _
  · push Not at ha
    rw [Nat.descFactorial_eq_prod_range]
    have hmem : j ∈ range (u + 1) := Finset.mem_range.mpr (by omega)
    have hdj : m ∣ a - j := by
      have := (Int.modEq_iff_dvd.mp h.symm)
      have e : ((a - j : ℕ) : ℤ) = (a : ℤ) - j := by push_cast [show j ≤ a by omega]; ring
      exact_mod_cast (e ▸ this)
    exact dvd_trans hdj (Finset.dvd_prod_of_mem _ hmem)

theorem cong_of_prime_dvd_descFactorial {p a u : ℕ} (hp : p.Prime)
    (h : p ∣ a.descFactorial (u + 1)) : ∃ j ≤ u, (a : ℤ) ≡ j [ZMOD p] := by
  by_cases ha : a ≤ u
  · exact ⟨a, ha, Int.ModEq.refl _⟩
  · push Not at ha
    rw [Nat.descFactorial_eq_prod_range] at h
    obtain ⟨i, hi, hdi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    refine ⟨i, by simp at hi; omega, ?_⟩
    have hi' : i ≤ a := by simp at hi; omega
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    have e : ((a - i : ℕ) : ℤ) = (a : ℤ) - i := by push_cast [hi']; ring
    rw [← e]; exact_mod_cast hdi


/-! ## Step 1f: the core of the bounded quantifier theorem (Davis) -/


theorem prodAP_mod_t (t n : ℕ) : prodAP 1 t n % t = 1 % t := by
  unfold prodAP
  rw [Finset.prod_nat_mod]
  have : ∀ k ∈ range n, (1 + t * (k + 1)) % t = 1 % t := by
    intro k _; rw [Nat.add_mul_mod_self_left]
  rw [Finset.prod_congr rfl this, Finset.prod_const, ← Nat.pow_mod, one_pow]

theorem prodAP_ge (t n : ℕ) (hn : 1 ≤ n) : 1 + t ≤ prodAP 1 t n := by
  unfold prodAP
  have h0 : (0 : ℕ) ∈ range n := Finset.mem_range.mpr hn
  have := Finset.single_le_prod' (f := fun k => 1 + t * (k + 1))
    (fun k _ => by show 1 ≤ 1 + t * (k + 1); omega) h0
  simpa using this

theorem prodAP_eq_prod_moduli (t n : ℕ) :
    prodAP 1 t n = ∏ k ∈ range n, (1 + (k + 1) * t) := by
  unfold prodAP; apply Finset.prod_congr rfl; intro k _; ring

theorem prod_dvd_of_pairwise_coprime {s : Finset ℕ} {m : ℕ → ℕ}
    (hcop : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime m)) {z : ℤ} (h : ∀ k ∈ s, (m k : ℤ) ∣ z) :
    ((∏ k ∈ s, m k : ℕ) : ℤ) ∣ z := by
  push_cast
  exact Finset.prod_dvd_of_coprime
    (fun k hk l hl hkl => Nat.isCoprime_iff_coprime.mpr (hcop hk hl hkl)) h

theorem coprime_modulus_fact (k t : ℕ) : Nat.Coprime (1 + (k + 1) * t) t := by
  have e : 1 + (k + 1) * t = 1 + t * (k + 1) := by ring
  rw [e]
  simp [Nat.coprime_add_mul_left_left]

theorem bqt_core {α β : Type} (p q : Poly (Option α ⊕ β)) (Fβ : Finset β)
    (hsupp : ∀ (x : Option α → ℕ) (t t' : β → ℕ), (∀ i ∈ Fβ, t i = t' i) →
      p (Sum.elim (x) (t)) = p (Sum.elim (x) (t')))
    (hq0 : ∀ w, 0 ≤ q w) (hq : ∀ w w' : Option α ⊕ β → ℕ, (∀ i, w i ≤ w' i) → |p w| ≤ q w')
    (v : α → ℕ) (n : ℕ) :
    (∀ k < n, ∃ t : β → ℕ, p (Sum.elim ((Option.elim' (k) (v))) (t)) = 0) ↔
    (n = 0 ∨ ∃ (u c : ℕ) (a : β → ℕ),
      1 + (c + 1) * ((q (Sum.elim ((Option.elim' (n) (v))) (fun _ => u))).natAbs + n).factorial =
        prodAP 1 ((q (Sum.elim ((Option.elim' (n) (v))) (fun _ => u))).natAbs + n).factorial n ∧
      (∀ i ∈ Fβ, (1 + (c + 1) * ((q (Sum.elim ((Option.elim' (n) (v))) (fun _ => u))).natAbs + n).factorial) ∣
          (u + 1).factorial * (a i).choose (u + 1)) ∧
      ((1 + (c + 1) * ((q (Sum.elim ((Option.elim' (n) (v))) (fun _ => u))).natAbs + n).factorial : ℕ) : ℤ) ∣
        p (Sum.elim ((Option.elim' (c) (v))) (a))) := by
  classical
  constructor
  · intro H
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact Or.inl hn
    right
    choose! T hT using H
    let T' : ℕ → β → ℕ := fun k i => if i ∈ Fβ then T k i else 0
    have hT' : ∀ k < n, p (Sum.elim ((Option.elim' (k) (v))) (T' k)) = 0 := by
      intro k hk
      rw [hsupp _ (T' k) (T k) (by intro i hi; simp [T', hi])]
      exact hT k hk
    set u := (range n).sup (fun k => Fβ.sup (T k)) with hu
    have hTu : ∀ k < n, ∀ i, T' k i ≤ u := by
      intro k hk i
      simp only [T']
      split_ifs with hi
      · exact le_trans (Finset.le_sup (f := T k) hi)
          (Finset.le_sup (f := fun k => Fβ.sup (T k)) (Finset.mem_range.mpr hk))
      · exact Nat.zero_le _
    set Q := (q (Sum.elim ((Option.elim' (n) (v))) (fun _ => u))).natAbs + n with hQ
    set t := Q.factorial with htdef
    have ht : 1 ≤ t := Nat.factorial_pos Q
    have hQn : n ≤ Q := by omega
    let m : ℕ → ℕ := fun k => 1 + (k + 1) * t
    have hm0 : ∀ k ∈ range n, m k ≠ 0 := by intro k _; simp [m]
    have hcop : Set.Pairwise (range n : Set ℕ) (Function.onFun Nat.Coprime m) := by
      intro k hk l hl hkl
      exact moduli_coprime hQn (by simpa using hk) (by simpa using hl) hkl
    have hPge := prodAP_ge t n hn
    have hmod : t ∣ prodAP 1 t n - 1 :=
      (Nat.modEq_iff_dvd' (by omega)).mp (prodAP_mod_t t n).symm
    obtain ⟨c1, hc1⟩ := hmod
    have hc1pos : 1 ≤ c1 := by
      rcases Nat.eq_zero_or_pos c1 with h0 | h0
      · rw [h0] at hc1; omega
      · exact h0
    have hM : 1 + (c1 - 1 + 1) * t = prodAP 1 t n := by
      rw [show c1 - 1 + 1 = c1 by omega]
      have : prodAP 1 t n = (prodAP 1 t n - 1) + 1 := by omega
      rw [this, hc1]; ring
    let a : β → ℕ := fun i => if i ∈ Fβ then
      (Nat.chineseRemainderOfFinset (fun k => T' k i) m (range n) hm0 hcop).1 else 0
    have ha : ∀ k < n, ∀ i, (a i : ℤ) ≡ (T' k i : ℤ) [ZMOD m k] := by
      intro k hk i
      by_cases hi : i ∈ Fβ
      · simp only [a, hi, if_true]
        exact Int.natCast_modEq_iff.mpr
          ((Nat.chineseRemainderOfFinset (fun k => T' k i) m (range n) hm0 hcop).2 k
            (Finset.mem_range.mpr hk))
      · simp only [a, T', hi, if_false]; rfl
    have hmk_dvd : ∀ k < n, m k ∣ prodAP 1 t n := by
      intro k hk; rw [prodAP_eq_prod_moduli]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk)
    have hck : ∀ k < n, ((c1 - 1 : ℕ) : ℤ) ≡ (k : ℤ) [ZMOD m k] := by
      intro k hk
      apply cong_of_dvd (t := (t : ℤ))
      · have := hmk_dvd k hk; rw [← hM] at this; exact_mod_cast this
      · simp [m]
      · exact Nat.isCoprime_iff_coprime.mpr (coprime_modulus_fact k t)
    refine ⟨u, c1 - 1, a, hM, ?_, ?_⟩
    · intro i hi
      rw [hM, prodAP_eq_prod_moduli]
      have : ((∏ k ∈ range n, m k : ℕ) : ℤ) ∣ (((u + 1).factorial * (a i).choose (u + 1) : ℕ) : ℤ) := by
        apply prod_dvd_of_pairwise_coprime hcop
        intro k hk
        have hk' : k < n := Finset.mem_range.mp hk
        have := dvd_descFactorial_of_cong (hTu k hk' i) (ha k hk' i)
        rw [Nat.descFactorial_eq_factorial_mul_choose] at this
        exact_mod_cast this
      exact_mod_cast this
    · rw [hM, prodAP_eq_prod_moduli]
      apply prod_dvd_of_pairwise_coprime hcop
      intro k hk
      have hk' : k < n := Finset.mem_range.mp hk
      have hc := poly_modEq p (m k) (Sum.elim ((Option.elim' (((c1 - 1 : ℕ))) (v))) (a)) (Sum.elim ((Option.elim' (k) (v))) (T' k)) (by
        intro x
        rcases x with (_ | x) | i
        · exact hck k hk'
        · rfl
        · exact ha k hk' i)
      rw [hT' k hk'] at hc
      have := hc.dvd
      simpa using (dvd_neg.mpr this)
  · intro H
    rcases H with hn | ⟨u, c, a, h1, h2, h3⟩
    · intro k hk; omega
    intro k hk
    set Q := (q (Sum.elim ((Option.elim' (n) (v))) (fun _ => u))).natAbs + n with hQ
    set t := Q.factorial with htdef
    have ht : 1 ≤ t := Nat.factorial_pos Q
    set M := 1 + (c + 1) * t with hMdef
    have hmk : 1 + (k + 1) * t ∣ M := by
      rw [h1, prodAP_eq_prod_moduli]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk)
    have hmk1 : 1 + (k + 1) * t ≠ 1 := by
      have : 1 ≤ (k + 1) * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    set pk := Nat.minFac (1 + (k + 1) * t)
    have hpk : pk.Prime := Nat.minFac_prime hmk1
    have hpkd : pk ∣ 1 + (k + 1) * t := Nat.minFac_dvd _
    have hQp : Q < pk := prime_dvd_mod_gt hpk hpkd
    have hnt : ¬ pk ∣ t := not_dvd_fact_of_dvd hpk hpkd
    have hpM : pk ∣ M := dvd_trans hpkd hmk
    have hcopt : IsCoprime (pk : ℤ) (t : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hpk).mpr hnt)
    have hck : (c : ℤ) ≡ (k : ℤ) [ZMOD pk] := by
      apply cong_of_dvd (t := (t : ℤ)) _ _ hcopt
      · exact_mod_cast hpM
      · exact_mod_cast hpkd
    have hj : ∀ i ∈ Fβ, ∃ j ≤ u, (a i : ℤ) ≡ j [ZMOD pk] := by
      intro i hi
      apply cong_of_prime_dvd_descFactorial hpk
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_trans hpM (h2 i hi)
    choose! J hJu hJc using hj
    let t' : β → ℕ := fun i => if i ∈ Fβ then J i else 0
    let a' : β → ℕ := fun i => if i ∈ Fβ then a i else 0
    refine ⟨t', ?_⟩
    have hpa : p (Sum.elim ((Option.elim' (c) (v))) (a')) = p (Sum.elim ((Option.elim' (c) (v))) (a)) :=
      hsupp _ a' a (by intro i hi; simp [a', hi])
    have hcongr := poly_modEq p pk (Sum.elim ((Option.elim' (k) (v))) (t')) (Sum.elim ((Option.elim' (c) (v))) (a')) (by
      intro x
      rcases x with (_ | x) | i
      · exact hck.symm
      · rfl
      · by_cases hi : i ∈ Fβ
        · simp only [Sum.elim_inr, t', a', hi, if_true]; exact (hJc i hi).symm
        · simp only [Sum.elim_inr, t', a', hi, if_false]; rfl)
    have hdiv : (pk : ℤ) ∣ p (Sum.elim ((Option.elim' (c) (v))) (a)) := dvd_trans (by exact_mod_cast hpM) h3
    have hdiv' : (pk : ℤ) ∣ p (Sum.elim ((Option.elim' (k) (v))) (t')) := by
      have h4 := hcongr.symm.dvd
      rw [hpa] at h4
      have := dvd_add h4 hdiv
      simpa using this
    have hbound : |p (Sum.elim ((Option.elim' (k) (v))) (t'))| ≤ q (Sum.elim ((Option.elim' (n) (v))) (fun _ => u)) := by
      apply hq
      intro x
      rcases x with (_ | x) | i
      · show k ≤ n; omega
      · exact le_refl _
      · show t' i ≤ u
        simp only [t']; split_ifs with hi
        · exact hJu i hi
        · exact Nat.zero_le _
    have hqQ : q (Sum.elim ((Option.elim' (n) (v))) (fun _ => u)) ≤ (Q : ℤ) := by
      have h0 := hq0 (Sum.elim ((Option.elim' (n) (v))) (fun _ => u))
      rw [hQ]; push_cast
      rw [abs_of_nonneg h0]
      have : (0 : ℤ) ≤ n := by positivity
      linarith
    have hQp' : (Q : ℤ) < pk := by exact_mod_cast hQp
    exact Int.eq_zero_of_abs_lt_dvd hdiv' (lt_of_le_of_lt (le_trans hbound hqQ) hQp')


/-! ## Step 1g: Diophantine packaging -/

section Packaging
open Dioph

theorem prodAP_vec_dioph :
    Dioph {v : Vector3 ℕ 4 | 1 ≤ v &1 ∧ v &3 = prodAP (v &0) (v &1) (v &2)} := by
  have h := D.1 D≤ D&1 D∧ ((D∃) 4 <|
      (D≡ (D&2 D* D&0) (D&1) (D&2 D* pow_dioph (D&1 D+ D&2 D* D&3) (D&3) D+ D.1)) D∧
      (D≡ (D&4) (pow_dioph (D&2) (D&3) D* (factorial_dioph (D&3) D*
          choose_dioph (D&0 D+ D&3) (D&3)))
        (D&2 D* pow_dioph (D&1 D+ D&2 D* D&3) (D&3) D+ D.1)) D∧
      (D&4 D< D&2 D* pow_dioph (D&1 D+ D&2 D* D&3) (D&3) D+ D.1))
  refine Dioph.ext h (fun v => ?_)
  have key : (1 ≤ v &1 ∧ ∃ q : ℕ,
      v &1 * q ≡ v &0 [MOD v &1 * (v &0 + v &1 * v &2) ^ v &2 + 1] ∧
      v &3 ≡ v &1 ^ v &2 * ((v &2).factorial * (q + v &2).choose (v &2))
        [MOD v &1 * (v &0 + v &1 * v &2) ^ v &2 + 1] ∧
      v &3 < v &1 * (v &0 + v &1 * v &2) ^ v &2 + 1) ↔
      (1 ≤ v &1 ∧ v &3 = prodAP (v &0) (v &1) (v &2)) :=
    and_congr_right fun hb => (prodAP_iff _ _ _ _ hb).symm
  exact key

open Vector3 in
theorem prodAP_dioph {α : Type} {fa fb fy fz : (α → ℕ) → ℕ} (da : DiophFn fa) (db : DiophFn fb)
    (dy : DiophFn fy) (dz : DiophFn fz) :
    Dioph {w | 1 ≤ fb w ∧ fz w = prodAP (fa w) (fb w) (fy w)} :=
  dioph_comp prodAP_vec_dioph [fa, fb, fy, fz] ⟨da, db, dy, dz⟩

theorem dioph_univ {γ : Type} : Dioph (Set.univ : Set (γ → ℕ)) :=
  Dioph.of_no_dummies _ (0 : Poly γ) (fun v => ⟨fun _ => Poly.zero_apply v, fun _ => trivial⟩)

theorem dioph_finset_forall {γ ι : Type} (s : Finset ι) (S : ι → Set (γ → ℕ))
    (h : ∀ i ∈ s, Dioph (S i)) : Dioph {w | ∀ i ∈ s, w ∈ S i} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Dioph.ext dioph_univ (fun w => by simp)
  | insert i s hi ih =>
    have d1 := h i (Finset.mem_insert_self i s)
    have d2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact Dioph.ext (Dioph.inter d1 d2) (fun w => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp])

end Packaging


/-! ## Step 1h: the bounded universal quantifier theorem -/

section BQT
open Dioph

def σq {α β : Type} : Option α ⊕ β → α ⊕ (Fin 5 ⊕ β)
  | Sum.inl none => Sum.inr (Sum.inl 2)
  | Sum.inl (some a) => Sum.inl a
  | Sum.inr _ => Sum.inr (Sum.inl 0)

def σp {α β : Type} : Option α ⊕ β → α ⊕ (Fin 5 ⊕ β)
  | Sum.inl none => Sum.inr (Sum.inl 1)
  | Sum.inl (some a) => Sum.inl a
  | Sum.inr b => Sum.inr (Sum.inr b)

theorem comp_σq {α β : Type} (v : α → ℕ) (x : Fin 5 ⊕ β → ℕ) :
    (Sum.elim (v) (x)) ∘ σq = (Sum.elim ((Option.elim' (x (Sum.inl 2)) (v))) (fun _ => x (Sum.inl 0))) := by
  funext i; rcases i with (_ | a) | b <;> rfl

theorem comp_σp {α β : Type} (v : α → ℕ) (x : Fin 5 ⊕ β → ℕ) :
    (Sum.elim (v) (x)) ∘ σp = (Sum.elim ((Option.elim' (x (Sum.inl 1)) (v))) (fun b => x (Sum.inr b))) := by
  funext i; rcases i with (_ | a) | b <;> rfl

/-- **Bounded universal quantifier theorem** (Davis–Putnam–Robinson). -/
theorem forall_lt_dioph {α : Type} {S : Set (Option α → ℕ)} (dS : Dioph S) {f : (α → ℕ) → ℕ}
    (df : DiophFn f) : Dioph {v : α → ℕ | ∀ k < f v, (Option.elim' (k) (v)) ∈ S} := by
  classical
  obtain ⟨β, p, hp⟩ := dS
  obtain ⟨F, hF⟩ := poly_finite_support p
  let Fβ : Finset β := F.preimage Sum.inr (Sum.inr_injective.injOn)
  have hsupp : ∀ (x : Option α → ℕ) (t t' : β → ℕ), (∀ i ∈ Fβ, t i = t' i) →
      p (Sum.elim (x) (t)) = p (Sum.elim (x) (t')) := by
    intro x t t' h
    apply hF
    intro i hi
    rcases i with i | i
    · rfl
    · exact h i (Finset.mem_preimage.mpr hi)
  obtain ⟨q, hq0, hq⟩ := poly_majorant p
  -- coordinates of the inner set
  let γ := Fin 5 ⊕ β
  let pr : γ → (α ⊕ γ → ℕ) → ℕ := fun j w => w (Sum.inr j)
  have dpr : ∀ j, DiophFn (pr j) := fun j => proj_dioph (Sum.inr j)
  let U := pr (Sum.inl 0); let C := pr (Sum.inl 1); let N := pr (Sum.inl 2)
  let Qv := pr (Sum.inl 3); let Tv := pr (Sum.inl 4)
  have dfv : DiophFn fun w : α ⊕ γ → ℕ => f (w ∘ Sum.inl) := reindex_diophFn Sum.inl df
  have dqv : DiophFn fun w : α ⊕ γ → ℕ => (q.map σq w).natAbs := abs_poly_dioph _
  have dpv : DiophFn fun w : α ⊕ γ → ℕ => (p.map σp w).natAbs := abs_poly_dioph _
  have dM : DiophFn fun w : α ⊕ γ → ℕ => 1 + (C w + 1) * Tv w :=
    add_dioph (const_dioph 1) (mul_dioph (add_dioph (dpr _) (const_dioph 1)) (dpr _))
  let S' : Set (α ⊕ γ → ℕ) :=
    {w | N w = f (w ∘ Sum.inl)} ∩ {w | Qv w = (q.map σq w).natAbs + N w} ∩
    {w | Tv w = (Qv w).factorial} ∩
    {w | 1 ≤ Tv w ∧ 1 + (C w + 1) * Tv w = prodAP 1 (Tv w) (N w)} ∩
    {w | ∀ i ∈ Fβ, w ∈ {w : α ⊕ γ → ℕ |
        1 + (C w + 1) * Tv w ∣ (U w + 1).factorial * (pr (Sum.inr i) w).choose (U w + 1)}} ∩
    {w | 1 + (C w + 1) * Tv w ∣ (p.map σp w).natAbs}
  have dS' : Dioph S' := by
    refine Dioph.inter (Dioph.inter (Dioph.inter (Dioph.inter (Dioph.inter ?_ ?_) ?_) ?_) ?_) ?_
    · exact eq_dioph (dpr _) dfv
    · exact eq_dioph (dpr _) (add_dioph dqv (dpr _))
    · exact eq_dioph (dpr _) (factorial_dioph (dpr _))
    · exact prodAP_dioph (const_dioph 1) (dpr _) (dpr _) dM
    · exact dioph_finset_forall Fβ _ (fun i _ => dvd_dioph dM
        (mul_dioph (factorial_dioph (add_dioph (dpr _) (const_dioph 1)))
          (choose_dioph (dpr _) (add_dioph (dpr _) (const_dioph 1)))))
    · exact dvd_dioph dM dpv
  have dEx : Dioph {v : α → ℕ | ∃ x : γ → ℕ, (Sum.elim (v) (x)) ∈ S'} := ex_dioph dS'
  have d0 : Dioph {v : α → ℕ | f v = 0} := eq_dioph df (const_dioph 0)
  refine Dioph.ext (Dioph.union d0 dEx) (fun v => ?_)
  -- the equivalence
  have h1 : (∀ k < f v, (Option.elim' (k) (v)) ∈ S) ↔ ∀ k < f v, ∃ t : β → ℕ, p (Sum.elim ((Option.elim' (k) (v))) (t)) = 0 :=
    forall₂_congr fun k _ => hp _
  show (f v = 0 ∨ ∃ x : γ → ℕ, (Sum.elim (v) (x)) ∈ S') ↔ ∀ k < f v, (Option.elim' (k) (v)) ∈ S
  rw [h1, bqt_core p q Fβ hsupp hq0 hq v (f v)]
  apply or_congr_right
  constructor
  · rintro ⟨x, ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, ⟨_, e4⟩⟩, e5⟩, e6⟩⟩
    have e1' : x (Sum.inl 2) = f v := e1
    have e2' : x (Sum.inl 3) = (q.map σq (Sum.elim (v) (x))).natAbs + x (Sum.inl 2) := e2
    rw [Poly.map_apply, comp_σq] at e2'
    have e3' : x (Sum.inl 4) = (x (Sum.inl 3)).factorial := e3
    have e4' : 1 + (x (Sum.inl 1) + 1) * x (Sum.inl 4) = prodAP 1 (x (Sum.inl 4)) (x (Sum.inl 2)) :=
      e4
    have e5' : ∀ i ∈ Fβ, 1 + (x (Sum.inl 1) + 1) * x (Sum.inl 4) ∣
        (x (Sum.inl 0) + 1).factorial * (x (Sum.inr i)).choose (x (Sum.inl 0) + 1) := e5
    have e6' : 1 + (x (Sum.inl 1) + 1) * x (Sum.inl 4) ∣ (p.map σp (Sum.elim (v) (x))).natAbs := e6
    rw [Poly.map_apply, comp_σp] at e6'
    have hT : x (Sum.inl 4) =
        ((q (Sum.elim ((Option.elim' (f v) (v))) (fun _ => x (Sum.inl 0)))).natAbs + f v).factorial := by
      rw [e3', e2', e1']
    refine ⟨x (Sum.inl 0), x (Sum.inl 1), fun b => x (Sum.inr b), ?_, ?_, ?_⟩
    · rw [← hT, ← e1']; exact e4'
    · intro i hi; rw [← hT]; exact e5' i hi
    · rw [← hT]; exact Int.natCast_dvd.mpr e6'
  · rintro ⟨u, c, a, c1, c2, c3⟩
    set Q := (q (Sum.elim ((Option.elim' (f v) (v))) (fun _ => u))).natAbs + f v with hQ
    refine ⟨Sum.elim ![u, c, f v, Q, Q.factorial] a, ?_⟩
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
    · show f v = f v; rfl
    · show Q = (q.map σq (Sum.elim (v) (Sum.elim ![u, c, f v, Q, Q.factorial] a))).natAbs + f v
      rw [Poly.map_apply, comp_σq]; rfl
    · show Q.factorial = Q.factorial; rfl
    · show 1 ≤ Q.factorial; exact Nat.factorial_pos Q
    · show 1 + (c + 1) * Q.factorial = prodAP 1 Q.factorial (f v); exact c1
    · intro i hi
      show 1 + (c + 1) * Q.factorial ∣ (u + 1).factorial * (a i).choose (u + 1)
      exact c2 i hi
    · show 1 + (c + 1) * Q.factorial ∣ (p.map σp (Sum.elim (v) (Sum.elim ![u, c, f v, Q, Q.factorial] a))).natAbs
      rw [Poly.map_apply, comp_σp]
      exact Int.natCast_dvd.mp c3

end BQT

end DPRM

/-!
# DPRM, part 2: r.e. sets are Diophantine; Hilbert's tenth problem

Pairing and the β-function are Diophantine; primitive recursive functions are Diophantine
(`DPRM.primrec_dioph`); recursively enumerable sets are Diophantine (`DPRM.re_dioph`, unary form);
Hilbert's tenth problem is unsolvable (`DPRM.hilbert_tenth`).
-/

open ArithmeticFunction Finset

namespace DPRM



/-! ## Step 2a: pairing and the β-function are Diophantine -/

section Pairing
open Dioph

theorem pair_vec_dioph : DiophFn fun v : Vector3 ℕ 2 => Nat.pair (v &0) (v &1) := by
  rw [diophFn_vec]
  have h : @Dioph (Fin2 3) _ := (D&1 D< D&2 D∧ D&0 D= D&2 D* D&2 D+ D&1) D∨
    (D&2 D≤ D&1 D∧ D&0 D= D&1 D* D&1 D+ D&1 D+ D&2)
  refine Dioph.ext h (fun v => ?_)
  show (v &1 < v &2 ∧ v &0 = v &2 * v &2 + v &1) ∨ (v &2 ≤ v &1 ∧ v &0 = v &1 * v &1 + v &1 + v &2)
    ↔ Nat.pair (v &1) (v &2) = v &0
  unfold Nat.pair
  split_ifs with hlt
  · constructor
    · rintro (⟨_, e⟩ | ⟨hle, _⟩)
      · exact e.symm
      · omega
    · intro e; exact Or.inl ⟨hlt, e.symm⟩
  · constructor
    · rintro (⟨h1, _⟩ | ⟨_, e⟩)
      · exact absurd h1 hlt
      · exact e.symm
    · intro e; exact Or.inr ⟨by omega, e.symm⟩

theorem pair_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.pair (f v) (g v) :=
  diophFn_comp2 df dg pair_vec_dioph

theorem unpair_left_vec_dioph : DiophFn fun v : Vector3 ℕ 1 => (v &0).unpair.1 := by
  rw [diophFn_vec]
  have h := (D∃) 2 <| D&2 D= pair_dioph (D&1) (D&0)
  refine Dioph.ext h (fun v => ?_)
  show (∃ y, v &1 = Nat.pair (v &0) y) ↔ (v &1).unpair.1 = v &0
  constructor
  · rintro ⟨y, e⟩; rw [e, Nat.unpair_pair]
  · intro e; exact ⟨(v &1).unpair.2, by rw [← e, Nat.pair_unpair]⟩

theorem unpair_right_vec_dioph : DiophFn fun v : Vector3 ℕ 1 => (v &0).unpair.2 := by
  rw [diophFn_vec]
  have h := (D∃) 2 <| D&2 D= pair_dioph (D&0) (D&1)
  refine Dioph.ext h (fun v => ?_)
  show (∃ y, v &1 = Nat.pair y (v &0)) ↔ (v &1).unpair.2 = v &0
  constructor
  · rintro ⟨y, e⟩; rw [e, Nat.unpair_pair]
  · intro e; exact ⟨(v &1).unpair.1, by rw [← e, Nat.pair_unpair]⟩

open Vector3 in
theorem unpair_left_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v).unpair.1 :=
  diophFn_comp unpair_left_vec_dioph [f] df

open Vector3 in
theorem unpair_right_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v).unpair.2 :=
  diophFn_comp unpair_right_vec_dioph [f] df

theorem beta_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.beta (f v) (g v) :=
  mod_dioph (unpair_left_dioph df)
    (add_dioph (mul_dioph (add_dioph dg (const_dioph 1)) (unpair_right_dioph df)) (const_dioph 1))

end Pairing


/-! ## Step 2b: primitive recursive functions are Diophantine -/

section PrimrecDioph
open Dioph

/-- The sequence computed by primitive recursion. -/
def precSeq (f g : ℕ → ℕ) (z : ℕ) (m : ℕ) : ℕ :=
  m.rec (f z) fun y IH => g (Nat.pair z (Nat.pair y IH))

theorem prec_iff (f g : ℕ → ℕ) (z m r : ℕ) :
    r = precSeq f g z m ↔ ∃ s, Nat.beta s 0 = f z ∧
      (∀ y < m, Nat.beta s (y + 1) = g (Nat.pair z (Nat.pair y (Nat.beta s y)))) ∧
      r = Nat.beta s m := by
  constructor
  · intro hr
    let L := List.ofFn fun i : Fin (m + 1) => precSeq f g z i
    have hb : ∀ i ≤ m, Nat.beta (Nat.unbeta L) i = precSeq f g z i := by
      intro i hi
      have := Nat.beta_unbeta_coe L ⟨i, by simp [L]; omega⟩
      convert this using 1
      simp only [L, Fin.getElem_fin, List.getElem_ofFn]
    refine ⟨Nat.unbeta L, ?_, ?_, ?_⟩
    · rw [hb 0 (Nat.zero_le _)]; rfl
    · intro y hy
      rw [hb (y + 1) hy, hb y (by omega)]; rfl
    · rw [hr, hb m le_rfl]
  · rintro ⟨s, h0, hs, hr⟩
    have : ∀ y ≤ m, Nat.beta s y = precSeq f g z y := by
      intro y
      induction y with
      | zero => intro _; rw [h0]; rfl
      | succ y ih =>
        intro hy
        rw [hs y (by omega), ih (by omega)]; rfl
    rw [hr, this m le_rfl]

/-- `f` maps Diophantine functions to Diophantine functions. -/
def PRD (f : ℕ → ℕ) : Prop :=
  ∀ {α : Type} {h : (α → ℕ) → ℕ}, DiophFn h → DiophFn fun w => f (h w)

theorem prec_case {f g : ℕ → ℕ} (ihf : PRD f) (ihg : PRD g) :
    PRD (Nat.unpaired fun z n => n.rec (f z) fun y IH => g <| Nat.pair z <| Nat.pair y IH) := by
  intro α h dh
  -- over `Option (Option α)`: none = s, some none = r, rest = w
  have dW : DiophFn fun u : Option (Option α) → ℕ => h (u ∘ some ∘ some) :=
    reindex_diophFn (some ∘ some) dh
  have dz := unpair_left_dioph dW
  have dm := unpair_right_dioph dW
  have dA : Dioph {u : Option (Option α) → ℕ |
      Nat.beta (u none) 0 = f (h (u ∘ some ∘ some)).unpair.1} :=
    eq_dioph (beta_dioph (proj_dioph none) (const_dioph 0)) (ihf dz)
  -- over `Option (Option (Option α))`: none = y, some none = s, rest = w
  have dW3 : DiophFn fun u : Option (Option (Option α)) → ℕ => h (u ∘ some ∘ some ∘ some) :=
    reindex_diophFn (some ∘ some ∘ some) dh
  have dz3 := unpair_left_dioph dW3
  have dSB : Dioph {u : Option (Option (Option α)) → ℕ |
      Nat.beta (u (some none)) (u none + 1) =
        g (Nat.pair (h (u ∘ some ∘ some ∘ some)).unpair.1
          (Nat.pair (u none) (Nat.beta (u (some none)) (u none))))} :=
    eq_dioph (beta_dioph (proj_dioph (some none)) (add_dioph (proj_dioph none) (const_dioph 1)))
      (ihg (pair_dioph dz3 (pair_dioph (proj_dioph none)
        (beta_dioph (proj_dioph (some none)) (proj_dioph none)))))
  have dB := forall_lt_dioph dSB dm
  have dC : Dioph {u : Option (Option α) → ℕ |
      u (some none) = Nat.beta (u none) (h (u ∘ some ∘ some)).unpair.2} :=
    eq_dioph (proj_dioph (some none)) (beta_dioph (proj_dioph none) dm)
  have dT := ex1_dioph (Dioph.inter (Dioph.inter dA dB) dC)
  refine Dioph.ext dT (fun v => ?_)
  show (∃ s, (Nat.beta s 0 = f (h (v ∘ some)).unpair.1 ∧
      (∀ y < (h (v ∘ some)).unpair.2, Nat.beta s (y + 1) =
        g (Nat.pair (h (v ∘ some)).unpair.1 (Nat.pair y (Nat.beta s y))))) ∧
      v none = Nat.beta s (h (v ∘ some)).unpair.2) ↔
    precSeq f g (h (v ∘ some)).unpair.1 (h (v ∘ some)).unpair.2 = v none
  simp only [and_assoc]
  rw [eq_comm, prec_iff]

/-- **Every primitive recursive function is Diophantine.** -/
theorem primrec_dioph {f : ℕ → ℕ} (hf : Nat.Primrec f) : PRD f := by
  induction hf with
  | zero => intro α h dh; exact const_dioph 0
  | succ => intro α h dh; exact add_dioph dh (const_dioph 1)
  | left => intro α h dh; exact unpair_left_dioph dh
  | right => intro α h dh; exact unpair_right_dioph dh
  | pair _ _ ihf ihg => intro α h dh; exact pair_dioph (ihf dh) (ihg dh)
  | comp _ _ ihf ihg => intro α h dh; exact ihf (ihg dh)
  | prec _ _ ihf ihg => exact prec_case ihf ihg

end PrimrecDioph


/-! ## Step 3: recursively enumerable sets are Diophantine -/

section RE
open Dioph Nat.Partrec

/-- **DPRM**: every recursively enumerable predicate on `ℕ` is Diophantine. -/
theorem re_dioph {p : ℕ → Prop} (hp : REPred p) : Dioph {v : Unit → ℕ | p (v ())} := by
  classical
  have hF : Nat.Partrec fun n => (Part.assert (p n) fun _ => Part.some ()).map (fun _ => (0 : ℕ)) := by
    have : Partrec fun n : ℕ => (Part.assert (p n) fun _ => Part.some ()).map
        (fun _ : Unit => (0 : ℕ)) :=
      Partrec.map hp ((Computable.const 0).comp Computable.snd).to₂
    exact Partrec.nat_iff.mp this
  obtain ⟨c, hc⟩ := Code.exists_code.mp hF
  have hdom : ∀ n, p n ↔ (Code.eval c n).Dom := by
    intro n; rw [hc]; simp [Part.assert]
  let G : ℕ → ℕ := fun m => Encodable.encode (Code.evaln m.unpair.1 c m.unpair.2)
  have hG : Nat.Primrec G := by
    apply Primrec.nat_iff.mp
    exact Primrec.encode.comp (Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.unpair) (Primrec.const c))
        (Primrec.snd.comp Primrec.unpair)))
  have hkey : ∀ n, p n ↔ ∃ k, G (Nat.pair k n) ≠ 0 := by
    intro n
    rw [hdom n]
    simp only [G, Nat.unpair_pair]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Code.evaln_complete.mp (Part.get_mem h)
      refine ⟨k, ?_⟩
      rw [Option.mem_def] at hk
      rw [hk]; simp
    · rintro ⟨k, hk⟩
      rcases ho : Code.evaln k c n with _ | x
      · rw [ho] at hk; simp at hk
      · exact Part.dom_iff_mem.mpr ⟨x, Code.evaln_complete.mpr ⟨k, ho⟩⟩
  have dS : Dioph {u : Option Unit → ℕ | G (Nat.pair (u none) (u (some ()))) ≠ 0} :=
    ne_dioph (primrec_dioph hG (pair_dioph (proj_dioph none) (proj_dioph (some ()))))
      (const_dioph 0)
  refine Dioph.ext (ex1_dioph dS) (fun v => ?_)
  show (∃ k, G (Nat.pair k (v ())) ≠ 0) ↔ p (v ())
  exact (hkey _).symm

/-! ## Step 4: Hilbert's tenth problem -/

/-- **Hilbert's tenth problem is unsolvable**: there is a polynomial `P` such that solvability of
`P(n, t) = 0` in `t` is not a computable predicate of `n`. -/
theorem hilbert_tenth : ∃ (β : Type) (P : Poly (Unit ⊕ β)),
    ¬ ComputablePred fun n : ℕ => ∃ t : β → ℕ, P (Sum.elim (fun _ => n) t) = 0 := by
  let q : ℕ → Prop := fun n => (Code.eval (Denumerable.ofNat Code n) 0).Dom
  have hq : REPred q :=
    Partrec.dom_re (Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0))
  obtain ⟨β, P, hP⟩ := re_dioph hq
  refine ⟨β, P, fun hc => ?_⟩
  have hq' : ComputablePred q := by
    refine ComputablePred.of_eq hc (fun n => ?_)
    have := hP (fun _ => n)
    exact this.symm
  apply ComputablePred.halting_problem 0
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp hq'
  refine ComputablePred.computable_iff.mpr ⟨fun c => f (Encodable.encode c),
    hf.comp Computable.encode, ?_⟩
  funext c
  have := congrFun hfe (Encodable.encode c)
  simp only [q, Denumerable.ofNat_encode] at this
  exact this

end RE

end DPRM
end DiophantineInput

namespace Astra486

/-- Polynomial expressions with integer coefficients and only finitely many arguments. -/
inductive Expr : ((ℕ → ℝ) → ℝ) → Prop
  | var (i : ℕ) : Expr (fun x => x i)
  | const (c : ℤ) : Expr (fun _ => c)
  | sub {f g} (hf : Expr f) (hg : Expr g) : Expr (fun x => f x - g x)
  | mul {f g} (hf : Expr f) (hg : Expr g) : Expr (fun x => f x * g x)

theorem Expr.add {f g} (hf : Expr f) (hg : Expr g) : Expr (fun x => f x + g x) := by
  simpa using hf.sub ((Expr.const 0).sub hg)

theorem Expr.pow {f} (hf : Expr f) (k : ℕ) : Expr (fun x => (f x)^k) := by
  induction k with
  | zero => simpa using Expr.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

open Real

noncomputable def lattice (m : ℕ → ℤ) : ℕ → ℝ := fun i => π * m i

def block (m : ℕ → ℤ) (i : ℕ) : ℕ :=
  (m (4*i+2)).natAbs ^ 2 + (m (4*i+3)).natAbs ^ 2 +
  (m (4*i+4)).natAbs ^ 2 + (m (4*i+5)).natAbs ^ 2

theorem block_surj (a : ℕ) (v : ℕ → ℕ) :
    ∃ m : ℕ → ℤ, m 0 = 1 ∧ m 1 = a ∧ ∀ i, block m i = v i := by
  choose b c d e h using fun i => Nat.sum_four_squares (v i)
  let m : ℕ → ℤ := fun k => if k = 0 then 1 else if k = 1 then a else
    let i := (k-2)/4
    match (k-2)%4 with
    | 0 => b i
    | 1 => c i
    | 2 => d i
    | _ => e i
  refine ⟨m, by simp [m], by simp [m], ?_⟩
  intro i
  have h0 : m (4*i+2) = b i := by
    simp only [m, if_neg (show 4*i+2 ≠ 0 by omega), if_neg (show 4*i+2 ≠ 1 by omega)]
    rw [show (4*i+2-2)/4 = i by omega, show (4*i+2-2)%4 = 0 by omega]
    rfl
  have h1 : m (4*i+3) = c i := by
    simp only [m, if_neg (show 4*i+3 ≠ 0 by omega), if_neg (show 4*i+3 ≠ 1 by omega)]
    rw [show (4*i+3-2)/4 = i by omega, show (4*i+3-2)%4 = 1 by omega]
    rfl
  have h2 : m (4*i+4) = d i := by
    simp only [m, if_neg (show 4*i+4 ≠ 0 by omega), if_neg (show 4*i+4 ≠ 1 by omega)]
    rw [show (4*i+4-2)/4 = i by omega, show (4*i+4-2)%4 = 2 by omega]
    rfl
  have h3 : m (4*i+5) = e i := by
    simp only [m, if_neg (show 4*i+5 ≠ 0 by omega), if_neg (show 4*i+5 ≠ 1 by omega)]
    rw [show (4*i+5-2)/4 = i by omega, show (4*i+5-2)%4 = 3 by omega]
    rfl
  simpa [block, h0, h1, h2, h3] using h i

theorem homogenize {β : Type} (p : Poly (Unit ⊕ β)) (addr : β → ℕ) :
    ∃ (H : (ℕ → ℝ) → ℝ) (d : ℕ), Expr H ∧
      ∀ (a : ℕ) (m : ℕ → ℤ), m 0 = 1 → m 1 = a →
        H (lattice m) = π^d * (p (Sum.elim (fun _ => a) (fun i => block m (addr i))) : ℝ) := by
  induction p using Poly.induction with
  | H1 i =>
    rcases i with ⟨⟩ | b
    · exact ⟨_, 1, Expr.var 1, fun a m _ h1 => by simp [lattice, h1]⟩
    · let j := 4*addr b
      refine ⟨_, 2, ((((Expr.var (j+2)).pow 2).add ((Expr.var (j+3)).pow 2)).add
        ((Expr.var (j+4)).pow 2)).add ((Expr.var (j+5)).pow 2), ?_⟩
      intro a m h0 h1
      simp [lattice, block, j, sq_abs]
      ring
  | H2 c => exact ⟨_, 0, Expr.const c, fun a m _ _ => by simp⟩
  | H3 f g hf hg =>
    obtain ⟨F, d, hF, hf⟩ := hf
    obtain ⟨G, e, hG, hg⟩ := hg
    refine ⟨_, d+e, (hF.mul ((Expr.var 0).pow e)).sub (hG.mul ((Expr.var 0).pow d)), ?_⟩
    intro a m h0 h1
    rw [hf a m h0 h1, hg a m h0 h1, Poly.sub_apply, Int.cast_sub, pow_add,
      show lattice m 0 = π by simp [lattice, h0]]
    ring
  | H4 f g hf hg =>
    obtain ⟨F, d, hF, hf⟩ := hf
    obtain ⟨G, e, hG, hg⟩ := hg
    refine ⟨_, d+e, hF.mul hG, ?_⟩
    intro a m h0 h1
    rw [hf a m h0 h1, hg a m h0 h1, Poly.mul_apply, Int.cast_mul, pow_add]
    ring

end Astra486

namespace Astra486
open Real

theorem hard_expression :
    ∃ (H : (ℕ → ℝ) → ℝ) (E : ℕ → Prop), Expr H ∧ (¬ ComputablePred E) ∧
      (∀ a, E a → ∃ m : ℕ → ℤ, m 0 = 1 ∧ m 1 = a ∧ H (lattice m) = 0) ∧
      (∀ (a : ℕ) (m : ℕ → ℤ), m 0 = 1 → m 1 = a → |H (lattice m)| < 1 → E a) := by
  classical
  obtain ⟨β, p, hp⟩ := DPRM.hilbert_tenth
  obtain ⟨F, hF⟩ := DPRM.poly_finite_support p
  let addr (b : β) := if hb : Sum.inr b ∈ F then (F.equivFin ⟨Sum.inr b, hb⟩).val else 0
  obtain ⟨H, d, hH, HH⟩ := homogenize p addr
  refine ⟨H, _, hH, hp, ?_, ?_⟩
  · rintro a ⟨z, hz⟩
    let v (i : ℕ) := if hi : i < F.card then
      Sum.elim (fun _ => a) z (F.equivFin.symm ⟨i, hi⟩).val else 0
    obtain ⟨m, hm0, hm1, hm⟩ := block_surj a v
    refine ⟨m, hm0, hm1, ?_⟩
    have heq := hF (Sum.elim (fun _ => a) (fun i => block m (addr i)))
      (Sum.elim (fun _ => a) z)
    have hzero : p (Sum.elim (fun _ => a) (fun i => block m (addr i))) = 0 := by
      refine (heq ?_).trans hz
      rintro (i | b) hi
      · rfl
      · simp [hm, addr, hi, v]
    rw [HH a m hm0 hm1, hzero, Int.cast_zero, mul_zero]
  · intro a m hm0 hm1 h
    refine ⟨fun i => block m (addr i), ?_⟩
    rw [HH a m hm0 hm1, abs_mul] at h
    by_contra hn
    have h1 : (1 : ℝ) ≤ |(p (Sum.elim (fun _ => a) (fun i => block m (addr i))) : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |p (Sum.elim (fun _ => a)
        (fun i => block m (addr i)))| by exact Int.add_one_le_iff.mpr (abs_pos.mpr hn))
    exact h.not_ge (one_le_mul_of_one_le_of_one_le
      (by rw [abs_pow]; exact one_le_pow₀ (by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three])) h1)

end Astra486

namespace Astra486

/-- A dimension, size and Lipschitz bound simultaneously, with the same base. -/
theorem Expr.bound {H} (h : Expr H) :
    ∃ L d : ℕ, ∀ (x y : ℕ → ℝ) (b e : ℝ), 2 ≤ b → 0 ≤ e →
      (∀ i < L, |x i| ≤ b ∧ |y i| ≤ b ∧ |x i-y i| ≤ e) →
      |H x| ≤ b^d ∧ |H y| ≤ b^d ∧ |H x-H y| ≤ b^d * e := by
  induction h with
  | var i =>
    refine ⟨i + 1, 1, fun x y b e hb he h => ?_⟩
    rw [pow_one]
    exact ⟨(h i (by omega)).1, (h i (by omega)).2.1,
      (h i (by omega)).2.2.trans (le_mul_of_one_le_left he (by linarith))⟩
  | const c =>
    obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt |(c : ℝ)| (by norm_num : (1:ℝ) < 2)
    refine ⟨0, d, fun x y b e hb he h => ?_⟩
    have hc := hd.le.trans (pow_le_pow_left₀ (by norm_num) hb d)
    refine ⟨hc, hc, ?_⟩
    rw [sub_self, abs_zero]
    exact mul_nonneg (pow_nonneg (by linarith) _) he
  | @sub f g _ _ hf hg =>
    obtain ⟨L, d, hf⟩ := hf
    obtain ⟨K, c, hg⟩ := hg
    refine ⟨max L K, d+c+1, fun x y b e hb he h => ?_⟩
    obtain ⟨fx, fy, fd⟩ := hf x y b e hb he fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))
    obtain ⟨gx, gy, gd⟩ := hg x y b e hb he fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))
    have hb1 : 1 ≤ b := by linarith
    have bd : b^d + b^c ≤ b^(d+c+1) := by
      have h1 := pow_le_pow_right₀ hb1 (show d ≤ d+c by omega)
      have h2 := pow_le_pow_right₀ hb1 (show c ≤ d+c by omega)
      rw [pow_succ]
      nlinarith [show 0 ≤ b^(d+c) from pow_nonneg (by linarith) _]
    refine ⟨(abs_sub _ _).trans ((add_le_add fx gx).trans bd),
      (abs_sub _ _).trans ((add_le_add fy gy).trans bd), ?_⟩
    rw [show f x - g x - (f y - g y) = (f x - f y) - (g x - g y) by ring]
    refine (abs_sub _ _).trans ((add_le_add fd gd).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right bd he
  | @mul f g _ _ hf hg =>
    obtain ⟨L, d, hf⟩ := hf
    obtain ⟨K, c, hg⟩ := hg
    refine ⟨max L K, d+c+1, fun x y b e hb he h => ?_⟩
    obtain ⟨fx, fy, fd⟩ := hf x y b e hb he fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))
    obtain ⟨gx, gy, gd⟩ := hg x y b e hb he fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))
    have hb0 : 0 ≤ b := by linarith
    have hb1 : 1 ≤ b := by linarith
    have bd : b^d * b^c ≤ b^(d+c+1) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hb1 (by omega)
    rw [abs_mul, abs_mul]
    refine ⟨(mul_le_mul fx gx (abs_nonneg _) (pow_nonneg hb0 _)).trans bd,
      (mul_le_mul fy gy (abs_nonneg _) (pow_nonneg hb0 _)).trans bd, ?_⟩
    rw [show f x*g x - f y*g y = (f x-f y)*g x + f y*(g x-g y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul fd gx (abs_nonneg _) (by positivity))
      (mul_le_mul fy gd (abs_nonneg _) (by positivity))).trans ?_
    rw [pow_succ, pow_add]
    calc
      _ = (b^d * b^c * 2)*e := by ring
      _ ≤ _ := by gcongr

end Astra486

namespace Astra486
open Real

theorem atan_gap {x : ℝ} (hx : 0 ≤ x) : |arctan x - x| ≤ x^3 := by
  have ha := arctan_nonneg.mpr hx
  have hle := le_tan ha (arctan_lt_pi_div_two x)
  rw [tan_arctan] at hle
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hs := Real.sin_le ha
  rw [sin_arctan] at hs
  have hb : √(1+x^2) ≤ 1+x^2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (x^2)]⟩
  have h' := (div_le_iff₀ (by positivity : 0 < √(1+x^2))).mp hs
  have hc := mul_le_mul_of_nonneg_left hb ha
  nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg x)]

theorem abs_sin_period (x : ℝ) (k : ℤ) : |sin (x-π*k)| = |sin x| := by
  rw [mul_comm π, sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]

theorem period_near (x : ℝ) : ∃ k : ℤ, |x-π*k| ≤ 2*|sin x| := by
  let k := round (x/π)
  refine ⟨k, ?_⟩
  have h : |x-π*k| ≤ π/2 := by
    rw [show x-π*k = π*(x/π-k) by field_simp [Real.pi_pos.ne'],
      abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round (x/π)) Real.pi_pos.le).trans_eq (by ring)
  have hl := Real.mul_abs_le_abs_sin h
  rw [abs_sin_period, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hl
  nlinarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le (abs_nonneg (sin x))]

theorem sin_double_gap (x : ℝ) (k : ℤ) :
    |sin (2*x)/2-(x-π*k)| ≤ |x-π*k|^3 := by
  have h := Real.abs_sub_sin_le (2*(x-π*k))
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    show 2*(x-π*k) = 2*x-k*(2*π) by ring, sin_sub_int_mul_two_pi] at h
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [pow_nonneg (abs_nonneg (x-π*k)) 3]

noncomputable def angle (r u t : ℝ) (i : ℕ) := t * arctan (1/(u*r^i))
noncomputable def digit (r u t : ℝ) (i : ℕ) := r * (sin (2*angle r u t (i+1))/2)


theorem angle_gap {r u t : ℝ} (hr : 1 ≤ r) (hu : r^2 ≤ u)
    (ht : 0 ≤ t) (ht' : t ≤ u^2) (i : ℕ) :
    |angle r u t i - t/(u*r^i)| ≤ 1/r^2 := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hi : u ≤ u*r^i := le_mul_of_one_le_right hu0.le (one_le_pow₀ hr)
  have hdiv : 1/(u*r^i) ≤ 1/u := one_div_le_one_div_of_le hu0 hi
  rw [angle, show t/(u*r^i) = t*(1/(u*r^i)) by ring, ← mul_sub, abs_mul, abs_of_nonneg ht]
  calc
    _ ≤ t*(1/(u*r^i))^3 := mul_le_mul_of_nonneg_left (atan_gap (by positivity)) ht
    _ ≤ u^2*(1/u)^3 := by gcongr
    _ = 1/u := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) hu

end Astra486

namespace Astra486
open Real

theorem digit_error {q r u t : ℝ} {i : ℕ} {k l : ℤ}
    (hq : 1 ≤ q) (hr : q ≤ r) (hr' : r ≤ q^2) (hu : r^2 ≤ u)
    (ht : 0 ≤ t) (ht' : t ≤ u^2)
    (hk : |angle r u t i - π*k| ≤ 1/q)
    (hl : |angle r u t (i+1) - π*l| ≤ 1/q) :
    |digit r u t i - π*((k:ℝ)-r*l)| ≤ 4/q := by
  have hr1 := hq.trans hr
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hd (i : ℕ) := angle_gap hr1 hu ht ht' i
  have h1 : |r*(sin (2*angle r u t (i+1))/2 - (angle r u t (i+1) - π*l))| ≤ 1/q := by
    rw [abs_mul, abs_of_pos hr0]
    calc
      _ ≤ q^2*(1/q)^3 := mul_le_mul hr'
        ((sin_double_gap _ _).trans (pow_le_pow_left₀ (abs_nonneg _) hl _))
        (abs_nonneg _) (sq_nonneg q)
      _ = _ := by field_simp
  have h2 : |r*(angle r u t (i+1) - t/(u*r^(i+1)))| ≤ 1/q := by
    rw [abs_mul, abs_of_pos hr0]
    calc
      _ ≤ r*(1/r^2) := mul_le_mul_of_nonneg_left (hd (i+1)) hr0.le
      _ = 1/r := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le hq0 hr
  have h3 : |angle r u t i - t/(u*r^i)| ≤ 1/q :=
    (hd i).trans (one_div_le_one_div_of_le hq0 (hr.trans (by nlinarith)))
  have heq : r * (t/(u*r^(i+1))) = t/(u*r^i) := by
    rw [pow_succ]
    field_simp
  rw [abs_le] at h1 h2 h3 hk ⊢
  rw [show 4/q = 4*(1/q) by ring]
  unfold digit
  constructor <;> linarith only [h1,h2,h3,hk,heq]

end Astra486

namespace Astra486
open Real Finset
noncomputable section

def Controlled (H : (ℕ → ℝ) → ℝ) (L d : ℕ) : Prop :=
  2 ≤ L ∧ ∀ (x y : ℕ → ℝ) (b e : ℝ), 2 ≤ b → 0 ≤ e →
    (∀ i < L, |x i| ≤ b ∧ |y i| ≤ b ∧ |x i-y i| ≤ e) → |H x-H y| ≤ b^d * e

theorem Expr.control {H} (h : Expr H) : ∃ L d : ℕ, Controlled H L d := by
  obtain ⟨l,d,hd⟩ := h.bound
  exact ⟨l+2,d,by omega, fun x y b e hb he hxy =>
    (hd x y b e hb he fun i hi => hxy i (by omega)).2.2⟩

def score (H : (ℕ → ℝ) → ℝ) (L : ℕ) (a : ℕ) (t j q r u : ℝ) : ℝ :=
  (digit r u t 0-3)^2 + (digit r u t 1 - a * digit r u t 0)^2 +
  (H (digit r u t))^2 + (∑ i ∈ range (L+1), (q * sin (angle r u t i))^2) +
  (t / u^2)^2 + (100/j)^2

def gate (H : (ℕ → ℝ) → ℝ) (L d : ℕ) (a : ℕ) (t j : ℝ) : ℝ :=
  let q := j^(d+3)
  let r := j*q
  score H L a t j q r (r^(L+2))

structure Scales (d L : ℕ) (j q r u : ℝ) : Prop where
  large : 100 ≤ j
  mid : q = j^(d+3)
  step : r = j*q
  start : u = r^(L+2)

variable {d L : ℕ} {j q r u t : ℝ}

theorem Scales.facts (h : Scales d L j q r u) :
    1 ≤ q ∧ j ≤ q ∧ q ≤ r ∧ r ≤ q^2 ∧ r^2 ≤ u ∧
    4/q ≤ 1/100 ∧ j * (4/q) ≤ 1/100 ∧ j^d * (4/q) ≤ 1/100 := by
  have hj := h.large
  have hj1 : 1 ≤ j := by linarith
  have hj0 : 0 < j := by linarith
  have hjq : j ≤ q := by
    rw [h.mid]
    exact le_self_pow₀ hj1 (by omega)
  have hq0 : 0 < q := by linarith
  have hqr : q ≤ r := by rw [h.step]; exact le_mul_of_one_le_left hq0.le hj1
  have hq : 1 ≤ q := by linarith
  have hd : 1 ≤ j^d := one_le_pow₀ hj1
  have hq3 : j^3 ≤ q := by rw [h.mid]; exact pow_le_pow_right₀ hj1 (by omega)
  have hsq : 10000 ≤ j^2 := by nlinarith
  have hcub : 400*j ≤ j^3 := by nlinarith [mul_le_mul_of_nonneg_right hsq hj0.le]
  have hjc : 400 ≤ j^3 := by linarith
  refine ⟨hq,hjq,hqr,?_,?_,?_,?_,?_⟩
  · rw [h.step, sq]
    exact mul_le_mul_of_nonneg_right hjq hq0.le
  · rw [h.start]
    exact pow_le_pow_right₀ (hq.trans hqr) (by omega)
  · rw [div_le_div_iff₀ hq0 (by norm_num)]
    linarith
  · rw [← mul_div_assoc, div_le_div_iff₀ hq0 (by norm_num)]
    linarith
  · rw [← mul_div_assoc, div_le_div_iff₀ hq0 (by norm_num), h.mid, pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hjc (by linarith : 0 ≤ j^d)]

theorem gate_parts {H : (ℕ → ℝ) → ℝ} {a : ℕ} (hj : 1 ≤ j) (hu : 0 < u)
    (h : score H L a t j q r u < 1/4) :
    100 ≤ j ∧ t ≤ u^2 ∧ |digit r u t 0-3| < 1/2 ∧
    |digit r u t 1 - a*digit r u t 0| < 1/2 ∧ |H (digit r u t)| < 1/2 ∧
    ∀ i ≤ L, |q*sin (angle r u t i)| < 1/2 := by
  let S := ∑ i ∈ range (L+1), (q*sin (angle r u t i))^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have cut (x : ℝ) (hx : x^2 < 1/4) : |x| < 1/2 :=
    (sq_lt_sq.mp (show x^2 < (1/2:ℝ)^2 by linarith)).trans_eq (abs_of_pos (by norm_num))
  unfold score at h
  have h1 := sq_nonneg (digit r u t 0-3)
  have h2 := sq_nonneg (digit r u t 1-a*digit r u t 0)
  have h3 := sq_nonneg (H (digit r u t))
  have h4 := sq_nonneg (t/u^2)
  have h5 := sq_nonneg (100/j)
  unfold S at hS
  refine ⟨?_, ?_, cut _ (by linarith), cut _ (by linarith), cut _ (by linarith), ?_⟩
  · have ht := (abs_lt.mp (cut (100/j) (by linarith))).2
    rw [div_lt_iff₀ (by linarith : 0 < j)] at ht
    linarith
  · have ht := (abs_lt.mp (cut (t/u^2) (by linarith))).2
    rw [div_lt_iff₀ (by positivity : 0 < u^2)] at ht
    linarith [sq_nonneg u]
  · intro i hi
    have hi' : (q*sin (angle r u t i))^2 ≤ S :=
      Finset.single_le_sum (f := fun k => (q*sin (angle r u t k))^2)
        (fun k _ => sq_nonneg _) (Finset.mem_range.mpr (show i < L+1 by omega))
    unfold S at hi'
    exact cut _ (by linarith)

end
end Astra486

namespace Astra486
open Real Finset

theorem lattice_close {m n : ℤ} (h : |π*m - π*n| < 2) : m = n := by
  by_contra hn
  have hgap : (1 : ℝ) ≤ |(m:ℝ)-n| := by
    exact_mod_cast (show (1 : ℤ) ≤ |m - n| from Int.add_one_le_iff.mpr
      (abs_pos.mpr (sub_ne_zero.mpr hn)))
  rw [← mul_sub, abs_mul, abs_of_pos pi_pos] at h
  nlinarith [pi_gt_three]

theorem score_sound {H : (ℕ → ℝ) → ℝ} {L d a j : ℕ} {t q r u : ℝ}
    (hH : Controlled H L d) (hj : 1 ≤ j) (ht : 0 ≤ t)
    (hq : q = (j : ℝ)^(d+3)) (hr : r = j*q) (hu : u = r^(L+2))
    (h : score H L a t j q r u < 1/4) :
    ∃ m : ℕ → ℤ, m 0 = 1 ∧ m 1 = a ∧ |H (lattice m)| < 1 := by
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hq0 : 0 < q := hq.symm ▸ (by positivity : 0 < (j:ℝ)^(d+3))
  have hr0 : 0 < r := by rw [hr]; positivity
  have hu0 : 0 < u := by rw [hu]; positivity
  obtain ⟨hj',ht',ha,hb,hc,hs⟩ := gate_parts (by exact_mod_cast hj) hu0 h
  have scale : Scales d L j q r u := ⟨hj',hq,hr,hu⟩
  obtain ⟨hq1,hjq,hqr,hqr',hru,he1,he2,he3⟩ := scale.facts
  let R : ℤ := (j:ℤ)*j^(d+3)
  have hR : (R:ℝ) = r := by simp [R,hr,hq]
  choose k hk using fun i => period_near (angle r u t i)
  have near (i : ℕ) (hi : i ≤ L) : |angle r u t i - π*k i| ≤ 1/q := by
    refine (hk i).trans ?_
    have hsin := hs i hi
    rw [abs_mul, abs_of_pos hq0] at hsin
    rw [le_div_iff₀ hq0]
    nlinarith
  let m : ℕ → ℤ := fun i => k i - R*k (i+1)
  have err (i : ℕ) (hi : i < L) : |digit r u t i - lattice m i| ≤ 4/q := by
    have he := digit_error hq1 hqr hqr' hru ht ht' (near i hi.le) (near (i+1) hi)
    simpa only [lattice, m, Int.cast_sub, Int.cast_mul, hR] using he
  have db (i : ℕ) (hi : i < L) : |digit r u t i| ≤ (j:ℝ)/2 := by
    have hsin := hs (i+1) hi
    rw [abs_mul, abs_of_pos hq0] at hsin
    rw [digit, sin_two_mul, abs_mul, abs_of_pos hr0, hr,
      show 2 * sin (angle ((j:ℝ)*q) u t (i+1)) * cos (angle ((j:ℝ)*q) u t (i+1))/2 =
        sin (angle ((j:ℝ)*q) u t (i+1)) * cos (angle ((j:ℝ)*q) u t (i+1)) by ring, abs_mul]
    rw [hr] at hsin
    calc
      _ ≤ j*q*(|sin (angle ((j:ℝ)*q) u t (i+1))| * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsin.le hj0.le]
  obtain ⟨hL,est⟩ := hH
  have e0 := err 0 (by omega)
  have e1 := err 1 (by omega)
  have d1 := db 1 (by omega)
  have m0 : m 0 = 1 := by
    apply lattice_close
    rw [Int.cast_one, mul_one]
    unfold lattice at e0
    rw [abs_le] at e0
    rw [abs_lt] at ha ⊢
    constructor <;> linarith [pi_lt_four, pi_gt_three]
  have a0 : 0 ≤ (a:ℝ) := Nat.cast_nonneg _
  have aj : (a:ℝ) ≤ j := by
    have h0 := (abs_lt.mp ha).1
    have h1 := (abs_lt.mp hb).1
    nlinarith [(abs_le.mp d1).2]
  have m1 : m 1 = a := by
    apply lattice_close
    rw [Int.cast_natCast]
    rw [lattice,m0,Int.cast_one,mul_one,abs_le] at e0
    rw [lattice,abs_le] at e1
    have mul0 := mul_le_mul_of_nonneg_left e0.1 a0
    have mul1 := mul_le_mul_of_nonneg_left e0.2 a0
    have ae := mul_le_mul_of_nonneg_right aj (show 0 ≤ 4/q by positivity)
    rw [abs_lt] at hb ⊢
    constructor <;> linarith
  refine ⟨m,m0,m1,?_⟩
  have he := est (digit r u t) (lattice m) j (4/q) (by linarith) (by positivity) (by
    intro i hi
    refine ⟨(db i hi).trans (by linarith), ?_, err i hi⟩
    have htri := abs_sub (digit r u t i) (digit r u t i - lattice m i)
    rw [sub_sub_cancel] at htri
    linarith [db i hi, err i hi])
  rw [abs_lt] at hc ⊢
  rw [abs_le] at he
  constructor <;> linarith

end Astra486

namespace Astra486
open Real

/-- A leading digit 1 keeps the address positive even when lower digits are signed. -/
theorem addresses {r : ℝ} {R : ℤ} (hr : 1 ≤ r) (hR : (R:ℝ) = r)
    (L : ℕ) (m : ℕ → ℤ) (hm : ∀ i < L, |π*m i| ≤ r-1) :
    ∃ k : ℕ → ℤ, 1 ≤ (k 0 : ℝ) ∧ (k 0 : ℝ) ≤ 2*r^L-1 ∧
      ∀ i < L, (k i : ℝ) - r*k (i+1) = (m i : ℝ) := by
  induction L generalizing m with
  | zero => exact ⟨fun _ => 1, by norm_num, by norm_num, fun i hi => by omega⟩
  | succ L ih =>
    obtain ⟨k,hk0,hk1,hk⟩ := ih (fun i => m (i+1)) (fun i hi => hm _ (by omega))
    have hm0 := hm 0 (Nat.succ_pos _)
    rw [abs_mul, abs_of_pos pi_pos] at hm0
    have hs : |(m 0 : ℝ)| ≤ r-1 := by
      nlinarith [pi_gt_three,abs_nonneg (m 0 : ℝ)]
    rw [abs_le] at hs
    refine ⟨fun i => Nat.casesOn i (m 0 + R*k 0) k, ?_, ?_, ?_⟩
    · change 1 ≤ ((m 0 + R*k 0:ℤ):ℝ)
      simp only [Int.cast_add,Int.cast_mul,hR]
      nlinarith
    · change ((m 0 + R*k 0:ℤ):ℝ) ≤ 2*r^(L+1)-1
      simp only [Int.cast_add,Int.cast_mul,hR,pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hk1 (show 0 ≤ r by linarith)]
    · rintro (_|i) hi
      · simp [hR]
      · exact hk i (by omega)

theorem address_time {r u : ℝ} {L : ℕ} {k : ℕ → ℤ}
    (hr : 100 ≤ r) (hu : u = r^(L+2)) (hk0 : 1 ≤ (k 0 : ℝ))
    (hk1 : (k 0 : ℝ) ≤ 2*r^L-1) :
    ∃ n : ℕ, r ≤ (n : ℝ) ∧ (n : ℝ) / u^2 ≤ 1/100 ∧
      |(n : ℝ)/u-π*k 0| ≤ 1/u := by
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hu1 : r ≤ u := by rw [hu]; exact le_self_pow₀ hr1 (by omega)
  have hu0 : 0 < u := by linarith
  have hk : 0 < (k 0 : ℝ) := by linarith
  let x := π*(k 0 : ℝ)*u
  have hx : u ≤ x := le_mul_of_one_le_left hu0.le
    (one_le_mul_of_one_le_of_one_le (by linarith [pi_gt_three]) hk0)
  have hceil := Nat.le_ceil x
  have hbound := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  refine ⟨⌈x⌉₊, hu1.trans (hx.trans hceil), ?_, ?_⟩
  · have hk2 : π*(k 0 : ℝ) ≤ 8*r^L-1 := by
      nlinarith [mul_le_mul_of_nonneg_right pi_lt_four.le hk.le]
    have hb : x+1 ≤ 8*r^L*u := by
      dsimp [x]
      nlinarith [mul_le_mul_of_nonneg_right hk2 hu0.le]
    have hm : 800*r^L ≤ u := by
      rw [hu,pow_add]
      rw [mul_comm 800]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hm hu0.le]
  · rw [show (⌈x⌉₊:ℝ)/u-π*k 0 = ((⌈x⌉₊:ℝ)-x)/u by dsimp [x]; field_simp,abs_div,abs_of_pos hu0]
    apply div_le_div_of_nonneg_right _ hu0.le
    change |(⌈x⌉₊ : ℝ)-x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hceil)]
    linarith

end Astra486

namespace Astra486
open Real

theorem address_angles {r u w t : ℝ} {L : ℕ} {k m : ℕ → ℤ}
    (hr : 1 ≤ r) (hu : r^2 ≤ u) (ht : 0 ≤ t) (ht' : t ≤ u^2)
    (hw : 2 ≤ w) (hw' : w ≤ r) (hm : ∀ i < L, |π*m i|+2 ≤ w)
    (hstart : |t/u-π*k 0| ≤ 1/u)
    (hk : ∀ i < L, (k i : ℝ) - r*k (i+1) = (m i : ℝ)) :
    ∀ i ≤ L, |angle r u t i - π*k i| ≤ w/r := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hru : r ≤ u := by nlinarith
  have hbase : 1/u ≤ (w-1)/r := by
    refine (one_div_le_one_div_of_le hr0 hru).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) hr0.le
  have hlin (i : ℕ) (hi : i ≤ L) : |t/(u*r^i)-π*k i| ≤ (w-1)/r := by
    induction i with
    | zero => simpa using hstart.trans hbase
    | succ i ih =>
      have hh := ih (by omega)
      have hhi := hk i hi
      have heq : t/(u*r^(i+1))-π*k (i+1) = ((t/(u*r^i)-π*k i)+π*m i)/r := by
        rw [pow_succ, ← hhi]
        field_simp
        ring
      rw [heq,abs_div,abs_of_pos hr0]
      apply div_le_div_of_nonneg_right _ hr0.le
      refine (abs_add_le _ _).trans ?_
      have hupp : (w-1)/r ≤ 1 := (div_le_one hr0).mpr (by linarith)
      linarith [hm i hi]
  intro i hi
  have ha := (angle_gap hr hu ht ht' i).trans
    (one_div_le_one_div_of_le hr0 (show r ≤ r^2 by nlinarith))
  refine (abs_sub_le _ (t/(u*r^i)) _).trans ((add_le_add ha (hlin i hi)).trans_eq ?_)
  ring

end Astra486

namespace Astra486
open Real Finset

theorem score_small {H : (ℕ → ℝ) → ℝ} {L d a : ℕ} {j q r u t : ℝ}
    {m : ℕ → ℤ} (hH : Controlled H L d)
    (hs : Scales d L j q r u) (hj : 10000 ≤ j) (ha : (a:ℝ) ≤ j)
    (hm0 : m 0 = 1) (hm1 : m 1 = a) (hmH : H (lattice m) = 0)
    (hm : ∀ i < L, |π*m i|+2 ≤ j)
    (ht : 0 ≤ t) (ht' : t/u^2 ≤ 1/100)
    (he : ∀ i < L, |digit r u t i - lattice m i| ≤ 4/q)
    (hsin : ∀ i ≤ L, |q*sin (angle r u t i)| ≤ 1/(100*((L:ℝ)+1))) :
    score H L a t j q r u < 1/4 := by
  obtain ⟨hq1,hjq,hqr,hqr',hru,he1,he2,he3⟩ := hs.facts
  have hq0 : 0 < q := by linarith
  obtain ⟨hL,est⟩ := hH
  have h0 : |digit r u t 0-3| ≤ 1/4 := by
    have hh := he 0 (by omega)
    rw [lattice,hm0,Int.cast_one,mul_one,abs_le] at hh
    rw [abs_le]
    constructor <;> linarith [pi_gt_three,Real.pi_lt_d2]
  have h1 : |digit r u t 1-a*digit r u t 0| ≤ 1/50 := by
    have hh := he 0 (by omega)
    have hh' := he 1 (by omega)
    rw [lattice,hm0,Int.cast_one,mul_one,abs_le] at hh
    rw [lattice,hm1,Int.cast_natCast,abs_le] at hh'
    have ae := mul_le_mul_of_nonneg_right ha (show 0 ≤ 4/q by positivity)
    have hl := mul_le_mul_of_nonneg_left hh.1 (Nat.cast_nonneg a)
    have hu := mul_le_mul_of_nonneg_left hh.2 (Nat.cast_nonneg a)
    rw [abs_le]
    constructor <;> linarith
  have h2 : |H (digit r u t)| ≤ 1/100 := by
    have hh := est (digit r u t) (lattice m) j (4/q) (by linarith) (by positivity) (by
      intro i hi
      have hm' : |lattice m i|+2 ≤ j := hm i hi
      refine ⟨?_, by linarith, he i hi⟩
      have htri := abs_add_le (digit r u t i-lattice m i) (lattice m i)
      rw [sub_add_cancel] at htri
      linarith [he i hi])
    rw [hmH,sub_zero] at hh
    exact hh.trans he3
  have h3 : (∑ i ∈ range (L+1), (q*sin (angle r u t i))^2) ≤ 1/100 := by
    have hL0 : 0 < (L:ℝ)+1 := by positivity
    have hcap : 1/(100*((L:ℝ)+1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) L]
    calc
      _ ≤ ∑ _i ∈ range (L+1), 1/(100*((L:ℝ)+1)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := hsin i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        refine le_trans ?_ hi'
        rw [← sq_abs]
        exact sq_le (abs_nonneg _) (hi'.trans hcap)
      _ = 1/100 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp
  have h4 : |t/u^2| ≤ 1/100 := by rw [abs_of_nonneg (by positivity : 0 ≤ t/u^2)]; exact ht'
  have h5 : |100/j| ≤ 1/100 := by
    have hj0 : 0 < j := by linarith
    rw [abs_of_nonneg (by positivity : 0 ≤ 100/j), div_le_div_iff₀ hj0 (by norm_num)]
    linarith
  have sqbound {x y : ℝ} (h : |x| ≤ y) : x^2 ≤ y^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  unfold score
  linarith only [sqbound h0,sqbound h1,sqbound h2,h3,sqbound h4,sqbound h5]

end Astra486

namespace Astra486
open Real Finset

/-- Every signed tuple can be read, with the initial digit fixed. -/
theorem gate_complete {H : (ℕ → ℝ) → ℝ} {L d a : ℕ} {m : ℕ → ℤ}
    (hH : Controlled H L d)
    (hm0 : m 0 = 1) (hm1 : m 1 = a) (hmH : H (lattice m) = 0) :
    ∃ n j : ℕ, 1 ≤ j ∧ j ≤ n+1 ∧ gate H L d a ((n+1:ℕ):ℝ) j < 1/4 := by
  let N := (L:ℝ)+1
  let Z := ∑ i ∈ range L, |π*m i|
  have hN : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α := ℝ) L]
  have hN0 : 0 < N := by linarith
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨j,hj⟩ := exists_nat_gt (10000 + (a:ℝ) + 100*N*(2+Z))
  have ha0 : 0 ≤ (a:ℝ) := Nat.cast_nonneg _
  have Hnz : 0 ≤ 100*N*(2+Z) := by positivity
  have hjl : 10000 ≤ (j:ℝ) := by linarith
  have hja : (a:ℝ) ≤ j := by linarith
  have hj0 : 0 < (j:ℝ) := by linarith
  let q := (j:ℝ)^(d+3)
  let r := (j:ℝ)*q
  let u := r^(L+2)
  let w := (j:ℝ)/(100*N)
  have scale : Scales d L j q r u := ⟨by linarith,rfl,rfl,rfl⟩
  obtain ⟨hq1,hjq,hqr,hqr',hru,he1,he2,he3⟩ := scale.facts
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hru
  have hw : 2+Z ≤ w := by
    unfold w
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hwj : w ≤ j := div_le_self hj0.le (by linarith)
  have hwr : w ≤ r := hwj.trans (hjq.trans hqr)
  have hm (i : ℕ) (hi : i < L) : |π*m i| + 2 ≤ w := by
    have hs : |π*m i| ≤ Z :=
      Finset.single_le_sum (f := fun k => |π*m k|) (fun _ _ => abs_nonneg _) (mem_range.mpr hi)
    linarith
  let R := (j:ℤ)*j^(d+3)
  have hR : (R:ℝ) = r := by simp [R,r,q]
  obtain ⟨k,hk0,hk1,hk⟩ := addresses (by linarith : 1 ≤ r) hR L m
    (fun i hi => by linarith [hm i hi])
  obtain ⟨t,htr,ht',hstart⟩ := address_time (by linarith : 100 ≤ r)
    (show u = r^(L+2) from rfl) hk0 hk1
  have ht0 : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
  have ht : (t:ℝ) ≤ u^2 := by
    rw [div_le_iff₀ (by positivity)] at ht'
    linarith [sq_nonneg u]
  have hnear := address_angles (hq1.trans hqr) hru ht0 ht (by linarith : 2 ≤ w) hwr hm hstart hk
  have hwq : w/r ≤ 1/q := by
    rw [div_le_div_iff₀ hr0 hq0, one_mul]
    exact mul_le_mul_of_nonneg_right hwj hq0.le
  have hs : score H L a t j q r u < 1/4 := by
    refine score_small hH scale hjl hja hm0 hm1 hmH
      (fun i hi => (hm i hi).trans hwj) ht0 ht' ?_ ?_
    · intro i hi
      have hd := digit_error hq1 hqr hqr' hru ht0 ht
        ((hnear i hi.le).trans hwq) ((hnear (i+1) hi).trans hwq)
      rw [hk i hi] at hd
      exact hd
    · intro i hi
      rw [abs_mul,abs_of_pos hq0,← abs_sin_period _ (k i)]
      refine (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans (hnear i hi)) hq0.le).trans_eq ?_
      change q*(w/r) = 1/(100*N)
      unfold w r
      field_simp
  have hjt : j ≤ t := by exact_mod_cast (hjq.trans (hqr.trans htr))
  have hj1 : 1 ≤ j := by exact_mod_cast (show (1:ℝ) ≤ j by linarith)
  cases t with
  | zero => omega
  | succ t => exact ⟨t,j,hj1,hjt,hs⟩

end Astra486

namespace Astra486
open Polynomial
noncomputable section

/-- Real and imaginary parts of the (n+1)st power of p+iq. -/
def pairPower (p q : ℤ[X]) (n : ℕ) : ℤ[X] × ℤ[X] :=
  Nat.rec (p,q) (fun _ z => (p*z.1 - q*z.2, q*z.1 + p*z.2)) n

/-- Integer polynomial sequences with an explicit finite set of generators. -/
inductive Built : (ℕ → ℕ → ℤ[X]) → Prop
  | const (p : ℤ[X]) : Built (fun _ _ => p)
  | time : Built (fun _ n => ((n+1:ℕ):ℤ[X]))
  | param : Built (fun a _ => (a:ℤ[X]))
  | add {P Q} (hp : Built P) (hq : Built Q) : Built (fun a n => P a n + Q a n)
  | mul {P Q} (hp : Built P) (hq : Built Q) : Built (fun a n => P a n * Q a n)
  | re (p q : ℤ[X]) : Built (fun _ n => (pairPower p q n).1)
  | im (p q : ℤ[X]) : Built (fun _ n => (pairPower p q n).2)

theorem Built.sub {P Q} (hp : Built P) (hq : Built Q) : Built (fun a n => P a n - Q a n) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hp.add ((Built.const (-1)).mul hq)

theorem Built.powers (p : ℤ[X]) : Built (fun _ n => p^(n+1)) := by
  have h (n : ℕ) : (pairPower p 0 n).1 = p^(n+1) := by
    induction n with
    | zero => simp [pairPower]
    | succ n ih =>
      change p*(pairPower p 0 n).1 - 0*(pairPower p 0 n).2 = p^(n+1+1)
      rw [ih,zero_mul,sub_zero,← pow_succ']
  simpa only [h] using Built.re p 0

def E (j : ℕ) : ℤ[X] →+* ℝ :=
  (Int.castRingHom ℝ).comp (evalRingHom (j:ℤ))

theorem evalE (j : ℕ) (p : ℤ[X]) : E j p = ((p.eval (j:ℤ) : ℤ) : ℝ) := rfl

/-- Evaluation of a quotient with a strictly positive integer denominator. -/
def Clears (f : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∃ P Q : ℕ → ℕ → ℤ[X], Built P ∧ Built Q ∧
    ∀ a n j : ℕ, 1 ≤ j → 0 < E j (Q a n) ∧
      f a ((n+1:ℕ):ℝ) j = E j (P a n)/E j (Q a n)

theorem Clears.of_eq {f g} (hf : Clears f)
    (he : ∀ (a : ℕ) (t j : ℝ), f a t j = g a t j) : Clears g :=
  (show f = g by funext a t j; exact he a t j) ▸ hf

theorem Clears.add {f g} (hf : Clears f) (hg : Clears g) :
    Clears (fun a t j => f a t j + g a t j) := by
  obtain ⟨P,Q,hp,hq,h⟩ := hf
  obtain ⟨R,S,hr,hs,k⟩ := hg
  refine ⟨_,_,(hp.mul hs).add (hr.mul hq),hq.mul hs,?_⟩
  intro a n j hj
  obtain ⟨hu,hf⟩ := h a n j hj
  obtain ⟨hv,hg⟩ := k a n j hj
  simp only [map_mul,map_add,hf,hg]
  exact ⟨mul_pos hu hv,by field_simp⟩

theorem Clears.mul {f g} (hf : Clears f) (hg : Clears g) :
    Clears (fun a t j => f a t j * g a t j) := by
  obtain ⟨P,Q,hp,hq,h⟩ := hf
  obtain ⟨R,S,hr,hs,k⟩ := hg
  refine ⟨_,_,hp.mul hr,hq.mul hs,?_⟩
  intro a n j hj
  obtain ⟨hu,hf⟩ := h a n j hj
  obtain ⟨hv,hg⟩ := k a n j hj
  simp only [map_mul,hf,hg]
  exact ⟨mul_pos hu hv,div_mul_div_comm _ _ _ _⟩

theorem Clears.div {f g} (hf : Clears f) (hg : Clears g)
    (hg0 : ∀ (a : ℕ) (t j : ℝ), 0 < j → 0 < g a t j) :
    Clears (fun a t j => f a t j / g a t j) := by
  obtain ⟨P,Q,hp,hq,h⟩ := hf
  obtain ⟨R,S,hr,hs,k⟩ := hg
  refine ⟨_,_,hp.mul hs,hq.mul hr,?_⟩
  intro a n j hj
  obtain ⟨hu,hf⟩ := h a n j hj
  obtain ⟨hv,hg⟩ := k a n j hj
  have hg' := hg0 a ((n+1:ℕ):ℝ) j (by exact_mod_cast (by omega : 0 < j))
  rw [hg] at hg'
  have hr0 := (div_pos_iff_of_pos_right hv).mp hg'
  simp only [map_mul,hf,hg]
  exact ⟨mul_pos hu hr0,by field_simp⟩

theorem Clears.const (c : ℤ) : Clears (fun _ _ _ => c) := by
  refine ⟨_,_,Built.const c,Built.const 1,?_⟩
  intro a n j hj
  simp

theorem Clears.param : Clears (fun a _ _ => a) := by
  refine ⟨_,_,Built.param,Built.const 1,?_⟩
  intro a n j hj
  simp

theorem Clears.time : Clears (fun _ t _ => t) := by
  refine ⟨_,_,Built.time,Built.const 1,?_⟩
  intro a n j hj
  simp

theorem Clears.indet : Clears (fun _ _ j => j) := by
  refine ⟨_,_,Built.const X,Built.const 1,?_⟩
  intro a n j hj
  simp [evalE]

theorem Clears.sub {f g} (hf : Clears f) (hg : Clears g) :
    Clears (fun a t j => f a t j - g a t j) := by
  simpa [sub_eq_add_neg] using hf.add ((Clears.const (-1)).mul hg)

theorem Clears.pow {f} (hf : Clears f) (k : ℕ) :
    Clears (fun a t j => (f a t j)^k) := by
  induction k with
  | zero => simpa using Clears.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem Clears.sum (F : ℕ → ℕ → ℝ → ℝ → ℝ) (hF : ∀ i, Clears (F i)) (k : ℕ) :
    Clears (fun a t j => ∑ i ∈ Finset.range k, F i a t j) := by
  induction k with
  | zero => simpa using Clears.const 0
  | succ k ih => simpa only [Finset.sum_range_succ] using ih.add (hF k)

theorem Clears.expr {H} (h : Expr H) (F : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hF : ∀ i, Clears (F i)) :
    Clears (fun a t j => H (fun i => F i a t j)) := by
  induction h with
  | var i => exact hF i
  | const c => exact Clears.const c
  | sub _ _ hf hg => exact hf.sub hg
  | mul _ _ hf hg => exact hf.mul hg

end
end Astra486

namespace Astra486
open Real Polynomial
noncomputable section

theorem base_rotation {x : ℝ} (hx : 0 < x) :
    cos (2*arctan (1/x)) = (x^2-1)/(x^2+1) ∧
    sin (2*arctan (1/x)) = 2*x/(x^2+1) := by
  constructor
  · rw [cos_two_mul,cos_sq_arctan]
    field_simp
    ring
  · have hs : sin (arctan (1/x)) = (1/x)*cos (arctan (1/x)) := by
      rw [sin_arctan,cos_arctan]
      ring
    rw [sin_two_mul,hs,show 2*(1/x*cos (arctan (1/x)))*cos (arctan (1/x)) =
      2*(1/x)*cos (arctan (1/x))^2 by ring,cos_sq_arctan]
    field_simp


theorem rotation {j : ℕ} (p q D : ℤ[X]) (x : ℝ)
    (hp : E j p = x^2-1) (hq : E j q = 2*x) (hd : E j D = x^2+1)
    (hx : 0 < x) (n : ℕ) :
    cos (2*(((n+1:ℕ):ℝ)*arctan (1/x))) = E j (pairPower p q n).1 / E j (D^(n+1)) ∧
    sin (2*(((n+1:ℕ):ℝ)*arctan (1/x))) = E j (pairPower p q n).2 / E j (D^(n+1)) := by
  obtain ⟨hc,hs⟩ := base_rotation hx
  induction n with
  | zero =>
    simpa [pairPower,hp,hq,hd] using And.intro hc hs
  | succ n ih =>
    have ha : 2*(((n+1+1:ℕ):ℝ)*arctan (1/x)) =
        2*arctan (1/x)+2*(((n+1:ℕ):ℝ)*arctan (1/x)) := by push_cast; ring
    have hnext : pairPower p q (n+1) =
        (p*(pairPower p q n).1-q*(pairPower p q n).2,
         q*(pairPower p q n).1+p*(pairPower p q n).2) := rfl
    rw [ha,cos_add,sin_add,hc,hs,ih.1,ih.2,hnext, pow_succ' D (n+1)]
    simp only [map_sub,map_mul,map_add,hp,hq,hd]
    have hd0 : 0 < E j (D^(n+1)) := by rw [map_pow,hd]; positivity
    constructor <;> field_simp


theorem clears_rotation (b : ℕ) :
    Clears (fun _ t x => cos (2*(t*arctan (1/x^b)))) ∧
    Clears (fun _ t x => sin (2*(t*arctan (1/x^b)))) := by
  let p : ℤ[X] := (X^b)^2-1
  let q : ℤ[X] := 2*X^b
  let D : ℤ[X] := (X^b)^2+1
  have hx (j : ℕ) : E j X = (j:ℝ) := by simp [evalE]
  have hp (j : ℕ) : E j p = ((j:ℝ)^b)^2-1 := by simp [p,hx]
  have hq (j : ℕ) : E j q = 2*(j:ℝ)^b := by simp [q,hx,show E j 2 = 2 by rw [show (2:ℤ[X]) = 1+1 by norm_num,map_add,map_one]; norm_num]
  have hd (j : ℕ) : E j D = ((j:ℝ)^b)^2+1 := by simp [D,hx]
  have hd' (j n : ℕ) : 0 < E j (D^(n+1)) := by rw [map_pow,hd]; positivity
  have hr (j n : ℕ) (hj : 1 ≤ j) := rotation p q D ((j:ℝ)^b) (hp j) (hq j) (hd j)
    (pow_pos (by exact_mod_cast (by omega : 0 < j)) _) n
  exact ⟨⟨_,_,Built.re p q,Built.powers D,fun a n j hj => ⟨hd' j n,(hr j n hj).1⟩⟩,
    ⟨_,_,Built.im p q,Built.powers D,fun a n j hj => ⟨hd' j n,(hr j n hj).2⟩⟩⟩

end
end Astra486

namespace Astra486
open Polynomial Real Finset
noncomputable section

theorem clears_gate {H} (hH : Expr H) (L d : ℕ) : Clears (gate H L d) := by
  let q : ℝ → ℝ := fun x => x^(d+3)
  let r : ℝ → ℝ := fun x => x*q x
  let u : ℝ → ℝ := fun x => (r x)^(L+2)
  let F : ℕ → ℕ → ℝ → ℝ → ℝ := fun i _ t x => digit (r x) (u x) t i
  have C1 : Clears (fun _ _ _ => 1) := by simpa using Clears.const 1
  have C2 : Clears (fun _ _ _ => 2) := by simpa using Clears.const 2
  have C3 : Clears (fun _ _ _ => 3) := by simpa using Clears.const 3
  have C100 : Clears (fun _ _ _ => 100) := by simpa using Clears.const 100
  have hq : Clears (fun _ _ x => q x) := Clears.indet.pow (d+3)
  have hr : Clears (fun _ _ x => r x) := Clears.indet.mul hq
  have hu : Clears (fun _ _ x => u x) := hr.pow (L+2)
  have hrot (i : ℕ) :
      Clears (fun _ t x => cos (2*angle (r x) (u x) t i)) ∧
      Clears (fun _ t x => sin (2*angle (r x) (u x) t i)) := by
    have heq (x : ℝ) : x^((d+4)*(L+2+i)) = u x * (r x)^i := by
      rw [pow_mul,pow_add,show x^(d+4) = r x by exact pow_succ' x (d+3)]
    simpa only [heq,angle] using clears_rotation ((d+4)*(L+2+i))
  have hF (i : ℕ) : Clears (F i) := hr.mul (((hrot (i+1)).2).div C2 (by intros; norm_num))
  have hs (i : ℕ) : Clears (fun _ t x => (q x * sin (angle (r x) (u x) t i))^2) := by
    refine ((hq.pow 2).mul ((C1.sub (hrot i).1).div C2 (by intros; norm_num))).of_eq ?_
    intro a t x
    rw [Real.cos_two_mul_eq_one_sub]
    ring
  have hsum := Clears.sum (fun i _ t x => (q x * sin (angle (r x) (u x) t i))^2) hs (L+1)
  have htime := Clears.time.div (hu.pow 2) (by intro a t x hx; unfold u r q; positivity)
  have htail := C100.div Clears.indet (by intro a t x hx; exact hx)
  have h0 := ((hF 0).sub C3).pow 2
  have h1 := ((hF 1).sub (Clears.param.mul (hF 0))).pow 2
  have htest := (Clears.expr hH F hF).pow 2
  exact ((((h0.add h1).add htest).add hsum).add (htime.pow 2)).add (htail.pow 2)

theorem sign_representation {H} (hH : Expr H) (L d : ℕ) :
    ∃ T : ℕ → ℕ → ℤ[X], Built T ∧ (∀ a n j : ℕ, 1 ≤ j → (T a n).eval (j:ℤ) ≠ 0) ∧
      ∀ a n j : ℕ, 1 ≤ j →
        ((T a n).eval (j:ℤ) < 0 ↔ gate H L d a ((n+1:ℕ):ℝ) j < 1/4) := by
  have C1 : Clears (fun _ _ _ => 1) := by simpa using Clears.const 1
  have C4 : Clears (fun _ _ _ => 4) := by simpa using Clears.const 4
  obtain ⟨P,Q,hp,hq,h⟩ := (C4.mul (clears_gate hH L d)).sub C1
  refine ⟨_, ((Built.const 2).mul hp).add (Built.const 1), ?_, ?_⟩
  · intro a n j hj
    simp only [eval_add,eval_mul,eval_ofNat,eval_one]
    omega
  · intro a n j hj
    obtain ⟨hq',he⟩ := h a n j hj
    have hs : (P a n).eval (j:ℤ) < 0 ↔ gate H L d a ((n+1:ℕ):ℝ) j < 1/4 := by
      calc
        _ ↔ E j (P a n) < 0 := by rw [evalE]; exact_mod_cast Iff.rfl
        _ ↔ E j (P a n) / E j (Q a n) < 0 := by rw [div_lt_iff₀ hq',zero_mul]
        _ ↔ _ := by rw [← he]; constructor <;> intro ht <;> linarith
    rw [← hs]
    simp only [eval_add,eval_mul,eval_ofNat,eval_one]
    omega

end
end Astra486

/-!
# The Laguerre obstruction for real-rootedness

A strict failure at any real test point produces a nonreal zero.
-/

noncomputable section
namespace Astra486
open Polynomial

/-- The first Laguerre expression, evaluated at a real point. -/
def defect (p : ℝ[X]) (x : ℝ) : ℝ :=
  (derivative p).eval x ^ 2 - p.eval x * (derivative (derivative p)).eval x

theorem defect_mul (p q : ℝ[X]) (x : ℝ) :
    defect (p*q) x = defect p x * q.eval x ^ 2 + defect q x * p.eval x ^ 2 := by
  simp only [defect, derivative_mul, map_add, eval_add, eval_mul]
  ring

theorem defect_nonneg_of_splits {p : ℝ[X]} (h : p.Splits) (x : ℝ) :
    0 ≤ defect p x := by
  have hprod (m : Multiset ℝ) : 0 ≤ defect (m.map (X - C ·)).prod x := by
    induction m using Multiset.induction_on with
    | empty => simp [defect]
    | @cons a m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, defect_mul]
      have hlinear : 0 ≤ defect (X - C a) x := by simp [defect]
      exact add_nonneg (mul_nonneg hlinear (sq_nonneg _)) (mul_nonneg ih (sq_nonneg _))
  rw [h.eq_prod_roots, defect_mul]
  have hc : 0 ≤ defect (C p.leadingCoeff) x := by simp [defect]
  exact add_nonneg (mul_nonneg hc (sq_nonneg _))
    (mul_nonneg (hprod p.roots) (sq_nonneg _))

theorem laguerre {p : ℝ[X]}
    (h : ∀ z : ℂ, p.eval₂ Complex.ofRealHom z = 0 → z.im = 0) (x : ℝ) :
    p.eval x * (derivative (derivative p)).eval x ≤ (derivative p).eval x ^ 2 := by
  apply sub_nonneg.mp
  apply defect_nonneg_of_splits
  refine Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _) ?_
  intro z hz
  have hroot : p.eval₂ Complex.ofRealHom z = 0 := by
    rw [← eval_map]
    exact isRoot_of_mem_roots hz
  refine ⟨z.re, ?_⟩
  apply Complex.ext
  · exact Complex.ofReal_re _
  · exact (h z hroot).symm

theorem nonreal_zero_of_violation {p : ℝ[X]} {x : ℝ}
    (h : (derivative p).eval x ^ 2 < p.eval x * (derivative (derivative p)).eval x) :
    ∃ z : ℂ, p.eval₂ Complex.ofRealHom z = 0 ∧ z.im ≠ 0 := by
  by_contra! hzero
  exact h.not_ge (laguerre hzero x)

end Astra486
end


/-!
# Two real zeros per grid point

A degree 2m polynomial which is negative at 1 through m and positive at
the intervening and outer half-integers has all its complex zeros on the real line.
-/

noncomputable section
namespace Astra486
open Polynomial

/-- Find a root on each side of each grid point. -/
theorem half_grid_roots {p : ℝ[X]} {m : ℕ}
    (hneg : ∀ i : ℕ, i < m → p.eval ((i : ℝ) + 1) < 0)
    (hpos : ∀ i : ℕ, i ≤ m → 0 < p.eval ((i : ℝ) + 1/2)) :
    ∃ r : Fin m × Bool → ℝ, Function.Injective r ∧ ∀ i, p.eval (r i) = 0 := by
  let lower : Fin m × Bool → ℝ := fun ib =>
    if ib.2 then (ib.1.val : ℝ) + 1 else (ib.1.val : ℝ) + 1/2
  let upper : Fin m × Bool → ℝ := fun ib =>
    if ib.2 then (ib.1.val : ℝ) + 1 + 1/2 else (ib.1.val : ℝ) + 1
  have hroot : ∀ ib : Fin m × Bool, ∃ x : ℝ,
      x ∈ Set.Ioo (lower ib) (upper ib) ∧ p.eval x = 0 := by
    rintro ⟨i, _ | _⟩
    · have hle : (i.val : ℝ) + 1/2 ≤ (i.val : ℝ) + 1 := by linarith
      exact intermediate_value_Ioo' hle p.continuous.continuousOn
        ⟨hneg i.val i.isLt, hpos i.val i.isLt.le⟩
    · have hle : (i.val : ℝ) + 1 ≤ (i.val : ℝ) + 1 + 1/2 := by linarith
      have hp : 0 < p.eval ((i.val : ℝ) + 1 + 1/2) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hpos (i.val+1) i.isLt
      exact intermediate_value_Ioo hle p.continuous.continuousOn ⟨hneg i.val i.isLt, hp⟩
  choose r hr hz using hroot
  have bounds (i : Fin m) (b : Bool) :
      (i.val : ℝ) + 1/2 < r (i,b) ∧ r (i,b) < (i.val : ℝ) + 1 + 1/2 := by
    have h := hr (i,b)
    cases b <;> simp only [lower, upper, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioo] at h <;>
      constructor <;> linarith
  have hlt (i j : Fin m) (b c : Bool) (hij : i.val < j.val) : r (i,b) < r (j,c) := by
    have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Nat.cast_le (α := ℝ)).mpr (show i.val+1 ≤ j.val from hij)
    linarith [(bounds i b).2, (bounds j c).1]
  refine ⟨r, ?_, hz⟩
  rintro ⟨i,b⟩ ⟨j,c⟩ heq
  have hij : i = j := by
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact False.elim ((hlt i j b c h).ne heq)
    · exact h
    · exact False.elim ((hlt j i c b h).ne heq.symm)
  subst j
  have hbc : r (i,false) < r (i,true) :=
    lt_trans (hr (i,false)).2 (hr (i,true)).1
  cases b <;> cases c
  · rfl
  · exact False.elim (hbc.ne heq)
  · exact False.elim (hbc.ne heq.symm)
  · rfl

/-- The root count exhausts the degree, including multiplicity. -/
theorem real_roots_of_half_grid {p : ℝ[X]} {m : ℕ} (hm : 0 < m)
    (hdeg : p.natDegree = 2*m)
    (hneg : ∀ i : ℕ, i < m → p.eval ((i : ℝ) + 1) < 0)
    (hpos : ∀ i : ℕ, i ≤ m → 0 < p.eval ((i : ℝ) + 1/2)) :
    ∀ z : ℂ, p.eval₂ Complex.ofRealHom z = 0 → z.im = 0 := by
  classical
  have hp : p ≠ 0 := by
    intro heq
    have h := hneg 0 hm
    simp [heq] at h
  obtain ⟨r, hinj, hz⟩ := half_grid_roots hneg hpos
  let roots := Finset.univ.image r
  have hcard : roots.card = p.natDegree := by
    rw [hdeg]
    simp [roots, Finset.card_image_of_injective _ hinj, Nat.mul_comm]
  have hroots : ∀ x ∈ roots, p.eval x = 0 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hz i
  have hs : p.Splits := by
    apply splits_iff_card_roots.mpr
    rw [roots_eq_of_natDegree_le_card_of_ne_zero hroots hcard.symm.le hp]
    exact hcard
  intro z h
  rw [← eval_map] at h
  obtain ⟨x, rfl⟩ := hs.mem_range_of_isRoot hp (i := Complex.ofRealHom) (x := z) h
  exact Complex.ofReal_im x

end Astra486
end


/-!
# A monic scalar recurrence from a polynomial matrix

A fixed polynomial transition and output row work for an arbitrary family of
initial states. The scalar coefficients obtained below are independent of the
parameter indexing that family.
-/

noncomputable section
namespace Astra486
open Polynomial

/-- A sequence of rows over a Noetherian ring eventually has a row in
the span of all earlier rows. The coefficient of the last row is one. -/
theorem row_relation {S E : Type*} [CommRing S] [AddCommGroup E]
    [Module S E] [IsNoetherian S E] (u : ℕ → E) :
    ∃ k : ℕ, 0 < k ∧ ∃ b : Fin k → S, u k = ∑ i, b i • u i.val := by
  let F : ℕ →o Submodule S E := {
    toFun := fun n => Submodule.span S (Set.range fun i : Fin (n+1) => u i.val)
    monotone' := by
      intro n m h
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ h)⟩, rfl⟩
  }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian S E) F
  have hmem : u (n+1) ∈ F n := by
    rw [hn (n+1) (Nat.le_succ _)]
    apply Submodule.subset_span
    exact ⟨⟨n+1, Nat.lt_succ_self _⟩, rfl⟩
  change u (n+1) ∈ Submodule.span S (Set.range fun i : Fin (n+1) => u i.val) at hmem
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hmem
  exact ⟨n+1, Nat.succ_pos _, b, hb.symm⟩

section Matrix
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- Rows giving the output after each number of steps, based at the current index. -/
def shiftedRow (Q : ι → ι → R[X]) (L : ι → R[X]) : ℕ → ι → R[X]
  | 0 => L
  | i + 1 => fun j => ∑ h, (shiftedRow Q L i h).comp (X + 1) * Q h j

theorem shiftedRow_formula {Q : ι → ι → R[X]} {L : ι → R[X]}
    {v : ℕ → ι → R} {P : ℕ → R}
    (step : ∀ n : ℕ, 0 < n → ∀ i, v (n + 1) i = ∑ j, (Q i j).eval (n : R) * v n j)
    (read : ∀ n : ℕ, 0 < n → P n = ∑ i, (L i).eval (n : R) * v n i)
    (k n : ℕ) (hn : 0 < n) :
    P (n+k) = ∑ i, (shiftedRow Q L k i).eval (n : R) * v n i := by
  induction k generalizing n with
  | zero => exact read n hn
  | succ k ih =>
    rw [show n + (k+1) = n + 1 + k by rw [add_assoc n 1 k, add_comm 1 k],
        ih (n+1) (Nat.succ_pos _)]
    simp only [step n hn, shiftedRow, eval_finsetSum, eval_mul, eval_comp, eval_add,
      eval_X, eval_one, Nat.cast_add, Nat.cast_one, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]

/-- For inputs indexed by an arbitrary parameter, obtain a single positive order
and a single family of polynomial coefficients. The coefficient for lag
`k - i` is evaluated at the output time `n + k`. -/
theorem scalar_recurrence [IsNoetherianRing R] {A : Type*}
    (Q : ι → ι → R[X]) (L : ι → R[X])
    (v : A → ℕ → ι → R) (P : A → ℕ → R)
    (step : ∀ a (n : ℕ), 0 < n → ∀ i, v a (n + 1) i = ∑ j, (Q i j).eval (n : R) * v a n j)
    (read : ∀ a (n : ℕ), 0 < n → P a n = ∑ i, (L i).eval (n : R) * v a n i) :
    ∃ k : ℕ, 0 < k ∧ ∃ c : Fin k → R[X], ∀ a (n : ℕ), 0 < n →
      P a (n+k) = ∑ i, (c i).eval ((n+k : ℕ) : R) * P a (n+i.val) := by
  obtain ⟨k, hk, b, hb⟩ := row_relation (S := R[X]) (shiftedRow Q L)
  refine ⟨k, hk, fun i => (b i).comp (X - C (k : R)), ?_⟩
  intro a n hn
  have shifted := fun m => shiftedRow_formula (step a) (read a) m n hn
  rw [shifted k, hb]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eval_finsetSum, eval_mul,
    eval_comp, eval_sub, eval_X, eval_C, Nat.cast_add, add_sub_cancel_right,
    shifted, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end Matrix

/-- The coefficient ring used for the recurrence of integer polynomials.
The outer polynomial variable represents time. -/
theorem integer_polynomial_recurrence {ι : Type*} [Fintype ι] {A : Type*}
    (Q : ι → ι → ℤ[X][X]) (L : ι → ℤ[X][X])
    (v : A → ℕ → ι → ℤ[X]) (P : A → ℕ → ℤ[X])
    (step : ∀ a (n : ℕ), 0 < n → ∀ i,
      v a (n + 1) i = ∑ j, (Q i j).eval (n : ℤ[X]) * v a n j)
    (read : ∀ a (n : ℕ), 0 < n → P a n = ∑ i, (L i).eval (n : ℤ[X]) * v a n i) :
    ∃ k : ℕ, 0 < k ∧ ∃ c : Fin k → ℤ[X][X], ∀ a (n : ℕ), 0 < n →
      P a (n+k) = ∑ i, (c i).eval ((n+k : ℕ) : ℤ[X]) * P a (n+i.val) :=
  scalar_recurrence Q L v P step read


/-- A zero-based array version. Its zeroth state is at mathematical time one.
The same coefficients serve every possible initial state. -/
theorem array_recurrence {ι : Type*} [Fintype ι]
    (Q : ι → ι → ℤ[X][X]) (L : ι → ℤ[X][X]) :
    ∃ k : ℕ, 0 < k ∧ ∃ c : Fin k → ℤ[X][X],
      ∀ v : ℕ → ι → ℤ[X],
      (∀ n i, v (n+1) i = ∑ j, (Q i j).eval ((n+1 : ℕ) : ℤ[X]) * v n j) →
      ∀ n : ℕ,
        (∑ j, (L j).eval ((n+k+1 : ℕ) : ℤ[X]) * v (n+k) j) =
          ∑ i, (c i).eval ((n+k+1 : ℕ) : ℤ[X]) *
            ∑ j, (L j).eval ((n+i.val+1 : ℕ) : ℤ[X]) * v (n+i.val) j := by
  let Traj := {v : ℕ → ι → ℤ[X] //
    ∀ n i, v (n+1) i = ∑ j, (Q i j).eval ((n+1 : ℕ) : ℤ[X]) * v n j}
  let w : Traj → ℕ → ι → ℤ[X] := fun a n => a.val (n-1)
  let P : Traj → ℕ → ℤ[X] := fun a n => ∑ i, (L i).eval (n : ℤ[X]) * w a n i
  have step : ∀ a (n : ℕ), 0 < n → ∀ i,
      w a (n + 1) i = ∑ j, (Q i j).eval (n : ℤ[X]) * w a n j := by
    rintro a (_ | n) hn i
    · exact False.elim (Nat.lt_irrefl 0 hn)
    · simpa only [w, Nat.add_sub_cancel, Nat.succ_eq_add_one] using a.property n i
  obtain ⟨k, hk, c, hc⟩ := integer_polynomial_recurrence Q L w P step
    (fun _ _ _ => rfl)
  refine ⟨k, hk, c, ?_⟩
  intro v hv n
  have hadd (i : ℕ) : n+1+i = n+i+1 := by rw [add_assoc n 1 i, add_comm 1 i, add_assoc]
  simpa only [P, w, hadd, Nat.add_sub_cancel] using
    hc ⟨v, hv⟩ (n+1) (Nat.succ_pos _)

end Astra486
end


/-!
# Polynomial finite states

The row and transition matrix are fixed. The parameter may enter the
initial state, and every output at a fixed time is polynomial in it.
-/

noncomputable section
namespace Astra486
open Polynomial

def State (P : ℕ → ℕ → ℤ[X]) : Prop :=
  (∀ n : ℕ, ∃ q : ℤ[X][X], ∀ a : ℕ, P a n = q.eval (a : ℤ[X])) ∧
  ∃ (ι : Type) (_ : Fintype ι) (Q : ι → ι → ℤ[X][X]) (L : ι → ℤ[X][X])
    (v : ℕ → ℕ → ι → ℤ[X]),
    (∀ a n i, v a (n+1) i = ∑ j, (Q i j).eval ((n+1 : ℕ) : ℤ[X]) * v a n j) ∧
    ∀ a n, P a n = ∑ j, (L j).eval ((n+1 : ℕ) : ℤ[X]) * v a n j

namespace State

theorem poly {P} (h : State P) :
     ∀ n : ℕ, ∃ q : ℤ[X][X], ∀ a : ℕ, P a n = q.eval (a : ℤ[X]) := h.1

theorem congr {P Q} (h : State P) (e : ∀ a n, P a n = Q a n) : State Q := by
  rwa [← funext (fun a => funext (e a))]

theorem add {P Q} (h : State P) (k : State Q) : State (fun a n => P a n + Q a n) := by
  obtain ⟨hp, ι, hi, M, L, v, hv, hP⟩ := h
  obtain ⟨hq, κ, hj, N, K, w, hw, hQ⟩ := k
  constructor
  · intro n
    obtain ⟨p, hp'⟩ := hp n
    obtain ⟨q, hq'⟩ := hq n
    exact ⟨p+q, fun a => by simp only [eval_add, hp', hq']⟩
  · let block : ι ⊕ κ → ι ⊕ κ → ℤ[X][X] := Sum.elim
      (fun i => Sum.elim (M i) (fun _ => 0))
      (fun i => Sum.elim (fun _ => 0) (N i))
    refine ⟨ι ⊕ κ, inferInstance, block, Sum.elim L K, fun a n => Sum.elim (v a n) (w a n),
      ?_, ?_⟩
    · rintro a n (i | j)
      · simp [block, Fintype.sum_sum_type, hv]
      · simp [block, Fintype.sum_sum_type, hw]
    · intro a n
      simp [Fintype.sum_sum_type, hP, hQ]

private theorem product_row {ι κ : Type} [Fintype ι] [Fintype κ]
    (L : ι → ℤ[X][X]) (K : κ → ℤ[X][X])
    (v : ι → ℤ[X]) (w : κ → ℤ[X]) (t : ℤ[X]) :
    (∑ i, (L i).eval t * v i) * (∑ j, (K j).eval t * w j) =
      ∑ p : ι × κ, (L p.1 * K p.2).eval t * (v p.1 * w p.2) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [eval_mul]
  ring

theorem mul {P Q} (h : State P) (k : State Q) : State (fun a n => P a n * Q a n) := by
  obtain ⟨hp, ι, hi, M, L, v, hv, hP⟩ := h
  obtain ⟨hq, κ, hj, N, K, w, hw, hQ⟩ := k
  constructor
  · intro n
    obtain ⟨p, hp'⟩ := hp n
    obtain ⟨q, hq'⟩ := hq n
    exact ⟨p*q, fun a => by simp only [eval_mul, hp', hq']⟩
  · refine ⟨ι × κ, inferInstance, fun i j => M i.1 j.1 * N i.2 j.2,
      fun p => L p.1 * K p.2, fun a n p => v a n p.1 * w a n p.2, ?_, ?_⟩
    · intro a n p
      simp only [hv, hw]
      exact product_row (M p.1) (N p.2) (v a n) (w a n) _
    · intro a n
      simp only [hP, hQ]
      exact product_row L K (v a n) (w a n) _

theorem step {f : ℕ → ℤ[X]} (c : ℤ[X][X])
    (hf : ∀ n : ℕ, f (n+1) = c.eval ((n+1 : ℕ) : ℤ[X]) * f n) :
    State (fun _ n => f n) := by
  refine ⟨fun n => ⟨C (f n), fun _ => eval_C.symm⟩,
    Unit, inferInstance, fun _ _ => c, fun _ => 1, fun _ n _ => f n, ?_, ?_⟩
  · intro a n i
    rw [Fintype.sum_unique]
    exact hf n
  · intro a n
    simp

theorem const (c : ℤ[X]) : State (fun _ _ => c) := by
  exact step (f := fun _ => c) 1 (fun _ => by simp)

theorem param : State (fun a _ => (a : ℤ[X])) := by
  refine ⟨fun _ => ⟨X, fun _ => eval_X.symm⟩, Unit, inferInstance, fun _ _ => 1,
    fun _ => 1, fun a _ _ => a, ?_, ?_⟩ <;> intros <;> simp

theorem time : State (fun _ n => ((n+1 : ℕ) : ℤ[X])) := by
  refine ⟨fun n => ⟨C ((n+1 : ℕ) : ℤ[X]), fun _ => eval_C.symm⟩,
    Unit, inferInstance, fun _ _ => 1, fun _ => X, fun _ _ _ => 1, ?_, ?_⟩ <;>
    intros <;> simp

theorem two {f g : ℕ → ℤ[X]} (u v : ℤ[X])
    (hf : ∀ n, f (n+1) = u * f n - v * g n)
    (hg : ∀ n, g (n+1) = v * f n + u * g n) :
    State (fun _ n => f n) ∧ State (fun _ n => g n) := by
  let M : Bool → Bool → ℤ[X][X] := fun i j =>
    if i then (if j then C u else C v) else (if j then -C v else C u)
  let w : ℕ → ℕ → Bool → ℤ[X] := fun _ n i => if i then g n else f n
  have hw : ∀ a n i, w a (n+1) i = ∑ j, (M i j).eval ((n+1 : ℕ) : ℤ[X]) * w a n j := by
    rintro a n (_ | _)
    · simp [w, M, hf, sub_eq_add_neg, add_comm]
    · simp [w, M, hg, add_comm]
  constructor
  · refine ⟨fun n => ⟨C (f n), fun _ => eval_C.symm⟩, Bool, inferInstance, M,
      fun i => if i then 0 else 1, w, hw, ?_⟩
    intro a n
    simp [w]
  · refine ⟨fun n => ⟨C (g n), fun _ => eval_C.symm⟩, Bool, inferInstance, M,
      fun i => if i then 1 else 0, w, hw, ?_⟩
    intro a n
    simp [w]

theorem neg {P} (h : State P) : State (fun a n => -P a n) :=
  ((const (-1)).mul h).congr (by intros; simp)

theorem sub {P Q} (h : State P) (k : State Q) : State (fun a n => P a n - Q a n) :=
  (h.add k.neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)

theorem pow {P} (h : State P) (d : ℕ) : State (fun a n => P a n ^ d) := by
  induction d with
  | zero => simpa using const 1
  | succ d ih => simpa only [pow_succ] using ih.mul h

theorem sum {ι : Type*} (s : Finset ι) {P : ι → ℕ → ℕ → ℤ[X]}
    (h : ∀ i ∈ s, State (P i)) : State (fun a n => ∑ i ∈ s, P i a n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s his ih =>
    simpa only [Finset.sum_insert his] using (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type*} (s : Finset ι) {P : ι → ℕ → ℕ → ℤ[X]}
    (h : ∀ i ∈ s, State (P i)) : State (fun a n => ∏ i ∈ s, P i a n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s his ih =>
    simpa only [Finset.prod_insert his] using (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem rec {P} (h : State P) : ∃ k : ℕ, 0 < k ∧ ∃ c : Fin k → ℤ[X][X],
    ∀ a n : ℕ, P a (n+k) = ∑ i : Fin k, (c i).eval ((n+k+1 : ℕ) : ℤ[X]) * P a (n+i.val) := by
  obtain ⟨_, ι, hi, Q, L, v, step, output⟩ := h
  obtain ⟨k, hk, c, hc⟩ := array_recurrence Q L
  refine ⟨k, hk, c, ?_⟩
  intro a n
  simp only [output]
  exact hc (v a) (step a) n

end State
end Astra486
end


/-!
# Bounds for polynomial outputs and their first two derivatives
-/

noncomputable section
namespace Astra486
open Polynomial

def jets (p : ℝ[X]) (x : ℝ) : ℝ :=
  |p.eval x| + |(derivative p).eval x| + |(derivative (derivative p)).eval x| / 2

theorem jets_nonneg (p : ℝ[X]) (x : ℝ) : 0 ≤ jets p x := by
  unfold jets
  positivity

theorem jets_add (p q : ℝ[X]) (x : ℝ) : jets (p+q) x ≤ jets p x + jets q x := by
  simp only [jets, map_add, eval_add]
  linarith only [abs_add_le (p.eval x) (q.eval x),
    abs_add_le ((derivative p).eval x) ((derivative q).eval x),
    abs_add_le ((derivative (derivative p)).eval x) ((derivative (derivative q)).eval x)]

theorem jets_neg (p : ℝ[X]) (x : ℝ) : jets (-p) x = jets p x := by
  simp [jets]

theorem jets_sub (p q : ℝ[X]) (x : ℝ) : jets (p-q) x ≤ jets p x + jets q x := by
  simpa only [sub_eq_add_neg, jets_neg] using jets_add p (-q) x

theorem jets_mul (p q : ℝ[X]) (x : ℝ) : jets (p*q) x ≤ jets p x * jets q x := by
  let a := p.eval x
  let b := (derivative p).eval x
  let c := (derivative (derivative p)).eval x
  let d := q.eval x
  let e := (derivative q).eval x
  let f := (derivative (derivative q)).eval x
  simp only [jets, derivative_mul, map_add, eval_mul, eval_add]
  have h1 : |b*d + a*e| ≤ |b| * |d| + |a| * |e| := by
    simpa only [abs_mul] using abs_add_le (b*d) (a*e)
  have h2 : |(c*d + b*e) + (b*e + a*f)| ≤
      (|c| * |d| + |b| * |e|) + (|b| * |e| + |a| * |f|) := by
    have h := (abs_add_le (c*d + b*e) (b*e + a*f)).trans
      (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    simpa only [abs_mul] using h
  change |a*d| + |b*d + a*e| + |c*d + b*e + (b*e + a*f)| / 2 ≤
    (|a| + |b| + |c| / 2) * (|d| + |e| + |f| / 2)
  rw [abs_mul a d]
  linarith only [h1, h2, mul_nonneg (abs_nonneg b) (abs_nonneg f),
    mul_nonneg (abs_nonneg c) (abs_nonneg e), mul_nonneg (abs_nonneg c) (abs_nonneg f)]

def Small (P : ℕ → ℕ → ℤ[X]) : Prop :=
  ∃ K : ℕ, ∀ a n : ℕ, (P a n).natDegree ≤ K * (n+1) ∧
    ∀ x : ℝ, jets ((P a n).map (Int.castRingHom ℝ)) x ≤
      ((a : ℝ)+2)^K * (2 + |x| + n)^(K * (n+1))

namespace Small

private def weight (a n : ℕ) (x : ℝ) : ℝ :=
  ((a : ℝ)+2) * (2 + |x| + n)^(n+1)

private theorem weight_pow (a n k : ℕ) (x : ℝ) :
    ((a : ℝ)+2)^k * (2 + |x| + n)^(k * (n+1)) = weight a n x ^ k := by
  rw [weight, mul_pow, Nat.mul_comm k, pow_mul]

private theorem weight_lower (a n : ℕ) (x : ℝ) :
    ((a : ℝ)+2) ≤ weight a n x ∧ 2 + |x| + n ≤ weight a n x := by
  have h₁ : 1 ≤ (a : ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have h₂ : 1 ≤ 2 + |x| + n := by linarith [abs_nonneg x, Nat.cast_nonneg (α := ℝ) n]
  have h₃ : 2 + |x| + n ≤ (2 + |x| + n)^(n+1) :=
    le_self_pow₀ h₂ (Nat.succ_ne_zero n)
  exact ⟨le_mul_of_one_le_right (by positivity) (h₂.trans h₃),
    h₃.trans (le_mul_of_one_le_left (by positivity) h₁)⟩

private theorem two_le_weight (a n : ℕ) (x : ℝ) : 2 ≤ weight a n x :=
  (show (2 : ℝ) ≤ (a : ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) a]).trans
    (weight_lower a n x).1

private theorem bounded_add {x y b : ℝ} {i j : ℕ} (hb : 2 ≤ b)
    (hx : x ≤ b^i) (hy : y ≤ b^j) : x + y ≤ b^(i+j+1) := by
  have h1 : 1 ≤ b := by linarith
  have h2 := hx.trans (pow_le_pow_right₀ h1 (Nat.le_add_right i j))
  have h3 := hy.trans (pow_le_pow_right₀ h1 (Nat.le_add_left j i))
  rw [pow_succ]
  exact (add_le_add h2 h3).trans (by
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) _))

theorem congr {P Q : ℕ → ℕ → ℤ[X]} (h : Small P) (e : ∀ a n, P a n = Q a n) :
    Small Q := by
  rwa [← funext (fun a => funext (e a))]

theorem add {P Q} (h : Small P) (k : Small Q) : Small (fun a n => P a n + Q a n) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  refine ⟨i+j+1, ?_⟩
  intro a n
  constructor
  · apply (natDegree_add_le _ _).trans
    exact max_le ((hi a n).1.trans (Nat.mul_le_mul_right _ (by omega)))
      ((hj a n).1.trans (Nat.mul_le_mul_right _ (by omega)))
  · intro x
    simp only [Polynomial.map_add, weight_pow]
    apply (jets_add _ _ _).trans
    apply bounded_add (two_le_weight a n x) (i := i) (j := j)
    · simpa only [weight_pow] using (hi a n).2 x
    · simpa only [weight_pow] using (hj a n).2 x

theorem mul {P Q} (h : Small P) (k : Small Q) : Small (fun a n => P a n * Q a n) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  refine ⟨i+j, ?_⟩
  intro a n
  constructor
  · rw [Nat.add_mul]
    exact (natDegree_mul_le).trans (Nat.add_le_add (hi a n).1 (hj a n).1)
  · intro x
    simp only [Polynomial.map_mul, weight_pow]
    rw [pow_add]
    apply (jets_mul _ _ _).trans
    have hw := two_le_weight a n x
    apply mul_le_mul _ _ (jets_nonneg _ _) (pow_nonneg (by linarith) _)
    · simpa only [weight_pow] using (hi a n).2 x
    · simpa only [weight_pow] using (hj a n).2 x

theorem neg {P} (h : Small P) : Small (fun a n => -P a n) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun a n => by simpa only [natDegree_neg, Polynomial.map_neg, jets_neg] using hk a n⟩

theorem sub {P Q} (h : Small P) (k : Small Q) : Small (fun a n => P a n - Q a n) :=
  (h.add k.neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)

theorem param : Small (fun a _ => (a : ℤ[X])) := by
  refine ⟨1, ?_⟩
  intro a n
  constructor
  · simp
  · intro x
    rw [weight_pow, pow_one]
    apply le_trans _ (weight_lower a n x).1
    simp [jets]

theorem time : Small (fun _ n => ((n+1 : ℕ) : ℤ[X])) := by
  refine ⟨1, ?_⟩
  intro a n
  constructor
  · simp only [natDegree_natCast, Nat.zero_le]
  · intro x
    rw [weight_pow, pow_one]
    apply le_trans _ (weight_lower a n x).2
    simp only [jets, Polynomial.map_natCast, eval_natCast, derivative_natCast,
      map_zero, eval_zero, abs_zero, zero_div, add_zero]
    rw [abs_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one]
    linarith [abs_nonneg x]

private theorem indeterminate : Small (fun _ _ => X) := by
  refine ⟨1, ?_⟩
  intro a n
  constructor
  · simp
  · intro x
    rw [weight_pow, pow_one]
    apply le_trans _ (weight_lower a n x).2
    simp only [jets, map_X, eval_X, derivative_X, derivative_one, eval_one, eval_zero,
      abs_one, abs_zero, zero_div, add_zero]
    linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem intconst (z : ℤ) : Small (fun _ _ => C z) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |(z : ℝ)| (show (1 : ℝ) < 2 by norm_num)
  refine ⟨k, ?_⟩
  intro a n
  constructor
  · simp
  · intro x
    rw [weight_pow]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (two_le_weight a n x) k)
    simpa [jets] using hk.le

theorem const (c : ℤ[X]) : Small (fun _ _ => c) := by
  induction c using Polynomial.induction_on with
  | C z => exact intconst z
  | add p q hp hq => exact hp.add hq
  | monomial d z ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.mul indeterminate

theorem pow {P} (h : Small P) (d : ℕ) : Small (fun a n => P a n ^ d) := by
  induction d with
  | zero => simpa using const 1
  | succ d ih => simpa only [pow_succ] using ih.mul h

theorem sum {ι : Type*} (s : Finset ι) {P : ι → ℕ → ℕ → ℤ[X]}
    (h : ∀ i ∈ s, Small (P i)) : Small (fun a n => ∑ i ∈ s, P i a n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s his ih =>
    simpa only [Finset.sum_insert his] using (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type*} (s : Finset ι) {P : ι → ℕ → ℕ → ℤ[X]}
    (h : ∀ i ∈ s, Small (P i)) : Small (fun a n => ∏ i ∈ s, P i a n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s his ih =>
    simpa only [Finset.prod_insert his] using (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))



private def mag (p : ℤ[X]) (x : ℝ) : ℝ := jets (p.map (Int.castRingHom ℝ)) x

private theorem mag_nonneg (p : ℤ[X]) (x : ℝ) : 0 ≤ mag p x := jets_nonneg _ _

private theorem fixed_bound (p : ℤ[X]) :
    ∃ i : ℕ, p.natDegree ≤ i ∧ ∀ x : ℝ, mag p x ≤ (2+|x|)^i := by
  obtain ⟨k, hk⟩ := const p
  have hdeg : p.natDegree ≤ k := by simpa using (hk 0 0).1
  refine ⟨k+k, hdeg.trans (Nat.le_add_right _ _), ?_⟩
  intro x
  have h : mag p x ≤ (2 : ℝ)^k * (2+|x|)^k := by
    simpa [mag] using (hk 0 0).2 x
  rw [pow_add]
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg x]) _) (by positivity))

private theorem fixed_pair_bound (p q : ℤ[X]) :
    ∃ k : ℕ, p.natDegree ≤ k ∧ q.natDegree ≤ k ∧
      ∀ x : ℝ, mag p x + mag q x ≤ (2+|x|)^k := by
  obtain ⟨i, hpi, hp⟩ := fixed_bound p
  obtain ⟨j, hqj, hq⟩ := fixed_bound q
  exact ⟨i+j+1, by omega, by omega, fun x =>
    bounded_add (by linarith [abs_nonneg x]) (hp x) (hq x)⟩

private theorem mag_pair_step (u v p q : ℤ[X]) (x : ℝ) :
    mag (u*p-v*q) x + mag (v*p+u*q) x ≤ (mag u x + mag v x) * (mag p x + mag q x) := by
  simp only [mag, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul]
  apply (add_le_add (jets_sub _ _ _) (jets_add _ _ _)).trans
  apply (add_le_add (add_le_add (jets_mul _ _ _) (jets_mul _ _ _))
    (add_le_add (jets_mul _ _ _) (jets_mul _ _ _))).trans
  exact le_of_eq (by ring)

private theorem pair_output {f g : ℕ → ℤ[X]} {k : ℕ}
    (h : ∀ n, (f n).natDegree ≤ k*(n+1) ∧ (g n).natDegree ≤ k*(n+1) ∧
      ∀ x : ℝ, mag (f n) x + mag (g n) x ≤ (2+|x|)^(k*(n+1))) :
    Small (fun _ n => f n) ∧ Small (fun _ n => g n) := by
  have hmag (a n : ℕ) (x : ℝ) : mag (f n) x + mag (g n) x ≤
      ((a : ℝ)+2)^k * (2 + |x| + n)^(k * (n+1)) := by
    apply ((h n).2.2 x).trans
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) n)) _)
    exact le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]))
  exact ⟨⟨k, fun a n => ⟨(h n).1, fun x =>
      (le_add_of_nonneg_right (mag_nonneg (g n) x)).trans (hmag a n x)⟩⟩,
    ⟨k, fun a n => ⟨(h n).2.1, fun x =>
      (le_add_of_nonneg_left (mag_nonneg (f n) x)).trans (hmag a n x)⟩⟩⟩

theorem two {f g : ℕ → ℤ[X]} (u v : ℤ[X])
    (hf : ∀ n, f (n+1) = u * f n - v * g n)
    (hg : ∀ n, g (n+1) = v * f n + u * g n) :
    Small (fun _ n => f n) ∧ Small (fun _ n => g n) := by
  obtain ⟨i, hu, hv, hstep⟩ := fixed_pair_bound u v
  obtain ⟨j, hf₀, hg₀, hinit⟩ := fixed_pair_bound (f 0) (g 0)
  let k := i + j
  have hi : i ≤ k := Nat.le_add_right _ _
  have hj : j ≤ k := Nat.le_add_left _ _
  have hb (x : ℝ) : 1 ≤ 2 + |x| := by linarith [abs_nonneg x]
  apply pair_output (k := k)
  intro n
  induction n with
  | zero =>
    rw [zero_add, mul_one]
    exact ⟨hf₀.trans hj, hg₀.trans hj,
      fun x => (hinit x).trans (pow_le_pow_right₀ (hb x) hj)⟩
  | succ n ih =>
    obtain ⟨hfn, hgn, hmag⟩ := ih
    have hk : k*(n.succ+1) = k + k*(n+1) := by rw [Nat.mul_succ, Nat.add_comm]
    rw [hf n, hg n, hk]
    refine ⟨(natDegree_sub_le _ _).trans (max_le ?_ ?_),
      (natDegree_add_le _ _).trans (max_le ?_ ?_), ?_⟩
    · exact natDegree_mul_le.trans (Nat.add_le_add (hu.trans hi) hfn)
    · exact natDegree_mul_le.trans (Nat.add_le_add (hv.trans hi) hgn)
    · exact natDegree_mul_le.trans (Nat.add_le_add (hv.trans hi) hfn)
    · exact natDegree_mul_le.trans (Nat.add_le_add (hu.trans hi) hgn)
    · intro x
      rw [pow_add]
      exact (mag_pair_step _ _ _ _ _).trans
        (mul_le_mul ((hstep x).trans (pow_le_pow_right₀ (hb x) hi)) (hmag x)
          (add_nonneg (mag_nonneg _ _) (mag_nonneg _ _)) (by positivity))

theorem step {f : ℕ → ℤ[X]} (u : ℤ[X])
    (hf : ∀ n, f (n+1) = u * f n) : Small (fun _ n => f n) := by
  exact (two (g := fun _ => 0) u 0 (by simpa using hf) (by intro n; simp)).1

end Small
end Astra486
end

/-!
# Turning an integer sign test into real-rootedness

The positive term vanishes twice at the grid points and dominates between
them. Its coefficient grows by a polynomial transition in the time variable.
-/

noncomputable section
namespace Astra486
open Polynomial

namespace Perturb

def grid (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∏ i ∈ Finset.range m, (X - C ((i+1 : ℕ) : R))

theorem grid_map (m : ℕ) :
    (grid ℤ m).map (Int.castRingHom ℝ) = grid ℝ m := by
  simp only [grid, Polynomial.map_prod, Polynomial.map_sub, map_X, C_eq_natCast, Polynomial.map_natCast]

theorem grid_deg (m : ℕ) : (grid ℝ m).natDegree = m := by
  rw [grid, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]

theorem grid_state (M : ℕ) : State (fun _ n => grid ℤ (M*(n+1))) := by
  let c : ℤ[X][X] := ∏ i ∈ Finset.range M, (C X - ((M : ℤ[X][X])*X + ((i+1 : ℕ) : ℤ[X][X])))
  apply State.step (f := fun n => grid ℤ (M*(n+1))) c
  intro n
  change grid ℤ (M*(n+1+1)) = c.eval ((n+1 : ℕ) : ℤ[X]) * grid ℤ (M*(n+1))
  rw [Nat.mul_succ, grid, Finset.prod_range_add, mul_comm]
  congr 1
  unfold c
  rw [eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [eval_sub, eval_add, eval_mul, eval_natCast, eval_X, eval_C, C_eq_natCast]
  push_cast
  ring

theorem grid_at {m i : ℕ} (hi : i < m) :
    (grid ℝ m).eval ((i : ℝ)+1) = 0 ∧
    1 ≤ |(derivative (grid ℝ m)).eval ((i : ℝ)+1)| := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  rw [grid, ← Finset.mul_prod_erase _ _ hmem]
  simp only [derivative_mul, derivative_X_sub_C, eval_mul, eval_sub, eval_add, eval_X,
    eval_C, Nat.cast_add, Nat.cast_one, sub_self, zero_mul, one_mul, add_zero, true_and]
  rw [eval_prod, Finset.abs_prod]
  apply Finset.one_le_prod
  intro j hj
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  simp only [eval_sub, eval_X, eval_C]
  rcases lt_or_gt_of_ne hne with h | h
  · have hji : (j : ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i from h)
    exact le_trans (by linarith) (le_abs_self _)
  · have hij : (i : ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from h)
    exact le_trans (by linarith) (neg_le_abs _)

theorem grid_between (m i : ℕ) :
    (1/2 : ℝ)^m ≤ |(grid ℝ m).eval ((i : ℝ)+1/2)| := by
  rw [grid, eval_prod, Finset.abs_prod]
  calc
    _ = ∏ _j ∈ Finset.range m, (1/2 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod (by intro j _; norm_num)
      intro j _
      simp only [eval_sub, eval_X, eval_C, Nat.cast_add, Nat.cast_one]
      rcases le_or_gt i j with h | h
      · have hij : (i : ℝ) ≤ j := by exact_mod_cast h
        exact le_trans (by linarith) (neg_le_abs _)
      · have hji : (j : ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i from h)
        exact le_trans (by linarith) (le_abs_self _)

def W (K a n : ℕ) : ℕ :=
  2*(a+2)^K*((K+1+4)^(n+1) * Nat.factorial (2*(n+1)))^K

def U (K a n : ℕ) : ℕ := 4^((K+1)*(n+1)+1) * W K a n ^ 4

theorem power_state (b M c : ℕ) :
    State (fun _ n => (↑(b^(M*(n+1)+c)) : ℤ[X])) := by
  apply State.step (f := fun n => (↑(b^(M*(n+1)+c)) : ℤ[X])) ((b^M : ℕ) : ℤ[X][X])
  intro n
  have he : M*(n+1+1)+c = M+(M*(n+1)+c) := by rw [Nat.mul_succ]; omega
  simp only [he, pow_add, Nat.cast_mul, eval_natCast]

theorem factorial_state :
    State (fun _ n => (Nat.factorial (2*(n+1)) : ℤ[X])) := by
  apply State.step (f := fun n => (Nat.factorial (2*(n+1)) : ℤ[X])) ((2*X+2)*(2*X+1))
  intro n
  have he : 2*(n+1+1) = 2*(n+1)+1+1 := by omega
  simp only [he, Nat.factorial_succ, eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  push_cast
  ring

theorem W_state (K : ℕ) : State (fun a n => (W K a n : ℤ[X])) := by
  have h := ((State.const 2).mul ((State.param.add (State.const 2)).pow K)).mul
    (((power_state (K+1+4) 1 0).mul factorial_state).pow K)
  simpa only [W, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.one_mul,
    Nat.add_zero] using h

theorem U_state (K : ℕ) : State (fun a n => (U K a n : ℤ[X])) := by
  simpa only [U, Nat.cast_mul, Nat.cast_pow] using
    (power_state 4 (K+1) 1).mul ((W_state K).pow 4)

theorem W_pos (K a n : ℕ) : 0 < W K a n := by
  unfold W
  have h := Nat.factorial_pos (2*(n+1))
  positivity

theorem factorial_bound (n : ℕ) : n^n ≤ Nat.factorial (2*n) := by
  rw [two_mul]
  calc
    _ ≤ (n+1)^n := Nat.pow_le_pow_left (Nat.le_succ n) _
    _ ≤ n.factorial * (n+1)^n := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ _ := Nat.factorial_mul_pow_le_factorial


theorem W_bound {K a n : ℕ} {x : ℝ}
    (hx : |x| ≤ (((K+1)*(n+1) : ℕ) : ℝ)+1) :
    2 * (((a : ℝ)+2)^K * (2 + |x| + n)^(K * (n+1))) ≤ (W K a n : ℝ) := by
  have hbase : 2 + |x| + n ≤ ((K+1+4 : ℕ) : ℝ) * ((n+1 : ℕ) : ℝ) := by
    push_cast at hx ⊢
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfact : ((n+1 : ℕ) : ℝ)^(n+1) ≤ (Nat.factorial (2*(n+1)) : ℝ) := by
    exact_mod_cast factorial_bound (n+1)
  have hpow := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 + |x| + n by positivity) hbase (n+1)
  rw [mul_pow] at hpow
  have h := hpow.trans (mul_le_mul_of_nonneg_left hfact (by positivity))
  rw [Nat.mul_comm K, pow_mul, ← mul_assoc]
  unfold W
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add a, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h K) (by positivity)

theorem jets_bound {K a n : ℕ} {x : ℝ} {p : ℝ[X]}
    (h : jets p x ≤ ((a : ℝ)+2)^K * (2 + |x| + n)^(K * (n+1)))
    (hx : |x| ≤ (((K+1)*(n+1) : ℕ) : ℝ)+1) :
    |p.eval x| ≤ (W K a n : ℝ) ∧ |(derivative p).eval x| ≤ (W K a n : ℝ) ∧
      |(derivative (derivative p)).eval x| ≤ (W K a n : ℝ) := by
  have hb := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans (W_bound hx)
  unfold jets at hb
  have h0 := abs_nonneg (p.eval x)
  have h1 := abs_nonneg ((derivative p).eval x)
  have h2 := abs_nonneg ((derivative (derivative p)).eval x)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem constant_between {m : ℕ} {w f : ℝ} (hw : 1 ≤ w) (hf : (1/2:ℝ)^m ≤ |f|) :
    w < 4^(m+1) * w^4 * f^2 := by
  have hid : (4:ℝ)^m * ((1/2:ℝ)^m)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul, ← mul_pow]
    norm_num
  have hsq : ((1/2:ℝ)^m)^2 ≤ f^2 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^m)]
    exact hf
  calc
    w < 4*w^4 := by linarith [le_self_pow₀ hw (by decide : 4 ≠ 0)]
    _ = (4^m * ((1/2:ℝ)^m)^2) * (4*w^4) := by rw [hid, one_mul]
    _ = 4^(m+1) * w^4 * ((1/2:ℝ)^m)^2 := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

theorem constant_at {m : ℕ} {w f t : ℝ} (hw : 1 ≤ w) (hf : 1 ≤ |f|) (ht : |t| ≤ w) :
    w^2 < 2 * (4^(m+1) * w^4) * f^2 - t := by
  have hsq : (1 : ℝ)^2 ≤ f^2 := by simpa only [sq_le_sq, abs_one] using hf
  have h4 : 4 ≤ (4 : ℝ)^(m+1) := le_self_pow₀ (by norm_num) (by omega)
  have hU : 4*w^4 ≤ (4 : ℝ)^(m+1) * w^4 := mul_le_mul_of_nonneg_right h4 (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hsq
    (by positivity : (0 : ℝ) ≤ 2 * (4^(m+1) * w^4))
  linarith [le_self_pow₀ hw (by decide : 4 ≠ 0),
    pow_le_pow_right₀ hw (by decide : 2 ≤ 4), (le_abs_self t).trans ht]

theorem negative_point {m : ℕ} (T : ℝ[X]) {i : ℕ} (hi : i < m)
    {w : ℝ} (hw : 1 ≤ w) (hT : T.eval ((i : ℝ) + 1) ≤ -1)
    (h₁ : |(derivative T).eval ((i : ℝ)+1)| ≤ w)
    (h₂ : |(derivative (derivative T)).eval ((i : ℝ)+1)| ≤ w) :
    ∃ z : ℂ, (C (4^(m+1)*w^4) * grid ℝ m ^ 2 - T).eval₂ Complex.ofRealHom z = 0 ∧ z.im ≠ 0 := by
  let x : ℝ := (i : ℝ)+1
  let P := C (4^(m+1)*w^4) * grid ℝ m ^ 2 - T
  obtain ⟨hF, hdF⟩ := grid_at hi
  have h0 : 1 ≤ P.eval x := by
    simp only [P, x, eval_sub, eval_mul, eval_pow, hF]
    linarith
  have h1 : (derivative P).eval x ^ 2 ≤ w ^ 2 := by
    simp only [P, x, pow_two, derivative_sub, derivative_mul, derivative_C, eval_add,
      eval_mul, eval_sub, hF, zero_mul, mul_zero, zero_add, zero_sub]
    simpa only [pow_two, neg_mul_neg] using
      (sq_le_sq.mpr (h₁.trans (le_abs_self _)))
  have h2 : w ^ 2 < (derivative (derivative P)).eval x := by
    have he : (derivative (derivative P)).eval x =
        2 * (4^(m+1)*w^4) * ((derivative (grid ℝ m)).eval x)^2 -
        (derivative (derivative T)).eval x := by
      simp only [P, x, pow_two, derivative_sub, derivative_mul, derivative_C, map_add,
        map_zero, eval_add, eval_mul, eval_zero, eval_sub, eval_C, hF]
      ring
    rw [he]
    exact constant_at hw hdF h₂
  apply nonreal_zero_of_violation (x := x)
  exact h1.trans_lt (h2.trans_le (le_mul_of_one_le_left
    ((sq_nonneg w).trans h2.le) h0))



theorem positive_grid {m : ℕ} (T : ℝ[X]) (hm : 0 < m) (hdeg : T.natDegree < 2*m)
    {w : ℝ} (hw : 1 ≤ w) (hT : ∀ i : ℕ, i < m → 0 < T.eval ((i : ℝ)+1))
    (hb : ∀ i : ℕ, i ≤ m → |T.eval ((i : ℝ)+1/2)| ≤ w) :
    ∀ z : ℂ, (C (4^(m+1)*w^4) * grid ℝ m ^ 2 - T).eval₂ Complex.ofRealHom z = 0 →
      z.im = 0 := by
  apply real_roots_of_half_grid hm
  · have hu : (4 : ℝ)^(m+1)*w^4 ≠ 0 := by positivity
    have he : (C (4^(m+1)*w^4) * grid ℝ m ^ 2).natDegree = 2*m := by
      rw [natDegree_C_mul hu, natDegree_pow, grid_deg]
    rw [natDegree_sub_eq_left_of_natDegree_lt (hdeg.trans_eq he.symm), he]
  · intro i hi
    simp only [eval_sub, eval_mul, eval_pow, (grid_at hi).1]
    linarith [hT i hi]
  · intro i hi
    rw [eval_sub, eval_mul, eval_C, eval_pow, sub_pos]
    exact ((le_abs_self _).trans (hb i hi)).trans_lt (constant_between hw (grid_between m i))

theorem cast_U (K a n : ℕ) : ((U K a n : ℕ) : ℝ[X]) =
    C (4^((K+1)*(n+1)+1) * (W K a n : ℝ)^4) := by
  rw [← C_eq_natCast]
  congr 1
  simp only [U, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem eval_cast_succ (T : ℤ[X]) (i : ℕ) :
    (T.map (Int.castRingHom ℝ)).eval ((i : ℝ)+1) =
      ((T.eval ((i+1 : ℕ) : ℤ) : ℤ) : ℝ) := by
  rw [show (i : ℝ)+1 = ((i+1 : ℕ) : ℝ) by simp, eval_natCast_map]
  rfl

end Perturb
open Perturb

/-- A sign test over the positive integers is represented by the
real-rootedness of a sequence with a fixed polynomial transition. -/
theorem sign_to_roots
    (T : ℕ → ℕ → ℤ[X]) (hs : Small T) (ht : State T)
    (hne : ∀ a n j : ℕ, 1 ≤ j → (T a n).eval (j : ℤ) ≠ 0) :
    ∃ (P : ℕ → ℕ → ℤ[X]), State P ∧
      (∀ a : ℕ, (∀ n j : ℕ, 1 ≤ j → 0 < (T a n).eval (j : ℤ)) →
        ∀ n : ℕ, ∀ z : ℂ, ((P a n).map (Int.castRingHom ℝ)).eval₂ Complex.ofRealHom z = 0 →
          z.im = 0) ∧
      (∀ a n j : ℕ, 1 ≤ j → j ≤ n+1 → (T a n).eval (j : ℤ) < 0 →
        ∃ z : ℂ, ((P a n).map (Int.castRingHom ℝ)).eval₂ Complex.ofRealHom z = 0 ∧ z.im ≠ 0) := by
  obtain ⟨K, hK⟩ := hs
  let P : ℕ → ℕ → ℤ[X] := fun a n =>
    (U K a n : ℤ[X]) * grid ℤ ((K+1)*(n+1)) ^ 2 - T a n
  have he (a n : ℕ) : (P a n).map (Int.castRingHom ℝ) =
      C (4^((K+1)*(n+1)+1) * (W K a n : ℝ)^4) * grid ℝ ((K+1)*(n+1)) ^ 2 -
        (T a n).map (Int.castRingHom ℝ) := by
    simp only [P, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, grid_map,
      Polynomial.map_natCast, cast_U]
  have hw (a n : ℕ) : 1 ≤ (W K a n : ℝ) := by
    exact_mod_cast (show 1 ≤ W K a n from W_pos K a n)
  have hm (n : ℕ) : n+1 ≤ (K+1)*(n+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine ⟨P, ((U_state K).mul ((grid_state (K+1)).pow 2)).sub ht, ?_, ?_⟩
  · intro a hpos n
    rw [he]
    apply positive_grid _ ((Nat.succ_pos _).trans_le (hm n)) _ (hw a n)
    · intro i _
      rw [eval_cast_succ]
      have h := hpos n (i+1) (Nat.succ_pos _)
      exact_mod_cast (lt_of_le_of_ne h.le (hne a n (i+1) (Nat.succ_pos _)).symm)
    · intro i hi
      have hx : |(i : ℝ)+1/2| ≤ (((K+1)*(n+1) : ℕ) : ℝ)+1 := by
        rw [abs_of_nonneg (by positivity)]
        linarith [Nat.cast_le (α := ℝ) |>.mpr hi]
      exact (jets_bound ((hK a n).2 _) hx).1
    · apply lt_of_le_of_lt natDegree_map_le
      have h := (hK a n).1
      rw [Nat.add_mul, one_mul]
      omega
  · rintro a n (_ | i) hj hi hneg
    · omega
    have hlt : i < (K+1)*(n+1) := hi.trans (hm n)
    have hx : |(i : ℝ)+1| ≤ (((K+1)*(n+1) : ℕ) : ℝ)+1 := by
      rw [abs_of_nonneg (by positivity)]
      exact add_le_add_left ((Nat.cast_le (α := ℝ)).mpr hlt.le) _
    have hb := jets_bound ((hK a n).2 _) hx
    rw [he]
    apply negative_point _ hlt (hw a n) _ hb.2.1 hb.2.2
    rw [eval_cast_succ]
    exact_mod_cast (show (T a n).eval ((i+1 : ℕ) : ℤ) ≤ -1 by omega)

end Astra486
end

namespace Astra486
open Polynomial Finset OMA.S_mo_486445
noncomputable section
namespace Enc

/- Integer arithmetic adapted from the first-order proof by GPT 6.3 Astra, @TommyMaHaoKun.
https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/blob/7a78728/real-rootedness-of-first-order-polynomial-recurrences/lean/mo-486445.R1.H2.lean -/
theorem pos : Primrec Int.toNat := by
  have enc : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
  refine (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp enc (.const 2)) (.const 0))
    (Primrec.nat_div.comp enc (.const 2)) (.const 0)).of_eq ?_
  rintro (n | n)
  · change (if (2*n)%2 = 0 then (2*n)/2 else 0) = (n:ℤ).toNat
    split <;> omega
  · change (if (2*n+1)%2 = 0 then (2*n+1)/2 else 0) = (Int.negSucc n).toNat
    split <;> omega

theorem neg : Primrec (fun x : ℤ => (-x).toNat) := by
  have enc : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
  refine (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp enc (.const 2)) (.const 0))
    (.const 0) (Primrec.nat_add.comp (Primrec.nat_div.comp enc (.const 2)) (.const 1))).of_eq ?_
  rintro (n | n)
  · change (if (2*n)%2 = 0 then 0 else (2*n)/2+1) = (-(n:ℤ)).toNat
    split <;> omega
  · change (if (2*n+1)%2 = 0 then 0 else (2*n+1)/2+1) = (-(Int.negSucc n)).toNat
    split <;> omega

theorem ofDiff : Primrec₂ (fun a b : ℕ => (a:ℤ) - b) := by
  change Primrec (fun p : ℕ × ℕ => (p.1:ℤ) - p.2)
  apply Primrec.encode_iff.mp
  refine (Primrec.ite (Primrec.nat_le.comp .snd .fst)
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp .fst .snd))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp .snd .fst) (.const 1))) (.const 1))).of_eq ?_
  rintro ⟨a,b⟩
  dsimp
  split
  · rw [← Int.ofNat_sub (by omega)]
    rfl
  · rw [show (a:ℤ)-b = Int.negSucc (b-a-1) by omega]
    rfl

theorem cast : Primrec (fun n : ℕ => (n:ℤ)) :=
  (ofDiff.comp .id (.const 0)).of_eq (by simp)

theorem add : Primrec₂ ((·+·) : ℤ → ℤ → ℤ) := by
  refine (ofDiff.comp (Primrec.nat_add.comp (pos.comp .fst) (pos.comp .snd))
    (Primrec.nat_add.comp (neg.comp .fst) (neg.comp .snd))).to₂.of_eq ?_
  intro a b
  dsimp
  omega

theorem mul : Primrec₂ ((·*·) : ℤ → ℤ → ℤ) := by
  refine (ofDiff.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (pos.comp .fst) (pos.comp .snd))
    (Primrec.nat_mul.comp (neg.comp .fst) (neg.comp .snd)))
    (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (neg.comp .fst) (pos.comp .snd))
    (Primrec.nat_mul.comp (pos.comp .fst) (neg.comp .snd)))).to₂.of_eq ?_
  intro a b
  dsimp
  calc
    _ = ((a.toNat:ℤ)-(-a).toNat) * ((b.toNat:ℤ)-(-b).toNat) := by ring
    _ = a*b := by rw [show (a.toNat:ℤ) - (-a).toNat = a by omega, show (b.toNat:ℤ) - (-b).toNat = b by omega]


lemma prEval (q : ℤ[X]) : Primrec (fun a : ℕ => q.eval (a : ℤ)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => exact (add.comp hp hq).of_eq (by simp)
  | monomial n c =>
    have hp : Primrec (fun a : ℕ => (a : ℤ)^n) := by
      induction n with
      | zero => simpa using (Primrec.const (α := ℕ) (1 : ℤ))
      | succ n ih => exact (mul.comp ih cast).of_eq (by simp [pow_succ])
    exact (mul.comp (.const c) hp).of_eq (by simp)

lemma prOfFn {β : Type} [Primcodable β] {k : ℕ} (f : Fin k → ℕ → β)
    (h : ∀ i, Primrec (f i)) : Primrec (fun a : ℕ => List.ofFn (fun i => f i a)) := by
  induction k with
  | zero => simpa using (Primrec.const (α := ℕ) ([] : List β))
  | succ k ih =>
    exact (Primrec.list_cons.comp (h 0)
      (ih (fun i => f i.succ) (fun i => h i.succ))).of_eq (by simp [List.ofFn_succ])

lemma horner {β : Type} (g : β → ℂ) (z : ℂ) {N : ℕ} (f : Fin N → β) :
    (List.ofFn f).foldr (fun c u => g c + z*u) 0 =
      ∑ i : Fin N, g (f i) * z^i.val := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih, Fin.sum_univ_succ, Fin.val_zero,
      pow_zero, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_succ, pow_succ]
    ring

def cv (z : ℂ) : ℤ[X] →+* ℂ :=
  eval₂RingHom (Complex.ofRealHom.comp (Int.castRingHom ℝ)) z

lemma cv_int (z : ℂ) (p : ℤ[X]) : cv z p =
    (p.map (Int.castRingHom ℝ)).eval₂ Complex.ofRealHom z := by
  rw [eval₂_map]
  rfl

def constCode (p : ℤ[X]) : PolyCode :=
  List.ofFn (fun i : Fin (p.natDegree+1) => (p.coeff i.val, 0))

lemma const_ok (p : ℤ[X]) (z : ℂ) : polyValue (constCode p) z = cv z p := by
  unfold polyValue constCode cv
  rw [horner, coe_eval₂RingHom, eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp [rationalValue]

def fixed (p : ℤ[X][X]) : CoeffCode :=
  List.ofFn (fun i : Fin (p.natDegree+1) => constCode (p.coeff i.val))

lemma fixed_ok (p : ℤ[X][X]) (n : ℕ) (z : ℂ) :
    coefficient (fixed p) n z = cv z (p.eval (n : ℤ[X])) := by
  unfold coefficient fixed
  rw [horner (fun c => polyValue c z), eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [const_ok, map_sum, map_mul, map_pow, map_natCast]

/-- Exchange the roles of the indeterminate and the integer parameter. -/
lemma transpose_exists (p : ℤ[X][X]) :
    ∃ r : ℤ[X][X], ∀ a : ℕ, r.map (evalRingHom (a : ℤ)) = p.eval (a : ℤ[X]) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    exact ⟨r+s, fun a => by simp [hr,hs]⟩
  | monomial n c =>
    refine ⟨c.map C * C (X^n), fun a => ?_⟩
    have hc : (evalRingHom (a : ℤ)).comp C = RingHom.id ℤ :=
      RingHom.ext (fun x => by simp)
    simp [Polynomial.map_map, hc]

def varying (r : ℤ[X][X]) (a : ℕ) : PolyCode :=
  List.ofFn (fun i : Fin (r.natDegree+1) => ((r.coeff i.val).eval (a : ℤ), 0))

lemma varying_pr (r : ℤ[X][X]) : Primrec (varying r) :=
  prOfFn (fun i : Fin (r.natDegree+1) => fun a => ((r.coeff i.val).eval (a : ℤ), 0))
    (fun i => (prEval (r.coeff i.val)).pair (.const _))

lemma varying_ok (r : ℤ[X][X]) (a : ℕ) (z : ℂ) :
    polyValue (varying r a) z = cv z (r.map (evalRingHom (a : ℤ))) := by
  unfold polyValue varying cv
  rw [horner, coe_eval₂RingHom, eval₂_map, eval₂_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  simp [rationalValue]

lemma follows_iff {k : ℕ} (I : Fin k → PolyCode) (c : Fin k → CoeffCode) (f : ℕ → ℂ → ℂ) :
    follows (List.ofFn I, List.ofFn c) f ↔
      (∀ i : Fin k, ∀ z, f i.val z = polyValue (I i) z) ∧
      ∀ n z, f (n+k) z = ∑ i : Fin k,
        coefficient (c i) (n+k+1) z * f (n+i.val) z := by
  have get {β : Type} (p : Fin k → β) (i : Fin k) (b : β) :
      (List.ofFn p).getD i.val b = p i := by
    simp [List.getD_eq_getElem?_getD]
  unfold follows
  dsimp only
  rw [List.length_ofFn]
  simp only [get]

lemma unique {k : ℕ} {I : Fin k → PolyCode} {c : Fin k → CoeffCode}
    {f g : ℕ → ℂ → ℂ}
    (hf : follows (List.ofFn I, List.ofFn c) f)
    (hg : follows (List.ofFn I, List.ofFn c) g) : f = g := by
  rw [follows_iff] at hf hg
  funext n z
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < k
    · exact (hf.1 ⟨n,h⟩ z).trans (hg.1 ⟨n,h⟩ z).symm
    · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
      rw [hm, add_comm k, hf.2, hg.2]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (m+i.val) (by omega)]

end Enc

open Enc in
theorem encoded_test
    (P : ℕ → ℕ → ℤ[X])
    (hpoly : ∀ n : ℕ, ∃ q : ℤ[X][X], ∀ a : ℕ, P a n = q.eval (a : ℤ[X]))
    {k : ℕ} (hk : 0 < k) (c : Fin k → ℤ[X][X])
    (hrec : ∀ a n : ℕ, P a (n+k) =
      ∑ i : Fin k, (c i).eval ((n+k+1 : ℕ) : ℤ[X]) * P a (n+i.val))
    (h : ComputablePred OMA.S_mo_486445.realRootedInput) :
    ComputablePred (fun a : ℕ => ∀ n : ℕ, ∀ z : ℂ,
      ((P a n).map (Int.castRingHom ℝ)).eval₂ Complex.ofRealHom z = 0 → z.im = 0) := by
  choose q hq using hpoly
  choose r hr using fun i : Fin k => transpose_exists (q i.val)
  let I (a : ℕ) (i : Fin k) := varying (r i) a
  let Cc (i : Fin k) := fixed (c i)
  let D (a : ℕ) : Input := (List.ofFn (I a), List.ofFn Cc)
  have hd : Primrec D := (prOfFn (fun i => varying (r i))
    (fun i => varying_pr (r i))).pair (.const (List.ofFn Cc))
  apply ComputablePred.computable_of_manyOneReducible _ h
  refine ⟨D, hd.to_comp, ?_⟩
  intro a
  let F (n : ℕ) (z : ℂ) := cv z (P a n)
  have hF : follows (D a) F := by
    apply (follows_iff (I a) Cc F).mpr
    constructor
    · intro i z
      simp only [I, F, varying_ok, hr, hq]
    · intro n z
      simp only [F, Cc, fixed_ok, hrec a n, map_sum, map_mul]
  constructor
  · intro ht
    refine ⟨by simpa [D] using hk, by simp [D], ?_⟩
    intro g hg
    have he : g = F := Enc.unique hg hF
    subst g
    simpa only [F, cv_int] using ht
  · intro ht
    simpa only [F, cv_int] using ht.2.2 F hF

end
end Astra486

namespace Astra486
open Polynomial

theorem Built.control {P} (h : Built P) : State P ∧ Small P := by
  induction h with
  | const p => exact ⟨State.const p, Small.const p⟩
  | param => exact ⟨State.param, Small.param⟩
  | time => exact ⟨State.time, Small.time⟩
  | add _ _ a b => exact ⟨a.1.add b.1, a.2.add b.2⟩
  | mul _ _ a b => exact ⟨a.1.mul b.1, a.2.mul b.2⟩
  | re p q =>
    exact ⟨(State.two (f := fun n => (pairPower p q n).1)
      (g := fun n => (pairPower p q n).2) p q (fun n => rfl) (fun n => rfl)).1,
      (Small.two (f := fun n => (pairPower p q n).1)
      (g := fun n => (pairPower p q n).2) p q (fun n => rfl) (fun n => rfl)).1⟩
  | im p q =>
    exact ⟨(State.two (f := fun n => (pairPower p q n).1)
      (g := fun n => (pairPower p q n).2) p q (fun n => rfl) (fun n => rfl)).2,
      (Small.two (f := fun n => (pairPower p q n).1)
      (g := fun n => (pairPower p q n).2) p q (fun n => rfl) (fun n => rfl)).2⟩

/-- A fixed recurrence and polynomially parameterized initials whose universal
real-rootedness test is not computable. -/
theorem fixed_recurrence :
    ∃ P : ℕ → ℕ → ℤ[X], State P ∧
      ¬ ComputablePred (fun a : ℕ => ∀ n : ℕ, ∀ z : ℂ,
        ((P a n).map (Int.castRingHom ℝ)).eval₂ Complex.ofRealHom z = 0 → z.im = 0) := by
  obtain ⟨H,A,hH,hA,hyes,hno⟩ := hard_expression
  obtain ⟨L,d,hc⟩ := hH.control
  obtain ⟨T,hT,hn,ht⟩ := sign_representation hH L d
  obtain ⟨hst,hsm⟩ := hT.control
  obtain ⟨P,hP,hgood,hbad⟩ := sign_to_roots T hsm hst hn
  refine ⟨P,hP,fun h => hA (ComputablePred.of_eq h.not ?_)⟩
  intro a
  constructor
  · intro hfail
    by_contra hnot
    apply hfail
    apply hgood a
    intro n j hj
    apply lt_of_le_of_ne _ (hn a n j hj).symm
    by_contra! hneg
    have hg := (ht a n j hj).mp hneg
    obtain ⟨m,hm0,hm1,hval⟩ := score_sound hc hj
      (by positivity : 0 ≤ ((n+1:ℕ):ℝ)) rfl rfl rfl hg
    exact hnot (hno a m hm0 hm1 hval)
  · intro ha hall
    obtain ⟨m,hm0,hm1,hm⟩ := hyes a ha
    obtain ⟨n,j,hj,hjn,hg⟩ := gate_complete hc hm0 hm1 hm
    obtain ⟨z,hz,hzi⟩ := hbad a n j hj hjn ((ht a n j hj).mpr hg)
    exact hzi (hall n z hz)

theorem undecidable : ¬ ComputablePred OMA.S_mo_486445.realRootedInput := by
  obtain ⟨P, hP, hu⟩ := fixed_recurrence
  obtain ⟨k, hk, c, hc⟩ := hP.rec
  exact fun h => hu (encoded_test P hP.poly hk c hc h)

end Astra486

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486445.main) := by
  exact Astra486.undecidable
