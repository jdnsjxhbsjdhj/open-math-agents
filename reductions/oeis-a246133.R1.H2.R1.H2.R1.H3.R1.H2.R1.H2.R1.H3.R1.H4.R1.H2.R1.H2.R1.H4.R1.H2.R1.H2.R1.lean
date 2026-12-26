import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Reduction oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1 of step oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2
-- Credit: @Pampasgras

/-!
# A246133: two-digit corner exclusions, two-digit reflection bound, and exact base-5 mod-125 digit constraints

The parent statement is the converse of Wolstenholme's theorem for odd n ≥ 10^9 with at least two
prime factors, where every prime factor q ∣ n with cofactor c = n / q^v has c > 133, three-digit
small exclusion (c/q^2 > 12 or c/q%q > 16 or c%q > 16 for q ≥ 5), and single-digit near-half
exclusion (24 < q/2 - c and q ≤ 3 * 16^(q/2 - c) for c < q), plus per-prime mod-p^3 Granville-
Jacobsthal and base-3 mod-27 combinatorial constraints.

This reduction advances two orthogonal fronts simultaneously:

1. **Two-digit cofactor corners (`q < c < q^2`, all primes `q` and exponents `v`)**:
   Write `h = q / 2 = (q - 1) / 2`, `d1 = c / q`, `d0 = c % q`, `j1 = h - d1`, `j0 = h - d0`.
   - Unconditionally inside `main`, we prove the two-digit reflection parity `Odd (j1 + j0)` (from
     `c = (h - j1) q + (h - j0) ≡ j1 + j0 [MOD 2]`) and the exponential reflection bound
     `q < 2 * 16 ^ (j1 + j0)` (since `16^(j1+j0) C(2d1,d1) C(2d0,d0) ≡ (-1)^(2h) C(2j1,j1) C(2j0,j0)
     = C(2j1,j1) C(2j0,j0) [MOD q]`, with no `(-1)^h` sign ambiguity and `C(2j1,j1) C(2j0,j0) ≤ 4^(j1+j0)`).
   - `H1` excludes the top-right corner `j1 + j0 ≤ 17` mod `q^3` (all odd sums `S ≤ 17`, finitely many
     primes `q ∣ 2 * 16^S - C(2j1,j1) C(2j0,j0)`, largest prime 18 digits; only `q = 17, c = 137`
     survives mod `q^2` and fails mod `17^3`).
   - `H2` excludes the two mixed corners (`d1 + j0 ≤ 16` and `d0 + j1 ≤ 16`) mod `q^3`, outside the
     single Wieferich-shifted exceptional family `{d1, d0} = {1, h}` when `q ≡ 1 [MOD 4]` where
     `2 * 16^0 - (-1)^h * 2 = 0` (largest prime 10 digits; only `q = 113, c = 5541` survives mod `q^2`
     and fails mod `113^3`).

2. **Exact base-5 `{0, 1, 2}` digit supercongruence modulo 125 (`5 ∣ n`, any exponent `v_5(n) ≥ 1`)**:
   - `H3` gives the exact closed-form combinatorial characterization of `C(2m, m) ≡ 2 [MOD 125]`
     for all `m` with base-5 digits in `{0, 1, 2}` (parallel to the base-3 mod-27 block for `3 ∣ n`):
     `w1 % 4 = 1`, `5 ∣ 3 * k + A`, and `5 ∣ 2 * ((3 * k + A) / 5) + k + 4 * w2 + S`.

`H4` carries every parent hypothesis together with all four new structural obstructions into the
strengthened open composite core.
-/

namespace OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

open Nat Finset

private lemma cb_le_four_pow (k : ℕ) : centralBinom k ≤ 4 ^ k := by
  induction k with
  | zero => simp [centralBinom]
  | succ n ih =>
    have h1 := Nat.succ_mul_centralBinom_succ n
    have h2 : 2 * (2 * n + 1) ≤ 4 * (n + 1) := by omega
    have h3 : (n + 1) * centralBinom (n + 1) ≤ (n + 1) * (4 * 4 ^ n) := by
      calc (n + 1) * centralBinom (n + 1)
          = 2 * (2 * n + 1) * centralBinom n := h1
        _ ≤ 4 * (n + 1) * 4 ^ n := Nat.mul_le_mul h2 ih
        _ = (n + 1) * (4 * 4 ^ n) := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos n)
    simpa [pow_succ, mul_comm] using h4

private lemma cb_mod_p_eq_choose (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ m : ℕ, m ≤ p / 2 → (centralBinom m : ZMod p) = (-4 : ZMod p) ^ m * ((p / 2).choose m : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have h2h : 2 * (p / 2) + 1 = p := by obtain ⟨t, ht⟩ := hodd; omega
  have h2hz : (2 : ZMod p) * ((p / 2 : ℕ) : ZMod p) = -1 := by
    have h0 : ((2 * (p / 2) + 1 : ℕ) : ZMod p) = 0 := by rw [h2h, ZMod.natCast_self]
    push_cast at h0
    linear_combination h0
  intro m
  induction m with
  | zero => intro _; simp
  | succ n ih =>
    intro hle
    have hn1_ne : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff (n + 1) p).mp h0
      have hge := Nat.le_of_dvd (Nat.succ_pos n) hdvd
      omega
    apply mul_left_cancel₀ hn1_ne
    have hcb : ((n + 1 : ℕ) : ZMod p) * (centralBinom (n + 1) : ZMod p) =
        ((2 * (2 * n + 1) : ℕ) : ZMod p) * (centralBinom n : ZMod p) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.succ_mul_centralBinom_succ n]
    have hch : ((n + 1 : ℕ) : ZMod p) * (((p / 2).choose (n + 1) : ℕ) : ZMod p) =
        (((p / 2 - n : ℕ) : ZMod p)) * (((p / 2).choose n : ℕ) : ZMod p) := by
      have hnat : (n + 1) * (p / 2).choose (n + 1) = (p / 2 - n) * (p / 2).choose n := by
        have := Nat.choose_succ_right_eq (p / 2) n
        linarith
      rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
    have hsub : ((p / 2 - n : ℕ) : ZMod p) = ((p / 2 : ℕ) : ZMod p) - (n : ZMod p) :=
      Nat.cast_sub (by omega)
    rw [hcb, ih (by omega)]
    calc ((2 * (2 * n + 1) : ℕ) : ZMod p) * ((-4 : ZMod p) ^ n * ((p / 2).choose n : ZMod p))
        = (-4 : ZMod p) ^ (n + 1) * (((p / 2 : ℕ) : ZMod p) - (n : ZMod p)) * ((p / 2).choose n : ZMod p) := by
          push_cast
          linear_combination 2 * (-4 : ZMod p) ^ n * ((p / 2).choose n : ZMod p) * h2hz
      _ = (-4 : ZMod p) ^ (n + 1) * (((p / 2 - n : ℕ) : ZMod p) * ((p / 2).choose n : ZMod p)) := by
          rw [← hsub, mul_assoc]
      _ = (-4 : ZMod p) ^ (n + 1) * (((n + 1 : ℕ) : ZMod p) * ((p / 2).choose (n + 1) : ZMod p)) := by
          rw [← hch]
      _ = ((n + 1 : ℕ) : ZMod p) * ((-4 : ZMod p) ^ (n + 1) * ((p / 2).choose (n + 1) : ZMod p)) := by ring

private lemma cb_reflect_mod_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) (hk : k ≤ p / 2) :
    (16 : ZMod p) ^ k * (centralBinom (p / 2 - k) : ZMod p) =
      (-1 : ZMod p) ^ (p / 2) * (centralBinom k : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have h2h : 2 * (p / 2) = p - 1 := by obtain ⟨t, ht⟩ := hodd; omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  have h4pow : (4 : ZMod p) ^ (p / 2) = 1 := by
    calc (4 : ZMod p) ^ (p / 2) = ((2 : ZMod p) ^ 2) ^ (p / 2) := by norm_num
      _ = (2 : ZMod p) ^ (2 * (p / 2)) := by rw [← pow_mul]
      _ = (2 : ZMod p) ^ (p - 1) := by rw [h2h]
      _ = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  rw [cb_mod_p_eq_choose p hp hp2 (p / 2 - k) (by omega), cb_mod_p_eq_choose p hp hp2 k hk,
    Nat.choose_symm hk]
  have h16 : (16 : ZMod p) ^ k * (-4 : ZMod p) ^ (p / 2 - k) = (-1 : ZMod p) ^ (p / 2) * (-4 : ZMod p) ^ k := by
    calc (16 : ZMod p) ^ k * (-4 : ZMod p) ^ (p / 2 - k)
        = ((-4 : ZMod p) ^ 2) ^ k * (-4 : ZMod p) ^ (p / 2 - k) := by norm_num
      _ = (-4 : ZMod p) ^ (2 * k + (p / 2 - k)) := by rw [← pow_mul, ← pow_add]
      _ = (-4 : ZMod p) ^ (p / 2 + k) := by congr 1; omega
      _ = (-4 : ZMod p) ^ (p / 2) * (-4 : ZMod p) ^ k := by rw [pow_add]
      _ = ((-1 : ZMod p) * 4) ^ (p / 2) * (-4 : ZMod p) ^ k := by ring
      _ = (-1 : ZMod p) ^ (p / 2) * (4 : ZMod p) ^ (p / 2) * (-4 : ZMod p) ^ k := by rw [mul_pow]
      _ = (-1 : ZMod p) ^ (p / 2) * (-4 : ZMod p) ^ k := by rw [h4pow, mul_one]
  calc (16 : ZMod p) ^ k * ((-4 : ZMod p) ^ (p / 2 - k) * ((p / 2).choose k : ZMod p))
      = ((16 : ZMod p) ^ k * (-4 : ZMod p) ^ (p / 2 - k)) * ((p / 2).choose k : ZMod p) := by ring
    _ = ((-1 : ZMod p) ^ (p / 2) * (-4 : ZMod p) ^ k) * ((p / 2).choose k : ZMod p) := by rw [h16]
    _ = (-1 : ZMod p) ^ (p / 2) * ((-4 : ZMod p) ^ k * ((p / 2).choose k : ZMod p)) := by ring

private lemma two_digit_reflect_bound (p m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hm1 : p < m) (hm2 : m < p ^ 2)
    (hd1 : 2 * (m / p) < p) (hd0 : 2 * (m % p) < p)
    (hprod : ((digits p m).map centralBinom).prod ≡ 2 [MOD p]) :
    p < 2 * 16 ^ ((p / 2 - m / p) + (p / 2 - m % p)) := by
  have hm_div_pos : 0 < m / p := Nat.div_pos (by omega) hp.pos
  have hm_div_lt : m / p < p := Nat.div_lt_of_lt_mul (by rwa [sq] at hm2)
  have hdigs : digits p m = [m % p, m / p] := by
    rw [Nat.digits_def' hp.one_lt (by omega : 0 < m),
      Nat.digits_of_lt p (m / p) (by omega) hm_div_lt]
  rw [hdigs] at hprod
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
  set j1 := p / 2 - m / p
  set j0 := p / 2 - m % p
  have h1 : p / 2 - j1 = m / p := by omega
  have h0 : p / 2 - j0 = m % p := by omega
  have hr1 := cb_reflect_mod_p p hp hp2 j1 (by omega)
  have hr0 := cb_reflect_mod_p p hp hp2 j0 (by omega)
  rw [h1] at hr1
  rw [h0] at hr0
  have hprodz : ((centralBinom (m % p) : ZMod p) * (centralBinom (m / p) : ZMod p)) = 2 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hprod
    push_cast at this
    exact this
  have heq_z : ((2 * 16 ^ (j1 + j0) : ℕ) : ZMod p) = ((centralBinom j1 * centralBinom j0 : ℕ) : ZMod p) := by
    push_cast
    have hmul := congrArg₂ (· * ·) hr0 hr1
    have hsign : (-1 : ZMod p) ^ (p / 2) * (-1 : ZMod p) ^ (p / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc (2 : ZMod p) * 16 ^ (j1 + j0)
        = 16 ^ j0 * 16 ^ j1 * ((centralBinom (m % p) : ZMod p) * (centralBinom (m / p) : ZMod p)) := by
          rw [hprodz, ← pow_add]; ring
      _ = (16 ^ j0 * (centralBinom (m % p) : ZMod p)) * (16 ^ j1 * (centralBinom (m / p) : ZMod p)) := by ring
      _ = ((-1 : ZMod p) ^ (p / 2) * (centralBinom j0 : ZMod p)) *
            ((-1 : ZMod p) ^ (p / 2) * (centralBinom j1 : ZMod p)) := hmul
      _ = ((-1 : ZMod p) ^ (p / 2) * (-1 : ZMod p) ^ (p / 2)) *
            ((centralBinom j1 : ZMod p) * (centralBinom j0 : ZMod p)) := by ring
      _ = (centralBinom j1 : ZMod p) * (centralBinom j0 : ZMod p) := by rw [hsign, one_mul]
  have hle_cb : centralBinom j1 * centralBinom j0 ≤ 16 ^ (j1 + j0) := by
    calc centralBinom j1 * centralBinom j0
        ≤ 4 ^ j1 * 4 ^ j0 := Nat.mul_le_mul (cb_le_four_pow j1) (cb_le_four_pow j0)
      _ = 4 ^ (j1 + j0) := (pow_add 4 j1 j0).symm
      _ ≤ 16 ^ (j1 + j0) := Nat.pow_le_pow_left (by decide) _
  have hpos_pow : 0 < 16 ^ (j1 + j0) := by positivity
  have hlt_diff : centralBinom j1 * centralBinom j0 < 2 * 16 ^ (j1 + j0) := by omega
  have hdvd : p ∣ 2 * 16 ^ (j1 + j0) - centralBinom j1 * centralBinom j0 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), heq_z, sub_self]
  have hle_p : p ≤ 2 * 16 ^ (j1 + j0) - centralBinom j1 * centralBinom j0 :=
    Nat.le_of_dvd (by omega) hdvd
  have hcb_pos : 0 < centralBinom j1 * centralBinom j0 :=
    Nat.mul_pos (Nat.centralBinom_pos j1) (Nat.centralBinom_pos j0)
  omega

/-- Two-digit top-right corner. For a prime `q ≥ 5` and an odd two-digit cofactor `q < c < q ^ 2`
not divisible by `q` with `2 * (c / q) < q`, `2 * (c % q) < q`, and
`(q / 2 - c / q) + (q / 2 - c % q) ≤ 17`, `C(2c, c)` is not congruent to `2` modulo `q ^ 3`. -/
def H1 : Prop :=
  ∀ q c : ℕ, q.Prime → 5 ≤ q → Odd c → ¬ q ∣ c → q < c → c < q ^ 2 →
    2 * (c / q) < q → 2 * (c % q) < q → (q / 2 - c / q) + (q / 2 - c % q) ≤ 17 →
    ¬ centralBinom c ≡ 2 [MOD q ^ 3]

/-- Two-digit mixed corners. For a prime `q ≥ 5` and an odd two-digit cofactor `q < c < q ^ 2`
not divisible by `q` with `2 * (c / q) < q` and `2 * (c % q) < q`, if one digit is small and the
other is near `q / 2` with combined offset `≤ 16` (excluding `c = q + q / 2` and `c = q / 2 * q + 1`
when `q ≡ 1 [MOD 4]`), then `C(2c, c)` is not congruent to `2` modulo `q ^ 3`. -/
def H2 : Prop :=
  ∀ q c : ℕ, q.Prime → 5 ≤ q → Odd c → ¬ q ∣ c → q < c → c < q ^ 2 →
    2 * (c / q) < q → 2 * (c % q) < q →
    ((c / q + (q / 2 - c % q) ≤ 16 ∧ (q % 4 = 3 ∨ c ≠ q + q / 2)) ∨
     (c % q + (q / 2 - c / q) ≤ 16 ∧ (q % 4 = 3 ∨ c ≠ q / 2 * q + 1))) →
    ¬ centralBinom c ≡ 2 [MOD q ^ 3]

/-- Exact base-5 mod-125 digit constraints. If every base-5 digit of `m` is at most `2` and
`C(2m, m) ≡ 2 [MOD 125]`, then the digit counts `w1, w2` and adjacent/distance-2 base-5 digit
sums satisfy the exact mod-5, mod-25, and mod-125 divisibility relations. -/
def H3 : Prop :=
  ∀ m : ℕ, (∀ d ∈ digits 5 m, d ≤ 2) → centralBinom m ≡ 2 [MOD 125] →
    let D := digits 5 m; let g i := m / 5 ^ i % 5; let r := range D.length
    let w1 := D.count 1; let w2 := D.count 2; let k := (w1 - 1) / 4
    let A := w2 + ∑ i ∈ r, g i * g (i + 1)
    let S := ∑ i ∈ r, (2 * g i * g (i + 2) +
      g i * g (i + 1) * (3 * g i * g (i + 1) + 4 * g (i + 1) + 4 * g i + 1))
    w1 % 4 = 1 ∧ 5 ∣ 3 * k + A ∧ 5 ∣ 2 * ((3 * k + A) / 5) + k + 4 * w2 + S

/-- Strengthened open composite core. Keeps every hypothesis of the parent together with the
two-digit parity, reflection bound, top-right and mixed corner exclusions, and exact base-5
mod-125 digit constraints for `5 ∣ n`. -/
def H4 : Prop :=
 ∀ n : ℕ, 10^9 ≤ n → Odd n → ¬ IsPrimePow n →
 let cb := centralBinom; let f := n.factorization
 (∀ p, p.Prime → p ∣ n → let m := n/p^f p; let D := digits p m; let h := p/2
 133 < m ∧ (5 ≤ p → 12 < m/p^2 ∨ 16 < m/p%p ∨ 16 < m%p) ∧
 (m < p → 24 < h-m ∧ p ≤ 3*16^(h-m)) ∧
 (p < m ∧ m < p^2 → let j1 := h-m/p; let j0 := h-m%p
 Odd (j1+j0) ∧ 17 < j1+j0 ∧ p < 2*16^(j1+j0) ∧
 (16 < m/p+j0 ∨ p%4 = 1 ∧ m = p+h) ∧ (16 < m%p+j1 ∨ p%4 = 1 ∧ m = h*p+1)) ∧
 (∀ d ∈ D, 2*d < p) ∧ (D.map cb).prod ≡ 2 [MOD p] ∧
 (5 ≤ p → cb m ≡ 2 [MOD p^3] ∧
 ((∏ i ∈ range D.length, let d := m/p^i%p; let Z := ZMod (p^3); let q : Z := (m/p^(i+1) : ℕ)
 let A : Z := ∑ j ∈ Ico (d+1) (2*d+1), (j:Z)⁻¹
 let B : Z := 2*A^2 - 2*∑ j ∈ Ico 1 (2*d+1), (j:Z)⁻¹^2 + ∑ j ∈ Ico 1 (d+1), (j:Z)⁻¹^2
 (cb d : Z)*(1 + 2*p*q*A + (p:Z)^2*q^2*B)) = 2) ∧
 (∀ L : List (ℕ×ℕ), (∀ d ∈ L, 0 < d.1 ∧ 2*d.1 < p^d.2) → m = L.foldr (fun d u => p^(d.2+2)*u + d.1) 0 →
 let E := L.map Prod.fst; 17 ≤ E.sum ∧ (E.map cb).prod ≡ 2 [MOD p^3] ∧ p^3+2 ≤ 4^E.sum)) ∧
 (7 ≤ p → 2 ≤ f p → let W := ZMod (p^5)
 (cb m : W)*(1 + 2*(m:W)^3*p*∑ k ∈ Ico 1 p, (k:W)⁻¹) = 2)) →
 (5 ∣ n → let m := n/5^f 5; let D := digits 5 m; let g i := m/5^i%5; let r := range D.length
 let w1 := D.count 1; let w2 := D.count 2; let k := (w1-1)/4
 let A := w2 + ∑ i ∈ r, g i * g (i+1)
 let S := ∑ i ∈ r, (2*g i*g (i+2) + g i*g (i+1)*(3*g i*g (i+1) + 4*g (i+1) + 4*g i + 1))
 w1%4 = 1 ∧ 5 ∣ 3*k+A ∧ 5 ∣ 2*((3*k+A)/5)+k+4*w2+S ∧
 (2 ≤ f 5 → cb m*(1+750*m^3+2500*m) ≡ 2 [MOD 3125] ∧ ¬ cb m ≡ 2 [MOD 625])) →
 (3 ∣ n → let m := n/3^f 3; let D := digits 3 m; let g i := m/3^i%3; let r := range D.length; let w := D.sum
 let a := (r.filter fun i => g i = 1 ∧ g (i+1) = 1).card
 let b := (r.filter fun i => g i = 1 ∧ g (i+2) = 1).card
 cb m*(1+9*m^3) ≡ 2 [MOD 27] ∧ (2 ≤ f 3 → cb m*(1+9*m^3) ≡ 2 [MOD 243]) ∧
 Odd w ∧ 3 ∣ (w-1)/2+a ∧ 3 ∣ ((w-1)/2+a)/3+b+w+2*a) →
 (∃ p, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧ ¬ cb (n/p) ≡ 2 [MOD p^(3*f p)]) ∨
 (3 ∣ n ∧ ¬ cb (n/3)*(1+9*(n/3)^3) ≡ 2 [MOD 3^(3*f 3)])

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro near2 mixed2 base5 tail n big oddn notpower cof bundle five three
  refine tail n (by norm_num; exact big) oddn notpower ?_ ?_ ?_
  · intro p hp hpn
    dsimp only
    have hcof := cof p hp hpn
    have hb := bundle p hp hpn
    dsimp only at hcof hb
    refine ⟨hcof.1, hcof.2.1, hcof.2.2, ?_, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩
    intro ⟨h1, h2⟩
    set m := n / p ^ n.factorization p with hm_def
    have hn0 : n ≠ 0 := by omega
    have hsplit : p ^ n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
    have hmodd : Odd m := oddn.of_dvd_nat (Dvd.intro_left _ hsplit)
    have hp13 : 13 ≤ p := by
      by_contra hlt
      have : p ≤ 11 := by
        have h12 : p ≠ 12 := fun h => by rw [h] at hp; exact absurd hp (by norm_num)
        omega
      have : p ^ 2 ≤ 121 := by nlinarith
      omega
    have hp2 : p ≠ 2 := by omega
    have hp5 : 5 ≤ p := by omega
    have hm_div_pos : 0 < m / p := Nat.div_pos (by omega) hp.pos
    have hm_div_lt : m / p < p := Nat.div_lt_of_lt_mul (by rwa [sq] at h2)
    have hdigs : digits p m = [m % p, m / p] := by
      rw [Nat.digits_def' hp.one_lt (by omega : 0 < m),
        Nat.digits_of_lt p (m / p) (by omega) hm_div_lt]
    have hd0 : 2 * (m % p) < p := hb.1 (m % p) (by rw [hdigs]; simp)
    have hd1 : 2 * (m / p) < p := hb.1 (m / p) (by rw [hdigs]; simp)
    have hcube := (hb.2.2.1 hp5).1
    have hodd_sum : Odd ((p / 2 - m / p) + (p / 2 - m % p)) := by
      obtain ⟨kp, hkp⟩ := hp.odd_of_ne_two hp2
      obtain ⟨km, hkm⟩ := hmodd
      have hdm : p * (m / p) + m % p = m := Nat.div_add_mod m p
      have hpar : (m / p + m % p) % 2 = 1 := by
        have : 2 * (kp * (m / p)) + (m / p + m % p) = 2 * km + 1 := by
          calc 2 * (kp * (m / p)) + (m / p + m % p)
              = (2 * kp + 1) * (m / p) + m % p := by ring
            _ = p * (m / p) + m % p := by rw [← hkp]
            _ = m := hdm
            _ = 2 * km + 1 := hkm
        omega
      refine ⟨kp - (m / p + m % p) / 2 - 1, ?_⟩
      omega
    have hgt17 : 17 < (p / 2 - m / p) + (p / 2 - m % p) := by
      by_contra hle
      exact near2 p m hp hp5 hmodd hpm h1 h2 hd1 hd0 (by omega) hcube
    have hrefl : p < 2 * 16 ^ ((p / 2 - m / p) + (p / 2 - m % p)) :=
      two_digit_reflect_bound p m hp hp2 h1 h2 hd1 hd0 hb.2.1
    have hmix1 : 16 < m / p + (p / 2 - m % p) ∨ p % 4 = 1 ∧ m = p + p / 2 := by
      by_cases h16 : 16 < m / p + (p / 2 - m % p)
      · exact Or.inl h16
      · right
        by_contra hne
        have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by
          obtain ⟨kp, hkp⟩ := hp.odd_of_ne_two hp2; omega
        have hcond : p % 4 = 3 ∨ m ≠ p + p / 2 := by
          rcases hp_mod4 with h41 | h43
          · right; intro heq; exact hne ⟨h41, heq⟩
          · exact Or.inl h43
        exact mixed2 p m hp hp5 hmodd hpm h1 h2 hd1 hd0 (Or.inl ⟨by omega, hcond⟩) hcube
    have hmix2 : 16 < m % p + (p / 2 - m / p) ∨ p % 4 = 1 ∧ m = p / 2 * p + 1 := by
      by_cases h16 : 16 < m % p + (p / 2 - m / p)
      · exact Or.inl h16
      · right
        by_contra hne
        have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by
          obtain ⟨kp, hkp⟩ := hp.odd_of_ne_two hp2; omega
        have hcond : p % 4 = 3 ∨ m ≠ p / 2 * p + 1 := by
          rcases hp_mod4 with h41 | h43
          · right; intro heq; exact hne ⟨h41, heq⟩
          · exact Or.inl h43
        exact mixed2 p m hp hp5 hmodd hpm h1 h2 hd1 hd0 (Or.inr ⟨by omega, hcond⟩) hcube
    exact ⟨hodd_sum, hgt17, hrefl, hmix1, hmix2⟩
  · intro h5n
    dsimp only
    have hb5 := bundle 5 (by norm_num) h5n
    dsimp only at hb5
    have hdle : ∀ d ∈ digits 5 (n / 5 ^ n.factorization 5), d ≤ 2 := fun d hd => by
      have := hb5.1 d hd; omega
    have hcb125 : centralBinom (n / 5 ^ n.factorization 5) ≡ 2 [MOD 125] :=
      (hb5.2.2.1 (by norm_num)).1
    have hb5res := base5 (n / 5 ^ n.factorization 5) hdle hcb125
    dsimp only at hb5res
    exact ⟨hb5res.1, hb5res.2.1, hb5res.2.2, five h5n⟩
  · exact three

end OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
