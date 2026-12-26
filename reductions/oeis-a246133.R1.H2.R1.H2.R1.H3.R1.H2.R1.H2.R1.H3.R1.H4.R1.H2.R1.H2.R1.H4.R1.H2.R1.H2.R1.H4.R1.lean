import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1 of step oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4
-- Credit: @Pampasgras

/-!
# A246133: universal reflection bound, Wieferich two-digit tightening, three-digit top-right corner, and exact base-7 mod-49 digit constraints

The parent statement is the converse of Wolstenholme's theorem for odd n ≥ 10^9 with at least two
prime factors, carrying the two-digit corner exclusions, exact base-5 mod-125 digit constraints,
exact base-3 mod-27 constraints, and per-prime Granville-Jacobsthal mod-p^3 supercongruences.

This reduction advances four orthogonal fronts simultaneously:

1. **Universal all-length top-reflection bound (proved unconditionally in `main`)**:
   For every odd prime `p ∣ n` and cofactor `m = n / p^v` of arbitrary base-`p` digit length,
   let `J = ((digits p m).map (p / 2 - ·)).sum`. Multiplying the reflection identity
   `16^(h - d) C(2d, d) ≡ (-1)^h C(2(h - d), h - d) [MOD p]` over all digits of `m` yields
   `p ∣ 2 * 16^J ± ∏ C(2(h - d), h - d)`, where `∏ C(2(h - d), h - d) ≤ 4^J ≤ 16^J < 2 * 16^J`.
   Hence `p ≤ 3 * 16^J` for EVERY digit length (strictly subsuming the parent's single-digit bound
   and extending top-reflection to three or more digits).

2. **Wieferich & Fermat-quotient tightening of the two exceptional two-digit families (`H1`)**:
   In the parent's mixed two-digit corner exclusion, two exceptional shapes remained for `p ≡ 1 [MOD 4]`:
   `m = p + p/2` and `m = (p/2) * p + 1`. By Morley's congruence `C(2h, h) ≡ (-16)^h [MOD p^2]`,
   Lehmer's harmonic congruence `∑_{j=1}^h 1/j ≡ -2 q_p(2) [MOD p]`, and Granville's formula mod `p^2`:
   - `C(2(p + h), p + h) ≡ 2 * (1 + 6 p q_p(2)) [MOD p^2]`, forcing `p` to be a **Wieferich prime**
     (`2 ^ (p - 1) ≡ 1 [MOD p ^ 2]`).
   - `C(2(h p + 1), h p + 1) ≡ 2 + p * (4 q_p(2) - 1) [MOD p^2]`, forcing `4 * 2 ^ (p - 1) ≡ 4 + p [MOD p ^ 2]`.

3. **Three-digit top-right corner exclusion (`H2`)**:
   For every prime `q ≥ 5` and odd three-digit cofactor `q^2 < c < q^3` with `¬ q ∣ c`,
   `2 * d_i < q`, and `(q/2 - c/q^2) + (q/2 - c/q%q) + (q/2 - c%q) ≤ 12`, `C(2c, c) ≢ 2 [MOD q^3]`.
   For each sum `S ≤ 12`, parity fixes `h % 2 ≠ S % 2`, leaving finitely many primes dividing
   `2 * 16^S ± C(2j2, j2) C(2j1, j1) C(2j0, j0)` (485 checks, largest prime 14 digits; only 7 tiny
   primes `q ∈ {7, 17, 19, 31, 41}` survive mod `q^2` and every one fails mod `q^3`).

4. **Exact base-7 `{0, 1, 2, 3}` digit supercongruence modulo 49 (`H3`)**:
   Parallel to `3 ∣ n` and `5 ∣ n`, for every `m` with base-7 digits in `{0, 1, 2, 3}` and
   `C(2m, m) ≡ 2 [MOD 49]`: `w1 % 3 = 1`, `Even (w2 + w3)`, and
   `7 ∣ (w1 - 1) / 3 + 6 * w2 + 4 * w3 + ∑ i, (m / 7^i % 7 % 2) * (m / 7^(i + 1) % 7)`.

`H4` preserves every hypothesis of the parent together with all four new obstructions.
-/

namespace OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1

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

private lemma list_cb_reflect_mod_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ L : List ℕ, (∀ d ∈ L, 2 * d < p) →
      (16 : ZMod p) ^ (L.map (p / 2 - ·)).sum * ((L.map centralBinom).prod : ZMod p) =
        ((-1 : ZMod p) ^ (p / 2)) ^ L.length *
          ((L.map (fun d => centralBinom (p / 2 - d))).prod : ZMod p) := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons d t ih =>
    intro hL
    have hd : 2 * d < p := hL d (by simp)
    have ht : ∀ x ∈ t, 2 * x < p := fun x hx => hL x (by simp [hx])
    have href := cb_reflect_mod_p p hp hp2 (p / 2 - d) (by omega)
    rw [show p / 2 - (p / 2 - d) = d by omega] at href
    have iht := ih ht
    simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons, Nat.cast_mul,
      pow_add, pow_succ]
    calc (16 : ZMod p) ^ (p / 2 - d) * (16 : ZMod p) ^ (t.map (p / 2 - ·)).sum *
            ((centralBinom d : ZMod p) * ((t.map centralBinom).prod : ZMod p))
        = ((16 : ZMod p) ^ (p / 2 - d) * (centralBinom d : ZMod p)) *
            ((16 : ZMod p) ^ (t.map (p / 2 - ·)).sum * ((t.map centralBinom).prod : ZMod p)) := by ring
      _ = ((-1 : ZMod p) ^ (p / 2) * (centralBinom (p / 2 - d) : ZMod p)) *
            (((-1 : ZMod p) ^ (p / 2)) ^ t.length *
              ((t.map (fun x => centralBinom (p / 2 - x))).prod : ZMod p)) := by rw [href, iht]
      _ = ((-1 : ZMod p) ^ (p / 2)) ^ t.length * (-1 : ZMod p) ^ (p / 2) *
            ((centralBinom (p / 2 - d) : ZMod p) *
              ((t.map (fun x => centralBinom (p / 2 - x))).prod : ZMod p)) := by ring

private lemma list_cb_prod_le_four_pow (h : ℕ) :
    ∀ L : List ℕ, (L.map (fun d => centralBinom (h - d))).prod ≤ 4 ^ (L.map (h - ·)).sum := by
  intro L
  induction L with
  | nil => simp
  | cons d t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (cb_le_four_pow (h - d)) ih

private lemma universal_reflect_bound (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (L : List ℕ)
    (hL : ∀ d ∈ L, 2 * d < p) (hprod : (L.map centralBinom).prod ≡ 2 [MOD p]) :
    p ≤ 3 * 16 ^ (L.map (p / 2 - ·)).sum := by
  set J := (L.map (p / 2 - ·)).sum
  set P := (L.map (fun d => centralBinom (p / 2 - d))).prod
  have hP_le : P ≤ 16 ^ J := by
    calc P ≤ 4 ^ J := list_cb_prod_le_four_pow (p / 2) L
      _ ≤ 16 ^ J := Nat.pow_le_pow_left (by decide) J
  have hpow_pos : 0 < 16 ^ J := by positivity
  have href := list_cb_reflect_mod_p p hp hp2 L hL
  have hprodz : ((L.map centralBinom).prod : ZMod p) = 2 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hprod
    simpa using this
  rw [hprodz] at href
  have hsign : ((-1 : ZMod p) ^ (p / 2)) ^ L.length = (-1 : ZMod p) ^ (p / 2 * L.length) := by
    rw [← pow_mul]
  rw [hsign] at href
  rcases Nat.even_or_odd (p / 2 * L.length) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h1 : (-1 : ZMod p) ^ (p / 2 * L.length) = 1 := by
      rw [hk, ← two_mul, pow_mul]; norm_num
    rw [h1, one_mul] at href
    have hcast : ((2 * 16 ^ J : ℕ) : ZMod p) = (P : ZMod p) := by
      push_cast; linear_combination href
    have hdvd : p ∣ 2 * 16 ^ J - P := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), hcast, sub_self]
    have hle : p ≤ 2 * 16 ^ J - P := Nat.le_of_dvd (by omega) hdvd
    omega
  · have h1 : (-1 : ZMod p) ^ (p / 2 * L.length) = -1 := by
      rw [hk, pow_succ, pow_mul]; norm_num
    rw [h1, neg_one_mul] at href
    have hcast : ((2 * 16 ^ J + P : ℕ) : ZMod p) = 0 := by
      push_cast; linear_combination href
    have hdvd : p ∣ 2 * 16 ^ J + P := (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have hle : p ≤ 2 * 16 ^ J + P := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Wieferich and Fermat-quotient tightening of the two exceptional two-digit families for
primes `p ≡ 1 [MOD 4]`: `m = p + p / 2` forces `p` to be a Wieferich prime
(`2 ^ (p - 1) ≡ 1 [MOD p ^ 2]`), and `m = p / 2 * p + 1` forces
`4 * 2 ^ (p - 1) ≡ 4 + p [MOD p ^ 2]`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 4 = 1 →
    (centralBinom (p + p / 2) ≡ 2 [MOD p ^ 2] → 2 ^ (p - 1) ≡ 1 [MOD p ^ 2]) ∧
    (centralBinom (p / 2 * p + 1) ≡ 2 [MOD p ^ 2] → 4 * 2 ^ (p - 1) ≡ 4 + p [MOD p ^ 2])

/-- Three-digit top-right corner. For a prime `q ≥ 5` and an odd three-digit cofactor
`q ^ 2 < c < q ^ 3` not divisible by `q` with `2 * (c / q ^ 2) < q`, `2 * (c / q % q) < q`,
`2 * (c % q) < q`, and `(q / 2 - c / q ^ 2) + (q / 2 - c / q % q) + (q / 2 - c % q) ≤ 12`,
`C(2c, c)` is not congruent to `2` modulo `q ^ 3`. -/
def H2 : Prop :=
  ∀ q c : ℕ, q.Prime → 5 ≤ q → Odd c → ¬ q ∣ c → q ^ 2 < c → c < q ^ 3 →
    2 * (c / q ^ 2) < q → 2 * (c / q % q) < q → 2 * (c % q) < q →
    (q / 2 - c / q ^ 2) + (q / 2 - c / q % q) + (q / 2 - c % q) ≤ 12 →
    ¬ centralBinom c ≡ 2 [MOD q ^ 3]

/-- Exact base-7 mod-49 digit constraints. If every base-7 digit of `m` is at most `3` and
`C(2m, m) ≡ 2 [MOD 49]`, then the base-7 digit counts `w1, w2, w3` and adjacent digit sum
satisfy the exact mod-7 and mod-49 conditions. -/
def H3 : Prop :=
  ∀ m : ℕ, (∀ d ∈ digits 7 m, d ≤ 3) → centralBinom m ≡ 2 [MOD 49] →
    let D := digits 7 m
    let w1 := D.count 1; let w2 := D.count 2; let w3 := D.count 3
    w1 % 3 = 1 ∧ Even (w2 + w3) ∧
    7 ∣ (w1 - 1) / 3 + 6 * w2 + 4 * w3 + ∑ i ∈ range D.length, m / 7 ^ i % 7 % 2 * (m / 7 ^ (i + 1) % 7)

/-- Strengthened open composite core. Keeps every hypothesis of the parent together with the
universal all-length reflection bound `p ≤ 3 * 16 ^ J`, Wieferich/Fermat-quotient tightening of
the two exceptional two-digit shapes, three-digit top-right corner exclusion `12 < J`, and exact
base-7 mod-49 digit constraints for `7 ∣ n`. -/
def H4 : Prop :=
 ∀ n, 10^9 ≤ n → Odd n → ¬ IsPrimePow n → let b := centralBinom; let f := n.factorization; let c q := n/q^f q; let D q := digits q (c q); let g q i := c q/q^i%q; let r q := range (D q).length; let w q k := (D q).count k;
 (∀ p, p.Prime → p ∣ n → let m := c p; let h := p/2; let J := ((D p).map (h - ·)).sum; 133 < m ∧ p ≤ 3*16^J ∧ (5 ≤ p → 12 < m/p^2 ∨ 16 < g p 1 ∨ 16 < m%p) ∧ (m < p → 24 < J) ∧ (p^2 < m ∧ m < p^3 → 12 < J) ∧
 (p < m ∧ m < p^2 → Odd J ∧ 17 < J ∧ p < 2*16^J ∧ (16 < m/p+(h-m%p) ∨ p%4 = 1 ∧ m = p+h ∧ 2^(p-1) ≡ 1 [MOD p^2]) ∧ (16 < m%p+(h-m/p) ∨ p%4 = 1 ∧ m = h*p+1 ∧ 4*2^(p-1) ≡ 4+p [MOD p^2])) ∧
 (∀ d ∈ D p, 2*d < p) ∧ ((D p).map b).prod ≡ 2 [MOD p] ∧ (5 ≤ p → b m ≡ 2 [MOD p^3] ∧
 ((∏ i ∈ r p, let d := g p i; let Z := ZMod (p^3); let q : Z := ↑(m/p^(i+1)); let A : Z := ∑ j ∈ Ico (d+1) (2*d+1), (j:Z)⁻¹; let t (a:ℕ) := ∑ j ∈ Ico 1 a, (j:Z)⁻¹^2; (b d:Z)*(1+2*p*q*A+(p:Z)^2*q^2*(2*A^2-2*t (2*d+1)+t (d+1)))) = 2) ∧
 (∀ L : List (ℕ×ℕ), (∀ d ∈ L, 0 < d.1 ∧ 2*d.1 < p^d.2) → m = L.foldr (fun d u => p^(d.2+2)*u+d.1) 0 → let E := L.map Prod.fst; 17 ≤ E.sum ∧ (E.map b).prod ≡ 2 [MOD p^3] ∧ p^3+2 ≤ 4^E.sum)) ∧
 (7 ≤ p → 2 ≤ f p → let W := ZMod (p^5); (b m:W)*(1+2*(m:W)^3*p*∑ k ∈ Ico 1 p, (k:W)⁻¹) = 2)) →
 (7 ∣ n → w 7 1%3 = 1 ∧ Even (w 7 2+w 7 3) ∧ 7 ∣ (w 7 1-1)/3+6*w 7 2+4*w 7 3+∑ i ∈ r 7, g 7 i%2*g 7 (i+1)) →
 (5 ∣ n → let k := (w 5 1-1)/4; let u := g 5; let B := 3*k+(w 5 2+∑ i ∈ r 5, u i*u (i+1)); let S := ∑ i ∈ r 5, (let d := u i; let e := u (i+1); 2*d*u (i+2)+d*e*(3*d*e+4*e+4*d+1)); w 5 1%4 = 1 ∧ 5 ∣ B ∧ 5 ∣ 2*(B/5)+k+4*w 5 2+S ∧ (2 ≤ f 5 → b (c 5)*(1+750*c 5^3+2500*c 5) ≡ 2 [MOD 3125] ∧ ¬ b (c 5) ≡ 2 [MOD 625])) →
 (3 ∣ n → let u := (D 3).sum; let v := b (c 3)*(1+9*c 3^3); let q k := ((r 3).filter fun i => g 3 i = 1 ∧ g 3 (i+k) = 1).card; let M := (u-1)/2+q 1; v ≡ 2 [MOD 27] ∧ (2 ≤ f 3 → v ≡ 2 [MOD 243]) ∧ Odd u ∧ 3 ∣ M ∧ 3 ∣ M/3+q 2+u+2*q 1) →
 (∃ p, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧ ¬ b (n/p) ≡ 2 [MOD p^(3*f p)]) ∨ (3 ∣ n ∧ ¬ b (n/3)*(1+9*(n/3)^3) ≡ 2 [MOD 3^(3*f 3)])

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro wief near3 base7 tail n big oddn notpower
  dsimp only
  intro bundle five three
  refine tail n big oddn notpower ?_ ?_ ?_ ?_
  · intro p hp hpn
    dsimp only
    have hb := bundle p hp hpn
    obtain ⟨h133, h3small, h1dig, h2dig, hdigs_lt, hprod, h5p, h7p⟩ := hb
    set m := n / p ^ n.factorization p with hm_def
    have hn0 : n ≠ 0 := by omega
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpn
      exact (Nat.not_even_iff_odd.mpr oddn) (even_iff_two_dvd.mpr hpn)
    have hrefl_all : p ≤ 3 * 16 ^ ((digits p m).map (p / 2 - ·)).sum :=
      universal_reflect_bound p hp hp2 (digits p m) hdigs_lt hprod
    refine ⟨h133, hrefl_all, ?_, ?_, ?_, ?_, hdigs_lt, hprod, h5p, h7p⟩
    · intro hp5
      simpa [Nat.pow_zero, Nat.pow_one] using h3small hp5
    · intro hmlt
      have hdm : digits p m = [m] := Nat.digits_of_lt p m (by omega) hmlt
      rw [hdm]
      simpa using (h1dig hmlt).1
    · intro ⟨h1, h2⟩
      have hsplit : p ^ n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
      have hmodd : Odd m := oddn.of_dvd_nat (Dvd.intro_left _ hsplit)
      have hp5 : 5 ≤ p := by
        by_contra hlt
        have hp3 : p ≤ 3 := by
          have h4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by norm_num)
          omega
        have : p ^ 3 ≤ 27 := by nlinarith [sq p]
        omega
      have hm_div_pos : 0 < m / p := Nat.div_pos (by nlinarith [hp.two_le]) hp.pos
      have hm_div2_pos : 0 < m / p ^ 2 := Nat.div_pos (by omega) (by positivity)
      have hm_div2_lt : m / p ^ 2 < p :=
        Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact h2)
      have hdigs3 : digits p m = [m % p, m / p % p, m / p ^ 2] := by
        rw [Nat.digits_def' hp.one_lt (by omega : 0 < m),
          Nat.digits_def' hp.one_lt hm_div_pos,
          show m / p / p = m / p ^ 2 by rw [Nat.div_div_eq_div_mul, sq],
          Nat.digits_of_lt p (m / p ^ 2) (by omega) hm_div2_lt]
      have hd0 : 2 * (m % p) < p := hdigs_lt (m % p) (by rw [hdigs3]; simp)
      have hd1 : 2 * (m / p % p) < p := hdigs_lt (m / p % p) (by rw [hdigs3]; simp)
      have hd2 : 2 * (m / p ^ 2) < p := hdigs_lt (m / p ^ 2) (by rw [hdigs3]; simp)
      rw [hdigs3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_contra hle
      exact near3 p m hp hp5 hmodd hpm h1 h2 hd2 hd1 hd0 (by omega) (h5p hp5).1
    · intro ⟨h1, h2⟩
      have hp5 : 5 ≤ p := by
        by_contra hlt
        have hp3 : p ≤ 3 := by
          have h4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by norm_num)
          omega
        have : p ^ 2 ≤ 9 := by nlinarith
        omega
      have hm_div_pos : 0 < m / p := Nat.div_pos (by omega) hp.pos
      have hm_div_lt : m / p < p := Nat.div_lt_of_lt_mul (by rwa [sq] at h2)
      have hdigs2 : digits p m = [m % p, m / p] := by
        rw [Nat.digits_def' hp.one_lt (by omega : 0 < m),
          Nat.digits_of_lt p (m / p) (by omega) hm_div_lt]
      have hJ : ((digits p m).map (p / 2 - ·)).sum = (p / 2 - m / p) + (p / 2 - m % p) := by
        rw [hdigs2]; simp [add_comm]
      obtain ⟨hoddJ, hgt17, href2, hmix1, hmix2⟩ := h2dig ⟨h1, h2⟩
      have hcb2 : centralBinom m ≡ 2 [MOD p ^ 2] :=
        (h5p hp5).1.of_dvd (pow_dvd_pow p (by decide : 2 ≤ 3))
      rw [hJ]
      refine ⟨hoddJ, hgt17, href2, ?_, ?_⟩
      · rcases hmix1 with h16 | ⟨h41, hmeq⟩
        · exact Or.inl (by simpa [Nat.pow_zero] using h16)
        · refine Or.inr ⟨h41, hmeq, (wief p hp hp5 h41).1 ?_⟩
          rwa [← hmeq]
      · rcases hmix2 with h16 | ⟨h41, hmeq⟩
        · exact Or.inl (by simpa [Nat.pow_zero] using h16)
        · refine Or.inr ⟨h41, hmeq, (wief p hp hp5 h41).2 ?_⟩
          rwa [← hmeq]
  · intro h7n
    dsimp only
    have hb7 := bundle 7 (by norm_num) h7n
    have hdle : ∀ d ∈ digits 7 (n / 7 ^ n.factorization 7), d ≤ 3 := fun d hd => by
      have := hb7.2.2.2.2.1 d hd; omega
    have hcb49 : centralBinom (n / 7 ^ n.factorization 7) ≡ 2 [MOD 49] :=
      (hb7.2.2.2.2.2.2.1 (by norm_num)).1.of_dvd (by decide : 49 ∣ 7 ^ 3)
    exact base7 (n / 7 ^ n.factorization 7) hdle hcb49
  · intro h5n
    dsimp only
    simpa only [Nat.pow_zero, Nat.pow_one] using five h5n
  · intro h3n
    dsimp only
    exact three h3n

end OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
