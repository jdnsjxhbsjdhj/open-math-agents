import FormalConjectures.Mathoverflow.«75792»

/-
# Global 3-Adic Selfridge-Guy Bounds and Universal Mersenne Asymptotic Reduction

Reduces `Mathoverflow75792.complexity_two_pow` (`∀ n > 0, complexity (2^n) = 2*n`) directly at
the root into two clean, independent Mersenne complexity pillars:

- `H1`: Universal logarithmic-overhead Mersenne upper bound: for every `m ≥ 1`, `2^m - 1` is
  reachable using at most `2 * m + 2 * Nat.log 2 m` ones (provable via binary halving
  `2^(2k) - 1 = (2^k - 1)(2^k + 1)` and `2^(2k+1) - 1 = 2(2^(2k) - 1) + 1`).
- `H2`: Single-sequence asymptotic Mersenne lower bound: for every linear tolerance `1 / C`,
  some exponent `m ≥ C` satisfies `complexity (2^m - 1) ≥ (2 - 1 / C) * m`, stated purely in `ℕ`
  as `(2 * C - 1) * m ≤ C * b`. This is strictly weaker than `‖2^m - 1‖ ≥ 2 * m - 1` and allows
  choosing any convenient exponent sequence (prime, odd, smooth, dyadic, etc.).

Unconditionally proved inside this reduction:
1. **Global exact Selfridge-Guy upper bound** `E(k)` for all `k : ℕ` and its discrete convexity
   `E(a) + E(b) ≤ E(c) + E(a + b - c)`.
2. **Global all-`k` 3-adic cofactor upper bound** `G(k)` for all `k : ℕ` (extending earlier finite
   `k ≤ 87` bounds to every `k`): if `Reachable (3^t * u) k` and `¬ 3 ∣ u`, then `3 * t ≤ k` and
   `u ≤ G(k - 3 * t)`.
3. **Unconditional exactness for `1 ≤ n ≤ 29`**: `complexity (2^n) = 2 * n` for every `1 ≤ n ≤ 29`,
   proved algebraically from (1) and (2) with no exhaustive complexity tables.
4. **Subadditive amplification and universal Mersenne halving bridge**: any saving at `n ≥ 30`
   amplifies to linear savings `b + m / n ≤ 2 * m` at all `m ≥ n`, which via `H1` and
   `(Nat.log 2 m)^2 ≤ m` (`m ≥ 16`) forces `C * b < (2 * C - 1) * m` for all `m ≥ 128 * n^2`,
   contradicting `H2`.
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R3

open Mathoverflow75792

set_option maxHeartbeats 1000000 in
/-- Unconditional global Selfridge-Guy and 3-adic cofactor bounds eliminate all `1 ≤ n ≤ 29`. -/
theorem complexity_two_pow_le_29 :
    ∀ n : ℕ, 0 < n → n ≤ 29 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k := by
  let E : ℕ → ℕ := fun k =>
    if k = 0 then 0 else if k = 1 then 1 else if k % 3 = 0 then 3 ^ (k / 3)
    else if k % 3 = 1 then 4 * 3 ^ (k / 3 - 1) else 2 * 3 ^ (k / 3)
  let G3 : ℕ → ℕ := fun k =>
    if k % 3 = 0 then 2 * 3 ^ (k / 3 - 1) + 2
    else if k % 3 = 1 then 3 ^ (k / 3) + 1
    else 4 * 3 ^ (k / 3 - 1) + 4
  let G : ℕ → ℕ := fun k =>
    if k ≤ 6 then
      match k with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 5 | _ => 8
    else
      max (if k % 2 = 0 then 2 ^ (k / 2) else 0) (G3 k)
  -- Helper formulas for E on k ≥ 2
  have hE0 : ∀ q : ℕ, 1 ≤ q → E (3 * q) = 3 ^ q := by
    intro q hq; dsimp only [E]
    have h1 : 3 * q ≠ 0 := by omega
    have h2 : 3 * q ≠ 1 := by omega
    have h3 : (3 * q) % 3 = 0 := by omega
    have h4 : (3 * q) / 3 = q := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
  have hE1 : ∀ q : ℕ, 1 ≤ q → E (3 * q + 1) = 4 * 3 ^ (q - 1) := by
    intro q hq; dsimp only [E]
    have h1 : 3 * q + 1 ≠ 0 := by omega
    have h2 : 3 * q + 1 ≠ 1 := by omega
    have h3 : (3 * q + 1) % 3 ≠ 0 := by omega
    have h4 : (3 * q + 1) % 3 = 1 := by omega
    have h5 : (3 * q + 1) / 3 = q := by omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, h5]
  have hE2 : ∀ q : ℕ, E (3 * q + 2) = 2 * 3 ^ q := by
    intro q; dsimp only [E]
    have h1 : 3 * q + 2 ≠ 0 := by omega
    have h2 : 3 * q + 2 ≠ 1 := by omega
    have h3 : (3 * q + 2) % 3 ≠ 0 := by omega
    have h4 : (3 * q + 2) % 3 ≠ 1 := by omega
    have h5 : (3 * q + 2) / 3 = q := by omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, h5]
  have hE_one : E 1 = 1 := by decide
  have hE_two : E 2 = 2 := by decide
  have hE_three : E 3 = 3 := by decide
  -- Multiplicativity of E
  have hE_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → E a * E b ≤ E (a + b) := by
    intro a b ha hb
    have hstep1 : ∀ x : ℕ, 1 ≤ x → E x ≤ E (x + 1) := by
      intro x hx
      by_cases hx1 : x = 1
      · subst hx1; decide
      · set q := x / 3
        have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
        rcases hr with h0 | h1 | h2
        · have hx' : x = 3 * q := by omega
          have hq : 1 ≤ q := by omega
          rw [hx', hE0 q hq, hE1 q hq]
          have hp : 3 ^ q = 3 * 3 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
          omega
        · have hx' : x = 3 * q + 1 := by omega
          have hq : 1 ≤ q := by omega
          rw [hx', show 3 * q + 1 + 1 = 3 * q + 2 by omega, hE1 q hq, hE2 q]
          have hp : 3 ^ q = 3 * 3 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
          omega
        · have hx' : x = 3 * q + 2 := by omega
          rw [hx', show 3 * q + 2 + 1 = 3 * (q + 1) by omega, hE2 q, hE0 (q + 1) (by omega), pow_succ']
          omega
    by_cases ha1 : a = 1
    · subst ha1; rw [hE_one, one_mul, add_comm]; exact hstep1 b hb
    by_cases hb1 : b = 1
    · subst hb1; rw [hE_one, mul_one]; exact hstep1 a ha
    set qa := a / 3
    set qb := b / 3
    have hra : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hrb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hra with ha0 | ha1' | ha2 <;> rcases hrb with hb0 | hb1' | hb2
    · have hae : a = 3 * qa := by omega
      have hbe : b = 3 * qb := by omega
      have hqa : 1 ≤ qa := by omega
      have hqb : 1 ≤ qb := by omega
      rw [hae, hbe, show 3 * qa + 3 * qb = 3 * (qa + qb) by omega,
          hE0 qa hqa, hE0 qb hqb, hE0 (qa + qb) (by omega), pow_add]
    · have hae : a = 3 * qa := by omega
      have hbe : b = 3 * qb + 1 := by omega
      have hqa : 1 ≤ qa := by omega
      have hqb : 1 ≤ qb := by omega
      rw [hae, hbe, show 3 * qa + (3 * qb + 1) = 3 * (qa + qb) + 1 by omega,
          hE0 qa hqa, hE1 qb hqb, hE1 (qa + qb) (by omega)]
      rw [show qa + qb - 1 = qa + (qb - 1) by omega, pow_add]; ring_nf; omega
    · have hae : a = 3 * qa := by omega
      have hbe : b = 3 * qb + 2 := by omega
      have hqa : 1 ≤ qa := by omega
      rw [hae, hbe, show 3 * qa + (3 * qb + 2) = 3 * (qa + qb) + 2 by omega,
          hE0 qa hqa, hE2 qb, hE2 (qa + qb), pow_add]; ring_nf; omega
    · have hae : a = 3 * qa + 1 := by omega
      have hbe : b = 3 * qb := by omega
      have hqa : 1 ≤ qa := by omega
      have hqb : 1 ≤ qb := by omega
      rw [hae, hbe, show 3 * qa + 1 + 3 * qb = 3 * (qa + qb) + 1 by omega,
          hE1 qa hqa, hE0 qb hqb, hE1 (qa + qb) (by omega)]
      rw [show qa + qb - 1 = (qa - 1) + qb by omega, pow_add]; ring_nf; omega
    · have hae : a = 3 * qa + 1 := by omega
      have hbe : b = 3 * qb + 1 := by omega
      have hqa : 1 ≤ qa := by omega
      have hqb : 1 ≤ qb := by omega
      rw [hae, hbe, show 3 * qa + 1 + (3 * qb + 1) = 3 * (qa + qb) + 2 by omega,
          hE1 qa hqa, hE1 qb hqb, hE2 (qa + qb)]
      have hp : 3 ^ (qa + qb) = 9 * (3 ^ (qa - 1) * 3 ^ (qb - 1)) := by
        rw [← pow_add, show qa + qb = 2 + ((qa - 1) + (qb - 1)) by omega, pow_add]; norm_num
      rw [hp]; ring_nf; omega
    · have hae : a = 3 * qa + 1 := by omega
      have hbe : b = 3 * qb + 2 := by omega
      have hqa : 1 ≤ qa := by omega
      rw [hae, hbe, show 3 * qa + 1 + (3 * qb + 2) = 3 * (qa + qb + 1) by omega,
          hE1 qa hqa, hE2 qb, hE0 (qa + qb + 1) (by omega)]
      have hp : 3 ^ (qa + qb + 1) = 9 * (3 ^ (qa - 1) * 3 ^ qb) := by
        rw [← pow_add, show qa + qb + 1 = 2 + ((qa - 1) + qb) by omega, pow_add]; norm_num
      rw [hp]; ring_nf; omega
    · have hae : a = 3 * qa + 2 := by omega
      have hbe : b = 3 * qb := by omega
      have hqb : 1 ≤ qb := by omega
      rw [hae, hbe, show 3 * qa + 2 + 3 * qb = 3 * (qa + qb) + 2 by omega,
          hE2 qa, hE0 qb hqb, hE2 (qa + qb), pow_add]; ring_nf; omega
    · have hae : a = 3 * qa + 2 := by omega
      have hbe : b = 3 * qb + 1 := by omega
      have hqb : 1 ≤ qb := by omega
      rw [hae, hbe, show 3 * qa + 2 + (3 * qb + 1) = 3 * (qa + qb + 1) by omega,
          hE2 qa, hE1 qb hqb, hE0 (qa + qb + 1) (by omega)]
      have hp : 3 ^ (qa + qb + 1) = 9 * (3 ^ qa * 3 ^ (qb - 1)) := by
        rw [← pow_add, show qa + qb + 1 = 2 + (qa + (qb - 1)) by omega, pow_add]; norm_num
      rw [hp]; ring_nf; omega
    · have hae : a = 3 * qa + 2 := by omega
      have hbe : b = 3 * qb + 2 := by omega
      rw [hae, hbe, show 3 * qa + 2 + (3 * qb + 2) = 3 * (qa + qb + 1) + 1 by omega,
          hE2 qa, hE2 qb, hE1 (qa + qb + 1) (by omega)]
      rw [show qa + qb + 1 - 1 = qa + qb by omega, pow_add]; ring_nf; omega
  -- Additivity of E
  have hE_add1 : ∀ x : ℕ, 1 ≤ x → E x + 1 ≤ E (x + 1) := by
    intro x hx
    by_cases hx1 : x = 1
    · subst hx1; decide
    · set q := x / 3
      have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hr with h0 | h1 | h2
      · have hx' : x = 3 * q := by omega
        have hq : 1 ≤ q := by omega
        rw [hx', hE0 q hq, hE1 q hq]
        have hp : 3 ^ q = 3 * 3 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
        have hpos : 1 ≤ 3 ^ (q - 1) := Nat.one_le_pow _ _ (by decide)
        omega
      · have hx' : x = 3 * q + 1 := by omega
        have hq : 1 ≤ q := by omega
        rw [hx', show 3 * q + 1 + 1 = 3 * q + 2 by omega, hE1 q hq, hE2 q]
        have hp : 3 ^ q = 3 * 3 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
        have hpos : 1 ≤ 3 ^ (q - 1) := Nat.one_le_pow _ _ (by decide)
        omega
      · have hx' : x = 3 * q + 2 := by omega
        rw [hx', show 3 * q + 2 + 1 = 3 * (q + 1) by omega, hE2 q, hE0 (q + 1) (by omega), pow_succ']
        have hpos : 1 ≤ 3 ^ q := Nat.one_le_pow _ _ (by decide)
        omega
  have hE_ge2 : ∀ x : ℕ, 2 ≤ x → 2 ≤ E x := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x hx ih => have := hE_add1 x (by omega); omega
  have hE_add : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → E a + E b ≤ E (a + b) := by
    intro a b ha hb
    by_cases ha1 : a = 1
    · subst ha1; rw [hE_one, add_comm 1 (E b), add_comm 1 b]; exact hE_add1 b hb
    by_cases hb1 : b = 1
    · subst hb1; rw [hE_one]; exact hE_add1 a ha
    have h1 := hE_ge2 a (by omega)
    have h2 := hE_ge2 b (by omega)
    have hm := hE_mul a b ha hb
    nlinarith
  -- Selfridge-Guy upper bound: Reachable m k → m ≤ E k
  have hE_reach : ∀ {m k : ℕ}, Reachable m k → m ≤ E k := by
    intro m k hr
    induction hr with
    | one => decide
    | @add x y a b hx hy ihx ihy =>
      obtain ⟨_, a', _, rfl⟩ := hx.dec
      obtain ⟨_, b', _, rfl⟩ := hy.dec
      exact (Nat.add_le_add ihx ihy).trans (hE_add _ _ (by omega) (by omega))
    | @mul x y a b hx hy ihx ihy =>
      obtain ⟨_, a', _, rfl⟩ := hx.dec
      obtain ⟨_, b', _, rfl⟩ := hy.dec
      exact (Nat.mul_le_mul ihx ihy).trans (hE_mul _ _ (by omega) (by omega))
  -- Global discrete convexity of E for all k ≥ 1
  have hE_slope : ∀ k : ℕ, 1 ≤ k → E (k + 1) + E (k + 1) ≤ E k + E (k + 2) := by
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1; decide
    by_cases hk2 : k = 2
    · subst hk2; decide
    set q := k / 3
    have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hr with h0 | h1 | h2
    · have hk' : k = 3 * q := by omega
      have hq : 1 ≤ q := by omega
      rw [hk', show 3 * q + 2 = 3 * q + 2 by rfl, hE0 q hq, hE1 q hq, hE2 q]
      have hp : 3 ^ q = 3 * 3 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    · have hk' : k = 3 * q + 1 := by omega
      have hq : 1 ≤ q := by omega
      rw [hk', show 3 * q + 1 + 1 = 3 * q + 2 by omega,
          show 3 * q + 1 + 2 = 3 * (q + 1) by omega,
          hE1 q hq, hE2 q, hE0 (q + 1) (by omega), pow_succ']
      have hp : 3 ^ q = 3 * 3 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    · have hk' : k = 3 * q + 2 := by omega
      have hq : 1 ≤ q := by omega
      rw [hk', show 3 * q + 2 + 1 = 3 * (q + 1) by omega,
          show 3 * q + 2 + 2 = 3 * (q + 1) + 1 by omega,
          hE2 q, hE0 (q + 1) (by omega), hE1 (q + 1) (by omega), pow_succ']
      simp only [Nat.add_sub_cancel]
      omega
  have hE_push : ∀ a b : ℕ, 1 ≤ a → a ≤ b → E (a + 1) + E b ≤ E a + E (b + 1) := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => omega
    | succ b h ih =>
      have hs := hE_slope b (by omega)
      rw [show b + 1 + 1 = b + 2 by omega]
      omega
  have hE_sum : ∀ c a b : ℕ, 1 ≤ c → c ≤ a → a ≤ b → E a + E b ≤ E c + E (a + b - c) := by
    intro c a b hc hca hab
    induction a, hca using Nat.le_induction generalizing b with
    | base => rw [Nat.add_sub_cancel_left]
    | succ a hca ih =>
      have hx := hE_push a b (by omega) (by omega)
      have hy := ih (b + 1) (by omega)
      rw [show a + 1 + b - c = a + (b + 1) - c by omega]
      omega
  have hE_pair : ∀ c a b : ℕ, 1 ≤ c → c ≤ a → c ≤ b → E a + E b ≤ E c + E (a + b - c) := by
    intro c a b hc ha hb
    rcases le_total a b with hle | hle
    · exact hE_sum c a b hc ha hle
    · rw [add_comm (E a), add_comm a]; exact hE_sum c b a hc hb hle
  -- Helper formulas for G3
  have hG3_0 : ∀ q : ℕ, G3 (3 * q) = 2 * 3 ^ (q - 1) + 2 := by
    intro q; dsimp only [G3]
    have h1 : (3 * q) % 3 = 0 := by omega
    have h2 : (3 * q) / 3 = q := by omega
    simp only [h1, h2, ↓reduceIte]
  have hG3_1 : ∀ q : ℕ, G3 (3 * q + 1) = 3 ^ q + 1 := by
    intro q; dsimp only [G3]
    have h1 : (3 * q + 1) % 3 ≠ 0 := by omega
    have h2 : (3 * q + 1) % 3 = 1 := by omega
    have h3 : (3 * q + 1) / 3 = q := by omega
    rw [if_neg h1, if_pos h2, h3]
  have hG3_2 : ∀ q : ℕ, G3 (3 * q + 2) = 4 * 3 ^ (q - 1) + 4 := by
    intro q; dsimp only [G3]
    have h1 : (3 * q + 2) % 3 ≠ 0 := by omega
    have h2 : (3 * q + 2) % 3 ≠ 1 := by omega
    have h3 : (3 * q + 2) / 3 = q := by omega
    rw [if_neg h1, if_neg h2, h3]
  -- For k ≥ 22, 2^(k/2) ≤ G3 k, so G k = G3 k
  have hG_pow2 : ∀ k : ℕ, 22 ≤ k → 2 ^ (k / 2) ≤ G3 k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hk27 : k ≤ 27
      · have hfin : ∀ j : Fin 28, 22 ≤ j.val → 2 ^ (j.val / 2) ≤ G3 j.val := by decide +kernel
        exact hfin ⟨k, by omega⟩ hk
      · have ih' := ih (k - 6) (by omega) (by omega)
        have h2 : 2 ^ (k / 2) = 8 * 2 ^ ((k - 6) / 2) := by
          rw [show k / 2 = 3 + (k - 6) / 2 by omega, pow_add]; norm_num
        have hstep : 8 * G3 (k - 6) ≤ G3 k := by
          set q := (k - 6) / 3
          have hq : 7 ≤ q := by omega
          have h3q : 729 ≤ 3 ^ (q - 1) := by
            calc 729 = 3 ^ 6 := by decide
              _ ≤ 3 ^ (q - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have hr : (k - 6) % 3 = 0 ∨ (k - 6) % 3 = 1 ∨ (k - 6) % 3 = 2 := by omega
          rcases hr with h0 | h1 | h2'
          · have hk6 : k - 6 = 3 * q := by omega
            have hke : k = 3 * (q + 2) := by omega
            rw [hk6, hke, hG3_0 q, hG3_0 (q + 2)]
            have hp : 3 ^ (q + 2 - 1) = 9 * 3 ^ (q - 1) := by
              rw [show q + 2 - 1 = 2 + (q - 1) by omega, pow_add]; norm_num
            rw [hp]; omega
          · have hk6 : k - 6 = 3 * q + 1 := by omega
            have hke : k = 3 * (q + 2) + 1 := by omega
            rw [hk6, hke, hG3_1 q, hG3_1 (q + 2)]
            have hp : 3 ^ (q + 2) = 9 * 3 ^ q := by
              rw [show q + 2 = 2 + q by omega, pow_add]; norm_num
            have h3q' : 729 ≤ 3 ^ q := h3q.trans (Nat.pow_le_pow_right (by decide) (by omega))
            rw [hp]; omega
          · have hk6 : k - 6 = 3 * q + 2 := by omega
            have hke : k = 3 * (q + 2) + 2 := by omega
            rw [hk6, hke, hG3_2 q, hG3_2 (q + 2)]
            have hp : 3 ^ (q + 2 - 1) = 9 * 3 ^ (q - 1) := by
              rw [show q + 2 - 1 = 2 + (q - 1) by omega, pow_add]; norm_num
            rw [hp]; omega
        rw [h2]; exact (Nat.mul_le_mul_left 8 ih').trans hstep
  have hG_eq_G3 : ∀ k : ℕ, 22 ≤ k → G k = G3 k := by
    intro k hk
    dsimp only [G]
    have hnot : ¬ k ≤ 6 := by omega
    simp only [hnot, ↓reduceIte]
    have hle : (if k % 2 = 0 then 2 ^ (k / 2) else 0) ≤ G3 k := by
      split_ifs
      · exact hG_pow2 k hk
      · exact Nat.zero_le _
    exact max_eq_right hle
  -- G3(a) * G3(b) ≤ G3(a + b) for all a, b ≥ 22
  have hG3_mul : ∀ a b : ℕ, 22 ≤ a → 22 ≤ b → G3 a * G3 b ≤ G3 (a + b) := by
    intro a b ha hb
    set qa := a / 3
    set qb := b / 3
    have hqa : 7 ≤ qa := by omega
    have hqb : 7 ≤ qb := by omega
    have h3a : 729 ≤ 3 ^ (qa - 1) :=
      (show (729 : ℕ) = 3 ^ 6 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have h3b : 729 ≤ 3 ^ (qb - 1) :=
      (show (729 : ℕ) = 3 ^ 6 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    set X := 3 ^ (qa - 1)
    set Y := 3 ^ (qb - 1)
    have h3qa : 3 ^ qa = 3 * X := by
      dsimp only [X]; rw [← pow_succ']; congr 1; omega
    have h3qb : 3 ^ qb = 3 * Y := by
      dsimp only [Y]; rw [← pow_succ']; congr 1; omega
    have hXY0 : 3 ^ (qa + qb - 1) = 3 * (X * Y) := by
      dsimp only [X, Y]; rw [← pow_add, ← pow_succ']; congr 1; omega
    have hXY1 : 3 ^ (qa + qb) = 9 * (X * Y) := by
      dsimp only [X, Y]; rw [← pow_add, show qa + qb = 2 + ((qa - 1) + (qb - 1)) by omega, pow_add]; norm_num
    have hXY2 : 3 ^ (qa + qb + 1) = 27 * (X * Y) := by
      dsimp only [X, Y]; rw [← pow_add, show qa + qb + 1 = 3 + ((qa - 1) + (qb - 1)) by omega, pow_add]; norm_num
    have hra : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hrb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hra with ha0 | ha1 | ha2 <;> rcases hrb with hb0 | hb1 | hb2
    · rw [show a = 3 * qa by omega, show b = 3 * qb by omega,
          show 3 * qa + 3 * qb = 3 * (qa + qb) by omega, hG3_0, hG3_0, hG3_0]
      change (2 * X + 2) * (2 * Y + 2) ≤ 2 * 3 ^ (qa + qb - 1) + 2
      rw [hXY0]; nlinarith
    · rw [show a = 3 * qa by omega, show b = 3 * qb + 1 by omega,
          show 3 * qa + (3 * qb + 1) = 3 * (qa + qb) + 1 by omega, hG3_0, hG3_1, hG3_1]
      change (2 * X + 2) * (3 ^ qb + 1) ≤ 3 ^ (qa + qb) + 1
      rw [h3qb, hXY1]; nlinarith
    · rw [show a = 3 * qa by omega, show b = 3 * qb + 2 by omega,
          show 3 * qa + (3 * qb + 2) = 3 * (qa + qb) + 2 by omega, hG3_0, hG3_2, hG3_2]
      change (2 * X + 2) * (4 * Y + 4) ≤ 4 * 3 ^ (qa + qb - 1) + 4
      rw [hXY0]; nlinarith
    · rw [show a = 3 * qa + 1 by omega, show b = 3 * qb by omega,
          show 3 * qa + 1 + 3 * qb = 3 * (qa + qb) + 1 by omega, hG3_1, hG3_0, hG3_1]
      change (3 ^ qa + 1) * (2 * Y + 2) ≤ 3 ^ (qa + qb) + 1
      rw [h3qa, hXY1]; nlinarith
    · rw [show a = 3 * qa + 1 by omega, show b = 3 * qb + 1 by omega,
          show 3 * qa + 1 + (3 * qb + 1) = 3 * (qa + qb) + 2 by omega, hG3_1, hG3_1, hG3_2]
      change (3 ^ qa + 1) * (3 ^ qb + 1) ≤ 4 * 3 ^ (qa + qb - 1) + 4
      rw [h3qa, h3qb, hXY0]; nlinarith
    · rw [show a = 3 * qa + 1 by omega, show b = 3 * qb + 2 by omega,
          show 3 * qa + 1 + (3 * qb + 2) = 3 * (qa + qb + 1) by omega, hG3_1, hG3_2, hG3_0]
      change (3 ^ qa + 1) * (4 * Y + 4) ≤ 2 * 3 ^ (qa + qb + 1 - 1) + 2
      rw [show qa + qb + 1 - 1 = qa + qb by omega, h3qa, hXY1]; nlinarith
    · rw [show a = 3 * qa + 2 by omega, show b = 3 * qb by omega,
          show 3 * qa + 2 + 3 * qb = 3 * (qa + qb) + 2 by omega, hG3_2, hG3_0, hG3_2]
      change (4 * X + 4) * (2 * Y + 2) ≤ 4 * 3 ^ (qa + qb - 1) + 4
      rw [hXY0]; nlinarith
    · rw [show a = 3 * qa + 2 by omega, show b = 3 * qb + 1 by omega,
          show 3 * qa + 2 + (3 * qb + 1) = 3 * (qa + qb + 1) by omega, hG3_2, hG3_1, hG3_0]
      change (4 * X + 4) * (3 ^ qb + 1) ≤ 2 * 3 ^ (qa + qb + 1 - 1) + 2
      rw [show qa + qb + 1 - 1 = qa + qb by omega, h3qb, hXY1]; nlinarith
    · rw [show a = 3 * qa + 2 by omega, show b = 3 * qb + 2 by omega,
          show 3 * qa + 2 + (3 * qb + 2) = 3 * (qa + qb + 1) + 1 by omega, hG3_2, hG3_2, hG3_1]
      change (4 * X + 4) * (4 * Y + 4) ≤ 3 ^ (qa + qb + 1) + 1
      rw [hXY2]; nlinarith
  -- Mixed case: a ≤ 21 and b ≥ 22
  have hG_mul_mixed : ∀ a b : ℕ, a ≤ 21 → 22 ≤ b → G a * G3 b ≤ G3 (a + b) := by
    let coeff : ℕ → ℕ := fun r => if r = 0 then 2 else if r = 1 then 3 else 4
    let rem : ℕ → ℕ := fun r => if r = 0 then 2 else if r = 1 then 1 else 4
    have hG3_lin : ∀ q r : ℕ, 1 ≤ q → r < 3 → G3 (3 * q + r) = coeff r * 3 ^ (q - 1) + rem r := by
      intro q r hq hr
      interval_cases r
      · simpa only [coeff, rem, add_zero, ↓reduceIte] using hG3_0 q
      · rw [hG3_1 q]
        simp only [coeff, rem, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        rw [← pow_succ', show q - 1 + 1 = q by omega]
      · simpa only [coeff, rem, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          using hG3_2 q
    have hcheck : ∀ a : Fin 22, ∀ r : Fin 3,
        G a.val * coeff r.val ≤ coeff ((a.val + r.val) % 3) * 3 ^ ((a.val + r.val) / 3) ∧
        G a.val * coeff r.val * 729 + G a.val * rem r.val ≤
          coeff ((a.val + r.val) % 3) * 3 ^ ((a.val + r.val) / 3) * 729 + rem ((a.val + r.val) % 3) := by
      decide +kernel
    intro a b ha hb
    set q := b / 3
    set r := b % 3
    have hq : 7 ≤ q := by omega
    have hr : r < 3 := by omega
    have hbe : b = 3 * q + r := by omega
    have h3q : 729 ≤ 3 ^ (q - 1) :=
      (show (729 : ℕ) = 3 ^ 6 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have ⟨hc1, hc2⟩ := hcheck ⟨a, by omega⟩ ⟨r, hr⟩
    dsimp only at hc1 hc2
    rw [hbe, hG3_lin q r (by omega) hr]
    rw [show a + (3 * q + r) = 3 * (q + (a + r) / 3) + (a + r) % 3 by omega,
        hG3_lin (q + (a + r) / 3) ((a + r) % 3) (by omega) (by omega)]
    have hpow : 3 ^ (q + (a + r) / 3 - 1) = 3 ^ ((a + r) / 3) * 3 ^ (q - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    set X := 3 ^ (q - 1)
    set A := G a * coeff r
    set B := coeff ((a + r) % 3) * 3 ^ ((a + r) / 3)
    have hmul_eq : coeff ((a + r) % 3) * (3 ^ ((a + r) / 3) * X) = B * X := by
      dsimp only [B]; ring
    rw [hmul_eq, Nat.mul_add, ← Nat.mul_assoc]
    change A * X + G a * rem r ≤ B * X + rem ((a + r) % 3)
    nlinarith
  -- Global multiplicativity of G for ALL a, b : ℕ
  have hG_mul : ∀ a b : ℕ, G a * G b ≤ G (a + b) := by
    intro a b
    by_cases ha : a ≤ 21 <;> by_cases hb : b ≤ 21
    · have hfin : ∀ i j : Fin 22, G i.val * G j.val ≤ G (i.val + j.val) := by decide +kernel
      exact hfin ⟨a, by omega⟩ ⟨b, by omega⟩
    · rw [hG_eq_G3 b (by omega), hG_eq_G3 (a + b) (by omega)]
      exact hG_mul_mixed a b ha (by omega)
    · rw [mul_comm, add_comm, hG_eq_G3 a (by omega), hG_eq_G3 (b + a) (by omega)]
      exact hG_mul_mixed b a hb (by omega)
    · rw [hG_eq_G3 a (by omega), hG_eq_G3 b (by omega), hG_eq_G3 (a + b) (by omega)]
      exact hG3_mul a b (by omega) (by omega)
  -- Global sumG for ALL k ≥ 1, t, u
  have hG_sum : ∀ {k t u : ℕ}, 1 ≤ k → ¬ 3 ∣ u → 3 ^ t * u ≤ 1 + E (k - 1) →
      3 * t ≤ k ∧ u ≤ G (k - 3 * t) := by
    intro k t u hk hu hle
    have hu1 : 1 ≤ u := by
      by_contra h
      have hu0 : u = 0 := by omega
      exact hu (hu0 ▸ dvd_zero 3)
    have h3t : 3 ^ t ≤ 1 + E (k - 1) :=
      (Nat.le_mul_of_pos_right _ (by omega : 0 < u)).trans hle
    have htk : 3 * t ≤ k := by
      by_contra hgt
      have hqt : k / 3 + 1 ≤ t := by omega
      have hpow : 3 ^ (k / 3 + 1) ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) hqt
      have hub : 1 + E (k - 1) < 3 ^ (k / 3 + 1) := by
        by_cases hk1 : k = 1
        · subst hk1; decide
        by_cases hk2 : k = 2
        · subst hk2; decide
        by_cases hk3 : k = 3
        · subst hk3; decide
        set q := k / 3
        have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hr with h0 | h1 | h2
        · have hk' : k - 1 = 3 * (q - 1) + 2 := by omega
          rw [hk', hE2 (q - 1)]
          have hp : 3 ^ (q + 1) = 9 * 3 ^ (q - 1) := by
            rw [show q + 1 = 2 + (q - 1) by omega, pow_add]; norm_num
          have hpos : 1 ≤ 3 ^ (q - 1) := Nat.one_le_pow _ _ (by decide)
          omega
        · have hk' : k - 1 = 3 * q := by omega
          have hq : 1 ≤ q := by omega
          rw [hk', hE0 q hq, pow_succ']
          have hpos : 1 ≤ 3 ^ q := Nat.one_le_pow _ _ (by decide)
          omega
        · have hk' : k - 1 = 3 * q + 1 := by omega
          have hq : 1 ≤ q := by omega
          rw [hk', hE1 q hq]
          have hp : 3 ^ (q + 1) = 9 * 3 ^ (q - 1) := by
            rw [show q + 1 = 2 + (q - 1) by omega, pow_add]; norm_num
          have hpos : 1 ≤ 3 ^ (q - 1) := Nat.one_le_pow _ _ (by decide)
          omega
      omega
    refine ⟨htk, ?_⟩
    set r := k - 3 * t
    have hkeq : k = 3 * t + r := by omega
    by_cases hr6 : r ≤ 6
    · by_cases ht0 : t = 0
      · subst ht0
        simp only [pow_zero, one_mul] at hle
        have hrk : r = k := by omega
        rw [hrk]
        have hk6 : k ≤ 6 := by omega
        interval_cases k
        · change u ≤ 1; norm_num [E] at hle; omega
        · change u ≤ 2; norm_num [E] at hle; omega
        · change u ≤ 2; norm_num [E] at hle; omega
        · change u ≤ 4; norm_num [E] at hle; omega
        · change u ≤ 5; norm_num [E] at hle; omega
        · change u ≤ 8; norm_num [E] at hle; omega
      · have ht1 : 1 ≤ t := by omega
        have h3tpos : 0 < 3 ^ t := by positivity
        have h3tge : 3 ≤ 3 ^ t :=
          (show (3 : ℕ) = 3 ^ 1 by decide) ▸ Nat.pow_le_pow_right (by decide) ht1
        have h3tm1 : 3 ^ t = 3 * 3 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
        interval_cases r
        · have hkm : k - 1 = 3 * (t - 1) + 2 := by omega
          rw [hkm, hE2 (t - 1)] at hle
          have h3p : 1 ≤ 3 ^ (t - 1) := Nat.one_le_pow _ _ (by decide)
          change u ≤ 1
          nlinarith
        · have hkm : k - 1 = 3 * t := by omega
          rw [hkm, hE0 t ht1] at hle
          change u ≤ 1; nlinarith
        · have hkm : k - 1 = 3 * t + 1 := by omega
          rw [hkm, hE1 t ht1] at hle
          change u ≤ 2; nlinarith
        · have hkm : k - 1 = 3 * t + 2 := by omega
          rw [hkm, hE2 t] at hle
          change u ≤ 2; nlinarith
        · have hkm : k - 1 = 3 * (t + 1) := by omega
          rw [hkm, hE0 (t + 1) (by omega), pow_succ'] at hle
          change u ≤ 4; nlinarith
        · have hkm : k - 1 = 3 * (t + 1) + 1 := by omega
          rw [hkm, hE1 (t + 1) (by omega), Nat.add_sub_cancel] at hle
          change u ≤ 5; nlinarith
        · have hkm : k - 1 = 3 * (t + 1) + 2 := by omega
          rw [hkm, hE2 (t + 1), pow_succ'] at hle
          change u ≤ 8; nlinarith
    · -- r ≥ 7: 1 + E(3t + r - 1) ≤ 3^t * G3(r) ≤ 3^t * G(r)
      have hG3_le_G : G3 r ≤ G r := by
        dsimp only [G]
        have hnot : ¬ r ≤ 6 := by omega
        simp only [hnot, ↓reduceIte]
        exact le_max_right _ _
      have h3tpos : 0 < 3 ^ t := by positivity
      have h3tge1 : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
      have hbound : 1 + E (k - 1) ≤ 3 ^ t * G3 r := by
        set q := r / 3
        have hq : 2 ≤ q := by omega
        have hrr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
        rcases hrr with h0 | h1 | h2
        · have hre : r = 3 * q := by omega
          have hkm : k - 1 = 3 * (t + q - 1) + 2 := by omega
          rw [hkm, hre, hE2 (t + q - 1), hG3_0 q]
          rw [show t + q - 1 = t + (q - 1) by omega, pow_add]; nlinarith
        · have hre : r = 3 * q + 1 := by omega
          have hkm : k - 1 = 3 * (t + q) := by omega
          rw [hkm, hre, hE0 (t + q) (by omega), hG3_1 q, pow_add]; nlinarith
        · have hre : r = 3 * q + 2 := by omega
          have hkm : k - 1 = 3 * (t + q) + 1 := by omega
          rw [hkm, hre, hE1 (t + q) (by omega), hG3_2 q]
          rw [show t + q - 1 = t + (q - 1) by omega, pow_add]; nlinarith
      have hmul : 3 ^ t * u ≤ 3 ^ t * G r := hle.trans (hbound.trans (Nat.mul_le_mul_left _ hG3_le_G))
      exact Nat.le_of_mul_le_mul_left hmul h3tpos
  -- Valuation helper and global gBound for ALL k : ℕ
  have hval_le : ∀ {i j x y : ℕ}, 3 ^ i * x = 3 ^ j * y → ¬ 3 ∣ x → j ≤ i := by
    intro i j x y he hx
    by_contra! h
    have hd : 3 ^ i * 3 ∣ 3 ^ i * x := by
      rw [he, ← pow_succ]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 h) y
    exact hx ((Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3 ^ i)).mp hd)
  have hG_reach : ∀ {m k t u : ℕ}, Reachable m k → m = 3 ^ t * u → ¬ 3 ∣ u →
      3 * t ≤ k ∧ u ≤ G (k - 3 * t) := by
    intro m k t u hr he hu
    induction hr generalizing t u with
    | one =>
      apply hG_sum (by omega) hu
      rw [← he]; decide
    | @add x y a b hx hy _ _ =>
      obtain ⟨_, a', _, rfl⟩ := hx.dec
      obtain ⟨_, b', _, rfl⟩ := hy.dec
      apply hG_sum (by omega) hu
      rw [← he]
      have h1 := hE_reach hx
      have h2 := hE_reach hy
      have hp := hE_pair 1 (a' + 1) (b' + 1) (by omega) (by omega) (by omega)
      rw [hE_one, show a' + 1 + (b' + 1) - 1 = a' + 1 + (b' + 1) - 1 by rfl] at hp
      omega
    | @mul x y a b hx hy ihx ihy =>
      obtain ⟨x', _, rfl, _⟩ := hx.dec
      obtain ⟨y', _, rfl, _⟩ := hy.dec
      have hfac : ∀ z : ℕ, 0 < z → ∃ s w : ℕ, z = 3 ^ s * w ∧ ¬ 3 ∣ w := by
        intro z
        induction z using Nat.strong_induction_on with
        | h z ih =>
          intro hz
          by_cases h3 : 3 ∣ z
          · obtain ⟨z', rfl⟩ := h3
            obtain ⟨s, w, hw, hnw⟩ := ih z' (by omega) (by omega)
            exact ⟨s + 1, w, by rw [hw, pow_succ']; ring, hnw⟩
          · exact ⟨0, z, by simp, h3⟩
      obtain ⟨sx, wx, hwx, hnwx⟩ := hfac (x' + 1) (by omega)
      obtain ⟨sy, wy, hwy, hnwy⟩ := hfac (y' + 1) (by omega)
      have hprod : 3 ^ t * u = 3 ^ (sx + sy) * (wx * wy) := by
        rw [← he, hwx, hwy, pow_add]; ring
      have hnprod : ¬ 3 ∣ wx * wy := fun h =>
        (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h |>.elim hnwx hnwy
      have ht1 : sx + sy ≤ t := hval_le hprod hu
      have ht2 : t ≤ sx + sy := hval_le hprod.symm hnprod
      have hteq : t = sx + sy := le_antisymm ht2 ht1
      have hueq : u = wx * wy := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ t)
        (by simpa [hteq] using hprod)
      obtain ⟨hax, hgx⟩ := ihx hwx hnwx
      obtain ⟨hby, hgy⟩ := ihy hwy hnwy
      refine ⟨by omega, ?_⟩
      rw [hueq, show a + b - 3 * t = (a - 3 * sx) + (b - 3 * sy) by omega]
      exact (Nat.mul_le_mul hgx hgy).trans (hG_mul _ _)
  -- Finite verification tables for 2 ≤ n ≤ 29 (checked instantly by decide +kernel)
  have h_ge2_table : ∀ n : Fin 30, 2 ≤ n.val → 2 + E (2 * n.val - 3) < 2 ^ n.val := by
    decide +kernel
  have h_a1_table : ∀ n : Fin 30, 2 ≤ n.val →
      ∃ t : Fin 5, 3 ^ t.val ∣ (2 ^ n.val - 1) ∧ ¬ 3 ∣ ((2 ^ n.val - 1) / 3 ^ t.val) ∧
        (3 * t.val ≤ 2 * n.val - 2 → G (2 * n.val - 2 - 3 * t.val) < (2 ^ n.val - 1) / 3 ^ t.val) := by
    decide +kernel
  -- Main strong induction for 1 ≤ n ≤ 29
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hn29 k hk hr
    by_cases hn1 : n = 1
    · subst hn1
      have hle := hE_reach hr
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · exact not_reachable_zero_snd 2 hr
      · dsimp only [E] at hle; norm_num at hle
    have h2n : 2 ≤ 2 ^ n :=
      (show (2 : ℕ) = 2 ^ 1 by decide) ▸ Nat.pow_le_pow_right (by decide) hn
    obtain ⟨m₁, hm₁, m₂, hm₂, a, _, b, _, hab, hra, hrb, hsum | hmul⟩ :=
      (reachable_iff_of_two_le (2 ^ n) k h2n).mp hr
    · -- Additive split 2^n = m₁ + m₂ with a + b = k ≤ 2*n - 1
      obtain ⟨_, a', _, haeq⟩ := hra.dec
      obtain ⟨_, b', _, hbeq⟩ := hrb.dec
      by_cases h2ab : 2 ≤ a ∧ 2 ≤ b
      · have h1 := hE_reach hra
        have h2 := hE_reach hrb
        have hp := hE_pair 2 a b (by omega) h2ab.1 h2ab.2
        have hE_mono : ∀ x y : ℕ, 1 ≤ x → x ≤ y → E x ≤ E y := by
          intro x y hx hxy
          induction y, hxy using Nat.le_induction with
          | base => exact le_rfl
          | succ m hm ihm => exact ihm.trans (by have := hE_add1 m (by omega); omega)
        have hmono : E (a + b - 2) ≤ E (2 * n - 3) := hE_mono _ _ (by omega) (by omega)
        have hlt : 2 + E (2 * n - 3) < 2 ^ n := h_ge2_table ⟨n, by omega⟩ (show 2 ≤ n by omega)
        rw [hE_two] at hp
        omega
      · -- One summand has cost 1, hence equals 1; the other equals 2^n - 1 with cost ≤ 2*n - 2
        have hmers : Reachable (2 ^ n - 1) (2 * n - 2) := by
          rcases (show a = 1 ∨ b = 1 by omega) with ha1 | hb1
          · have hm1 : m₁ ≤ 1 := by simpa only [ha1, hE_one] using hE_reach hra
            obtain ⟨_, _, hm1pos, _⟩ := hra.dec
            have hm2eq : m₂ = 2 ^ n - 1 := by omega
            exact (hm2eq ▸ hrb).le (by omega)
          · have hm2 : m₂ ≤ 1 := by simpa only [hb1, hE_one] using hE_reach hrb
            obtain ⟨_, _, hm2pos, _⟩ := hrb.dec
            have hm1eq : m₁ = 2 ^ n - 1 := by omega
            exact (hm1eq ▸ hra).le (by omega)
        have ha1_row := h_a1_table ⟨n, by omega⟩ (show 2 ≤ n by omega)
        dsimp only at ha1_row
        obtain ⟨t, hdvd, hndvd, hgt⟩ := ha1_row
        have hfac_eq : 2 ^ n - 1 = 3 ^ t.val * ((2 ^ n - 1) / 3 ^ t.val) :=
          (Nat.mul_div_cancel' hdvd).symm
        obtain ⟨htle, hgle⟩ := hG_reach hmers hfac_eq hndvd
        exact absurd hgle (not_le_of_gt (hgt htle))
    · -- Multiplicative split 2^n = m₁ * m₂
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ hmul)
      have hm2eq : m₂ = 2 ^ (n - i) := by
        apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i)
        rw [hmul, ← pow_add]; congr 1; omega
      have hilt : i < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hm₁
      have hipos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0; simp at hm2eq; omega
      have ha_lb : 2 * i ≤ a := by
        by_contra! h
        exact ih i hilt hipos (by omega) a h hra
      have hb_lb : 2 * (n - i) ≤ b := by
        by_contra! h
        exact ih (n - i) (by omega) (by omega) (by omega) b h (hm2eq ▸ hrb)
      omega

private lemma repeat_reach {v a : ℕ} (h : Reachable v a) {q : ℕ} (hq : 0 < q) :
    Reachable (v ^ q) (a * q) := by
  induction q with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => simpa using h
    | succ t =>
      simpa only [pow_succ, Nat.mul_succ] using (ih (by omega)).mul h

/-- Subadditive amplification: a single saved one at exponent `n` saves at least `m / n` ones
at every exponent `m ≥ n`. -/
theorem amplify_saving {n a : ℕ} (hn : 0 < n) (h : Reachable (2 ^ n) a) (hs : a < 2 * n)
    (m : ℕ) (hm : n ≤ m) :
    ∃ c : ℕ, Reachable (2 ^ m) c ∧ c + m / n ≤ 2 * m := by
  let q := m / n
  let r := m % n
  have hq : 0 < q := Nat.div_pos hm hn
  have hdiv : n * q + r = m := by simpa [q, r, Nat.add_comm] using Nat.mod_add_div m n
  have hrep : Reachable (2 ^ (n * q)) (a * q) := by
    simpa only [pow_mul] using repeat_reach h hq
  have hbound : a * q + q ≤ 2 * (n * q) := by
    have := Nat.mul_le_mul_right q (show a + 1 ≤ 2 * n by omega)
    simpa only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] using this
  by_cases hr : r = 0
  · have heq : n * q = m := by omega
    exact ⟨a * q, heq ▸ hrep, by change a * q + q ≤ 2 * m; omega⟩
  · have htail : Reachable (2 ^ r) (2 * r) := Reachable.pow 2 r (by decide) (by omega)
    have hboth := hrep.mul htail
    rw [← pow_add, hdiv] at hboth
    exact ⟨a * q + 2 * r, hboth, by change a * q + 2 * r + q ≤ 2 * m; omega⟩

private lemma sq_le_two_pow (t : ℕ) (ht : 4 ≤ t) : t ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    have hlin : (t + 1) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
    exact hlin.trans (by omega)

/-- Pure `ℕ` logarithmic growth bound: `(Nat.log 2 m)^2 ≤ m` for every `m ≥ 16`. -/
theorem log_sq_le (m : ℕ) (hm : 16 ≤ m) : (Nat.log 2 m) ^ 2 ≤ m := by
  have h4 : 4 ≤ Nat.log 2 m := by
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by simpa using hm)
  exact (sq_le_two_pow (Nat.log 2 m) h4).trans (Nat.pow_log_le_self 2 (by omega))

/-- Universal logarithmic-overhead Mersenne upper bound: every `2^m - 1` (`m ≥ 1`) is
reachable using at most `2 * m + 2 * Nat.log 2 m` ones. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ b : ℕ, Reachable (2 ^ m - 1) b ∧ b ≤ 2 * m + 2 * Nat.log 2 m

/-- Single-sequence asymptotic Mersenne lower bound: for every linear tolerance `1 / C`,
some exponent `m ≥ C` satisfies `(2 * C - 1) * m ≤ C * b` for every representation
`Reachable (2^m - 1) b`. -/
def H2 : Prop :=
  ∀ C : ℕ, 0 < C → ∃ m : ℕ, C ≤ m ∧
    ∀ b : ℕ, Reachable (2 ^ m - 1) b → (2 * C - 1) * m ≤ C * b

theorem main : H1 → H2 → type_of% @Mathoverflow75792.complexity_two_pow := by
  intro h1 h2 n hn
  refine Reachable.complexity_eq (Reachable.pow 2 n (by decide) hn) ?_
  intro a ha hreach
  by_cases hn29 : n ≤ 29
  · exact complexity_two_pow_le_29 n hn hn29 a ha hreach
  have hn30 : 30 ≤ n := by omega
  let C : ℕ := 128 * n ^ 2
  have hCpos : 0 < C := by dsimp only [C]; positivity
  obtain ⟨m, hmC, hm_lb⟩ := h2 C hCpos
  have hm128 : 128 * n ^ 2 ≤ m := hmC
  have hm16 : 16 ≤ m := by nlinarith
  let k : ℕ := m / 2
  have hk_ge_n : n ≤ k := by
    have h2nm : 2 * n ≤ m := by nlinarith
    dsimp only [k]; omega
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨c, hc, hcsave⟩ := amplify_saving hn hreach ha k hk_ge_n
  obtain ⟨d, hd, hdbnd⟩ := h1 k hk_pos
  have h2k_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have heven_id : (2 ^ k - 1) * (2 ^ k + 1) = 2 ^ (2 * k) - 1 := by
    have hsq : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
    have hmul : (2 ^ k - 1) * (2 ^ k + 1) + 1 = 2 ^ k * 2 ^ k := by
      have h1' : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel h2k_ge1
      zify [h2k_ge1] at h1' ⊢
      ring
    omega
  have heven_reach : Reachable (2 ^ (2 * k) - 1) (d + (c + 1)) :=
    heven_id ▸ hd.mul (hc.add .one)
  have hlog_le : Nat.log 2 k ≤ Nat.log 2 m := Nat.log_mono_right (by dsimp only [k]; omega)
  have hmers_bound : ∃ b : ℕ, Reachable (2 ^ m - 1) b ∧ b + k / n ≤ 2 * m + 2 * Nat.log 2 m + 2 := by
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · have hmeq : m = 2 * k := by dsimp only [k]; omega
      refine ⟨d + (c + 1), hmeq ▸ heven_reach, ?_⟩
      omega
    · have hmeq : m = 2 * k + 1 := by dsimp only [k]; omega
      have hodd_id : 2 * (2 ^ (2 * k) - 1) + 1 = 2 ^ (2 * k + 1) - 1 := by
        have h22k : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ']
        omega
      have hodd_reach : Reachable (2 ^ (2 * k + 1) - 1) (2 + (d + (c + 1)) + 1) :=
        hodd_id ▸ ((Reachable.add .one .one).mul heven_reach).add .one
      refine ⟨2 + (d + (c + 1)) + 1, hmeq ▸ hodd_reach, ?_⟩
      omega
  obtain ⟨b, hb_reach, hb_ub⟩ := hmers_bound
  have hlb := hm_lb b hb_reach
  -- From (2*C - 1)*m ≤ C*b we get 2*C*m ≤ C*b + m
  have hlb' : 2 * C * m ≤ C * b + m := by
    have hsub : (2 * C - 1) * m + m = 2 * C * m := by
      have : 1 ≤ 2 * C := by omega
      zify [this]
      ring
    omega
  -- Logarithmic term bound: 8 * n * Nat.log 2 m < m
  have hlog_lt : 8 * n * Nat.log 2 m < m := by
    have h1' : (Nat.log 2 m) ^ 2 ≤ m := log_sq_le m hm16
    have h2' : (8 * n) ^ 2 < m := by nlinarith
    have hsq : (8 * n * Nat.log 2 m) ^ 2 < m ^ 2 := by
      calc (8 * n * Nat.log 2 m) ^ 2
          = (8 * n) ^ 2 * (Nat.log 2 m) ^ 2 := by ring
        _ ≤ (8 * n) ^ 2 * m := Nat.mul_le_mul_left _ h1'
        _ < m * m := Nat.mul_lt_mul_of_pos_right h2' (by omega)
        _ = m ^ 2 := by ring
    nlinarith
  -- Lower bound on 2 * n * (k / n): m ≤ 2 * n * (k / n) + 2 * n
  have hkn_lb : m ≤ 2 * n * (k / n) + 2 * n := by
    have hkm : m ≤ 2 * k + 1 := by dsimp only [k]; omega
    have hkn : k < n * (k / n) + n := by
      have hdm := Nat.div_add_mod k n
      have hmod := Nat.mod_lt k hn
      omega
    have hassoc : 2 * (n * (k / n)) = 2 * n * (k / n) := by ring
    omega
  -- Combine: C * (k / n) > C * (2 * Nat.log 2 m + 2) + m
  have hcontra : C * (2 * Nat.log 2 m + 2) + m < C * (k / n) := by
    have hmul_target : 2 * n * (C * (2 * Nat.log 2 m + 2) + m) < 2 * n * (C * (k / n)) := by
      have hrhs : C * m ≤ 2 * n * (C * (k / n)) + 2 * n * C := by
        have := Nat.mul_le_mul_left C hkn_lb
        linarith
      have hterm1 : 4 * (2 * n * (C * (2 * Nat.log 2 m))) < 2 * (C * m) := by
        have hstep : C * (8 * n * Nat.log 2 m) < C * m := Nat.mul_lt_mul_of_pos_left hlog_lt hCpos
        linarith
      have hterm2 : 4 * (6 * n * C) < C * m := by
        have h24 : 24 * n < m := by nlinarith
        have hstep : C * (24 * n) < C * m := Nat.mul_lt_mul_of_pos_left h24 hCpos
        linarith
      have hterm3 : 4 * (2 * n * m) < C * m := by
        have h8 : 8 * n < C := by dsimp only [C]; nlinarith
        have hstep : (8 * n) * m < C * m := Nat.mul_lt_mul_of_pos_right h8 (by omega)
        linarith
      linarith
    exact Nat.lt_of_mul_lt_mul_left hmul_target
  have hcb : C * b + C * (k / n) ≤ 2 * C * m + C * (2 * Nat.log 2 m + 2) := by
    have := Nat.mul_le_mul_left C hb_ub
    linarith
  linarith

end OMA.R_Mathoverflow75792_complexity_two_pow_R3
