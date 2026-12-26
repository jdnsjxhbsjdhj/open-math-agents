import OMAReductions.R_mse_1803721_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Structural reduction of `mse-1803721.R1.H2` via the least prime factor `p ≥ 5` of `n`.
Writing `n = m * p ^ e` with `p ∤ m`, minimality of `p` forces `gcd m (p - 1) ∣ 3`,
which excludes the entire Teichmuller-cube-root family `6 ^ m ≡ 1 [MOD p]`.
Modular certificates then exclude every prime `128 ≤ p < 2048` unconditionally
and every non-Teichmuller prime `2048 ≤ p < 4298`, crossing the first Teichmuller prime `4297`.
-/

namespace OMA.R_mse_1803721_R1_H2_R2

/-- Structural extraction of the least prime factor `p ≥ 5` of a solution, its cofactor `m`,
coprimality `gcd m (p - 1) ∣ 3`, Teichmuller-cube-root exclusion `¬ (6 ^ m ≡ 1 [MOD p])`,
existence of a strictly larger prime factor `q > p` dividing `m`, and prime-power collapse. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ 9 ∣ n → ¬ IsPrimePow n →
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < 128 → ¬ p ∣ n) →
  n ^ 2 ∣ 3 ^ n + 2 ^ n + 1 →
  ∃ p m : ℕ,
    p.Prime ∧ 128 ≤ p ∧ p ∣ n ∧
    (∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → p ≤ q) ∧
    Odd m ∧ ¬ 9 ∣ m ∧ 4 < m ∧ ¬ p ∣ m ∧ m ∣ n ∧
    Nat.gcd m (p - 1) ∣ 3 ∧
    p ∣ 3 ^ m + 2 ^ m + 1 ∧
    p ^ 2 ∣ 3 ^ (p * m) + 2 ^ (p * m) + 1 ∧
    ¬ (6 ^ m ≡ 1 [MOD p]) ∧
    (∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ m) ∧
    (∀ r k e : ℕ, r.Prime → 5 ≤ r → n = k * r ^ (e + 1) →
      r ∣ 3 ^ k + 2 ^ k + 1 ∧ r ^ 2 ∣ 3 ^ (r * k) + 2 ^ (r * k) + 1)

/-- No prime `128 ≤ p < 2048` satisfies `p ^ 2 ∣ 3 ^ (p * m) + 2 ^ (p * m) + 1` for odd `m`. -/
def H2 : Prop := ∀ p m : ℕ, p.Prime → 128 ≤ p → p < 2048 → Odd m →
  ¬ p ^ 2 ∣ 3 ^ (p * m) + 2 ^ (p * m) + 1

/-- No non-Teichmuller prime `2048 ≤ p < 4298` satisfies the squared congruence for odd `m`,
crossing the first Teichmuller-cube-root prime `p = 4297`. -/
def H3 : Prop := ∀ p m : ℕ, p.Prime → 2048 ≤ p → p < 4298 → Odd m →
  p ∣ 3 ^ m + 2 ^ m + 1 → ¬ (6 ^ m ≡ 1 [MOD p]) →
  ¬ p ^ 2 ∣ 3 ^ (p * m) + 2 ^ (p * m) + 1

/-- Remaining open case: least prime factor `p ≥ 4298` with cofactor `m`, `gcd m (p - 1) ∣ 3`,
non-Teichmuller condition `¬ (6 ^ m ≡ 1 [MOD p])`, and a strictly larger prime factor `q > p`. -/
def H4 : Prop := ∀ n p m : ℕ,
  1 < n → Odd n → ¬ 9 ∣ n → ¬ IsPrimePow n →
  p.Prime → 4298 ≤ p → p ∣ n →
  (∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → p ≤ q) →
  Odd m → ¬ 9 ∣ m → 4 < m → ¬ p ∣ m → m ∣ n →
  Nat.gcd m (p - 1) ∣ 3 →
  p ∣ 3 ^ m + 2 ^ m + 1 →
  p ^ 2 ∣ 3 ^ (p * m) + 2 ^ (p * m) + 1 →
  ¬ (6 ^ m ≡ 1 [MOD p]) →
  (∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ m) →
  (∀ r k e : ℕ, r.Prime → 5 ≤ r → n = k * r ^ (e + 1) →
    r ∣ 3 ^ k + 2 ^ k + 1 ∧ r ^ 2 ∣ 3 ^ (r * k) + 2 ^ (r * k) + 1) →
  ¬ n ^ 2 ∣ 3 ^ n + 2 ^ n + 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_1803721_R1.H2 := by
  intro h1 h2 h3 h4 n hn ho h9 hpow hsmall hd
  obtain ⟨p, m, hp, hp128, hpn, hpmin, hmo, hm9, hm4, hpm, hmn, hgcd, hdiv1, hdiv2, h6, hq, hall⟩ :=
    h1 n hn ho h9 hpow hsmall hd
  have hp2048 : 2048 ≤ p := by
    by_contra hlt
    exact h2 p m hp hp128 (by omega) hmo hdiv2
  have hp4298 : 4298 ≤ p := by
    by_contra hlt
    exact h3 p m hp hp2048 (by omega) hmo hdiv1 h6 hdiv2
  exact h4 n p m hn ho h9 hpow hp hp4298 hpn hpmin hmo hm9 hm4 hpm hmn hgcd hdiv1 hdiv2 h6 hq hall hd

end OMA.R_mse_1803721_R1_H2_R2
