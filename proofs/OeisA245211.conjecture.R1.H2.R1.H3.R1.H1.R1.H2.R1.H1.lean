import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1: `m = r^a s^b` with two distinct primes, not squarefree,
`gcd(m, F m) = 1` (no prime of `m` divides `F` of the other prime power), every prime of `m` above `4K`, `p ≠ q`
primes above `2τ(m)` (`K = 4τ(m) + 1 = 4(a+1)(b+1) + 1`, `F(x) = ∑_{d ∣ x} d τ(d)`): no fixed point.

Proof. `F m = F(r^a) F(s^b)` is coprime to `m`, so it divides `K p q`; both factors exceed `K`, so (as in the
three-factor argument) one is `w₁ p`, the other `w₂ q`, with `w₁ w₂ ∣ K`. Cancelling `p q`,
`X Y = K r^a s^b` for `X = 2F(r^a) + w₁ = w₁(2p+1)`, `Y = 2F(s^b) + w₂`. Write `u = r^a`, `v = s^b`,
`X = 2(a+1)u + f`, `Y = 2(b+1)v + g` (`f = 2F(r^(a-1)) + w₁`); then `u v = 2(a+1) u g + 2(b+1) v f + f g`.
* `a, b ≥ 2`: `(r-1) F(r^(a-1)) ≤ a u` and `r > 4K` give `6(b+1) f ≤ u`, `6(a+1) g ≤ v`, so the right side is below `u v`.
* `a = 1` (then `b ≥ 2`): `X ≡ 2 + w₁ (mod r)` with `0 < 2 + w₁ < r`, so `r ∤ X`, `r ∣ Y`; likewise `s^b ∣ X`; so
  `X = x v`, `Y = y r`, `x y = K`, and `v = 8 F(s^(b-1)) + 4 w₂ + y (2 + w₁) ≤ v/4 + K² + 6K`, against `v ≥ s² > 16K²`.
  `b = 1` is symmetric.
None of the other hypotheses of the leaf is needed.
-/

namespace A245211OmegaTwoBig

open OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1

/-- Two numbers above `K`, both divisible by `ℓ`, whose product divides `K ℓ o`. -/
theorem two_same (K l o X Y : ℕ) (hl : l.Prime) (ho : o.Prime) (hlo : l ≠ o) (hK : Odd K)
    (hKl : K < 2 * l) (hX : K < X) (hY : K < Y) (hlX : l ∣ X) (hlY : l ∣ Y)
    (hdvd : X * Y ∣ K * (l * o)) : False := by
  obtain ⟨x, rfl⟩ := hlX
  obtain ⟨y, rfl⟩ := hlY
  have h1 : l * (x * y) ∣ K * o := by
    have e1 : l * x * (l * y) = l * (l * (x * y)) := by ring
    have e2 : K * (l * o) = l * (K * o) := by ring
    rw [e1, e2] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left hl.pos hdvd
  have hlK : l ∣ K := by
    have : l ∣ K * o := (Dvd.intro _ rfl).trans h1
    rcases (Nat.Prime.dvd_mul hl).mp this with h | h
    · exact h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hl ho).mp h) hlo
  obtain ⟨c, hc⟩ := hlK
  have hl2 := hl.two_le
  have hc1 : c = 1 := by
    rcases c with _ | _ | c
    · subst hc; rw [mul_zero] at hK; exact absurd hK (by decide)
    · rfl
    · exfalso; rw [hc] at hKl; nlinarith
  subst hc1
  rw [mul_one] at hc
  subst hc
  have h2 : x * y ∣ o := Nat.dvd_of_mul_dvd_mul_left hl.pos h1
  have hx : 1 < x := by
    by_contra h; push Not at h; interval_cases x <;> omega
  have hy : 1 < y := by
    by_contra h; push Not at h; interval_cases y <;> omega
  rcases (Nat.dvd_prime ho).mp h2 with h | h
  · have : 1 < x * y := Nat.one_lt_mul_iff.mpr ⟨by omega, by omega, Or.inl hx⟩
    omega
  · exact Nat.not_prime_mul (by omega) (by omega) (h ▸ ho)

lemma F_split (m r : ℕ) (hr : r.Prime) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, d * d.divisors.card) =
      (∑ d ∈ (r ^ m.factorization r).divisors, d * d.divisors.card) *
        (∑ d ∈ (m / r ^ m.factorization r).divisors, d * d.divisors.card) := by
  have hcop : (r ^ m.factorization r).Coprime (m / r ^ m.factorization r) :=
    (Nat.coprime_ordCompl hr hm).pow_left _
  have h := full_mul hcop
  rwa [Nat.mul_div_cancel' (Nat.ordProj_dvd m r)] at h

lemma F_pp_not_dvd (r e : ℕ) (hr : r.Prime) :
    ¬ r ∣ ∑ d ∈ (r ^ e).divisors, d * d.divisors.card := by
  rw [full_prime_pow hr]
  obtain ⟨M, hM⟩ := sum_mod_r r e
  rw [hM]
  intro h
  have h1 : r ∣ 1 := (Nat.dvd_add_right (dvd_mul_right r M)).mp h
  exact hr.one_lt.ne' (Nat.dvd_one.mp h1)

/-- `E = A - (a+1) u` (with `A = F(r^a)`, `u = r^a`) satisfies `0 ≤ E` and `(r-1) E ≤ a u`. -/
lemma E_bounds (r a u A : ℤ) (hr : 2 ≤ r) (ha : 1 ≤ a) (hu : 1 ≤ u)
    (hA : (r - 1) ^ 2 * A = (a + 1) * r ^ 2 * u - (a + 2) * r * u + 1) :
    0 ≤ A - (a + 1) * u ∧ (r - 1) * (A - (a + 1) * u) ≤ a * u := by
  have key : (r - 1) ^ 2 * (A - (a + 1) * u) = a * (r - 1) * u - u + 1 := by linear_combination hA
  have hr1 : 0 < r - 1 := by linarith
  constructor
  · by_contra h
    push Not at h
    have h1 : (r - 1) ^ 2 * (A - (a + 1) * u) < 0 := mul_neg_of_pos_of_neg (by positivity) h
    have h2 : 0 ≤ a * (r - 1) * u - u := by
      have : 1 ≤ a * (r - 1) := by nlinarith
      nlinarith
    linarith
  · have e : (r - 1) * ((r - 1) * (A - (a + 1) * u) - a * u) = 1 - u := by linear_combination key
    by_contra h
    push Not at h
    have : 0 < (r - 1) * ((r - 1) * (A - (a + 1) * u) - a * u) := mul_pos hr1 (by linarith)
    linarith

/-- `16 (b+1) E ≤ u` once `16 (a+1)(b+1) ≤ r - 1`. -/
lemma E_small (r a b u E : ℤ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hu : 0 ≤ u) (hE : 0 ≤ E)
    (hEr : (r - 1) * E ≤ a * u) (hr : 16 * (a + 1) * (b + 1) ≤ r - 1) :
    16 * (b + 1) * E ≤ u := by
  have hr1 : 0 < r - 1 := by nlinarith
  have h1 : (r - 1) * (16 * (b + 1) * E) ≤ 16 * (b + 1) * (a * u) := by
    have : (r - 1) * (16 * (b + 1) * E) = 16 * (b + 1) * ((r - 1) * E) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hEr (by positivity)
  have h2 : 16 * (b + 1) * (a * u) ≤ (r - 1) * u := by
    have : 16 * (b + 1) * (a * u) ≤ 16 * (a + 1) * (b + 1) * u := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_right hr hu)
  exact le_of_mul_le_mul_left (h1.trans h2) hr1

/-- Both exponents at least `2`: `(K-1) u v < (2A + w₁)(2B + w₂) < K u v`. -/
theorem big_case (r s a b u v A B w1 w2 K : ℤ) (hK : K = 4 * (a + 1) * (b + 1) + 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw1K : w1 ≤ K) (hw2K : w2 ≤ K)
    (hrK : 4 * K < r) (hsK : 4 * K < s) (hu2 : r ^ 2 ≤ u) (hv2 : s ^ 2 ≤ v)
    (hA : (r - 1) ^ 2 * A = (a + 1) * r ^ 2 * u - (a + 2) * r * u + 1)
    (hB : (s - 1) ^ 2 * B = (b + 1) * s ^ 2 * v - (b + 2) * s * v + 1)
    (heq : (2 * A + w1) * (2 * B + w2) = K * u * v) : False := by
  have hab0 : 0 ≤ (a + 1) * (b + 1) := mul_nonneg (by linarith) (by linarith)
  have hab4 : 2 * 2 ≤ (a + 1) * (b + 1) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hr2 : 2 ≤ r := by linarith
  have hs2 : 2 ≤ s := by linarith
  have hr4 : (2 : ℤ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr2 2
  have hs4 : (2 : ℤ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs2 2
  have hu1 : 1 ≤ u := by linarith
  have hv1 : 1 ≤ v := by linarith
  obtain ⟨hEA0, hEA⟩ := E_bounds r a u A hr2 ha hu1 hA
  obtain ⟨hEB0, hEB⟩ := E_bounds s b v B hs2 hb hv1 hB
  have hr16 : 16 * (a + 1) * (b + 1) ≤ r - 1 := by rw [hK] at hrK; linarith
  have hs16 : 16 * (b + 1) * (a + 1) ≤ s - 1 := by rw [hK] at hsK; linarith
  have h16a : 16 * (b + 1) * (A - (a + 1) * u) ≤ u :=
    E_small r a b u _ (by linarith) (by linarith) (by linarith) hEA0 hEA hr16
  have h16b : 16 * (a + 1) * (B - (b + 1) * v) ≤ v :=
    E_small s b a v _ (by linarith) (by linarith) (by linarith) hEB0 hEB hs16
  have hK2b : 2 * (b + 1) ≤ K := by
    have := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ a + 1 by linarith) (show (0 : ℤ) ≤ b + 1 by linarith)
    rw [hK]; linarith
  have hK2a : 2 * (a + 1) ≤ K := by
    have := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ b + 1 by linarith) (show (0 : ℤ) ≤ a + 1 by linarith)
    rw [hK]; linarith
  have hKK : ∀ t : ℤ, 4 * K < t → 16 * K * K < t ^ 2 := by
    intro t ht
    have h1 : (4 * K) * (4 * K) < t * t := mul_self_lt_mul_self (by linarith) ht
    have e1 : 16 * K * K = (4 * K) * (4 * K) := by ring
    have e2 : t ^ 2 = t * t := by ring
    rw [e1, e2]; exact h1
  have h32a : 32 * (b + 1) * w1 ≤ u := by
    have h1 : 32 * (b + 1) * w1 ≤ 32 * (b + 1) * K := mul_le_mul_of_nonneg_left hw1K (by linarith)
    have h2 : (2 * (b + 1)) * K ≤ K * K := mul_le_mul_of_nonneg_right hK2b (by linarith)
    have h3 := hKK r hrK
    linarith
  have h32b : 32 * (a + 1) * w2 ≤ v := by
    have h1 : 32 * (a + 1) * w2 ≤ 32 * (a + 1) * K := mul_le_mul_of_nonneg_left hw2K (by linarith)
    have h2 : (2 * (a + 1)) * K ≤ K * K := mul_le_mul_of_nonneg_right hK2a (by linarith)
    have h3 := hKK s hsK
    linarith
  set f := 2 * (A - (a + 1) * u) + w1 with hf
  set g := 2 * (B - (b + 1) * v) + w2 with hg
  have hf0 : 0 ≤ f := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hfu : 6 * (b + 1) * f ≤ u := by
    have : 32 * (6 * (b + 1) * f) = 24 * (16 * (b + 1) * (A - (a + 1) * u)) + 6 * (32 * (b + 1) * w1) := by
      rw [hf]; ring
    linarith
  have hgv : 6 * (a + 1) * g ≤ v := by
    have : 32 * (6 * (a + 1) * g) = 24 * (16 * (a + 1) * (B - (b + 1) * v)) + 6 * (32 * (a + 1) * w2) := by
      rw [hg]; ring
    linarith
  have hcore : u * v = 2 * (a + 1) * u * g + 2 * (b + 1) * v * f + f * g := by
    have e : (2 * A + w1) * (2 * B + w2) = (2 * (a + 1) * u + f) * (2 * (b + 1) * v + g) := by
      rw [hf, hg]; ring
    rw [e, hK] at heq
    linear_combination -heq
  have i1 : 2 * u * (6 * (a + 1) * g) ≤ 2 * u * v := mul_le_mul_of_nonneg_left hgv (by linarith)
  have i2 : 2 * v * (6 * (b + 1) * f) ≤ 2 * v * u := mul_le_mul_of_nonneg_left hfu (by linarith)
  have i3 : (6 * (b + 1) * f) * (6 * (a + 1) * g) ≤ u * v :=
    mul_le_mul hfu hgv (by positivity) (by linarith)
  have hfg : 0 ≤ f * g := mul_nonneg hf0 hg0
  have i4 : (36 * (2 * 2)) * (f * g) ≤ (36 * ((a + 1) * (b + 1))) * (f * g) :=
    mul_le_mul_of_nonneg_right (by linarith) hfg
  have huv : 0 < u * v := mul_pos (by linarith) (by linarith)
  have e3 : (6 * (b + 1) * f) * (6 * (a + 1) * g) = (36 * ((a + 1) * (b + 1))) * (f * g) := by ring
  linarith

/-- Exponent `1` at `r`: then `v = 8 E_s + 4 w₂ + y (2 + w₁)` with `y ∣ K`, too small for `v ≥ s² > 16 K²`. -/
theorem one_case (r s b B w1 w2 K : ℕ) (hK : K = 8 * b + 9) (hr : r.Prime) (hs : s.Prime) (hb : 2 ≤ b)
    (hw : w1 * w2 ∣ K) (hrK : 4 * K < r) (hsK : 4 * K < s)
    (hBm : ∃ M, B = s * M + 1)
    (hB : ((s : ℤ) - 1) ^ 2 * B = ((b : ℤ) + 1) * s ^ 2 * (s : ℤ) ^ b - ((b : ℤ) + 2) * s * (s : ℤ) ^ b + 1)
    (heq : (2 * (1 + 2 * r) + w1) * (2 * B + w2) = K * r * s ^ b) : False := by
  have hK0 : 0 < K := by omega
  have hw2 : 0 < w2 := by
    rcases Nat.eq_zero_or_pos w2 with h | h
    · rw [h, mul_zero, zero_dvd_iff] at hw; omega
    · exact h
  have hw1 : 0 < w1 := by
    rcases Nat.eq_zero_or_pos w1 with h | h
    · rw [h, zero_mul, zero_dvd_iff] at hw; omega
    · exact h
  have hw1K : w1 ≤ K := (Nat.le_mul_of_pos_right w1 hw2).trans (Nat.le_of_dvd hK0 hw)
  have hw2K : w2 ≤ K := (Nat.le_mul_of_pos_left w2 hw1).trans (Nat.le_of_dvd hK0 hw)
  obtain ⟨M, hM⟩ := hBm
  -- `r ∤ X`, so `r ∣ Y`
  have hrX : ¬ r ∣ 2 * (1 + 2 * r) + w1 := by
    intro h
    have e : 2 * (1 + 2 * r) + w1 = r * 4 + (2 + w1) := by ring
    rw [e] at h
    have h2 : r ∣ 2 + w1 := (Nat.dvd_add_right (dvd_mul_right r 4)).mp h
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hrY : r ∣ 2 * B + w2 := by
    have h1 : r ∣ (2 * (1 + 2 * r) + w1) * (2 * B + w2) := by rw [heq]; exact ⟨K * s ^ b, by ring⟩
    rcases (Nat.Prime.dvd_mul hr).mp h1 with h | h
    · exact absurd h hrX
    · exact h
  obtain ⟨y, hy⟩ := hrY
  -- `s ∤ Y`, so `s^b ∣ X`
  have hsY : ¬ s ∣ 2 * B + w2 := by
    intro h
    have e : 2 * B + w2 = s * (2 * M) + (2 + w2) := by rw [hM]; ring
    rw [e] at h
    have h2 : s ∣ 2 + w2 := (Nat.dvd_add_right (dvd_mul_right s _)).mp h
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hvX : s ^ b ∣ 2 * (1 + 2 * r) + w1 := by
    have hcop : Nat.Coprime (s ^ b) (2 * B + w2) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hs).mpr hsY)
    have h1 : s ^ b ∣ (2 * B + w2) * (2 * (1 + 2 * r) + w1) := by
      rw [mul_comm, heq]; exact ⟨K * r, by ring⟩
    exact hcop.dvd_of_dvd_mul_left h1
  obtain ⟨x, hx⟩ := hvX
  have hv0 : 0 < s ^ b := pow_pos hs.pos b
  have hxy : x * y = K := by
    have h1 : (r * s ^ b) * (x * y) = (r * s ^ b) * K := by
      have e : (2 * (1 + 2 * r) + w1) * (2 * B + w2) = (r * s ^ b) * (x * y) := by rw [hx, hy]; ring
      rw [← e, heq]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hr.pos hv0) h1
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h, zero_mul] at hxy; omega
    · exact h
  have hyK : y ≤ K := (Nat.le_mul_of_pos_left y hx0).trans hxy.le
  -- `K s^b = 4 Y + y (2 + w₁)`
  have hmain : K * s ^ b = 4 * (2 * B + w2) + y * (2 + w1) := by
    have h2 : y * (2 * (1 + 2 * r) + w1) = 4 * (r * y) + y * (2 + w1) := by ring
    have h3 : y * (s ^ b * x) = K * s ^ b := by rw [← hxy]; ring
    rw [hx, ← hy] at h2
    linarith
  -- integer form
  have hs2 : 2 ≤ s := hs.two_le
  set v : ℤ := ((s : ℤ)) ^ b with hvdef
  have hvZ : ((s ^ b : ℕ) : ℤ) = v := by rw [hvdef]; push_cast; rfl
  have hv2 : (s : ℤ) ^ 2 ≤ v := pow_le_pow_right₀ (by exact_mod_cast hs.one_lt.le) hb
  obtain ⟨hE0, hE⟩ := E_bounds (s : ℤ) (b : ℤ) v (B : ℤ) (by exact_mod_cast hs2)
    (by exact_mod_cast (by omega : 1 ≤ b)) (by rw [← hvZ]; exact_mod_cast hv0) hB
  have hs1 : (32 : ℤ) * b ≤ (s : ℤ) - 1 := by
    have h' : ((32 * b + 1 : ℕ) : ℤ) ≤ (s : ℤ) := by exact_mod_cast (by omega : 32 * b + 1 ≤ s)
    push_cast at h'; linarith
  have hv0' : (0 : ℤ) ≤ v := by rw [← hvZ]; positivity
  have h32 : 32 * ((B : ℤ) - ((b : ℤ) + 1) * v) ≤ v := by
    have hr1 : (0 : ℤ) < (s : ℤ) - 1 := by
      have : (2 : ℤ) ≤ s := by exact_mod_cast hs2
      linarith
    have h1 : ((s : ℤ) - 1) * (32 * ((B : ℤ) - ((b : ℤ) + 1) * v)) ≤ ((s : ℤ) - 1) * v := by
      have e : ((s : ℤ) - 1) * (32 * ((B : ℤ) - ((b : ℤ) + 1) * v)) =
          32 * (((s : ℤ) - 1) * ((B : ℤ) - ((b : ℤ) + 1) * v)) := by ring
      have h2 : (32 * (b : ℤ)) * v ≤ ((s : ℤ) - 1) * v := mul_le_mul_of_nonneg_right hs1 hv0'
      rw [e]; linarith
    exact le_of_mul_le_mul_left h1 hr1
  have hmainZ : (K : ℤ) * v = 4 * (2 * (B : ℤ) + w2) + y * (2 + w1) := by
    have : ((K * s ^ b : ℕ) : ℤ) = ((4 * (2 * B + w2) + y * (2 + w1) : ℕ) : ℤ) := by rw [hmain]
    push_cast at this
    rw [← hvZ]; push_cast; linarith
  have hKZ : (K : ℤ) = 8 * ((b : ℤ) + 1) + 1 := by rw [hK]; push_cast; ring
  have hyZ : (y : ℤ) ≤ K := by exact_mod_cast hyK
  have hw1Z : (w1 : ℤ) ≤ K := by exact_mod_cast hw1K
  have hw2Z : (w2 : ℤ) ≤ K := by exact_mod_cast hw2K
  have hy0 : (0 : ℤ) ≤ y := by positivity
  have hy2 : (y : ℤ) * (2 + w1) ≤ K * (K + 2) :=
    mul_le_mul hyZ (by linarith) (by positivity) (by positivity)
  have hsKZ : 4 * (K : ℤ) < s := by exact_mod_cast hsK
  have hK1 : (1 : ℤ) ≤ K := by exact_mod_cast hK0
  have hvbig : 16 * (K : ℤ) * K < v := by
    have h1 : (4 * (K : ℤ)) * (4 * K) < (s : ℤ) * s := mul_self_lt_mul_self (by linarith) hsKZ
    have e2 : (s : ℤ) ^ 2 = (s : ℤ) * s := by ring
    linarith
  have hKK : (K : ℤ) * 1 ≤ K * K := mul_le_mul_of_nonneg_left hK1 (by linarith)
  -- `v = 8 E + 4 w₂ + y (2 + w₁) ≤ v / 4 + 4K + K (K + 2)`
  have hv : v = 8 * ((B : ℤ) - ((b : ℤ) + 1) * v) + 4 * w2 + y * (2 + w1) := by
    rw [hKZ] at hmainZ; linear_combination hmainZ
  linarith


theorem F_pow_ge (r e : ℕ) (hr : r.Prime) (he : 0 < e) :
    2 * r + 1 ≤ ∑ d ∈ (r ^ e).divisors, d * d.divisors.card := by
  rw [full_prime_pow hr]
  have hsub : Finset.range 2 ⊆ Finset.range (e + 1) := Finset.range_subset_range.mpr (by omega)
  have h2 : ∑ j ∈ Finset.range 2, (j + 1) * r ^ j = 2 * r + 1 := by
    simp [Finset.sum_range_succ]; ring
  rw [← h2]
  exact Finset.sum_le_sum_of_subset hsub

/-- The pair equation `(2 F(r^a) + w₁)(2 F(s^b) + w₂) = K r^a s^b` has no solution with `r, s > 4K`. -/
theorem pair_final (r s a b w1 w2 : ℕ) (hr : r.Prime) (hs : s.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : 2 ≤ a ∨ 2 ≤ b) (hw : w1 * w2 ∣ 4 * (a + 1) * (b + 1) + 1)
    (hrK : 4 * (4 * (a + 1) * (b + 1) + 1) < r) (hsK : 4 * (4 * (a + 1) * (b + 1) + 1) < s)
    (heq : (2 * (∑ d ∈ (r ^ a).divisors, d * d.divisors.card) + w1) *
        (2 * (∑ d ∈ (s ^ b).divisors, d * d.divisors.card) + w2) =
      (4 * (a + 1) * (b + 1) + 1) * r ^ a * s ^ b) : False := by
  rw [full_prime_pow hr, full_prime_pow hs] at heq
  have hK0 : 0 < 4 * (a + 1) * (b + 1) + 1 := by omega
  have hw2 : 0 < w2 := by
    rcases Nat.eq_zero_or_pos w2 with h | h
    · rw [h, mul_zero, zero_dvd_iff] at hw; omega
    · exact h
  have hw1 : 0 < w1 := by
    rcases Nat.eq_zero_or_pos w1 with h | h
    · rw [h, zero_mul, zero_dvd_iff] at hw; omega
    · exact h
  have hw1K : w1 ≤ 4 * (a + 1) * (b + 1) + 1 :=
    (Nat.le_mul_of_pos_right w1 hw2).trans (Nat.le_of_dvd hK0 hw)
  have hw2K : w2 ≤ 4 * (a + 1) * (b + 1) + 1 :=
    (Nat.le_mul_of_pos_left w2 hw1).trans (Nat.le_of_dvd hK0 hw)
  by_cases h2 : 2 ≤ a ∧ 2 ≤ b
  · obtain ⟨ha2, hb2⟩ := h2
    have hu2 : (r : ℤ) ^ 2 ≤ ((r ^ a : ℕ) : ℤ) := by
      push_cast; exact pow_le_pow_right₀ (by exact_mod_cast hr.one_lt.le) ha2
    have hv2 : (s : ℤ) ^ 2 ≤ ((s ^ b : ℕ) : ℤ) := by
      push_cast; exact pow_le_pow_right₀ (by exact_mod_cast hs.one_lt.le) hb2
    have hA := sum_closed r a
    have hB := sum_closed s b
    exact big_case (r := (r : ℤ)) (s := (s : ℤ)) (a := (a : ℤ)) (b := (b : ℤ))
      (u := ((r ^ a : ℕ) : ℤ)) (v := ((s ^ b : ℕ) : ℤ))
      (A := ((∑ j ∈ Finset.range (a + 1), (j + 1) * r ^ j : ℕ) : ℤ))
      (B := ((∑ j ∈ Finset.range (b + 1), (j + 1) * s ^ j : ℕ) : ℤ))
      (w1 := (w1 : ℤ)) (w2 := (w2 : ℤ)) (K := ((4 * (a + 1) * (b + 1) + 1 : ℕ) : ℤ))
      (by push_cast; ring) (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hw1.le) (by exact_mod_cast hw2.le)
      (by exact_mod_cast hw1K) (by exact_mod_cast hw2K) (by exact_mod_cast hrK) (by exact_mod_cast hsK)
      hu2 hv2 (by rw [Nat.cast_pow]; exact hA) (by rw [Nat.cast_pow]; exact hB)
      (by rw [← Nat.cast_two, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_add,
            ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]; exact_mod_cast heq)
  · have hF1 : ∀ t : ℕ, ∑ j ∈ Finset.range (1 + 1), (j + 1) * t ^ j = 1 + 2 * t := by
      intro t; rw [Finset.sum_range_succ, Finset.sum_range_one]; ring
    rcases Nat.lt_or_ge a 2 with ha1 | ha2
    · have ha' : a = 1 := by omega
      subst ha'
      have hb2 : 2 ≤ b := by omega
      rw [hF1, pow_one] at heq
      exact one_case r s b _ w1 w2 (4 * (1 + 1) * (b + 1) + 1) (by ring) hr hs hb2 hw hrK hsK
        (sum_mod_r s b) (sum_closed s b) heq
    · have hb' : b = 1 := by omega
      subst hb'
      rw [hF1, pow_one] at heq
      have e : 4 * (a + 1) * (1 + 1) + 1 = 4 * (1 + 1) * (a + 1) + 1 := by ring
      rw [e] at hw hrK hsK heq
      refine one_case s r a _ w2 w1 (4 * (1 + 1) * (a + 1) + 1) (by ring) hs hr ha2
        (by rw [Nat.mul_comm w2 w1]; exact hw) hsK hrK (sum_mod_r r a) (sum_closed r a) ?_
      rw [Nat.mul_comm (2 * (1 + 2 * s) + w2), heq]; ring

/-- The leaf: `ω(m) = 2`, `gcd(m, F m) = 1`, every prime of `m` above `4K`. -/
theorem no_solution (m p q : ℕ)
    (hsp : ∀ r ∈ m.primeFactors, ¬ r ∣ (∑ d ∈ (m / r ^ m.factorization r).divisors, d * d.divisors.card))
    (hsq : ¬ Squarefree m) (hcard : m.primeFactors.card = 2)
    (hrm : ∀ r ∈ m.primeFactors, 2 * m.divisors.card < r)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hτp : 2 * m.divisors.card < p) (hτq : 2 * m.divisors.card < q)
    (hbig : ∀ r ∈ m.primeFactors, 4 * (4 * m.divisors.card + 1) < r) :
    (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * m.divisors.card + 1) * m * p * q := by
  intro hsol
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hcard)
  -- `F m` is coprime to `m`, so it divides `K p q`
  have hcop : Nat.Coprime m (∑ d ∈ m.divisors, d * d.divisors.card) := by
    apply Nat.coprime_of_dvd
    intro k hk hkm hkF
    have hkmem : k ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hk, hkm, hm0.ne'⟩
    rw [F_split m k hk hm0.ne'] at hkF
    rcases (Nat.Prime.dvd_mul hk).mp hkF with h | h
    · exact F_pp_not_dvd k _ hk h
    · exact hsp k hkmem h
  have hdvd : (∑ d ∈ m.divisors, d * d.divisors.card) ∣ (4 * m.divisors.card + 1) * (p * q) := by
    have h1 : (∑ d ∈ m.divisors, d * d.divisors.card) ∣ (4 * m.divisors.card + 1) * (p * q) * m := by
      refine ⟨(2 * p + 1) * (2 * q + 1), ?_⟩
      symm; rw [← mul_assoc, hsol]; ring
    exact hcop.symm.dvd_of_dvd_mul_right h1
  -- the two primes
  obtain ⟨r, s, hrs, hpf⟩ := Finset.card_eq_two.mp hcard
  have hrmem : r ∈ m.primeFactors := by rw [hpf]; simp
  have hsmem : s ∈ m.primeFactors := by rw [hpf]; simp
  have hr := Nat.prime_of_mem_primeFactors hrmem
  have hs := Nat.prime_of_mem_primeFactors hsmem
  have hτ : m.divisors.card = (m.factorization r + 1) * (m.factorization s + 1) := by
    rw [Nat.card_divisors hm0.ne', hpf, Finset.prod_pair hrs]
  have hmrs : m = r ^ m.factorization r * s ^ m.factorization s := by
    have h := Nat.prod_factorization_pow_eq_self hm0.ne'
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hrs] at h
    exact h.symm
  have hFm : (∑ d ∈ m.divisors, d * d.divisors.card) =
      (∑ d ∈ (r ^ m.factorization r).divisors, d * d.divisors.card) *
        (∑ d ∈ (s ^ m.factorization s).divisors, d * d.divisors.card) := by
    have hc : (r ^ m.factorization r).Coprime (s ^ m.factorization s) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hs).mpr hrs)
    have h := full_mul hc
    rwa [← hmrs] at h
  have ha : 0 < m.factorization r := hr.factorization_pos_of_dvd hm0.ne' (Nat.dvd_of_mem_primeFactors hrmem)
  have hb : 0 < m.factorization s := hs.factorization_pos_of_dvd hm0.ne' (Nat.dvd_of_mem_primeFactors hsmem)
  have hab : 2 ≤ m.factorization r ∨ 2 ≤ m.factorization s := by
    by_contra h
    push Not at h
    apply hsq
    have e : m = r * s := by
      rw [hmrs, show m.factorization r = 1 by omega, show m.factorization s = 1 by omega, pow_one, pow_one]
    rw [e]
    exact Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hr hs).mpr hrs, hr.prime.squarefree, hs.prime.squarefree⟩
  set a := m.factorization r with hadef
  set b := m.factorization s with hbdef
  set A := ∑ d ∈ (r ^ a).divisors, d * d.divisors.card with hAdef
  set B := ∑ d ∈ (s ^ b).divisors, d * d.divisors.card with hBdef
  set K := 4 * (a + 1) * (b + 1) + 1 with hKdef
  have hKτ : 4 * m.divisors.card + 1 = K := by rw [hτ, hKdef]; ring
  rw [hKτ, hFm] at hdvd
  rw [hKτ, hFm] at hsol
  have hτ2 : 2 * m.divisors.card = 2 * (a + 1) * (b + 1) := by rw [hτ]; ring
  have hrA : K < A := by
    have := F_pow_ge r a hr ha
    have := hrm r hrmem
    omega
  have hsB : K < B := by
    have := F_pow_ge s b hs hb
    have := hrm s hsmem
    omega
  have hKp : K < 2 * p := by omega
  have hKq : K < 2 * q := by omega
  have hKo : Odd K := ⟨2 * (a + 1) * (b + 1), by rw [hKdef]; ring⟩
  have hrK : 4 * K < r := by have := hbig r hrmem; rw [hKτ] at this; exact this
  have hsK : 4 * K < s := by have := hbig s hsmem; rw [hKτ] at this; exact this
  have lab : ∀ Z : ℕ, K < Z → Z ∣ K * (p * q) → p ∣ Z ∨ q ∣ Z := by
    intro Z hZ hZd
    by_contra hcon
    push Not at hcon
    have hcp : Z.Coprime p := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hcon.1)
    have hcq : Z.Coprime q := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hcon.2)
    have hZK : Z ∣ K := (Nat.Coprime.mul_right hcp hcq).dvd_of_dvd_mul_right hZd
    exact absurd (Nat.le_of_dvd (by omega) hZK) (by omega)
  have dA : A ∣ K * (p * q) := (Dvd.intro B rfl).trans hdvd
  have dB : B ∣ K * (p * q) := (Dvd.intro_left A rfl).trans hdvd
  have hpq0 : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hE : A * B * (2 * p + 1) * (2 * q + 1) = K * (r ^ a * s ^ b) * p * q := by
    rw [hsol, ← hmrs]
  -- `w₁ w₂ ∣ K` and the pair equation, for either placement of `p`, `q`
  have finish : ∀ (P Q w1 w2 : ℕ), 0 < P * Q → A = P * w1 → B = Q * w2 →
      A * B * (2 * P + 1) * (2 * Q + 1) = K * (r ^ a * s ^ b) * P * Q → A * B ∣ K * (P * Q) → False := by
    intro P Q w1 w2 hPQ hA1 hB1 hE' hd'
    have hw : w1 * w2 ∣ K := by
      have : (P * Q) * (w1 * w2) ∣ (P * Q) * K := by
        have e1 : A * B = (P * Q) * (w1 * w2) := by rw [hA1, hB1]; ring
        have e2 : K * (P * Q) = (P * Q) * K := by ring
        rw [← e1, ← e2]; exact hd'
      exact Nat.dvd_of_mul_dvd_mul_left hPQ this
    refine pair_final r s a b w1 w2 hr hs ha hb hab hw hrK hsK ?_
    have h1 : (P * Q) * ((2 * A + w1) * (2 * B + w2)) = (P * Q) * (K * r ^ a * s ^ b) := by
      have e : (P * Q) * ((2 * A + w1) * (2 * B + w2)) = A * B * (2 * P + 1) * (2 * Q + 1) := by
        rw [hA1, hB1]; ring
      rw [e, hE']; ring
    exact Nat.eq_of_mul_eq_mul_left hPQ h1
  rcases lab A hrA dA with hpA | hqA <;> rcases lab B hsB dB with hpB | hqB
  · exact two_same K p q A B hp hq hpq hKo hKp hrA hsB hpA hpB hdvd
  · obtain ⟨w1, hw1⟩ := hpA
    obtain ⟨w2, hw2⟩ := hqB
    exact finish p q w1 w2 hpq0 hw1 hw2 hE hdvd
  · obtain ⟨w1, hw1⟩ := hqA
    obtain ⟨w2, hw2⟩ := hpB
    refine finish q p w1 w2 (by rw [mul_comm]; exact hpq0) hw1 hw2 (by rw [show K * (r ^ a * s ^ b) * q * p = K * (r ^ a * s ^ b) * p * q by ring, ← hE]; ring) ?_
    rw [mul_comm q p]; exact hdvd
  · exact two_same K q p A B hq hp hpq.symm hKo hKq hrA hsB hqA hqB (by rw [mul_comm q p]; exact hdvd)

end A245211OmegaTwoBig

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro m p q K F _ _ _ hsp hsq hcard hrm hp hq _ _ hpq hτp hτq _ _ _ hbig _ _
  exact A245211OmegaTwoBig.no_solution m p q hsp hsq hcard (fun r hr => (hrm r hr).1) hp hq hpq hτp hτq hbig
