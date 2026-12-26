import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1
import Mathlib

/-!
# The abc estimate for the triples `(1, 2^n - 1, 2^n)` from the abc conjecture

Credit: red-c worker.

The open core of the parent reduction is an abc-type estimate specialized to the
triples `(1, 2^n - 1, 2^n)`: there is a constant `C` with `(2^n)^2 ≤ C * (2 * rad(2^n - 1))^3`.
This reduction splits it into two independent, published statements:

1. `H1`: the **abc conjecture** in its standard whole-class form (masser, 1885;
   abc123/Granville): for every `ε > 0` there is a constant `K(ε)` such that for all
   positive coprime naturals `a + b = c` one has `c ≤ K(ε) * rad(a * b * c)^(1 + ε)`.
   The specific triple is *not* baked in; `main` instantiates it at `(1, 2^n - 1, 2^n)`
   with `ε = 1/2`.
2. `H2`: **multiplicativity of the radical over coprime factors** (standard number
   theory, cf. `Nat.Coprime.primeFactors_mul` in Mathlib): for coprime positive `a`, `b`,
   `rad(a * b) = rad(a) * rad(b)`, written out with prime-factor products. `main`
   instantiates it at `a = 2^n`, `b = 2^n - 1` to rewrite `rad(1 * (2^n - 1) * 2^n)`
   as `2 * rad(2^n - 1)` (using `rad(2^n) = 2`).

`main` bridges the two: abc at `ε = 1/2` gives `(2^n : ℝ) ≤ K * (2 * rad(2^n - 1))^(3/2)`;
squaring and simplifying the real power (`x^(3/2) * x^(3/2) = x^3`) yields
`(2^n)^2 ≤ K^2 * (2 * rad(2^n - 1))^3`, and the natural constant `C = ⌈K^2⌉₊` absorbs `K^2`.
-/

open Finset Nat

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1_H2_R1

/-- The abc conjecture (standard form): for every exponent slack `ε > 0` there is a
constant `K` such that every triple of positive naturals `a + b = c` with `a`, `b`
coprime satisfies `c ≤ K * rad(a * b * c)^(1 + ε)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

/-- Multiplicativity of the radical over coprime factors: the product of the prime
factors of `a * b` is the product of the prime factors of `a` times that of `b`. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    (∏ p ∈ (a * b).primeFactors, p) = (∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1.H2 := by
  intro hABC hr
  -- abc at exponent slack 1/2: one constant `K` serves every coprime triple.
  obtain ⟨K, hK⟩ := hABC (1 / 2) (by norm_num)
  -- Instantiating abc at the triple (1, 1, 2) rules out the degenerate constant K = 0.
  have hK0 : K ≠ 0 := by
    intro hZ
    have hinst0 := hK 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    rw [hZ] at hinst0
    simp at hinst0
    exact absurd hinst0 (by norm_num)
  refine ⟨⌈K ^ 2⌉₊, fun n => ?_⟩
  show (2 ^ n) ^ 2 ≤ ⌈K ^ 2⌉₊ * (2 * ∏ p ∈ (2 ^ n - 1).primeFactors, p) ^ 3
  rcases eq_or_ne n 0 with rfl | hn
  · -- Degenerate exponent: the target reads 1 ≤ ⌈K^2⌉₊ * 8.
    have hz : (∏ p ∈ (2 ^ 0 - 1).primeFactors, p) = 1 := by simp
    have hC : 1 ≤ ⌈K ^ 2⌉₊ := by
      have hK2 : (0 : ℝ) < K ^ 2 := by positivity
      exact_mod_cast lt_of_lt_of_le hK2 (Nat.le_ceil (K ^ 2))
    rw [hz]
    have e1 : (2 ^ 0) ^ 2 = (1 : ℕ) := by norm_num
    have e2 : (2 * 1) ^ 3 = (8 : ℕ) := by norm_num
    rw [e1, e2]
    omega
  · -- Positive exponent: instantiate abc at the triple (1, 2^n - 1, 2^n).
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hge : 1 ≤ 2 ^ (m + 1) := Nat.succ_le_of_lt (by positivity)
    have hb : 0 < 2 ^ (m + 1) - 1 := by
      have hpos : 0 < 2 ^ m := by positivity
      rw [pow_succ]
      omega
    have habc : 1 + (2 ^ (m + 1) - 1) = 2 ^ (m + 1) := by omega
    have hcop1 : Nat.Coprime 1 (2 ^ (m + 1) - 1) := (Nat.coprime_one_left_iff _).mpr trivial
    have hinst := hK 1 (2 ^ (m + 1) - 1) (2 ^ (m + 1)) (by norm_num) hb (by positivity)
      habc hcop1
    -- The radical of the triple splits over the coprime factorization 2^n * (2^n - 1).
    have hcop : Nat.Coprime (2 ^ (m + 1)) (2 ^ (m + 1) - 1) := by
      rw [Nat.coprime_comm, Nat.coprime_self_sub_left hge]
      exact (Nat.coprime_one_left_iff _).mpr trivial
    have hp2 : (∏ p ∈ (2 ^ (m + 1)).primeFactors, p) = 2 := by
      rw [Nat.primeFactors_pow _ (by omega : m + 1 ≠ 0),
        show (2 : ℕ).primeFactors = {2} from Nat.Prime.primeFactors Nat.prime_two]
      simp
    have hrad : ((∏ p ∈ (1 * (2 ^ (m + 1) - 1) * 2 ^ (m + 1)).primeFactors, p : ℕ) : ℝ)
        = ((2 * ∏ p ∈ (2 ^ (m + 1) - 1).primeFactors, p : ℕ) : ℝ) := by
      have e : 1 * (2 ^ (m + 1) - 1) * 2 ^ (m + 1) = 2 ^ (m + 1) * (2 ^ (m + 1) - 1) := by
        ring
      rw [e, hr (2 ^ (m + 1)) (2 ^ (m + 1) - 1) (by positivity) hb hcop, hp2]
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, hrad] at hinst
    set r2 := (2 * ∏ p ∈ (2 ^ (m + 1) - 1).primeFactors, p : ℕ)
    -- Square the abc inequality and simplify the real power: x^(3/2) * x^(3/2) = x^3.
    have hsq : ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2 ≤ (K * (r2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      have hnn : (0 : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by positivity
      have := mul_self_le_mul_self hnn hinst
      rwa [← pow_two, ← pow_two] at this
    have hr2pos : (0 : ℕ) < r2 := by
      have hprod : 1 ≤ ∏ p ∈ (2 ^ (m + 1) - 1).primeFactors, p :=
        Finset.one_le_prod' (fun p hp => Nat.succ_le_of_lt (Nat.pos_of_mem_primeFactors hp))
      show 0 < 2 * ∏ p ∈ (2 ^ (m + 1) - 1).primeFactors, p
      omega
    have hX : (r2 : ℝ) ^ (3 / 2 : ℝ) * (r2 : ℝ) ^ (3 / 2 : ℝ) = (r2 : ℝ) ^ (3 : ℕ) := by
      have h3 : (3 / 2 : ℝ) + 3 / 2 = ((3 : ℕ) : ℝ) := by norm_num
      rw [← Real.rpow_add (by exact_mod_cast hr2pos), h3, Real.rpow_natCast]
    have heq : (K * (r2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = K ^ 2 * (r2 : ℝ) ^ (3 : ℕ) := by
      have h1 : (K * (r2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2
          = K ^ 2 * ((r2 : ℝ) ^ (3 / 2 : ℝ) * (r2 : ℝ) ^ (3 / 2 : ℝ)) := by ring
      rw [h1, hX]
    rw [heq] at hsq
    -- Absorb K^2 into the natural constant and cast back down.
    have hfin : ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2 ≤ (⌈K ^ 2⌉₊ : ℝ) * (r2 : ℝ) ^ (3 : ℕ) := by
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil (K ^ 2))
        (by positivity : (0 : ℝ) ≤ (r2 : ℝ) ^ (3 : ℕ))
      linarith
    exact_mod_cast hfin

end OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1_H2_R1