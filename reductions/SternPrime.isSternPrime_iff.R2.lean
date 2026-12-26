import FormalConjectures.Wikipedia.SternPrime
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

-- Reduction SternPrime.isSternPrime_iff.R2 of Stern Primes — isSternPrime iff
-- Credit: @Ethant35
/-
An explicit error bound for the von Mangoldt convolution with twice a square.

For a prime q and a fixed d > 0 the equation q = d x² + 2 b² determines the
positive b uniquely. Thus even prime powers cost at most log(q)/2 in total,
and *all* odd powers with exponent at least three cost at most one log(p)
per prime p ≤ ∛q. This leaves a finite computation and one lower bound
on the ordinary von Mangoldt sum, with no need to sieve out higher powers.
-/

namespace OMA.R_SternPrime_isSternPrime_iff_R2

open Finset ArithmeticFunction

/-- The finite check, including the lower endpoint of the classification. -/
def H1 : Prop :=
  ∀ q : ℕ, q < 50000 → SternPrime.IsSternPrime q →
    q ∈ ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ)

/-- A lower bound on the full convolution, allowing all prime powers. -/
def H2 : Prop :=
  ∀ q : ℕ, 50000 ≤ q → q.Prime →
    Real.log q / 2 + Chebyshev.theta (Nat.nthRoot 3 q) <
      ∑ b ∈ Icc 1 (Nat.sqrt (q / 2)), Λ (q - 2 * b ^ 2)

/-- Two positive representations with the same coefficient must agree.
The cross products are equal up to sign modulo q, and their sum is in (0,q). -/
lemma unique_second {q d x y b c : ℕ} (hq : q.Prime) (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) (hc : 0 < c)
    (h : q = d * x ^ 2 + 2 * b ^ 2) (h' : q = d * y ^ 2 + 2 * c ^ 2) :
    b = c := by
  have hdx : x ^ 2 ≤ d * x ^ 2 := Nat.le_mul_of_pos_left _ hd
  have hdy : y ^ 2 ≤ d * y ^ 2 := Nat.le_mul_of_pos_left _ hd
  have hdlt : d < q := by
    have : d ≤ d * x ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  have hsum : x * c + y * b < q := by
    nlinarith [two_mul_le_add_sq x c, two_mul_le_add_sq y b]
  let : Fact q.Prime := ⟨hq⟩
  have hdz : (d : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hd hdlt
  have h₁ : (d : ZMod q) * x ^ 2 + 2 * b ^ 2 = 0 := by
    exact_mod_cast (show ((d * x ^ 2 + 2 * b ^ 2 : ℕ) : ZMod q) = 0 by
      rw [← h, ZMod.natCast_self])
  have h₂ : (d : ZMod q) * y ^ 2 + 2 * c ^ 2 = 0 := by
    exact_mod_cast (show ((d * y ^ 2 + 2 * c ^ 2 : ℕ) : ZMod q) = 0 by
      rw [← h', ZMod.natCast_self])
  have hs : ((x * c : ℕ) : ZMod q) ^ 2 = ((y * b : ℕ) : ZMod q) ^ 2 := by
    apply mul_left_cancel₀ hdz
    push_cast
    linear_combination (c : ZMod q) ^ 2 * h₁ - (b : ZMod q) ^ 2 * h₂
  have cross : x * c = y * b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
    · rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : x * c < q),
        Nat.mod_eq_of_lt (by omega : y * b < q)] at he
    · have dvd : q ∣ x * c + y * b := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, he, neg_add_cancel]
      exact (Nat.not_dvd_of_pos_of_lt (by positivity) hsum dvd).elim
  apply (sq_eq_sq₀ (Nat.zero_le b) (Nat.zero_le c)).mp
  apply Nat.mul_left_cancel hq.pos
  calc
    q * b ^ 2 = d * (y * b) ^ 2 + 2 * c ^ 2 * b ^ 2 := by rw [h']; ring
    _ = d * (x * c) ^ 2 + 2 * b ^ 2 * c ^ 2 := by rw [cross]; ring
    _ = q * c ^ 2 := by rw [h]; ring

/-- Assign a nonprime term of positive weight to a coefficient and its budget. -/
lemma coefficient {q b : ℕ} (hn : ¬(q - 2 * b ^ 2).Prime)
    (hpos : Λ (q - 2 * b ^ 2) ≠ 0) :
    ∃ d ∈ insert 1 (Nat.primesLE (Nat.nthRoot 3 q)), 0 < d ∧
      Λ (q - 2 * b ^ 2) ≤ (if d = 1 then Real.log q / 2 else Real.log d) ∧
      ∃ x : ℕ, 0 < x ∧ q = d * x ^ 2 + 2 * b ^ 2 := by
  obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hpos)
  have hp0 := hp.pos
  have hpow : 0 < p ^ k := by positivity
  have hq : q = p ^ k + 2 * b ^ 2 := by omega
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    have : k = 1 := by omega
    apply hn
    rwa [← he, this, pow_one]
  rw [← he, vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp]
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' k
  · refine ⟨1, mem_insert_self .., by decide, ?_, p ^ m, by positivity, ?_⟩
    · have hsq : p ^ 2 ≤ q := (Nat.pow_le_pow_right hp0 hk2).trans (by omega)
      have hl := Real.log_le_log (by positivity : 0 < (p : ℝ) ^ 2)
        (show (p : ℝ) ^ 2 ≤ q by exact_mod_cast hsq)
      rw [Real.log_pow] at hl
      norm_num at hl ⊢
      linarith
    · rw [hq, hm, mul_comm 2 m, pow_mul, one_mul]
  · have hk3 : 3 ≤ k := by omega
    have hroot : p ≤ Nat.nthRoot 3 q :=
      (Nat.le_nthRoot_iff (by decide)).mpr ((Nat.pow_le_pow_right hp0 hk3).trans (by omega))
    refine ⟨p, mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨hroot, hp⟩), hp0,
      by simp [hp.ne_one], p ^ m, by positivity, ?_⟩
    rw [hq, hm, pow_succ, mul_comm 2 m, pow_mul, mul_comm _ p]

/-- The error from all nonprime arguments, valid for every prime q and
every finite set of positive shifts consisting only of nonprime arguments. -/
lemma prime_power_error {q : ℕ} (hq : q.Prime) (s : Finset ℕ)
    (hs : ∀ b ∈ s, 0 < b) (hn : ∀ b ∈ s, ¬(q - 2 * b ^ 2).Prime) :
    ∑ b ∈ s, Λ (q - 2 * b ^ 2) ≤
      Real.log q / 2 + Chebyshev.theta (Nat.nthRoot 3 q) := by
  classical
  let t := s.filter fun b => Λ (q - 2 * b ^ 2) ≠ 0
  let P := Nat.primesLE (Nat.nthRoot 3 q)
  let w : ℕ → ℝ := fun d => if d = 1 then Real.log q / 2 else Real.log d
  have select : ∀ b ∈ t, ∃ d ∈ insert 1 P, 0 < d ∧ Λ (q - 2 * b ^ 2) ≤ w d ∧
      ∃ x : ℕ, 0 < x ∧ q = d * x ^ 2 + 2 * b ^ 2 := by
    intro b hb
    obtain ⟨hbs, hb0⟩ := mem_filter.mp hb
    exact coefficient (hn b hbs) hb0
  choose! D hD using select
  have inj : Set.InjOn D ↑t := by
    intro b hb c hc he
    obtain ⟨x, hx, hxb⟩ := (hD b hb).2.2.2
    obtain ⟨y, hy, hyc⟩ := (hD c hc).2.2.2
    rw [← he] at hyc
    exact unique_second hq (hD b hb).2.1 hx hy
      (hs b (mem_filter.mp hb).1) (hs c (mem_filter.mp hc).1) hxb hyc
  have sub : t.image D ⊆ insert 1 P := by
    intro d hd
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    exact (hD b hb).1
  have h1 : 1 ∉ P := fun h => Nat.not_prime_one (Nat.prime_of_mem_primesLE h)
  calc
    ∑ b ∈ s, Λ (q - 2 * b ^ 2) = ∑ b ∈ t, Λ (q - 2 * b ^ 2) :=
      (sum_filter_ne_zero (f := fun b => Λ (q - 2 * b ^ 2)) s).symm
    _ ≤ ∑ b ∈ t, w (D b) := sum_le_sum fun b hb => (hD b hb).2.2.1
    _ = ∑ d ∈ t.image D, w d := (sum_image inj).symm
    _ ≤ ∑ d ∈ insert 1 P, w d := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro d _ _
      dsimp [w]
      split
      · exact div_nonneg (Real.log_natCast_nonneg _) (by norm_num)
      · exact Real.log_natCast_nonneg _
    _ = Real.log q / 2 + Chebyshev.theta (Nat.nthRoot 3 q) := by
      rw [sum_insert h1, Chebyshev.theta_eq_sum_primesLE_log]
      congr 1
      apply sum_congr rfl
      intro p hp
      simp [w, (Nat.prime_of_mem_primesLE hp).ne_one]

theorem main : H1 → H2 → type_of% @SternPrime.isSternPrime_iff := by
  intro hsmall hlarge q
  constructor
  · intro hs
    by_cases hq : q < 50000
    · exact hsmall q hq hs
    have hn : ∀ b ∈ Icc 1 (Nat.sqrt (q / 2)), ¬(q - 2 * b ^ 2).Prime := by
      intro b hb hp
      have := hp.pos
      exact hs.2 ⟨_, b, hp, (mem_Icc.mp hb).1, by omega⟩
    exact ((hlarge q (le_of_not_gt hq) hs.1).not_ge
      (prime_power_error hs.1 _ (fun _ hb => (mem_Icc.mp hb).1) hn)).elim
  · intro hq
    apply SternPrime.isSternPrime_known_examples
    simpa using hq

end OMA.R_SternPrime_isSternPrime_iff_R2
