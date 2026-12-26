import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R3
import Mathlib

-- Credit: @mattdax

/-
# Testing the quadratic estimate on pairs of composites

For n with two to four distinct prime factors and n+2 with two
or three distinct prime factors, both squarefree, take a square
of a truncated quadratic sum on n and the quadratic weight from
the parent on n+2. These weights are nonnegative.

On primes p>x the normalized square on p is exactly one.
H1 bounds the combined weighted sum on primes and composites
using the distribution of products and a quadratic Selberg
moment. H2 bounds the resulting reciprocal sum. H3 is the open
lower bound. Its summation set excludes primes on both sides
and the right entries may have a fixed least-factor cutoff.
-/

namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H4_R2
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical

/-- Upper estimate with a square on the left and shifted quadratic weight on the right. -/
def H1 : Prop :=
  ∀ u v : ℝ, 0 < v → v ≤ u → ∀ᶠ x : ℕ in atTop,
    let L := Real.log x
    let Q := fun (m : ℕ) (t : ℝ) =>
      ∑ d ∈ m.divisors, (μ d:ℝ) * (max (t - Real.log d) 0)^2
    let R := 0.2499 * L
    let D := (Ioc x (2*x)).filter fun n =>
      n+2 ≤ 2*x ∧ Odd n ∧ Squarefree n ∧ n.primeFactorsList.length ∈ Set.Icc 2 4 ∧
      Squarefree (n+2) ∧
      (∀ q : ℕ, q ∈ (n+2).primeFactors → u^2 * L < Real.log q) ∧
      (n+2).primeFactorsList.length ∈ Set.Icc 2 3
    let G := fun n : ℕ => Real.log n * Q (n+2) (Real.log (n+2:ℕ)/2)
    let A := ∑ n ∈ D, (Q n R / R^2)^2 * G n
    let P := (Ioc x (2*x)).filter Nat.Prime
    let B := (P.filter (fun p => Squarefree (p+2))).filter fun p =>
      ∀ q : ℕ, q ∈ (p+2).primeFactors → v^2 * L < Real.log q
    let V := B.filter fun p => (p+2).primeFactorsList.length ∈ Set.Icc 2 3
    let T := fun j : ℕ => (Icc 1 x).filter fun m : ℕ =>
      Squarefree m ∧ m.primeFactorsList.length = j ∧
      (∀ q : ℕ, q ∈ m.primeFactors → v^2*L < Real.log q) ∧
      v^2/2*L ≤ Real.log m ∧ Real.log m ≤ (1-v^2/2)*L
    let F := fun (m : ℕ) (t : ℝ) => Q m (t*L) / L^2
    let H := fun m : ℕ =>
      max (F m (1/2) - F m (min (Real.log m/L-1/2) (1/2))) 0
    let W := fun j : ℕ => ∑ m ∈ T j, (H m + 2^j*(4/L)) / m
    (∑ p ∈ V, G p) + A ≤ (7.045*(W 1 + W 2) + 0.0003) * (x*L)

/-- Two reciprocal sums over single primes and squarefree semiprimes. -/
def H2 : Prop :=
  ∀ v : ℝ, 0 < v → ∀ᶠ x : ℕ in atTop,
    let L := Real.log x
    let Q := fun (m : ℕ) (t : ℝ) =>
      ∑ d ∈ m.divisors, (μ d:ℝ) * (max (t - Real.log d) 0)^2
    let T := fun j : ℕ => (Icc 1 x).filter fun m : ℕ =>
      Squarefree m ∧ m.primeFactorsList.length = j ∧
      (∀ q : ℕ, q ∈ m.primeFactors → v^2*L < Real.log q) ∧
      v^2/2*L ≤ Real.log m ∧ Real.log m ≤ (1-v^2/2)*L
    let F := fun (m : ℕ) (t : ℝ) => Q m (t*L) / L^2
    let H := fun m : ℕ =>
      max (F m (1/2) - F m (min (Real.log m/L-1/2) (1/2))) 0
    let W := fun j : ℕ => ∑ m ∈ T j, (H m + 2^j*(4/L)) / m
    W 1 + W 2 ≤ 0.7834

/-- Remaining lower bound. Both n and n+2 are composite. -/
def H3 : Prop :=
  ∃ u : ℝ, 0 < u ∧ ∀ᶠ x : ℕ in atTop,
    let L := Real.log x
    let Q := fun (m : ℕ) (t : ℝ) =>
      ∑ d ∈ m.divisors, (μ d:ℝ) * (max (t - Real.log d) 0)^2
    let R := 0.2499 * L
    let D := (Ioc x (2*x)).filter fun n =>
      n+2 ≤ 2*x ∧ Odd n ∧ Squarefree n ∧ n.primeFactorsList.length ∈ Set.Icc 2 4 ∧
      Squarefree (n+2) ∧
      (∀ q : ℕ, q ∈ (n+2).primeFactors → u^2 * L < Real.log q) ∧
      (n+2).primeFactorsList.length ∈ Set.Icc 2 3
    let G := fun n : ℕ => Real.log n * Q (n+2) (Real.log (n+2:ℕ)/2)
    let A := ∑ n ∈ D, (Q n R / R^2)^2 * G n
    4.278 * (x*L) ≤ A

lemma estimate {W G A x : ℝ} (hx : 0 ≤ x)
    (ha : G+A ≤ (7.045*W+0.0003)*x) (hb : W ≤ 0.7834) (hc : 4.278*x ≤ A) :
    G ≤ 1.2414*x := by
  linarith only [ha,mul_le_mul_of_nonneg_right hb hx,hc,hx]

theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R3_H2_R3.H4 := by
  rintro h1 h2 ⟨u,hu,h3⟩
  refine ⟨1.2414,by norm_num,fun b hb => ?_⟩
  let v := min u b
  have hv : 0 < v := lt_min hu hb
  refine ⟨v,⟨hv,min_le_right ..⟩,?_⟩
  filter_upwards [h1 u v hv (min_le_left ..),h2 v hv,h3] with x ha hb hc
  exact estimate (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) ha hb hc

end OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H4_R2
