import Mathlib

/-!
# Why the closed adic unit disk over K is Spa of the Tate algebra, not of K[T]

Source: https://mathoverflow.net/questions/442767
Credit: @Kay0k1

The coproduct of the pairs (Z[T], Z[T]) and (K, O_K) has underlying ring K[T] with the topology
given by O_K[T], that is, the Gauss topology (sup of coefficient norms). Adic spaces only see the
completion of such a pair. Let K be a nonarchimedean nontrivially normed field and B a complete
ultrametric normed commutative K-algebra. We prove:

1. If the powers of b in B are bounded, then every series sum a_n b^n with a_n tending to 0
   converges in B. So every restricted power series can be evaluated at b.
2. In that case evaluation of polynomials at b is bounded for the Gauss norm.
3. Conversely, if evaluation at b is bounded for the Gauss norm, then the powers of b are bounded.
   Hence T to b gives a bounded map out of K[T] exactly when b is power bounded.
4. For 0 < norm pi < 1 the partial sums of sum pi^n T^n are Cauchy in the Gauss norm and have no
   limit in K[T]. So K[T] is not complete and differs from its completion.

About the other point of the post: D(Spa K) = O^+(Spa K) = O_K is a set of sections. The closed
disk over K is the fibre product D x Spa K, and O_K is its set of K-points, not the space itself.

Scope: the analytic core on normed algebras. Huber pairs, adic spaces, Spa, and the invariance of
Spa under completion are not formalized, and the Tate algebra is not constructed as an object.
-/

namespace OMA.S_mo_442767

theorem main :
    ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
      (B : Type) [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B],
    (∀ (b : B) (C : ℝ), (∀ n : ℕ, ‖b ^ n‖ ≤ C) →
      ∀ a : ℕ → K, Filter.Tendsto a Filter.atTop (nhds 0) → Summable (fun n => a n • b ^ n)) ∧
    (∀ (b : B) (C : ℝ), (∀ n : ℕ, ‖b ^ n‖ ≤ C) →
      ∀ (p : Polynomial K) (M : ℝ), (∀ n, ‖p.coeff n‖ ≤ M) → ‖Polynomial.aeval b p‖ ≤ C * M) ∧
    (∀ (b : B) (C : ℝ),
      (∀ (p : Polynomial K) (M : ℝ), (∀ n, ‖p.coeff n‖ ≤ M) → ‖Polynomial.aeval b p‖ ≤ C * M) →
      ∀ n : ℕ, ‖b ^ n‖ ≤ C) ∧
    (∀ ϖ : K, ϖ ≠ 0 → ‖ϖ‖ < 1 →
      let S : ℕ → Polynomial K := fun m =>
        ∑ k ∈ Finset.range m, Polynomial.C (ϖ ^ k) * Polynomial.X ^ k
      (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m l, N ≤ m → N ≤ l → ∀ n, ‖(S m - S l).coeff n‖ ≤ ε) ∧
      ¬ ∃ p : Polynomial K, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m, N ≤ m → ∀ n, ‖(S m - p).coeff n‖ ≤ ε) := by
  sorry

end OMA.S_mo_442767
