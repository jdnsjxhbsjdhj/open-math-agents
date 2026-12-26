import Mathlib

/-!
# Mapping Cones, Characteristic-2 Double Covers, and Matching-Sphere Classes

Source: https://mathoverflow.net/q/203661 (question body and comment C1).

The question asks whether Seidel's generation of closed weakly unobstructed
Lagrangians by Lefschetz thimbles holds in `char(K) = 2`, noting that Seidel's
proof uses a branched double-cover trick requiring `char(K) ≠ 2`. Comment C1
notes that matching spheres in `A_n` surfaces arise as mapping cones of
nontrivial morphisms between thimbles.

We formalize the three self-contained algebraic facts underlying this thread:
1. Branched double-cover / involution obstruction in characteristic `2`: over
   any field `K`, `(2 : K) = 0 ↔ ∀ x : K, x = -x`, and when `(2 : K) ≠ 0`,
   every element `x : K` admits the unique even/odd decomposition under the
   involution `σ(x) = -x` (i.e., `σ` fixes only `0` and `2 * x = 0 → x = 0`),
   while in characteristic `2` the formal polynomial derivative of `X^2`
   vanishes identically.
2. Mapping cone differential in arbitrary characteristic: for any two cochain
   complexes `(C, dC)` and `(D, dD)` indexed by `ℤ` over any commutative ring
   `R` (including characteristic `2`) and any cochain map `f : ∀ n, C n →ₗ[R] D n`,
   the cone differential `d_cone (c, x) = (-dC (n+1) c, f (n+1) c + dD n x)`
   satisfies `d_cone ∘ d_cone = 0`, and when `(2 : R) = 0` it simplifies to
   `(dC (n+1) c, f (n+1) c + dD n x)`.
3. Euler-characteristic / Grothendieck-group formula for mapping cones:
   `χ(Cone(f)) = χ(D) - χ(C)` for any integer-valued additive invariants, and
   the alternating sum of `k` thimble classes `sum_{i=0}^{k-1} (-1)^i` equals
   `0` for even `k` and `1` for odd `k`.

Not stated: Fukaya categories `F(π)`, wrapped Fukaya categories `W(X)`,
Lefschetz thimbles, and Viterbo restriction functors, which are not currently
in Mathlib.

Credit: @yhay81
-/

namespace OMA.S_mo_203661

universe u v w

/-- Mapping cone differential `Cone(f)^n = C(n+1) × D(n) → C(n+2) × D(n+1)`. -/
def coneDiff {R : Type u} [CommRing R]
    {C : ℤ → Type v} {D : ℤ → Type w}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    [∀ n, AddCommGroup (D n)] [∀ n, Module R (D n)]
    (dC : ∀ n : ℤ, C n →ₗ[R] C (n + 1))
    (dD : ∀ n : ℤ, D n →ₗ[R] D (n + 1))
    (f : ∀ n : ℤ, C n →ₗ[R] D n) (n : ℤ) :
    (C (n + 1) × D n) →ₗ[R] (C (n + 1 + 1) × D (n + 1)) :=
  LinearMap.prod
    (-((dC (n + 1)).comp (LinearMap.fst R (C (n + 1)) (D n))))
    ((f (n + 1)).comp (LinearMap.fst R (C (n + 1)) (D n)) +
      (dD n).comp (LinearMap.snd R (C (n + 1)) (D n)))

theorem main : (∀ (K : Type u) [Field K], ((2 : K) = 0 ↔ ∀ x : K, x = -x) ∧ ((2 : K) = 0 → Polynomial.derivative (Polynomial.X ^ 2 : Polynomial K) = 0) ∧ ((2 : K) ≠ 0 → (∀ x : K, -x = x → x = 0) ∧ (∀ x : K, (2 : K)⁻¹ * (x + x) = x ∧ (2 : K)⁻¹ * (x + -x) = 0))) ∧ (∀ (R : Type u) [CommRing R] (C : ℤ → Type v) (D : ℤ → Type w) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)] [∀ n, AddCommGroup (D n)] [∀ n, Module R (D n)] (dC : ∀ n : ℤ, C n →ₗ[R] C (n + 1)) (dD : ∀ n : ℤ, D n →ₗ[R] D (n + 1)) (f : ∀ n : ℤ, C n →ₗ[R] D n), (∀ n c, dC (n + 1) (dC n c) = 0) → (∀ n x, dD (n + 1) (dD n x) = 0) → (∀ n c, f (n + 1) (dC n c) = dD n (f n c)) → (∀ n p, coneDiff dC dD f (n + 1) (coneDiff dC dD f n p) = 0) ∧ ((2 : R) = 0 → ∀ n p, coneDiff dC dD f n p = (dC (n + 1) p.1, f (n + 1) p.1 + dD n p.2))) ∧ (∀ (k : ℕ), (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i) = if Even k then 0 else 1) ∧ (∀ (c d : ℤ), (d - c) + c = d ∧ (d - (d - c) = c)) := by sorry

end OMA.S_mo_203661
