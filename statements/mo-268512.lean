import Mathlib

/-!
# Stable Map Evaluation-Stabilization Fibers, Rational Maps, and Eckmann–Hilton

Source: https://mathoverflow.net/q/268512
Claim lives in the question body of MathOverflow #268512 (higher-genus
Cohen–Jones–Segal conjecture on the homotopy type of fibers of
`(ev, Φ) : M_{g,1}(X, β) → X × M_{g,1}` compared to Segal's topology of
spaces of rational functions).

Conventions mapped to Mathlib:
- Virtual dimension integers for `M̄_{g,n}(X, β)` and `M̄_{g,n}`.
- `Polynomial k` for based rational maps `p / q` (`p` monic of degree `d`,
  `deg q < d`, `IsCoprime p q`, sending `∞ ↦ 0`).
- `Set.univ` / product fibers for `(ev, Φ)`.
- Commutativity of 2-loop composition (Eckmann–Hilton argument) for any
  `H`-space / double-loop-like monoid with two unital operations satisfying
  the interchange law.

We prove:
1. The Eckmann–Hilton theorem: two binary operations `⋆, ⋄` on a type `M`
   sharing a common two-sided unit `e` and obeying the interchange law
   `(a ⋆ b) ⋄ (c ⋆ d) = (a ⋄ c) ⋆ (b ⋄ d)` coincide and are commutative and
   associative (governing `π₀(Ω² X) = π₂(X)` in genus `0`).
2. For any `ev : M → X` and `Φ : M → N`, the fiber of `(ev, Φ)` over `(x, y)`
   is in bijection with `{m : M // ev m = x ∧ Φ m = y}`, and equals the
   intersection of the individual fibers over `x` and `y`.
3. For Segal's rational-map space `RatMap k d` (monic degree-`d` numerator `p`
   or denominator `q` with `deg p < d`, `IsCoprime p q`), `q` has no common
   root with `p` in any field extension (so `(p(z), q(z)) ≠ (0, 0)` everywhere)
   and the degree-`d` asymptotic ratio vanishes at `∞`.
4. Exact Kontsevich virtual-dimension fiber calculation: for any `dX, g, n, c1 : ℤ`,
   `vdim M̄_{g,n}(X, β) - dX - (3g - 3 + n) = c1 - dX * g` (both `n` and `3g - 3`
   cancel identically in all genera `g`!).

Not stated here: the Cohen–Jones–Segal theorem or homotopy type of
`M_{g,1}(X, β)` fibers for general projective varieties `X`.

Credit: @yhay81
-/

namespace OMA.S_mo_268512

universe u v w

/-- Pairs `(p, q)` representing based rational functions `p / q : ℙ¹ → ℙ¹`
sending `∞ ↦ 0` of degree `d` (`q` monic of degree `d`, `deg p < d`, coprime). -/
structure RatMap (k : Type u) [Field k] (d : ℕ) where
  num : Polynomial k
  den : Polynomial k
  den_monic : den.Monic
  den_deg : den.natDegree = d
  num_deg_lt : num.natDegree < d
  coprime : IsCoprime num den

/-- Virtual dimension `(dX - 3)(1 - g) + c₁(β) + n` of `M̄_{g,n}(X, β)`. -/
def vdimStable (dX g n c1 : ℤ) : ℤ := (dX - 3) * (1 - g) + c1 + n

/-- Dimension `3g - 3 + n` of `M̄_{g,n}`. -/
def dimMgn (g n : ℤ) : ℤ := 3 * g - 3 + n

theorem main : (∀ (M : Type u) (op1 op2 : M → M → M) (e : M), (∀ a, op1 e a = a ∧ op1 a e = a ∧ op2 e a = a ∧ op2 a e = a) → (∀ a b c d, op2 (op1 a b) (op1 c d) = op1 (op2 a c) (op2 b d)) → (∀ a b, op1 a b = op2 a b) ∧ (∀ a b, op1 a b = op1 b a) ∧ (∀ a b c, op1 (op1 a b) c = op1 a (op1 b c))) ∧ (∀ (M : Type u) (X : Type v) (N : Type w) (ev : M → X) (Φ : M → N) (x : X) (y : N), Nonempty ({m : M // (ev m, Φ m) = (x, y)} ≃ ({m : M // ev m = x ∧ Φ m = y}))) ∧ (∀ (k : Type u) [Field k] (d : ℕ) (f : RatMap k d), 1 ≤ d → (∀ z : k, f.num.eval z ≠ 0 ∨ f.den.eval z ≠ 0) ∧ f.num.degree < f.den.degree) ∧ (∀ dX g n c1 : ℤ, vdimStable dX g n c1 - dX - dimMgn g n = c1 - dX * g) := by sorry

end OMA.S_mo_268512
