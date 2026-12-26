/-
Generalized linear systems L(Z) for effective cycles rationally equivalent to [Z]

Source: https://mathoverflow.net/questions/79195
Given an algebraic variety X and a subvariety Z ⊂ X, the question defines
L(Z) as the set of effective algebraic cycles rationally equivalent to [Z]
(noting the divisor case is a projective space P(H^0(X, O(Z)))), and asks
about geometric structure and dimension estimates on L(Z) in general.

We formalize the exact algebraic and combinatorial structure comparing
classical divisor linear systems with higher-codimension cycle spaces:
1. Divisor linear system = projective space P(H^0(X, O(D))):
   - Over any field k, scaling a nonzero global section s ∈ V by c ∈ kˣ
     preserves nonvanishing (c • s ≠ 0 ↔ s ≠ 0).
   - For a rigid divisor (dim_k V = 1, e.g. (-1)-curve on Bl_0(P^2)), the
     projectivization Projectivization k V is a singleton (Subsingleton).
   - For V = k^{d+1} (e.g. H^0(P^1, O(d))), the complete linear system dimension
     is C(n + d, d) - 1 = (n + d).choose d - 1, giving exact dim |O_{P^1}(d)| = d.
2. Additive monoid structure of L(Z) in the Chow group:
   For any effective-cycle commutative monoid C with a cycle-class homomorphism
   cl : C →+ CH, the fibers L(z) = {c ∈ C | cl c = cl z} are closed under
   addition L(z₁) + L(z₂) ⊆ L(z₁ + z₂), with 0 ∈ L(0) and compatibility with
   integer degree maps deg : CH →+ ℤ.
3. Exact dimension gap between Sym^d(P^n) and |O_{P^n}(d)|:
   - For n = 1 (effective divisors on P^1): dim Sym^d(P^1) = d = dim |O_{P^1}(d)|
     for ALL d ≥ 0!
   - For d = 1 (single point [pt] in P^n): dim Sym^1(P^n) = n = dim |O_{P^n}(1)|
     for ALL n ≥ 0!
   - For ALL n ≥ 2 and d ≥ 2 (higher codimension & degree >= 2, e.g. 0-cycles
     of degree 2 on P^2 where dim Sym^2(P^2) = 4 < 5 = dim |O_{P^2}(2)|):
     d * n + 1 < (n + d).choose d, so dim Sym^d(P^n) < dim |O_{P^n}(d)| strictly!

Not formalized: constructing the Chow variety structure on L(Z) for arbitrary
projective varieties X or bounding dim L(Z) in terms of positivity of Z.

Conventions: Explicit universes u, v; projective space via Projectivization k V;
binomial dimensions via Nat.choose.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_79195

universe u v

/-- Fiber L(z) = {c ∈ C | cl c = cl z} of effective cycles rationally equivalent to z. -/
def genLinSys {C : Type u} {CH : Type v} [AddCommMonoid C] [AddCommMonoid CH]
    (cl : C →+ CH) (z : C) : Set C :=
  {c : C | cl c = cl z}

/-- Dimension of the complete linear system |O_{P^n}(d)| = C(n + d, d) - 1. -/
def linSysDim (n d : ℕ) : ℕ := (n + d).choose d - 1

theorem main : (∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] (c : kˣ) (s : V), c • s ≠ 0 ↔ s ≠ 0) ∧ (∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V], Module.finrank k V = 1 → Subsingleton (Projectivization k V)) ∧ (∀ (C : Type u) (CH : Type v) [AddCommMonoid C] [AddCommMonoid CH] (cl : C →+ CH), (∀ z : C, z ∈ genLinSys cl z) ∧ (0 ∈ genLinSys cl 0) ∧ (∀ z₁ z₂ c₁ c₂ : C, c₁ ∈ genLinSys cl z₁ → c₂ ∈ genLinSys cl z₂ → c₁ + c₂ ∈ genLinSys cl (z₁ + z₂))) ∧ (∀ d : ℕ, linSysDim 1 d = d * 1) ∧ (∀ n : ℕ, linSysDim n 1 = 1 * n) ∧ (∀ n d : ℕ, 2 ≤ n → 2 ≤ d → d * n + 1 < (n + d).choose d ∧ d * n < linSysDim n d) ∧ (linSysDim 2 2 = 5 ∧ 2 * 2 = 4) := by sorry

end OMA.S_mo_79195
