import Mathlib

/-!
# Dagger cohomology `H^{1†}(G†)` and de Rham comparison in Coleman–Iovita

Source: https://mathoverflow.net/questions/460457

Formalizes the concrete Monsky–Washnitzer / dagger cohomology comparison underlying
diagram (2.4) of Coleman–Iovita (Duke Math. J. 97, 1999):
1. For the multiplicative torus `𝔾_m` over `ℚ_p`, the algebraic Laurent ring `ℚ_p[t, t⁻¹]`
   embeds into the Monsky–Washnitzer dagger (overconvergent) Laurent algebra `ℚ_p⟨t, t⁻¹⟩†`
   and induces a `ℚ_p`-linear isomorphism on de Rham cohomology
   `H^1_dR(𝔾_m) ≅ H^{1†}(𝔾_m†) ≅ ℚ_p`, explicitly given by the residue map `a ↦ a 0`.
2. For the naive `p`-adic Tate completion `ℚ_p⟨t, t⁻¹⟩`, there exists an explicit zero-residue
   element admitting no primitive in `ℚ_p⟨t, t⁻¹⟩`, showing why dagger overconvergence is
   essential for the de Rham comparison isomorphism.
3. For a smooth Weierstrass elliptic curve `E : y² = x³ + ax + b` over any field `K` of
   characteristic zero, `f` and `f'` satisfy the explicit Bézout identity with discriminant
   `4a³ + 27b²`, and the algebraic de Rham cohomology `H^1_dR(E \ {∞})` is explicitly
   2-dimensional with basis `[dx/y]` and `[x dx/y]`.
4. For any morphism of short exact sequences of `K`-vector spaces modeling the semiabelian
   extension `0 → T → G → B → 0` (diagram (2.4) of Coleman–Iovita), if the abelian-variety
   and torus comparison maps are isomorphisms, then the semiabelian comparison map is an
   isomorphism.
-/

namespace OMA.S_mo_460457

/-- Predicate that a two-sided Laurent series `a : ℤ → ℚ_[p]` is algebraic (finitely supported). -/
def IsAlgLaurent (p : ℕ) [Fact p.Prime] (a : ℤ → ℚ_[p]) : Prop :=
  ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → a n = 0

/-- Predicate that a two-sided Laurent series `a : ℤ → ℚ_[p]` is overconvergent
(lies in the Monsky–Washnitzer weak completion `ℚ_p⟨t, t⁻¹⟩†`). -/
def IsDaggerLaurent (p : ℕ) [Fact p.Prime] (a : ℤ → ℚ_[p]) : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ n : ℤ, ‖a n‖ ≤ C * r ^ n.natAbs

/-- Predicate that a two-sided Laurent series `a : ℤ → ℚ_[p]` lies in the naive
`p`-adic Tate completion `ℚ_p⟨t, t⁻¹⟩` (`‖a n‖ → 0` as `|n| → ∞`). -/
def IsTateLaurent (p : ℕ) [Fact p.Prime] (a : ℤ → ℚ_[p]) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → ‖a n‖ < ε

/-- The logarithmic differential `t (d/dt)` on Laurent series: `(D a)_n = n * a_n`. -/
noncomputable def logDeriv (p : ℕ) [Fact p.Prime] (a : ℤ → ℚ_[p]) : ℤ → ℚ_[p] :=
  fun n => (n : ℚ_[p]) * a n

/-- The Weierstrass cubic polynomial `f(X) = X³ + a X + b`. -/
noncomputable def ellipticPoly {K : Type} [Field K] (a b : K) : Polynomial K :=
  Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b

/-- The de Rham differential on even 1-forms `Q(x) y ↦ d(Q(x) y) / (dx / y) = Q' f + (1/2) Q f'`. -/
noncomputable def ellipticDiff {K : Type} [Field K] (a b : K) (Q : Polynomial K) : Polynomial K :=
  Q.derivative * ellipticPoly a b + Polynomial.C (2 : K)⁻¹ * Q * (ellipticPoly a b).derivative

theorem main :
    (∀ (p : ℕ) [Fact p.Prime],
      (∀ a, IsAlgLaurent p a → IsDaggerLaurent p a) ∧
      (∀ a, IsDaggerLaurent p a → IsTateLaurent p a) ∧
      (∀ a, IsAlgLaurent p a → IsAlgLaurent p (logDeriv p a)) ∧
      (∀ a, IsDaggerLaurent p a → IsDaggerLaurent p (logDeriv p a)) ∧
      (∀ g, IsAlgLaurent p g →
        (g 0 = 0 ↔ ∃ f, IsAlgLaurent p f ∧ logDeriv p f = g)) ∧
      (∀ g, IsDaggerLaurent p g →
        (g 0 = 0 ↔ ∃ f, IsDaggerLaurent p f ∧ logDeriv p f = g)) ∧
      (∀ g, IsDaggerLaurent p g →
        ∃ a f, IsAlgLaurent p a ∧ IsDaggerLaurent p f ∧
          (∀ n, g n = a n + logDeriv p f n) ∧ a 0 = g 0) ∧
      (∃ g, IsTateLaurent p g ∧ g 0 = 0 ∧
        ¬ ∃ f, IsTateLaurent p f ∧ logDeriv p f = g)) ∧
    (∀ (K : Type) [Field K] [CharZero K] (a b : K),
      (Polynomial.C (27 * b) - Polynomial.C (18 * a) * Polynomial.X) * ellipticPoly a b +
        (Polynomial.C (6 * a) * Polynomial.X ^ 2 - Polynomial.C (9 * b) * Polynomial.X +
          Polynomial.C (4 * a ^ 2)) * (ellipticPoly a b).derivative =
        Polynomial.C (4 * a ^ 3 + 27 * b ^ 2) ∧
      (∀ P : Polynomial K, ∃! t : K × K × Polynomial K,
        P = Polynomial.C t.1 + Polynomial.C t.2.1 * Polynomial.X +
          ellipticDiff a b t.2.2)) ∧
    (∀ (K : Type) [Field K] (HB HG HT HB' HG' HT' : Type)
        [AddCommGroup HB] [Module K HB] [AddCommGroup HG] [Module K HG]
        [AddCommGroup HT] [Module K HT] [AddCommGroup HB'] [Module K HB']
        [AddCommGroup HG'] [Module K HG'] [AddCommGroup HT'] [Module K HT']
        (i : HB →ₗ[K] HG) (q : HG →ₗ[K] HT)
        (i' : HB' →ₗ[K] HG') (q' : HG' →ₗ[K] HT')
        (fB : HB →ₗ[K] HB') (fG : HG →ₗ[K] HG') (fT : HT →ₗ[K] HT'),
      Function.Injective i → Function.Surjective q →
      (∀ x, q x = 0 ↔ x ∈ LinearMap.range i) →
      Function.Injective i' → Function.Surjective q' →
      (∀ y, q' y = 0 ↔ y ∈ LinearMap.range i') →
      (∀ x, fG (i x) = i' (fB x)) →
      (∀ x, q' (fG x) = fT (q x)) →
      Function.Bijective fB → Function.Bijective fT →
      Function.Bijective fG) := by
  sorry

end OMA.S_mo_460457
