import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Can you glue the Betti $X_{\mathrm{B}}$ and de Rham stacks $X_{\mathrm{dR}}$ together?

Source: https://mathoverflow.net/questions/476738

Given a smooth proper complex algebraic variety $X$ of genus $\ge 1$ (for example,
an elliptic curve $E$), this problem asks whether one can glue the de Rham stack
$X_{\mathrm{dR}}$ at the origin and the Betti stack $X_{\mathrm{B}}$ elsewhere into
a family $\pi : X_{\mathrm{dR},\mathrm{B}} \to S$ inducing Riemann–Hilbert.

Restricting the induced moduli of rank-$1$ local systems to a complete DVR $R$
with uniformizer $\pi$, residue field $k$ of characteristic $0$, and fraction field
$K$ yields an obstruction:
1. On the de Rham special fiber, the universal vector extension
   $E^\natural \to E$ is a non-split $\mathbb{G}_a$-torsor over a base with only
   constant global regular functions, so in characteristic $0$ its ring of global
   regular functions $S = H^0(E^\natural, \mathcal{O})$ consists solely of constants
   $k$.
2. For a flat, $\pi$-adically separated family over the complete DVR $R$ whose
   special fiber has $H^0(\mathcal{M}_0, \mathcal{O}) = k$, global sections are
   rigid: $A = H^0(\mathcal{M}, \mathcal{O}) = R$.
3. Localizing at $\pi$ (flat base change to the generic fiber) forces
   $B = H^0(\mathcal{M}_\eta, \mathcal{O}) = K$, contradicting the Betti moduli
   space $\mathcal{M}_{\mathrm{B}}(E, 1) \cong \mathbb{G}_m^2$ whose coordinate
   ring is the Laurent polynomial algebra $K[x_1^{\pm 1}, x_2^{\pm 1}]$.
-/

namespace OMA.S_mo_476738

/-- Algebraic data of the ring of global regular functions `S = H⁰(T, 𝒪_T)` on a
non-split `𝔾_a`-torsor `T → B` over a `k`-variety `B` with `H⁰(B, 𝒪_B) = k`
(such as the universal vector extension `E^♮ → E` of an elliptic curve). -/
structure GaTorsorRing (k : Type*) [Field k] (S : Type*) [CommRing S] [Algebra k S] where
  /-- The algebraic `𝔾_a`-coaction `f ↦ (t, w) ↦ f(t + w)`. -/
  coact : S →ₐ[k] Polynomial S
  /-- Counit axiom: acting by `0` is the identity. -/
  coact_zero : ∀ f : S, (coact f).eval 0 = f
  /-- Coassociativity: `(t + w₁) + w₂ = t + (w₁ + w₂)`. -/
  coact_assoc : ∀ f : S,
    Polynomial.map coact.toRingHom (coact f) =
      (coact f).eval₂ (Polynomial.C.comp Polynomial.C)
        (Polynomial.C Polynomial.X + Polynomial.X)
  /-- `𝔾_a`-invariant global functions lie in `k = H⁰(B, 𝒪_B)`. -/
  inv_eq_const : ∀ f : S, coact f = Polynomial.C f → ∃ c : k, f = algebraMap k S c
  /-- The `𝔾_a`-torsor does not split algebraically (no equivariant `h` with
  `h(t + w) = h(t) + w`). -/
  non_split : ¬ ∃ h : S, coact h = Polynomial.C h + Polynomial.X

/-- Obstruction to degenerating the Betti rank-1 moduli space `𝔾_m²` to the
de Rham universal vector extension `E^♮` over a complete DVR of residue
characteristic `0`. -/
theorem main :
    ∀ {R k K : Type*}
      [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      (π : R) (_hπ : Irreducible π)
      [IsAdicComplete (Ideal.span {π}) R]
      [Field k] [CharZero k]
      (q : R →+* k) (_hq_surj : Function.Surjective q)
      (_hq_ker : ∀ r : R, q r = 0 → ∃ d : R, r = π * d)
      [Field K] [Algebra R K] [IsFractionRing R K]
      {A S B : Type*}
      [CommRing A] [Algebra R A]
      [CommRing S] [Algebra k S]
      [CommRing B] [Algebra R B] [Algebra A B] [Algebra K B]
      [IsScalarTower R A B] [IsScalarTower R K B]
      (ρ : A →+* S),
      (∀ r : R, ρ (algebraMap R A r) = algebraMap k S (q r)) →
      (∀ a : A, ρ a = 0 → ∃ b : A, a = algebraMap R A π * b) →
      (∀ a : A, (∀ n : ℕ, ∃ b : A, a = algebraMap R A (π ^ n) * b) → a = 0) →
      GaTorsorRing k S →
      IsLocalization.Away (algebraMap R A π) B →
      Nonempty (B ≃ₐ[K] AddMonoidAlgebra K (Fin 2 → ℤ)) →
      False := by
  sorry

end OMA.S_mo_476738
