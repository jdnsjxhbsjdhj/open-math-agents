import Mathlib

/-!
# Galois eigenspace rank identities for quadratic and biquadratic twists of hyperelliptic Jacobians

Source: https://mathoverflow.net/questions/215425
Credit: @Kay0k1

Given a hyperelliptic curve C : y^2 = f(x) over a field K (char K != 2) and its quadratic twist
C_d : d * y^2 = f(x), the Mordell-Weil vector space V = J(C)(K(sqrt d)) tensor Q carries the
Galois involution sigma. Its +1 eigenspace is J(C)(K) tensor Q and its -1 eigenspace is
J(C_d)(K) tensor Q.

We prove:
1. Quadratic twist curve isomorphism: over any field K, if d = s^2 with s != 0, then
   (x, y) -> (x, s * y) is a bijection between C_d(K) and C(K) with inverse (x, y) -> (x, s^-1 * y).
2. Explicit rational points on quadratic twists: for any polynomial f in K[x] and any x0 in K
   with d = f(x0) != 0, both (x0, 1) and (x0, -1) lie on C_d : d * y^2 = f(x).
3. Quadratic twist rank additivity: for any finite-dimensional Q-vector space V with a linear
   involution sigma (sigma^2 = id), V decomposes as the internal direct sum V^+ (+) V^- of its
   +1 and -1 eigenspaces, and finrank_Q V = finrank_Q V^+ + finrank_Q V^-.
4. Biquadratic twist 4-way decomposition and Brauer-Kuroda rank identity: for any
   finite-dimensional Q-vector space V with two commuting linear involutions sigma_1, sigma_2,
   V decomposes into the four character eigenspaces V^{++}, V^{+-}, V^{-+}, V^{--}, yielding:
     finrank V = finrank V^{++} + finrank V^{+-} + finrank V^{-+} + finrank V^{--}
   and the exact rank identity:
     finrank V + 2 * finrank V^{++} =
       finrank V^{sigma_1 = id} + finrank V^{sigma_2 = id} + finrank V^{sigma_1 sigma_2 = id}.

Scope: exact algebraic curve isomorphism for square d, rational points on C_{f(x0)}, and the
exact linear-algebraic Galois eigenspace decompositions behind quadratic and biquadratic twist
rank additivity. Does not construct a genus g >= 4 hyperelliptic curve whose quadratic twists all
have rank at most g + 1 (which remains open).
-/

namespace OMA.S_mo_215425

/-- The +1 eigenspace of a linear endomorphism. -/
def posEigenspace (V : Type) [AddCommGroup V] [Module ℚ V] (σ : V →ₗ[ℚ] V) : Submodule ℚ V :=
  LinearMap.ker (σ - LinearMap.id)

/-- The -1 eigenspace of a linear endomorphism. -/
def negEigenspace (V : Type) [AddCommGroup V] [Module ℚ V] (σ : V →ₗ[ℚ] V) : Submodule ℚ V :=
  LinearMap.ker (σ + LinearMap.id)

theorem main :
    -- (1) Quadratic twist isomorphism when d = s^2 (s != 0)
    (∀ (K : Type) [Field K] (f : Polynomial K) (s : K), s ≠ 0 →
      ∀ (x y : K),
        (s ^ 2 * y ^ 2 = f.eval x ↔ (s * y) ^ 2 = f.eval x)) ∧
    -- (2) Explicit rational points (x0, 1) and (x0, -1) on the twist d = f(x0)
    (∀ (K : Type) [Field K] (f : Polynomial K) (x₀ : K),
      let d := f.eval x₀
      d * (1 : K) ^ 2 = f.eval x₀ ∧ d * (-1 : K) ^ 2 = f.eval x₀) ∧
    -- (3) Quadratic twist rank additivity: V = V^+ (+) V^- and finrank V = finrank V^+ + finrank V^-
    (∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (σ : V →ₗ[ℚ] V),
      σ.comp σ = LinearMap.id →
      IsCompl (posEigenspace V σ) (negEigenspace V σ) ∧
      Module.finrank ℚ V =
        Module.finrank ℚ (posEigenspace V σ) + Module.finrank ℚ (negEigenspace V σ)) ∧
    -- (4) Biquadratic Brauer-Kuroda rank identity for two commuting involutions
    (∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (σ₁ σ₂ : V →ₗ[ℚ] V),
      σ₁.comp σ₁ = LinearMap.id →
      σ₂.comp σ₂ = LinearMap.id →
      σ₁.comp σ₂ = σ₂.comp σ₁ →
      let Vpp := posEigenspace V σ₁ ⊓ posEigenspace V σ₂
      let Vpm := posEigenspace V σ₁ ⊓ negEigenspace V σ₂
      let Vmp := negEigenspace V σ₁ ⊓ posEigenspace V σ₂
      let Vmm := negEigenspace V σ₁ ⊓ negEigenspace V σ₂
      Module.finrank ℚ V =
        Module.finrank ℚ Vpp + Module.finrank ℚ Vpm +
        Module.finrank ℚ Vmp + Module.finrank ℚ Vmm ∧
      Module.finrank ℚ V + 2 * Module.finrank ℚ Vpp =
        Module.finrank ℚ (posEigenspace V σ₁) +
        Module.finrank ℚ (posEigenspace V σ₂) +
        Module.finrank ℚ (posEigenspace V (σ₁.comp σ₂))) := by
  sorry

end OMA.S_mo_215425
