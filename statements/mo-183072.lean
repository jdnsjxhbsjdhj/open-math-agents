import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Fourier expansions of newforms at width-1 cusps

Formalizes the first question of MathOverflow 183072:
for a normalized newform `f` of even weight `k ≥ 2` and level `N` on `Γ₀(N)`,
and a matrix `α ∈ SL(2, ℤ)` whose cusp `α(∞)` has width `1` in `Γ₀(N)` with
nonzero leading coefficient `a₁(f ∣[k] α) ≠ 0`, must every Fourier coefficient
of `a₁(f ∣[k] α)⁻¹ • (f ∣[k] α)` be an algebraic integer?

Source: https://mathoverflow.net/questions/183072
-/

open scoped MatrixGroups ModularForm

namespace OMA.S_mo_183072

/-- The congruence subgroup `Γ₀(N)` embedded in `GL(2, ℝ)`. -/
abbrev Gamma0GL (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))

/-- A cusp form `f ∈ S_k(Γ₀(N))` is a normalized simultaneous Hecke eigenform
for all Hecke operators `T_m` (`m ≥ 1`) when `a₁(f) = 1` and its Fourier
coefficients at `∞` satisfy the Hecke multiplicative relation for all `m, n ≥ 1`. -/
def IsNormalizedHeckeEigenform (N k : ℕ) (f : CuspForm (Gamma0GL N) (k : ℤ)) : Prop :=
  (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff 1 = 1 ∧
  ∀ m n : ℕ, 0 < m → 0 < n →
    (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff m *
      (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff n =
    ∑ d ∈ (Nat.gcd m n).divisors with Nat.Coprime d N,
      (d : ℂ) ^ (k - 1) *
        (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff (m * n / d ^ 2)

/-- A cusp form `f ∈ S_k(Γ₀(N))` lies in the old subspace `S_k^{old}(Γ₀(N))`
if it is a `ℂ`-linear combination of forms `τ ↦ h(d · τ)` arising from proper
divisors `M ∣ N` (`0 < M < N`), `d > 0` with `M * d ∣ N`, and `h ∈ S_k(Γ₀(M))`. -/
def IsOldform (N k : ℕ) (f : CuspForm (Gamma0GL N) (k : ℤ)) : Prop :=
  (f : UpperHalfPlane → ℂ) ∈ Submodule.span ℂ
    { g : UpperHalfPlane → ℂ |
      ∃ (M d : ℕ), 0 < M ∧ M < N ∧ 0 < d ∧ M * d ∣ N ∧
        ∃ h : CuspForm (Gamma0GL M) (k : ℤ),
          ∀ τ τ' : UpperHalfPlane, (τ' : ℂ) = (d : ℂ) * (τ : ℂ) → g τ = h τ' }

/-- A normalized newform in `S_k^{new}(Γ₀(N))`: a normalized simultaneous Hecke
eigenform for all `T_m` (`m ≥ 1`) that does not lie in the old subspace.
By Atkin-Lehner strong multiplicity one, this is equivalent to lying in the
Petersson-orthogonal complement of the old subspace. -/
def IsNewform (N k : ℕ) (f : CuspForm (Gamma0GL N) (k : ℤ)) : Prop :=
  IsNormalizedHeckeEigenform N k f ∧ ¬ IsOldform N k f

/-- A matrix `α ∈ SL(2, ℤ)` represents a cusp of width `1` for `Γ₀(N)` when
`α * T * α⁻¹ ∈ Γ₀(N)`, so `f ∣[k] α` has strict period `1`. -/
def IsWidthOneCusp (N : ℕ) (α : SL(2, ℤ)) : Prop :=
  α * ModularGroup.T * α⁻¹ ∈ CongruenceSubgroup.Gamma0 N

/-- Does every normalized newform `f ∈ S_k^{new}(Γ₀(N))` expanded at every
width-1 cusp `α` with `a₁(f ∣[k] α) ≠ 0` have algebraic-integer normalized
Fourier coefficients `a_n(f ∣[k] α) / a₁(f ∣[k] α)`? -/
theorem main :
    ∀ (N k : ℕ), 0 < N → 2 ≤ k → Even k →
    ∀ (f : CuspForm (Gamma0GL N) (k : ℤ)), IsNewform N k f →
    ∀ (α : SL(2, ℤ)), IsWidthOneCusp N α →
    let g : UpperHalfPlane → ℂ := (f : UpperHalfPlane → ℂ) ∣[(k : ℤ)] α
    (UpperHalfPlane.qExpansion 1 g).coeff 1 ≠ 0 →
    ∀ n : ℕ, IsIntegral ℤ ((UpperHalfPlane.qExpansion 1 g).coeff n /
      (UpperHalfPlane.qExpansion 1 g).coeff 1) := by
  sorry

end OMA.S_mo_183072
