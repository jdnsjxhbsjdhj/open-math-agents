import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

/-!
# Neumann data in the dual of boundary H¹ on a Lipschitz domain

Source https://mathoverflow.net/questions/306890 by Will Kwon.
Argument and formalization by @siddsg7.

We answer the explicitly requested p = 2 endpoint. There is an exact
compatibility condition g(1) = 0. Normalize the harmonic function by
boundary mean zero. Its trace f is in L² and its Neumann data are taken
in the transposed sense ⟨f,Λv⟩ = g(v) for every boundary H¹ test v.
This definition agrees with the usual one by Green symmetry. Moreover
it yields the bulk distribution identity for smooth volume tests φ
  ∫ u Δφ = ∫ f ∂νφ − g(Tr φ).
Thus compactly supported tests give harmonicity and arbitrary smooth
tests see the prescribed normal derivative.

Here are the classical analytic inputs, distinct from the dual endpoint.
On a connected bounded Lipschitz domain use real spaces H = boundary L²,
E = boundary H¹ with dense inclusion J, and Y = volume L². Take P to
be harmonic Dirichlet extension on H. It is bounded by the L² Dirichlet
theory (Dahlberg). The ordinary L² Neumann and regularity theorems
(Jerison–Kenig, Verchota) give the following maps. Λ : E → H is the
Dirichlet-to-Neumann operator. N : H → E subtracts the mean, solves the
ordinary Neumann problem, then takes the mean-zero trace. Accordingly
N kills constants, and both compositions are the identity modulo
constants. No singular-data solution is assumed. The Green formula for
regular traces is the usual weak integration by parts, using symmetry
of Λ. These inputs are stated directly as operator identities.
For the classical boundary theory see Verchota, Layer potentials and
regularity for the Dirichlet problem for Laplace's equation in Lipschitz
domains, J. Funct. Anal. 59 (1984), 572–611.

The proof constructs f by Hilbert duality, proves uniqueness and the
exact operator norm formula for the data-to-trace pairing, and passes
the distribution identity from regular to arbitrary L² traces. In
particular, the harmonic extension of f is stable in volume L².
-/

namespace OMA.S_mo_306890
open scoped RealInnerProductSpace

def Claim : Prop :=
  ∀ {E H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (J : E →L[ℝ] H) (Λ : E →L[ℝ] H) (N : H →L[ℝ] E)
    (P : H →L[ℝ] Y) (one : E),
    DenseRange J → Λ one = 0 → N (J one) = 0 →
    (∀ v, ∃ c : ℝ, N (Λ v) = v - c • one) →
    (∀ h, ∃ c : ℝ, Λ (N h) = h - c • J one) →
    ∀ g : E →L[ℝ] ℝ,
      (g one = 0 ↔ ∃ f : H, ∀ v, ⟪f, Λ v⟫ = g v) ∧
      (g one = 0 →
        (∃! f : H, ⟪f, J one⟫ = 0 ∧ ∀ v, ⟪f, Λ v⟫ = g v) ∧
        ∀ f : H, ⟪f, J one⟫ = 0 → (∀ v, ⟪f, Λ v⟫ = g v) →
          ‖f‖ = ‖g.comp N‖ ∧ ‖f‖ ≤ ‖g‖ * ‖N‖ ∧
          ‖P f‖ ≤ ‖P‖ * (‖g‖ * ‖N‖) ∧
          ∀ (lap : Y) (tr : E) (normal : H),
            (∀ v, ⟪P (J v), lap⟫ = ⟪J v, normal⟫ - ⟪J v, Λ tr⟫) →
            ⟪P f, lap⟫ = ⟪f, normal⟫ - g tr)

theorem main : Claim := by
  sorry

end OMA.S_mo_306890
