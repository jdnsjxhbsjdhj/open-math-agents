import OMAStatements.S_wp_selberg_s_1_4_conjecture
import Mathlib

-- Reduction wp-selberg-s-1-4-conjecture.R3 of Selberg's eigenvalue conjecture.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- This splits along the SPECTRAL DECOMPOSITION, not along a numeric threshold. The two existing
-- reductions both cut the eigenvalue range at a constant coming from a known bound (975/4096 from
-- Kim-Sarnak in R1, 6/25 in R2), which leaves both halves of the same analytic problem in place.
-- The split here is the structural one the subject actually uses: an L^2 eigenfunction with a
-- positive eigenvalue on a congruence quotient is a CUSP FORM, because the only non-cuspidal part
-- of the discrete spectrum for these groups is the constants, which have eigenvalue zero; and
-- Selberg's conjecture is a statement about Maass cusp forms. So H1 is the triviality of the
-- residual spectrum and H2 is the conjecture for cusp forms. The glue also performs the
-- normalisation to PRINCIPAL congruence subgroups, which neither existing reduction does: by
-- Mathlib's definition a congruence subgroup contains some Gamma N, and invariance under the
-- larger group gives invariance under Gamma N, so both hypotheses need only be stated for
-- Gamma N. That makes the two steps weaker than the target in three separate ways - principal
-- level, eigenvalue below 1/4 for H1, vanishing constant terms for H2 - and keeps the open content
-- in exactly one of them.

namespace OMA.R_wp_selberg_s_1_4_conjecture_R3

open MeasureTheory Complex
open scoped ContDiff MatrixGroups UpperHalfPlane

/-- **The residual spectrum is trivial: a positive eigenvalue forces a cusp form.** For every
level `N ≠ 0`, a smooth `Gamma N`-invariant eigenfunction that is square integrable on every
modular translate of the fundamental domain, with eigenvalue strictly between `0` and `1/4`, has
vanishing constant term at every cusp: for each `g` in `SL(2, ℤ)` and each height `y > 0` the
integral of `f` over one period of `g`-translated horocycle vanishes.

This is classical and is not part of the conjecture. For a congruence subgroup the discrete
spectrum of the hyperbolic Laplacian splits as the constants, with eigenvalue `0`, plus the Maass
cusp forms; the residues of Eisenstein series contribute only constants, so no square-integrable
eigenfunction with a positive eigenvalue can have a nonzero constant term at a cusp. The cusp is
reached as `g · ∞`, and the integrand is written through the Möbius action of `g` on `x + i y` so
that no auxiliary definition is needed. Integrating over a period of length `N` is legitimate at
every cusp because the width of each cusp of `Gamma N` divides `N`, so the integral is an integer
multiple of the constant term. -/
def H1 : Prop :=
  ∀ (N : ℕ), N ≠ 0 →
  ∀ (f : ℂ → ℂ) (eigenvalue : ℝ), 0 < eigenvalue → eigenvalue < 1 / 4 →
    ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∃ z : ℍ, f (z : ℂ) ≠ 0) →
    (∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ)) →
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) →
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) →
    ∀ (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      ∫ x in (0 : ℝ)..(N : ℝ),
        f ((((g 0 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 0 1 : ℤ) : ℂ)) /
          (((g 1 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 1 1 : ℤ) : ℂ))) = 0

/-- **Selberg's conjecture for cusp forms of principal level.** For every level `N ≠ 0`, a smooth
`Gamma N`-invariant square-integrable eigenfunction with positive eigenvalue whose constant term
vanishes at every cusp has eigenvalue at least `1/4`.

This is the whole open content. In the classical language it says that the Laplace eigenvalues of
Maass cusp forms on the principal congruence subgroup of level `N` have no exceptional values
below `1/4`, equivalently that the spectral parameter stays on the critical line, equivalently
that the local representations at every place are tempered. The best unconditional results are the
successive bounds `3/16` of Selberg, `21/100` of Luo-Rudnick-Sarnak, `6/25`, and `975/4096` of
Kim-Sarnak, which is where the existing reductions cut the range; none of them reaches `1/4`, and
the functoriality statements that would give it, symmetric power lifts beyond the fourth, are
themselves open. A prover should expect to need the Jacquet-Langlands correspondence and the
theory of automorphic L-functions, not an argument inside hyperbolic geometry. -/
def H2 : Prop :=
  ∀ (N : ℕ), N ≠ 0 →
  ∀ (f : ℂ → ℂ) (eigenvalue : ℝ), 0 < eigenvalue →
    ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∃ z : ℍ, f (z : ℂ) ≠ 0) →
    (∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ)) →
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) →
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) →
    (∀ (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      ∫ x in (0 : ℝ)..(N : ℝ),
        f ((((g 0 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 0 1 : ℤ) : ℂ)) /
          (((g 1 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 1 1 : ℤ) : ℂ))) = 0) →
    1 / 4 ≤ eigenvalue

theorem main : H1 → H2 → type_of% @OMA.S_wp_selberg_s_1_4_conjecture.main := by
  intro h1 h2 Γ hΓ f eigenvalue hpos hsmooth hne hinv hint heig
  obtain ⟨N, hN0, hle⟩ := hΓ
  have hinvN : ∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ) := by
    intro g z
    exact hinv ⟨(g : SL(2, ℤ)), hle g.2⟩ z
  by_cases hlt : eigenvalue < 1 / 4
  · have hcusp := h1 N hN0 f eigenvalue hpos hlt hsmooth hne hinvN hint heig
    exact h2 N hN0 f eigenvalue hpos hsmooth hne hinvN hint heig hcusp
  · exact not_lt.mp hlt

end OMA.R_wp_selberg_s_1_4_conjecture_R3
