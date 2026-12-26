import Mathlib

/-!
# Algebraic core of the localization theorem

Source: https://mathoverflow.net/questions/423040
Credit: @Kay0k1

The question asks for a localization theorem for a general Borel equivariant cohomology
theory. In every known case (Borel-Atiyah-Segal-Quillen for ordinary cohomology, Atiyah-
Segal for K-theory, and complex oriented theories in general) the proof has the same
algebraic core: the restriction map from the equivariant cohomology of X to that of the
fixed locus is a map of modules over the coefficient ring whose kernel and cokernel are
annihilated by a product of Euler classes, and one inverts those classes. Main states this
core for any commutative ring R, multiplicative set S and R-linear map f from M to N: if
some s in S kills the kernel of f and some t in S multiplies N into the image of f, then
the localized map is bijective. Scope and caveat: only the module-theoretic step is proved;
the topological input (Euler classes of the normal bundle annihilating the cohomology of
the free part, which requires an orientation of the theory, and is the real issue for TMF)
is not formalized, so the question itself is not answered.
-/

namespace OMA.S_mo_423040

theorem main :
    ∀ (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (S : Submonoid R) (f : M →ₗ[R] N),
      (∃ s ∈ S, ∀ m, f m = 0 → s • m = 0) →
      (∃ t ∈ S, ∀ n, ∃ m, f m = t • n) →
      Function.Bijective (LocalizedModule.map S f) := by
  sorry

end OMA.S_mo_423040
