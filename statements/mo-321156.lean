import Mathlib

/- Algebraic geometry over the surreal and surcomplex numbers.

   The surreal numbers form a real closed field (a proper class, i.e. a field in a larger universe), and the
   surcomplex numbers are its quadratic extension by a square root of -1. The theorem shows that for every real
   closed field R, of any universe, every quadratic extension K of R is algebraically closed, such a K exists, and
   Hilbert's Nullstellensatz holds over K: the polynomials vanishing on the zero set of an ideal I are exactly the
   radical of I. So classical affine algebraic geometry applies verbatim over the surcomplex numbers, and real
   algebraic geometry over real closed fields applies to the surreals.

   Scope: the construction of the surreals and the proof that they are real closed are not part of this file;
   real closedness is the hypothesis. -/
universe u v

namespace OMA.S_mo_321156

open Polynomial

theorem main :
    ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R],
      (∃ (K : Type u) (_ : Field K) (_ : Algebra R K), Module.finrank R K = 2) ∧
      ∀ (K : Type u) [Field K] [Algebra R K], Module.finrank R K = 2 →
        IsAlgClosed K ∧
        ∀ (σ : Type v) [Finite σ] (I : Ideal (MvPolynomial σ K)),
          MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) = I.radical := by
  sorry

end OMA.S_mo_321156
