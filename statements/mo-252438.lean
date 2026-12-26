import Mathlib

open Polynomial

/- Suslin and Voevodsky, Theorem 6.8, for Z the affine line and S the spectrum of an integrally closed domain R with fraction field K. An effective zero cycle of degree d over the generic point is a monic polynomial over K. Its closure is finite over S exactly when its roots are integral over R, and then it is an R point of Sym^d(A^1) = A^d. Normality also gives divisibility stability, which is why p-power multiplicities cause no new points. -/
namespace OMA.S_mo_252438

theorem main : ∀ (R K L : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [IsAlgClosed L]
    [Algebra R L] [Algebra K L] [IsScalarTower R K L],
    (∀ P : K[X], P.Monic →
      ((∀ a ∈ (P.map (algebraMap K L)).roots, IsIntegral R a) ↔
        ∃! Q : R[X], Q.map (algebraMap R K) = P)) ∧
    (∀ Q : R[X], Q.Monic → Module.Free R (R[X] ⧸ Ideal.span {Q}) ∧
      Module.finrank R (R[X] ⧸ Ideal.span {Q}) = Q.natDegree) ∧
    (∀ P : K[X], P.Monic → ∀ n : ℕ, n ≠ 0 →
      (∃ Q : R[X], Q.map (algebraMap R K) = P ^ n) →
        ∃ Q : R[X], Q.map (algebraMap R K) = P) := by
  sorry

end OMA.S_mo_252438
