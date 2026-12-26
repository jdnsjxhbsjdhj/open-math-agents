import OMAReductions.R_mo_308964_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_mo_308964_R1_H1_R1_H2_R1

open Filter UpperHalfPlane CongruenceSubgroup WeierstrassCurve
open scoped Topology
open scoped Classical in
open scoped Classical in
open IsDedekindDomain.HeightOneSpectrum
open scoped Classical in
open ModularGroup in

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 7 ≤ p → ∀ E : WeierstrassCurve ℤ,
    (E.map (Int.castRingHom ℚ)).IsElliptic →
    (∀ q : ℕ, ∀ [Fact q.Prime],
      HasGoodReduction ℤ_[q] (E.map (Int.castRingHom ℚ_[q])) ∨
      HasMultiplicativeReduction ℤ_[q] (E.map (Int.castRingHom ℚ_[q]))) →
    (∃ P : ((E.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ))).toAffine.Point,
      P ≠ 0 ∧ p • P = 0 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∃ a : ℕ,
        Affine.Point.map (W' := (E.map (Int.castRingHom ℚ)).toAffine) σ.toAlgHom P = a • P) →
    ∃ F : WeierstrassCurve ℚ, F.IsElliptic ∧
      (∃ U : F.toAffine.Point, U ≠ 0 ∧ p • U = 0) ∧
      ∃ φ : (E.map (Int.castRingHom ℚ)).toAffine.Point →+ F.toAffine.Point,
        ∀ P, φ P = 0 → p • P = 0

open scoped Classical in

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 7 ≤ p → ∀ E : WeierstrassCurve ℤ,
    (E.map (Int.castRingHom ℚ)).IsElliptic →
    (∀ q : ℕ, ∀ [Fact q.Prime],
      HasGoodReduction ℤ_[q] (E.map (Int.castRingHom ℚ_[q])) ∨
      HasMultiplicativeReduction ℤ_[q] (E.map (Int.castRingHom ℚ_[q]))) →
    (∃ P : ((E.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ))).toAffine.Point,
      P ≠ 0 ∧ p • P = 0 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∃ a : ℕ,
        Affine.Point.map (W' := (E.map (Int.castRingHom ℚ)).toAffine) σ.toAlgHom P = a • P) →
    ∃ F : WeierstrassCurve ℚ, F.IsElliptic ∧
      (∃ U : F.toAffine.Point, U ≠ 0 ∧ p • U = 0) ∧
      ∃ φ : (E.map (Int.castRingHom ℚ)).toAffine.Point →+ F.toAffine.Point,
        ∀ P, φ P = 0 → p • P = 0

open scoped Classical in

theorem main : H1 → H2 → OMA.R_mo_308964_R1_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_mo_308964_R1_H1_R1_H2_R1
