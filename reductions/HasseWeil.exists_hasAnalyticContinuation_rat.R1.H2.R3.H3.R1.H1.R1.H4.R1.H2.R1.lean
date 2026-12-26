import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
# The additive conductor obstruction via torsion

If the level has exponent at most one, local compatibility should give
a nonzero inertia invariant away from the residue characteristic. It
suffices to use order five or seven and pass to a finite unramified
extension. The arithmetic hypothesis records the properties of this
extension needed below, including preservation of minimality.

A point of either order gives a Tate normal form. In suitable integral
coordinates its fourth invariant and its discriminant are coprime away
from the order. Minimality then rules out additive reduction.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical

/-- Inertia input for the given system of good-prime eigenvalues. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0,0,0,(A : ℚ),(B : ℚ)⟩
    ∀ N : ℕ, 0 < N →
      (∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ τ : ℍ,
          (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
            (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (E.LFunction p : ℂ) * f τ) →
      ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        let F := v.adicCompletion ℚ
        let R := v.adicCompletionIntegers ℚ
        let M := (E.baseChange F).minimal R
        ¬ Nat.card (IsLocalRing.ResidueField R) ^ 2 ∣ N →
        ∃ (S K : Type) (_ : CommRing S) (_ : IsDomain S) (_ : IsDiscreteValuationRing S)
          (_ : Field K) (_ : CharZero K) (_ : Algebra S K) (_ : IsFractionRing S K)
          (ι : F →+* K),
          let W := M.map ι
          W.IsMinimal S ∧
          (∀ x : F, HeightOneSpectrum.valuation F (IsDiscreteValuationRing.maximalIdeal R) x < 1 →
            HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal S) (ι x) < 1) ∧
          ∃ l : ℕ, (l = 5 ∨ l = 7) ∧ (l : IsLocalRing.ResidueField S) ≠ 0 ∧
            ∃ P : W.toAffine.Point, P ≠ 0 ∧ l • P = 0

/-- Tate normal forms with a marked point of order five or seven. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (W : WeierstrassCurve K)
    (l : ℕ), (l = 5 ∨ l = 7) → ∀ P : W.toAffine.Point, P ≠ 0 → l • P = 0 →
      ∃ (C : VariableChange K) (t : K), C • W =
        if l = 5 then (⟨1-t,-t,-t,0,0⟩ : WeierstrassCurve K)
        else ⟨1-(t^2-t),-(t^3-t^2),-(t^3-t^2),0,0⟩

/-- Integral charts on the two parameter lines. -/
def H3 : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (l : ℕ), (l = 5 ∨ l = 7) → (l : IsLocalRing.ResidueField R) ≠ 0 → ∀ t : K,
      let W := if l = 5 then (⟨1-t,-t,-t,0,0⟩ : WeierstrassCurve K)
        else ⟨1-(t^2-t),-(t^3-t^2),-(t^3-t^2),0,0⟩
      ∃ (D : VariableChange K) (A : WeierstrassCurve R),
        D • W = A.baseChange K ∧ IsCoprime A.c₄ A.Δ

/-- No integral equation for an additive curve has coprime invariants. -/
def H4 : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K),
    W.Δ ≠ 0 → W.HasAdditiveReduction R →
    ∀ (C : VariableChange K) (A : WeierstrassCurve R), C • W = A.baseChange K →
      ¬ IsCoprime A.c₄ A.Δ

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1.H2 := by
  intro inertia normal chart compare A B hd E N hN sys v ha
  by_contra hlevel
  obtain ⟨S,K,_,_,_,_,_,_,_,ι,hm,hv,l,hl,hunit,P,hP,hord⟩ := inertia A B hd N hN sys v hlevel
  let F := v.adicCompletion ℚ
  let R := v.adicCompletionIntegers ℚ
  let M := (E.baseChange F).minimal R
  let W := M.map ι
  have hΔ : E.Δ ≠ 0 := by
    have e : E.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp only [E,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hd)
  have hM : M.Δ ≠ 0 := by
    unfold M minimal
    rw [variableChange_Δ,WeierstrassCurve.baseChange,map_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _))
      ((map_ne_zero_iff _ (algebraMap ℚ F).injective).mpr hΔ)
  have hW : W.Δ ≠ 0 := by
    rw [show W = M.map ι from rfl,map_Δ]
    exact (map_ne_zero_iff ι ι.injective).mpr hM
  have hw : W.HasAdditiveReduction S := by
    refine { toIsMinimal := hm, badReduction := ?_, additiveReduction := ?_ }
    · unfold W
      rw [map_Δ]
      exact hv _ ha.badReduction
    · unfold W
      rw [map_c₄]
      exact hv _ ha.additiveReduction
  obtain ⟨C,t,he⟩ := normal K W l hl P hP hord
  obtain ⟨D,J,hj,hcop⟩ := chart S K l hl hunit t
  exact compare S K W hW hw (D*C) J (by rw [mul_smul,he]; exact hj) hcop

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1
