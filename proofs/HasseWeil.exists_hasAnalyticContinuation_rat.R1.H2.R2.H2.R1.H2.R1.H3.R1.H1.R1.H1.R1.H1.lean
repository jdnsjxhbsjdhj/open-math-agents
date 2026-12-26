import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1
-- Credit: @drdedge

/-!
# A residue map with kernel Q

The quotient by Q is algebraic over the prime field. The residue field of the
p-adic integers is that prime field, so the quotient embeds into its algebraic closure.
-/


open IsDedekindDomain NumberField Rat.HeightOneSpectrum

set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro v Q hQ hO
  let B := integralClosure ℤ (AlgebraicClosure ℚ)
  let p := primesEquiv v
  let fact : Fact p.val.Prime := ⟨p.property⟩
  let P := Ideal.span {((primesEquiv v).val : ℤ)}
  let hP : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp p.property).irreducible
  let hmax : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q P
  let fP := Ideal.Quotient.field P
  let fQ := Ideal.Quotient.field Q
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
  let K := AlgebraicClosure k
  let e := IsLocalRing.ResidueField.mapAlgEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let e' := e.toRingEquiv.trans (PadicInt.residueField (p := p.val))
  let g : ℤ ⧸ P →+* K := (algebraMap k K).comp
    (e'.symm.toRingHom.comp (Int.quotientSpanNatEquivZMod p.val).toRingHom)
  let alg : Algebra (ℤ ⧸ P) K := g.toAlgebra
  let t1 : Module.IsTorsionFree (ℤ ⧸ P) (B ⧸ Q) := DivisionSemiring.to_moduleIsTorsionFree
  let t2 : Module.IsTorsionFree (ℤ ⧸ P) K := DivisionSemiring.to_moduleIsTorsionFree
  let φ := IsAlgClosed.lift (R := ℤ ⧸ P) (S := B ⧸ Q) (M := K)
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  rw [RingHom.ker_comp_of_injective _ φ.toRingHom.injective, Ideal.mk_ker]

