import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# An inertia-fixed point over an unramified local extension

A degree-one prime count transfers unipotence of the modular action to
an orbit of torsion points. The fixed point descends to the inertia
field. Completing there preserves the value group. Galois conjugates
in this extension can be distinguished in the residue field.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup IsDiscreteValuationRing Ideal
open scoped Classical WithZero

private lemma least (a : ℤᵐ⁰) (ha : 1 < a) : WithZero.exp (1 : ℤ) ≤ a := by
  have hz := (zero_lt_one.trans ha).ne'
  have h : 0 < WithZero.log a :=
    (WithZero.lt_log_iff_exp_lt hz).mpr (by simpa using ha)
  exact (WithZero.le_log_iff_exp_le hz).mp (by omega)

/-- Equivalent surjective valuations into the discrete value group agree. -/
private lemma normalized {F : Type} [Field F] {u v : Valuation F ℤᵐ⁰}
    (hu : Function.Surjective u) (hv : Function.Surjective v)
    (h : u.IsEquiv v) (z : F) : u z = v z := by
  obtain ⟨x, hx⟩ := hu (WithZero.exp 1)
  obtain ⟨y, hy⟩ := hv (WithZero.exp 1)
  have hp : (1 : ℤᵐ⁰) < WithZero.exp 1 := by
    simpa using (WithZero.exp_lt_exp.mpr (show (0 : ℤ) < 1 by decide))
  have he : v x = WithZero.exp 1 := by
    refine le_antisymm ?_ (least _ (h.one_lt_iff_one_lt.mp (hx.symm ▸ hp)))
    rw [← hy, ← h.le_iff_le, hx]
    exact least _ (h.one_lt_iff_one_lt.mpr (hy.symm ▸ hp))
  by_cases h0 : u z = 0
  · exact h0.trans (h.eq_zero.mp h0).symm
  let n := WithZero.log (u z)
  have pow : WithZero.exp (1 : ℤ) ^ n = u z := by
    rw [← WithZero.exp_zsmul, smul_eq_mul, mul_one]
    exact WithZero.exp_log h0
  have hzx : u z = u (x ^ n) := by rw [map_zpow₀, hx, pow]
  rw [h.eq_iff.mp hzx, map_zpow₀, he, pow]

private lemma dvr (D : Type) [Field D] [NumberField D] (v : HeightOneSpectrum (𝓞 D)) (z : v.adicCompletion D) :
    Valued.v z = (maximalIdeal (v.adicCompletionIntegers D)).valuation (v.adicCompletion D) z := by
  let R := v.adicCompletionIntegers D
  let F := v.adicCompletion D
  refine normalized (v.valuedAdicCompletion_surjective D)
    ((maximalIdeal R).valuation_surjective F) ?_ z
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  constructor
  · intro h
    exact (maximalIdeal R).valuation_le_one (⟨x,h⟩ : R)
  · intro h
    obtain ⟨r, rfl⟩ := exists_lift_of_le_one h
    exact r.2

def H1 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ a : ℕ → ℤ,
    ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 →
    (∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ τ : ℍ,
      (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
        (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
        (a q : ℂ) * f τ) →
    ∀ v : HeightOneSpectrum (𝓞 ℚ),
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    ¬ Nat.card k ^ 2 ∣ N →
    ∃ (l : ℕ) (_ : Fact l.Prime), (l = 5 ∨ l = 7) ∧ (l : k) ≠ 0 ∧
    ∀ (D : Type) [Field D] [NumberField D],
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
      (τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l))
      (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal),
      (∀ i ∈ Q.inertia (L ≃ₐ[ℚ] L), (τ i).trace = 2 ∧ (τ i).det = 1) ∧
      ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        (τ g).trace = (a q : ZMod l) ∧ (τ g).det = (q : ZMod l)

def H2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    let E := W.baseChange ℚ
    ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (l : ℕ) [Fact l.Prime], l = 5 ∨ l = 7 →
    (∀ (D : Type) [Field D] [NumberField D],
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
      (τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l))
      (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal),
      (∀ i ∈ Q.inertia (L ≃ₐ[ℚ] L), (τ i).trace = 2 ∧ (τ i).det = 1) ∧
      ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        (τ g).trace = (E.LFunction q : ZMod l) ∧ (τ g).det = (q : ZMod l)) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : DecidableEq L)
      (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal)
      (P : (E.baseChange L).toAffine.Point), P ≠ 0 ∧ l • P = 0 ∧
      ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), Affine.Point.map (W' := E.toAffine) σ.toAlgHom P = P

def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) (l : ℕ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal]
    (P : (E.baseChange L).toAffine.Point), P ≠ 0 → l • P = 0 →
      (∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), Affine.Point.map (W' := E.toAffine) σ.toAlgHom P = P) →
    let F := v.adicCompletion ℚ
    let R := v.adicCompletionIntegers ℚ
    let M := (E.baseChange F).minimal R
    (l : IsLocalRing.ResidueField R) ≠ 0 →
    ∃ (D : Type) (_ : Field D) (_ : NumberField D) (w : HeightOneSpectrum (𝓞 D))
      (_ : Algebra F (w.adicCompletion D)) (_ : FiniteDimensional F (w.adicCompletion D)),
      let K := w.adicCompletion D
      (∀ x, Valued.v (algebraMap F K x) = Valued.v x) ∧
      (∀ (σ : K ≃ₐ[F] K) x, Valued.v (σ x) = Valued.v x) ∧
      (l : IsLocalRing.ResidueField (w.adicCompletionIntegers D)) ≠ 0 ∧
      ∃ T : (M.map (algebraMap F K)).toAffine.Point, T ≠ 0 ∧ l • T = 0

def H4 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (D : Type) [Field D] [NumberField D]
    (w : HeightOneSpectrum (𝓞 D))
    [Algebra (v.adicCompletion ℚ) (w.adicCompletion D)]
    [FiniteDimensional (v.adicCompletion ℚ) (w.adicCompletion D)],
    let F := v.adicCompletion ℚ
    let K := w.adicCompletion D
    (∀ x, Valued.v (algebraMap F K x) = Valued.v x) →
    IsGalois F K ∧ ∀ σ τ : K ≃ₐ[F] K, σ ≠ τ →
      ∃ x, Valued.v x ≤ 1 ∧ Valued.v (σ x - τ x) = 1


set_option maxHeartbeats 1100000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro modular fixed transport normal A B hd E N hN form v F R M hv
  obtain ⟨f,hf,he⟩ := form
  obtain ⟨l,hprime,hl,hlk,hs⟩ := modular N hN E.LFunction f hf he v hv
  let W : WeierstrassCurve ℤ := ⟨0,0,0,A,B⟩
  have hw : W.Δ ≠ 0 := by
    have h : W.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
      simp [W, Δ, b₂, b₄, b₆, b₈]
      <;> ring
    rw [h]
    exact mul_ne_zero (by decide) hd
  have hE : E = W.baseChange ℚ := by simp [E,W,baseChange,WeierstrassCurve.map]
  rw [hE] at hs
  obtain ⟨L,fL,nL,gL,dL,Q,hQ,hvQ,P,hP,hT,hfix⟩ := fixed W hw v l hl hs
  obtain ⟨D,fD,nD,w,alg,fin,hbase,ha,hlw,point⟩ :=
    transport (W.baseChange ℚ) v l L Q P hP hT hfix hlk
  let K := w.adicCompletion D
  let S := w.adicCompletionIntegers D
  haveI : CharZero K := charZero_of_injective_ringHom (algebraMap D K).injective
  obtain ⟨hg,hsep⟩ := normal v D w hbase
  refine ⟨S,K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,alg,fin,hg,?_,?_,?_,l,hl,hlw,?_⟩
  · intro x
    exact (dvr D w _).symm.trans ((hbase x).trans (dvr ℚ v x))
  · intro σ x
    exact (dvr D w _).symm.trans ((ha σ x).trans (dvr D w x))
  · intro σ τ h
    obtain ⟨x,hx,heq⟩ := hsep σ τ h
    exact ⟨x, (dvr D w x) ▸ hx, (dvr D w _).symm.trans heq⟩
  · unfold M
    rw [hE]
    exact point

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
