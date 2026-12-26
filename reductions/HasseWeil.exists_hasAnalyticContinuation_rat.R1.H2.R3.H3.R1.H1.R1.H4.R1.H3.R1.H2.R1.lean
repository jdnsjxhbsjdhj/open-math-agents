import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a51dc7e914b5c91bcc0620e29da9bfbf8e5780a3/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.lean

/-!
# Multiplicative primes in the least level

If the level includes the square of a multiplicative prime, descent to
the old subspace preserves the support of the level. Otherwise use the
inertia action of a primitive constituent. One fixed torsion point on
the curve already forces the trace on a cyclic generator, by counting
points at good primes. Density transfers this to a common fixed vector.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup IsDiscreteValuationRing Ideal
open scoped Classical WithZero

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

/-- The old space or a residual representation with no inertia invariants.
The eigenvalues away from the level are rational integers. -/
def H1 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ a : ℕ → ℤ,
    ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 →
    (∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ τ : ℍ,
      (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
        (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
        (a q : ℂ) * f τ) →
    ∀ v : HeightOneSpectrum (𝓞 ℚ),
      let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
      p ^ 2 ∣ N →
      (∃ g : CuspForm ((Gamma0 (N/p)).map (mapGL ℝ)) 2, g ≠ 0 ∧
        ∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ τ : ℍ,
          (q : ℂ) * g (ofComplex ((q : ℂ) * (τ : ℂ))) +
            (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
            (a q : ℂ) * g τ) ∨
      ∃ (l : ℕ) (_ : Fact l.Prime), (l = 5 ∨ l = 7) ∧ p ≠ l ∧
      ∀ (D : Type) [Field D] [NumberField D],
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
        (τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l)),
        (∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(p : ℤ)})),
          let H := Q.inertia (L ≃ₐ[ℚ] L)
          (∀ i ∈ H, (τ i).det = 1) ∧
          ¬ ∃ x : Fin 2 → ZMod l, x ≠ 0 ∧ ∀ i ∈ H, (τ i).mulVec x = x) ∧
        ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
          ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
            (_ : Finite (𝓞 L ⧸ Q)), let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
          (τ g).trace = (a q : ZMod l) ∧ (τ g).det = (q : ZMod l)

/-- Smooth torsion at a multiplicative place gives a nonzero point fixed
by inertia at a prime above that place. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.Δ ≠ 0 → ∀ v : HeightOneSpectrum (𝓞 ℚ),
    let R := v.adicCompletionIntegers ℚ
    let p := Nat.card (IsLocalRing.ResidueField R)
    ((E.baseChange (v.adicCompletion ℚ)).minimal R).HasMultiplicativeReduction R →
    ∀ (l : ℕ) [Fact l.Prime], l = 5 ∨ l = 7 → p ≠ l →
    ∃ (D : Type) (_ : Field D) (_ : NumberField D),
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Algebra D L] [DecidableEq L],
    ∃ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(p : ℤ)}))
      (P : (E.baseChange L).toAffine.Point), P ≠ 0 ∧ l • P = 0 ∧
      ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), Affine.Point.map (W' := E.toAffine) σ.toAlgHom P = P

/-- Count a nonzero rational torsion point when Frobenius is conjugate to
an element of a subgroup fixing the original point. -/
def H3 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    let E := W.baseChange ℚ
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
      (l : ℕ) [Fact l.Prime] (P : (E.baseChange L).toAffine.Point), P ≠ 0 → l • P = 0 →
    ∀ H : Subgroup (L ≃ₐ[ℚ] L),
      (∀ σ ∈ H, Affine.Point.map (W' := E.toAffine) σ.toAlgHom P = P) →
    ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)),
      (∃ g ∈ H, IsConj g (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q)) →
      (E.LFunction q : ZMod l) = (q : ZMod l) + 1

/-- Transfer the congruence on Frobenius elements to a common fixed vector. -/
def H4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (l : ℕ) [Fact l.Prime], 2 < l →
    ∀ (τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l)) (H : Subgroup (L ≃ₐ[ℚ] L)),
    (∀ g ∈ H, (τ g).det = 1) →
    ∀ B : ℕ, (∀ q : ℕ, q.Prime → B < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)),
      let y := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      (∃ g ∈ H, IsConj g y) → (τ y).trace = (τ y).det + 1) →
    ∃ x : Fin 2 → ZMod l, x ≠ 0 ∧ ∀ g ∈ H, (τ g).mulVec x = x

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro modular localPoint count transfer A B hd E N hN supp minimal hf v hm hp
  let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  have prime (w : HeightOneSpectrum (𝓞 ℚ)) :
      (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))).Prime := by
    rw [residueField_card_eq_prime]
    exact (Rat.HeightOneSpectrum.primesEquiv w).2
  have hp' : p.Prime := prime v
  have hdvd : p ∣ N := (supp v).mpr hm.not_hasGoodReduction
  have eq : p * (N / p) = N := Nat.mul_div_cancel' hdvd
  have hdiv : p ∣ N / p := by
    rw [← Nat.mul_dvd_mul_iff_left hp'.pos, eq, ← sq]
    exact hp
  obtain ⟨f,hne,hf⟩ := hf
  rcases modular N hN E.LFunction f hne hf v hp with
    ⟨g,hg,heig⟩ | ⟨l,hl,hl',hpl,hmod⟩
  · have supported (w : HeightOneSpectrum (𝓞 ℚ)) := supp w
    apply minimal (N/p) (Nat.div_pos (Nat.le_of_dvd hN hdvd) hp'.pos)
      (Nat.div_lt_self hN hp'.one_lt)
    · intro w
      rw [← supported w]
      refine ⟨fun h => h.trans (Nat.div_dvd_of_dvd hdvd), fun h => ?_⟩
      rw [← eq] at h
      exact ((prime w).dvd_mul.mp h).elim (fun d => d.trans hdiv) id
    · refine ⟨g,hg,fun q hq hn => heig q hq ?_⟩
      intro h
      apply hn
      rw [← eq] at h
      exact (hq.dvd_mul.mp h).elim (fun d => d.trans hdiv) id
  · let W : WeierstrassCurve ℤ := ⟨0,0,0,A,B⟩
    have hW : W.Δ ≠ 0 := by
      have e : W.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
        simp only [W, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
        ring
      rw [e]
      exact mul_ne_zero (by norm_num) hd
    have he : W.baseChange ℚ = E := by
      ext <;> simp [W,E,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    have heΔ : E.Δ ≠ 0 := by
      rw [← he]
      simp [WeierstrassCurve.baseChange, map_Δ, hW]
    obtain ⟨D,fD,nD,hD⟩ := localPoint E heΔ v hm l hl' hpl
    obtain ⟨L,fL,nL,gL,alg,τ,hbad,B₁,hτ⟩ := hmod D
    letI : DecidableEq L := Classical.decEq L
    obtain ⟨Q,hQ,hv,P,hP,ht,hfix⟩ := hD L
    obtain ⟨hdet,hno⟩ := hbad Q hQ hv
    have hc := count W hW
    dsimp only at hc
    rw [he] at hc
    obtain ⟨B₂,heq⟩ := hc L l P hP ht (Q.inertia (L ≃ₐ[ℚ] L)) hfix
    apply hno
    apply transfer L l (by omega) τ _ hdet (max B₁ B₂)
    intro q hq hb J hJ hj hfJ y hc'
    obtain ⟨ht',hd'⟩ := hτ q hq (by omega) J hJ hj hfJ
    exact ht'.trans ((heq q hq (by omega) J hJ hj hfJ hc').trans
      (congrArg (fun z => z+1) hd'.symm))

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
