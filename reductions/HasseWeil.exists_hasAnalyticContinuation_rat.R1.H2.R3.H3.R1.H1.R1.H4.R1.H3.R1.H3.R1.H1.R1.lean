import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Transferring unramifiedness from a form at lower level

Choose a large residual characteristic for the curve. Enlarge the
torsion field to include a residual representation from the form. Cyclic
Frobenius density and irreducibility transfer trivial inertia to the whole
torsion plane. The plane then descends to the completion of the inertia field.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup IsDiscreteValuationRing Ideal
open scoped Classical WithZero

/-- Good-prime eigenvalues determine residual actions unramified off the level and l. -/
def H1 : Prop :=
  ∀ (m S : ℕ), 0 < m → 0 < S → m ∣ S → ∀ a : ℕ → ℤ,
    ∀ f : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2, f ≠ 0 →
    (∀ q : ℕ, q.Prime → ¬ q ∣ S → ∀ τ : ℍ,
      (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
        (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
        (a q : ℂ) * f τ) →
    ∀ v : HeightOneSpectrum (𝓞 ℚ),
      let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
      ¬ p ∣ m → ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
      ∀ (D : Type) [Field D] [NumberField D],
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
        (τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l)),
        (∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal),
          ∀ i ∈ Q.inertia (L ≃ₐ[ℚ] L), τ i = 1) ∧
        ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
          ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
            (_ : Finite (𝓞 L ⧸ Q)),
          let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
          (τ g).trace = (a q : ZMod l) ∧ (τ g).det = (q : ZMod l)

/-- The large-prime torsion planes and their Frobenius polynomials. -/
def H2 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 →
    ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
    ∃ (D : Type) (_ : Field D) (_ : NumberField D),
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Algebra D L] [DecidableEq L],
    ∃ (ρ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l))
      (T : (Fin 2 → ZMod l) →+ (E.baseChange L).toAffine.Point),
      Function.Injective T ∧
      (∀ (σ : L ≃ₐ[ℚ] L) i, Affine.Point.map (W' := E.toAffine) σ.toAlgHom (T i) =
        T ((ρ σ).mulVec i)) ∧
      (∀ W : Submodule (ZMod l) (Fin 2 → ZMod l),
        (∀ (g : L ≃ₐ[ℚ] L) x, x ∈ W → (ρ g).mulVec x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        (ρ g).trace = (E.LFunction q : ZMod l) ∧ (ρ g).det = (q : ZMod l)

/-- Complete the inertia field to realise a plane with unchanged valuation. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ))
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] (l : ℕ) [Fact l.Prime],
    let F := v.adicCompletion ℚ
    let R := v.adicCompletionIntegers ℚ
    let M := (E.baseChange F).minimal R
    0 < Nat.card (IsLocalRing.ResidueField R) → Nat.card (IsLocalRing.ResidueField R) < l →
    ∀ T : (Fin 2 → ZMod l) →+ (E.baseChange L).toAffine.Point, Function.Injective T →
    (∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), ∀ i, Affine.Point.map (W' := E.toAffine) σ.toAlgHom (T i) = T i) →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : DecidableEq K)
      (w : Valuation K ℤᵐ⁰) (ι : F →+* K)
      (U : (Fin 2 → ZMod l) →+ (M.map ι).toAffine.Point),
      w (l : K) = 1 ∧ (∀ z, w (ι z) = (maximalIdeal R).valuation F z) ∧ Function.Injective U

/-- The kernel of an irreducible plane is detected on good Frobenius polynomials. -/
def H4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (l : ℕ) [Fact l.Prime], 2 < l →
    ∀ ρ τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l),
    (∀ W : Submodule (ZMod l) (Fin 2 → ZMod l),
      (∀ (g : L ≃ₐ[ℚ] L) x, x ∈ W → (ρ g).mulVec x ∈ W) → W = ⊥ ∨ W = ⊤) →
    ∀ B : ℕ, (∀ q : ℕ, q.Prime → B < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)),
      let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      (ρ g).trace = (τ g).trace ∧ (ρ g).det = (τ g).det) →
    ∀ i : L ≃ₐ[ℚ] L, τ i = 1 → ρ i = 1

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro modular elliptic descend compare A B hd E N hN supp v hm p hp f hf hne b
  have hΔ : E.Δ ≠ 0 := by
    have e : E.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp only [E, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hd)
  have hdvd : p ∣ N := (supp v).mpr hm.not_hasGoodReduction
  have hpos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd hN hdvd) (Nat.pos_of_dvd_of_pos hdvd hN)
  have hlev : ¬ p ∣ N / p := by
    intro h
    apply hp
    rw [sq, ← Nat.mul_div_cancel' hdvd]
    exact mul_dvd_mul_left p h
  obtain ⟨a, ha⟩ := modular (N/p) N hpos hN (Nat.div_dvd_of_dvd hdvd) E.LFunction f hne hf v hlev
  obtain ⟨c, hc⟩ := elliptic E hΔ
  obtain ⟨l, h₀, hl⟩ := Nat.exists_infinite_primes (a+c+p+b+3)
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨D, fD, nD, hplane⟩ := hc l (by omega)
  obtain ⟨L,fL,nL,gL,alg,τ,hu,B₁,hτ⟩ := ha l (by omega) D
  letI : DecidableEq L := Classical.decEq L
  obtain ⟨ρ,T,ht,he,hirr,B₂,hρ⟩ := hplane L
  have hker := compare L l (by omega) ρ τ hirr (max B₁ B₂) (by
    intro q hq hb Q hQ hqQ hfin
    obtain ⟨r₁,r₂⟩ := hρ q hq (by omega) Q hQ hqQ hfin
    obtain ⟨t₁,t₂⟩ := hτ q hq (by omega) Q hQ hqQ hfin
    exact ⟨r₁.trans t₁.symm, r₂.trans t₂.symm⟩)
  obtain ⟨⟨Q,hQ,hq⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) v.asIdeal
  obtain ⟨K,kf,kc,de,w,ι,U,hlw,hbase,hinj⟩ :=
    descend E v L Q l (Nat.pos_of_dvd_of_pos hdvd hN) (show p < l by omega) T ht (by
      intro σ hσ i
      rw [he, hker σ (hu Q hQ hq σ hσ), Matrix.one_mulVec])
  exact ⟨l, inferInstance, K,kf,kc,de,w,ι,U,by omega,hlw,hbase,hinj⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
