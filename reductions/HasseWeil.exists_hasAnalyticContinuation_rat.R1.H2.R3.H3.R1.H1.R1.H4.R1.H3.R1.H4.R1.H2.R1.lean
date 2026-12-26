import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/244c5f674fb8dd409f90f8647a5e5e488ba245c3/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H2.R1.H3.R1.lean#L29-L97

/-!
# The tangent character inside the full torsion plane

We need the determinant at the bad prime as well as the trace at good
primes. Inertia is nontrivial by descent to its fixed field. Frobenius
cannot preserve the depth of every singular point with determinant p
unless there is a nonzero smooth subgroup. This gives the required line.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1

open NumberField IsDedekindDomain WeierstrassCurve Ideal
open scoped Classical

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


private lemma place (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.LiesOver (Ideal.span {((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ)}) := by
  refine ⟨?_⟩
  change Ideal.span {((Rat.HeightOneSpectrum.natGenerator v) : ℤ)} =
    v.asIdeal.comap (algebraMap ℤ (𝓞 ℚ))
  rw [Rat.HeightOneSpectrum.span_natGenerator, ← Ideal.comap_symm]
  ext z
  rw [Ideal.mem_comap, Ideal.mem_comap]
  have he : (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom =
      algebraMap ℤ (𝓞 ℚ) := Subsingleton.elim _ _
  exact iff_of_eq (congrArg (fun t => t ∈ v.asIdeal) (DFunLike.congr_fun he z))

def H1 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 →
    ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
    ∃ (D : Type) (_ : Field D) (_ : NumberField D),
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Algebra D L] [DecidableEq L],
      (∃ ζ : L, IsPrimitiveRoot ζ l) ∧
      ∃ (ρ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l))
      (T : (Fin 2 → ZMod l) →+ (E.baseChange L).toAffine.Point),
      Function.Injective T ∧
      (∀ (σ : L ≃ₐ[ℚ] L) i, Affine.Point.map (W' := E.toAffine) σ.toAlgHom (T i) =
        T ((ρ σ).mulVec i)) ∧
      (∀ W : Submodule (ZMod l) (Fin 2 → ZMod l),
        (∀ (g : L ≃ₐ[ℚ] L) x, x ∈ W → (ρ g).mulVec x ∈ W) → W = ⊥ ∨ W = ⊤)

def H2 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∀ (l : ℕ) [Fact l.Prime], 2 < l →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L],
    (∃ ζ : L, IsPrimitiveRoot ζ l) → ∀ (ρ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l))
    (T : (Fin 2 → ZMod l) →+ (E.baseChange L).toAffine.Point),
    Function.Injective T →
    (∀ (σ : L ≃ₐ[ℚ] L) i, Affine.Point.map (W' := E.toAffine) σ.toAlgHom (T i) =
      T ((ρ σ).mulVec i)) →
    (∀ W : Submodule (ZMod l) (Fin 2 → ZMod l),
        (∀ (g : L ≃ₐ[ℚ] L) x, x ∈ W → (ρ g).mulVec x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)),
      let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      (ρ g).trace = (E.LFunction q : ZMod l) ∧ (ρ g).det = (q : ZMod l)) ∧
    ∀ q : ℕ, q.Prime → q ≠ l →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)),
      let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      (ρ g).det = (q : ZMod l)

def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.Δ ≠ 0 → ∀ v : HeightOneSpectrum (𝓞 ℚ),
    let R := v.adicCompletionIntegers ℚ
    let M := (E.baseChange (v.adicCompletion ℚ)).minimal R
    let k := IsLocalRing.ResidueField R
    let p := Nat.card k
    M.HasMultiplicativeReduction R →
    ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L],
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal]
      (ρ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l))
      (T : (Fin 2 → ZMod l) →+ (E.baseChange L).toAffine.Point),
    Function.Injective T →
    (∀ (σ : L ≃ₐ[ℚ] L) i, Affine.Point.map (W' := E.toAffine) σ.toAlgHom (T i) =
      T ((ρ σ).mulVec i)) →
      ∃ i ∈ Q.inertia (L ≃ₐ[ℚ] L), ρ i ≠ 1

def H4 : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.Δ ≠ 0 → ∀ v : HeightOneSpectrum (𝓞 ℚ),
    let R := v.adicCompletionIntegers ℚ
    let M := (E.baseChange (v.adicCompletion ℚ)).minimal R
    let k := IsLocalRing.ResidueField R
    let p := Nat.card k
    M.HasMultiplicativeReduction R → ∀ [Fintype k],
    ∀ (l : ℕ) [Fact l.Prime], max p 4 < l →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L],
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal]
      [Q.LiesOver (Ideal.span {(p : ℤ)})] [Finite (𝓞 L ⧸ Q)]
      (ρ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l))
      (T : (Fin 2 → ZMod l) →+ (E.baseChange L).toAffine.Point),
    Function.Injective T →
    (∀ (σ : L ≃ₐ[ℚ] L) i, Affine.Point.map (W' := E.toAffine) σ.toAlgHom (T i) =
      T ((ρ σ).mulVec i)) →
      let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      let V := M.reduction R
      let F := Affine.Point.map (W' := V.toAffine) (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
      (ρ g).det = (p : ZMod l) →
        ∃ (r : ZMod l →+ (V.baseChange (AlgebraicClosure k)).toAffine.Point)
          (u : ZMod l) (z : Fin 2 → ZMod l),
          Function.Injective r ∧ F (r 1) = r u ∧ z ≠ 0 ∧ (ρ g).mulVec z = u • z


set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro plane recover ramified eigen E he v R M k p hm hk
  obtain ⟨c,hc⟩ := plane E he
  obtain ⟨d,hd⟩ := ramified E he v hm
  refine ⟨max (max c d) (max p 4),?_⟩
  intro l _ hl
  obtain ⟨D,fD,nD,hs⟩ := hc l (by omega)
  refine ⟨D,fD,nD,?_⟩
  intro L _ _ _ _
  letI : DecidableEq L := Classical.decEq L
  obtain ⟨hζ,ρ,T,ht,ha,hirr⟩ := hs L
  obtain ⟨good,det⟩ := recover E he l (by omega) L hζ ρ T ht ha hirr
  obtain ⟨⟨Q,hQ,hv⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) v.asIdeal
  have hp : p = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := residueField_card_eq_prime v
  have hprime : p.Prime := hp.symm ▸ (Rat.HeightOneSpectrum.primesEquiv v).2
  haveI : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by rw [hp]; exact place v
  haveI hq : Q.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans Q v.asIdeal _
  haveI hf : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  refine ⟨ρ,hirr,good,Q,hQ,hv,hf,hd l (by omega) L Q ρ T ht ha,?_⟩
  have hdet := det p hprime (by omega) Q hQ hq hf
  exact ⟨hdet, eigen E he v hm l (show max p 4 < l by omega) L Q ρ T ht ha hdet⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
