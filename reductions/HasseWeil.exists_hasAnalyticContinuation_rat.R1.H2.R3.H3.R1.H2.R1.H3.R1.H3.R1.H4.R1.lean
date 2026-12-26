import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# A lower bound of two at additive primes

Use five-torsion away from five, and seven-torsion at five. It suffices to
compare the modular characteristic polynomial with an annihilating
polynomial on a single finite orbit of torsion points. A unipotent
action of inertia then has a common nonzero fixed point.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup IsDiscreteValuationRing Ideal
open scoped Classical WithZero

/-- Residual representations of a normalised eigenform, including the
inertia trace when the prime divides its level at most once. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ g : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2,
    let b : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
    b 1 = 1 →
    (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      b (q*n) + (if q ∣ m then 0 else if q ∣ n then (q : ℂ) * b (n/q) else 0) =
        b q * b n) →
    ∀ a : ℕ → ℤ, (∃ S : ℕ, 0 < S ∧ ∀ q : ℕ, q.Prime → ¬ q ∣ S → b q = (a q : ℂ)) →
    ∀ (p : ℕ) [Fact p.Prime], ¬ p^2 ∣ m →
    ∀ (l : ℕ) [Fact l.Prime], l = 5 ∨ l = 7 → p ≠ l →
      ∀ (D : Type) [Field D] [NumberField D],
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
        (τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l))
        (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})),
        (∀ i ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), (τ i).trace = 2 ∧ (τ i).det = 1) ∧
        ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
          ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
            (_ : Finite (𝓞 L ⧸ Q)),
          let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
          (τ g).trace = (a q : ZMod l) ∧ (τ g).det = (q : ZMod l)

/-- A nonzero finite group of torsion points with the Frobenius equation. -/
def H2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    let E := W.baseChange ℚ
    ∀ (l : ℕ) [Fact l.Prime], l = 5 ∨ l = 7 →
    ∃ (D : Type) (_ : Field D) (_ : NumberField D),
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Algebra D L] [DecidableEq L],
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Finite X) (_ : Nontrivial X)
      (ρ : (L ≃ₐ[ℚ] L) →* Equiv.Perm X) (T : X →+ (E.baseChange L).toAffine.Point),
      (∀ x : X, l • x = 0) ∧ Function.Injective T ∧
      (∀ (σ : L ≃ₐ[ℚ] L) x, Affine.Point.map (W' := E.toAffine) σ.toAlgHom (T x) = T (ρ σ x)) ∧
      ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        ∀ x : X, ρ g (ρ g x) + q • x = E.LFunction q • ρ g x

/-- Cyclic density detects a common fixed vector on any finite torsion module. -/
def H3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (l : ℕ) [Fact l.Prime]
    (X : Type) [AddCommGroup X] [Finite X] [Nontrivial X], (∀ x : X, l • x = 0) →
    ∀ (ρ : (L ≃ₐ[ℚ] L) →* Equiv.Perm X)
      (τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l)) (a : ℕ → ℤ)
      (B : ℕ), (∀ g, ρ g 0 = 0) → (∀ q : ℕ, q.Prime → B < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)),
      let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      (τ g).trace = (a q : ZMod l) ∧ (τ g).det = (q : ZMod l) ∧
        ∀ x : X, ρ g (ρ g x) + q • x = a q • ρ g x) →
    ∀ H : Subgroup (L ≃ₐ[ℚ] L), (∀ i ∈ H, (τ i).trace = 2 ∧ (τ i).det = 1) →
    ∃ x : X, x ≠ 0 ∧ ∀ i ∈ H, ρ i x = x

/-- Additive reduction precludes a fixed point of either auxiliary order. -/
def H4 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ v : HeightOneSpectrum (𝓞 ℚ),
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ)) →
    ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ → (W.baseChange ℚ).LFunction p = 0 →
    ∀ l : ℕ, l = 5 ∨ l = 7 → p ≠ l →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (P : ((W.baseChange ℚ).baseChange L).toAffine.Point), P ≠ 0 → l • P = 0 →
    (∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L),
      Affine.Point.map (W' := (W.baseChange ℚ).toAffine) σ.toAlgHom P = P) → False

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro modular elliptic compare obstruction W hd hm m hm' g b h1 hg ha p hp hbad hz
  by_contra hlev
  letI : Fact p.Prime := ⟨hp⟩
  let l := if p = 5 then 7 else 5
  have hl : l = 5 ∨ l = 7 := by unfold l; split <;> simp
  have hne : p ≠ l := by unfold l; split <;> omega
  haveI : Fact l.Prime := ⟨by rcases hl with h|h <;> rw [h] <;> decide⟩
  obtain ⟨D, fD, nD, orbit⟩ := elliptic W hd l hl
  obtain ⟨L, fL, nL, gal, alg, τ, w, hw, hu, B₁, hτ⟩ :=
    modular m hm' g h1 hg (W.baseChange ℚ).LFunction ha p hlev l hl hne D
  letI : DecidableEq L := Classical.decEq L
  obtain ⟨X,xa,xf,xn,ρ,T,hX,ht,he,B₂,hρ⟩ := orbit L
  obtain ⟨x,hx,hfix⟩ := compare L l X hX ρ τ (W.baseChange ℚ).LFunction (max B₁ B₂) (by
    intro σ
    apply ht
    rw [← he, map_zero, map_zero]) (by
    intro q hq hb Q hQ hqQ hfin
    obtain ⟨t₁,t₂⟩ := hτ q hq (by omega) Q hQ hqQ hfin
    exact ⟨t₁,t₂,hρ q hq (by omega) Q hQ hqQ hfin⟩) _ hu
  apply obstruction W hd hm p hbad hz l hl hne L w (T x)
  · exact fun h => hx (ht (h.trans (map_zero T).symm))
  · rw [← map_nsmul, hX, map_zero]
  · intro σ hσ
    rw [he, hfix σ hσ]

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
