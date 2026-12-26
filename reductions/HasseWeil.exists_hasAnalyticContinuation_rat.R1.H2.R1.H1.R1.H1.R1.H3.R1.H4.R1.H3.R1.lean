import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
# Determining the bad-prime sign from residual traces

At a multiplicative prime, a Frobenius lift has trace equal to the local
sign times one plus the residue characteristic. Compare the curve and
the eigenform in residual characteristic larger than twice this factor.
The common good-prime system determines the trace at the bad prime,
and the two possible signs are distinct in the residue field.

The character of the node can be read off from its tangent directions.
The last step identifies this test with the integral splitting polynomial.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1

open Filter NumberField UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup MeasureTheory
open scoped Classical Topology ModularForm MatrixGroups UpperHalfPlane nonZeroDivisors Manifold
noncomputable section

/-- The local trace of the curve at a node, with sign given by its tangent directions. -/
def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∀ (p : ℕ) [Fact p.Prime], p ∣ N →
      let E := W.map (Int.castRingHom (ZMod p))
      ∃ x y : ZMod p, E.c₄ ≠ 0 ∧ E.toAffine.Equation x y ∧
        E.a₁*y = 3*x^2+2*E.a₂*x+E.a₄ ∧ 2*y+E.a₁*x+E.a₃ = 0 ∧
        let ε : ℤ := if ∃ m : ZMod p, m^2+E.a₁*m = 3*x+E.a₂ then 1 else -1
        ∀ (ℓ : ℕ) [Fact ℓ.Prime], 2*(p+1) < ℓ →
          let F := AlgebraicClosure (ZMod ℓ)
          ∃ (L : Subfield ℂ) (_ : NumberField L) (_ : IsGalois ℚ L)
            (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) F),
            (∀ q : ℕ, q.Prime → ¬ q ∣ ℓ*N →
              ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (q : 𝓞 L) ∈ P →
              ∀ σ : L ≃ₐ[ℚ] L, (∀ z : 𝓞 L, σ • z - z^q ∈ P) →
              (ρ σ).val.trace = (((q : ℤ)+1-Nat.card
                (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) : F) ∧
              (ρ σ).val.det = (q : F)) ∧
            ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (p : 𝓞 L) ∈ P →
            ∀ σ : L ≃ₐ[ℚ] L, (∀ z : 𝓞 L, σ • z - z^p ∈ P) →
              (ρ σ).val.trace = (ε : F)*((p : F)+1)

/-- Local compatibility for a weight-two eigenform with a specified bad-prime eigenvalue. -/
def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
      f ≠ 0 →
      (∀ p : ℕ, p.Prime → ¬ (p ∣ N) → ∀ τ : ℍ,
        (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
          ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
          (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : ℂ) * f τ) →
      ∀ p : ℕ, p.Prime → p ∣ N →
        ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
          (∀ τ : ℍ,
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              (ε : ℂ) * f τ) →
          ∀ (ℓ : ℕ) [Fact ℓ.Prime], 2*(p+1) < ℓ →
            let F := AlgebraicClosure (ZMod ℓ)
            ∃ (L : Subfield ℂ) (_ : NumberField L) (_ : IsGalois ℚ L)
              (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) F),
              (∀ q : ℕ, q.Prime → ¬ q ∣ ℓ*N →
                ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (q : 𝓞 L) ∈ P →
                ∀ σ : L ≃ₐ[ℚ] L, (∀ z : 𝓞 L, σ • z - z^q ∈ P) →
                (ρ σ).val.trace = (((q : ℤ)+1-Nat.card
                  (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) : F) ∧
                (ρ σ).val.det = (q : F)) ∧
              ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (p : 𝓞 L) ∈ P →
              ∀ σ : L ≃ₐ[ℚ] L, (∀ z : 𝓞 L, σ • z - z^p ∈ P) →
                (ρ σ).val.trace = (ε : F)*((p : F)+1)

/-- A trace constant on Frobenius lifts is determined by good-prime data. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] (L K : Subfield ℂ) [NumberField L] [NumberField K]
    [IsGalois ℚ L] [IsGalois ℚ K]
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) F)
    (ρ' : (K ≃ₐ[ℚ] K) →* Matrix.GeneralLinearGroup (Fin 2) F)
    (a : ℕ → F) (m : ℕ), 0 < m →
    (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (q : 𝓞 L) ∈ P →
      ∀ σ : L ≃ₐ[ℚ] L, (∀ z : 𝓞 L, σ • z - z^q ∈ P) →
      (ρ σ).val.trace = a q ∧ (ρ σ).val.det = (q : F)) →
    (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ (P : Ideal (𝓞 K)), P.IsMaximal → (q : 𝓞 K) ∈ P →
      ∀ σ : K ≃ₐ[ℚ] K, (∀ z : 𝓞 K, σ • z - z^q ∈ P) →
      (ρ' σ).val.trace = a q ∧ (ρ' σ).val.det = (q : F)) →
    ∀ p : ℕ, p.Prime → ∀ b c : F,
    (∀ (P : Ideal (𝓞 L)), P.IsMaximal → (p : 𝓞 L) ∈ P →
      ∀ σ : L ≃ₐ[ℚ] L, (∀ z : 𝓞 L, σ • z - z^p ∈ P) → (ρ σ).val.trace = b) →
    (∀ (P : Ideal (𝓞 K)), P.IsMaximal → (p : 𝓞 K) ∈ P →
      ∀ σ : K ≃ₐ[ℚ] K, (∀ z : 𝓞 K, σ • z - z^p ∈ P) → (ρ' σ).val.trace = c) →
    b = c

/-- The tangent directions at a singular point decide splitting, in every characteristic. -/
def H4 : Prop :=
  ∀ (F : Type) [Field F] (E : WeierstrassCurve F) (x y : F),
    E.c₄ ≠ 0 → E.toAffine.Equation x y →
    E.a₁*y = 3*x^2+2*E.a₂*x+E.a₄ → 2*y+E.a₁*x+E.a₃ = 0 →
    (Polynomial.Splits (Polynomial.C E.c₄ * Polynomial.X^2 +
      Polynomial.C (E.a₁*E.c₄) * Polynomial.X -
      Polynomial.C (54*E.b₆-3*E.b₂*E.b₄+E.a₂*E.c₄)) ↔
      ∃ m : F, m^2+E.a₁*m = 3*x+E.a₂)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro hcurve hform hcmp htan W hd hc N f hf he p hp hpN ε hε hu
  have hN : 0 < N := by
    unfold N
    exact Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  letI : Fact p.Prime := ⟨hp⟩
  let E := W.map (Int.castRingHom (ZMod p))
  obtain ⟨x,y,h₄,heq,hx,hy,H⟩ := hcurve W hd hc p hpN
  let t : ℤ := if ∃ m : ZMod p, m^2+E.a₁*m = 3*x+E.a₂ then 1 else -1
  have ht : t = 1 ∨ t = -1 := by unfold t; split <;> simp
  have hs := htan (ZMod p) E x y h₄ heq hx hy
  have hr : ε = t := by
    obtain ⟨ℓ,hℓ,hpr⟩ := Nat.exists_infinite_primes (2*(p+1)+1)
    letI : Fact ℓ.Prime := ⟨hpr⟩
    have hl : 2*(p+1) < ℓ := hℓ
    let F := AlgebraicClosure (ZMod ℓ)
    obtain ⟨L,hL,hg,ρ,ha,hb⟩ := H ℓ hl
    obtain ⟨K,hK,hg',ρ',ha',hb'⟩ := hform W hd hc f hf he p hp hpN ε hε hu ℓ hl
    have he' : (ε : F)*((p : F)+1) = (t : F)*((p : F)+1) :=
      hcmp F K L ρ' ρ (fun q => (((q : ℤ)+1-Nat.card
        (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) : F))
        (ℓ*N) (Nat.mul_pos hpr.pos hN) ha' ha p hp _ _ hb' hb

    have hne (n : ℕ) (hn : 0 < n) (h : n < ℓ) : (n : F) ≠ 0 :=
      fun hz => Nat.not_le_of_gt h (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff F ℓ n).mp hz))
    have hp1 : (p : F)+1 ≠ 0 := by simpa using hne (p+1) (by omega) (by omega)
    have htwo : (2 : F) ≠ 0 := by simpa using hne 2 (by omega) (by omega)
    have hn : (1 : F) ≠ -1 := by
      intro e
      apply htwo
      calc (2 : F) = 1 + 1 := by ring
           _ = 0 := eq_neg_iff_add_eq_zero.mp e
    have h := mul_right_cancel₀ hp1 he'
    rcases hε with rfl|rfl <;> rcases ht with h'|h' <;>
      simp [h',hn,Ne.symm hn] at h ⊢
  rw [hr]
  have hh : ((Polynomial.C W.c₄ * Polynomial.X ^ 2 +
      Polynomial.C (W.a₁ * W.c₄) * Polynomial.X -
      Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).map
        (Int.castRingHom (ZMod p))) =
      Polynomial.C E.c₄ * Polynomial.X^2 + Polynomial.C (E.a₁*E.c₄) * Polynomial.X -
      Polynomial.C (54*E.b₆-3*E.b₂*E.b₄+E.a₂*E.c₄) := by
    simp [E,WeierstrassCurve.map_c₄,WeierstrassCurve.map_b₆,WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_b₄, map_ofNat]
  rw [hh,hs] <;> simp [t]

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
