import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/drdedge/open-math-agents/blob/7af75a4dcf404c216f48f146f5f16aaffabd843f/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean

/-!
# Recovering a weight-one trace from a quadratic character table

Separate the imprimitive case. In the cubic case ask for the character
table only on Frobenius elements admitting a degree-one place. The finite
image attached to the eigenform then determines every missing trace by
the determinant and the scalar centraliser on the normal core.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups

def H1 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ σ : L ≃ₐ[ℚ] L,
        (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
          Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ))) →
    (∀ v : Fin 2 → ℂ, v ≠ 0 →
      ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v) →
    ∀ H : Subgroup (L ≃ₐ[ℚ] L), H.index ∣ 3 →
    (∃ K : Subgroup H, K.Normal ∧ K.index ∣ 2 ∧
      ∃ χ ψ : K →* ℂ, ∀ g : K,
        (ρ g.val.val).val.trace = χ g + ψ g ∧ (ρ g.val.val).val.det = χ g * ψ g) →
    (H = ⊤ ∨ ¬ (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ g ∈ H.normalCore, X * (ρ g).val = (ρ g).val * X) →
      ∃ z : ℂ, X = z • (1 : Matrix (Fin 2) (Fin 2) ℂ))) →
    ∃ M T : ℕ, 0 < M ∧ 0 < T ∧
      ∃ f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1,
        (∀ γ ∈ Gamma0 M,
          (f : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
            (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (f : ℍ → ℂ)) ∧
        (qExpansion 1 f).coeff 1 = 1 ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ T → ∀ n : ℕ,
          (qExpansion 1 f).coeff (p*n) +
            (if p % 3 = 1 then (1 : ℂ) else -1) *
              (if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0) =
            (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ T →
          ∀ (P : Ideal (integralClosure ℤ L)), P.IsMaximal →
            ((p : ℤ) : integralClosure ℤ L) ∈ P →
            (∀ τ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) →
            ∀ σ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) →
              (qExpansion 1 f).coeff p = Matrix.trace (ρ σ).1)

def H2 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ σ : L ≃ₐ[ℚ] L,
        (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
          Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ))) →
    (∀ v : Fin 2 → ℂ, v ≠ 0 →
      ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v) →
    ∀ H : Subgroup (L ≃ₐ[ℚ] L), H.index ∣ 3 →
    ∀ K : Subgroup H, K.Normal → K.index ∣ 2 →
    ∀ χ ψ : K →* ℂ, (∀ g : K,
        (ρ g.val.val).val.trace = χ g + ψ g ∧ (ρ g.val.val).val.det = χ g * ψ g) →
    H ≠ ⊤ → (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ g ∈ H.normalCore, X * (ρ g).val = (ρ g).val * X) →
      ∃ z : ℂ, X = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
    ∃ M T : ℕ, 0 < M ∧ 3 ∣ M ∧ 0 < T ∧
      ∃ f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1,
        (∀ γ ∈ Gamma0 M,
          (f : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
            (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (f : ℍ → ℂ)) ∧
        (qExpansion 1 f).coeff 1 = 1 ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ T → ∀ n : ℕ,
          (qExpansion 1 f).coeff (p*n) +
            (if p % 3 = 1 then (1 : ℂ) else -1) *
              (if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0) =
            (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ T →
          ∀ (P : Ideal (integralClosure ℤ L)), P.IsMaximal →
            ((p : ℤ) : integralClosure ℤ L) ∈ P →
            (∀ τ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) →
            ∀ σ : H,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = σ.val (x : L) ∧ y - x ^ p ∈ P) →
              (qExpansion 1 f).coeff p = if h : σ ∈ K then χ ⟨σ,h⟩ + ψ ⟨σ,h⟩ else 0)

def H3 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (δ : (L ≃ₐ[ℚ] L) → ℂ)
    (H : Subgroup (L ≃ₐ[ℚ] L)) (t : H → ℂ) (M T : ℕ),
    (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ σ : L ≃ₐ[ℚ] L,
        (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
          δ σ * (Complex.I * (Real.sqrt 3 : ℂ))) →
    t 1 = 2 → 0 < M → 3 ∣ M → 0 < T →
    ∀ f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1,
    (∀ γ ∈ Gamma0 M,
      (f : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (f : ℍ → ℂ)) →
    (qExpansion 1 f).coeff 1 = 1 →
    (∀ p : ℕ, p.Prime → ¬ p ∣ T → ∀ n : ℕ,
      (qExpansion 1 f).coeff (p*n) +
        (if p % 3 = 1 then (1 : ℂ) else -1) *
          (if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0) =
        (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff n) →
    let hit := fun (U : ℕ) (J : Subgroup (L ≃ₐ[ℚ] L))
      (s : J → ℂ) =>
      (∀ p : ℕ, p.Prime → ¬ p ∣ U →
        ∀ (P : Ideal (integralClosure ℤ L)), P.IsMaximal →
          ((p : ℤ) : integralClosure ℤ L) ∈ P →
          (∀ τ : L ≃ₐ[ℚ] L,
            (∀ x : integralClosure ℤ L,
              ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) →
          ∀ σ : J,
            (∀ x : integralClosure ℤ L,
              ∃ y : integralClosure ℤ L, (y : L) = σ.val (x : L) ∧ y - x ^ p ∈ P) →
            (qExpansion 1 f).coeff p = s σ)
    hit T H t →
    ∃ U : ℕ, 0 < U ∧ ∃ S : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) ℂ,
      (∀ g, δ g = (S g).det) ∧
      (∀ g : H, (S g.val).trace = t g) ∧ hit U ⊤ (fun g => (S g.val).trace)

def H4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), H.index ∣ 3 →
    ∀ R S : G →* Matrix (Fin 2) (Fin 2) ℂ,
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ g ∈ H.normalCore, X * R g = R g * X) →
      ∃ z : ℂ, X = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
    (∀ g, (R g).det = (S g).det) →
    ∀ K : Subgroup H, K.index ∣ 2 → ∀ χ ψ : K →* ℂ,
    (∀ k : K, (R k.val.val).trace = χ k + ψ k ∧ (R k.val.val).det = χ k * ψ k) →
    (∀ g : H, (S g.val).trace = if h : g ∈ K then χ ⟨g,h⟩ + ψ ⟨g,h⟩ else 0) →
    ∀ g, (R g).trace = (S g).trace

theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro dihedral weak recover rigid L _ _ ρ hd hirr htower
  obtain ⟨H, hi, hs⟩ := htower
  by_cases hbad : H = ⊤ ∨ ¬ (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ g ∈ H.normalCore, X * (ρ g).val = (ρ g).val * X) →
      ∃ z : ℂ, X = z • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  · exact dihedral L ρ hd hirr H hi hs hbad
  obtain ⟨htop, hnn⟩ := not_or.mp hbad
  have hc := not_not.mp hnn
  obtain ⟨K, hn, hk, χ, ψ, hsplit⟩ := hs
  obtain ⟨M, T, hM, h3, hT, f, hslash, hnorm, hrec, hweak⟩ :=
    weak L ρ hd hirr H hi K hn hk χ ψ hsplit htop hc
  let t : H → ℂ := fun g => if h : g ∈ K then χ ⟨g,h⟩ + ψ ⟨g,h⟩ else 0
  have ht : t 1 = 2 := by
    unfold t
    rw [dif_pos K.one_mem]
    change χ 1 + ψ 1 = 2
    rw [map_one, map_one, one_add_one_eq_two]
  let R := (Units.coeHom (Matrix (Fin 2) (Fin 2) ℂ)).comp ρ
  obtain ⟨U, hU, S, hdet, htable, hhit⟩ :=
    recover L (fun g => (R g).det) H t M T hd ht hM h3 hT f hslash hnorm hrec hweak
  have hglobal := rigid _ H hi R S hc hdet K hk χ ψ hsplit htable
  refine ⟨M, T * U, hM, Nat.mul_pos hT hU, f, hslash, hnorm, ?_, ?_⟩
  · intro p hp htu
    exact hrec p hp (fun h => htu (dvd_mul_of_dvd_left h U))
  · intro p hp htu P hP hpP hunr σ hσ
    have hu : ¬ p ∣ U := fun h => htu (dvd_mul_of_dvd_right h T)
    exact (hhit p hp hu P hP hpP hunr ⟨σ, Subgroup.mem_top σ⟩ hσ).trans (hglobal σ).symm

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
