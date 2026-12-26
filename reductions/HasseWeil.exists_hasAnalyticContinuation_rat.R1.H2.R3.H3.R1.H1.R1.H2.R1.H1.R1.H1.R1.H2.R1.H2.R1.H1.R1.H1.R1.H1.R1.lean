import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# A quadratic ray character and its theta series

The infinite part can be trivial over an imaginary quadratic field or
have opposite signs at the two real embeddings. Keep both possibilities.
The local Euler relations come from the norm fibres of integral ideals.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open Ideal (absNorm span)
open scoped Classical ModularForm MatrixGroups NumberField

def H1 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (H : Subgroup (L ≃ₐ[ℚ] L)) [H.Normal] (r : L ≃ₐ[ℚ] L) (χ : H →* ℂ),
    H.index = 2 → r ∉ H → (∃ h : H, χ h ≠ χ (MulAut.conjNormal r h)) →
    let t := fun g : L ≃ₐ[ℚ] L =>
      if e : g ∈ H then χ ⟨g,e⟩ + χ (MulAut.conjNormal r (⟨g,e⟩ : H)) else 0
    let w := Complex.I * (Real.sqrt 3 : ℂ)
    (∃ e : w ∈ L, ∀ g : L ≃ₐ[ℚ] L, 2 * (g ⟨w,e⟩ : ℂ) = (t g ^ 2 - t (g*g)) * w) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧
    ∃ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
      1 < N ∧ 3 ∣ N ∧
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∃ ν : (K →+* ℝ) → Bool, Function.Injective ν ∧
        ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 →
          ψ (span {a}) = if ∃ e : K →+* ℝ, ν e = true ∧ e (a : K) < 0 then -1 else 1) ∧
      (∃ q : ℕ, q.Prime ∧ ¬ q ∣ N ∧ ∃ A B : Ideal (𝓞 K),
        absNorm A = q ∧ absNorm B = q ∧ ψ A ≠ ψ B) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        let D := span {(p : 𝓞 K)}
        let d := if p % 3 = 1 then (1 : ℂ) else -1
        (D.IsPrime ∧ ψ D = -d) ∨
        (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D)) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∀ P : Ideal (integralClosure ℤ L), P.IsMaximal → ((p : ℤ) : integralClosure ℤ L) ∈ P →
        ∀ σ : L ≃ₐ[ℚ] L, (∀ x : integralClosure ℤ L,
          ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) →
        (∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J = p}, ψ I) = t σ)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    (1 < N ∧ 3 ∣ N ∧
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∃ ν : (K →+* ℝ) → Bool, Function.Injective ν ∧
        ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 →
          ψ (span {a}) = if ∃ e : K →+* ℝ, ν e = true ∧ e (a : K) < 0 then -1 else 1) ∧
      (∃ q : ℕ, q.Prime ∧ ¬ q ∣ N ∧ ∃ A B : Ideal (𝓞 K),
        absNorm A = q ∧ absNorm B = q ∧ ψ A ≠ ψ B) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        let D := span {(p : 𝓞 K)}
        let d := if p % 3 = 1 then (1 : ℂ) else -1
        (D.IsPrime ∧ ψ D = -d) ∨
        (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D))) →
    ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧
      ∃ f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1,
        (∀ γ ∈ Gamma0 M, (f : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
          (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (f : ℍ → ℂ)) ∧
        ∀ n : ℕ, (qExpansion 1 f).coeff n =
          ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J = n}, ψ I

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (ψ : Ideal (𝓞 K) →* ℂ),
    let a := fun n : ℕ => ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J = n}, ψ I
    a 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ d : ℂ,
      let D := span {(p : 𝓞 K)}
      ((D.IsPrime ∧ ψ D = -d) ∨
        (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D)) →
      ∀ n : ℕ, a (p*n) + d * (if p ∣ n then a (n/p) else 0) = a p * a n

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro arith theta euler L _ _ H _ r χ hi hr hχ t hdet
  obtain ⟨K, hK, hNF, hdeg, N, ψ, hN, h3, hz, ho, hν, hc, hl, htr⟩ :=
    arith L H r χ hi hr hχ hdet
  obtain ⟨M, hM, _, f, hs, hf⟩ :=
    theta K hdeg N ψ ⟨hN, h3, hz, ho, hν, hc, hl⟩
  obtain ⟨h1, hrec⟩ := euler K hdeg ψ
  refine ⟨M, N, hM, by omega, f, hs, (hf 1).trans h1, ?_, ?_⟩
  · intro p hp hpN n
    simp only [hf]
    exact hrec p hp (if p % 3 = 1 then (1 : ℂ) else -1) (hl p hp hpN) n
  · intro p hp hpN P hP hmem _ σ hσ
    exact (hf p).trans (htr p hp hpN P hP hmem σ hσ)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
