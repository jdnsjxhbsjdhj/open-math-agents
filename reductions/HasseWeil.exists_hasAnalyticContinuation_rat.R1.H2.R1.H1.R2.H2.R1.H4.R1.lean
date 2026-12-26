import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1

-- Credit: @drdedge

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1.H4`
(non-semistable modularity with full `q`-expansion Euler product for reduced integral short
Weierstrass curves `y^2 = x^3 + A x + B`) to four independent pillars:

1. `H1`: Analytic action of weight-2 Hecke operators `T_p` (`p ∤ N`) and `U_p` (`p ∣ N`) on the
   `q`-expansion coefficients of a cusp form on `Γ₀(N)`.
2. `H2`: Normalization and Euler product of a nonzero simultaneous weight-2 Hecke eigenform on
   `Γ₀(N)` from its `q`-expansion Hecke recurrence.
3. `H3`: Good-prime modularity for reduced non-semistable short Weierstrass curves
   (Breuil-Conrad-Diamond-Taylor).
4. `H4`: Minimal-level local-global compatibility at bad primes (Atkin-Lehner and Carayol) for
   reduced integral short Weierstrass curves.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical

/-- Analytic action of weight-2 Hecke operators `T_p` (`p ∤ N`) and `U_p` (`p ∣ N`) on the
`q`-expansion coefficients of a cusp form on `Γ₀(N)`. -/
def H1 : Prop :=
  ∀ (N p : ℕ), 0 < N → p.Prime →
    ∀ (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (lam : ℂ),
      (∀ τ : ℍ,
        (if p ∣ N then 0 else (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
          ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
            f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
          lam * f τ) →
      ∀ n : ℕ,
        let c : ℕ → ℂ := fun k => (qExpansion 1 f).coeff k
        c (p * n) + (if ¬ p ∣ N ∧ p ∣ n then (p : ℂ) * c (n / p) else 0) = lam * c n

/-- Normalization and Euler product of a nonzero simultaneous weight-2 Hecke eigenform on `Γ₀(N)`
from its `q`-expansion Hecke recurrence. -/
def H2 : Prop :=
  ∀ (N : ℕ), 0 < N →
    ∀ (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (lam : ℕ → ℂ),
      f ≠ 0 →
      (∀ p : ℕ, p.Prime → ∀ n : ℕ,
        let c : ℕ → ℂ := fun k => (qExpansion 1 f).coeff k
        c (p * n) + (if ¬ p ∣ N ∧ p ∣ n then (p : ℂ) * c (n / p) else 0) = lam p * c n) →
      ∃ g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        let c : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
        c 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ,
          c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (if p ∣ N then (0 : ℂ) else p) * c (p ^ k)) ∧
        (∀ p : ℕ, p.Prime → c p = lam p)

/-- Good-prime modularity for reduced non-semistable short Weierstrass curves (BCDT). -/
def H3 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)) →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∃ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    ∃ N : ℕ, 0 < N ∧
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) ∧
      ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ τ : ℍ,
          (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (E.LFunction p : ℂ) * f τ

/-- Minimal-level local-global compatibility at bad primes (Atkin-Lehner and Carayol) for
reduced integral short Weierstrass curves. -/
def H4 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)) →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ N : ℕ, 0 < N →
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) →
      (∀ M : ℕ, 0 < M → M < N →
        (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
          Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ M ↔
            ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
              (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) →
        ¬ ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
          g ≠ 0 ∧
          ∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ τ : ℍ,
            (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              (E.LFunction p : ℂ) * g τ) →
      ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 →
        (∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ τ : ℍ,
          (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (E.LFunction p : ℂ) * f τ) →
        ∀ p : ℕ, p.Prime → p ∣ N → ∀ τ : ℍ,
          ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (E.LFunction p : ℂ) * f τ

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1.H4 := by
  intro hhecke hnorm hmod hbad A B hAB hmin
  dsimp only
  intro hadd
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  let P : ℕ → Prop := fun N =>
    0 < N ∧
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) ∧
      ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ τ : ℍ,
          (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (E.LFunction p : ℂ) * f τ
  have hPex : ∃ N : ℕ, P N := hmod A B hAB hmin hadd
  let N₀ : ℕ := Nat.find hPex
  obtain ⟨hN₀_pos, hN₀_bad, f₀, hf₀_ne, hf₀_good⟩ := Nat.find_spec hPex
  have hN₀_min : ∀ M : ℕ, 0 < M → M < N₀ →
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ M ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) →
      ¬ ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
        g ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ τ : ℍ,
          (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (E.LFunction p : ℂ) * g τ := by
    intro M hM hMlt hMbad hg
    exact Nat.find_min hPex hMlt ⟨hM, hMbad, hg⟩
  have hf₀_bad := hbad A B hAB hmin N₀ hN₀_pos hN₀_bad hN₀_min f₀ hf₀_ne hf₀_good
  have hf₀_rec : ∀ p : ℕ, p.Prime → ∀ n : ℕ,
      let c : ℕ → ℂ := fun k => (qExpansion 1 f₀).coeff k
      c (p * n) + (if ¬ p ∣ N₀ ∧ p ∣ n then (p : ℂ) * c (n / p) else 0) =
        (E.LFunction p : ℂ) * c n := by
    intro p hp
    refine hhecke N₀ p hN₀_pos hp f₀ (E.LFunction p : ℂ) ?_
    intro τ
    by_cases hpN : p ∣ N₀
    · simp only [hpN, ↓reduceIte, zero_add]
      exact hf₀_bad p hp hpN τ
    · simp only [hpN, ↓reduceIte]
      exact hf₀_good p hp hpN τ
  obtain ⟨g, hg1, hgmul, hgpp, hgprime⟩ :=
    hnorm N₀ hN₀_pos f₀ (fun p => (E.LFunction p : ℂ)) hf₀_ne hf₀_rec
  exact ⟨N₀, hN₀_pos, hN₀_bad, g, hg1, hgmul, hgpp, hgprime⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1
