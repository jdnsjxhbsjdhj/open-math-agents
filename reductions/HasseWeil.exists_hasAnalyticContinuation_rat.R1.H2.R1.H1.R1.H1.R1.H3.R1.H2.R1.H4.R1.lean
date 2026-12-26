import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

-- Credit: @drdedge

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4`
(Ribet-Carayol-Diamond level lowering mod 3 for globally minimal semistable curves) to three
independent pillars:

1. `H1`: Atkin-Lehner primitive newform extraction: every nonzero good-prime weight-2 cusp
   eigenform `g₀ ∈ S₂(Γ₀(K))` descends to a normalized primitive newform `g₁ ∈ S₂(Γ₀(K₀))` at a
   positive divisor `K₀ ∣ K` matching the eigenvalues `μ₀ p` at all primes `p ∤ K`.
2. `H2`: Pure Ribet-Carayol-Diamond level lowering mod 3 from a primitive weight-2 newform
   `g₁ ∈ S₂(Γ₀(K₀))` (`Eigen g₁ ∧ New g₁`) congruent modulo a maximal ideal `I₀ ∋ 3` to `W`
   outside a positive modulus `S`, to a normalized weight-2 `q`-expansion eigenform `g ∈ S₂(Γ₀(M))`
   at a positive divisor `M ∣ N` congruent modulo `I ∋ 3` outside `3 * N`.
3. `H3`: Fourier-to-analytic Hecke bridge: any normalized weight-2 cusp form on `Γ₀(M)`
   satisfying the good-prime `q`-expansion Hecke recurrence is nonzero and satisfies the analytic
   `T_p`-eigenform identity on `ℍ` for all primes `p ∤ M`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1

open Complex Real UpperHalfPlane CongruenceSubgroup WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical

/-- Atkin-Lehner primitive newform extraction from any nonzero good-prime weight-2 cusp
eigenform on `Γ₀(K)`. -/
def H1 : Prop :=
  ∀ (K : ℕ), 0 < K →
    ∀ (g₀ : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2) (μ₀ : ℕ → ℂ),
      g₀ ≠ 0 →
      (∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ τ : ℍ,
        (p : ℂ) * g₀ (ofComplex ((p : ℂ) * (τ : ℂ))) +
          ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g₀ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
          μ₀ p * g₀ τ) →
      ∃ (K₀ : ℕ), 0 < K₀ ∧ K₀ ∣ K ∧
        ∃ g₁ : CuspForm ((Gamma0 K₀).map (mapGL ℝ)) 2,
          let c : ℕ → ℂ := fun n => (qExpansion 1 g₁).coeff n
          c 1 = 1 ∧
          (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
            c (p * n) + (if p ∣ K₀ then 0 else if p ∣ n then (p : ℂ) * c (n / p) else 0) =
              c p * c n) ∧
          (∀ D : ℕ, 0 < D → D ∣ K₀ → D < K₀ →
            ∀ h : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
              let d : ℕ → ℂ := fun n => (qExpansion 1 h).coeff n
              d 1 = 1 →
              (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
                d (p * n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * d (n / p) else 0) =
                  d p * d n) →
              ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ K₀ → d p = c p)) ∧
          (∀ p : ℕ, p.Prime → ¬ p ∣ K → c p = μ₀ p)

/-- Ribet-Carayol-Diamond level lowering mod 3 for primitive weight-2 newforms. -/
def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∀ (K₀ S : ℕ), 0 < K₀ → 0 < S →
      ∀ (g₁ : CuspForm ((Gamma0 K₀).map (mapGL ℝ)) 2) (R₀ : Subring ℂ) (I₀ : Ideal R₀),
        let c : ℕ → ℂ := fun n => (qExpansion 1 g₁).coeff n
        c 1 = 1 →
        (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
          c (p * n) + (if p ∣ K₀ then 0 else if p ∣ n then (p : ℂ) * c (n / p) else 0) =
            c p * c n) →
        (∀ D : ℕ, 0 < D → D ∣ K₀ → D < K₀ →
          ∀ h : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
            let d : ℕ → ℂ := fun n => (qExpansion 1 h).coeff n
            d 1 = 1 →
            (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
              d (p * n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * d (n / p) else 0) =
                d p * d n) →
            ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ K₀ → d p = c p)) →
        I₀.IsMaximal → (3 : R₀) ∈ I₀ →
        (∀ p : ℕ, p.Prime → ¬ p ∣ S →
          ∃ hmem : c p ∈ R₀,
            (⟨c p, hmem⟩ -
              (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : R₀)) ∈ I₀) →
        ∃ (M : ℕ), 0 < M ∧ M ∣ N ∧
          ∃ (g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) (R : Subring ℂ) (I : Ideal R),
            let b : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
            b 1 = 1 ∧
            (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ n : ℕ, 0 < n →
              b (p * n) + (if p ∣ n then (p : ℂ) * b (n / p) else 0) = b p * b n) ∧
            I.IsMaximal ∧ (3 : R) ∈ I ∧
            ∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N →
              ∃ hmem : b p ∈ R,
                (⟨b p, hmem⟩ -
                  (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : R)) ∈ I

/-- Fourier-to-analytic Hecke bridge: a normalized weight-2 cusp form on `Γ₀(M)` satisfying the
good-prime `q`-expansion Hecke recurrence is nonzero and is an analytic `T_p`-eigenform on `ℍ`. -/
def H3 : Prop :=
  ∀ (M : ℕ), 0 < M →
    ∀ (g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2),
      let b : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
      b 1 = 1 →
      (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ n : ℕ, 0 < n →
        b (p * n) + (if p ∣ n then (p : ℂ) * b (n / p) else 0) = b p * b n) →
      g ≠ 0 ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ τ : ℍ,
        (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
          ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
          b p * g τ

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro hextract hribet hbridge W hΔ hcop hpsi
  dsimp only
  rintro ⟨K, hK_pos, g₀, μ₀, R₀, I₀, hg₀_ne, hg₀_hecke, hI₀_max, h3I₀, hg₀_cong⟩
  let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
  have hN_pos : 0 < N := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hS_pos : 0 < 3 * K * N := by positivity
  obtain ⟨K₀, hK₀_pos, hK₀_dvd, g₁, hc1, hcrec, hcnew, hcmatch⟩ :=
    hextract K hK_pos g₀ μ₀ hg₀_ne hg₀_hecke
  have hcong₁ : ∀ p : ℕ, p.Prime → ¬ p ∣ 3 * K * N →
      ∃ hmem : (qExpansion 1 g₁).coeff p ∈ R₀,
        (⟨(qExpansion 1 g₁).coeff p, hmem⟩ -
          (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : R₀)) ∈ I₀ := by
    intro p hp hpS
    have hpK : ¬ p ∣ K := fun hd => hpS (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 3) N)
    have hcp : (qExpansion 1 g₁).coeff p = μ₀ p := hcmatch p hp hpK
    rw [hcp]
    exact hg₀_cong p hp hpS
  obtain ⟨M, hM_pos, hM_dvd, g, R, I, hb1, hbrec, hI_max, h3I, hg_cong⟩ :=
    hribet W hΔ hcop hpsi K₀ (3 * K * N) hK₀_pos hS_pos g₁ R₀ I₀ hc1 hcrec hcnew hI₀_max h3I₀ hcong₁
  obtain ⟨hg_ne, hg_hecke⟩ := hbridge M hM_pos g hb1 hbrec
  exact ⟨M, hM_pos, hM_dvd, g, fun p => (qExpansion 1 g).coeff p, R, I,
    hg_ne, hg_hecke, hI_max, h3I, hg_cong⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
