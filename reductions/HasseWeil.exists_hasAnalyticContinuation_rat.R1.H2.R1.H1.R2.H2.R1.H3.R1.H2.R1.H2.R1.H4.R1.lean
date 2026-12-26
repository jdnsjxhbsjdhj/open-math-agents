import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1

-- Credit: @drdedge

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H4`
(Ribet level lowering at `p = 3` for globally minimal semistable elliptic curves over `ℚ` with
irreducible mod-3 representation) to three independent pillars:

1. `H1`: Atkin-Lehner primitive newform extraction: every normalized weight-2 `q`-expansion
   eigenform `g₀ ∈ S₂(Γ₀(M₀))` descends to a primitive newform `g₁ ∈ S₂(Γ₀(K₀))` at a positive
   divisor `K₀ ∣ M₀` matching `g₀` at all primes `p ∤ M₀`.
2. `H2`: Pure Ribet-Carayol-Diamond level lowering at `p = 3` from a primitive weight-2 newform
   `g₁ ∈ S₂(Γ₀(K₀))` (`K₀` supported on `3 * N`) congruent mod 3 to `ap p` outside `3 * N`,
   to a normalized simultaneous `q`-expansion eigenform `g ∈ S₂(Γ₀(M))` at `M ∣ N`.
3. `H3`: Euler product and algebraic integrality of normalized simultaneous weight-2 cusp
   eigenforms on `Γ₀(M)`: every `g ∈ S₂(Γ₀(M))` satisfying `b 1 = 1` and the `T_p`/`U_p`
   `q`-expansion recurrence satisfies coprime multiplicativity, prime-power Euler product
   recurrences at all primes, and `IsIntegral ℤ (b n)` for all `n : ℕ`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

open Complex Real UpperHalfPlane CongruenceSubgroup WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical

/-- Atkin-Lehner primitive newform extraction from any normalized weight-2 `q`-expansion
eigenform on `Γ₀(M₀)`. -/
def H1 : Prop :=
  ∀ (M₀ : ℕ), 0 < M₀ →
    ∀ (g₀ : CuspForm ((Gamma0 M₀).map (mapGL ℝ)) 2),
      let c₀ : ℕ → ℂ := fun n => (qExpansion 1 g₀).coeff n
      c₀ 1 = 1 →
      (∀ m n : ℕ, m.Coprime n → c₀ (m * n) = c₀ m * c₀ n) →
      (∀ p : ℕ, p.Prime → ¬ p ∣ M₀ → ∀ k : ℕ,
        c₀ (p ^ (k + 2)) = c₀ p * c₀ (p ^ (k + 1)) - (p : ℂ) * c₀ (p ^ k)) →
      ∃ (K₀ : ℕ), 0 < K₀ ∧ K₀ ∣ M₀ ∧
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
          (∀ p : ℕ, p.Prime → ¬ p ∣ M₀ → c p = c₀ p)

/-- Pure Ribet-Carayol-Diamond level lowering at `p = 3` for primitive weight-2 newforms. -/
def H2 : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (¬ ∃ x : ℚ, 3 * x ^ 4 + (W.b₂ : ℚ) * x ^ 3 + 3 * (W.b₄ : ℚ) * x ^ 2 +
      3 * (W.b₆ : ℚ) * x + (W.b₈ : ℚ) = 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let ap (p : ℕ) : ℤ := (p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point
    ∀ (K₀ : ℕ), 0 < K₀ → (∀ p : ℕ, p.Prime → p ∣ K₀ → p ∣ 3 * N) →
      ∀ (g₁ : CuspForm ((Gamma0 K₀).map (mapGL ℝ)) 2),
        let c := fun n => (qExpansion 1 g₁).coeff n
        c 1 = 1 →
        (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
          c (p * n) + (if p ∣ K₀ then 0 else if p ∣ n then (p : ℂ) * c (n / p) else 0) =
            c p * c n) →
        (∀ D : ℕ, 0 < D → D ∣ K₀ → D < K₀ →
          ∀ h : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
            let d := fun n => (qExpansion 1 h).coeff n
            d 1 = 1 →
            (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
              d (p * n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * d (n / p) else 0) =
                d p * d n) →
            ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ K₀ → d p = c p)) →
        (∃ (A₀ : Subring ℂ) (φ₀ : A₀ →+* AlgebraicClosure (ZMod 3)),
          ∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N →
            ∃ hmem : c p ∈ A₀, φ₀ ⟨c p, hmem⟩ = (ap p : AlgebraicClosure (ZMod 3))) →
        ∃ M : ℕ, 0 < M ∧ M ∣ N ∧
          ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
            let b := fun n => (qExpansion 1 g).coeff n
            b 1 = 1 ∧
            (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
              b (p * n) + (if p ∣ M then 0 else if p ∣ n then (p : ℂ) * b (n / p) else 0) =
                b p * b n) ∧
            ∃ (A : Subring ℂ) (hA : ∀ n : ℕ, b n ∈ A) (φ : A →+* AlgebraicClosure (ZMod 3)),
              ∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N →
                φ ⟨b p, hA p⟩ = (ap p : AlgebraicClosure (ZMod 3))

/-- Euler product and algebraic integrality of normalized simultaneous weight-2 cusp
eigenforms on `Γ₀(M)`. -/
def H3 : Prop :=
  ∀ (M : ℕ), 0 < M →
    ∀ (g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2),
      let b : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
      b 1 = 1 →
      (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        b (p * n) + (if p ∣ M then 0 else if p ∣ n then (p : ℂ) * b (n / p) else 0) =
          b p * b n) →
      (∀ m n : ℕ, m.Coprime n → b (m * n) = b m * b n) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ k : ℕ,
        b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - (p : ℂ) * b (p ^ k)) ∧
      (∀ p : ℕ, p.Prime → p ∣ M → ∀ k : ℕ, b (p ^ (k + 1)) = b p * b (p ^ k)) ∧
      (∀ n : ℕ, IsIntegral ℤ (b n))

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro hextract hribet heuler W hΔ hcop hno3
  dsimp only
  intro M₀ hM₀_pos hM₀_supp g₀ ⟨hc₀1, hc₀mul, hc₀good, _⟩ _ ⟨A₀, hA₀, φ₀, hφ₀⟩
  obtain ⟨K₀, hK₀_pos, hK₀_dvd, g₁, hc1, hcrec, hcnew, hcmatch⟩ :=
    hextract M₀ hM₀_pos g₀ hc₀1 hc₀mul hc₀good
  have hK₀_supp : ∀ p : ℕ, p.Prime → p ∣ K₀ → p ∣ 3 * ∏ q ∈ W.Δ.natAbs.primeFactors, q :=
    fun p hp hpK₀ => hM₀_supp p hp (dvd_trans hpK₀ hK₀_dvd)
  have hcong₁ : ∃ (A₀ : Subring ℂ) (φ₀ : A₀ →+* AlgebraicClosure (ZMod 3)),
      ∀ p : ℕ, p.Prime → ¬ p ∣ 3 * ∏ q ∈ W.Δ.natAbs.primeFactors, q →
        ∃ hmem : (qExpansion 1 g₁).coeff p ∈ A₀,
          φ₀ ⟨(qExpansion 1 g₁).coeff p, hmem⟩ =
            (((p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) :
              AlgebraicClosure (ZMod 3)) := by
    refine ⟨A₀, φ₀, fun p hp hp3N => ?_⟩
    have hpM₀ : ¬ p ∣ M₀ := fun hd => hp3N (hM₀_supp p hp hd)
    have hcp : (qExpansion 1 g₁).coeff p = (qExpansion 1 g₀).coeff p := hcmatch p hp hpM₀
    refine ⟨hcp ▸ hA₀ p, ?_⟩
    have hsub : (⟨(qExpansion 1 g₁).coeff p, hcp ▸ hA₀ p⟩ : A₀) =
        ⟨(qExpansion 1 g₀).coeff p, hA₀ p⟩ := Subtype.ext hcp
    rw [hsub]
    exact hφ₀ p hp hp3N
  obtain ⟨M, hM_pos, hM_dvd, g, hb1, hbrec, A, hA, φ, hφ⟩ :=
    hribet W hΔ hcop hno3 K₀ hK₀_pos hK₀_supp g₁ hc1 hcrec hcnew hcong₁
  obtain ⟨hbmul, hbgood, hbbad, hbint⟩ := heuler M hM_pos g hb1 hbrec
  exact ⟨M, hM_pos, hM_dvd, g, ⟨hb1, hbmul, hbgood, hbbad⟩, hbint, A, hA, φ, hφ⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
