import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

-- Credit: @drdedge

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1.H2`
(Atkin-Lehner Fricke eigenform property at minimal level `N` for rational short Weierstrass
elliptic curves `y^2 = x^3 + A x + B`) to three independent pillars:

1. `H1`: Atkin-Lehner Fricke eigenform theorem for primitive weight-2 newforms on `Γ₀(N)`:
   any normalized simultaneous Hecke eigenform (`c 1 = 1` with the unified `T_p`/`U_p`
   `q`-expansion recurrence) that is primitive (not matched at good primes `p ∤ N` by any
   normalized Hecke eigenform of strict divisor level `D ∣ N`) is a weight-2 Fricke eigenform.
2. `H2`: Hecke `q`-expansion eigenrelation from `E.LFunction`: if `N > 0` is supported on the
   bad primes of `E` and `f ∈ S₂(Γ₀(N))` matches `E.LFunction n` for all `n ≥ 1`, then `f`
   satisfies `c 1 = 1` and the unified `T_p`/`U_p` `q`-expansion recurrence at every prime `p`.
3. `H3`: Minimal-level conductor support and primitivity (Carayol): if `f ∈ S₂(Γ₀(N))` matches
   `E.LFunction` at minimal level `N > 0`, then `N` is supported on the bad primes of `E` and
   no normalized Hecke eigenform of strict divisor level `D ∣ N` matches `E.LFunction p` for
   all primes `p ∤ N`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical

/-- Atkin-Lehner Fricke eigenform theorem for primitive weight-2 newforms on `Γ₀(N)`. -/
def H1 : Prop :=
  ∀ (N : ℕ), 0 < N →
    ∀ (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2),
      let c : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
      c 1 = 1 →
      (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        c (p * n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * c (n / p) else 0) =
          c p * c n) →
      (∀ D : ℕ, 0 < D → D ∣ N → D < N →
        ∀ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
          let d : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
          d 1 = 1 →
          (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
            d (p * n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * d (n / p) else 0) =
              d p * d n) →
          ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ N → d p = c p)) →
      ∃ lam : ℂ, ∀ τ : ℍ,
        f (ofComplex (-1 / ((N : ℂ) * (τ : ℂ)))) = lam * (N : ℂ) * (τ : ℂ) ^ 2 * f τ

/-- Hecke `q`-expansion eigenrelation from `E.LFunction` matching at a level supported on the
bad primes of `E`. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (N : ℕ), 0 < N →
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) →
      ∀ (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2),
        (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
        let c : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
        c 1 = 1 ∧
        ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
          c (p * n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * c (n / p) else 0) =
            c p * c n

/-- Minimal-level conductor support and primitivity (Carayol): if `f ∈ S₂(Γ₀(N))` matches
`E.LFunction` at minimal level `N > 0`, then `N` is supported on the bad primes of `E` and no
normalized Hecke eigenform of strict divisor level `D ∣ N` matches `E.LFunction p` for all
primes `p ∤ N`. -/
def H3 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (N : ℕ), 0 < N →
      ∀ (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2),
        (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
        (∀ M : ℕ, 0 < M → M < N →
          ¬ ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
            ∀ n : ℕ, 1 ≤ n → (qExpansion 1 g).coeff n = (E.LFunction n : ℂ)) →
        (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
          Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
            ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
              (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) ∧
        ∀ D : ℕ, 0 < D → D ∣ N → D < N →
          ∀ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
            let d : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
            d 1 = 1 →
            (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
              d (p * n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * d (n / p) else 0) =
                d p * d n) →
            ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ N → d p = (E.LFunction p : ℂ))

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1.H2 := by
  intro hfricke heig hcar A B hAB
  dsimp only
  intro N hN f hf hmin
  obtain ⟨hbad, hnew⟩ := hcar A B hAB N hN f hf hmin
  obtain ⟨hc1, hrec⟩ := heig A B hAB N hN hbad f hf
  refine hfricke N hN f hc1 hrec ?_
  intro D hD hDN hDlt g
  dsimp only
  intro hd1 hdrec hmatch
  refine hnew D hD hDN hDlt g hd1 hdrec ?_
  intro p hp hpN
  exact (hmatch p hp hpN).trans (hf p hp.one_le)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1
