import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4`
(local-global compatibility `U_p f = ±f` at multiplicative primes `p ∣ N` for globally minimal
semistable integral Weierstrass curves `W`) to three independent components:

1. `H1`: Pure modular-forms Atkin–Lehner theorem at squarefree level `N`: any nonzero good-prime
   weight-2 cusp eigenform on `Γ₀(N)` that does not arise from any proper divisor `D ∣ N` (`D < N`)
   is automatically a `U_p`-eigenform with eigenvalue `ε ∈ {1, -1}` at every prime `p ∣ N`.
2. `H2`: Carayol conductor minimality for semistable curves: no proper divisor `D ∣ N` (`D < N`)
   of the squarefree conductor `N = ∏_{p | Δ} p` admits a nonzero good-prime weight-2 cusp
   eigenform matching `p + 1 - Nat.card W(ZMod p)` away from `N`.
3. `H3`: Carayol multiplicative sign compatibility: whenever a nonzero good-prime eigenform on
   `Γ₀(N)` matching `p + 1 - Nat.card W(ZMod p)` away from `N` satisfies `U_p f = ε • f` with
   `ε ∈ {1, -1}` at a bad prime `p ∣ N`, the sign `ε` equals `+1` for split multiplicative
   reduction and `-1` for non-split multiplicative reduction.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1

open Complex Real UpperHalfPlane CongruenceSubgroup WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical

private lemma squarefree_prod_primeFactors (m : ℕ) : Squarefree (∏ p ∈ m.primeFactors, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hdvd : p ∣ ∏ q ∈ m.primeFactors, q := dvd_trans (dvd_mul_right p p) hsq
  have hmem : p ∈ m.primeFactors := by
    rw [hp.prime.dvd_finsetProd_iff] at hdvd
    obtain ⟨q, hq, hpq⟩ := hdvd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hpq
    rwa [heq]
  rw [← Finset.mul_prod_erase m.primeFactors (fun q => q) hmem] at hsq
  have hdvd_rest : p ∣ ∏ q ∈ m.primeFactors.erase p, q :=
    (mul_dvd_mul_iff_left hp.ne_zero).mp hsq
  rw [hp.prime.dvd_finsetProd_iff] at hdvd_rest
  obtain ⟨q, hq, hpq⟩ := hdvd_rest
  have hq_mem := Finset.mem_erase.mp hq
  have heq : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq_mem.2)).mp hpq
  exact hq_mem.1 heq.symm

/-- Pure modular-forms Atkin–Lehner theorem at squarefree level `N`: any nonzero good-prime
weight-2 cusp eigenform on `Γ₀(N)` with no lower-level counterpart at any proper divisor
`D ∣ N` (`D < N`) is a `U_p`-eigenform with eigenvalue `ε ∈ {1, -1}` for every prime `p ∣ N`. -/
def H1 : Prop :=
  ∀ (N : ℕ), 0 < N → Squarefree N →
    ∀ (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (a : ℕ → ℂ),
      f ≠ 0 →
      (∀ p : ℕ, p.Prime → ¬ (p ∣ N) → ∀ τ : ℍ,
        (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
          ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
          a p * f τ) →
      (∀ D : ℕ, 0 < D → D ∣ N → D < N →
        ¬ ∃ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
          g ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p ∣ N) → ∀ τ : ℍ,
            (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              a p * g τ) →
      ∀ p : ℕ, p.Prime → p ∣ N →
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ τ : ℍ,
          ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (ε : ℂ) * f τ

/-- Carayol conductor minimality: for a globally minimal semistable integral Weierstrass curve
`W`, no proper divisor `D ∣ N` (`D < N`) of `N = ∏_{p | Δ} p` admits a nonzero weight-2 cusp
form matching the good-prime Hecke eigenvalues `p + 1 - Nat.card W(ZMod p)` away from `N`. -/
def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∀ D : ℕ, 0 < D → D ∣ N → D < N →
      ¬ ∃ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
        g ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p ∣ N) → ∀ τ : ℍ,
          (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : ℂ) * g τ

/-- Carayol local-global sign compatibility: for a globally minimal semistable integral curve `W`
and a nonzero good-prime eigenform `f ∈ S₂(Γ₀(N))` matching `p + 1 - Nat.card W(ZMod p)` away
from `N`, any `U_p`-eigenvalue `ε ∈ {1, -1}` at `p ∣ N` equals `+1` iff the tangent quadratic
splits over `ZMod p`. -/
def H3 : Prop :=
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
          ε = if Polynomial.Splits
            ((Polynomial.C W.c₄ * Polynomial.X ^ 2 +
              Polynomial.C (W.a₁ * W.c₄) * Polynomial.X -
              Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).map
              (Int.castRingHom (ZMod p)))
          then 1 else -1

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro hatkin hmin hsign W hΔ hcop
  dsimp only
  intro f hf_ne hf_good p hp hpN τ
  let N : ℕ := ∏ q ∈ W.Δ.natAbs.primeFactors, q
  have hN_pos : 0 < N := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have hN_sq : Squarefree N := squarefree_prod_primeFactors W.Δ.natAbs
  let a : ℕ → ℂ := fun q =>
    (((q : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ)) : ℂ)
  obtain ⟨ε, hε_pm, hε_eig⟩ :=
    hatkin N hN_pos hN_sq f a hf_ne hf_good (hmin W hΔ hcop) p hp hpN
  have hε_eq := hsign W hΔ hcop f hf_ne hf_good p hp hpN ε hε_pm hε_eig
  rw [hε_eig τ]
  congr 1
  exact_mod_cast hε_eq

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
