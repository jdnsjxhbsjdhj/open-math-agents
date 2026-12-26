import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1`
(existence of the mod-3 Galois representation `ρ̄_{W,3}` attached to the 3-torsion of a globally
minimal semistable integral elliptic curve `W` with no rational root of `Ψ₃`) into two independent
components:

1. `H1`: Construction of the 3-torsion splitting field `L ⊆ ℂ`, complex conjugation `c`, irreducible
   representation `ρbar : Gal(L/ℚ) → GL₂(𝔽₃)` with cyclotomic determinant `χ_{-3}`, unramifiedness
   at every prime `p ∤ 3 * N`, and existence of a Frobenius element `σ` whose action on `𝔽₃²`
   intertwines with geometric Frobenius `(x, y) ↦ (x^p, y^p)` on the 3-torsion of `W mod p` over a
   field extension `k` of `ZMod p`.
2. `H2`: Pure finite-field Frobenius trace mod 3: for any prime `p ≠ 3`, any smooth Weierstrass
   curve `E` over `ZMod p`, and any field extension `k` over `ZMod p` containing all 9 three-torsion
   points of `E`, the trace of the matrix of geometric Frobenius `(x, y) ↦ (x^p, y^p)` on `E(k)[3]`
   equals `p + 1 - Nat.card E(ZMod p)` in `ZMod 3`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

open WeierstrassCurve

private lemma prime_dvd_rad_iff {Δ : ℤ} (hΔ : Δ ≠ 0) {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ q ∈ Δ.natAbs.primeFactors, q) ↔ (p : ℤ) ∣ Δ := by
  have hne : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [Int.natCast_dvd]
  constructor
  · intro h
    rw [hp.prime.dvd_finsetProd_iff] at h
    obtain ⟨q, hq, hpq⟩ := h
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq').mp hpq
    subst heq
    exact Nat.dvd_of_mem_primeFactors hq
  · intro h
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h, hne⟩)

open scoped Classical in
/-- Construction of the mod-3 Galois representation attached to the 3-torsion of `W` over `ℚ`,
together with good reduction mod `p` for every prime `p ∤ 3 * N` and intertwining of a Frobenius
element `σ` with geometric Frobenius `(x, y) ↦ (x^p, y^p)` on the 3-torsion of `W mod p`. -/
def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∃ (L : Subfield ℂ) (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (c : L ≃ₐ[ℚ] L) (ρbar : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)),
      (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) ∧
      (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
        ∀ σ : L ≃ₐ[ℚ] L,
          (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
            (if Matrix.det (ρbar σ).1 = 1 then (1 : ℂ) else -1) *
              (Complex.I * (Real.sqrt 3 : ℂ))) ∧
      (∀ v : Fin 2 → ZMod 3, v ≠ 0 →
        ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ZMod 3, (ρbar σ).1.mulVec v ≠ a • v) ∧
      (∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * N) →
        ∃ (P : Ideal (integralClosure ℤ L)), P.IsMaximal ∧
          ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
          (∀ τ : L ≃ₐ[ℚ] L,
            (∀ x : integralClosure ℤ L,
              ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) ∧
          ∃ σ : L ≃ₐ[ℚ] L,
            (∀ x : integralClosure ℤ L,
              ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) ∧
            ∃ (k : Type) (_ : Field k) (ι : ZMod p →+* k)
              (e : (Fin 2 → ZMod 3) → ((W.map (Int.castRingHom (ZMod p))).map ι).toAffine.Point),
              Function.Injective e ∧
              (∀ u v, e (u + v) = e u + e v) ∧
              (∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q) ∧
              (∀ v x y h, e v = .some x y h →
                ∃ h', e ((ρbar σ).1.mulVec v) = .some (x ^ p) (y ^ p) h'))

open scoped Classical in
/-- Finite-field Frobenius trace mod 3: for any prime `p ≠ 3`, any smooth Weierstrass curve `E`
over `ZMod p`, any field extension `k` over `ZMod p` containing all 9 three-torsion points of `E`,
and any matrix `M ∈ GL₂(ZMod 3)` representing geometric Frobenius `(x, y) ↦ (x^p, y^p)` on
`E(k)[3]`, we have `trace M = p + 1 - Nat.card E(ZMod p)` in `ZMod 3`. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 3 →
    ∀ (E : WeierstrassCurve (ZMod p)), E.Δ ≠ 0 →
    ∀ (k : Type) [Field k] (ι : ZMod p →+* k)
      (e : (Fin 2 → ZMod 3) → (E.map ι).toAffine.Point)
      (M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)),
      Function.Injective e →
      (∀ u v, e (u + v) = e u + e v) →
      (∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q) →
      (∀ v x y h, e v = .some x y h →
        ∃ h', e (M.1.mulVec v) = .some (x ^ p) (y ^ p) h') →
      Matrix.trace M.1 = (((p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ)) : ZMod 3)

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  intro hrep htrace W hΔ hcop hpsi
  let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
  obtain ⟨L, hfin, hgal, c, ρbar, hc_conj, hs3, hirred, hfrob⟩ := hrep W hΔ hcop hpsi
  refine ⟨L, hfin, hgal, c, ρbar, hc_conj, hs3, hirred, ?_⟩
  intro p hp hp3N
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact hp3N (dvd_mul_right 3 N)
  have hpN : ¬ (p ∣ N) := fun h => hp3N (dvd_mul_of_dvd_right h 3)
  have hpΔ : ¬ ((p : ℤ) ∣ W.Δ) := mt (prime_dvd_rad_iff hΔ hp).mpr hpN
  have hEΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    intro h0
    have hdiv : (p : ℤ) ∣ W.Δ := (ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mp h0
    exact hpΔ hdiv
  obtain ⟨P, hP_max, hpP, hP_unram, σ, hσ_frob, k, hk, ι, e, he_inj, he_add, he_tor, he_frob⟩ :=
    hfrob p hp hp3N
  refine ⟨P, hP_max, hpP, hP_unram, σ, hσ_frob, ?_⟩
  exact @htrace p hp hp3 (W.map (Int.castRingHom (ZMod p))) hEΔ k hk ι e (ρbar σ)
    he_inj he_add he_tor he_frob

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
