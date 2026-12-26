import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Descent of improvements of a minimal equation

An unramified Galois extension preserves minimality, even in residue
characteristics two and three. Compare an integral equation with each of
its conjugates, then average the three translation parameters against
an integral element of trace one. The scale can be chosen in the base
field by equality of value groups.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup IsDiscreteValuationRing
open scoped Classical WithZero

private lemma integral_iff_bounds (R K : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (E : WeierstrassCurve K) :
    let v := (maximalIdeal R).valuation K
    E.IsIntegral R ↔ v E.a₁ ≤ 1 ∧ v E.a₂ ≤ 1 ∧ v E.a₃ ≤ 1 ∧ v E.a₄ ≤ 1 ∧ v E.a₆ ≤ 1 := by
  constructor
  · rintro ⟨⟨W, rfl⟩⟩
    exact ⟨(maximalIdeal R).valuation_le_one W.a₁, (maximalIdeal R).valuation_le_one W.a₂,
      (maximalIdeal R).valuation_le_one W.a₃, (maximalIdeal R).valuation_le_one W.a₄,
      (maximalIdeal R).valuation_le_one W.a₆⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₆⟩
    exact isIntegral_of_exists_lift R (exists_lift_of_le_one h₁) (exists_lift_of_le_one h₂)
      (exists_lift_of_le_one h₃) (exists_lift_of_le_one h₄) (exists_lift_of_le_one h₆)

private lemma integral_change (K : Type) [Field K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K) (C : VariableChange K)
    (h : v E.a₁ ≤ 1 ∧ v E.a₂ ≤ 1 ∧ v E.a₃ ≤ 1 ∧ v E.a₄ ≤ 1 ∧ v E.a₆ ≤ 1)
    (hu : v C.u.val = 1) (hc : v C.r ≤ 1 ∧ v C.s ≤ 1 ∧ v C.t ≤ 1) :
    v (C • E).a₁ ≤ 1 ∧ v (C • E).a₂ ≤ 1 ∧ v (C • E).a₃ ≤ 1 ∧
    v (C • E).a₄ ≤ 1 ∧ v (C • E).a₆ ≤ 1 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₆⟩ := h
  obtain ⟨hr,hs,ht⟩ := hc
  have hi : v (C.u⁻¹ : Kˣ).val ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, Valuation.map_inv, hu, inv_one]
  have htwo : v (2 : K) ≤ 1 := by
    rw [← one_add_one_eq_two]
    exact v.map_add_le (map_one v).le (map_one v).le
  have hthree : v (3 : K) ≤ 1 := by
    rw [show (3 : K) = 2+1 by norm_num]
    exact v.map_add_le htwo (map_one v).le
  have prod {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x*y) ≤ 1 := by
    rw [Valuation.map_mul]
    exact mul_le_one₀ hx zero_le hy
  have power {x : K} {n : ℕ} (hx : v x ≤ 1) : v (x^n) ≤ 1 := by
    rw [Valuation.map_pow]
    exact pow_le_one₀ zero_le hx
  simp only [variableChange_def]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    repeat' first | assumption | apply v.map_add_le | apply v.map_sub_le | apply prod | apply power

/-- Local compatibility with an unramified torsion extension. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0,0,0,(A : ℚ),(B : ℚ)⟩
    ∀ N : ℕ, 0 < N →
      (∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        f ≠ 0 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ τ : ℍ,
          (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
            (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            (E.LFunction p : ℂ) * f τ) →
      ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        let F := v.adicCompletion ℚ
        let R := v.adicCompletionIntegers ℚ
        let M := (E.baseChange F).minimal R
        ¬ Nat.card (IsLocalRing.ResidueField R) ^ 2 ∣ N →
        ∃ (S K : Type) (_ : CommRing S) (_ : IsDomain S) (_ : IsDiscreteValuationRing S)
          (_ : Field K) (_ : CharZero K) (_ : Algebra S K) (_ : IsFractionRing S K)
          (_ : Algebra F K) (_ : FiniteDimensional F K) (_ : IsGalois F K),
          let w := (maximalIdeal S).valuation K
          (∀ x, w (algebraMap F K x) = (maximalIdeal R).valuation F x) ∧
          (∀ (σ : K ≃ₐ[F] K) x, w (σ x) = w x) ∧
          (∀ σ τ : K ≃ₐ[F] K, σ ≠ τ → ∃ x, w x ≤ 1 ∧ w (σ x - τ x) = 1) ∧
          ∃ l : ℕ, (l = 5 ∨ l = 7) ∧ (l : IsLocalRing.ResidueField S) ≠ 0 ∧
            ∃ P : (M.map (algebraMap F K)).toAffine.Point, P ≠ 0 ∧ l • P = 0

/-- Integral trace one from distinct residue actions. -/
def H2 : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    (v : Valuation K ℤᵐ⁰), (∀ (σ : K ≃ₐ[F] K) x, v (σ x) = v x) →
    (∀ σ τ : K ≃ₐ[F] K, σ ≠ τ → ∃ x : K, v x ≤ 1 ∧ v (σ x - τ x) = 1) →
    ∃ α : K, v α ≤ 1 ∧ Algebra.trace F K α = 1

/-- An isomorphism of integral equations with unit scale is integral. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K) (C : VariableChange K),
    v C.u.val = 1 →
    (v E.a₁ ≤ 1 ∧ v E.a₂ ≤ 1 ∧ v E.a₃ ≤ 1 ∧ v E.a₄ ≤ 1 ∧ v E.a₆ ≤ 1) →
    (v (C • E).a₁ ≤ 1 ∧ v (C • E).a₂ ≤ 1 ∧ v (C • E).a₃ ≤ 1 ∧
      v (C • E).a₄ ≤ 1 ∧ v (C • E).a₆ ≤ 1) →
    v C.r ≤ 1 ∧ v C.s ≤ 1 ∧ v C.t ≤ 1

/-- Trace averaging of an affine translate of the change parameters. -/
def H4 : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    (v : Valuation K ℤᵐ⁰), (∀ (σ : K ≃ₐ[F] K) x, v (σ x) = v x) →
    ∀ α : K, v α ≤ 1 → Algebra.trace F K α = 1 →
    ∀ (C Y : VariableChange K) (u : Fˣ),
    (∀ σ : K ≃ₐ[F] K, let Z := C.map σ.toAlgHom.toRingHom * Y
      v Z.r ≤ 1 ∧ v Z.s ≤ 1 ∧ v Z.t ≤ 1) →
    ∃ D : VariableChange F, D.u = u ∧
      let Z := D.map (algebraMap F K) * Y
      v Z.r ≤ 1 ∧ v Z.s ≤ 1 ∧ v Z.t ≤ 1

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro localData traceOne bounds average A B hd E N hN hf v F R M hp
  obtain ⟨S, K, sr, sd, sv, kf, kc, sk, fk, alg, dim, gal, hbase, hinv, hsep, torsion⟩ :=
    localData A B hd N hN hf v hp
  let ι := algebraMap F K
  let W := M.map ι
  let w := (maximalIdeal S).valuation K
  let w₀ := (maximalIdeal R).valuation F
  change ∀ x, w (ι x) = w₀ x at hbase
  change ∀ (σ : K ≃ₐ[F] K) x, w (σ x) = w x at hinv
  refine ⟨S,K,sr,sd,sv,kf,kc,sk,fk,ι,?_,fun x hx => (hbase x).trans_lt hx,torsion⟩
  have transfer (L : WeierstrassCurve F) : (L.map ι).IsIntegral S ↔ L.IsIntegral R := by
    refine (integral_iff_bounds S K (L.map ι)).trans
      (Iff.trans ?_ (integral_iff_bounds R F L).symm)
    simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
    simp only [w, w₀] at hbase
    simp only [hbase]
  haveI hi : W.IsIntegral S := (transfer M).mpr inferInstance
  obtain ⟨α, hα, htrace⟩ := traceOne F K w hinv hsep
  refine ⟨⟨by simpa only [one_smul] using hi, ?_⟩⟩
  intro C hC _
  haveI hc : (C • W).IsIntegral S := hC
  let L := C • W
  have hL := (integral_iff_bounds S K L).mp hc
  have hu : w C.u.val ≠ 0 := (w.ne_zero_iff).mpr C.u.ne_zero
  obtain ⟨a, ha⟩ := (maximalIdeal R).valuation_surjective F (w C.u.val)
  have hna : a ≠ 0 := fun h => hu (ha.symm.trans (by rw [h, map_zero]))
  let u := Units.mk0 a hna
  have fix (σ : K ≃ₐ[F] K) : W.map σ.toAlgHom.toRingHom = W := by
    ext <;> simp [W, ι, WeierstrassCurve.map]
  have hu' (D : VariableChange K) (h : w D.u.val = w C.u.val) :
      w (D*C⁻¹).u.val = 1 := by
    change w (D.u.val * (C.u⁻¹ : Kˣ).val) = 1
    rw [w.map_mul, Units.val_inv_eq_inv_val, w.map_inv, h, mul_inv_cancel₀ hu]
  obtain ⟨D, hD, hb⟩ := average F K w hinv α hα htrace C C⁻¹ u (by
    intro σ
    let D := C.map σ.toAlgHom.toRingHom
    have eq : (D*C⁻¹) • L = L.map σ.toAlgHom.toRingHom := by
      unfold L
      rw [mul_smul, inv_smul_smul, ← map_variableChange, fix]
    apply bounds K w L (D*C⁻¹) (hu' D (hinv σ C.u.val)) hL
    rw [eq]
    change w (σ L.a₁) ≤ 1 ∧ w (σ L.a₂) ≤ 1 ∧ w (σ L.a₃) ≤ 1 ∧
      w (σ L.a₄) ≤ 1 ∧ w (σ L.a₆) ≤ 1
    simpa only [hinv] using hL)
  have hval : w₀ D.u.val = w C.u.val := by rw [hD]; exact ha
  have he : w (D.map ι).u.val = w C.u.val := (hbase D.u.val).trans hval
  have hDint : (D • M).IsIntegral R := by
    apply (transfer _).mp
    rw [← map_variableChange]
    apply (integral_iff_bounds S K _).mpr
    have h := integral_change K w L (D.map ι * C⁻¹) hL (hu' _ he) hb
    rw [show (D.map ι * C⁻¹) • L = D.map ι • W by
      unfold L
      rw [mul_smul, inv_smul_smul]] at h
    exact h
  have hm := WeierstrassCurve.IsMinimal.val_Δ_maximal (R := R) (W := M)
  have hineq : valuation_Δ_aux R (D • M) ≤ valuation_Δ_aux R ((1 : VariableChange F) • M) :=
    le_of_not_gt fun ht => ht.not_ge (hm.2 hDint ht.le)
  rw [one_smul] at hineq
  have hh := Subtype.coe_le_coe.mpr hineq
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at hh
  change valuation_Δ_aux S (C • W) ≤ valuation_Δ_aux S ((1 : VariableChange K) • W)
  rw [one_smul]
  apply Subtype.coe_le_coe.mp
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral]
  change w (C • W).Δ ≤ w W.Δ
  change w₀ (D • M).Δ ≤ w₀ M.Δ at hh
  have hdelta : w W.Δ = w₀ M.Δ := by unfold W; rw [map_Δ, hbase]
  simp only [variableChange_Δ, Units.val_pow_eq_pow_val, Valuation.map_mul, Valuation.map_pow,
    Units.val_inv_eq_inv_val, Valuation.map_inv, hval, hdelta] at hh ⊢
  exact hh

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
