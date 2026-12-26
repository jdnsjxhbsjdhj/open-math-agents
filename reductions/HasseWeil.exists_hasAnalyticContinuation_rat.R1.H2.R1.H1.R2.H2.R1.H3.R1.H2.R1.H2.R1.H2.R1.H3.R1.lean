import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc14ac2ea1c5ac9025dd0454a5c610db032eac0d/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.lean#L1853-L1906

/-!
Pass from the mod-three representation to a complex representation of
octahedral type. A faithful lift carries the central involution to the
negative identity, since it has determinant one. The commutator argument
then rules out invariant complex lines. The analytic input only concerns
complex representations, independently of the elliptic curve.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Complex Real UpperHalfPlane CongruenceSubgroup WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups

private lemma irred_complex_of_commutator_neg_one
    {Γ : Type*} [Group Γ] (ρ : Γ →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (g h : Γ) (hcomm : ρ (g * h * g⁻¹ * h⁻¹) = -1) :
    ∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ σ : Γ, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v := by
  intro v hv0
  by_contra hred
  push Not at hred
  obtain ⟨ag, hag⟩ := hred g
  obtain ⟨ah, hah⟩ := hred h
  have hag0 : ag ≠ 0 := by
    intro h0
    apply hv0
    rw [h0, zero_smul] at hag
    have := congrArg (fun w => (ρ g⁻¹).1.mulVec w) hag
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hah0 : ah ≠ 0 := by
    intro h0
    apply hv0
    rw [h0, zero_smul] at hah
    have := congrArg (fun w => (ρ h⁻¹).1.mulVec w) hah
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hag_inv : (ρ g⁻¹).1.mulVec v = ag⁻¹ • v := by
    have := congrArg (fun w => ag⁻¹ • (ρ g⁻¹).1.mulVec w) hag
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hag0,
      one_smul] at this
    exact this.symm
  have hah_inv : (ρ h⁻¹).1.mulVec v = ah⁻¹ • v := by
    have := congrArg (fun w => ah⁻¹ • (ρ h⁻¹).1.mulVec w) hah
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hah0,
      one_smul] at this
    exact this.symm
  have h1 : (ρ (g * h * g⁻¹ * h⁻¹)).1.mulVec v = v := by
    simp only [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hah_inv, Matrix.mulVec_smul,
      hag_inv, hah, hag, smul_smul]
    have hscal : ah⁻¹ * (ag⁻¹ * (ah * ag)) = 1 := by field_simp [hag0, hah0]
    rw [hscal, one_smul]
  have h2 : (ρ (g * h * g⁻¹ * h⁻¹)).1.mulVec v = -v := by
    rw [hcomm]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h3 : v = -v := h1.symm.trans h2
  apply hv0
  ext i
  have hi : v i = -(v i) := by simpa only [Pi.neg_apply] using congrFun h3 i
  change v i = 0
  have h20 : (2 : ℂ) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h20
  linear_combination hi

private lemma commutator_full :
    ∃ g h : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3), g * h * g⁻¹ * h⁻¹ = -1 := by
  let X : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 0; 0, -1]
  let Y : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 1, 0]
  have hX : X * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hY : Y * Y = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨X,X,hX,hX⟩, ⟨Y,Y,hY,hY⟩, ?_⟩
  apply Units.ext
  change X * Y * X * Y = -1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two]


private lemma involution (u : GL (Fin 2) ℂ)
    (hu : u * u = 1) (hd : u.1.det = 1) (hn : u ≠ 1) : u = -1 := by
  have hs : u.1 * u.1 = 1 := congrArg Units.val hu
  have ha : u.1 = u.1.adjugate := by
    calc
      u.1 = u.1 * (u.1 * u.1.adjugate) := by rw [Matrix.mul_adjugate, hd, one_smul, mul_one]
      _ = u.1.adjugate := by rw [← mul_assoc, hs, one_mul]
  rw [Matrix.adjugate_fin_two] at ha
  have hdiag : u.1 0 0 = u.1 1 1 := congrArg (fun A => A 0 0) ha
  have h01 : u.1 0 1 = -u.1 0 1 := congrArg (fun A => A 0 1) ha
  have h10 : u.1 1 0 = -u.1 1 0 := congrArg (fun A => A 1 0) ha
  have hb : u.1 0 1 = 0 := by linear_combination h01 / 2
  have hc : u.1 1 0 = 0 := by linear_combination h10 / 2
  rw [Matrix.det_fin_two, hb, zero_mul, sub_zero, ← hdiag] at hd
  have hv : u.1 0 0 ^ 2 = 1 := by simpa only [sq] using hd
  rcases sq_eq_one_iff.mp hv with hp | hm
  · exfalso
    apply hn
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← hdiag, hp, hb, hc]
  · apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← hdiag, hm, hb, hc]

/-- Arithmetic of the full three-torsion field in the non-cube case. -/
def H1 : Prop :=
  let chi3 (d : ℤ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (¬ ∃ x : ℚ, 3 * x ^ 4 + (W.b₂ : ℚ) * x ^ 3 + 3 * (W.b₄ : ℚ) * x ^ 2 +
      3 * (W.b₆ : ℚ) * x + (W.b₈ : ℚ) = 0) →
    (¬ ∃ d : ℤ, W.Δ = d ^ 3) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∃ (L : Subfield ℂ) (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (c : L ≃ₐ[ℚ] L) (ρbar : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)),
      (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) ∧
      (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
        ∀ σ : L ≃ₐ[ℚ] L,
          (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
            (chi3 (ZMod.val (ρbar σ).1.det : ℤ) : ℂ) *
              (Complex.I * (Real.sqrt 3 : ℂ))) ∧
      Function.Surjective ρbar ∧
      (∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * N) →
        ∃ (P : Ideal (integralClosure ℤ L)), P.IsMaximal ∧
          ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
          (∀ τ : L ≃ₐ[ℚ] L,
            (∀ x : integralClosure ℤ L,
              ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) ∧
          ∃ σ : L ≃ₐ[ℚ] L,
            (∀ x : integralClosure ℤ L,
              ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) ∧
            (ρbar σ).1.det = (p : ZMod 3) ∧
            Matrix.trace (ρbar σ).1 =
              (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : ZMod 3))

/-- Octahedral weight-one modularity with prescribed ramification support. -/
def H2 : Prop :=
  let chi3 (d : ℤ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (c : L ≃ₐ[ℚ] L) (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) →
    (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ σ : L ≃ₐ[ℚ] L,
        (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
          Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ))) →
    (∀ v : Fin 2 → ℂ, v ≠ 0 →
      ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v) →
    Nonempty ((MonoidHom.range ρ) ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) →
    ∀ S : ℕ, 0 < S → 3 ∣ S →
    (∀ p : ℕ, p.Prime → ¬ p ∣ S →
        ∃ (P : Ideal (integralClosure ℤ L)), P.IsMaximal ∧
          ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
          (∀ τ : L ≃ₐ[ℚ] L,
            (∀ x : integralClosure ℤ L,
              ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1)) →
      ∃ K : ℕ, 0 < K ∧ 3 ∣ K ∧ (∀ p : ℕ, p.Prime → p ∣ K → p ∣ S) ∧
        ∃ (h₀ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (lam : ℕ → ℂ),
          h₀ ≠ 0 ∧
          (∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
            (h₀ : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (h₀ : ℍ → ℂ)) ∧
          (∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ τ : ℍ,
            (chi3 p : ℂ) * h₀ (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
                h₀ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              lam p * h₀ τ) ∧
          (∀ p : ℕ, p.Prime → ¬ p ∣ S →
          ∀ (P : Ideal (integralClosure ℤ L)), P.IsMaximal →
            ((p : ℤ) : integralClosure ℤ L) ∈ P →
            (∀ τ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) →
            ∀ σ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) →
              lam p = Matrix.trace (ρ σ).1)

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro hgal hoct ι hinj hdet _ _ W hW hcop hroot hcube
  let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
  obtain ⟨L, hfin, hgalL, c, ρbar, hc_conj, ⟨hs3, hs3_act⟩, hsurj, hfrob_bar⟩ :=
    hgal W hW hcop hroot hcube
  have : FiniteDimensional ℚ L := hfin
  have : IsGalois ℚ L := hgalL
  have hneg : ι (-1) = -1 := by
    apply involution
    · rw [← map_mul, neg_mul_neg, one_mul, map_one]
    · rw [hdet]
      have he : ((-1 : GL (Fin 2) (ZMod 3)).1.det) = 1 := by
        simp [Matrix.det_fin_two]
      rw [he, show ZMod.val (1 : ZMod 3) = 1 by decide]
      norm_num
    · rw [← map_one ι]
      intro he
      have he' : (-1 : GL (Fin 2) (ZMod 3)) = 1 := hinj he
      have hbad : (-1 : ZMod 3) = 1 := by
        simpa using congrArg (fun m : GL (Fin 2) (ZMod 3) => m.1 0 0) he'
      exact (by decide : (-1 : ZMod 3) ≠ 1) hbad
  let ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ := ι.comp ρbar
  have hdet_ρ : ∃ hs3' : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ σ : L ≃ₐ[ℚ] L,
        (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3'⟩ : ℂ) =
          Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ)) := by
    refine ⟨hs3, fun σ => ?_⟩
    rw [hs3_act σ]
    simp only [ρ, MonoidHom.comp_apply, hdet]
  obtain ⟨g, h, hcomm⟩ := commutator_full
  obtain ⟨σg, hg⟩ := hsurj g
  obtain ⟨σh, hh⟩ := hsurj h
  have hirred_ρ : ∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v := by
    refine irred_complex_of_commutator_neg_one ρ σg σh ?_
    change ι (ρbar (σg * σh * σg⁻¹ * σh⁻¹)) = -1
    have hbar : ρbar (σg * σh * σg⁻¹ * σh⁻¹) = -1 := by
      simp only [map_mul, map_inv, hg, hh]
      exact hcomm
    rw [hbar, hneg]
  have heq_range : Nonempty ((MonoidHom.range ρ) ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
    let φ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* MonoidHom.range ρ :=
      { toFun := fun g => ⟨ι g, by
          obtain ⟨σ, rfl⟩ := hsurj g
          exact ⟨σ, rfl⟩⟩
        map_one' := by apply Subtype.ext; exact map_one ι
        map_mul' := fun x y => by apply Subtype.ext; exact map_mul ι x y }
    let e : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ≃* MonoidHom.range ρ :=
      MulEquiv.ofBijective φ
        ⟨fun x y h => hinj (congrArg Subtype.val h),
         fun ⟨y, σ, hσ⟩ => ⟨ρbar σ, Subtype.ext hσ⟩⟩
    exact ⟨e.symm⟩

  have hN : 0 < N := by
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).pos
  have hS : 0 < 3 * N := Nat.mul_pos (by decide) hN
  obtain ⟨K,hK,h3K,hsupp,f,lam,hf,hneb,heig,htr⟩ :=
    hoct L c ρ hc_conj hdet_ρ hirred_ρ heq_range (3*N) hS (dvd_mul_right 3 N)
      (fun p hp hpN => by
        obtain ⟨P,hP,hpP,hur,_⟩ := hfrob_bar p hp hpN
        exact ⟨P,hP,hpP,hur⟩)
  refine ⟨K,hK,h3K,hsupp,f,lam,hf,hneb,heig,?_⟩
  intro p hp hpN
  obtain ⟨P,hP,hpP,hur,σ,hσ,hd,ht⟩ := hfrob_bar p hp hpN
  refine ⟨ρbar σ, ?_, hd, htr p hp hpN P hP hpP hur σ hσ⟩
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one] using ht

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
