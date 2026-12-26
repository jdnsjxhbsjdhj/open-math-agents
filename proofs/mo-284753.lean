import OMAStatements.S_mo_284753

/-!
# Weakly holomorphic modular forms as equivariant homogeneous functions on H x C*

Source: https://mathoverflow.net/questions/284753
Credit: @Kay0k1

Proof of the left SL(2, Z)-action on H x C*, the bijection between weight-k Gamma-modular
functions and Gamma-invariant weight-(-k)-homogeneous functions on H x C*, and elliptic-point
vanishing when Gamma contains torsion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284753.main := by
  intro Γ k
  dsimp only
  set j : Matrix.SpecialLinearGroup (Fin 2) ℤ → UpperHalfPlane → ℂˣ :=
    fun γ τ => Units.mk0 (UpperHalfPlane.denom γ τ) (UpperHalfPlane.denom_ne_zero γ τ)
  set act : Matrix.SpecialLinearGroup (Fin 2) ℤ → UpperHalfPlane × ℂˣ → UpperHalfPlane × ℂˣ :=
    fun γ p => (γ • p.1, j γ p.1 * p.2)
  have hj_one : ∀ τ : UpperHalfPlane, j 1 τ = 1 := by
    intro τ
    ext
    simp [j, UpperHalfPlane.denom]
  have hj_mul : ∀ (γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane),
      j (γ₁ * γ₂) τ = j γ₁ (γ₂ • τ) * j γ₂ τ := by
    intro γ₁ γ₂ τ
    ext
    simp only [j, Units.val_mul, Units.val_mk0, map_mul]
    rw [UpperHalfPlane.denom_cocycle _ _ τ.im_ne_zero]
    have hsmul : (↑(γ₂ • τ) : ℂ) =
        UpperHalfPlane.num (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ₂)) (↑τ) /
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ₂)) (↑τ) := by
      have hdet : 0 < ((γ₂ : Matrix (Fin 2) (Fin 2) ℤ).map fun x : ℤ => (x : ℝ)).det := by
        have h1 : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ₂).1.det = 1 :=
          ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ₂).prop
        have h2 : ((γ₂ : Matrix (Fin 2) (Fin 2) ℤ).map fun x : ℤ => (x : ℝ)).det = 1 := by
          simpa [Matrix.SpecialLinearGroup.map_apply_coe] using h1
        linarith
      simp [UpperHalfPlane.coe_smul, UpperHalfPlane.σ, hdet, UpperHalfPlane.num, UpperHalfPlane.denom,
            Matrix.SpecialLinearGroup.toGL]
    rw [hsmul]
  have hact_one : ∀ p : UpperHalfPlane × ℂˣ, act 1 p = p := by
    intro ⟨τ, t⟩
    simp [act, hj_one]
  have hact_mul : ∀ (γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p : UpperHalfPlane × ℂˣ),
      act (γ₁ * γ₂) p = act γ₁ (act γ₂ p) := by
    intro γ₁ γ₂ ⟨τ, t⟩
    ext
    · simp [act, mul_smul]
    · simp [act, hj_mul, mul_assoc]
  refine ⟨hact_one, hact_mul, ?_, ?_⟩
  · let toFun :
        { f : UpperHalfPlane → ℂ //
          ∀ γ ∈ Γ, ∀ τ : UpperHalfPlane, f (γ • τ) = (j γ τ : ℂ) ^ k * f τ } →
        { F : UpperHalfPlane × ℂˣ → ℂ //
          (∀ γ ∈ Γ, ∀ p : UpperHalfPlane × ℂˣ, F (act γ p) = F p) ∧
          (∀ (τ : UpperHalfPlane) (t lam : ℂˣ), F (τ, lam * t) = (lam : ℂ) ^ (-k) * F (τ, t)) } :=
      fun f => ⟨fun p => (p.2 : ℂ) ^ (-k) * f.1 p.1, by
        constructor
        · intro γ hγ ⟨τ, t⟩
          simp only [act]
          have hmod := f.2 γ hγ τ
          rw [hmod, Units.val_mul, mul_zpow]
          have hcancel : (j γ τ : ℂ) ^ (-k) * (j γ τ : ℂ) ^ k = 1 := by
            rw [← zpow_add₀ (Units.ne_zero (j γ τ)), neg_add_cancel, zpow_zero]
          calc (j γ τ : ℂ) ^ (-k) * (t : ℂ) ^ (-k) * ((j γ τ : ℂ) ^ k * f.1 τ)
              = (t : ℂ) ^ (-k) * (((j γ τ : ℂ) ^ (-k) * (j γ τ : ℂ) ^ k) * f.1 τ) := by ring
            _ = (t : ℂ) ^ (-k) * (1 * f.1 τ) := by rw [hcancel]
            _ = (t : ℂ) ^ (-k) * f.1 τ := by ring
        · intro τ t lam
          simp only [Units.val_mul, mul_zpow, mul_assoc]⟩
    let invFun :
        { F : UpperHalfPlane × ℂˣ → ℂ //
          (∀ γ ∈ Γ, ∀ p : UpperHalfPlane × ℂˣ, F (act γ p) = F p) ∧
          (∀ (τ : UpperHalfPlane) (t lam : ℂˣ), F (τ, lam * t) = (lam : ℂ) ^ (-k) * F (τ, t)) } →
        { f : UpperHalfPlane → ℂ //
          ∀ γ ∈ Γ, ∀ τ : UpperHalfPlane, f (γ • τ) = (j γ τ : ℂ) ^ k * f τ } :=
      fun F => ⟨fun τ => F.1 (τ, 1), by
        intro γ hγ τ
        have hinv := F.2.1 γ hγ (τ, 1)
        have hhom := F.2.2 (γ • τ) 1 (j γ τ)
        simp only [act, mul_one] at hinv hhom
        rw [hhom] at hinv
        calc F.1 (γ • τ, 1)
            = 1 * F.1 (γ • τ, 1) := by ring
          _ = ((j γ τ : ℂ) ^ k * (j γ τ : ℂ) ^ (-k)) * F.1 (γ • τ, 1) := by
              rw [← zpow_add₀ (Units.ne_zero (j γ τ)), add_neg_cancel, zpow_zero]
          _ = (j γ τ : ℂ) ^ k * ((j γ τ : ℂ) ^ (-k) * F.1 (γ • τ, 1)) := by ring
          _ = (j γ τ : ℂ) ^ k * F.1 (τ, 1) := by rw [hinv]⟩
    refine ⟨{
      toFun := toFun
      invFun := invFun
      left_inv := by
        intro f
        ext τ
        simp [toFun, invFun]
      right_inv := by
        intro F
        ext ⟨τ, t⟩
        have hhom := F.2.2 τ 1 t
        simp only [mul_one] at hhom
        simpa [toFun, invFun] using hhom.symm
    }, ?_, ?_⟩
    · intro f τ t; rfl
    · intro F τ; rfl
  · intro γ hγ τ hfix hne F hinv hhom t
    have h1 := hinv γ hγ (τ, t)
    simp only [hfix] at h1
    have h2 := hhom τ t (j γ τ)
    rw [h2] at h1
    have hneg_ne : (j γ τ : ℂ) ^ (-k) ≠ 1 := by
      intro heq
      apply hne
      have hprod : (j γ τ : ℂ) ^ k * (j γ τ : ℂ) ^ (-k) = 1 := by
        rw [← zpow_add₀ (Units.ne_zero (j γ τ)), add_neg_cancel, zpow_zero]
      rwa [heq, mul_one] at hprod
    have hsub : ((j γ τ : ℂ) ^ (-k) - 1) * F (τ, t) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hneg_ne)
