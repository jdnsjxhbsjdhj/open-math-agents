import OMAStatements.S_mo_292221

/-!
# Paradoxicality and Hermitian unit-ball reduction for Herz-Schur multipliers

We reduce the existence of a nonamenable discrete group on which every Herz-Schur
multiplier is a matrix coefficient of a uniformly bounded Hilbert space representation
to two independent hypotheses:
- `H1`: every discrete group admitting a bounded-left-displacement 2-to-1 map is
  nonamenable (the forward direction of Tarski's / Whyte's paradoxicality criterion);
- `H2`: there exists a discrete group admitting a bounded-left-displacement 2-to-1 map
  on which every Hermitian (`f x⁻¹ = star (f x)`), unit-ball normalized (`‖P x‖ ≤ 1`,
  `‖Q y‖ ≤ 1`) Herz-Schur multiplier is a uniformly bounded representation coefficient.

Unconditionally in this reduction we prove:
1. `IsUniformlyBoundedCoefficient` is a complex vector subspace of `G → ℂ` (via the
   Hilbert space direct sum `WithLp 2 (H₁ × H₂)` and diagonal representations);
2. Every `IsHerzSchur` function decomposes as a complex linear combination of two
   Hermitian, unit-ball normalized Herz-Schur multipliers on `WithLp 2 (H × H)`.
-/

namespace OMA.R_mo_292221_R1

def H1 : Prop :=
  ∀ (G : Type) (group : Group G),
    letI := group
    (∃ (S : Finset G) (φ : G → G),
      (∀ x, ∃ s ∈ S, φ x = s * x) ∧
      (∀ y, ∃ x₁ x₂, x₁ ≠ x₂ ∧ φ x₁ = y ∧ φ x₂ = y)) →
    ¬ OMA.S_mo_292221.IsAmenable G

def H2 : Prop :=
  ∃ (G : Type) (group : Group G),
    letI := group
    (∃ (S : Finset G) (φ : G → G),
      (∀ x, ∃ s ∈ S, φ x = s * x) ∧
      (∀ y, ∃ x₁ x₂, x₁ ≠ x₂ ∧ φ x₁ = y ∧ φ x₂ = y)) ∧
    ∀ f : G → ℂ,
      (∀ x, f x⁻¹ = star (f x)) →
      (∃ (H : Type) (normed : NormedAddCommGroup H),
        letI := normed
        ∃ innerSpace : InnerProductSpace ℂ H,
          letI := innerSpace
          ∃ (_ : CompleteSpace H) (P Q : G → H),
            (∀ x, ‖P x‖ ≤ 1) ∧ (∀ y, ‖Q y‖ ≤ 1) ∧
            ∀ x y, f (y⁻¹ * x) = inner ℂ (Q y) (P x)) →
      OMA.S_mo_292221.IsUniformlyBoundedCoefficient f

lemma ubc_zero {G : Type} [Group G] :
    OMA.S_mo_292221.IsUniformlyBoundedCoefficient (fun _ : G => (0 : ℂ)) := by
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, 1, 0, 0, 1, ?_, ?_⟩
  · intro x
    simp
  · intro x
    simp

lemma ubc_smul {G : Type} [Group G] (c : ℂ) {f : G → ℂ}
    (hf : OMA.S_mo_292221.IsUniformlyBoundedCoefficient f) :
    OMA.S_mo_292221.IsUniformlyBoundedCoefficient (fun x => c * f x) := by
  rcases hf with ⟨H, normed, innerSpace, complete, π, ξ, η, C, hC, hf⟩
  let _ := normed
  let _ := innerSpace
  refine ⟨H, normed, innerSpace, complete, π, c • ξ, η, C, hC, ?_⟩
  intro x
  dsimp only
  rw [map_smul, inner_smul_right, hf x]

lemma ubc_add {G : Type} [Group G] {f₁ f₂ : G → ℂ}
    (hf₁ : OMA.S_mo_292221.IsUniformlyBoundedCoefficient f₁)
    (hf₂ : OMA.S_mo_292221.IsUniformlyBoundedCoefficient f₂) :
    OMA.S_mo_292221.IsUniformlyBoundedCoefficient (fun x => f₁ x + f₂ x) := by
  rcases hf₁ with ⟨H₁, n₁, i₁, c₁, π₁, ξ₁, η₁, C₁, hC₁, hf₁⟩
  rcases hf₂ with ⟨H₂, n₂, i₂, c₂, π₂, ξ₂, η₂, C₂, hC₂, hf₂⟩
  let _ := n₁
  let _ := i₁
  let _ := n₂
  let _ := i₂
  let M : ℝ := max (max C₁ 0) (max C₂ 0)
  have hM0 : 0 ≤ M := le_trans (le_max_right C₁ 0) (le_max_left _ _)
  have hM₁ : ∀ x, ‖π₁ x‖ ≤ M := fun x =>
    le_trans (hC₁ x) (le_trans (le_max_left C₁ 0) (le_max_left _ _))
  have hM₂ : ∀ x, ‖π₂ x‖ ≤ M := fun x =>
    le_trans (hC₂ x) (le_trans (le_max_left C₂ 0) (le_max_right _ _))
  let diag_lm : G → (WithLp 2 (H₁ × H₂) →ₗ[ℂ] WithLp 2 (H₁ × H₂)) := fun x =>
    { toFun := fun v => WithLp.toLp 2 (π₁ x v.fst, π₂ x v.snd)
      map_add' := fun u v => by
        apply WithLp.ofLp_injective 2
        ext <;> simp [map_add]
      map_smul' := fun a v => by
        apply WithLp.ofLp_injective 2
        ext <;> simp [map_smul] }
  have hdiag_le : ∀ x v, ‖diag_lm x v‖ ≤ M * ‖v‖ := fun x v => by
    change ‖WithLp.toLp 2 (π₁ x v.fst, π₂ x v.snd)‖ ≤ M * ‖v‖
    have hsq :
        ‖WithLp.toLp 2 (π₁ x v.fst, π₂ x v.snd)‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      change ‖π₁ x v.fst‖ ^ 2 + ‖π₂ x v.snd‖ ^ 2 ≤ M ^ 2 * (‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2)
      have h1 : ‖π₁ x v.fst‖ ≤ M * ‖v.fst‖ :=
        le_trans (ContinuousLinearMap.le_opNorm (π₁ x) _)
          (mul_le_mul_of_nonneg_right (hM₁ x) (norm_nonneg _))
      have h2 : ‖π₂ x v.snd‖ ≤ M * ‖v.snd‖ :=
        le_trans (ContinuousLinearMap.le_opNorm (π₂ x) _)
          (mul_le_mul_of_nonneg_right (hM₂ x) (norm_nonneg _))
      have h1sq : ‖π₁ x v.fst‖ ^ 2 ≤ M ^ 2 * ‖v.fst‖ ^ 2 := by
        nlinarith [norm_nonneg (π₁ x v.fst), mul_nonneg hM0 (norm_nonneg v.fst)]
      have h2sq : ‖π₂ x v.snd‖ ^ 2 ≤ M ^ 2 * ‖v.snd‖ ^ 2 := by
        nlinarith [norm_nonneg (π₂ x v.snd), mul_nonneg hM0 (norm_nonneg v.snd)]
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (π₁ x v.fst, π₂ x v.snd)),
      mul_nonneg hM0 (norm_nonneg v)]
  let diag : G → (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) := fun x =>
    LinearMap.mkContinuous (diag_lm x) M (hdiag_le x)
  let π : G →* (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :=
    { toFun := diag
      map_one' := by
        ext v
        apply WithLp.ofLp_injective 2
        ext
        · change (π₁ 1) v.fst = v.fst
          simp
        · change (π₂ 1) v.snd = v.snd
          simp
      map_mul' := fun x y => by
        ext v
        apply WithLp.ofLp_injective 2
        ext
        · change (π₁ (x * y)) v.fst = (π₁ x) ((π₁ y) v.fst)
          simp
        · change (π₂ (x * y)) v.snd = (π₂ x) ((π₂ y) v.snd)
          simp }
  refine ⟨WithLp 2 (H₁ × H₂), inferInstance, inferInstance, inferInstance, π,
    WithLp.toLp 2 (ξ₁, ξ₂), WithLp.toLp 2 (η₁, η₂), M, ?_, ?_⟩
  · intro x
    exact LinearMap.mkContinuous_norm_le (diag_lm x) hM0 (hdiag_le x)
  · intro x
    change f₁ x + f₂ x =
      inner ℂ (WithLp.toLp 2 (η₁, η₂)) (WithLp.toLp 2 (π₁ x ξ₁, π₂ x ξ₂))
    rw [WithLp.prod_inner_apply]
    change f₁ x + f₂ x = inner ℂ η₁ (π₁ x ξ₁) + inner ℂ η₂ (π₂ x ξ₂)
    rw [hf₁ x, hf₂ x]

lemma hermitian_decomp_hs {G : Type} [Group G] {f : G → ℂ}
    (hf : OMA.S_mo_292221.IsHerzSchur f)
    (hherm : ∀ g : G → ℂ,
      (∀ x, g x⁻¹ = star (g x)) →
      (∃ (H : Type) (normed : NormedAddCommGroup H),
        letI := normed
        ∃ innerSpace : InnerProductSpace ℂ H,
          letI := innerSpace
          ∃ (_ : CompleteSpace H) (P Q : G → H),
            (∀ x, ‖P x‖ ≤ 1) ∧ (∀ y, ‖Q y‖ ≤ 1) ∧
            ∀ x y, g (y⁻¹ * x) = inner ℂ (Q y) (P x)) →
      OMA.S_mo_292221.IsUniformlyBoundedCoefficient g) :
    OMA.S_mo_292221.IsUniformlyBoundedCoefficient f := by
  rcases hf with ⟨H, normed, innerSpace, complete, P, Q, C, hP, hQ, hPQ⟩
  let _ := normed
  let _ := innerSpace
  by_cases hC : C ≤ 0
  · have hf0 : f = fun _ => (0 : ℂ) := by
      funext x
      have hPx0 : P x = 0 := by
        rw [← norm_eq_zero]
        exact le_antisymm (le_trans (hP x) hC) (norm_nonneg _)
      have h1 := hPQ x 1
      simp [hPx0] at h1
      exact h1
    rw [hf0]
    exact ubc_zero
  · push Not at hC
    have hCne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hC)
    let c : ℂ := (C : ℂ)⁻¹
    have hc_norm : ‖c‖ = C⁻¹ := by
      dsimp [c]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hC)]
    have hc_conj : starRingEnd ℂ c = c := by
      dsimp [c]
      rw [map_inv₀, Complex.conj_ofReal]
    let P' : G → H := fun x => c • P x
    let Q' : G → H := fun y => c • Q y
    have hP' : ∀ x, ‖P' x‖ ≤ 1 := fun x => by
      dsimp [P']
      rw [norm_smul, hc_norm]
      calc
        C⁻¹ * ‖P x‖ ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left (hP x) (inv_nonneg.mpr (le_of_lt hC))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hC)
    have hQ' : ∀ y, ‖Q' y‖ ≤ 1 := fun y => by
      dsimp [Q']
      rw [norm_smul, hc_norm]
      calc
        C⁻¹ * ‖Q y‖ ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left (hQ y) (inv_nonneg.mpr (le_of_lt hC))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hC)
    let g : G → ℂ := fun x => (c * c) * f x
    have hgPQ : ∀ x y, g (y⁻¹ * x) = inner ℂ (Q' y) (P' x) := fun x y => by
      dsimp [g, P', Q']
      rw [hPQ x y, inner_smul_left, inner_smul_right, hc_conj]
      ring
    let s : ℝ := (Real.sqrt 2)⁻¹
    have hs0 : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg 2)
    have hs2 : s ^ 2 = (2 : ℝ)⁻¹ := by
      dsimp [s]
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hs2C : (s : ℂ) * (s : ℂ) = (2 : ℂ)⁻¹ := by
      have : ((s ^ 2 : ℝ) : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := congrArg (fun r : ℝ => (r : ℂ)) hs2
      simpa [sq] using this
    let g₁ : G → ℂ := fun x => (g x + star (g x⁻¹)) / 2
    let g₂ : G → ℂ := fun x => (g x - star (g x⁻¹)) / (2 * Complex.I)
    have hg₁_herm : ∀ x, g₁ x⁻¹ = star (g₁ x) := fun x => by
      dsimp [g₁]
      simp only [inv_inv, map_div₀, map_add, RingHomCompTriple.comp_apply,
        RingHom.id_apply, map_ofNat]
      rw [add_comm]
    have hg₂_herm : ∀ x, g₂ x⁻¹ = star (g₂ x) := fun x => by
      dsimp [g₂]
      simp only [inv_inv, map_div₀, map_sub, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_I, map_ofNat]
      ring
    have hg₁_ubc : OMA.S_mo_292221.IsUniformlyBoundedCoefficient g₁ := by
      apply hherm g₁ hg₁_herm
      refine ⟨WithLp 2 (H × H), inferInstance, inferInstance, inferInstance,
        fun x => (s : ℂ) • WithLp.toLp 2 (P' x, Q' x),
        fun y => (s : ℂ) • WithLp.toLp 2 (Q' y, P' y), ?_, ?_, ?_⟩
      · intro x
        dsimp only
        have hsq : ‖(s : ℂ) • WithLp.toLp 2 (P' x, Q' x)‖ ^ 2 ≤ 1 ^ 2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0, mul_pow, hs2,
            WithLp.prod_norm_sq_eq_of_L2]
          change 2⁻¹ * (‖P' x‖ ^ 2 + ‖Q' x‖ ^ 2) ≤ 1 ^ 2
          have h1 : ‖P' x‖ ^ 2 ≤ 1 := by nlinarith [hP' x, norm_nonneg (P' x)]
          have h2 : ‖Q' x‖ ^ 2 ≤ 1 := by nlinarith [hQ' x, norm_nonneg (Q' x)]
          linarith
        nlinarith [norm_nonneg ((s : ℂ) • WithLp.toLp 2 (P' x, Q' x))]
      · intro y
        dsimp only
        have hsq : ‖(s : ℂ) • WithLp.toLp 2 (Q' y, P' y)‖ ^ 2 ≤ 1 ^ 2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0, mul_pow, hs2,
            WithLp.prod_norm_sq_eq_of_L2]
          change 2⁻¹ * (‖Q' y‖ ^ 2 + ‖P' y‖ ^ 2) ≤ 1 ^ 2
          have h1 : ‖Q' y‖ ^ 2 ≤ 1 := by nlinarith [hQ' y, norm_nonneg (Q' y)]
          have h2 : ‖P' y‖ ^ 2 ≤ 1 := by nlinarith [hP' y, norm_nonneg (P' y)]
          linarith
        nlinarith [norm_nonneg ((s : ℂ) • WithLp.toLp 2 (Q' y, P' y))]
      · intro x y
        dsimp only
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, WithLp.prod_inner_apply]
        change g₁ (y⁻¹ * x) = (s : ℂ) * ((s : ℂ) * (inner ℂ (Q' y) (P' x) + inner ℂ (P' y) (Q' x)))
        have hrev : inner ℂ (P' y) (Q' x) = star (g (x⁻¹ * y)) := by
          rw [← inner_conj_symm, ← hgPQ y x]
          rfl
        rw [← hgPQ x y, hrev]
        dsimp [g₁]
        have hinv : (y⁻¹ * x)⁻¹ = x⁻¹ * y := by group
        rw [hinv, div_eq_mul_inv]
        calc
          (g (y⁻¹ * x) + star (g (x⁻¹ * y))) * (2 : ℂ)⁻¹ =
              (2 : ℂ)⁻¹ * (g (y⁻¹ * x) + star (g (x⁻¹ * y))) := mul_comm _ _
          _ = ((s : ℂ) * (s : ℂ)) * (g (y⁻¹ * x) + star (g (x⁻¹ * y))) := by rw [hs2C]
          _ = (s : ℂ) * ((s : ℂ) * (g (y⁻¹ * x) + star (g (x⁻¹ * y)))) := by ring
    have hg₂_ubc : OMA.S_mo_292221.IsUniformlyBoundedCoefficient g₂ := by
      apply hherm g₂ hg₂_herm
      refine ⟨WithLp 2 (H × H), inferInstance, inferInstance, inferInstance,
        fun x => (s : ℂ) • WithLp.toLp 2 (P' x, -Q' x),
        fun y => (s : ℂ) • WithLp.toLp 2 (Complex.I • Q' y, Complex.I • P' y), ?_, ?_, ?_⟩
      · intro x
        dsimp only
        have hsq : ‖(s : ℂ) • WithLp.toLp 2 (P' x, -Q' x)‖ ^ 2 ≤ 1 ^ 2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0, mul_pow, hs2,
            WithLp.prod_norm_sq_eq_of_L2]
          change 2⁻¹ * (‖P' x‖ ^ 2 + ‖-Q' x‖ ^ 2) ≤ 1 ^ 2
          rw [norm_neg]
          have h1 : ‖P' x‖ ^ 2 ≤ 1 := by nlinarith [hP' x, norm_nonneg (P' x)]
          have h2 : ‖Q' x‖ ^ 2 ≤ 1 := by nlinarith [hQ' x, norm_nonneg (Q' x)]
          linarith
        nlinarith [norm_nonneg ((s : ℂ) • WithLp.toLp 2 (P' x, -Q' x))]
      · intro y
        dsimp only
        have hIQ : ‖Complex.I • Q' y‖ = ‖Q' y‖ := by
          rw [norm_smul, Complex.norm_I, one_mul]
        have hIP : ‖Complex.I • P' y‖ = ‖P' y‖ := by
          rw [norm_smul, Complex.norm_I, one_mul]
        have hsq : ‖(s : ℂ) • WithLp.toLp 2 (Complex.I • Q' y, Complex.I • P' y)‖ ^ 2 ≤ 1 ^ 2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0, mul_pow, hs2,
            WithLp.prod_norm_sq_eq_of_L2]
          change 2⁻¹ * (‖Complex.I • Q' y‖ ^ 2 + ‖Complex.I • P' y‖ ^ 2) ≤ 1 ^ 2
          rw [hIQ, hIP]
          have h1 : ‖Q' y‖ ^ 2 ≤ 1 := by nlinarith [hQ' y, norm_nonneg (Q' y)]
          have h2 : ‖P' y‖ ^ 2 ≤ 1 := by nlinarith [hP' y, norm_nonneg (P' y)]
          linarith
        nlinarith [norm_nonneg ((s : ℂ) • WithLp.toLp 2 (Complex.I • Q' y, Complex.I • P' y))]
      · intro x y
        dsimp only
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, WithLp.prod_inner_apply]
        change g₂ (y⁻¹ * x) =
          (s : ℂ) * ((s : ℂ) *
            (inner ℂ (Complex.I • Q' y) (P' x) + inner ℂ (Complex.I • P' y) (-Q' x)))
        have hrev : inner ℂ (P' y) (Q' x) = star (g (x⁻¹ * y)) := by
          rw [← inner_conj_symm, ← hgPQ y x]
          rfl
        have hterm1 : inner ℂ (Complex.I • Q' y) (P' x) = -Complex.I * g (y⁻¹ * x) := by
          rw [inner_smul_left, Complex.conj_I, ← hgPQ x y]
        have hterm2 : inner ℂ (Complex.I • P' y) (-Q' x) = Complex.I * star (g (x⁻¹ * y)) := by
          rw [inner_smul_left, Complex.conj_I, inner_neg_right, hrev]
          ring
        rw [hterm1, hterm2]
        dsimp [g₂]
        have hinv : (y⁻¹ * x)⁻¹ = x⁻¹ * y := by group
        rw [hinv]
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
        apply eq_of_sub_eq_zero
        have hmul :
            (g (y⁻¹ * x) - starRingEnd ℂ (g (x⁻¹ * y))) / (2 * Complex.I) -
              (s : ℂ) * ((s : ℂ) * (-Complex.I * g (y⁻¹ * x) + Complex.I * starRingEnd ℂ (g (x⁻¹ * y)))) =
            (g (y⁻¹ * x) - starRingEnd ℂ (g (x⁻¹ * y))) / (2 * Complex.I) -
              ((s : ℂ) * (s : ℂ)) * (-Complex.I * (g (y⁻¹ * x) - starRingEnd ℂ (g (x⁻¹ * y)))) := by ring
        rw [hmul, hs2C]
        field_simp [h2I]
        ring_nf
        simp [Complex.I_sq]
    have hcomb : f = fun x => ((C : ℂ) * (C : ℂ)) * g₁ x + (((C : ℂ) * (C : ℂ)) * Complex.I) * g₂ x := by
      funext x
      dsimp [g₁, g₂, g, c]
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [hCne, h2I]
      ring
    rw [hcomb]
    exact ubc_add (ubc_smul _ hg₁_ubc) (ubc_smul _ hg₂_ubc)

theorem main : H1 → H2 → type_of% @OMA.S_mo_292221.main := by
  intro h1 h2
  rcases h2 with ⟨G, group, hpara, hherm⟩
  let _ := group
  refine ⟨G, group, h1 G group hpara, ?_⟩
  intro f hf
  exact hermitian_decomp_hs hf hherm

end OMA.R_mo_292221_R1
