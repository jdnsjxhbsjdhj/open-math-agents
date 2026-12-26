import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R2
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Data.ZMod.Basic

-- Credit: @bigdegenenergy

/-!
Proof of the Hecke prime-power recurrence for `ModularForm.discriminant`:
for every prime `p` and `k : ℕ`,
`a(p^(k+2)) = a(p) * a(p^(k+1)) - p^11 * a(p^k)`.

We construct the weight-12 Hecke operator `T_p Δ` as a `CuspForm 𝒮ℒ 12`,
use `CuspForm.exists_smul_discriminant_of_weight_eq_twelve` to deduce
`T_p Δ = c • Δ`, and equate q-expansion coefficients via
`ModularFormClass.qExpansion_coeff_unique`.
-/

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H1

open UpperHalfPlane hiding I
open ModularForm Complex Filter Function Matrix.SpecialLinearGroup
open scoped ModularForm MatrixGroups Real Topology

private lemma sl_slash_discriminant (γ : SL(2, ℤ)) :
    ModularForm.discriminant ∣[(12 : ℤ)] (γ : GL (Fin 2) ℝ) = ModularForm.discriminant := by
  have h := CuspForm.discriminant.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩
  simpa using h

/-- Upper-triangular coset matrix `[[p, 0], [0, 1]]` in `GL(2, ℝ)`. -/
private noncomputable def MInf (p : ℕ) (hp : 0 < p) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1] (by
    simp [Nat.cast_ne_zero.mpr hp.ne'])

/-- Upper-triangular coset matrix `[[1, j], [0, p]]` in `GL(2, ℝ)`. -/
private noncomputable def MFin (p : ℕ) (hp : 0 < p) (j : Fin p) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (j : ℝ); 0, (p : ℝ)] (by
    simp [Nat.cast_ne_zero.mpr hp.ne'])

private lemma MInf_val (p : ℕ) (hp : 0 < p) :
    (MInf p hp : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := rfl

private lemma MFin_val (p : ℕ) (hp : 0 < p) (j : Fin p) :
    (MFin p hp j : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (j : ℝ); 0, (p : ℝ)] := rfl

private lemma MInf_det_pos (p : ℕ) (hp : 0 < p) : 0 < (MInf p hp).det.val := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  simpa [MInf, Matrix.GeneralLinearGroup.mkOfDetNeZero] using hp_pos

private lemma MFin_det_pos (p : ℕ) (hp : 0 < p) (j : Fin p) : 0 < (MFin p hp j).det.val := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  simpa [MFin, Matrix.GeneralLinearGroup.mkOfDetNeZero] using hp_pos

private lemma MInf_one_zero (p : ℕ) (hp : 0 < p) : (MInf p hp) 1 0 = 0 := rfl

private lemma MFin_one_zero (p : ℕ) (hp : 0 < p) (j : Fin p) : (MFin p hp j) 1 0 = 0 := rfl

/-- The underlying function of the weight-12 Hecke operator `T_p Δ`. -/
private noncomputable def heckeFun (p : ℕ) (hp : 0 < p) : ℍ → ℂ :=
  ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp +
    ∑ j : Fin p, ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j

private lemma sl_val_eq (γ : SL(2, ℤ)) :
    ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = γ.1.map (Int.castRingHom ℝ) := rfl

private lemma heckeFun_T_invariant (p : ℕ) (hp : 0 < p) :
    heckeFun p hp ∣[(12 : ℤ)] ModularGroup.T = heckeFun p hp := by
  change (heckeFun p hp) ∣[(12 : ℤ)] (ModularGroup.T : GL (Fin 2) ℝ) = heckeFun p hp
  unfold heckeFun
  rw [SlashAction.add_slash, SlashAction.sum_slash]
  congr 1
  · -- MInf * T = T^p * MInf
    let Tp : SL(2, ℤ) := ⟨!![1, (p : ℤ); 0, 1], by simp⟩
    have hmat : MInf p hp * (ModularGroup.T : GL (Fin 2) ℝ) = (Tp : GL (Fin 2) ℝ) * MInf p hp := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, MInf_val, sl_val_eq, sl_val_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Tp, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul, sl_slash_discriminant Tp]
  · -- T cyclically permutes the finite cosets MFin j
    let eT : Fin p ≃ Fin p :=
      { toFun := fun j => if h : j.val + 1 < p then ⟨j.val + 1, h⟩ else ⟨0, hp⟩
        invFun := fun j => if h : j.val = 0 then ⟨p - 1, Nat.sub_lt hp one_pos⟩
          else ⟨j.val - 1, by omega⟩
        left_inv := fun j => by
          by_cases h : j.val + 1 < p
          · simp [h]
          · have hj : j.val = p - 1 := by omega
            have hlt : ¬ (p - 1 + 1 < p) := by omega
            simp [Fin.ext_iff, hj, hlt]
        right_inv := fun j => by
          by_cases h : j.val = 0
          · have hlt : ¬ (p - 1 + 1 < p) := by omega
            simp [h, hlt, Fin.ext_iff]
          · have hlt : j.val - 1 + 1 < p := by omega
            simp [h, hlt, Fin.ext_iff]
            omega }
    rw [← Equiv.sum_comp eT (fun j => ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← SlashAction.slash_mul]
    by_cases h : j.val + 1 < p
    · have hmat : MFin p hp j * (ModularGroup.T : GL (Fin 2) ℝ) = MFin p hp (eT j) := by
        apply Units.ext
        rw [Units.val_mul, MFin_val, MFin_val, sl_val_eq]
        ext i j'
        fin_cases i <;> fin_cases j' <;>
          simp [eT, h, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [hmat]
    · have hj : (j.val : ℝ) + 1 = (p : ℝ) := by
        have : j.val + 1 = p := by omega
        exact_mod_cast this
      have hmat : MFin p hp j * (ModularGroup.T : GL (Fin 2) ℝ) =
          (ModularGroup.T : GL (Fin 2) ℝ) * MFin p hp (eT j) := by
        apply Units.ext
        rw [Units.val_mul, Units.val_mul, MFin_val, MFin_val, sl_val_eq]
        ext i j'
        fin_cases i <;> fin_cases j' <;>
          simp [eT, h, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
        linarith
      rw [hmat, SlashAction.slash_mul, sl_slash_discriminant ModularGroup.T]

private lemma heckeFun_S_invariant (p : ℕ) (hp : Nat.Prime p) :
    heckeFun p hp.pos ∣[(12 : ℤ)] ModularGroup.S = heckeFun p hp.pos := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  change (heckeFun p hp.pos) ∣[(12 : ℤ)] (ModularGroup.S : GL (Fin 2) ℝ) = heckeFun p hp.pos
  unfold heckeFun
  rw [SlashAction.add_slash, SlashAction.sum_slash]
  let z0 : Fin p := ⟨0, hp.pos⟩
  have hsplit1 :
      ∑ j : Fin p, (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j) ∣[(12 : ℤ)]
          (ModularGroup.S : GL (Fin 2) ℝ) =
        (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos z0) ∣[(12 : ℤ)]
          (ModularGroup.S : GL (Fin 2) ℝ) +
        ∑ j ∈ Finset.univ.erase z0,
          (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j) ∣[(12 : ℤ)]
            (ModularGroup.S : GL (Fin 2) ℝ) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ z0)).symm
  have hsplit2 :
      ∑ j : Fin p, ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j =
        ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos z0 +
        ∑ j ∈ Finset.univ.erase z0, ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ z0)).symm
  rw [hsplit1, hsplit2]
  have hInfS : (ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp.pos) ∣[(12 : ℤ)]
      (ModularGroup.S : GL (Fin 2) ℝ) = ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos z0 := by
    have hmat : MInf p hp.pos * (ModularGroup.S : GL (Fin 2) ℝ) =
        (ModularGroup.S : GL (Fin 2) ℝ) * MFin p hp.pos z0 := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, MInf_val, MFin_val, sl_val_eq]
      ext i j'
      fin_cases i <;> fin_cases j' <;>
        simp [z0, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul, sl_slash_discriminant ModularGroup.S]
  have hZeroS : (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos z0) ∣[(12 : ℤ)]
      (ModularGroup.S : GL (Fin 2) ℝ) = ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp.pos := by
    have hmat : MFin p hp.pos z0 * (ModularGroup.S : GL (Fin 2) ℝ) =
        (ModularGroup.S : GL (Fin 2) ℝ) * MInf p hp.pos := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, MInf_val, MFin_val, sl_val_eq]
      ext i j'
      fin_cases i <;> fin_cases j' <;>
        simp [z0, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul, sl_slash_discriminant ModularGroup.S]
  have hNonzeroS :
      ∑ j ∈ Finset.univ.erase z0,
          (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j) ∣[(12 : ℤ)]
            (ModularGroup.S : GL (Fin 2) ℝ) =
        ∑ j ∈ Finset.univ.erase z0, ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j := by
    let invNeg : Fin p → Fin p := fun j =>
      ⟨(-((j.val : ZMod p)⁻¹)).val, ZMod.val_lt _⟩
    have hcast_ne : ∀ j ∈ Finset.univ.erase z0, (j.val : ZMod p) ≠ 0 := by
      intro j hj
      have hj0 : j ≠ z0 := (Finset.mem_erase.mp hj).1
      intro h0
      have hdvd : p ∣ j.val := (ZMod.natCast_eq_zero_iff j.val p).mp h0
      have hval0 : j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd j.isLt
      exact hj0 (Fin.ext hval0)
    have hmem : ∀ j ∈ Finset.univ.erase z0, invNeg j ∈ Finset.univ.erase z0 := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hv : (-((j.val : ZMod p)⁻¹)).val = 0 := congrArg Fin.val heq
      have h0 : -((j.val : ZMod p)⁻¹) = 0 := by
        rw [← ZMod.natCast_zmod_val (-((j.val : ZMod p)⁻¹)), hv]
        simp
      have h1 : (j.val : ZMod p)⁻¹ = 0 := neg_eq_zero.mp h0
      exact inv_ne_zero (hcast_ne j hj) h1
    have hinv : ∀ j ∈ Finset.univ.erase z0, invNeg (invNeg j) = j := by
      intro j hj
      apply Fin.ext
      dsimp [invNeg]
      rw [ZMod.natCast_zmod_val, inv_neg, inv_inv, neg_neg, ZMod.val_natCast,
        Nat.mod_eq_of_lt j.isLt]
    refine Finset.sum_nbij' invNeg invNeg hmem hmem hinv hinv ?_
    intro j hj
    set k : Fin p := invNeg j
    have hj_ne : (j.val : ZMod p) ≠ 0 := hcast_ne j hj
    have hjk_zmod : ((j.val * k.val + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      have hk_cast : (k.val : ZMod p) = -((j.val : ZMod p)⁻¹) := by
        dsimp [k, invNeg]
        exact ZMod.natCast_zmod_val _
      rw [hk_cast, mul_neg, mul_inv_cancel₀ hj_ne, neg_add_cancel]
    have hdvd : p ∣ j.val * k.val + 1 := (ZMod.natCast_eq_zero_iff _ p).mp hjk_zmod
    let u : ℤ := -(((j.val * k.val + 1) / p : ℕ) : ℤ)
    have hu_eq : (j.val : ℤ) * (k.val : ℤ) + (p : ℤ) * u = -1 := by
      have hdiv : p * ((j.val * k.val + 1) / p) = j.val * k.val + 1 := Nat.mul_div_cancel' hdvd
      have hdivZ : (p : ℤ) * (((j.val * k.val + 1) / p : ℕ) : ℤ) =
          (j.val : ℤ) * (k.val : ℤ) + 1 := by exact_mod_cast hdiv
      dsimp [u]
      linarith
    have hdet : Matrix.det !![(j.val : ℤ), u; (p : ℤ), -(k.val : ℤ)] = 1 := by
      simp [Matrix.det_fin_two]
      linarith
    let γ : SL(2, ℤ) := ⟨!![(j.val : ℤ), u; (p : ℤ), -(k.val : ℤ)], hdet⟩
    have hu_eqR : (j.val : ℝ) * (k.val : ℝ) + (u : ℝ) * (p : ℝ) = -1 := by
      have : (j.val : ℝ) * (k.val : ℝ) + (p : ℝ) * (u : ℝ) = -1 := by exact_mod_cast hu_eq
      linarith
    have hmat : MFin p hp.pos j * (ModularGroup.S : GL (Fin 2) ℝ) =
        (γ : GL (Fin 2) ℝ) * MFin p hp.pos k := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, MFin_val, MFin_val, sl_val_eq, sl_val_eq]
      ext i j'
      fin_cases i <;> fin_cases j' <;>
        simp [γ, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
      · linarith
      · ring
    rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul, sl_slash_discriminant γ]
  rw [hInfS, hZeroS, hNonzeroS]
  abel

private lemma heckeFun_isZeroAtImInfty (p : ℕ) (hp : 0 < p) :
    IsZeroAtImInfty (heckeFun p hp) := by
  unfold heckeFun
  have h1 : IsZeroAtImInfty (ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp) :=
    ModularForm.discriminant_isZeroAtImInfty.slash 12 (MInf_one_zero p hp)
  have h2 : IsZeroAtImInfty (∑ j : Fin p, ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j) := by
    rw [IsZeroAtImInfty, Filter.ZeroAtFilter, Finset.sum_fn]
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun j _ =>
        ModularForm.discriminant_isZeroAtImInfty.slash 12 (MFin_one_zero p hp j)
  exact Filter.ZeroAtFilter.add h1 h2

/-- The Hecke transform `T_p Δ` as a weight-12 level-1 cusp form. -/
private noncomputable def heckeCuspForm (p : ℕ) (hp : Nat.Prime p) : CuspForm 𝒮ℒ 12 where
  toFun := heckeFun p hp.pos
  slash_action_eq' A hA := by
    obtain ⟨γ, rfl⟩ := hA
    exact SlashInvariantForm.slash_action_generators_SL2Z
      (heckeFun_S_invariant p hp) (heckeFun_T_invariant p hp.pos) γ
  holo' := by
    unfold heckeFun
    refine MDifferentiable.add (CuspForm.discriminant.holo'.slash 12 (MInf p hp.pos)) ?_
    exact MDifferentiable.sum fun j _ => CuspForm.discriminant.holo'.slash 12 (MFin p hp.pos j)
  zero_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z
      (heckeFun_S_invariant p hp) (heckeFun_T_invariant p hp.pos) γ]
    exact heckeFun_isZeroAtImInfty p hp.pos

private lemma coe_MInf_smul (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    ((MInf p hp • τ : ℍ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (MInf_det_pos p hp)]
  simp [MInf, Matrix.GeneralLinearGroup.mkOfDetNeZero, UpperHalfPlane.num, UpperHalfPlane.denom]

private lemma coe_MFin_smul (p : ℕ) (hp : 0 < p) (j : Fin p) (τ : ℍ) :
    ((MFin p hp j • τ : ℍ) : ℂ) = ((τ : ℂ) + (j : ℂ)) / (p : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (MFin_det_pos p hp j)]
  simp [MFin, Matrix.GeneralLinearGroup.mkOfDetNeZero, UpperHalfPlane.num, UpperHalfPlane.denom]

private lemma slash_MInf_apply (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp) τ =
      (p : ℂ) ^ 11 * ModularForm.discriminant (MInf p hp • τ) := by
  have hdet : (MInf p hp).det.val = (p : ℝ) := by
    simp [MInf, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [ModularForm.slash_apply]
  have hσ : UpperHalfPlane.σ (MInf p hp) = ContinuousAlgEquiv.refl ℝ ℂ :=
    if_pos (MInf_det_pos p hp)
  have hden : UpperHalfPlane.denom (MInf p hp) τ = 1 := by
    simp [UpperHalfPlane.denom, MInf, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  rw [hσ, ContinuousAlgEquiv.refl_apply, hdet, abs_of_pos hp_pos, hden]
  norm_num
  ring

private lemma slash_MFin_apply (p : ℕ) (hp : 0 < p) (j : Fin p) (τ : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j) τ =
      (p : ℂ)⁻¹ * ModularForm.discriminant (MFin p hp j • τ) := by
  have hdet : (MFin p hp j).det.val = (p : ℝ) := by
    simp [MFin, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [ModularForm.slash_apply]
  have hσ : UpperHalfPlane.σ (MFin p hp j) = ContinuousAlgEquiv.refl ℝ ℂ :=
    if_pos (MFin_det_pos p hp j)
  have hden : UpperHalfPlane.denom (MFin p hp j) τ = (p : ℂ) := by
    simp [UpperHalfPlane.denom, MFin, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  rw [hσ, ContinuousAlgEquiv.refl_apply, hdet, abs_of_pos hp_pos, hden]
  norm_num
  field_simp [hp_ne]

private lemma sum_roots_of_unity (p : ℕ) (hp : 0 < p) (m : ℕ) :
    (p : ℂ)⁻¹ * ∑ j : Fin p, (Complex.exp (2 * π * I / (p : ℂ)) ^ m) ^ (j : ℕ) =
      if p ∣ m then 1 else 0 := by
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set ζ : ℂ := Complex.exp (2 * π * I / (p : ℂ))
  have hζp : ζ ^ p = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hmul : (p : ℂ) * (2 * π * I / (p : ℂ)) = 2 * π * I := by
      field_simp [hp_ne]
    rw [hmul, Complex.exp_two_pi_mul_I]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have h1 : ζ ^ (p * k) = 1 := by rw [pow_mul, hζp, one_pow]
    show (p : ℂ)⁻¹ * ∑ j : Fin p, (ζ ^ (p * k)) ^ (j : ℕ) = 1
    simp [h1, hp_ne]
  · have hne1 : ζ ^ m ≠ 1 := by
      intro h1
      dsimp [ζ] at h1
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hmul : (m : ℂ) / (p : ℂ) * (2 * π * I) = (k : ℂ) * (2 * π * I) := by
        linear_combination hk
      have hdiv : (m : ℂ) / (p : ℂ) = (k : ℂ) := mul_right_cancel₀ h2pi hmul
      have hEqC : (m : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hdiv
      have hEqZ : (m : ℤ) = k * (p : ℤ) := by exact_mod_cast hEqC
      have hdvdZ : (p : ℤ) ∣ (m : ℤ) := ⟨k, by linarith⟩
      exact hdvd (Int.ofNat_dvd.mp hdvdZ)
    have hgeom : (∑ j : Fin p, (ζ ^ m) ^ (j : ℕ)) * (ζ ^ m - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ m) ^ j), geom_sum_mul,
        ← pow_mul, mul_comm m p, pow_mul, hζp, one_pow, sub_self]
    have hsum0 : ∑ j : Fin p, (ζ ^ m) ^ (j : ℕ) = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
    rw [hsum0, mul_zero]

private lemma hasSum_hecke_inf (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    HasSum
      (fun n : ℕ =>
        (if p ∣ n then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (n / p) else 0)
          * Periodic.qParam 1 τ ^ n)
      ((ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp) τ) := by
  have hΔ := ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
    one_mem_strictPeriods_SL (MInf p hp • τ)
  simp only [CuspForm.coe_discriminant] at hΔ
  have hq : Periodic.qParam 1 ((MInf p hp • τ : ℍ) : ℂ) = Periodic.qParam 1 τ ^ p := by
    simp only [Periodic.qParam, ofReal_one, div_one, coe_MInf_smul]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hq] at hΔ
  have hmul := hΔ.mul_left ((p : ℂ) ^ 11)
  rw [← slash_MInf_apply p hp τ] at hmul
  have hinj : Function.Injective (fun m : ℕ => p * m) := mul_right_injective₀ hp.ne'
  rw [← hinj.hasSum_iff (f := fun n : ℕ =>
      (if p ∣ n then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (n / p) else 0)
        * Periodic.qParam 1 τ ^ n)]
  · refine hmul.congr_fun fun m => ?_
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, Nat.mul_div_right m hp, pow_mul]
    ring
  · intro n hn
    have hndvd : ¬ p ∣ n := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
    simp [hndvd]

private lemma hasSum_hecke_fin (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    HasSum
      (fun n : ℕ =>
        (qExpansion 1 ModularForm.discriminant).coeff (p * n) * Periodic.qParam 1 τ ^ n)
      (∑ j : Fin p, (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j) τ) := by
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set ζ : ℂ := Complex.exp (2 * π * I / (p : ℂ))
  set w : ℂ := Complex.exp (2 * π * I * (τ : ℂ) / (p : ℂ))
  have hwp : w ^ p = Periodic.qParam 1 τ := by
    dsimp [w]
    rw [← Complex.exp_nat_mul, Periodic.qParam]
    simp only [ofReal_one, div_one]
    congr 1
    field_simp [hp_ne]
  have hterm : ∀ j : Fin p,
      HasSum
        (fun m : ℕ =>
          (p : ℂ)⁻¹ * ((qExpansion 1 ModularForm.discriminant).coeff m *
            (ζ ^ m) ^ (j : ℕ) * w ^ m))
        ((ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j) τ) := by
    intro j
    have hΔ := ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
      one_mem_strictPeriods_SL (MFin p hp j • τ)
    simp only [CuspForm.coe_discriminant] at hΔ
    have hqj : Periodic.qParam 1 ((MFin p hp j • τ : ℍ) : ℂ) = ζ ^ (j : ℕ) * w := by
      dsimp [ζ, w]
      simp only [Periodic.qParam, ofReal_one, div_one, coe_MFin_smul]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    rw [hqj] at hΔ
    have hmul := hΔ.mul_left ((p : ℂ)⁻¹)
    rw [← slash_MFin_apply p hp j τ] at hmul
    refine hmul.congr_fun fun m => ?_
    simp only [mul_pow, ← pow_mul, mul_comm (j : ℕ) m]
    ring
  have hsum_all := hasSum_sum (s := (Finset.univ : Finset (Fin p))) (fun j _ => hterm j)
  have hsum_simp :
      HasSum
        (fun m : ℕ =>
          if p ∣ m then (qExpansion 1 ModularForm.discriminant).coeff m * w ^ m else 0)
        (∑ j : Fin p, (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j) τ) := by
    refine hsum_all.congr_fun fun m => ?_
    have hfactor :
        ∑ j : Fin p,
            (p : ℂ)⁻¹ * ((qExpansion 1 ModularForm.discriminant).coeff m *
              (ζ ^ m) ^ (j : ℕ) * w ^ m) =
          (qExpansion 1 ModularForm.discriminant).coeff m * w ^ m *
            ((p : ℂ)⁻¹ * ∑ j : Fin p, (ζ ^ m) ^ (j : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hfactor, sum_roots_of_unity p hp m]
    split_ifs <;> ring
  have hinj : Function.Injective (fun n : ℕ => p * n) := mul_right_injective₀ hp.ne'
  have hpull := (hinj.hasSum_iff (f := fun m : ℕ =>
      if p ∣ m then (qExpansion 1 ModularForm.discriminant).coeff m * w ^ m else 0)
    (by
      intro m hm
      have hndvd : ¬ p ∣ m := by
        rintro ⟨n, rfl⟩
        exact hm ⟨n, rfl⟩
      simp [hndvd])).mpr hsum_simp
  refine hpull.congr_fun fun n => ?_
  simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, pow_mul, hwp]

private lemma hecke_qExpansion_coeff (p : ℕ) (hp : Nat.Prime p) (n : ℕ) :
    (qExpansion 1 (heckeCuspForm p hp)).coeff n =
      (qExpansion 1 ModularForm.discriminant).coeff (p * n) +
        if p ∣ n then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (n / p)
        else 0 := by
  let c : ℕ → ℂ := fun m =>
    (qExpansion 1 ModularForm.discriminant).coeff (p * m) +
      if p ∣ m then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (m / p)
      else 0
  have hhas : ∀ τ : ℍ, HasSum (fun m => c m • Periodic.qParam 1 τ ^ m) (heckeCuspForm p hp τ) := by
    intro τ
    have hsum := (hasSum_hecke_fin p hp.pos τ).add (hasSum_hecke_inf p hp.pos τ)
    have hval :
        (∑ j : Fin p, (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j) τ) +
          (ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp.pos) τ =
        heckeCuspForm p hp τ := by
      change _ = heckeFun p hp.pos τ
      unfold heckeFun
      simp [Pi.add_apply, Finset.sum_apply, add_comm]
    rw [hval] at hsum
    refine hsum.congr_fun fun m => ?_
    simp only [c, smul_eq_mul]
    ring
  exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL hhas n).symm

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H1

theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2.H1 := by
  intro p hp k
  have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve
    (OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H1.heckeCuspForm p hp')
  have hq_eq : UpperHalfPlane.qExpansion 1
      (OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H1.heckeCuspForm p hp') =
      c • UpperHalfPlane.qExpansion 1 ModularForm.discriminant := by
    rw [← hc]
    simpa [CuspForm.coe_discriminant] using
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c CuspForm.discriminant
  have hcoeff : ∀ n : ℕ,
      c * (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n =
        (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff (p * n) +
          if p ∣ n then
            (p : ℂ) ^ 11 * (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff (n / p)
          else 0 := by
    intro n
    have h1 := OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H1.hecke_qExpansion_coeff p hp' n
    have h2 := congrArg (fun f => PowerSeries.coeff n f) hq_eq
    simpa [PowerSeries.coeff_smul, smul_eq_mul, h1] using h2.symm
  have hc_eq : c = (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p := by
    have h1 := hcoeff 1
    simp [ModularForm.discriminant_qExpansion_coeff_one, hp'.not_dvd_one] at h1
    exact h1
  have hk := hcoeff (p ^ (k + 1))
  have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
  have hdiv : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ', Nat.mul_div_right _ hp'.pos]
  have hmul : p * p ^ (k + 1) = p ^ (k + 2) := by ring
  rw [hc_eq, if_pos hdvd, hdiv, hmul] at hk
  linear_combination -hk
