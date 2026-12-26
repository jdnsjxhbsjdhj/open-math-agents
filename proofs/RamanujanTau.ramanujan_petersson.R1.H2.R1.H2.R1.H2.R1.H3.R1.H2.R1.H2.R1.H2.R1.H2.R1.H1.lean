import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic

-- Credit: @bigdegenenergy

/-!
Proof of multiplicativity of the q-expansion coefficients of `ModularForm.discriminant`
on squarefree positive integers, via the Hecke operator `T_p` on `S_12(SL(2, Z))`.
-/

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open Function Complex ModularForm SlashInvariantForm MatrixGroups Filter
open UpperHalfPlane hiding I
open scoped Real Topology ModularForm Manifold

private noncomputable def discCoeff (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n

private noncomputable def gInf (p : ℕ) (hp : (p : ℝ) ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1] (by simp [hp])

private noncomputable def gFin (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (j : ℝ); 0, (p : ℝ)] (by simp [hp])

private lemma gInf_det (p : ℕ) (hp : (p : ℝ) ≠ 0) : (gInf p hp).det.val = (p : ℝ) := by
  simp [gInf]

private lemma gFin_det (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : (gFin p hp j).det.val = (p : ℝ) := by
  simp [gFin]

private lemma gInf_one_zero (p : ℕ) (hp : (p : ℝ) ≠ 0) : (gInf p hp) 1 0 = 0 := by
  simp [gInf]

private lemma gFin_one_zero (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : (gFin p hp j) 1 0 = 0 := by
  simp [gFin]

private lemma delta_slash_SL (γ : SL(2, ℤ)) :
    (ModularForm.discriminant ∣[(12 : ℤ)] (γ : GL (Fin 2) ℝ)) = ModularForm.discriminant :=
  CuspForm.discriminant.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩

private noncomputable def TpDeltaFun (p : ℕ) (hp : (p : ℝ) ≠ 0) : ℍ → ℂ :=
  (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) +
    ∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)

private lemma sl_mat_val (γ : SL(2, ℤ)) :
    ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) := rfl

private def Tpow (p : ℕ) : SL(2, ℤ) := ⟨!![1, (p : ℤ); 0, 1], by simp⟩

private lemma gInf_mul_T (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    gInf p hp * (ModularGroup.T : GL (Fin 2) ℝ) =
      (Tpow p : GL (Fin 2) ℝ) * gInf p hp := by
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gInf, Tpow, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

private lemma gFin_mul_T_succ (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) :
    gFin p hp j * (ModularGroup.T : GL (Fin 2) ℝ) = gFin p hp (j + 1) := by
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext i j'
  fin_cases i <;> fin_cases j' <;>
    simp [gFin, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma gFin_mul_T_wrap (p : ℕ) (hp_pos : 0 < p) (hp : (p : ℝ) ≠ 0) :
    gFin p hp (p - 1) * (ModularGroup.T : GL (Fin 2) ℝ) =
      (ModularGroup.T : GL (Fin 2) ℝ) * gFin p hp 0 := by
  have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
    rw [Nat.cast_sub hp_pos, Nat.cast_one]
    ring
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gFin, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
  linarith

private lemma TpDeltaFun_T_invariant (p : ℕ) (hp_pos : 0 < p) (hp : (p : ℝ) ≠ 0) :
    (TpDeltaFun p hp ∣[(12 : ℤ)] ModularGroup.T) = TpDeltaFun p hp := by
  rw [SL_slash, TpDeltaFun, SlashAction.add_slash, SlashAction.sum_slash]
  congr 1
  · rw [← SlashAction.slash_mul, gInf_mul_T p hp, SlashAction.slash_mul, delta_slash_SL]
  · have hterm : ∀ j ∈ Finset.range p,
        (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j) ∣[(12 : ℤ)]
          (ModularGroup.T : GL (Fin 2) ℝ) =
        ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp ((j + 1) % p) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← SlashAction.slash_mul]
      by_cases hlt : j + 1 < p
      · rw [Nat.mod_eq_of_lt hlt, gFin_mul_T_succ]
      · have hjeq : j = p - 1 := by omega
        have hmod : (j + 1) % p = 0 := by
          rw [hjeq, Nat.sub_add_cancel hp_pos, Nat.mod_self]
        rw [hmod, hjeq, gFin_mul_T_wrap p hp_pos hp, SlashAction.slash_mul, delta_slash_SL]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun j _ => (j + 1) % p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      by_cases ha' : a + 1 < p <;> by_cases hb' : b + 1 < p
      · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hab
        omega
      · have hbe : b + 1 = p := by omega
        rw [Nat.mod_eq_of_lt ha', hbe, Nat.mod_self] at hab
        omega
      · have hae : a + 1 = p := by omega
        rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hab
        omega
      · omega
    · intro y hy
      rw [Finset.mem_range] at hy
      by_cases hy0 : y = 0
      · refine ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel hp_pos, Nat.mod_self, hy0]
      · refine ⟨y - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hy]

private lemma gInf_mul_S (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    gInf p hp * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * gFin p hp 0 := by
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gInf, gFin, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

private lemma gFin_zero_mul_S (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    gFin p hp 0 * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * gInf p hp := by
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gInf, gFin, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

private def invNeg (p j : ℕ) : ℕ := ((-(j : ZMod p))⁻¹).val

private lemma invNeg_mem_Ico {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    invNeg p j ∈ Finset.Ico 1 p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Ico] at hj ⊢
  have hne : (j : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hinv_ne : (-(j : ZMod p))⁻¹ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hne)
  have hval_ne : invNeg p j ≠ 0 := by
    intro h0
    apply hinv_ne
    rw [← ZMod.natCast_zmod_val (-(j : ZMod p))⁻¹]
    change ((invNeg p j : ℕ) : ZMod p) = 0
    rw [h0, Nat.cast_zero]
  exact ⟨by omega, ZMod.val_lt _⟩

private lemma invNeg_invNeg {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    invNeg p (invNeg p j) = j := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Ico] at hj
  dsimp [invNeg]
  rw [ZMod.natCast_zmod_val, inv_neg, inv_inv, neg_neg, ZMod.val_natCast, Nat.mod_eq_of_lt hj.2]

private lemma dvd_mul_invNeg_add_one {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    p ∣ j * invNeg p j + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Ico] at hj
  have hne : (j : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  dsimp [invNeg]
  rw [ZMod.natCast_zmod_val, inv_neg, mul_neg, mul_inv_cancel₀ hne]
  ring

private lemma gFin_mul_S_nonzero {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0)
    {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    ∃ γ : SL(2, ℤ),
      gFin p hpR j * (ModularGroup.S : GL (Fin 2) ℝ) =
        (γ : GL (Fin 2) ℝ) * gFin p hpR (invNeg p j) := by
  obtain ⟨q, hq⟩ := dvd_mul_invNeg_add_one hp hj
  have hdet : (j : ℤ) * (-(invNeg p j : ℤ)) - (-(q : ℤ)) * (p : ℤ) = 1 := by
    have hqZ : (j : ℤ) * (invNeg p j : ℤ) + 1 = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
    linarith
  let γ : SL(2, ℤ) := ⟨!![(j : ℤ), -(q : ℤ); (p : ℤ), -(invNeg p j : ℤ)], by
    simpa [Matrix.det_fin_two] using hdet⟩
  refine ⟨γ, ?_⟩
  have hqR : (j : ℝ) * (invNeg p j : ℝ) + -(q : ℝ) * (p : ℝ) = -1 := by
    have hqR' : (j : ℝ) * (invNeg p j : ℝ) + 1 = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
    linarith
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [gFin, γ, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  · linarith
  · ring

private lemma range_eq_insert_Ico {p : ℕ} (hp_pos : 0 < p) :
    Finset.range p = insert 0 (Finset.Ico 1 p) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
  omega

private lemma TpDeltaFun_S_invariant {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) :
    (TpDeltaFun p hpR ∣[(12 : ℤ)] ModularGroup.S) = TpDeltaFun p hpR := by
  have hp_pos : 0 < p := hp.pos
  have hsplit : TpDeltaFun p hpR =
      ((ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) +
        (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR 0)) +
      ∑ j ∈ Finset.Ico 1 p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) := by
    dsimp [TpDeltaFun]
    rw [range_eq_insert_Ico hp_pos, Finset.sum_insert (by simp), add_assoc]
  rw [hsplit, SL_slash, SlashAction.add_slash, SlashAction.add_slash, SlashAction.sum_slash]
  congr 1
  · rw [← SlashAction.slash_mul, ← SlashAction.slash_mul,
      gInf_mul_S p hpR, gFin_zero_mul_S p hpR,
      SlashAction.slash_mul, SlashAction.slash_mul, delta_slash_SL, add_comm]
  · have hterm : ∀ j ∈ Finset.Ico 1 p,
        (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) ∣[(12 : ℤ)]
          (ModularGroup.S : GL (Fin 2) ℝ) =
        ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR (invNeg p j) := by
      intro j hj
      obtain ⟨γ, hγ⟩ := gFin_mul_S_nonzero hp hpR hj
      rw [← SlashAction.slash_mul, hγ, SlashAction.slash_mul, delta_slash_SL]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun j _ => invNeg p j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      exact invNeg_mem_Ico hp hj
    · intro a ha b hb hab
      have := congrArg (invNeg p) hab
      rwa [invNeg_invNeg hp ha, invNeg_invNeg hp hb] at this
    · intro y hy
      exact ⟨invNeg p y, invNeg_mem_Ico hp hy, invNeg_invNeg hp hy⟩

private lemma TpDeltaFun_holo (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (TpDeltaFun p hp) := by
  dsimp [TpDeltaFun]
  have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) :=
    CuspForm.discriminant.holo'.slash 12 (gInf p hp)
  have h2 : ∀ s : Finset ℕ,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
        (∑ j ∈ s, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun _ : ℍ => (0 : ℂ))
      exact mdifferentiable_const
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (CuspForm.discriminant.holo'.slash 12 (gFin p hp a)).add ih
  exact h1.add (h2 (Finset.range p))

private lemma TpDeltaFun_isZeroAtImInfty (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    IsZeroAtImInfty (TpDeltaFun p hp) := by
  dsimp [TpDeltaFun]
  have h1 : IsZeroAtImInfty (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) :=
    ModularForm.discriminant_isZeroAtImInfty.slash 12 (gInf_one_zero p hp)
  have h2 : ∀ s : Finset ℕ,
      IsZeroAtImInfty (∑ j ∈ s, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have ha0 : IsZeroAtImInfty (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp a) :=
        ModularForm.discriminant_isZeroAtImInfty.slash 12 (gFin_one_zero p hp a)
      simpa [IsZeroAtImInfty, ZeroAtFilter] using ha0.add ih
  simpa [IsZeroAtImInfty, ZeroAtFilter] using h1.add (h2 (Finset.range p))

private noncomputable def TpDelta {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) : CuspForm 𝒮ℒ 12 where
  toFun := TpDeltaFun p hpR
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact slash_action_generators_SL2Z (TpDeltaFun_S_invariant hp hpR)
      (TpDeltaFun_T_invariant p hp.pos hpR) A
  holo' := TpDeltaFun_holo p hpR
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z (TpDeltaFun_S_invariant hp hpR)
      (TpDeltaFun_T_invariant p hp.pos hpR)]
    exact TpDeltaFun_isZeroAtImInfty p hpR

private lemma TpDelta_eq_smul {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) :
    ∃ c : ℂ, TpDelta hp hpR = c • CuspForm.discriminant := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
    (CuspForm.discriminantEquiv (TpDelta hp hpR))
  refine ⟨c, ?_⟩
  ext z
  have hz : (CuspForm.discriminantEquiv (TpDelta hp hpR)) z = c := congrFun hc z
  rw [CuspForm.discriminantEquiv_apply, div_eq_iff (ModularForm.discriminant_ne_zero z)] at hz
  simpa [mul_comm] using hz

private lemma gInf_slash_apply {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) τ =
      (p : ℂ) ^ 11 * ModularForm.discriminant (gInf p hpR • τ) := by
  have hdet : 0 < (gInf p hpR).det.val := by
    rw [gInf_det]; exact Nat.cast_pos.mpr hp_pos
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
    gInf_det, abs_of_pos (Nat.cast_pos.mpr hp_pos)]
  have hdenom : UpperHalfPlane.denom (gInf p hpR) τ = 1 := by
    simp [UpperHalfPlane.denom, gInf]
  rw [hdenom]
  norm_num
  ring

private lemma gFin_slash_apply {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (j : ℕ) (τ : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ =
      (p : ℂ)⁻¹ * ModularForm.discriminant (gFin p hpR j • τ) := by
  have hdet : 0 < (gFin p hpR j).det.val := by
    rw [gFin_det]; exact Nat.cast_pos.mpr hp_pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
    gFin_det, abs_of_pos (Nat.cast_pos.mpr hp_pos)]
  have hdenom : UpperHalfPlane.denom (gFin p hpR j) τ = (p : ℂ) := by
    simp [UpperHalfPlane.denom, gFin]
  rw [hdenom]
  have h11 : ((p : ℝ) : ℂ) ^ ((12 : ℤ) - 1) = (p : ℂ) ^ (11 : ℕ) := by norm_num
  have h12 : (p : ℂ) ^ (-(12 : ℤ)) = ((p : ℂ) ^ (12 : ℕ))⁻¹ := by norm_num
  rw [h11, h12]
  field_simp [hpC]

private lemma qParam_gInf {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
    Periodic.qParam 1 (↑(gInf p hpR • τ) : ℂ) = Periodic.qParam 1 τ ^ p := by
  have hdet : 0 < (gInf p hpR).det.val := by
    rw [gInf_det]; exact Nat.cast_pos.mpr hp_pos
  have hcoe : (↑(gInf p hpR • τ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, gInf]
  rw [Periodic.qParam, Periodic.qParam, hcoe, ← Complex.exp_nat_mul]
  congr 1
  simp
  ring

private lemma qParam_gFin {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (j : ℕ) (τ : ℍ) :
    Periodic.qParam 1 (↑(gFin p hpR j • τ) : ℂ) =
      Complex.exp (2 * π * I / (p : ℂ)) ^ j * Periodic.qParam (p : ℝ) τ := by
  have hdet : 0 < (gFin p hpR j).det.val := by
    rw [gFin_det]; exact Nat.cast_pos.mpr hp_pos
  have hcoe : (↑(gFin p hpR j • τ) : ℂ) = ((τ : ℂ) + (j : ℂ)) / (p : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, gFin]
  rw [Periodic.qParam, Periodic.qParam, hcoe, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_natCast]
  ring

private lemma qParam_pow_p {p : ℕ} (hp_pos : 0 < p) (τ : ℍ) :
    Periodic.qParam (p : ℝ) τ ^ p = Periodic.qParam 1 τ := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
  rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_natCast]
  field_simp [hpC]

private lemma root_of_unity_sum {p : ℕ} (hp_pos : 0 < p) (n : ℕ) :
    (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, (Complex.exp (2 * π * I / (p : ℂ)) ^ n) ^ j =
      if p ∣ n then 1 else 0 := by
  set ζ : ℂ := Complex.exp (2 * π * I / (p : ℂ))
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
  have hζp : (ζ ^ n) ^ p = 1 := by
    dsimp [ζ]
    rw [← pow_mul, ← Complex.exp_nat_mul]
    have hexp : ((n * p : ℕ) : ℂ) * (2 * ↑π * I / (p : ℂ)) = (n : ℂ) * (2 * ↑π * I) := by
      push_cast
      field_simp [hpC]
    rw [hexp, Complex.exp_eq_one_iff]
    exact ⟨(n : ℤ), by push_cast; rfl⟩
  by_cases hdvd : p ∣ n
  · rw [if_pos hdvd]
    obtain ⟨k, rfl⟩ := hdvd
    have hζn : ζ ^ (p * k) = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hexp : ((p * k : ℕ) : ℂ) * (2 * ↑π * I / (p : ℂ)) = (k : ℂ) * (2 * ↑π * I) := by
        push_cast
        field_simp [hpC]
      rw [hexp, Complex.exp_eq_one_iff]
      exact ⟨(k : ℤ), by push_cast; rfl⟩
    simp [hζn, hpC]
  · rw [if_neg hdvd]
    have hne : ζ ^ n ≠ 1 := by
      intro h1
      dsimp [ζ] at h1
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 : ℂ) * ↑π * I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : (n : ℂ) / (p : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ h2pi
        calc (n : ℂ) / (p : ℂ) * (2 * ↑π * I)
            = (n : ℂ) * (2 * ↑π * I / (p : ℂ)) := by ring
          _ = (k : ℂ) * (2 * ↑π * I) := hk
      have hmulC : (n : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp hrat
      have hmulZ : (n : ℤ) = k * (p : ℤ) := by
        have : ((n : ℤ) : ℂ) = ((k * (p : ℤ) : ℤ) : ℂ) := by push_cast; exact hmulC
        exact Int.cast_injective this
      have hdvdZ : (p : ℤ) ∣ (n : ℤ) := ⟨k, by linarith⟩
      exact hdvd (Int.ofNat_dvd.mp hdvdZ)
    rw [geom_sum_eq hne, hζp, sub_self, zero_div, mul_zero]

private lemma TpDelta_hasSum {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
    HasSum
      (fun k : ℕ =>
        ((if p ∣ k then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (k / p)
          else 0) + (qExpansion 1 ModularForm.discriminant).coeff (p * k)) •
          Periodic.qParam 1 τ ^ k)
      (TpDelta hp hpR τ) := by
  set a : ℕ → ℂ := fun n => (qExpansion 1 ModularForm.discriminant).coeff n
  have hΔ : ∀ z : ℍ, HasSum (fun n : ℕ => a n * Periodic.qParam 1 z ^ n)
      (ModularForm.discriminant z) :=
    fun z => ModularForm.hasSum_qExpansion one_pos one_mem_strictPeriods_SL (f := CuspForm.discriminant) z
  have h1 : HasSum
      (fun k : ℕ =>
        (if p ∣ k then (p : ℂ) ^ 11 * a (k / p) else 0) * Periodic.qParam 1 τ ^ k)
      ((ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) τ) := by
    have hinf := (hΔ (gInf p hpR • τ)).mul_left ((p : ℂ) ^ 11)
    rw [← gInf_slash_apply hp.pos hpR τ] at hinf
    have hinj : Function.Injective (fun n : ℕ => p * n) :=
      mul_right_injective₀ hp.ne_zero
    rw [← hinj.hasSum_iff]
    · have hcomp : ((fun k : ℕ =>
          (if p ∣ k then (p : ℂ) ^ 11 * a (k / p) else 0) * Periodic.qParam 1 τ ^ k) ∘
          (fun n : ℕ => p * n)) =
          (fun n : ℕ => (p : ℂ) ^ 11 * (a n * Periodic.qParam 1 (↑(gInf p hpR • τ) : ℂ) ^ n)) := by
        funext n
        simp only [Function.comp_apply, if_pos (dvd_mul_right p n), Nat.mul_div_right n hp.pos,
          qParam_gInf hp.pos hpR τ, pow_mul]
        ring
      rw [hcomp]
      exact hinf
    · intro x hx
      have hndvd : ¬ p ∣ x := by
        intro ⟨k, hk⟩
        exact hx ⟨k, hk.symm⟩
      simp [hndvd]
  have h2 : HasSum
      (fun k : ℕ => a (p * k) * Periodic.qParam 1 τ ^ k)
      (∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
    have hfin : ∀ j ∈ Finset.range p,
        HasSum
          (fun n : ℕ =>
            ((p : ℂ)⁻¹ * (Complex.exp (2 * π * I / (p : ℂ)) ^ n) ^ j) *
              (a n * Periodic.qParam (p : ℝ) τ ^ n))
          ((ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
      intro j _
      have hj := (hΔ (gFin p hpR j • τ)).mul_left ((p : ℂ)⁻¹)
      rw [← gFin_slash_apply hp.pos hpR j τ] at hj
      have heq :
          (fun n : ℕ =>
            ((p : ℂ)⁻¹ * (Complex.exp (2 * π * I / (p : ℂ)) ^ n) ^ j) *
              (a n * Periodic.qParam (p : ℝ) τ ^ n)) =
          (fun n : ℕ => (p : ℂ)⁻¹ * (a n * Periodic.qParam 1 (↑(gFin p hpR j • τ) : ℂ) ^ n)) := by
        funext n
        rw [qParam_gFin hp.pos hpR j τ, mul_pow, ← pow_mul, ← pow_mul, mul_comm n j]
        ring
      rw [heq]
      exact hj
    have hsum := hasSum_sum hfin
    have hsum' : HasSum
        (fun n : ℕ => (if p ∣ n then a n * Periodic.qParam (p : ℝ) τ ^ n else 0))
        (∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
      convert hsum using 1
      ext n
      rw [← Finset.sum_mul, ← Finset.mul_sum, root_of_unity_sum hp.pos n]
      split_ifs <;> simp
    have hinj : Function.Injective (fun k : ℕ => p * k) :=
      mul_right_injective₀ hp.ne_zero
    rw [← hinj.hasSum_iff] at hsum'
    · have hcomp : ((fun n : ℕ => if p ∣ n then a n * Periodic.qParam (p : ℝ) τ ^ n else 0) ∘
          (fun k : ℕ => p * k)) =
          (fun k : ℕ => a (p * k) * Periodic.qParam 1 τ ^ k) := by
        funext k
        simp only [Function.comp_apply, if_pos (dvd_mul_right p k), pow_mul, qParam_pow_p hp.pos τ]
      rw [← hcomp]
      exact hsum'
    · intro x hx
      have hndvd : ¬ p ∣ x := by
        intro ⟨k, hk⟩
        exact hx ⟨k, hk.symm⟩
      simp [hndvd]
  have hadd := h1.add h2
  convert hadd using 1
  · funext k
    dsimp [a]
    simp only [add_mul]
  · change (TpDeltaFun p hpR) τ = _
    simp [TpDeltaFun]

private lemma hecke_mul_coprime {p k : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ k) :
    discCoeff (p * k) = discCoeff p * discCoeff k := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨c, hc⟩ := TpDelta_eq_smul hp hpR
  have hcoeff : ∀ n : ℕ,
      (if p ∣ n then (p : ℂ) ^ 11 * discCoeff (n / p) else 0) + discCoeff (p * n) =
      c * discCoeff n := by
    intro n
    have h1 := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (f := TpDelta hp hpR) (TpDelta_hasSum hp hpR) n
    rw [hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL] at h1
    simpa [discCoeff, PowerSeries.coeff_smul, smul_eq_mul, CuspForm.coe_discriminant] using h1
  have hc_eq : c = discCoeff p := by
    have h1 := hcoeff 1
    have hndvd1 : ¬ p ∣ 1 := fun h => hp.not_dvd_one h
    rw [if_neg hndvd1, zero_add, mul_one] at h1
    have h1' : discCoeff 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
    rw [h1', mul_one] at h1
    exact h1.symm
  have hk := hcoeff k
  rw [if_neg hndvd, zero_add, hc_eq] at hk
  exact hk

lemma discCoeff_sqfree_prod :
    ∀ s : ℕ, 1 ≤ s → (∀ p ∈ s.primeFactors, s.factorization p = 1) →
      ∏ p ∈ s.primeFactors, discCoeff p = discCoeff s := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs1 hsq
    have hs0 : s ≠ 0 := by omega
    by_cases hempty : s.primeFactors = ∅
    · have hs_eq : s = 1 := by
        have hprod := Nat.prod_factorization_pow_eq_self hs0
        rw [Finsupp.prod, Nat.support_factorization, hempty, Finset.prod_empty] at hprod
        exact hprod.symm
      rw [hempty, Finset.prod_empty, hs_eq]
      exact ModularForm.discriminant_qExpansion_coeff_one.symm
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
      set k : ℕ := s / p
      have hs_eq : s = p * k := (Nat.mul_div_cancel' hp_dvd).symm
      have hk0 : k ≠ 0 := by
        intro hk
        rw [hk, mul_zero] at hs_eq
        exact hs0 hs_eq
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hk_lt : k < s := by
        have hp2 : 2 ≤ p := hp_prime.two_le
        nlinarith
      have hfac_mul : s.factorization = p.factorization + k.factorization := by
        rw [hs_eq]
        exact Nat.factorization_mul hp_prime.ne_zero hk0
      have hfac_p : k.factorization p = 0 := by
        have h1 : s.factorization p = 1 := hsq p hp
        have h2 : s.factorization p = p.factorization p + k.factorization p := by
          rw [hfac_mul, Finsupp.add_apply]
        have h3 : p.factorization p = 1 := hp_prime.factorization_self
        omega
      have hndvd : ¬ p ∣ k := by
        intro hd
        have hpos : 0 < k.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp_prime hk0 hd
        omega
      have hpf_eq : s.primeFactors = insert p k.primeFactors := by
        rw [hs_eq, Nat.primeFactors_mul hp_prime.ne_zero hk0, hp_prime.primeFactors,
          Finset.singleton_union]
      have hp_not_mem : p ∉ k.primeFactors := by
        intro hmem
        exact hndvd (Nat.dvd_of_mem_primeFactors hmem)
      have hk_sq : ∀ q ∈ k.primeFactors, k.factorization q = 1 := by
        intro q hq
        have hq_s : q ∈ s.primeFactors := by
          rw [hpf_eq]
          exact Finset.mem_insert_of_mem hq
        have hqp : q ≠ p := by
          intro heq
          subst heq
          exact hp_not_mem hq
        have h1 : s.factorization q = 1 := hsq q hq_s
        have h2 : s.factorization q = p.factorization q + k.factorization q := by
          rw [hfac_mul, Finsupp.add_apply]
        have h3 : p.factorization q = 0 := by
          rw [hp_prime.factorization, Finsupp.single_apply, if_neg hqp.symm]
        omega
      rw [hpf_eq, Finset.prod_insert hp_not_mem, ih k hk_lt hk1 hk_sq, hs_eq,
        hecke_mul_coprime hp_prime hndvd]

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.discCoeff_sqfree_prod
