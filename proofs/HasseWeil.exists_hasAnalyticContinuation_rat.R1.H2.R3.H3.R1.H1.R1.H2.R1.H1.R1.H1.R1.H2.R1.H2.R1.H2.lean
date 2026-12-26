import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Fourier projection with the quadratic character modulo three

A weighted sum of rational translations keeps precisely the indices
coprime to b. Conjugating by a matrix of level b² permutes the
translations through multiplication by a unit, leaving their weights
and the nebentypus unchanged.
-/

namespace HWProjection
open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups
noncomputable section

def tr (b : ℕ) (j : ZMod b) : SL(2, ℚ) :=
  ⟨!![1, (j.val : ℚ)/b; 0, 1], by simp [Matrix.det_fin_two]⟩

def wt (b : ℕ) [NeZero b] (j : ZMod b) : ℂ :=
  (b : ℂ)⁻¹ * ∑ u : (ZMod b)ˣ, ZMod.stdAddChar (-(u : ZMod b) * j)

lemma wt_unit {b : ℕ} [NeZero b] (u : (ZMod b)ˣ) (j : ZMod b) :
    wt b ((u : ZMod b) * j) = wt b j := by
  unfold wt
  apply congrArg ((b : ℂ)⁻¹ * ·)
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ ?_
  intro v
  change ZMod.stdAddChar (-(v : ZMod b) * ((u : ZMod b) * j)) =
    ZMod.stdAddChar (-((v * u : (ZMod b)ˣ) : ZMod b) * j)
  rw [Units.val_mul, ← mul_assoc, neg_mul]

-- Orthogonality detects exactly the unit residue classes, including for b = 1.
lemma wt_sum (b : ℕ) [NeZero b] (n : ℕ) :
    (∑ j : ZMod b, wt b j * ZMod.stdAddChar ((n : ZMod b) * j)) =
      if n.Coprime b then (1 : ℂ) else 0 := by
  have hortho (u : (ZMod b)ˣ) :
      (∑ j : ZMod b, ZMod.stdAddChar (-(u : ZMod b) * j) *
        ZMod.stdAddChar ((n : ZMod b) * j)) =
      if (n : ZMod b) = (u : ZMod b) then (b : ℂ) else 0 := by
    have he (j : ZMod b) : -(u : ZMod b) * j + (n : ZMod b) * j =
        j * ((n : ZMod b) - (u : ZMod b)) := by ring
    simp only [← AddChar.map_add_eq_mul, he,
      AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar b), ZMod.card, sub_eq_zero, apply_ite Nat.cast, Nat.cast_zero]
  simp only [wt, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hortho]
  by_cases hn : n.Coprime b
  · have hu := (ZMod.isUnit_iff_coprime n b).mpr hn
    rw [if_pos hn, Fintype.sum_eq_single hu.unit]
    · rw [if_pos hu.unit_spec.symm]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne b))
    · intro v hv
      exact if_neg (fun e => hv (Units.ext (e.symm.trans hu.unit_spec.symm)))
  · rw [if_neg hn, Finset.sum_eq_zero, mul_zero]
    intro v _
    exact if_neg (fun e => hn ((ZMod.isUnit_iff_coprime n b).mp ⟨v, e.symm⟩))

def project (b : ℕ) [NeZero b] (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ∑ j : ZMod b, wt b j * (f ∣[(1 : ℤ)] mapGL ℝ (tr b j)) τ

private lemma tr_apply (b : ℕ) (j : ZMod b) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(1 : ℤ)] mapGL ℝ (tr b j)) τ = f (tr b j • τ) := by
  have he : mapGL ℝ (tr b j) • τ = tr b j • τ := rfl
  have hd : denom (mapGL ℝ (tr b j)) τ = 1 := by
    change ((algebraMap ℚ ℝ 0 : ℝ) : ℂ) * (τ : ℂ) + ((algebraMap ℚ ℝ 1 : ℝ) : ℂ) = 1
    simp
  have hp : 0 < (mapGL ℝ (tr b j)).det.val := by simp [mapGL]
  rw [ModularForm.slash_apply, he, hd]
  simp [σ, hp]

private lemma tr_q (b : ℕ) [NeZero b] (j : ZMod b) (n : ℕ) (τ : ℍ) :
    Function.Periodic.qParam 1 ((tr b j • τ : ℍ) : ℂ) ^ n =
      ZMod.stdAddChar ((n : ZMod b) * j) * Function.Periodic.qParam 1 τ ^ n := by
  have he : ((tr b j • τ : ℍ) : ℂ) = (τ : ℂ) + (j.val : ℂ) / b := by
    rw [coe_specialLinearGroup_apply]
    simp [tr, -ZMod.natCast_val]
  have hu : (n : ZMod b) * j = (((n : ℤ) * (j.val : ℤ) : ℤ) : ZMod b) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hu, ZMod.stdAddChar_coe, he, Function.Periodic.qParam, Function.Periodic.qParam,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma dp_sum {K b : ℕ} [NeZero K] [NeZero b] (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1)
    (τ : ℍ) :
    HasSum (fun n : ℕ => (if n.Coprime b then (qExpansion 1 f).coeff n else 0) *
      Function.Periodic.qParam 1 τ ^ n) (project b f τ) := by
  have hp : (1 : ℝ) ∈ ((Gamma1 K).map (mapGL ℝ)).strictPeriods := by
    have h₁ := ((Gamma1 K).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 K] at h₁
  have hs (j : ZMod b) := (ModularForm.hasSum_qExpansion f zero_lt_one hp (tr b j • τ)).mul_left
    (wt b j)
  simp only [project, tr_apply]
  refine (hasSum_sum (s := Finset.univ) (fun i _ => hs i)).congr_fun (fun n => ?_)
  simp only [tr_q]
  symm
  calc
    _ = (∑ j : ZMod b, wt b j * ZMod.stdAddChar ((n : ZMod b) * j)) *
        ((qExpansion 1 f).coeff n * Function.Periodic.qParam 1 τ ^ n) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [wt_sum]
      split <;> simp

private lemma dp_tr_val (b : ℕ) (j : ZMod b) :
    (mapGL ℝ (tr b j)).val = !![1, (j.val : ℝ) / b; 0, 1] := by
  change (!![1, (j.val : ℚ) / b; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).map
    (algebraMap ℚ ℝ) = _
  ext i k
  fin_cases i <;> fin_cases k <;> simp

private lemma dp_int_val (γ : SL(2, ℤ)) (i k : Fin 2) :
    (mapGL ℝ γ).val i k = (γ i k : ℝ) := rfl

lemma dp_matrix {b K : ℕ} [NeZero b] (hK : K ∣ b) (hb : 3 ∣ b)
    (γ : SL(2, ℤ)) (hg : γ ∈ Gamma0 (b^2)) :
    ∃ u : (ZMod b)ˣ, ∀ j : ZMod b, ∃ g : SL(2, ℤ), g ∈ Gamma0 K ∧
      (g 1 1 : ZMod 3) = (γ 1 1 : ZMod 3) ∧
      mapGL ℝ (tr b j) * mapGL ℝ γ = mapGL ℝ g * mapGL ℝ (tr b ((u : ZMod b) * j)) := by
  obtain ⟨c, hc⟩ : (b : ℤ)^2 ∣ γ 1 0 := by
    simpa only [Nat.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * ((b : ℤ)^2 * c) = 1 := by
    rw [← hc, ← Matrix.det_fin_two]
    exact γ.property
  have had : (γ 0 0 : ZMod b) * (γ 1 1 : ZMod b) = 1 := by
    simpa [ZMod.natCast_self] using congrArg (fun z : ℤ => (z : ZMod b)) hdet
  let d : (ZMod b)ˣ := ⟨γ 1 1, γ 0 0, (mul_comm _ _).trans had, had⟩
  refine ⟨d^2, ?_⟩
  intro j
  let l := ((d^2 : (ZMod b)ˣ) : ZMod b) * j
  obtain ⟨q, hq⟩ : (b : ℤ) ∣ (j.val : ℤ) * γ 1 1 - γ 0 0 * (l.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    change j * (γ 1 1 : ZMod b) - (γ 0 0 : ZMod b) * ((γ 1 1 : ZMod b)^2 * j) = 0
    rw [sq, ← mul_assoc, ← mul_assoc, had, one_mul, mul_comm, sub_self]
  let g : SL(2, ℤ) :=
    ⟨!![γ 0 0 + (j.val : ℤ)*b*c, γ 0 1 + q - (j.val : ℤ)*c*l.val;
        γ 1 0, γ 1 1 - (b : ℤ)*c*l.val], by
      rw [Matrix.det_fin_two_of, hc]
      linear_combination hdet + (b : ℤ) * c * hq⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [Gamma0_mem]
    change (γ 1 0 : ZMod K) = 0
    simp [hc, (ZMod.natCast_eq_zero_iff b K).mpr hK]
  · change ((γ 1 1 - (b : ℤ)*c*l.val : ℤ) : ZMod 3) = (γ 1 1 : ZMod 3)
    simp [(ZMod.natCast_eq_zero_iff b 3).mpr hb]
  · have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
    have hq' : (j.val : ℝ) * (γ 1 1 : ℝ) - (γ 0 0 : ℝ) * (l.val : ℝ) =
        (b : ℝ) * (q : ℝ) := by exact_mod_cast hq
    change mapGL ℝ (tr b j) * mapGL ℝ γ = mapGL ℝ g * mapGL ℝ (tr b l)
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, dp_tr_val, dp_tr_val]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, dp_int_val] <;>
      simp [g, hc, -ZMod.natCast_val] <;> field_simp <;> first | ring1 | linear_combination hq'


private lemma dp_project_sum (b : ℕ) [NeZero b] (f : ℍ → ℂ) :
    project b f = ∑ j : ZMod b, wt b j • (f ∣[(1 : ℤ)] mapGL ℝ (tr b j)) := by
  funext τ
  simp only [project, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

open scoped Manifold in
lemma dp_holo {b K : ℕ} [NeZero b] [NeZero K]
    (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (project b f) := by
  rw [dp_project_sum]
  apply MDifferentiable.sum
  intro j _
  exact ((CuspFormClass.holo f).slash 1 (mapGL ℝ (tr b j))).const_smul (wt b j)

private lemma dp_cusp_rat {Γ Γ' : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] [Γ'.IsArithmetic] {x : OnePoint ℝ} (hx : IsCusp x Γ)
    (g : SL(2, ℚ)) : IsCusp (mapGL ℝ g • x) Γ' := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hx
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff]
  obtain ⟨q, rfl⟩ := hx
  refine ⟨mapGL ℚ g • q, ?_⟩
  have he : (mapGL ℚ g).map (Rat.castHom ℝ) = mapGL ℝ g := by
    ext i j
    simp [mapGL]
  rw [← Rat.coe_castHom, OnePoint.map_smul, he]

private lemma dp_zero_sum {ι : Type*} [Fintype ι] {x : OnePoint ℝ} {k : ℤ}
    (a : ι → ℂ) (g : ι → ℍ → ℂ) (hz : ∀ i, x.IsZeroAt (g i) k) :
    x.IsZeroAt (∑ i, a i • g i) k := by
  intro γ hγ
  rw [SlashAction.sum_slash]
  change (∑ i, (a i • g i) ∣[k] γ) ∈ zeroAtImInftySubmodule ℂ
  apply Submodule.sum_mem
  intro i _
  rw [ModularForm.smul_slash]
  apply (zeroAtImInftySubmodule ℂ).smul_mem
  exact hz i γ hγ

lemma dp_cusps {b K : ℕ} [NeZero b] [NeZero K]
    (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) {x : OnePoint ℝ}
    (hx : IsCusp x ((Gamma1 (b^2)).map (mapGL ℝ))) : x.IsZeroAt (project b f) 1 := by
  rw [dp_project_sum]
  refine dp_zero_sum (wt b) (fun j => (f : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ (tr b j)) ?_
  intro j
  apply OnePoint.IsZeroAt.smul_iff.mp
  apply CuspFormClass.zero_at_cusps f
  exact dp_cusp_rat hx (tr b j)

def sign3 (γ : SL(2, ℤ)) : ℂ := if (γ 1 1 : ZMod 3) = 1 then 1 else -1

lemma dp_law {K b : ℕ} [NeZero b] (hK : K ∣ b) (hb : 3 ∣ b)
    (f : ℍ → ℂ) (hf : ∀ γ ∈ Gamma0 K, (f ∣[(1 : ℤ)] mapGL ℝ γ) = sign3 γ • f)
    (γ : SL(2, ℤ)) (hg : γ ∈ Gamma0 (b^2)) :
    (project b f ∣[(1 : ℤ)] mapGL ℝ γ) = sign3 γ • project b f := by
  obtain ⟨u, ht⟩ := dp_matrix hK hb γ hg
  have hp : 0 < (mapGL ℝ γ).det.val := by simp [mapGL]
  rw [dp_project_sum, SlashAction.sum_slash, Finset.smul_sum]
  refine Fintype.sum_equiv u.mulLeft _ _ fun j => ?_
  change ((wt b j • (f ∣[(1 : ℤ)] mapGL ℝ (tr b j))) ∣[(1 : ℤ)] mapGL ℝ γ) =
    sign3 γ • (wt b ((u : ZMod b) * j) •
      (f ∣[(1 : ℤ)] mapGL ℝ (tr b ((u : ZMod b) * j))))
  obtain ⟨g, hgK, hs, he⟩ := ht j
  have he' : sign3 g = sign3 γ := by rw [sign3, sign3, hs]
  have h1 : σ (mapGL ℝ γ) (wt b j) = wt b j := by simp [σ, hp]
  have h2 : 0 < (mapGL ℝ (tr b ((u : ZMod b) * j))).det.val := by simp [mapGL]
  have h3 : σ (mapGL ℝ (tr b ((u : ZMod b) * j))) (sign3 γ) = sign3 γ := by simp [σ, h2]
  rw [ModularForm.smul_slash, h1, ← SlashAction.slash_mul, he, SlashAction.slash_mul, hf g hgK,
    he', ModularForm.smul_slash, h3, wt_unit, smul_comm]

def deplete {K b : ℕ} [NeZero b] [NeZero K] (hK : K ∣ b) (hb : 3 ∣ b)
    (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1)
    (hf : ∀ γ ∈ Gamma0 K, ((f : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) = sign3 γ • (f : ℍ → ℂ)) :
    CuspForm ((Gamma1 (b^2)).map (mapGL ℝ)) 1 where
  toFun := project b f
  slash_action_eq' := by
    rintro g ⟨γ,hg,rfl⟩
    obtain ⟨_, hv, hw⟩ := (Gamma1_mem (b^2) γ).mp hg
    have hd : ((b^2 : ℕ) : ℤ) ∣ γ 1 1 - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hv, sub_self]
    have h3 : (3 : ℤ) ∣ γ 1 1 - 1 :=
      (Int.natCast_dvd_natCast.mpr (hb.trans (dvd_pow_self b (by decide : 2 ≠ 0)))).trans hd
    have hχ : sign3 γ = 1 := by
      unfold sign3
      apply if_pos
      rw [← sub_eq_zero, ← Int.cast_one (R := ZMod 3), ← Int.cast_sub,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact h3
    rw [dp_law hK hb f hf γ (Gamma0_mem.mpr hw), hχ, one_smul]
  holo' := dp_holo f
  zero_at_cusps' := fun hc => dp_cusps f hc

lemma deplete_coeff {K b : ℕ} [NeZero b] [NeZero K] (hK : K ∣ b) (hb : 3 ∣ b)
    (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1)
    (hf : ∀ γ ∈ Gamma0 K, ((f : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) = sign3 γ • (f : ℍ → ℂ))
    (n : ℕ) :
    (qExpansion 1 (deplete hK hb f hf)).coeff n =
      if n.Coprime b then (qExpansion 1 f).coeff n else 0 := by
  have hp : (1 : ℝ) ∈ ((Gamma1 (b^2)).map (mapGL ℝ)).strictPeriods := by
    have h₁ := ((Gamma1 (b^2)).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 (b^2)] at h₁
  exact (ModularFormClass.qExpansion_coeff_unique (f := deplete hK hb f hf)
    zero_lt_one hp (dp_sum f) n).symm

end

end HWProjection

open HWProjection

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro K b hK hb hd h3 f hf
  letI : NeZero b := ⟨hb.ne'⟩
  letI : NeZero K := ⟨hK.ne'⟩
  exact ⟨deplete hd h3 f hf, dp_law hd h3 f hf, deplete_coeff hd h3 f hf⟩
