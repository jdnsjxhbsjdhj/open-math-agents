import OMAReductions.R_mo_496227_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_496227
open MatrixGroups MeasureTheory Set

namespace OMA.R_mo_496227_R1

/-- The Mellin density at the centre. With negative root number, the sign of
the logarithm is moved from the kernel into this density. -/
private noncomputable def density {k : ℕ} (f : LevelOneCuspForm k) (t : ℝ) : ℝ :=
  (if k % 4 = 0 ∨ 1 ≤ t then 1 else -1) *
    (t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re)

/-- The kernel after removing the forced central factor at negative root number.
The last branch gives its continuous extension at the centre. -/
private noncomputable def kernel (k : ℕ) (x u : ℝ) : ℝ :=
  if k % 4 = 0 then Real.cosh (x * u)
  else if x = 0 then u
  else Real.sinh (x * u) / x

private noncomputable def integrand {k : ℕ} (f : LevelOneCuspForm k) (x t : ℝ) : ℝ :=
  density f t * kernel k x |Real.log t|


private noncomputable def raw {k : ℕ} (f : LevelOneCuspForm k) (y t : ℝ) : ℝ :=
  t ^ (y - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re

private theorem real_mellin {k : ℕ} (hk : 0 < (k : ℤ)) (f : LevelOneCuspForm k) (y : ℝ) :
    IntegrableOn (raw f y) (Ioi 0) ∧
      (ModularForm.Λ (Γ := 𝒮ℒ) hk f (y : ℂ)).re = ∫ t in Ioi (0 : ℝ), raw f y t := by
  let P := ModularForm.weakFEPair (Γ := 𝒮ℒ) hk f
  obtain ⟨hInt, hEq⟩ := (CuspForm.isStrongFEPair (Γ := 𝒮ℒ) hk f).hasMellin (y : ℂ)
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((y : ℂ) - 1) • P.f t
  change IntegrableOn g (Ioi 0) at hInt
  change (∫ t in Ioi (0 : ℝ), g t) = ModularForm.Λ (Γ := 𝒮ℒ) hk f (y : ℂ) at hEq
  have he : (fun t ↦ (g t).re) =ᵐ[volume.restrict (Ioi 0)] raw f y := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
    show (g t).re = raw f y t
    unfold g raw
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht']
    simp [P, ModularForm.weakFEPair_f, smul_eq_mul, Complex.mul_re]
  refine ⟨((@RCLike.reCLM ℂ _).integrable_comp hInt).congr he, ?_⟩
  have hr := integral_re hInt
  change (∫ t in Ioi (0 : ℝ), (g t).re) = (∫ t in Ioi (0 : ℝ), g t).re at hr
  rw [← hEq, ← hr, integral_congr_ae he]

private theorem real_fe {k : ℕ} (hk : 0 < (k : ℤ)) (f : LevelOneCuspForm k)
    (he : Even k) (x : ℝ) :
    (ModularForm.Λ (Γ := 𝒮ℒ) hk f (((k : ℝ) / 2 - x : ℝ) : ℂ)).re =
      (if k % 4 = 0 then 1 else -1) *
        (ModularForm.Λ (Γ := 𝒮ℒ) hk f (((k : ℝ) / 2 + x : ℝ) : ℂ)).re := by
  let P := ModularForm.weakFEPair (Γ := 𝒮ℒ) hk f
  have hStrong : IsStrongFEPair P := CuspForm.isStrongFEPair hk f
  have hS : (ModularGroup.S : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨ModularGroup.S, rfl⟩
  have hgf : P.g = P.f := by
    funext t
    change SlashInvariantForm.translate f ModularGroup.S
        (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))) = _
    rw [SlashInvariantForm.coe_translate, SlashInvariantForm.slash_action_eqn f _ hS]
    rfl
  have hsymm : P.symm.Λ = P.Λ := by rw [hStrong.symm_Λ_eq, hStrong.Λ_eq, hgf]
  have hε : P.ε = (if k % 4 = 0 then 1 else -1 : ℂ) := by
    change Complex.I ^ (k : ℤ) = _
    rw [zpow_natCast, Complex.I_pow_eq_pow_mod]
    have hr : k % 4 = 0 ∨ k % 4 = 2 := by obtain ⟨j, hj⟩ := he; omega
    rcases hr with h | h <;> simp [h, Complex.I_sq]
  let z : ℂ := (((k : ℝ) / 2 + x : ℝ) : ℂ)
  have hz : ((P.k : ℝ) : ℂ) - z = (((k : ℝ) / 2 - x : ℝ) : ℂ) := by
    change (((k : ℤ) : ℝ) : ℂ) - z = _
    push_cast
    dsimp [z]
    push_cast
    ring
  have h := P.functional_equation z
  rw [hz, hsymm, hε] at h
  have hr := congrArg Complex.re h
  change (ModularForm.Λ (Γ := 𝒮ℒ) hk f _).re = _ at hr
  by_cases hk₄ : k % 4 = 0 <;> simpa [hk₄, z, P, ModularForm.Λ, smul_eq_mul] using hr

private theorem kernel_identity {k : ℕ} (f : LevelOneCuspForm k) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) :
    (if k % 4 = 0 then 1 else x) * integrand f x t =
      (raw f ((k : ℝ) / 2 + x) t +
        (if k % 4 = 0 then 1 else -1) * raw f ((k : ℝ) / 2 - x) t) / 2 := by
  have hplus : (k : ℝ) / 2 + x - 1 = ((k : ℝ) / 2 - 1) + x := by ring
  have hminus : (k : ℝ) / 2 - x - 1 = ((k : ℝ) / 2 - 1) + -x := by ring
  have hpow : t ^ x = Real.exp (x * Real.log t) := by rw [Real.rpow_def_of_pos ht, mul_comm]
  have hpow' : t ^ (-x) = Real.exp (-(x * Real.log t)) := by
    rw [Real.rpow_def_of_pos ht, mul_neg, mul_comm (Real.log t) x]
  unfold integrand density raw kernel
  rw [hplus, hminus, Real.rpow_add ht, Real.rpow_add ht, hpow, hpow']
  by_cases hk₄ : k % 4 = 0
  · simp only [hk₄, true_or, if_true, one_mul, Real.cosh_eq]
    rcases le_total 0 (Real.log t) with h | h
    · rw [abs_of_nonneg h]
      ring
    · rw [abs_of_nonpos h, mul_neg, neg_neg]
      ring
  · simp only [hk₄, false_or, if_false, hx.ne', Real.sinh_eq]
    by_cases ht' : 1 ≤ t
    · rw [if_pos ht', abs_of_nonneg (Real.log_nonneg ht')]
      field_simp [hx.ne']; ring
    · rw [if_neg ht', abs_of_nonpos (Real.log_nonpos ht.le (le_of_not_ge ht')), mul_neg, neg_neg]
      field_simp [hx.ne']; ring

private theorem proveH1 : H1 := by
  intro k hk f he x hx
  let a : ℝ := if k % 4 = 0 then 1 else -1
  let w : ℝ := if k % 4 = 0 then 1 else x
  have hw : w ≠ 0 := by dsimp [w]; split <;> positivity
  let p := raw f ((k : ℝ) / 2 + x)
  let m := raw f ((k : ℝ) / 2 - x)
  let g : ℝ → ℝ := fun t ↦ (p t + a * m t) / 2
  obtain ⟨hp, hEp⟩ := real_mellin hk f ((k : ℝ) / 2 + x)
  obtain ⟨hm, hEm⟩ := real_mellin hk f ((k : ℝ) / 2 - x)
  have hi : IntegrableOn g (Ioi 0) := (hp.add (hm.const_mul a)).div_const 2
  have hpoint : (fun t ↦ w * integrand f x t) =ᵐ[volume.restrict (Ioi 0)] g := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    exact kernel_identity f hx (mem_Ioi.mp ht)
  have hint : IntegrableOn (integrand f x) (Ioi 0) := by
    have h := (hi.congr hpoint.symm).const_mul w⁻¹
    exact h.congr (Filter.Eventually.of_forall fun t ↦ by
      change w⁻¹ * (w * integrand f x t) = integrand f x t
      rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul])
  refine ⟨hint, ?_⟩
  change (ModularForm.Λ (Γ := 𝒮ℒ) hk f _).re = w * ∫ t in Ioi (0 : ℝ), integrand f x t
  rw [← integral_const_mul, integral_congr_ae hpoint]
  unfold g
  rw [integral_div, integral_add hp (hm.const_mul a), integral_const_mul, ← hEp, ← hEm,
    real_fe hk f he x]
  by_cases h : k % 4 = 0 <;> simp [a, h] <;> ring

end OMA.R_mo_496227_R1

theorem OMA.solution : OMA.R_mo_496227_R1.H1 := OMA.R_mo_496227_R1.proveH1
