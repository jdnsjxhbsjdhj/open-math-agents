import OMAStatements.S_mo_300624
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300624.main := by
  intro ι _ m hm
  dsimp only
  let tr : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ w : ι, (m w : ℝ) * x w
      map_add' := fun x y ↦ by simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring }
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hprod : (∏ w : ι, Real.exp (x w) ^ m w) = Real.exp (∑ w : ι, (m w : ℝ) * x w) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ ↦ (Real.exp_nat_mul (x w) (m w)).symm
    rw [hprod, Real.exp_eq_one_iff]
    exact Iff.rfl
  · intro hne
    obtain ⟨w₀⟩ := hne
    classical
    have hsurj : Function.Surjective tr := fun r ↦ by
      have hm0 : (m w₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm w₀).ne'
      let v : ι → ℝ := Pi.single w₀ (r / (m w₀ : ℝ))
      refine ⟨v, ?_⟩
      change ∑ w : ι, (m w : ℝ) * v w = r
      rw [Finset.sum_eq_single w₀]
      · simp [v, Pi.single_eq_same, mul_div_cancel₀ r hm0]
      · intro w _ hw; simp [v, Pi.single_eq_of_ne hw]
      · intro h; exact absurd (Finset.mem_univ w₀) h
    have hrk := LinearMap.finrank_range_add_finrank_ker tr
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi, add_comm] at hrk
    exact hrk
  · intro G _ _ hmpres g x hx
    change ∑ w : ι, (m w : ℝ) * x (g⁻¹ • w) = 0
    have hrew : (∑ w : ι, (m w : ℝ) * x (g⁻¹ • w)) =
        ∑ w : ι, (m (g⁻¹ • w) : ℝ) * x (g⁻¹ • w) :=
      Finset.sum_congr rfl fun w _ ↦ by rw [hmpres g⁻¹ w]
    rw [hrew]
    calc ∑ w : ι, (m (g⁻¹ • w) : ℝ) * x (g⁻¹ • w)
        = ∑ w : ι, (m w : ℝ) * x w :=
          Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun _ ↦ rfl)
      _ = 0 := hx
