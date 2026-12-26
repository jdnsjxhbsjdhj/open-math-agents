import OMAStatements.S_mo_483177
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_483177.main := by
  intro c hc a b
  dsimp only
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (NeZero.pos c)
  have hval_neg : ∀ (u : (ZMod c)ˣ), ((-(u : ZMod c)).val : ℝ) =
      if (u : ZMod c).val = 0 then 0 else (c : ℝ) - ((u : ZMod c).val : ℝ) := by
    intro u
    by_cases hz : (u : ZMod c).val = 0
    · have hx0 : (u : ZMod c) = 0 := (ZMod.val_eq_zero _).mp hz
      simp [hx0]
    · rw [if_neg hz, ZMod.neg_val, if_neg (fun h ↦ hz (by rw [h]; simp))]
      have hle : (u : ZMod c).val ≤ c := (ZMod.val_lt _).le
      exact Nat.cast_sub hle
  let negUnit : (ZMod c)ˣ → (ZMod c)ˣ := fun u ↦
    ⟨-(u : ZMod c), -(((u⁻¹ : (ZMod c)ˣ) : ZMod c)),
      by rw [neg_mul_neg]; exact u.val_inv,
      by rw [neg_mul_neg]; exact u.inv_val⟩
  let negEquiv : (ZMod c)ˣ ≃ (ZMod c)ˣ :=
    ⟨negUnit, negUnit,
      fun u ↦ Units.ext (neg_neg (u : ZMod c)),
      fun u ↦ Units.ext (neg_neg (u : ZMod c))⟩
  have hexp_int : ∀ k : ℤ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 := by
    intro k
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  refine ⟨?_, ?_, ?_⟩
  · refine Equiv.sum_comp (Equiv.inv (ZMod c)ˣ) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [add_comm]
  · rw [map_sum]
    calc ∑ x : (ZMod c)ˣ, starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((a : ℝ) * ((x : ZMod c).val : ℝ) + (b : ℝ) * (((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℝ)) / (c : ℝ))))
        = ∑ x : (ZMod c)ˣ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (-(((a : ℝ) * ((x : ZMod c).val : ℝ) + (b : ℝ) * (((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℝ)) / (c : ℝ)))) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Complex.exp_conj]
          congr 1
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_add]
          ring
      _ = ∑ x : (ZMod c)ˣ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((a : ℝ) * (((negEquiv x : (ZMod c)ˣ) : ZMod c).val : ℝ) + (b : ℝ) * ((((negEquiv x)⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℝ)) / (c : ℝ))) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have h1v : ((negEquiv x : (ZMod c)ˣ) : ZMod c) = -(x : ZMod c) := rfl
          have h2v : (((negEquiv x)⁻¹ : (ZMod c)ˣ) : ZMod c) = -(((x⁻¹ : (ZMod c)ˣ) : ZMod c)) := rfl
          rw [h1v, h2v, hval_neg x, hval_neg x⁻¹]
          by_cases h1 : (x : ZMod c).val = 0
          · have hx0 : (x : ZMod c) = 0 := (ZMod.val_eq_zero _).mp h1
            have hc1 : c = 1 := by
              have hunit := x.val_inv
              rw [hx0, zero_mul] at hunit
              exact (ZMod.one_eq_zero_iff.mp hunit.symm)
            subst hc1
            have hz2 : ((x⁻¹ : (ZMod 1)ˣ) : ZMod 1) = 0 := Subsingleton.elim _ _
            simp [h1, hz2]
          · have h2 : ((x⁻¹ : (ZMod c)ˣ) : ZMod c).val ≠ 0 := by
              intro h0
              have : ((x⁻¹ : (ZMod c)ˣ) : ZMod c) = 0 := (ZMod.val_eq_zero _).mp h0
              have hunit : (x : ZMod c) * ((x⁻¹ : (ZMod c)ˣ) : ZMod c) = 1 := x.val_inv
              rw [this, mul_zero] at hunit
              have hc1 : c = 1 := ZMod.one_eq_zero_iff.mp hunit.symm
              subst hc1
              have := ZMod.val_lt (x : ZMod 1)
              omega
            rw [if_neg h1, if_neg h2]
            have harg : 2 * (Real.pi : ℂ) * Complex.I *
                  (((a : ℂ) * ((c : ℂ) - ((x : ZMod c).val : ℂ)) + (b : ℂ) * ((c : ℂ) - (((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℂ))) / (c : ℂ)) =
                2 * (Real.pi : ℂ) * Complex.I *
                  (-(((a : ℂ) * ((x : ZMod c).val : ℂ) + (b : ℂ) * (((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℂ)) / (c : ℂ))) +
                  2 * (Real.pi : ℂ) * Complex.I * ((a + b : ℤ) : ℂ) := by
              have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
              push_cast
              field_simp [hcC]
              ring
            symm
            push_cast
            rw [harg, Complex.exp_add, hexp_int (a + b), mul_one]
      _ = ∑ x : (ZMod c)ˣ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((a : ℝ) * ((x : ZMod c).val : ℝ) + (b : ℝ) * (((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℝ)) / (c : ℝ))) := by
          exact Equiv.sum_comp negEquiv (fun x : (ZMod c)ˣ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((a : ℝ) * ((x : ZMod c).val : ℝ) + (b : ℝ) * (((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℝ)) / (c : ℝ))))
  · calc ‖∑ x : (ZMod c)ˣ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((a : ℝ) * ((x : ZMod c).val : ℝ) + (b : ℝ) * (((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℝ)) / (c : ℝ)))‖
        ≤ ∑ x : (ZMod c)ˣ, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((a : ℝ) * ((x : ZMod c).val : ℝ) + (b : ℝ) * (((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℝ)) / (c : ℝ)))‖ :=
          norm_sum_le _ _
      _ = ∑ _x : (ZMod c)ˣ, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hr : (2 * (Real.pi : ℂ) * Complex.I *
              (((a : ℝ) * ((x : ZMod c).val : ℝ) + (b : ℝ) * (((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℝ)) / (c : ℝ))) =
              (((2 * Real.pi * (((a : ℝ) * ((x : ZMod c).val : ℝ) + (b : ℝ) * (((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℝ)) / (c : ℝ))) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hr, Complex.norm_exp_ofReal_mul_I]
      _ = (Nat.totient c : ℝ) := by
          simp [Finset.sum_const, ZMod.card_units_eq_totient]
