import OMAStatements.S_mo_377522
import Mathlib

open OMA.S_mo_377522

theorem OMA.solution : type_of% @OMA.S_mo_377522.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Spin(2) -> SO(2) double cover z |-> z^2 on S^1
    intro z
    refine ⟨fun h1 => by rw [norm_pow, h1, one_pow], ?_, fun w hw => ?_⟩
    · constructor
      · intro h
        have hfac : (z - 1) * (z + 1) = 0 := by linear_combination h
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2
      · rintro (rfl | rfl) <;> norm_num
    · have hne : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; norm_num at hw
      refine ⟨Complex.exp (((Complex.arg w) / 2 : ℝ) * Complex.I),
        Complex.norm_exp_ofReal_mul_I _, ?_⟩
      rw [← Complex.exp_nat_mul]
      have harg : (2 : ℕ) * ((((Complex.arg w) / 2 : ℝ) : ℂ) * Complex.I) =
          (Complex.arg w : ℂ) * Complex.I := by push_cast; ring
      rw [harg]
      have hpol := Complex.norm_mul_exp_arg_mul_I w
      rw [hw, Complex.ofReal_one, one_mul] at hpol
      exact hpol
  · -- (2) Hom(Z^d, Z/2) ~= (Fin d -> ZMod 2), card = 2^d
    intro d
    let e : ((Fin d → ℤ) →+ ZMod 2) ≃ (Fin d → ZMod 2) := {
      toFun := fun φ i => φ (Pi.single i 1)
      invFun := fun v => {
        toFun := fun x => ∑ i : Fin d, (x i : ZMod 2) * v i
        map_zero' := by simp
        map_add' := fun x y => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Int.cast_add]; ring
      }
      left_inv := fun φ => by
        apply AddMonoidHom.ext
        intro x
        have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℤ) := funext fun j => by
          simp [Finset.sum_apply, Pi.single_apply]
        change (∑ i : Fin d, (x i : ZMod 2) * φ (Pi.single i 1)) = φ x
        conv_rhs => rw [hx]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_zsmul, zsmul_eq_mul]
      right_inv := fun v => funext fun i => by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · simp [Pi.single_eq_same]
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    }
    refine ⟨⟨e⟩, ?_⟩
    simp [Fintype.card_pi, ZMod.card]
  · -- (3) S^1 holonomy sign: +1 iff k in Z, -1 iff k in Z + 1/2
    intro k
    have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    constructor
    · rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring, Complex.exp_eq_one_iff]
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m, by have : (k : ℂ) = (m : ℂ) := mul_right_cancel₀ hne hm; exact_mod_cast this⟩
      · rintro ⟨m, rfl⟩; exact ⟨m, by push_cast; rfl⟩
    · have hexp_pi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
      have hshift : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = -1 ↔
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k - 1 / 2 : ℝ) : ℂ)) = 1 := by
        have hfac : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k - 1 / 2 : ℝ) : ℂ)) * (-1) := by
          rw [← hexp_pi, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [hfac]
        exact ⟨fun h => by linear_combination -h, fun h => by rw [h, one_mul]⟩
      rw [hshift, show 2 * (Real.pi : ℂ) * Complex.I * ((k - 1 / 2 : ℝ) : ℂ) =
          ((k - 1 / 2 : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
          Complex.exp_eq_one_iff]
      constructor
      · rintro ⟨m, hm⟩
        have hc : ((k - 1 / 2 : ℝ) : ℂ) = (m : ℂ) := mul_right_cancel₀ hne hm
        have hr : k - 1 / 2 = (m : ℝ) := by exact_mod_cast hc
        exact ⟨m, by linarith⟩
      · rintro ⟨m, rfl⟩
        exact ⟨m, by push_cast; ring⟩
  · -- (4) Z/2 torsor structure
    intro d a b
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    refine ⟨funext fun i => h2 (a i), ?_, ?_⟩
    · intro h; funext i
      have hi : a i + b i = 0 := congr_fun h i
      have : a i + b i = a i + a i := by rw [hi, h2 (a i)]
      exact (add_left_cancel this).symm
    · rintro rfl; exact funext fun i => h2 (a i)
