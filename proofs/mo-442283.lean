import OMAStatements.S_mo_442283
import Mathlib

open OMA.S_mo_442283

theorem OMA.solution : type_of% @OMA.S_mo_442283.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Cone angle <= 2pi iff angle defect >= 0
    intro m θ; constructor <;> intro h <;> linarith
  · -- (2) Spherical triangle excess
    intro α β γ A hA hG; linarith
  · -- (3) Discrete Gauss-Bonnet on closed triangulated 2-manifold
    intro V E F cone h3F hsum
    have h2E : (3 : ℝ) * (F : ℝ) = 2 * (E : ℝ) := by exact_mod_cast h3F
    have hgb : (∑ v : Fin V, (2 * Real.pi - cone v)) =
        2 * Real.pi * ((V : ℝ) - (E : ℝ) + (F : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hsum]
      linear_combination -Real.pi * h2E
    have h2pi : 0 < 2 * Real.pi := by positivity
    refine ⟨hgb, ?_, ?_⟩
    · intro hle
      have hnn : 0 ≤ ∑ v : Fin V, (2 * Real.pi - cone v) :=
        Finset.sum_nonneg fun v _ => by linarith [hle v]
      rw [hgb] at hnn
      exact nonneg_of_mul_nonneg_right hnn h2pi
    · rintro hle ⟨v0, hv0⟩
      have hpos : 0 < ∑ v : Fin V, (2 * Real.pi - cone v) :=
        Finset.sum_pos' (fun v _ => by linarith [hle v])
          ⟨v0, Finset.mem_univ v0, by linarith⟩
      rw [hgb] at hpos
      exact pos_of_mul_pos_right hpos h2pi.le
  · -- (4) Regular tetrahedron dihedral angle: pi/3 < arccos(1/3) < 2pi/5
    have hpi : 0 < Real.pi := Real.pi_pos
    have hcos_lb : Real.cos (2 * Real.pi / 5) < 1 / 3 := by
      have hval : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
        have h := Real.cos_pi_div_five
        have h2 : Real.cos (2 * (Real.pi / 5)) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 :=
          Real.cos_two_mul (Real.pi / 5)
        rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, h2, h]
        have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        nlinarith
      rw [hval]
      have hs : Real.sqrt 5 < 7 / 3 := by
        rw [show (7 / 3 : ℝ) = Real.sqrt ((7 / 3 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hcos_ub : (1 / 3 : ℝ) < Real.cos (Real.pi / 3) := by
      rw [Real.cos_pi_div_three]; norm_num
    have hlb : Real.pi / 3 < Real.arccos (1 / 3) := by
      have h1 : Real.arccos (Real.cos (Real.pi / 3)) = Real.pi / 3 :=
        Real.arccos_cos (by linarith) (by linarith)
      rw [← h1]
      exact Real.arccos_lt_arccos (by linarith) hcos_ub (by norm_num)
    have hub : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
      have h1 : Real.arccos (Real.cos (2 * Real.pi / 5)) = 2 * Real.pi / 5 :=
        Real.arccos_cos (by linarith) (by linarith)
      rw [← h1]
      exact Real.arccos_lt_arccos (by
        have hnn : 0 ≤ Real.cos (2 * Real.pi / 5) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
        linarith) hcos_lb (by norm_num)
    exact ⟨hlb, hub, by linarith, by linarith⟩
