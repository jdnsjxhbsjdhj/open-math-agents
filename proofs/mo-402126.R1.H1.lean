import OMAReductions.R_mo_402126_R1
import Mathlib

-- Credit: @bigdegenenergy.

open OMA.S_mo_402126 (Plane outwardDirection starVelocity starPosition guardianPosition canReunite)
open MeasureTheory
open scoped Interval

private theorem direction_zero : outwardDirection (0 : Fin 2) = (1, 0) := by
  norm_num [outwardDirection]

private theorem direction_one : outwardDirection (1 : Fin 2) = (-1, 0) := by
  have h : (2 * Real.pi * ((1 : Fin 2).val : ℝ) / ((2 : ℕ) : ℝ)) = Real.pi := by
    rw [show (1 : Fin 2).val = 1 from rfl]
    norm_num <;> ring
  unfold outwardDirection
  change (Real.cos _, Real.sin _) = _
  rw [h, Real.cos_pi, Real.sin_pi]

private theorem speed_necessary {g : ℝ} (hr : canReunite 2 g) : 1 < g := by
  obtain ⟨hg, T, v, c, hT, _, hint, hspeed, _, P, hP⟩ := hr
  let f : Fin 2 → ℝ → ℝ := fun i t => (starVelocity v c i t).1
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hi (i : Fin 2) : IntervalIntegrable (f i) volume 0 T :=
    ⟨L.integrable_comp (hint i).1, L.integrable_comp (hint i).2⟩
  have hproj (i : Fin 2) :
      (∫ t in (0 : ℝ)..T, f i t) = (∫ t in (0 : ℝ)..T, starVelocity v c i t).1 :=
    L.intervalIntegral_comp_comm (hint i)
  have hmeet : 1 + (∫ t in (0 : ℝ)..T, f 0 t) = -1 + (∫ t in (0 : ℝ)..T, f 1 t) := by
    have he := congrArg Prod.fst ((hP 0).trans (hP 1).symm)
    simpa only [starPosition, Prod.fst_add, direction_zero, direction_one, hproj] using he
  have hsep : (fun _ : ℝ => 1 - g) ≤ᵐ[volume.restrict (Set.Icc 0 T)]
      (fun t => f 0 t - f 1 t) := by
    filter_upwards [hspeed] with t ht
    change 1 - g ≤ f 0 t - f 1 t
    have hv : -(g : ℝ) ≤ (v t).1 ∧ (v t).1 ≤ g :=
      abs_le_of_sq_le_sq' (by linarith [sq_nonneg (v t).2]) hg
    by_cases h0 : c t = some 0
    · have h01 : some (0 : Fin 2) ≠ some 1 := by decide
      simp only [f, starVelocity, h0, h01, if_true, if_false, direction_one]
      linarith [hv.1]
    · by_cases h1 : c t = some 1
      · have h10 : some (1 : Fin 2) ≠ some 0 := by decide
        simp only [f, starVelocity, h1, h10, if_true, if_false, direction_zero]
        linarith [hv.2]
      · simp only [f, starVelocity, h0, h1, if_false, direction_zero, direction_one]
        linarith
  have hmono := intervalIntegral.integral_mono_ae_restrict hT.le
    (f := fun _ : ℝ => 1 - g) (g := fun t => f 0 t - f 1 t)
    intervalIntegrable_const ((hi 0).sub (hi 1)) hsep
  rw [intervalIntegral.integral_const, intervalIntegral.integral_sub (hi 0) (hi 1),
    sub_zero, smul_eq_mul] at hmono
  by_contra! hle
  linarith [mul_nonneg hT.le (sub_nonneg.mpr hle)]

private theorem constant_segment {u v : ℝ} (huv : u ≤ v) {f : ℝ → Plane} {p : Plane}
    (h : Set.EqOn (fun _ => p) f (Set.Ioc u v)) :
    IntervalIntegrable f volume u v ∧ (∫ t in u..v, f t) = (v - u) • p := by
  have he : (fun _ : ℝ => p) =ᵐ[volume.restrict (Set.uIoc u v)] f := by
    rw [Set.uIoc_of_le huv]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall h)
  exact ⟨intervalIntegrable_const.congr_ae he,
    (intervalIntegral.integral_congr_ae_restrict he.symm).trans
      (intervalIntegral.integral_const p)⟩

private theorem switched_segment {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) (p q : Plane) :
    let f := fun s : ℝ => if s ≤ a then p else q
    IntervalIntegrable f volume 0 t ∧ (∫ s in (0 : ℝ)..t, f s) = a • p + (t - a) • q := by
  intro f
  have h₁ : Set.EqOn (fun _ => p) f (Set.Ioc 0 a) := by
    intro s hs
    exact (if_pos hs.2).symm
  have h₂ : Set.EqOn (fun _ => q) f (Set.Ioc a t) := by
    intro s hs
    exact (if_neg (not_le.mpr hs.1)).symm
  obtain ⟨hi, he⟩ := constant_segment ha h₁
  obtain ⟨hi', he'⟩ := constant_segment ht h₂
  refine ⟨hi.trans hi', ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hi', he, he', sub_zero]

private theorem speed_sufficient {g : ℝ} (hg : 1 < g) : canReunite 2 g := by
  let a : ℝ := 1 / (g - 1)
  let b : ℝ := 2 * (1 + a) / (g - 1)
  let T := a + b
  have hden : 0 < g - 1 := sub_pos.mpr hg
  have ha : 0 < a := div_pos zero_lt_one hden
  have hb : 0 < b := div_pos (by linarith) hden
  have haT : a ≤ T := le_add_of_nonneg_right hb.le
  have hT : 0 < T := ha.trans_le haT
  have hamul : a * (g - 1) = 1 := div_mul_cancel₀ _ hden.ne'
  have hbmul : b * (g - 1) = 2 * (1 + a) := div_mul_cancel₀ _ hden.ne'
  have hcatch : a * g = 1 + a := by linarith
  let v : ℝ → Plane := fun s => if s ≤ a then (g, 0) else (-g, 0)
  let c : ℝ → Option (Fin 2) := fun s => if s ≤ a then none else some 0
  have hv {t : ℝ} (ht : a ≤ t) := switched_segment ha.le ht (g, 0) (-g, 0)
  have hvel₀ : starVelocity v c 0 = fun s => if s ≤ a then (1, 0) else (-g, 0) := by
    funext s
    by_cases hs : s ≤ a <;> simp [starVelocity, v, c, hs, direction_zero]
  have hvel₁ : starVelocity v c 1 = fun _ => (-1, 0) := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    funext s
    by_cases hs : s ≤ a <;> simp [starVelocity, v, c, hs, direction_one, hne]
  have hzero {t : ℝ} (ht : a ≤ t) := switched_segment ha.le ht (1, 0) (-g, 0)
  have hsame {t : ℝ} (ht : a ≤ t) : starPosition v c 0 t = guardianPosition v t := by
    rw [starPosition, guardianPosition, direction_zero, hvel₀, (hzero ht).2, (hv ht).2]
    apply Prod.ext
    · change 1 + (a * 1 + (t - a) * -g) = a * g + (t - a) * -g
      linarith
    · change (0 : ℝ) + (a * 0 + (t - a) * 0) = a * 0 + (t - a) * 0
      simp
  refine ⟨(by linarith), T, v, c, hT, (hv haT).1, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, hvel₀]
      exact (hzero haT).1
    · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, hvel₁]
      exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun s => by by_cases hs : s ≤ a <;> simp [v, hs])
  · intro t _ i hc
    by_cases ht : t ≤ a
    · simp [c, ht] at hc
    · have hi : i = 0 := by simpa [c, ht, eq_comm] using hc
      subst i
      exact hsame (le_of_not_ge ht)
  · refine ⟨(-1 - T, 0), ?_⟩
    have hwest : starPosition v c 1 T = (-1 - T, 0) := by
      rw [starPosition, hvel₁, direction_one, intervalIntegral.integral_const, sub_zero]
      apply Prod.ext
      · change -1 + T * -1 = -1 - T
        ring
      · change (0 : ℝ) + T * 0 = 0
        simp
    have heast : starPosition v c 0 T = (-1 - T, 0) := by
      rw [hsame haT, guardianPosition, (hv haT).2]
      apply Prod.ext
      · change a * g + (a + b - a) * -g = -1 - (a + b)
        linarith
      · change a * (0 : ℝ) + (T - a) * 0 = 0
        simp
    intro i
    fin_cases i
    · exact heast
    · exact hwest

theorem OMA.solution : OMA.R_mo_402126_R1.H1 := by
  intro g
  exact ⟨speed_necessary, speed_sufficient⟩
