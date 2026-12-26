import OMAStatements.S_mo_448966

open OMA.S_mo_448966
open scoped BigOperators

private def fromFive (v : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![v 0, v 1, v 2; v 1, v 3, v 4; v 2, v 4, -v 0 - v 3]

theorem OMA.solution : type_of% @OMA.S_mo_448966.main := by
  refine ⟨⟨{ toFun := fun k => ![k.val 0 0, k.val 0 1, k.val 0 2, k.val 1 1, k.val 1 2]
             invFun := fun v => ⟨fromFive v, ?_, ?_⟩
             left_inv := ?_
             right_inv := ?_ }⟩, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp [Matrix.trace, Fin.sum_univ_three, fromFive] <;> ring
  · intro k
    apply Subtype.ext
    have hs (i j : Fin 3) : k.val j i = k.val i j :=
      congrArg (fun m : Matrix (Fin 3) (Fin 3) ℝ => m i j) k.property.1
    have ht := k.property.2
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at ht
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fromFive, hs 0 1, hs 0 2, hs 1 2] <;> linarith
  · intro v
    funext i
    fin_cases i <;> rfl
  · intro k
    have h i : 0 ≤ ∑ j : Fin 3, (k i j)^2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    refine ⟨Finset.sum_nonneg fun i _ => h i, ?_⟩
    constructor
    · intro hz
      ext i j
      have hi : (∑ l : Fin 3, (k i l)^2) ≤ ∑ a : Fin 3, ∑ l : Fin 3, (k a l)^2 :=
        Finset.single_le_sum (fun a _ => h a) (Finset.mem_univ i)
      have hj : (k i j)^2 ≤ ∑ l : Fin 3, (k i l)^2 :=
        Finset.single_le_sum (fun l _ => sq_nonneg (k i l)) (Finset.mem_univ j)
      simp only [Matrix.zero_apply]
      nlinarith [sq_nonneg (k i j)]
    · rintro rfl
      simp
  · intro φ u t hn hp _ hu
    rw [deriv_fun_mul (c := fun s => (φ s)⁻¹) (hp.inv hn) hu, deriv_fun_inv'' hp hn, div_eq_mul_inv, ← inv_pow]
    ring
  · intro φ ddtk deltak hessDot f hd hl he
    have ht := congrArg Matrix.trace he
    simpa [Matrix.trace_add, Matrix.trace_smul, hd, hl, smul_eq_mul] using ht.symm
  · intro a b φ c hab hn hd x hx
    have hc : ConvexOn ℝ (Set.Icc a b) φ := by
      apply convexOn_of_deriv2_nonneg (convex_Icc a b)
      · exact fun y hy => (hd y hy).1.continuousAt.continuousWithinAt
      · exact fun y hy => (hd y (interior_subset hy)).1.differentiableWithinAt
      · exact fun y hy => (hd y (interior_subset hy)).2.1.differentiableWithinAt
      · intro y hy
        have hm := interior_subset hy
        change 0 ≤ deriv (deriv φ) y
        rw [(hd y hm).2.2]
        exact mul_nonneg (hn y hm).1 (hn y hm).2
    rcases eq_or_lt_of_le hab with rfl | hab
    · have he : x = a := le_antisymm hx.2 hx.1
      subst x
      simp
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hp : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hpos.le
    have hq : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
    have hs : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
      field_simp [hpos.ne'] <;> ring
    have he : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by
      field_simp [hpos.ne'] <;> ring
    have hv := hc.2 (show a ∈ Set.Icc a b from ⟨le_rfl, hab.le⟩)
      (show b ∈ Set.Icc a b from ⟨hab.le, le_rfl⟩) hp hq hs
    simp only [smul_eq_mul, he] at hv
    calc
      φ x ≤ _ := hv
      _ ≤ (b - x) / (b - a) * max (φ a) (φ b) +
          (x - a) / (b - a) * max (φ a) (φ b) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hq)
      _ = _ := by rw [← add_mul, hs, one_mul]
