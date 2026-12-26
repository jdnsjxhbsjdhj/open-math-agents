import OMAStatements.S_mo_222297

open OMA.S_mo_222297

private theorem inverse_two (h : Matrix (Fin 2) (Fin 2) ℝ) (hd : h.det ≠ 0) :
    h⁻¹ = h.det⁻¹ • !![h 1 1, -h 0 1; -h 1 0, h 0 0] := by
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hd
  let m : Matrix (Fin 2) (Fin 2) ℝ :=
    h.det⁻¹ • !![h 1 1, -h 0 1; -h 1 0, h 0 0]
  have hm : m * h = 1 := by
    have hd' := hd
    rw [Matrix.det_fin_two] at hd'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [m, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;>
      field_simp <;> ring
  change h⁻¹ = m
  calc
    h⁻¹ = (m * h) * h⁻¹ := by rw [hm, one_mul]
    _ = m := by rw [mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]

private theorem density_sum {n : ℕ} (h : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : Fin n → ℝ) :
    polyakov2D h u v = ∑ k, Real.sqrt |h.det| *
      (h⁻¹ 0 0 * u k ^ 2 + (h⁻¹ 0 1 + h⁻¹ 1 0) * (u k * v k) +
        h⁻¹ 1 1 * v k ^ 2) := by
  simp only [polyakov2D, mul_add, Finset.sum_add_distrib, Finset.mul_sum]

private theorem sum_zero {n : ℕ} (u v : Fin n → ℝ) :
    (∑ k : Fin n, (u k ^ 2 + v k ^ 2)) = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro hz
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => add_nonneg (sq_nonneg (u k)) (sq_nonneg (v k)))).mp hz
    constructor
    · funext k
      have hk := hh k (Finset.mem_univ k)
      change u k = 0
      nlinarith [sq_nonneg (v k)]
    · funext k
      have hk := hh k (Finset.mem_univ k)
      change v k = 0
      nlinarith [sq_nonneg (u k)]
  · rintro ⟨rfl, rfl⟩
    simp

theorem OMA.solution : type_of% @OMA.S_mo_222297.main := by
  have weyl : ∀ (h : Matrix (Fin 2) (Fin 2) ℝ) (l : ℝ),
      IsUnit h.det → 0 < l →
      Real.sqrt |(l • h).det| • (l • h)⁻¹ = Real.sqrt |h.det| • h⁻¹ := by
    intro h l hu hl
    have hd := isUnit_iff_ne_zero.mp hu
    have hs : (l • h).det = l ^ 2 * h.det := by
      simp only [Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul]
      ring
    have hs0 : (l • h).det ≠ 0 := by
      rw [hs]
      exact mul_ne_zero (pow_ne_zero _ hl.ne') hd
    have hr : Real.sqrt |(l • h).det| = l * Real.sqrt |h.det| := by
      rw [hs, abs_mul, abs_of_nonneg (sq_nonneg l), Real.sqrt_mul (sq_nonneg l),
        Real.sqrt_sq hl.le]
    rw [hr, inverse_two _ hs0, inverse_two _ hd, hs]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, smul_eq_mul] <;> field_simp <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n h u v l hu hl
    have hw := weyl h l hu hl
    refine ⟨hw, ?_⟩
    rw [density_sum, density_sum]
    apply Finset.sum_congr rfl
    intro k _
    have H i j := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m i j) hw
    simp only [Matrix.smul_apply, smul_eq_mul] at H
    linear_combination (u k ^ 2) * H 0 0 + (u k * v k) * H 0 1 +
      (u k * v k) * H 1 0 + (v k ^ 2) * H 1 1
  · intro l hl hn he
    have hexp : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow] at he
    apply hn
    nlinarith [Real.sq_sqrt hl.le]
  · intro n c u v hc
    have hw : Real.sqrt |(c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det| •
        (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = 1 :=
      (weyl 1 c (by simp) hc).trans (by simp)
    have he : polyakov2D (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) u v =
        ∑ k : Fin n, (u k ^ 2 + v k ^ 2) := by
      rw [density_sum]
      apply Finset.sum_congr rfl
      intro k _
      have H i j := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m i j) hw
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at H
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h00 := H 0 0
      have h11 := H 1 1
      have h01e := H 0 1
      have h10e := H 1 0
      simp only [if_pos rfl, if_true] at h00 h11
      simp only [if_neg h01] at h01e
      simp only [if_neg h01.symm] at h10e
      linear_combination (u k ^ 2) * h00 + (u k * v k) * h01e +
        (u k * v k) * h10e + (v k ^ 2) * h11
    have he' := he
    rw [Finset.sum_add_distrib] at he'
    refine ⟨he', ?_⟩
    rw [he]
    exact ⟨Finset.sum_nonneg (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _)),
      sum_zero u v⟩
  · intro n u v
    let A := ∑ k, u k ^ 2
    let B := ∑ k, v k ^ 2
    let C := ∑ k, u k * v k
    change 0 ≤ A * B - C ^ 2 ∧ 2 * Real.sqrt (A * B - C ^ 2) ≤ A + B ∧
      (2 * Real.sqrt (A * B - C ^ 2) = A + B ↔ A = B ∧ C = 0)
    have ha : 0 ≤ A := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hb : 0 ≤ B := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hg : 0 ≤ A * B - C ^ 2 := by
      have hcs : C ^ 2 ≤ A * B := by
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      linarith
    have hs := Real.sq_sqrt hg
    have hp := Real.sqrt_nonneg (A * B - C ^ 2)
    refine ⟨hg, ?_, ?_⟩
    · by_contra! hn
      nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < 2 * Real.sqrt (A * B - C ^ 2) + (A + B) by linarith),
        sq_nonneg (A - B), sq_nonneg C]
    · constructor
      · intro he
        have hh := congrArg (fun x : ℝ => x ^ 2) he
        constructor <;> nlinarith [sq_nonneg (A - B), sq_nonneg C]
      · rintro ⟨he, hz⟩
        rw [← he, hz] at hs hp ⊢
        nlinarith
  · intro n h u v hsym ha hd
    let q (k : Fin n) := (h 0 0 * v k - h 0 1 * u k) ^ 2 + h.det * u k ^ 2
    have hq k : 0 ≤ q k := add_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _))
    have hfac : 0 < Real.sqrt |h.det| / (h.det * h 0 0) :=
      div_pos (Real.sqrt_pos.2 (abs_pos.2 hd.ne')) (mul_pos hd ha)
    have he : polyakov2D h u v = (Real.sqrt |h.det| / (h.det * h 0 0)) * ∑ k, q k := by
      rw [density_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [inverse_two h hd.ne']
      change Real.sqrt |h.det| *
        (h.det⁻¹ * h 1 1 * u k ^ 2 + (h.det⁻¹ * (-h 0 1) + h.det⁻¹ * (-h 1 0)) *
          (u k * v k) + h.det⁻¹ * h 0 0 * v k ^ 2) =
        (Real.sqrt |h.det| / (h.det * h 0 0)) * q k
      dsimp [q]
      field_simp
      rw [Matrix.det_fin_two, ← hsym]
      ring
    rw [he]
    refine ⟨mul_nonneg hfac.le (Finset.sum_nonneg (fun k _ => hq k)), ?_⟩
    constructor
    · intro hz
      have hz' := (mul_eq_zero.mp hz).resolve_left hfac.ne'
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hq k)).mp hz'
      have hu (k : Fin n) : u k = 0 := by
        have hk := hh k (Finset.mem_univ k)
        dsimp [q] at hk
        by_contra hn
        linarith [sq_nonneg (h 0 0 * v k - h 0 1 * u k), mul_pos hd (sq_pos_of_ne_zero hn)]
      refine ⟨funext hu, funext fun k => ?_⟩
      have hk := hh k (Finset.mem_univ k)
      simpa [q, hu k, ha.ne'] using hk
    · rintro ⟨rfl, rfl⟩
      simp [q]
