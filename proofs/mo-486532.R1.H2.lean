import OMAReductions.R_mo_486532_R1

-- Credit: @longvvy

open OMA.S_mo_486532

private lemma dense_pos_gauge {n : ℕ} (K : StarBody n) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hadm : Admissible K A) :
    Dense {x : Fin n → ℝ | 0 < K.gauge x} := by
  rcases hadm with ⟨hAdet, hAavoid⟩
  rw [dense_iff_inter_open]
  intro U hUopen hUne
  by_contra hEmpty
  have hzero : ∀ x ∈ U, K.gauge x = 0 := by
    intro x hx
    have hnot : ¬ (0 < K.gauge x) := by
      intro hpos
      exact hEmpty ⟨x, hx, hpos⟩
    exact le_antisymm (not_lt.mp hnot) (K.nonnegative x)
  obtain ⟨x₀, hx₀⟩ := hUne
  let w₀ : Fin n → ℝ := A⁻¹.mulVec x₀
  have hAw₀ : A.mulVec w₀ = x₀ := by
    dsimp [w₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet),
      Matrix.one_mulVec]
  have hcontA : Continuous (fun w : Fin n → ℝ => A.mulVec w) :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional
  let V : Set (Fin n → ℝ) := (fun w => A.mulVec w) ⁻¹' U
  have hVopen : IsOpen V := hUopen.preimage hcontA
  have hw₀V : w₀ ∈ V := by
    change A.mulVec w₀ ∈ U
    rwa [hAw₀]
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hVopen w₀ hw₀V
  let t : ℝ := 3 / δ
  have ht_pos : 0 < t := div_pos (by norm_num) hδpos
  let i₀ : Fin n := ⟨0, hn⟩
  let z : Fin n → ℤ := fun i =>
    if i = i₀ then
      if ⌊t * w₀ i⌋ = 0 then 1 else ⌊t * w₀ i⌋
    else ⌊t * w₀ i⌋
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hzi₀ : z i₀ = 0 := congrFun hz0 i₀
    dsimp [z] at hzi₀
    split_ifs at hzi₀ with hfl
    · omega
    · exact hfl hzi₀
  have hdist_le : ∀ i : Fin n, |(z i : ℝ) - t * w₀ i| ≤ 1 := by
    intro i
    dsimp [z]
    split_ifs with hi hfl
    · have h0 : (0 : ℝ) ≤ t * w₀ i := by
        have := Int.floor_le (t * w₀ i)
        rw [hfl] at this
        simpa using this
      have h1 : t * w₀ i < 1 := by
        have := Int.lt_floor_add_one (t * w₀ i)
        rw [hfl] at this
        simpa using this
      push_cast
      rw [abs_le]
      constructor <;> linarith
    · have hle := Int.floor_le (t * w₀ i)
      have hlt := Int.lt_floor_add_one (t * w₀ i)
      push_cast
      rw [abs_le]
      constructor <;> linarith
    · have hle := Int.floor_le (t * w₀ i)
      have hlt := Int.lt_floor_add_one (t * w₀ i)
      push_cast
      rw [abs_le]
      constructor <;> linarith
  let v : Fin n → ℝ := t⁻¹ • (fun i => (z i : ℝ))
  have hv_ball : v ∈ Metric.ball w₀ δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδpos]
    intro i
    rw [Real.dist_eq]
    have hvi : v i - w₀ i = t⁻¹ * ((z i : ℝ) - t * w₀ i) := by
      simp only [v, Pi.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt ht_pos]
    rw [hvi, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
    calc
      t⁻¹ * |(z i : ℝ) - t * w₀ i| ≤ t⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (hdist_le i) (le_of_lt (inv_pos.mpr ht_pos))
      _ = δ / 3 := by
        dsimp [t]
        field_simp [ne_of_gt hδpos]
      _ < δ := by linarith
  have hAvU : A.mulVec v ∈ U := hball hv_ball
  let W : Set (Fin n → ℝ) := (fun y : Fin n → ℝ => t⁻¹ • y) ⁻¹' U
  have hWopen : IsOpen W := hUopen.preimage (continuous_const_smul t⁻¹)
  have hWsub : W ⊆ K.points := by
    intro y hy
    change K.gauge y ≤ 1
    have hgy : K.gauge (t⁻¹ • y) = 0 := hzero (t⁻¹ • y) hy
    have hy_eq : y = t • (t⁻¹ • y) := by
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul]
    rw [hy_eq, K.homogeneous, hgy, mul_zero]
    norm_num
  have hWint : W ⊆ interior K.points := interior_maximal hWsub hWopen
  have hAzW : A.mulVec (fun i => (z i : ℝ)) ∈ W := by
    change t⁻¹ • A.mulVec (fun i => (z i : ℝ)) ∈ U
    rw [← Matrix.mulVec_smul]
    exact hAvU
  exact hAavoid z hz_ne (hWint hAzW)

theorem OMA.solution : OMA.R_mo_486532_R1.H2 := by
  intro n K hn ⟨A, hadm⟩
  exact dense_pos_gauge K hn A hadm
