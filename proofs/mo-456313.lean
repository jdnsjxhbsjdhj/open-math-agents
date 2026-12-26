import OMAStatements.S_mo_456313

/-!
# Branching from SO(3) to SO(2) through the orbit method: projections of coadjoint orbits

Source: https://mathoverflow.net/questions/456313
Credit: @Kay0k1

Every point of the orbit is the skew-symmetric matrix whose axial vector is a times the third
column of the rotation, so the restriction to so(2) is a times an entry of a unit vector.
Surjectivity onto the interval and the description of the fibres use explicit rotations about
the first and third coordinate axes.
-/

open OMA.S_mo_456313

open scoped Matrix

/-- The skew-symmetric matrix with axial vector (x, y, z). -/
private def cr (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, -z, y; z, 0, -x; -y, x, 0]

/-- Rotation about the first axis. -/
private def rotx (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, c, -s; 0, s, c]

/-- Rotation about the third axis. -/
private def rotz (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![c, -s, 0; s, c, 0; 0, 0, 1]

private lemma so3_facts {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    g * gᵀ = 1 ∧ gᵀ * g = 1 ∧ g.det = 1 := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hg
  have h1 := Matrix.mem_unitaryGroup_iff.mp hu
  have h2 := Matrix.mem_unitaryGroup_iff'.mp hu
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
  exact ⟨h1, h2, hd⟩

private lemma mem_so3 {g : Matrix (Fin 3) (Fin 3) ℝ} (h : g * gᵀ = 1) (hd : g.det = 1) :
    g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, hd⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h

/-- For a rotation, the 2 by 2 minors of the first two columns are the entries of the third. -/
private lemma so3_cof {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    g 1 0 * g 2 1 - g 1 1 * g 2 0 = g 0 2 ∧
    -(g 0 0 * g 2 1) + g 0 1 * g 2 0 = g 1 2 ∧
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = g 2 2 := by
  obtain ⟨h1, -, hd⟩ := so3_facts hg
  have hadj : g.adjugate = gᵀ := by
    calc g.adjugate = g.adjugate * (g * gᵀ) := by rw [h1, mul_one]
      _ = (g.adjugate * g) * gᵀ := by rw [Matrix.mul_assoc]
      _ = gᵀ := by rw [Matrix.adjugate_mul, hd, one_smul, one_mul]
  rw [Matrix.adjugate_fin_three] at hadj
  have e0 := congrFun (congrFun hadj 2) 0
  have e1 := congrFun (congrFun hadj 2) 1
  have e2 := congrFun (congrFun hadj 2) 2
  simp at e0 e1 e2
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma so3_col {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    g 0 2 ^ 2 + g 1 2 ^ 2 + g 2 2 ^ 2 = 1 := by
  obtain ⟨-, h2, -⟩ := so3_facts hg
  have e := congrFun (congrFun h2 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at e
  nlinarith [e]

private lemma orbit_form {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (a : ℝ) :
    g * (a • J3) * gᵀ = cr (a * g 0 2) (a * g 1 2) (a * g 2 2) := by
  obtain ⟨c0, c1, c2⟩ := so3_cof hg
  have m0 : a * (g 1 0 * g 2 1 - g 1 1 * g 2 0) = a * g 0 2 := by rw [c0]
  have m1 : a * (-(g 0 0 * g 2 1) + g 0 1 * g 2 0) = a * g 1 2 := by rw [c1]
  have m2 : a * (g 0 0 * g 1 1 - g 0 1 * g 1 0) = a * g 2 2 := by rw [c2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cr, J3, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith [m0, m1, m2]

private lemma res_cr (x y z : ℝ) : resSO2 (cr x y z) = z := by
  simp [resSO2, pairing, cr, J3, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
    <;> ring

private lemma pair_cr (x y z : ℝ) : pairing (cr x y z) (cr x y z) = x ^ 2 + y ^ 2 + z ^ 2 := by
  simp [pairing, cr, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
    <;> ring

private lemma cr_skew (x y z : ℝ) : (cr x y z)ᵀ = -cr x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cr]

private lemma skew_form {X : Matrix (Fin 3) (Fin 3) ℝ} (h : Xᵀ = -X) :
    X = cr (X 2 1) (X 0 2) (X 1 0) := by
  have e : ∀ i j, X j i = -X i j := fun i j => by
    have := congrFun (congrFun h i) j
    simpa using this
  have d0 : X 0 0 = 0 := by linarith [e 0 0]
  have d1 : X 1 1 = 0 := by linarith [e 1 1]
  have d2 : X 2 2 = 0 := by linarith [e 2 2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cr] <;>
    linarith [d0, d1, d2, e 0 1, e 0 2, e 1 2, e 1 0, e 2 0, e 2 1]

private lemma res_orbit {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (a : ℝ) :
    resSO2 (g * (a • J3) * gᵀ) = a * g 2 2 := by
  rw [orbit_form hg, res_cr]

private lemma rotx_mem {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    rotx c s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  apply mem_so3
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotx, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith [h]
  · rw [Matrix.det_fin_three]
    simp [rotx] <;> nlinarith [h]

private lemma rotz_mem {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    rotz c s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  apply mem_so3
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotz, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith [h]
  · rw [Matrix.det_fin_three]
    simp [rotz] <;> nlinarith [h]

private lemma rotz_conj {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (x y z : ℝ) :
    rotz c s * cr x y z * (rotz c s)ᵀ = cr (c * x - s * y) (s * x + c * y) z := by
  have hz : z * (c ^ 2 + s ^ 2) = z := by rw [h, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotz, cr, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith [hz]

private lemma emb_rot (c s : ℝ) : embSO2 !![c, -s; s, c] = rotz c s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embSO2, rotz]

private lemma rot2_mem {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    !![c, -s; s, c] ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  refine Matrix.of_mem_specialOrthogonalGroup_fin_two_iff.mpr ⟨rfl, rfl, ?_⟩
  rw [neg_sq]
  exact h

private lemma sq_sum_zero {u v : ℝ} (h : u ^ 2 + v ^ 2 = 0) : u = 0 ∧ v = 0 := by
  have hu : u ^ 2 = 0 := by linarith [sq_nonneg u, sq_nonneg v]
  have hv : v ^ 2 = 0 := by linarith [sq_nonneg u, sq_nonneg v]
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp hu, (pow_eq_zero_iff two_ne_zero).mp hv⟩

/-- Two plane vectors of the same length differ by a rotation. -/
private lemma rot2 {x y x' y' : ℝ} (h : x' ^ 2 + y' ^ 2 = x ^ 2 + y ^ 2) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c * x - s * y = x' ∧ s * x + c * y = y' := by
  by_cases hr : x ^ 2 + y ^ 2 = 0
  · obtain ⟨hx, hy⟩ := sq_sum_zero hr
    obtain ⟨hx', hy'⟩ := sq_sum_zero (h.trans hr)
    refine ⟨1, 0, by norm_num, ?_, ?_⟩
    · rw [hx, hy, hx']; ring
    · rw [hx, hy, hy']; ring
  · refine ⟨(x * x' + y * y') / (x ^ 2 + y ^ 2), (x * y' - y * x') / (x ^ 2 + y ^ 2), ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hr)]
      linear_combination (x ^ 2 + y ^ 2) * h
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hr]
      ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hr]
      ring

private lemma image_orbit {a : ℝ} (ha : 0 ≤ a) : resSO2 '' coadjOrbit a = Set.Icc (-a) a := by
  ext t
  constructor
  · rintro ⟨X, ⟨g, hg, rfl⟩, rfl⟩
    rw [res_orbit hg]
    have hn := so3_col hg
    have hle : g 2 2 ≤ 1 := by
      nlinarith [sq_nonneg (g 0 2), sq_nonneg (g 1 2), sq_nonneg (g 2 2 - 1)]
    have hge : -1 ≤ g 2 2 := by
      nlinarith [sq_nonneg (g 0 2), sq_nonneg (g 1 2), sq_nonneg (g 2 2 + 1)]
    have h1 : 0 ≤ a * (1 - g 2 2) := mul_nonneg ha (by linarith)
    have h2 : 0 ≤ a * (g 2 2 + 1) := mul_nonneg ha (by linarith)
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  · intro ht
    obtain ⟨h1, h2⟩ := Set.mem_Icc.mp ht
    obtain ⟨c, hc, hc1⟩ : ∃ c : ℝ, a * c = t ∧ c ^ 2 ≤ 1 := by
      by_cases h0 : a = 0
      · refine ⟨0, ?_, by norm_num⟩
        rw [h0] at h1 h2 ⊢
        linarith
      · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
        refine ⟨t / a, mul_div_cancel₀ t h0, ?_⟩
        rw [div_pow, div_le_one (pow_pos hpos 2)]
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ a + t)]
    have hs : c ^ 2 + Real.sqrt (1 - c ^ 2) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by linarith)]
      ring
    refine ⟨rotx c (Real.sqrt (1 - c ^ 2)) * (a • J3) * (rotx c (Real.sqrt (1 - c ^ 2)))ᵀ,
      ⟨_, rotx_mem hs, rfl⟩, ?_⟩
    rw [res_orbit (rotx_mem hs)]
    have h22 : rotx c (Real.sqrt (1 - c ^ 2)) 2 2 = c := by simp [rotx]
    rw [h22, hc]

private lemma orbit_eq {a : ℝ} (ha : 0 ≤ a) :
    coadjOrbit a = {X | Xᵀ = -X ∧ pairing X X = a ^ 2} := by
  ext X
  constructor
  · rintro ⟨g, hg, rfl⟩
    have n := so3_col hg
    rw [orbit_form hg]
    refine ⟨cr_skew _ _ _, ?_⟩
    rw [pair_cr]
    linear_combination a ^ 2 * n
  · rintro ⟨hs, hp⟩
    obtain ⟨x, y, z, rfl⟩ : ∃ x y z, X = cr x y z := ⟨_, _, _, skew_form hs⟩
    rw [pair_cr] at hp
    have hz2 : z ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hz : z ∈ resSO2 '' coadjOrbit a := by
      rw [image_orbit ha]
      exact Set.mem_Icc.mpr (abs_le_of_sq_le_sq' hz2 ha)
    obtain ⟨X0, ⟨g, hg, rfl⟩, hres⟩ := hz
    rw [res_orbit hg] at hres
    have n := so3_col hg
    have hxy : x ^ 2 + y ^ 2 = (a * g 0 2) ^ 2 + (a * g 1 2) ^ 2 := by
      have e1 : (a * g 2 2) ^ 2 = z ^ 2 := by rw [hres]
      linear_combination hp - a ^ 2 * n + e1
    obtain ⟨c, s, hcs, hx, hy⟩ := rot2 hxy
    refine ⟨rotz c s * g, mul_mem (rotz_mem hcs) hg, ?_⟩
    have key : rotz c s * g * (a • J3) * (rotz c s * g)ᵀ =
        rotz c s * (g * (a • J3) * gᵀ) * (rotz c s)ᵀ := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [key, orbit_form hg, rotz_conj hcs, hx, hy, hres]

private lemma int_points (a : ℕ) (b : ℤ) :
    (b : ℝ) ∈ resSO2 '' coadjOrbit (a : ℝ) ↔ |b| ≤ (a : ℤ) := by
  rw [image_orbit (Nat.cast_nonneg a), Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma fibre {a : ℝ} {X Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X ∈ coadjOrbit a) (hY : Y ∈ coadjOrbit a) (hres : resSO2 X = resSO2 Y) :
    ∃ h ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, Y = embSO2 h * X * (embSO2 h)ᵀ := by
  obtain ⟨g, hg, rfl⟩ := hX
  obtain ⟨g', hg', rfl⟩ := hY
  rw [res_orbit hg, res_orbit hg'] at hres
  have n := so3_col hg
  have n' := so3_col hg'
  have hxy : (a * g' 0 2) ^ 2 + (a * g' 1 2) ^ 2 = (a * g 0 2) ^ 2 + (a * g 1 2) ^ 2 := by
    have e1 : (a * g 2 2) ^ 2 = (a * g' 2 2) ^ 2 := by rw [hres]
    linear_combination a ^ 2 * n' - a ^ 2 * n + e1
  obtain ⟨c, s, hcs, hx, hy⟩ := rot2 hxy
  refine ⟨!![c, -s; s, c], rot2_mem hcs, ?_⟩
  rw [emb_rot, orbit_form hg, orbit_form hg', rotz_conj hcs, hx, hy, hres]

theorem OMA.solution : type_of% @OMA.S_mo_456313.main := by
  refine ⟨fun a ha => orbit_eq ha, fun a ha => image_orbit ha, int_points, ?_⟩
  intro a X hX Y hY hres
  exact fibre hX hY hres
