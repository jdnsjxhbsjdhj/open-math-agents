import OMAStatements.S_mo_124581

namespace OMA.S_mo_124581

open scoped MatrixGroups

-- 虚部均为偶数时，乘积的实部模 4 只取决于两个实部。
private lemma re_mul_mod {a b : GaussianInt} (ha : 2 ∣ a.im) (hb : 2 ∣ b.im)
    {x y : ℤ} (hx : a.re ≡ x [ZMOD 4]) (hy : b.re ≡ y [ZMOD 4]) :
    (a * b).re ≡ x * y [ZMOD 4] := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  rw [Zsqrtd.re_mul]
  refine Int.ModEq.trans (Int.add_modEq_left_iff.mpr ?_) (hx.mul hy)
  exact ⟨-m * n, by rw [hm, hn]; ring⟩

private def conditions (g : SL(2, GaussianInt)) : Prop :=
  (∀ i j, 2 ∣ (g i j).im) ∧ (g 0 0).re ≡ 1 [ZMOD 4] ∧
    (g 0 1).re ≡ 0 [ZMOD 4] ∧ (g 1 1).re ≡ 1 [ZMOD 4]

private def gamma : Subgroup SL(2, GaussianInt) where
  carrier := {g | conditions g}
  one_mem' := by
    change conditions 1
    simp [conditions, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, apply_ite]
  mul_mem' := by
    intro a b ha hb
    obtain ⟨ai, aa, ab, ad⟩ := (show conditions a from ha)
    obtain ⟨bi, ba, bb, bd⟩ := (show conditions b from hb)
    change conditions (a * b)
    simp only [conditions, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.im_mul]
    refine ⟨fun i j => ?_, ?_, ?_, ?_⟩
    · exact dvd_add
        (dvd_add (dvd_mul_of_dvd_right (bi 0 j) _) (dvd_mul_of_dvd_left (ai i 0) _))
        (dvd_add (dvd_mul_of_dvd_right (bi 1 j) _) (dvd_mul_of_dvd_left (ai i 1) _))
    · simpa using (re_mul_mod (ai 0 0) (bi 0 0) aa ba).add
        (re_mul_mod (ai 0 1) (bi 1 0) ab (Int.ModEq.refl _))
    · simpa using (re_mul_mod (ai 0 0) (bi 0 1) aa bb).add
        (re_mul_mod (ai 0 1) (bi 1 1) ab bd)
    · simpa using (re_mul_mod (ai 1 0) (bi 0 1) (Int.ModEq.refl _) bb).add
        (re_mul_mod (ai 1 1) (bi 1 1) ad bd)
  inv_mem' := by
    intro a ha
    obtain ⟨ai, aa, ab, ad⟩ := (show conditions a from ha)
    change conditions a⁻¹
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    refine ⟨?_, ad, ?_, aa⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [ai]
    · change (-(a 0 1)).re ≡ 0 [ZMOD 4]
      simpa using ab.neg

-- 包含模 4 的主同余子群，因此指数有限。
private lemma gamma_finite : gamma.FiniteIndex := by
  let f : ℤ × ℤ →+ GaussianInt :=
    { toFun := fun x => ⟨x.1, x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Module.Finite ℤ GaussianInt :=
    Module.Finite.of_surjective f.toIntLinearMap (fun z => ⟨(z.re, z.im), rfl⟩)
  let J : Ideal GaussianInt := Ideal.span {4}
  have hJ : J ≠ ⊥ := by simp [J]
  let : Finite (GaussianInt ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  let ρ : SL(2, GaussianInt) →* Matrix.SpecialLinearGroup (Fin 2) (GaussianInt ⧸ J) :=
    Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk J)
  apply Subgroup.finiteIndex_of_le (H := ρ.ker)
  intro g hg
  have he : ρ g = ρ 1 := (MonoidHom.mem_ker.mp hg).trans (map_one ρ).symm
  have h (i j : Fin 2) : (g i j).re ≡ ((1 : SL(2, GaussianInt)) i j).re [ZMOD 4] ∧
      2 ∣ (g i j).im := by
    have hd : (4 : GaussianInt) ∣ g i j - (1 : SL(2, GaussianInt)) i j := by
      apply Ideal.mem_span_singleton.mp
      apply (Ideal.Quotient.eq (I := J)).mp
      exact congrArg (fun A => A.val i j) he
    obtain ⟨w, hw⟩ := hd
    have hre := congrArg Zsqrtd.re hw
    have him := congrArg Zsqrtd.im hw
    have hzero : ((1 : SL(2, GaussianInt)) i j).im = 0 := by
      simp [Matrix.one_apply, apply_ite]
    simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat,
      Zsqrtd.im_ofNat, hzero] at hre him
    rw [Int.modEq_iff_dvd]
    omega
  change conditions g
  refine ⟨fun i j => (h i j).2, ?_, ?_, ?_⟩
  · simpa using (h 0 0).1
  · simpa using (h 0 1).1
  · simpa using (h 1 1).1

private lemma traces (t : GaussianInt) :
    (∃ g ∈ gamma, Matrix.trace g.val = t) ↔ t.re % 4 = 2 ∧ t.im % 2 = 0 := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨hi, ha, _, hd⟩ := (show conditions g from hg)
    rw [Matrix.trace_fin_two, Zsqrtd.re_add, Zsqrtd.im_add]
    exact ⟨ha.add hd, Int.modEq_zero_iff_dvd.mpr (dvd_add (hi 0 0) (hi 1 1))⟩
  · rintro ⟨hr, hi⟩
    let g : SL(2, GaussianInt) := ⟨!![t - 1, t - 2; 1, 1], by rw [Matrix.det_fin_two_of]; ring⟩
    refine ⟨g, ?_, ?_⟩
    · change conditions g
      refine ⟨?_, ?_, ?_, Int.ModEq.refl 1⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [g] <;> omega
      · change (t - 1).re ≡ 1 [ZMOD 4]
        simp only [Int.ModEq, Zsqrtd.re_sub, Zsqrtd.re_one]
        omega
      · change (t - 2).re ≡ 0 [ZMOD 4]
        simp only [Int.ModEq, Zsqrtd.re_sub, Zsqrtd.re_ofNat]
        omega
    · change Matrix.trace !![t - 1, t - 2; 1, 1] = t
      rw [Matrix.trace_fin_two_of, sub_add_cancel]

-- 由 g + g⁻¹ = tr(g) I 得到幂的每个矩阵元的递推式。
private lemma entry_step (g h : SL(2, GaussianInt)) (i j : Fin 2) :
    (h * g) i j + (h * g⁻¹) i j = h i j * Matrix.trace g.val := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.trace_fin_two]
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  fin_cases j <;> simp <;> ring

-- 迹的范数至少为 4 时，矩阵元的高斯范数沿幂次构成凸序列。
private lemma convex_norm (x y z t : GaussianInt) (h : x + z = y * t)
    (ht : 4 ≤ t.norm) : 2 * y.norm ≤ x.norm + z.norm := by
  have hp : (x + z).norm + (x - z).norm = 2 * (x.norm + z.norm) := by
    simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_sub, Zsqrtd.im_sub]
    ring
  rw [h, Zsqrtd.norm_mul] at hp
  linarith [mul_le_mul_of_nonneg_left ht (GaussianInt.norm_nonneg y),
    GaussianInt.norm_nonneg (x - z)]

private lemma periodic_entry (g : SL(2, GaussianInt)) (ht : 4 ≤ (Matrix.trace g.val).norm)
    {n : ℕ} (hn : 0 < n) (he : g ^ n = 1) (i j : Fin 2) :
    (g i j).norm ≤ ((1 : SL(2, GaussianInt)) i j).norm := by
  let f (k : ℕ) := ((g ^ k) i j).norm
  have hc (k : ℕ) : 2 * f (k + 1) ≤ f (k + 2) + f k := by
    have h := entry_step g (g ^ (k + 1)) i j
    rw [← pow_succ, pow_succ g k, mul_inv_cancel_right, ← pow_succ] at h
    exact convex_norm _ _ _ _ h ht
  by_contra! h
  have hinc (k : ℕ) : f 0 < f (k + 1) ∧ f k < f (k + 1) := by
    induction k with
    | zero => simpa [f] using h
    | succ k ih =>
      have step : f (k + 1) < f (k + 2) := by linarith only [hc k, ih.2]
      exact ⟨ih.1.trans step, step⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hbad := (hinc k).1
  change g ^ (k + 1) = 1 at he
  simp only [f, pow_zero, he, lt_self_iff_false] at hbad

private lemma small_diag {x : GaussianInt} (hm : x.re ≡ 1 [ZMOD 4])
    (hn : x.norm ≤ 1) : x = 1 := by
  rw [Zsqrtd.norm_def] at hn
  have hb : -2 < x.re ∧ x.re < 2 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg x.im]
  have hr : x.re = 1 := by unfold Int.ModEq at hm; omega
  rw [hr] at hn
  have hi : x.im = 0 := by nlinarith [sq_nonneg x.im]
  exact Zsqrtd.ext hr hi

private lemma torsion_free (g : SL(2, GaussianInt)) (hg : g ∈ gamma) (n : ℕ) (hn : 0 < n)
    (he : g ^ n = 1) : g = 1 := by
  have hr := ((traces _).mp ⟨g, hg, rfl⟩).1
  have ht : 4 ≤ (Matrix.trace g.val).norm := by
    let t := Matrix.trace g.val
    have h : t.re ≤ -2 ∨ 2 ≤ t.re := by change t.re % 4 = 2 at hr; omega
    change 4 ≤ t.norm
    rw [Zsqrtd.norm_def]
    rcases h with h | h <;> nlinarith [sq_nonneg t.im]
  have h := periodic_entry g ht hn he
  obtain ⟨_, ha, _, hd⟩ := (show conditions g from hg)
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hb := h i j
  fin_cases i <;> fin_cases j <;> simp at hb ⊢
  · exact small_diag ha hb
  · exact GaussianInt.norm_eq_zero.mp (le_antisymm hb (GaussianInt.norm_nonneg _))
  · exact GaussianInt.norm_eq_zero.mp (le_antisymm hb (GaussianInt.norm_nonneg _))
  · exact small_diag hd hb

-- 将平方迹公式分解为实部和虚部。
private lemma trace_components (t : GaussianInt) (ℓ θ : ℝ) :
    GaussianInt.toComplex t ^ 2 = 2 + 2 * Complex.cosh ((ℓ : ℂ) + θ * Complex.I) ↔
      (t.re : ℝ) ^ 2 - (t.im : ℝ) ^ 2 = 2 + 2 * Real.cosh ℓ * Real.cos θ ∧
      (t.re : ℝ) * t.im = Real.sinh ℓ * Real.sin θ := by
  rw [show GaussianInt.toComplex t = (t.re : ℂ) + t.im * Complex.I from rfl,
    Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.ext_iff]
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.intCast_re,
    Complex.intCast_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im,
    Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, mul_zero,
    zero_mul, add_zero, zero_add, sub_zero, mul_one]
  constructor <;> rintro ⟨hr, hi⟩ <;> constructor <;> linarith

-- 取模后得到迹的范数，进而可在整数中筛选短复长度。
private lemma trace_norm {a b ℓ θ : ℝ}
    (hr : a ^ 2 - b ^ 2 = 2 + 2 * Real.cosh ℓ * Real.cos θ)
    (hi : a * b = Real.sinh ℓ * Real.sin θ) :
    a ^ 2 + b ^ 2 = 2 * (Real.cosh ℓ + Real.cos θ) := by
  have hn : 0 ≤ 2 * (Real.cosh ℓ + Real.cos θ) := by
    linarith [Real.one_le_cosh ℓ, Real.neg_one_le_cos θ]
  apply (sq_eq_sq₀ (by positivity) hn).mp
  calc
    _ = (a ^ 2 - b ^ 2) ^ 2 + 4 * (a * b) ^ 2 := by ring
    _ = _ := by
      rw [hr, hi, mul_pow (Real.sinh ℓ), Real.sinh_sq, Real.sin_sq]
      ring

private lemma small_trace {a b : ℤ} (ha : a % 4 = 2) (hb : b % 2 = 0)
    (h : a ^ 2 + b ^ 2 < 20) : a ^ 2 = 4 ∧ (b ^ 2 = 0 ∨ b ^ 2 = 4) := by
  have ha' : -5 < a ∧ a < 5 := by
    constructor <;> by_contra! h' <;> nlinarith [sq_nonneg b]
  have h₁ : a ^ 2 = 4 := by
    rcases (show a = -2 ∨ a = 2 by omega) with rfl | rfl <;> norm_num
  have hb' : -4 < b ∧ b < 4 := by
    constructor <;> by_contra! h' <;> nlinarith
  refine ⟨h₁, ?_⟩
  rcases (show b = -2 ∨ b = 0 ∨ b = 2 by omega) with rfl | rfl | rfl <;> norm_num

private lemma short_length {ℓ θ : ℝ} (hℓ : 0 < ℓ) (hu : ℓ < Real.arcosh 9)
    (hθ : |θ| ≤ Real.pi) {t : GaussianInt} (ha : t.re % 4 = 2) (hb : t.im % 2 = 0)
    (ht : GaussianInt.toComplex t ^ 2 = 2 + 2 * Complex.cosh ((ℓ : ℂ) + θ * Complex.I)) :
    ℓ = Real.arcosh (2 + Real.sqrt 5) ∧ |θ| = Real.arccos (2 - Real.sqrt 5) := by
  obtain ⟨hr, hi⟩ := (trace_components t ℓ θ).mp ht
  have hn := trace_norm hr hi
  have hL : 1 < Real.cosh ℓ := Real.one_lt_cosh.mpr hℓ.ne'
  have hU : Real.cosh ℓ < 9 := by
    have h := Real.cosh_strictMonoOn hℓ.le (le_trans hℓ.le hu.le) hu
    rwa [Real.cosh_arcosh (by norm_num : (1 : ℝ) ≤ 9)] at h
  have hc := Real.cos_le_one θ
  have bound : (t.re : ℝ) ^ 2 + (t.im : ℝ) ^ 2 < 20 := by linarith
  obtain ⟨ha2, hb2⟩ := small_trace ha hb (by exact_mod_cast bound)
  have ha' : (t.re : ℝ) ^ 2 = 4 := by exact_mod_cast ha2
  have hb' : (t.im : ℝ) ^ 2 = 4 := by
    rcases hb2 with hz | hf
    · have hz' : (t.im : ℝ) ^ 2 = 0 := by exact_mod_cast hz
      have he : Real.cos θ = 2 - Real.cosh ℓ := by linarith
      rw [he] at hr
      nlinarith only [hr, ha', hz', sq_pos_of_pos (sub_pos.mpr hL)]
    · exact_mod_cast hf
  have he : Real.cos θ = 4 - Real.cosh ℓ := by linarith
  have hs : Real.cosh ℓ - 2 = Real.sqrt 5 := by
    apply (sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg 5)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rw [he] at hr
    nlinarith only [hr, ha', hb']
  constructor
  · rw [← Real.arcosh_cosh hℓ.le, show Real.cosh ℓ = 2 + Real.sqrt 5 by linarith]
  · rw [← Real.arccos_cos (abs_nonneg θ) hθ, Real.cos_abs,
      show Real.cos θ = 2 - Real.sqrt 5 by linarith]

-- 两个扭角分别由迹 2+2i 和 2-2i 实现。
private lemma realized (ℓ θ : ℝ) (hℓ : ℓ = Real.arcosh (2 + Real.sqrt 5))
    (hθ : |θ| = Real.arccos (2 - Real.sqrt 5)) :
    0 < ℓ ∧ ℓ < Real.arcosh 9 ∧ |θ| ≤ Real.pi ∧
      ∃ g ∈ gamma, GaussianInt.toComplex (Matrix.trace g.val) ^ 2 =
        2 + 2 * Complex.cosh ((ℓ : ℂ) + θ * Complex.I) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  have hs' : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by constructor <;> nlinarith
  refine ⟨by rw [hℓ]; exact Real.arcosh_pos (by linarith), ?_, ?_, ?_⟩
  · rw [hℓ, Real.arcosh_lt_arcosh (by positivity) (by norm_num)]
    linarith
  · rw [hθ]
    exact Real.arccos_le_pi _
  have hC : Real.cosh ℓ = 2 + Real.sqrt 5 := by
    rw [hℓ, Real.cosh_arcosh (by linarith)]
  have hc : Real.cos θ = 2 - Real.sqrt 5 := by
    rw [← Real.cos_abs, hθ, Real.cos_arccos (by linarith) (by linarith)]
  have hr : Real.cosh ℓ * Real.cos θ = -1 := by rw [hC, hc]; nlinarith
  have hi : (Real.sinh ℓ * Real.sin θ) ^ 2 = 4 ^ 2 := by
    rw [mul_pow, Real.sinh_sq, Real.sin_sq]
    calc
      _ = Real.cosh ℓ ^ 2 + Real.cos θ ^ 2 - 1 - (Real.cosh ℓ * Real.cos θ) ^ 2 := by ring
      _ = _ := by rw [hr, hC, hc]; nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h | h
  · obtain ⟨g, hg, ht⟩ := (traces ⟨2, 2⟩).mpr (by decide)
    refine ⟨g, hg, ?_⟩
    rw [ht, trace_components, h]
    norm_num
    linarith
  · obtain ⟨g, hg, ht⟩ := (traces ⟨2, -2⟩).mpr (by decide)
    refine ⟨g, hg, ?_⟩
    rw [ht, trace_components, h]
    norm_num
    linarith

end OMA.S_mo_124581

open OMA.S_mo_124581

theorem OMA.solution : type_of% @OMA.S_mo_124581.main := by
  refine ⟨gamma, gamma_finite, torsion_free, traces, ?_⟩
  intro ℓ θ
  constructor
  · rintro ⟨hl, hu, hθ, g, hg, he⟩
    obtain ⟨ha, hb⟩ := (traces _).mp ⟨g, hg, rfl⟩
    exact short_length hl hu hθ ha hb he
  · rintro ⟨hl, hθ⟩
    exact realized ℓ θ hl hθ
