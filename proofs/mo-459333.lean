import OMAStatements.S_mo_459333

open OMA.S_mo_459333 Complex Matrix

namespace P459333

theorem kpos (k : ℕ) : ((k : ℝ) + 2) ≠ 0 := by positivity

theorem kposC (k : ℕ) : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast kpos k

theorem data (k : ℕ) (hk : 1 ≤ k) : ∃ t : ℂ, t ≠ 0 ∧ t ^ 4 + 1 ≠ 0 ∧ lam k 1 = t ∧
    lam k 0 = -(t ^ 3)⁻¹ ∧ theta k = t ^ 3 ∧ qd k 1 = 1 ∧ qd k 2 = (t ^ 4 + 1) / t ^ 2 ∧
    qd k 3 = (t ^ 8 + t ^ 4 + 1) / t ^ 4 ∧ qd k 4 = (t ^ 12 + t ^ 8 + t ^ 4 + 1) / t ^ 6 ∧
    IsPrimitiveRoot (t ^ 4) (k + 2) := by
  have hk2 := kpos k
  have hk2C := kposC k
  set x : ℝ := Real.pi / (k + 2) with hx
  have hxpos : 0 < x := by positivity
  have hxlt : x < Real.pi / 2 := by
    rw [hx]
    apply div_lt_div_of_pos_left Real.pi_pos (by norm_num)
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hs : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hxpos (by linarith [Real.pi_pos])).ne'
  have hc : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hxlt⟩).ne'
  set t : ℂ := exp (I * Real.pi / (2 * (k + 2))) with ht
  have t0 : t ≠ 0 := exp_ne_zero _
  have t2 : t ^ 2 = exp (x * I) := by
    rw [ht, ← Complex.exp_nat_mul, hx]
    congr 1
    push_cast
    field_simp
  have t2i : (t ^ 2)⁻¹ = exp (-x * I) := by
    rw [t2, ← Complex.exp_neg]
    congr 1
    ring
  have hd : (2 * Real.cos x : ℝ) = t ^ 2 + (t ^ 2)⁻¹ := by
    rw [t2i, t2]
    push_cast
    rw [Complex.two_cos]
  have hd' : ((2 * Real.cos x : ℝ) : ℂ) = (t ^ 4 + 1) / t ^ 2 := by
    rw [hd]; field_simp
  have q1 : qd k 1 = 1 := by
    simp only [qd]
    rw [Nat.cast_one, one_mul, ← hx, div_self hs]
    simp
  have q2 : qd k 2 = ((2 * Real.cos x : ℝ) : ℂ) := by
    simp only [qd]
    congr 1
    rw [mul_div_assoc, ← hx, div_eq_iff hs]
    push_cast
    rw [Real.sin_two_mul]; ring
  have q3 : qd k 3 = (((2 * Real.cos x) ^ 2 - 1 : ℝ) : ℂ) := by
    simp only [qd]
    congr 1
    rw [mul_div_assoc, ← hx, div_eq_iff hs]
    push_cast
    rw [Real.sin_three_mul]
    linear_combination (-4 * Real.sin x) * Real.sin_sq_add_cos_sq x
  have q4 : qd k 4 = (((2 * Real.cos x) ^ 3 - 2 * (2 * Real.cos x) : ℝ) : ℂ) := by
    simp only [qd]
    congr 1
    rw [mul_div_assoc, ← hx, div_eq_iff hs]
    push_cast
    rw [show (4 : ℝ) * x = 2 * (2 * x) by ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
    ring
  refine ⟨t, t0, ?_, ?_, ?_, ?_, q1, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h, zero_div] at hd'
    have : (2 * Real.cos x : ℝ) = 0 := by exact_mod_cast hd'
    exact hc (by linarith)
  · simp only [lam, expo, h, sgn, ht]
    rw [show (![-1, 1] : Fin 2 → ℂ) 1 = 1 from rfl, one_mul]
    congr 1
    push_cast
    field_simp
    norm_num
  · simp only [lam, expo, h, sgn]
    rw [show (![-1, 1] : Fin 2 → ℂ) 0 = -1 from rfl, neg_one_mul, ht, ← Complex.exp_nat_mul,
      ← Complex.exp_neg]
    congr 2
    push_cast
    field_simp
    norm_num
  · simp only [theta, h]
    rw [ht, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    norm_num
  · rw [q2, hd']
  · rw [q3, Complex.ofReal_sub, Complex.ofReal_pow, hd']
    push_cast
    field_simp
    ring
  · rw [q4, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul 2 (2 * Real.cos x), hd']
    push_cast
    field_simp
    ring
  · have := Complex.isPrimitiveRoot_exp (k + 2) (by omega)
    have e : t ^ 4 = exp (2 * Real.pi * I / ((k + 2 : ℕ) : ℂ)) := by
      rw [ht, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [e]
    exact this

theorem ode (a : ℝ) (f : ℝ → ℂ) (hf : ∀ φ, HasDerivAt f (I * a * f φ) φ) (φ : ℝ) :
    f φ = exp (I * φ * a) * f 0 := by
  have hg : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => exp (-(I * a) * φ) * f φ) 0 φ := by
    intro φ
    have h1 : HasDerivAt (fun φ : ℝ => -(I * a) * (φ : ℂ)) (-(I * a) * 1) φ :=
      (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul _
    have h2 := (h1.cexp).mul (hf φ)
    refine h2.congr_deriv ?_
    ring
  have hc := is_const_of_deriv_eq_zero (fun φ => (hg φ).differentiableAt) (fun φ => (hg φ).deriv) φ 0
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hc
  rw [← hc, ← mul_assoc, ← Complex.exp_add]
  rw [show I * φ * a + -(I * a) * φ = 0 by ring, Complex.exp_zero, one_mul]

theorem half (k : ℕ) (j : Fin 2) (f : ℝ → ℂ) (hf : ∀ φ, HasDerivAt f (I * expo k j * f φ) φ) :
    sgn j * f Real.pi = lam k j * f 0 ∧ sgn j * f (-Real.pi) = (lam k j)⁻¹ * f 0 := by
  have hs : (sgn j)⁻¹ = sgn j := by fin_cases j <;> simp [sgn]
  constructor
  · rw [ode _ f hf, lam]; ring
  · have e : exp (I * ((-Real.pi : ℝ) : ℂ) * expo k j) = exp (-(I * Real.pi * expo k j)) := by
      congr 1
      push_cast
      ring
    rw [ode _ f hf (-Real.pi), lam, mul_inv, hs, ← Complex.exp_neg, e]
    ring

/-- Matrices of the half-monodromies in terms of t. -/
noncomputable def b1 (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![-(t ^ 3)⁻¹, 0; 0, t]
noncomputable def b1' (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![-(t ^ 3), 0; 0, t⁻¹]
noncomputable def b2 (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![t ^ 5 / (t ^ 4 + 1), -(t ^ 8 + t ^ 4 + 1) / (t ^ 3 * (t ^ 4 + 1));
    -t / (t ^ 4 + 1), -1 / (t ^ 3 * (t ^ 4 + 1))]
noncomputable def b2' (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / (t * (t ^ 4 + 1)), -(t ^ 8 + t ^ 4 + 1) / (t * (t ^ 4 + 1));
    -t ^ 3 / (t ^ 4 + 1), -t ^ 7 / (t ^ 4 + 1)]

section mats
variable {k : ℕ} {t : ℂ} (t0 : t ≠ 0) (s0 : t ^ 4 + 1 ≠ 0) (l1 : lam k 1 = t)
  (l0 : lam k 0 = -(t ^ 3)⁻¹) (q2 : qd k 2 = (t ^ 4 + 1) / t ^ 2)
include t0 s0 l1 l0 q2

theorem fus_eq : fus k = !![t ^ 2 / (t ^ 4 + 1), (t ^ 8 + t ^ 4 + 1) / (t ^ 2 * (t ^ 4 + 1));
    t ^ 2 / (t ^ 4 + 1), -t ^ 2 / (t ^ 4 + 1)] := by
  rw [fus, q2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

theorem B0t : B k (0, true) = b1 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B, halfMon, b1, l1, l0]

theorem B0f : B k (0, false) = b1' t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B, halfMon, b1', l1, l0, inv_neg]

theorem B1t : B k (1, true) = b2 t := by
  have h := B0t t0 s0 l1 l0 q2
  have h' : B k (1, true) = fus k * B k (0, true) * fus k := by simp [B]
  rw [h', h, fus_eq t0 s0 l1 l0 q2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b1, b2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem B1f : B k (1, false) = b2' t := by
  have h := B0f t0 s0 l1 l0 q2
  have h' : B k (1, false) = fus k * B k (0, false) * fus k := by simp [B]
  rw [h', h, fus_eq t0 s0 l1 l0 q2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b1', b2', Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem fus_sq : fus k * fus k = 1 := by
  rw [fus_eq t0 s0 l1 l0 q2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem braid : B k (0, true) * B k (1, true) * B k (0, true) =
    B k (1, true) * B k (0, true) * B k (1, true) := by
  rw [B0t t0 s0 l1 l0 q2, B1t t0 s0 l1 l0 q2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b1, b2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem inv0 : B k (0, true) * B k (0, false) = 1 ∧ B k (0, false) * B k (0, true) = 1 := by
  rw [B0t t0 s0 l1 l0 q2, B0f t0 s0 l1 l0 q2]
  constructor <;> ext i j <;>
  fin_cases i <;> fin_cases j <;> simp [b1, b1', Matrix.mul_apply, Fin.sum_univ_two, t0]

theorem canc (i : Fin 2) (b : Bool) : B k (i, b) * B k (i, !b) = 1 := by
  obtain ⟨h1, h2⟩ := inv0 t0 s0 l1 l0 q2
  have hf := fus_sq t0 s0 l1 l0 q2
  have e : ∀ c, B k (1, c) = fus k * B k (0, c) * fus k := fun c => by simp [B]
  have h : ∀ c, B k (0, c) * B k (0, !c) = 1 := by
    intro c; cases c
    · exact h2
    · exact h1
  fin_cases i
  · exact h b
  · change B k (1, b) * B k (1, !b) = 1
    rw [e, e]
    calc _ = fus k * B k (0, b) * (fus k * fus k) * B k (0, !b) * fus k := by
          simp only [Matrix.mul_assoc]
      _ = fus k * (B k (0, b) * B k (0, !b)) * fus k := by
          rw [hf]; simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
      _ = 1 := by rw [h, Matrix.mul_one, hf]

theorem skein (i : Fin 2) : lam k 1 • B k (i, true) - (lam k 1)⁻¹ • B k (i, false) =
    (lam k 1 ^ 2 - (lam k 1)⁻¹ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h0 : lam k 1 • B k (0, true) - (lam k 1)⁻¹ • B k (0, false) =
      (lam k 1 ^ 2 - (lam k 1)⁻¹ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [B0t t0 s0 l1 l0 q2, B0f t0 s0 l1 l0 q2, l1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b1, b1'] <;> field_simp <;> ring
  have e : ∀ c, B k (1, c) = fus k * B k (0, c) * fus k := fun c => by simp [B]
  fin_cases i
  · exact h0
  · change lam k 1 • B k (1, true) - (lam k 1)⁻¹ • B k (1, false) = _
    have := congrArg (fun m => fus k * m * fus k) h0
    simpa [e, Matrix.mul_sub, Matrix.sub_mul, fus_sq t0 s0 l1 l0 q2] using this

end mats

theorem wr_app (u v : List Bool) : writhe (u ++ v) = writhe u + writhe v := by
  simp [writhe]

theorem mon_app (k : ℕ) (u v : List (Fin 2 × Bool)) : mon k (u ++ v) = mon k u * mon k v := by
  simp [mon]

theorem mon_diag {k : ℕ} (hl : ∀ j, lam k j ≠ 0) (w : List Bool) :
    mon k (w.map fun c => ((0 : Fin 2), c)) = Matrix.diagonal fun j => lam k j ^ writhe w := by
  induction w with
  | nil => simp [mon, writhe]
  | cons b w ih =>
    have e : mon k ((b :: w).map fun c => ((0 : Fin 2), c)) =
        B k (0, b) * mon k (w.map fun c => ((0 : Fin 2), c)) := by simp [mon]
    rw [e, ih, show B k (0, b) = halfMon k b by simp [B], halfMon, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    cases b
    · simp [writhe, zpow_add₀ (hl j)]
    · simp [writhe, zpow_add₀ (hl j)]

end P459333

open P459333 in
theorem OMA.solution : type_of% @OMA.S_mo_459333.main := by
  intro k hk
  obtain ⟨t, t0, s0, l1, l0, th, q1, q2, q3, q4, hprim⟩ := data k hk
  have hl : ∀ j, lam k j ≠ 0 := by
    intro j
    fin_cases j
    · change lam k 0 ≠ 0
      rw [l0]; simp [t0]
    · change lam k 1 ≠ 0
      rw [l1]; exact t0
  have t3 : t ^ 3 ≠ 0 := pow_ne_zero _ t0
  have hcanc := canc t0 s0 l1 l0 q2
  have hbraid := braid t0 s0 l1 l0 q2
  have hskein := skein t0 s0 l1 l0 q2
  refine ⟨half k, ⟨fus_sq t0 s0 l1 l0 q2, hbraid, hcanc, hskein⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u v
    simp only [link3, List.map_append, wr_app, mon_app]
    rw [Matrix.trace_mul_comm, add_comm (writhe _)]
  · intro u v i b
    have h1 : mon k [(i, b), (i, !b)] = 1 := by simp [mon, hcanc]
    have h2 : writhe [b, !b] = 0 := by cases b <;> simp [writhe]
    simp only [link3, List.map_append, wr_app, mon_app, h1, List.map_cons, List.map_nil, h2,
      Matrix.mul_one, add_zero]
  · intro u v
    have h1 : mon k [(0, true), (1, true), (0, true)] = mon k [(1, true), (0, true), (1, true)] := by
      simpa [mon, Matrix.mul_assoc] using hbraid
    simp only [link3, List.map_append, mon_app, h1, List.map_cons, List.map_nil]
  · intro w b
    have h1 : mon k [((1 : Fin 2), b)] = B k (1, b) := by simp [mon]
    have h2 : (w.map fun c => ((0 : Fin 2), c)).map Prod.snd = w := by simp [Function.comp_def]
    simp only [link3, link2, List.map_append, wr_app, mon_app, h1, h2, mon_diag hl,
      List.map_cons, List.map_nil]
    generalize writhe w = a
    rw [Matrix.trace_fin_two]
    simp only [Matrix.diagonal_mul]
    have hz : ∀ s : ℂ, s ≠ 0 → s ^ (a + 1) = s ^ a * s ∧ s ^ (a + -1) = s ^ a * s⁻¹ := by
      intro s hs
      exact ⟨zpow_add_one₀ hs a, by rw [zpow_add₀ hs, _root_.zpow_neg_one]⟩
    have hz' : (t ^ 3) ^ (-(a + 1)) = (t ^ 3) ^ (-a) * (t ^ 3)⁻¹ ∧
        (t ^ 3) ^ (-(a + -1)) = (t ^ 3) ^ (-a) * t ^ 3 := by
      constructor
      · rw [neg_add, zpow_add₀ t3, _root_.zpow_neg_one]
      · rw [neg_add, neg_neg, zpow_add_one₀ t3]
    cases b
    · rw [show writhe [false] = -1 by simp [writhe], B1f t0 s0 l1 l0 q2, l1, th, q1, q2, q3, q4,
        (hz t t0).2, hz'.2]
      simp only [b2', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      generalize (t ^ 3) ^ (-a) = P
      generalize lam k 0 ^ a = Q0
      generalize t ^ a = Q1
      field_simp
      ring
    · rw [show writhe [true] = 1 by simp [writhe], B1t t0 s0 l1 l0 q2, l1, th, q1, q2, q3, q4,
        (hz t t0).1, hz'.1]
      simp only [b2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      generalize (t ^ 3) ^ (-a) = P
      generalize lam k 0 ^ a = Q0
      generalize t ^ a = Q1
      field_simp
      ring
  · intro u v i
    have h1 : ∀ b, mon k [(i, b)] = B k (i, b) := fun b => by simp [mon]
    have hX : lam k 1 * (mon k u * B k (i, true) * mon k v).trace -
        (lam k 1)⁻¹ * (mon k u * B k (i, false) * mon k v).trace =
        (lam k 1 ^ 2 - (lam k 1)⁻¹ ^ 2) * (mon k u * mon k v).trace := by
      have := congrArg (fun m => (mon k u * m * mon k v).trace) (hskein i)
      simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_smul] using this
    simp only [link3, List.map_append, wr_app, mon_app, h1, List.map_cons, List.map_nil]
    rw [show writhe [false] = -1 by simp [writhe], show writhe [true] = 1 by simp [writhe]]
    generalize (mon k u * B k (i, true) * mon k v).trace = X at *
    generalize (mon k u * B k (i, false) * mon k v).trace = Y at *
    generalize (mon k u * mon k v).trace = Z at *
    generalize writhe (u.map Prod.snd) = a
    generalize writhe (v.map Prod.snd) = c
    rw [show a + 1 + c = (a + c) + 1 by ring, show a + -1 + c = (a + c) + -1 by ring]
    generalize a + c = n
    rw [l1] at hX ⊢
    rw [th, neg_add, neg_add, neg_neg, zpow_add₀ t3, zpow_add₀ t3, zpow_add₀ t0, zpow_add₀ t0,
      _root_.zpow_neg_one, _root_.zpow_neg_one, zpow_one, zpow_one]
    have e1 : t ^ 4 * (t ^ 3)⁻¹ = t := by field_simp
    have e2 : t⁻¹ ^ 4 * t ^ 3 = t⁻¹ := by field_simp
    generalize (t ^ 3) ^ (-n) = P
    generalize t ^ n = Q
    linear_combination (P * qd k 2) * hX + (P * (qd k 4 * (Q * t) + qd k 2 * X)) * e1 -
      (P * (qd k 4 * (Q * t⁻¹) + qd k 2 * Y)) * e2
  · intro b
    cases b
    · rw [link2, show writhe [false] = -1 by simp [writhe], l1, l0, th, q1, q2, q3]
      simp only [neg_neg, _root_.zpow_neg_one, zpow_one]
      field_simp
      ring
    · rw [link2, show writhe [true] = 1 by simp [writhe], l1, l0, th, q1, q2, q3]
      simp only [_root_.zpow_neg_one, zpow_one]
      field_simp
      ring
  · rw [link2, show writhe [] = 0 by simp [writhe], q1, q2, q3]
    simp only [neg_zero, zpow_zero]
    field_simp
    ring
  · rw [link3, show writhe (([] : List (Fin 2 × Bool)).map Prod.snd) = 0 by simp [writhe], q2, q4]
    simp only [neg_zero, zpow_zero, mon, List.map_nil, List.prod_nil, Matrix.trace_one,
      Fintype.card_fin]
    push_cast
    field_simp
    ring
  · have key : (link2 k [true, true, true] - link2 k [false, false, false]) * t ^ 18 =
        -(1 - (t ^ 4) ^ 3) * ((t ^ 4) ^ 2 - 1) * ((t ^ 4) ^ 4 - 1) := by
      rw [link2, link2, show writhe [true, true, true] = (3 : ℕ) by simp [writhe],
        show writhe [false, false, false] = -(3 : ℕ) by simp [writhe], l1, l0, th, q1, q3]
      simp only [neg_neg, _root_.zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [← sub_eq_zero, ← mul_eq_zero_iff_right (pow_ne_zero 18 t0), key]
    constructor
    · intro h0
      rcases mul_eq_zero.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · have : (t ^ 4) ^ 3 = 1 := by linear_combination h0
          have := Nat.le_of_dvd (by norm_num) (hprim.dvd_of_pow_eq_one _ this)
          omega
        · have := Nat.le_of_dvd (by norm_num) (hprim.dvd_of_pow_eq_one _ (sub_eq_zero.1 h0))
          omega
      · have := Nat.le_of_dvd (by norm_num) (hprim.dvd_of_pow_eq_one _ (sub_eq_zero.1 h0))
        omega
    · intro h2
      have h3 := hprim.pow_eq_one
      obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
      · rw [h3]; ring
      · rw [h3]; ring
