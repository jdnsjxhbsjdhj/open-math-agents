import OMAStatements.S_mo_303430

/-!
# The Cole-Hopf transform, tilt invariance and the 1:2:3 scaling of the KPZ equation

Source: https://mathoverflow.net/questions/303430
Credit: @Kay0k1
-/

open OMA.S_mo_303430

namespace KPZproof

variable {h : ℝ → ℝ → ℝ}

lemma total (hh : Smooth2 h) (t x : ℝ) :
    ∃ F : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (Function.uncurry h) F (t, x) ∧
      F (1, 0) = dt h t x ∧ F (0, 1) = dx h t x := by
  have hd : DifferentiableAt ℝ (Function.uncurry h) (t, x) :=
    (hh.differentiable (by norm_num)).differentiableAt
  refine ⟨_, hd.hasFDerivAt, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => ((s, x) : ℝ × ℝ)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (hd.hasFDerivAt.comp_hasDerivAt t h1).deriv.symm
  · have h1 : HasDerivAt (fun y : ℝ => ((t, y) : ℝ × ℝ)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact (hd.hasFDerivAt.comp_hasDerivAt x h1).deriv.symm

lemma hdt (hh : Smooth2 h) (t x : ℝ) : HasDerivAt (fun s => h s x) (dt h t x) t := by
  have h1 : ContDiff ℝ 2 (fun s => h s x) := hh.comp (contDiff_id.prodMk contDiff_const)
  exact (h1.differentiable (by norm_num)).differentiableAt.hasDerivAt

lemma slice (hh : Smooth2 h) (t : ℝ) : ContDiff ℝ 2 (fun y => h t y) :=
  hh.comp (contDiff_const.prodMk contDiff_id)

lemma hdx (hh : Smooth2 h) (t x : ℝ) : HasDerivAt (fun y => h t y) (dx h t x) x :=
  ((slice hh t).differentiable (by norm_num)).differentiableAt.hasDerivAt

lemma hdxx (hh : Smooth2 h) (t x : ℝ) : HasDerivAt (fun y => dx h t y) (dx (dx h) t x) x := by
  have h1 : ContDiff ℝ (1 + 1) (fun y => h t y) := by
    have := slice hh t
    norm_num
    exact this
  have h2 : ContDiff ℝ 1 (deriv (fun y => h t y)) := (contDiff_succ_iff_deriv.1 h1).2.2
  exact (h2.differentiable (by norm_num)).differentiableAt.hasDerivAt

lemma hopf {nu lam : ℝ} {xi : ℝ → ℝ → ℝ} (hn : nu ≠ 0) (hl : lam ≠ 0) (hh : Smooth2 h) :
    KPZ nu lam xi h ↔
      HeatEq nu (lam / (2 * nu)) xi (fun t x => Real.exp (lam / (2 * nu) * h t x)) := by
  set c := lam / (2 * nu) with hc
  have hc0 : c ≠ 0 := div_ne_zero hl (mul_ne_zero two_ne_zero hn)
  have hcn : nu * c = lam / 2 := by rw [hc]; field_simp
  have e1 : ∀ t x, dt (fun t x => Real.exp (c * h t x)) t x =
      Real.exp (c * h t x) * (c * dt h t x) := fun t x => (((hdt hh t x).const_mul c).exp).deriv
  have e2 : ∀ t x, dx (fun t x => Real.exp (c * h t x)) t x =
      Real.exp (c * h t x) * (c * dx h t x) := fun t x => (((hdx hh t x).const_mul c).exp).deriv
  have e3 : ∀ t x, dx (dx (fun t x => Real.exp (c * h t x))) t x =
      Real.exp (c * h t x) * (c * dx h t x) * (c * dx h t x) +
        Real.exp (c * h t x) * (c * dx (dx h) t x) := by
    intro t x
    have : (fun y => dx (fun t x => Real.exp (c * h t x)) t y) =
        fun y => Real.exp (c * h t y) * (c * dx h t y) := funext fun y => e2 t y
    unfold dx at this ⊢
    rw [this]
    exact ((((hdx hh t x).const_mul c).exp).mul ((hdxx hh t x).const_mul c)).deriv
  have key : ∀ t x, nu * dx (dx (fun t x => Real.exp (c * h t x))) t x +
      c * xi t x * Real.exp (c * h t x) - dt (fun t x => Real.exp (c * h t x)) t x =
      (c * Real.exp (c * h t x)) *
        (nu * dx (dx h) t x + lam / 2 * (dx h t x) ^ 2 + xi t x - dt h t x) := by
    intro t x
    rw [e1, e3, ← hcn]; ring
  constructor
  · intro H t x
    have := key t x
    rw [H t x, sub_self, mul_zero] at this
    linarith
  · intro H t x
    have := key t x
    rw [H t x, sub_self] at this
    have h0 : c * Real.exp (c * h t x) ≠ 0 := mul_ne_zero hc0 (Real.exp_pos _).ne'
    have := (mul_eq_zero.1 this.symm).resolve_left h0
    linarith

lemma tilt {nu lam c : ℝ} {xi : ℝ → ℝ → ℝ} (hh : Smooth2 h) (H : KPZ nu lam xi h) :
    KPZ nu lam (fun t x => xi t (x + lam * c * t))
        (fun t x => h t (x + lam * c * t) + c * x + lam * c ^ 2 / 2 * t) := by
  have e1 : ∀ t x, dt (fun t x => h t (x + lam * c * t) + c * x + lam * c ^ 2 / 2 * t) t x =
      dt h t (x + lam * c * t) + lam * c * dx h t (x + lam * c * t) + lam * c ^ 2 / 2 := by
    intro t x
    obtain ⟨F, hF, h1, h2⟩ := total hh t (x + lam * c * t)
    have g1 : HasDerivAt (fun s : ℝ => ((s, x + lam * c * s) : ℝ × ℝ)) (1, lam * c) t := by
      have := ((hasDerivAt_id t).const_mul (lam * c)).const_add x
      rw [mul_one] at this
      exact (hasDerivAt_id t).prodMk this
    have g2 := hF.comp_hasDerivAt t g1
    have g3 : F (1, lam * c) = dt h t (x + lam * c * t) + lam * c * dx h t (x + lam * c * t) := by
      have : ((1, lam * c) : ℝ × ℝ) = (1, 0) + (lam * c) • (0, 1) := by ext <;> simp
      rw [this, map_add, map_smul, h1, h2, smul_eq_mul]
    rw [g3] at g2
    have g4 := (g2.add_const (c * x)).add ((hasDerivAt_id t).const_mul (lam * c ^ 2 / 2))
    rw [mul_one] at g4
    exact g4.deriv
  have e2 : ∀ t x, HasDerivAt (fun y => h t (y + lam * c * t) + c * y + lam * c ^ 2 / 2 * t)
      (dx h t (x + lam * c * t) + c) x := by
    intro t x
    have g1 := (hdx hh t (x + lam * c * t)).comp_add_const x (lam * c * t)
    have g2 := (g1.add ((hasDerivAt_id x).const_mul c)).add_const (lam * c ^ 2 / 2 * t)
    rw [mul_one] at g2
    exact g2
  have e2' : ∀ t x, dx (fun t x => h t (x + lam * c * t) + c * x + lam * c ^ 2 / 2 * t) t x =
      dx h t (x + lam * c * t) + c := fun t x => (e2 t x).deriv
  have e3 : ∀ t x, dx (dx (fun t x => h t (x + lam * c * t) + c * x + lam * c ^ 2 / 2 * t)) t x =
      dx (dx h) t (x + lam * c * t) := by
    intro t x
    have : (fun y => dx (fun t x => h t (x + lam * c * t) + c * x + lam * c ^ 2 / 2 * t) t y) =
        fun y => dx h t (y + lam * c * t) + c := funext fun y => e2' t y
    change deriv (fun y => dx (fun t x => h t (x + lam * c * t) + c * x + lam * c ^ 2 / 2 * t) t y)
      x = _
    rw [this]
    exact (((hdxx hh t (x + lam * c * t)).comp_add_const x (lam * c * t)).add_const c).deriv
  intro t x
  rw [e1, e2', e3, H]
  ring

lemma scale {nu lam b z ε : ℝ} {xi : ℝ → ℝ → ℝ} (hε : 0 < ε) (hh : Smooth2 h)
    (H : KPZ nu lam xi h) :
    KPZ (ε ^ (2 - z) * nu) (ε ^ (2 - z - b) * lam)
        (fun t x => ε ^ (b - z) * xi (ε ^ (-z) * t) (ε ^ (-1 : ℝ) * x))
        (fun t x => ε ^ b * h (ε ^ (-z) * t) (ε ^ (-1 : ℝ) * x)) := by
  set T := ε ^ (-z) with hT
  set S := ε ^ (-1 : ℝ) with hS
  set B := ε ^ b with hB
  have r1 : ε ^ (2 - z) * S ^ 2 = T := by
    rw [hS, hT, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    congr 1; push_cast; ring
  have r2 : ε ^ (2 - z - b) * B * S ^ 2 = T := by
    rw [hS, hT, hB, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_add hε,
      ← Real.rpow_add hε]
    congr 1; push_cast; ring
  have r3 : ε ^ (b - z) = B * T := by
    rw [hB, hT, ← Real.rpow_add hε]; congr 1
  have lin : ∀ (a u : ℝ), HasDerivAt (fun y : ℝ => a * y) a u := by
    intro a u
    have := (hasDerivAt_id u).const_mul a
    rw [mul_one] at this
    exact this
  have e1 : ∀ t x, dt (fun t x => B * h (T * t) (S * x)) t x = B * (dt h (T * t) (S * x) * T) :=
    fun t x => (((hdt hh (T * t) (S * x)).comp t (lin T t)).const_mul B).deriv
  have e2 : ∀ t x, dx (fun t x => B * h (T * t) (S * x)) t x = B * (dx h (T * t) (S * x) * S) :=
    fun t x => (((hdx hh (T * t) (S * x)).comp x (lin S x)).const_mul B).deriv
  have e3 : ∀ t x, dx (dx (fun t x => B * h (T * t) (S * x))) t x =
      B * (dx (dx h) (T * t) (S * x) * S * S) := by
    intro t x
    have : (fun y => dx (fun t x => B * h (T * t) (S * x)) t y) =
        fun y => B * (dx h (T * t) (S * y) * S) := funext fun y => e2 t y
    change deriv (fun y => dx (fun t x => B * h (T * t) (S * x)) t y) x = _
    rw [this]
    exact ((((hdxx hh (T * t) (S * x)).comp x (lin S x)).mul_const S).const_mul B).deriv
  intro t x
  rw [e1, e2, e3, H, r3]
  linear_combination (-(nu * B * dx (dx h) (T * t) (S * x))) * r1 -
    (lam / 2 * B * (dx h (T * t) (S * x)) ^ 2) * r2

end KPZproof

open KPZproof in
theorem OMA.solution : type_of% @OMA.S_mo_303430.main := by
  refine ⟨fun nu lam xi hn hl => ⟨fun h hh => hopf hn hl hh, fun Z hZ hpos => ?_⟩,
    fun nu lam c xi h hh H => tilt hh H, fun nu lam b z ε xi h hε hh H => scale hε hh H,
    fun b z => ⟨fun H => ?_, ?_⟩⟩
  · have hs : Smooth2 (fun t x => 2 * nu / lam * Real.log (Z t x)) := by
      have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ => Real.log (Function.uncurry Z p)) :=
        ContDiff.log hZ (fun p => (hpos p.1 p.2).ne')
      exact contDiff_const.mul h1
    rw [hopf hn hl hs]
    have : (fun t x => Real.exp (lam / (2 * nu) * (2 * nu / lam * Real.log (Z t x)))) = Z := by
      funext t x
      have e : lam / (2 * nu) * (2 * nu / lam * Real.log (Z t x)) = Real.log (Z t x) := by
        field_simp
      rw [e, Real.exp_log (hpos t x)]
    rw [this]
  · have h2 := H 2 1 two_pos
    have one : ∀ a : ℝ, (2 : ℝ) ^ a = 1 → a = 0 := by
      intro a ha
      have := congrArg Real.log ha
      rw [Real.log_rpow two_pos, Real.log_one] at this
      exact (mul_eq_zero.1 this).resolve_right (Real.log_pos (by norm_num)).ne'
    have a1 := one _ h2.1
    have a2 : (2 : ℝ) ^ (2 * b - 1) = 1 := by
      have h3 := h2.2
      rw [mul_one, abs_one, abs_of_pos (Real.rpow_pos_of_pos two_pos _), ← Real.rpow_natCast,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos] at h3
      refine Eq.trans ?_ h3
      congr 1; push_cast; ring
    have a3 := one _ a2
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ ε x hε
    refine ⟨by norm_num, ?_⟩
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _), ← mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    norm_num
