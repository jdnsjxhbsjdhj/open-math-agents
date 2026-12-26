import OMAStatements.S_mo_470574
import Mathlib

namespace OMA.P_mo_470574

section ODEPart

open Real Set Filter Function
open scoped Topology ContDiff NNReal

abbrev State := (ℝ × ℝ) × (ℝ × ℝ)

noncomputable def T : ℝ := log (3+2*√2)
noncomputable def freq := π/T
noncomputable def B (u : ℝ) := sin (freq*u)
noncomputable def W (p u : ℝ) := |p| * exp u

noncomputable def field (p : ℝ) (q : State) : State :=
  ((q.1.2, W p q.1.1 ^ 2 *
      (B q.1.1 ^ 2 + B q.1.1 * freq * cos (freq*q.1.1) - sin q.2.1 ^ 2)),
   (q.2.2, - W p q.1.1 ^ 2 * sin q.2.1 * cos q.2.1))

noncomputable def twiceH (X p : ℝ) (q : State) :=
  q.1.2 ^ 2 + q.2.2 ^ 2 + 2*X*p + W p q.1.1 ^ 2 * (sin q.2.1 ^ 2 - B q.1.1 ^ 2)

def ExistsTo (p : ℝ) (x : State) (L : ℝ) :=
  ∃ q : ℝ → State, q 0 = x ∧ ∀ t ∈ Icc 0 L, HasDerivAt q (field p (q t)) t

def Bad (u z : ℝ) :=
  ∃ v X p w : ℝ, 0 < twiceH X p ((u,v),(z,w)) ∧
    ∃ L : ℝ, 0 < L ∧ ¬ ExistsTo p ((u,v),(z,w)) L

def Descends :=
  (∀ m n : ℤ,
    exp (-T) * (m+n*√2) = ((3*m-4*n:ℤ):ℝ) + ((3*n-2*m:ℤ):ℝ)*√2 ∧
    exp T * (m-n*√2) = ((3*m-4*n:ℤ):ℝ) - ((3*n-2*m:ℤ):ℝ)*√2) ∧
  ∀ X p u v z w : ℝ,
    twiceH (exp T*X) (exp (-T)*p) ((u+T,v),(z,w)) = twiceH X p ((u,v),(z,w))

/-! ### Basic facts about `T`, `freq`, `B`, `W` -/

lemma exp_T : exp T = 3 + 2 * √2 := by
  unfold T
  exact exp_log (by positivity)

lemma exp_neg_T : exp (-T) = 3 - 2 * √2 := by
  rw [exp_neg, exp_T]
  have h1 : (3 + 2 * √2) * (3 - 2 * √2) = 1 := by
    have : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    nlinarith
  have h2 : (3 + 2 * √2 : ℝ) ≠ 0 := by positivity
  exact inv_eq_of_mul_eq_one_right h1

lemma exp_T_gt_5 : (5 : ℝ) < exp T := by
  rw [exp_T]
  have : (1 : ℝ) < √2 := by
    have h := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [sqrt_nonneg 2]
  linarith

lemma T_pos : 0 < T := by
  have : (1 : ℝ) < exp T := by linarith [exp_T_gt_5]
  rwa [← exp_zero, exp_lt_exp] at this

lemma T_lt_two : T < 2 := by
  have h1 : exp T < exp 2 := by
    rw [exp_T]
    have hsq : √2 < 3 / 2 := by
      have h := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [sqrt_nonneg 2]
    have he : (2.7182818283 : ℝ) < exp 1 := exp_one_gt_d9
    have he2 : exp 2 = exp 1 * exp 1 := by
      rw [← exp_add]; norm_num
    nlinarith
  rwa [exp_lt_exp] at h1

lemma freq_pos : 0 < freq := div_pos pi_pos T_pos

lemma freq_mul_T : freq * T = π := div_mul_cancel₀ π T_pos.ne'

lemma W_nonneg (p u : ℝ) : 0 ≤ W p u := by
  unfold W; positivity

lemma W_pos {p : ℝ} (hp : p ≠ 0) (u : ℝ) : 0 < W p u := by
  unfold W
  exact mul_pos (abs_pos.mpr hp) (exp_pos u)

lemma B_add_T (u : ℝ) : B (u + T) = - B u := by
  unfold B
  rw [mul_add, freq_mul_T, sin_add_pi]

lemma B_add_int_mul_T (u : ℝ) (k : ℤ) : B (u + k * T) = (-1 : ℝ) ^ k * B u := by
  unfold B
  rw [mul_add, ← mul_assoc, mul_comm freq (k : ℝ), mul_assoc, freq_mul_T, sin_add_int_mul_pi]

lemma cos_freq_add_int_mul_T (u : ℝ) (k : ℤ) :
    cos (freq * (u + k * T)) = (-1 : ℝ) ^ k * cos (freq * u) := by
  rw [mul_add, ← mul_assoc, mul_comm freq (k : ℝ), mul_assoc, freq_mul_T, cos_add_int_mul_pi]

lemma B_int_mul_T (k : ℤ) : B ((k : ℝ) * T) = 0 := by
  have h := B_add_int_mul_T 0 k
  simpa [B] using h

lemma W_sq_shift (p u : ℝ) : W (exp (-T) * p) (u + T) ^ 2 = W p u ^ 2 := by
  unfold W
  rw [abs_mul, abs_of_pos (exp_pos (-T)), exp_add]
  have : exp (-T) * |p| * (exp u * exp T) = |p| * exp u := by
    calc exp (-T) * |p| * (exp u * exp T)
        = (exp (-T) * exp T) * (|p| * exp u) := by ring
      _ = exp (-T + T) * (|p| * exp u) := by rw [← exp_add]
      _ = |p| * exp u := by simp
  rw [this]

lemma descends_proof : Descends := by
  refine ⟨fun m n => ?_, fun X p u v z w => ?_⟩
  · have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    constructor
    · rw [exp_neg_T]; push_cast; linear_combination -(2 * (n : ℝ)) * hsq
    · rw [exp_T]; push_cast; linear_combination -(2 * (n : ℝ)) * hsq
  · unfold twiceH
    rw [W_sq_shift, B_add_T]
    have hxp : exp T * X * (exp (-T) * p) = X * p := by
      calc exp T * X * (exp (-T) * p)
          = (exp T * exp (-T)) * (X * p) := by ring
        _ = exp (T + (-T)) * (X * p) := by rw [← exp_add]
        _ = X * p := by simp
    nlinarith

/-! ### Smoothness and component derivatives -/

lemma contDiff_field (p : ℝ) : ContDiff ℝ 1 (field p) := by
  unfold field W B
  fun_prop

lemma hasDerivAt_u {p : ℝ} {q : ℝ → State} {t : ℝ} (hq : HasDerivAt q (field p (q t)) t) :
    HasDerivAt (fun s => (q s).1.1) (q t).1.2 t := by
  simpa [field] using hq.hasFDerivAt.fst.fst.hasDerivAt

lemma hasDerivAt_v {p : ℝ} {q : ℝ → State} {t : ℝ} (hq : HasDerivAt q (field p (q t)) t) :
    HasDerivAt (fun s => (q s).1.2)
      (W p (q t).1.1 ^ 2 *
        (B (q t).1.1 ^ 2 + B (q t).1.1 * freq * cos (freq * (q t).1.1) - sin (q t).2.1 ^ 2)) t := by
  simpa [field] using hq.hasFDerivAt.fst.snd.hasDerivAt

lemma hasDerivAt_z {p : ℝ} {q : ℝ → State} {t : ℝ} (hq : HasDerivAt q (field p (q t)) t) :
    HasDerivAt (fun s => (q s).2.1) (q t).2.2 t := by
  simpa [field] using hq.hasFDerivAt.snd.fst.hasDerivAt

lemma hasDerivAt_w {p : ℝ} {q : ℝ → State} {t : ℝ} (hq : HasDerivAt q (field p (q t)) t) :
    HasDerivAt (fun s => (q s).2.2) (- W p (q t).1.1 ^ 2 * sin (q t).2.1 * cos (q t).2.1) t := by
  simpa [field] using hq.hasFDerivAt.snd.snd.hasDerivAt

lemma hasDerivAt_B_comp {p : ℝ} {q : ℝ → State} {t : ℝ} (hq : HasDerivAt q (field p (q t)) t) :
    HasDerivAt (fun s => B (q s).1.1) (cos (freq * (q t).1.1) * (freq * (q t).1.2)) t :=
  ((hasDerivAt_u hq).const_mul freq).sin

lemma hasDerivAt_W_comp {p : ℝ} {q : ℝ → State} {t : ℝ} (hq : HasDerivAt q (field p (q t)) t) :
    HasDerivAt (fun s => W p (q s).1.1) (W p (q t).1.1 * (q t).1.2) t :=
  (((hasDerivAt_u hq).exp).const_mul |p|).congr_deriv (by unfold W; ring)

lemma hasDerivAt_twiceH {X p : ℝ} {q : ℝ → State} {t : ℝ}
    (hq : HasDerivAt q (field p (q t)) t) :
    HasDerivAt (fun s => twiceH X p (q s)) 0 t := by
  have hv := hasDerivAt_v hq
  have hw := hasDerivAt_w hq
  have hz := hasDerivAt_z hq
  have hW := hasDerivAt_W_comp hq
  have hB := hasDerivAt_B_comp hq
  have hd := (((hv.pow 2).add (hw.pow 2)).add_const (2 * X * p)).add
    ((hW.pow 2).mul ((hz.sin.pow 2).sub (hB.pow 2)))
  exact hd.congr_deriv (by
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]; ring)

lemma twiceH_const_Icc {X p a b : ℝ} {q : ℝ → State}
    (hq : ∀ t ∈ Icc a b, HasDerivAt q (field p (q t)) t) {t : ℝ} (ht : t ∈ Icc a b)
    (ha : a ≤ b) : twiceH X p (q t) = twiceH X p (q a) := by
  have hd : ∀ s ∈ Icc a b, HasDerivAt (fun r => twiceH X p (q r)) 0 s :=
    fun s hs => hasDerivAt_twiceH (hq s hs)
  have hcont : ContinuousOn (fun r => twiceH X p (q r)) (Icc a b) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun r => twiceH X p (q r)) (interior (Icc a b)) :=
    fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (fun r => twiceH X p (q r)) (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff
      (fun s hs => by rw [(hd s (interior_subset hs)).deriv])
  have hanti : AntitoneOn (fun r => twiceH X p (q r)) (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff
      (fun s hs => by rw [(hd s (interior_subset hs)).deriv])
  exact le_antisymm (hanti ⟨le_rfl, ha⟩ ht ht.1) (hmono ⟨le_rfl, ha⟩ ht ht.1)

lemma twiceH_const_Ico {X p b : ℝ} {q : ℝ → State}
    (hq : ∀ t ∈ Ico 0 b, HasDerivAt q (field p (q t)) t) {t : ℝ} (ht : t ∈ Ico 0 b) :
    twiceH X p (q t) = twiceH X p (q 0) :=
  twiceH_const_Icc (fun s hs => hq s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩) ⟨ht.1, le_rfl⟩ ht.1

/-! ### Energy in `(z, w)` and Grönwall vanishing lemma -/

noncomputable def Ez (p : ℝ) (q : State) : ℝ :=
  q.2.2 ^ 2 + W p q.1.1 ^ 2 * sin q.2.1 ^ 2

lemma Ez_nonneg (p : ℝ) (q : State) : 0 ≤ Ez p q := by
  unfold Ez; positivity

lemma hasDerivAt_Ez {p : ℝ} {q : ℝ → State} {t : ℝ} (hq : HasDerivAt q (field p (q t)) t) :
    HasDerivAt (fun s => Ez p (q s)) (2 * (q t).1.2 * W p (q t).1.1 ^ 2 * sin (q t).2.1 ^ 2) t := by
  have hw := hasDerivAt_w hq
  have hz := hasDerivAt_z hq
  have hW := hasDerivAt_W_comp hq
  have hd := (hw.pow 2).add ((hW.pow 2).mul (hz.sin.pow 2))
  exact hd.congr_deriv (by
    simp only [Pi.pow_apply, Pi.mul_apply]; ring)

lemma zw_eq_zero_right {p a b : ℝ} {q : ℝ → State}
    (hq : ∀ t ∈ Icc a b, HasDerivAt q (field p (q t)) t)
    (h0 : sin (q a).2.1 = 0 ∧ (q a).2.2 = 0) :
    ∀ t ∈ Icc a b, sin (q t).2.1 = 0 ∧ (q t).2.2 = 0 := by
  have hab : a ≤ b → ∀ t ∈ Icc a b, sin (q t).2.1 = 0 ∧ (q t).2.2 = 0 := by
    intro hle
    let f : ℝ → ℝ × ℝ := fun t => (sin (q t).2.1, (q t).2.2)
    let f' : ℝ → ℝ × ℝ := fun t =>
      ((q t).2.2 * cos (q t).2.1, - W p (q t).1.1 ^ 2 * sin (q t).2.1 * cos (q t).2.1)
    have hf' : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => sin (q s).2.1) ((q t).2.2 * cos (q t).2.1) t :=
        (hasDerivAt_z (hq t ht)).sin.congr_deriv (by ring)
      exact h1.prodMk (hasDerivAt_w (hq t ht))
    have hcont : ContinuousOn f (Icc a b) :=
      fun t ht => (hf' t ht).continuousAt.continuousWithinAt
    have hWcont : ContinuousOn (fun t => W p (q t).1.1 ^ 2) (Icc a b) := by
      intro t ht
      exact ((hasDerivAt_W_comp (hq t ht)).pow 2).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hWcont
    let K : ℝ := max 1 M
    have hK1 : 1 ≤ K := le_max_left 1 M
    have hbound : ∀ t ∈ Ico a b, ‖f' t‖ ≤ K * ‖f t‖ := by
      intro t ht
      have ht' : t ∈ Icc a b := Ico_subset_Icc_self ht
      have hWM : W p (q t).1.1 ^ 2 ≤ K := by
        have := hM t ht'
        rw [Real.norm_of_nonneg (sq_nonneg _)] at this
        exact le_trans this (le_max_right 1 M)
      have hK0 : 0 ≤ K := le_trans (by norm_num) hK1
      rw [Prod.norm_def, Prod.norm_def]
      refine max_le ?_ ?_
      · calc ‖(q t).2.2 * cos (q t).2.1‖
            = |(q t).2.2| * |cos (q t).2.1| := by rw [Real.norm_eq_abs, abs_mul]
          _ ≤ |(q t).2.2| * 1 := by gcongr; exact abs_cos_le_one _
          _ = |(q t).2.2| := mul_one _
          _ ≤ K * |(q t).2.2| := le_mul_of_one_le_left (abs_nonneg _) hK1
          _ ≤ K * max ‖sin (q t).2.1‖ ‖(q t).2.2‖ := by
              gcongr; rw [Real.norm_eq_abs]; exact le_max_right _ _
      · calc ‖- W p (q t).1.1 ^ 2 * sin (q t).2.1 * cos (q t).2.1‖
            = W p (q t).1.1 ^ 2 * |sin (q t).2.1| * |cos (q t).2.1| := by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
          _ ≤ W p (q t).1.1 ^ 2 * |sin (q t).2.1| * 1 := by gcongr; exact abs_cos_le_one _
          _ = W p (q t).1.1 ^ 2 * |sin (q t).2.1| := mul_one _
          _ ≤ K * |sin (q t).2.1| := by gcongr
          _ ≤ K * max ‖sin (q t).2.1‖ ‖(q t).2.2‖ := by
              gcongr; rw [Real.norm_eq_abs]; exact le_max_left _ _
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hcont (fun t ht => (hf' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [f, h0.1, h0.2]) hbound
    intro t ht
    have := hzero t ht
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  intro t ht
  exact hab (le_trans ht.1 ht.2) t ht

lemma zw_eq_zero_left {p a b : ℝ} {q : ℝ → State}
    (hq : ∀ t ∈ Icc a b, HasDerivAt q (field p (q t)) t)
    (h0 : sin (q b).2.1 = 0 ∧ (q b).2.2 = 0) :
    ∀ t ∈ Icc a b, sin (q t).2.1 = 0 ∧ (q t).2.2 = 0 := by
  intro t ht
  let f : ℝ → ℝ × ℝ := fun s => (sin (q (-s)).2.1, (q (-s)).2.2)
  let f' : ℝ → ℝ × ℝ := fun s =>
    (-((q (-s)).2.2 * cos (q (-s)).2.1),
     W p (q (-s)).1.1 ^ 2 * sin (q (-s)).2.1 * cos (q (-s)).2.1)
  have hf' : ∀ s ∈ Icc (-b) (-a), HasDerivAt f (f' s) s := by
    intro s hs
    have hms : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 : HasDerivAt (fun r => sin (q (-r)).2.1)
        (-((q (-s)).2.2 * cos (q (-s)).2.1)) s :=
      ((hasDerivAt_z (hq (-s) hms)).comp s (hasDerivAt_neg s)).sin.congr_deriv (by
        dsimp only [Function.comp_apply]; ring)
    have h2 : HasDerivAt (fun r => (q (-r)).2.2)
        (W p (q (-s)).1.1 ^ 2 * sin (q (-s)).2.1 * cos (q (-s)).2.1) s :=
      ((hasDerivAt_w (hq (-s) hms)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
    exact h1.prodMk h2
  have hcont : ContinuousOn f (Icc (-b) (-a)) :=
    fun s hs => (hf' s hs).continuousAt.continuousWithinAt
  have hWcont : ContinuousOn (fun s => W p (q (-s)).1.1 ^ 2) (Icc (-b) (-a)) := by
    intro s hs
    have hms : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact (((hasDerivAt_W_comp (hq (-s) hms)).comp s (hasDerivAt_neg s)).pow 2).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hWcont
  let K : ℝ := max 1 M
  have hK1 : 1 ≤ K := le_max_left 1 M
  have hbound : ∀ s ∈ Ico (-b) (-a), ‖f' s‖ ≤ K * ‖f s‖ := by
    intro s hs
    have hs' : s ∈ Icc (-b) (-a) := Ico_subset_Icc_self hs
    have hWM : W p (q (-s)).1.1 ^ 2 ≤ K := by
      have := hM s hs'
      rw [Real.norm_of_nonneg (sq_nonneg _)] at this
      exact le_trans this (le_max_right 1 M)
    have hK0 : 0 ≤ K := le_trans (by norm_num) hK1
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖-((q (-s)).2.2 * cos (q (-s)).2.1)‖
          = |(q (-s)).2.2| * |cos (q (-s)).2.1| := by rw [Real.norm_eq_abs, abs_neg, abs_mul]
        _ ≤ |(q (-s)).2.2| * 1 := by gcongr; exact abs_cos_le_one _
        _ = |(q (-s)).2.2| := mul_one _
        _ ≤ K * |(q (-s)).2.2| := le_mul_of_one_le_left (abs_nonneg _) hK1
        _ ≤ K * max ‖sin (q (-s)).2.1‖ ‖(q (-s)).2.2‖ := by
            gcongr; rw [Real.norm_eq_abs]; exact le_max_right _ _
    · calc ‖W p (q (-s)).1.1 ^ 2 * sin (q (-s)).2.1 * cos (q (-s)).2.1‖
          = W p (q (-s)).1.1 ^ 2 * |sin (q (-s)).2.1| * |cos (q (-s)).2.1| := by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
        _ ≤ W p (q (-s)).1.1 ^ 2 * |sin (q (-s)).2.1| * 1 := by gcongr; exact abs_cos_le_one _
        _ = W p (q (-s)).1.1 ^ 2 * |sin (q (-s)).2.1| := mul_one _
        _ ≤ K * |sin (q (-s)).2.1| := by gcongr
        _ ≤ K * max ‖sin (q (-s)).2.1‖ ‖(q (-s)).2.2‖ := by
            gcongr; rw [Real.norm_eq_abs]; exact le_max_left _ _
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hcont (fun s hs => (hf' s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [f, h0.1, h0.2]) hbound
  have hmt : -t ∈ Icc (-b) (-a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have := hzero (-t) hmt
  exact ⟨by simpa [f] using congrArg Prod.fst this, by simpa [f] using congrArg Prod.snd this⟩

lemma Ez_pos_of_sin_ne_zero {p b : ℝ} (hp : p ≠ 0) {q : ℝ → State}
    (hq : ∀ t ∈ Ico 0 b, HasDerivAt q (field p (q t)) t)
    (hsin : sin (q 0).2.1 ≠ 0) :
    ∀ t ∈ Ico 0 b, 0 < Ez p (q t) := by
  intro t ht
  by_contra hle
  push Not at hle
  have hEz0 : Ez p (q t) = 0 := le_antisymm hle (Ez_nonneg p (q t))
  have hWpos : 0 < W p (q t).1.1 ^ 2 := sq_pos_of_pos (W_pos hp _)
  have hzw : sin (q t).2.1 = 0 ∧ (q t).2.2 = 0 := by
    unfold Ez at hEz0
    have hsq_s : sin (q t).2.1 ^ 2 = 0 := by
      nlinarith only [hEz0, hWpos, sq_nonneg (q t).2.2, sq_nonneg (sin (q t).2.1)]
    have hsq_w : (q t).2.2 ^ 2 = 0 := by
      nlinarith only [hEz0, hWpos, hsq_s]
    exact ⟨sq_eq_zero_iff.mp hsq_s, sq_eq_zero_iff.mp hsq_w⟩
  have := zw_eq_zero_left (fun s hs => hq s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩) hzw 0 ⟨le_rfl, ht.1⟩
  exact hsin this.1

/-! ### Part 2: `Bad 0 0` -/

lemma abs_sin_freq_ge {k : ℕ} {u : ℝ} (h1 : (k : ℝ) * T ≤ u) (h2 : u ≤ (k : ℝ) * T + T / 2) :
    (2 / T) * (u - (k : ℝ) * T) ≤ |sin (freq * u)| := by
  set s := u - (k : ℝ) * T with hs_def
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ T / 2 := by linarith
  have heq : sin (freq * u) = (-1 : ℝ) ^ (k : ℤ) * sin (freq * s) := by
    have : u = s + ((k : ℤ) : ℝ) * T := by push_cast; linarith
    rw [this]; exact B_add_int_mul_T s (k : ℤ)
  rw [heq, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have harg0 : 0 ≤ freq * s := mul_nonneg freq_pos.le hs0
  have harg1 : freq * s ≤ π / 2 := by
    calc freq * s ≤ freq * (T / 2) := mul_le_mul_of_nonneg_left hs1 freq_pos.le
      _ = (freq * T) / 2 := by ring
      _ = π / 2 := by rw [freq_mul_T]
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith [pi_pos]))]
  calc (2 / T) * s = (2 / π) * (freq * s) := by unfold freq; field_simp [T_pos.ne', pi_pos.ne']
    _ ≤ sin (freq * s) := Real.mul_le_sin harg0 harg1

lemma abs_sin_freq_ge_right {k : ℕ} {u : ℝ}
    (h1 : (k : ℝ) * T + T / 2 ≤ u) (h2 : u ≤ ((k + 1 : ℕ) : ℝ) * T) :
    (2 / T) * (((k + 1 : ℕ) : ℝ) * T - u) ≤ |sin (freq * u)| := by
  set s := ((k + 1 : ℕ) : ℝ) * T - u with hs_def
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ T / 2 := by push_cast at hs_def ⊢; linarith
  have heq : sin (freq * u) = (-1 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * (-sin (freq * s)) := by
    have : u = (-s) + (((k + 1 : ℕ) : ℤ) : ℝ) * T := by push_cast at hs_def ⊢; linarith only [hs_def]
    rw [this]
    have h := B_add_int_mul_T (-s) ((k + 1 : ℕ) : ℤ)
    unfold B at h
    rw [h, mul_neg, sin_neg]
  rw [heq, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_neg]
  have harg0 : 0 ≤ freq * s := mul_nonneg freq_pos.le hs0
  have harg1 : freq * s ≤ π / 2 := by
    calc freq * s ≤ freq * (T / 2) := mul_le_mul_of_nonneg_left hs1 freq_pos.le
      _ = (freq * T) / 2 := by ring
      _ = π / 2 := by rw [freq_mul_T]
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith [pi_pos]))]
  calc (2 / T) * s = (2 / π) * (freq * s) := by unfold freq; field_simp [T_pos.ne', pi_pos.ne']
    _ ≤ sin (freq * s) := Real.mul_le_sin harg0 harg1

lemma mvt_log_bound {u v : ℝ → ℝ} {a b c d M : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hM : 0 < M)
    (hdu : ∀ t ∈ Icc a b, HasDerivAt u (v t) t)
    (hs : ∀ t ∈ Icc a b, c ≤ u t ∧ u t ≤ d)
    (hv : ∀ t ∈ Icc a b, M * u t ≤ v t) :
    b - a ≤ (log d - log c) / M := by
  by_cases heq : a = b
  · subst heq; simp; exact div_nonneg (sub_nonneg.mpr (log_le_log hc (le_trans (hs a ⟨le_rfl, le_rfl⟩).1 (hs a ⟨le_rfl, le_rfl⟩).2))) hM.le
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hdlog : ∀ t ∈ Icc a b, HasDerivAt (fun r => log (u r)) (v t / u t) t := by
    intro t ht
    exact (Real.hasDerivAt_log (lt_of_lt_of_le hc (hs t ht).1).ne').comp t (hdu t ht) |>.congr_deriv (by ring)
  have hcont : ContinuousOn (fun r => log (u r)) (Icc a b) :=
    fun t ht => (hdlog t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun r => log (u r)) (Ioo a b) :=
    fun t ht => (hdlog t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun r => log (u r))
    (fun r => v r / u r) hlt hcont (fun t ht => hdlog t (Ioo_subset_Icc_self ht))
  have hξ' : ξ ∈ Icc a b := Ioo_subset_Icc_self hξ
  have huξ : 0 < u ξ := lt_of_lt_of_le hc (hs ξ hξ').1
  have hge : M ≤ v ξ / u ξ := (le_div_iff₀ huξ).mpr (hv ξ hξ')
  have hmul : M * (b - a) ≤ log (u b) - log (u a) := by
    rw [hslope] at hge
    rwa [le_div_iff₀ (sub_pos.mpr hlt)] at hge
  have hlog_le : log (u b) - log (u a) ≤ log d - log c := by
    have h1 := log_le_log (lt_of_lt_of_le hc (hs b ⟨hab, le_rfl⟩).1) (hs b ⟨hab, le_rfl⟩).2
    have h2 := log_le_log hc (hs a ⟨le_rfl, hab⟩).1
    linarith
  exact (le_div_iff₀' hM).mpr (le_trans hmul hlog_le)

lemma time_in_half_left {u v : ℝ → ℝ} {t₁ t₂ : ℝ} {k : ℕ}
    (ht : t₁ ≤ t₂)
    (hdu : ∀ t ∈ Icc t₁ t₂, HasDerivAt u (v t) t)
    (hu_lo : ∀ t ∈ Icc t₁ t₂, (k : ℝ) * T ≤ u t)
    (hu_hi : ∀ t ∈ Icc t₁ t₂, u t ≤ (k : ℝ) * T + T / 2)
    (hv1 : ∀ t ∈ Icc t₁ t₂, 1 ≤ v t)
    (hv2 : ∀ t ∈ Icc t₁ t₂, exp (u t) * |sin (freq * u t)| ≤ v t) :
    t₂ - t₁ ≤ (T / 2 + (k : ℝ) * T ^ 2 / 2) * exp (-((k : ℝ) * T)) := by
  set s₀ := T / (2 * exp ((k : ℝ) * T)) with hs0_def
  have hT := T_pos
  have hs0_pos : 0 < s₀ := by positivity
  have hexp_ge1 : 1 ≤ exp ((k : ℝ) * T) := one_le_exp (by positivity)
  have hs0_le : s₀ ≤ T / 2 := by
    rw [hs0_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hmono : MonotoneOn u (Icc t₁ t₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
      (fun t ht => (hdu t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdu t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hdu t (interior_subset ht)).deriv]
        linarith [hv1 t (interior_subset ht)])
  have hlog_piece : ∀ a b : ℝ, t₁ ≤ a → a ≤ b → b ≤ t₂ →
      (k : ℝ) * T + s₀ ≤ u a →
      b - a ≤ ((k : ℝ) * T ^ 2 / 2) * exp (-((k : ℝ) * T)) := by
    intro a b hta hab hbt hua
    have hsub : ∀ t ∈ Icc a b, t ∈ Icc t₁ t₂ := fun t h => ⟨le_trans hta h.1, le_trans h.2 hbt⟩
    have hm := mvt_log_bound (u := fun t => u t - (k : ℝ) * T) (v := v)
      (a := a) (b := b) (c := s₀) (d := T / 2) (M := (2 / T) * exp ((k : ℝ) * T))
      hab hs0_pos (by positivity)
      (fun t h => (hdu t (hsub t h)).sub_const ((k : ℝ) * T))
      (fun t h => ⟨by
          have := hmono ⟨hta, le_trans hab hbt⟩ (hsub t h) h.1
          linarith,
        by linarith [hu_hi t (hsub t h)]⟩)
      (fun t h => by
        have hst := hsub t h
        have hs_abs := abs_sin_freq_ge (hu_lo t hst) (hu_hi t hst)
        have hexp_mono : exp ((k : ℝ) * T) ≤ exp (u t) := exp_le_exp.mpr (hu_lo t hst)
        calc (2 / T) * exp ((k : ℝ) * T) * (u t - (k : ℝ) * T)
            = exp ((k : ℝ) * T) * ((2 / T) * (u t - (k : ℝ) * T)) := by ring
          _ ≤ exp (u t) * |sin (freq * u t)| :=
              mul_le_mul hexp_mono hs_abs (by
                have : 0 ≤ u t - (k : ℝ) * T := by linarith [hu_lo t hst]
                positivity) (exp_pos _).le
          _ ≤ v t := hv2 t hst)
    have hlog_eq : log (T / 2) - log s₀ = (k : ℝ) * T := by
      rw [hs0_def, ← log_div (by positivity) (by positivity)]
      have : (T / 2) / (T / (2 * exp ((k : ℝ) * T))) = exp ((k : ℝ) * T) := by
        field_simp [hT.ne', (exp_pos _).ne']
      rw [this, log_exp]
    rw [hlog_eq] at hm
    calc b - a ≤ (k : ℝ) * T / ((2 / T) * exp ((k : ℝ) * T)) := hm
      _ = ((k : ℝ) * T ^ 2 / 2) * exp (-((k : ℝ) * T)) := by
          rw [exp_neg]; field_simp [hT.ne', (exp_pos _).ne']
  have hlin_piece : ∀ a b : ℝ, t₁ ≤ a → a ≤ b → b ≤ t₂ →
      u b ≤ (k : ℝ) * T + s₀ →
      b - a ≤ (T / 2) * exp (-((k : ℝ) * T)) := by
    intro a b hta hab hbt hub
    have hsub : ∀ t ∈ Icc a b, t ∈ Icc t₁ t₂ := fun t h => ⟨le_trans hta h.1, le_trans h.2 hbt⟩
    have hm : 1 * (b - a) ≤ u b - u a := by
      by_cases heq : a = b
      · subst heq; simp
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u v (lt_of_le_of_ne hab heq)
        (fun t h => (hdu t (hsub t h)).continuousAt.continuousWithinAt)
        (fun t h => hdu t (hsub t (Ioo_subset_Icc_self h)))
      have hge := hv1 ξ (hsub ξ (Ioo_subset_Icc_self hξ))
      rw [hslope, le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne hab heq))] at hge
      exact hge
    have hua := hu_lo a (hsub a ⟨le_rfl, hab⟩)
    calc b - a ≤ s₀ := by linarith
      _ = (T / 2) * exp (-((k : ℝ) * T)) := by rw [hs0_def, exp_neg]; ring
  by_cases h1 : u t₂ ≤ (k : ℝ) * T + s₀
  · have := hlin_piece t₁ t₂ le_rfl ht le_rfl h1
    have : 0 ≤ ((k : ℝ) * T ^ 2 / 2) * exp (-((k : ℝ) * T)) := by positivity
    linarith
  by_cases h2 : (k : ℝ) * T + s₀ ≤ u t₁
  · have := hlog_piece t₁ t₂ le_rfl ht le_rfl h2
    have : 0 ≤ (T / 2) * exp (-((k : ℝ) * T)) := by positivity
    linarith
  push Not at h1 h2
  have hcont : ContinuousOn u (Icc t₁ t₂) :=
    fun t h => (hdu t h).continuousAt.continuousWithinAt
  obtain ⟨tm, htm, hutm⟩ := intermediate_value_Icc ht hcont ⟨h2.le, h1.le⟩
  have hp1 := hlin_piece t₁ tm le_rfl htm.1 htm.2 hutm.le
  have hp2 := hlog_piece tm t₂ htm.1 htm.2 le_rfl hutm.ge
  linarith

lemma time_in_half_right {u v : ℝ → ℝ} {t₁ t₂ : ℝ} {k : ℕ}
    (ht : t₁ ≤ t₂)
    (hdu : ∀ t ∈ Icc t₁ t₂, HasDerivAt u (v t) t)
    (hu_lo : ∀ t ∈ Icc t₁ t₂, (k : ℝ) * T + T / 2 ≤ u t)
    (hu_hi : ∀ t ∈ Icc t₁ t₂, u t ≤ ((k + 1 : ℕ) : ℝ) * T)
    (hv1 : ∀ t ∈ Icc t₁ t₂, 1 ≤ v t)
    (hv2 : ∀ t ∈ Icc t₁ t₂, exp (u t) * |sin (freq * u t)| ≤ v t) :
    t₂ - t₁ ≤ (T / 2 + (k : ℝ) * T ^ 2 / 2) * exp (-((k : ℝ) * T)) := by
  set s₀ := T / (2 * exp ((k : ℝ) * T)) with hs0_def
  have hT := T_pos
  have hs0_pos : 0 < s₀ := by positivity
  have hexp_ge1 : 1 ≤ exp ((k : ℝ) * T) := one_le_exp (by positivity)
  have hs0_le : s₀ ≤ T / 2 := by
    rw [hs0_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hmono : MonotoneOn u (Icc t₁ t₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
      (fun t ht => (hdu t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdu t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hdu t (interior_subset ht)).deriv]
        linarith [hv1 t (interior_subset ht)])
  have hlog_piece : ∀ a b : ℝ, t₁ ≤ a → a ≤ b → b ≤ t₂ →
      u b ≤ ((k + 1 : ℕ) : ℝ) * T - s₀ →
      b - a ≤ ((k : ℝ) * T ^ 2 / 2) * exp (-((k : ℝ) * T)) := by
    intro a b hta hab hbt hub
    have hsub : ∀ t ∈ Icc a b, t ∈ Icc t₁ t₂ := fun t h => ⟨le_trans hta h.1, le_trans h.2 hbt⟩
    by_cases heq : a = b
    · subst heq; simp; positivity
    have hlt : a < b := lt_of_le_of_ne hab heq
    set s : ℝ → ℝ := fun t => ((k + 1 : ℕ) : ℝ) * T - u t
    have hds : ∀ t ∈ Icc a b, HasDerivAt (fun r => -log (s r)) (v t / s t) t := by
      intro t h
      have hst := hsub t h
      have hs_ge : s₀ ≤ s t := by
        have := hmono hst ⟨le_trans hta hab, hbt⟩ h.2
        linarith
      have h1 : HasDerivAt s (-v t) t :=
        (hdu t hst).const_sub (((k + 1 : ℕ) : ℝ) * T)
      exact (((Real.hasDerivAt_log (lt_of_lt_of_le hs0_pos hs_ge).ne').comp t h1).neg).congr_deriv (by
        field_simp [(lt_of_lt_of_le hs0_pos hs_ge).ne'])
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun r => -log (s r))
      (fun r => v r / s r) hlt
      (fun t h => (hds t h).continuousAt.continuousWithinAt)
      (fun t h => hds t (Ioo_subset_Icc_self h))
    have hξ' := hsub ξ (Ioo_subset_Icc_self hξ)
    have hs_ge : s₀ ≤ s ξ := by
      have := hmono hξ' ⟨le_trans hta hab, hbt⟩ hξ.2.le
      linarith
    have hs_pos : 0 < s ξ := lt_of_lt_of_le hs0_pos hs_ge
    have hs_abs := abs_sin_freq_ge_right (hu_lo ξ hξ') (hu_hi ξ hξ')
    have hexp_mono : exp ((k : ℝ) * T) ≤ exp (u ξ) :=
      exp_le_exp.mpr (by linarith [hu_lo ξ hξ'])
    have hv_ge : (2 / T) * exp ((k : ℝ) * T) * s ξ ≤ v ξ := by
      calc (2 / T) * exp ((k : ℝ) * T) * s ξ
          = exp ((k : ℝ) * T) * ((2 / T) * s ξ) := by ring
        _ ≤ exp (u ξ) * |sin (freq * u ξ)| :=
            mul_le_mul hexp_mono hs_abs (by positivity) (exp_pos _).le
        _ ≤ v ξ := hv2 ξ hξ'
    have hdiv_ge : (2 / T) * exp ((k : ℝ) * T) ≤ v ξ / s ξ := (le_div_iff₀ hs_pos).mpr hv_ge
    rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hdiv_ge
    have hdiff_le : (-log (s b)) - (-log (s a)) ≤ (k : ℝ) * T := by
      have hsa_le : s a ≤ T / 2 := by
        have := hu_lo a (hsub a ⟨le_rfl, hab⟩)
        change ((k + 1 : ℕ) : ℝ) * T - u a ≤ T / 2
        push_cast; linarith
      have hsb_ge : s₀ ≤ s b := by linarith
      have h1 := log_le_log hs0_pos hsb_ge
      have h2 := log_le_log (lt_of_lt_of_le hs0_pos (by
        have := hmono (hsub a ⟨le_rfl, hab⟩) ⟨le_trans hta hab, hbt⟩ hab; linarith)) hsa_le
      have hlog_eq : log (T / 2) - log s₀ = (k : ℝ) * T := by
        rw [hs0_def, ← log_div (by positivity) (by positivity)]
        have : (T / 2) / (T / (2 * exp ((k : ℝ) * T))) = exp ((k : ℝ) * T) := by
          field_simp [hT.ne', (exp_pos _).ne']
        rw [this, log_exp]
      linarith
    have hmul : (2 / T) * exp ((k : ℝ) * T) * (b - a) ≤ (k : ℝ) * T := le_trans hdiv_ge hdiff_le
    calc b - a ≤ (k : ℝ) * T / ((2 / T) * exp ((k : ℝ) * T)) := (le_div_iff₀' (by positivity)).mpr hmul
      _ = ((k : ℝ) * T ^ 2 / 2) * exp (-((k : ℝ) * T)) := by
          rw [exp_neg]; field_simp [hT.ne', (exp_pos _).ne']
  have hlin_piece : ∀ a b : ℝ, t₁ ≤ a → a ≤ b → b ≤ t₂ →
      ((k + 1 : ℕ) : ℝ) * T - s₀ ≤ u a →
      b - a ≤ (T / 2) * exp (-((k : ℝ) * T)) := by
    intro a b hta hab hbt hua
    have hsub : ∀ t ∈ Icc a b, t ∈ Icc t₁ t₂ := fun t h => ⟨le_trans hta h.1, le_trans h.2 hbt⟩
    have hm : 1 * (b - a) ≤ u b - u a := by
      by_cases heq : a = b
      · subst heq; simp
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u v (lt_of_le_of_ne hab heq)
        (fun t h => (hdu t (hsub t h)).continuousAt.continuousWithinAt)
        (fun t h => hdu t (hsub t (Ioo_subset_Icc_self h)))
      have hge := hv1 ξ (hsub ξ (Ioo_subset_Icc_self hξ))
      rw [hslope, le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne hab heq))] at hge
      exact hge
    have hub := hu_hi b (hsub b ⟨hab, le_rfl⟩)
    calc b - a ≤ s₀ := by linarith
      _ = (T / 2) * exp (-((k : ℝ) * T)) := by rw [hs0_def, exp_neg]; ring
  by_cases h1 : ((k + 1 : ℕ) : ℝ) * T - s₀ ≤ u t₁
  · have := hlin_piece t₁ t₂ le_rfl ht le_rfl h1
    have : 0 ≤ ((k : ℝ) * T ^ 2 / 2) * exp (-((k : ℝ) * T)) := by positivity
    linarith
  by_cases h2 : u t₂ ≤ ((k + 1 : ℕ) : ℝ) * T - s₀
  · have := hlog_piece t₁ t₂ le_rfl ht le_rfl h2
    have : 0 ≤ (T / 2) * exp (-((k : ℝ) * T)) := by positivity
    linarith
  push Not at h1 h2
  have hcont : ContinuousOn u (Icc t₁ t₂) :=
    fun t h => (hdu t h).continuousAt.continuousWithinAt
  obtain ⟨tm, htm, hutm⟩ := intermediate_value_Icc ht hcont ⟨h1.le, h2.le⟩
  have hp1 := hlog_piece t₁ tm le_rfl htm.1 htm.2 hutm.le
  have hp2 := hlin_piece tm t₂ htm.1 htm.2 le_rfl hutm.ge
  linarith

lemma time_in_period {u v : ℝ → ℝ} {t₁ t₂ : ℝ} {k : ℕ}
    (ht : t₁ ≤ t₂)
    (hdu : ∀ t ∈ Icc t₁ t₂, HasDerivAt u (v t) t)
    (hu_lo : ∀ t ∈ Icc t₁ t₂, (k : ℝ) * T ≤ u t)
    (hu_hi : ∀ t ∈ Icc t₁ t₂, u t ≤ ((k + 1 : ℕ) : ℝ) * T)
    (hv1 : ∀ t ∈ Icc t₁ t₂, 1 ≤ v t)
    (hv2 : ∀ t ∈ Icc t₁ t₂, exp (u t) * |sin (freq * u t)| ≤ v t) :
    t₂ - t₁ ≤ 4 * ((2 : ℝ) / 5) ^ k := by
  have hT := T_pos
  have hT2 := T_lt_two
  have hstep : t₂ - t₁ ≤ (T + (k : ℝ) * T ^ 2) * exp (-((k : ℝ) * T)) := by
    by_cases h1 : u t₂ ≤ (k : ℝ) * T + T / 2
    · have := time_in_half_left ht hdu hu_lo
        (fun t h => by
          have hmono : MonotoneOn u (Icc t₁ t₂) :=
            monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
              (fun s hs => (hdu s hs).continuousAt.continuousWithinAt)
              (fun s hs => (hdu s (interior_subset hs)).differentiableAt.differentiableWithinAt)
              (fun s hs => by rw [(hdu s (interior_subset hs)).deriv]; linarith [hv1 s (interior_subset hs)])
          exact le_trans (hmono h ⟨ht, le_rfl⟩ h.2) h1) hv1 hv2
      have : 0 ≤ (T / 2 + (k : ℝ) * T ^ 2 / 2) * exp (-((k : ℝ) * T)) := by positivity
      linarith
    by_cases h2 : (k : ℝ) * T + T / 2 ≤ u t₁
    · have := time_in_half_right ht hdu
        (fun t h => by
          have hmono : MonotoneOn u (Icc t₁ t₂) :=
            monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
              (fun s hs => (hdu s hs).continuousAt.continuousWithinAt)
              (fun s hs => (hdu s (interior_subset hs)).differentiableAt.differentiableWithinAt)
              (fun s hs => by rw [(hdu s (interior_subset hs)).deriv]; linarith [hv1 s (interior_subset hs)])
          exact le_trans h2 (hmono ⟨le_rfl, ht⟩ h h.1)) hu_hi hv1 hv2
      have : 0 ≤ (T / 2 + (k : ℝ) * T ^ 2 / 2) * exp (-((k : ℝ) * T)) := by positivity
      linarith
    push Not at h1 h2
    have hcont : ContinuousOn u (Icc t₁ t₂) :=
      fun t h => (hdu t h).continuousAt.continuousWithinAt
    obtain ⟨tm, htm, hutm⟩ := intermediate_value_Icc ht hcont ⟨h2.le, h1.le⟩
    have hmono : MonotoneOn u (Icc t₁ t₂) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) hcont
        (fun s hs => (hdu s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hdu s (interior_subset hs)).deriv]; linarith [hv1 s (interior_subset hs)])
    have hp1 := time_in_half_left htm.1
      (fun s hs => hdu s ⟨hs.1, le_trans hs.2 htm.2⟩)
      (fun s hs => hu_lo s ⟨hs.1, le_trans hs.2 htm.2⟩)
      (fun s hs => by rw [← hutm]; exact hmono ⟨hs.1, le_trans hs.2 htm.2⟩ htm hs.2)
      (fun s hs => hv1 s ⟨hs.1, le_trans hs.2 htm.2⟩)
      (fun s hs => hv2 s ⟨hs.1, le_trans hs.2 htm.2⟩)
    have hp2 := time_in_half_right htm.2
      (fun s hs => hdu s ⟨le_trans htm.1 hs.1, hs.2⟩)
      (fun s hs => by rw [← hutm]; exact hmono htm ⟨le_trans htm.1 hs.1, hs.2⟩ hs.1)
      (fun s hs => hu_hi s ⟨le_trans htm.1 hs.1, hs.2⟩)
      (fun s hs => hv1 s ⟨le_trans htm.1 hs.1, hs.2⟩)
      (fun s hs => hv2 s ⟨le_trans htm.1 hs.1, hs.2⟩)
    linarith
  have hpoly : T + (k : ℝ) * T ^ 2 ≤ 4 * (2 : ℝ) ^ k := by
    have hTsq : T ^ 2 ≤ 4 := by nlinarith only [hT, hT2]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : T + (k : ℝ) * T ^ 2 ≤ 2 + 4 * (k : ℝ) := by nlinarith only [hT2, hTsq, hk_nn]
    have h2 : ∀ n : ℕ, 2 + 4 * (n : ℝ) ≤ 4 * (2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ m ih =>
        cases m with
        | zero => norm_num
        | succ r =>
          push_cast at ih ⊢
          rw [pow_succ]
          nlinarith only [ih, show (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) by exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)]
    exact le_trans h1 (h2 k)
  have hexp_bound : exp (-((k : ℝ) * T)) ≤ ((1 : ℝ) / 5) ^ k := by
    rw [exp_neg, Real.exp_nat_mul]
    rw [show ((1 : ℝ) / 5) ^ k = ((5 : ℝ) ^ k)⁻¹ by rw [one_div, inv_pow]]
    gcongr
    exact exp_T_gt_5.le
  calc t₂ - t₁ ≤ (T + (k : ℝ) * T ^ 2) * exp (-((k : ℝ) * T)) := hstep
    _ ≤ (4 * (2 : ℝ) ^ k) * ((1 : ℝ) / 5) ^ k :=
        mul_le_mul hpoly hexp_bound (exp_pos _).le (by positivity)
    _ = 4 * ((2 : ℝ) / 5) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num

lemma bad_zero_zero : Bad 0 0 := by
  refine ⟨1, 0, 1, 0, ?_, 12, by norm_num, ?_⟩
  · unfold twiceH W B; norm_num
  · rintro ⟨q, hq0, hq⟩
    have hzw : ∀ t ∈ Icc (0 : ℝ) 12, sin (q t).2.1 = 0 ∧ (q t).2.2 = 0 :=
      zw_eq_zero_right hq (by simp [hq0])
    set u : ℝ → ℝ := fun t => (q t).1.1
    set v : ℝ → ℝ := fun t => (q t).1.2
    have hdu : ∀ t ∈ Icc (0 : ℝ) 12, HasDerivAt u (v t) t := fun t ht => hasDerivAt_u (hq t ht)
    have hvs : ∀ t ∈ Icc (0 : ℝ) 12, v t ^ 2 = 1 + exp (2 * u t) * sin (freq * u t) ^ 2 := by
      intro t ht
      have hc := twiceH_const_Icc (X := 0) hq ht (by norm_num)
      unfold twiceH W B at hc
      have h0 := hzw t ht
      have hq0' : twiceH 0 1 (q 0) = 1 := by simp [hq0, twiceH, W, B]
      have hW2 : (|(1 : ℝ)| * exp (u t)) ^ 2 = exp (2 * u t) := by
        simp [sq, ← exp_add, two_mul]
      rw [h0.1, h0.2, hW2] at hc
      rw [show (|(1 : ℝ)| * exp (u 0)) ^ 2 = 1 by simp [hq0, u]] at hc
      simp [hq0] at hc
      linarith only [hc]
    have hv1 : ∀ t ∈ Icc (0 : ℝ) 12, 1 ≤ v t := by
      intro t ht
      have hvsq : 1 ≤ v t ^ 2 := by
        rw [hvs t ht]; linarith [mul_nonneg (exp_pos (2 * u t)).le (sq_nonneg (sin (freq * u t)))]
      have hpos : 0 < v t := by
        by_contra hle; push Not at hle
        have hcont : ContinuousOn v (Icc 0 t) :=
          fun s hs => (hasDerivAt_v (hq s ⟨hs.1, le_trans hs.2 ht.2⟩)).continuousAt.continuousWithinAt
        have hv0 : v 0 = 1 := by simp [v, hq0]
        obtain ⟨s, hs, hvs0⟩ := intermediate_value_Icc' ht.1 hcont ⟨hle, by linarith⟩
        have := hvs s ⟨hs.1, le_trans hs.2 ht.2⟩
        rw [hvs0] at this
        linarith [mul_nonneg (exp_pos (2 * u s)).le (sq_nonneg (sin (freq * u s)))]
      nlinarith
    have hv2 : ∀ t ∈ Icc (0 : ℝ) 12, exp (u t) * |sin (freq * u t)| ≤ v t := by
      intro t ht
      have h1 := hvs t ht
      have h2 : (exp (u t) * |sin (freq * u t)|) ^ 2 = exp (2 * u t) * sin (freq * u t) ^ 2 := by
        rw [mul_pow, sq_abs, sq (exp (u t)), ← exp_add, two_mul]
      have hv_pos : 0 ≤ v t := by linarith [hv1 t ht]
      nlinarith [mul_nonneg (exp_pos (u t)).le (abs_nonneg (sin (freq * u t)))]
    have hcontu : ContinuousOn u (Icc (0 : ℝ) 12) :=
      fun t ht => (hdu t ht).continuousAt.continuousWithinAt
    have hmonou : MonotoneOn u (Icc (0 : ℝ) 12) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 12) hcontu
        (fun t ht => (hdu t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hdu t (interior_subset ht)).deriv]; linarith [hv1 t (interior_subset ht)])
    obtain ⟨N, hN⟩ := exists_nat_gt (u 12 / T)
    have hu12_lt : u 12 < (N : ℝ) * T := (div_lt_iff₀ T_pos).mp hN
    let a : ℕ → ℝ := fun k =>
      if (k : ℝ) * T ≤ u 12 then sInf {t ∈ Icc (0 : ℝ) 12 | (k : ℝ) * T ≤ u t} else 12
    have ha_mem : ∀ k : ℕ, a k ∈ Icc (0 : ℝ) 12 := by
      intro k
      by_cases hk : (k : ℝ) * T ≤ u 12
      · simp only [a, hk, ↓reduceIte]
        have hne : {t ∈ Icc (0 : ℝ) 12 | (k : ℝ) * T ≤ u t}.Nonempty :=
          ⟨12, ⟨by norm_num, le_rfl⟩, hk⟩
        have hcl : IsClosed {t ∈ Icc (0 : ℝ) 12 | (k : ℝ) * T ≤ u t} :=
          hcontu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        exact (hcl.csInf_mem hne (isCompact_Icc.bddBelow.mono (fun _ h => h.1))).1
      · simp [a, hk]
    have ha_val : ∀ k : ℕ, (k : ℝ) * T ≤ u 12 → u (a k) = (k : ℝ) * T := by
      intro k hk
      simp only [a, hk, ↓reduceIte]
      set S := {t ∈ Icc (0 : ℝ) 12 | (k : ℝ) * T ≤ u t}
      have hne : S.Nonempty := ⟨12, ⟨by norm_num, le_rfl⟩, hk⟩
      have hcl : IsClosed S := hcontu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hmem := hcl.csInf_mem hne (isCompact_Icc.bddBelow.mono (fun _ h => h.1))
      apply le_antisymm _ hmem.2
      by_contra hgt; push Not at hgt
      have hu0 : u 0 = 0 := by simp [u, hq0]
      have h0le : (0 : ℝ) ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) T_pos.le
      obtain ⟨s, hs, hus⟩ := intermediate_value_Icc hmem.1.1 (hcontu.mono (fun _ h => ⟨h.1, le_trans h.2 hmem.1.2⟩)) ⟨by linarith, hgt.le⟩
      have hsS : s ∈ S := ⟨⟨hs.1, le_trans hs.2 hmem.1.2⟩, hus.ge⟩
      have hle : sInf S ≤ s := csInf_le (isCompact_Icc.bddBelow.mono (fun _ h => h.1)) hsS
      have hlt : s < sInf S := by
        by_contra hge; push Not at hge
        have := le_antisymm hs.2 hge
        rw [this] at hus; linarith
      linarith
    have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := by
      intro k
      by_cases hk1 : ((k + 1 : ℕ) : ℝ) * T ≤ u 12
      · have hk : (k : ℝ) * T ≤ u 12 := by push_cast at hk1; linarith [T_pos]
        simp only [a, hk, hk1, ↓reduceIte]
        exact csInf_le_csInf (isCompact_Icc.bddBelow.mono (fun _ h => h.1))
          ⟨12, ⟨by norm_num, le_rfl⟩, hk1⟩
          (fun t ht => ⟨ht.1, by push_cast at ht; linarith [ht.2, T_pos]⟩)
      · simp only [a, hk1, ↓reduceIte]
        exact (ha_mem k).2
    have ha0 : a 0 = 0 := by
      have h0 : ((0 : ℕ) : ℝ) * T ≤ u 12 := by
        have hu0 : u 0 = 0 := by simp [u, hq0]
        have := hmonou ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) ≤ 12)
        simpa [hu0] using this
      simp only [a, h0, ↓reduceIte]
      have hbdd : BddBelow {t ∈ Icc (0 : ℝ) 12 | ((0 : ℕ) : ℝ) * T ≤ u t} :=
        isCompact_Icc.bddBelow.mono (fun _ h => h.1)
      have ha0_nn : 0 ≤ a 0 := (ha_mem 0).1
      simp only [a, h0, ↓reduceIte] at ha0_nn
      apply le_antisymm _ ha0_nn
      exact csInf_le hbdd ⟨⟨le_rfl, by norm_num⟩, by simp [u, hq0]⟩
    have haN : a N = 12 := by
      have : ¬ ((N : ℝ) * T ≤ u 12) := not_le.mpr hu12_lt
      simp [a, this]
    have hsum_step : ∀ k : ℕ, a (k + 1) - a k ≤ 4 * ((2 : ℝ) / 5) ^ k := by
      intro k
      by_cases hk : (k : ℝ) * T ≤ u 12
      · have hu_ak := ha_val k hk
        have hu_ak1 : u (a (k + 1)) ≤ ((k + 1 : ℕ) : ℝ) * T := by
          by_cases hk1 : ((k + 1 : ℕ) : ℝ) * T ≤ u 12
          · exact (ha_val (k + 1) hk1).le
          · simp only [a, hk1, ↓reduceIte]; linarith
        have hsub : ∀ t ∈ Icc (a k) (a (k + 1)), t ∈ Icc (0 : ℝ) 12 :=
          fun t h => ⟨le_trans (ha_mem k).1 h.1, le_trans h.2 (ha_mem (k + 1)).2⟩
        exact time_in_period (ha_mono k)
          (fun t h => hdu t (hsub t h))
          (fun t h => by rw [← hu_ak]; exact hmonou (ha_mem k) (hsub t h) h.1)
          (fun t h => le_trans (hmonou (hsub t h) (ha_mem (k + 1)) h.2) hu_ak1)
          (fun t h => hv1 t (hsub t h))
          (fun t h => hv2 t (hsub t h))
      · have hk1 : ¬ (((k + 1 : ℕ) : ℝ) * T ≤ u 12) := by push_cast; linarith [T_pos]
        have h1 : a (k + 1) = 12 := if_neg hk1
        have h2 : a k = 12 := if_neg hk
        rw [h1, h2, sub_self]
        positivity
    have htele : a N - a 0 = ∑ k ∈ Finset.range N, (a (k + 1) - a k) := by
      exact (Finset.sum_range_sub a N).symm
    have hle1 : (12 : ℝ) ≤ ∑ k ∈ Finset.range N, 4 * ((2 : ℝ) / 5) ^ k := by
      have h12 : (12 : ℝ) = a N - a 0 := by rw [haN, ha0]; norm_num
      rw [h12, htele]
      exact Finset.sum_le_sum fun k _ => hsum_step k
    have hgeom : ∑ k ∈ Finset.range N, 4 * ((2 : ℝ) / 5) ^ k ≤ 20 / 3 := by
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) / 5 ≠ 1)]
      have hpow : (0 : ℝ) ≤ ((2 : ℝ) / 5) ^ N := by positivity
      have hval : (4 : ℝ) * (((2 : ℝ) / 5) ^ N - 1) / ((2 : ℝ) / 5 - 1) = 20 / 3 * (1 - ((2 : ℝ) / 5) ^ N) := by ring
      rw [← mul_div_assoc, hval]
      linarith only [hpow]
    linarith

/-! ### Part 3: Global existence when `sin z ≠ 0` -/

lemma lipschitzOnWith_field_closedBall (p R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (field p) (Metric.closedBall (0 : State) R) := by
  have hcont : Continuous (fun x : State => fderiv ℝ (field p) x) :=
    (contDiff_field p).continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : State) R).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨⟨max M 0, le_max_right M 0⟩, ?_⟩
  exact Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => (contDiff_field p).differentiable one_ne_zero x)
    (fun x hx => by
      change ‖fderiv ℝ (field p) x‖ ≤ max M 0
      exact le_trans (hM x hx) (le_max_left M 0))
    (convex_closedBall 0 R)

lemma ODE_unique_field_Icc {p a b : ℝ} {q₁ q₂ : ℝ → State} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hq₁ : ∀ t ∈ Icc a b, HasDerivAt q₁ (field p (q₁ t)) t)
    (hq₂ : ∀ t ∈ Icc a b, HasDerivAt q₂ (field p (q₂ t)) t)
    (heq : q₁ t₀ = q₂ t₀) :
    EqOn q₁ q₂ (Icc a b) := by
  have hc1 : ContinuousOn q₁ (Icc a b) := fun t h => (hq₁ t h).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn q₂ (Icc a b) := fun t h => (hq₂ t h).continuousAt.continuousWithinAt
  have hcomp : IsCompact (q₁ '' Icc a b ∪ q₂ '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hc1).union (isCompact_Icc.image_of_continuousOn hc2)
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : State)
  obtain ⟨K, hK⟩ := lipschitzOnWith_field_closedBall p R
  have h1s : ∀ t ∈ Icc a b, q₁ t ∈ Metric.closedBall (0 : State) R :=
    fun t h => hR (Or.inl ⟨t, h, rfl⟩)
  have h2s : ∀ t ∈ Icc a b, q₂ t ∈ Metric.closedBall (0 : State) R :=
    fun t h => hR (Or.inr ⟨t, h, rfl⟩)
  intro t ht
  rcases le_total t₀ t with hle | hle
  · exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field p) (s := fun _ => Metric.closedBall 0 R)
      (fun _ _ => hK)
      (hc1.mono (fun s h => ⟨le_trans ht₀.1 h.1, le_trans h.2 ht.2⟩))
      (fun s h => (hq₁ s ⟨le_trans ht₀.1 h.1, le_trans h.2.le ht.2⟩).hasDerivWithinAt)
      (fun s h => h1s s ⟨le_trans ht₀.1 h.1, le_trans h.2.le ht.2⟩)
      (hc2.mono (fun s h => ⟨le_trans ht₀.1 h.1, le_trans h.2 ht.2⟩))
      (fun s h => (hq₂ s ⟨le_trans ht₀.1 h.1, le_trans h.2.le ht.2⟩).hasDerivWithinAt)
      (fun s h => h2s s ⟨le_trans ht₀.1 h.1, le_trans h.2.le ht.2⟩)
      heq ⟨hle, le_rfl⟩
  · exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => field p) (s := fun _ => Metric.closedBall 0 R)
      (fun _ _ => hK)
      (hc1.mono (fun s h => ⟨le_trans ht.1 h.1, le_trans h.2 ht₀.2⟩))
      (fun s h => (hq₁ s ⟨le_trans ht.1 h.1.le, le_trans h.2 ht₀.2⟩).hasDerivWithinAt)
      (fun s h => h1s s ⟨le_trans ht.1 h.1.le, le_trans h.2 ht₀.2⟩)
      (hc2.mono (fun s h => ⟨le_trans ht.1 h.1, le_trans h.2 ht₀.2⟩))
      (fun s h => (hq₂ s ⟨le_trans ht.1 h.1.le, le_trans h.2 ht₀.2⟩).hasDerivWithinAt)
      (fun s h => h2s s ⟨le_trans ht.1 h.1.le, le_trans h.2 ht₀.2⟩)
      heq ⟨le_rfl, hle⟩

lemma exists_maximal_or_existsTo {p : ℝ} {x : State} {L : ℝ} (hL : 0 < L) :
    ExistsTo p x L ∨
    ∃ b : ℝ, 0 < b ∧ b ≤ L ∧ ∃ q : ℝ → State, q 0 = x ∧
      (∀ t ∈ Ico 0 b, HasDerivAt q (field p (q t)) t) ∧
      (∀ U : ℝ, ∃ t ∈ Ico 0 b, U ≤ (q t).1.1) := by
  classical
  set S : Set ℝ := {b : ℝ | 0 < b ∧ ExistsTo p x b}
  obtain ⟨q0, hq0_init, ε0, hε0, hq0⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (contDiff_field p).contDiffAt (0 : ℝ) (x₀ := x)
  have hS_ne : S.Nonempty := by
    refine ⟨ε0 / 2, by linarith, q0, hq0_init, fun t ht => ?_⟩
    exact hq0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  by_cases hge : ∃ b ∈ S, L ≤ b
  · obtain ⟨b, ⟨_, q, hq_i, hq_d⟩, hLb⟩ := hge
    exact Or.inl ⟨q, hq_i, fun t ht => hq_d t ⟨ht.1, le_trans ht.2 hLb⟩⟩
  right
  push Not at hge
  have hbdd : BddAbove S := ⟨L, fun b hb => (hge b hb).le⟩
  set bstar := sSup S
  have hbstar_pos : 0 < bstar := lt_of_lt_of_le (by linarith : 0 < ε0 / 2)
    (le_csSup hbdd ⟨by linarith, q0, hq0_init, fun t ht => hq0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
  have hbstar_le : bstar ≤ L := csSup_le hS_ne fun b hb => (hge b hb).le
  choose sol hsol_init hsol_d using (fun b (hb : b ∈ S) => hb.2)
  have hagree : ∀ (b₁ : ℝ) (h₁ : b₁ ∈ S) (b₂ : ℝ) (h₂ : b₂ ∈ S) (t : ℝ),
      0 ≤ t → t ≤ min b₁ b₂ → sol b₁ h₁ t = sol b₂ h₂ t := by
    intro b₁ h₁ b₂ h₂ t ht0 ht1
    exact ODE_unique_field_Icc (a := 0) (b := min b₁ b₂) (t₀ := 0) ⟨le_rfl, le_min h₁.1.le h₂.1.le⟩
      (fun s hs => hsol_d b₁ h₁ s ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩)
      (fun s hs => hsol_d b₂ h₂ s ⟨hs.1, le_trans hs.2 (min_le_right _ _)⟩)
      (by rw [hsol_init, hsol_init]) ⟨ht0, ht1⟩
  let Q : ℝ → State := fun t =>
    if ht : 0 ≤ t ∧ t < bstar then
      sol (Classical.choose (exists_lt_of_lt_csSup hS_ne ht.2))
          (Classical.choose_spec (exists_lt_of_lt_csSup hS_ne ht.2)).1 t
    else q0 t
  have hQ_eq : ∀ (b : ℝ) (hb : b ∈ S) (t : ℝ), 0 ≤ t → t < min b bstar → Q t = sol b hb t := by
    intro b hb t ht0 ht1
    have htb : t < bstar := lt_of_lt_of_le ht1 (min_le_right _ _)
    simp only [Q, ht0, htb, and_self, ↓reduceDIte]
    have hspec := Classical.choose_spec (exists_lt_of_lt_csSup hS_ne htb)
    exact hagree _ hspec.1 b hb t ht0 (le_min hspec.2.le (lt_of_lt_of_le ht1 (min_le_left _ _)).le)
  have hQ_init : Q 0 = x := by
    have h0b : (0 : ℝ) < min (ε0 / 2) bstar := lt_min (by linarith) hbstar_pos
    have hb0 : ε0 / 2 ∈ S := ⟨by linarith, q0, hq0_init, fun t ht => hq0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    rw [hQ_eq (ε0 / 2) hb0 0 le_rfl h0b]
    exact hsol_init _ hb0
  have hQ_eq_q0 : ∀ t ∈ Ioo (-(ε0 / 2)) (min (ε0 / 2) bstar), Q t = q0 t := by
    intro t ht
    by_cases h0 : 0 ≤ t
    · have hb0 : ε0 / 2 ∈ S := ⟨by linarith, q0, hq0_init, fun s hs => hq0 s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
      rw [hQ_eq (ε0 / 2) hb0 t h0 ht.2]
      exact ODE_unique_field_Icc (a := 0) (b := ε0 / 2) (t₀ := 0) ⟨le_rfl, by linarith⟩
        (hsol_d _ hb0) (fun s hs => hq0 s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (by rw [hsol_init, hq0_init]) ⟨h0, (lt_of_lt_of_le ht.2 (min_le_left _ _)).le⟩
    · push Not at h0
      simp [Q, not_le.mpr h0]
  have hQd : ∀ t ∈ Ico 0 bstar, HasDerivAt Q (field p (Q t)) t := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0
      have hmem : Ioo (-(ε0 / 2)) (min (ε0 / 2) bstar) ∈ 𝓝 (0 : ℝ) :=
        Ioo_mem_nhds (by linarith) (lt_min (by linarith) hbstar_pos)
      have hev : Q =ᶠ[𝓝 (0 : ℝ)] q0 := Filter.eventually_of_mem hmem hQ_eq_q0
      have h1 : HasDerivAt q0 (field p (q0 0)) 0 := hq0 0 ⟨by linarith, by linarith⟩
      rw [hQ_init, hq0_init] at *
      exact h1.congr_of_eventuallyEq hev
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
      obtain ⟨b, hb, htb⟩ := exists_lt_of_lt_csSup hS_ne ht.2
      have hmem : Ioo (0 : ℝ) (min b bstar) ∈ 𝓝 t :=
        Ioo_mem_nhds htpos (lt_min htb ht.2)
      have hev : Q =ᶠ[𝓝 t] sol b hb :=
        Filter.eventually_of_mem hmem fun s hs => hQ_eq b hb s hs.1.le hs.2
      have h1 : HasDerivAt (sol b hb) (field p (sol b hb t)) t :=
        hsol_d b hb t ⟨ht.1, htb.le⟩
      rw [hQ_eq b hb t ht.1 (lt_min htb ht.2)]
      exact h1.congr_of_eventuallyEq hev
  refine ⟨bstar, hbstar_pos, hbstar_le, Q, hQ_init, hQd, ?_⟩
  by_contra hbdd_u
  push Not at hbdd_u
  obtain ⟨U, hU⟩ := hbdd_u
  -- Show field p (Q t) is uniformly bounded on [0, bstar)
  set C := twiceH 0 p x
  have hC_eq : ∀ t ∈ Ico 0 bstar,
      (Q t).1.2 ^ 2 + (Q t).2.2 ^ 2 + W p (Q t).1.1 ^ 2 * sin (Q t).2.1 ^ 2 =
        C + W p (Q t).1.1 ^ 2 * B (Q t).1.1 ^ 2 := by
    intro t ht
    have hc := twiceH_const_Ico (X := 0) hQd ht
    rw [hQ_init] at hc
    show (Q t).1.2 ^ 2 + (Q t).2.2 ^ 2 + W p (Q t).1.1 ^ 2 * sin (Q t).2.1 ^ 2 =
      twiceH 0 p x + W p (Q t).1.1 ^ 2 * B (Q t).1.1 ^ 2
    unfold twiceH at hc ⊢; linarith only [hc]
  have hW_bd : ∀ t ∈ Ico 0 bstar, W p (Q t).1.1 ≤ |p| * exp U := by
    intro t ht; unfold W; gcongr; exact (hU t ht).le
  set Wmax := |p| * exp U
  set M := max C 0 + Wmax ^ 2
  have hM_nn : 0 ≤ M := by positivity
  have hvw_bd : ∀ t ∈ Ico 0 bstar, (Q t).1.2 ^ 2 + (Q t).2.2 ^ 2 ≤ M := by
    intro t ht
    have hc := hC_eq t ht
    have hB1 : B (Q t).1.1 ^ 2 ≤ 1 := sin_sq_le_one _
    have hW1 : W p (Q t).1.1 ^ 2 ≤ Wmax ^ 2 := pow_le_pow_left₀ (W_nonneg _ _) (hW_bd t ht) 2
    have hsin0 : 0 ≤ W p (Q t).1.1 ^ 2 * sin (Q t).2.1 ^ 2 := by positivity
    nlinarith [le_max_left C 0]
  have hv_bd : ∀ t ∈ Ico 0 bstar, |(Q t).1.2| ≤ √M := by
    intro t ht
    have := hvw_bd t ht
    have : (Q t).1.2 ^ 2 ≤ M := by nlinarith [sq_nonneg (Q t).2.2]
    exact abs_le.mpr (by constructor <;> nlinarith [sq_sqrt hM_nn, sqrt_nonneg M])
  have hw_bd : ∀ t ∈ Ico 0 bstar, |(Q t).2.2| ≤ √M := by
    intro t ht
    have := hvw_bd t ht
    have : (Q t).2.2 ^ 2 ≤ M := by nlinarith [sq_nonneg (Q t).1.2]
    exact abs_le.mpr (by constructor <;> nlinarith [sq_sqrt hM_nn, sqrt_nonneg M])
  set F : ℝ := max (√M) (Wmax ^ 2 * (2 + freq))
  have hF_bd : ∀ t ∈ Ico 0 bstar, ‖field p (Q t)‖ ≤ F := by
    intro t ht
    have hW1 : W p (Q t).1.1 ^ 2 ≤ Wmax ^ 2 := pow_le_pow_left₀ (W_nonneg _ _) (hW_bd t ht) 2
    unfold field
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · rw [Real.norm_eq_abs]; exact le_trans (hv_bd t ht) (le_max_left _ _)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hab : |B (Q t).1.1 ^ 2 + B (Q t).1.1 * freq * cos (freq * (Q t).1.1) - sin (Q t).2.1 ^ 2| ≤ 2 + freq := by
        have hB1 : |B (Q t).1.1| ≤ 1 := abs_sin_le_one _
        have hc1 : |cos (freq * (Q t).1.1)| ≤ 1 := abs_cos_le_one _
        have hB2 : B (Q t).1.1 ^ 2 ≤ 1 := sin_sq_le_one _
        have hs2 : sin (Q t).2.1 ^ 2 ≤ 1 := sin_sq_le_one _
        have hmid : |B (Q t).1.1 * freq * cos (freq * (Q t).1.1)| ≤ freq := by
          rw [abs_mul, abs_mul, abs_of_pos freq_pos]
          calc |B (Q t).1.1| * freq * |cos (freq * (Q t).1.1)|
              ≤ 1 * freq * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hB1 freq_pos.le) hc1
                  (abs_nonneg _) (by linarith only [freq_pos])
            _ = freq := by ring
        have h1 := abs_sub (B (Q t).1.1 ^ 2 + B (Q t).1.1 * freq * cos (freq * (Q t).1.1)) (sin (Q t).2.1 ^ 2)
        have h2 := abs_add_le (B (Q t).1.1 ^ 2) (B (Q t).1.1 * freq * cos (freq * (Q t).1.1))
        rw [abs_of_nonneg (sq_nonneg (B (Q t).1.1))] at h2
        rw [abs_of_nonneg (sq_nonneg (sin (Q t).2.1))] at h1
        linarith only [h1, h2, hB2, hs2, hmid]
      exact le_trans (mul_le_mul hW1 hab (abs_nonneg _) (sq_nonneg _)) (le_max_right _ _)
    · rw [Real.norm_eq_abs]; exact le_trans (hw_bd t ht) (le_max_left _ _)
    · rw [Real.norm_eq_abs]
      have : |- W p (Q t).1.1 ^ 2 * sin (Q t).2.1 * cos (Q t).2.1| ≤ Wmax ^ 2 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
        calc W p (Q t).1.1 ^ 2 * |sin (Q t).2.1| * |cos (Q t).2.1|
            ≤ Wmax ^ 2 * 1 * 1 := by gcongr; exact abs_sin_le_one _; exact abs_cos_le_one _
          _ = Wmax ^ 2 := by ring
      have : Wmax ^ 2 ≤ Wmax ^ 2 * (2 + freq) := by
        have := freq_pos; nlinarith [sq_nonneg Wmax]
      exact le_trans (by linarith) (le_max_right _ _)
  -- Q is F-Lipschitz on [0, bstar)
  have hQlip : ∀ s t : ℝ, s ∈ Ico 0 bstar → t ∈ Ico 0 bstar → ‖Q t - Q s‖ ≤ F * |t - s| := by
    intro s t hs ht
    have h1 := (convex_Ico 0 bstar).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hQd r hr).hasDerivWithinAt) hF_bd hs ht
    simpa [Real.norm_eq_abs] using h1
  -- Q converges as t → bstar⁻
  have hCauchy : Cauchy (Filter.map Q (𝓝[<] bstar)) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun δ hδ => ?_⟩
    set η := min (bstar / 2) (δ / (2 * (F + 1)))
    have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
    refine ⟨Q '' Ioo (bstar - η) bstar,
      Filter.image_mem_map (Ioo_mem_nhdsLT (by linarith)), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hs' : s ∈ Ico 0 bstar := ⟨by linarith [hs.1, min_le_left (bstar / 2) (δ / (2 * (F + 1)))], hs.2⟩
    have ht' : t ∈ Ico 0 bstar := ⟨by linarith [ht.1, min_le_left (bstar / 2) (δ / (2 * (F + 1)))], ht.2⟩
    rw [dist_eq_norm]
    have hts : |t - s| < η := abs_lt.mpr ⟨by linarith [ht.1, hs.2], by linarith [hs.1, ht.2]⟩
    have hF0 : 0 ≤ F := le_trans (sqrt_nonneg M) (le_max_left _ _)
    calc ‖Q s - Q t‖ = ‖Q t - Q s‖ := norm_sub_rev _ _
      _ ≤ F * |t - s| := hQlip s t hs' ht'
      _ ≤ (F + 1) * η := mul_le_mul (by linarith) hts.le (abs_nonneg _) (by positivity)
      _ ≤ (F + 1) * (δ / (2 * (F + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = δ / 2 := by field_simp [show (F + 1 : ℝ) ≠ 0 by positivity]
      _ < δ := by linarith
  obtain ⟨xstar, hxstar⟩ := CompleteSpace.complete hCauchy
  -- Local solution at (bstar, xstar)
  obtain ⟨qstar, hqs_init, εs, hεs, hqs⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (contDiff_field p).contDiffAt bstar (x₀ := xstar)
  set δ := min (bstar / 2) (εs / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  let Qext : ℝ → State := fun t => if t < bstar then Q t else qstar t
  have hQext_cont : ContinuousOn Qext (Icc (bstar - δ) bstar) := by
    intro t ht
    by_cases hlt : t < bstar
    · have hmem : Iio bstar ∈ 𝓝 t := Iio_mem_nhds hlt
      have hev : Qext =ᶠ[𝓝 t] Q := Filter.eventually_of_mem hmem fun s hs => by simp [Qext, hs.out]
      have ht' : t ∈ Ico 0 bstar := ⟨by linarith [ht.1, min_le_left (bstar / 2) (εs / 2)], hlt⟩
      exact ((hQd t ht').continuousAt.congr hev.symm).continuousWithinAt
    · have hteq : t = bstar := le_antisymm ht.2 (not_lt.mp hlt)
      subst hteq
      have hQb : Qext bstar = xstar := by simp [Qext, hqs_init]
      rw [ContinuousWithinAt, hQb]
      have hnhd : 𝓝[Icc (bstar - δ) bstar] bstar = pure bstar ⊔ 𝓝[<] bstar := by
        rw [← Ico_union_right (by linarith only [hδ_pos] : bstar - δ ≤ bstar), nhdsWithin_union,
          nhdsWithin_singleton, nhdsWithin_Ico_eq_nhdsLT (by linarith only [hδ_pos]), sup_comm]
      rw [hnhd, Filter.tendsto_sup]
      constructor
      · rw [Filter.tendsto_pure_left]
        intro s hs; rw [hQb]; exact mem_of_mem_nhds hs
      · exact Filter.Tendsto.congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => by simp [Qext, hs.out]) hxstar
  have hQext_d : ∀ t ∈ Ico (bstar - δ) bstar, HasDerivAt Qext (field p (Qext t)) t := by
    intro t ht
    have hev : Qext =ᶠ[𝓝 t] Q := Filter.eventually_of_mem (Iio_mem_nhds ht.2) fun s hs => by simp [Qext, hs.out]
    have ht' : t ∈ Ico 0 bstar := ⟨by linarith [ht.1, min_le_left (bstar / 2) (εs / 2)], ht.2⟩
    rw [show Qext t = Q t by simp [Qext, ht.2]]
    exact (hQd t ht').congr_of_eventuallyEq hev
  -- Uniqueness on [bstar - δ, bstar] gives Q = qstar on [bstar - δ, bstar]
  have hmatch : EqOn Qext qstar (Icc (bstar - δ) bstar) := by
    have hc1 := hQext_cont
    have hc2 : ContinuousOn qstar (Icc (bstar - δ) bstar) := fun t ht =>
      (hqs t ⟨by linarith [ht.1, min_le_right (bstar / 2) (εs / 2)], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
    have hcomp : IsCompact (Qext '' Icc (bstar - δ) bstar ∪ qstar '' Icc (bstar - δ) bstar) :=
      (isCompact_Icc.image_of_continuousOn hc1).union (isCompact_Icc.image_of_continuousOn hc2)
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : State)
    obtain ⟨K, hK⟩ := lipschitzOnWith_field_closedBall p R
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => field p)
      (s := fun _ => Metric.closedBall 0 R)
      (fun _ _ => hK) hc1
      (fun t ht => by
        by_cases hlt : t < bstar
        · exact (hQext_d t ⟨ht.1.le, hlt⟩).hasDerivWithinAt
        · have heq : t = bstar := le_antisymm ht.2 (not_lt.mp hlt)
          subst heq
          -- left derivative of Qext at bstar equals field p xstar via MVT / continuity
          have hlim : Filter.Tendsto (fun s => field p (Qext s)) (𝓝[<] bstar) (𝓝 (field p xstar)) :=
            ((contDiff_field p).continuous.tendsto xstar).comp
              (Filter.Tendsto.congr'
                (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => by simp [Qext, hs.out]) hxstar)
          rw [show Qext bstar = xstar by simp [Qext, hqs_init]]
          exact hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ico (bstar - δ) bstar)
            (fun s hs => (hQext_d s hs).differentiableAt.differentiableWithinAt)
            ((hQext_cont bstar ⟨by linarith, le_rfl⟩).mono Ico_subset_Icc_self)
            (Ico_mem_nhdsLT (by linarith))
            (hlim.congr' (Filter.eventually_of_mem (Ico_mem_nhdsLT (by linarith : bstar - δ < bstar))
              fun s hs => ((hQext_d s hs).deriv).symm)))
      (fun t ht => hR (Or.inl ⟨t, Ioc_subset_Icc_self ht, rfl⟩))
      hc2
      (fun t ht => (hqs t ⟨by linarith [ht.1, min_le_right (bstar / 2) (εs / 2)],
        by linarith [ht.2]⟩).hasDerivWithinAt)
      (fun t ht => hR (Or.inr ⟨t, Ioc_subset_Icc_self ht, rfl⟩))
      (by simp [Qext, hqs_init])
  -- Extend past bstar!
  have hmem_S : bstar + δ ∈ S := by
    refine ⟨by linarith, Qext, by simp [Qext, hbstar_pos, hQ_init], fun t ht => ?_⟩
    by_cases hlt : t < bstar
    · have hev : Qext =ᶠ[𝓝 t] Q := Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => by simp [Qext, hs.out]
      rw [show Qext t = Q t by simp [Qext, hlt]]
      exact (hQd t ⟨ht.1, hlt⟩).congr_of_eventuallyEq hev
    · have hmem : Ioo (bstar - δ) (bstar + εs) ∈ 𝓝 t :=
        Ioo_mem_nhds (by linarith [not_lt.mp hlt]) (by linarith [ht.2, min_le_right (bstar / 2) (εs / 2)])
      have hev : Qext =ᶠ[𝓝 t] qstar :=
        Filter.eventually_of_mem hmem fun s hs => by
          by_cases hsb : s < bstar
          · exact hmatch ⟨hs.1.le, hsb.le⟩
          · simp [Qext, hsb]
      have h1 : HasDerivAt qstar (field p (qstar t)) t :=
        hqs t ⟨by linarith [not_lt.mp hlt], by linarith [ht.2, min_le_right (bstar / 2) (εs / 2)]⟩
      rw [show Qext t = qstar t by simp [Qext, hlt]]
      exact h1.congr_of_eventuallyEq hev
  have hle := le_csSup hbdd hmem_S
  linarith

/-! ### Part 3 core: no turning point and `Q`-monotonicity -/

lemma no_turning_point {p b : ℝ} (hp : p ≠ 0) {q : ℝ → State}
    (hq : ∀ t ∈ Ico 0 b, HasDerivAt q (field p (q t)) t)
    (hsin : sin (q 0).2.1 ≠ 0)
    (hunbdd : ∀ U : ℝ, ∃ t ∈ Ico 0 b, U ≤ (q t).1.1)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ico 0 b) (hv₁ : (q t₁).1.2 = 0) : False := by
  set u : ℝ → ℝ := fun t => (q t).1.1
  set v : ℝ → ℝ := fun t => (q t).1.2
  set C : ℝ := twiceH 0 p (q 0)
  have hC : ∀ t ∈ Ico 0 b, v t ^ 2 + Ez p (q t) = C + W p (u t) ^ 2 * B (u t) ^ 2 := by
    intro t ht
    have hc := twiceH_const_Ico (X := 0) hq ht
    show v t ^ 2 + Ez p (q t) = twiceH 0 p (q 0) + W p (u t) ^ 2 * B (u t) ^ 2
    unfold twiceH at hc ⊢; unfold Ez; linarith only [hc]
  have hEz_pos : ∀ t ∈ Ico 0 b, 0 < Ez p (q t) := Ez_pos_of_sin_ne_zero hp hq hsin
  set m : ℤ := ⌊u t₁ / T⌋
  have hm_lt : u t₁ < ((m + 1 : ℤ) : ℝ) * T := by
    have := Int.lt_floor_add_one (u t₁ / T)
    push_cast
    exact (div_lt_iff₀ T_pos).mp this
  have hcontu0 : ContinuousOn u (Icc 0 t₁) :=
    fun t h => (hasDerivAt_u (hq t ⟨h.1, lt_of_le_of_lt h.2 ht₁.2⟩)).continuousAt.continuousWithinAt
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontu0
  obtain ⟨t_hi, ht_hi, hu_hi'⟩ := hunbdd (max M0 (((m + 1 : ℤ) : ℝ) * T) + 1)
  have hu_hi : ((m + 1 : ℤ) : ℝ) * T ≤ u t_hi := by linarith only [hu_hi', le_max_right M0 (((m + 1 : ℤ) : ℝ) * T)]
  have ht₁_lt_hi : t₁ < t_hi := by
    by_contra hle; push Not at hle
    have := hM0 t_hi ⟨ht_hi.1, hle⟩
    rw [Real.norm_eq_abs] at this
    linarith only [hu_hi', this, le_abs_self (u t_hi), le_max_left M0 (((m + 1 : ℤ) : ℝ) * T)]
  set A : Set ℝ := {t ∈ Icc t₁ t_hi | ((m + 1 : ℤ) : ℝ) * T ≤ u t}
  have hcontu : ContinuousOn u (Icc t₁ t_hi) :=
    fun t h => (hasDerivAt_u (hq t ⟨le_trans ht₁.1 h.1, lt_of_le_of_lt h.2 ht_hi.2⟩)).continuousAt.continuousWithinAt
  have hAcl : IsClosed A := hcontu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hAne : A.Nonempty := ⟨t_hi, ⟨ht₁_lt_hi.le, le_rfl⟩, hu_hi⟩
  set r := sInf A
  have hr_mem : r ∈ A := hAcl.csInf_mem hAne (isCompact_Icc.bddBelow.mono fun _ h => h.1)
  have hr_lt_b : r < b := lt_of_le_of_lt hr_mem.1.2 ht_hi.2
  have ht₁_lt_r : t₁ < r := lt_of_le_of_ne hr_mem.1.1 (by rintro heq; rw [← heq] at hr_mem; linarith [hr_mem.2])
  have hu_r : u r = ((m + 1 : ℤ) : ℝ) * T := by
    apply le_antisymm _ hr_mem.2
    by_contra hgt; push Not at hgt
    obtain ⟨s, hs, hus⟩ := intermediate_value_Icc hr_mem.1.1
      (hcontu.mono fun _ h => ⟨h.1, le_trans h.2 hr_mem.1.2⟩) ⟨hm_lt.le, hgt.le⟩
    have hle : r ≤ s := csInf_le (isCompact_Icc.bddBelow.mono fun _ h => h.1)
      ⟨⟨hs.1, le_trans hs.2 hr_mem.1.2⟩, hus.ge⟩
    have heq : s = r := le_antisymm hs.2 hle
    rw [heq] at hus; linarith
  have hu_lt_r : ∀ t ∈ Ico t₁ r, u t < ((m + 1 : ℤ) : ℝ) * T := by
    intro t ht
    by_contra hge; push Not at hge
    have hle : r ≤ t := csInf_le (isCompact_Icc.bddBelow.mono fun _ h => h.1)
      ⟨⟨ht.1, le_trans ht.2.le hr_mem.1.2⟩, hge⟩
    linarith [ht.2]
  set Z : Set ℝ := {t ∈ Ico t₁ r | v t = 0}
  have hZne : Z.Nonempty := ⟨t₁, ⟨le_rfl, ht₁_lt_r⟩, hv₁⟩
  have hZbdd : BddAbove Z := ⟨r, fun _ h => h.1.2.le⟩
  set t₂ := sSup Z
  have ht₂_ge : t₁ ≤ t₂ := le_csSup hZbdd ⟨⟨le_rfl, ht₁_lt_r⟩, hv₁⟩
  have ht₂_le : t₂ ≤ r := csSup_le hZne fun _ h => h.1.2.le
  have ht₂_mem : t₂ ∈ Ico 0 b := ⟨le_trans ht₁.1 ht₂_ge, lt_of_le_of_lt ht₂_le hr_lt_b⟩
  have hcontv : ContinuousOn v (Icc t₁ r) :=
    fun t h => (hasDerivAt_v (hq t ⟨le_trans ht₁.1 h.1, lt_of_le_of_lt h.2 hr_lt_b⟩)).continuousAt.continuousWithinAt
  have hv_t₂ : v t₂ = 0 := by
    have hZcl : IsClosed {t ∈ Icc t₁ r | v t = 0} :=
      hcontv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hsub : Z ⊆ {t ∈ Icc t₁ r | v t = 0} := fun s hs => ⟨⟨hs.1.1, hs.1.2.le⟩, hs.2⟩
    exact (hZcl.closure_subset_iff.mpr hsub (csSup_mem_closure hZne hZbdd)).2
  by_cases ht₂_lt : t₂ < r
  · have hv_ne : ∀ t ∈ Ioo t₂ r, v t ≠ 0 := by
      intro t ht hvt
      have := le_csSup hZbdd ⟨⟨le_trans ht₂_ge ht.1.le, ht.2⟩, hvt⟩
      linarith [ht.1]
    have hv_pos : ∀ t ∈ Ioo t₂ r, 0 < v t := by
      have hpos_ex : ∃ s ∈ Ioo t₂ r, 0 < v s := by
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u v ht₂_lt
          (hcontu.mono fun _ h => ⟨le_trans ht₂_ge h.1, le_trans h.2 hr_mem.1.2⟩)
          (fun s hs => hasDerivAt_u (hq s ⟨le_trans ht₂_mem.1 hs.1.le, lt_trans hs.2 hr_lt_b⟩))
        refine ⟨ξ, hξ, ?_⟩
        rw [hslope]
        exact div_pos (sub_pos.mpr (by rw [hu_r]; exact hu_lt_r t₂ ⟨ht₂_ge, ht₂_lt⟩)) (sub_pos.mpr ht₂_lt)
      obtain ⟨s, hs, hvs⟩ := hpos_ex
      intro t ht
      by_contra hle; push Not at hle
      rcases le_total t s with hts | hst
      · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc hts
          (hcontv.mono fun _ h => ⟨le_trans ht₂_ge (le_trans ht.1.le h.1), le_trans h.2 hs.2.le⟩) ⟨hle, hvs.le⟩
        exact hv_ne ξ ⟨lt_of_lt_of_le ht.1 hξ.1, lt_of_le_of_lt hξ.2 hs.2⟩ hξ0
      · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' hst
          (hcontv.mono fun _ h => ⟨le_trans ht₂_ge (le_trans hs.1.le h.1), le_trans h.2 ht.2.le⟩) ⟨hle, hvs.le⟩
        exact hv_ne ξ ⟨lt_of_lt_of_le hs.1 hξ.1, lt_of_le_of_lt hξ.2 ht.2⟩ hξ0
    have hEz_mono : MonotoneOn (fun t => Ez p (q t)) (Icc t₂ r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t₂ r)
        (fun s hs => (hasDerivAt_Ez (hq s ⟨le_trans ht₂_mem.1 hs.1, lt_of_le_of_lt hs.2 hr_lt_b⟩)).continuousAt.continuousWithinAt)
        (fun s hs => (hasDerivAt_Ez (hq s ⟨le_trans ht₂_mem.1 (interior_subset hs).1, lt_of_le_of_lt (interior_subset hs).2 hr_lt_b⟩)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          rw [(hasDerivAt_Ez (hq s ⟨le_trans ht₂_mem.1 hs.1.le, lt_of_le_of_lt hs.2.le hr_lt_b⟩)).deriv]
          have := hv_pos s hs
          positivity)
    have hEz_t₂ : C ≤ Ez p (q t₂) := by
      have hc := hC t₂ ht₂_mem
      rw [hv_t₂] at hc
      linarith [mul_nonneg (sq_nonneg (W p (u t₂))) (sq_nonneg (B (u t₂)))]
    have hEz_r : Ez p (q r) ≤ C := by
      have hc := hC r ⟨le_trans ht₂_mem.1 ht₂_lt.le, hr_lt_b⟩
      rw [hu_r, B_int_mul_T] at hc
      linarith [sq_nonneg (v r)]
    have hEz_const : ∀ t ∈ Icc t₂ r, Ez p (q t) = C := fun t ht =>
      le_antisymm (le_trans (hEz_mono ht ⟨ht₂_lt.le, le_rfl⟩ ht.2) hEz_r)
        (le_trans hEz_t₂ (hEz_mono ⟨le_rfl, ht₂_lt.le⟩ ht ht.1))
    -- Derivative of Ez vanishes on (t₂, r), so sin z = 0 on (t₂, r), so w = 0 on (t₂, r)
    have hsin_zero : ∀ t ∈ Ioo t₂ r, sin (q t).2.1 = 0 := by
      intro t ht
      have hderiv0 : deriv (fun s => Ez p (q s)) t = 0 := by
        have hev : (fun s => Ez p (q s)) =ᶠ[𝓝 t] fun _ => C :=
          Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hEz_const s (Ioo_subset_Icc_self hs)
        exact (hasDerivAt_const t C).congr_of_eventuallyEq hev |>.deriv
      have hd := (hasDerivAt_Ez (hq t ⟨le_trans ht₂_mem.1 ht.1.le, lt_of_le_of_lt ht.2.le hr_lt_b⟩)).deriv
      rw [hderiv0] at hd
      have hWpos : 0 < W p (u t) ^ 2 := sq_pos_of_pos (W_pos hp _)
      have hvpos := hv_pos t ht
      have hfac : 0 < 2 * v t * W p (u t) ^ 2 := by positivity
      have hsq0 : sin (q t).2.1 ^ 2 = 0 := (mul_eq_zero.mp hd.symm).resolve_left hfac.ne'
      exact sq_eq_zero_iff.mp hsq0
    set tm := (t₂ + r) / 2
    have htm : tm ∈ Ioo t₂ r := ⟨by change t₂ < (t₂ + r) / 2; linarith only [ht₂_lt], by change (t₂ + r) / 2 < r; linarith only [ht₂_lt]⟩
    have hderiv_sin : HasDerivAt (fun s => sin (q s).2.1) (cos (q tm).2.1 * (q tm).2.2) tm :=
      (hasDerivAt_z (hq tm ⟨le_trans ht₂_mem.1 htm.1.le, lt_of_le_of_lt htm.2.le hr_lt_b⟩)).sin
    have hderiv_sin0 : cos (q tm).2.1 * (q tm).2.2 = 0 := by
      have hev : (fun s => sin (q s).2.1) =ᶠ[𝓝 tm] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioo_mem_nhds htm.1 htm.2) hsin_zero
      exact hderiv_sin.unique ((hasDerivAt_const tm (0 : ℝ)).congr_of_eventuallyEq hev)
    have hcos_ne : cos (q tm).2.1 ≠ 0 := by
      have h1 := sin_sq_add_cos_sq (q tm).2.1
      rw [hsin_zero tm htm] at h1
      intro hc; rw [hc] at h1; norm_num at h1
    have hw_zero : (q tm).2.2 = 0 := (mul_eq_zero.mp hderiv_sin0).resolve_left hcos_ne
    have hEz_tm := hEz_pos tm ⟨le_trans ht₂_mem.1 htm.1.le, lt_of_le_of_lt htm.2.le hr_lt_b⟩
    unfold Ez at hEz_tm
    rw [hsin_zero tm htm, hw_zero] at hEz_tm
    norm_num at hEz_tm
  · -- Case t₂ = r: v r = 0 and there is a sequence s_n → r⁻ with v s_n = 0
    have ht₂_eq : t₂ = r := le_antisymm ht₂_le (not_lt.mp ht₂_lt)
    have hr_mem_b : r ∈ Ico 0 b := by rwa [← ht₂_eq]
    have hv_r : v r = 0 := by rwa [← ht₂_eq]
    have hr_sup : r = sSup Z := ht₂_eq.symm
    have hdv_r : HasDerivAt v (W p (u r) ^ 2 * (B (u r) ^ 2 + B (u r) * freq * cos (freq * u r) - sin (q r).2.1 ^ 2)) r :=
      hasDerivAt_v (hq r hr_mem_b)
    have hdv_r_eq : W p (u r) ^ 2 * (B (u r) ^ 2 + B (u r) * freq * cos (freq * u r) - sin (q r).2.1 ^ 2) =
        - W p (u r) ^ 2 * sin (q r).2.1 ^ 2 := by
      rw [hu_r, B_int_mul_T]; ring
    rw [hdv_r_eq] at hdv_r
    -- Show sin (q r).2.1 = 0: otherwise v'(r) < 0 so v > 0 on (r - ε, r)
    have hsin_r : sin (q r).2.1 = 0 := by
      by_contra hne
      have hneg : - W p (u r) ^ 2 * sin (q r).2.1 ^ 2 < 0 := by
        have := sq_pos_of_pos (W_pos hp (u r))
        have := sq_pos_of_ne_zero hne
        nlinarith
      have hlt_ev : ∀ᶠ s in 𝓝[<] r, v s > 0 := by
        have hslope : Filter.Tendsto (fun s => (v s - v r) / (s - r)) (𝓝[<] r)
            (𝓝 (- W p (u r) ^ 2 * sin (q r).2.1 ^ 2)) := by
          have := (hasDerivAt_iff_tendsto_slope.mp hdv_r).mono_left
            (nhdsWithin_mono r (fun s (hs : s < r) => hs.ne))
          exact this.congr fun s => by rw [slope_def_field]
        filter_upwards [hslope.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with s hs hsr
        rw [hv_r, sub_zero] at hs
        have hsr' : s - r < 0 := sub_neg.mpr hsr
        have hmul := mul_pos_of_neg_of_neg hs hsr'
        rw [div_mul_cancel₀ _ hsr'.ne] at hmul
        exact hmul
      obtain ⟨δ, hδ, hδp⟩ := Metric.mem_nhdsWithin_iff.mp hlt_ev
      have hlt_sup : r - δ < sSup Z := by rw [← hr_sup]; linarith only [hδ]
      obtain ⟨s, hsZ, hsr⟩ := exists_lt_of_lt_csSup hZne hlt_sup
      have hpos : 0 < v s := hδp ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hsZ.1.2)]; linarith only [hsr], hsZ.1.2⟩
      linarith only [hpos, hsZ.2]
    have hw_r_ne : (q r).2.2 ≠ 0 := by
      have := hEz_pos r hr_mem_b
      unfold Ez at this
      rw [hsin_r] at this
      intro hw; rw [hw] at this; norm_num at this
    have hvd0 : HasDerivAt v 0 r := by simpa [hsin_r] using hdv_r
    have hB_r : B (u r) = 0 := by rw [hu_r, B_int_mul_T]
    have hcos_r1 : |cos (q r).2.1| = 1 := by
      have h1 := sin_sq_add_cos_sq (q r).2.1
      rw [hsin_r] at h1
      have h2 : |cos (q r).2.1| ^ 2 = 1 := by rw [sq_abs]; linarith
      rcases sq_eq_one_iff.mp h2 with h | h
      · exact h
      · linarith [abs_nonneg (cos (q r).2.1)]
    have hcoeff_pos : 0 < |cos (q r).2.1 * (q r).2.2| / 2 := by
      rw [abs_mul, hcos_r1, one_mul]
      exact half_pos (abs_pos.mpr hw_r_ne)
    have hsin_lb : ∀ᶠ s in 𝓝[<] r, |sin (q s).2.1| ≥ (|cos (q r).2.1 * (q r).2.2| / 2) * |s - r| := by
      have hd : HasDerivAt (fun s => sin (q s).2.1) (cos (q r).2.1 * (q r).2.2) r :=
        (hasDerivAt_z (hq r hr_mem_b)).sin
      have htend : Filter.Tendsto (fun s => |(sin (q s).2.1 - sin (q r).2.1) / (s - r)|) (𝓝[<] r)
          (𝓝 |cos (q r).2.1 * (q r).2.2|) :=
        (continuous_abs.tendsto _).comp ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
          (nhdsWithin_mono r fun s (hs : s < r) => hs.ne) |>.congr fun s => by rw [slope_def_field])
      filter_upwards [htend.eventually (lt_mem_nhds (by linarith : |cos (q r).2.1 * (q r).2.2| / 2 < |cos (q r).2.1 * (q r).2.2|)),
        self_mem_nhdsWithin] with s hs hsr
      rw [hsin_r, sub_zero, abs_div] at hs
      exact ((le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hsr.ne))).mp hs.le)
    set c₀ := (|cos (q r).2.1 * (q r).2.2| / 2) ^ 2
    have hc₀_pos : 0 < c₀ := sq_pos_of_pos hcoeff_pos
    set ε : ℝ := min 1 (c₀ / (4 * (freq ^ 2 + 1)))
    have hε_pos : 0 < ε := lt_min one_pos (by positivity)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_small : 2 * freq ^ 2 * ε < c₀ := by
      have h1 : ε ≤ c₀ / (4 * (freq ^ 2 + 1)) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (freq ^ 2 + 1))).mp h1
      nlinarith [sq_nonneg freq]
    -- Since v r = 0 and v'(r) = 0, |v s| ≤ ε |s - r| and |u s - u r| ≤ ε (s - r)^2 near r⁻!
    have hsmall : ∀ᶠ s in 𝓝[<] r, |u s - u r| ≤ ε * (s - r) ^ 2 ∧ |s - r| < 1 := by
      have h1' : ∀ᶠ s in 𝓝[<] r, |v s| ≤ ε * |s - r| := by
        have hslope : Filter.Tendsto (fun s => slope v r s) (𝓝[<] r) (𝓝 0) :=
          (hasDerivAt_iff_tendsto_slope.mp hvd0).mono_left
            (nhdsWithin_mono r fun s (hs : s < r) => hs.ne)
        filter_upwards [hslope.eventually (Metric.ball_mem_nhds 0 hε_pos), self_mem_nhdsWithin] with s hs hsr
        rw [Real.dist_eq, sub_zero, slope_def_field, hv_r, sub_zero, abs_div] at hs
        exact ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hsr.ne))).mp hs).le
      obtain ⟨δ, hδ, hδp⟩ := Metric.mem_nhdsWithin_iff.mp h1'
      have hmin_pos : 0 < min (min δ r) 1 := lt_min (lt_min hδ (by linarith only [ht₁.1, ht₁_lt_r])) one_pos
      have hball_mem : ∀ᶠ s in 𝓝[<] r, s ∈ Metric.ball r (min (min δ r) 1) ∩ Iio r :=
        Metric.mem_nhdsWithin_iff.mpr ⟨min (min δ r) 1, hmin_pos, subset_rfl⟩
      filter_upwards [hball_mem] with s ⟨hs, hsr⟩
      have hsr_lt : dist s r < min (min δ r) 1 := Metric.mem_ball.mp hs
      have hsr_lt1 : |s - r| < 1 := by
        rw [Real.dist_eq] at hsr_lt
        exact lt_of_lt_of_le hsr_lt (min_le_right _ _)
      refine ⟨?_, hsr_lt1⟩
      have hmv := (convex_Icc s r).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := u) (f' := v) (C := ε * |s - r|)
        (fun y hy => (hasDerivAt_u (hq y ⟨by
          have hs_δr : |s - r| < min δ r := by
            rw [Real.dist_eq] at hsr_lt
            exact lt_of_lt_of_le hsr_lt (min_le_left _ _)
          have : r - min δ r < s := by
            rw [abs_of_neg (sub_neg.mpr hsr)] at hs_δr; linarith only [hs_δr]
          linarith only [this, hy.1, min_le_right δ r], lt_of_le_of_lt hy.2 hr_mem_b.2⟩)).hasDerivWithinAt)
        (fun y hy => by
          rw [Real.norm_eq_abs]
          by_cases heqy : y = r
          · subst heqy; simp [hv_r]; positivity
          · have hylt : y < r := lt_of_le_of_ne hy.2 heqy
            have hs_δ : |s - r| < δ := by
              rw [Real.dist_eq] at hsr_lt
              exact lt_of_lt_of_le hsr_lt (le_trans (min_le_left _ _) (min_le_left _ _))
            have hybd : dist y r < δ := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hylt)]
              rw [abs_of_neg (sub_neg.mpr hsr)] at hs_δ
              linarith only [hy.1, hs_δ]
            calc |v y| ≤ ε * |y - r| := hδp ⟨Metric.mem_ball.mpr hybd, hylt⟩
              _ ≤ ε * |s - r| := mul_le_mul_of_nonneg_left (by
                rw [abs_of_neg (sub_neg.mpr hylt), abs_of_neg (sub_neg.mpr hsr)]
                linarith only [hy.1]) hε_pos.le)
        ⟨le_rfl, hsr.le⟩ ⟨hsr.le, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (u r) (u s), abs_sub_comm r s, mul_assoc, ← sq, sq_abs] at hmv
      exact hmv
    -- Therefore v'(s) < 0 on (r - δ', r) for small δ', contradicting s_n ∈ Z with s_n → r⁻!
    have hvd_neg : ∀ᶠ s in 𝓝[<] r,
        B (u s) ^ 2 + B (u s) * freq * cos (freq * u s) - sin (q s).2.1 ^ 2 < 0 := by
      filter_upwards [hsmall, hsin_lb, self_mem_nhdsWithin] with s ⟨hu_bd, hs1⟩ hsin_s hsr
      have hB_bd : |B (u s)| ≤ freq * ε * (s - r) ^ 2 := by
        calc |B (u s)| = |sin (freq * u s) - sin (freq * u r)| := by
              rw [show sin (freq * u r) = B (u r) from rfl, hB_r, sub_zero]; rfl
          _ ≤ |freq * u s - freq * u r| := abs_sin_sub_sin_le _ _
          _ = freq * |u s - u r| := by rw [← mul_sub, abs_mul, abs_of_pos freq_pos]
          _ ≤ freq * (ε * (s - r) ^ 2) := mul_le_mul_of_nonneg_left hu_bd freq_pos.le
          _ = freq * ε * (s - r) ^ 2 := by ring
      have hsr_le1 : (s - r) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith only [abs_nonneg (s - r), hs1]
      have hB2_bd : B (u s) ^ 2 ≤ freq ^ 2 * ε * (s - r) ^ 2 := by
        rw [← sq_abs]
        have h1 : |B (u s)| ^ 2 ≤ (freq * ε * (s - r) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hB_bd 2
        have hε2 : ε ^ 2 ≤ ε := by nlinarith only [hε_pos, hε_le1]
        have h4 : (s - r) ^ 4 ≤ (s - r) ^ 2 := by nlinarith only [sq_nonneg (s - r), hsr_le1]
        calc |B (u s)| ^ 2 ≤ (freq ^ 2 * ε ^ 2) * (s - r) ^ 4 := by linarith only [h1]
          _ ≤ (freq ^ 2 * ε) * (s - r) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hε2 (sq_nonneg _)) h4 (by positivity) (by positivity)
      have hBcos_bd : B (u s) * freq * cos (freq * u s) ≤ freq ^ 2 * ε * (s - r) ^ 2 := by
        calc B (u s) * freq * cos (freq * u s)
            ≤ |B (u s) * freq * cos (freq * u s)| := le_abs_self _
          _ = |B (u s)| * freq * |cos (freq * u s)| := by rw [abs_mul, abs_mul, abs_of_pos freq_pos]
          _ ≤ (freq * ε * (s - r) ^ 2) * freq * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hB_bd freq_pos.le) (abs_cos_le_one _)
                (abs_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg freq_pos.le hε_pos.le) (sq_nonneg _)) freq_pos.le)
          _ = freq ^ 2 * ε * (s - r) ^ 2 := by ring
      have hsin2_lb : c₀ * (s - r) ^ 2 ≤ sin (q s).2.1 ^ 2 := by
        rw [← sq_abs (sin (q s).2.1)]
        have := pow_le_pow_left₀ (by positivity) hsin_s 2
        calc c₀ * (s - r) ^ 2 = ((|cos (q r).2.1 * (q r).2.2| / 2) * |s - r|) ^ 2 := by
              rw [mul_pow, sq_abs]
          _ ≤ |sin (q s).2.1| ^ 2 := this
      have hsr_pos : 0 < (s - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hsr.ne)
      nlinarith only [hB2_bd, hBcos_bd, hsin2_lb, hε_small, hsr_pos]
    obtain ⟨δ, hδ, hδp⟩ := Metric.mem_nhdsWithin_iff.mp hvd_neg
    have hlt_sup : r - min δ (r - t₁) < sSup Z := by
      rw [← hr_sup]; linarith only [lt_min hδ (sub_pos.mpr ht₁_lt_r)]
    obtain ⟨s, hsZ, hsr⟩ := exists_lt_of_lt_csSup hZne hlt_sup
    have hlt_r : s < r := hsZ.1.2
    have hv_anti : StrictAntiOn v (Icc s r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc s r)
        (hcontv.mono fun y hy => ⟨le_trans hsZ.1.1 hy.1, hy.2⟩)
        (fun y hy => by
          rw [interior_Icc] at hy
          have hy_mem : y ∈ Ico 0 b := ⟨le_trans ht₁.1 (le_trans hsZ.1.1 hy.1.le), lt_trans hy.2 hr_lt_b⟩
          rw [(hasDerivAt_v (hq y hy_mem)).deriv]
          have hdist : dist y r < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]
            linarith only [hsr, hy.1, min_le_left δ (r - t₁)]
          exact mul_neg_of_pos_of_neg (sq_pos_of_pos (W_pos hp (u y))) (hδp ⟨Metric.mem_ball.mpr hdist, hy.2⟩))
    have := hv_anti ⟨le_rfl, hlt_r.le⟩ ⟨hlt_r.le, le_rfl⟩ hlt_r
    rw [hsZ.2, hv_r] at this
    exact lt_irrefl 0 this

lemma exp_15_16_T_ge_5 : (5 : ℝ) ≤ exp ((15 / 16 : ℝ) * T) := by
  have hsplit : exp ((15 / 16 : ℝ) * T) = exp T * exp (-(T / 16)) := by
    rw [← exp_add]; congr 1; ring
  rw [hsplit]
  have h1 : (5.8 : ℝ) < exp T := by
    rw [exp_T]
    have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have hnn : 0 ≤ √2 := sqrt_nonneg 2
    have : (1.4 : ℝ) < √2 := by nlinarith only [hsq, hnn]
    linarith only [this]
  have h2 : (7 / 8 : ℝ) ≤ exp (-(T / 16)) := by
    have ha := add_one_le_exp (-(T / 16))
    linarith only [ha, T_lt_two]
  nlinarith only [h1, h2]

lemma exp_small_le : exp ((1 : ℝ) / 1000) ≤ 101 / 100 := by
  have h := exp_bound (show |(1 / 1000 : ℝ)| ≤ 1 by norm_num) (n := 2) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h
  linarith only [(abs_le.mp h).2]

set_option maxHeartbeats 800000 in
lemma step_growth {p b C δ : ℝ} (hp : p ≠ 0) {q : ℝ → State} {k : ℤ} {σ : ℝ}
    {t_k t_a t_m t_b t_k1 : ℝ}
    (hq : ∀ t ∈ Ico 0 b, HasDerivAt q (field p (q t)) t)
    (hC : ∀ t ∈ Ico 0 b, (q t).1.2 ^ 2 + Ez p (q t) = C + W p (q t).1.1 ^ 2 * B (q t).1.1 ^ 2)
    (hEz_pos : ∀ t ∈ Ico 0 b, 0 < Ez p (q t))
    (hord : 0 ≤ t_k ∧ t_k ≤ t_a ∧ t_a ≤ t_m ∧ t_m ≤ t_b ∧ t_b ≤ t_k1 ∧ t_k1 < b)
    (hv_pos : ∀ t ∈ Icc t_k t_k1, 0 < (q t).1.2)
    (hEz_le : ∀ t ∈ Icc t_k t_k1, Ez p (q t) ≤ C)
    (hδ_val : δ = (1 : ℝ) / 1000000)
    (hC_small : ∀ t ∈ Icc t_k t_k1, C ≤ δ * W p (q t).1.1 ^ 2)
    (hσ : σ = 1 ∨ σ = -1)
    (hcos_pos : ∀ t ∈ Icc t_k t_k1, 0 < σ * cos (q t).2.1)
    (hu_k : (q t_k).1.1 = (k : ℝ) * T)
    (hu_a : (q t_a).1.1 = (k : ℝ) * T + T / 32)
    (hu_m : (q t_m).1.1 = (k : ℝ) * T + T / 2)
    (hu_b : (q t_b).1.1 = ((k + 1 : ℤ) : ℝ) * T - T / 32)
    (hu_k1 : (q t_k1).1.1 = ((k + 1 : ℤ) : ℝ) * T) :
    (5 / 4 : ℝ) * Ez p (q t_k) ≤ Ez p (q t_k1) := by
  set u : ℝ → ℝ := fun t => (q t).1.1
  set v : ℝ → ℝ := fun t => (q t).1.2
  set z : ℝ → ℝ := fun t => (q t).2.1
  set w : ℝ → ℝ := fun t => (q t).2.2
  set s : ℝ → ℝ := fun t => σ * sin (z t)
  set c : ℝ → ℝ := fun t => σ * cos (z t)
  set Wf : ℝ → ℝ := fun t => W p (u t)
  set Q : ℝ → ℝ := fun t => w t ^ 2 + v t * w t * s t + Wf t ^ 2 * s t ^ 2
  set Bk : ℝ → ℝ := fun t => sin (freq * (u t - (k : ℝ) * T))
  set Bdk : ℝ → ℝ := fun t => freq * cos (freq * (u t - (k : ℝ) * T))
  obtain ⟨h0_tk, htk_ta, hta_tm, htm_tb, htb_tk1, htk1_b⟩ := hord
  have hu_k' : u t_k = (k : ℝ) * T := hu_k
  have hu_a' : u t_a = (k : ℝ) * T + T / 32 := hu_a
  have hu_m' : u t_m = (k : ℝ) * T + T / 2 := hu_m
  have hu_b' : u t_b = ((k + 1 : ℤ) : ℝ) * T - T / 32 := hu_b
  have hu_k1' : u t_k1 = ((k + 1 : ℤ) : ℝ) * T := hu_k1
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsqrt_δ : √δ = (1 : ℝ) / 1000 := by
    rw [hδ_val]; norm_num
  have hδ_pos : 0 < δ := by rw [hδ_val]; norm_num
  have htk_b : t_k < b := by linarith only [htk_ta, hta_tm, htm_tb, htb_tk1, htk1_b]
  have hta_b : t_a < b := by linarith only [hta_tm, htm_tb, htb_tk1, htk1_b]
  have htm_b : t_m < b := by linarith only [htm_tb, htb_tk1, htk1_b]
  have htb_b : t_b < b := by linarith only [htb_tk1, htk1_b]
  have hta_0 : 0 ≤ t_a := by linarith only [h0_tk, htk_ta]
  have htm_0 : 0 ≤ t_m := by linarith only [hta_0, hta_tm]
  have htb_0 : 0 ≤ t_b := by linarith only [htm_0, htm_tb]
  have htk_tk1 : t_k ≤ t_k1 := by linarith only [htk_ta, hta_tm, htm_tb, htb_tk1]
  have hta_tb : t_a ≤ t_b := by linarith only [hta_tm, htm_tb]
  have hC_pos : 0 < C := lt_of_lt_of_le (hEz_pos t_k ⟨h0_tk, htk_b⟩) (hEz_le t_k ⟨le_rfl, htk_tk1⟩)
  have hsub_b : ∀ t ∈ Icc t_k t_k1, t ∈ Ico 0 b :=
    fun t h => ⟨le_trans h0_tk h.1, lt_of_le_of_lt h.2 htk1_b⟩
  have hsub_kk1 : ∀ t ∈ Icc t_a t_b, t ∈ Icc t_k t_k1 :=
    fun t h => ⟨le_trans htk_ta h.1, le_trans h.2 htb_tk1⟩
  have hmonou : MonotoneOn u (Icc t_k t_k1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t_k t_k1)
      (fun t h => (hasDerivAt_u (hq t (hsub_b t h))).continuousAt.continuousWithinAt)
      (fun t h => (hasDerivAt_u (hq t (hsub_b t (interior_subset h)))).differentiableAt.differentiableWithinAt)
      (fun t h => by rw [(hasDerivAt_u (hq t (hsub_b t (interior_subset h)))).deriv]; exact (hv_pos t (interior_subset h)).le)
  have hEz_mono : MonotoneOn (fun t => Ez p (q t)) (Icc t_k t_k1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t_k t_k1)
      (fun t h => (hasDerivAt_Ez (hq t (hsub_b t h))).continuousAt.continuousWithinAt)
      (fun t h => (hasDerivAt_Ez (hq t (hsub_b t (interior_subset h)))).differentiableAt.differentiableWithinAt)
      (fun t h => by
        rw [(hasDerivAt_Ez (hq t (hsub_b t (interior_subset h)))).deriv]
        have := hv_pos t (interior_subset h)
        positivity)
  -- Basic identities on [t_k, t_k1]
  have hs2 : ∀ t, s t ^ 2 = sin (z t) ^ 2 := fun t => by simp [s, mul_pow, hσ2]
  have hEz_eq : ∀ t, Ez p (q t) = w t ^ 2 + Wf t ^ 2 * s t ^ 2 := fun t => by unfold Ez; rw [hs2]
  have hBk_sq : ∀ t, Bk t ^ 2 = B (u t) ^ 2 := by
    intro t
    have : u t = (u t - (k : ℝ) * T) + (k : ℝ) * T := by ring
    unfold Bk B
    conv_rhs => rw [this]
    have h := B_add_int_mul_T (u t - (k : ℝ) * T) k
    unfold B at h
    have hpow2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [sq, ← mul_zpow]; norm_num
    rw [h, mul_pow, hpow2, one_mul]
  have hBk_prod : ∀ t, Bk t * Bdk t = B (u t) * freq * cos (freq * u t) := by
    intro t
    have : u t = (u t - (k : ℝ) * T) + (k : ℝ) * T := by ring
    have h1 := B_add_int_mul_T (u t - (k : ℝ) * T) k
    have h2 := cos_freq_add_int_mul_T (u t - (k : ℝ) * T) k
    unfold B at h1
    unfold Bk Bdk B
    conv_rhs => rw [this]
    rw [h1, h2]
    have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_zpow]; norm_num
    calc sin (freq * (u t - (k : ℝ) * T)) * (freq * cos (freq * (u t - (k : ℝ) * T)))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (sin (freq * (u t - (k : ℝ) * T)) * (freq * cos (freq * (u t - (k : ℝ) * T)))) := by rw [hpow, one_mul]
      _ = (-1 : ℝ) ^ k * sin (freq * (u t - (k : ℝ) * T)) * freq * ((-1 : ℝ) ^ k * cos (freq * (u t - (k : ℝ) * T))) := by ring
  -- Bounds on V, r, Q on [t_a, t_b]
  have hBk_ge : ∀ t ∈ Icc t_a t_b, (1 : ℝ) / 16 ≤ Bk t := by
    intro t ht
    have ht' : t ∈ Icc t_k t_k1 := hsub_kk1 t ht
    have hu1 : (k : ℝ) * T + T / 32 ≤ u t := by rw [← hu_a']; exact hmonou ⟨htk_ta, le_trans hta_tb htb_tk1⟩ ht' ht.1
    have hu2 : u t ≤ ((k + 1 : ℤ) : ℝ) * T - T / 32 := by rw [← hu_b']; exact hmonou ht' ⟨le_trans htk_ta hta_tb, htb_tk1⟩ ht.2
    push_cast at hu2
    set arg := freq * (u t - (k : ℝ) * T)
    have harg_lo : π / 32 ≤ arg := by
      have : T / 32 ≤ u t - (k : ℝ) * T := by linarith only [hu1]
      calc π / 32 = freq * (T / 32) := by rw [← freq_mul_T]; ring
        _ ≤ arg := mul_le_mul_of_nonneg_left this freq_pos.le
    have harg_hi : arg ≤ π - π / 32 := by
      have : u t - (k : ℝ) * T ≤ T - T / 32 := by linarith only [hu2]
      calc arg ≤ freq * (T - T / 32) := mul_le_mul_of_nonneg_left this freq_pos.le
        _ = freq * T - freq * (T / 32) := by ring
        _ = π - π / 32 := by rw [freq_mul_T]; unfold freq; field_simp [T_pos.ne']
    by_cases hhalf : arg ≤ π / 2
    · calc (1 : ℝ) / 16 = (2 / π) * (π / 32) := by field_simp [pi_pos.ne']; ring
        _ ≤ (2 / π) * arg := by gcongr
        _ ≤ sin arg := Real.mul_le_sin (by linarith only [pi_pos, harg_lo]) hhalf
    · change (1 : ℝ) / 16 ≤ sin arg
      rw [← sin_pi_sub arg]
      calc (1 : ℝ) / 16 = (2 / π) * (π / 32) := by field_simp [pi_pos.ne']; ring
        _ ≤ (2 / π) * (π - arg) := by gcongr; linarith only [harg_hi]
        _ ≤ sin (π - arg) := Real.mul_le_sin (by linarith only [pi_pos, harg_hi]) (by linarith only [hhalf])
  have hBk_nonneg : ∀ t ∈ Icc t_a t_b, 0 ≤ Bk t := fun t h => le_trans (by norm_num) (hBk_ge t h)
  have hBk_le1 : ∀ t, Bk t ≤ 1 := fun t => sin_le_one _
  have hV_bounds : ∀ t ∈ Icc t_a t_b,
      Bk t ≤ v t / Wf t ∧ v t / Wf t ≤ Bk t + √δ := by
    intro t ht
    have ht' : t ∈ Icc t_k t_k1 := hsub_kk1 t ht
    have hWp : 0 < Wf t := W_pos hp (u t)
    have hc := hC t (hsub_b t ht')
    rw [← hBk_sq t] at hc
    have hVsq : (v t / Wf t) ^ 2 = Bk t ^ 2 + (C - Ez p (q t)) / Wf t ^ 2 := by
      field_simp [hWp.ne']; linarith only [hc]
    have hdiff_nn : 0 ≤ (C - Ez p (q t)) / Wf t ^ 2 :=
      div_nonneg (sub_nonneg.mpr (hEz_le t ht')) (sq_nonneg _)
    have hdiff_le : (C - Ez p (q t)) / Wf t ^ 2 ≤ δ := by
      rw [div_le_iff₀ (sq_pos_of_pos hWp)]
      linarith only [hC_small t ht', hEz_pos t (hsub_b t ht')]
    have hV_nn : 0 ≤ v t / Wf t := div_nonneg (hv_pos t ht').le hWp.le
    have hBn := hBk_nonneg t ht
    have hsδ := sqrt_nonneg δ
    constructor
    · nlinarith only [hVsq, hdiff_nn, hV_nn, hBn]
    · have hsq : (v t / Wf t) ^ 2 ≤ (Bk t + √δ) ^ 2 := by
        rw [hVsq, add_sq, sq_sqrt hδ_pos.le]
        nlinarith only [hdiff_le, hBn, hsδ]
      nlinarith only [hsq, hV_nn, hBn, hsδ]
  have hr_bd : ∀ t ∈ Icc t_a t_b, |Wf t * w t * s t| ≤ Ez p (q t) / 2 := by
    intro t _
    rw [hEz_eq t, abs_mul, abs_mul, abs_of_nonneg (W_nonneg _ _)]
    have hsq1 : |w t| ^ 2 = w t ^ 2 := sq_abs _
    have hsq2 : |s t| ^ 2 = s t ^ 2 := sq_abs _
    nlinarith only [sq_nonneg (|w t| - Wf t * |s t|), hsq1, hsq2]
  have hQ_pos : ∀ t ∈ Icc t_a t_b, Ez p (q t) / 4 ≤ Q t := by
    intro t ht
    have ht' : t ∈ Icc t_k t_k1 := hsub_kk1 t ht
    have hWp : 0 < Wf t := W_pos hp (u t)
    have hVle : v t / Wf t ≤ 1 + √δ := le_trans (hV_bounds t ht).2 (by linarith only [hBk_le1 t])
    have hvw : |v t * w t * s t| ≤ (v t / Wf t) * (Ez p (q t) / 2) := by
      have : v t * w t * s t = (v t / Wf t) * (Wf t * w t * s t) := by field_simp [hWp.ne']
      rw [this, abs_mul, abs_of_nonneg (div_nonneg (hv_pos t ht').le hWp.le)]
      exact mul_le_mul_of_nonneg_left (hr_bd t ht) (div_nonneg (hv_pos t ht').le hWp.le)
    have hvw2 : |v t * w t * s t| ≤ (1 + √δ) * (Ez p (q t) / 2) :=
      le_trans hvw (mul_le_mul_of_nonneg_right hVle (by linarith only [hEz_pos t (hsub_b t ht')]))
    have h1 := neg_abs_le (v t * w t * s t)
    have hQeq : Q t = Ez p (q t) + v t * w t * s t := by unfold Q; rw [hEz_eq]; ring
    rw [hsqrt_δ] at hvw2
    linarith only [hQeq, h1, hvw2, hEz_pos t (hsub_b t ht')]
  -- Derivative of Q / Wf
  have hdQW : ∀ t ∈ Icc t_a t_b, HasDerivAt (fun r => Q r / Wf r)
      ((v t * (1 - c t) * (Wf t ^ 2 * s t ^ 2 - w t ^ 2) +
        (Wf t ^ 2 * Bk t * Bdk t + w t ^ 2 - C) * w t * s t) / Wf t) t := by
    intro t ht
    have ht' : t ∈ Icc t_k t_k1 := hsub_kk1 t ht
    have hqt := hq t (hsub_b t ht')
    have hWp : 0 < Wf t := W_pos hp (u t)
    have hds : HasDerivAt s (w t * c t) t :=
      (((Real.hasDerivAt_sin (z t)).comp t (hasDerivAt_z hqt)).const_mul σ).congr_deriv (by
        change σ * (cos (z t) * w t) = w t * (σ * cos (z t)); ring)
    have hdv : HasDerivAt v (Wf t ^ 2 * (Bk t ^ 2 + Bk t * Bdk t - s t ^ 2)) t :=
      (hasDerivAt_v hqt).congr_deriv (by
        change Wf t ^ 2 * (B (u t) ^ 2 + B (u t) * freq * cos (freq * u t) - sin (z t) ^ 2) = _
        rw [← hBk_sq t, ← hBk_prod t, ← hs2 t])
    have hdw : HasDerivAt w (-Wf t ^ 2 * s t * c t) t :=
      (hasDerivAt_w hqt).congr_deriv (by
        change -Wf t ^ 2 * sin (z t) * cos (z t) = -Wf t ^ 2 * (σ * sin (z t)) * (σ * cos (z t))
        linear_combination (Wf t ^ 2 * sin (z t) * cos (z t)) * hσ2)
    have hdW : HasDerivAt Wf (Wf t * v t) t := hasDerivAt_W_comp hqt
    have hdQ : HasDerivAt Q
        (2 * w t * (-Wf t ^ 2 * s t * c t) +
         (Wf t ^ 2 * (Bk t ^ 2 + Bk t * Bdk t - s t ^ 2) * w t * s t +
          v t * (-Wf t ^ 2 * s t * c t) * s t +
          v t * w t * (w t * c t)) +
         (2 * Wf t * (Wf t * v t) * s t ^ 2 + Wf t ^ 2 * (2 * s t * (w t * c t)))) t :=
      (((hdw.pow 2).add ((hdv.mul hdw).mul hds)).add ((hdW.pow 2).mul (hds.pow 2))).congr_deriv (by
        simp only [Pi.pow_apply, Pi.mul_apply]; ring)
    refine (hdQ.div hdW hWp.ne').congr_deriv ?_
    have hvc := hC t (hsub_b t ht')
    rw [← hBk_sq t, hEz_eq t] at hvc
    have hv2 : v t ^ 2 = C + Wf t ^ 2 * Bk t ^ 2 - w t ^ 2 - Wf t ^ 2 * s t ^ 2 := by linarith only [hvc]
    have hQt : Q t = w t ^ 2 + v t * w t * s t + Wf t ^ 2 * s t ^ 2 := rfl
    field_simp [hWp.ne']
    rw [hQt]
    linear_combination -(w t * s t) * hv2
  -- Core inequality for log(Q/Wf) derivative + error
  have hlog_err : ∀ t ∈ Icc t_a t_b,
      ((v t * (1 - c t) * (Wf t ^ 2 * s t ^ 2 - w t ^ 2) + (w t ^ 2 - C) * w t * s t) / Q t) +
        36 * δ * v t ≥ 0 := by
    intro t ht
    have ht' : t ∈ Icc t_k t_k1 := hsub_kk1 t ht
    have hWp : 0 < Wf t := W_pos hp (u t)
    have hEpos := hEz_pos t (hsub_b t ht')
    have hQp : 0 < Q t := lt_of_lt_of_le (by linarith only [hEpos]) (hQ_pos t ht)
    have hE_le := hEz_le t ht'
    have hc_pos := hcos_pos t ht'
    have hc2 : s t ^ 2 + c t ^ 2 = 1 := by simp [s, c, mul_pow, hσ2, sin_sq_add_cos_sq]
    have h1mc : 0 ≤ 1 - c t ∧ 1 - c t ≤ s t ^ 2 := by
      constructor
      · nlinarith only [sq_nonneg (s t), hc_pos, hc2]
      · have : 1 - c t = s t ^ 2 / (1 + c t) := by
          field_simp [show (1 + c t : ℝ) ≠ 0 by linarith only [hc_pos]]
          linarith only [hc2]
        rw [this]
        exact div_le_self (sq_nonneg _) (by linarith only [hc_pos])
    have hs2_le : s t ^ 2 ≤ C / Wf t ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hWp)]
      rw [hEz_eq t] at hE_le; linarith only [hE_le, sq_nonneg (w t)]
    have hterm1 : |v t * (1 - c t) * (Wf t ^ 2 * s t ^ 2 - w t ^ 2)| / Q t ≤ 4 * δ * v t := by
      have habs : |Wf t ^ 2 * s t ^ 2 - w t ^ 2| ≤ Ez p (q t) := by
        rw [hEz_eq t, abs_le]
        constructor <;> nlinarith only [sq_nonneg (w t), sq_nonneg (Wf t * s t)]
      calc |v t * (1 - c t) * (Wf t ^ 2 * s t ^ 2 - w t ^ 2)| / Q t
          = v t * (1 - c t) * |Wf t ^ 2 * s t ^ 2 - w t ^ 2| / Q t := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hv_pos t ht').le, abs_of_nonneg h1mc.1]
        _ ≤ v t * (C / Wf t ^ 2) * Ez p (q t) / (Ez p (q t) / 4) := by
            have hv0 := (hv_pos t ht').le
            have hnum : v t * (1 - c t) * |Wf t ^ 2 * s t ^ 2 - w t ^ 2| ≤
                v t * (C / Wf t ^ 2) * Ez p (q t) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (le_trans h1mc.2 hs2_le) hv0)
                habs (abs_nonneg _) (mul_nonneg hv0 (div_nonneg hC_pos.le (sq_nonneg _)))
            exact div_le_div₀ (mul_nonneg (mul_nonneg hv0 (div_nonneg hC_pos.le (sq_nonneg _))) hEpos.le)
              hnum (by linarith only [hEpos]) (hQ_pos t ht)
        _ = 4 * (C / Wf t ^ 2) * v t := by field_simp [hEpos.ne']
        _ ≤ 4 * δ * v t := by
            have hCd : C / Wf t ^ 2 ≤ δ := (div_le_iff₀ (sq_pos_of_pos hWp)).mpr (hC_small t ht')
            have hv0 := (hv_pos t ht').le
            nlinarith only [hCd, hv0]
    have hterm2 : |(w t ^ 2 - C) * w t * s t| / Q t ≤ 32 * δ * v t := by
      have hwC : |w t ^ 2 - C| ≤ C := by
        have hw_le : w t ^ 2 ≤ C := by
          rw [hEz_eq t] at hE_le
          linarith only [hE_le, mul_nonneg (sq_nonneg (Wf t)) (sq_nonneg (s t))]
        rw [abs_le]; constructor <;> linarith only [hw_le, sq_nonneg (w t)]
      have hws : |w t * s t| ≤ Ez p (q t) / (2 * Wf t) := by
        have hrb := hr_bd t ht
        rw [abs_mul, abs_mul, abs_of_pos hWp] at hrb
        rw [abs_mul]
        calc |w t| * |s t| = Wf t * |w t| * |s t| / Wf t := by field_simp [hWp.ne']
          _ ≤ (Ez p (q t) / 2) / Wf t := div_le_div_of_nonneg_right hrb hWp.le
          _ = Ez p (q t) / (2 * Wf t) := by ring
      have hv_ge : Wf t / 16 ≤ v t := by
        have h1 : (1 : ℝ) / 16 ≤ v t / Wf t := le_trans (hBk_ge t ht) (hV_bounds t ht).1
        have h2 := (le_div_iff₀ hWp).mp h1
        linarith only [h2]
      calc |(w t ^ 2 - C) * w t * s t| / Q t
          = |w t ^ 2 - C| * |w t * s t| / Q t := by rw [mul_assoc, abs_mul]
        _ ≤ C * (Ez p (q t) / (2 * Wf t)) / (Ez p (q t) / 4) :=
            div_le_div₀ (mul_nonneg hC_pos.le (div_nonneg hEpos.le (by positivity)))
              (mul_le_mul hwC hws (abs_nonneg _) hC_pos.le)
              (by linarith only [hEpos]) (hQ_pos t ht)
        _ = 2 * C / Wf t := by field_simp [hEpos.ne', hWp.ne']; ring
        _ = 32 * (C / Wf t ^ 2) * (Wf t / 16) := by field_simp [hWp.ne']; ring
        _ ≤ 32 * δ * v t := by
            have hCdiv : C / Wf t ^ 2 ≤ δ := (div_le_iff₀ (sq_pos_of_pos hWp)).mpr (hC_small t ht')
            exact mul_le_mul (by linarith only [hCdiv]) hv_ge (by positivity) (by positivity)
    have hsplit : (v t * (1 - c t) * (Wf t ^ 2 * s t ^ 2 - w t ^ 2) + (w t ^ 2 - C) * w t * s t) / Q t ≥
        -(|v t * (1 - c t) * (Wf t ^ 2 * s t ^ 2 - w t ^ 2)| / Q t) - |(w t ^ 2 - C) * w t * s t| / Q t := by
      have h1 := neg_abs_le (v t * (1 - c t) * (Wf t ^ 2 * s t ^ 2 - w t ^ 2))
      have h2 := neg_abs_le ((w t ^ 2 - C) * w t * s t)
      rw [add_div]
      have h1' := div_le_div_of_nonneg_right h1 hQp.le
      have h2' := div_le_div_of_nonneg_right h2 hQp.le
      rw [neg_div] at h1' h2'
      linarith only [h1', h2']
    linarith only [hsplit, hterm1, hterm2]
  -- Bound on the r / (1 + V * r) factor
  have hrat_bound : ∀ t ∈ Icc t_a t_b,
      -1 / (2 - Bk t - √δ) ≤ Wf t * w t * s t / Q t ∧
      Wf t * w t * s t / Q t ≤ 1 / (2 + Bk t) := by
    intro t ht
    have ht' : t ∈ Icc t_k t_k1 := hsub_kk1 t ht
    have hWp : 0 < Wf t := W_pos hp (u t)
    have hEpos := hEz_pos t (hsub_b t ht')
    have hQp : 0 < Q t := lt_of_lt_of_le (by linarith only [hEpos]) (hQ_pos t ht)
    have hV := hV_bounds t ht
    have hr := abs_le.mp (hr_bd t ht)
    have hQeq : Q t = Ez p (q t) + (v t / Wf t) * (Wf t * w t * s t) := by
      unfold Q; rw [hEz_eq]; field_simp [hWp.ne']; ring
    have hd1 : 0 < 2 - Bk t - √δ := by rw [hsqrt_δ]; linarith only [hBk_le1 t]
    have hd2 : 0 < 2 + Bk t := by linarith only [hBk_nonneg t ht]
    constructor
    · rw [div_le_div_iff₀ hd1 hQp, hQeq]
      by_cases hX : 0 ≤ Wf t * w t * s t
      · have h1 : 0 ≤ 2 + v t / Wf t - Bk t - √δ := by rw [hsqrt_δ]; linarith only [hV.1]
        have h2 := mul_nonneg hX h1
        linarith only [h2, hEpos]
      · have h1 : 2 + v t / Wf t - Bk t - √δ ≤ 2 := by linarith only [hV.2]
        have h2 : (Wf t * w t * s t) * 2 ≤ (Wf t * w t * s t) * (2 + v t / Wf t - Bk t - √δ) :=
          mul_le_mul_of_nonpos_left h1 (le_of_not_ge hX)
        linarith only [h2, hr.1]
    · rw [div_le_div_iff₀ hQp hd2, hQeq]
      by_cases hX : 0 ≤ Wf t * w t * s t
      · have h1 : 2 + Bk t - v t / Wf t ≤ 2 := by linarith only [hV.1]
        have h2 : (Wf t * w t * s t) * (2 + Bk t - v t / Wf t) ≤ (Wf t * w t * s t) * 2 :=
          mul_le_mul_of_nonneg_left h1 hX
        linarith only [h2, hr.2]
      · have h1 : 0 ≤ 2 + Bk t - v t / Wf t := by rw [hsqrt_δ] at hV; linarith only [hV.2]
        have h2 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hX) h1
        linarith only [h2, hEpos]
  -- Monotonicity on [t_a, t_m]
  have hmono_L : MonotoneOn
      (fun t => log (Q t / (Wf t * (2 - Bk t - √δ))) + 36 * δ * u t) (Icc t_a t_m) := by
    have hd : ∀ t ∈ Icc t_a t_m, HasDerivAt
        (fun r => log (Q r / (Wf r * (2 - Bk r - √δ))) + 36 * δ * u r)
        (((v t * (1 - c t) * (Wf t ^ 2 * s t ^ 2 - w t ^ 2) + (w t ^ 2 - C) * w t * s t) / Q t + 36 * δ * v t) +
         ((Wf t * w t * s t / Q t) * (Wf t * Bk t / v t) + 1 / (2 - Bk t - √δ)) * (v t * Bdk t)) t := by
      intro t ht
      have htab : t ∈ Icc t_a t_b := ⟨ht.1, le_trans ht.2 htm_tb⟩
      have ht' : t ∈ Icc t_k t_k1 := hsub_kk1 t htab
      have hWp : 0 < Wf t := W_pos hp (u t)
      have hQp : 0 < Q t := lt_of_lt_of_le (by linarith only [hEz_pos t (hsub_b t ht')]) (hQ_pos t htab)
      have hd_pos : 0 < 2 - Bk t - √δ := by rw [hsqrt_δ]; linarith only [hBk_le1 t]
      have hdBk : HasDerivAt Bk (Bdk t * v t) t := by
        have h1 : HasDerivAt (fun r => u r - (k : ℝ) * T) (v t) t :=
          (hasDerivAt_u (hq t (hsub_b t ht'))).sub_const ((k : ℝ) * T)
        have h2 : HasDerivAt (fun r => freq * (u r - (k : ℝ) * T)) (freq * v t) t :=
          h1.const_mul freq
        exact ((Real.hasDerivAt_sin (freq * (u t - (k : ℝ) * T))).comp t h2).congr_deriv (by
          change cos (freq * (u t - (k : ℝ) * T)) * (freq * v t) =
            freq * cos (freq * (u t - (k : ℝ) * T)) * v t
          ring)
      have hd1 := hdQW t htab
      have hd2 : HasDerivAt (fun r => 2 - Bk r - √δ) (-(Bdk t * v t)) t :=
        (hdBk.const_sub (2 : ℝ)).sub_const √δ
      have hdq := hd1.div hd2 hd_pos.ne'
      have hdl := (Real.hasDerivAt_log (div_pos (div_pos hQp hWp) hd_pos).ne').comp t hdq
      have hdu' := (hasDerivAt_u (hq t (hsub_b t ht'))).const_mul (36 * δ)
      have hsum := hdl.add hdu'
      have hsum' : HasDerivAt
          (fun r => log (Q r / (Wf r * (2 - Bk r - √δ))) + 36 * δ * u r) _ t :=
        hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
          change log (Q r / (Wf r * (2 - Bk r - √δ))) + 36 * δ * u r =
            log (Q r / Wf r / (2 - Bk r - √δ)) + 36 * δ * u r
          rw [div_div])
      refine hsum'.congr_deriv ?_
      have hWp' : Wf t ≠ 0 := hWp.ne'
      have hv' : v t ≠ 0 := (hv_pos t ht').ne'
      change (Q t / Wf t / (2 - Bk t - √δ))⁻¹ *
        (((v t * (1 - c t) * (Wf t ^ 2 * s t ^ 2 - w t ^ 2) + (Wf t ^ 2 * Bk t * Bdk t + w t ^ 2 - C) * w t * s t) / Wf t *
          (2 - Bk t - √δ) - Q t / Wf t * -(Bdk t * v t)) / (2 - Bk t - √δ) ^ 2) + 36 * δ * v t = _
      field_simp [hQp.ne', hWp', hd_pos.ne', hv']
      ring
    apply monotoneOn_of_deriv_nonneg (convex_Icc t_a t_m)
      (fun t h => (hd t h).continuousAt.continuousWithinAt)
      (fun t h => (hd t (interior_subset h)).differentiableAt.differentiableWithinAt)
      (fun t h => by
        have ht := interior_subset h
        have htab : t ∈ Icc t_a t_b := ⟨ht.1, le_trans ht.2 htm_tb⟩
        have ht' : t ∈ Icc t_k t_k1 := hsub_kk1 t htab
        rw [(hd t ht).deriv]
        have herr := hlog_err t htab
        have hrat := (hrat_bound t htab).1
        have hhd_pos : 0 < 2 - Bk t - √δ := by rw [hsqrt_δ]; linarith only [hBk_le1 t]
        have hWB_le1 : Wf t * Bk t / v t ≤ 1 := by
          rw [div_le_one (hv_pos t ht')]
          have := (le_div_iff₀ (W_pos hp (u t))).mp (hV_bounds t htab).1
          linarith only [this]
        have hWB_nn : 0 ≤ Wf t * Bk t / v t :=
          div_nonneg (mul_nonneg (W_nonneg _ _) (hBk_nonneg t htab)) (hv_pos t ht').le
        have hBdk_nn : 0 ≤ Bdk t := by
          have hu1 : (k : ℝ) * T + T / 32 ≤ u t := by rw [← hu_a']; exact hmonou ⟨htk_ta, le_trans hta_tb htb_tk1⟩ ht' ht.1
          have hu2 : u t ≤ (k : ℝ) * T + T / 2 := by rw [← hu_m']; exact hmonou ht' ⟨le_trans htk_ta hta_tm, le_trans htm_tb htb_tk1⟩ ht.2
          have harg0 : 0 ≤ freq * (u t - (k : ℝ) * T) := mul_nonneg freq_pos.le (by linarith only [hu1, T_pos])
          have harg1 : freq * (u t - (k : ℝ) * T) ≤ π / 2 := by
            calc freq * (u t - (k : ℝ) * T) ≤ freq * (T / 2) := mul_le_mul_of_nonneg_left (by linarith only [hu2]) freq_pos.le
              _ = π / 2 := by rw [← freq_mul_T]; ring
          exact mul_nonneg freq_pos.le (cos_nonneg_of_mem_Icc ⟨by linarith only [pi_pos, harg0], harg1⟩)
        have hterm3 : 0 ≤ (Wf t * w t * s t / Q t) * (Wf t * Bk t / v t) + 1 / (2 - Bk t - √δ) := by
          have hneg : -1 / (2 - Bk t - √δ) ≤ 0 := by rw [neg_div]; exact neg_nonpos.mpr (by positivity)
          have hmul1 : (-1 / (2 - Bk t - √δ)) * 1 ≤ (-1 / (2 - Bk t - √δ)) * (Wf t * Bk t / v t) :=
            mul_le_mul_of_nonpos_left hWB_le1 hneg
          have hmul2 : (-1 / (2 - Bk t - √δ)) * (Wf t * Bk t / v t) ≤
              (Wf t * w t * s t / Q t) * (Wf t * Bk t / v t) :=
            mul_le_mul_of_nonneg_right hrat hWB_nn
          have hadd : (-1 / (2 - Bk t - √δ)) + 1 / (2 - Bk t - √δ) = 0 := by ring
          linarith only [hmul1, hmul2, hadd]
        have hprod := mul_nonneg hterm3 (mul_nonneg (hv_pos t ht').le hBdk_nn)
        linarith only [herr, hprod])
  -- Monotonicity on [t_m, t_b]
  have hmono_R : MonotoneOn
      (fun t => log (Q t / (Wf t * (2 + Bk t))) + 36 * δ * u t) (Icc t_m t_b) := by
    have hd : ∀ t ∈ Icc t_m t_b, HasDerivAt
        (fun r => log (Q r / (Wf r * (2 + Bk r))) + 36 * δ * u r)
        (((v t * (1 - c t) * (Wf t ^ 2 * s t ^ 2 - w t ^ 2) + (w t ^ 2 - C) * w t * s t) / Q t + 36 * δ * v t) +
         ((Wf t * w t * s t / Q t) * (Wf t * Bk t / v t) - 1 / (2 + Bk t)) * (v t * Bdk t)) t := by
      intro t ht
      have htab : t ∈ Icc t_a t_b := ⟨le_trans hta_tm ht.1, ht.2⟩
      have ht' : t ∈ Icc t_k t_k1 := hsub_kk1 t htab
      have hWp : 0 < Wf t := W_pos hp (u t)
      have hQp : 0 < Q t := lt_of_lt_of_le (by linarith only [hEz_pos t (hsub_b t ht')]) (hQ_pos t htab)
      have hd_pos : 0 < 2 + Bk t := by linarith only [hBk_nonneg t htab]
      have hdBk : HasDerivAt Bk (Bdk t * v t) t := by
        have h1 : HasDerivAt (fun r => u r - (k : ℝ) * T) (v t) t :=
          (hasDerivAt_u (hq t (hsub_b t ht'))).sub_const ((k : ℝ) * T)
        have h2 : HasDerivAt (fun r => freq * (u r - (k : ℝ) * T)) (freq * v t) t :=
          h1.const_mul freq
        exact ((Real.hasDerivAt_sin (freq * (u t - (k : ℝ) * T))).comp t h2).congr_deriv (by
          change cos (freq * (u t - (k : ℝ) * T)) * (freq * v t) =
            freq * cos (freq * (u t - (k : ℝ) * T)) * v t
          ring)
      have hd1 := hdQW t htab
      have hd2 : HasDerivAt (fun r => 2 + Bk r) (Bdk t * v t) t :=
        hdBk.const_add (2 : ℝ)
      have hdq := hd1.div hd2 hd_pos.ne'
      have hdl := (Real.hasDerivAt_log (div_pos (div_pos hQp hWp) hd_pos).ne').comp t hdq
      have hdu' := (hasDerivAt_u (hq t (hsub_b t ht'))).const_mul (36 * δ)
      have hsum := hdl.add hdu'
      have hsum' : HasDerivAt
          (fun r => log (Q r / (Wf r * (2 + Bk r))) + 36 * δ * u r) _ t :=
        hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
          change log (Q r / (Wf r * (2 + Bk r))) + 36 * δ * u r =
            log (Q r / Wf r / (2 + Bk r)) + 36 * δ * u r
          rw [div_div])
      refine hsum'.congr_deriv ?_
      have hWp' : Wf t ≠ 0 := hWp.ne'
      have hv' : v t ≠ 0 := (hv_pos t ht').ne'
      change (Q t / Wf t / (2 + Bk t))⁻¹ *
        (((v t * (1 - c t) * (Wf t ^ 2 * s t ^ 2 - w t ^ 2) + (Wf t ^ 2 * Bk t * Bdk t + w t ^ 2 - C) * w t * s t) / Wf t *
          (2 + Bk t) - Q t / Wf t * (Bdk t * v t)) / (2 + Bk t) ^ 2) + 36 * δ * v t = _
      field_simp [hQp.ne', hWp', hd_pos.ne', hv']
      ring
    apply monotoneOn_of_deriv_nonneg (convex_Icc t_m t_b)
      (fun t h => (hd t h).continuousAt.continuousWithinAt)
      (fun t h => (hd t (interior_subset h)).differentiableAt.differentiableWithinAt)
      (fun t h => by
        have ht := interior_subset h
        have htab : t ∈ Icc t_a t_b := ⟨le_trans hta_tm ht.1, ht.2⟩
        have ht' : t ∈ Icc t_k t_k1 := hsub_kk1 t htab
        rw [(hd t ht).deriv]
        have herr := hlog_err t htab
        have hrat := (hrat_bound t htab).2
        have hd_pos : 0 < 2 + Bk t := by linarith only [hBk_nonneg t htab]
        have hWB_le1 : Wf t * Bk t / v t ≤ 1 := by
          rw [div_le_one (hv_pos t ht')]
          have := (le_div_iff₀ (W_pos hp (u t))).mp (hV_bounds t htab).1
          linarith only [this]
        have hWB_nn : 0 ≤ Wf t * Bk t / v t :=
          div_nonneg (mul_nonneg (W_nonneg _ _) (hBk_nonneg t htab)) (hv_pos t ht').le
        have hBdk_np : Bdk t ≤ 0 := by
          have hu1 : (k : ℝ) * T + T / 2 ≤ u t := by rw [← hu_m']; exact hmonou ⟨le_trans htk_ta hta_tm, le_trans htm_tb htb_tk1⟩ ht' ht.1
          have hu2 : u t ≤ ((k + 1 : ℤ) : ℝ) * T - T / 32 := by rw [← hu_b']; exact hmonou ht' ⟨le_trans htk_ta hta_tb, htb_tk1⟩ ht.2
          push_cast at hu2
          have harg1 : π / 2 ≤ freq * (u t - (k : ℝ) * T) := by
            calc π / 2 = freq * (T / 2) := by rw [← freq_mul_T]; ring
              _ ≤ freq * (u t - (k : ℝ) * T) := mul_le_mul_of_nonneg_left (by linarith only [hu1]) freq_pos.le
          have harg2 : freq * (u t - (k : ℝ) * T) ≤ π + π / 2 := by
            calc freq * (u t - (k : ℝ) * T) ≤ freq * T := mul_le_mul_of_nonneg_left (by linarith only [hu2, T_pos]) freq_pos.le
              _ = π := freq_mul_T
              _ ≤ π + π / 2 := by linarith only [pi_pos]
          exact mul_nonpos_of_nonneg_of_nonpos freq_pos.le (cos_nonpos_of_pi_div_two_le_of_le harg1 harg2)
        have hterm3 : (Wf t * w t * s t / Q t) * (Wf t * Bk t / v t) - 1 / (2 + Bk t) ≤ 0 := by
          have h1 : (Wf t * w t * s t / Q t) * (Wf t * Bk t / v t) ≤ (1 / (2 + Bk t)) * (Wf t * Bk t / v t) :=
            mul_le_mul_of_nonneg_right hrat hWB_nn
          have h2 : (1 / (2 + Bk t)) * (Wf t * Bk t / v t) ≤ 1 / (2 + Bk t) :=
            mul_le_of_le_one_right (by positivity) hWB_le1
          linarith only [h1, h2]
        have hprod := mul_nonneg_of_nonpos_of_nonpos hterm3 (mul_nonpos_of_nonneg_of_nonpos (hv_pos t ht').le hBdk_np)
        linarith only [herr, hprod])
  -- Combine monotonicity at t_a, t_m, t_b!
  have h1 := hmono_L ⟨le_rfl, hta_tm⟩ ⟨hta_tm, le_rfl⟩ hta_tm
  have h2 := hmono_R ⟨le_rfl, htm_tb⟩ ⟨htm_tb, le_rfl⟩ htm_tb
  have hBk_m : Bk t_m = 1 := by
    unfold Bk; rw [hu_m']
    rw [show (k : ℝ) * T + T / 2 - (k : ℝ) * T = T / 2 by ring,
      show freq * (T / 2) = π / 2 by rw [← freq_mul_T]; ring, sin_pi_div_two]
  have hBk_a : Bk t_a ≤ (1 : ℝ) / 8 := by
    unfold Bk; rw [hu_a', show (k : ℝ) * T + T / 32 - (k : ℝ) * T = T / 32 by ring,
      show freq * (T / 32) = π / 32 by rw [← freq_mul_T]; ring]
    calc sin (π / 32) ≤ π / 32 := sin_le (by linarith only [pi_pos])
      _ ≤ 4 / 32 := by gcongr; exact pi_lt_four.le
      _ = 1 / 8 := by norm_num
  have hBk_b : Bk t_b ≤ (1 : ℝ) / 8 := by
    unfold Bk; rw [hu_b']; push_cast
    rw [show ((k : ℝ) + 1) * T - T / 32 - (k : ℝ) * T = T - T / 32 by ring,
      show freq * (T - T / 32) = π - π / 32 by
        rw [mul_sub, freq_mul_T]; unfold freq; field_simp [T_pos.ne'],
      sin_pi_sub]
    calc sin (π / 32) ≤ π / 32 := sin_le (by linarith only [pi_pos])
      _ ≤ 4 / 32 := by gcongr; exact pi_lt_four.le
      _ = 1 / 8 := by norm_num
  have hta_ab : t_a ∈ Icc t_a t_b := ⟨le_rfl, hta_tb⟩
  have htm_ab : t_m ∈ Icc t_a t_b := ⟨hta_tm, htm_tb⟩
  have htb_ab : t_b ∈ Icc t_a t_b := ⟨hta_tb, le_rfl⟩
  have hQa_p : 0 < Q t_a := lt_of_lt_of_le (by linarith only [hEz_pos t_a ⟨hta_0, hta_b⟩]) (hQ_pos t_a hta_ab)
  have hQm_p : 0 < Q t_m := lt_of_lt_of_le (by linarith only [hEz_pos t_m ⟨htm_0, htm_b⟩]) (hQ_pos t_m htm_ab)
  have hQb_p : 0 < Q t_b := lt_of_lt_of_le (by linarith only [hEz_pos t_b ⟨htb_0, htb_b⟩]) (hQ_pos t_b htb_ab)
  have hexp1 : (Q t_a / (Wf t_a * (2 - Bk t_a - √δ))) ≤
      (Q t_m / (Wf t_m * (1 - √δ))) * exp (36 * δ * (u t_m - u t_a)) := by
    have h1e := exp_le_exp.mpr h1
    rw [exp_add, exp_log (div_pos hQa_p (mul_pos (W_pos hp _) (by rw [hsqrt_δ]; linarith only [hBk_le1 t_a]))),
        exp_add, exp_log (div_pos hQm_p (mul_pos (W_pos hp _) (by rw [hBk_m, hsqrt_δ]; norm_num)))] at h1e
    have hsub_eq : exp (36 * δ * u t_m) / exp (36 * δ * u t_a) = exp (36 * δ * (u t_m - u t_a)) := by
      rw [← exp_sub]; congr 1; ring
    have heq_m : 2 - Bk t_m - √δ = 1 - √δ := by rw [hBk_m]; ring
    rw [heq_m] at h1e
    rw [← hsub_eq, mul_div_assoc', le_div_iff₀ (exp_pos _)]
    exact h1e
  have hexp2 : (Q t_m / (Wf t_m * 3)) ≤
      (Q t_b / (Wf t_b * (2 + Bk t_b))) * exp (36 * δ * (u t_b - u t_m)) := by
    have h2e := exp_le_exp.mpr h2
    rw [exp_add, exp_log (div_pos hQm_p (mul_pos (W_pos hp _) (by rw [hBk_m]; norm_num))),
        exp_add, exp_log (div_pos hQb_p (mul_pos (W_pos hp _) (by linarith only [hBk_nonneg t_b htb_ab])))] at h2e
    have hsub_eq : exp (36 * δ * u t_b) / exp (36 * δ * u t_m) = exp (36 * δ * (u t_b - u t_m)) := by
      rw [← exp_sub]; congr 1; ring
    have heq_m : 2 + Bk t_m = 3 := by rw [hBk_m]; norm_num
    rw [heq_m] at h2e
    rw [← hsub_eq, mul_div_assoc', le_div_iff₀ (exp_pos _)]
    exact h2e
  have hQ_ratio : (Q t_a / Wf t_a) * ((1 - √δ) / 3) ≤
      (Q t_b / Wf t_b) * exp (36 * δ * (u t_b - u t_a)) := by
    have hd_a_pos : 0 < 2 - Bk t_a - √δ := by rw [hsqrt_δ]; linarith only [hBk_a]
    have hd_a_le : 2 - Bk t_a - √δ ≤ 2 := by linarith only [hBk_nonneg t_a hta_ab, sqrt_nonneg δ]
    have hd_b_ge : 2 ≤ 2 + Bk t_b := by linarith only [hBk_nonneg t_b htb_ab]
    have h1' : (Q t_a / Wf t_a) * ((1 - √δ) / 2) ≤ (Q t_m / Wf t_m) * exp (36 * δ * (u t_m - u t_a)) := by
      have hpos : 0 < 1 - √δ := by rw [hsqrt_δ]; norm_num
      have hmul : (Q t_a / (Wf t_a * (2 - Bk t_a - √δ))) * (1 - √δ) ≤
          (Q t_m / Wf t_m) * exp (36 * δ * (u t_m - u t_a)) := by
        calc (Q t_a / (Wf t_a * (2 - Bk t_a - √δ))) * (1 - √δ)
            ≤ ((Q t_m / (Wf t_m * (1 - √δ))) * exp (36 * δ * (u t_m - u t_a))) * (1 - √δ) :=
              mul_le_mul_of_nonneg_right hexp1 hpos.le
          _ = (Q t_m / Wf t_m) * exp (36 * δ * (u t_m - u t_a)) := by
              have hne : Wf t_m ≠ 0 := (W_pos hp (u t_m)).ne'
              field_simp [hpos.ne', hne]
      calc (Q t_a / Wf t_a) * ((1 - √δ) / 2)
          = (Q t_a / (Wf t_a * 2)) * (1 - √δ) := by ring
        _ ≤ (Q t_a / (Wf t_a * (2 - Bk t_a - √δ))) * (1 - √δ) := by
            have h1 : Q t_a / (Wf t_a * 2) ≤ Q t_a / (Wf t_a * (2 - Bk t_a - √δ)) :=
              div_le_div_of_nonneg_left hQa_p.le (mul_pos (W_pos hp (u t_a)) hd_a_pos)
                (mul_le_mul_of_nonneg_left hd_a_le (W_nonneg _ _))
            exact mul_le_mul_of_nonneg_right h1 hpos.le
        _ ≤ (Q t_m / Wf t_m) * exp (36 * δ * (u t_m - u t_a)) := hmul
    have h2' : (Q t_m / Wf t_m) * (2 / 3) ≤ (Q t_b / Wf t_b) * exp (36 * δ * (u t_b - u t_m)) := by
      have hmul : (Q t_m / (Wf t_m * 3)) * 2 ≤
          (Q t_b / (Wf t_b * (2 + Bk t_b))) * exp (36 * δ * (u t_b - u t_m)) * 2 :=
        mul_le_mul_of_nonneg_right hexp2 (by norm_num)
      calc (Q t_m / Wf t_m) * (2 / 3) = (Q t_m / (Wf t_m * 3)) * 2 := by ring
        _ ≤ (Q t_b / (Wf t_b * (2 + Bk t_b))) * 2 * exp (36 * δ * (u t_b - u t_m)) := by linarith only [hmul]
        _ ≤ (Q t_b / (Wf t_b * 2)) * 2 * exp (36 * δ * (u t_b - u t_m)) := by
            have h1 : Q t_b / (Wf t_b * (2 + Bk t_b)) ≤ Q t_b / (Wf t_b * 2) :=
              div_le_div_of_nonneg_left hQb_p.le (mul_pos (W_pos hp (u t_b)) (by norm_num))
                (mul_le_mul_of_nonneg_left hd_b_ge (W_nonneg _ _))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by norm_num)) (exp_pos _).le
        _ = (Q t_b / Wf t_b) * exp (36 * δ * (u t_b - u t_m)) := by
            have hne : Wf t_b ≠ 0 := (W_pos hp (u t_b)).ne'
            field_simp [hne]
    calc (Q t_a / Wf t_a) * ((1 - √δ) / 3)
        = (Q t_a / Wf t_a) * ((1 - √δ) / 2) * (2 / 3) := by ring
      _ ≤ (Q t_m / Wf t_m) * exp (36 * δ * (u t_m - u t_a)) * (2 / 3) :=
          mul_le_mul_of_nonneg_right h1' (by norm_num)
      _ = (Q t_m / Wf t_m) * (2 / 3) * exp (36 * δ * (u t_m - u t_a)) := by ring
      _ ≤ (Q t_b / Wf t_b) * exp (36 * δ * (u t_b - u t_m)) * exp (36 * δ * (u t_m - u t_a)) :=
          mul_le_mul_of_nonneg_right h2' (exp_pos _).le
      _ = (Q t_b / Wf t_b) * exp (36 * δ * (u t_b - u t_a)) := by
          rw [mul_assoc, ← exp_add]; congr 2; ring
  -- Compare Q with Ez at t_a and t_b
  have hQa_lb : (13 : ℝ) / 14 * Ez p (q t_a) ≤ Q t_a := by
    have hVle : v t_a / Wf t_a ≤ (1 : ℝ) / 7 := by
      have hV := (hV_bounds t_a hta_ab).2; rw [hsqrt_δ] at hV; linarith only [hV, hBk_a]
    have hvw : |v t_a * w t_a * s t_a| ≤ (v t_a / Wf t_a) * (Ez p (q t_a) / 2) := by
      have : v t_a * w t_a * s t_a = (v t_a / Wf t_a) * (Wf t_a * w t_a * s t_a) := by
        have hne : Wf t_a ≠ 0 := (W_pos hp (u t_a)).ne'
        field_simp [hne]
      rw [this, abs_mul, abs_of_nonneg (div_nonneg (hv_pos t_a (hsub_kk1 t_a hta_ab)).le (W_pos hp (u t_a)).le)]
      exact mul_le_mul_of_nonneg_left (hr_bd t_a hta_ab) (div_nonneg (hv_pos t_a (hsub_kk1 t_a hta_ab)).le (W_pos hp (u t_a)).le)
    have hvw2 : |v t_a * w t_a * s t_a| ≤ (1 / 7 : ℝ) * (Ez p (q t_a) / 2) :=
      le_trans hvw (mul_le_mul_of_nonneg_right hVle (by linarith only [hEz_pos t_a ⟨hta_0, hta_b⟩]))
    have hQeq : Q t_a = Ez p (q t_a) + v t_a * w t_a * s t_a := by unfold Q; rw [hEz_eq]; ring
    linarith only [neg_abs_le (v t_a * w t_a * s t_a), hvw2, hQeq]
  have hQb_ub : Q t_b ≤ (15 : ℝ) / 14 * Ez p (q t_b) := by
    have hVle : v t_b / Wf t_b ≤ (1 : ℝ) / 7 := by
      have hV := (hV_bounds t_b htb_ab).2; rw [hsqrt_δ] at hV; linarith only [hV, hBk_b]
    have hvw : |v t_b * w t_b * s t_b| ≤ (v t_b / Wf t_b) * (Ez p (q t_b) / 2) := by
      have : v t_b * w t_b * s t_b = (v t_b / Wf t_b) * (Wf t_b * w t_b * s t_b) := by
        have hne : Wf t_b ≠ 0 := (W_pos hp (u t_b)).ne'
        field_simp [hne]
      rw [this, abs_mul, abs_of_nonneg (div_nonneg (hv_pos t_b (hsub_kk1 t_b htb_ab)).le (W_pos hp (u t_b)).le)]
      exact mul_le_mul_of_nonneg_left (hr_bd t_b htb_ab) (div_nonneg (hv_pos t_b (hsub_kk1 t_b htb_ab)).le (W_pos hp (u t_b)).le)
    have hvw2 : |v t_b * w t_b * s t_b| ≤ (1 / 7 : ℝ) * (Ez p (q t_b) / 2) :=
      le_trans hvw (mul_le_mul_of_nonneg_right hVle (by linarith only [hEz_pos t_b ⟨htb_0, htb_b⟩]))
    have hQeq : Q t_b = Ez p (q t_b) + v t_b * w t_b * s t_b := by unfold Q; rw [hEz_eq]; ring
    linarith only [le_abs_self (v t_b * w t_b * s t_b), hvw2, hQeq]
  -- Wf t_b / Wf t_a = exp (u t_b - u t_a) ≥ 5
  have hW_ratio : (5 : ℝ) ≤ Wf t_b / Wf t_a := by
    have hdiff : u t_b - u t_a = (15 / 16 : ℝ) * T := by rw [hu_b', hu_a']; push_cast; ring
    have heq : Wf t_b / Wf t_a = exp (u t_b - u t_a) := by
      unfold Wf W; rw [exp_sub]; field_simp [(abs_pos.mpr hp).ne', (exp_pos _).ne']
    rw [heq, hdiff]; exact exp_15_16_T_ge_5
  have herr_exp : exp (36 * δ * (u t_b - u t_a)) ≤ (101 / 100 : ℝ) := by
    have h1e : 36 * δ * (u t_b - u t_a) ≤ 1 / 1000 := by
      rw [hδ_val, hu_b', hu_a']; push_cast; linarith only [T_lt_two]
    exact le_trans (exp_le_exp.mpr h1e) exp_small_le
  -- Finish!
  have hEz_ab : (5 / 4 : ℝ) * Ez p (q t_a) ≤ Ez p (q t_b) := by
    have hstep1 : ((13 / 14 : ℝ) * Ez p (q t_a)) * ((1 - √δ) / 3) ≤
        ((15 / 14 : ℝ) * Ez p (q t_b)) * (Wf t_a / Wf t_b) * exp (36 * δ * (u t_b - u t_a)) := by
      have hWmul := mul_le_mul_of_nonneg_right hQ_ratio (W_pos hp (u t_a)).le
      have hLHS : (13 / 14 : ℝ) * Ez p (q t_a) * ((1 - √δ) / 3) ≤
          Q t_a * ((1 - √δ) / 3) := mul_le_mul_of_nonneg_right hQa_lb (by rw [hsqrt_δ]; norm_num)
      have hWab_nn : 0 ≤ Wf t_a / Wf t_b := div_nonneg (W_nonneg _ _) (W_nonneg _ _)
      have hRHS : Q t_b * (Wf t_a / Wf t_b) * exp (36 * δ * (u t_b - u t_a)) ≤
          ((15 / 14 : ℝ) * Ez p (q t_b)) * (Wf t_a / Wf t_b) * exp (36 * δ * (u t_b - u t_a)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQb_ub hWab_nn) (exp_pos _).le
      calc (13 / 14 : ℝ) * Ez p (q t_a) * ((1 - √δ) / 3)
          ≤ Q t_a * ((1 - √δ) / 3) := hLHS
        _ = (Q t_a / Wf t_a) * ((1 - √δ) / 3) * Wf t_a := by
            have hne : Wf t_a ≠ 0 := (W_pos hp (u t_a)).ne'
            field_simp [hne]
        _ ≤ (Q t_b / Wf t_b) * exp (36 * δ * (u t_b - u t_a)) * Wf t_a := hWmul
        _ = Q t_b * (Wf t_a / Wf t_b) * exp (36 * δ * (u t_b - u t_a)) := by ring
        _ ≤ ((15 / 14 : ℝ) * Ez p (q t_b)) * (Wf t_a / Wf t_b) * exp (36 * δ * (u t_b - u t_a)) := hRHS
    have hinvW : Wf t_a / Wf t_b ≤ (1 : ℝ) / 5 := by
      have h1w := (le_div_iff₀ (W_pos hp (u t_a))).mp hW_ratio
      rw [div_le_iff₀ (W_pos hp (u t_b))]
      linarith only [h1w]
    have hstep2 : ((15 / 14 : ℝ) * Ez p (q t_b)) * (Wf t_a / Wf t_b) * exp (36 * δ * (u t_b - u t_a)) ≤
        ((15 / 14 : ℝ) * Ez p (q t_b)) * (1 / 5) * (101 / 100) := by
      have hEb : 0 ≤ (15 / 14 : ℝ) * Ez p (q t_b) := by linarith only [hEz_pos t_b ⟨htb_0, htb_b⟩]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hinvW hEb) herr_exp (exp_pos _).le (by positivity)
    have hcomb := le_trans hstep1 hstep2
    rw [hsqrt_δ] at hcomb
    linarith only [hcomb, hEz_pos t_a ⟨hta_0, hta_b⟩, hEz_pos t_b ⟨htb_0, htb_b⟩]
  have hka : Ez p (q t_k) ≤ Ez p (q t_a) :=
    hEz_mono ⟨le_rfl, htk_tk1⟩ (hsub_kk1 t_a hta_ab) htk_ta
  have hbk1 : Ez p (q t_b) ≤ Ez p (q t_k1) :=
    hEz_mono (hsub_kk1 t_b htb_ab) ⟨htk_tk1, le_rfl⟩ htb_tk1
  linarith only [hka, hEz_ab, hbk1]

lemma exists_to_of_sin_ne_zero (p : ℝ) (x : State) (hsin : sin x.2.1 ≠ 0) (L : ℝ) (hL : 0 < L) :
    ExistsTo p x L := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨fun t => ((x.1.1 + t * x.1.2, x.1.2), (x.2.1 + t * x.2.2, x.2.2)), by simp, fun t _ => ?_⟩
    unfold field W
    have h1 : HasDerivAt (fun s => x.1.1 + s * x.1.2) x.1.2 t := by
      simpa using ((hasDerivAt_id t).mul_const x.1.2).const_add x.1.1
    have h2 : HasDerivAt (fun s => x.2.1 + s * x.2.2) x.2.2 t := by
      simpa using ((hasDerivAt_id t).mul_const x.2.2).const_add x.2.1
    have h3 : HasDerivAt (fun _ : ℝ => x.1.2) 0 t := hasDerivAt_const t x.1.2
    have h4 : HasDerivAt (fun _ : ℝ => x.2.2) 0 t := hasDerivAt_const t x.2.2
    convert (h1.prodMk h3).prodMk (h2.prodMk h4) using 1
    simp
  rcases exists_maximal_or_existsTo (p := p) (x := x) hL with hex | ⟨b, hb_pos, _, q, hq0, hqd, hunbdd⟩
  · exact hex
  exfalso
  have hsin0 : sin (q 0).2.1 ≠ 0 := by rwa [hq0]
  have hEz_pos := Ez_pos_of_sin_ne_zero hp hqd hsin0
  set u : ℝ → ℝ := fun t => (q t).1.1
  set v : ℝ → ℝ := fun t => (q t).1.2
  set C : ℝ := twiceH 0 p (q 0)
  have hC : ∀ t ∈ Ico 0 b, v t ^ 2 + Ez p (q t) = C + W p (u t) ^ 2 * B (u t) ^ 2 := by
    intro t ht
    have hc := twiceH_const_Ico (X := 0) hqd ht
    show v t ^ 2 + Ez p (q t) = twiceH 0 p (q 0) + W p (u t) ^ 2 * B (u t) ^ 2
    unfold twiceH at hc ⊢; unfold Ez; linarith only [hc]
  have hcontu : ContinuousOn u (Ico 0 b) := fun t h => (hasDerivAt_u (hqd t h)).continuousAt.continuousWithinAt
  have hcontv : ContinuousOn v (Ico 0 b) := fun t h => (hasDerivAt_v (hqd t h)).continuousAt.continuousWithinAt
  set δ : ℝ := 1 / 1000000
  have hδ_pos : 0 < δ := by norm_num
  -- Choose K large enough that u 0 < K * T and C ≤ δ * (|p| * exp(K * T))^2
  set U0 : ℝ := max (u 0 + 1) (log (max C 1 / (δ * p ^ 2)) / 2)
  obtain ⟨K, hK⟩ := exists_int_gt (U0 / T)
  have hKT_gt : U0 < (K : ℝ) * T := (div_lt_iff₀ T_pos).mp hK
  have hC_K : ∀ t ∈ Ico 0 b, (K : ℝ) * T ≤ u t → C ≤ δ * W p (u t) ^ 2 := by
    intro t _ hu
    unfold W
    have hlog_le : log (max C 1 / (δ * p ^ 2)) ≤ 2 * u t := by
      have : log (max C 1 / (δ * p ^ 2)) / 2 ≤ U0 := le_max_right _ _
      linarith
    have hexp := exp_le_exp.mpr hlog_le
    rw [exp_log (by positivity)] at hexp
    rw [mul_pow, sq_abs, sq (exp (u t)), ← exp_add, show u t + u t = 2 * u t by ring]
    have h1 := (div_le_iff₀ (by positivity : 0 < δ * p ^ 2)).mp hexp
    calc C ≤ max C 1 := le_max_left _ _
      _ ≤ exp (2 * u t) * (δ * p ^ 2) := h1
      _ = δ * (p ^ 2 * exp (2 * u t)) := by ring
  -- Helper: first hitting time of level y ≥ (K : ℝ) * T
  have hhit : ∀ y : ℝ, (K : ℝ) * T ≤ y → ∃ t ∈ Ico 0 b, u t = y := by
    intro y hy
    obtain ⟨t1, ht1, hut1⟩ := hunbdd y
    have h0le : u 0 ≤ y := by linarith [le_max_left (u 0 + 1) (log (max C 1 / (δ * p ^ 2)) / 2)]
    obtain ⟨t, ht, hut⟩ := intermediate_value_Icc ht1.1
      (hcontu.mono fun _ h => ⟨h.1, lt_of_le_of_lt h.2 ht1.2⟩) ⟨h0le, hut1⟩
    exact ⟨t, ⟨ht.1, lt_of_le_of_lt ht.2 ht1.2⟩, hut⟩
  -- Pick t_K hitting K * T
  obtain ⟨tK, htK, hutK⟩ := hhit ((K : ℝ) * T) le_rfl
  -- By no_turning_point, v t > 0 for all t ∈ [tK, b)!
  have hv_ne : ∀ t ∈ Ico tK b, v t ≠ 0 :=
    fun t ht hvt => no_turning_point hp hqd hsin0 hunbdd ⟨le_trans htK.1 ht.1, ht.2⟩ hvt
  have hv_pos : ∀ t ∈ Ico tK b, 0 < v t := by
    -- Show there exists s ∈ [tK, b) with v s > 0 by choosing t_hi > tK with u t_hi > u tK!
    have hex_pos : ∃ s ∈ Ico tK b, 0 < v s := by
      -- Since u is bounded on [0, tK] and unbounded on [0, b), find t_hi ∈ (tK, b) with u t_hi > sup u([0, tK])
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hcontu.mono fun _ h => ⟨h.1, lt_of_le_of_lt h.2 htK.2⟩)
      obtain ⟨t_hi, ht_hi, hut_hi⟩ := hunbdd (max M (u tK) + 1)
      have htK_lt : tK < t_hi := by
        by_contra hle; push Not at hle
        have := hM t_hi ⟨ht_hi.1, hle⟩
        rw [Real.norm_eq_abs] at this
        linarith [le_abs_self (u t_hi), le_max_left M (u tK)]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u v htK_lt
        (hcontu.mono fun _ h => ⟨le_trans htK.1 h.1, lt_of_le_of_lt h.2 ht_hi.2⟩)
        (fun s hs => hasDerivAt_u (hqd s ⟨le_trans htK.1 hs.1.le, lt_trans hs.2 ht_hi.2⟩))
      refine ⟨ξ, ⟨hξ.1.le, lt_trans hξ.2 ht_hi.2⟩, ?_⟩
      rw [hslope]
      exact div_pos (by linarith [le_max_right M (u tK)]) (sub_pos.mpr htK_lt)
    obtain ⟨s, hs, hvs⟩ := hex_pos
    intro t ht
    by_contra hle; push Not at hle
    rcases le_total t s with hts | hst
    · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc hts
        (hcontv.mono fun _ h => ⟨le_trans htK.1 (le_trans ht.1 h.1), lt_of_le_of_lt h.2 hs.2⟩) ⟨hle, hvs.le⟩
      exact hv_ne ξ ⟨le_trans ht.1 hξ.1, lt_of_le_of_lt hξ.2 hs.2⟩ hξ0
    · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' hst
        (hcontv.mono fun _ h => ⟨le_trans htK.1 (le_trans hs.1 h.1), lt_of_le_of_lt h.2 ht.2⟩) ⟨hle, hvs.le⟩
      exact hv_ne ξ ⟨le_trans hs.1 hξ.1, lt_of_le_of_lt hξ.2 ht.2⟩ hξ0
  have hmonou : StrictMonoOn u (Ico tK b) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico tK b)
      (hcontu.mono fun _ h => ⟨le_trans htK.1 h.1, h.2⟩)
      (fun t ht => by
        have ht' : t ∈ Ico tK b := interior_subset ht
        rw [(hasDerivAt_u (hqd t ⟨le_trans htK.1 ht'.1, ht'.2⟩)).deriv]
        exact hv_pos t ht')
  have hEz_mono : MonotoneOn (fun t => Ez p (q t)) (Ico tK b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico tK b)
      (fun t h => (hasDerivAt_Ez (hqd t ⟨le_trans htK.1 h.1, h.2⟩)).continuousAt.continuousWithinAt)
      (fun t h => (hasDerivAt_Ez (hqd t ⟨le_trans htK.1 (interior_subset h).1, (interior_subset h).2⟩)).differentiableAt.differentiableWithinAt)
      (fun t h => by
        have ht' := interior_subset h
        rw [(hasDerivAt_Ez (hqd t ⟨le_trans htK.1 ht'.1, ht'.2⟩)).deriv]
        have := hv_pos t ht'
        positivity)
  -- Unique hitting time in [tK, b) for every y ≥ K * T
  have hhit_ge' : ∀ y : ℝ, (K : ℝ) * T ≤ y → ∃ t ∈ Ico tK b, u t = y := by
    intro y hy
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcontu.mono fun _ h => ⟨h.1, lt_of_le_of_lt h.2 htK.2⟩)
    obtain ⟨t1, ht1, hut1⟩ := hunbdd (max M y + 1)
    have ht1_ge : tK ≤ t1 := by
      by_contra hlt; push Not at hlt
      have := hM t1 ⟨ht1.1, hlt.le⟩
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self (u t1), le_max_left M y]
    obtain ⟨t, ht, hut⟩ := intermediate_value_Icc ht1_ge
      (hcontu.mono fun _ h => ⟨le_trans htK.1 h.1, lt_of_le_of_lt h.2 ht1.2⟩)
      (show y ∈ Icc (u tK) (u t1) from ⟨by linarith [hutK], by linarith [le_max_right M y]⟩)
    exact ⟨t, ⟨ht.1, lt_of_le_of_lt ht.2 ht1.2⟩, hut⟩
  -- For all t ∈ [tK, b), Ez p (q t) ≤ C
  have hEz_le_C : ∀ t ∈ Ico tK b, Ez p (q t) ≤ C := by
    intro t ht
    obtain ⟨m, hm⟩ := exists_int_gt (u t / T)
    have hm_gt : u t < (m : ℝ) * T := (div_lt_iff₀ T_pos).mp hm
    have hm_ge : (K : ℝ) * T ≤ (m : ℝ) * T := by
      have : (K : ℝ) * T ≤ u t := by rw [← hutK]; exact hmonou.monotoneOn ⟨le_rfl, htK.2⟩ ht ht.1
      linarith
    obtain ⟨tm, htm, hutm⟩ := hhit_ge' ((m : ℝ) * T) hm_ge
    have ht_le_tm : t ≤ tm := by
      by_contra hgt; push Not at hgt
      have := hmonou htm ht hgt
      linarith
    have h1 := hEz_mono ht htm ht_le_tm
    have hc := hC tm ⟨le_trans htK.1 htm.1, htm.2⟩
    rw [hutm, B_int_mul_T] at hc
    linarith [sq_nonneg (v tm)]
  -- Constant sign σ of cos z on [tK, b)
  have hcos_ne : ∀ t ∈ Ico tK b, cos (q t).2.1 ≠ 0 := by
    intro t ht hc0
    have h1 := sin_sq_add_cos_sq (q t).2.1
    rw [hc0] at h1
    have hsin1 : sin (q t).2.1 ^ 2 = 1 := by linarith
    have hEz := hEz_le_C t ht
    have hu_ge : (K : ℝ) * T ≤ u t := by rw [← hutK]; exact hmonou.monotoneOn ⟨le_rfl, htK.2⟩ ht ht.1
    have hCs := hC_K t ⟨le_trans htK.1 ht.1, ht.2⟩ hu_ge
    unfold Ez at hEz
    rw [hsin1] at hEz
    have hWpos : 0 < W p (q t).1.1 ^ 2 := sq_pos_of_pos (W_pos hp (q t).1.1)
    have hCs' : C ≤ (1 / 1000000 : ℝ) * W p (q t).1.1 ^ 2 := hCs
    nlinarith [sq_nonneg (q t).2.2]
  set σ : ℝ := if 0 < cos (q tK).2.1 then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by unfold σ; split_ifs <;> simp
  have hcos_pos : ∀ t ∈ Ico tK b, 0 < σ * cos (q t).2.1 := by
    have h0 : 0 < σ * cos (q tK).2.1 := by
      unfold σ; split_ifs with hp
      · linarith
      · have hne := hcos_ne tK ⟨le_rfl, htK.2⟩
        have hlt : cos (q tK).2.1 < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
        linarith
    intro t ht
    by_contra hle; push Not at hle
    have hcontc : ContinuousOn (fun s => σ * cos (q s).2.1) (Icc tK t) :=
      continuousOn_const.mul (Real.continuous_cos.comp_continuousOn fun s hs =>
        (hasDerivAt_z (hqd s ⟨le_trans htK.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩)).continuousAt.continuousWithinAt)
    obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' ht.1 hcontc ⟨hle, h0.le⟩
    have hσne : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    exact hcos_ne ξ ⟨hξ.1, lt_of_le_of_lt hξ.2 ht.2⟩ ((mul_eq_zero.mp hξ0).resolve_left hσne)
  -- Sequence of hitting times t_n hitting (K + n) * T
  have hpow_lb : ∀ n : ℕ, ∃ t ∈ Ico tK b, u t = ((K + (n : ℤ) : ℤ) : ℝ) * T ∧
      (5 / 4 : ℝ) ^ n * Ez p (q tK) ≤ Ez p (q t) := by
    intro n
    induction n with
    | zero => exact ⟨tK, ⟨le_rfl, htK.2⟩, by simpa using hutK, by simp⟩
    | succ m ih =>
      obtain ⟨tk, htk, hutk, hlb⟩ := ih
      set k : ℤ := K + (m : ℤ)
      obtain ⟨ta, hta, huta⟩ := hhit_ge' ((k : ℝ) * T + T / 32) (by
        have : (K : ℝ) ≤ (k : ℝ) := by push_cast [k]; linarith
        nlinarith [T_pos])
      obtain ⟨tm, htm, hutm⟩ := hhit_ge' ((k : ℝ) * T + T / 2) (by
        have : (K : ℝ) ≤ (k : ℝ) := by push_cast [k]; linarith
        nlinarith [T_pos])
      obtain ⟨tb, htb, hutb⟩ := hhit_ge' (((k + 1 : ℤ) : ℝ) * T - T / 32) (by
        have : (K : ℝ) ≤ (k : ℝ) := by push_cast [k]; linarith
        push_cast; nlinarith [T_pos])
      obtain ⟨tk1, htk1, hutk1⟩ := hhit_ge' (((k + 1 : ℤ) : ℝ) * T) (by
        have : (K : ℝ) ≤ (k : ℝ) := by push_cast [k]; linarith
        push_cast; nlinarith [T_pos])
      have hord1 : tk ≤ ta := by
        by_contra h; push Not at h; have := hmonou hta htk h; linarith [T_pos]
      have hord2 : ta ≤ tm := by
        by_contra h; push Not at h; have := hmonou htm hta h; linarith [T_pos]
      have hord3 : tm ≤ tb := by
        by_contra h; push Not at h; have := hmonou htb htm h; push_cast at hutb; linarith [T_pos]
      have hord4 : tb ≤ tk1 := by
        by_contra h; push Not at h; have := hmonou htk1 htb h; push_cast at hutb hutk1; linarith [T_pos]
      have hstep := step_growth hp hqd hC hEz_pos
        ⟨le_trans htK.1 htk.1, hord1, hord2, hord3, hord4, htk1.2⟩
        (fun t h => hv_pos t ⟨le_trans htk.1 h.1, lt_of_le_of_lt h.2 htk1.2⟩)
        (fun t h => hEz_le_C t ⟨le_trans htk.1 h.1, lt_of_le_of_lt h.2 htk1.2⟩)
        rfl
        (fun t h => hC_K t ⟨le_trans htK.1 (le_trans htk.1 h.1), lt_of_le_of_lt h.2 htk1.2⟩
          (by
            have hk_ge : (K : ℝ) * T ≤ (k : ℝ) * T := by
              have : (K : ℝ) ≤ (k : ℝ) := by push_cast [k]; linarith
              nlinarith [T_pos]
            have := hmonou.monotoneOn htk ⟨le_trans htk.1 h.1, lt_of_le_of_lt h.2 htk1.2⟩ h.1
            linarith))
        hσ
        (fun t h => hcos_pos t ⟨le_trans htk.1 h.1, lt_of_le_of_lt h.2 htk1.2⟩)
        hutk huta hutm hutb hutk1
      refine ⟨tk1, htk1, ?_, ?_⟩
      · have : K + ((m + 1 : ℕ) : ℤ) = k + 1 := by push_cast [k]; ring
        rw [this]; exact hutk1
      · rw [pow_succ']
        calc (5 / 4 : ℝ) * (5 / 4) ^ m * Ez p (q tK)
            = (5 / 4 : ℝ) * ((5 / 4) ^ m * Ez p (q tK)) := by ring
          _ ≤ (5 / 4 : ℝ) * Ez p (q tk) := by gcongr
          _ ≤ Ez p (q tk1) := hstep
  have hEzK_pos : 0 < Ez p (q tK) := hEz_pos tK htK
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hEzK_pos (lt_of_lt_of_le hEzK_pos (hEz_le_C tK ⟨le_rfl, htK.2⟩)))
    (by norm_num : (4 / 5 : ℝ) < 1)
  obtain ⟨tn, htn, _, hlb⟩ := hpow_lb n
  have hgt : C < (5 / 4 : ℝ) ^ n * Ez p (q tK) := by
    have hCpos : 0 < C := lt_of_lt_of_le hEzK_pos (hEz_le_C tK ⟨le_rfl, htK.2⟩)
    have h1 := (lt_div_iff₀ hCpos).mp hn
    have h2 : (4 / 5 : ℝ) ^ n * (5 / 4 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc C = ((4 / 5 : ℝ) ^ n * (5 / 4 : ℝ) ^ n) * C := by rw [h2, one_mul]
      _ = (5 / 4 : ℝ) ^ n * ((4 / 5 : ℝ) ^ n * C) := by ring
      _ < (5 / 4 : ℝ) ^ n * Ez p (q tK) := mul_lt_mul_of_pos_left h1 (by positivity)
  linarith [hEz_le_C tn htn]

/-! ### Part 4: Not open -/

lemma not_isOpen_bad : ¬ IsOpen {q : ℝ × ℝ | Bad q.1 q.2} := by
  intro hopen
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ {q : ℝ × ℝ | Bad q.1 q.2} := bad_zero_zero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (0, 0) hmem
  set z : ℝ := min (ε / 2) (π / 2)
  have hz_pos : 0 < z := lt_min (by linarith) (by linarith [pi_pos])
  have hz_mem : ((0 : ℝ), z) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero, abs_of_pos hz_pos]
    exact max_lt hε (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  obtain ⟨v, X, p, w, _, L, hL, hnot⟩ := hball hz_mem
  have hsin : sin z ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi hz_pos (lt_of_le_of_lt (min_le_right _ _) (by linarith [pi_pos]))).ne'
  exact hnot (exists_to_of_sin_ne_zero p ((0, v), (z, w)) hsin L hL)

end ODEPart

end OMA.P_mo_470574

namespace OMA.P_mo_470574

universe u

section Space

open Set Filter Topology Manifold OMA.S_mo_470574
open scoped ContDiff

/-! ### Deck transformations -/

abbrev V := E 4

lemma one_lt_T : 1 < T := by
  have h : Real.exp 1 < Real.exp T := by
    have := Real.exp_one_lt_d9
    have := exp_T_gt_5
    linarith
  exact Real.exp_lt_exp.mp h

lemma one_lt_sqrt2 : (1 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma ext4 {x y : V} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) :
    x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

noncomputable def dg (k : ℤ) : Fin 4 → ℝ := ![Real.exp (-(k * T)), Real.exp (k * T), 1, 1]

lemma dg_ne (k : ℤ) (i : Fin 4) : dg k i ≠ 0 := by
  fin_cases i
  · exact Real.exp_ne_zero _
  · exact Real.exp_ne_zero _
  · exact one_ne_zero
  · exact one_ne_zero

structure Dk where
  k : ℤ
  m : ℤ
  n : ℤ
  j : ℤ

noncomputable def cv (a : Dk) : Fin 4 → ℝ :=
  ![a.m + a.n * √2, a.m - a.n * √2, a.k * T, a.j * (2 * Real.pi)]

noncomputable def dk (a : Dk) (z : V) : V := WithLp.toLp 2 (fun i => dg a.k i * z i + cv a i)

lemma dk_apply (a : Dk) (z : V) (i : Fin 4) : dk a z i = dg a.k i * z i + cv a i := rfl
lemma dk0 (a : Dk) (z : V) :
    dk a z 0 = Real.exp (-(a.k * T)) * z 0 + (a.m + a.n * √2) := rfl
lemma dk1 (a : Dk) (z : V) :
    dk a z 1 = Real.exp (a.k * T) * z 1 + (a.m - a.n * √2) := rfl
lemma dk2 (a : Dk) (z : V) : dk a z 2 = z 2 + a.k * T := by
  change 1 * z 2 + a.k * T = _; ring
lemma dk3 (a : Dk) (z : V) : dk a z 3 = z 3 + a.j * (2 * Real.pi) := by
  change 1 * z 3 + a.j * (2 * Real.pi) = _; ring

noncomputable def lin (k : ℤ) : V →L[ℝ] V :=
  ((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] V).comp
    (ContinuousLinearMap.pi fun i => dg k i • (EuclideanSpace.proj i : V →L[ℝ] ℝ))

lemma lin_apply (k : ℤ) (v : V) (i : Fin 4) : lin k v i = dg k i * v i := rfl

lemma dk_eq (a : Dk) : dk a = fun z => lin a.k z + WithLp.toLp 2 (cv a) := by
  funext z; ext i; rfl

lemma hasFDerivAt_dk (a : Dk) (z : V) : HasFDerivAt (dk a) (lin a.k) z := by
  rw [dk_eq]; exact (lin a.k).hasFDerivAt.add_const _

lemma contDiff_dk (a : Dk) : ContDiff ℝ ∞ (dk a) := by
  rw [dk_eq]; exact (lin a.k).contDiff.add contDiff_const

lemma continuous_dk (a : Dk) : Continuous (dk a) := (contDiff_dk a).continuous

lemma lat (k : ℤ) : ∀ m n : ℤ, ∃ m' n' : ℤ,
    Real.exp (-(k * T)) * (m + n * √2) = m' + n' * √2 ∧
    Real.exp (k * T) * (m - n * √2) = m' - n' * √2 := by
  induction k using Int.induction_on with
  | zero => intro m n; exact ⟨m, n, by simp, by simp⟩
  | succ i ih =>
    intro m n
    obtain ⟨m1, n1, h1, h2⟩ := ih m n
    obtain ⟨h3, h4⟩ := descends_proof.1 m1 n1
    refine ⟨3 * m1 - 4 * n1, 3 * n1 - 2 * m1, ?_, ?_⟩
    · rw [← h3, ← h1, ← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    · rw [← h4, ← h2, ← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  | pred i ih =>
    intro m n
    obtain ⟨m1, n1, h1, h2⟩ := ih m n
    obtain ⟨h3, h4⟩ := descends_proof.1 (3 * m1 + 4 * n1) (2 * m1 + 3 * n1)
    have e1 : (3 * (3 * m1 + 4 * n1) - 4 * (2 * m1 + 3 * n1) : ℤ) = m1 := by ring
    have e2 : (3 * (2 * m1 + 3 * n1) - 2 * (3 * m1 + 4 * n1) : ℤ) = n1 := by ring
    rw [e1, e2] at h3 h4
    have hT : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
    refine ⟨3 * m1 + 4 * n1, 2 * m1 + 3 * n1, ?_, ?_⟩
    · have : Real.exp (-(((-(i : ℤ) - 1 : ℤ) : ℝ) * T)) =
          Real.exp T * Real.exp (-(((-(i : ℤ) : ℤ) : ℝ) * T)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [this, mul_assoc, h1, ← h3, ← mul_assoc, hT, one_mul]
    · have : Real.exp (((-(i : ℤ) - 1 : ℤ) : ℝ) * T) =
          Real.exp (-T) * Real.exp (((-(i : ℤ) : ℤ) : ℝ) * T) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [this, mul_assoc, h2, ← h4, ← mul_assoc, mul_comm (Real.exp (-T)), hT, one_mul]

lemma dk_comp (a b : Dk) : ∃ c, ∀ z, dk c z = dk a (dk b z) := by
  obtain ⟨m', n', h1, h2⟩ := lat a.k b.m b.n
  refine ⟨⟨a.k + b.k, a.m + m', a.n + n', a.j + b.j⟩, fun z => ext4 ?_ ?_ ?_ ?_⟩
  · have e : Real.exp (-(((a.k + b.k : ℤ) : ℝ) * T)) =
        Real.exp (-(a.k * T)) * Real.exp (-(b.k * T)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [dk0, dk0, dk0, e]; push_cast; linear_combination -h1
  · have e : Real.exp (((a.k + b.k : ℤ) : ℝ) * T) =
        Real.exp (a.k * T) * Real.exp (b.k * T) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [dk1, dk1, dk1, e]; push_cast; linear_combination -h2
  · rw [dk2, dk2, dk2]; push_cast; ring
  · rw [dk3, dk3, dk3]; push_cast; ring

lemma dk_linv (a : Dk) : ∃ c, ∀ z, dk c (dk a z) = z := by
  obtain ⟨m', n', h1, h2⟩ := lat (-a.k) a.m a.n
  refine ⟨⟨-a.k, -m', -n', -a.j⟩, fun z => ext4 ?_ ?_ ?_ ?_⟩
  · have e : Real.exp (-(((-a.k : ℤ) : ℝ) * T)) * Real.exp (-(a.k * T)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
    rw [dk0, dk0]; push_cast at *; linear_combination (z 0) * e + h1
  · have e : Real.exp (((-a.k : ℤ) : ℝ) * T) * Real.exp (a.k * T) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
    rw [dk1, dk1]; push_cast at *; linear_combination (z 1) * e + h2
  · rw [dk2, dk2]; push_cast; ring
  · rw [dk3, dk3]; push_cast; ring

lemma dk_inv (a : Dk) : ∃ c, (∀ z, dk c (dk a z) = z) ∧ ∀ z, dk a (dk c z) = z := by
  obtain ⟨c, hc⟩ := dk_linv a
  obtain ⟨d, hd⟩ := dk_linv c
  refine ⟨c, hc, fun z => ?_⟩
  rw [← hd (dk a (dk c z)), hc, hd]

lemma dk_zero (z : V) : dk ⟨0, 0, 0, 0⟩ z = z := by
  refine ext4 ?_ ?_ ?_ ?_
  · rw [dk0]; simp
  · rw [dk1]; simp
  · rw [dk2]; simp
  · rw [dk3]; simp

lemma small_int {k : ℤ} {c : ℝ} (hc : 1 ≤ c) (h : |k * c| < 1) : k = 0 := by
  rw [abs_mul, abs_of_pos (by linarith : 0 < c)] at h
  have h1 : |(k : ℝ)| < 1 := by nlinarith [abs_nonneg (k : ℝ)]
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast h1)

lemma dk_small {a : Dk} {x : V} (h : dist (dk a x) x < 1) : a = ⟨0, 0, 0, 0⟩ := by
  have hi : ∀ i, |dk a x i - x i| < 1 := fun i =>
    (PiLp.norm_apply_le (dk a x - x) i).trans_lt (by rwa [← dist_eq_norm])
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have h3 := hi 3
  obtain ⟨k, m, n, j⟩ := a
  rw [dk2, add_sub_cancel_left] at h2
  rw [dk3, add_sub_cancel_left] at h3
  have hk : k = 0 := small_int one_lt_T.le h2
  have hj : j = 0 := small_int (by linarith [Real.pi_gt_three]) h3
  subst hk hj
  rw [dk0] at h0
  rw [dk1] at h1
  simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_mul, add_sub_cancel_left] at h0 h1
  rw [abs_lt] at h0 h1
  have hm : m = 0 := small_int (c := 1) le_rfl (by rw [abs_lt]; constructor <;> linarith)
  subst hm
  have hn : n = 0 := small_int one_lt_sqrt2.le (by
    rw [abs_lt]; push_cast at h0; constructor <;> linarith)
  subst hn
  rfl

def Gm : Subgroup (Equiv.Perm V) where
  carrier := {φ | ∃ a, ∀ z, φ z = dk a z}
  mul_mem' := by
    rintro φ ψ ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨c, hc⟩ := dk_comp a b
    exact ⟨c, fun z => by rw [Equiv.Perm.mul_apply, hb, ha, hc]⟩
  one_mem' := ⟨⟨0, 0, 0, 0⟩, fun z => (dk_zero z).symm⟩
  inv_mem' := by
    rintro φ ⟨a, ha⟩
    obtain ⟨c, hc, hc'⟩ := dk_inv a
    exact ⟨c, fun z => by rw [Equiv.Perm.inv_eq_iff_eq, ha, hc']⟩

lemma mem_orb {x y : V} : x ∈ MulAction.orbit Gm y ↔ ∃ a, x = dk a y := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨a, ha⟩ := g.2
    exact ⟨a, ha y⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨c, hc, hc'⟩ := dk_inv a
    exact ⟨⟨⟨dk a, dk c, hc, hc'⟩, a, fun _ => rfl⟩, rfl⟩

/-! ### The quotient manifold -/

def MM : Type u := ULift.{u} (Quotient (MulAction.orbitRel Gm V))

instance : TopologicalSpace MM.{u} :=
  inferInstanceAs (TopologicalSpace (ULift.{u} (Quotient (MulAction.orbitRel Gm V))))

def pr (z : V) : MM.{u} := ULift.up (Quotient.mk (MulAction.orbitRel Gm V) z)

lemma qcm0 : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Gm V)) Gm where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  toContinuousConstSMul := ⟨fun g => by
    obtain ⟨a, ha⟩ := g.2
    exact (continuous_dk a).congr fun z => (ha z).symm⟩
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := by
    refine ⟨Metric.ball e (1 / 2), Metric.ball_mem_nhds _ (by norm_num), fun g => ?_⟩
    rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    obtain ⟨a, ha⟩ := g.2
    have hy' : dk a x ∈ Metric.ball e (1 / 2) := by rw [← ha x]; exact hy
    have hd : dist (dk a x) x < 1 := by
      have h1 := dist_triangle_right (dk a x) x e
      rw [Metric.mem_ball] at hx hy'
      linarith
    have h0 := dk_small hd
    subst h0
    exact Subtype.ext (Equiv.ext fun z => (ha z).trans (dk_zero z))

lemma qcm : IsQuotientCoveringMap pr.{u} Gm :=
  qcm0.homeomorph_comp (Homeomorph.ulift.{u}.symm)

lemma pr_eq {x y : V} : pr.{u} x = pr y ↔ ∃ a, x = dk a y :=
  qcm.apply_eq_iff_mem_orbit.trans mem_orb

lemma pr_dk (a : Dk) (z : V) : pr.{u} (dk a z) = pr z := pr_eq.2 ⟨a, rfl⟩

lemma pr_surj : Function.Surjective pr.{u} := qcm.surjective
lemma continuous_pr : Continuous pr.{u} := qcm.isCoveringMap.continuous
lemma hloc : IsLocalHomeomorph pr.{u} := qcm.isCoveringMap.isLocalHomeomorph

lemma continuous_co (i : Fin 4) : Continuous (fun z : V => z i) :=
  (EuclideanSpace.proj i : V →L[ℝ] ℝ).continuous

lemma rel_iff (x y : V) : (∃ a, x = dk a y) ↔
    ((x 2 - y 2) / T ∈ range ((↑) : ℤ → ℝ) ∧
     ((x 0 - Real.exp (-(x 2 - y 2)) * y 0) + (x 1 - Real.exp (x 2 - y 2) * y 1)) / 2
        ∈ range ((↑) : ℤ → ℝ) ∧
     ((x 0 - Real.exp (-(x 2 - y 2)) * y 0) - (x 1 - Real.exp (x 2 - y 2) * y 1)) / (2 * √2)
        ∈ range ((↑) : ℤ → ℝ) ∧
     (x 3 - y 3) / (2 * Real.pi) ∈ range ((↑) : ℤ → ℝ)) := by
  have hT : T ≠ 0 := T_pos.ne'
  have h2 : √2 ≠ 0 := by have := one_lt_sqrt2; linarith
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rintro ⟨a, rfl⟩
    have hs : dk a y 2 - y 2 = a.k * T := by rw [dk2]; ring
    rw [hs, dk0, dk1, dk3]
    refine ⟨⟨a.k, ?_⟩, ⟨a.m, ?_⟩, ⟨a.n, ?_⟩, ⟨a.j, ?_⟩⟩
    · field_simp
    · ring
    · field_simp; ring
    · field_simp; ring
  · rintro ⟨⟨k, hk⟩, ⟨m, hm⟩, ⟨n, hn⟩, ⟨j, hj⟩⟩
    have hs : x 2 - y 2 = k * T := by rw [hk]; field_simp
    rw [hs] at hm hn
    rw [eq_div_iff (by positivity)] at hm hn hj
    refine ⟨⟨k, m, n, j⟩, ext4 ?_ ?_ ?_ ?_⟩
    · rw [dk0]; dsimp only; linarith
    · rw [dk1]; dsimp only; linarith
    · rw [dk2]; dsimp only; linarith
    · rw [dk3]; dsimp only; linarith

instance : T2Space MM.{u} := by
  refine (t2Space_iff_of_isOpenQuotientMap qcm.{u}.isOpenQuotientMap).2 ?_
  have hR : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  have c1 : ∀ i, Continuous (fun q : V × V => q.1 i) :=
    fun i => (continuous_co i).comp continuous_fst
  have c2 : ∀ i, Continuous (fun q : V × V => q.2 i) :=
    fun i => (continuous_co i).comp continuous_snd
  simp only [pr_eq, rel_iff, ofPred_and]
  have ce := Real.continuous_exp.comp ((c1 2).sub (c2 2))
  have ce' := Real.continuous_exp.comp ((c1 2).sub (c2 2)).neg
  have cA := (c1 0).sub (ce'.mul (c2 0))
  have cB := (c1 1).sub (ce.mul (c2 1))
  exact (hR.preimage (((c1 2).sub (c2 2)).div_const _)).inter
    ((hR.preimage ((cA.add cB).div_const _)).inter
      ((hR.preimage ((cA.sub cB).div_const _)).inter
        (hR.preimage (((c1 3).sub (c2 3)).div_const _))))

lemma exists_rep (z : V) : ∃ a, ∀ i, dk a z i ∈ Icc (-10 : ℝ) 10 := by
  have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2' := one_lt_sqrt2
  have hT := T_lt_two
  have hT0 := T_pos
  have hpi := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  set k : ℤ := -⌊z 2 / T⌋ with hk
  set j : ℤ := -⌊z 3 / (2 * Real.pi)⌋ with hj
  set A := Real.exp (-(k * T)) * z 0
  set C := Real.exp (k * T) * z 1
  set m : ℤ := -⌊(A + C) / 2⌋ with hm
  set n : ℤ := -⌊(A - C) / (2 * √2)⌋ with hn
  have fl : ∀ (r c : ℝ), 0 < c → 0 ≤ r + (-⌊r / c⌋ : ℤ) * c ∧ r + (-⌊r / c⌋ : ℤ) * c ≤ c := by
    intro r c hc
    have h1 := Int.floor_le (r / c)
    have h3 := (Int.lt_floor_add_one (r / c)).le
    rw [le_div_iff₀ hc] at h1
    rw [div_le_iff₀ hc] at h3
    push_cast
    constructor <;> linarith
  have f1 := fl (z 2) T hT0
  have f2 := fl (z 3) (2 * Real.pi) (by positivity)
  have f3 := fl (A + C) 2 (by norm_num)
  have f4 := fl (A - C) (2 * √2) (by positivity)
  rw [← hk] at f1
  rw [← hj] at f2
  rw [← hm] at f3
  rw [← hn] at f4
  refine ⟨⟨k, m, n, j⟩, fun i => ?_⟩
  fin_cases i
  · change A + (m + n * √2) ∈ _; constructor <;> linarith [f3.1, f3.2, f4.1, f4.2]
  · change C + (m - n * √2) ∈ _; constructor <;> linarith [f3.1, f3.2, f4.1, f4.2]
  · change dk _ z 2 ∈ _; rw [dk2]; constructor <;> linarith [f1.1, f1.2]
  · change dk _ z 3 ∈ _; rw [dk3]; constructor <;> linarith [f2.1, f2.2]

instance : CompactSpace MM.{u} := by
  have hK : IsCompact (Set.pi univ fun _ : Fin 4 => Icc (-10 : ℝ) 10) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hK' := (hK.image (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous).image continuous_pr.{u}
  refine ⟨hK'.of_isClosed_subset isClosed_univ ?_⟩
  intro q _
  obtain ⟨z, rfl⟩ := pr_surj q
  obtain ⟨a, ha⟩ := exists_rep z
  exact ⟨dk a z, ⟨fun i => dk a z i, fun i _ => ha i, rfl⟩, pr_dk a z⟩

instance : ConnectedSpace MM.{u} := pr_surj.connectedSpace continuous_pr

noncomputable def sec (q : MM.{u}) : V := Function.surjInv pr_surj q
lemma pr_sec (q : MM.{u}) : pr (sec q) = q := Function.surjInv_eq pr_surj q

noncomputable instance : ChartedSpace V MM.{u} where
  atlas := range fun z => hloc.localInverseAt z
  chartAt q := hloc.localInverseAt (sec q)
  mem_chart_source q := by
    have h := hloc.{u}.apply_self_mem_localInverseAt_source (x := sec q)
    rwa [pr_sec] at h
  chart_mem_atlas q := ⟨_, rfl⟩

instance : SecondCountableTopology MM.{u} :=
  ChartedSpace.secondCountable_of_sigmaCompact V MM.{u}

lemma transition (w z0 : V) (h : pr.{u} z0 ∈ (hloc.{u}.localInverseAt w).source) :
    ∃ a, ∀ᶠ z in 𝓝 z0, hloc.{u}.localInverseAt w (pr z) = dk a z := by
  set e := hloc.{u}.localInverseAt w
  have hs : (e.symm : V → MM.{u}) = pr := hloc.localInverseAt_symm w
  have h1 : pr (e (pr z0)) = pr z0 := hloc.apply_localInverseAt_of_mem h
  obtain ⟨a, ha⟩ := pr_eq.1 h1
  refine ⟨a, ?_⟩
  have h2 : dk a z0 ∈ e.target := ha ▸ e.map_source h
  filter_upwards [(continuous_dk a).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds h2)]
    with z hz
  have h3 := e.right_inv hz
  rw [hs, pr_dk] at h3
  exact h3

instance : IsManifold (𝓡 4) ∞ MM.{u} := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
  intro z hz
  simp only [mfld_simps] at hz ⊢
  obtain ⟨a, ha⟩ := transition.{u} w' z (by simpa using hz.2)
  refine ContDiffAt.contDiffWithinAt ?_
  refine (contDiff_dk a).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ha] with y hy
  simpa using hy

lemma chart_spec (z0 : V) : ∃ a, ∀ᶠ z in 𝓝 z0, chartAt V (pr.{u} z0) (pr z) = dk a z :=
  transition _ _ (mem_chart_source V (pr.{u} z0))

lemma hasMFDerivAt_pr {a : Dk} {z0 : V}
    (h : ∀ᶠ z in 𝓝 z0, chartAt V (pr.{u} z0) (pr z) = dk a z) :
    HasMFDerivAt (𝓡 4) (𝓡 4) pr.{u} z0 (lin a.k) := by
  refine ⟨continuous_pr.continuousAt, ?_⟩
  simp only [mfld_simps, writtenInExtChartAt]
  have h' : HasFDerivAt (fun z : V => (chartAt V (pr.{u} z0) (pr z) : V)) (lin a.k) z0 :=
    (hasFDerivAt_dk a z0).congr_of_eventuallyEq h
  exact h'.hasFDerivWithinAt

lemma contMDiff_pr : ContMDiff (𝓡 4) (𝓡 4) ∞ pr.{u} := by
  intro z0
  obtain ⟨a, ha⟩ := chart_spec.{u} z0
  refine contMDiffAt_iff.2 ⟨continuous_pr.continuousAt, ?_⟩
  simp only [mfld_simps]
  exact ((contDiff_dk a).contDiffAt.congr_of_eventuallyEq ha).contDiffWithinAt

lemma mfderiv_chart (p : MM.{u}) :
    HasMFDerivAt (𝓡 4) (𝓡 4) (chartAt V p) p (ContinuousLinearMap.id ℝ V) := by
  refine ⟨(chartAt V p).continuousAt (mem_chart_source V p), ?_⟩
  simp only [mfld_simps, writtenInExtChartAt]
  have h' : HasFDerivAt (fun z : V => (chartAt V p ((chartAt V p).symm z) : V))
      (ContinuousLinearMap.id ℝ V) (chartAt V p p) := by
    refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt V p).open_target.mem_nhds (mem_chart_target V p)] with z hz
    exact (chartAt V p).right_inv hz
  exact h'.hasFDerivWithinAt

end Space

end OMA.P_mo_470574

namespace OMA.P_mo_470574

universe u

section Metric

open Set Filter Topology Manifold OMA.S_mo_470574
open scoped ContDiff

/-! ### The metric -/

noncomputable def Ff (u z : ℝ) : ℝ := Real.exp (2 * u) * (Real.sin z ^ 2 - B u ^ 2)
noncomputable def Fu (u z : ℝ) : ℝ :=
  2 * Real.exp (2 * u) * (Real.sin z ^ 2 - B u ^ 2)
    - 2 * Real.exp (2 * u) * (B u * freq * Real.cos (freq * u))
noncomputable def Fz (u z : ℝ) : ℝ := 2 * Real.exp (2 * u) * (Real.sin z * Real.cos z)

noncomputable abbrev P (i : Fin 4) : V →L[ℝ] ℝ := EuclideanSpace.proj i

lemma P_apply (i : Fin 4) (v : V) : P i v = v i := rfl

lemma hasFDerivAt_co (i : Fin 4) (z : V) : HasFDerivAt (fun y : V => y i) (P i) z :=
  (P i).hasFDerivAt

lemma hasFDerivAt_F (z : V) : HasFDerivAt (fun y : V => Ff (y 2) (y 3))
    (Fu (z 2) (z 3) • P 2 + Fz (z 2) (z 3) • P 3) z := by
  have h2 := hasFDerivAt_co 2 z
  have h3 := hasFDerivAt_co 3 z
  have h := ((h2.const_mul 2).exp).mul ((h3.sin.pow 2).sub ((h2.const_mul freq).sin.pow 2))
  refine h.congr_fderiv ?_
  ext v
  simp only [Fu, Fz, B, add_apply, smul_apply,
    sub_apply, P_apply, smul_eq_mul]
  simp
  ring

lemma hasDerivAt_Ff {U Z : ℝ → ℝ} {u' z' t : ℝ} (hU : HasDerivAt U u' t) (hZ : HasDerivAt Z z' t) :
    HasDerivAt (fun s => Ff (U s) (Z s)) (Fu (U t) (Z t) * u' + Fz (U t) (Z t) * z') t := by
  have h := ((hU.const_mul 2).exp).mul ((hZ.sin.pow 2).sub ((hU.const_mul freq).sin.pow 2))
  refine h.congr_deriv ?_
  simp only [Fu, Fz, B, Pi.pow_apply, Pi.sub_apply]
  ring

lemma contDiff_Ff : ContDiff ℝ ∞ (fun x : ℝ × ℝ => Ff x.1 x.2) := by
  unfold Ff B; fun_prop

lemma m1sq (k : ℤ) : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
  rw [← mul_zpow]; norm_num

lemma exp_shift (u : ℝ) (k : ℤ) :
    Real.exp (2 * (u + k * T)) = Real.exp (k * T) ^ 2 * Real.exp (2 * u) := by
  rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma Ff_shift (u z : ℝ) (k j : ℤ) :
    Ff (u + k * T) (z + j * (2 * Real.pi)) = Real.exp (k * T) ^ 2 * Ff u z := by
  unfold Ff
  rw [Real.sin_add_int_mul_two_pi, B_add_int_mul_T, exp_shift]
  linear_combination (-Real.exp (k * T) ^ 2 * Real.exp (2 * u) * B u ^ 2) * m1sq k

lemma Fu_shift (u z : ℝ) (k j : ℤ) :
    Fu (u + k * T) (z + j * (2 * Real.pi)) = Real.exp (k * T) ^ 2 * Fu u z := by
  unfold Fu
  rw [Real.sin_add_int_mul_two_pi, B_add_int_mul_T, exp_shift, cos_freq_add_int_mul_T]
  linear_combination (-2 * Real.exp (k * T) ^ 2 * Real.exp (2 * u) *
    (B u ^ 2 + B u * freq * Real.cos (freq * u))) * m1sq k

lemma Fz_shift (u z : ℝ) (k j : ℤ) :
    Fz (u + k * T) (z + j * (2 * Real.pi)) = Real.exp (k * T) ^ 2 * Fz u z := by
  unfold Fz
  rw [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, exp_shift]
  ring

noncomputable def Gb (z : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  (P 0).smulRight (P 1) + (P 1).smulRight (P 0) - Ff (z 2) (z 3) • (P 0).smulRight (P 0)
    + (P 2).smulRight (P 2) + (P 3).smulRight (P 3)

lemma Gb_apply (z v w : V) : Gb z v w =
    v 0 * w 1 + v 1 * w 0 - Ff (z 2) (z 3) * (v 0 * w 0) + v 2 * w 2 + v 3 * w 3 := by
  simp [Gb]

lemma ee (k : ℤ) : Real.exp (-(k * T)) * Real.exp (k * T) = 1 := by
  rw [← Real.exp_add]; simp

lemma lin0 (k : ℤ) (v : V) : lin k v 0 = Real.exp (-(k * T)) * v 0 := rfl
lemma lin1 (k : ℤ) (v : V) : lin k v 1 = Real.exp (k * T) * v 1 := rfl
lemma lin2 (k : ℤ) (v : V) : lin k v 2 = v 2 := one_mul _
lemma lin3 (k : ℤ) (v : V) : lin k v 3 = v 3 := one_mul _

lemma Gb_inv (a : Dk) (z v w : V) : Gb (dk a z) (lin a.k v) (lin a.k w) = Gb z v w := by
  rw [Gb_apply, Gb_apply, dk2, dk3, Ff_shift]
  simp only [lin0, lin1, lin2, lin3]
  have h := ee a.k
  linear_combination (v 0 * w 1 + v 1 * w 0
    - Ff (z 2) (z 3) * (v 0 * w 0) * (Real.exp (-(a.k * T)) * Real.exp (a.k * T) + 1)) * h

noncomputable def gm : MetricField 4 MM.{u} := fun x => Gb (chartAt V x x)

noncomputable def Gt : Coefficients 4 := fun z =>
  !![-Ff (z 2) (z 3), 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

lemma Gt_eq (z : V) (i j : Fin 4) :
    Gb z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = Gt z i j := by
  rw [Gb_apply]
  fin_cases i <;> fin_cases j <;> simp [Gt]

lemma chart_symm (p : MM.{u}) : ((chartAt V p).symm : V → MM.{u}) = pr :=
  hloc.localInverseAt_symm _

lemma chartMetric_eq (p : MM.{u}) : chartMetric gm p = Gt := by
  funext z i j
  obtain ⟨a, ha⟩ := chart_spec.{u} z
  rw [← Gt_eq]
  simp only [chartMetric]
  rw [chart_symm, (hasMFDerivAt_pr ha).mfderiv]
  change Gb (chartAt V (pr z) (pr z)) (lin a.k _) (lin a.k _) = _
  rw [ha.self_of_nhds, Gb_inv]

lemma Gt_inv (z : V) : (Gt z)⁻¹ =
    !![0, 1, 0, 0; 1, Ff (z 2) (z 3), 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gt, Matrix.mul_apply, Fin.sum_univ_four]

lemma cd_const (i : Fin 4) (c : ℝ) (z : V) : coordDeriv i (fun _ : V => c) z = 0 := by
  simp [coordDeriv]

lemma cd_F (i : Fin 4) (z : V) : coordDeriv i (fun y : V => -Ff (y 2) (y 3)) z =
    -(![0, 0, Fu (z 2) (z 3), Fz (z 2) (z 3)] i) := by
  unfold coordDeriv
  have h : HasFDerivAt (fun y : V => -Ff (y 2) (y 3))
      (-(Fu (z 2) (z 3) • P 2 + Fz (z 2) (z 3) • P 3)) z := (hasFDerivAt_F z).neg
  rw [h.fderiv]
  fin_cases i <;> simp [P_apply]

lemma cd_G (i j l : Fin 4) (z : V) : coordDeriv i (fun y => Gt y j l) z =
    if j = 0 ∧ l = 0 then -(![0, 0, Fu (z 2) (z 3), Fz (z 2) (z 3)] i) else 0 := by
  fin_cases j <;> fin_cases l
  · exact cd_F i z
  all_goals exact cd_const i _ z

noncomputable def RR (z : V) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, -((Fu (z 2) (z 3) * v 2 + Fz (z 2) (z 3) * v 3) * v 0),
    Fu (z 2) (z 3) * v 0 ^ 2 / 2, Fz (z 2) (z 3) * v 0 ^ 2 / 2]

lemma chris (z : V) (v : Fin 4 → ℝ) (k : Fin 4) :
    ∑ i : Fin 4, ∑ j : Fin 4, christoffel Gt z k i j * v i * v j = RR z v k := by
  simp only [christoffel, cd_G, Gt_inv, Fin.sum_univ_four]
  fin_cases k <;> simp [RR] <;> ring

/-! ### Geodesic equation upstairs -/

def GeoAt (ζ : ℝ → V) (t : ℝ) : Prop :=
  ∀ k, deriv (deriv (fun s => ζ s k)) t + RR (ζ t) (fun i => deriv (fun s => ζ s i) t) k = 0

lemma RR_shift (a : Dk) (z : V) (v : Fin 4 → ℝ) (k : Fin 4) :
    RR (dk a z) (fun i => dg a.k i * v i) k = dg a.k k * RR z v k := by
  have h := ee a.k
  have d0 : dg a.k 0 = Real.exp (-(a.k * T)) := rfl
  have d1 : dg a.k 1 = Real.exp (a.k * T) := rfl
  have d2 : dg a.k 2 = 1 := rfl
  have d3 : dg a.k 3 = 1 := rfl
  unfold RR
  rw [dk2, dk3, Fu_shift, Fz_shift]
  beta_reduce
  rw [d0, d2, d3]
  fin_cases k
  · change (0 : ℝ) = dg a.k 0 * 0; ring
  · change _ = dg a.k 1 * _
    rw [d1]
    simp only [Matrix.cons_val, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination (-(Fu (z 2) (z 3) * v 2 + Fz (z 2) (z 3) * v 3) * v 0
      * Real.exp (a.k * T)) * h
  · change _ = dg a.k 2 * _
    rw [d2]
    simp only [Matrix.cons_val, Fin.reduceFinMk]
    linear_combination (Fu (z 2) (z 3) * v 0 ^ 2 / 2
      * (Real.exp (-(a.k * T)) * Real.exp (a.k * T) + 1)) * h
  · change _ = dg a.k 3 * _
    rw [d3]
    simp only [Matrix.cons_val, Fin.reduceFinMk]
    linear_combination (Fz (z 2) (z 3) * v 0 ^ 2 / 2
      * (Real.exp (-(a.k * T)) * Real.exp (a.k * T) + 1)) * h

lemma geo_dk (a : Dk) (ζ : ℝ → V) (t : ℝ) : GeoAt (fun s => dk a (ζ s)) t ↔ GeoAt ζ t := by
  have hd : ∀ i, deriv (fun s => dk a (ζ s) i) =
      fun s => dg a.k i * deriv (fun s => ζ s i) s := by
    intro i; funext s
    simp only [dk_apply, deriv_add_const, deriv_const_mul_field]
  unfold GeoAt
  refine forall_congr' fun k => ?_
  simp only [hd, RR_shift, deriv_const_mul_field]
  rw [← mul_add, mul_eq_zero, or_iff_right (dg_ne _ _)]

lemma geo_congr {ζ η : ℝ → V} {t : ℝ} (h : ζ =ᶠ[𝓝 t] η) : GeoAt ζ t ↔ GeoAt η t := by
  have h1 : ∀ i, (fun s => ζ s i) =ᶠ[𝓝 t] fun s => η s i := fun i =>
    h.mono fun s hs => by simp only [hs]
  unfold GeoAt
  refine forall_congr' fun k => ?_
  rw [(h1 k).deriv.deriv_eq, h.self_of_nhds]
  simp only [fun i => (h1 i).deriv_eq]

lemma chart_curve {ζ : ℝ → V} {γ : ℝ → MM.{u}} {t : ℝ} (h1 : ∀ᶠ s in 𝓝 t, γ s = pr (ζ s))
    (h2 : ContinuousAt ζ t) {a : Dk}
    (ha : ∀ᶠ z in 𝓝 (ζ t), chartAt V (pr.{u} (ζ t)) (pr z) = dk a z) :
    (fun s => chartAt V (γ t) (γ s)) =ᶠ[𝓝 t] fun s => dk a (ζ s) := by
  filter_upwards [h1, h2.eventually ha] with s hs hs'
  rw [h1.self_of_nhds, hs, hs']

lemma geoM {ζ : ℝ → V} {γ : ℝ → MM.{u}} {t : ℝ} (h1 : ∀ᶠ s in 𝓝 t, γ s = pr (ζ s))
    (h2 : ContinuousAt ζ t) :
    (∀ k : Fin 4,
      let c := chartAt V (γ t)
      let z := fun s => c (γ s)
      let v := fun i : Fin 4 => deriv (fun s => z s i) t
      deriv (deriv (fun s => z s k)) t +
        ∑ i : Fin 4, ∑ j : Fin 4,
          christoffel (chartMetric gm (γ t)) (z t) k i j * v i * v j = 0) ↔ GeoAt ζ t := by
  obtain ⟨a, ha⟩ := chart_spec.{u} (ζ t)
  have he := chart_curve h1 h2 ha
  rw [← geo_dk a, ← geo_congr he]
  simp only [chartMetric_eq, chris]
  rfl

/-! ### Signature and smoothness -/

noncomputable def frameE (F : ℝ) : V ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![(v 0 - 2 * v 1 + F * v 0) / 2, (v 0 + 2 * v 1 - F * v 0) / 2, v 2, v 3]
  invFun c := WithLp.toLp 2
    ![c 0 + c 1, (F - 1) / 2 * c 0 + (F + 1) / 2 * c 1, c 2, c 3]
  map_add' v w := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by
    ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i; fin_cases i <;> simp <;> ring
  right_inv c := by
    ext i; fin_cases i <;> simp <;> ring

lemma hsig : HasSignature gm.{u} 1 := by
  intro x
  refine ⟨Module.Basis.ofEquivFun (frameE (Ff (chartAt V x x 2) (chartAt V x x 3))), ?_⟩
  intro i j
  change Gb (chartAt V x x) (Module.Basis.ofEquivFun (frameE _) i)
    (Module.Basis.ofEquivFun (frameE _) j) = _
  rw [Gb_apply]
  generalize Ff (chartAt V x x 2) (chartAt V x x 3) = F
  simp only [Module.Basis.coe_ofEquivFun]
  fin_cases i <;> fin_cases j <;> simp [frameE] <;> ring

lemma contDiff_co (i : Fin 4) : ContDiff ℝ ∞ (fun y : V => y i) := (P i).contDiff

lemma hsmooth : IsSmoothMetric gm.{u} := by
  intro p i j
  rw [chartMetric_eq]
  refine ContDiff.contDiffOn ?_
  have h00 : ContDiff ℝ ∞ (fun y : V => -Ff (y 2) (y 3)) :=
    (contDiff_Ff.comp ((contDiff_co 2).prodMk (contDiff_co 3))).neg
  fin_cases i <;> fin_cases j
  · exact h00
  all_goals exact contDiff_const

end Metric

end OMA.P_mo_470574

namespace OMA.P_mo_470574

universe u

section Final

open Set Filter Topology Manifold OMA.S_mo_470574
open scoped ContDiff

/-! ### Completeness at points with `sin z ≠ 0` -/

lemma W_sq (p u : ℝ) : W p u ^ 2 = p ^ 2 * Real.exp (2 * u) := by
  unfold W
  rw [mul_pow, sq_abs, sq (Real.exp u), ← Real.exp_add, two_mul]

lemma contDiff_field_top (p : ℝ) : ContDiff ℝ ∞ (field p) := by
  unfold field W B; fun_prop

lemma exists_two_sided (p : ℝ) (x : State) (hs : Real.sin x.2.1 ≠ 0) :
    ∃ ε > 0, ∃ q : ℝ → State, q 0 = x ∧
      ∀ t ∈ Ioo (-ε) 2, HasDerivAt q (field p (q t)) t := by
  obtain ⟨q0, hq0, ε0, hε0, hd0⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (contDiff_field p).contDiffAt (0 : ℝ) (x₀ := x)
  have hd0' : ∀ t ∈ Ioo (-ε0) ε0, HasDerivAt q0 (field p (q0 t)) t := fun t ht =>
    hd0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc : ContinuousAt (fun t => Real.sin (q0 t).2.1) 0 :=
    (hasDerivAt_z (hd0' 0 ⟨by linarith, hε0⟩)).sin.continuousAt
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), Real.sin (q0 t).2.1 ≠ 0 :=
    hc.eventually_ne (by rw [hq0]; exact hs)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hne
  set ε := min (δ / 2) (min (ε0 / 2) 1) with hε
  have hε1 : 0 < ε := by positivity
  have hε2 : ε ≤ δ / 2 := min_le_left _ _
  have hε3 : ε ≤ ε0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hsin : Real.sin (q0 (-ε)).2.1 ≠ 0 := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε1]; linarith
  obtain ⟨q1, hq1, hd1⟩ := exists_to_of_sin_ne_zero p (q0 (-ε)) hsin 4 (by norm_num)
  refine ⟨ε, hε1, fun t => q1 (t + ε), ?_, ?_⟩
  · have huniq := ODE_unique_field_Icc (p := p) (a := 0) (b := ε) (q₁ := q1)
      (q₂ := fun t => q0 (t - ε)) (t₀ := 0) ⟨le_rfl, hε1.le⟩
      (fun t ht => hd1 t ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => (hd0' (t - ε) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_sub_const t ε)
      (by simp [hq1])
    have := huniq (x := ε) ⟨hε1.le, le_rfl⟩
    simpa [hq0] using this
  · intro t ht
    exact (hd1 (t + ε) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_add_const t ε

lemma smooth_sol {p a b : ℝ} {q : ℝ → State}
    (h : ∀ t ∈ Ioo a b, HasDerivAt q (field p (q t)) t) : ContDiffOn ℝ ∞ q (Ioo a b) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.2 fun t ht => (h t ht).continuousAt.continuousWithinAt
  | succ n ih =>
    push_cast
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => (h t ht).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · intro hn; exact absurd hn (by simp)
    · exact (((contDiff_field_top p).of_le (by exact_mod_cast le_top)).comp_contDiffOn ih).congr
        fun t ht => (h t ht).deriv

lemma complete (z0 om : V) (hs : Real.sin (z0 3) ≠ 0) :
    ∃ ε > 0, ∃ ζ : ℝ → V, ζ 0 = z0 ∧ (∀ i, deriv (fun s => ζ s i) 0 = om i) ∧
      ContDiffOn ℝ ∞ ζ (Ioo (-ε) 2) ∧ ∀ t ∈ Ioo (-ε) 2, GeoAt ζ t := by
  set p := om 0 with hp
  obtain ⟨ε, hε, q, hq0, hq⟩ := exists_two_sided p ((z0 2, om 2), (z0 3, om 3)) hs
  have hsm := smooth_sol hq
  set c := om 1 - Ff (z0 2) (z0 3) * p with hc
  set f : ℝ → ℝ := fun t => c + Ff (q t).1.1 (q t).2.1 * p with hf
  have hfsm : ContDiffOn ℝ ∞ f (Ioo (-ε) 2) := by
    have h1 : ContDiff ℝ ∞ (fun x : State => c + Ff x.1.1 x.2.1 * p) := by
      unfold Ff B; fun_prop
    exact h1.comp_contDiffOn hsm
  have h0m : (0 : ℝ) ∈ Ioo (-ε) 2 := ⟨by linarith, by norm_num⟩
  set y : ℝ → ℝ := fun t => z0 1 + ∫ s in (0 : ℝ)..t, f s with hy
  have hdy : ∀ t ∈ Ioo (-ε) 2, HasDerivAt y (f t) t := by
    intro t ht
    refine HasDerivAt.const_add _ (intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_)
    · exact (hfsm.continuousOn.mono (ordConnected_Ioo.uIcc_subset h0m ht)).intervalIntegrable
    · exact hfsm.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo t ht
    · exact hfsm.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht)
  set ζ : ℝ → V := fun t => WithLp.toLp 2 ![z0 0 + p * t, y t, (q t).1.1, (q t).2.1] with hζ
  have e0 : (fun s => ζ s 0) = fun s => z0 0 + p * s := rfl
  have e1 : (fun s => ζ s 1) = y := rfl
  have e2 : (fun s => ζ s 2) = fun s => (q s).1.1 := rfl
  have e3 : (fun s => ζ s 3) = fun s => (q s).2.1 := rfl
  have d0 : ∀ t, HasDerivAt (fun s => ζ s 0) p t := by
    intro t; rw [e0]
    simpa using ((hasDerivAt_id t).const_mul p).const_add (z0 0)
  have d0' : deriv (fun s => ζ s 0) = fun _ => p := funext fun t => (d0 t).deriv
  have d2 : ∀ t ∈ Ioo (-ε) 2, HasDerivAt (fun s => ζ s 2) (q t).1.2 t :=
    fun t ht => hasDerivAt_u (hq t ht)
  have d3 : ∀ t ∈ Ioo (-ε) 2, HasDerivAt (fun s => ζ s 3) (q t).2.2 t :=
    fun t ht => hasDerivAt_z (hq t ht)
  have d1 : ∀ t ∈ Ioo (-ε) 2, HasDerivAt (fun s => ζ s 1) (f t) t := hdy
  refine ⟨ε, hε, ζ, ?_, ?_, ?_, ?_⟩
  · refine ext4 ?_ ?_ ?_ ?_
    · change z0 0 + p * 0 = _; ring
    · change z0 1 + ∫ s in (0 : ℝ)..0, f s = _; simp
    · change (q 0).1.1 = _; rw [hq0]
    · change (q 0).2.1 = _; rw [hq0]
  · intro i
    fin_cases i
    · exact (d0 0).deriv
    · refine (d1 0 h0m).deriv.trans ?_
      simp only [hf, hq0, hc]; change _ = om 1; ring
    · refine (d2 0 h0m).deriv.trans ?_; rw [hq0]; rfl
    · refine (d3 0 h0m).deriv.trans ?_; rw [hq0]; rfl
  · rw [contDiffOn_euclidean]
    intro i
    fin_cases i
    · change ContDiffOn ℝ ∞ (fun s => z0 0 + p * s) _; fun_prop
    · change ContDiffOn ℝ ∞ y _
      rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨fun t ht => (hdy t ht).differentiableAt.differentiableWithinAt,
        hfsm.congr fun t ht => (hdy t ht).deriv⟩
    · exact hsm.fst.fst
    · exact hsm.snd.fst
  · intro t ht
    have hn : Ioo (-ε) 2 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have E1 : deriv (fun s => ζ s 1) =ᶠ[𝓝 t] f := by
      filter_upwards [hn] with s hs' using (d1 s hs').deriv
    have E2 : deriv (fun s => ζ s 2) =ᶠ[𝓝 t] fun s => (q s).1.2 := by
      filter_upwards [hn] with s hs' using (d2 s hs').deriv
    have E3 : deriv (fun s => ζ s 3) =ᶠ[𝓝 t] fun s => (q s).2.2 := by
      filter_upwards [hn] with s hs' using (d3 s hs').deriv
    have z2 : ζ t 2 = (q t).1.1 := rfl
    have z3 : ζ t 3 = (q t).2.1 := rfl
    intro k
    unfold RR
    simp only [d0', E2.self_of_nhds, E3.self_of_nhds, z2, z3]
    fin_cases k
    · change deriv (deriv (fun s => ζ s 0)) t + 0 = 0
      rw [d0']; simp
    · change deriv (deriv (fun s => ζ s 1)) t + -((Fu (q t).1.1 (q t).2.1 * (q t).1.2
        + Fz (q t).1.1 (q t).2.1 * (q t).2.2) * p) = 0
      have hF := ((hasDerivAt_Ff (hasDerivAt_u (hq t ht)) (hasDerivAt_z (hq t ht))).mul_const
        p).const_add c
      rw [E1.deriv_eq, hF.deriv]; ring
    · change deriv (deriv (fun s => ζ s 2)) t + Fu (q t).1.1 (q t).2.1 * p ^ 2 / 2 = 0
      rw [E2.deriv_eq, (hasDerivAt_v (hq t ht)).deriv, W_sq]
      unfold Fu; ring
    · change deriv (deriv (fun s => ζ s 3)) t + Fz (q t).1.1 (q t).2.1 * p ^ 2 / 2 = 0
      rw [E3.deriv_eq, (hasDerivAt_w (hq t ht)).deriv, W_sq]
      unfold Fz; ring

lemma vel {ζ : ℝ → V} {t : ℝ} (h : DifferentiableAt ℝ ζ t) (i : Fin 4) :
    HasDerivAt (fun s => ζ s i) (deriv ζ t i) t :=
  (P i).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt

lemma expDefined (z0 : V) (hs : Real.sin (z0 3) ≠ 0) (v : TangentSpace (𝓡 4) (pr.{u} z0)) :
    ExpDefined gm (pr.{u} z0) v := by
  obtain ⟨a, ha⟩ := chart_spec.{u} z0
  let v' : V := v
  let om : V := WithLp.toLp 2 (fun i => v' i / dg a.k i)
  have hom : lin a.k om = v' := by
    ext i
    change dg a.k i * (v' i / dg a.k i) = v' i
    field_simp [dg_ne a.k i]
  obtain ⟨ε, hε, ζ, hζ0, hζ1, hsm, hgeo⟩ := complete z0 om hs
  have h0m : (0 : ℝ) ∈ Ioo (-ε) 2 := ⟨by linarith, by norm_num⟩
  have hcd : ∀ t ∈ Ioo (-ε) 2, ContDiffAt ℝ ∞ ζ t := fun t ht =>
    hsm.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hdz : HasDerivAt ζ om 0 := by
    have hd := (hcd 0 h0m).differentiableAt (by simp)
    have : deriv ζ 0 = om := by
      ext i; rw [← (vel hd i).deriv, hζ1 i]
    rw [← this]; exact hd.hasDerivAt
  refine ⟨-ε, 2, fun t => pr (ζ t), by linarith, by norm_num, congrArg pr hζ0, ?_, ?_, ?_⟩
  · rw [(mfderiv_chart (pr.{u} z0)).mfderiv]
    change deriv (fun t => chartAt V (pr.{u} z0) (pr (ζ t))) 0 = v'
    have he : (fun t => chartAt V (pr.{u} z0) (pr (ζ t))) =ᶠ[𝓝 0] fun t => dk a (ζ t) := by
      have : ContinuousAt ζ 0 := hdz.continuousAt
      rw [← hζ0] at ha ⊢
      exact this.eventually ha
    rw [he.deriv_eq, ← hom]
    exact ((hasFDerivAt_dk a (ζ 0)).comp_hasDerivAt 0 hdz).deriv
  · exact contMDiff_pr.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.2 hsm)
  · intro t ht
    exact (geoM (γ := fun t => pr.{u} (ζ t)) (Eventually.of_forall fun _ => rfl)
      (hcd t ht).continuousAt).2 (hgeo t ht)

/-! ### Incompleteness at the origin -/

lemma exists_lift {γ : ℝ → MM.{u}} {a b : ℝ} (hab : a < b) (hγ : ContinuousOn γ (Icc a b)) :
    ∃ ζ : ℝ → V, Continuous ζ ∧ ∀ t ∈ Icc a b, pr (ζ t) = γ t := by
  have hm : ∀ s : unitInterval, a + (s : ℝ) * (b - a) ∈ Icc a b := fun s =>
    ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
  let g : C(unitInterval, MM.{u}) := ⟨fun s => γ (a + (s : ℝ) * (b - a)),
    hγ.comp_continuous (by fun_prop) hm⟩
  obtain ⟨e, he⟩ := pr_surj (g 0)
  obtain ⟨Λ, hΛ, -⟩ := qcm.{u}.isCoveringMap.exists_path_lifts g e he.symm
  refine ⟨fun t => Λ (projIcc 0 1 zero_le_one ((t - a) / (b - a))),
    Λ.continuous.comp (continuous_projIcc.comp (by fun_prop)), fun t ht => ?_⟩
  have h0 : 0 < b - a := by linarith
  have h1 : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [ht.1]) h0.le, (div_le_one h0).2 (by linarith [ht.2])⟩
  beta_reduce
  rw [projIcc_of_mem zero_le_one h1]
  have h2 := congrFun hΛ ⟨_, h1⟩
  refine h2.trans ?_
  change γ (a + (t - a) / (b - a) * (b - a)) = γ t
  congr 1; field_simp; ring

lemma not_exp {v X p w L : ℝ} (hL : 0 < L) (hn : ¬ ExistsTo p ((0, v), (0, w)) L) {a : Dk}
    (ha : ∀ᶠ z in 𝓝 (0 : V), chartAt V (pr.{u} 0) (pr z) = dk a z) :
    ¬ ExpDefined gm (pr.{u} 0)
      (lin a.k (WithLp.toLp 2 ![L * p, L * X, L * v, L * w] : V) : V) := by
  rintro ⟨A, b, γ, hA, hb, hγ0, hv, hsm, hgeo⟩
  apply hn
  set om : V := WithLp.toLp 2 ![L * p, L * X, L * v, L * w] with hom
  set a' := A / 2 with ha'
  set b' := (1 + b) / 2 with hb'
  have hsub : Icc a' b' ⊆ Ioo A b := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ζ', hc', hl'⟩ := exists_lift (by linarith : a' < b') (hsm.continuousOn.mono hsub)
  have h0m : (0 : ℝ) ∈ Ioo a' b' := ⟨by linarith, by linarith⟩
  have h1m : (1 : ℝ) < b' := by linarith
  obtain ⟨d, hd⟩ : ∃ d, (0 : V) = dk d (ζ' 0) :=
    pr_eq.{u}.1 (by rw [hl' 0 (Ioo_subset_Icc_self h0m), hγ0])
  set ζ : ℝ → V := fun t => dk d (ζ' t) with hζ
  have hcont : Continuous ζ := (continuous_dk d).comp hc'
  have hl : ∀ t ∈ Ioo a' b', γ t = pr (ζ t) := fun t ht => by
    rw [hζ, pr_dk, hl' t (Ioo_subset_Icc_self ht)]
  have hζ0 : ζ 0 = 0 := hd.symm
  have hev : ∀ t ∈ Ioo a' b', ∀ᶠ s in 𝓝 t, γ s = pr (ζ s) := fun t ht => by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hl s hs
  have hG : ∀ t ∈ Ioo a' b', GeoAt ζ t := fun t ht =>
    (geoM (hev t ht) hcont.continuousAt).1 (hgeo t (hsub (Ioo_subset_Icc_self ht)))
  have hcd : ∀ t ∈ Ioo a' b', ContDiffAt ℝ ∞ ζ t := by
    intro t ht
    obtain ⟨e, he⟩ := chart_spec.{u} (ζ t)
    have hce := chart_curve (hev t ht) hcont.continuousAt he
    obtain ⟨c, hc, -⟩ := dk_inv e
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 4) ∞ γ t :=
      hsm.contMDiffAt (isOpen_Ioo.mem_nhds (hsub (Ioo_subset_Icc_self ht)))
    have h2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (chartAt V (γ t)) (γ t) :=
      contMDiffOn_chart.contMDiffAt (chart_source_mem_nhds V (γ t))
    have h3 : ContDiffAt ℝ ∞ (fun s => chartAt V (γ t) (γ s)) t :=
      contMDiffAt_iff_contDiffAt.1 (h2.comp t h1)
    have h4 := (contDiff_dk c).contDiffAt.comp t h3
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [hce] with s hs
    simp only [Function.comp_apply]
    rw [hs, hc]
  have hsmi : ∀ i, ContDiffOn ℝ ∞ (fun s => ζ s i) (Ioo a' b') := fun i t ht =>
    ((contDiff_co i).contDiffAt.comp t (hcd t ht)).contDiffWithinAt
  have hD1 : ∀ i, ∀ t ∈ Ioo a' b', HasDerivAt (fun s => ζ s i) (deriv (fun s => ζ s i) t) t :=
    fun i t ht => (((hsmi i).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have hD2 : ∀ i, ∀ t ∈ Ioo a' b', HasDerivAt (deriv (fun s => ζ s i))
      (-RR (ζ t) (fun j => deriv (fun s => ζ s j) t) i) t := by
    intro i t ht
    have h1 := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 (hsmi i)).2
    have h2 := ((h1.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    exact h2.congr_deriv (eq_neg_of_add_eq_zero_left (hG t ht i))
  have hvel : ∀ i, deriv (fun s => ζ s i) 0 = om i := by
    intro i
    have hdz := (hcd 0 h0m).differentiableAt (by simp)
    rw [(mfderiv_chart (pr.{u} 0)).mfderiv] at hv
    have hv' : deriv (fun t => chartAt V (pr.{u} 0) (γ t)) 0 = lin a.k om := hv
    have he : (fun t => chartAt V (pr.{u} 0) (γ t)) =ᶠ[𝓝 0] fun t => dk a (ζ t) := by
      have h1 : ContinuousAt ζ 0 := hcont.continuousAt
      rw [← hζ0] at ha
      filter_upwards [h1.eventually ha, hev 0 h0m] with s hs hs'
      rw [hs', ← hs, hζ0]
    have hde : deriv (fun t => dk a (ζ t)) 0 = lin a.k (deriv ζ 0) :=
      ((hasFDerivAt_dk a (ζ 0)).comp_hasDerivAt 0 hdz.hasDerivAt).deriv
    rw [he.deriv_eq, hde] at hv'
    have h2 : lin a.k (deriv ζ 0) i = lin a.k om i := by rw [hv']
    rw [lin_apply, lin_apply] at h2
    rw [(vel hdz i).deriv]
    exact mul_left_cancel₀ (dg_ne _ _) h2
  have hx : ∀ t ∈ Ioo a' b', deriv (fun s => ζ s 0) t = L * p := by
    intro t ht
    have h1 := isOpen_Ioo.is_const_of_deriv_eq_zero (f := deriv (fun s => ζ s 0))
      isPreconnected_Ioo (fun s hs => (hD2 0 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hD2 0 s hs).deriv.trans neg_zero) ht h0m
    rw [h1, hvel 0]; rfl
  have hL' : L ≠ 0 := hL.ne'
  refine ⟨fun t => ((ζ (t / L) 2, deriv (fun s => ζ s 2) (t / L) / L),
    (ζ (t / L) 3, deriv (fun s => ζ s 3) (t / L) / L)), ?_, ?_⟩
  · have o2 : om 2 = L * v := rfl
    have o3 : om 3 = L * w := rfl
    simp only [zero_div, hζ0, hvel, o2, o3, mul_div_cancel_left₀ _ hL']
    rfl
  · intro t ht
    have htm : t / L ∈ Ioo a' b' :=
      ⟨lt_of_lt_of_le h0m.1 (div_nonneg ht.1 hL.le),
        lt_of_le_of_lt ((div_le_one hL).2 ht.2) h1m⟩
    have hdiv : HasDerivAt (fun s : ℝ => s / L) (1 / L) t := (hasDerivAt_id t).div_const L
    have g2 := (hD1 2 _ htm).comp t hdiv
    have g3 := (hD1 3 _ htm).comp t hdiv
    have k2 := ((hD2 2 _ htm).comp t hdiv).div_const L
    have k3 := ((hD2 3 _ htm).comp t hdiv).div_const L
    refine ((g2.prodMk k2).prodMk (g3.prodMk k3)).congr_deriv ?_
    have r2 : RR (ζ (t / L)) (fun j => deriv (fun s => ζ s j) (t / L)) 2 =
        Fu (ζ (t / L) 2) (ζ (t / L) 3) * (L * p) ^ 2 / 2 := by
      rw [← hx _ htm]; rfl
    have r3 : RR (ζ (t / L)) (fun j => deriv (fun s => ζ s j) (t / L)) 3 =
        Fz (ζ (t / L) 2) (ζ (t / L) 3) * (L * p) ^ 2 / 2 := by
      rw [← hx _ htm]; rfl
    rw [r2, r3]
    unfold field
    rw [W_sq]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · simp only []; ring
    · simp only [Fu]; field_simp; ring
    · simp only []; ring
    · simp only [Fz]; field_simp

/-! ### The disproof -/

lemma notmain : ¬ (∀ (n : ℕ), 0 < n →
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [CompactSpace M]
      [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M] (g : MetricField n M),
      HasSignature g 1 → IsSmoothMetric g →
      IsOpen {p : M | ∃ v : TangentSpace (𝓡 n) p, 0 < g p v v ∧ ¬ ExpDefined g p v}) := by
  intro h
  have hopen := h 4 (by norm_num) MM.{u} gm hsig hsmooth
  have hpre := hopen.preimage continuous_pr
  obtain ⟨v, X, p, w, hH, L, hL, hn⟩ := bad_zero_zero
  obtain ⟨a, ha⟩ := chart_spec.{u} 0
  have hmem : (0 : V) ∈ pr.{u} ⁻¹' {p : MM.{u} | ∃ v : TangentSpace (𝓡 4) p,
      0 < gm p v v ∧ ¬ ExpDefined gm p v} := by
    refine ⟨(lin a.k (WithLp.toLp 2 ![L * p, L * X, L * v, L * w] : V) : V), ?_,
      not_exp hL hn ha⟩
    change 0 < Gb (chartAt V (pr.{u} 0) (pr 0)) (lin a.k _) (lin a.k _)
    rw [ha.self_of_nhds, Gb_inv, Gb_apply]
    have hF : Ff ((0 : V) 2) ((0 : V) 3) = 0 := by simp [Ff, B]
    rw [hF]
    have hH' : 0 < v ^ 2 + w ^ 2 + 2 * X * p := by simpa [twiceH, B] using hH
    change 0 < L * p * (L * X) + L * X * (L * p) - 0 * (L * p * (L * p)) + L * v * (L * v)
      + L * w * (L * w)
    have : 0 < L ^ 2 * (v ^ 2 + w ^ 2 + 2 * X * p) := by positivity
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre 0 hmem
  set s := min (ε / 2) 1 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := min_le_right _ _
  have hs2 : s ≤ ε / 2 := min_le_left _ _
  have hz : (EuclideanSpace.single 3 s : V) ∈ Metric.ball (0 : V) ε := by
    rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_of_nonneg hs0.le]
    linarith
  obtain ⟨v', -, hv'⟩ := hball hz
  refine hv' (expDefined _ ?_ v')
  have : (EuclideanSpace.single 3 s : V) 3 = s := by simp
  rw [this]
  exact (Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])).ne'

end Final

end OMA.P_mo_470574

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470574.main) :=
  fun h => OMA.P_mo_470574.notmain h
