import OMAStatements.S_mo_343485

open OMA.S_mo_343485
open scoped ContDiff

namespace OMA.P_mo_343485

private theorem point_eq {p q : Point} (hu : u p = u q) (hv : v p = v q)
    (hx : x p = x q) (hy : y p = y q) : p = q :=
  Prod.ext hu (Prod.ext hv (Prod.ext hx hy))

private theorem metric_inj {p q : Point} (h : ∀ r : Point, metric p r = metric q r) :
    p = q := by
  apply point_eq
  · simpa [metric, u, v, x, y] using h (0, 1, 0, 0)
  · simpa [metric, u, v, x, y] using h (1, 0, 0, 0)
  · simpa [metric, u, v, x, y] using h (0, 0, -1, 0)
  · simpa [metric, u, v, x, y] using h (0, 0, 0, -1)

private theorem sq_sign (s : Sign) : (s : ℝ) ^ 2 = 1 := by
  rcases s.2 with h | h <;> norm_num [h]

private theorem sign_of_sq {s : ℝ} (h : s ^ 2 = 1) : s = 1 ∨ s = -1 := by
  have h' : (s - 1) * (s + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h' with h' | h'
  · left; linarith
  · right; linarith

private theorem circle_sq (r : Circle) : (r : ℂ).re ^ 2 + (r : ℂ).im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe r

private noncomputable def circleOf (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Circle :=
  ⟨⟨a, b⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    have hs : Complex.normSq ⟨a, b⟩ = 1 := by simpa [Complex.normSq_apply, pow_two] using h
    rw [Complex.normSq_eq_norm_sq] at hs
    nlinarith [norm_nonneg (⟨a, b⟩ : ℂ)]⟩

private theorem action_metric (k : Parameters) (p q : Point) :
    metric (action (coordinates k) p - action (coordinates k) 0)
      (action (coordinates k) q - action (coordinates k) 0) = metric p q := by
  obtain ⟨s, d, r, w, z, a, b, c⟩ := k
  have hs := sq_sign s
  have hd := sq_sign d
  have hr := circle_sq r
  simp only [action, coordinates, metric, u, v, x, y, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add, sub_zero, add_sub_cancel_right]
  calc
    _ = (s : ℝ) ^ 2 * (p.1 * q.2.1 + p.2.1 * q.1) -
      ((r : ℂ).re ^ 2 + (r : ℂ).im ^ 2) *
        (p.2.2.1 * q.2.2.1 + (d : ℝ) ^ 2 * p.2.2.2 * q.2.2.2) +
      ((s : ℝ) ^ 2 - 1) *
        (p.1 * (w * ((r : ℂ).re * q.2.2.1 - (d : ℝ) * (r : ℂ).im * q.2.2.2) +
            z * ((r : ℂ).im * q.2.2.1 + (d : ℝ) * (r : ℂ).re * q.2.2.2)) +
         q.1 * (w * ((r : ℂ).re * p.2.2.1 - (d : ℝ) * (r : ℂ).im * p.2.2.2) +
            z * ((r : ℂ).im * p.2.2.1 + (d : ℝ) * (r : ℂ).re * p.2.2.2)) +
         (w ^ 2 + z ^ 2) * p.1 * q.1) := by ring
    _ = _ := by rw [hs, hd, hr]; ring

private theorem action_sub (k : Parameters) (p q : Point) :
    action (coordinates k) p - action (coordinates k) q =
      action (coordinates k) (p - q) - action (coordinates k) 0 := by
  obtain ⟨s, d, r, w, z, a, b, c⟩ := k
  apply point_eq <;>
    simp [action, coordinates, u, v, x, y] <;> ring

private theorem action_mem (k : Parameters) (p : Event) : action (coordinates k) p ∈ slab := by
  obtain ⟨s, d, r, w, z, a, b, c⟩ := k
  have hp : -1 < u p ∧ u p < 1 := p.2
  change -1 < (s : ℝ) * u p ∧ (s : ℝ) * u p < 1
  rcases s.2 with h | h <;> rw [h] <;> constructor <;> linarith [hp.1, hp.2]

private theorem action_surj (k : Parameters) (p : Event) :
    ∃ q : Event, action (coordinates k) q = (p : Point) := by
  obtain ⟨s, d, r, w, z, a, b, c⟩ := k
  have hs := sq_sign s
  have hd := sq_sign d
  have hr := circle_sq r
  let U := (s : ℝ) * u p
  let X := x p - w * U - a
  let Y := y p - z * U - b
  let A := (r : ℂ).re
  let B := (r : ℂ).im
  let q : Point :=
    (U, (s : ℝ) * (v p - c) - w * X - z * Y - (w ^ 2 + z ^ 2) / 2 * U,
     A * X + B * Y, (d : ℝ) * (-B * X + A * Y))
  have hq : q ∈ slab := by
    have hp : -1 < u p ∧ u p < 1 := p.2
    change -1 < U ∧ U < 1
    dsimp [U]
    rcases s.2 with h | h <;> rw [h] <;> constructor <;> linarith [hp.1, hp.2]
  change A ^ 2 + B ^ 2 = 1 at hr
  have hx : A * x q - (d : ℝ) * B * y q = X := by
    change A * (A * X + B * Y) - (d : ℝ) * B * ((d : ℝ) * (-B * X + A * Y)) = X
    calc
      _ = (A ^ 2 + B ^ 2) * X + ((d : ℝ) ^ 2 - 1) * (B ^ 2 * X - A * B * Y) := by ring
      _ = _ := by rw [hr, hd]; ring
  have hy : B * x q + (d : ℝ) * A * y q = Y := by
    change B * (A * X + B * Y) + (d : ℝ) * A * ((d : ℝ) * (-B * X + A * Y)) = Y
    calc
      _ = (A ^ 2 + B ^ 2) * Y + ((d : ℝ) ^ 2 - 1) * (A ^ 2 * Y - A * B * X) := by ring
      _ = _ := by rw [hr, hd]; ring
  refine ⟨⟨q, hq⟩, ?_⟩
  apply point_eq
  · change (s : ℝ) * ((s : ℝ) * u p) = u p
    linear_combination (u p) * hs
  · change (s : ℝ) *
        (v q + w * (A * x q - (d : ℝ) * B * y q) +
          z * (B * x q + (d : ℝ) * A * y q) + (w ^ 2 + z ^ 2) / 2 * U) + c = v p
    rw [hx, hy]
    change (s : ℝ) *
      ((s : ℝ) * (v p - c) - w * X - z * Y - (w ^ 2 + z ^ 2) / 2 * U +
        w * X + z * Y + (w ^ 2 + z ^ 2) / 2 * U) + c = v p
    linear_combination (v p - c) * hs
  · change A * x q - (d : ℝ) * B * y q + w * U + a = x p
    rw [hx]
    dsimp [X]
    ring
  · change B * x q + (d : ℝ) * A * y q + z * U + b = y p
    rw [hy]
    dsimp [Y]
    ring

private noncomputable def induce (k : Parameters) : GlobalIsometry := by
  refine ⟨fun p => ⟨action (coordinates k) p, action_mem k p⟩, ⟨?_, ?_⟩, ?_⟩
  · intro p q h
    have he : action (coordinates k) p = action (coordinates k) q := congrArg Subtype.val h
    apply Subtype.ext
    apply metric_inj
    intro r
    rw [← action_metric k p r, ← action_metric k q r, he]
  · intro p
    obtain ⟨q, hq⟩ := action_surj k p
    exact ⟨q, Subtype.ext hq⟩
  · intro p q
    change interval (action (coordinates k) p) (action (coordinates k) q) = interval p q
    unfold interval
    rw [action_sub]
    exact action_metric k _ _

private theorem recover_action (k : Parameters) :
    recover (fun i => action (coordinates k) (probe i)) = coordinates k := by
  obtain ⟨s, d, r, w, z, a, b, c⟩ := k
  have hr := circle_sq r
  simp [recover, action, coordinates, probe, u, v, x, y]
  constructor
  · ring
  constructor
  · linear_combination (d : ℝ) * hr
  constructor <;> ring


@[simp] private theorem probe_zero : (probe 0 : Point) = (0, 0, 0, 0) := rfl
@[simp] private theorem probe_u : (probe 1 : Point) = (1/2, 0, 0, 0) := rfl
@[simp] private theorem probe_v : (probe 2 : Point) = (0, 1, 0, 0) := rfl
@[simp] private theorem probe_x : (probe 3 : Point) = (0, 0, 1, 0) := rfl
@[simp] private theorem probe_y : (probe 4 : Point) = (0, 0, 0, 1) := rfl

private def image (f : GlobalIsometry) (p : Event) : Point := f.1 p

private theorem polarization (f : GlobalIsometry) (p q : Event) :
    metric (image f p - image f (probe 0)) (image f q - image f (probe 0)) =
      metric p q := by
  have hp := f.2.2 p (probe 0)
  have hq := f.2.2 q (probe 0)
  have hpq := f.2.2 p q
  simp only [image, interval, metric, u, v, x, y, probe_zero, Prod.fst_sub, Prod.snd_sub,
    sub_zero] at hp hq hpq ⊢
  linear_combination (hp + hq - hpq) / 2

private theorem relative_pairing_inj (f : GlobalIsometry) {a b : Point}
    (h : ∀ q : Event, metric a (image f q - image f (probe 0)) =
      metric b (image f q - image f (probe 0))) : a = b := by
  have H (i : Fin 5) : metric a ((probe i : Point) - image f (probe 0)) =
      metric b ((probe i : Point) - image f (probe 0)) := by
    obtain ⟨q, hq⟩ := f.2.1.2 (probe i)
    simpa only [image, hq] using h q
  have h0 := H 0
  apply point_eq
  · have h2 := H 2
    simp [metric, u, v, x, y] at h0 h2 ⊢
    linear_combination h2 - h0
  · have h1 := H 1
    simp [metric, u, v, x, y] at h1 h0 ⊢
    linear_combination 2 * (h1 - h0)
  · have h3 := H 3
    simp [metric, u, v, x, y] at h3 h0 ⊢
    linear_combination h0 - h3
  · have h4 := H 4
    simp [metric, u, v, x, y] at h4 h0 ⊢
    linear_combination h0 - h4

private noncomputable def delta (f : GlobalIsometry) (i : Fin 5) : Point :=
  image f (probe i) - image f (probe 0)

private noncomputable def colU (f : GlobalIsometry) : Point := (2 : ℝ) • delta f 1
private noncomputable def colV (f : GlobalIsometry) : Point := delta f 2
private noncomputable def colX (f : GlobalIsometry) : Point := delta f 3
private noncomputable def colY (f : GlobalIsometry) : Point := delta f 4

private def assemble (o A B C D p : Point) : Point :=
  o + u p • A + v p • B + x p • C + y p • D

private theorem affine (f : GlobalIsometry) (p : Event) :
    image f p = assemble (image f (probe 0)) (colU f) (colV f) (colX f) (colY f) p := by
  apply relative_pairing_inj f
  intro q
  have hp := polarization f p q
  have h1 := polarization f (probe 1) q
  have h2 := polarization f (probe 2) q
  have h3 := polarization f (probe 3) q
  have h4 := polarization f (probe 4) q
  simp [assemble, colU, colV, colX, colY, delta, metric, u, v, x, y, smul_eq_mul]
    at hp h1 h2 h3 h4 ⊢
  linear_combination hp - 2 * (p : Point).1 * h1 - (p : Point).2.1 * h2 -
    (p : Point).2.2.1 * h3 - (p : Point).2.2.2 * h4

private theorem delta_metric (f : GlobalIsometry) (i j : Fin 5) :
    metric (delta f i) (delta f j) = metric (probe i) (probe j) :=
  polarization f (probe i) (probe j)

private theorem metric_smul_left (a : ℝ) (p q : Point) :
    metric (a • p) q = a * metric p q := by
  simp [metric, u, v, x, y, smul_eq_mul]
  ring

private theorem metric_smul_right (a : ℝ) (p q : Point) :
    metric p (a • q) = a * metric p q := by
  simp [metric, u, v, x, y, smul_eq_mul]
  ring

private theorem bounded_slope {a b : ℝ} (h : ∀ t : ℝ, a * t + b < 1) : a = 0 := by
  by_contra hn
  have ht := h ((2 - b) / a)
  have he : a * ((2 - b) / a) = 2 - b := by field_simp
  linarith

private theorem interval_affine {a b : ℝ}
    (h : (fun t => a * t + b) '' Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1) 1) :
    b = 0 ∧ a ^ 2 = 1 := by
  have ha : a ≠ 0 := by
    intro ha
    have hx : (0 : ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
    have hy : (1/2 : ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
    rw [← h] at hx hy
    obtain ⟨p, _, hp⟩ := hx
    obtain ⟨q, _, hq⟩ := hy
    simp [ha] at hp hq
    linarith
  let e : ℝ ≃ₜ ℝ :=
    { toEquiv :=
        { toFun := fun t => a * t + b
          invFun := fun t => (t - b) / a
          left_inv := by intro t; field_simp <;> ring
          right_inv := by intro t; field_simp <;> ring }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  change e '' _ = _ at h
  have hc := e.image_closure (Set.Ioo (-1 : ℝ) 1)
  rw [h, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hc
  have hp : e 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← hc]
    exact ⟨1, by norm_num, rfl⟩
  have hn : e (-1) ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← hc]
    exact ⟨-1, by norm_num, rfl⟩
  change -1 ≤ a * 1 + b ∧ a * 1 + b ≤ 1 at hp
  change -1 ≤ a * (-1) + b ∧ a * (-1) + b ≤ 1 at hn
  obtain ⟨p, hp', he_p⟩ : (1 : ℝ) ∈ e '' Set.Icc (-1 : ℝ) 1 := by rw [hc]; norm_num
  obtain ⟨q, hq', he_q⟩ : (-1 : ℝ) ∈ e '' Set.Icc (-1 : ℝ) 1 := by rw [hc]; norm_num
  change a * p + b = 1 at he_p
  change a * q + b = -1 at he_q
  obtain ⟨hpl, hpu⟩ := hp'
  obtain ⟨hql, hqu⟩ := hq'
  by_cases ha' : 0 ≤ a
  · have hap : a * p ≤ a := by simpa using mul_le_mul_of_nonneg_left hpu ha'
    have haq : -a ≤ a * q := by simpa using mul_le_mul_of_nonneg_left hql ha'
    have ha1 : a = 1 := by linarith [hp.2, hn.1]
    exact ⟨by linarith [hp.2, hn.1], by norm_num [ha1]⟩
  · have ha'' : a ≤ 0 := le_of_not_ge ha'
    have hap : a * p ≤ -a := by simpa using mul_le_mul_of_nonpos_left hpl ha''
    have haq : a ≤ a * q := by simpa using mul_le_mul_of_nonpos_left hqu ha''
    have ha1 : a = -1 := by linarith [hp.1, hn.2]
    exact ⟨by linarith [hp.1, hn.2], by norm_num [ha1]⟩

private theorem first_coord (f : GlobalIsometry) :
    u (colV f) = 0 ∧ u (colX f) = 0 ∧ u (colY f) = 0 ∧
    u (image f (probe 0)) = 0 ∧ u (colU f) ^ 2 = 1 := by
  let o := u (image f (probe 0))
  let a := u (colU f)
  let b := u (colV f)
  let c := u (colX f)
  let d := u (colY f)
  have H (p : Event) : u (image f p) = o + u p * a + v p * b + x p * c + y p * d :=
    congrArg u (affine f p)
  have hb : b = 0 := by
    apply bounded_slope (b := o)
    intro t
    let p : Event := ⟨(0,t,0,0), by norm_num [slab, u]⟩
    have ht : u (image f p) < 1 := (f.1 p).2.2
    rw [H] at ht
    change o + 0 * a + t * b + 0 * c + 0 * d < 1 at ht
    linarith
  have hc : c = 0 := by
    apply bounded_slope (b := o)
    intro t
    let p : Event := ⟨(0,0,t,0), by norm_num [slab, u]⟩
    have ht : u (image f p) < 1 := (f.1 p).2.2
    rw [H] at ht
    change o + 0 * a + 0 * b + t * c + 0 * d < 1 at ht
    linarith
  have hd : d = 0 := by
    apply bounded_slope (b := o)
    intro t
    let p : Event := ⟨(0,0,0,t), by norm_num [slab, u]⟩
    have ht : u (image f p) < 1 := (f.1 p).2.2
    rw [H] at ht
    change o + 0 * a + 0 * b + 0 * c + t * d < 1 at ht
    linarith
  have H' (p : Event) : u (image f p) = a * u p + o := by
    rw [H, hb, hc, hd]
    ring
  have hI : (fun t => a * t + o) '' Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1) 1 := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      let p : Event := ⟨(s,0,0,0), hs⟩
      change a * u p + o ∈ Set.Ioo (-1) 1
      rw [← H' p]
      exact (f.1 p).2
    · intro ht
      let p : Event := ⟨(t,0,0,0), ht⟩
      obtain ⟨q, hq⟩ := f.2.1.2 p
      refine ⟨u q, q.2, ?_⟩
      change a * u q + o = t
      rw [← H' q]
      exact congrArg (fun t : Event => u t) hq
  exact ⟨hb, hc, hd, (interval_affine hI).1, (interval_affine hI).2⟩

private theorem column_metric (f : GlobalIsometry) :
    metric (colU f) (colU f) = 0 ∧ metric (colU f) (colV f) = 1 ∧
    metric (colU f) (colX f) = 0 ∧ metric (colU f) (colY f) = 0 ∧
    metric (colV f) (colV f) = 0 ∧ metric (colX f) (colX f) = -1 ∧
    metric (colY f) (colY f) = -1 ∧ metric (colX f) (colY f) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [colU, colV, colX, colY, metric_smul_left, metric_smul_right, delta_metric] <;>
    norm_num [metric, u, v, x, y]

private theorem classify (f : GlobalIsometry) : ∃ k : Parameters, induce k = f := by
  let o := image f (probe 0)
  let U := colU f
  let V := colV f
  let X := colX f
  let Y := colY f
  let s := u U
  let a := x X
  let b := y X
  let c := x Y
  let e := y Y
  let w := x U
  let z := y U
  let d := a * e - b * c
  obtain ⟨huV, huX, huY, huO, hs⟩ := first_coord f
  change u V = 0 at huV
  change u X = 0 at huX
  change u Y = 0 at huY
  change u o = 0 at huO
  change s ^ 2 = 1 at hs
  obtain ⟨hUU, hUV, hUX, hUY, hVV, hXX, hYY, hXY⟩ := column_metric f
  change u U * v U + v U * u U - w * w - z * z = 0 at hUU
  change u U * v V + v U * u V - w * x V - z * y V = 1 at hUV
  change u U * v X + v U * u X - w * a - z * b = 0 at hUX
  change u U * v Y + v U * u Y - w * c - z * e = 0 at hUY
  change u V * v V + v V * u V - x V * x V - y V * y V = 0 at hVV
  change u X * v X + v X * u X - a * a - b * b = -1 at hXX
  change u Y * v Y + v Y * u Y - c * c - e * e = -1 at hYY
  change u X * v Y + v X * u Y - a * c - b * e = 0 at hXY
  rw [huV] at hVV hUV
  rw [huX] at hUX hXX hXY
  rw [huY] at hUY hYY hXY
  have hxV : x V = 0 := by nlinarith [sq_nonneg (y V)]
  have hyV : y V = 0 := by nlinarith [sq_nonneg (x V)]
  rw [hxV, hyV] at hUV
  have hab : a ^ 2 + b ^ 2 = 1 := by linear_combination -hXX
  have hce : c ^ 2 + e ^ 2 = 1 := by linear_combination -hYY
  have horth : a * c + b * e = 0 := by linear_combination -hXY
  have hd : d ^ 2 = 1 := by
    calc
      d ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + e ^ 2) - (a * c + b * e) ^ 2 := by dsimp [d]; ring
      _ = 1 := by rw [hab, hce, horth]; norm_num
  have hc : c = -d * b := by dsimp [d]; linear_combination a * horth - c * hab
  have he : e = d * a := by dsimp [d]; linear_combination b * horth - e * hab
  change s * v U + v U * s - w * w - z * z = 0 at hUU
  have hvU : v U = s * ((w ^ 2 + z ^ 2) / 2) := by
    linear_combination s / 2 * hUU - v U * hs
  have hvV : v V = s := by
    change s * v V + v U * 0 - w * 0 - z * 0 = 1 at hUV
    linear_combination s * hUV - v V * hs
  have hvX : v X = s * (w * a + z * b) := by
    change s * v X + v U * 0 - w * a - z * b = 0 at hUX
    linear_combination s * hUX - v X * hs
  have hvY : v Y = s * (w * (-d * b) + z * (d * a)) := by
    rw [hc, he] at hUY
    change s * v Y + v U * 0 - w * (-d * b) - z * (d * a) = 0 at hUY
    linear_combination s * hUY - v Y * hs
  let k : Parameters := (⟨s, sign_of_sq hs⟩, ⟨d, sign_of_sq hd⟩, circleOf a b hab,
    w, z, x o, y o, v o)
  refine ⟨k, Subtype.ext (funext fun p => Subtype.ext ?_)⟩
  change action (coordinates k) p = image f p
  rw [affine]
  change action (coordinates k) p = assemble o U V X Y p
  apply point_eq
  · change s * u p = u o + u p * s + v p * u V + x p * u X + y p * u Y
    rw [huO, huV, huX, huY]
    ring
  · change s * (v p + w * (a * x p - d * b * y p) + z * (b * x p + d * a * y p) +
        (w ^ 2 + z ^ 2) / 2 * u p) + v o =
      v o + u p * v U + v p * v V + x p * v X + y p * v Y
    rw [hvU, hvV, hvX, hvY]
    ring
  · change a * x p - d * b * y p + w * u p + x o =
      x o + u p * w + v p * x V + x p * a + y p * c
    rw [hxV, hc]
    ring
  · change b * x p + d * a * y p + z * u p + y o =
      y o + u p * z + v p * y V + x p * b + y p * e
    rw [hyV, he]
    ring

private theorem action_diff :
    ContDiff ℝ ∞ (fun kp : AmbientParameters × Point => action kp.1 kp.2) := by
  have hr : Complex.re = (Complex.reCLM : ℂ → ℝ) := rfl
  have hi : Complex.im = (Complex.imCLM : ℂ → ℝ) := rfl
  dsimp [action, u, v, x, y]
  simp only [hr, hi]
  fun_prop

private theorem recover_diff : ContDiff ℝ ∞ recover := by
  have hm (a b : ℝ) : (⟨a, b⟩ : ℂ) = Complex.equivRealProdCLM.symm (a, b) := rfl
  unfold recover
  dsimp [u, v, x, y]
  simp only [hm]
  fun_prop

private theorem coordinates_embed : Topology.IsEmbedding coordinates := by
  have hs : Topology.IsEmbedding ((↑) : Sign → ℝ) := Topology.IsEmbedding.subtypeVal
  have hr : Topology.IsEmbedding ((↑) : Circle → ℂ) := Topology.IsEmbedding.subtypeVal
  exact hs.prodMap (hs.prodMap (hr.prodMap Topology.IsEmbedding.id))

private theorem induce_inj : Function.Injective induce := by
  intro k l h
  apply coordinates_embed.injective
  rw [← recover_action k, ← recover_action l]
  congr 1
  funext i
  exact congrArg (fun f : GlobalIsometry => (f.1 (probe i) : Point)) h

private noncomputable def paramEquiv : Parameters ≃ GlobalIsometry :=
  Equiv.ofBijective induce ⟨induce_inj, classify⟩

private theorem param_recover (f : GlobalIsometry) :
    coordinates (paramEquiv.symm f) = recover (fun i => (f.1 (probe i) : Point)) := by
  rw [← recover_action (paramEquiv.symm f)]
  congr 1
  funext i
  exact congrArg (fun g : GlobalIsometry => (g.1 (probe i) : Point)) (paramEquiv.apply_symm_apply f)

private noncomputable def paramHomeomorph : Parameters ≃ₜ GlobalIsometry := by
  refine ⟨paramEquiv, ?_, ?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro p
    apply Continuous.subtype_mk
    exact action_diff.continuous.comp (coordinates_embed.continuous.prodMk continuous_const)
  · apply coordinates_embed.isInducing.continuous_iff.mpr
    have he : coordinates ∘ paramEquiv.symm =
        fun f : GlobalIsometry => recover (fun i => (f.1 (probe i) : Point)) :=
      funext param_recover
    change Continuous (coordinates ∘ paramEquiv.symm)
    rw [he]
    exact recover_diff.continuous.comp (continuous_pi fun i =>
      continuous_subtype_val.comp ((continuous_apply (probe i)).comp continuous_subtype_val))

private theorem signature :
    ∃ L : Point ≃ₗ[ℝ] Point, ∀ p,
      metric (L p) (L p) = u p ^ 2 - v p ^ 2 - x p ^ 2 - y p ^ 2 := by
  let L : Point ≃ₗ[ℝ] Point :=
    { toFun := fun p => (u p + v p, (u p - v p) / 2, x p, y p)
      invFun := fun p => (u p / 2 + v p, u p / 2 - v p, x p, y p)
      map_add' := by intros; apply point_eq <;> simp [u, v, x, y] <;> ring
      map_smul' := by intros; apply point_eq <;> simp [u, v, x, y, smul_eq_mul] <;> ring
      left_inv := by intro p; apply point_eq <;> simp [u, v, x, y] <;> ring
      right_inv := by intro p; apply point_eq <;> simp [u, v, x, y] }
  refine ⟨L, ?_⟩
  intro p
  simp [L, metric, u, v, x, y]
  ring

private theorem orbit (p q : Event) :
    (∃ f : GlobalIsometry, f.1 p = q) ↔ u q = u p ∨ u q = -u p := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨⟨s,d,r,w,z,a,b,c⟩, rfl⟩ := classify f
    have h := congrArg (fun t : Event => u t) hf
    change (s : ℝ) * u p = u q at h
    rcases s.2 with hs | hs
    · exact Or.inl (by simpa [hs] using h.symm)
    · exact Or.inr (by simpa [hs] using h.symm)
  · intro h
    have h' : ∃ s : Sign, (s : ℝ) * u p = u q := by
      rcases h with h | h
      · exact ⟨⟨1, Or.inl rfl⟩, by simp [h]⟩
      · exact ⟨⟨-1, Or.inr rfl⟩, by simp [h]⟩
    obtain ⟨s, hs⟩ := h'
    let k : Parameters := (s, ⟨1, Or.inl rfl⟩, 1, 0, 0, x q - x p, y q - y p,
      v q - (s : ℝ) * v p)
    refine ⟨induce k, Subtype.ext ?_⟩
    change action (coordinates k) p = (q : Point)
    apply point_eq
    · exact hs
    all_goals simp [k, action, coordinates, u, v, x, y]

private theorem radical (r : Point) :
    (u r = 0 ∧ ∀ q : Point, u q = 0 → metric r q = 0) ↔
      u r = 0 ∧ x r = 0 ∧ y r = 0 := by
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu, ?_, ?_⟩
    · simpa [metric, u, v, x, y] using h (0, 0, -1, 0) rfl
    · simpa [metric, u, v, x, y] using h (0, 0, 0, -1) rfl
  · rintro ⟨hu,hx,hy⟩
    refine ⟨hu, fun q hq => ?_⟩
    simp [metric, hu, hx, hy, hq]

end OMA.P_mo_343485

open OMA.P_mo_343485 in
theorem OMA.solution : type_of% @OMA.S_mo_343485.main := by
  refine ⟨?_, ⟨probe 0, (probe 0).2⟩, signature, action_diff, recover_diff, ?_, orbit, radical⟩
  · exact isOpen_Ioo.preimage continuous_fst
  exact ⟨paramHomeomorph, fun _ _ => rfl, param_recover, action_metric⟩
