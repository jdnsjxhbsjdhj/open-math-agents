import OMAStatements.S_mo_405102

open OMA.S_mo_405102

namespace OMA.P_mo_405102

theorem quad (c0 c1 c2 x : ℝ) :
    HasDerivAt (fun y : ℝ => c0 + 2 * c1 * y + c2 * y ^ 2) (2 * c1 + 2 * c2 * x) x := by
  have h := (((hasDerivAt_id x).const_mul (2 * c1)).const_add c0).add ((hasDerivAt_pow 2 x).const_mul c2)
  refine h.congr_deriv ?_
  simp; ring

theorem second (e A0 A1 A2 B0 B1 B2 : ℝ) (he : 0 < e)
    (hN : ∀ x : ℝ, 0 ≤ A0 + 2 * A1 * x + A2 * x ^ 2)
    (hM : ∀ x : ℝ, 0 < B0 + 2 * B1 * x + B2 * x ^ 2) :
    let N : ℝ → ℝ := fun x => A0 + 2 * A1 * x + A2 * x ^ 2
    let M : ℝ → ℝ := fun x => B0 + 2 * B1 * x + B2 * x ^ 2
    let R := Real.sqrt (A0 * B0 ^ 2 + e ^ 2)
    let r1 := 2 * A1 * B0 ^ 2 + 4 * A0 * B0 * B1
    let r2 := 2 * A2 * B0 ^ 2 + 16 * A1 * B1 * B0 + 8 * A0 * B1 ^ 2 + 4 * A0 * B0 * B2
    deriv (deriv fun x => Real.sqrt (N x * M x ^ 2 + e ^ 2)
      - e * Real.log (Real.sqrt (N x * M x ^ 2 + e ^ 2) + e) + e * Real.log (M x)) 0
      = r2 / (2 * (R + e)) - r1 ^ 2 / (4 * R * (R + e) ^ 2)
        + e * (2 * B2 * B0 - (2 * B1) ^ 2) / B0 ^ 2 := by
  intro N M R r1 r2
  set N' : ℝ → ℝ := fun x => 2 * A1 + 2 * A2 * x with hN'
  set M' : ℝ → ℝ := fun x => 2 * B1 + 2 * B2 * x with hM'
  set P : ℝ → ℝ := fun x => N x * M x ^ 2 with hP
  set P' : ℝ → ℝ := fun x => N' x * M x ^ 2 + N x * (2 * M x * M' x) with hP'
  have dN : ∀ x, HasDerivAt N (N' x) x := fun x => quad A0 A1 A2 x
  have dM : ∀ x, HasDerivAt M (M' x) x := fun x => quad B0 B1 B2 x
  have dM2 : ∀ x, HasDerivAt (fun y => M y ^ 2) (2 * M x * M' x) x := fun x => by
    have h := (dM x).pow 2
    refine h.congr_deriv ?_
    simp
  have dP : ∀ x, HasDerivAt P (P' x) x := fun x => (dN x).mul (dM2 x)
  have pos : ∀ x, 0 < P x + e ^ 2 := fun x => by
    have : 0 ≤ P x := mul_nonneg (hN x) (sq_nonneg _)
    positivity
  set S : ℝ → ℝ := fun x => Real.sqrt (P x + e ^ 2) with hS
  have Spos : ∀ x, 0 < S x := fun x => Real.sqrt_pos.2 (pos x)
  have dS : ∀ x, HasDerivAt S (P' x / (2 * S x)) x := fun x =>
    ((dP x).add_const (e ^ 2)).sqrt (pos x).ne'
  have dF : ∀ x, HasDerivAt (fun y => S y - e * Real.log (S y + e) + e * Real.log (M y))
      (P' x / (2 * (S x + e)) + e * (M' x / M x)) x := fun x => by
    have h1 : S x + e ≠ 0 := by have := Spos x; positivity
    have h := ((dS x).sub ((((dS x).add_const e).log h1).const_mul e)).add
      (((dM x).log (hM x).ne').const_mul e)
    refine h.congr_deriv ?_
    have := (Spos x).ne'
    field_simp
    ring
  have e1 : (deriv fun x => Real.sqrt (N x * M x ^ 2 + e ^ 2)
      - e * Real.log (Real.sqrt (N x * M x ^ 2 + e ^ 2) + e) + e * Real.log (M x))
      = fun x => P' x / (2 * (S x + e)) + e * (M' x / M x) := by
    funext x
    exact (dF x).deriv
  rw [e1]
  have dN' : HasDerivAt N' (2 * A2) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * A2)).const_add (2 * A1)
    refine h.congr_deriv ?_
    simp
  have dM' : HasDerivAt M' (2 * B2) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * B2)).const_add (2 * B1)
    refine h.congr_deriv ?_
    simp
  have dP' : HasDerivAt P' r2 0 := by
    have h := (dN'.mul (dM2 0)).add ((dN 0).mul (((dM 0).const_mul 2).mul dM'))
    refine h.congr_deriv ?_
    simp only [N, M, N', M', r2, Pi.mul_apply]
    ring
  have hR : S 0 = R := by simp [S, P, N, M, R]
  have hRpos : 0 < R := hR ▸ Spos 0
  have hB0 : 0 < B0 := by simpa using hM 0
  have h1 : 2 * (S 0 + e) ≠ 0 := by have := Spos 0; positivity
  have h := (dP'.div (((dS 0).add_const e).const_mul 2) h1).add
    ((dM'.div (dM 0) (hM 0).ne').const_mul e)
  refine (h.deriv).trans ?_
  have hP'0 : P' 0 = r1 := by
    simp only [P', N, M, N', M', r1]; ring
  have hM0 : M 0 = B0 := by simp [M]
  have hM'0 : M' 0 = 2 * B1 := by simp [M']
  rw [hR, hP'0, hM0, hM'0]
  have := hRpos.ne'
  have : R + e ≠ 0 := by positivity
  have := hB0.ne'
  field_simp
  ring

theorem nsq (a u : ℂ) (x : ℝ) : Complex.normSq (a + x * u) =
    Complex.normSq a + 2 * (a.re * u.re + a.im * u.im) * x + Complex.normSq u * x ^ 2 := by
  simp [Complex.normSq_apply]; ring

set_option maxHeartbeats 2000000 in
theorem pos (e : ℝ) (he : 0 < e) (a t u v : ℂ) (h : u ≠ 0 ∨ v ≠ 0) : 0 < Levi e a t u v := by
  have key : ∀ u v : ℂ, (fun x : ℝ => K e (a + x * u) (t + x * v)) = fun x =>
      Real.sqrt ((Complex.normSq a + 2 * (a.re * u.re + a.im * u.im) * x + Complex.normSq u * x ^ 2)
        * ((1 + Complex.normSq t) + 2 * (t.re * v.re + t.im * v.im) * x + Complex.normSq v * x ^ 2) ^ 2 + e ^ 2)
      - e * Real.log (Real.sqrt ((Complex.normSq a + 2 * (a.re * u.re + a.im * u.im) * x + Complex.normSq u * x ^ 2)
        * ((1 + Complex.normSq t) + 2 * (t.re * v.re + t.im * v.im) * x + Complex.normSq v * x ^ 2) ^ 2 + e ^ 2) + e)
      + e * Real.log ((1 + Complex.normSq t) + 2 * (t.re * v.re + t.im * v.im) * x + Complex.normSq v * x ^ 2) := by
    intro u v
    funext x
    have m : 1 + Complex.normSq (t + x * v) =
        (1 + Complex.normSq t) + 2 * (t.re * v.re + t.im * v.im) * x + Complex.normSq v * x ^ 2 := by
      rw [nsq]; ring
    simp only [K, m, nsq a u x]
  have hN : ∀ u : ℂ, ∀ x : ℝ,
      0 ≤ Complex.normSq a + 2 * (a.re * u.re + a.im * u.im) * x + Complex.normSq u * x ^ 2 := by
    intro u x; rw [← nsq]; exact Complex.normSq_nonneg _
  have hM : ∀ v : ℂ, ∀ x : ℝ,
      0 < (1 + Complex.normSq t) + 2 * (t.re * v.re + t.im * v.im) * x + Complex.normSq v * x ^ 2 := by
    intro v x
    have := Complex.normSq_nonneg (t + x * v)
    rw [nsq] at this
    linarith
  unfold Levi
  rw [key u v, key (Complex.I * u) (Complex.I * v),
    second e _ _ _ _ _ _ he (hN u) (hM v), second e _ _ _ _ _ _ he (hN _) (hM _)]
  have nI : ∀ z : ℂ, Complex.normSq (Complex.I * z) = Complex.normSq z := fun z => by simp
  have rI : ∀ z : ℂ, (Complex.I * z).re = -z.im := fun z => by simp
  have iI : ∀ z : ℂ, (Complex.I * z).im = z.re := fun z => by simp
  simp only [nI, rI, iI]
  set N := Complex.normSq a with hNN
  set M := 1 + Complex.normSq t with hMM
  set A2 := Complex.normSq u with hA2
  set B2 := Complex.normSq v with hB2
  set A1 := a.re * u.re + a.im * u.im with hA1
  set A1' := a.re * -u.im + a.im * u.re with hA1'
  set B1 := t.re * v.re + t.im * v.im with hB1
  set B1' := t.re * -v.im + t.im * v.re with hB1'
  have qA : A1 ^ 2 + A1' ^ 2 = N * A2 := by
    simp only [hA1, hA1', hNN, hA2, Complex.normSq_apply]; ring
  have qB : B1 ^ 2 + B1' ^ 2 = (M - 1) * B2 := by
    simp only [hB1, hB1', hMM, hB2, Complex.normSq_apply]; ring
  have N0 : 0 ≤ N := Complex.normSq_nonneg _
  have M0 : 0 < M := by have := Complex.normSq_nonneg t; positivity
  have A20 : 0 ≤ A2 := Complex.normSq_nonneg _
  have B20 : 0 ≤ B2 := Complex.normSq_nonneg _
  set R := Real.sqrt (N * M ^ 2 + e ^ 2) with hR
  have R2 : R ^ 2 = N * M ^ 2 + e ^ 2 := Real.sq_sqrt (by positivity)
  have R0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  set p := 2 * A1 * M ^ 2 + 4 * N * M * B1 with hp
  set p' := 2 * A1' * M ^ 2 + 4 * N * M * B1' with hp'
  set q := 2 * A2 * M ^ 2 + 16 * A1 * B1 * M + 8 * N * B1 ^ 2 + 4 * N * M * B2 with hq
  set q' := 2 * A2 * M ^ 2 + 16 * A1' * B1' * M + 8 * N * B1' ^ 2 + 4 * N * M * B2 with hq'
  have ident : N * M ^ 2 * (q + q') - (p ^ 2 + p' ^ 2) = 8 * N ^ 2 * M ^ 2 * B2 := by
    simp only [hp, hp', hq, hq']
    linear_combination (-4 * M ^ 4) * qA + (-8 * N ^ 2 * M ^ 2) * qB
  have qpos : 0 ≤ q + q' := by
    rcases N0.lt_or_eq with hn | hn
    · have h1 : 0 ≤ N * M ^ 2 * (q + q') := by
        have : 0 ≤ 8 * N ^ 2 * M ^ 2 * B2 := by positivity
        nlinarith [sq_nonneg p, sq_nonneg p']
      exact nonneg_of_mul_nonneg_right h1 (by positivity)
    · have z : A1 ^ 2 + A1' ^ 2 = 0 := by rw [qA, ← hn, zero_mul]
      have z1 : A1 = 0 := by nlinarith [sq_nonneg A1, sq_nonneg A1']
      have z2 : A1' = 0 := by nlinarith [sq_nonneg A1, sq_nonneg A1']
      simp only [hq, hq', z1, z2, ← hn]
      have : 0 ≤ A2 * M ^ 2 := by positivity
      linarith
  have Re : 0 < R + e := by positivity
  have split : q / (2 * (R + e)) - p ^ 2 / (4 * R * (R + e) ^ 2) + e * (2 * B2 * M - (2 * B1) ^ 2) / M ^ 2
      + (q' / (2 * (R + e)) - p' ^ 2 / (4 * R * (R + e) ^ 2) + e * (2 * B2 * M - (2 * B1') ^ 2) / M ^ 2)
      = (2 * R * (R + e) * (q + q') - (p ^ 2 + p' ^ 2)) / (4 * R * (R + e) ^ 2) + 4 * e * B2 / M ^ 2 := by
    have c : e * (2 * B2 * M - (2 * B1) ^ 2) / M ^ 2 + e * (2 * B2 * M - (2 * B1') ^ 2) / M ^ 2
        = 4 * e * B2 / M ^ 2 := by
      rw [← add_div]; congr 1
      linear_combination (-4 * e) * qB
    rw [← c]
    have := R0.ne'
    have := Re.ne'
    field_simp
    ring
  rw [split]
  have big : N * M ^ 2 ≤ 2 * R * (R + e) := by nlinarith [mul_pos R0 he]
  have num : 0 ≤ 2 * R * (R + e) * (q + q') - (p ^ 2 + p' ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right big qpos
    have : 0 ≤ 8 * N ^ 2 * M ^ 2 * B2 := by positivity
    linarith
  rcases B20.lt_or_eq with hb | hb
  · have h1 : 0 < 4 * e * B2 / M ^ 2 := by positivity
    have h2 : 0 ≤ (2 * R * (R + e) * (q + q') - (p ^ 2 + p' ^ 2)) / (4 * R * (R + e) ^ 2) :=
      div_nonneg num (by positivity)
    linarith
  · have hv : v = 0 := Complex.normSq_eq_zero.1 hb.symm
    have hu : u ≠ 0 := h.resolve_right (fun h => h hv)
    have A2p : 0 < A2 := Complex.normSq_pos.2 hu
    have qs : 0 < q + q' := by
      have z1 : B1 = 0 := by simp [hB1, hv]
      have z2 : B1' = 0 := by simp [hB1', hv]
      have : 0 < A2 * M ^ 2 := by positivity
      simp only [hq, hq', z1, z2, ← hb]
      linarith
    have num' : 0 < 2 * R * (R + e) * (q + q') - (p ^ 2 + p' ^ 2) := by
      have big' : N * M ^ 2 < 2 * R * (R + e) := by nlinarith [mul_pos R0 he, mul_pos R0 R0]
      have h1 := mul_lt_mul_of_pos_right big' qs
      have : 0 ≤ 8 * N ^ 2 * M ^ 2 * B2 := by positivity
      linarith
    have h2 : 0 < (2 * R * (R + e) * (q + q') - (p ^ 2 + p' ^ 2)) / (4 * R * (R + e) ^ 2) :=
      div_pos num' (by positivity)
    rw [← hb]
    simpa using h2

theorem K0 (a t : ℂ) : K 0 a t = ‖a‖ * (1 + Complex.normSq t) := by
  have h : 0 ≤ 1 + Complex.normSq t := by have := Complex.normSq_nonneg t; positivity
  have e : Complex.normSq a * (1 + Complex.normSq t) ^ 2 = (‖a‖ * (1 + Complex.normSq t)) ^ 2 := by
    rw [mul_pow, Complex.sq_norm]
  simp only [K, zero_mul, sub_zero, add_zero]
  rw [zero_pow two_ne_zero, add_zero, e, Real.sqrt_sq (mul_nonneg (norm_nonneg _) h)]

theorem unbounded (C : ℝ) : ∃ a : ℂ, a ≠ 0 ∧ C < Levi 0 a 0 1 0 := by
  set r : ℝ := 1 / (|C| + 1) with hr
  have r0 : 0 < r := by positivity
  refine ⟨r, by exact_mod_cast r0.ne', ?_⟩
  have f1 : (fun x : ℝ => K 0 ((r : ℂ) + x * 1) (0 + x * 0)) = fun x => |r + x| := by
    funext x
    rw [K0]
    have : ((r : ℂ) + x * 1) = ((r + x : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real]
    simp
  have f2 : (fun x : ℝ => K 0 ((r : ℂ) + x * (Complex.I * 1)) (0 + x * (Complex.I * 0)))
      = fun x => Real.sqrt (r ^ 2 + x ^ 2) := by
    funext x
    rw [K0, Complex.norm_def]
    have : Complex.normSq ((r : ℂ) + x * (Complex.I * 1)) = r ^ 2 + x ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [this]
    simp
  have d1 : deriv (deriv fun x : ℝ => |r + x|) 0 = 0 := by
    have ev : (deriv fun x : ℝ => |r + x|) =ᶠ[nhds 0] fun _ => 1 := by
      have hs : Set.Ioi (-r) ∈ nhds (0 : ℝ) := Ioi_mem_nhds (by linarith)
      filter_upwards [hs] with x hx
      have e : (fun y : ℝ => |r + y|) =ᶠ[nhds x] fun y => r + y := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        have : -r < y := hy
        exact abs_of_pos (by linarith)
      rw [e.deriv_eq]
      simp
    rw [ev.deriv_eq]
    simp
  have d2 : deriv (deriv fun x : ℝ => Real.sqrt (r ^ 2 + x ^ 2)) 0 = 1 / r := by
    have pos : ∀ x : ℝ, 0 < r ^ 2 + x ^ 2 := fun x => by positivity
    have dq : ∀ x : ℝ, HasDerivAt (fun y => r ^ 2 + y ^ 2) (2 * x) x := fun x => by
      have h := (hasDerivAt_pow 2 x).const_add (r ^ 2)
      refine h.congr_deriv ?_
      simp
    have e1 : (deriv fun x : ℝ => Real.sqrt (r ^ 2 + x ^ 2)) = fun x => x / Real.sqrt (r ^ 2 + x ^ 2) := by
      funext x
      have h := (dq x).sqrt (pos x).ne'
      rw [h.deriv]
      have : Real.sqrt (r ^ 2 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 (pos x)).ne'
      field_simp
    rw [e1]
    have h := (hasDerivAt_id (0 : ℝ)).div ((dq 0).sqrt (pos 0).ne') (Real.sqrt_pos.2 (pos 0)).ne'
    refine (h.deriv).trans ?_
    have : Real.sqrt (r ^ 2 + 0 ^ 2) = r := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq r0.le]
    rw [this]
    simp only [id_eq]
    field_simp
    ring
  unfold Levi
  rw [f1, f2, d1, d2, zero_add, hr, one_div_one_div]
  have := le_abs_self C
  linarith

end OMA.P_mo_405102

theorem OMA.solution : type_of% @OMA.S_mo_405102.main := by
  refine ⟨OMA.P_mo_405102.K0, ?_, OMA.P_mo_405102.unbounded, fun e he a t u v h =>
    OMA.P_mo_405102.pos e he a t u v h⟩
  intro t v
  have f : ∀ w : ℂ, (fun x : ℝ => K 0 (0 + x * 0) (t + x * w)) = fun _ => 0 := by
    intro w
    funext x
    rw [OMA.P_mo_405102.K0]
    simp
  unfold Levi
  rw [mul_zero, f v, f (Complex.I * v)]
  simp
