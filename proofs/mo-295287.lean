import OMAStatements.S_mo_295287

namespace MO295287
open MeasureTheory Filter Topology OMA.S_mo_295287

/-! ### Base: lacunary data (`e` is a size parameter) -/
noncomputable def Q (e k : ℕ) : ℕ := 2 ^ (3 ^ (k + e))
noncomputable def et (e k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + e)
noncomputable def al (e : ℕ) : ℝ := ∑' k, 1 / (Q e k : ℝ)
/-- a smooth step map with `At (x+1) = At x + 1`, constant off the zone `fract x < et` -/
noncomputable def At (e k : ℕ) (x : ℝ) : ℝ := (⌊x⌋ : ℝ) + Real.smoothTransition (Int.fract x / et e k)
noncomputable def Pk (e k : ℕ) : ℤ := ⌊(Q e k : ℝ) * al e⌋
noncomputable def vk (e k : ℕ) : ℝ := Int.fract ((Q e k : ℝ) * al e)
noncomputable def Dk (e k : ℕ) (x : ℝ) : ℝ := At e k ((Q e k : ℝ) * x + vk e k) - At e k ((Q e k : ℝ) * x)
noncomputable def ps (e : ℕ) (x : ℝ) : ℝ := ∑' k, Dk e k x

/-! ### Fibre: exponents and kick -/
noncomputable def tauF (S W : ℝ) : ℝ := 1 / 10 - 3 / 10 * (S + W)
noncomputable def A1 (S W v : ℝ) : ℝ := v + tauF S W
noncomputable def A2 (S W v : ℝ) : ℝ := -v + tauF S W
noncomputable def Ph (S W v : ℝ) : ℝ := tauF S W + 1 / 20 + (7 / 10 - v) ^ 2 + 1000000 * (W - S) ^ 2

def KickOK (k : ℝ → ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ (∀ a b t, 0 ≤ k a b t ∧ k a b t ≤ 1 / 100 * Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2)) ∧
  ∀ a b t, 0 < a ^ 2 + b ^ 2 + t ^ 2 → a ^ 2 + b ^ 2 + t ^ 2 ≤ 4 →
    c * Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2) / (1 + |Real.log (Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2))|) ≤ k a b t

noncomputable def u1 (k : ℝ → ℝ → ℝ → ℝ) (δ S W v x y t : ℝ) : ℝ := Real.exp (δ * A1 S W v) * x + δ * k x y t
noncomputable def u2 (k : ℝ → ℝ → ℝ → ℝ) (δ S W v x y t : ℝ) : ℝ := Real.exp (δ * A2 S W v) * y + δ * k x y t
noncomputable def Mf (k : ℝ → ℝ → ℝ → ℝ) (δ S W v x y t : ℝ) : ℝ :=
  S + W + (u1 k δ S W v x y t) ^ 2 + (u2 k δ S W v x y t) ^ 2 + Real.exp (δ * Ph S W v) * t

/-- An interior orbit in reduced real coordinates. -/
structure Orb (k : ℝ → ℝ → ℝ → ℝ) (δ : ℝ) (S W v x y t : ℕ → ℝ) : Prop where
  hS : ∀ j, 0 ≤ S j
  hW : ∀ j, 0 ≤ W j
  ht : ∀ j, 0 < t j
  hsum : ∀ j, S j + W j + x j ^ 2 + y j ^ 2 + t j = 1
  hv : ∀ j, v j ^ 2 ≤ W j
  hM : ∀ j, 0 < Mf k δ (S j) (W j) (v j) (x j) (y j) (t j)
  rS : ∀ j, S (j + 1) = S j / Mf k δ (S j) (W j) (v j) (x j) (y j) (t j)
  rW : ∀ j, W (j + 1) = W j / Mf k δ (S j) (W j) (v j) (x j) (y j) (t j)
  rx : ∀ j, x (j + 1) = u1 k δ (S j) (W j) (v j) (x j) (y j) (t j) / Real.sqrt (Mf k δ (S j) (W j) (v j) (x j) (y j) (t j))
  ry : ∀ j, y (j + 1) = u2 k δ (S j) (W j) (v j) (x j) (y j) (t j) / Real.sqrt (Mf k δ (S j) (W j) (v j) (x j) (y j) (t j))
  rt : ∀ j, t (j + 1) = Real.exp (δ * Ph (S j) (W j) (v j)) * t j / Mf k δ (S j) (W j) (v j) (x j) (y j) (t j)

/-! ### The maps on `E 6` -/
noncomputable def SS (y : E 6) : ℝ := y 0 ^ 2 + y 1 ^ 2
noncomputable def WW (y : E 6) : ℝ := y 2 ^ 2 + y 3 ^ 2
noncomputable def TT (y : E 6) : ℝ := 1 - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2)
noncomputable def U1 (k : ℝ → ℝ → ℝ → ℝ) (δ : ℝ) (y : E 6) : ℝ := u1 k δ (SS y) (WW y) (y 2) (y 4) (y 5) (TT y)
noncomputable def U2 (k : ℝ → ℝ → ℝ → ℝ) (δ : ℝ) (y : E 6) : ℝ := u2 k δ (SS y) (WW y) (y 2) (y 4) (y 5) (TT y)
noncomputable def MM (k : ℝ → ℝ → ℝ → ℝ) (δ : ℝ) (y : E 6) : ℝ := Mf k δ (SS y) (WW y) (y 2) (y 4) (y 5) (TT y)
noncomputable def Hf (k : ℝ → ℝ → ℝ → ℝ) (δ : ℝ) (y : E 6) : E 6 :=
  (Real.sqrt (MM k δ y))⁻¹ • !₂[y 0, y 1, y 2, y 3, U1 k δ y, U2 k δ y]
noncomputable def Rt (a : ℝ) (g : ℝ → ℝ → ℝ) (y : E 6) : E 6 :=
  !₂[Real.cos (2 * Real.pi * a) * y 0 - Real.sin (2 * Real.pi * a) * y 1,
     Real.sin (2 * Real.pi * a) * y 0 + Real.cos (2 * Real.pi * a) * y 1,
     Real.cos (2 * Real.pi * g (y 0) (y 1)) * y 2 - Real.sin (2 * Real.pi * g (y 0) (y 1)) * y 3,
     Real.sin (2 * Real.pi * g (y 0) (y 1)) * y 2 + Real.cos (2 * Real.pi * g (y 0) (y 1)) * y 3,
     y 4, y 5]
noncomputable def ff (k : ℝ → ℝ → ℝ → ℝ) (δ a : ℝ) (g : ℝ → ℝ → ℝ) (y : E 6) : E 6 := Rt a g (Hf k δ y)


theorem A1_et_pos (e k : ℕ) : 0 < et e k := by unfold et; positivity
theorem A1_et_le (e k : ℕ) : et e k ≤ 1 := by
  unfold et; exact pow_le_one₀ (by norm_num) (by norm_num)

theorem At_add_int (e k : ℕ) (x : ℝ) (n : ℤ) : At e k (x + n) = At e k x + n := by
  unfold At
  rw [Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast
  ring

theorem At_mono (e k : ℕ) : Monotone (At e k) := by
  intro x y hxy
  have he := A1_et_pos e k
  have hf : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
  unfold At
  rcases hf.eq_or_lt with h | h
  · have h1 : Int.fract x ≤ Int.fract y := by
      unfold Int.fract; rw [h]; linarith
    have h2 := Real.smoothTransition.monotone (div_le_div_of_nonneg_right h1 he.le)
    rw [h]; linarith
  · have h1 : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast h
    have h2 := Real.smoothTransition.le_one (Int.fract x / et e k)
    have h3 := Real.smoothTransition.nonneg (Int.fract y / et e k)
    linarith

theorem At_off (e k : ℕ) (x : ℝ) (h : et e k ≤ Int.fract x) : At e k x = (⌊x⌋ : ℝ) + 1 := by
  unfold At
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (A1_et_pos e k)).2 h)]

theorem A1_loc (e k : ℕ) (m : ℤ) (x : ℝ) (h1 : (m : ℝ) - 1 < x) (h2 : x < m + 1) :
    At e k x = m + Real.smoothTransition ((x - m) / et e k)
      + (Real.smoothTransition ((x - m + 1) / et e k) - 1) := by
  have he := A1_et_pos e k
  have he1 := A1_et_le e k
  unfold At Int.fract
  rcases lt_or_ge x m with h | h
  · have hf : ⌊x⌋ = m - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hf, Real.smoothTransition.zero_of_nonpos (x := (x - m) / et e k)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)]
    push_cast
    rw [show x - ((m : ℝ) - 1) = x - m + 1 by ring]
    ring
  · have hf : ⌊x⌋ = m := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [hf, Real.smoothTransition.one_of_one_le (x := (x - m + 1) / et e k)
      ((one_le_div he).2 (by linarith))]
    ring

theorem A1_bdd (f : ℝ → ℝ) (hf : Continuous (deriv f)) (a b : ℝ)
    (h0 : ∀ x < 0, f x = a) (h1 : ∀ x > 1, f x = b) :
    ∃ M : ℝ, 0 < M ∧ (∀ x, |deriv f x| ≤ M) ∧ (∀ x < 0, deriv f x = 0) ∧ (∀ x > 1, deriv f x = 0) := by
  have g0 : ∀ x < 0, deriv f x = 0 := by
    intro x hx
    have : f =ᶠ[𝓝 x] fun _ => a := by
      filter_upwards [Iio_mem_nhds hx] with y hy using h0 y hy
    rw [this.deriv_eq]; simp
  have g1 : ∀ x > 1, deriv f x = 0 := by
    intro x hx
    have : f =ᶠ[𝓝 x] fun _ => b := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using h1 y hy
    rw [this.deriv_eq]; simp
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|M| + 1, by positivity, ?_, g0, g1⟩
  intro x
  by_cases hx : x < 0
  · rw [g0 x hx, abs_zero]; positivity
  by_cases hx1 : x > 1
  · rw [g1 x hx1, abs_zero]; positivity
  have := hM x ⟨not_lt.1 hx, not_lt.1 hx1⟩
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self M]

theorem A1_derivs : ∃ L : ℝ, 0 < L ∧ ∀ e k : ℕ, ∃ f' f'' : ℝ → ℝ,
    (∀ x, HasDerivAt (At e k) (f' x) x) ∧ (∀ x, HasDerivAt f' (f'' x) x) ∧
    (∀ x, |f' x| ≤ L / et e k) ∧ (∀ x, |f'' x| ≤ L / et e k ^ 2) := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨hd0, hs1⟩ := contDiff_infty_iff_deriv.1 hs
  obtain ⟨hd1, hs2⟩ := contDiff_infty_iff_deriv.1 hs1
  obtain ⟨M1, hM1, hb1, hz0, hz1⟩ := A1_bdd Real.smoothTransition hs1.continuous 0 1
    (fun x hx => Real.smoothTransition.zero_of_nonpos hx.le)
    (fun x hx => Real.smoothTransition.one_of_one_le hx.le)
  obtain ⟨M2, hM2, hb2, -, -⟩ := A1_bdd (deriv Real.smoothTransition) hs2.continuous 0 0 hz0 hz1
  refine ⟨2 * M1 + 2 * M2, by positivity, ?_⟩
  intro e k
  have he := A1_et_pos e k
  set t := et e k with ht
  have hlin : ∀ (c : ℝ) (x : ℝ), HasDerivAt (fun y : ℝ => (y + c) / t) (1 / t) x := by
    intro c x
    exact ((hasDerivAt_id x).add_const c).div_const t
  have hF : ∀ (m : ℤ) (x : ℝ), HasDerivAt (fun y : ℝ => (m : ℝ) + Real.smoothTransition ((y - m) / t)
      + (Real.smoothTransition ((y - m + 1) / t) - 1))
      (deriv Real.smoothTransition ((x - m) / t) * (1 / t)
        + deriv Real.smoothTransition ((x - m + 1) / t) * (1 / t)) x := by
    intro m x
    have a1 : HasDerivAt (fun y : ℝ => Real.smoothTransition ((y - m) / t))
        (deriv Real.smoothTransition ((x - m) / t) * (1 / t)) x := by
      have := hlin (-m) x
      simp only [← sub_eq_add_neg] at this
      exact HasDerivAt.comp x (hd0 _).hasDerivAt this
    have a2 : HasDerivAt (fun y : ℝ => Real.smoothTransition ((y - m + 1) / t))
        (deriv Real.smoothTransition ((x - m + 1) / t) * (1 / t)) x := by
      have := hlin (-m + 1) x
      simp only [← add_assoc, ← sub_eq_add_neg] at this
      exact HasDerivAt.comp x (hd0 _).hasDerivAt this
    exact (a1.const_add _).add (a2.sub_const _)
  have hG : ∀ (m : ℤ) (x : ℝ), HasDerivAt (fun y : ℝ => deriv Real.smoothTransition ((y - m) / t) * (1 / t)
        + deriv Real.smoothTransition ((y - m + 1) / t) * (1 / t))
      (deriv (deriv Real.smoothTransition) ((x - m) / t) * (1 / t) * (1 / t)
        + deriv (deriv Real.smoothTransition) ((x - m + 1) / t) * (1 / t) * (1 / t)) x := by
    intro m x
    have a1 : HasDerivAt (fun y : ℝ => deriv Real.smoothTransition ((y - m) / t))
        (deriv (deriv Real.smoothTransition) ((x - m) / t) * (1 / t)) x := by
      have := hlin (-m) x
      simp only [← sub_eq_add_neg] at this
      exact HasDerivAt.comp x (hd1 _).hasDerivAt this
    have a2 : HasDerivAt (fun y : ℝ => deriv Real.smoothTransition ((y - m + 1) / t))
        (deriv (deriv Real.smoothTransition) ((x - m + 1) / t) * (1 / t)) x := by
      have := hlin (-m + 1) x
      simp only [← add_assoc, ← sub_eq_add_neg] at this
      exact HasDerivAt.comp x (hd1 _).hasDerivAt this
    exact (a1.mul_const _).add (a2.mul_const _)
  have hA : ∀ (m : ℤ) (x : ℝ), (m : ℝ) - 1 < x → x < m + 1 → HasDerivAt (At e k)
      (deriv Real.smoothTransition ((x - m) / t) * (1 / t)
        + deriv Real.smoothTransition ((x - m + 1) / t) * (1 / t)) x := by
    intro m x h1 h2
    refine (hF m x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy using A1_loc e k m y hy.1 hy.2
  have hB : ∀ x : ℝ, HasDerivAt (deriv (At e k))
      (deriv (deriv Real.smoothTransition) ((x - ⌊x⌋) / t) * (1 / t) * (1 / t)
        + deriv (deriv Real.smoothTransition) ((x - ⌊x⌋ + 1) / t) * (1 / t) * (1 / t)) x := by
    intro x
    refine (hG ⌊x⌋ x).congr_of_eventuallyEq ?_
    have h1 : (⌊x⌋ : ℝ) - 1 < x := by linarith [Int.floor_le x]
    have h2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy using (hA ⌊x⌋ y hy.1 hy.2).deriv
  have hC : ∀ x : ℝ, HasDerivAt (At e k)
      (deriv Real.smoothTransition ((x - ⌊x⌋) / t) * (1 / t)
        + deriv Real.smoothTransition ((x - ⌊x⌋ + 1) / t) * (1 / t)) x := fun x =>
    hA ⌊x⌋ x (by linarith [Int.floor_le x]) (Int.lt_floor_add_one x)
  refine ⟨deriv (At e k), deriv (deriv (At e k)), fun x => (hC x).differentiableAt.hasDerivAt,
    fun x => (hB x).differentiableAt.hasDerivAt, ?_, ?_⟩
  · intro x
    rw [(hC x).deriv, ← add_mul, abs_mul, abs_of_pos (one_div_pos.2 he), ← div_eq_mul_one_div]
    refine div_le_div_of_nonneg_right ?_ he.le
    refine (abs_add_le _ _).trans ?_
    linarith [hb1 ((x - ⌊x⌋) / t), hb1 ((x - ⌊x⌋ + 1) / t)]
  · intro x
    rw [(hB x).deriv, mul_assoc, mul_assoc, ← add_mul, abs_mul,
      abs_of_pos (mul_pos (one_div_pos.2 he) (one_div_pos.2 he)),
      show 1 / t * (1 / t) = 1 / t ^ 2 by rw [one_div_mul_one_div, sq], ← div_eq_mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (abs_add_le _ _).trans ?_
    linarith [hb2 ((x - ⌊x⌋) / t), hb2 ((x - ⌊x⌋ + 1) / t)]

theorem A1_mvt (f f' : ℝ → ℝ) (C : ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |f' x| ≤ C)
    (x y : ℝ) : |f x - f y| ≤ C * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := C)
    (s := Set.univ) (x := y) (y := x) (fun z _ => (hf z).hasDerivWithinAt) (fun z _ => hb z)
    convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa [Real.norm_eq_abs] using this

/-- a uniform Lipschitz constant for the steps -/
theorem At_lip : ∃ L : ℝ, 0 < L ∧ ∀ (e k : ℕ) (x y : ℝ), |At e k x - At e k y| ≤ L / et e k * |x - y| := by
  obtain ⟨L, hL, h⟩ := A1_derivs
  refine ⟨L, hL, fun e k x y => ?_⟩
  obtain ⟨f', f'', h1, -, h3, -⟩ := h e k
  exact A1_mvt _ f' _ h1 h3 x y

theorem A1_Q_two (e k : ℕ) : (2 : ℝ) ≤ Q e k := by
  have : 2 ≤ Q e k := by
    unfold Q
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (3 ^ (k + e)) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by norm_num))
  exact_mod_cast this

theorem A1_Q_succ (e k : ℕ) : (Q e (k + 1) : ℝ) = (Q e k : ℝ) ^ 3 := by
  have : Q e (k + 1) = Q e k ^ 3 := by
    unfold Q
    rw [← pow_mul]
    congr 1
    rw [show k + 1 + e = (k + e) + 1 by ring, pow_succ]
  exact_mod_cast this

theorem A1_Q_dvd (e : ℕ) {j k : ℕ} (h : j ≤ k) : Q e j ∣ Q e k := by
  unfold Q
  exact pow_dvd_pow _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem A1_Q_four (e k i : ℕ) : (4 : ℝ) ^ i * Q e k ≤ Q e (i + k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i + 1 + k = (i + k) + 1 by ring, A1_Q_succ, pow_succ]
    have h2 := A1_Q_two e (i + k)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Q e (i + k)) (by nlinarith : (0 : ℝ) ≤ (Q e (i + k) : ℝ) ^ 2 - 4)]

theorem A1_inv_le (e k i : ℕ) : 1 / (Q e (i + k) : ℝ) ≤ (1 / 4 : ℝ) ^ i * (1 / Q e k) := by
  have h2 := A1_Q_two e k
  rw [one_div_pow, one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity) (A1_Q_four e k i)

theorem A1_sum (e k : ℕ) : Summable (fun i => 1 / (Q e (i + k) : ℝ)) :=
  Summable.of_nonneg_of_le (fun i => by positivity) (A1_inv_le e k)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)

theorem A1_tail_upper (e k : ℕ) : ∑' i, 1 / (Q e (i + k) : ℝ) ≤ 4 / 3 * (1 / Q e k) := by
  refine ((A1_sum e k).tsum_le_tsum (A1_inv_le e k)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)).trans ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem A1_tail_lower (e k : ℕ) : 1 / (Q e k : ℝ) ≤ ∑' i, 1 / (Q e (i + k) : ℝ) := by
  have := (A1_sum e k).le_tsum 0 (fun i _ => by positivity)
  simpa using this

theorem A1_vk_eq (e k : ℕ) : vk e k = (Q e k : ℝ) * ∑' i, 1 / (Q e (i + (k + 1)) : ℝ) := by
  have h2 := A1_Q_two e k
  have hs : Summable (fun i => 1 / (Q e i : ℝ)) := by simpa using A1_sum e 0
  have hsplit := hs.sum_add_tsum_nat_add (k + 1)
  have hint : (Q e k : ℝ) * ∑ j ∈ Finset.range (k + 1), 1 / (Q e j : ℝ)
      = ((∑ j ∈ Finset.range (k + 1), Q e k / Q e j : ℕ) : ℤ) := by
    rw [Int.cast_natCast, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    have h0 : (Q e j : ℝ) ≠ 0 := by have := A1_Q_two e j; positivity
    rw [Nat.cast_div (A1_Q_dvd e hj') h0]
    ring
  unfold vk al
  rw [← hsplit, mul_add, hint, Int.fract_intCast_add, Int.fract_eq_self]
  constructor
  · positivity
  · have h3 := A1_tail_upper e (k + 1)
    have h4 : (Q e k : ℝ) * (4 / 3 * (1 / Q e (k + 1))) < 1 := by
      rw [A1_Q_succ, show (Q e k : ℝ) * (4 / 3 * (1 / (Q e k : ℝ) ^ 3)) = 4 / 3 / (Q e k : ℝ) ^ 2 by
        field_simp, div_lt_one (by positivity)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_lt h4

theorem vk_eq (e k : ℕ) : (Q e k : ℝ) * al e = Pk e k + vk e k := by
  unfold Pk vk
  exact (Int.floor_add_fract _).symm

theorem vk_lower (e k : ℕ) : (Q e k : ℝ) / (Q e (k + 1) : ℝ) ≤ vk e k := by
  rw [A1_vk_eq, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (A1_tail_lower e (k + 1)) (by positivity)

theorem vk_upper (e k : ℕ) : vk e k ≤ 2 * (Q e k : ℝ) / (Q e (k + 1) : ℝ) := by
  rw [A1_vk_eq]
  refine (mul_le_mul_of_nonneg_left (A1_tail_upper e (k + 1)) (by positivity)).trans ?_
  have h : (0 : ℝ) ≤ (Q e k : ℝ) * (1 / Q e (k + 1)) := by positivity
  calc (Q e k : ℝ) * (4 / 3 * (1 / Q e (k + 1))) = 4 / 3 * ((Q e k : ℝ) * (1 / Q e (k + 1))) := by ring
    _ ≤ 2 * ((Q e k : ℝ) * (1 / Q e (k + 1))) := by linarith
    _ = _ := by ring

theorem A1_vk_nonneg (e k : ℕ) : 0 ≤ vk e k := Int.fract_nonneg _

theorem A1_Qvk (e k : ℕ) : (Q e k : ℝ) * vk e k ≤ 2 / Q e k := by
  have h2 := A1_Q_two e k
  refine (mul_le_mul_of_nonneg_left (vk_upper e k) (by positivity)).trans (le_of_eq ?_)
  rw [A1_Q_succ]
  field_simp

theorem A1_key (e k : ℕ) : (Q e k : ℝ) * vk e k / et e k ^ 2 ≤ 2 * (1 / 2 : ℝ) ^ k := by
  have h2 := A1_Q_two e k
  have h3 : ∀ n : ℕ, 3 * n ≤ 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · rw [pow_succ]; omega
  have h4 : ((2 : ℝ) ^ (k + e)) ^ 3 ≤ Q e k := by
    unfold Q
    push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by linarith [h3 (k + e)])
  have hp : (0 : ℝ) < 2 ^ (k + e) := by positivity
  have h5 : et e k = 1 / 2 ^ (k + e) := by unfold et; rw [one_div_pow]
  have h6 : (2 : ℝ) ^ k ≤ 2 ^ (k + e) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc (Q e k : ℝ) * vk e k / et e k ^ 2 ≤ 2 / Q e k / et e k ^ 2 :=
        div_le_div_of_nonneg_right (A1_Qvk e k) (by positivity)
    _ = 2 * (2 ^ (k + e)) ^ 2 / Q e k := by rw [h5]; field_simp
    _ ≤ 2 * (2 ^ (k + e)) ^ 2 / (2 ^ (k + e)) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h4
    _ = 2 * (1 / 2 ^ (k + e)) := by field_simp
    _ ≤ 2 * (1 / 2 ^ k) := by
        have := one_div_le_one_div_of_le (by positivity) h6
        linarith
    _ = 2 * (1 / 2 : ℝ) ^ k := by rw [one_div_pow]

theorem A1_geo (L : ℝ) : Summable (fun k : ℕ => L * (2 * (1 / 2 : ℝ) ^ k)) :=
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_left _

theorem Dk_summable (e : ℕ) (x : ℝ) : Summable (fun k => Dk e k x) := by
  obtain ⟨L, hL, h⟩ := At_lip
  refine Summable.of_norm_bounded (A1_geo L) fun k => ?_
  have h2 := A1_Q_two e k
  have he := A1_et_pos e k
  have he1 := A1_et_le e k
  have hv := A1_vk_nonneg e k
  have h1 := h e k ((Q e k : ℝ) * x + vk e k) ((Q e k : ℝ) * x)
  rw [add_sub_cancel_left, abs_of_nonneg hv] at h1
  rw [Real.norm_eq_abs]
  unfold Dk
  refine h1.trans ?_
  have h5 : vk e k / et e k ≤ (Q e k : ℝ) * vk e k / et e k ^ 2 := by
    rw [div_le_div_iff₀ he (by positivity)]
    have : vk e k * et e k * et e k ≤ (Q e k : ℝ) * vk e k * et e k := by
      refine mul_le_mul_of_nonneg_right ?_ he.le
      nlinarith
    nlinarith
  calc L / et e k * vk e k = L * (vk e k / et e k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans (A1_key e k)) hL.le

theorem ps_contDiff (e : ℕ) : ContDiff ℝ 1 (ps e) := by
  obtain ⟨L, hL, h⟩ := A1_derivs
  choose f' f'' h1 h2 h3 h4 using h
  set D : ℕ → ℝ → ℝ := fun k x => f' e k ((Q e k : ℝ) * x + vk e k) * (Q e k : ℝ)
    - f' e k ((Q e k : ℝ) * x) * (Q e k : ℝ) with hD
  have hd : ∀ k x, HasDerivAt (Dk e k) (D k x) x := by
    intro k x
    have a0 : HasDerivAt (fun y : ℝ => (Q e k : ℝ) * y) (Q e k : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (Q e k : ℝ)
    have a1 := HasDerivAt.comp x (h1 e k ((Q e k : ℝ) * x + vk e k)) (a0.add_const (vk e k))
    have a2 := HasDerivAt.comp x (h1 e k ((Q e k : ℝ) * x)) a0
    exact a1.sub a2
  have hb : ∀ k x, ‖D k x‖ ≤ L * (2 * (1 / 2 : ℝ) ^ k) := by
    intro k x
    have hq := A1_Q_two e k
    have hv := A1_vk_nonneg e k
    have b1 := A1_mvt _ _ _ (h2 e k) (h4 e k) ((Q e k : ℝ) * x + vk e k) ((Q e k : ℝ) * x)
    rw [add_sub_cancel_left, abs_of_nonneg hv] at b1
    rw [Real.norm_eq_abs, hD]
    simp only
    rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Q e k)]
    calc _ ≤ L / et e k ^ 2 * vk e k * (Q e k : ℝ) := mul_le_mul_of_nonneg_right b1 (by positivity)
      _ = L * ((Q e k : ℝ) * vk e k / et e k ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (A1_key e k) hL.le
  have hc : ∀ k, Continuous (D k) := by
    intro k
    have : Continuous (f' e k) := continuous_iff_continuousAt.2 fun x => (h2 e k x).continuousAt
    rw [hD]
    simp only
    fun_prop
  have hp : ∀ x, HasDerivAt (ps e) (∑' k, D k x) x := by
    intro x
    exact hasDerivAt_tsum (A1_geo L) hd hb (Dk_summable e 0) x
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hp x).differentiableAt, ?_⟩
  rw [show deriv (ps e) = fun x => ∑' k, D k x from funext fun x => (hp x).deriv]
  exact continuous_tsum hc (A1_geo L) hb

theorem ps_periodic (e : ℕ) (x : ℝ) : ps e (x + 1) = ps e x := by
  unfold ps
  refine tsum_congr fun k => ?_
  unfold Dk
  have h1 : (Q e k : ℝ) * (x + 1) + vk e k = ((Q e k : ℝ) * x + vk e k) + ((Q e k : ℤ) : ℝ) := by
    push_cast; ring
  have h2 : (Q e k : ℝ) * (x + 1) = (Q e k : ℝ) * x + ((Q e k : ℤ) : ℝ) := by
    push_cast; ring
  rw [h1, h2, At_add_int, At_add_int]
  ring

theorem al_irrational (e : ℕ) : Irrational (al e) := by
  rintro ⟨r, hr⟩
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  set k := r.den with hk
  have hq := A1_Q_two e k
  have h1 := vk_eq e k
  have hrd : (r : ℝ) * k = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  have h2 : vk e k * k = (((Q e k : ℤ) * r.num - Pk e k * (k : ℤ) : ℤ) : ℝ) := by
    push_cast
    rw [← hrd]
    rw [← hr] at h1
    linear_combination (-(k : ℝ)) * h1
  have h3 : 0 < vk e k := lt_of_lt_of_le
    (div_pos (by positivity) (by have := A1_Q_two e (k + 1); positivity)) (vk_lower e k)
  have h4 : 0 < vk e k * k := mul_pos h3 hd
  have h5 : (1 : ℝ) ≤ vk e k * k := by
    rw [h2] at h4 ⊢
    exact_mod_cast h4
  have h6 := A1_Qvk e k
  have h7 : (4 : ℝ) ^ k * Q e 0 ≤ Q e k := A1_Q_four e 0 k
  have h8 : (k : ℝ) < 4 ^ k := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 4)
  have h9 := A1_Q_two e 0
  have h10 : (2 : ℝ) * k < Q e k := by nlinarith
  rw [le_div_iff₀ (by positivity)] at h6
  have h11 : (Q e k : ℝ) ≤ Q e k * (vk e k * k) := by nlinarith
  nlinarith


theorem A2_q_succ (e k : ℕ) : (Q e (k + 1) : ℝ) = (Q e k : ℝ) ^ 3 := by
  unfold Q
  push_cast
  rw [← pow_mul]
  congr 1
  rw [show k + 1 + e = (k + e) + 1 by ring, pow_succ]

theorem A2_q_ge (e k : ℕ) : 2 * (4 : ℝ) ^ (k + e) ≤ (Q e k : ℝ) := by
  have h : ∀ n : ℕ, 2 * n + 1 ≤ 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have h2 : (2 : ℝ) ^ (2 * (k + e) + 1) ≤ (2 : ℝ) ^ (3 ^ (k + e)) :=
    pow_le_pow_right₀ (by norm_num) (h _)
  unfold Q
  push_cast
  calc 2 * (4 : ℝ) ^ (k + e) = (2 : ℝ) ^ (2 * (k + e) + 1) := by
        rw [pow_succ, pow_mul]; norm_num; ring
    _ ≤ _ := h2

theorem A2_q_two (e k : ℕ) : (2 : ℝ) ≤ (Q e k : ℝ) := by
  have h := A2_q_ge e k
  have h1 : (1 : ℝ) ≤ 4 ^ (k + e) := one_le_pow₀ (by norm_num)
  linarith

theorem A2_q_mono (e : ℕ) {a b : ℕ} (h : a ≤ b) : (Q e a : ℝ) ≤ (Q e b : ℝ) := by
  have : Q e a ≤ Q e b := by
    unfold Q
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact_mod_cast this

theorem A2_vpos (e k : ℕ) : 0 < vk e k := by
  have h := vk_lower e k
  have h1 := A2_q_two e k
  have h2 := A2_q_two e (k + 1)
  have : 0 < (Q e k : ℝ) / (Q e (k + 1) : ℝ) := by apply div_pos <;> linarith
  linarith

theorem A2_vup (e k : ℕ) : vk e k ≤ 2 / (Q e k : ℝ) ^ 2 := by
  have h := vk_upper e k
  have h1 := A2_q_two e k
  rw [A2_q_succ] at h
  refine h.trans (le_of_eq ?_)
  have : (Q e k : ℝ) ≠ 0 := by linarith
  field_simp

theorem A2_vinv (e k : ℕ) : 1 / vk e k ≤ (Q e k : ℝ) ^ 2 := by
  have h := vk_lower e k
  have h1 := A2_q_two e k
  have h0 := A2_vpos e k
  rw [A2_q_succ] at h
  rw [div_le_iff₀ h0]
  have h3 : (Q e k : ℝ) / (Q e k : ℝ) ^ 3 = 1 / (Q e k : ℝ) ^ 2 := by
    have : (Q e k : ℝ) ≠ 0 := by linarith
    field_simp
  rw [h3, div_le_iff₀ (by positivity)] at h
  linarith

theorem A2_etpos (e k : ℕ) : 0 < et e k := by unfold et; positivity

theorem A2_vle (e k : ℕ) : vk e k * (Q e k : ℝ) ≤ et e k * et e k := by
  have h := A2_vup e k
  have h1 := A2_q_two e k
  have h2 := A2_q_ge e k
  have h0 : (0 : ℝ) < (Q e k : ℝ) := by linarith
  have h4 : et e k * et e k = 1 / (4 : ℝ) ^ (k + e) := by
    unfold et
    rw [← mul_pow, ← one_div_pow]; norm_num
  calc vk e k * (Q e k : ℝ) ≤ 2 / (Q e k : ℝ) ^ 2 * (Q e k : ℝ) := by gcongr
    _ = 2 / (Q e k : ℝ) := by field_simp
    _ ≤ 2 / (2 * (4 : ℝ) ^ (k + e)) := by gcongr
    _ = 1 / (4 : ℝ) ^ (k + e) := by field_simp
    _ = _ := h4.symm

theorem A2_lvl (e k : ℕ) (L : ℝ) (hL : 0 < L)
    (hlip : ∀ (e k : ℕ) (x y : ℝ), |At e k x - At e k y| ≤ L / et e k * |x - y|)
    (a y : ℝ) (hy : 0 ≤ y) (hy2 : y ≤ (Q e k : ℝ)) :
    |At e k (a + y * vk e k) - At e k a| ≤ L * (1 / 2) ^ (k + e) := by
  have h := hlip e k (a + y * vk e k) a
  have hv := A2_vpos e k
  have het := A2_etpos e k
  have h2 := A2_vle e k
  rw [show a + y * vk e k - a = y * vk e k by ring, abs_of_nonneg (show 0 ≤ y * vk e k by positivity)] at h
  refine h.trans ?_
  change _ ≤ L * et e k
  rw [div_mul_eq_mul_div, div_le_iff₀ het, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL.le
  calc y * vk e k ≤ (Q e k : ℝ) * vk e k := by gcongr
    _ ≤ _ := by linarith

theorem A2_tele (e k : ℕ) (θ : ℝ) (i : ℕ) :
    ∑ m ∈ Finset.range i, Dk e k (θ + m * al e) =
      At e k ((Q e k : ℝ) * θ + i * vk e k) - At e k ((Q e k : ℝ) * θ) := by
  have h : ∀ m : ℕ, Dk e k (θ + m * al e) =
      At e k ((Q e k : ℝ) * θ + ((m + 1 : ℕ) : ℝ) * vk e k) -
        At e k ((Q e k : ℝ) * θ + (m : ℝ) * vk e k) := by
    intro m
    unfold Dk
    have hv := vk_eq e k
    have e1 : (Q e k : ℝ) * (θ + m * al e) =
        ((Q e k : ℝ) * θ + (m : ℝ) * vk e k) + (((m : ℤ) * Pk e k : ℤ) : ℝ) := by
      push_cast
      linear_combination (m : ℝ) * hv
    have e2 : (Q e k : ℝ) * (θ + m * al e) + vk e k =
        ((Q e k : ℝ) * θ + ((m + 1 : ℕ) : ℝ) * vk e k) + (((m : ℤ) * Pk e k : ℤ) : ℝ) := by
      push_cast
      linear_combination (m : ℝ) * hv
    rw [e2, e1, At_add_int, At_add_int]
    ring
  rw [Finset.sum_congr rfl (fun m _ => h m)]
  rw [Finset.sum_range_sub (fun m : ℕ => At e k ((Q e k : ℝ) * θ + (m : ℝ) * vk e k))]
  simp

theorem A2_orbit (e : ℕ) (θ : ℝ) (i : ℕ) :
    Summable (fun k => At e k ((Q e k : ℝ) * θ + i * vk e k) - At e k ((Q e k : ℝ) * θ)) ∧
    ∑ m ∈ Finset.range i, ps e (θ + m * al e) =
      ∑' k, (At e k ((Q e k : ℝ) * θ + i * vk e k) - At e k ((Q e k : ℝ) * θ)) := by
  have hs : ∀ m ∈ Finset.range i, Summable (fun k => Dk e k (θ + m * al e)) :=
    fun m _ => Dk_summable e _
  constructor
  · have := summable_sum hs
    refine this.congr ?_
    intro k
    exact A2_tele e k θ i
  · unfold ps
    rw [← Summable.tsum_finsetSum hs]
    exact tsum_congr (fun k => A2_tele e k θ i)

theorem A2_tail (e N : ℕ) (L : ℝ) (hL : 0 < L)
    (hlip : ∀ (e k : ℕ) (x y : ℝ), |At e k x - At e k y| ≤ L / et e k * |x - y|)
    (θ : ℝ) (i : ℕ) (hi : (i : ℝ) ≤ (Q e (N + 1) : ℝ)) :
    |∑' k, (At e (k + (N + 1)) ((Q e (k + (N + 1)) : ℝ) * θ + i * vk e (k + (N + 1)))
      - At e (k + (N + 1)) ((Q e (k + (N + 1)) : ℝ) * θ))| ≤ L * (1 / 2) ^ (N + e) := by
  have hg : HasSum (fun k : ℕ => (L * (1 / 2) ^ (N + e) / 2) * (1 / 2 : ℝ) ^ k)
      ((L * (1 / 2) ^ (N + e) / 2) * 2) := hasSum_geometric_two.mul_left _
  have h := tsum_of_norm_bounded hg (f := fun k => At e (k + (N + 1))
      ((Q e (k + (N + 1)) : ℝ) * θ + i * vk e (k + (N + 1)))
      - At e (k + (N + 1)) ((Q e (k + (N + 1)) : ℝ) * θ)) (by
    intro k
    rw [Real.norm_eq_abs]
    refine (A2_lvl e (k + (N + 1)) L hL hlip _ i (Nat.cast_nonneg i)
      (hi.trans (A2_q_mono e (by omega)))).trans (le_of_eq ?_)
    rw [show k + (N + 1) + e = (N + e) + 1 + k by ring, pow_add, pow_succ]
    ring)
  rw [Real.norm_eq_abs] at h
  linarith

theorem A2_ivt (g : ℕ → ℝ) (t D : ℝ) (M : ℕ) (hD : 0 ≤ D) (h0 : g 0 ≤ t) (hM : t ≤ g M)
    (hstep : ∀ i, g (i + 1) - g i ≤ D) : ∃ j ≤ M, t ≤ g j ∧ g j ≤ t + D := by
  classical
  have hex : ∃ j, t ≤ g j := ⟨M, hM⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hM, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; linarith
  · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have h1 : ¬ t ≤ g p := Nat.find_min hex (by omega)
    have h2 := hstep p
    rw [hp]
    push Not at h1
    have : g p.succ = g (p + 1) := rfl
    linarith

noncomputable def A2_W (η z : ℝ) : ℝ := 2 * η * ⌊z⌋ + min (Int.fract z) (2 * η)

theorem A2_W_mono (η : ℝ) (h0 : 0 < η) : Monotone (A2_W η) := by
  intro z w h
  unfold A2_W
  have hf : ⌊z⌋ ≤ ⌊w⌋ := Int.floor_mono h
  rcases hf.eq_or_lt with h1 | h1
  · have hz := Int.floor_add_fract z
    have hw := Int.floor_add_fract w
    have : Int.fract z ≤ Int.fract w := by rw [h1] at hz; linarith
    rw [h1]
    have := min_le_min_right (2 * η) this
    linarith
  · have h2 : ((⌊z⌋ + 1 : ℤ) : ℝ) ≤ (⌊w⌋ : ℝ) := by exact_mod_cast h1
    push_cast at h2
    have h3 : min (Int.fract z) (2 * η) ≤ 2 * η := min_le_right _ _
    have h4 : 0 ≤ min (Int.fract w) (2 * η) := le_min (Int.fract_nonneg _) (by linarith)
    nlinarith

theorem A2_W_step (η z v : ℝ) (hη : 2 * η ≤ 1) (hv : 0 < v) (hv2 : v ≤ η)
    (h : Int.fract z < η) : A2_W η z + v ≤ A2_W η (z + v) := by
  have hz := Int.floor_add_fract z
  have hn := Int.fract_nonneg z
  have hfl : ⌊z + v⌋ = ⌊z⌋ := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have hfr : Int.fract (z + v) = Int.fract z + v := by
    unfold Int.fract
    rw [hfl]
    ring
  unfold A2_W
  rw [hfl, hfr, min_eq_left (by linarith), min_eq_left (by linarith)]
  linarith

theorem A2_W_upper (η z : ℝ) (h0 : 0 < η) : A2_W η z ≤ 2 * η * z + 2 * η := by
  have hz := Int.floor_add_fract z
  have hn := Int.fract_nonneg z
  have h3 : min (Int.fract z) (2 * η) ≤ 2 * η := min_le_right _ _
  unfold A2_W
  nlinarith

theorem A2_W_lower (η z : ℝ) (h0 : 0 < η) (hη : 2 * η ≤ 1) : 2 * η * z ≤ A2_W η z := by
  have hz := Int.floor_add_fract z
  have hn := Int.fract_nonneg z
  have hl := (Int.fract_lt_one z).le
  have h3 : 2 * η * Int.fract z ≤ min (Int.fract z) (2 * η) := by
    apply le_min <;> nlinarith
  unfold A2_W
  nlinarith

theorem A2_count (η v a : ℝ) (j n : ℕ) (hη0 : 0 < η) (hη : 2 * η ≤ 1) (hv : 0 < v) (hv2 : v ≤ η) :
    (((Finset.Ico j (j + n)).filter (fun i : ℕ => Int.fract (a + i * v) < η)).card : ℝ)
      ≤ 2 * η * n + 2 * η * (1 / v) := by
  have key : ∀ n : ℕ,
      v * (((Finset.Ico j (j + n)).filter (fun i : ℕ => Int.fract (a + i * v) < η)).card : ℝ)
        ≤ A2_W η (a + ((j + n : ℕ) : ℝ) * v) - A2_W η (a + (j : ℝ) * v) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 : a + ((j + (n + 1) : ℕ) : ℝ) * v = a + ((j + n : ℕ) : ℝ) * v + v := by
        push_cast; ring
      rw [e1, ← add_assoc, ← Finset.insert_Ico_right_eq_Ico_add_one (by omega : j ≤ j + n), Finset.filter_insert]
      split_ifs with hc
      · rw [Finset.card_insert_of_notMem (by simp)]
        have := A2_W_step η _ v hη hv hv2 hc
        push_cast at this ih ⊢
        linarith
      · have := A2_W_mono η hη0 (show a + ((j + n : ℕ) : ℝ) * v ≤ a + ((j + n : ℕ) : ℝ) * v + v by linarith)
        linarith
  have h1 := key n
  have h2 := A2_W_upper η (a + ((j + n : ℕ) : ℝ) * v) hη0
  have h3 := A2_W_lower η (a + (j : ℝ) * v) hη0 hη
  have h4 : v * (((Finset.Ico j (j + n)).filter (fun i : ℕ => Int.fract (a + i * v) < η)).card : ℝ)
      ≤ v * (2 * η * n + 2 * η * (1 / v)) := by
    have : v * (2 * η * n + 2 * η * (1 / v)) = 2 * η * n * v + 2 * η := by field_simp
    rw [this]
    push_cast at h1 h2 h3 ⊢
    linarith
  exact le_of_mul_le_mul_left h4 hv

theorem A2_log (C : ℝ) : ∀ᶠ q : ℝ in atTop, ∀ l : ℝ, 0 ≤ l → l ≤ 2 * q ^ 2 →
    C * (1 + Real.log (1 + l)) ≤ q := by
  have hc : 0 < 1 / (4 * (|C| + 1)) := by positivity
  filter_upwards [Real.isLittleO_log_id_atTop.def hc, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (8 * |C|)] with q h1 h2 h3 l hl0 hl
  have hq : 0 < q := by linarith
  have hC := abs_nonneg C
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hq] at h1
  have h4 : Real.log q ≤ 1 / (4 * (|C| + 1)) * q := (le_abs_self _).trans h1
  have h5 : Real.log (1 + l) ≤ Real.log (4 * q ^ 2) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h5
  have h6 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h7 : 0 ≤ Real.log (1 + l) := Real.log_nonneg (by linarith)
  push_cast at h5
  have h8 : |C| * Real.log q ≤ q / 4 := by
    calc |C| * Real.log q ≤ |C| * (1 / (4 * (|C| + 1)) * q) := by gcongr
      _ = q / 4 * (|C| / (|C| + 1)) := by field_simp
      _ ≤ q / 4 * 1 := by
        gcongr
        rw [div_le_one (by linarith)]; linarith
      _ = q / 4 := by ring
  calc C * (1 + Real.log (1 + l)) ≤ |C| * (1 + Real.log (1 + l)) := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * (4 + 2 * Real.log q) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ = 4 * |C| + 2 * (|C| * Real.log q) := by ring
    _ ≤ q := by linarith

theorem A2_cos (y : ℝ) (m : ℤ) (h : |y - (m + 1 / 2)| ≤ 1 / 6) :
    Real.cos (2 * Real.pi * y) ≤ -(1 / 2) := by
  have hpi := Real.pi_pos
  have e1 : 2 * Real.pi * y = 2 * Real.pi * (y - (m + 1 / 2)) + Real.pi + (m : ℤ) * (2 * Real.pi) := by
    ring
  have h1 : |2 * Real.pi * (y - (m + 1 / 2))| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h1
  rw [Real.cos_pi_div_three, Real.cos_abs] at h2
  rw [e1, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  linarith

theorem A2_choose (e : ℕ) (L C : ℝ) : ∃ N : ℕ, L * (1 / 2) ^ (N + e) ≤ 1 / 100 ∧
    ∀ l : ℝ, 0 ≤ l → l ≤ 2 * (Q e N : ℝ) ^ 2 → C * (1 + Real.log (1 + l)) ≤ (Q e N : ℝ) := by
  have hQ : Tendsto (fun N => (Q e N : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) tendsto_natCast_atTop_atTop
    have h1 := A2_q_ge e N
    have h2 : (N : ℝ) ≤ (4 : ℝ) ^ (N + e) := by
      have h3 : N + e < 4 ^ (N + e) := Nat.lt_pow_self (by norm_num)
      have h4 : N ≤ 4 ^ (N + e) := by omega
      exact_mod_cast h4
    have h3 : (0 : ℝ) ≤ (4 : ℝ) ^ (N + e) := by positivity
    linarith
  have hL : Tendsto (fun N : ℕ => L * (1 / 2 : ℝ) ^ (N + e)) atTop (𝓝 (L * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat e)).const_mul L
  rw [mul_zero] at hL
  exact ((hL.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 100)).and
    (hQ.eventually (A2_log C))).exists

theorem A2_pt (e N : ℕ) (L : ℝ) (hL : 0 < L)
    (hlip : ∀ (e k : ℕ) (x y : ℝ), |At e k x - At e k y| ≤ L / et e k * |x - y|)
    (hD : L * (1 / 2) ^ (N + e) ≤ 1 / 100)
    (θ x : ℝ) (i : ℕ) (hi : (i : ℝ) ≤ (Q e (N + 1) : ℝ))
    (hgood : ∀ k < N, et e k ≤ Int.fract ((Q e k : ℝ) * θ + i * vk e k)) (n : ℤ)
    (hg : |At e N ((Q e N : ℝ) * θ + i * vk e N) +
      (x - ∑ k ∈ Finset.range N, At e k ((Q e k : ℝ) * θ) - At e N ((Q e N : ℝ) * θ)) - (n + 1 / 2)|
        ≤ 2 / 100) :
    Real.cos (2 * Real.pi * (x + ∑ m ∈ Finset.range i, ps e (θ + m * al e))) ≤ -(1 / 2) := by
  obtain ⟨hs, ho⟩ := A2_orbit e θ i
  have ht := A2_tail e N L hL hlip θ i hi
  have hsplit := hs.sum_add_tsum_nat_add (N + 1)
  rw [Finset.sum_range_succ, Finset.sum_sub_distrib] at hsplit
  have hint : ∑ k ∈ Finset.range N, At e k ((Q e k : ℝ) * θ + i * vk e k) =
      ((∑ k ∈ Finset.range N, (⌊(Q e k : ℝ) * θ + i * vk e k⌋ + 1) : ℤ) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    exact At_off e k _ (hgood k (Finset.mem_range.mp hk))
  rw [hint] at hsplit
  rw [ho, ← hsplit]
  apply A2_cos _ ((∑ k ∈ Finset.range N, (⌊(Q e k : ℝ) * θ + i * vk e k⌋ + 1) : ℤ) + n)
  rw [Int.cast_add]
  rw [abs_le] at hg ht ⊢
  constructor <;> linarith [hg.1, hg.2, ht.1, ht.2]

theorem A2_cnt (e : ℕ) (he : 11 ≤ e) (N : ℕ) (θ : ℝ) (j : ℕ) :
    ((((Finset.range N).biUnion (fun k => (Finset.Ico j (j + Q e N)).filter
      (fun i : ℕ => Int.fract ((Q e k : ℝ) * θ + i * vk e k) < et e k))).card : ℕ) : ℝ)
      ≤ 1 / 200 * (Q e N : ℝ) := by
  have hq := A2_q_two e N
  have h1 : ∀ k ∈ Finset.range N, (((Finset.Ico j (j + Q e N)).filter
      (fun i : ℕ => Int.fract ((Q e k : ℝ) * θ + i * vk e k) < et e k)).card : ℝ)
      ≤ (4 * (Q e N : ℝ) * (1 / 2) ^ e) * (1 / 2) ^ k := by
    intro k hk
    have hk := Finset.mem_range.mp hk
    have h0 := A2_etpos e k
    have hv := A2_vpos e k
    have hqk := A2_q_two e k
    have het : 2 * et e k ≤ 1 := by
      unfold et
      have : (1 / 2 : ℝ) ^ (k + e) ≤ (1 / 2) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hv2 : vk e k ≤ et e k := by
      have := A2_vle e k
      nlinarith
    have h := A2_count (et e k) (vk e k) ((Q e k : ℝ) * θ) j (Q e N) h0 het hv hv2
    have h3 : 1 / vk e k ≤ (Q e N : ℝ) := by
      have h4 := A2_vinv e k
      have h5 := A2_q_mono e (show k + 1 ≤ N by omega)
      rw [A2_q_succ] at h5
      have h6 : (Q e k : ℝ) ^ 2 ≤ (Q e k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    calc _ ≤ 2 * et e k * (Q e N : ℝ) + 2 * et e k * (1 / vk e k) := h
      _ ≤ 2 * et e k * (Q e N : ℝ) + 2 * et e k * (Q e N : ℝ) := by gcongr
      _ = _ := by unfold et; rw [pow_add]; ring
  have h2 : (1 / 2 : ℝ) ^ e ≤ (1 / 2) ^ 11 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) he
  calc _ ≤ ∑ k ∈ Finset.range N, (((Finset.Ico j (j + Q e N)).filter
      (fun i : ℕ => Int.fract ((Q e k : ℝ) * θ + i * vk e k) < et e k)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range N, (4 * (Q e N : ℝ) * (1 / 2) ^ e) * (1 / 2) ^ k := Finset.sum_le_sum h1
    _ = (4 * (Q e N : ℝ) * (1 / 2) ^ e) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ (4 * (Q e N : ℝ) * (1 / 2) ^ 11) * 2 := by
        gcongr
        exact sum_geometric_two_le N
    _ ≤ _ := by norm_num; linarith

theorem drawdown (e : ℕ) (he : 11 ≤ e) (θ x C : ℝ) : ∃ j l : ℕ, j < l ∧
    C * (1 + Real.log (1 + l)) ≤ (l : ℝ) - j ∧
    (((Finset.Ico j l).filter (fun i : ℕ => -(1 / 2 : ℝ) <
      Real.cos (2 * Real.pi * (x + ∑ m ∈ Finset.range i, ps e (θ + m * al e))))).card : ℝ) ≤ 1 / 200 * ((l : ℝ) - j) := by
  classical
  obtain ⟨L, hL, hlip⟩ := At_lip
  obtain ⟨N, hN1, hN2⟩ := A2_choose e L C
  have hq := A2_q_two e N
  have hv := A2_vpos e N
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = x - ∑ k ∈ Finset.range N, At e k ((Q e k : ℝ) * θ) -
    At e N ((Q e N : ℝ) * θ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i : ℕ, g i = At e N ((Q e N : ℝ) * θ + i * vk e N) + c :=
    ⟨_, fun _ => rfl⟩
  have hg0 : g 0 = At e N ((Q e N : ℝ) * θ) + c := by rw [hg]; simp
  have hn1 := Int.le_ceil (g 0 - 1 / 2)
  have hn2 := Int.ceil_lt_add_one (g 0 - 1 / 2)
  have hM : g 0 + 1 ≤ g (Q e N ^ 2) := by
    have h1 := At_add_int e N ((Q e N : ℝ) * θ) 1
    have h2 : (Q e N : ℝ) * θ + ((1 : ℤ) : ℝ) ≤
        (Q e N : ℝ) * θ + ((Q e N ^ 2 : ℕ) : ℝ) * vk e N := by
      have h3 := A2_vinv e N
      rw [div_le_iff₀ hv] at h3
      push_cast
      linarith
    have h4 := At_mono e N h2
    rw [h1] at h4
    rw [hg0, hg]
    push_cast at h4 ⊢
    linarith
  have hblock : ∀ i r : ℕ, (r : ℝ) ≤ (Q e N : ℝ) → |g (i + r) - g i| ≤ 1 / 100 := by
    intro i r hr
    have h1 := A2_lvl e N L hL hlip ((Q e N : ℝ) * θ + i * vk e N) r (Nat.cast_nonneg r) hr
    rw [hg, hg]
    rw [show (Q e N : ℝ) * θ + ((i + r : ℕ) : ℝ) * vk e N =
      (Q e N : ℝ) * θ + i * vk e N + r * vk e N by push_cast; ring]
    rw [add_sub_add_right_eq_sub]
    exact h1.trans hN1
  obtain ⟨j, hjM, hj1, hj2⟩ := A2_ivt g ((⌈g 0 - 1 / 2⌉ : ℤ) + 1 / 2) (1 / 100) (Q e N ^ 2)
    (by norm_num) (by linarith) (by linarith) (fun i => by
      have := hblock i 1 (by push_cast; linarith)
      exact (le_abs_self _).trans this)
  have hjM' : (j : ℝ) ≤ (Q e N : ℝ) ^ 2 := by exact_mod_cast hjM
  have hQ0 : 0 < Q e N := by unfold Q; positivity
  have hl : ((j + Q e N : ℕ) : ℝ) ≤ 2 * (Q e N : ℝ) ^ 2 := by
    push_cast; nlinarith
  refine ⟨j, j + Q e N, by omega, ?_, ?_⟩
  · have := hN2 ((j + Q e N : ℕ) : ℝ) (Nat.cast_nonneg _) hl
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  · have hr : ((j + Q e N : ℕ) : ℝ) - j = (Q e N : ℝ) := by push_cast; ring
    rw [hr]
    refine le_trans ?_ (A2_cnt e he N θ j)
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hi1, hi2⟩ := hi
    by_contra hcon
    have hgood : ∀ k < N, et e k ≤ Int.fract ((Q e k : ℝ) * θ + i * vk e k) := by
      intro k hk
      by_contra hlt
      push Not at hlt
      exact hcon (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk,
        Finset.mem_filter.mpr ⟨hi1, hlt⟩⟩)
    rw [Finset.mem_Ico] at hi1
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi1.1
    have hrQ : (r : ℝ) ≤ (Q e N : ℝ) := by
      have : r ≤ Q e N := by omega
      exact_mod_cast this
    have hb := hblock j r hrQ
    have hiQ : ((j + r : ℕ) : ℝ) ≤ (Q e (N + 1) : ℝ) := by
      rw [A2_q_succ]
      push_cast
      nlinarith [sq_nonneg (Q e N : ℝ)]
    have := A2_pt e N L hL hlip hN1 θ x (j + r) hiQ hgood ⌈g 0 - 1 / 2⌉ (by
      rw [← hc, ← hg]
      rw [abs_le] at hb ⊢
      constructor <;> linarith [hb.1, hb.2])
    linarith


noncomputable def B_r (q : AddCircle (1 : ℝ)) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 q : ℝ)

theorem B_r_coe (x : ℝ) : B_r (x : AddCircle (1 : ℝ)) = Int.fract x := by
  have h := AddCircle.coe_equivIco_mk_apply (1 : ℝ) x
  simp only [div_one, mul_one] at h
  exact h

theorem B_coe_r (q : AddCircle (1 : ℝ)) : ((B_r q : ℝ) : AddCircle (1 : ℝ)) = q :=
  AddCircle.coe_equivIco

theorem B_r_meas : Measurable B_r :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

noncomputable def B_h (e k : ℕ) (q : AddCircle (1 : ℝ)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((At e k ((Q e k : ℝ) * B_r q) : ℝ) : ℂ))

def B_Z (e k : ℕ) : Set (AddCircle (1 : ℝ)) := {q | Int.fract ((Q e k : ℝ) * B_r q) < et e k}

theorem B_exp_int (z : ℂ) (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (z + n)) = Complex.exp (2 * Real.pi * Complex.I * z) := by
  have h : 2 * Real.pi * Complex.I * (z + n) = 2 * Real.pi * Complex.I * z + n * (2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem B_Q_fract (e k : ℕ) (x : ℝ) :
    (Q e k : ℝ) * Int.fract x = (Q e k : ℝ) * x + ((-((Q e k : ℤ) * ⌊x⌋) : ℤ) : ℝ) := by
  rw [Int.fract]; push_cast; ring

theorem B_h_coe (e k : ℕ) (x : ℝ) : B_h e k (x : AddCircle (1 : ℝ)) =
    Complex.exp (2 * Real.pi * Complex.I * ((At e k ((Q e k : ℝ) * x) : ℝ) : ℂ)) := by
  rw [B_h, B_r_coe, B_Q_fract, At_add_int, Complex.ofReal_add, Complex.ofReal_intCast, B_exp_int]

theorem B_h_meas (e k : ℕ) : Measurable (B_h e k) := by
  have h1 : Measurable (fun q => At e k ((Q e k : ℝ) * B_r q)) :=
    (At_mono e k).measurable.comp (B_r_meas.const_mul _)
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h1).const_mul _)

theorem B_Z_meas (e k : ℕ) : MeasurableSet (B_Z e k) :=
  measurableSet_lt (measurable_fract.comp (B_r_meas.const_mul _)) measurable_const

theorem B_h_norm (e k : ℕ) (q : AddCircle (1 : ℝ)) : ‖B_h e k q‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * ((At e k ((Q e k : ℝ) * B_r q) : ℝ) : ℂ) =
    ((2 * Real.pi * At e k ((Q e k : ℝ) * B_r q) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [B_h, h, Complex.norm_exp_ofReal_mul_I]

theorem B_h_off (e k : ℕ) (q : AddCircle (1 : ℝ)) (h : q ∉ B_Z e k) : B_h e k q = 1 := by
  have h1 : et e k ≤ Int.fract ((Q e k : ℝ) * B_r q) := not_lt.1 h
  rw [B_h, At_off e k _ h1]
  have h2 := B_exp_int 0 (⌊(Q e k : ℝ) * B_r q⌋ + 1)
  rw [mul_zero, Complex.exp_zero] at h2
  rw [← h2]
  push_cast
  ring_nf

theorem B_one_lt_Q (e k : ℕ) : 1 < Q e k := by
  unfold Q
  exact Nat.one_lt_two_pow (pow_ne_zero _ (by norm_num))

theorem B_arc (c : ℝ) : volume {q : AddCircle (1 : ℝ) | B_r q < c} ≤ ENNReal.ofReal c := by
  have hm : MeasurableSet {q : AddCircle (1 : ℝ) | B_r q < c} := measurableSet_lt B_r_meas measurable_const
  rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hm]
  have hsub : (QuotientAddGroup.mk ⁻¹' {q : AddCircle (1 : ℝ) | B_r q < c} ∩ Set.Ioc (0 : ℝ) (0 + 1)) ⊆
      Set.Icc 0 c ∪ {1} := by
    rintro x ⟨hx, hx0, hx1⟩
    have hx' : B_r (x : AddCircle (1 : ℝ)) < c := hx
    rw [B_r_coe] at hx'
    rw [zero_add] at hx1
    rcases hx1.lt_or_eq with h | h
    · left
      rw [Int.fract_eq_self.2 ⟨hx0.le, h⟩] at hx'
      exact ⟨hx0.le, hx'.le⟩
    · right; exact h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  simp

theorem B_Z_vol (e k : ℕ) : volume (B_Z e k) ≤ ENNReal.ofReal (et e k) := by
  have hm : MeasurableSet {q : AddCircle (1 : ℝ) | B_r q < et e k} :=
    measurableSet_lt B_r_meas measurable_const
  have hp := (AddCircle.ergodic_nsmul (T := (1 : ℝ)) (B_one_lt_Q e k)).toMeasurePreserving
  have h1 : B_Z e k = (fun y : AddCircle (1 : ℝ) => Q e k • y) ⁻¹' {q | B_r q < et e k} := by
    ext q
    have h2 : B_r (Q e k • q) = Int.fract ((Q e k : ℝ) * B_r q) := by
      conv_lhs => rw [← B_coe_r q, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      exact B_r_coe _
    simp only [B_Z, Set.mem_ofPred_eq, Set.mem_preimage, h2]
  rw [h1, hp.measure_preimage hm.nullMeasurableSet]
  exact B_arc _

theorem B_sum (e : ℕ) (he : 11 ≤ e) : ∑' k, volume (B_Z e k) ≤ ENNReal.ofReal (1 / 1000) := by
  have hs : Summable (fun k => et e k) := by
    unfold et
    simp only [pow_add]
    exact summable_geometric_two.mul_right _
  have h0 : ∀ k, 0 ≤ et e k := fun k => by unfold et; positivity
  refine (ENNReal.tsum_le_tsum (B_Z_vol e)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs]
  apply ENNReal.ofReal_le_ofReal
  have h1 : ∑' k, et e k = 2 * (1 / 2 : ℝ) ^ e := by
    unfold et
    simp only [pow_add]
    rw [tsum_mul_right, tsum_geometric_two]
  rw [h1]
  have h2 : (1 / 2 : ℝ) ^ e ≤ (1 / 2 : ℝ) ^ 11 := pow_le_pow_of_le_one (by norm_num) (by norm_num) he
  norm_num at h2 ⊢
  linarith

theorem B_h_step (e k : ℕ) (x : ℝ) : B_h e k ((x : AddCircle (1 : ℝ)) + (al e : AddCircle (1 : ℝ))) =
    Complex.exp (2 * Real.pi * Complex.I * ((Dk e k x : ℝ) : ℂ)) * B_h e k (x : AddCircle (1 : ℝ)) := by
  rw [← AddCircle.coe_add, B_h_coe, B_h_coe, ← Complex.exp_add]
  have h1 : (Q e k : ℝ) * (x + al e) = ((Q e k : ℝ) * x + vk e k) + (Pk e k : ℤ) := by
    rw [mul_add, vk_eq]; ring
  rw [h1, At_add_int, Complex.ofReal_add, Complex.ofReal_intCast, B_exp_int, Dk]
  congr 1
  push_cast
  ring

theorem graph_exists (e : ℕ) (he : 11 ≤ e) : ∃ G : AddCircle (1 : ℝ) → ℂ, Measurable G ∧ (∀ q, ‖G q‖ = 1) ∧
    (∀ᵐ q : AddCircle (1 : ℝ), ∀ x : ℝ, (x : AddCircle (1 : ℝ)) = q →
      G (q + (al e : AddCircle (1 : ℝ))) = Complex.exp (2 * Real.pi * Complex.I * (ps e x : ℝ)) * G q) ∧
    volume {q | G q ≠ 1} ≤ ENNReal.ofReal (1 / 1000) := by
  classical
  have hsum := B_sum e he
  have hgood : ∀ᵐ q : AddCircle (1 : ℝ), ∀ᶠ k in atTop, q ∉ B_Z e k :=
    ae_eventually_notMem (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)
  set S : Set (AddCircle (1 : ℝ)) := {q | ∀ᶠ k in atTop, q ∉ B_Z e k} with hS
  have hSm : MeasurableSet S := by
    have h1 : S = ⋃ N : ℕ, ⋂ k : ℕ, ⋂ _ : N ≤ k, (B_Z e k)ᶜ := by
      ext q
      simp [hS, eventually_atTop]
    rw [h1]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      (B_Z_meas e k).compl
  let F : ℕ → AddCircle (1 : ℝ) → ℂ := fun N q => if q ∈ S then ∏ k ∈ Finset.range N, B_h e k q else 1
  have hF : ∀ q, ∃ z, Tendsto (fun N => F N q) atTop (𝓝 z) := by
    intro q
    by_cases hq : q ∈ S
    · obtain ⟨N, hN⟩ := eventually_atTop.1 hq
      refine ⟨∏ k ∈ Finset.range N, B_h e k q, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [F, if_pos hq]
      refine Finset.prod_subset (Finset.range_subset_range.2 hn) ?_
      intro k _ hk
      exact B_h_off e k q (hN k (by simpa using hk))
    · refine ⟨1, tendsto_const_nhds.congr ?_⟩
      intro n
      simp only [F, if_neg hq]
  choose G hG using hF
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · refine measurable_of_tendsto_metrizable (f := F) (fun N => ?_) (tendsto_pi_nhds.2 hG)
    exact Measurable.ite hSm (Finset.measurable_fun_prod _ fun k _ => B_h_meas e k) measurable_const
  · intro q
    refine tendsto_nhds_unique (hG q).norm (tendsto_const_nhds.congr fun N => ?_)
    by_cases hq : q ∈ S
    · simp only [F, if_pos hq, norm_prod, B_h_norm, Finset.prod_const_one]
    · simp only [F, if_neg hq, norm_one]
  · have hgood2 : ∀ᵐ q : AddCircle (1 : ℝ), q + (al e : AddCircle (1 : ℝ)) ∈ S :=
      (measurePreserving_add_right volume (al e : AddCircle (1 : ℝ))).quasiMeasurePreserving.ae hgood
    filter_upwards [hgood, hgood2] with q hq hq2 x hx
    have hq1 : q ∈ S := hq
    have h1 : ∀ N, F N (q + (al e : AddCircle (1 : ℝ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((∑ k ∈ Finset.range N, Dk e k x : ℝ) : ℂ)) * F N q := by
      intro N
      simp only [F, if_pos hq1, if_pos hq2]
      rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← hx]
      exact B_h_step e k x
    have h2 : Tendsto (fun N => ∑ k ∈ Finset.range N, Dk e k x) atTop (𝓝 (ps e x)) :=
      (Dk_summable e x).hasSum.tendsto_sum_nat
    have h3 : Continuous (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) := by fun_prop
    have h4 := ((h3.tendsto (ps e x)).comp h2).mul (hG q)
    exact tendsto_nhds_unique (hG _) (h4.congr fun N => (h1 N).symm)
  · have hsub : {q | G q ≠ 1} ⊆ ⋃ k, B_Z e k := by
      intro q hq
      by_contra hc
      simp only [Set.mem_iUnion, not_exists] at hc
      apply hq
      refine tendsto_nhds_unique (hG q) (tendsto_const_nhds.congr fun N => ?_)
      by_cases hqS : q ∈ S
      · simp only [F, if_pos hqS]
        exact (Finset.prod_eq_one fun k _ => B_h_off e k q (hc k)).symm
      · simp only [F, if_neg hqS]
    exact (measure_mono hsub).trans ((measure_iUnion_le _).trans hsum)


noncomputable def C_L (s : ℝ) : ℝ := 1 + 1 / 2 * Real.log (1 + 1 / s)
noncomputable def C_Phi (s : ℝ) : ℝ := 1 / 100 * Real.sqrt s / C_L s
noncomputable def C_N (p : ℝ × ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

theorem C_L_ge {s : ℝ} (hs : 0 ≤ s) : 1 ≤ C_L s := by
  unfold C_L
  have h1 : 0 ≤ 1 / s := one_div_nonneg.2 hs
  have : 0 ≤ Real.log (1 + 1 / s) := Real.log_nonneg (by linarith)
  linarith

theorem C_Phi_deriv {s : ℝ} (hs : 0 < s) :
    ∃ d, HasDerivAt C_Phi d s ∧ |d| ≤ 1 / 100 / (Real.sqrt s * C_L s) := by
  have hL1 := C_L_ge hs.le
  have hL : HasDerivAt C_L (-1 / (2 * s * (s + 1))) s := by
    have h := ((((hasDerivAt_inv hs.ne').const_add 1).log (by positivity)).const_mul (1 / 2 : ℝ)).const_add 1
    have e1 : C_L = fun x => 1 + 1 / 2 * Real.log (1 + x⁻¹) := by
      funext x; simp [C_L, one_div]
    have e2 : -1 / (2 * s * (s + 1)) = 1 / 2 * (-(s ^ 2)⁻¹ / (1 + s⁻¹)) := by
      field_simp
    rw [e1, e2]
    exact h
  have h := ((Real.hasDerivAt_sqrt hs.ne').const_mul (1 / 100 : ℝ)).div hL (by linarith)
  refine ⟨_, h, ?_⟩
  generalize C_L s = l at *
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ s = r ^ 2 :=
    ⟨Real.sqrt s, Real.sqrt_pos.2 hs, (Real.sq_sqrt hs.le).symm⟩
  rw [Real.sqrt_sq hr.le]
  have hl : 0 < l := by linarith
  have e : (1 / 100 * (1 / (2 * r)) * l - 1 / 100 * r * (-1 / (2 * r ^ 2 * (r ^ 2 + 1)))) / l ^ 2
      = 1 / 100 * (1 / (2 * (r * l)) + 1 / (2 * (r * l) * ((r ^ 2 + 1) * l))) := by
    field_simp
    ring
  rw [e, abs_of_nonneg (by positivity)]
  have h3 : 1 / (2 * (r * l) * ((r ^ 2 + 1) * l)) ≤ 1 / (2 * (r * l)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : 1 ≤ (r ^ 2 + 1) * l := by nlinarith [sq_nonneg r]
    exact le_mul_of_one_le_right (by positivity) this
  have h4 : 1 / 100 / (r * l) = 1 / 100 * (1 / (2 * (r * l)) + 1 / (2 * (r * l))) := by
    field_simp; norm_num
  rw [h4]
  gcongr

theorem C_N_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ C_N p := by unfold C_N; positivity

theorem C_N_pos {p : ℝ × ℝ × ℝ} (h : p ≠ 0) : 0 < C_N p := by
  rcases (C_N_nonneg p).lt_or_eq with h1 | h1
  · exact h1
  · exfalso; apply h
    unfold C_N at h1
    have a : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
    have b : p.2.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
    have c : p.2.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
    exact Prod.ext a (Prod.ext b c)

theorem C_N_contDiff : ContDiff ℝ 1 C_N := by unfold C_N; fun_prop

theorem C_tend : Tendsto (fun p => 1 / C_L (C_N p)) (𝓝[≠] (0 : ℝ × ℝ × ℝ)) (𝓝 0) := by
  have h1 : Tendsto C_N (𝓝[≠] (0 : ℝ × ℝ × ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := C_N_contDiff.continuous.tendsto 0
      have e : C_N 0 = 0 := by simp [C_N]
      rw [e] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact C_N_pos hp
  have h2 : Tendsto (fun s : ℝ => 1 + 1 / s) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact tendsto_atTop_add_const_left _ _ tendsto_inv_nhdsGT_zero
  have h3 : Tendsto C_L (𝓝[>] 0) atTop := by
    unfold C_L
    exact tendsto_atTop_add_const_left _ _
      ((Real.tendsto_log_atTop.comp h2).const_mul_atTop (by norm_num))
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (h3.comp h1)

theorem C_norm_le (p : ℝ × ℝ × ℝ) :
    |p.1| ≤ Real.sqrt (C_N p) ∧ |p.2.1| ≤ Real.sqrt (C_N p) ∧ |p.2.2| ≤ Real.sqrt (C_N p) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Real.abs_le_sqrt <;> unfold C_N <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]

theorem C_sqrt_le (p : ℝ × ℝ × ℝ) : Real.sqrt (C_N p) ≤ 2 * ‖p‖ := by
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : |p.1| ≤ ‖p‖ := norm_fst_le p
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have h3 : |p.2.1| ≤ ‖p‖ := (norm_fst_le p.2).trans h2
  have h4 : |p.2.2| ≤ ‖p‖ := (norm_snd_le p.2).trans h2
  have k1 := sq_le_sq' (by linarith [abs_nonneg p.1, norm_nonneg p]) h1
  have k3 := sq_le_sq' (by linarith [abs_nonneg p.2.1, norm_nonneg p]) h3
  have k4 := sq_le_sq' (by linarith [abs_nonneg p.2.2, norm_nonneg p]) h4
  rw [sq_abs] at k1 k3 k4
  unfold C_N
  nlinarith [sq_nonneg ‖p‖]

theorem C_fderiv_bound {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    DifferentiableAt ℝ (fun q => C_Phi (C_N q)) p ∧
    ‖fderiv ℝ (fun q => C_Phi (C_N q)) p‖ ≤ 6 / 100 * (1 / C_L (C_N p)) := by
  have hN := C_N_pos hp
  obtain ⟨d, hd, hb⟩ := C_Phi_deriv hN
  have hR : 0 < Real.sqrt (C_N p) := Real.sqrt_pos.2 hN
  have hl : 0 < C_L (C_N p) := by linarith [C_L_ge hN.le]
  have hNd : HasFDerivAt C_N (fderiv ℝ C_N p) p :=
    ((C_N_contDiff.differentiable (by norm_num)) p).hasFDerivAt
  have hNb : ‖fderiv ℝ C_N p‖ ≤ 6 * Real.sqrt (C_N p) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) p := hasFDerivAt_snd
    have h3 := h2.fst
    have h4 := h2.snd
    have h5 := ((h1.pow 2).add (h3.pow 2)).add (h4.pow 2)
    have h6 : fderiv ℝ C_N p = _ := HasFDerivAt.fderiv h5
    rw [h6]
    obtain ⟨b1, b2, b3⟩ := C_norm_le p
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have v1 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have v2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
    have v3 : |v.2.1| ≤ ‖v‖ := (norm_fst_le v.2).trans v2
    have v4 : |v.2.2| ≤ ‖v‖ := (norm_snd_le v.2).trans v2
    have m1 := mul_le_mul b1 v1 (abs_nonneg _) hR.le
    have m2 := mul_le_mul b2 v3 (abs_nonneg _) hR.le
    have m3 := mul_le_mul b3 v4 (abs_nonneg _) hR.le
    rw [← abs_mul] at m1 m2 m3
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Real.norm_eq_abs]
    rw [abs_le] at *
    norm_num
    constructor <;> nlinarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2]
  have hc := hd.comp_hasFDerivAt p hNd
  refine ⟨hc.differentiableAt, ?_⟩
  have hc' : fderiv ℝ (fun q => C_Phi (C_N q)) p = d • fderiv ℝ C_N p := hc.fderiv
  rw [hc', norm_smul, Real.norm_eq_abs]
  calc |d| * ‖fderiv ℝ C_N p‖ ≤ (1 / 100 / (Real.sqrt (C_N p) * C_L (C_N p))) * (6 * Real.sqrt (C_N p)) := by
        gcongr
    _ = 6 / 100 * (1 / C_L (C_N p)) := by field_simp

theorem C_kick_bd (p : ℝ × ℝ × ℝ) : 0 ≤ C_Phi (C_N p) ∧
    C_Phi (C_N p) ≤ 1 / 100 * Real.sqrt (C_N p) := by
  have h := C_L_ge (C_N_nonneg p)
  unfold C_Phi
  exact ⟨div_nonneg (by positivity) (by linarith), div_le_self (by positivity) h⟩

theorem C_hasFDerivAt_zero :
    HasFDerivAt (fun q => C_Phi (C_N q)) (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h := C_tend.eventually (gt_mem_nhds hε)
  rw [eventually_nhdsWithin_iff] at h
  have e0 : C_Phi (C_N 0) = 0 := by simp [C_N, C_Phi]
  filter_upwards [h] with p hp
  simp only [e0, sub_zero, zero_apply]
  by_cases h0 : p = 0
  · subst h0; simp [e0]
  · have h1 := hp h0
    have hl := C_L_ge (C_N_nonneg p)
    rw [Real.norm_eq_abs, abs_of_nonneg (C_kick_bd p).1]
    have h2 : C_Phi (C_N p) = 1 / 100 * Real.sqrt (C_N p) * (1 / C_L (C_N p)) := by
      unfold C_Phi; ring
    rw [h2]
    have h3 := C_sqrt_le p
    calc 1 / 100 * Real.sqrt (C_N p) * (1 / C_L (C_N p)) ≤ 1 / 100 * (2 * ‖p‖) * ε := by
          gcongr
      _ ≤ ε * ‖p‖ := by nlinarith [mul_nonneg hε.le (norm_nonneg p)]

theorem C_kick_contDiff : ContDiff ℝ 1 (fun q => C_Phi (C_N q)) := by
  rw [contDiff_one_iff_fderiv]
  constructor
  · intro p
    by_cases h0 : p = 0
    · subst h0; exact C_hasFDerivAt_zero.differentiableAt
    · exact (C_fderiv_bound h0).1
  · rw [continuous_iff_continuousAt]
    intro p
    by_cases h0 : p = 0
    · subst h0
      rw [← continuousWithinAt_compl_self]
      unfold ContinuousWithinAt
      rw [C_hasFDerivAt_zero.fderiv]
      apply squeeze_zero_norm' (a := fun p => 6 / 100 * (1 / C_L (C_N p)))
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact (C_fderiv_bound hq).2
      · simpa using C_tend.const_mul (6 / 100)
    · have hN := C_N_pos h0
      have h1 : ContDiffAt ℝ 1 C_Phi (C_N p) := by
        have hl := C_L_ge hN.le
        have hL : ContDiffAt ℝ 1 C_L (C_N p) := by
          unfold C_L
          refine contDiffAt_const.add (contDiffAt_const.mul (ContDiffAt.log ?_ (by positivity)))
          exact contDiffAt_const.add (contDiffAt_const.div contDiffAt_id hN.ne')
        exact (contDiffAt_const.mul (Real.contDiffAt_sqrt hN.ne')).div hL (by linarith)
      have h2 : ContDiffAt ℝ 1 (fun q => C_Phi (C_N q)) p :=
        ContDiffAt.comp p h1 C_N_contDiff.contDiffAt
      exact (h2.fderiv_right (m := 0) (by norm_num)).continuousAt

theorem kick_exists : ∃ (k : ℝ → ℝ → ℝ → ℝ) (c : ℝ), KickOK k c ∧ ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => k p.1 p.2.1 p.2.2) := by
  refine ⟨fun a b t => C_Phi (a ^ 2 + b ^ 2 + t ^ 2), 1 / 400, ⟨by norm_num, ?_, ?_⟩, C_kick_contDiff⟩
  · intro a b t
    exact C_kick_bd (a, b, t)
  · intro a b t h0 h4
    beta_reduce
    generalize a ^ 2 + b ^ 2 + t ^ 2 = s at *
    have hR : 0 < Real.sqrt s := Real.sqrt_pos.2 h0
    have hl := C_L_ge h0.le
    have hlog : Real.log s = 2 * Real.log (Real.sqrt s) := by
      rw [Real.log_sqrt h0.le]; ring
    have h1 : Real.log (1 + 1 / s) = Real.log (s + 1) - Real.log s := by
      rw [← Real.log_div (by linarith) h0.ne']
      congr 1; field_simp
    have h2 : Real.log (s + 1) ≤ s + 1 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h3 : C_L s ≤ 4 * (1 + |Real.log (Real.sqrt s)|) := by
      unfold C_L
      rw [h1, hlog]
      have := neg_abs_le (Real.log (Real.sqrt s))
      have := abs_nonneg (Real.log (Real.sqrt s))
      linarith
    unfold C_Phi
    have h5 : 0 < 1 + |Real.log (Real.sqrt s)| := by positivity
    rw [div_le_div_iff₀ h5 (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hR.le]

theorem C_val (ψ : ℝ → ℝ) (hp : ∀ x, ψ (x + 1) = ψ x) (r x : ℝ) (hr : 0 < r) (z : ℂ)
    (h1 : z.re = r * Real.cos (2 * Real.pi * x)) (h2 : z.im = r * Real.sin (2 * Real.pi * x)) :
    ψ (Complex.arg z / (2 * Real.pi)) = ψ x := by
  have hz : z = (r : ℂ) * (Real.Angle.cos ((2 * Real.pi * x : ℝ) : Real.Angle)
      + Real.Angle.sin ((2 * Real.pi * x : ℝ) : Real.Angle) * Complex.I) := by
    apply Complex.ext
    · simp [h1, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · simp [h2, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have h := Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr ((2 * Real.pi * x : ℝ) : Real.Angle)
  rw [← hz, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have hpi := Real.pi_pos
  have e : Complex.arg z / (2 * Real.pi) = x + k * 1 := by
    rw [div_eq_iff (by positivity)]; linarith
  have hp' : Function.Periodic ψ 1 := hp
  rw [e]
  exact hp'.int_mul k x

theorem C_arg_smooth (ψ : ℝ → ℝ) (h1 : ContDiff ℝ 1 ψ) (c : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ 1 (fun w : ℂ => ψ (Complex.arg w / (2 * Real.pi) + c)) z := by
  have h2 : ContDiffAt ℝ 1 Complex.log z := (Complex.contDiffAt_log hz).restrict_scalars ℝ
  have h3 : ContDiffAt ℝ 1 (fun w : ℂ => Complex.arg w) z := by
    have := Complex.imCLM.contDiff.contDiffAt.comp z h2
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [Complex.log_im]
  exact h1.contDiffAt.comp z ((h3.div_const _).add contDiffAt_const)

theorem C_psi_smooth (ψ : ℝ → ℝ) (h1 : ContDiff ℝ 1 ψ) (hp : ∀ x, ψ (x + 1) = ψ x) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (fun w : ℂ => ψ (Complex.arg w / (2 * Real.pi))) z := by
  by_cases hs : z ∈ Complex.slitPlane
  · simpa using C_arg_smooth ψ h1 0 hs
  · have hs' : -z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      push Not at hs
      left
      have : z.re ≠ 0 := fun h => hz (Complex.ext h hs.2)
      have := lt_of_le_of_ne hs.1 this
      simpa using this
    have h2 : ContDiffAt ℝ 1 (fun w : ℂ => ψ (Complex.arg (-w) / (2 * Real.pi) + 1 / 2)) z :=
      ContDiffAt.comp (g := fun w : ℂ => ψ (Complex.arg w / (2 * Real.pi) + 1 / 2)) (f := fun w : ℂ => -w)
        z (C_arg_smooth ψ h1 (1 / 2) hs') contDiff_neg.contDiffAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    have e : 2 * Real.pi * (Complex.arg (-w) / (2 * Real.pi) + 1 / 2) = Complex.arg (-w) + Real.pi := by
      have := Real.pi_pos
      field_simp
    have hn : ‖w‖ = ‖-w‖ := (norm_neg w).symm
    apply C_val ψ hp ‖w‖ _ (norm_pos_iff.2 hw)
    · rw [e, Real.cos_add_pi, hn, mul_neg, Complex.norm_mul_cos_arg]; simp
    · rw [e, Real.sin_add_pi, hn, mul_neg, Complex.norm_mul_sin_arg]; simp

theorem lift_exists (ψ : ℝ → ℝ) (h1 : ContDiff ℝ 1 ψ) (hp : ∀ x, ψ (x + 1) = ψ x) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ g : ℝ → ℝ → ℝ, ContDiff ℝ 1 (fun p : ℝ × ℝ => g p.1 p.2) ∧
      ∀ r x : ℝ, ρ ≤ r → g (r * Real.cos (2 * Real.pi * x)) (r * Real.sin (2 * Real.pi * x)) = ψ x := by
  refine ⟨fun x y => Real.smoothTransition ((x ^ 2 + y ^ 2 - ρ ^ 2 / 4) / (ρ ^ 2 / 2)) *
    ψ (Complex.arg (⟨x, y⟩ : ℂ) / (2 * Real.pi)), ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases h0 : p = 0
    · subst h0
      have ho : IsOpen {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < ρ ^ 2 / 4} :=
        isOpen_lt (by fun_prop) continuous_const
      have hm : (0 : ℝ × ℝ) ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < ρ ^ 2 / 4} := by
        simp; positivity
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds hm] with q hq
      have hq' : q.1 ^ 2 + q.2 ^ 2 < ρ ^ 2 / 4 := hq
      rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    · have hz : (⟨p.1, p.2⟩ : ℂ) ≠ 0 := by
        intro h
        exact h0 (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
      have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) p :=
        Complex.equivRealProdCLM.symm.contDiff.contDiffAt
      have h3 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => ψ (Complex.arg (⟨q.1, q.2⟩ : ℂ) / (2 * Real.pi))) p :=
        ContDiffAt.comp (g := fun w : ℂ => ψ (Complex.arg w / (2 * Real.pi)))
          (f := fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) p (C_psi_smooth ψ h1 hp hz) h2
      refine ContDiffAt.mul ?_ h3
      refine ContDiffAt.comp p Real.smoothTransition.contDiff.contDiffAt ?_
      exact ContDiffAt.div_const (by fun_prop) _
  · intro r x hr
    have hr0 : 0 < r := hρ.trans_le hr
    have e : (r * Real.cos (2 * Real.pi * x)) ^ 2 + (r * Real.sin (2 * Real.pi * x)) ^ 2 = r ^ 2 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
      linear_combination r ^ 2 * this
    simp only [e]
    rw [Real.smoothTransition.one_of_one_le, one_mul]
    · exact C_val ψ hp r x hr0 _ rfl rfl
    · rw [le_div_iff₀ (by positivity)]
      nlinarith


theorem D_equiv {n : ℕ} (A : E n →L[ℝ] E n)
    (hA : ‖A - ContinuousLinearMap.id ℝ (E n)‖ ≤ 1 / 2) :
    ∃ e : E n ≃L[ℝ] E n, (e : E n →L[ℝ] E n) = A := by
  have hlt : ‖(1 : E n →L[ℝ] E n) - A‖ < 1 := by
    rw [norm_sub_rev]
    exact lt_of_le_of_lt hA (by norm_num)
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ (E n) (Units.oneSub (1 - A) hlt), ?_⟩
  ext1 x
  have h : ((Units.oneSub (1 - A) hlt : (E n →L[ℝ] E n)ˣ) : E n →L[ℝ] E n) = A := by
    rw [Units.val_oneSub, sub_sub_cancel]
  change ((Units.oneSub (1 - A) hlt : (E n →L[ℝ] E n)ˣ) : E n →L[ℝ] E n) x = A x
  rw [h]

theorem D_anti {n : ℕ} (H : E n → E n)
    (h1 : ∀ y ∈ Metric.closedBall (0 : E n) 1, ContDiffAt ℝ 1 H y)
    (h2 : ∀ y ∈ Metric.closedBall (0 : E n) 1, ‖fderiv ℝ H y - ContinuousLinearMap.id ℝ (E n)‖ ≤ 1 / 2)
    {x y : E n} (hx : x ∈ Metric.closedBall (0 : E n) 1) (hy : y ∈ Metric.closedBall (0 : E n) 1) :
    ‖y - x‖ ≤ 2 * ‖H y - H x‖ := by
  have h := (convex_closedBall (0 : E n) 1).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun z hz => (h1 z hz).differentiableAt one_ne_zero) h2 hx hy
  have h3 : ‖y - x‖ ≤ ‖H y - H x‖ + ‖H y - H x - (y - x)‖ := by
    calc ‖y - x‖ = ‖(H y - H x) - (H y - H x - (y - x))‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have h4 : ‖H y - H x - (y - x)‖ ≤ 1 / 2 * ‖y - x‖ := h
  linarith

theorem D_surj {n : ℕ} (H : E n → E n)
    (h1 : ∀ y ∈ Metric.closedBall (0 : E n) 1, ContDiffAt ℝ 1 H y)
    (h2 : ∀ y ∈ Metric.closedBall (0 : E n) 1, ‖fderiv ℝ H y - ContinuousLinearMap.id ℝ (E n)‖ ≤ 1 / 2)
    (hB : ∀ y ∈ Metric.ball (0 : E n) 1, H y ∈ Metric.ball (0 : E n) 1)
    (hS : ∀ y ∈ Metric.sphere (0 : E n) 1, H y ∈ Metric.sphere (0 : E n) 1) :
    Set.SurjOn H (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
  have hcont : ContinuousOn H (Metric.closedBall (0 : E n) 1) :=
    fun y hy => (h1 y hy).continuousAt.continuousWithinAt
  have hcl : IsClosed (H '' Metric.closedBall (0 : E n) 1) :=
    ((isCompact_closedBall (0 : E n) 1).image_of_continuousOn hcont).isClosed
  have hsub : H '' Metric.ball (0 : E n) 1 ⊆ H '' Metric.closedBall (0 : E n) 1 :=
    Set.image_mono Metric.ball_subset_closedBall
  have hopen : IsOpen (H '' Metric.ball (0 : E n) 1) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    have hyD := Metric.ball_subset_closedBall hy
    obtain ⟨e, he⟩ := D_equiv _ (h2 y hyD)
    have hs : HasStrictFDerivAt H (e : E n →L[ℝ] E n) y := by
      rw [he]; exact (h1 y hyD).hasStrictFDerivAt one_ne_zero
    rw [← hs.map_nhds_eq_of_equiv, Filter.mem_map]
    exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) (Set.subset_preimage_image H _)
  have h0 : (0 : E n) ∈ Metric.ball (0 : E n) 1 := Metric.mem_ball_self one_pos
  have hball : Metric.ball (0 : E n) 1 ⊆ H '' Metric.ball (0 : E n) 1 := by
    refine (convex_ball (0 : E n) 1).isPreconnected.subset_of_closure_inter_subset hopen
      ⟨H 0, hB 0 h0, 0, h0, rfl⟩ ?_
    rintro p ⟨hp, hpB⟩
    obtain ⟨y, hy, rfl⟩ := closure_minimal hsub hcl hp
    rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hy) with h | h
    · exact ⟨y, h, rfl⟩
    · exact absurd (Metric.mem_sphere.1 (hS y h)) (ne_of_lt (Metric.mem_ball.1 hpB))
  have := closure_minimal (hball.trans hsub) hcl
  rwa [closure_ball (0 : E n) one_ne_zero] at this

theorem diffeo_ball {n : ℕ} (H : E n → E n)
    (h1 : ∀ y ∈ Metric.closedBall (0 : E n) 1, ContDiffAt ℝ 1 H y)
    (h2 : ∀ y ∈ Metric.closedBall (0 : E n) 1, ‖fderiv ℝ H y - ContinuousLinearMap.id ℝ (E n)‖ ≤ 1 / 2)
    (hB : ∀ y ∈ Metric.ball (0 : E n) 1, H y ∈ Metric.ball (0 : E n) 1)
    (hS : ∀ y ∈ Metric.sphere (0 : E n) 1, H y ∈ Metric.sphere (0 : E n) 1) :
    ∃ g : E n → E n, Set.BijOn H (Metric.closedBall 0 1) (Metric.closedBall 0 1) ∧
      Set.LeftInvOn g H (Metric.closedBall 0 1) ∧ ContDiffOn ℝ 1 g (Metric.closedBall 0 1) := by
  have hmaps : Set.MapsTo H (Metric.closedBall (0 : E n) 1) (Metric.closedBall 0 1) := by
    intro y hy
    rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hy) with h | h
    · exact Metric.ball_subset_closedBall (hB y h)
    · exact Metric.sphere_subset_closedBall (hS y h)
  have hinj : Set.InjOn H (Metric.closedBall (0 : E n) 1) := by
    intro x hx y hy hxy
    have h := D_anti H h1 h2 hy hx
    rw [hxy, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  have hsurj := D_surj H h1 h2 hB hS
  have hgD : ∀ p ∈ Metric.closedBall (0 : E n) 1,
      Function.invFunOn H (Metric.closedBall (0 : E n) 1) p ∈ Metric.closedBall (0 : E n) 1 :=
    fun p hp => Function.invFunOn_mem (hsurj hp)
  have hHg : ∀ p ∈ Metric.closedBall (0 : E n) 1,
      H (Function.invFunOn H (Metric.closedBall (0 : E n) 1) p) = p :=
    fun p hp => Function.invFunOn_eq (hsurj hp)
  refine ⟨Function.invFunOn H (Metric.closedBall (0 : E n) 1), ⟨hmaps, hinj, hsurj⟩,
    hinj.leftInvOn_invFunOn, ?_⟩
  generalize Function.invFunOn H (Metric.closedBall (0 : E n) 1) = g at hgD hHg
  have hgc : ContinuousOn g (Metric.closedBall (0 : E n) 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 2) ?_).continuousOn
    intro p hp q hq
    have h := D_anti H h1 h2 (hgD q hq) (hgD p hp)
    rw [hHg p hp, hHg q hq] at h
    rw [dist_eq_norm, dist_eq_norm]
    exact h
  have hU : UniqueDiffOn ℝ (Metric.closedBall (0 : E n) 1) := by
    refine uniqueDiffOn_convex (convex_closedBall _ _) ?_
    rw [interior_closedBall (0 : E n) one_ne_zero]
    exact ⟨0, Metric.mem_ball_self one_pos⟩
  have hder : ∀ p ∈ Metric.closedBall (0 : E n) 1,
      HasFDerivWithinAt g (ContinuousLinearMap.inverse (fderiv ℝ H (g p)))
        (Metric.closedBall (0 : E n) 1) p := by
    intro p hp
    obtain ⟨e, he⟩ := D_equiv _ (h2 _ (hgD p hp))
    rw [← he, ContinuousLinearMap.inverse_equiv]
    refine HasFDerivWithinAt.of_local_left_inverse (f := H)
      (t := Metric.closedBall (0 : E n) 1) ?_ ?_ hp ?_
    · exact (hgc p hp).tendsto_nhdsWithin hgD
    · rw [he]
      exact ((h1 _ (hgD p hp)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    · exact Filter.eventually_of_mem self_mem_nhdsWithin hHg
  have hfin : ContDiffOn ℝ (0 + 1) g (Metric.closedBall (0 : E n) 1) := by
    refine contDiffOn_succ_of_fderivWithin (fun p hp => (hder p hp).differentiableWithinAt)
      (fun h => absurd h (by simp)) ?_
    rw [contDiffOn_zero]
    have hc : ContinuousOn (fun p => ContinuousLinearMap.inverse (fderiv ℝ H (g p)))
        (Metric.closedBall (0 : E n) 1) := by
      intro p hp
      obtain ⟨e, he⟩ := D_equiv _ (h2 _ (hgD p hp))
      have hi : ContinuousAt (ContinuousLinearMap.inverse : (E n →L[ℝ] E n) → (E n →L[ℝ] E n))
          (fderiv ℝ H (g p)) := by
        rw [← he]
        exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e).continuousAt
      have hd : ContinuousAt (fderiv ℝ H) (g p) :=
        (h1 _ (hgD p hp)).continuousAt_fderiv one_ne_zero
      have h12 : ContinuousAt (fun z => ContinuousLinearMap.inverse (fderiv ℝ H z)) (g p) :=
        ContinuousAt.comp (f := fderiv ℝ H) hi hd
      exact h12.comp_continuousWithinAt (hgc p hp)
    exact hc.congr fun p hp => (hder p hp).fderivWithin (hU p hp)
  rwa [zero_add] at hfin


theorem E1_alg {δ k x y e1 e2 E : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : k ^ 2 ≤ 105 / 1000000 * (x ^ 2 + y ^ 2))
    (h1 : 1 + 49 / 1000 * δ ≤ e1) (h2 : 1 + 49 / 1000 * δ ≤ e2)
    (h1' : e1 ^ 2 ≤ E) (h2' : e2 ^ 2 ≤ E) (hE : 1 ≤ E) :
    x ^ 2 + y ^ 2 ≤ (e1 * x + δ * k) ^ 2 + (e2 * y + δ * k) ^ 2 ∧
    (e1 * x + δ * k) ^ 2 + (e2 * y + δ * k) ^ 2 ≤ E * (1 + 31 / 1000 * δ) * (x ^ 2 + y ^ 2) := by
  have g1 : 1 + 98 / 1000 * δ ≤ e1 ^ 2 := by nlinarith
  have g2 : 1 + 98 / 1000 * δ ≤ e2 ^ 2 := by nlinarith
  have hr : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hx1 := mul_le_mul_of_nonneg_right g1 (sq_nonneg x)
  have hy1 := mul_le_mul_of_nonneg_right g2 (sq_nonneg y)
  have hx2 := mul_le_mul_of_nonneg_right h1' (sq_nonneg x)
  have hy2 := mul_le_mul_of_nonneg_right h2' (sq_nonneg y)
  have hdk := mul_le_mul_of_nonneg_left hk hδ.le
  have hdr : 0 ≤ δ * (x ^ 2 + y ^ 2) := by positivity
  have hddr : δ * (δ * (x ^ 2 + y ^ 2)) ≤ δ * (x ^ 2 + y ^ 2) := by nlinarith
  have hddk : δ * (δ * k ^ 2) ≤ δ * k ^ 2 := by
    have : 0 ≤ δ * k ^ 2 := by positivity
    nlinarith
  have hddk0 : 0 ≤ δ * (δ * k ^ 2) := by positivity
  have hc : 0 ≤ 1 - 2 / 100 * δ := by linarith
  have p1 : 0 ≤ 50 * δ * (2 / 100 * (e1 * x) + k) ^ 2 := by positivity
  have p2 : 0 ≤ 50 * δ * (2 / 100 * (e2 * y) + k) ^ 2 := by positivity
  have p3 : 0 ≤ 50 * δ * (2 / 100 * (e1 * x) - k) ^ 2 := by positivity
  have p4 : 0 ≤ 50 * δ * (2 / 100 * (e2 * y) - k) ^ 2 := by positivity
  constructor
  · have q := mul_le_mul_of_nonneg_left (add_le_add hx1 hy1) hc
    nlinarith
  · have q := mul_le_mul_of_nonneg_left (add_le_add hx2 hy2) (by linarith : 0 ≤ 1 + 2 / 100 * δ)
    have q2 : δ * (x ^ 2 + y ^ 2) ≤ E * (δ * (x ^ 2 + y ^ 2)) := by nlinarith
    nlinarith

theorem E1_step {k : ℝ → ℝ → ℝ → ℝ} {c δ : ℝ} (hk : KickOK k c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {S W v x y t : ℝ} (hS : 0 ≤ S) (hW : 0 ≤ W) (hSW : S + W ≤ 1 / 400) (ht : 0 < t)
    (ht1 : t ≤ 1 / 100) (hs : S + W + x ^ 2 + y ^ 2 + t = 1) (hv : v ^ 2 ≤ W) :
    1 ≤ Mf k δ S W v x y t ∧
    (u1 k δ S W v x y t) ^ 2 + (u2 k δ S W v x y t) ^ 2 ≤
      Real.exp (δ * Ph S W v) * (x ^ 2 + y ^ 2) := by
  obtain ⟨hv1, hv2⟩ := abs_le.mp (abs_le_of_sq_le_sq (by nlinarith : v ^ 2 ≤ (1 / 20) ^ 2) (by norm_num))
  have hr : 98 / 100 ≤ x ^ 2 + y ^ 2 := by linarith
  have hkk : (k x y t) ^ 2 ≤ 105 / 1000000 * (x ^ 2 + y ^ 2) := by
    obtain ⟨h0, h1⟩ := hk.2.1 x y t
    have h2 := Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2 + t ^ 2)
    have h3 : (k x y t) ^ 2 ≤ (1 / 100 * Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    rw [mul_pow, h2] at h3
    nlinarith
  have hPh : 57 / 100 ≤ Ph S W v := by
    unfold Ph tauF
    nlinarith [sq_nonneg (W - S)]
  have lo : ∀ A : ℝ, 49 / 1000 ≤ A → 1 + 49 / 1000 * δ ≤ Real.exp (δ * A) := by
    intro A hA
    have := Real.add_one_le_exp (δ * A)
    nlinarith
  have hi : ∀ A : ℝ, A ≤ 15 / 100 → (Real.exp (δ * A)) ^ 2 ≤ Real.exp (3 / 10 * δ) := by
    intro A hA
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  obtain ⟨a1, a2⟩ := E1_alg (x := x) (y := y) hδ hδ1 hkk
    (lo (A1 S W v) (by unfold A1 tauF; linarith)) (lo (A2 S W v) (by unfold A2 tauF; linarith))
    (hi (A1 S W v) (by unfold A1 tauF; linarith)) (hi (A2 S W v) (by unfold A2 tauF; linarith))
    (Real.one_le_exp (by positivity))
  have hexp : 1 ≤ Real.exp (δ * Ph S W v) := Real.one_le_exp (by nlinarith)
  constructor
  · unfold Mf u1 u2
    nlinarith
  · unfold u1 u2
    refine a2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc Real.exp (3 / 10 * δ) * (1 + 31 / 1000 * δ)
        ≤ Real.exp (3 / 10 * δ) * Real.exp (31 / 1000 * δ) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (31 / 1000 * δ)])
            (Real.exp_pos _).le
      _ = Real.exp (3 / 10 * δ + 31 / 1000 * δ) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (δ * Ph S W v) := Real.exp_le_exp.mpr (by nlinarith)

theorem trap {k : ℝ → ℝ → ℝ → ℝ} {c δ : ℝ} (hk : KickOK k c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {S W v x y t : ℕ → ℝ} (h : Orb k δ S W v x y t) (hlim : Tendsto t atTop (𝓝 0)) :
    ∃ J : ℕ, ∀ j ≥ J, 1 / 400 < S j + W j := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
  refine ⟨J, fun j0 hj0 => ?_⟩
  by_contra hcon
  have hcon' : S j0 + W j0 ≤ 1 / 400 := not_lt.mp hcon
  have key : ∀ n : ℕ, S (j0 + n) + W (j0 + n) ≤ 1 / 400 ∧
      t j0 * (x (j0 + n) ^ 2 + y (j0 + n) ^ 2) ≤ t (j0 + n) * (x j0 ^ 2 + y j0 ^ 2) := by
    intro n
    induction n with
    | zero => exact ⟨hcon', le_refl _⟩
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      rw [← Nat.add_assoc]
      have hj : (t (j0 + n)) ≤ 1 / 100 := (hJ (j0 + n) (by omega)).le
      generalize j0 + n = j at i1 i2 hj ⊢
      obtain ⟨m1, m2⟩ := E1_step hk hδ hδ1 (h.hS j) (h.hW j) i1 (h.ht j) hj (h.hsum j) (h.hv j)
      have m0 := h.hM j
      have hs0 := h.hS j
      have hw0 := h.hW j
      have ht0 := (h.ht j0).le
      rw [h.rS, h.rW, h.rx, h.ry, h.rt, div_pow, div_pow, Real.sq_sqrt m0.le]
      constructor
      · rw [← add_div, div_le_iff₀ m0]
        nlinarith
      · rw [← add_div, mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right m0]
        have q1 := mul_le_mul_of_nonneg_left m2 ht0
        have q2 := mul_le_mul_of_nonneg_left i2 (Real.exp_pos (δ * Ph (S j) (W j) (v j))).le
        nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by have := h.ht j0; positivity : (0 : ℝ) < 98 / 100 * t j0)))
  obtain ⟨b1, b2⟩ := key N
  have b3 := hN (j0 + N) (by omega)
  have b4 := (hJ (j0 + N) (by omega)).le
  have b5 := h.hsum (j0 + N)
  have b6 := h.hsum j0
  have c1 := h.ht j0
  have c2 := h.ht (j0 + N)
  have c3 : x j0 ^ 2 + y j0 ^ 2 ≤ 1 := by linarith [h.hS j0, h.hW j0]
  have c4 : 98 / 100 ≤ x (j0 + N) ^ 2 + y (j0 + N) ^ 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left c4 c1.le, mul_le_mul_of_nonneg_left c3 c2.le]


theorem E2_exp_le {δ a B : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB : 0 ≤ B) (ha : a ≤ B) :
    Real.exp (δ * a) ≤ Real.exp B := by
  apply Real.exp_le_exp.mpr
  rcases le_total a 0 with h | h
  · nlinarith [mul_nonneg hδ.le (neg_nonneg.mpr h)]
  · nlinarith [mul_le_mul_of_nonneg_right hδ1 h]

theorem E2_alg {δ c1 κ m Q P N : ℝ} (hδ : 0 < δ) (hm : 0 < m) (h1 : c1 / m * Q ≤ κ)
    (h2 : δ * κ ≤ P) (hP : 0 ≤ P) (hN : m ≤ N) : δ * c1 * Q ≤ N * P := by
  have h3 : c1 * Q ≤ κ * m := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm] at h1
    exact h1
  calc δ * c1 * Q = δ * (c1 * Q) := by ring
    _ ≤ δ * (κ * m) := mul_le_mul_of_nonneg_left h3 hδ.le
    _ = m * (δ * κ) := by ring
    _ ≤ m * P := mul_le_mul_of_nonneg_left h2 hm.le
    _ ≤ N * P := mul_le_mul_of_nonneg_right hN hP

theorem E2_Xneg {δ : ℝ} (hδ : 0 < δ) {X T v τ Φ κ : ℕ → ℝ}
    (hT : ∀ j, 0 < T j) (hX : ∀ j, |X j| ≤ 20)
    (hτ : ∀ j, -(1/5) ≤ τ j)
    (hΦ : ∀ j, τ j + 1/20 + (7/10 - v j)^2 ≤ Φ j)
    (rT : ∀ j, T (j+1) = Real.exp (δ * Φ j) * T j)
    (rX : ∀ j, X (j+1) = Real.exp (δ * (v j + τ j)) * X j + δ * κ j)
    (hκ : ∀ j, 0 < κ j)
    (hT0 : Tendsto T atTop (𝓝 0)) (j0 : ℕ) : X j0 < 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : 0 < X (j0+1) := by
    rw [rX]
    have := hκ j0
    positivity
  have h2 : ∀ n, j0 + 1 ≤ n → 0 < X n ∧ T (j0+1) * X (j0+1) ≤ T n * X n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨h1, le_refl _⟩
    | succ n hn ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hk := hκ n
      have hTn := hT n
      have hx : Real.exp (δ * (v n + τ n)) * X n ≤ X (n+1) := by
        rw [rX]
        nlinarith [mul_pos hδ hk]
      have hpos : 0 < X (n+1) := lt_of_lt_of_le (by positivity) hx
      refine ⟨hpos, ih2.trans ?_⟩
      have he : 1 ≤ Real.exp (δ * Φ n) * Real.exp (δ * (v n + τ n)) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have : 0 ≤ Φ n + (v n + τ n) := by nlinarith [hΦ n, hτ n, sq_nonneg (v n - 1/5)]
        nlinarith [mul_nonneg hδ.le this]
      calc T n * X n ≤ (Real.exp (δ * Φ n) * Real.exp (δ * (v n + τ n))) * (T n * X n) :=
            le_mul_of_one_le_left (by positivity) he
        _ = (Real.exp (δ * Φ n) * T n) * (Real.exp (δ * (v n + τ n)) * X n) := by ring
        _ ≤ T (n+1) * X (n+1) := by
            rw [rT]
            exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hp : 0 < T (j0+1) * X (j0+1) := mul_pos (hT _) h1
  have hev := ((tendsto_order.1 hT0).2 _
    (show (0:ℝ) < T (j0+1) * X (j0+1) / 20 by positivity)).and (eventually_ge_atTop (j0+1))
  obtain ⟨n, hn1, hn2⟩ := hev.exists
  have := (h2 n hn2).2
  have h3 := (abs_le.mp (hX n)).2
  nlinarith [hT n, mul_le_mul_of_nonneg_left h3 (hT n).le]

theorem E2_case2 {δ c1 : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc1 : 0 < c1)
    {X Y T v τ Φ κ : ℕ → ℝ}
    (hT : ∀ j, 0 < T j) (hv : ∀ j, |v j| ≤ 1) (hτ' : ∀ j, τ j ≤ 1/10)
    (hΦ : ∀ j, τ j + 1/20 + (7/10 - v j)^2 ≤ Φ j)
    (rT : ∀ j, T (j+1) = Real.exp (δ * Φ j) * T j)
    (rX : ∀ j, X (j+1) = Real.exp (δ * (v j + τ j)) * X j + δ * κ j)
    (rY : ∀ j, Y (j+1) = Real.exp (δ * (-v j + τ j)) * Y j + δ * κ j)
    (hκ : ∀ j, 0 < κ j)
    (kT : ∀ j : ℕ, c1 / (1 + (j:ℝ)) * T j ≤ κ j)
    (hXn : ∀ j, X j < 0) (hYn : ∀ j, Y j ≤ 0) : False := by
  have h6 : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]; norm_num
  obtain ⟨a, ha⟩ : ∃ a, a = Real.exp (-2) * δ * c1 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have key : ∀ (Z : ℕ → ℝ) (j : ℕ) (e : ℝ), e ≤ 2 →
      Z (j+1) = Real.exp (δ * e) * Z j + δ * κ j → Z (j+1) ≤ 0 → Z j ≤ 0 →
      a * T j ≤ (1 + (j:ℝ)) * (- Z j) := by
    intro Z j e he hr h1 h0
    have h2 : δ * κ j ≤ Real.exp 2 * (- Z j) := by
      have := mul_le_mul_of_nonneg_right (E2_exp_le hδ hδ1 (by norm_num) he) (neg_nonneg.mpr h0)
      nlinarith
    have hj : (0:ℝ) < 1 + j := by positivity
    have h5 := E2_alg hδ hj (kT j) h2
      (mul_nonneg (Real.exp_pos _).le (neg_nonneg.mpr h0)) (le_refl _)
    calc a * T j = Real.exp (-2) * (δ * c1 * T j) := by rw [ha]; ring
      _ ≤ Real.exp (-2) * ((1 + j) * (Real.exp 2 * (-Z j))) :=
          mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      _ = (Real.exp (-2) * Real.exp 2) * ((1 + j) * (-Z j)) := by ring
      _ = _ := by rw [h6, one_mul]
  have kx : ∀ j : ℕ, a * T j ≤ (1 + (j:ℝ)) * (- X j) := fun j =>
    key X j _ (by linarith [(abs_le.mp (hv j)).2, hτ' j]) (rX j) (hXn _).le (hXn _).le
  have ky : ∀ j : ℕ, a * T j ≤ (1 + (j:ℝ)) * (- Y j) := fun j =>
    key Y j _ (by linarith [(abs_le.mp (hv j)).1, hτ' j]) (rY j) (hYn _) (hYn _)
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(δ/10)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have hr : ∀ j, X j * Y j * T 0 ^ 2 ≤ q ^ j * (X 0 * Y 0) * T j ^ 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hk := mul_pos hδ (hκ j)
      have a1 : -X (j+1) ≤ Real.exp (δ * (v j + τ j)) * (-X j) := by rw [rX]; linarith
      have a2 : -Y (j+1) ≤ Real.exp (δ * (-v j + τ j)) * (-Y j) := by rw [rY]; linarith
      have a3 := mul_le_mul a1 a2 (neg_nonneg.mpr (hYn _))
        (mul_nonneg (Real.exp_pos _).le (neg_nonneg.mpr (hXn j).le))
      have a4 : Real.exp (δ * (v j + τ j)) * Real.exp (δ * (-v j + τ j))
          ≤ q * Real.exp (δ * Φ j) ^ 2 := by
        rw [hq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left (hΦ j) hδ.le,
          mul_nonneg hδ.le (sq_nonneg (7/10 - v j))]
      have a5 : 0 ≤ q ^ j * (X 0 * Y 0) * T j ^ 2 :=
        mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg_of_nonpos_of_nonpos (hXn 0).le (hYn 0))) (sq_nonneg _)
      calc X (j+1) * Y (j+1) * T 0 ^ 2 = (-X (j+1) * -Y (j+1)) * T 0 ^ 2 := by ring
        _ ≤ (Real.exp (δ * (v j + τ j)) * (-X j) * (Real.exp (δ * (-v j + τ j)) * (-Y j)))
              * T 0 ^ 2 := mul_le_mul_of_nonneg_right a3 (sq_nonneg _)
        _ = (Real.exp (δ * (v j + τ j)) * Real.exp (δ * (-v j + τ j)))
              * (X j * Y j * T 0 ^ 2) := by ring
        _ ≤ (Real.exp (δ * (v j + τ j)) * Real.exp (δ * (-v j + τ j)))
              * (q ^ j * (X 0 * Y 0) * T j ^ 2) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ (q * Real.exp (δ * Φ j) ^ 2) * (q ^ j * (X 0 * Y 0) * T j ^ 2) :=
            mul_le_mul_of_nonneg_right a4 a5
        _ = q ^ (j+1) * (X 0 * Y 0) * T (j+1) ^ 2 := by rw [rT]; ring
  have fin : ∀ j : ℕ, q * (a ^ 2 * T 0 ^ 2) ≤ (((j+1 : ℕ) : ℝ) ^ 2 * q ^ (j+1)) * (X 0 * Y 0) := by
    intro j
    have hj : (0:ℝ) < 1 + j := by positivity
    have b1 := mul_le_mul (kx j) (ky j) (mul_pos ha0 (hT j)).le
      (mul_nonneg hj.le (neg_nonneg.mpr (hXn j).le))
    have hTj : 0 < T j ^ 2 := pow_pos (hT j) 2
    have b2 : (a ^ 2 * T 0 ^ 2) * T j ^ 2 ≤ ((1 + (j:ℝ)) ^ 2 * q ^ j * (X 0 * Y 0)) * T j ^ 2 := by
      calc (a ^ 2 * T 0 ^ 2) * T j ^ 2 = (a * T j * (a * T j)) * T 0 ^ 2 := by ring
        _ ≤ ((1 + (j:ℝ)) * (- X j) * ((1 + (j:ℝ)) * (- Y j))) * T 0 ^ 2 :=
            mul_le_mul_of_nonneg_right b1 (sq_nonneg _)
        _ = (1 + (j:ℝ)) ^ 2 * (X j * Y j * T 0 ^ 2) := by ring
        _ ≤ (1 + (j:ℝ)) ^ 2 * (q ^ j * (X 0 * Y 0) * T j ^ 2) :=
            mul_le_mul_of_nonneg_left (hr j) (sq_nonneg _)
        _ = _ := by ring
    have b3 := le_of_mul_le_mul_right b2 hTj
    calc q * (a ^ 2 * T 0 ^ 2) ≤ q * ((1 + (j:ℝ)) ^ 2 * q ^ j * (X 0 * Y 0)) :=
          mul_le_mul_of_nonneg_left b3 hq0.le
      _ = _ := by push_cast; ring
  have lim : Tendsto (fun n : ℕ => ((n:ℝ) ^ 2 * q ^ n) * (X 0 * Y 0)) atTop (𝓝 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
      (show |q| < 1 by rw [abs_of_pos hq0]; exact hq1)).mul_const (X 0 * Y 0)
    simpa using this
  have hT00 := hT 0
  have hev := ((tendsto_order.1 lim).2 _
    (show (0:ℝ) < q * (a ^ 2 * T 0 ^ 2) by positivity)).and (eventually_ge_atTop 1)
  obtain ⟨n, hn1, hn2⟩ := hev.exists
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact absurd (fin m) (not_le.mpr hn1)

theorem E2_case3 {δ c1 : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc1 : 0 < c1)
    {X Y v τ κ : ℕ → ℝ}
    (hv : ∀ j, |v j| ≤ 1) (hτ' : ∀ j, τ j ≤ 1/10)
    (rX : ∀ j, X (j+1) = Real.exp (δ * (v j + τ j)) * X j + δ * κ j)
    (rY : ∀ j, Y (j+1) = Real.exp (δ * (-v j + τ j)) * Y j + δ * κ j)
    (hκ : ∀ j, 0 < κ j)
    (kX : ∀ j : ℕ, c1 / (1 + (j:ℝ)) * |X j| ≤ κ j)
    (kY : ∀ j : ℕ, c1 / (1 + (j:ℝ)) * |Y j| ≤ κ j)
    (hdraw : ∀ (J : ℕ) (C : ℝ), ∃ j l : ℕ, j < l ∧
      C * (1 + Real.log (1 + l)) ≤ (l : ℝ) - j ∧
      ∑ i ∈ Finset.Ico j l, v (J + i) ≤ -(1 / 160) * ((l : ℝ) - j))
    (hXn : ∀ j, X j < 0) (j1 : ℕ) (hY1 : 0 < Y j1) : False := by
  have h6 : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]; norm_num
  have hYp : ∀ n, 0 < Y (j1 + n) := by
    intro n
    induction n with
    | zero => simpa using hY1
    | succ n ih =>
      have := hκ (j1 + n)
      have e := rY (j1 + n)
      rw [show j1 + (n+1) = j1 + n + 1 from rfl, e]
      positivity
  have hXstep : ∀ m, -X (m+1) ≤ Real.exp (δ * (v m + τ m)) * (-X m) := by
    intro m
    have hk := mul_pos hδ (hκ m)
    rw [rX]; linarith
  have hXstep2 : ∀ m, -X (m+1) ≤ Real.exp 2 * (-X m) := fun m =>
    (hXstep m).trans (mul_le_mul_of_nonneg_right
      (E2_exp_le hδ hδ1 (by norm_num) (by linarith [(abs_le.mp (hv m)).2, hτ' m]))
      (neg_nonneg.mpr (hXn m).le))
  have hkX : ∀ m, δ * κ m ≤ Real.exp 2 * (-X m) := by
    intro m
    have h1 := mul_le_mul_of_nonneg_right
      (E2_exp_le hδ hδ1 (by norm_num) (show v m + τ m ≤ 2 by linarith [(abs_le.mp (hv m)).2, hτ' m]))
      (neg_nonneg.mpr (hXn m).le)
    have h2 := hXn (m+1)
    rw [rX] at h2
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 + (j1:ℝ) := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  obtain ⟨b, hb⟩ : ∃ b, b = Real.exp (-2) * δ * c1 / N := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have up : ∀ n : ℕ, b * Y (j1+1+n) ≤ (1 + (n:ℝ)) * (-X (j1+1+n)) := by
    intro n
    have hy : 0 < Y (j1+1+n) := by
      have := hYp (1+n); rwa [← add_assoc] at this
    have hk := kY (j1+1+n)
    rw [abs_of_pos hy] at hk
    have hx0 := hXn (j1+1+n)
    have h1 := E2_alg (N := N * (1 + (n:ℝ))) hδ (by positivity) hk (hkX _)
      (mul_nonneg (Real.exp_pos _).le (neg_nonneg.mpr hx0.le))
      (by rw [hN]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j1) (Nat.cast_nonneg (α := ℝ) n), Nat.cast_nonneg (α := ℝ) n])
    calc b * Y (j1+1+n) = Real.exp (-2) / N * (δ * c1 * Y (j1+1+n)) := by rw [hb]; ring
      _ ≤ Real.exp (-2) / N * (N * (1 + (n:ℝ)) * (Real.exp 2 * (-X (j1+1+n)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.exp (-2) * Real.exp 2) * ((1 + (n:ℝ)) * (-X (j1+1+n))) := by
          field_simp
      _ = _ := by rw [h6, one_mul]
  have lo : ∀ n : ℕ, b * (-X (j1+1+n)) ≤ (1 + (n:ℝ)) * Y (j1+1+n) := by
    intro n
    have e : j1+1+n = j1+n+1 := by omega
    rw [e]
    have hy := hYp n
    have hx0 := hXn (j1+n)
    have hk := kX (j1+n)
    rw [abs_of_neg hx0] at hk
    have hyk : δ * κ (j1+n) ≤ Y (j1+n+1) := by
      rw [rY]
      have : 0 < Real.exp (δ * (-v (j1+n) + τ (j1+n))) * Y (j1+n) := by positivity
      linarith
    have hy1 : 0 < Y (j1+n+1) := hYp (n+1)
    have h1 := E2_alg (N := N * (1 + (n:ℝ))) hδ (by positivity) hk hyk hy1.le
      (by rw [hN]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j1) (Nat.cast_nonneg (α := ℝ) n), Nat.cast_nonneg (α := ℝ) n])
    calc b * (-X (j1+n+1)) ≤ b * (Real.exp 2 * (-X (j1+n))) :=
          mul_le_mul_of_nonneg_left (hXstep2 _) hb0.le
      _ = (Real.exp (-2) * Real.exp 2) * (1 / N * (δ * c1 * (-X (j1+n)))) := by rw [hb]; ring
      _ = 1 / N * (δ * c1 * (-X (j1+n))) := by rw [h6, one_mul]
      _ ≤ 1 / N * (N * (1 + (n:ℝ)) * Y (j1+n+1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, ∀ n, L n = Real.log (Y (j1+1+n)) - Real.log (-X (j1+1+n)) :=
    ⟨_, fun n => rfl⟩
  have hYq : ∀ n, 0 < Y (j1+1+n) := by
    intro n
    have := hYp (1+n); rwa [← add_assoc] at this
  have hXq : ∀ n, 0 < -X (j1+1+n) := fun n => neg_pos.mpr (hXn _)
  have Lup : ∀ n : ℕ, L n ≤ Real.log (1 + (n:ℝ)) - Real.log b := by
    intro n
    have h1 := Real.log_le_log (mul_pos hb0 (hYq n)) (up n)
    rw [Real.log_mul hb0.ne' (hYq n).ne', Real.log_mul (by positivity) (hXq n).ne'] at h1
    rw [hL]; linarith
  have Llo : ∀ n : ℕ, Real.log b - Real.log (1 + (n:ℝ)) ≤ L n := by
    intro n
    have h1 := Real.log_le_log (mul_pos hb0 (hXq n)) (lo n)
    rw [Real.log_mul hb0.ne' (hXq n).ne', Real.log_mul (by positivity) (hYq n).ne'] at h1
    rw [hL]; linarith
  have Lst : ∀ n : ℕ, L n - 2 * δ * v (j1+1+n) ≤ L (n+1) := by
    intro n
    have h1 := Real.log_le_log (hXq (n+1)) (hXstep (j1+1+n))
    rw [Real.log_mul (Real.exp_pos _).ne' (hXq n).ne', Real.log_exp] at h1
    have hyk : Real.exp (δ * (-v (j1+1+n) + τ (j1+1+n))) * Y (j1+1+n) ≤ Y (j1+1+(n+1)) := by
      have e := rY (j1+1+n)
      have hk := mul_pos hδ (hκ (j1+1+n))
      rw [show j1+1+(n+1) = j1+1+n+1 from rfl, e]
      linarith
    have h2 := Real.log_le_log (mul_pos (Real.exp_pos _) (hYq n)) hyk
    rw [Real.log_mul (Real.exp_pos _).ne' (hYq n).ne', Real.log_exp] at h2
    rw [hL, hL]
    linarith
  have Lsum : ∀ j l : ℕ, j ≤ l → L j - 2 * δ * ∑ i ∈ Finset.Ico j l, v (j1+1+i) ≤ L l := by
    intro j l hjl
    induction l, hjl using Nat.le_induction with
    | base => simp
    | succ l hl ih =>
      rw [Finset.sum_Ico_succ_top hl]
      have := Lst l
      linarith
  obtain ⟨j, l, hjl, h1, h2⟩ := hdraw (j1+1) (80 / δ * (3 + 2 * |Real.log b|))
  have h3 := Lsum j l hjl.le
  have h4 := Lup l
  have h5 := Llo j
  have h7 : Real.log (1 + (j:ℝ)) ≤ Real.log (1 + (l:ℝ)) := by
    apply Real.log_le_log (by positivity)
    have : (j:ℝ) ≤ l := by exact_mod_cast hjl.le
    linarith
  have h8 : 0 ≤ Real.log (1 + (l:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have h9 := mul_le_mul_of_nonneg_left h2 hδ.le
  have h10 := mul_le_mul_of_nonneg_left h1 hδ.le
  have h11 : δ * (80 / δ * (3 + 2 * |Real.log b|) * (1 + Real.log (1 + (l:ℝ))))
      = 80 * ((3 + 2 * |Real.log b|) * (1 + Real.log (1 + (l:ℝ)))) := by
    field_simp
  rw [h11] at h10
  have h12 := neg_abs_le (Real.log b)
  have h13 := mul_nonneg (abs_nonneg (Real.log b)) h8
  nlinarith

theorem E2_core {δ c1 : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc1 : 0 < c1)
    {X Y T v τ Φ κ : ℕ → ℝ}
    (hT : ∀ j, 0 < T j) (hX : ∀ j, |X j| ≤ 20)
    (hv : ∀ j, |v j| ≤ 1) (hτ : ∀ j, -(1/5) ≤ τ j) (hτ' : ∀ j, τ j ≤ 1/10)
    (hΦ : ∀ j, τ j + 1/20 + (7/10 - v j)^2 ≤ Φ j)
    (rT : ∀ j, T (j+1) = Real.exp (δ * Φ j) * T j)
    (rX : ∀ j, X (j+1) = Real.exp (δ * (v j + τ j)) * X j + δ * κ j)
    (rY : ∀ j, Y (j+1) = Real.exp (δ * (-v j + τ j)) * Y j + δ * κ j)
    (kX : ∀ j : ℕ, c1 / (1 + (j:ℝ)) * |X j| ≤ κ j)
    (kY : ∀ j : ℕ, c1 / (1 + (j:ℝ)) * |Y j| ≤ κ j)
    (kT : ∀ j : ℕ, c1 / (1 + (j:ℝ)) * T j ≤ κ j)
    (hdraw : ∀ (J : ℕ) (C : ℝ), ∃ j l : ℕ, j < l ∧
      C * (1 + Real.log (1 + l)) ≤ (l : ℝ) - j ∧
      ∑ i ∈ Finset.Ico j l, v (J + i) ≤ -(1 / 160) * ((l : ℝ) - j))
    (hT0 : Tendsto T atTop (𝓝 0)) : False := by
  have hκ : ∀ j, 0 < κ j := by
    intro j
    have := hT j
    exact lt_of_lt_of_le (by positivity) (kT j)
  have hXn := E2_Xneg hδ hT hX hτ hΦ rT rX hκ hT0
  by_cases hY : ∀ j, Y j ≤ 0
  · exact E2_case2 hδ hδ1 hc1 hT hv hτ' hΦ rT rX rY hκ kT hXn hY
  · push Not at hY
    obtain ⟨j1, hj1⟩ := hY
    exact E2_case3 hδ hδ1 hc1 hv hτ' rX rY hκ kX kY hdraw hXn j1 hj1

theorem E2_sqrt_le_one {a : ℝ} (h : a ≤ 1) : Real.sqrt a ≤ 1 :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one, by rw [one_pow]; exact h⟩

theorem E2_M_le {k : ℝ → ℝ → ℝ → ℝ} {c δ : ℝ} (hk : KickOK k c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {S W v x y t : ℝ} (hS : 0 ≤ S) (hW : 0 ≤ W) (ht : 0 < t)
    (hsum : S + W + x ^ 2 + y ^ 2 + t = 1) (hv : v ^ 2 ≤ W) :
    Mf k δ S W v x y t ≤ 1 + 2 * (Real.exp 2 + 1) ^ 2 + Real.exp 2000000 := by
  have hv1 : |v| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg x, sq_nonneg y])
  have hx1 : |x| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg y])
  have hy1 : |y| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg x])
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
  obtain ⟨hv2, hv3⟩ := abs_le.mp hv1
  have hk0 := (hk.2.1 x y t).1
  have hk1 : k x y t ≤ 1 := by
    have h1 := (hk.2.1 x y t).2
    have h2 : Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2) ≤ 1 := by
      apply E2_sqrt_le_one
      nlinarith
    linarith
  have hdk : |δ * k x y t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hδ.le hk0)]
    nlinarith
  have gen : ∀ e z : ℝ, e ≤ 2 → |z| ≤ 1 →
      (Real.exp (δ * e) * z + δ * k x y t) ^ 2 ≤ (Real.exp 2 + 1) ^ 2 := by
    intro e z he hz
    have h1 := E2_exp_le hδ hδ1 (by norm_num) he
    apply sq_le_sq'
    · have := (abs_le.mp (show |Real.exp (δ * e) * z| ≤ Real.exp 2 by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        nlinarith [Real.exp_pos (δ * e), abs_nonneg z])).1
      linarith [(abs_le.mp hdk).1]
    · have := (abs_le.mp (show |Real.exp (δ * e) * z| ≤ Real.exp 2 by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        nlinarith [Real.exp_pos (δ * e), abs_nonneg z])).2
      linarith [(abs_le.mp hdk).2]
  have h1 := gen (A1 S W v) x (by unfold A1 tauF; linarith) hx1
  have h2 := gen (A2 S W v) y (by unfold A2 tauF; linarith) hy1
  have h3 : Real.exp (δ * Ph S W v) ≤ Real.exp 2000000 := by
    apply E2_exp_le hδ hδ1 (by norm_num)
    unfold Ph tauF
    have hW1 : W ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hS1 : S ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have : (W - S) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h4 : Real.exp (δ * Ph S W v) * t ≤ Real.exp 2000000 := by
    nlinarith [Real.exp_pos (δ * Ph S W v)]
  unfold Mf u1 u2
  nlinarith [sq_nonneg x, sq_nonneg y]

theorem E2_kick {k : ℝ → ℝ → ℝ → ℝ} {c δ : ℝ} (hk : KickOK k c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {S W v x y t : ℕ → ℝ} (h : Orb k δ S W v x y t) :
    ∃ c1 : ℝ, 0 < c1 ∧ ∀ j : ℕ,
      c1 / (1 + (j:ℝ)) * Real.sqrt (x j ^ 2 + y j ^ 2 + t j ^ 2) ≤ k (x j) (y j) (t j) := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 1 + 2 * (Real.exp 2 + 1) ^ 2 + Real.exp 2000000 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hBdef]; nlinarith [sq_nonneg (Real.exp 2 + 1), Real.exp_pos 2000000]
  have hMB : ∀ j, Mf k δ (S j) (W j) (v j) (x j) (y j) (t j) ≤ B := fun j => by
    rw [hBdef]
    exact E2_M_le hk hδ hδ1 (h.hS j) (h.hW j) (h.ht j) (h.hsum j) (h.hv j)
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have lt : ∀ j : ℕ, -Real.log (t j) ≤ |Real.log (t 0)| + j * (1 + Real.log B) := by
    intro j
    induction j with
    | zero => simpa using neg_le_abs (Real.log (t 0))
    | succ j ih =>
      have hM := h.hM j
      have ht := h.ht j
      have e := h.rt j
      have hl := Real.log_le_log hM (hMB j)
      have hP : -1 ≤ δ * Ph (S j) (W j) (v j) := by
        have h1 : -(3/20) ≤ Ph (S j) (W j) (v j) := by
          unfold Ph tauF
          nlinarith [sq_nonneg (7/10 - v j), sq_nonneg (W j - S j), h.hsum j, sq_nonneg (x j),
            sq_nonneg (y j)]
        nlinarith
      rw [e, Real.log_div (by positivity) hM.ne', Real.log_mul (Real.exp_pos _).ne' ht.ne',
        Real.log_exp]
      push_cast
      linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 + |Real.log (t 0)| + Real.log B := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨c / K, div_pos hk.1 hK0, fun j => ?_⟩
  have ht := h.ht j
  have hs := h.hsum j
  have hS := h.hS j
  have hW := h.hW j
  have hpos : 0 < x j ^ 2 + y j ^ 2 + t j ^ 2 := by positivity
  have ht1 : t j ≤ 1 := by nlinarith [sq_nonneg (x j), sq_nonneg (y j)]
  have hle1 : x j ^ 2 + y j ^ 2 + t j ^ 2 ≤ 1 := by nlinarith
  have h1 := hk.2.2 (x j) (y j) (t j) hpos (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (x j ^ 2 + y j ^ 2 + t j ^ 2) := ⟨_, rfl⟩
  rw [← hr] at h1 ⊢
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hpos
  have hr1 : r ≤ 1 := by rw [hr]; exact E2_sqrt_le_one hle1
  have hrt : t j ≤ r := by
    rw [hr]; apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg (x j), sq_nonneg (y j)]
  have hl1 : |Real.log r| ≤ -Real.log (t j) := by
    rw [abs_of_nonpos (Real.log_nonpos hr0.le hr1)]
    linarith [Real.log_le_log ht hrt]
  have hl2 : 1 + |Real.log r| ≤ K * (1 + (j:ℝ)) := by
    have := lt j
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    rw [hK]
    nlinarith [mul_nonneg hj (abs_nonneg (Real.log (t 0)))]
  refine le_trans ?_ h1
  have hc := hk.1
  calc c / K / (1 + (j:ℝ)) * r = c * r / (K * (1 + (j:ℝ))) := by field_simp
    _ ≤ c * r / (1 + |Real.log r|) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hl2

theorem E2_ratio {k : ℝ → ℝ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {S W v x y t T : ℕ → ℝ} (h : Orb k δ S W v x y t)
    (hbig : ∀ j, 1 / 400 < S j + W j)
    (hT : ∀ j, 0 < T j)
    (rT : ∀ j, T (j+1) = Real.exp (δ * Ph (S j) (W j) (v j)) * T j)
    (hT0 : Tendsto T atTop (𝓝 0)) (j : ℕ) : 1 / 1600 ≤ S j ∧ 1 / 1600 ≤ W j := by
  by_contra hcon
  have hPj : (S j + W j) ^ 2 ≤ 4 * (W j - S j) ^ 2 := by
    have hb := hbig j
    have hS := h.hS j
    have hW := h.hW j
    rcases not_and_or.mp hcon with h1 | h1
    · push Not at h1
      nlinarith [mul_nonneg (show 0 ≤ W j - 3 * S j by linarith) (show 0 ≤ 3 * W j - S j by linarith)]
    · push Not at h1
      nlinarith [mul_nonneg (show 0 ≤ S j - 3 * W j by linarith) (show 0 ≤ 3 * S j - W j by linarith)]
  have hiff : ∀ i, ((S (i+1) + W (i+1)) ^ 2 ≤ 4 * (W (i+1) - S (i+1)) ^ 2) ↔
      ((S i + W i) ^ 2 ≤ 4 * (W i - S i) ^ 2) := by
    intro i
    have hM := h.hM i
    rw [h.rS i, h.rW i, ← add_div, ← sub_div, div_pow, div_pow, ← mul_div_assoc,
      div_le_div_iff_of_pos_right (pow_pos hM 2)]
  have hall0 : ∀ i, ((S i + W i) ^ 2 ≤ 4 * (W i - S i) ^ 2) ↔
      ((S 0 + W 0) ^ 2 ≤ 4 * (W 0 - S 0) ^ 2) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact (hiff i).trans ih
  have hall : ∀ i, (S i + W i) ^ 2 ≤ 4 * (W i - S i) ^ 2 := fun i =>
    (hall0 i).mpr ((hall0 j).mp hPj)
  have hmono : ∀ i, T 0 ≤ T i := by
    intro i
    induction i with
    | zero => exact le_refl _
    | succ i ih =>
      refine ih.trans ?_
      rw [rT]
      apply le_mul_of_one_le_left (hT i).le
      apply Real.one_le_exp
      apply mul_nonneg hδ.le
      have hb := hbig i
      have h1 := hall i
      have h2 := h.hsum i
      have h3 := h.ht i
      unfold Ph tauF
      nlinarith [sq_nonneg (7/10 - v i), sq_nonneg (x i), sq_nonneg (y i)]
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hT0).2 _ (hT 0)).exists
  exact absurd (hmono n) (not_le.mpr hn)

theorem E2_main {k : ℝ → ℝ → ℝ → ℝ} {c δ : ℝ} (hk : KickOK k c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {S W v x y t : ℕ → ℝ} (h : Orb k δ S W v x y t)
    (hbig : ∀ j, 1 / 400 < S j + W j)
    (hdraw : (∀ j, 1 / 1600 ≤ S j ∧ 1 / 1600 ≤ W j) → ∀ (J : ℕ) (C : ℝ), ∃ j l : ℕ, j < l ∧
      C * (1 + Real.log (1 + l)) ≤ (l : ℝ) - j ∧
      ∑ i ∈ Finset.Ico j l, v (J + i) ≤ -(1 / 160) * ((l : ℝ) - j))
    (ht0 : Tendsto t atTop (𝓝 0)) : False := by
  obtain ⟨c1, hc1, hkick⟩ := E2_kick hk hδ hδ1 h
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, ∀ j, σ j = Real.sqrt (S j + W j) := ⟨_, fun j => rfl⟩
  have hσ2 : ∀ j, σ j ^ 2 = S j + W j := fun j => by
    rw [hσ]; exact Real.sq_sqrt (by linarith [hbig j])
  have hσ0 : ∀ j, 0 < σ j := fun j => by
    rw [hσ]; exact Real.sqrt_pos.mpr (by linarith [hbig j])
  have hσl : ∀ j, 1/20 ≤ σ j := fun j => by
    rw [hσ]; apply Real.le_sqrt_of_sq_le; linarith [hbig j]
  have hsw1 : ∀ j, S j + W j ≤ 1 := fun j => by
    nlinarith [h.hsum j, h.ht j, sq_nonneg (x j), sq_nonneg (y j)]
  have hσu : ∀ j, σ j ≤ 1 := fun j => by
    rw [hσ]; exact E2_sqrt_le_one (hsw1 j)
  have hσs : ∀ j, σ (j+1) = σ j / Real.sqrt (Mf k δ (S j) (W j) (v j) (x j) (y j) (t j)) := by
    intro j
    rw [hσ, hσ, h.rS j, h.rW j, ← add_div, Real.sqrt_div (by linarith [hbig j])]
  have hx1 : ∀ j, |x j| ≤ 1 := fun j => abs_le_one_iff_mul_self_le_one.mpr (by
    nlinarith [h.hsum j, h.ht j, h.hS j, h.hW j, sq_nonneg (y j)])
  have hv1 : ∀ j, |v j| ≤ 1 := fun j => abs_le_one_iff_mul_self_le_one.mpr (by
    nlinarith [h.hv j, hsw1 j, h.hS j])
  have hT : ∀ j, 0 < t j / σ j ^ 2 := fun j => div_pos (h.ht j) (pow_pos (hσ0 j) 2)
  have rT : ∀ j, t (j+1) / σ (j+1) ^ 2 =
      Real.exp (δ * Ph (S j) (W j) (v j)) * (t j / σ j ^ 2) := by
    intro j
    have hM := h.hM j
    have hs := hσ0 j
    rw [hσs, h.rt j, div_pow, Real.sq_sqrt hM.le]
    field_simp
  have hT0 : Tendsto (fun j => t j / σ j ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => 400 * t j) atTop (𝓝 0) := by simpa using ht0.const_mul 400
    refine squeeze_zero (fun j => (hT j).le) (fun j => ?_) h1
    rw [div_le_iff₀ (pow_pos (hσ0 j) 2), hσ2]
    nlinarith [h.ht j, hbig j]
  have hrat := E2_ratio (T := fun j => t j / σ j ^ 2) hδ h hbig hT rT hT0
  have kgen : ∀ (j : ℕ) (z : ℝ), z ≤ Real.sqrt (x j ^ 2 + y j ^ 2 + t j ^ 2) / σ j →
      c1 / 20 / (1 + (j:ℝ)) * z ≤ k (x j) (y j) (t j) / σ j := by
    intro j z hz
    have hs := hσ0 j
    have hr := Real.sqrt_nonneg (x j ^ 2 + y j ^ 2 + t j ^ 2)
    calc c1 / 20 / (1 + (j:ℝ)) * z
        ≤ c1 / 20 / (1 + (j:ℝ)) * (Real.sqrt (x j ^ 2 + y j ^ 2 + t j ^ 2) / σ j) :=
          mul_le_mul_of_nonneg_left hz (by positivity)
      _ = 1 / 20 * ((c1 / (1 + (j:ℝ)) * Real.sqrt (x j ^ 2 + y j ^ 2 + t j ^ 2)) / σ j) := by ring
      _ ≤ 1 * ((c1 / (1 + (j:ℝ)) * Real.sqrt (x j ^ 2 + y j ^ 2 + t j ^ 2)) / σ j) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ k (x j) (y j) (t j) / σ j := by
          rw [one_mul]
          exact div_le_div_of_nonneg_right (hkick j) hs.le
  refine E2_core (δ := δ) (c1 := c1 / 20 / 20) hδ hδ1 (by positivity)
    (X := fun j => x j / σ j) (Y := fun j => y j / σ j) (T := fun j => t j / σ j ^ 2) (v := v)
    (τ := fun j => tauF (S j) (W j)) (Φ := fun j => Ph (S j) (W j) (v j))
    (κ := fun j => k (x j) (y j) (t j) / σ j)
    hT ?_ hv1 ?_ ?_ ?_ rT ?_ ?_ ?_ ?_ ?_ (hdraw hrat) hT0
  · intro j
    show |x j / σ j| ≤ 20
    rw [abs_div, abs_of_pos (hσ0 j), div_le_iff₀ (hσ0 j)]
    linarith [hx1 j, hσl j]
  · intro j
    show -(1/5) ≤ tauF (S j) (W j)
    unfold tauF; linarith [hsw1 j]
  · intro j
    show tauF (S j) (W j) ≤ 1/10
    unfold tauF; linarith [hbig j]
  · intro j
    show tauF (S j) (W j) + 1/20 + (7/10 - v j)^2 ≤ Ph (S j) (W j) (v j)
    unfold Ph; linarith [sq_nonneg (W j - S j)]
  · intro j
    have hM := Real.sqrt_pos.mpr (h.hM j)
    have hs := hσ0 j
    show x (j+1) / σ (j+1) = Real.exp (δ * (v j + tauF (S j) (W j))) * (x j / σ j)
      + δ * (k (x j) (y j) (t j) / σ j)
    rw [hσs, h.rx j]
    unfold u1 A1
    field_simp
  · intro j
    have hM := Real.sqrt_pos.mpr (h.hM j)
    have hs := hσ0 j
    show y (j+1) / σ (j+1) = Real.exp (δ * (-v j + tauF (S j) (W j))) * (y j / σ j)
      + δ * (k (x j) (y j) (t j) / σ j)
    rw [hσs, h.ry j]
    unfold u2 A2
    field_simp
  · intro j
    have hs := hσ0 j
    have h1 := kgen j (|x j / σ j| / 20) (by
      rw [abs_div, abs_of_pos hs]
      have : |x j| ≤ Real.sqrt (x j ^ 2 + y j ^ 2 + t j ^ 2) := by
        apply Real.le_sqrt_of_sq_le; rw [sq_abs]; nlinarith [sq_nonneg (y j), sq_nonneg (t j)]
      have h2 := div_le_div_of_nonneg_right this hs.le
      have h3 : 0 ≤ |x j| / σ j := by positivity
      linarith)
    refine le_trans (le_of_eq ?_) h1
    ring
  · intro j
    have hs := hσ0 j
    have h1 := kgen j (|y j / σ j| / 20) (by
      rw [abs_div, abs_of_pos hs]
      have : |y j| ≤ Real.sqrt (x j ^ 2 + y j ^ 2 + t j ^ 2) := by
        apply Real.le_sqrt_of_sq_le; rw [sq_abs]; nlinarith [sq_nonneg (x j), sq_nonneg (t j)]
      have h2 := div_le_div_of_nonneg_right this hs.le
      have h3 : 0 ≤ |y j| / σ j := by positivity
      linarith)
    refine le_trans (le_of_eq ?_) h1
    ring
  · intro j
    have hs := hσ0 j
    have h1 := kgen j (t j / σ j ^ 2 / 20) (by
      have : t j ≤ Real.sqrt (x j ^ 2 + y j ^ 2 + t j ^ 2) := by
        apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg (x j), sq_nonneg (y j)]
      refine le_trans ?_ (div_le_div_of_nonneg_right this hs.le)
      have e : t j / σ j ^ 2 / 20 = (t j / σ j) * (1 / 20 / σ j) := by field_simp
      rw [e]
      apply mul_le_of_le_one_right (div_pos (h.ht j) hs).le
      rw [div_le_one hs]; exact hσl j)
    refine le_trans (le_of_eq ?_) h1
    ring

theorem no_escape {k : ℝ → ℝ → ℝ → ℝ} {c δ : ℝ} (hk : KickOK k c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {S W v x y t : ℕ → ℝ} (h : Orb k δ S W v x y t)
    (hbig : ∃ J : ℕ, ∀ j ≥ J, 1 / 400 < S j + W j)
    (hdraw : ∀ J : ℕ, (∀ j ≥ J, 1 / 1600 ≤ S j ∧ 1 / 1600 ≤ W j) → ∀ C : ℝ, ∃ j l : ℕ, j < l ∧
      C * (1 + Real.log (1 + l)) ≤ (l : ℝ) - j ∧ ∑ i ∈ Finset.Ico j l, v (J + i) ≤ -(1 / 160) * ((l : ℝ) - j)) :
    ¬ Tendsto t atTop (𝓝 0) := by
  intro ht
  obtain ⟨J0, hJ0⟩ := hbig
  have h' : Orb k δ (fun n => S (J0 + n)) (fun n => W (J0 + n)) (fun n => v (J0 + n))
      (fun n => x (J0 + n)) (fun n => y (J0 + n)) (fun n => t (J0 + n)) :=
    { hS := fun j => h.hS (J0 + j)
      hW := fun j => h.hW (J0 + j)
      ht := fun j => h.ht (J0 + j)
      hsum := fun j => h.hsum (J0 + j)
      hv := fun j => h.hv (J0 + j)
      hM := fun j => h.hM (J0 + j)
      rS := fun j => h.rS (J0 + j)
      rW := fun j => h.rW (J0 + j)
      rx := fun j => h.rx (J0 + j)
      ry := fun j => h.ry (J0 + j)
      rt := fun j => h.rt (J0 + j) }
  refine E2_main hk hδ hδ1 h' (fun j => hJ0 _ (Nat.le_add_right _ _)) ?_ ?_
  · intro H J C
    obtain ⟨j, l, h1, h2, h3⟩ := hdraw (J0 + J) (fun j hj => by
      have := H (j - J0)
      have e : J0 + (j - J0) = j := by omega
      simpa only [e] using this) C
    refine ⟨j, l, h1, h2, ?_⟩
    simpa only [add_assoc] using h3
  · have := (tendsto_add_atTop_iff_nat (f := t) J0).mpr ht
    simpa only [add_comm] using this


/-- the graph torus embedding -/
noncomputable def Pi6 (G : AddCircle (1 : ℝ) → ℂ) (q : AddCircle (1 : ℝ)) : E 6 :=
  (Real.sqrt 2)⁻¹ • !₂[(AddCircle.toCircle q : ℂ).re, (AddCircle.toCircle q : ℂ).im, (G q).re, (G q).im, 0, 0]

theorem F_nsq (z : ℂ) (h : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h1 := Complex.sq_norm z
  rw [Complex.normSq_apply, h] at h1
  nlinarith

theorem F_half : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem F_r_lo : (7 / 10 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
  have h := F_half
  have h0 : 0 < (Real.sqrt 2)⁻¹ := by positivity
  nlinarith

theorem F_r_hi : (Real.sqrt 2)⁻¹ ≤ (71 / 100 : ℝ) := by
  have h := F_half
  have h0 : 0 < (Real.sqrt 2)⁻¹ := by positivity
  nlinarith

section
variable (G : AddCircle (1 : ℝ) → ℂ) (q : AddCircle (1 : ℝ))
theorem F_c0 : Pi6 G q 0 = (Real.sqrt 2)⁻¹ * (AddCircle.toCircle q : ℂ).re := by simp [Pi6]
theorem F_c1 : Pi6 G q 1 = (Real.sqrt 2)⁻¹ * (AddCircle.toCircle q : ℂ).im := by simp [Pi6]
theorem F_c2 : Pi6 G q 2 = (Real.sqrt 2)⁻¹ * (G q).re := by simp [Pi6]
theorem F_c3 : Pi6 G q 3 = (Real.sqrt 2)⁻¹ * (G q).im := by simp [Pi6]
theorem F_c4 : Pi6 G q 4 = 0 := by simp [Pi6]
theorem F_c5 : Pi6 G q 5 = 0 := by simp [Pi6]

theorem F_SS : SS (Pi6 G q) = 1 / 2 := by
  have h := F_nsq (AddCircle.toCircle q : ℂ) (Circle.norm_coe _)
  have h2 := F_half
  unfold SS
  rw [F_c0, F_c1, mul_pow, mul_pow, h2]
  linarith

theorem F_WW (hG : ∀ q, ‖G q‖ = 1) : WW (Pi6 G q) = 1 / 2 := by
  have h := F_nsq (G q) (hG q)
  have h2 := F_half
  unfold WW
  rw [F_c2, F_c3, mul_pow, mul_pow, h2]
  linarith

theorem F_TT (hG : ∀ q, ‖G q‖ = 1) : TT (Pi6 G q) = 0 := by
  have h1 := F_SS G q
  have h2 := F_WW G q hG
  unfold SS at h1
  unfold WW at h2
  unfold TT
  rw [F_c4, F_c5]
  linarith
end

theorem Pi6_sphere (G : AddCircle (1 : ℝ) → ℂ) (hG : ∀ q, ‖G q‖ = 1) (q : AddCircle (1 : ℝ)) :
    Pi6 G q ∈ Metric.sphere (0 : E 6) 1 := by
  have h := F_TT G q hG
  unfold TT at h
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [Fin.sum_univ_six, Real.norm_eq_abs, sq_abs]
  linarith

theorem F_k0 (k : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (hk : KickOK k c) : k 0 0 0 = 0 := by
  have h := hk.2.1 0 0 0
  have h2 : Real.sqrt ((0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2) = 0 := by simp
  rw [h2] at h
  linarith [h.1, h.2]

theorem F_Hf (G : AddCircle (1 : ℝ) → ℂ) (hG : ∀ q, ‖G q‖ = 1) (q : AddCircle (1 : ℝ))
    (k : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (hk : KickOK k c) (δ : ℝ) : Hf k δ (Pi6 G q) = Pi6 G q := by
  have h0 := F_k0 k c hk
  have hu1 : U1 k δ (Pi6 G q) = 0 := by
    unfold U1 u1; rw [F_TT G q hG, F_c4, F_c5, h0]; ring
  have hu2 : U2 k δ (Pi6 G q) = 0 := by
    unfold U2 u2; rw [F_TT G q hG, F_c4, F_c5, h0]; ring
  have hM : MM k δ (Pi6 G q) = 1 := by
    have e1 : MM k δ (Pi6 G q) = SS (Pi6 G q) + WW (Pi6 G q) + U1 k δ (Pi6 G q) ^ 2 + U2 k δ (Pi6 G q) ^ 2
      + Real.exp (δ * Ph (SS (Pi6 G q)) (WW (Pi6 G q)) (Pi6 G q 2)) * TT (Pi6 G q) := rfl
    rw [e1, hu1, hu2, F_TT G q hG, F_SS, F_WW G q hG]; norm_num
  unfold Hf
  rw [hM, hu1, hu2, Real.sqrt_one, inv_one, one_smul]
  ext i
  fin_cases i
  · simp
  · simp
  · simp
  · simp
  · simpa using (F_c4 G q).symm
  · simpa using (F_c5 G q).symm

theorem F_tc (x : ℝ) : (AddCircle.toCircle (x : AddCircle (1 : ℝ)) : ℂ).re = Real.cos (2 * Real.pi * x) ∧
    (AddCircle.toCircle (x : AddCircle (1 : ℝ)) : ℂ).im = Real.sin (2 * Real.pi * x) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

theorem F_ex (p : ℝ) (z : ℂ) :
    (Complex.exp (2 * Real.pi * Complex.I * (p : ℝ)) * z).re =
      Real.cos (2 * Real.pi * p) * z.re - Real.sin (2 * Real.pi * p) * z.im ∧
    (Complex.exp (2 * Real.pi * Complex.I * (p : ℝ)) * z).im =
      Real.sin (2 * Real.pi * p) * z.re + Real.cos (2 * Real.pi * p) * z.im := by
  have h : (2 * Real.pi * Complex.I * (p : ℝ) : ℂ) = ((2 * Real.pi * p : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  constructor <;> ring

theorem F_ff (e : ℕ) (G : AddCircle (1 : ℝ) → ℂ) (hG : ∀ q, ‖G q‖ = 1) (x : ℝ)
    (hc : G ((x : AddCircle (1 : ℝ)) + (al e : AddCircle (1 : ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I * (ps e x : ℝ)) * G (x : AddCircle (1 : ℝ)))
    (g : ℝ → ℝ → ℝ)
    (hg : ∀ r x : ℝ, 1 / 40 ≤ r → g (r * Real.cos (2 * Real.pi * x)) (r * Real.sin (2 * Real.pi * x)) = ps e x)
    (k : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (hk : KickOK k c) (δ : ℝ) :
    ff k δ (al e) g (Pi6 G x) = Pi6 G ((x : AddCircle (1 : ℝ)) + (al e : AddCircle (1 : ℝ))) := by
  obtain ⟨t1, t2⟩ := F_tc x
  have t3 := F_tc (x + al e)
  rw [AddCircle.coe_add] at t3
  obtain ⟨t3, t4⟩ := t3
  rw [mul_add, Real.cos_add] at t3
  rw [mul_add, Real.sin_add] at t4
  obtain ⟨t5, t6⟩ := F_ex (ps e x) (G x)
  rw [← hc] at t5 t6
  have hr := F_r_lo
  have hgv : g (Pi6 G x 0) (Pi6 G x 1) = ps e x := by
    rw [F_c0, F_c1, t1, t2]; exact hg _ _ (by linarith)
  unfold ff
  rw [F_Hf G hG _ k c hk]
  unfold Rt
  rw [hgv]
  ext i
  fin_cases i
  · refine Eq.trans ?_ (F_c0 G _).symm
    simp only [t3, F_c0, F_c1, t1, t2, Fin.zero_eta, Matrix.cons_val_zero]; ring
  · refine Eq.trans ?_ (F_c1 G _).symm
    simp only [t4, F_c0, F_c1, t1, t2]; simp; ring
  · refine Eq.trans ?_ (F_c2 G _).symm
    simp only [t5, F_c2, F_c3]; simp; ring
  · refine Eq.trans ?_ (F_c3 G _).symm
    simp only [t6, F_c2, F_c3]; simp; ring
  · refine Eq.trans ?_ (F_c4 G _).symm
    simpa using F_c4 G x
  · refine Eq.trans ?_ (F_c5 G _).symm
    simpa using F_c5 G x

theorem F_vec {α : Type*} [MeasurableSpace α] (f : α → Fin 6 → ℝ) (h : ∀ i, Measurable fun a => f a i) :
    Measurable fun a => (WithLp.toLp 2 (f a) : E 6) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 h)

theorem F_Pi6_meas (G : AddCircle (1 : ℝ) → ℂ) (hGm : Measurable G) : Measurable (Pi6 G) := by
  have h1 : Measurable fun q : AddCircle (1 : ℝ) => (AddCircle.toCircle q : ℂ) :=
    (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable
  unfold Pi6
  refine Measurable.smul (f := fun _ : AddCircle (1 : ℝ) => (Real.sqrt 2)⁻¹) measurable_const (F_vec _ ?_)
  intro i
  fin_cases i
  · exact Complex.measurable_re.comp h1
  · exact Complex.measurable_im.comp h1
  · exact Complex.measurable_re.comp hGm
  · exact Complex.measurable_im.comp hGm
  · exact measurable_const
  · exact measurable_const

theorem F_cm (i : Fin 6) : Measurable fun y : E 6 => y i := by fun_prop

theorem F_ff_meas (k : ℝ → ℝ → ℝ → ℝ) (hkc : Continuous (fun p : ℝ × ℝ × ℝ => k p.1 p.2.1 p.2.2))
    (g : ℝ → ℝ → ℝ) (hgc : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) (δ a : ℝ) : Measurable (ff k δ a g) := by
  have c0 := F_cm 0
  have c1 := F_cm 1
  have c2 := F_cm 2
  have c3 := F_cm 3
  have c4 := F_cm 4
  have c5 := F_cm 5
  have hS : Measurable SS := by unfold SS; fun_prop
  have hW : Measurable WW := by unfold WW; fun_prop
  have hT : Measurable TT := by unfold TT; fun_prop
  have hK : Measurable fun y : E 6 => k (y 4) (y 5) (TT y) :=
    hkc.measurable.comp (c4.prodMk (c5.prodMk hT))
  have h1 : Measurable (U1 k δ) := by unfold U1 u1 A1 tauF; fun_prop
  have h2 : Measurable (U2 k δ) := by unfold U2 u2 A2 tauF; fun_prop
  have hM : Measurable (MM k δ) := by
    have e1 : MM k δ = fun y => SS y + WW y + U1 k δ y ^ 2 + U2 k δ y ^ 2
      + Real.exp (δ * Ph (SS y) (WW y) (y 2)) * TT y := rfl
    rw [e1]; unfold Ph tauF; fun_prop
  have hH : Measurable (Hf k δ) := by
    unfold Hf
    refine Measurable.smul hM.sqrt.inv (F_vec _ ?_)
    intro i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact h1
    · exact h2
  have hg : Measurable fun y : E 6 => g (y 0) (y 1) := hgc.measurable.comp (c0.prodMk c1)
  have hR : Measurable (Rt a g) := by
    unfold Rt
    refine F_vec _ ?_
    intro i
    fin_cases i
    · show Measurable fun y : E 6 => Real.cos (2 * Real.pi * a) * y 0 - Real.sin (2 * Real.pi * a) * y 1
      fun_prop
    · show Measurable fun y : E 6 => Real.sin (2 * Real.pi * a) * y 0 + Real.cos (2 * Real.pi * a) * y 1
      fun_prop
    · show Measurable fun y : E 6 => Real.cos (2 * Real.pi * g (y 0) (y 1)) * y 2 - Real.sin (2 * Real.pi * g (y 0) (y 1)) * y 3
      fun_prop
    · show Measurable fun y : E 6 => Real.sin (2 * Real.pi * g (y 0) (y 1)) * y 2 + Real.cos (2 * Real.pi * g (y 0) (y 1)) * y 3
      fun_prop
    · exact c4
    · exact c5
  exact hR.comp hH

theorem F_prob : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
  ⟨by rw [AddCircle.measure_univ, ENNReal.ofReal_one]⟩

theorem F_erg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α} {R : α → α} {p : α → β}
    {f : β → β} (hR : Ergodic R m) (hp : Measurable p) (hf : Measurable f)
    (h : ∀ᵐ a ∂m, f (p a) = p (R a)) : Ergodic f (m.map p) := by
  have hmp : MeasurePreserving p m (m.map p) := ⟨hp, rfl⟩
  refine { measurable := hf, map_eq := ?_, aeconst_set := ?_ }
  · rw [Measure.map_map hf hp]
    have h1 : m.map (f ∘ p) = m.map (p ∘ R) := Measure.map_congr h
    rw [h1, ← Measure.map_map hp hR.measurable, hR.map_eq]
  · intro s hs hfs
    rw [← hmp.aeconst_preimage hs.nullMeasurableSet]
    refine hR.quasiErgodic.aeconst_set₀ (hp hs).nullMeasurableSet ?_
    filter_upwards [h] with a ha
    apply propext
    show p (R a) ∈ s ↔ p a ∈ s
    rw [← ha]
    show p a ∈ f ⁻¹' s ↔ p a ∈ s
    rw [hfs]

theorem F_rot (a : ℝ) (h : Irrational a) : Ergodic (fun q : AddCircle (1 : ℝ) => q + (a : AddCircle (1 : ℝ))) volume := by
  refine AddCircle.ergodic_add_right.2 ?_
  rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
  intro r hr
  rw [div_one] at hr
  exact h ⟨r, hr⟩

theorem F_val (G : AddCircle (1 : ℝ) → ℂ) (hG : ∀ q, ‖G q‖ = 1) (q : AddCircle (1 : ℝ)) :
    |Ph (1 / 2) (1 / 2) (Pi6 G q 2)| ≤ 2 ∧
    Ph (1 / 2) (1 / 2) (Pi6 G q 2) ≤ -149 / 1000 + 3 * Set.indicator {q | G q ≠ 1} (fun _ => (1 : ℝ)) q := by
  have h1 := F_r_lo
  have h2 := F_r_hi
  have e1 : ∀ v, Ph (1 / 2) (1 / 2) v = -(3 / 20) + (7 / 10 - v) ^ 2 := by intro v; unfold Ph tauF; ring
  rw [F_c2, e1]
  have h3 : |(G q).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hG q).le
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  set r := (Real.sqrt 2)⁻¹
  have h6 : r * (G q).re ≤ 71 / 100 := by nlinarith
  have h7 : -(71 / 100) ≤ r * (G q).re := by nlinarith
  have h8 : -(3 / 20) + (7 / 10 - r * (G q).re) ^ 2 ≤ 2 := by nlinarith
  refine ⟨abs_le.2 ⟨by nlinarith [sq_nonneg (7 / 10 - r * (G q).re)], h8⟩, ?_⟩
  by_cases hq : G q = 1
  · rw [Set.indicator_of_notMem (by simpa using hq), hq, Complex.one_re]
    nlinarith
  · rw [Set.indicator_of_mem (by simpa using hq)]
    linarith

theorem F_int (G : AddCircle (1 : ℝ) → ℂ) (hGm : Measurable G) (hG : ∀ q, ‖G q‖ = 1)
    (hsmall : volume {q | G q ≠ 1} ≤ ENNReal.ofReal (1 / 1000))
    (δ : ℝ) (hδ : 0 < δ) (L : E 6 → ℝ)
    (hL : ∀ y : E 6, y 4 = 0 → y 5 = 0 → SS y = 1 / 2 → WW y = 1 / 2 → L y = δ * Ph (1 / 2) (1 / 2) (y 2)) :
    ∫ x, L x ∂(Measure.map (Pi6 G) volume) < 0 := by
  have := F_prob
  have hp := F_Pi6_meas G hGm
  have c0 := F_cm 0
  have c1 := F_cm 1
  have c2 := F_cm 2
  have c3 := F_cm 3
  have c4 := F_cm 4
  have c5 := F_cm 5
  have hS : Measurable SS := by unfold SS; fun_prop
  have hW : Measurable WW := by unfold WW; fun_prop
  have hL' : Measurable fun y : E 6 => δ * Ph (1 / 2) (1 / 2) (y 2) := by unfold Ph tauF; fun_prop
  have hK : ∀ᵐ y ∂(Measure.map (Pi6 G) volume), (y 4 = 0 ∧ y 5 = 0) ∧ SS y = 1 / 2 ∧ WW y = 1 / 2 := by
    rw [ae_map_iff hp.aemeasurable]
    · exact ae_of_all _ fun q => ⟨⟨F_c4 G q, F_c5 G q⟩, F_SS G q, F_WW G q hG⟩
    · exact ((measurableSet_eq_fun c4 measurable_const).inter (measurableSet_eq_fun c5 measurable_const)).inter
        ((measurableSet_eq_fun hS measurable_const).inter (measurableSet_eq_fun hW measurable_const))
  have h1 : ∫ x, L x ∂(Measure.map (Pi6 G) volume) = ∫ y, δ * Ph (1 / 2) (1 / 2) (y 2) ∂(Measure.map (Pi6 G) volume) := by
    refine integral_congr_ae ?_
    filter_upwards [hK] with y hy
    exact hL y hy.1.1 hy.1.2 hy.2.1 hy.2.2
  rw [h1, integral_map hp.aemeasurable hL'.aestronglyMeasurable]
  have hB : MeasurableSet {q | G q ≠ 1} := (measurableSet_eq_fun hGm measurable_const).compl
  have i1 : Integrable (fun q => δ * Ph (1 / 2) (1 / 2) (Pi6 G q 2)) (volume : Measure (AddCircle (1 : ℝ))) := by
    refine Integrable.of_bound (hL'.comp hp).aestronglyMeasurable (δ * 2) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (F_val G hG q).1 hδ.le
  have i2 : Integrable (Set.indicator {q | G q ≠ 1} (fun _ => (1 : ℝ))) (volume : Measure (AddCircle (1 : ℝ))) :=
    (integrable_const (1 : ℝ)).indicator hB
  have i3 := ((integrable_const (μ := (volume : Measure (AddCircle (1 : ℝ)))) (-149 / 1000 : ℝ)).add (i2.const_mul 3)).const_mul δ
  have hr : (volume : Measure (AddCircle (1 : ℝ))).real {q | G q ≠ 1} ≤ 1 / 1000 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) hsmall
  have h2 := integral_mono i1 i3 (fun q => mul_le_mul_of_nonneg_left (F_val G hG q).2 hδ.le)
  refine lt_of_le_of_lt h2 ?_
  have h3 : ∫ q, δ * ((-149 / 1000 : ℝ) + 3 * Set.indicator {q | G q ≠ 1} (fun _ => (1 : ℝ)) q) ∂(volume : Measure (AddCircle (1 : ℝ)))
      = δ * (-149 / 1000 + 3 * (volume : Measure (AddCircle (1 : ℝ))).real {q | G q ≠ 1}) := by
    rw [integral_const_mul, integral_add (integrable_const _) (i2.const_mul 3), integral_const_mul,
      integral_indicator_const _ hB]
    simp
  refine lt_of_eq_of_lt h3 ?_
  exact mul_neg_of_pos_of_neg hδ (by linarith)

theorem graph_measure (e : ℕ) (G : AddCircle (1 : ℝ) → ℂ) (hGm : Measurable G) (hG : ∀ q, ‖G q‖ = 1)
    (hcoc : ∀ᵐ q : AddCircle (1 : ℝ), ∀ x : ℝ, (x : AddCircle (1 : ℝ)) = q →
      G (q + (al e : AddCircle (1 : ℝ))) = Complex.exp (2 * Real.pi * Complex.I * (ps e x : ℝ)) * G q)
    (hsmall : volume {q | G q ≠ 1} ≤ ENNReal.ofReal (1 / 1000))
    (hirr : Irrational (al e))
    (g : ℝ → ℝ → ℝ) (hgc : ContDiff ℝ 1 (fun p : ℝ × ℝ => g p.1 p.2))
    (hg : ∀ r x : ℝ, 1 / 40 ≤ r → g (r * Real.cos (2 * Real.pi * x)) (r * Real.sin (2 * Real.pi * x)) = ps e x)
    (k : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (hk : KickOK k c) (hkc : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => k p.1 p.2.1 p.2.2))
    (δ : ℝ) (hδ : 0 < δ) (L : E 6 → ℝ)
    (hL : ∀ y : E 6, y 4 = 0 → y 5 = 0 → SS y = 1 / 2 → WW y = 1 / 2 → L y = δ * Ph (1 / 2) (1 / 2) (y 2)) :
    IsProbabilityMeasure (Measure.map (Pi6 G) volume) ∧
    (∀ᵐ x ∂(Measure.map (Pi6 G) volume), x ∈ Metric.sphere (0 : E 6) 1) ∧
    Ergodic (ff k δ (al e) g) (Measure.map (Pi6 G) volume) ∧
    ∫ x, L x ∂(Measure.map (Pi6 G) volume) < 0 := by
  have := F_prob
  have hp := F_Pi6_meas G hGm
  refine ⟨Measure.isProbabilityMeasure_map hp.aemeasurable, ?_, ?_, F_int G hGm hG hsmall δ hδ L hL⟩
  · exact (ae_map_iff (p := fun x : E 6 => x ∈ Metric.sphere (0 : E 6) 1) hp.aemeasurable
      Metric.isClosed_sphere.measurableSet).2 (ae_of_all _ (Pi6_sphere G hG))
  · refine F_erg (F_rot (al e) hirr) hp (F_ff_meas k hkc.continuous g hgc.continuous δ (al e)) ?_
    filter_upwards [hcoc] with q hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact F_ff e G hG x (hq x rfl) g hg k c hk δ


lemma G_Rt (a : ℝ) (g : ℝ → ℝ → ℝ) (w : E 6) :
    ‖Rt a g w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0 : Rt a g w 0 = Real.cos (2 * Real.pi * a) * w 0 - Real.sin (2 * Real.pi * a) * w 1 := rfl
  have h1 : Rt a g w 1 = Real.sin (2 * Real.pi * a) * w 0 + Real.cos (2 * Real.pi * a) * w 1 := rfl
  have h2 : Rt a g w 2 = Real.cos (2 * Real.pi * g (w 0) (w 1)) * w 2 - Real.sin (2 * Real.pi * g (w 0) (w 1)) * w 3 := rfl
  have h3 : Rt a g w 3 = Real.sin (2 * Real.pi * g (w 0) (w 1)) * w 2 + Real.cos (2 * Real.pi * g (w 0) (w 1)) * w 3 := rfl
  have h4 : Rt a g w 4 = w 4 := rfl
  have h5 : Rt a g w 5 = w 5 := rfl
  rw [h0, h1, h2, h3, h4, h5]
  linear_combination (w 0 ^ 2 + w 1 ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * a) +
    (w 2 ^ 2 + w 3 ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * g (w 0) (w 1))

lemma G_norm (k : ℝ → ℝ → ℝ → ℝ) (δ a : ℝ) (g : ℝ → ℝ → ℝ) (z : E 6) (hM : 0 < MM k δ z) :
    ‖ff k δ a g z‖ ^ 2 = 1 - Real.exp (δ * Ph (SS z) (WW z) (z 2)) * TT z / MM k δ z := by
  unfold ff
  rw [G_Rt]
  have h0 : Hf k δ z 0 = (Real.sqrt (MM k δ z))⁻¹ * z 0 := rfl
  have h1 : Hf k δ z 1 = (Real.sqrt (MM k δ z))⁻¹ * z 1 := rfl
  have h2 : Hf k δ z 2 = (Real.sqrt (MM k δ z))⁻¹ * z 2 := rfl
  have h3 : Hf k δ z 3 = (Real.sqrt (MM k δ z))⁻¹ * z 3 := rfl
  have h4 : Hf k δ z 4 = (Real.sqrt (MM k δ z))⁻¹ * U1 k δ z := rfl
  have h5 : Hf k δ z 5 = (Real.sqrt (MM k δ z))⁻¹ * U2 k δ z := rfl
  rw [h0, h1, h2, h3, h4, h5]
  simp only [mul_pow, inv_pow, Real.sq_sqrt hM.le]
  have hMe : MM k δ z = z 0 ^ 2 + z 1 ^ 2 + (z 2 ^ 2 + z 3 ^ 2) + U1 k δ z ^ 2 + U2 k δ z ^ 2 +
    Real.exp (δ * Ph (SS z) (WW z) (z 2)) * TT z := rfl
  have hne := hM.ne'
  field_simp
  linear_combination -hMe

theorem normal_mult (k : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (hk : KickOK k c) (δ a : ℝ) (g : ℝ → ℝ → ℝ) (y : E 6)
    (hy4 : y 4 = 0) (hy5 : y 5 = 0) (hS : SS y = 1 / 2) (hW : WW y = 1 / 2)
    (hd : ContDiffAt ℝ 1 (ff k δ a g) y) :
    logNormalMultiplier (ff k δ a g) y = δ * Ph (1 / 2) (1 / 2) (y 2) := by
  have hdiff : DifferentiableAt ℝ (ff k δ a g) y := hd.differentiableAt (by simp)
  have hSe : y 0 ^ 2 + y 1 ^ 2 = 1 / 2 := hS
  have hWe : y 2 ^ 2 + y 3 ^ 2 = 1 / 2 := hW
  have hny : ‖y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hy4, hy5]
    linear_combination hSe + hWe
  have hmem : y ∈ Metric.closedBall (0 : E 6) 1 := by
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg y]
  have hU : UniqueDiffWithinAt ℝ (Metric.closedBall (0 : E 6) 1) y := by
    refine uniqueDiffOn_convex (convex_closedBall 0 1) ?_ y hmem
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, Metric.mem_ball_self one_pos⟩
  have hfd : fderivWithin ℝ (ff k δ a g) (Metric.closedBall 0 1) y = fderiv ℝ (ff k δ a g) y :=
    hdiff.fderivWithin hU
  -- the segment
  have hz : ∀ (u : ℝ) (i : Fin 6), (y + u • y) i = (1 + u) * y i := by
    intro u i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hSz : ∀ u : ℝ, SS (y + u • y) = (1 + u) ^ 2 / 2 := by
    intro u
    unfold SS
    rw [hz, hz]
    linear_combination (1 + u) ^ 2 * hSe
  have hWz : ∀ u : ℝ, WW (y + u • y) = (1 + u) ^ 2 / 2 := by
    intro u
    unfold WW
    rw [hz, hz]
    linear_combination (1 + u) ^ 2 * hWe
  have hTz : ∀ u : ℝ, TT (y + u • y) = -2 * u - u ^ 2 := by
    intro u
    unfold TT
    rw [hz, hz, hz, hz, hz, hz, hy4, hy5]
    linear_combination -(1 + u) ^ 2 * hSe - (1 + u) ^ 2 * hWe
  have hMz : ∀ u : ℝ, MM k δ (y + u • y) = (1 + u) ^ 2 / 2 + (1 + u) ^ 2 / 2 +
      (δ * k 0 0 (-2 * u - u ^ 2)) ^ 2 + (δ * k 0 0 (-2 * u - u ^ 2)) ^ 2 +
      Real.exp (δ * Ph ((1 + u) ^ 2 / 2) ((1 + u) ^ 2 / 2) ((1 + u) * y 2)) * (-2 * u - u ^ 2) := by
    intro u
    unfold MM Mf u1 u2
    rw [hSz, hWz, hTz, hz, hz, hz, hy4, hy5]
    simp only [mul_zero, zero_add]
  have ht0 : Tendsto (fun u : ℝ => -2 * u - u ^ 2) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun u : ℝ => -2 * u - u ^ 2) := by fun_prop
    simpa using this.tendsto 0
  have hk0 : Tendsto (fun u : ℝ => k 0 0 (-2 * u - u ^ 2)) (𝓝 0) (𝓝 0) := by
    have hb : Tendsto (fun u : ℝ => 1 / 100 * Real.sqrt (0 ^ 2 + 0 ^ 2 + (-2 * u - u ^ 2) ^ 2)) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun u : ℝ => 1 / 100 * Real.sqrt (0 ^ 2 + 0 ^ 2 + (-2 * u - u ^ 2) ^ 2)) := by
        fun_prop
      simpa using this.tendsto 0
    exact squeeze_zero (fun u => (hk.2.1 0 0 _).1) (fun u => (hk.2.1 0 0 _).2) hb
  have hexp : Tendsto (fun u : ℝ => Real.exp (δ * Ph ((1 + u) ^ 2 / 2) ((1 + u) ^ 2 / 2) ((1 + u) * y 2)))
      (𝓝 0) (𝓝 (Real.exp (δ * Ph (1 / 2) (1 / 2) (y 2)))) := by
    have : Continuous (fun u : ℝ => Real.exp (δ * Ph ((1 + u) ^ 2 / 2) ((1 + u) ^ 2 / 2) ((1 + u) * y 2))) := by
      unfold Ph tauF
      fun_prop
    simpa using this.tendsto 0
  have hMlim : Tendsto (fun u : ℝ => MM k δ (y + u • y)) (𝓝 0) (𝓝 1) := by
    simp only [hMz]
    have h1 : Tendsto (fun u : ℝ => (1 + u) ^ 2 / 2 + (1 + u) ^ 2 / 2) (𝓝 0) (𝓝 1) := by
      have : Continuous (fun u : ℝ => (1 + u) ^ 2 / 2 + (1 + u) ^ 2 / 2) := by fun_prop
      exact this.tendsto' 0 1 (by norm_num)
    have h2 : Tendsto (fun u : ℝ => (δ * k 0 0 (-2 * u - u ^ 2)) ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (hk0.const_mul δ).pow 2
    have h3 := ((h1.add h2).add h2).add (hexp.mul ht0)
    simpa using h3
  have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < MM k δ (y + u • y) := hMlim.eventually (lt_mem_nhds one_pos)
  have hN0 : ‖ff k δ a g (y + (0 : ℝ) • y)‖ ^ 2 = 1 := by
    rw [G_norm k δ a g _ hpos.self_of_nhds, hTz]
    simp
  -- derivative along the segment
  have hcurve : HasDerivAt (fun u : ℝ => y + u • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add y
  have hL : HasFDerivAt (ff k δ a g) (fderiv ℝ (ff k δ a g) y) (y + (0 : ℝ) • y) := by
    simpa using hdiff.hasFDerivAt
  have hgen : ∀ (F : E 6 → E 6) (L : E 6 →L[ℝ] E 6), HasFDerivAt F L (y + (0 : ℝ) • y) →
      HasDerivAt (fun u : ℝ => F (y + u • y)) (L y) 0 :=
    fun F L h => h.comp_hasDerivAt (0 : ℝ) hcurve
  have hcomp : HasDerivAt (fun u : ℝ => ff k δ a g (y + u • y)) (fderiv ℝ (ff k δ a g) y y) 0 :=
    hgen _ _ hL
  have hN := hcomp.norm_sq
  have hslope := hasDerivAt_iff_tendsto_slope.mp hN
  have hlim : Tendsto (slope (fun u : ℝ => ‖ff k δ a g (y + u • y)‖ ^ 2) 0) (𝓝[≠] 0)
      (𝓝 (Real.exp (δ * Ph (1 / 2) (1 / 2) (y 2)) * 2 / 1)) := by
    have h2 : Tendsto (fun u : ℝ => 2 + u) (𝓝 0) (𝓝 2) := by
      have : Continuous (fun u : ℝ => 2 + u) := by fun_prop
      simpa using this.tendsto 0
    have h3 := ((hexp.mul h2).div hMlim one_ne_zero).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hpos] with u hu hMu
    have hu0 : u ≠ 0 := hu
    have hMne := hMu.ne'
    simp only [Pi.div_apply]
    rw [slope_def_field, hN0, G_norm k δ a g _ hMu, hTz, hSz, hWz, hz]
    field_simp
    ring
  have hkey := tendsto_nhds_unique hslope hlim
  have hin : inner ℝ (ff k δ a g y) (fderiv ℝ (ff k δ a g) y y) =
      Real.exp (δ * Ph (1 / 2) (1 / 2) (y 2)) := by
    simp only [zero_smul, add_zero] at hkey
    linarith
  unfold logNormalMultiplier
  rw [hfd, hin, abs_of_pos (Real.exp_pos _), Real.log_exp]


theorem H_nsq (y : E 6) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_six, Real.norm_eq_abs, sq_abs]

theorem H_TT (y : E 6) : TT y = 1 - ‖y‖ ^ 2 := by rw [H_nsq]; rfl

theorem H_ball (y : E 6) : y ∈ Metric.ball (0 : E 6) 1 ↔ 0 < TT y := by
  rw [mem_ball_zero_iff, H_TT]
  constructor
  · intro h; nlinarith [norm_nonneg y]
  · intro h; nlinarith [norm_nonneg y]

theorem H_cball (y : E 6) : y ∈ Metric.closedBall (0 : E 6) 1 ↔ 0 ≤ TT y := by
  rw [mem_closedBall_zero_iff, H_TT]
  constructor
  · intro h; nlinarith [norm_nonneg y]
  · intro h; nlinarith [norm_nonneg y]

theorem H_sphere (y : E 6) : y ∈ Metric.sphere (0 : E 6) 1 ↔ TT y = 0 := by
  rw [mem_sphere_zero_iff_norm, H_TT]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have h1 : (‖y‖ - 1) * (‖y‖ + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · linarith [norm_nonneg y]

theorem H_c0 (k δ y) : Hf k δ y 0 = (Real.sqrt (MM k δ y))⁻¹ * y 0 := by simp [Hf]
theorem H_c1 (k δ y) : Hf k δ y 1 = (Real.sqrt (MM k δ y))⁻¹ * y 1 := by simp [Hf]
theorem H_c2 (k δ y) : Hf k δ y 2 = (Real.sqrt (MM k δ y))⁻¹ * y 2 := by simp [Hf]
theorem H_c3 (k δ y) : Hf k δ y 3 = (Real.sqrt (MM k δ y))⁻¹ * y 3 := by simp [Hf]
theorem H_c4 (k δ y) : Hf k δ y 4 = (Real.sqrt (MM k δ y))⁻¹ * U1 k δ y := by simp [Hf]
theorem H_c5 (k δ y) : Hf k δ y 5 = (Real.sqrt (MM k δ y))⁻¹ * U2 k δ y := by simp [Hf]

theorem H_inv_sq {M : ℝ} (h : 0 < M) : ((Real.sqrt M)⁻¹) ^ 2 = M⁻¹ := by
  rw [inv_pow, Real.sq_sqrt h.le]

theorem H_SSf (k δ y) (h : 0 < MM k δ y) : SS (Hf k δ y) = SS y / MM k δ y := by
  unfold SS; rw [H_c0, H_c1, mul_pow, mul_pow, H_inv_sq h]; field_simp
theorem H_WWf (k δ y) (h : 0 < MM k δ y) : WW (Hf k δ y) = WW y / MM k δ y := by
  unfold WW; rw [H_c2, H_c3, mul_pow, mul_pow, H_inv_sq h]; field_simp
theorem H_TTf (k δ y) (h : 0 < MM k δ y) :
    TT (Hf k δ y) = Real.exp (δ * Ph (SS y) (WW y) (y 2)) * TT y / MM k δ y := by
  have h1 : MM k δ y = y 0 ^ 2 + y 1 ^ 2 + (y 2 ^ 2 + y 3 ^ 2) + (U1 k δ y) ^ 2 + (U2 k δ y) ^ 2
      + Real.exp (δ * Ph (SS y) (WW y) (y 2)) * TT y := rfl
  have h2 : TT (Hf k δ y) = 1 - (Hf k δ y 0 ^ 2 + Hf k δ y 1 ^ 2 + Hf k δ y 2 ^ 2 + Hf k δ y 3 ^ 2
      + Hf k δ y 4 ^ 2 + Hf k δ y 5 ^ 2) := rfl
  rw [h2, H_c0, H_c1, H_c2, H_c3, H_c4, H_c5]
  simp only [mul_pow, H_inv_sq h]
  rw [eq_div_iff h.ne']
  have h3 : (MM k δ y)⁻¹ * MM k δ y = 1 := inv_mul_cancel₀ h.ne'
  linear_combination (-(y 0 ^ 2 + y 1 ^ 2 + (y 2 ^ 2 + y 3 ^ 2) + (U1 k δ y) ^ 2 + (U2 k δ y) ^ 2)) * h3 + h1

theorem H_zero (k) (y : E 6) : Hf k 0 y = y := by
  have h : MM k 0 y = 1 := by
    simp only [MM, Mf, u1, u2, SS, WW, TT, zero_mul, Real.exp_zero]; ring
  ext i
  fin_cases i <;> simp [Hf, h, U1, U2, u1, u2]

theorem H_MM_smooth (k : ℝ → ℝ → ℝ → ℝ) (hk : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => k p.1 p.2.1 p.2.2)) :
    ContDiff ℝ 1 (fun p : ℝ × E 6 => MM k p.1 p.2) ∧ ContDiff ℝ 1 (fun p : ℝ × E 6 => U1 k p.1 p.2) ∧
    ContDiff ℝ 1 (fun p : ℝ × E 6 => U2 k p.1 p.2) := by
  have hc : ∀ i : Fin 6, ContDiff ℝ 1 (fun p : ℝ × E 6 => p.2 i) := by
    intro i
    exact (contDiff_euclidean.1 (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E 6) (n := 1))) i
  have hd : ContDiff ℝ 1 (fun p : ℝ × E 6 => p.1) := contDiff_fst
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  have h5 := hc 5
  have hS : ContDiff ℝ 1 (fun p : ℝ × E 6 => SS p.2) := by unfold SS; fun_prop
  have hW : ContDiff ℝ 1 (fun p : ℝ × E 6 => WW p.2) := by unfold WW; fun_prop
  have hT : ContDiff ℝ 1 (fun p : ℝ × E 6 => TT p.2) := by unfold TT; fun_prop
  have hK : ContDiff ℝ 1 (fun p : ℝ × E 6 => k (p.2 4) (p.2 5) (TT p.2)) :=
    hk.comp (h4.prodMk (h5.prodMk hT))
  have hU1 : ContDiff ℝ 1 (fun p : ℝ × E 6 => U1 k p.1 p.2) := by
    unfold U1 u1 A1 tauF; fun_prop
  have hU2 : ContDiff ℝ 1 (fun p : ℝ × E 6 => U2 k p.1 p.2) := by
    unfold U2 u2 A2 tauF; fun_prop
  refine ⟨?_, hU1, hU2⟩
  have : (fun p : ℝ × E 6 => MM k p.1 p.2) = fun p : ℝ × E 6 => SS p.2 + WW p.2 + (U1 k p.1 p.2) ^ 2 + (U2 k p.1 p.2) ^ 2
      + Real.exp (p.1 * Ph (SS p.2) (WW p.2) (p.2 2)) * TT p.2 := rfl
  rw [this]
  unfold Ph tauF
  fun_prop

theorem H_smooth (k : ℝ → ℝ → ℝ → ℝ) (hk : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => k p.1 p.2.1 p.2.2))
    (p : ℝ × E 6) (hp : 0 < MM k p.1 p.2) : ContDiffAt ℝ 1 (fun p : ℝ × E 6 => Hf k p.1 p.2) p := by
  obtain ⟨hM, hU1, hU2⟩ := H_MM_smooth k hk
  have hc : ∀ i : Fin 6, ContDiff ℝ 1 (fun p : ℝ × E 6 => p.2 i) := by
    intro i
    exact (contDiff_euclidean.1 (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E 6) (n := 1))) i
  have hs : ContDiffAt ℝ 1 (fun p : ℝ × E 6 => (Real.sqrt (MM k p.1 p.2))⁻¹) p :=
    (hM.contDiffAt.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
  unfold Hf
  refine hs.smul ?_
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · simpa using (hc 0).contDiffAt
  · simpa using (hc 1).contDiffAt
  · simpa using (hc 2).contDiffAt
  · simpa using (hc 3).contDiffAt
  · simpa using hU1.contDiffAt
  · simpa using hU2.contDiffAt

theorem H_family (k : ℝ → ℝ → ℝ → ℝ) (hk : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => k p.1 p.2.1 p.2.2)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ y ∈ Metric.closedBall (0 : E 6) 1, 0 < MM k δ y ∧ ContDiffAt ℝ 1 (Hf k δ) y ∧
      ‖fderiv ℝ (Hf k δ) y - ContinuousLinearMap.id ℝ (E 6)‖ ≤ 1 / 2 := by
  have key : ∀ᶠ δ : ℝ in 𝓝 0, ∀ y ∈ Metric.closedBall (0 : E 6) 1, 0 < MM k δ y ∧
      ‖(fderiv ℝ (fun p : ℝ × E 6 => Hf k p.1 p.2) (δ, y)).comp (ContinuousLinearMap.inr ℝ ℝ (E 6))
        - ContinuousLinearMap.id ℝ (E 6)‖ < 1 / 2 := by
    apply IsCompact.eventually_forall_of_forall_eventually (isCompact_closedBall _ _)
    intro y _
    have hM1 : MM k 0 y = 1 := by
      simp only [MM, Mf, u1, u2, SS, WW, TT, zero_mul, Real.exp_zero]; ring
    have hMpos : 0 < MM k ((0 : ℝ), y).1 ((0 : ℝ), y).2 := by simp [hM1]
    have e1 : ∀ᶠ z : ℝ × E 6 in 𝓝 (0, y), 0 < MM k z.1 z.2 :=
      ((H_MM_smooth k hk).1.continuous.continuousAt).eventually (lt_mem_nhds hMpos)
    have hs := H_smooth k hk (0, y) hMpos
    have hcf : ContinuousAt (fderiv ℝ (fun p : ℝ × E 6 => Hf k p.1 p.2)) (0, y) :=
      (hs.fderiv_right (m := 0) (by norm_num)).continuousAt
    have hdiff := hs.differentiableAt (by norm_num)
    have hval : (fderiv ℝ (fun p : ℝ × E 6 => Hf k p.1 p.2) (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ (E 6))
        = ContinuousLinearMap.id ℝ (E 6) := by
      have h1 : HasFDerivAt (fun z : E 6 => Hf k 0 z)
          ((fderiv ℝ (fun p : ℝ × E 6 => Hf k p.1 p.2) (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ (E 6))) y :=
        HasFDerivAt.comp (g := fun p : ℝ × E 6 => Hf k p.1 p.2) (f := fun z : E 6 => ((0 : ℝ), z)) y
          hdiff.hasFDerivAt (hasFDerivAt_prodMk_right 0 y)
      have h2 : (fun z : E 6 => Hf k 0 z) = id := by funext z; exact H_zero k z
      rw [h2] at h1
      exact h1.unique (hasFDerivAt_id y)
    have hcont : ContinuousAt (fun p : ℝ × E 6 => ‖(fderiv ℝ (fun p : ℝ × E 6 => Hf k p.1 p.2) p).comp
        (ContinuousLinearMap.inr ℝ ℝ (E 6)) - ContinuousLinearMap.id ℝ (E 6)‖) (0, y) :=
      ((hcf.clm_comp continuousAt_const).sub continuousAt_const).norm
    have h0 : ‖(fderiv ℝ (fun p : ℝ × E 6 => Hf k p.1 p.2) (0, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (E 6)) - ContinuousLinearMap.id ℝ (E 6)‖ < 1 / 2 := by rw [hval]; simp
    have e2 := hcont.eventually (Iio_mem_nhds h0)
    filter_upwards [e1, e2] with z h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨min (r / 2) 1, by positivity, min_le_right _ _, ?_⟩
  have hδ : dist (min (r / 2) 1) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  intro y hy
  obtain ⟨h1, h2⟩ := hball hδ y hy
  set δ := min (r / 2) 1
  have hs := H_smooth k hk (δ, y) h1
  have hi : ContDiffAt ℝ 1 (fun z : E 6 => (δ, z)) y := contDiffAt_const.prodMk contDiffAt_id
  refine ⟨h1, ContDiffAt.comp (g := fun p : ℝ × E 6 => Hf k p.1 p.2) (f := fun z : E 6 => (δ, z)) y hs hi, ?_⟩
  have h3 : HasFDerivAt (fun z : E 6 => Hf k δ z)
      ((fderiv ℝ (fun p : ℝ × E 6 => Hf k p.1 p.2) (δ, y)).comp (ContinuousLinearMap.inr ℝ ℝ (E 6))) y :=
    HasFDerivAt.comp (g := fun p : ℝ × E 6 => Hf k p.1 p.2) (f := fun z : E 6 => (δ, z)) y
      (hs.differentiableAt (by norm_num)).hasFDerivAt (hasFDerivAt_prodMk_right δ y)
  have h4 : fderiv ℝ (Hf k δ) y = _ := h3.fderiv
  rw [h4]
  exact h2.le


noncomputable def Ri (a : ℝ) (g : ℝ → ℝ → ℝ) (y : E 6) : E 6 :=
  let p := Real.cos (2 * Real.pi * a) * y 0 + Real.sin (2 * Real.pi * a) * y 1
  let q := -Real.sin (2 * Real.pi * a) * y 0 + Real.cos (2 * Real.pi * a) * y 1
  !₂[p, q,
     Real.cos (2 * Real.pi * g p q) * y 2 + Real.sin (2 * Real.pi * g p q) * y 3,
     -Real.sin (2 * Real.pi * g p q) * y 2 + Real.cos (2 * Real.pi * g p q) * y 3,
     y 4, y 5]

theorem H_Ri_Rt (a g y) : Ri a g (Rt a g y) = y := by
  have hc := Real.sin_sq_add_cos_sq (2 * Real.pi * a)
  have hp : Real.cos (2 * Real.pi * a) * (Rt a g y) 0 + Real.sin (2 * Real.pi * a) * (Rt a g y) 1 = y 0 := by
    simp only [Rt]; simp; linear_combination (y 0) * hc
  have hq : -Real.sin (2 * Real.pi * a) * (Rt a g y) 0 + Real.cos (2 * Real.pi * a) * (Rt a g y) 1 = y 1 := by
    simp only [Rt]; simp; linear_combination (y 1) * hc
  have hg := Real.sin_sq_add_cos_sq (2 * Real.pi * g (y 0) (y 1))
  unfold Ri
  rw [hp, hq]
  ext i
  fin_cases i
  · simp
  · simp
  · simp [Rt]; linear_combination (y 2) * hg
  · simp [Rt]; linear_combination (y 3) * hg
  · simp [Rt]
  · simp [Rt]

theorem H_Rt_Ri (a g y) : Rt a g (Ri a g y) = y := by
  have hc := Real.sin_sq_add_cos_sq (2 * Real.pi * a)
  set p := Real.cos (2 * Real.pi * a) * y 0 + Real.sin (2 * Real.pi * a) * y 1 with hp
  set q := -Real.sin (2 * Real.pi * a) * y 0 + Real.cos (2 * Real.pi * a) * y 1 with hq
  have h0 : (Ri a g y) 0 = p := by simp [Ri, hp]
  have h1 : (Ri a g y) 1 = q := by simp [Ri, hq]
  have hg := Real.sin_sq_add_cos_sq (2 * Real.pi * g p q)
  have h2 : (Ri a g y) 2 = Real.cos (2 * Real.pi * g p q) * y 2 + Real.sin (2 * Real.pi * g p q) * y 3 := by simp [Ri, hp, hq]
  have h3 : (Ri a g y) 3 = -Real.sin (2 * Real.pi * g p q) * y 2 + Real.cos (2 * Real.pi * g p q) * y 3 := by simp [Ri, hp, hq]
  have h4 : (Ri a g y) 4 = y 4 := by simp [Ri]
  have h5 : (Ri a g y) 5 = y 5 := by simp [Ri]
  unfold Rt
  rw [h0, h1, h2, h3, h4, h5]
  ext i
  fin_cases i
  · simp [hp, hq]; linear_combination (y 0) * hc
  · simp [hp, hq]; linear_combination (y 1) * hc
  · simp; linear_combination (y 2) * hg
  · simp; linear_combination (y 3) * hg
  · simp
  · simp

theorem H_SSR (a g y) : SS (Rt a g y) = SS y := by
  have hc := Real.sin_sq_add_cos_sq (2 * Real.pi * a)
  simp [SS, Rt]; linear_combination (y 0 ^ 2 + y 1 ^ 2) * hc
theorem H_WWR (a g y) : WW (Rt a g y) = WW y := by
  have hc := Real.sin_sq_add_cos_sq (2 * Real.pi * g (y 0) (y 1))
  simp [WW, Rt]; linear_combination (y 2 ^ 2 + y 3 ^ 2) * hc
theorem H_4R (a g y) : (Rt a g y) 4 = y 4 := by simp [Rt]
theorem H_5R (a g y) : (Rt a g y) 5 = y 5 := by simp [Rt]
theorem H_TTa (y : E 6) : TT y = 1 - (SS y + WW y + y 4 ^ 2 + y 5 ^ 2) := by
  unfold TT SS WW; ring
theorem H_TTR (a g y) : TT (Rt a g y) = TT y := by
  rw [H_TTa, H_TTa, H_SSR, H_WWR, H_4R, H_5R]
theorem H_TTRi (a g y) : TT (Ri a g y) = TT y := by
  rw [← H_TTR a g (Ri a g y), H_Rt_Ri]

theorem H_Rt_smooth (a : ℝ) (g : ℝ → ℝ → ℝ) (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ => g p.1 p.2)) :
    ContDiff ℝ 1 (Rt a g) ∧ ContDiff ℝ 1 (Ri a g) := by
  have hc : ∀ i : Fin 6, ContDiff ℝ 1 (fun p : E 6 => p i) := by
    intro i
    exact (contDiff_euclidean.1 (contDiff_id (𝕜 := ℝ) (E := E 6) (n := 1))) i
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  have h5 := hc 5
  constructor
  · have hG : ContDiff ℝ 1 (fun y : E 6 => g (y 0) (y 1)) := hg.comp (h0.prodMk h1)
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [Rt] <;> fun_prop
  · have hG : ContDiff ℝ 1 (fun y : E 6 => g (Real.cos (2 * Real.pi * a) * y 0 + Real.sin (2 * Real.pi * a) * y 1)
        (-Real.sin (2 * Real.pi * a) * y 0 + Real.cos (2 * Real.pi * a) * y 1)) := by
      refine hg.comp (ContDiff.prodMk ?_ ?_) <;> fun_prop
    rw [contDiff_euclidean]
    intro i
    simp only [neg_mul] at hG
    fin_cases i <;> simp [Ri] <;> fun_prop


theorem H_step {k : ℝ → ℝ → ℝ → ℝ} {δ a : ℝ} {g : ℝ → ℝ → ℝ} (y : E 6) (hM : 0 < MM k δ y) :
    SS (ff k δ a g y) = SS y / MM k δ y ∧ WW (ff k δ a g y) = WW y / MM k δ y ∧
    (ff k δ a g y) 4 = U1 k δ y / Real.sqrt (MM k δ y) ∧ (ff k δ a g y) 5 = U2 k δ y / Real.sqrt (MM k δ y) ∧
    TT (ff k δ a g y) = Real.exp (δ * Ph (SS y) (WW y) (y 2)) * TT y / MM k δ y := by
  unfold ff
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [H_SSR, H_SSf k δ y hM]
  · rw [H_WWR, H_WWf k δ y hM]
  · rw [H_4R, H_c4, div_eq_inv_mul]
  · rw [H_5R, H_c5, div_eq_inv_mul]
  · rw [H_TTR, H_TTf k δ y hM]

theorem H_polar (a b : ℝ) : ∃ x : ℝ, a = Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (2 * Real.pi * x) ∧
    b = Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (2 * Real.pi * x) := by
  refine ⟨Complex.arg ⟨a, b⟩ / (2 * Real.pi), ?_⟩
  have h1 : 2 * Real.pi * (Complex.arg ⟨a, b⟩ / (2 * Real.pi)) = Complex.arg ⟨a, b⟩ := by
    field_simp
  have h2 : ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  rw [h1, ← h2]
  exact ⟨(Complex.norm_mul_cos_arg ⟨a, b⟩).symm, (Complex.norm_mul_sin_arg ⟨a, b⟩).symm⟩

/-- the angular coordinates along an orbit -/
theorem H_angle {k : ℝ → ℝ → ℝ → ℝ} {δ a : ℝ} {g : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} (y : E 6) (hM : 0 < MM k δ y)
    (hg : ∀ r x : ℝ, 1 / 40 ≤ r → g (r * Real.cos (2 * Real.pi * x)) (r * Real.sin (2 * Real.pi * x)) = ψ x)
    (hS : 1 / 1600 ≤ SS (ff k δ a g y)) (θ x : ℝ)
    (h0 : y 0 = Real.sqrt (SS y) * Real.cos (2 * Real.pi * θ)) (h1 : y 1 = Real.sqrt (SS y) * Real.sin (2 * Real.pi * θ))
    (h2 : y 2 = Real.sqrt (WW y) * Real.cos (2 * Real.pi * x)) (h3 : y 3 = Real.sqrt (WW y) * Real.sin (2 * Real.pi * x)) :
    (ff k δ a g y) 0 = Real.sqrt (SS (ff k δ a g y)) * Real.cos (2 * Real.pi * (θ + a)) ∧
    (ff k δ a g y) 1 = Real.sqrt (SS (ff k δ a g y)) * Real.sin (2 * Real.pi * (θ + a)) ∧
    (ff k δ a g y) 2 = Real.sqrt (WW (ff k δ a g y)) * Real.cos (2 * Real.pi * (x + ψ θ)) ∧
    (ff k δ a g y) 3 = Real.sqrt (WW (ff k δ a g y)) * Real.sin (2 * Real.pi * (x + ψ θ)) := by
  obtain ⟨e1, e2, -, -, -⟩ := H_step (k := k) (δ := δ) (a := a) (g := g) y hM
  have hr : 1 / 40 ≤ Real.sqrt (SS (ff k δ a g y)) := by
    apply Real.le_sqrt_of_sq_le; norm_num at hS ⊢; linarith
  have s1 : Real.sqrt (SS (ff k δ a g y)) = (Real.sqrt (MM k δ y))⁻¹ * Real.sqrt (SS y) := by
    rw [e1, Real.sqrt_div' _ hM.le, div_eq_inv_mul]
  have s2 : Real.sqrt (WW (ff k δ a g y)) = (Real.sqrt (MM k δ y))⁻¹ * Real.sqrt (WW y) := by
    rw [e2, Real.sqrt_div' _ hM.le, div_eq_inv_mul]
  have c0 : Hf k δ y 0 = Real.sqrt (SS (ff k δ a g y)) * Real.cos (2 * Real.pi * θ) := by
    rw [H_c0, s1]; nth_rewrite 1 [h0]; ring
  have c1 : Hf k δ y 1 = Real.sqrt (SS (ff k δ a g y)) * Real.sin (2 * Real.pi * θ) := by
    rw [H_c1, s1]; nth_rewrite 1 [h1]; ring
  have c2 : Hf k δ y 2 = Real.sqrt (WW (ff k δ a g y)) * Real.cos (2 * Real.pi * x) := by
    rw [H_c2, s2]; nth_rewrite 1 [h2]; ring
  have c3 : Hf k δ y 3 = Real.sqrt (WW (ff k δ a g y)) * Real.sin (2 * Real.pi * x) := by
    rw [H_c3, s2]; nth_rewrite 1 [h3]; ring
  have hgg : g (Hf k δ y 0) (Hf k δ y 1) = ψ θ := by rw [c0, c1]; exact hg _ _ hr
  set σ := Real.sqrt (SS (ff k δ a g y))
  set ω := Real.sqrt (WW (ff k δ a g y))
  have r0 : (ff k δ a g y) 0 = Real.cos (2 * Real.pi * a) * Hf k δ y 0 - Real.sin (2 * Real.pi * a) * Hf k δ y 1 := by
    simp [ff, Rt]
  have r1 : (ff k δ a g y) 1 = Real.sin (2 * Real.pi * a) * Hf k δ y 0 + Real.cos (2 * Real.pi * a) * Hf k δ y 1 := by
    simp [ff, Rt]
  have r2 : (ff k δ a g y) 2 = Real.cos (2 * Real.pi * ψ θ) * Hf k δ y 2 - Real.sin (2 * Real.pi * ψ θ) * Hf k δ y 3 := by
    rw [← hgg]; simp [ff, Rt]
  have r3 : (ff k δ a g y) 3 = Real.sin (2 * Real.pi * ψ θ) * Hf k δ y 2 + Real.cos (2 * Real.pi * ψ θ) * Hf k δ y 3 := by
    rw [← hgg]; simp [ff, Rt]
  rw [r0, r1, r2, r3, c0, c1, c2, c3]
  have m1 : 2 * Real.pi * (θ + a) = 2 * Real.pi * θ + 2 * Real.pi * a := by ring
  have m2 : 2 * Real.pi * (x + ψ θ) = 2 * Real.pi * x + 2 * Real.pi * ψ θ := by ring
  rw [m1, m2, Real.cos_add, Real.sin_add, Real.cos_add, Real.sin_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem H_draw {k : ℝ → ℝ → ℝ → ℝ} {δ : ℝ} {g : ℝ → ℝ → ℝ} (e : ℕ) (he : 11 ≤ e)
    (hg : ∀ r x : ℝ, 1 / 40 ≤ r → g (r * Real.cos (2 * Real.pi * x)) (r * Real.sin (2 * Real.pi * x)) = ps e x)
    (z : ℕ → E 6) (hz : ∀ j, z (j + 1) = ff k δ (al e) g (z j)) (hM : ∀ j, 0 < MM k δ (z j))
    (hW1 : ∀ j, WW (z j) ≤ 1) (J : ℕ) (hJ : ∀ j ≥ J, 1 / 1600 ≤ SS (z j) ∧ 1 / 1600 ≤ WW (z j)) (C : ℝ) :
    ∃ j l : ℕ, j < l ∧ C * (1 + Real.log (1 + l)) ≤ (l : ℝ) - j ∧
      ∑ i ∈ Finset.Ico j l, (z (J + i)) 2 ≤ -(1 / 160) * ((l : ℝ) - j) := by
  obtain ⟨θ, t0, t1⟩ := H_polar (z J 0) (z J 1)
  obtain ⟨x, x0, x1⟩ := H_polar (z J 2) (z J 3)
  have main : ∀ i : ℕ, (z (J + i)) 0 = Real.sqrt (SS (z (J + i))) * Real.cos (2 * Real.pi * (θ + i * al e)) ∧
      (z (J + i)) 1 = Real.sqrt (SS (z (J + i))) * Real.sin (2 * Real.pi * (θ + i * al e)) ∧
      (z (J + i)) 2 = Real.sqrt (WW (z (J + i))) *
        Real.cos (2 * Real.pi * (x + ∑ m ∈ Finset.range i, ps e (θ + m * al e))) ∧
      (z (J + i)) 3 = Real.sqrt (WW (z (J + i))) *
        Real.sin (2 * Real.pi * (x + ∑ m ∈ Finset.range i, ps e (θ + m * al e))) := by
    intro i
    induction i with
    | zero => simp only [Nat.cast_zero, zero_mul, add_zero, Finset.range_zero, Finset.sum_empty]; exact ⟨t0, t1, x0, x1⟩
    | succ i ih =>
      obtain ⟨a0, a1, a2, a3⟩ := ih
      have hz' : z (J + (i + 1)) = ff k δ (al e) g (z (J + i)) := hz (J + i)
      have hs := (hJ (J + (i + 1)) (by omega)).1
      rw [hz'] at hs ⊢
      have := H_angle (z (J + i)) (hM (J + i)) hg hs (θ + i * al e) _ a0 a1 a2 a3
      rw [Finset.sum_range_succ]
      have e1 : θ + ((i + 1 : ℕ) : ℝ) * al e = θ + i * al e + al e := by push_cast; ring
      rw [e1, ← add_assoc]
      exact this
  obtain ⟨j, l, hjl, hC, hcard⟩ := drawdown e he θ x C
  refine ⟨j, l, hjl, hC, ?_⟩
  set P : ℕ → Prop := fun i : ℕ => -(1 / 2 : ℝ) <
      Real.cos (2 * Real.pi * (x + ∑ m ∈ Finset.range i, ps e (θ + m * al e))) with hP
  have hterm : ∀ i ∈ Finset.Ico j l, (z (J + i)) 2 ≤ -(1 / 80) + (if P i then (81 / 80 : ℝ) else 0) := by
    intro i _
    obtain ⟨-, -, a2, -⟩ := main i
    have w1 := (hJ (J + i) (by omega)).2
    have w2 := hW1 (J + i)
    have q1 : 1 / 40 ≤ Real.sqrt (WW (z (J + i))) := by
      apply Real.le_sqrt_of_sq_le; norm_num at w1 ⊢; linarith
    have q2 : Real.sqrt (WW (z (J + i))) ≤ 1 := Real.sqrt_le_one.2 w2
    have q3 := Real.cos_le_one (2 * Real.pi * (x + ∑ m ∈ Finset.range i, ps e (θ + m * al e)))
    rw [a2]
    by_cases h : P i
    · rw [if_pos h]; nlinarith
    · rw [if_neg h]
      have h' : Real.cos (2 * Real.pi * (x + ∑ m ∈ Finset.range i, ps e (θ + m * al e))) ≤ -(1 / 2) := not_lt.1 h
      nlinarith
  have hsum := Finset.sum_le_sum hterm
  have hc : (Finset.Ico j l).card = l - j := by simp
  have hcr : ((l - j : ℕ) : ℝ) = (l : ℝ) - j := by push_cast [Nat.cast_sub hjl.le]; ring
  rw [Finset.sum_add_distrib, Finset.sum_const, hc, nsmul_eq_mul, hcr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  have hpos : (0 : ℝ) < (l : ℝ) - j := by
    have : (j : ℝ) < l := by exact_mod_cast hjl
    linarith
  have hcard' : ((Finset.filter P (Finset.Ico j l)).card : ℝ) ≤ 1 / 200 * ((l : ℝ) - j) := hcard
  nlinarith

theorem H_orbit {k : ℝ → ℝ → ℝ → ℝ} {c δ : ℝ} (hk : KickOK k c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {g : ℝ → ℝ → ℝ}
    (e : ℕ) (he : 11 ≤ e)
    (hg : ∀ r x : ℝ, 1 / 40 ≤ r → g (r * Real.cos (2 * Real.pi * x)) (r * Real.sin (2 * Real.pi * x)) = ps e x)
    (hMM : ∀ y ∈ Metric.closedBall (0 : E 6) 1, 0 < MM k δ y)
    (x : E 6) (hx : x ∈ Metric.ball (0 : E 6) 1) :
    ∃ y ∈ Metric.ball (0 : E 6) 1, MapClusterPt y atTop (fun j : ℕ => (ff k δ (al e) g)^[j] x) := by
  set z : ℕ → E 6 := fun j => (ff k δ (al e) g)^[j] x with hzdef
  have hz : ∀ j, z (j + 1) = ff k δ (al e) g (z j) := fun j => Function.iterate_succ_apply' _ _ _
  have hT : ∀ j, 0 < TT (z j) := by
    intro j
    induction j with
    | zero => exact (H_ball x).1 hx
    | succ j ih =>
      have hM := hMM (z j) ((H_cball _).2 ih.le)
      rw [hz, (H_step (z j) hM).2.2.2.2]
      positivity
  have hM : ∀ j, 0 < MM k δ (z j) := fun j => hMM (z j) ((H_cball _).2 (hT j).le)
  have hS0 : ∀ y : E 6, 0 ≤ SS y := fun y => by unfold SS; positivity
  have hW0 : ∀ y : E 6, 0 ≤ WW y := fun y => by unfold WW; positivity
  have hsum : ∀ j, SS (z j) + WW (z j) + (z j) 4 ^ 2 + (z j) 5 ^ 2 + TT (z j) = 1 := by
    intro j; rw [H_TTa]; ring
  have horb : Orb k δ (fun j => SS (z j)) (fun j => WW (z j)) (fun j => (z j) 2) (fun j => (z j) 4)
      (fun j => (z j) 5) (fun j => TT (z j)) := by
    constructor
    · intro j; exact hS0 _
    · intro j; exact hW0 _
    · exact hT
    · exact hsum
    · intro j; show (z j) 2 ^ 2 ≤ (z j) 2 ^ 2 + (z j) 3 ^ 2; nlinarith [sq_nonneg ((z j) 3)]
    · exact hM
    · intro j; show SS (z (j + 1)) = _; rw [hz]; exact (H_step (z j) (hM j)).1
    · intro j; show WW (z (j + 1)) = _; rw [hz]; exact (H_step (z j) (hM j)).2.1
    · intro j; show (z (j + 1)) 4 = _; rw [hz]; exact (H_step (z j) (hM j)).2.2.1
    · intro j; show (z (j + 1)) 5 = _; rw [hz]; exact (H_step (z j) (hM j)).2.2.2.1
    · intro j; show TT (z (j + 1)) = _; rw [hz]; exact (H_step (z j) (hM j)).2.2.2.2
  have hnot : ¬ Tendsto (fun j => TT (z j)) atTop (𝓝 0) := by
    intro hlim
    refine no_escape hk hδ hδ1 horb (trap hk hδ hδ1 horb hlim) ?_ hlim
    intro J hJ C
    refine H_draw e he hg z hz hM ?_ J hJ C
    intro j
    have := hsum j
    nlinarith [hS0 (z j), hT j, sq_nonneg ((z j) 4), sq_nonneg ((z j) 5)]
  -- extract a compact set visited frequently
  have hfreq : ∃ ε > 0, ∃ᶠ j in atTop, ε ≤ TT (z j) := by
    by_contra hcon
    push Not at hcon
    apply hnot
    rw [Metric.tendsto_atTop]
    intro ε hε
    have := hcon ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 this
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hT n)]
    exact hN n hn
  obtain ⟨ε, hε, hfr⟩ := hfreq
  have hTc : Continuous (TT : E 6 → ℝ) := by
    have : (TT : E 6 → ℝ) = fun y => 1 - ‖y‖ ^ 2 := funext H_TT
    rw [this]; fun_prop
  have hK : IsCompact (Metric.closedBall (0 : E 6) 1 ∩ {y | ε ≤ TT y}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hTc)
  have hfr' : ∃ᶠ j in atTop, z j ∈ Metric.closedBall (0 : E 6) 1 ∩ {y | ε ≤ TT y} :=
    hfr.mono fun j hj => ⟨(H_cball _).2 (hT j).le, hj⟩
  obtain ⟨y, hy, hcl⟩ := hK.exists_mapClusterPt_of_frequently hfr'
  exact ⟨y, (H_ball y).2 (lt_of_lt_of_le hε hy.2), hcl⟩


theorem H_final : ∃ (f g : E 6 → E 6) (μ : Measure (E 6)),
    Set.BijOn f (Metric.closedBall 0 1) (Metric.closedBall 0 1) ∧
    Set.LeftInvOn g f (Metric.closedBall 0 1) ∧
    ContDiffOn ℝ 1 f (Metric.closedBall 0 1) ∧
    ContDiffOn ℝ 1 g (Metric.closedBall 0 1) ∧
    Set.MapsTo f (Metric.sphere 0 1) (Metric.sphere 0 1) ∧
    (∀ x ∈ Metric.ball (0 : E 6) 1, ∃ y ∈ Metric.ball (0 : E 6) 1, MapClusterPt y atTop (fun k : ℕ => f^[k] x)) ∧
    IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Metric.sphere (0 : E 6) 1) ∧ Ergodic f μ ∧
    ∫ x, logNormalMultiplier f x ∂μ < 0 := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, 11 ≤ e := ⟨11, le_refl _⟩
  obtain ⟨k, c, hk, hkc⟩ := kick_exists
  obtain ⟨g0, hg0, hg⟩ := lift_exists (ps e) (ps_contDiff e) (ps_periodic e) (1 / 40) (by norm_num)
  obtain ⟨δ, hδ, hδ1, hfam⟩ := H_family k hkc
  obtain ⟨G, hGm, hG1, hGc, hGs⟩ := graph_exists e he
  obtain ⟨hR, hRi⟩ := H_Rt_smooth (al e) g0 hg0
  have hMM : ∀ y ∈ Metric.closedBall (0 : E 6) 1, 0 < MM k δ y := fun y hy => (hfam y hy).1
  have hbB : ∀ y ∈ Metric.ball (0 : E 6) 1, Hf k δ y ∈ Metric.ball (0 : E 6) 1 := by
    intro y hy
    have hM := hMM y (Metric.ball_subset_closedBall hy)
    rw [H_ball] at hy ⊢
    rw [H_TTf k δ y hM]; positivity
  have hsS : ∀ y ∈ Metric.sphere (0 : E 6) 1, Hf k δ y ∈ Metric.sphere (0 : E 6) 1 := by
    intro y hy
    have hM := hMM y (Metric.sphere_subset_closedBall hy)
    rw [H_sphere] at hy ⊢
    rw [H_TTf k δ y hM, hy]; simp
  obtain ⟨h, hbij, hleft, hcd⟩ := diffeo_ball (Hf k δ) (fun y hy => (hfam y hy).2.1) (fun y hy => (hfam y hy).2.2) hbB hsS
  have hRbij : Set.BijOn (Rt (al e) g0) (Metric.closedBall (0 : E 6) 1) (Metric.closedBall 0 1) := by
    refine Set.InvOn.bijOn (f' := Ri (al e) g0) ⟨fun y _ => H_Ri_Rt _ _ y, fun y _ => H_Rt_Ri _ _ y⟩ ?_ ?_
    · intro y hy; rw [H_cball] at hy ⊢; rwa [H_TTR]
    · intro y hy; rw [H_cball] at hy ⊢; rwa [H_TTRi]
  have hRiM : Set.MapsTo (Ri (al e) g0) (Metric.closedBall (0 : E 6) 1) (Metric.closedBall 0 1) := by
    intro y hy; rw [H_cball] at hy ⊢; rwa [H_TTRi]
  have hfd : ∀ y ∈ Metric.closedBall (0 : E 6) 1, ContDiffAt ℝ 1 (ff k δ (al e) g0) y := fun y hy =>
    hR.contDiffAt.comp y (hfam y hy).2.1
  have hL : ∀ y : E 6, y 4 = 0 → y 5 = 0 → SS y = 1 / 2 → WW y = 1 / 2 →
      logNormalMultiplier (ff k δ (al e) g0) y = δ * Ph (1 / 2) (1 / 2) (y 2) := by
    intro y h4 h5 hS hW
    refine normal_mult k c hk δ (al e) g0 y h4 h5 hS hW (hfd y ?_)
    rw [H_cball, H_TTa, h4, h5, hS, hW]; norm_num
  obtain ⟨m1, m2, m3, m4⟩ := graph_measure e G hGm hG1 hGc hGs (al_irrational e) g0 hg0 hg k c hk hkc δ hδ
    (logNormalMultiplier (ff k δ (al e) g0)) hL
  refine ⟨ff k δ (al e) g0, h ∘ Ri (al e) g0, Measure.map (Pi6 G) volume, ?_, ?_, ?_, ?_, ?_, ?_, m1, m2, m3, m4⟩
  · exact hRbij.comp hbij
  · intro y hy
    show h (Ri (al e) g0 (Rt (al e) g0 (Hf k δ y))) = y
    rw [H_Ri_Rt]; exact hleft hy
  · intro y hy; exact (hfd y hy).contDiffWithinAt
  · exact hcd.comp hRi.contDiffOn hRiM
  · intro y hy
    have := hsS y hy
    show Rt (al e) g0 (Hf k δ y) ∈ _
    rw [H_sphere] at this ⊢
    rw [H_TTR]; exact this
  · intro x hx
    exact H_orbit hk hδ hδ1 e he hg hMM x hx

end MO295287

open OMA.S_mo_295287 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295287.main) := by
  intro h
  obtain ⟨f, g, μ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := MO295287.H_final
  have h11 := h 6 (by norm_num) f g h1 h2 h3 h4 h5 h6 μ h8 h9
  exact absurd h11 (not_le.2 h10)
