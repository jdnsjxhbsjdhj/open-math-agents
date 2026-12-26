import OMAStatements.S_mo_366048

open OMA.S_mo_366048 unitInterval

namespace OMA.P366048

variable {X : Type} [TopologicalSpace X] {x₀ : X}

theorem moore_ext {a b : Moore x₀} (h : a.1.1 = b.1.1) (h' : ∀ t, a.1.2 t = b.1.2 t) : a = b :=
  Subtype.ext (Prod.ext h (ContinuousMap.ext h'))

theorem mul_cont : Continuous fun q : (Moore x₀ × Moore x₀) × ℝ =>
    if q.2 ≤ q.1.1.1.1 then q.1.1.1.2 q.2 else q.1.2.1.2 (q.2 - q.1.1.1.1) := by
  have h1 : Continuous fun q : (Moore x₀ × Moore x₀) × ℝ => q.1.1.1.1 := by fun_prop
  have h2 : Continuous fun q : (Moore x₀ × Moore x₀) × ℝ => q.1.1.1.2 := by fun_prop
  have h3 : Continuous fun q : (Moore x₀ × Moore x₀) × ℝ => q.1.2.1.2 := by fun_prop
  refine Continuous.if_le (h2.eval continuous_snd) (h3.eval (continuous_snd.sub h1)) continuous_snd h1 ?_
  intro q hq
  rw [q.1.1.2.2.2 _ hq.ge, q.1.2.2.2.1 _ (by rw [hq, sub_self])]

noncomputable def mul (a b : Moore x₀) : Moore x₀ :=
  ⟨(a.1.1 + b.1.1, ⟨fun t => if t ≤ a.1.1 then a.1.2 t else b.1.2 (t - a.1.1),
      mul_cont.comp (Continuous.prodMk_right (a, b))⟩), by
    refine ⟨add_nonneg a.2.1 b.2.1, fun t ht => ?_, fun t ht => ?_⟩
    · show (if t ≤ a.1.1 then a.1.2 t else b.1.2 (t - a.1.1)) = x₀
      rw [if_pos (ht.trans a.2.1)]
      exact a.2.2.1 t ht
    · show (if t ≤ a.1.1 then a.1.2 t else b.1.2 (t - a.1.1)) = x₀
      change a.1.1 + b.1.1 ≤ t at ht
      have hb := b.2.1
      split_ifs with h
      · exact a.2.2.2 t (by linarith)
      · exact b.2.2.2 _ (by linarith)⟩

theorem mul_len (a b : Moore x₀) : (mul a b).1.1 = a.1.1 + b.1.1 := rfl
theorem mul_fun (a b : Moore x₀) (t : ℝ) :
    (mul a b).1.2 t = if t ≤ a.1.1 then a.1.2 t else b.1.2 (t - a.1.1) := rfl

def one : Moore x₀ := ⟨(0, ContinuousMap.const ℝ x₀), le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

noncomputable def mon : Monoid (Moore x₀) where
  mul := mul
  one := one
  mul_assoc a b c := by
    refine moore_ext (add_assoc _ _ _) fun t => ?_
    show (mul (mul a b) c).1.2 t = (mul a (mul b c)).1.2 t
    have hb := b.2.1
    rw [mul_fun, mul_fun, mul_fun, mul_fun, mul_len]
    by_cases h1 : t ≤ a.1.1
    · rw [if_pos (by linarith), if_pos h1, if_pos h1]
    · by_cases h2 : t ≤ a.1.1 + b.1.1
      · rw [if_pos h2, if_neg h1, if_neg h1, if_pos (by linarith)]
      · rw [if_neg h2, if_neg h1, if_neg (by linarith), sub_sub]
  one_mul a := by
    refine moore_ext (zero_add _) fun t => ?_
    show (if t ≤ 0 then x₀ else a.1.2 (t - 0)) = a.1.2 t
    split_ifs with h
    · exact (a.2.2.1 t h).symm
    · rw [sub_zero]
  mul_one a := by
    refine moore_ext (add_zero _) fun t => ?_
    show (if t ≤ a.1.1 then a.1.2 t else x₀) = a.1.2 t
    split_ifs with h
    · rfl
    · exact (a.2.2.2 t (not_le.1 h).le).symm

theorem mon_cont : @ContinuousMul (Moore x₀) _ mon.toMul := by
  refine @ContinuousMul.mk _ _ mon.toMul ?_
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · fun_prop
  · exact ContinuousMap.continuous_of_continuous_uncurry _ mul_cont

/-! ### the retraction -/

theorem ext_cont : Continuous fun q : Path x₀ x₀ × ℝ => q.1.extend q.2 := by
  refine Continuous.pathExtend ?_ ?_ <;> fun_prop

noncomputable def inc : C(Path x₀ x₀, Moore x₀) where
  toFun γ := ⟨(1, γ.extend), zero_le_one, fun _ ht => γ.extend_of_le_zero ht, fun _ ht => γ.extend_of_one_le ht⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk continuous_const ?_) _
    exact ContinuousMap.continuous_of_continuous_uncurry _ ext_cont

noncomputable def ret : C(Moore x₀, Path x₀ x₀) where
  toFun m :=
    { toFun := fun u => m.1.2 (u * max m.1.1 1)
      continuous_toFun := by fun_prop
      source' := m.2.2.1 _ (by simp)
      target' := m.2.2.2 _ (by simp) }
  continuous_toFun := by
    refine Path.continuous_uncurry_iff.1 ?_
    have h2 : Continuous fun q : Moore x₀ × I => q.1.1.2 := by fun_prop
    have h3 : Continuous fun q : Moore x₀ × I => (q.2 : ℝ) * max q.1.1.1 1 := by fun_prop
    exact h2.eval h3

theorem ineq {s t : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ht : 0 ≤ t) :
    t ≤ ((1 - s) * t + s) * ((1 - s) + s * max t 1) := by
  rcases le_total t 1 with h | h
  · rw [max_eq_right h]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
  · rw [max_eq_left h]
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (t - 1))]

noncomputable def hom : C(I × Moore x₀, Moore x₀) where
  toFun q := ⟨((1 - (q.1 : ℝ)) * q.2.1.1 + q.1,
      ⟨fun u => q.2.1.2 (u * ((1 - (q.1 : ℝ)) + q.1 * max q.2.1.1 1)), by fun_prop⟩), by
    obtain ⟨⟨s, h0, h1⟩, m⟩ := q
    have hc : 0 ≤ (1 - s) + s * max m.1.1 1 :=
      add_nonneg (sub_nonneg.2 h1) (mul_nonneg h0 (zero_le_one.trans (le_max_right _ _)))
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.2 h1) m.2.1) h0, fun t ht => ?_, fun t ht => ?_⟩
    · exact m.2.2.1 _ (mul_nonpos_of_nonpos_of_nonneg ht hc)
    · exact m.2.2.2 _ ((ineq h0 h1 m.2.1).trans (mul_le_mul_of_nonneg_right ht hc))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h2 : Continuous fun q : (I × Moore x₀) × ℝ => q.1.2.1.2 := by fun_prop
    have h3 : Continuous fun q : (I × Moore x₀) × ℝ =>
      q.2 * ((1 - (q.1.1 : ℝ)) + q.1.1 * max q.1.2.1.1 1) := by fun_prop
    exact h2.eval h3

theorem hom_len (s : I) (m : Moore x₀) : (hom (s, m)).1.1 = (1 - (s : ℝ)) * m.1.1 + s := rfl
theorem hom_fun (s : I) (m : Moore x₀) (u : ℝ) :
    (hom (s, m)).1.2 u = m.1.2 (u * ((1 - (s : ℝ)) + s * max m.1.1 1)) := rfl
theorem inc_len (γ : Path x₀ x₀) : (inc γ).1.1 = 1 := rfl
theorem inc_fun (γ : Path x₀ x₀) (t : ℝ) : (inc γ).1.2 t = γ.extend t := rfl
theorem ret_fun (m : Moore x₀) (u : I) : ret m u = m.1.2 (u * max m.1.1 1) := rfl

theorem ret_inc (γ : Path x₀ x₀) : ret (inc γ) = γ := by
  ext u
  rw [ret_fun, inc_len, inc_fun, max_self, mul_one, Path.extend_extends']

theorem hom_zero (m : Moore x₀) : hom (0, m) = m := by
  refine moore_ext ?_ fun t => ?_
  · rw [hom_len]; simp
  · rw [hom_fun]; simp

theorem hom_one (m : Moore x₀) : hom (1, m) = inc (ret m) := by
  refine moore_ext ?_ fun t => ?_
  · rw [hom_len, inc_len]; simp
  · rw [hom_fun, inc_fun]
    have e : t * ((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) * max m.1.1 1) = t * max m.1.1 1 := by simp
    rw [e]
    have hc : (0 : ℝ) ≤ max m.1.1 1 := zero_le_one.trans (le_max_right _ _)
    rcases le_total t 0 with h | h
    · rw [Path.extend_of_le_zero _ h]
      exact m.2.2.1 _ (mul_nonpos_of_nonpos_of_nonneg h hc)
    · rcases le_total t 1 with h' | h'
      · rw [Path.extend_apply _ ⟨h, h'⟩, ret_fun]
      · rw [Path.extend_of_one_le _ h']
        refine m.2.2.2 _ ((le_max_left _ 1).trans ?_)
        exact le_mul_of_one_le_left hc h'

theorem hom_inc (s : I) (γ : Path x₀ x₀) : hom (s, inc γ) = inc γ := by
  refine moore_ext ?_ fun t => ?_
  · rw [hom_len, inc_len]; ring
  · rw [hom_fun, inc_len, max_self]
    congr 1
    ring

theorem ret_mul (γ δ : Path x₀ x₀) : ret (mul (inc γ) (inc δ)) = γ.trans δ := by
  ext u
  have h1 : (γ.trans δ) u = (γ.trans δ).extend u := (Path.extend_extends' _ u).symm
  have h2 : max ((1 : ℝ) + 1) 1 = 2 := by norm_num
  rw [ret_fun, mul_fun, mul_len, inc_len, inc_len, h2, inc_fun, inc_fun, h1]
  by_cases h : (u : ℝ) ≤ 1 / 2
  · rw [if_pos (by linarith), Path.extend_trans_of_le_half _ _ h, mul_comm]
  · rw [if_neg (by linarith), Path.extend_trans_of_half_le _ _ (by linarith), mul_comm]

/-! ### the transfer -/

section transfer
variable {M Y : Type} [Monoid M]

/-- the value in `M` -/
def val (i : Y → M) (h : I × M → M) : Tree I Y → M
  | .leaf y => i y
  | .node s a b => h (s, val i h a * val i h b)

/-- the operation -/
def op (i : Y → M) (r : M → Y) (h : I × M → M) : Tree I Y → Y
  | .leaf y => y
  | .node _ a b => r (val i h a * val i h b)

theorem val_step (i : Y → M) (r : M → Y) (h : I × M → M) (h0 : ∀ m, h (0, m) = m) (h1 : ∀ m, h (1, m) = i (r m))
    {T T' : Tree I Y} (hs : Step (op i r h) T T') : val i h T = val i h T' := by
  induction hs with
  | rot s a b c => simp only [val, h0, mul_assoc]
  | cut a b => simp only [val, op, h1]
  | left s a a' b _ ih => simp only [val, ih]
  | right s a b b' _ ih => simp only [val, ih]

theorem op_step (i : Y → M) (r : M → Y) (h : I × M → M) (hr : ∀ y, r (i y) = y) (h0 : ∀ m, h (0, m) = m)
    (h1 : ∀ m, h (1, m) = i (r m)) {T T' : Tree I Y} (hs : Step (op i r h) T T') : op i r h T = op i r h T' := by
  cases hs with
  | rot s a b c => simp only [op, val, h0, mul_assoc]
  | cut a b => rfl
  | left s a a' b hh => simp only [op, val_step i r h h0 h1 hh]
  | right s a b b' hh => simp only [op, val_step i r h h0 h1 hh]

variable [TopologicalSpace M] [ContinuousMul M] [TopologicalSpace Y]

theorem val_cont (i : C(Y, M)) (h : C(I × M, M)) (Z : Type) [TopologicalSpace Z] (T : Tree C(Z, I) C(Z, Y)) :
    Continuous fun z => val i h (T.map (fun f => f z) (fun f => f z)) := by
  induction T with
  | leaf y => exact i.continuous.comp y.continuous
  | node s a b iha ihb => exact h.continuous.comp (s.continuous.prodMk (iha.mul ihb))

theorem transfer (i : C(Y, M)) (r : C(M, Y)) (h : C(I × M, M))
    (hr : ∀ y, r (i y) = y) (h0 : ∀ m, h (0, m) = m) (h1 : ∀ m, h (1, m) = i (r m)) :
    IsAInfinity (op i r h) fun y z => r (i y * i z) where
  continuous := by
    intro Z _ T
    cases T with
    | leaf y => exact y.continuous
    | node s a b => exact r.continuous.comp ((val_cont i h Z a).mul (val_cont i h Z b))
  leaf _ := rfl
  binary _ _ _ := rfl
  root _ _ _ _ := rfl
  step _ _ hs := op_step i r h hr h0 h1 hs

end transfer

theorem strict [T1Space X] (H : ∀ α β γ : Path x₀ x₀, (α.trans β).trans γ = α.trans (β.trans γ))
    (γ : Path x₀ x₀) : γ = Path.refl x₀ := by
  have h1 : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → γ.extend (1 - w) = γ.extend (1 - w / 2) := by
    intro w h0 h1
    have h2 := congrArg (fun p : Path x₀ x₀ => p.extend (1 - w / 4)) (H (Path.refl x₀) (Path.refl x₀) γ)
    rw [Path.extend_trans_of_half_le _ _ (by linarith), Path.extend_trans_of_half_le _ _ (by linarith),
      Path.extend_trans_of_half_le _ _ (by linarith)] at h2
    rw [show 1 - w = 2 * (2 * (1 - w / 4) - 1) - 1 by ring, ← h2]
    congr 1
    ring
  have h2 : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ∀ n : ℕ, γ.extend (1 - w) = γ.extend (1 - w * (1 / 2) ^ n) := by
    intro w h0 h3 n
    induction n with
    | zero => simp
    | succ n ih =>
      have h5 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h6 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      rw [ih, h1 _ (mul_nonneg h0 h6) (mul_le_one₀ h3 h6 h5)]
      congr 1
      ring
  ext u
  have h3 := h2 (1 - u) (sub_nonneg.2 u.2.2) (by linarith [u.2.1])
  rw [sub_sub_cancel, Path.extend_extends'] at h3
  have h4 : Filter.Tendsto (fun n : ℕ => γ.extend (1 - (1 - (u : ℝ)) * (1 / 2) ^ n)) Filter.atTop
      (nhds (γ.extend (1 - (1 - (u : ℝ)) * 0))) := by
    refine (γ.continuous_extend.tendsto _).comp ?_
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_sub _
  rw [mul_zero, sub_zero, Path.extend_one] at h4
  have h5 : (fun n : ℕ => γ.extend (1 - (1 - (u : ℝ)) * (1 / 2) ^ n)) = fun _ => γ u := by
    funext n; exact (h3 n).symm
  rw [h5, tendsto_const_nhds_iff] at h4
  exact h4

end OMA.P366048

open OMA.P366048 in
theorem OMA.solution : type_of% @OMA.S_mo_366048.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ x₀
    exact ⟨mon, mon_cont, fun a b => ⟨rfl, fun t => rfl⟩, rfl, inc, ret, hom,
      fun γ => ⟨rfl, fun t => rfl⟩, ret_inc, hom_zero, hom_one, hom_inc, ret_mul⟩
  · intro M Y _ _ _ _ i r h hr h0 h1
    exact ⟨op i r h, transfer i r h hr h0 h1⟩
  · intro X _ x₀
    letI := mon (x₀ := x₀)
    haveI := mon_cont (x₀ := x₀)
    have := transfer (inc (x₀ := x₀)) ret hom ret_inc hom_zero hom_one
    have e : (fun y z : Path x₀ x₀ => ret (inc y * inc z)) = fun γ δ => γ.trans δ := by
      funext γ δ; exact ret_mul γ δ
    rw [e] at this
    exact ⟨_, this⟩
  · intro X _ _ x₀
    exact ⟨strict, fun h _ _ _ => (h _).trans (h _).symm⟩
