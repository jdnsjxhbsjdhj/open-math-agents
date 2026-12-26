import OMAStatements.S_mo_364069

open Filter Topology OMA.S_mo_364069

private lemma finite_part (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] (T : X → Y → ℝ)
    (H : X → ℝ) (hT : IsBlockKernel T) :
    partZ (rg T H) = partZ H ∧
      gibbs (rg T H) = push T (gibbs H) ∧
      (∀ H' : Y → ℝ, partZ H' = partZ H → gibbs H' = push T (gibbs H) → H' = rg T H) ∧
      (∀ O : Y → ℝ, ∑ y, gibbs (rg T H) y * O y = ∑ x, gibbs H x * ∑ y, T x y * O y) := by
  obtain ⟨h0, h1, h2⟩ := hT
  have pos : ∀ y, 0 < ∑ x, Real.exp (-H x) * T x y := by
    intro y
    obtain ⟨x, hx⟩ := h2 y
    exact Finset.sum_pos' (fun x _ => mul_nonneg (Real.exp_pos _).le (h0 x y))
      ⟨x, Finset.mem_univ _, mul_pos (Real.exp_pos _) hx⟩
  have ex : ∀ y, Real.exp (-(rg T H y)) = ∑ x, Real.exp (-H x) * T x y := by
    intro y
    rw [rg, neg_neg, Real.exp_log (pos y)]
  have hz : partZ (rg T H) = partZ H := by
    simp only [partZ, ex]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h1, mul_one]
  have hzpos : 0 < partZ H := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hg : gibbs (rg T H) = push T (gibbs H) := by
    funext y
    simp only [gibbs, push, hz, ex, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨hz, hg, ?_, ?_⟩
  · intro H' hz' hg'
    funext y
    have := congrFun (hg'.trans hg.symm) y
    simp only [gibbs, hz', hz] at this
    rw [div_left_inj' hzpos.ne'] at this
    have := Real.exp_injective this
    linarith
  · intro O
    rw [hg]
    simp only [push, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma semigroup (X Y W : Type) [Fintype X] [Fintype Y] [Fintype W] (T : X → Y → ℝ)
    (U : Y → W → ℝ) (H : X → ℝ) (hT : IsBlockKernel T) :
    rg (comp T U) H = rg U (rg T H) := by
  obtain ⟨h0, h1, h2⟩ := hT
  funext w
  have ex : ∀ y, Real.exp (-(rg T H y)) = ∑ x, Real.exp (-H x) * T x y := by
    intro y
    obtain ⟨x, hx⟩ := h2 y
    have : 0 < ∑ x, Real.exp (-H x) * T x y :=
      Finset.sum_pos' (fun x _ => mul_nonneg (Real.exp_pos _).le (h0 x y))
        ⟨x, Finset.mem_univ _, mul_pos (Real.exp_pos _) hx⟩
    rw [rg, neg_neg, Real.exp_log this]
  show -Real.log _ = -Real.log _
  congr 2
  simp only [ex, comp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma decim (K a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ∑ u : Bool, Real.exp (K * (a * spin u + spin u * b)) =
      Real.exp (Real.log 2 + R K) * Real.exp (R K * (a * b)) := by
  have hc : 0 < Real.cosh (2 * K) := Real.cosh_pos _
  have e2 : Real.exp (R K * 2) = Real.cosh (2 * K) := by
    rw [R, div_mul_cancel₀ _ (two_ne_zero), Real.exp_log hc]
  rw [← Real.exp_add]
  have same : Real.exp (K * 2) + Real.exp (-(K * 2)) = Real.exp (Real.log 2 + R K + R K) := by
    rw [add_assoc, Real.exp_add, Real.exp_log two_pos, ← two_mul, mul_comm 2 (R K), e2,
      Real.cosh_eq]
    ring_nf
  have diff : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
  simp only [Fintype.sum_bool, spin, if_true, Bool.false_eq_true, if_false]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [show Real.log 2 + R K + R K * (1 * 1) = Real.log 2 + R K + R K by ring, ← same]
    ring_nf
  · rw [show Real.log 2 + R K + R K * (1 * -1) = Real.log 2 by ring, ← diff]
    ring_nf
    rw [Real.exp_zero]; ring
  · rw [show Real.log 2 + R K + R K * (-1 * 1) = Real.log 2 by ring, ← diff]
    ring_nf
    rw [Real.exp_zero]; ring
  · rw [show Real.log 2 + R K + R K * (-1 * -1) = Real.log 2 + R K + R K by ring, ← same]
    ring_nf

private def split (N : ℕ) : (Fin (N * 2) → Bool) ≃ (Fin N → Bool) × (Fin N → Bool) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    ((Equiv.curry (Fin N) (Fin 2) Bool).trans
      ((Equiv.arrowCongr (Equiv.refl (Fin N)) (finTwoArrowEquiv Bool)).trans
        (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Bool) (fun _ => Bool))))

private lemma ring_decim (N : ℕ) [NeZero N] [NeZero (N * 2)] (K : ℝ) :
    ringZ (N * 2) K = Real.exp (N * (Real.log 2 + R K)) * ringZ N (R K) := by
  have key : ∀ e o : Fin N → Bool,
      Real.exp (K * ∑ i, spin ((split N).symm (e, o) i) * spin ((split N).symm (e, o) (i + 1))) =
      ∏ j : Fin N, Real.exp (K * (spin (e j) * spin (o j) + spin (o j) * spin (e (j + 1)))) := by
    intro e o
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 2
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
    have val : ∀ (j : Fin N) (r : Fin 2), (split N).symm (e, o) (finProdFinEquiv (j, r)) =
        if r = 0 then e j else o j := by
      intro j r
      simp only [split, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
        Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id_eq,
        Equiv.symm_apply_apply]
      fin_cases r <;> rfl
    have s0 : finProdFinEquiv (j, (0 : Fin 2)) + 1 = finProdFinEquiv (j, 1) := by
      apply Fin.ext
      have hj := j.isLt
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      have a0 : (finProdFinEquiv (j, (0 : Fin 2))).val = 2 * j.val := by
        simp [finProdFinEquiv]
      have a1 : (finProdFinEquiv (j, (1 : Fin 2))).val = 1 + 2 * j.val := by
        simp [finProdFinEquiv]
      rw [a0, a1, Nat.mod_eq_of_lt (by omega)]
      omega
    have s1 : finProdFinEquiv (j, (1 : Fin 2)) + 1 = finProdFinEquiv (j + 1, 0) := by
      apply Fin.ext
      have hj := j.isLt
      have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      have h1 : (finProdFinEquiv (j, (1 : Fin 2))).val = 1 + 2 * j.val := by
        simp [finProdFinEquiv]
      have h2 : (finProdFinEquiv (j + 1, (0 : Fin 2))).val = 2 * (j + 1 : Fin N).val := by
        simp [finProdFinEquiv]
      have h3 : (j + 1 : Fin N).val = (j.val + 1) % N := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      have h4 : (finProdFinEquiv (j, (1 : Fin 2)) + 1).val =
          ((finProdFinEquiv (j, (1 : Fin 2))).val + 1) % (N * 2) := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      rw [h4, h1, h2, h3, show 1 + 2 * j.val + 1 = (j.val + 1) * 2 by ring,
        Nat.mul_mod_mul_right, mul_comm]
    rw [s0, s1, val, val, val]
    simp
  have sp : ∀ b : Bool, spin b = 1 ∨ spin b = -1 := by
    intro b; cases b <;> simp [spin]
  unfold ringZ
  rw [← Equiv.sum_comp (split N).symm, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [key]
  rw [← Fintype.prod_sum (fun (j : Fin N) (u : Bool) =>
    Real.exp (K * (spin (e j) * spin u + spin u * spin (e (j + 1)))))]
  rw [Finset.prod_congr rfl fun j _ => decim K _ _ (sp (e j)) (sp (e (j + 1))),
    Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.mul_sum,
    ← Real.exp_nat_mul]
  simp

private lemma tanh_R (K : ℝ) : Real.tanh (R K) = Real.tanh K ^ 2 := by
  have hc : 0 < Real.cosh (2 * K) := Real.cosh_pos _
  have e2 : Real.exp (R K) ^ 2 = Real.cosh (2 * K) := by
    rw [sq, ← Real.exp_add, show R K + R K = Real.log (Real.cosh (2 * K)) by rw [R]; ring,
      Real.exp_log hc]
  have t : Real.tanh (R K) = (Real.cosh (2 * K) - 1) / (Real.cosh (2 * K) + 1) := by
    rw [Real.tanh_eq, Real.exp_neg, ← e2]
    have := (Real.exp_pos (R K)).ne'
    have h2 : Real.exp (R K) ^ 2 + 1 ≠ 0 := by positivity
    field_simp
  rw [t, Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_two_mul]
  have h1 := (Real.cosh_pos K).ne'
  have h2 := Real.cosh_sq_sub_sinh_sq K
  have h3 : Real.cosh K ^ 2 + Real.sinh K ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  linear_combination (Real.cosh K ^ 2 + Real.sinh K ^ 2) * h2

private lemma tanh_iter (K : ℝ) (n : ℕ) : Real.tanh (R^[n] K) = Real.tanh K ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', tanh_R, ih, ← pow_mul, pow_succ]

private lemma R_nonneg (K : ℝ) : 0 ≤ R K :=
  div_nonneg (Real.log_nonneg (Real.one_le_cosh _)) two_pos.le

private lemma flow (K : ℝ) : Tendsto (fun n => R^[n] K) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.tanh (R^[n] K)) atTop (𝓝 0) := by
    simp only [tanh_iter]
    have h : |Real.tanh K| < 1 := Real.abs_tanh_lt_one K
    have := tendsto_pow_atTop_nhds_zero_of_abs_lt_one h
    exact this.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have := (Real.artanh_tanh)
  have hc : ContinuousAt Real.artanh 0 := by
    have e : ∀ᶠ x in 𝓝 (0 : ℝ), Real.artanh x = Real.log ((1 + x) / (1 - x)) / 2 := by
      filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with x hx
      rw [Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩]; ring
    refine ContinuousAt.congr ?_ (e.mono fun _ h => h.symm)
    have h1 : ContinuousAt (fun x : ℝ => (1 + x) / (1 - x)) 0 :=
      (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by norm_num)
    exact (h1.log (by norm_num)).div_const 2
  have := (hc.tendsto.comp ht)
  simpa [Function.comp_def, Real.artanh_tanh] using this

private lemma fixed (K : ℝ) : R K = K ↔ K = 0 := by
  constructor
  · intro h
    have hi : ∀ n, R^[n] K = K := fun n => Function.iterate_fixed h n
    have := flow K
    simp only [hi] at this
    exact tendsto_nhds_unique tendsto_const_nhds this
  · rintro rfl
    simp [R]

private lemma deriv0 : HasDerivAt R 0 0 := by
  have h1 : HasDerivAt (fun K : ℝ => Real.cosh (2 * K)) (Real.sinh (2 * 0) * (2 * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul 2).cosh
  have h2 := (h1.log (Real.cosh_pos _).ne').div_const 2
  show HasDerivAt (fun K => Real.log (Real.cosh (2 * K)) / 2) 0 0
  simpa using h2

theorem OMA.solution : type_of% @OMA.S_mo_364069.main :=
  ⟨fun X Y _ _ _ T H hT => finite_part X Y T H hT,
    fun X Y W _ _ _ T U H hT _ => semigroup X Y W T U H hT,
    fun N _ _ K => ring_decim N K, tanh_R, fixed, flow, deriv0,
    by simpa using hasDerivAt_pow 2 (1 : ℝ)⟩
