import OMAStatements.S_mo_67719

open OMA.S_mo_67719

namespace OMA.P67719

open Complex Filter Topology Asymptotics

/-! ### Products of series -/

lemma pi_prod (d : ℕ) : ∀ f : Fin d → ℤ → ℂ, (∀ i, Summable fun n => ‖f i n‖) →
    (Summable fun m : Fin d → ℤ => ‖∏ i, f i (m i)‖) ∧
      ∑' m : Fin d → ℤ, ∏ i, f i (m i) = ∏ i : Fin d, ∑' n, f i n := by
  induction d with
  | zero =>
    intro f _
    constructor
    · exact (hasSum_fintype _).summable
    · simp
  | succ d ih =>
    intro f hf
    have ih := ih (fun i => f i.castSucc) fun i => hf _
    let e : (Fin d → ℤ) × ℤ ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p => Fin.snoc (α := fun _ => ℤ) p.1 p.2
        invFun := fun m => (Fin.init m, m (Fin.last d))
        left_inv := fun p => by simp
        right_inv := fun m => by simp }
    have h1 : ∀ p : (Fin d → ℤ) × ℤ, ∏ i, f i (e p i) =
        (∏ i, f (Fin.castSucc i) (p.1 i)) * f (Fin.last d) p.2 := by
      intro p
      rw [Fin.prod_univ_castSucc]
      simp [e]
    have h2 : Summable fun p : (Fin d → ℤ) × ℤ =>
        ‖(∏ i, f (Fin.castSucc i) (p.1 i)) * f (Fin.last d) p.2‖ := ih.1.mul_norm (hf _)
    constructor
    · rw [← e.summable_iff]
      refine h2.congr fun p => ?_
      rw [Function.comp_apply, h1]
    · rw [← e.tsum_eq, Fin.prod_univ_castSucc]
      simp only [h1]
      rw [← tsum_mul_tsum_of_summable_norm ih.1 (hf _), ih.2]

/-! ### One dimension -/

lemma one_dim (t : ℝ) (ht : 0 < t) (x : ℝ) :
    ∑' n : ℤ, cexp (-(t * (2 * Real.pi ^ 2 * (n : ℂ) ^ 2)) + 2 * Real.pi * I * (n * x)) =
      (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℝ) : ℂ) *
        ∑' l : ℤ, ((Real.exp (-(x - l) ^ 2 / (2 * t)) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have ha : 0 < 2 * Real.pi * t := by positivity
  have hac : 0 < ((2 * Real.pi * t : ℝ) : ℂ).re := by rw [ofReal_re]; exact ha
  have h := Complex.tsum_exp_neg_quadratic hac (I * x)
  have h1 : ∀ n : ℤ, cexp (-(t * (2 * Real.pi ^ 2 * (n : ℂ) ^ 2)) + 2 * Real.pi * I * (n * x)) =
      cexp (-Real.pi * ((2 * Real.pi * t : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * Real.pi * (I * x) * n) := by
    intro n
    congr 1
    push_cast
    ring
  have h2 : ∀ l : ℤ, cexp (-Real.pi / ((2 * Real.pi * t : ℝ) : ℂ) * ((l : ℂ) + I * (I * x)) ^ 2) =
      ((Real.exp (-(x - l) ^ 2 / (2 * t)) : ℝ) : ℂ) := by
    intro l
    rw [ofReal_exp]
    congr 1
    have e : (l : ℂ) + I * (I * x) = l - x := by
      rw [← mul_assoc, I_mul_I]; ring
    rw [e]
    have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    ring
  simp only [h1]
  rw [h]
  simp only [h2]
  congr 1
  rw [Real.sqrt_eq_rpow, ofReal_inv, ofReal_cpow ha.le, one_div]
  push_cast
  rfl

lemma summable_gauss (a : ℝ) (ha : 0 < a) (x : ℝ) :
    Summable fun l : ℤ => Real.exp (-(a * (x - l) ^ 2)) := by
  have hpi := Real.pi_pos
  have hτ : 0 < (((a / Real.pi : ℝ) : ℂ) * I).im := by
    rw [show (((a / Real.pi : ℝ) : ℂ) * I).im = a / Real.pi by simp]
    positivity
  have h := ((summable_jacobiTheta₂_term_iff (((-(a * x / Real.pi) : ℝ) : ℂ) * I) _).2 hτ).norm
  refine (h.mul_right (Real.exp (-(a * x ^ 2)))).congr fun l => ?_
  have e : jacobiTheta₂_term l (((-(a * x / Real.pi) : ℝ) : ℂ) * I) (((a / Real.pi : ℝ) : ℂ) * I) =
      ((Real.exp (2 * a * x * l - a * l ^ 2) : ℝ) : ℂ) := by
    rw [jacobiTheta₂_term, ofReal_exp]
    congr 1
    have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [e, norm_real, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
  congr 1
  ring

/-! ### The torus -/

lemma summable_lattice {d : ℕ} (a : ℝ) (ha : 0 < a) (x : Fin d → ℝ) :
    Summable fun l : Fin d → ℤ => Real.exp (-(a * ∑ i, (x i - l i) ^ 2)) := by
  have h := (pi_prod d (fun i n => ((Real.exp (-(a * (x i - n) ^ 2)) : ℝ) : ℂ)) fun i => by
    refine (summable_gauss a ha (x i)).congr fun l => ?_
    rw [norm_real, Real.norm_eq_abs, Real.abs_exp]).1
  refine h.congr fun l => ?_
  rw [← ofReal_prod, norm_real, ← Real.exp_sum, Real.norm_eq_abs, Real.abs_exp, Finset.mul_sum,
    Finset.sum_neg_distrib]

lemma heat_eq (n : ℕ) (t : ℝ) (x : Fin (2 * n) → ℝ) (ht : 0 < t) :
    heat n t x = (((2 * Real.pi * t) ^ n)⁻¹ *
      ∑' l : Fin (2 * n) → ℤ, Real.exp (-(∑ i, (x i - l i) ^ 2) / (2 * t)) : ℝ) := by
  have hpi := Real.pi_pos
  have h1 : ∀ m : Fin (2 * n) → ℤ,
      cexp (-(t * (2 * Real.pi ^ 2 * ∑ i, (m i : ℂ) ^ 2))) * char m x =
        ∏ i, cexp (-(t * (2 * Real.pi ^ 2 * (m i : ℂ) ^ 2)) + 2 * Real.pi * I * (m i * x i)) := by
    intro m
    rw [char, ← Complex.exp_add, ← Complex.exp_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hs1 : ∀ i : Fin (2 * n), Summable fun k : ℤ =>
      ‖cexp (-(t * (2 * Real.pi ^ 2 * (k : ℂ) ^ 2)) + 2 * Real.pi * I * (k * x i))‖ := by
    intro i
    refine (summable_gauss (2 * Real.pi ^ 2 * t) (by positivity) 0).congr fun k => ?_
    rw [Complex.norm_exp]
    congr 1
    have : (-(t * (2 * Real.pi ^ 2 * (k : ℂ) ^ 2)) + 2 * Real.pi * I * (k * x i) : ℂ) =
        ((-(t * (2 * Real.pi ^ 2 * k ^ 2)) : ℝ) : ℂ) + ((2 * Real.pi * (k * x i) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, add_re, ofReal_re, re_ofReal_mul, I_re]
    ring
  have hs2 : ∀ i : Fin (2 * n), Summable fun l : ℤ =>
      ‖((Real.exp (-(x i - l) ^ 2 / (2 * t)) : ℝ) : ℂ)‖ := by
    intro i
    refine (summable_gauss (1 / (2 * t)) (by positivity) (x i)).congr fun k => ?_
    rw [norm_real, Real.norm_eq_abs, Real.abs_exp]
    congr 1
    ring
  unfold heat
  simp only [h1]
  rw [(pi_prod _ _ hs1).2]
  simp only [one_dim t ht]
  rw [Finset.prod_mul_distrib, ← (pi_prod _ _ hs2).2, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ofReal_mul, ofReal_tsum]
  congr 1
  · rw [← ofReal_pow, inv_pow, pow_mul, Real.sq_sqrt (by positivity)]
  · refine tsum_congr fun l => ?_
    rw [← ofReal_prod, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- The part of the lattice sum at distance `≥ √δ` is exponentially small. -/
lemma tail_bound {d : ℕ} (x : Fin d → ℝ) (S : (Fin d → ℤ) → Prop) [DecidablePred S] (δ : ℝ)
    (hS : ∀ l, S l → δ ≤ ∑ i, (x i - l i) ^ 2) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    |∑' l : Fin d → ℤ, if S l then Real.exp (-(∑ i, (x i - l i) ^ 2) / (2 * t)) else 0| ≤
      Real.exp (-(δ / 4 / t)) * ∑' l : Fin d → ℤ, Real.exp (-(1 / 4 * ∑ i, (x i - l i) ^ 2)) := by
  have hsum := (summable_lattice (1 / 4) (by norm_num) x).mul_left (Real.exp (-(δ / 4 / t)))
  have h0 : ∀ l : Fin d → ℤ, 0 ≤
      if S l then Real.exp (-(∑ i, (x i - l i) ^ 2) / (2 * t)) else 0 := by
    intro l; split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hle : ∀ l : Fin d → ℤ,
      (if S l then Real.exp (-(∑ i, (x i - l i) ^ 2) / (2 * t)) else 0) ≤
        Real.exp (-(δ / 4 / t)) * Real.exp (-(1 / 4 * ∑ i, (x i - l i) ^ 2)) := by
    intro l
    split
    · rename_i hl
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have hq := hS l hl
      have hq0 : 0 ≤ ∑ i, (x i - l i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      set q := ∑ i, (x i - l i) ^ 2
      have e1 : -q / (2 * t) = -(q / 4 / t) - q / 4 / t := by field_simp; ring
      have e2 : δ / 4 / t ≤ q / 4 / t := by gcongr
      have e3 : q / 4 ≤ q / 4 / t := by
        rw [le_div_iff₀ ht]; nlinarith
      rw [e1]; linarith
    · positivity
  rw [abs_of_nonneg (tsum_nonneg h0), ← tsum_mul_left]
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le h0 hle hsum) hsum

lemma exp_small (n N : ℕ) (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 < t) :
    ((2 * Real.pi * t) ^ n)⁻¹ * Real.exp (-(c / t)) ≤
      ((2 * Real.pi) ^ n)⁻¹ * ((N + n).factorial / c ^ (N + n)) * t ^ N := by
  have hpi := Real.pi_pos
  have h1 := Real.pow_div_factorial_le_exp (c / t) (by positivity) (N + n)
  have h2 : Real.exp (-(c / t)) ≤ (N + n).factorial / c ^ (N + n) * t ^ (N + n) := by
    rw [Real.exp_neg]
    have h3 : 0 < (c / t) ^ (N + n) / ((N + n).factorial : ℝ) := by positivity
    calc (Real.exp (c / t))⁻¹ ≤ ((c / t) ^ (N + n) / ((N + n).factorial : ℝ))⁻¹ :=
          inv_anti₀ h3 h1
      _ = _ := by rw [div_pow]; field_simp
  calc ((2 * Real.pi * t) ^ n)⁻¹ * Real.exp (-(c / t))
      ≤ ((2 * Real.pi * t) ^ n)⁻¹ * ((N + n).factorial / c ^ (N + n) * t ^ (N + n)) := by gcongr
    _ = _ := by rw [mul_pow, pow_add t]; field_simp

lemma tail_isBigO (n N : ℕ) (x : Fin (2 * n) → ℝ) (S : (Fin (2 * n) → ℤ) → Prop) [DecidablePred S]
    (δ : ℝ) (hδ : 0 < δ) (hS : ∀ l, S l → δ ≤ ∑ i, (x i - l i) ^ 2) (g : ℝ → ℂ)
    (hg : ∀ t, 0 < t → g t = (((2 * Real.pi * t) ^ n)⁻¹ * ∑' l : Fin (2 * n) → ℤ,
      if S l then Real.exp (-(∑ i, (x i - l i) ^ 2) / (2 * t)) else 0 : ℝ)) :
    g =O[𝓝[>] 0] fun t : ℝ => t ^ N := by
  have hpi := Real.pi_pos
  set C := ∑' l : Fin (2 * n) → ℤ, Real.exp (-(1 / 4 * ∑ i, (x i - l i) ^ 2)) with hC
  have hC0 : 0 ≤ C := tsum_nonneg fun l => (Real.exp_pos _).le
  refine IsBigO.of_bound (((2 * Real.pi) ^ n)⁻¹ * ((N + n).factorial / (δ / 4) ^ (N + n)) * C) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have ht0 : 0 < t := ht.1
  rw [hg t ht0, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < t ^ N)]
  calc ((2 * Real.pi * t) ^ n)⁻¹ * _
      ≤ ((2 * Real.pi * t) ^ n)⁻¹ * (Real.exp (-(δ / 4 / t)) * C) := by
        gcongr
        exact tail_bound x S δ hS t ht0 ht.2
    _ = (((2 * Real.pi * t) ^ n)⁻¹ * Real.exp (-(δ / 4 / t))) * C := by ring
    _ ≤ (((2 * Real.pi) ^ n)⁻¹ * ((N + n).factorial / (δ / 4) ^ (N + n)) * t ^ N) * C := by
        exact mul_le_mul_of_nonneg_right (exp_small n N (δ / 4) (by positivity) t ht0) hC0
    _ = _ := by ring

lemma diagonal (n N : ℕ) : (fun t : ℝ => heat n t 0 - (((2 * Real.pi * t) ^ n)⁻¹ : ℝ))
      =O[𝓝[>] 0] fun t : ℝ => t ^ N := by
  classical
  refine tail_isBigO n N 0 (fun l => l ≠ 0) 1 one_pos ?_ _ ?_
  · intro l hl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
    have h1 : (1 : ℝ) ≤ ((0 : Fin (2 * n) → ℝ) i - l i) ^ 2 := by
      have h2 : 1 ≤ (l i) ^ 2 := by
        have : 0 < (l i) ^ 2 := by
          have : l i ≠ 0 := hi
          positivity
        omega
      have h3 : (1 : ℝ) ≤ (l i : ℝ) ^ 2 := by exact_mod_cast h2
      simpa using h3
    exact h1.trans (Finset.single_le_sum
      (f := fun i => ((0 : Fin (2 * n) → ℝ) i - l i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  · intro t ht
    have hs : Summable fun l : Fin (2 * n) → ℤ =>
        Real.exp (-(∑ i, ((0 : Fin (2 * n) → ℝ) i - l i) ^ 2) / (2 * t)) := by
      refine (summable_lattice (1 / (2 * t)) (by positivity) 0).congr fun l => ?_
      congr 1; ring
    rw [heat_eq n t 0 ht, hs.tsum_eq_add_tsum_ite 0, ← ofReal_sub]
    congr 1
    have e0 : Real.exp (-(∑ i, ((0 : Fin (2 * n) → ℝ) i -
        (((0 : Fin (2 * n) → ℤ) i : ℤ) : ℝ)) ^ 2) / (2 * t)) = 1 := by simp
    rw [e0, mul_add, mul_one, add_sub_cancel_left]
    congr 1
    refine tsum_congr fun l => ?_
    by_cases hl : l = 0 <;> simp [hl]

lemma off_diagonal (n N : ℕ) (x : Fin (2 * n) → ℝ) (hx : ∃ i, ∀ l : ℤ, x i ≠ l) :
    (fun t : ℝ => heat n t x) =O[𝓝[>] 0] fun t : ℝ => t ^ N := by
  classical
  obtain ⟨i, hi⟩ := hx
  have hne : x i - round (x i) ≠ 0 := sub_ne_zero.2 (hi _)
  refine tail_isBigO n N x (fun _ => True) ((x i - round (x i)) ^ 2) (by positivity) ?_ _ ?_
  · intro l _
    have h1 : (x i - round (x i)) ^ 2 ≤ (x i - l i) ^ 2 := sq_le_sq.2 (round_le (x i) (l i))
    exact h1.trans (Finset.single_le_sum
      (f := fun i => (x i - l i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  · intro t ht
    simp only [if_true]
    exact heat_eq n t x ht

/-! ### The spectrum -/

lemma char_eigen (d : ℕ) (m : Fin d → ℤ) (x : Fin d → ℝ) :
    kodaira (char m) x = (2 * Real.pi ^ 2 * ∑ i, (m i : ℂ) ^ 2) * char m x := by
  have key : ∀ i, deriv (deriv fun s : ℝ => char m (Function.update x i s)) (x i) =
      (2 * Real.pi * I * m i) ^ 2 * char m x := by
    intro i
    set c : ℂ := 2 * Real.pi * I * m i with hc
    set b : ℂ := 2 * Real.pi * I * ∑ j ∈ Finset.univ.erase i, (m j : ℂ) * (x j : ℂ) with hb
    have h1 : (fun s : ℝ => char m (Function.update x i s)) = fun s : ℝ => cexp (c * s + b) := by
      funext s
      rw [char, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, mul_add]
      congr 2
      · rw [hc]; ring
      · rw [hb]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => cexp (c * s + b)) (c * cexp (c * s + b)) s := by
      intro s
      have h3 : HasDerivAt (fun s : ℝ => c * (s : ℂ) + b) c s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.const_mul c).add_const b
      have h4 := h3.cexp
      rwa [mul_comm] at h4
    have h5 : deriv (fun s : ℝ => cexp (c * s + b)) = fun s : ℝ => c * cexp (c * s + b) :=
      funext fun s => (h2 s).deriv
    rw [h1, h5, ((h2 (x i)).const_mul c).deriv, ← mul_assoc, ← sq]
    congr 1
    have := congrFun h1 (x i)
    simp only [Function.update_eq_self] at this
    exact this.symm
  unfold kodaira
  simp only [key]
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, mul_pow, I_sq]
  ring

end OMA.P67719

open OMA.P67719 in
theorem OMA.solution : type_of% @OMA.S_mo_67719.main := by
  refine ⟨?_, char_eigen, fun n t x ht => heat_eq n t x ht, diagonal, off_diagonal⟩
  intro V _ _ ξ ω
  have h := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ V))
    (innerSL ℂ ξ).toLinearMap ξ ω
  have e : (innerSL ℂ ξ).toLinearMap ξ = (‖ξ‖ : ℂ) ^ 2 := by
    show inner ℂ ξ ξ = _
    exact inner_self_eq_norm_sq_to_K ξ
  rw [e] at h
  rw [show CliffordAlgebra.contractLeft (innerSL ℂ ξ).toLinearMap (ExteriorAlgebra.ι ℂ ξ * ω) = _
    from h]
  exact add_sub_cancel _ _
