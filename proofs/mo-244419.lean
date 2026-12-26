import OMAStatements.S_mo_244419
import Mathlib

open MeasureTheory Topology Filter OMA.S_mo_244419

namespace Aux244419

section closure

variable {n : ℕ}

lemma inter {S T : Set (Fin n → ℝ)} (hS : IsSemialg S) (hT : IsSemialg T) : IsSemialg (S ∩ T) := by
  have := ((hS.compl).union _ _ hT.compl).compl
  rwa [← Set.compl_inter, compl_compl] at this

lemma nonneg (p : MvPolynomial (Fin n) ℝ) : IsSemialg {x | 0 ≤ MvPolynomial.eval x p} := by
  have := (IsSemialg.pos (-p)).compl
  convert this using 1
  ext x
  simp

lemma zero (p : MvPolynomial (Fin n) ℝ) : IsSemialg {x | MvPolynomial.eval x p = 0} := by
  convert inter (nonneg p) (nonneg (-p)) using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, map_neg]
  constructor
  · intro h; rw [h]; simp
  · rintro ⟨h1, h2⟩; linarith

lemma empty : IsSemialg (∅ : Set (Fin n → ℝ)) := by
  convert IsSemialg.pos (0 : MvPolynomial (Fin n) ℝ) using 1
  ext x; simp

lemma interval (I : Set ℝ) (hI : I.OrdConnected) : IsSemialg {x : Fin 1 → ℝ | x 0 ∈ I} := by
  have gt : ∀ a : ℝ, IsSemialg {x : Fin 1 → ℝ | a < x 0} := fun a => by
    convert IsSemialg.pos (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C a) using 1
    ext x; simp
  have lt : ∀ a : ℝ, IsSemialg {x : Fin 1 → ℝ | x 0 < a} := fun a => by
    convert IsSemialg.pos (MvPolynomial.C a - MvPolynomial.X (0 : Fin 1)) using 1
    ext x; simp
  have ge : ∀ a : ℝ, IsSemialg {x : Fin 1 → ℝ | a ≤ x 0} := fun a => by
    convert (lt a).compl using 1
    ext x; simp
  have le : ∀ a : ℝ, IsSemialg {x : Fin 1 → ℝ | x 0 ≤ a} := fun a => by
    convert (gt a).compl using 1
    ext x; simp
  have h := hI.isPreconnected.mem_intervals
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact inter (ge _) (le _)
  · exact inter (ge _) (lt _)
  · exact inter (gt _) (le _)
  · exact inter (gt _) (lt _)
  · exact ge _
  · exact gt _
  · exact le _
  · exact lt _
  · convert (empty (n := 1)).compl using 1
    ext x; simp
  · exact empty

lemma locally_const {S : Set (Fin n → ℝ)} (hS : IsSemialg S) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q ≠ 0 ∧ ∀ x, MvPolynomial.eval x Q ≠ 0 → ∀ᶠ y in 𝓝 x, (y ∈ S ↔ x ∈ S) := by
  induction hS with
  | pos p =>
    by_cases hp : p = 0
    · refine ⟨1, one_ne_zero, fun x _ => Eventually.of_forall fun y => ?_⟩
      rw [hp]; simp
    · refine ⟨p, hp, fun x hx => ?_⟩
      have hc : ContinuousAt (fun y => MvPolynomial.eval y p) x := (MvPolynomial.continuous_eval p).continuousAt
      rcases lt_or_gt_of_ne hx with h | h
      · filter_upwards [hc.eventually_lt_const h] with y hy
        exact ⟨fun h' => absurd h' (not_lt.2 (le_of_lt hy)), fun h' => absurd h' (not_lt.2 (le_of_lt h))⟩
      · filter_upwards [hc.eventually_const_lt h] with y hy
        exact ⟨fun _ => h, fun _ => hy⟩
  | compl S _ ih =>
    obtain ⟨Q, hQ, h⟩ := ih
    refine ⟨Q, hQ, fun x hx => ?_⟩
    filter_upwards [h x hx] with y hy
    exact not_congr hy
  | union S T _ _ ih1 ih2 =>
    obtain ⟨Q, hQ, h⟩ := ih1
    obtain ⟨R, hR, h'⟩ := ih2
    refine ⟨Q * R, mul_ne_zero hQ hR, fun x hx => ?_⟩
    rw [map_mul] at hx
    filter_upwards [h x (left_ne_zero_of_mul hx), h' x (right_ne_zero_of_mul hx)] with y hy hy'
    exact or_congr hy hy'

end closure

section growth

/-- A polynomial in one of the variables Fin 1 as a univariate polynomial. -/
noncomputable def uni (q : MvPolynomial (Fin 1) ℝ) : Polynomial ℝ := MvPolynomial.aeval (fun _ => Polynomial.X) q

lemma uni_eval (q : MvPolynomial (Fin 1) ℝ) (t : ℝ) : (uni q).eval t = MvPolynomial.eval (fun _ => t) q := by
  unfold uni
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp, map_mul]; simp

lemma uni_zero (q : MvPolynomial (Fin 1) ℝ) (h : uni q = 0) : q = 0 := by
  apply MvPolynomial.funext
  intro s
  have : s = fun _ => s 0 := by funext i; rw [Subsingleton.elim i 0]
  rw [this, ← uni_eval, h]; simp

/-- The inverse of the function log(1 + a^2). -/
noncomputable def root (t : ℝ) : ℝ := √(Real.exp t - 1)

lemma root_pos {t : ℝ} (ht : 0 < t) : 0 < root t :=
  Real.sqrt_pos.2 (by have := Real.add_one_lt_exp ht.ne'; linarith)

lemma root_sq {t : ℝ} (ht : 0 < t) : root t ^ 2 = Real.exp t - 1 :=
  Real.sq_sqrt (by have := Real.add_one_lt_exp ht.ne'; linarith)

lemma root_log {t : ℝ} (ht : 0 < t) : Real.log (1 + root t ^ 2) = t := by
  rw [root_sq ht, add_sub_cancel, Real.log_exp]

lemma poly_div_root (p : Polynomial ℝ) : Tendsto (fun t => p.eval t / root t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => (p ^ 2).eval t / Real.exp t) atTop (𝓝 0) := Polynomial.tendsto_div_exp_atTop _
  have h2 : Tendsto (fun t => 2 * ((p ^ 2).eval t / Real.exp t)) atTop (𝓝 0) := by
    simpa using h1.const_mul 2
  have h3 : Tendsto (fun t => (p.eval t / root t) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) ?_ h2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hpos : 0 < t := by linarith
    have he : 2 ≤ Real.exp t := by have := Real.add_one_le_exp t; linarith
    rw [div_pow, root_sq hpos, Polynomial.eval_pow, mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [sq_nonneg (p.eval t)]
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at h4
  have h5 : (Real.sqrt ∘ fun t => (p.eval t / root t) ^ 2) = fun t => |p.eval t / root t| := by
    funext t; exact Real.sqrt_sq_eq_abs _
  rw [h5] at h4
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h4

lemma root_ge_one {t : ℝ} (ht : 1 ≤ t) : 1 ≤ root t := by
  have := Real.add_one_le_exp t
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma transcendence (Q : MvPolynomial (Fin 2) ℝ)
    (h : ∀ a : ℝ, MvPolynomial.eval ![a, Real.log (1 + a ^ 2)] Q = 0) : Q = 0 := by
  by_contra hQ
  set P := MvPolynomial.finSuccEquiv ℝ 1 Q with hP
  have hP0 : P ≠ 0 := by
    rw [hP]; exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℝ 1).injective).2 hQ
  set J := P.natDegree with hJ
  have hlead : P.coeff J ≠ 0 := by
    rw [hJ, Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.2 hP0
  have hev : ∀ t : ℝ, 0 < t → ∑ j ∈ Finset.range (J + 1), (uni (P.coeff j)).eval t * root t ^ j = 0 := by
    intro t ht
    have h1 := h (root t)
    rw [root_log ht] at h1
    have h2 : (![root t, t] : Fin 2 → ℝ) = Fin.cons (root t) (fun _ => t) := by
      funext i; fin_cases i <;> rfl
    rw [h2, MvPolynomial.eval_eq_eval_mv_eval', ← hP] at h1
    rw [Polynomial.eval_eq_sum_range' (n := J + 1) (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => by rw [uni_eval, Polynomial.coeff_map]
  have htend : Tendsto (fun t => (uni (P.coeff J)).eval t) atTop (𝓝 0) := by
    have hsum : Tendsto (fun t => -∑ j ∈ Finset.range J, (uni (P.coeff j)).eval t * root t ^ j / root t ^ J) atTop
        (𝓝 (-∑ j ∈ Finset.range J, (0 : ℝ))) := by
      refine (tendsto_finsetSum _ fun j hj => ?_).neg
      have hjJ : j + 1 ≤ J := Finset.mem_range.1 hj
      refine squeeze_zero_norm' ?_ ((tendsto_zero_iff_abs_tendsto_zero _).1 (poly_div_root (uni (P.coeff j))))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hr := root_ge_one ht
      have hr0 : 0 < root t := by linarith
      change ‖_‖ ≤ |_|
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_div, abs_of_pos hr0, abs_of_pos (pow_pos hr0 j),
        abs_of_pos (pow_pos hr0 J), div_le_div_iff₀ (pow_pos hr0 J) hr0, mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hjJ) (abs_nonneg _)
    rw [Finset.sum_const_zero, neg_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 := hev t ht
    have hr0 := pow_pos (root_pos ht) J
    rw [Finset.sum_range_succ] at h1
    rw [← Finset.sum_div, neg_eq_iff_eq_neg, div_eq_iff hr0.ne']
    linarith
  have h0 := (Polynomial.tendsto_nhds_iff _).1 htend
  exact hlead (uni_zero _ (Polynomial.leadingCoeff_eq_zero.1 h0.1))

end growth

section integral

/-- The integrand. -/
noncomputable def f (x : Fin 2 → ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Ioo 0 1) fun y => x 1 - x 0 ^ 2 / (1 + x 0 ^ 2 * y)

lemma den_pos (a y : ℝ) (hy : 0 ≤ y) : 0 < 1 + a ^ 2 * y := by positivity

lemma f_cont (x : Fin 2 → ℝ) : ContinuousOn (fun y => x 1 - x 0 ^ 2 / (1 + x 0 ^ 2 * y)) (Set.Icc 0 1) := by
  refine continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun y hy => (den_pos _ y hy.1).ne')

lemma f_int (x : Fin 2 → ℝ) : Integrable (f x) := by
  unfold f
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact ((f_cont x).integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self

lemma f_integral (x : Fin 2 → ℝ) : ∫ y, f x y = x 1 - Real.log (1 + x 0 ^ 2) := by
  unfold f
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hsub : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => x 1 * y - Real.log (1 + x 0 ^ 2 * y))]
  · simp
  · intro y hy
    rw [hsub] at hy
    have h1 : HasDerivAt (fun y : ℝ => 1 + x 0 ^ 2 * y) (x 0 ^ 2) y := by
      simpa using ((hasDerivAt_id y).const_mul (x 0 ^ 2)).const_add 1
    have h2 : HasDerivAt (fun y : ℝ => x 1 * y) (x 1) y := by
      simpa using (hasDerivAt_id y).const_mul (x 1)
    exact h2.sub (h1.log (den_pos _ y hy.1).ne')
  · apply ContinuousOn.intervalIntegrable
    rw [hsub]
    exact f_cont x

lemma f_semialg : IsSemialg {z : Fin 4 → ℝ | z 3 = f ![z 0, z 1] (z 2)} := by
  let A : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 2
  let B : MvPolynomial (Fin 4) ℝ := 1 - MvPolynomial.X 2
  let P : MvPolynomial (Fin 4) ℝ := (MvPolynomial.X 3 - MvPolynomial.X 1) *
    (1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2) + MvPolynomial.X 0 ^ 2
  have hI := inter (IsSemialg.pos A) (IsSemialg.pos B)
  convert (inter hI (zero P)).union _ _ (inter hI.compl (zero (MvPolynomial.X 3))) using 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, A, B, P, map_add, map_sub,
    map_mul, map_one, map_pow, MvPolynomial.eval_X]
  unfold f
  by_cases h : z 2 ∈ Set.Ioo (0 : ℝ) 1
  · have h' : 0 < z 2 ∧ 0 < 1 - z 2 := ⟨h.1, sub_pos.2 h.2⟩
    have hd := (den_pos (z 0) (z 2) h.1.le).ne'
    rw [Set.indicator_of_mem h]
    change z 3 = z 1 - z 0 ^ 2 / (1 + z 0 ^ 2 * z 2) ↔ _
    constructor
    · intro h1
      left
      refine ⟨h', ?_⟩
      rw [h1]; field_simp; ring
    · rintro (⟨_, h1⟩ | ⟨h1, _⟩)
      · field_simp
        linear_combination h1
      · exact absurd h' h1
  · have h' : ¬ (0 < z 2 ∧ 0 < 1 - z 2) := fun h1 => h ⟨h1.1, sub_pos.1 h1.2⟩
    rw [Set.indicator_of_notMem h]
    constructor
    · intro h1; exact Or.inr ⟨h', h1⟩
    · rintro (⟨h1, _⟩ | ⟨_, h1⟩)
      · exact absurd h1 h'
      · exact h1

lemma f_analytic : AnalyticOnNhd ℝ (fun x => ∫ y, f x y) Set.univ := by
  intro x _
  have h : (fun x => ∫ y, f x y) = fun x : Fin 2 → ℝ => x 1 - Real.log (1 + x 0 ^ 2) := funext f_integral
  rw [h]
  have hp : ∀ i : Fin 2, AnalyticAt ℝ (fun x : Fin 2 → ℝ => x i) x := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).analyticAt x
  have h2 : AnalyticAt ℝ (fun x : Fin 2 → ℝ => 1 + x 0 ^ 2) x := analyticAt_const.add ((hp 0).pow 2)
  have h3 : 0 < 1 + x 0 ^ 2 := by positivity
  exact (hp 1).sub (AnalyticAt.comp (g := Real.log) (f := fun x : Fin 2 → ℝ => 1 + x 0 ^ 2) (analyticAt_log h3) h2)

lemma f_cover (N : ℕ) (C : Fin N → Set (Fin 2 → ℝ)) (hC : ∀ i, IsSemialg (C i)) (hU : (⋃ i, C i) = Set.univ) :
    ∃ i, ∃ x ∈ C i, ∃ x' ∈ C i, ∫ y, f x y < 0 ∧ 0 ≤ ∫ y, f x' y := by
  by_contra hcon
  push Not at hcon
  choose Q hQ0 hQ using fun i => locally_const (hC i)
  have hprod : ∏ i, Q i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hQ0 i
  apply hprod
  apply transcendence
  intro a
  by_contra hne
  set x : Fin 2 → ℝ := ![a, Real.log (1 + a ^ 2)] with hx
  rw [map_prod] at hne
  replace hne := Finset.prod_ne_zero_iff.1 hne
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU ▸ Set.mem_univ x : x ∈ ⋃ i, C i)
  have hev := hQ i x (hne i (Finset.mem_univ i))
  have hpath : Tendsto (fun s : ℝ => (![a, Real.log (1 + a ^ 2) - s] : Fin 2 → ℝ)) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous fun s : ℝ => (![a, Real.log (1 + a ^ 2) - s] : Fin 2 → ℝ) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_const.sub continuous_id
    have h0 := hc.tendsto 0
    rw [sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((hpath.eventually hev).and self_mem_nhdsWithin).exists
  have h1 := hcon i _ (hs.2 hi) x hi (by
    rw [f_integral]
    change Real.log (1 + a ^ 2) - s - Real.log (1 + a ^ 2) < 0
    have : (0 : ℝ) < s := hs0
    linarith)
  rw [f_integral] at h1
  change Real.log (1 + a ^ 2) - Real.log (1 + a ^ 2) < 0 at h1
  linarith

end integral

end Aux244419

open Aux244419 in
theorem OMA.solution : type_of% @OMA.S_mo_244419.main :=
  ⟨interval, f, f_semialg, f_int, f_analytic, f_cover⟩
