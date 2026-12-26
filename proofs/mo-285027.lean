import OMAStatements.S_mo_285027
import Mathlib

open OMA.S_mo_285027

namespace OMA_Helpers

lemma lift_of_homotopic {T : Type} [TopologicalSpace T] (f0 f1 : C(T, Circle))
    (h : ContinuousMap.Homotopic f0 f1) (g0 : C(T, ℝ)) (h0 : ∀ t, f0 t = Circle.exp (g0 t)) :
    ∃ g1 : C(T, ℝ), ∀ t, f1 t = Circle.exp (g1 t) := by
  obtain ⟨F⟩ := h
  have H0 : ∀ a, F.toContinuousMap (0, a) = Circle.exp (g0 a) := fun a => by
    rw [← h0 a]; exact F.map_zero_left a
  let G := Circle.isCoveringMap_exp.liftHomotopy F.toContinuousMap g0 H0
  refine ⟨G.comp ((ContinuousMap.const T 1).prodMk (ContinuousMap.id T)), fun t => ?_⟩
  have := congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts F.toContinuousMap g0 H0) (1, t)
  exact (this.trans (F.map_one_left t)).symm

lemma homotopic_of_lifts {T : Type} [TopologicalSpace T] (f0 f1 : C(T, Circle))
    (g0 g1 : C(T, ℝ)) (h0 : ∀ t, f0 t = Circle.exp (g0 t)) (h1 : ∀ t, f1 t = Circle.exp (g1 t)) :
    ContinuousMap.Homotopic f0 f1 := by
  refine ⟨⟨⟨fun p => Circle.exp ((1 - (p.1 : ℝ)) * g0 p.2 + p.1 * g1 p.2), by fun_prop⟩, ?_, ?_⟩⟩
  · intro t; simp [h0]
  · intro t; simp [h1]

lemma lift_contractible {T : Type} [TopologicalSpace T] [ContractibleSpace T] (f : C(T, Circle)) :
    ∃ g : C(T, ℝ), ∀ t, f t = Circle.exp (g t) := by
  obtain ⟨y, hy⟩ := (id_nullhomotopic T).comp_right f
  obtain ⟨r, hr⟩ := Circle.exp_surjective y
  exact lift_of_homotopic _ _ hy.symm (ContinuousMap.const T r) (fun t => by simp [hr])

lemma const_of_exp (h : ℝ → ℝ) (hc : Continuous h) (h1 : ∀ x, Circle.exp (h x) = 1) (x y : ℝ) :
    h x = h y := by
  have := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := h) (g₂ := fun _ => h y) hc
    continuous_const (by ext t; simp [h1]) y rfl
  exact congr_fun this x

noncomputable def s (z : ℂ) : ℝ := √(1 - (z.re ^ 2 + z.im ^ 2))

noncomputable def v (z : ℂ) : Fin 3 → ℝ := ![z.re, z.im, s z]

noncomputable def q (z : ℂ) : E3 × Matrix (Fin 3) (Fin 3) ℝ :=
  (WithLp.toLp 2 ![-(2 * s z * z.re), -(2 * s z * z.im), 1 - 2 * s z * s z],
    Matrix.of fun i j => v z i * v z j)

lemma s_cont : Continuous s := by unfold s; fun_prop

lemma v_cont : Continuous v := by
  have := s_cont
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [v] <;> fun_prop

lemma q_cont : Continuous q := by
  have := s_cont
  have hv := v_cont
  refine Continuous.prodMk ?_ ?_
  · refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    exact ((continuous_apply i).comp hv).mul ((continuous_apply j).comp hv)

lemma N_val (i : Fin 3) : N i = ![0, 0, 1] i := by
  fin_cases i <;> simp [N]

lemma nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma nsq3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

lemma s_sq {z : ℂ} (hz : ‖z‖ ≤ 1) : s z ^ 2 = 1 - (z.re ^ 2 + z.im ^ 2) := by
  have := nsq z
  exact Real.sq_sqrt (by nlinarith [norm_nonneg z])

lemma mem_X (x : E3) : x ∈ X ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have : x ∈ X ↔ ‖x‖ = 1 := by simp [X]
  rw [this, ← sq_eq_sq₀ (norm_nonneg x) zero_le_one, nsq3, one_pow]

lemma q_ball {z : ℂ} (hz : ‖z‖ < 1) : q z ∈ {y : E3 × Matrix (Fin 3) (Fin 3) ℝ |
    y.1 ∈ X ∧ y.1 ≠ N ∧ y.2 = line (y.1 - N)} := by
  have h1 := s_sq hz.le
  have h2 := nsq z
  have hs : 0 < s z := Real.sqrt_pos.2 (by nlinarith [norm_nonneg z])
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_X]; simp [q]
    linear_combination (4 * s z ^ 2) * h1
  · intro h
    have := congrArg (fun x : E3 => x 2) h
    simp only [N_val] at this
    simp [q] at this
    exact hs.ne' this
  · have hn : ‖(q z).1 - N‖ ^ 2 = 4 * s z ^ 2 := by
      rw [nsq3]
      simp [N_val, q]
      linear_combination (4 * s z ^ 2) * h1
    ext i j
    simp only [line, Matrix.of_apply, hn]
    have hi : ∀ i, ((q z).1 - N) i = -(2 * s z) * v z i := by
      intro i
      fin_cases i <;> simp [q, N_val, v]
    rw [hi, hi]
    simp only [q, Matrix.of_apply]
    field_simp
    ring

lemma q_mem {z : ℂ} (hz : ‖z‖ ≤ 1) : q z ∈ Bl := by
  have : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hz
  exact map_mem_closure q_cont this fun w hw => q_ball (mem_ball_zero_iff.1 hw)

lemma q_surj {y : E3 × Matrix (Fin 3) (Fin 3) ℝ} (hy : y ∈ Bl) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ q z = y := by
  have hcl : IsClosed (q '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image q_cont).isClosed
  suffices h : Bl ⊆ q '' Metric.closedBall 0 1 by
    obtain ⟨z, hz, h⟩ := h hy
    exact ⟨z, mem_closedBall_zero_iff.1 hz, h⟩
  refine closure_minimal ?_ hcl
  rintro ⟨x, M⟩ ⟨hx, hN, hM⟩
  simp only at hx hN hM
  rw [mem_X] at hx
  have hx2 : x 2 < 1 := by
    by_contra hc
    push Not at hc
    apply hN
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h2 : x 2 = 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i
    rw [N_val]
    fin_cases i <;> simp [h0, h1, h2]
  obtain ⟨n, hn, hn2⟩ : ∃ n : ℝ, 0 < n ∧ n ^ 2 = 2 * (1 - x 2) :=
    ⟨√(2 * (1 - x 2)), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  have hsum : (-x 0 / n) ^ 2 + (-x 1 / n) ^ 2 = 1 - ((1 - x 2) / n) ^ 2 := by
    field_simp
    linear_combination hx - hn2
  let z : ℂ := ⟨-x 0 / n, -x 1 / n⟩
  have hs : s z = (1 - x 2) / n := by
    simp only [s, z]
    rw [hsum, sub_sub_cancel]
    exact Real.sqrt_sq (div_nonneg (by linarith) hn.le)
  have hz : ‖z‖ ≤ 1 := by
    have h1 : ‖z‖ ^ 2 = 1 - ((1 - x 2) / n) ^ 2 := (nsq z).trans hsum
    nlinarith [sq_nonneg ((1 - x 2) / n), norm_nonneg z]
  have hv : ∀ i, (x - N) i = -n * v z i := by
    intro i
    fin_cases i <;> simp [N_val, v, hs] <;> (try simp [z]) <;> field_simp <;> ring
  have hnn : ‖x - N‖ ^ 2 = n ^ 2 := by
    rw [nsq3]
    simp [N_val]
    linear_combination hx - hn2
  refine ⟨z, mem_closedBall_zero_iff.2 hz, Prod.ext ?_ ?_⟩
  · ext i
    have e : ∀ a : ℝ, 2 * ((1 - x 2) / n) * (a / n) = a := by
      intro a; field_simp; linear_combination (-a) * hn2
    fin_cases i <;> simp [q, hs]
    · simp only [z]; rw [e]; ring
    · simp only [z]; rw [e]; ring
    · rw [e]; ring
  · simp only [hM]
    ext i j
    simp only [line, Matrix.of_apply, hnn, hv, q]
    field_simp

lemma sq_add_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
    pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩

lemma q_inj {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : q z = q w) :
    z = w ∨ (‖z‖ = 1 ∧ w = -z) := by
  have h1 := s_sq hz
  have h2 := s_sq hw
  have hm : ∀ i j, v z i * v z j = v w i * v w j := fun i j =>
    congr_fun (congr_fun (congrArg Prod.snd h) i) j
  have a00 : z.re * z.re = w.re * w.re := hm 0 0
  have a01 : z.re * z.im = w.re * w.im := hm 0 1
  have a02 : z.re * s z = w.re * s w := hm 0 2
  have a11 : z.im * z.im = w.im * w.im := hm 1 1
  have a12 : z.im * s z = w.im * s w := hm 1 2
  have a22 : s z * s z = s w * s w := hm 2 2
  have sz : 0 ≤ s z := Real.sqrt_nonneg _
  have sw : 0 ≤ s w := Real.sqrt_nonneg _
  have hs : s z = s w := (mul_self_inj sz sw).1 a22
  rcases eq_or_lt_of_le sz with h0 | h0
  · have hz1 : z.re ^ 2 + z.im ^ 2 = 1 := by rw [← h0] at h1; linarith
    have hw1 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← hs, ← h0] at h2; linarith
    have hd' : (z.re * w.re + z.im * w.im - 1) * (z.re * w.re + z.im * w.im + 1) = 0 := by
      linear_combination w.re ^ 2 * a00 + 2 * w.re * w.im * a01 + w.im ^ 2 * a11 +
        (w.re ^ 2 + w.im ^ 2 + 1) * hw1
    rcases mul_eq_zero.1 hd' with hd | hd
    · left
      obtain ⟨h3, h4⟩ := sq_add_zero (a := z.re - w.re) (b := z.im - w.im)
        (by linear_combination hz1 + hw1 - 2 * hd)
      exact Complex.ext (by linarith) (by linarith)
    · right
      obtain ⟨h3, h4⟩ := sq_add_zero (a := z.re + w.re) (b := z.im + w.im)
        (by linear_combination hz1 + hw1 + 2 * hd)
      refine ⟨?_, Complex.ext ?_ ?_⟩
      · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((nsq z).trans hz1)
      · rw [Complex.neg_re]; linarith
      · rw [Complex.neg_im]; linarith
  · left
    rw [← hs] at a02 a12
    exact Complex.ext (mul_right_cancel₀ h0.ne' a02) (mul_right_cancel₀ h0.ne' a12)

lemma q_circ {z : ℂ} (hz : ‖z‖ = 1) : (q z).1 = N ∧ q (-z) = q z := by
  have h1 := s_sq hz.le
  have h2 := nsq z
  rw [← h2, hz] at h1
  have h0 : s z = 0 := by nlinarith
  have h0' : s (-z) = 0 := by rw [← h0]; simp [s]
  constructor
  · ext i; rw [N_val]; fin_cases i <;> simp [q, h0]
  · refine Prod.ext ?_ ?_
    · simp [q, h0, h0']
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [q, v, h0, h0']

abbrev D := Metric.closedBall (0 : ℂ) 1

lemma lift_Bl (f : C(Bl, Circle)) : ∃ g : C(Bl, ℝ), ∀ t, f t = Circle.exp (g t) := by
  haveI : ContractibleSpace D :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hD : ∀ z : D, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  let Q : C(D, Bl) := ⟨fun z => ⟨q z, q_mem (hD z)⟩,
    (q_cont.comp continuous_subtype_val).subtype_mk _⟩
  have hQs : Function.Surjective Q := by
    rintro ⟨y, hy⟩
    obtain ⟨z, hz, h⟩ := q_surj hy
    exact ⟨⟨z, mem_closedBall_zero_iff.2 hz⟩, Subtype.ext h⟩
  have hQ : Topology.IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous hQs
  obtain ⟨g, hg⟩ := lift_contractible (f.comp Q)
  let e : ℝ → D := fun θ => ⟨(Circle.exp θ : ℂ), by simp⟩
  have he : Continuous e := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hanti : ∀ θ, ((e (θ + Real.pi) : D) : ℂ) = -(e θ : ℂ) := by
    intro θ
    simp [e, Circle.coe_exp, add_mul, Complex.exp_add]
  have hQe : ∀ θ, Q (e (θ + Real.pi)) = Q (e θ) := by
    intro θ
    apply Subtype.ext
    change q _ = q _
    rw [hanti]
    exact (q_circ (by simp [e])).2
  have hc := const_of_exp (fun θ => g (e (θ + Real.pi)) - g (e θ)) (by fun_prop) (by
    intro θ
    rw [Circle.exp_sub, ← hg, ← hg]
    simp [hQe])
  have hzero : ∀ θ, g (e (θ + Real.pi)) = g (e θ) := by
    intro θ
    have h1 := hc (θ + Real.pi) θ
    have h2 : e (θ + Real.pi + Real.pi) = e θ := by
      apply Subtype.ext
      rw [hanti, hanti, neg_neg]
    simp only [h2] at h1
    linarith
  have hfac : Function.FactorsThrough g Q := by
    intro z w h
    have h' : q z = q w := congrArg Subtype.val h
    rcases q_inj (hD z) (hD w) h' with h | ⟨h1, h2⟩
    · rw [Subtype.ext h]
    · have ez : e (Complex.arg z) = z := by
        apply Subtype.ext
        have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
        rw [h1] at this
        simpa [e, Circle.coe_exp] using this
      have ew : e (Complex.arg z + Real.pi) = w := by
        apply Subtype.ext
        rw [hanti, ez, h2]
      rw [← ew, hzero, ez]
  refine ⟨hQ.lift g hfac, fun t => ?_⟩
  obtain ⟨z, rfl⟩ := hQs t
  have : hQ.lift g hfac (Q z) = g z := congrArg (fun k : C(D, ℝ) => k z) (hQ.lift_comp g hfac)
  rw [this, ← hg]
  rfl

lemma exc_norm (y : Exc) :
    (⟨y.1.2 0 0 - y.1.2 1 1, 2 * y.1.2 0 1⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
  obtain ⟨y, hy, hN⟩ := y
  obtain ⟨z, hz, rfl⟩ := q_surj hy
  have h1 := s_sq hz
  have h2 := congrArg (fun x : E3 => x 2) hN
  simp only [N_val] at h2
  simp [q] at h2
  rw [h2] at h1
  refine mem_sphere_zero_iff_norm.2 ?_
  have h4 : ‖(⟨(q z).2 0 0 - (q z).2 1 1, 2 * (q z).2 0 1⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [nsq]
    simp [q, v]
    linear_combination (z.re ^ 2 + z.im ^ 2 + 1) * h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4

noncomputable def c : C(Exc, Circle) where
  toFun y := ⟨_, exc_norm y⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hm : ∀ i j, Continuous fun y : Exc => y.1.2 i j := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_snd.comp continuous_subtype_val))
    have : (fun y : Exc => (⟨y.1.2 0 0 - y.1.2 1 1, 2 * y.1.2 0 1⟩ : ℂ)) =
        fun y : Exc => ((y.1.2 0 0 - y.1.2 1 1 : ℝ) : ℂ) +
          ((2 * y.1.2 0 1 : ℝ) : ℂ) * Complex.I := by
      funext y
      apply Complex.ext <;> simp
    rw [this]
    have h1 := hm 0 0
    have h2 := hm 1 1
    have h3 := hm 0 1
    fun_prop

lemma c_not : ¬ ContinuousMap.Homotopic (ContinuousMap.const Exc 1) c := by
  intro h
  obtain ⟨g, hg⟩ := lift_of_homotopic _ _ h (ContinuousMap.const _ 0) (by simp)
  let γ : ℝ → Exc := fun θ => ⟨q (Circle.exp θ), q_mem (by simp), (q_circ (by simp)).1⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (q_cont.comp ?_) _
    fun_prop
  have hcγ : ∀ θ, c (γ θ) = Circle.exp (2 * θ) := by
    intro θ
    apply Subtype.ext
    have hh : ((Circle.exp (2 * θ) : Circle) : ℂ) = (Circle.exp θ : ℂ) * (Circle.exp θ : ℂ) := by
      rw [two_mul, Circle.exp_add]; rfl
    refine Eq.trans ?_ hh.symm
    generalize hw : (Circle.exp θ : ℂ) = w
    have hcv : ((c (γ θ) : Circle) : ℂ) = ⟨w.re * w.re - w.im * w.im, 2 * (w.re * w.im)⟩ := by
      rw [← hw]; rfl
    refine hcv.trans ?_
    apply Complex.ext
    · simp
    · simp; ring
  have hc := const_of_exp (fun θ => g (γ θ) - 2 * θ) (by fun_prop) (by
    intro θ
    rw [Circle.exp_sub, ← hg, hcγ]; simp) Real.pi 0
  have : γ Real.pi = γ 0 := by
    apply Subtype.ext
    change q _ = q _
    have h1 : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by simp
    rw [h1]
    have := (q_circ (z := 1) (by simp)).2
    simpa using this
  simp only [this] at hc
  linarith [Real.pi_pos]

lemma part1 : ¬ Nonempty (H1 X × H1 Exc ≃ H1 Bl × H1 ({N} : Set E3)) := by
  rintro ⟨e⟩
  haveI : Subsingleton (H1 Bl) := ⟨by
    rintro ⟨f⟩ ⟨g⟩
    obtain ⟨f', hf⟩ := lift_Bl f
    obtain ⟨g', hg⟩ := lift_Bl g
    exact Quot.sound (homotopic_of_lifts _ _ _ _ hf hg)⟩
  haveI : ContractibleSpace ({N} : Set E3) :=
    (convex_singleton N).contractibleSpace ⟨N, rfl⟩
  haveI : Subsingleton (H1 ({N} : Set E3)) := ⟨by
    rintro ⟨f⟩ ⟨g⟩
    obtain ⟨f', hf⟩ := lift_contractible f
    obtain ⟨g', hg⟩ := lift_contractible g
    exact Quot.sound (homotopic_of_lifts _ _ _ _ hf hg)⟩
  have h := e.injective (Subsingleton.elim
    (e (Quot.mk _ (ContinuousMap.const _ 1), Quot.mk _ (ContinuousMap.const _ 1)))
    (e (Quot.mk _ (ContinuousMap.const _ 1), Quot.mk _ c)))
  have h2 := congrArg Prod.snd h
  exact c_not ((ContinuousMap.Homotopic.equivalence.quot_mk_eq_iff _ _).1 h2)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_285027.main := by
  refine ⟨part1, ?_⟩
  intro K _ HX HB HZ HE _ _ _ _ _ _ _ _ Q
  refine ⟨?_, ?_⟩
  · intro r gys h hself hlow hgen
    have hsurj : ∀ k (w : HE k), ∃ b z, Q.j k b - Q.p k z = w := by
      intro k w
      by_cases hk : k < r
      · obtain ⟨z, rfl⟩ := hlow k hk w
        exact ⟨0, -z, by simp⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hk)
        obtain ⟨z, w', rfl⟩ := hgen m w
        exact ⟨gys m w', -z, by rw [hself]; simp [add_comm]⟩
    have hδ : ∀ k, Q.δ k = 0 := fun k => LinearMap.ext fun w => (Q.exact_E k w).2 (hsurj k w)
    intro k
    refine ⟨hδ k, ?_⟩
    let φ : HX k →ₗ[K] HB k × HZ k := (Q.f k).prod (Q.i k)
    let ψ : HB k × HZ k →ₗ[K] HE k := (Q.j k).coprod (-(Q.p k))
    have hφ : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 : Q.f k x = 0 := congrArg Prod.fst hx
      have h2 : Q.i k x = 0 := congrArg Prod.snd hx
      cases k with
      | zero => exact Q.exact_zero x h1 h2
      | succ k =>
        obtain ⟨w, hw⟩ := (Q.exact_X k x).1 ⟨h1, h2⟩
        rw [← hw, hδ]; rfl
    have hψ : Function.Surjective ψ := by
      intro w
      obtain ⟨b, z, hw⟩ := hsurj k w
      exact ⟨(b, z), by simp [ψ, ← hw, sub_eq_add_neg]⟩
    have hex : Function.Exact φ ψ := by
      rintro ⟨b, z⟩
      have h1 := Q.exact_BZ k b z
      have h2 : ψ (b, z) = 0 ↔ Q.j k b = Q.p k z := by
        simp [ψ, ← sub_eq_add_neg, sub_eq_zero]
      rw [h2, h1]
      simp [φ]
    obtain ⟨l, hl⟩ := ψ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hψ)
    refine ⟨LinearEquiv.ofBijective (φ.coprod l) ⟨?_, ?_⟩⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, w⟩ hx
      have hl' : ∀ w, ψ (l w) = w := fun w => LinearMap.congr_fun hl w
      have h1 : φ x + l w = 0 := by simpa using hx
      have h2 := congrArg ψ h1
      rw [map_add, hex.apply_apply_eq_zero, hl', zero_add, map_zero] at h2
      subst h2
      rw [map_zero, add_zero] at h1
      rw [hφ (h1.trans (map_zero φ).symm)]
      rfl
    · intro y
      have hl' : ∀ w, ψ (l w) = w := fun w => LinearMap.congr_fun hl w
      obtain ⟨x, hx⟩ := (hex (y - l (ψ y))).1 (by rw [map_sub, hl', sub_self])
      exact ⟨(x, ψ y), by simp [hx]⟩
  · intro hp k
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hi : Q.i k x = 0 := by
        have h1 := (Q.exact_BZ k (Q.f k x) (Q.i k x)).2 ⟨x, rfl, rfl⟩
        rw [hx, map_zero] at h1
        exact (hp k).1 (h1.symm.trans (map_zero _).symm)
      cases k with
      | zero => exact Q.exact_zero x hx hi
      | succ k =>
        obtain ⟨w, hw⟩ := (Q.exact_X k x).1 ⟨hx, hi⟩
        obtain ⟨z, rfl⟩ := (hp k).2 w
        rw [← hw]
        exact (Q.exact_E k _).2 ⟨0, -z, by simp⟩
    · intro b
      obtain ⟨z, hz⟩ := (hp k).2 (Q.j k b)
      obtain ⟨x, hx, _⟩ := (Q.exact_BZ k b z).1 hz.symm
      exact ⟨x, hx⟩
