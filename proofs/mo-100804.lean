import OMAStatements.S_mo_100804
import Mathlib

namespace OMA_H_S
open OMA.S_mo_100804
open scoped ContDiff Topology

noncomputable def L : E 3 →L[ℝ] E 4 :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i.castSucc (1:ℝ))
noncomputable def P : E 4 →L[ℝ] E 3 :=
  ∑ i : Fin 3, (EuclideanSpace.proj i.castSucc).smulRight (EuclideanSpace.single i (1:ℝ))
noncomputable def e : E 4 := EuclideanSpace.single 3 (1:ℝ)
noncomputable def F : E 3 → E 4 := fun x => L x + (x 0)^2 • e

lemma PL (v : E 3) : P (L v) = v := by
  ext j
  fin_cases j <;> simp [P, L, Fin.sum_univ_three, Fin.ext_iff]
lemma Pe : P e = 0 := by
  ext j
  fin_cases j <;> simp [P, e, Fin.sum_univ_three, Fin.ext_iff]

lemma hx0 (x : E 3) : HasFDerivAt (fun y : E 3 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt

lemma hF (x : E 3) : HasFDerivAt F (L + ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight e) x :=
  (L.hasFDerivAt.add (((hx0 x).pow 2).smul_const e)).congr_fderiv (by simp)

lemma pd (i : Fin 3) (x : E 3) : partialDeriv F i x =
    EuclideanSpace.single i.castSucc (1:ℝ) + (if i = 0 then 2 * x 0 else 0) • e := by
  unfold partialDeriv stdBasis
  rw [(hF x).fderiv]
  have : L (EuclideanSpace.single i (1:ℝ)) = EuclideanSpace.single i.castSucc (1:ℝ) := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [L, Fin.sum_univ_three, Fin.ext_iff]
  rw [ContinuousLinearMap.add_apply, this]
  congr 1
  fin_cases i <;> simp

lemma metric (x : E 3) (i j : Fin 3) : inducedMetric F x i j =
    (if i = j then 1 else 0) + (if i = 0 then 2 * x 0 else 0) * (if j = 0 then 2 * x 0 else 0) := by
  unfold inducedMetric
  rw [pd, pd]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, e,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff]

noncomputable def D (a : Fin 3) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E 3 → G) (x : E 3) : G :=
  fderiv ℝ f x (stdBasis 3 a)

lemma Dcd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (a : Fin 3) (f : E 3 → G) (m n : WithTop ℕ∞)
    (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) : ContDiff ℝ m (D a f) :=
  (hf.fderiv_right h).clm_apply contDiff_const

lemma Dsymm (a b : Fin 3) (f : E 3 → E 4) (hf : ContDiff ℝ 2 f) (x : E 3) :
    D a (D b f) x = D b (D a f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have s := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have k : ∀ c d : Fin 3, D c (D d f) x = fderiv ℝ (fderiv ℝ f) x (stdBasis 3 c) (stdBasis 3 d) := by
    intro c d
    unfold D
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  rw [k, k]
  exact s _ _

lemma Dinner (a : Fin 3) (f g : E 3 → E 4) (x : E 3) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D a (fun y => inner ℝ (f y) (g y)) x = inner ℝ (f x) (D a g x) + inner ℝ (D a f x) (g x) :=
  fderiv_inner_apply ℝ hf hg _

lemma Dev {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (a : Fin 3) {f g : E 3 → G} {x : E 3}
    (h : f =ᶠ[𝓝 x] g) : D a f =ᶠ[𝓝 x] D a g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  unfold D
  rw [hy]

noncomputable def q (c : ℝ) (i j : Fin 3) (y : E 3) : ℝ :=
  if i = j then 1 + c * ‖y‖^2 + (if i = 0 then 4 * (y 0)^2 else 0) else 0
noncomputable def Q (c : ℝ) (i j a : Fin 3) (y : E 3) : ℝ :=
  if i = j then c * (2 * y a) + (if i = 0 then 8 * y 0 * (if a = 0 then 1 else 0) else 0) else 0
noncomputable def d (c : ℝ) (a b i j : Fin 3) : ℝ :=
  if i = j then c * (2 * (if a = b then 1 else 0)) +
    (if i = 0 then 8 * (if b = 0 then 1 else 0) * (if a = 0 then 1 else 0) else 0) else 0

lemma Dq (c : ℝ) (i j a : Fin 3) : D a (q c i j) = Q c i j a := by
  funext y
  unfold D q Q stdBasis
  by_cases h : i = j
  · simp only [h, if_true]
    by_cases h0 : j = 0
    · simp only [h0, if_true]
      have := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul c).const_add 1).add
        (((hx0 y).pow 2).const_mul 4)
      erw [this.fderiv]
      fin_cases a <;> simp [EuclideanSpace.inner_single_right] <;> ring
    · simp only [h0, if_false, add_zero]
      have := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul c).const_add 1)
      erw [this.fderiv]
      simp [EuclideanSpace.inner_single_right]
  · simp [h]

lemma DQ (c : ℝ) (i j a b : Fin 3) : D b (Q c i j a) 0 = d c a b i j := by
  unfold D Q d stdBasis
  by_cases h : i = j
  · simp only [h, if_true]
    have ha : HasFDerivAt (fun y : E 3 => y a) (EuclideanSpace.proj (𝕜 := ℝ) a) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt
    by_cases h0 : j = 0
    · simp only [h0, if_true]
      have := ((ha.const_mul 2).const_mul c).add
        (((hx0 0).const_mul 8).mul_const (if a = 0 then (1:ℝ) else 0))
      erw [this.fderiv]
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]
    · simp only [h0, if_false, add_zero]
      have := ((ha.const_mul 2).const_mul c)
      erw [this.fderiv]
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]
  · simp [h]

lemma key (c : ℝ) (hc : 0 < c) (G : E 3 → E 4) (hG : ContDiff ℝ 3 G)
    (hm : ∀ i j : Fin 3, (fun y => inner ℝ (D i G y) (D j G y)) =ᶠ[𝓝 0] q c i j) : False := by
  have G1 : ∀ i, ContDiff ℝ 2 (D i G) := fun i => Dcd i G 2 3 hG (by norm_num)
  have G2 : ∀ i j, ContDiff ℝ 1 (D i (D j G)) := fun i j => Dcd i _ 1 2 (G1 j) (by norm_num)
  have d1 : ∀ i y, DifferentiableAt ℝ (D i G) y := fun i y => (G1 i).differentiable two_ne_zero y
  have d2 : ∀ i j y, DifferentiableAt ℝ (D i (D j G)) y := fun i j y => (G2 i j).differentiable one_ne_zero y
  have sy : ∀ i j, D i (D j G) = D j (D i G) := fun i j =>
    funext fun y => Dsymm i j G (hG.of_le (by norm_num)) y
  have Γ : ∀ i k j : Fin 3, (fun y => inner ℝ (D i (D k G) y) (D j G y)) =ᶠ[𝓝 0]
      fun y => (1/2 : ℝ) * (Q c k j i y + Q c i j k y - Q c i k j y) := by
    intro i k j
    filter_upwards [Dev i (hm k j), Dev k (hm i j), Dev j (hm i k)] with y a b cc
    rw [Dq, Dinner _ _ _ _ (d1 _ _) (d1 _ _)] at a b cc
    rw [← a, ← b, ← cc, sy k i, sy j i, sy j k]
    rw [real_inner_comm (D i (D j G) y) (D k G y)]
    ring
  have Γ0 : ∀ i k j : Fin 3, inner ℝ (D i (D k G) 0) (D j G 0) = (0:ℝ) := fun i k j => by
    simpa [Q] using (Γ i k j).eq_of_nhds
  have o : Orthonormal ℝ (fun i => D i G 0) := orthonormal_iff_ite.2 fun i j => by
    rw [(hm i j).eq_of_nhds]
    simp [q]
  let W := Submodule.span ℝ (Set.range fun i => D i G 0)
  have fO : Module.finrank ℝ Wᗮ = 1 :=
    Submodule.finrank_add_finrank_orthogonal' (by rw [finrank_span_eq_card o.linearIndependent]; simp)
  obtain ⟨ν, hν, hs⟩ := finrank_eq_one_iff'.1 fO
  have mem : ∀ a b : Fin 3, ∃ t : ℝ, t • (ν : E 4) = D a (D b G) 0 := fun a b =>
    (hs ⟨_, (Submodule.isOrtho_span.2 (by simp [Γ0])).le (Submodule.mem_span_singleton_self (D a (D b G) 0))⟩).imp
      fun t => congrArg Subtype.val
  choose A hA using mem
  have As := smul_left_injective ℝ (by simpa using hν) ((hA 1 0).trans ((congrFun (sy 1 0) 0).trans (hA 0 1).symm))
  set s : ℝ := inner ℝ (ν : E 4) (ν : E 4) with hsdef
  have s0 : 0 ≤ s := real_inner_self_nonneg
  have R : ∀ i j k l : Fin 3, ∀ r : ℝ, (1/2 : ℝ) * (d c i l k j + d c k l i j - d c j l i k)
        - (1/2 : ℝ) * (d c i k l j + d c l k i j - d c j k i l) = r → s * (A i k * A l j - A i l * A k j) = r := by
    intro i j k l r hr
    have h : ∀ k l : Fin 3, D l (fun y => inner ℝ (D i (D k G) y) (D j G y)) 0
        = (1/2 : ℝ) * (d c i l k j + d c k l i j - d c j l i k) := by
      intro k l
      rw [(Dev l (Γ i k j)).eq_of_nhds]
      have dq : ∀ i j a : Fin 3, DifferentiableAt ℝ (Q c i j a) 0 := by
        intro i j a
        unfold Q
        have p : ∀ a : Fin 3, DifferentiableAt ℝ (fun y : E 3 => y a) 0 := fun a =>
          (EuclideanSpace.proj (𝕜 := ℝ) a).differentiableAt
        split
        · split
          · exact (((p a).const_mul 2).const_mul c).add (((p 0).const_mul 8).mul_const _)
          · exact (((p a).const_mul 2).const_mul c).add (differentiableAt_const _)
        · exact differentiableAt_const _
      have H := ((((dq k j i).hasFDerivAt.add (dq i j k).hasFDerivAt).sub (dq i k j).hasFDerivAt).const_mul (1/2 : ℝ))
      rw [← DQ c k j i l, ← DQ c i j k l, ← DQ c i k j l]
      unfold D
      erw [H.fderiv]
      simp
    have a := h k l
    have b := h l k
    rw [Dinner _ _ _ _ (d2 _ _ _) (d1 _ _)] at a b
    have t : D l (D i (D k G)) 0 = D k (D i (D l G)) 0 := by
      rw [sy i k, sy i l, Dsymm l k (D i G) (G1 i)]
    rw [t, ← hA i k, ← hA l j] at a
    rw [← hA i l, ← hA k j] at b
    simp only [real_inner_smul_left, real_inner_smul_right, ← hsdef] at a b
    linear_combination a - b + hr
  have e1 := R 0 1 0 1 (-2*c) (by simp [d]; ring)
  have e2 := R 0 2 0 2 (-2*c) (by simp [d, Fin.ext_iff]; ring)
  have e3 := R 1 2 1 2 (-2*c) (by simp [d, Fin.ext_iff]; ring)
  have f1 := R 0 2 0 1 0 (by simp [d, Fin.ext_iff])
  have f2 := R 0 2 1 2 0 (by simp [d, Fin.ext_iff])
  have f3 := R 1 2 1 0 0 (by simp [d, Fin.ext_iff])
  rw [As] at f3
  exact (show (0:ℝ) < 4*c^2 + 2*c*s*A 0 0^2 by positivity).ne' (by linear_combination 2*c*e1 - s*(A 0 0*A 1 1-A 0 1^2)*e2 + s*A 0 0^2*e3 + s*(A 0 0*A 1 2-A 0 1*A 0 2)*f1 - A 0 0*A 0 1*s*f2 - A 0 0*A 0 2*s*f3)

end OMA_H_S

open OMA.S_mo_100804 OMA_H_S in
open scoped ContDiff Topology in
theorem OMA.solution : type_of% @OMA.S_mo_100804.main := by
  refine ⟨3, 4, by norm_num, by norm_num, F, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x _
    exact (L.analyticAt x).add ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).analyticAt x).pow 2).smul analyticAt_const)
  · have cF : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
    refine Function.LeftInverse.isClosedEmbedding (f := P) (fun x => ?_) P.continuous cF
    simp [F, PL, Pe]
  · intro x u v h
    rw [(hF x).fderiv] at h
    have := congrArg P h
    simpa [PL, Pe] using this
  · intro x
    set S := Submodule.span ℝ (Set.range (fun i : Fin 3 => partialDeriv F i x) ∪
        Set.range (fun p : Fin 3 × Fin 3 => secondPartialDeriv F p.1 p.2 x)) with hS
    have m1 : ∀ i, partialDeriv F i x ∈ S := fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
    have he : e ∈ S := by
      have m2 : secondPartialDeriv F 0 0 x ∈ S := Submodule.subset_span (Or.inr ⟨(0,0), rfl⟩)
      have : secondPartialDeriv F 0 0 x = (2:ℝ) • e := by
        unfold secondPartialDeriv
        have : partialDeriv F (0 : Fin 3) = fun y : E 3 => EuclideanSpace.single (0 : Fin 4) (1:ℝ) + (2 * y 0) • e := by
          funext y; rw [pd]; simp
        rw [this]
        have h := (((hx0 x).const_mul 2).smul_const e).const_add (EuclideanSpace.single (0 : Fin 4) (1:ℝ))
        rw [h.fderiv]
        simp [stdBasis]
      rw [this] at m2
      exact (S.smul_mem_iff two_ne_zero).1 m2
    have hb : ∀ j : Fin 4, EuclideanSpace.single j (1:ℝ) ∈ S := by
      intro j
      induction j using Fin.lastCases with
      | last => exact he
      | cast i =>
        have := S.sub_mem (m1 i) (S.smul_mem (if i = 0 then 2 * x 0 else 0) he)
        rwa [pd, add_sub_cancel_right] at this
    rw [eq_top_iff]
    intro v _
    have := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr v
    rw [← this]
    refine Submodule.sum_mem _ fun j _ => S.smul_mem _ ?_
    simpa using hb j
  · intro k hk ε hε
    let φ : ContDiffBump (0 : E 3) := ⟨1, 2, one_pos, one_lt_two⟩
    let H : E 3 → (Fin 3 → Fin 3 → ℝ) := fun x i j => if i = j then φ x * ‖x‖^2 else 0
    have Hc : ContDiff ℝ ∞ H := contDiff_pi.2 fun i => contDiff_pi.2 fun j => by
      simp only [H]
      split_ifs
      exacts [φ.contDiff.mul (contDiff_norm_sq ℝ), contDiff_const]
    have Hs : HasCompactSupport H := by
      refine HasCompactSupport.intro φ.hasCompactSupport fun x hx => ?_
      funext i j
      simp [H, image_eq_zero_of_notMem_tsupport hx]
    have bd : ∀ m : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m H x‖ ≤ C := fun m =>
      (Hs.iteratedFDeriv m).exists_bound_of_continuous (Hc.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    choose C hC using bd
    let M := ∑ m ∈ Finset.range (k+1), |C m|
    have M0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let c := ε / (M + 1)
    have c0 : 0 < c := div_pos hε (by linarith)
    have S : ∀ x, IsSymmTensor ((c • H) x) := fun x i j => by
      simp only [H, Pi.smul_apply]
      by_cases h : i = j
      · subst h; rfl
      · simp [h, Ne.symm h]
    refine ⟨c • H, Hc.const_smul c, Hs.smul_left (f := fun _ => c), S, fun x => ⟨fun i j => ?_, fun v hv => ?_⟩, ?_, ?_⟩
    · have h1 : inducedMetric F x i j = inducedMetric F x j i := real_inner_comm _ _
      show _ + _ = _ + _
      rw [h1, S x i j]
    · have eq : (∑ i : Fin 3, ∑ j : Fin 3, v i * (inducedMetric F x i j + (c • H) x i j) * v j)
          = (v 0^2 + v 1^2 + v 2^2) * (1 + c * (φ x * ‖x‖^2)) + (2 * x 0 * v 0)^2 := by
        simp only [Fin.sum_univ_three, metric, Pi.smul_apply, smul_eq_mul, H]
        simp only [Fin.reduceEq, if_true, if_false]
        ring
      rw [eq]
      have p : 0 < v 0^2 + v 1^2 + v 2^2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
        have : 0 < v i ^ 2 := by
          have : v i ≠ 0 := hi
          positivity
        fin_cases i <;> simp at this <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have := φ.nonneg' x
      positivity
    · intro m hm x
      rw [iteratedFDeriv_const_smul_apply (Hc.of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul,
        Real.norm_of_nonneg c0.le]
      have : ‖iteratedFDeriv ℝ m H x‖ ≤ M := (hC m x).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))
      calc c * ‖iteratedFDeriv ℝ m H x‖ ≤ c * (M+1) := mul_le_mul_of_nonneg_left (by linarith) c0.le
        _ = ε := div_mul_cancel₀ _ (by positivity)
    · rintro ⟨V, hV, hm⟩
      have cF : ContDiff ℝ 3 F :=
        L.contDiff.add (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).smul contDiff_const)
      refine key c c0 (fun y => F y + V y) (cF.add (hV.of_le (by exact_mod_cast hk))) fun i j => ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E 3) one_pos] with y hy
      have φ1 : φ y = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      change inducedMetric (fun y => F y + V y) y i j = _
      rw [hm, metric]
      simp only [q, Pi.smul_apply, H, φ1, one_mul, smul_eq_mul]
      by_cases h : i = j
      · subst h
        simp only [if_true]
        split <;> ring
      · have : ¬ (i = 0 ∧ j = 0) := fun ⟨a, b⟩ => h (a.trans b.symm)
        by_cases a : i = 0
        · have b : j ≠ 0 := fun b => this ⟨a, b⟩
          simp [h, b]
        · simp [h, a]
