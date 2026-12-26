import OMAStatements.S_mo_87205
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_87205

abbrev E := Fin 2 → ℝ
abbrev V := Fin 3 → ℝ

noncomputable def D {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (f : E → F) (x : E) := fderiv ℝ f x v

lemma dc {n : WithTop ℕ∞} {f : E → V} (h : ContDiff ℝ (n+1) f) (v : E) :
    ContDiff ℝ n (D v f) :=
  (h.fderiv_right le_rfl).clm_apply contDiff_const

lemma sym {f : E → V} (h : ContDiff ℝ 2 f) (u v x : E) :
    D u (D v f) x = D v (D u f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  unfold D
  rw [fderiv_clm_apply hd (differentiableAt_const v),
      fderiv_clm_apply hd (differentiableAt_const u)]
  simpa using (h.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) |>.eq u v

lemma prod {f g : E → V} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (u x : E) :
    D u (fun y => dot (f y) (g y)) x =
      dot (D u f x) (g x) + dot (f x) (D u g x) := by
  have a := hf.differentiable one_ne_zero x
  have b := hg.differentiable one_ne_zero x
  unfold D dot
  rw [fderiv_fun_sum (A := fun i y => f y i * g y i)
    (fun i _ => (differentiableAt_pi.mp a i).mul (differentiableAt_pi.mp b i)),
    sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_mul (differentiableAt_pi.mp a i) (differentiableAt_pi.mp b i),
    fderiv_apply a, fderiv_apply b]
  simp
  ring

lemma comm (a b : V) : dot a b = dot b a := dotProduct_comm a b

lemma zeroD {f : E → ℝ} {c : ℝ} (h : ∀ y, f y = c) (u x : E) : D u f x = 0 := by
  simp [D, funext h]

lemma gauss {f : E → V} (hf : ContDiff ℝ 3 f)
    (I : ∀ x v w, dot (D v f x) (D w f x) = dot v w) :
    (∀ x u v w, dot (D u (D v f) x) (D w f x) = 0) ∧
    ∀ x u v, dot (D u (D u f) x) (D v (D v f) x) =
      dot (D u (D v f) x) (D u (D v f) x) := by
  have h : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have a (v) : ContDiff ℝ 2 (D v f) := dc hf v
  have b (v) : ContDiff ℝ 1 (D v f) := dc h v
  have c (u v) : ContDiff ℝ 1 (D u (D v f)) := dc (a v) u
  have T (x u v w) := (prod (b v) (b w) u x).symm.trans
    (zeroD (f := fun y => dot (D v f y) (D w f y)) (fun y => I y v w) u x)
  have N (x u v w) : dot (D u (D v f) x) (D w f x) = 0 := by
    have p := T x u v w
    have q := T x v w u
    have r := T x w u v
    rw [comm (D v f x), sym h u w] at p
    rw [comm (D w f x), sym h v u] at q
    rw [comm (D u f x), sym h w v] at r
    linarith
  refine ⟨N, fun x u v => ?_⟩
  have L (i j k l : E) := (prod (c j k) (b l) i x).symm.trans
    (zeroD (f := fun y => dot (D j (D k f) y) (D l f y)) (fun y => N y j k l) i x)
  have p := L v u u v
  have q := L u v u v
  rw [sym (a u) v u] at p
  rw [sym h v u] at q
  linarith

lemma second {p q : ℝ → ℝ} (h : ∀ t, HasDerivAt p (q t) t)
    (M : ∀ t, p t ≤ p 0) {a : ℝ} (ha : HasDerivAt q a 0) : a ≤ 0 := by
  by_contra! hp
  have z : q 0 = 0 := (h 0).deriv.symm.trans
    (IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall M : IsLocalMax p 0))
  obtain ⟨e, he, H⟩ := Metric.mem_nhdsWithin_iff.mp
    (ha.tendsto_slope_zero_right.eventually (lt_mem_nhds hp))
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope p q he
    (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn (fun t _ => h t)
  have hh : 0 < t⁻¹ • (q (0+t) - q 0) :=
    H ⟨by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
  rw [zero_add, z, sub_zero, smul_eq_mul, eq] at hh
  exact hh.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (M e)) (by linarith)))

lemma maximum {f : E → V} (hf : ContDiff ℝ 3 f)
    (P : ∀ (x : E) (k : Fin 2 → ℤ), f (fun i => x i + 2 * Real.pi * k i) = f x) :
    ∃ x, ∀ v : E, v ≠ 0 → D v (D v f) x ≠ 0 ∨ D v f x = 0 := by
  let g := fun y => dot (f y) (f y)
  have cg : Continuous g := by have := hf.continuous; unfold g dot; fun_prop
  have pi : 0 < 2 * Real.pi := by positivity
  obtain ⟨x, _, mx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0 : E) ≤ fun _ => 2 * Real.pi from fun _ => pi.le)) cg.continuousOn
  have M (y : E) : g y ≤ g x := by
    choose k hk using fun i => (existsUnique_sub_zsmul_mem_Ico pi (y i) 0).exists
    simp only [zsmul_eq_mul, zero_add] at hk
    unfold g
    rw [← P y (-k)]
    apply mx
    constructor <;> intro i <;> simp only [Pi.neg_apply, Int.cast_neg, Pi.zero_apply] <;>
      linarith [(hk i).1, (hk i).2]
  refine ⟨x, fun v _ => or_iff_not_imp_right.mpr fun hv hz => ?_⟩
  let l := fun t : ℝ => x + t • v
  have dl (t) : HasDerivAt l v t := by
    simpa [l] using (((hasDerivAt_id' t).smul_const v).const_add x)
  have a : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have b : ContDiff ℝ 1 (D v f) := dc (hf.of_le (by norm_num)) v
  have L (r s : E → V) (hr : ContDiff ℝ 1 r) (hs : ContDiff ℝ 1 s) (t : ℝ) :
      HasDerivAt (fun z => dot (r (l z)) (s (l z)))
        (dot (D v r (l t)) (s (l t)) + dot (r (l t)) (D v s (l t))) t := by
    rw [← prod hr hs]
    have d : Differentiable ℝ (fun y => dot (r y) (s y)) := by
      have := hr.differentiable one_ne_zero
      have := hs.differentiable one_ne_zero
      unfold dot
      fun_prop
    exact (d _).hasFDerivAt.comp_hasDerivAt t (dl t)
  have H := second (L f f a a) (fun t => by simpa [l, g] using M (l t))
    ((L (D v f) f b a 0).add (L f (D v f) a b 0))
  have Z : 0 < dot (D v f x) (D v f x) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  simp only [show l 0 = x by simp [l], hz] at H
  simp [dot] at H Z
  linarith

lemma four (a b c d : V) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : dot a b = 0) (ca : dot c a = 0) (cb : dot c b = 0)
    (da : dot d a = 0) (db : dot d b = 0) (cd : dot c d = 0) : d = 0 := by
  by_contra hd
  let F : Fin 4 → V := ![a,b,c,d]
  have N (i) : F i ≠ 0 := by fin_cases i <;> assumption
  have O (i j) (h : i ≠ j) : dot (F i) (F j) = 0 := by
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | assumption | rw [comm]; assumption
  have lin : LinearIndependent ℝ F := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have e := congrArg (fun z => z ⬝ᵥ F i) hg
    rw [sum_dotProduct, Finset.sum_eq_single i, smul_dotProduct, zero_dotProduct] at e
    · exact (mul_eq_zero.mp e).resolve_right (mt dotProduct_self_eq_zero.mp (N i))
    · intro j _ hj
      rw [smul_dotProduct, show F j ⬝ᵥ F i = 0 from O j i hj, smul_zero]
    · simp
  simpa [V] using lin.fintype_card_le_finrank

lemma obstruction (f : E → V) (hf : ContDiff ℝ 3 f)
    (P : ∀ (x : E) (k : Fin 2 → ℤ), f (fun i => x i + 2 * Real.pi * k i) = f x)
    (I : ∀ x v w, dot (D v f x) (D w f x) = dot v w) : False := by
  obtain ⟨N,G⟩ := gauss hf I
  obtain ⟨x,M⟩ := maximum hf P
  have inj (v : E) (h : v ≠ 0) : D v f x ≠ 0 := by
    intro e
    apply h
    apply dotProduct_self_eq_zero.mp
    change dot v v = 0
    rw [← I x, e]
    simp [dot]
  have acc (v : E) (h : v ≠ 0) := (M v h).resolve_right (inj v h)
  let u : E := ![1,0]
  let v : E := ![0,1]
  have hu : u ≠ 0 := by intro e; simpa [u] using congrFun e 0
  have hv : v ≠ 0 := by intro e; simpa [v] using congrFun e 1
  let c := D u (D u f) x
  let A := dot c c
  let B := dot c (D v (D u f) x)
  let w := B • u - A • v
  have hw : w ≠ 0 := by
    intro e
    have z : A = 0 := by simpa [w,u,v] using congrFun e 1
    exact acc u hu (dotProduct_self_eq_zero.mp z)
  have L (d : V) (p : dot d (D u f x) = 0) (q : dot d (D v f x) = 0)
      (r : dot c d = 0) := four _ _ c d (inj u hu) (inj v hv) (acc u hu)
        (by rw [I]; simp [dot, u, v, Fin.sum_univ_two]) (N x u u u) (N x u u v) p q r
  have z : D u (D w f) x = 0 := by
    rw [sym (hf.of_le (by norm_num)) u w]
    apply L _ (N x w u u) (N x w u v)
    change c ⬝ᵥ (fderiv ℝ (D u f) x (B • u - A • v)) = 0
    rw [map_sub, map_smul, map_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul]
    change B * A - A * B = 0
    ring
  apply acc w hw
  apply L _ (N x w w u) (N x w w v)
  rw [show c = D u (D u f) x from rfl, G x u w, z]
  simp [dot]

def pair (m : ℕ) : Fin m × Fin 2 ≃ Fin (2*m) where
  toFun p := ⟨2*p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val/2, by omega⟩, ⟨k.val%2, by omega⟩)
  left_inv p := by ext <;> simp <;> omega
  right_inv k := by ext; simp; omega

variable {m : ℕ} (r : Fin m → ℝ)

lemma evenCoord (x : Fin m → ℝ) (j : Fin m) :
    flatTorusEmbed m r x (pair m (j,0)) = r j * Real.cos (x j) := by
  simp [flatTorusEmbed, pair]

lemma oddCoord (x : Fin m → ℝ) (j : Fin m) :
    flatTorusEmbed m r x (pair m (j,1)) = r j * Real.sin (x j) := by
  have b : (2*j.val+1)/2 = j.val := by omega
  simp [flatTorusEmbed, pair, b]

lemma smooth : ContDiff ℝ ⊤ (flatTorusEmbed m r) := by
  apply contDiff_pi.mpr
  intro i
  obtain ⟨⟨j,k⟩,rfl⟩ := (pair m).surjective i
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, evenCoord, oddCoord] <;> fun_prop

lemma metric (x v w : Fin m → ℝ) :
    dot (fderiv ℝ (flatTorusEmbed m r) x v) (fderiv ℝ (flatTorusEmbed m r) x w) =
      ∑ j, (r j)^2 * v j * w j := by
  unfold dot
  rw [← Equiv.sum_comp (pair m), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (smooth r).differentiable (by simp) x
  have d := hasFDerivAt_apply (𝕜 := ℝ) j x
  have e := fderiv_apply h (pair m (j,0))
  have o := fderiv_apply h (pair m (j,1))
  simp only [evenCoord, (d.cos.const_mul (r j)).fderiv] at e
  simp only [oddCoord, (d.sin.const_mul (r j)).fderiv] at o
  have E (z) := DFunLike.congr_fun e.symm z
  have O (z) := DFunLike.congr_fun o.symm z
  simp at E O
  rw [Fin.sum_univ_two, E, E, O, O]
  linear_combination (r j)^2 * v j * w j * Real.sin_sq_add_cos_sq (x j)

end OMA_Helpers

open OMA_Helpers OMA.S_mo_87205

theorem OMA.solution : type_of% @OMA.S_mo_87205.main := by
  refine ⟨?_, fun f hf P I => obstruction f hf P I⟩
  intro m hm
  refine ⟨by have : 4*m + 2 ≤ m*(3*m+11) := by nlinarith
             omega, ?_⟩
  intro r hr
  refine ⟨smooth r, ?_, metric r⟩
  intro x y
  constructor
  · intro h j
    have e := congrFun h (pair m (j,0))
    have o := congrFun h (pair m (j,1))
    rw [evenCoord, evenCoord] at e
    rw [oddCoord, oddCoord] at o
    have c : Real.cos (x j - y j) = 1 := by
      rw [Real.cos_sub, mul_left_cancel₀ (hr j).ne' e, mul_left_cancel₀ (hr j).ne' o]
      nlinarith [Real.sin_sq_add_cos_sq (y j)]
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp c
    exact ⟨k, by rw [← hk, mul_comm]⟩
  · intro h
    funext i
    obtain ⟨⟨j,k⟩,rfl⟩ := (pair m).surjective i
    obtain ⟨n,hn⟩ := h j
    have a : x j = y j + n * (2 * Real.pi) := by linarith
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, evenCoord, oddCoord, a,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
