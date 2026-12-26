import OMAStatements.S_oeis_a399918

open OMA.S_oeis_a399918 Matrix
open scoped Matrix
noncomputable section
namespace Nieuwland

abbrev V := Fin 4 → ℝ
abbrev Proj := Matrix (Fin 2) (Fin 3) ℝ

-- s 是极限构型中两条边上较短部分的比例。
def s : ℝ := 3 - 2 * Real.sqrt 2
def u : ℝ := (1 - 3*s)/2
def radius := Real.sqrt 6 / (1 + Real.sqrt 2)

lemma s_eq : s^2 = 6*s-1 := by
  unfold s
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

lemma s_bounds : 17/100 < s ∧ s < 172/1000 := by
  unfold s
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

lemma u_pos : 24/100 < u := by unfold u; linarith [s_bounds.2]
lemma u_sq : u^2 = 2*s^2 := by unfold u; nlinarith [s_eq]

lemma radius_pos : 0 < radius := by unfold radius; positivity
lemma radius_sq : radius^2 = 1+s^2 := by
  unfold radius
  rw [div_pow, div_eq_iff (by positivity), Real.sq_sqrt (by norm_num)]
  rw [s_eq]
  unfold s
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [congrArg (fun x : ℝ => x * Real.sqrt 2)
    (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

structure Prob (p : V) : Prop where
  nn : 0 ≤ p
  total : ∑ i, p i = 1

-- D 衡量重心坐标偏离单个顶点的程度，B 用于三点不等式中的几何平均。
def D (p : V) := 1 - p ⬝ᵥ p
def B (p : V) := Real.sqrt (D p + 2*s^2)

variable {p q r w : V}

lemma Prob.le_one (hp : Prob p) (i : Fin 4) : p i ≤ 1 :=
  (Finset.single_le_sum (f := p) (fun j _ => hp.nn j) (Finset.mem_univ i)).trans_eq hp.total

lemma Prob.dot_nn (hp : Prob p) (hq : Prob q) : 0 ≤ p ⬝ᵥ q :=
  dotProduct_nonneg_of_nonneg hp.nn hq.nn

lemma Prob.dot_le (hp : Prob p) {v : V} {c : ℝ} (h : ∀ i, v i ≤ c) : p ⬝ᵥ v ≤ c := by
  calc
    _ ≤ ∑ i, p i * c := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.nn i)
    _ = c := by rw [← Finset.sum_mul, hp.total, one_mul]

lemma Prob.D_nn (hp : Prob p) : 0 ≤ D p := sub_nonneg.mpr (hp.dot_le hp.le_one)
lemma Prob.B_sq (hp : Prob p) : B p ^ 2 = D p + 2*s^2 :=
  Real.sq_sqrt (by have := hp.D_nn; positivity)
lemma B_nn (p : V) : 0 ≤ B p := Real.sqrt_nonneg _
lemma Prob.B_lb (hp : Prob p) : u ≤ B p := by
  nlinarith [B_nn p, hp.B_sq, u_sq, hp.D_nn]

lemma Prob.entry (hp : Prob p) (hq : Prob q) (i : Fin 4) : p i * q i ≤ p ⬝ᵥ q :=
  Finset.single_le_sum (f := fun j => p j * q j)
    (fun j _ => mul_nonneg (hp.nn j) (hq.nn j)) (Finset.mem_univ i)

lemma Prob.triangle (hp : Prob p) (hq : Prob q) (hr : Prob r) :
    p ⬝ᵥ q + p ⬝ᵥ r ≤ 1 + q ⬝ᵥ r := by
  rw [← dotProduct_add]
  apply hp.dot_le
  intro i
  simp only [Pi.add_apply]
  nlinarith [hq.entry hr i, mul_nonneg (sub_nonneg.mpr (hq.le_one i))
    (sub_nonneg.mpr (hr.le_one i))]

lemma Prob.defect (hp : Prob p) (i : Fin 4) : 2 * p i * (1 - p i) ≤ D p := by
  have h : ∑ j ∈ Finset.univ.erase i, p j = 1 - p i := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hp.total]
  have k : ∑ j ∈ Finset.univ.erase i, p j * p j ≤ (1 - p i) * (1 - p i) := by
    conv_rhs => lhs; rw [← h]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      ((Finset.single_le_sum (f := p) (fun l _ => hp.nn l) hj).trans_eq h) (hp.nn j)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at k
  unfold D dotProduct
  linarith

lemma Prob.dot_entry_ub (hp : Prob p) (hq : Prob q) (i : Fin 4) :
    p ⬝ᵥ q ≤ 1 - p i + q i := by
  have k : ∑ j ∈ Finset.univ.erase i, p j * q j ≤ ∑ j ∈ Finset.univ.erase i, p j :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hp.nn j) (hq.le_one j)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),
    Finset.sum_erase_eq_sub (Finset.mem_univ i), hp.total] at k
  unfold dotProduct
  linarith [mul_le_of_le_one_left (hq.nn i) (hp.le_one i)]

lemma Prob.B_entry (hp : Prob p) {a : ℝ} (ha : 0 ≤ a) (hs : a ≤ s)
    (hd : 2*a*(1-a) ≤ D p) : u + 2*a ≤ B p := by
  have e : 2*a*(1-a) + 2*s^2 - (u+2*a)^2 = 6*a*(s-a) := by
    unfold u
    linarith [s_eq]
  nlinarith [hp.B_sq, B_nn p, mul_nonneg ha (sub_nonneg.mpr hs)]

lemma sharp {a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (ha : a ≤ s) (hb : b ≤ s) :
    a+b ≤ s^2 + (u+2*a)*(u+2*b) := by
  have e : s^2 + (u+2*a)*(u+2*b) - (a+b) =
      3*(s-a)*(s-b) + a*b := by
    unfold u
    linarith [s_eq]
  linarith [mul_nonneg pa pb, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

-- 三点与四点的伸长条件。按核方向的高度从小到大排列四行。
structure Gaps (p q r w : V) : Prop where
  first : p ⬝ᵥ q + q ⬝ᵥ r + 2*D q + s^2 + B p * B r < p ⬝ᵥ r
  last : w ⬝ᵥ r + q ⬝ᵥ r + 2*D r + s^2 + B w * B q < w ⬝ᵥ q
  both : p ⬝ᵥ r + w ⬝ᵥ q - q ⬝ᵥ r + B p * B w < p ⬝ᵥ w

lemma Gaps.rev (g : Gaps p q r w) : Gaps w r q p := by
  constructor
  · rw [dotProduct_comm r q]; exact g.last
  · rw [dotProduct_comm r q]; exact g.first
  · rw [dotProduct_comm r q, dotProduct_comm w p]
    linarith [g.both]

lemma Gaps.small (g : Gaps p q r w) (hp : Prob p) (hq : Prob q) (hr : Prob r)
    (hw : Prob w) : D r < 1/4 := by
  by_contra! hd
  have tr := hw.triangle hp hq
  rw [dotProduct_comm w p] at tr
  linarith only [g.first, g.last, g.both, tr, hq.D_nn, hw.dot_nn hr, hq.dot_nn hr, hd,
    sq_nonneg s, mul_nonneg (B_nn p) (B_nn r), mul_nonneg (B_nn w) (B_nn q),
    mul_nonneg (B_nn p) (B_nn w)]

lemma Gaps.half (g : Gaps p q r w) (hp : Prob p) (_hq : Prob q) (hr : Prob r)
    (hw : Prob w) : p ⬝ᵥ r < 1/2 := by
  have tr := hp.triangle hr hw
  rw [dotProduct_comm r w] at tr
  linarith only [tr, g.both, g.last, hr.D_nn, sq_nonneg s,
    mul_nonneg (B_nn w) (B_nn q), mul_nonneg (B_nn p) (B_nn w)]

-- 若首行过于集中，则第一条不等式迫使第三行在同一坐标上也有过大的权重。
lemma Gaps.spread (g : Gaps p q r w) (hp : Prob p) (hq : Prob q) (hr : Prob r)
    (hw : Prob w) : 2*s*(1-s) ≤ D p := by
  by_contra! hd
  obtain ⟨i, hi⟩ : ∃ i, 1/2 < p i := by
    by_contra! hn
    have h := hp.dot_le hn
    unfold D at hd
    nlinarith [sq_nonneg (s - 1/2)]
  have a : 1 - p i ≤ s := by
    by_contra! ha
    nlinarith [hp.defect i, mul_pos (sub_pos.mpr ha)
      (show 0 < p i - s by linarith [s_bounds.2])]
  have b : r i ≤ s := by
    have h : r i ≤ 83/100 := by
      by_contra! hb
      nlinarith [hp.entry hr i, g.half hp hq hr hw, s_bounds.2, mul_nonneg (show 0 ≤ p i - 4/5 by linarith [s_bounds.2]) (sub_nonneg.mpr hb.le)]
    by_contra! hb
    nlinarith [hr.defect i, g.small hp hq hr hw,
      mul_nonneg (show 0 ≤ r i - 17/100 by linarith [s_bounds.1]) (sub_nonneg.mpr h)]
  have pa := sub_nonneg.mpr (hp.le_one i)
  have k := hp.B_entry pa a (by linarith [hp.defect i])
  have l := hr.B_entry (hr.nn i) b (hr.defect i)
  have nn : 0 ≤ r i := hr.nn i
  have hh := mul_le_mul k l (by linarith [u_pos]) (B_nn p)
  linarith only [sharp pa (hr.nn i) a b, hp.dot_entry_ub hr i, hh, g.first,
    hp.dot_nn hq, hq.dot_nn hr, hq.D_nn]

-- 两端行的内积必须很大，但其差在中间两行之差上的分量又不能过小。
lemma Gaps.impossible (g : Gaps p q r w) (hp : Prob p) (hq : Prob q) (hr : Prob r)
    (hw : Prob w) : False := by
  have k := hp.B_entry (show 0 ≤ s by linarith [s_bounds.1]) le_rfl (g.spread hp hq hr hw)
  have l := hw.B_entry (show 0 ≤ s by linarith [s_bounds.1]) le_rfl
    (g.rev.spread hw hr hq hp)
  have ku : 0 ≤ u := by linarith [u_pos]
  have m := mul_le_mul k hr.B_lb ku (B_nn p)
  have n := mul_le_mul l hq.B_lb ku (B_nn w)
  have o := mul_le_mul k l (by linarith [s_bounds.1]) (B_nn p)
  have e : s^2 + (u+2*s)*u = s := by unfold u; linarith [s_eq]
  have f : (u+2*s)^2 = 2*s := by unfold u; linarith [s_eq]
  have gap : 2*s < (p-w) ⬝ᵥ (r-q) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    linarith only [m, n, e, g.first, g.last, hq.dot_nn hr, hq.D_nn, hr.D_nn]
  have far : 4*s < p ⬝ᵥ w := by
    linarith only [m, n, o, e, f, g.first, g.last, g.both, hq.dot_nn hr, hq.D_nn,
      hr.D_nn, hp.dot_nn hq, hw.dot_nn hr]
  have cs : ((p-w) ⬝ᵥ (r-q))^2 ≤ ((p-w) ⬝ᵥ (p-w)) * ((r-q) ⬝ᵥ (r-q)) := by
    simpa only [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (p-w) (r-q)
  have rr : (r-q) ⬝ᵥ (r-q) ≤ 2 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    linarith [hr.dot_le hr.le_one, hq.dot_le hq.le_one, hr.dot_nn hq, hq.dot_nn hr]
  have pw : (p-w) ⬝ᵥ (p-w) < 2*s^2 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w p]
    have x := g.spread hp hq hr hw
    have y := g.rev.spread hw hr hq hp
    unfold D at x y
    linarith only [x, y, far, s_eq]
  have nn : 0 ≤ (p-w) ⬝ᵥ (p-w) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_left rr nn, pw, cs,
    mul_self_lt_mul_self (by linarith [s_bounds.1]) gap]

-- 系数和为零消去平移，高度加权和为零使内投影保长。
def Stretch (n : V) (p q r w : V) : Prop :=
  ∀ a b c d : ℝ, a+b+c+d = 0 → a*n 0+b*n 1+c*n 2+d*n 3 = 0 →
    0 < a^2+b^2+c^2+d^2 →
    (1+s^2)*(a^2+b^2+c^2+d^2) <
      (a • p + b • q + c • r + d • w) ⬝ᵥ (a • p + b • q + c • r + d • w)

lemma balance {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a*x = b*y ∧ 0 < a^2+b^2 := by
  by_cases h : x = 0
  · exact ⟨1,0, by norm_num, le_rfl, by simp [h], by norm_num⟩
  exact ⟨y,x,hy,hx,mul_comm _ _,by positivity⟩

lemma amgm {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : Prob p) (hr : Prob r)
    (h : a^2*(D p + 2*s^2) + b^2*(D r + 2*s^2) < 2*a*b*C) :
    B p * B r < C := by
  by_contra! hn
  have z := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*a*b by positivity)
  have x := congrArg (fun t : ℝ => a^2*t) hp.B_sq
  have y := congrArg (fun t : ℝ => b^2*t) hr.B_sq
  linarith only [z, x, y, h, sq_nonneg (a*B p-b*B r)]

set_option maxHeartbeats 800000 in
lemma triple {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : Prob p) (hq : Prob q) (hr : Prob r)
    (h : (1+s^2)*(a^2+(-(a+b))^2+b^2) <
      (a • p + (-(a+b)) • q + b • r) ⬝ᵥ (a • p + (-(a+b)) • q + b • r)) :
    p ⬝ᵥ q + q ⬝ᵥ r + 2*D q + s^2 + B p * B r < p ⬝ᵥ r := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
  rw [dotProduct_comm q p, dotProduct_comm r p, dotProduct_comm r q] at h
  rw [← lt_sub_iff_add_lt']
  apply amgm ha hb hp hr
  have k := mul_nonneg (sq_nonneg a) (hp.dot_nn hq)
  have l := mul_nonneg (sq_nonneg b) (hq.dot_nn hr)
  have m := mul_nonneg (sq_nonneg (a-b)) hq.D_nn
  unfold D at m ⊢
  linarith only [h,k,l,m]

-- 分别取支撑在前三行、后三行以及两对相邻行上的平衡系数。
set_option maxHeartbeats 1200000 in
lemma stretch_gaps {n : V} (h : Stretch n p q r w) (hn : Monotone n)
    (hp : Prob p) (hq : Prob q) (hr : Prob r) (hw : Prob w) : Gaps p q r w := by
  have x := sub_nonneg.mpr (hn (by decide : (0 : Fin 4) ≤ 1))
  have y := sub_nonneg.mpr (hn (by decide : (1 : Fin 4) ≤ 2))
  have z := sub_nonneg.mpr (hn (by decide : (2 : Fin 4) ≤ 3))
  constructor
  · obtain ⟨a,b,ha,hb,e,v⟩ := balance x y
    have t := h a (-(a+b)) b 0 (by ring) (by linarith)
      (by linarith [sq_nonneg (-(a+b))])
    rw [zero_smul, add_zero, show (0:ℝ)^2 = 0 by norm_num, add_zero] at t
    exact triple ha hb hp hq hr t
  · obtain ⟨a,b,ha,hb,e,v⟩ := balance z y
    have t := h 0 b (-(a+b)) a (by ring) (by linarith)
      (by linarith [sq_nonneg (-(a+b))])
    rw [dotProduct_comm q r]
    apply triple ha hb hw hr hq
    rw [show a • w + (-(a+b)) • r + b • q =
       (0:ℝ) • p + b • q + (-(a+b)) • r + a • w by rw [zero_smul, zero_add]; ac_rfl]
    linarith only [t]
  · obtain ⟨a,b,ha,hb,e,v⟩ := balance x z
    have t := h a (-a) (-b) b (by ring) (by linarith) (by linarith)
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at t
    rw [dotProduct_comm q p, dotProduct_comm r p, dotProduct_comm r q,
        dotProduct_comm w p, dotProduct_comm q w, dotProduct_comm r w] at t
    rw [← lt_sub_iff_add_lt']
    apply amgm ha hb hp hw
    have k := mul_nonneg (sq_nonneg a) (add_nonneg hq.D_nn
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hp.dot_nn hq)))
    have l := mul_nonneg (sq_nonneg b) (add_nonneg hr.D_nn
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hw.dot_nn hr)))
    unfold D at k l ⊢
    linarith only [t,k,l]

-- 正交投影保留垂直于核的分量。
def normal (M : Proj) := M 0 ⨯₃ M 1
lemma pythagoras {M : Proj} (h : M * M.transpose = 1) (z : Fin 3 → ℝ) :
    (M *ᵥ z) ⬝ᵥ (M *ᵥ z) + (z ⬝ᵥ normal M)^2 = z ⬝ᵥ z := by
  have xx : M 0 ⬝ᵥ M 0 = 1 := by
    simpa [Matrix.mul_apply, dotProduct] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) h
  have yy : M 1 ⬝ᵥ M 1 = 1 := by
    simpa [Matrix.mul_apply, dotProduct] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) h
  have yx : M 1 ⬝ᵥ M 0 = 0 := by
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using
      congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) h
  have t := cross_dot_cross (M 0) (M 1 ⨯₃ z) (M 0) (M 1 ⨯₃ z)
  rw [cross_cross_eq_smul_sub_smul', yx, zero_smul, sub_zero, smul_dotProduct,
    dotProduct_smul, yy, cross_dot_cross, yy, xx, dotProduct_comm z (M 1),
    dotProduct_comm (M 1 ⨯₃ z) (M 0)] at t
  rw [normal, triple_product_permutation]
  rw [show (M *ᵥ z) ⬝ᵥ (M *ᵥ z) =
     (M 0 ⬝ᵥ z)*(M 0 ⬝ᵥ z) + (M 1 ⬝ᵥ z)*(M 1 ⬝ᵥ z) by
       rw [dotProduct, Fin.sum_univ_two]; rfl]
  simp only [smul_eq_mul] at t
  linarith

def T (p : V) := ∑ i, p i • tetrahedronVertex i

lemma T_sq (p : V) : T p ⬝ᵥ T p = 4*(p ⬝ᵥ p) - (∑ i, p i)^2 := by
  simp [T, tetrahedronVertex, dotProduct, Fin.sum_univ_succ]
  ring

lemma barycentric (M : Proj) (z : Fin 2 → ℝ)
    (hz : z ∈ convexHull ℝ (Set.range fun i => M *ᵥ tetrahedronVertex i)) :
    ∃ p : V, Prob p ∧ M *ᵥ T p = z := by
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨t,p,hn,hs,he⟩ := hz
  refine ⟨(t : Set (Fin 4)).indicator p, ⟨?_, ?_⟩, ?_⟩
  · intro i
    by_cases h : i ∈ t
    · simpa [h] using hn i h
    · simp [h]
  · simpa [Finset.sum_indicator_subset _ t.subset_univ] using hs
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at he
    rw [T, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul]
    rw [← he]
    change _ = ∑ i ∈ t, p i • (M *ᵥ tetrahedronVertex i)
    rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ t) (by
      intro i hi h
      by_contra hn
      simp [hn] at h)]
    simp

    apply Finset.sum_congr rfl
    intro i hi
    simp [hi]

lemma T_add (p q : V) : T (p+q) = T p + T q := by
  simp [T, add_smul, Finset.sum_add_distrib]

lemma T_smul (a : ℝ) (p : V) : T (a • p) = a • T p := by
  simp [T, Finset.smul_sum, mul_smul]

lemma perm_sq (e : Equiv.Perm (Fin 4)) (a b c d : ℝ) (hz : a+b+c+d = 0) :
    let v := a • tetrahedronVertex (e 0) + b • tetrahedronVertex (e 1) +
      c • tetrahedronVertex (e 2) + d • tetrahedronVertex (e 3)
    v ⬝ᵥ v = 4*(a^2+b^2+c^2+d^2) := by
  let f : V := ![a,b,c,d]
  have h := T_sq (f ∘ e.symm)
  have tv : T (f ∘ e.symm) = a • tetrahedronVertex (e 0) + b • tetrahedronVertex (e 1) +
      c • tetrahedronVertex (e 2) + d • tetrahedronVertex (e 3) := by
    rw [T, ← Equiv.sum_comp e]
    simp [f, Fin.sum_univ_succ, add_assoc]
  rw [tv, comp_equiv_dotProduct_comp_equiv, show (∑ i, (f ∘ e.symm) i) = 0 by
    rw [← Equiv.sum_comp e]
    simpa [f, Fin.sum_univ_succ, add_assoc] using hz] at h
  dsimp only
  rw [h]
  simp [f, dotProduct, Fin.sum_univ_succ]
  ring

lemma grow {I O : Proj} (hi : I * I.transpose = 1) (ho : O * O.transpose = 1)
    {v : Fin 3 → ℝ} {x : V} {k E : ℝ} (hk : radius < k)
    (hv : v ⬝ᵥ v = 4*E) (he : 0 < E) (hn : v ⬝ᵥ normal I = 0)
    (h : O *ᵥ T x = k • (I *ᵥ v)) : (1+s^2)*E < x ⬝ᵥ x := by
  have hi' := pythagoras hi v
  rw [hn,hv] at hi'
  have ho' := pythagoras ho (T x)
  rw [h, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, T_sq] at ho'
  have heq : (I *ᵥ v) ⬝ᵥ (I *ᵥ v) = 4*E := by linarith
  rw [heq] at ho'
  have hkk : 1+s^2 < k^2 := by rw [← radius_sq]; exact sq_lt_sq' (by linarith [radius_pos]) hk
  linarith only [ho', mul_lt_mul_of_pos_right hkk he,
    sq_nonneg (T x ⬝ᵥ normal O), sq_nonneg (∑ i, x i)]

set_option maxHeartbeats 600000 in
lemma upper : radius ∈ upperBounds feasibleScales := by
  rintro k ⟨_,I,O,t,hi,ho,h⟩
  by_contra! hk
  have hx (i : Fin 4) : ∃ p : V, Prob p ∧
      O *ᵥ T p = I *ᵥ (k • tetrahedronVertex i) + t :=
    barycentric O _ (interior_subset (h (subset_convexHull ℝ _ ⟨i,rfl⟩)))
  choose P hP hf using hx
  let n := fun i => tetrahedronVertex i ⬝ᵥ normal I
  let e := Tuple.sort n
  have stretch : Stretch (n ∘ e) (P (e 0)) (P (e 1)) (P (e 2)) (P (e 3)) := by
    intro a b c d hz hn he
    apply grow hi ho hk (perm_sq e a b c d hz) he
    · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      exact hn
    · simp only [T_add, T_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hf]
      have eq : a • t + b • t + c • t + d • t = 0 := by
        rw [← add_smul, ← add_smul, ← add_smul, hz, zero_smul]
      conv_rhs => rw [← add_zero (k • _), ← eq]
      module
  exact (stretch_gaps stretch (Tuple.monotone_sort n) (hP _) (hP _) (hP _) (hP _)).impossible
    (hP _) (hP _) (hP _) (hP _)

-- 任意正交投影下，原点都在外投影的内部。
lemma origin {O : Proj} (ho : O * O.transpose = 1) :
    (0 : Fin 2 → ℝ) ∈ interior (convexHull ℝ (Set.range fun i => O *ᵥ tetrahedronVertex i)) := by
  let f := fun (z : Fin 2 → ℝ) (i : Fin 4) =>
    (1 + tetrahedronVertex i ⬝ᵥ (O.transpose *ᵥ z))/4
  let U := {z : Fin 2 → ℝ | ∀ i, 0 < f z i}
  have op : IsOpen U := by
    rw [show U = ⋂ i, {z | 0 < f z i} by ext; simp [U]]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    simp only [f, Matrix.mulVec, dotProduct]
    fun_prop
  have mem : (0 : Fin 2 → ℝ) ∈ U := by
    intro i
    simp [f]
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (op.mem_nhds mem) ?_)
  intro z hz
  refine mem_convexHull_of_exists_fintype (f z) (fun i => O *ᵥ tetrahedronVertex i)
    (fun i => (hz i).le) ?_ (fun i => ⟨i,rfl⟩) ?_
  · simp [f, tetrahedronVertex, dotProduct, Fin.sum_univ_succ]
    ring
  · have h : T (f z) = O.transpose *ᵥ z := by
      ext j
      fin_cases j <;> simp [T, f, tetrahedronVertex, dotProduct, Fin.sum_univ_succ] <;> ring
    have h' := congrArg (fun y => O *ᵥ y) h
    rw [Matrix.mulVec_mulVec, ho, Matrix.one_mulVec, T, Matrix.mulVec_sum] at h'
    simpa only [Matrix.mulVec_smul] using h'

def A := Real.sqrt 2 / 2
def C := Real.sqrt 6 / 6
def hole : Proj := !![0, A, A; 2*C, -C, C]
def plug : Proj := !![0, (1+s)*A/radius, (1-s)*A/radius; 1, 0, 0]
def shift : Fin 2 → ℝ := ![0, (3*s-1)*C]

lemma A_sq : A^2 = 1/2 := by
  unfold A
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma C_sq : C^2 = 1/6 := by
  unfold C
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma radius_eq : radius = 3*(1-s)*C := by
  have h : radius^2 = (3*(1-s)*C)^2 := by
    rw [radius_sq, mul_pow, C_sq]
    linarith [s_eq]
  have hc : 0 < C := by unfold C; positivity
  have t : 0 < 3*(1-s)*C := by
    have : 0 < 1-s := by linarith [s_bounds.2]
    positivity
  nlinarith [radius_pos]

lemma hole_ortho : hole * hole.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hole, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    linarith [A_sq,C_sq]

lemma plug_ortho : plug * plug.transpose = 1 := by
  have nr := radius_pos.ne'
  have e : (1+s)*A/radius*((1+s)*A/radius) + (1-s)*A/radius*((1-s)*A/radius) = 1 := by
    field_simp
    ring_nf
    rw [A_sq, radius_sq]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plug, Matrix.mul_apply, Fin.sum_univ_succ]
  linarith only [e]

def vertex (i : Fin 4) := hole *ᵥ tetrahedronVertex i

lemma image_eq (v : Fin 3 → ℝ) :
    plug *ᵥ (radius • v) + shift =
      ![(1+s)*A*v 1 + (1-s)*A*v 2, (3*(1-s)*C)*v 0 + (3*s-1)*C] := by
  have nr := radius_pos.ne'
  ext j
  fin_cases j <;> simp [plug, shift, dotProduct, Fin.sum_univ_succ]
  · field_simp
  · exact Or.inl radius_eq

-- 极限时，前两个内顶点分别与对应外顶点重合，另两个落在通向第三个外顶点的边上。
set_option maxHeartbeats 800000 in
lemma weak_fit (i : Fin 4) :
    plug *ᵥ (radius • tetrahedronVertex i) + shift ∈ convexHull ℝ (Set.range vertex) := by
  have hv (j : Fin 4) : vertex j ∈ convexHull ℝ (Set.range vertex) :=
    subset_convexHull ℝ _ ⟨j,rfl⟩
  have edge (j : Fin 4) :
      s • vertex j + (1-s) • vertex 2 ∈ convexHull ℝ (Set.range vertex) :=
    convex_convexHull ℝ _ (hv j) (hv 2) (by linarith [s_bounds.1])
      (by linarith [s_bounds.2]) (by ring)
  rw [image_eq]
  fin_cases i
  · convert hv 0 using 1
    ext j
    fin_cases j <;> simp [vertex, hole, tetrahedronVertex, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] <;> ring
  · convert hv 1 using 1
    ext j
    fin_cases j <;> simp [vertex, hole, tetrahedronVertex, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] <;> ring
  · convert edge 0 using 1
    ext j
    fin_cases j <;> simp [vertex, hole, tetrahedronVertex] <;> ring
  · convert edge 1 using 1
    ext j
    fin_cases j <;> simp [vertex, hole, tetrahedronVertex] <;> ring

lemma lower {k : ℝ} (hk : 0 < k) (hl : k < radius) : k ∈ feasibleScales := by
  let a := k / radius
  have ha : 0 < a := div_pos hk radius_pos
  have hb : a < 1 := (div_lt_one radius_pos).mpr hl
  refine ⟨hk, plug, hole, a • shift, plug_ortho, hole_ortho,
    convexHull_min ?_ (convex_convexHull ℝ _).interior⟩
  rintro _ ⟨i,rfl⟩
  have h := (convex_convexHull ℝ (Set.range vertex)).combo_self_interior_mem_interior
    (weak_fit i) (origin hole_ortho) ha.le (sub_pos.mpr hb) (by ring)
  have ea : a * radius = k := div_mul_cancel₀ k radius_pos.ne'
  rw [smul_zero, add_zero, smul_add, ← Matrix.mulVec_smul, smul_smul, ea] at h
  exact h

end Nieuwland

open Nieuwland

theorem OMA.solution : type_of% @OMA.S_oeis_a399918.main := by
  change IsLUB feasibleScales radius
  refine ⟨upper, ?_⟩
  intro b hb
  by_contra! h
  obtain ⟨k,hk,hl⟩ := exists_between (max_lt radius_pos h)
  exact (not_lt.mpr (hb (lower (lt_of_le_of_lt (le_max_left _ _) hk) hl)))
    (lt_of_le_of_lt (le_max_right _ _) hk)
