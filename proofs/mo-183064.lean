import OMAStatements.S_mo_183064

namespace OMAHelper
open OMA.S_mo_183064 Matrix NormedSpace Filter
open scoped Matrix.Norms.Operator

lemma vm {n : ℕ} {F : Type} [Field F] (a b : SL n F) :
    (a*b).val = a.val * b.val := rfl

lemma vo {n : ℕ} {F : Type} [Field F] : (1 : SL n F).val = 1 := rfl

noncomputable def H : Subgroup (SL 3 ℝ) where
  carrier := {g | g.valᵀ = (g⁻¹).val}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a.valᵀ = (a⁻¹).val at ha
    change b.valᵀ = (b⁻¹).val at hb
    change (a * b).valᵀ = ((a*b)⁻¹).val
    rw [_root_.mul_inv_rev, vm, vm, transpose_mul, ha, hb]
  inv_mem' := by
    intro a ha
    change a.valᵀ = (a⁻¹).val at ha
    change (a⁻¹).valᵀ = ((a⁻¹)⁻¹).val
    rw [inv_inv, ← ha, transpose_transpose]

noncomputable def G : Subgroup (SL 3 ℝ) :=
  (Subgroup.connectedComponentOfOne H).map H.subtype

lemma closedG : IsClosed (G : Set (SL 3 ℝ)) := by
  have hc : IsClosed (H : Set (SL 3 ℝ)) := by
    change IsClosed {g : SL 3 ℝ | g.valᵀ = (g⁻¹).val}
    exact isClosed_eq (by fun_prop) (by fun_prop)
  change IsClosed (Subtype.val '' (connectedComponent (1 : H)))
  exact hc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

lemma connG : ConnectedSpace G := by
  apply isConnected_iff_connectedSpace.mp
  change IsConnected (Subtype.val '' (connectedComponent (1 : H)))
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

lemma transG (g : G) : ((g.val) : Mat 3)ᵀ = (g⁻¹ : G).val.val := by
  obtain ⟨x, _, hx⟩ := g.property
  change g.val.valᵀ = (g.val⁻¹).val
  rw [← hx]
  exact x.property

lemma orthMem (a : SL 3 ℝ) (ha : a.valᵀ * a.val = 1) : a ∈ H := by
  change a.valᵀ = (a⁻¹).val
  calc
    _ = a.valᵀ * (a.val * (a⁻¹).val) := by
      rw [← vm, mul_inv_cancel, vo, mul_one]
    _ = _ := by rw [← mul_assoc, ha, one_mul]

lemma curve (f : ℝ → Mat 3) (hf : Continuous f) (h0 : f 0 = 1)
    (ho : ∀ t, (f t)ᵀ * f t = 1) (hd : ∀ t, (f t).det = 1) (t : ℝ) :
    ∃ g : G, g.val.val = f t := by
  let c : ℝ → H := fun s => ⟨⟨f s, hd s⟩, orthMem _ (ho s)⟩
  have hc : Continuous c := (hf.subtype_mk hd).subtype_mk _
  have h1 : c 0 = 1 := Subtype.ext (Subtype.ext h0)
  have ht : c t ∈ connectedComponent (1 : H) :=
    (isConnected_range hc).subset_connectedComponent ⟨0,h1⟩ ⟨t,rfl⟩
  exact ⟨⟨(c t).val, c t, ht, rfl⟩, rfl⟩

noncomputable def L : LieSubalgebra ℝ (Mat 3) where
  carrier := {A | Aᵀ = -A}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change aᵀ = -a at ha
    change bᵀ = -b at hb
    change (a+b)ᵀ = -(a+b)
    rw [transpose_add, ha, hb, neg_add]
  smul_mem' := by
    intro c a ha
    change aᵀ = -a at ha
    change (c • a)ᵀ = -(c • a)
    rw [transpose_smul, ha, smul_neg]
  lie_mem' := by
    intro a b ha hb
    change aᵀ = -a at ha
    change bᵀ = -b at hb
    change (a*b-b*a)ᵀ = -(a*b-b*a)
    rw [transpose_sub, transpose_mul, transpose_mul, ha, hb, neg_mul_neg, neg_mul_neg, neg_sub]

lemma expMul (A : Mat 3) : exp (-A) * exp A = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel, exp_zero]

lemma expOrth (A : Mat 3) (ha : Aᵀ = -A) (t : ℝ) :
    (exp (t • A))ᵀ * exp (t • A) = 1 := by
  rw [← Matrix.exp_transpose, transpose_smul, ha, smul_neg, expMul]

lemma expDet (A : Mat 3) (ha : Aᵀ = -A) (t : ℝ) :
    (exp (t • A)).det = 1 := by
  have h := congrArg Matrix.det (expOrth A ha (t/2))
  rw [det_mul, det_transpose, det_one] at h
  have he : t • A = (t/2) • A + (t/2) • A := by rw [← add_smul, add_halves]
  rw [he, Matrix.exp_add_of_commute _ _ (Commute.refl _), det_mul]
  exact h

lemma matrixLie : IsMatrixLieAlgebra G L := by
  intro A
  change Aᵀ = -A ↔ _
  constructor
  · intro ha
    exact curve (fun t => exp (t • A)) (by fun_prop) (by simp) (expOrth A ha) (expDet A ha)
  · intro he
    have eq : (fun t : ℝ => exp (t • Aᵀ)) = fun t : ℝ => exp (t • (-A)) := by
      funext t
      obtain ⟨g,hg⟩ := he t
      rw [← transpose_smul, Matrix.exp_transpose, smul_neg]
      have h : (exp (t • A))ᵀ * exp (t • A) = 1 := by
        change g.val.val = exp (t • A) at hg
        rw [← hg, transG]
        change (g.val⁻¹).val * g.val.val = 1
        rw [← vm, inv_mul_cancel, vo]
      exact Matrix.left_inv_eq_left_inv h (expMul _)
    have d := hasDerivAt_exp_smul_const Aᵀ (0 : ℝ)
    have d' := d.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun eq.symm))
    simpa using d'.unique (hasDerivAt_exp_smul_const (-A) (0 : ℝ))

noncomputable def skew (a b c : ℝ) : Mat 3 :=
  !![0,a,b; -a,0,c; -b,-c,0]

lemma skew_mem (a b c : ℝ) : skew a b c ∈ L := by
  change (skew a b c)ᵀ = -skew a b c
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

lemma skew_rep (x : L) : ∃ a b c : ℝ, x.val = skew a b c := by
  have hx : x.valᵀ = -x.val := x.property
  have hh (i j : Fin 3) : x.val j i = -x.val i j := congrArg (fun M => M i j) hx
  have hd (i : Fin 3) : x.val i i = 0 := by linarith [hh i i]
  refine ⟨x.val 0 1, x.val 0 2, x.val 1 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew, hd] <;> apply hh

lemma radical : LieAlgebra.HasTrivialRadical ℝ L := by
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro I hI
  apply eq_bot_iff.mpr
  intro x hx
  have h (y : L) :
      x.val * (y.val * x.val - x.val * y.val) -
      (y.val * x.val - x.val * y.val) * x.val = 0 := by
    have hh := trivial_lie_zero I I ⟨x,hx⟩ ⟨⁅y,x⁆,I.lie_mem hx⟩
    exact congrArg (fun z : I => z.val.val) hh
  obtain ⟨a,b,c,he⟩ := skew_rep x
  have h1 := congrArg (fun M : Mat 3 => M 0 1) (h ⟨_, skew_mem 1 0 0⟩)
  have h2 := congrArg (fun M : Mat 3 => M 0 2) (h ⟨_, skew_mem 0 1 0⟩)
  simp [he, skew] at h1 h2
  have ha : a = 0 := by nlinarith [sq_nonneg c]
  have hb : b = 0 := by nlinarith [sq_nonneg c]
  have hc : c = 0 := by nlinarith [sq_nonneg b]
  suffices x = 0 by rw [this]; exact LieSubmodule.zero_mem _
  apply Subtype.ext
  change x.val = 0
  rw [he, ha, hb, hc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

lemma regular : IsRegularSymmetric (0 : L) := by
  refine ⟨transpose_zero, ?_⟩
  intro y hy
  have hn : y.valᵀ = -y.val := y.property
  have h : y = 0 := by
    apply Subtype.ext
    change y.val = 0
    ext i j
    have e : y.val i j = -y.val i j := congrArg (fun M => M i j) (hy.symm.trans hn)
    change y.val i j = 0
    linarith
  rw [h]

noncomputable def rot (t : ℝ) : Mat 3 :=
  !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0,0,1]

noncomputable def turn (t : ℝ) : Mat 3 :=
  !![1,0,0; 0,Real.cos t, -Real.sin t; 0,Real.sin t, Real.cos t]

lemma rot_mem (t : ℝ) : ∃ g : G, g.val.val = rot t := by
  apply curve rot _ _ _ _ t
  · unfold rot
    fun_prop
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]
  · intro s
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      nlinarith [Real.sin_sq_add_cos_sq s]
  · intro s
    simp [rot, Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq s]

lemma turn_mem (t : ℝ) : ∃ g : G, g.val.val = turn t := by
  apply curve turn _ _ _ _ t
  · unfold turn
    fun_prop
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [turn]
  · intro s
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turn, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      nlinarith [Real.sin_sq_add_cos_sq s]
  · intro s
    simp [turn, Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq s]

lemma relations : ∃ r s : G, s*s = 1 ∧ (r*s)*(r*s) = 1 ∧
    (r*r)*(r*r) = 1 ∧ r*r ≠ 1 := by
  obtain ⟨r, hr⟩ := rot_mem (Real.pi/2)
  obtain ⟨s, hs⟩ := turn_mem Real.pi
  refine ⟨r,s,?_,?_,?_,?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    change s.val.val * s.val.val = 1
    rw [hs]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [turn, Matrix.one_apply]
  · apply Subtype.ext
    apply Subtype.ext
    change (r.val.val * s.val.val) * (r.val.val * s.val.val) = 1
    rw [hr,hs]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rot, turn, Matrix.one_apply]
  · apply Subtype.ext
    apply Subtype.ext
    change (r.val.val * r.val.val) * (r.val.val * r.val.val) = 1
    rw [hr]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rot, Matrix.one_apply]
  · intro h
    have hh := congrArg (fun x : G => x.val.val 0 0) h
    change (r.val.val * r.val.val) 0 0 = (1 : Mat 3) 0 0 at hh
    rw [hr] at hh
    norm_num [rot] at hh

lemma unip {n : ℕ} {F : Type} [Field F] [CharZero F] (u : Matrix (Fin n) (Fin n) F)
    (hu : u.BlockTriangular id) (hd : ∀ i, u i i = 1) (h2 : u * u = 1) : u = 1 := by
  have hdet : IsUnit (u + 1).det := by
    rw [Matrix.det_of_isUpperTriangular (hu.add Matrix.blockTriangular_one)]
    simp only [Matrix.add_apply, one_apply_eq, hd]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => by norm_num)
  have h3 : (u - 1) * (u + 1) = 0 := by
    rw [sub_mul, mul_add, mul_add, h2, mul_one, one_mul, one_mul]
    abel
  have h4 := congrArg (· * (u+1)⁻¹) h3
  simp only [Matrix.mul_nonsing_inv_cancel_right _ _ hdet, zero_mul] at h4
  exact sub_eq_zero.mp h4

lemma diag {n : ℕ} {F : Type} [Field F] {A B : Matrix (Fin n) (Fin n) F}
    (ha : A.BlockTriangular id) (hb : B.BlockTriangular id) (i : Fin n) :
    (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [ha (show id j < id i from h), zero_mul]
    · rw [hb (show id i < id j from h), mul_zero]
  · simp

lemma allP (x : G) : x ∈ MinimalParabolic G (0 : L).val := by
  refine ⟨x, ?_⟩
  change Tendsto (fun t : ℝ => exp (t • (0 : Mat 3)) * x.val.val * exp (-(t • (0 : Mat 3))))
    atTop (nhds x.val.val)
  simp

lemma impossible {n : ℕ} {F : Type} [Field F] [CharZero F] [TopologicalSpace F]
    (hc : Compatible (MinimalParabolic G (0 : L).val) n F) : False := by
  obtain ⟨f, hf, he⟩ := hc
  have ht (x : G) : (f x).val.BlockTriangular id := by
    obtain ⟨a, ha, b, hb, hx⟩ := (he 1 x).mp ⟨x, allP x, 1, allP 1, by simp⟩
    rw [hx, map_one, mul_one, vm]
    exact Matrix.BlockTriangular.mul ha hb
  obtain ⟨r,s,hs,hrs,hr,hne⟩ := relations
  have hd (i : Fin n) : (f (r*r)).val i i = 1 := by
    have mul (x y : G) : (f (x*y)).val i i = (f x).val i i * (f y).val i i := by
      rw [map_mul, vm, diag (ht x) (ht y)]
    rw [mul]
    have h : (f (s*s)).val i i = 1 := by rw [hs, map_one, vo, one_apply_eq]
    have h' : (f ((r*s)*(r*s))).val i i = 1 := by rw [hrs, map_one, vo, one_apply_eq]
    rw [mul] at h
    rw [mul, mul] at h'
    calc
      _ = ((f r).val i i * (f r).val i i) * ((f s).val i i * (f s).val i i) := by
        rw [h, mul_one]
      _ = _ := (mul_mul_mul_comm _ _ _ _).trans h'
  have hu := unip _ (ht (r*r)) hd (by rw [← vm, ← map_mul, hr, map_one, vo])
  apply hne
  apply hf.injective
  rw [map_one]
  exact Subtype.ext hu

end OMAHelper

open OMAHelper in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_183064.main) := by
  intro h
  obtain ⟨m, hm⟩ := h 2 G L closedG connG (fun g => ⟨g⁻¹, (transG g).symm⟩)
    matrixLie radical 0 regular
  exact hm.elim (fun hc => impossible hc) (fun hc => impossible hc)
