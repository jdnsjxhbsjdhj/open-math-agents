import OMAStatements.S_mo_346655
import Mathlib

/-!
# Five-terminal obstructions for 2-planar coloring

Search only for a seven-colorable drawing in the closed upper half-plane
whose five designated boundary vertices cannot all receive different colors.
Below the boundary the missing edges of their clique can be drawn by
parabolas. The explicit drawing and crossing bounds are proved here, so
no exterior curves or choices of crossing order are needed in the search.
-/
-- Credit: @erubboli
namespace OMA.R_mo_346655_R3
open OMA.S_mo_346655 Set SimpleGraph

/-- An upper half-plane fragment with no rainbow boundary in seven colors. -/
def H1 : Prop := ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (T : Fin 5 ↪ Fin n)
    (x : Fin 5 → ℝ) (pos : Fin n → Plane) (arc : G.edgeSet → C(unitInterval, Plane)),
  G.Colorable 7 ∧ (∀ c : G.Coloring (Fin 7), ¬ Function.Injective (fun i => c (T i))) ∧
  Function.Injective pos ∧ (∀ v, 0 ≤ (pos v).2) ∧ StrictMono x ∧ (∀ i, pos (T i) = (x i,0)) ∧
  (∀ e, Function.Injective (arc e) ∧ Sym2.map pos e.val = s(arc e 0,arc e 1)) ∧
  (∀ e, Disjoint (arcInterior (arc e)) (Set.range pos)) ∧
  (∀ e, ∀ z ∈ arcInterior (arc e), 0 ≤ z.2) ∧
  (∀ e f g : G.edgeSet, e ≠ f → e ≠ g → f ≠ g →
    arcInterior (arc e) ∩ arcInterior (arc f) ∩ arcInterior (arc g) = ∅) ∧
  ∀ e, {p ∈ arcInterior (arc e) | ∃ f : G.edgeSet, f ≠ e ∧ p ∈ arcInterior (arc f)}.encard ≤ 2

/-- Completing five boundary terminals to a clique preserves 2-planarity. -/
def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (T : Fin 5 ↪ Fin n)
    (x : Fin 5 → ℝ) (pos : Fin n → Plane) (arc : G.edgeSet → C(unitInterval, Plane)),
  (Function.Injective pos ∧ (∀ v, 0 ≤ (pos v).2) ∧ StrictMono x ∧ (∀ i, pos (T i) = (x i,0)) ∧
  (∀ e, Function.Injective (arc e) ∧ Sym2.map pos e.val = s(arc e 0,arc e 1)) ∧
  (∀ e, Disjoint (arcInterior (arc e)) (Set.range pos)) ∧
  (∀ e, ∀ z ∈ arcInterior (arc e), 0 ≤ z.2) ∧
  (∀ e f g : G.edgeSet, e ≠ f → e ≠ g → f ≠ g →
    arcInterior (arc e) ∩ arcInterior (arc f) ∩ arcInterior (arc g) = ∅) ∧
  ∀ e, {p ∈ arcInterior (arc e) | ∃ f : G.edgeSet, f ≠ e ∧ p ∈ arcInterior (arc f)}.encard ≤ 2) →
  ∃ H : SimpleGraph (Fin n), G ≤ H ∧ (∀ i j, i ≠ j → H.Adj (T i) (T j)) ∧ TwoPlanar H

/-- A parabolic arc between any two ordered abscissas. -/
lemma parabola (a b : ℝ) (lt : a < b) :
    ∃ C : C(unitInterval, Plane), Function.Injective C ∧ C 0 = (a,0) ∧ C 1 = (b,0) ∧
      ∀ z ∈ arcInterior C, a < z.1 ∧ z.1 < b ∧ z.2 = (z.1-a)*(z.1-b) ∧ z.2 < 0 := by
  let f := fun t : unitInterval => a+(t:ℝ)*(b-a)
  let c : C(unitInterval, Plane) :=
    ⟨fun t => (f t,(f t-a)*(f t-b)), by unfold f; fun_prop⟩
  refine ⟨c,?_,?_,?_,?_⟩
  · intro t u eq
    have h : a+(t:ℝ)*(b-a) = a+(u:ℝ)*(b-a) := congrArg Prod.fst eq
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr lt.ne') (add_left_cancel h))
  · change (f 0,(f 0-a)*(f 0-b)) = _
    simp [f]
  · change (f 1,(f 1-a)*(f 1-b)) = _
    simp [f]
  · rintro z ⟨t,⟨t0,t1⟩,rfl⟩
    have low : a < f t := by unfold f; nlinarith
    have high : f t < b := by unfold f; nlinarith
    exact ⟨low,high,rfl,mul_neg_of_pos_of_neg (sub_pos.mpr low) (sub_neg.mpr high)⟩

lemma interleaved {a b c d : ℝ} {z : Plane} (diff : a ≠ c ∨ b ≠ d)
    (A : a < z.1 ∧ z.1 < b ∧ z.2 = (z.1-a)*(z.1-b) ∧ z.2 < 0)
    (B : c < z.1 ∧ z.1 < d ∧ z.2 = (z.1-c)*(z.1-d) ∧ z.2 < 0) :
    ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)) ∧
    z.1 = (c*d-a*b)/(c+d-a-b) := by
  obtain ⟨ax,xb,ea,-⟩ := A
  obtain ⟨cx,xd,eb,-⟩ := B
  have ord : (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
    rcases lt_trichotomy a c with lt|eq|gt
    · left
      refine ⟨lt,cx.trans xb,?_⟩
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr xb),
        mul_nonneg (sub_nonneg.mpr cx.le) (sub_nonneg.mpr h)]
    · subst c
      have ne := diff.resolve_left (by simp)
      have h := mul_left_cancel₀ (sub_ne_zero.mpr ax.ne') (ea.symm.trans eb)
      exact (ne (by linarith)).elim
    · right
      refine ⟨gt,ax.trans xd,?_⟩
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr gt) (sub_pos.mpr xd),
        mul_nonneg (sub_nonneg.mpr ax.le) (sub_nonneg.mpr h)]
  have ne : c+d-a-b ≠ 0 := by rcases ord with h|h <;> linarith
  exact ⟨ord,(eq_div_iff ne).mpr (by linarith)⟩

set_option maxRecDepth 8192 in
lemma five_table :
    let alt := fun (i j k l : Fin 5) => (i < k ∧ k < j ∧ j < l) ∨ (k < i ∧ i < l ∧ l < j)
    ∀ i j : Fin 5,
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun z => alt i j z.1 z.2).card ≤ 2 ∧
    ∀ k l u v : Fin 5, alt i j k l → alt i j u v → ¬ alt k l u v := by
  dsimp only
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem completion : H2 := by
  classical
  intro n G T x pos arc drawing
  obtain ⟨pInj,above,mono,term,regular,avoid,upper,three,budget⟩ := drawing
  let H : SimpleGraph (Fin n) := {
    Adj := fun a b => G.Adj a b ∨ ∃ i j, i ≠ j ∧ a = T i ∧ b = T j
    symm := ⟨by
      rintro a b (h|⟨i,j,ne,rfl,rfl⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨j,i,ne.symm,rfl,rfl⟩⟩
    loopless := ⟨by
      rintro a (h|⟨i,j,ne,e,f⟩)
      · exact h.ne rfl
      · exact ne (T.injective (e.symm.trans f))⟩ }
  let below := fun (i j : Fin 5) (z : Plane) =>
    x i < z.1 ∧ z.1 < x j ∧ z.2 = (z.1-x i)*(z.1-x j) ∧ z.2 < 0
  let alt := fun i j k l : Fin 5 => (i < k ∧ k < j ∧ j < l) ∨ (k < i ∧ i < l ∧ l < j)
  let meet := fun i j k l : Fin 5 =>
    let r := (x k*x l-x i*x j)/(x k+x l-x i-x j)
    (r,(r-x i)*(r-x j))
  have cross {i j k l : Fin 5} {z : Plane} (a : below i j z) (b : below k l z)
      (dif : s(T i,T j) ≠ s(T k,T l)) : alt i j k l ∧ z = meet i j k l := by
    have neq : x i ≠ x k ∨ x j ≠ x l := by
      by_contra! h
      exact dif (by rw [mono.injective h.1,mono.injective h.2])
    obtain ⟨order,atx⟩ := interleaved neq a b
    refine ⟨by simpa only [alt,mono.lt_iff_lt] using order,Prod.ext atx ?_⟩
    rw [a.2.2.1,atx]
  have oldNew (e : H.edgeSet) : (∃ g : G.edgeSet, e.val = g.val) ∨
      ∃ i j : Fin 5, i < j ∧ e.val = s(T i,T j) := by
    have h := e.property
    generalize e.val = edge at h ⊢
    induction edge using Sym2.inductionOn with
    | _ a b =>
      rcases H.mem_edgeSet.mp h with g|⟨i,j,d,rfl,rfl⟩
      · exact Or.inl ⟨⟨_,G.mem_edgeSet.mpr g⟩,rfl⟩
      right
      rcases lt_or_gt_of_ne d with e|e
      · exact ⟨i,j,e,rfl⟩
      · exact ⟨j,i,e,Sym2.eq_swap⟩
  have draw (e : H.edgeSet) : ∃ q : C(unitInterval, Plane),
      Function.Injective q ∧ Sym2.map pos e.val = s(q 0,q 1) ∧
      ((∃ g : G.edgeSet, e.val = g.val ∧ q = arc g) ∨
       ∃ i j : Fin 5, e.val = s(T i,T j) ∧ ∀ z ∈ arcInterior q, below i j z) := by
    rcases oldNew e with ⟨g,eq⟩ | ⟨i,j,lt,eq⟩
    · exact ⟨arc g,(regular g).1,by rw [eq]; exact (regular g).2,Or.inl ⟨g,eq,rfl⟩⟩
    obtain ⟨q,inj,first,last,h⟩ := parabola _ _ (mono lt)
    exact ⟨q,inj,by rw [eq,Sym2.map_mk,term,term,first,last],Or.inr ⟨i,j,eq,h⟩⟩
  choose paths simple ends kind using draw
  have getOld (e : H.edgeSet) (z : Plane) (h : z ∈ arcInterior (paths e)) (hz : 0 ≤ z.2) :
      ∃ g : G.edgeSet, e.val = g.val ∧ z ∈ arcInterior (arc g) := by
    rcases kind e with ⟨g,eq,old⟩|⟨i,j,_,hyp⟩
    · exact ⟨g,eq,old ▸ h⟩
    · exact (hz.not_gt (hyp z h).2.2.2).elim
  have getNew (e : H.edgeSet) (z : Plane) (h : z ∈ arcInterior (paths e)) (hz : z.2 < 0) :
      ∃ i j : Fin 5, e.val = s(T i,T j) ∧ below i j z := by
    rcases kind e with ⟨g,eq,old⟩|⟨i,j,eq,hyp⟩
    · exact (hz.not_ge (upper g z (old ▸ h))).elim
    · exact ⟨i,j,eq,hyp z h⟩
  refine ⟨H,fun _ _ h => Or.inl h,fun i j ne => Or.inr ⟨i,j,ne,rfl,rfl⟩,
      pos,paths,pInj,fun e => ⟨simple e,ends e⟩,?_,?_,?_⟩
  · intro e
    refine Set.disjoint_left.mpr ?_
    rintro z hz ⟨v,rfl⟩
    obtain ⟨g,_,h⟩ := getOld e (pos v) hz (above v)
    exact Set.disjoint_left.mp (avoid g) h ⟨v,rfl⟩
  · intro e f g ef eg fg
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨⟨ze,zf⟩,zg⟩
    rcases le_or_gt 0 z.2 with hz|hz
    · obtain ⟨u,a,hu⟩ := getOld e z ze hz
      obtain ⟨v,b,hv⟩ := getOld f z zf hz
      obtain ⟨w,c,hw⟩ := getOld g z zg hz
      have empty := three u v w (by rintro rfl; exact ef (Subtype.ext (a.trans b.symm)))
        (by rintro rfl; exact eg (Subtype.ext (a.trans c.symm)))
        (by rintro rfl; exact fg (Subtype.ext (b.trans c.symm)))
      exact eq_empty_iff_forall_notMem.mp empty z ⟨⟨hu,hv⟩,hw⟩
    obtain ⟨i,j,a,hu⟩ := getNew e z ze hz
    obtain ⟨k,l,b,hv⟩ := getNew f z zf hz
    obtain ⟨u,v,c,hw⟩ := getNew g z zg hz
    exact (five_table i j).2 k l u v
      (cross hu hv (by rw [← a,← b]; exact Subtype.val_injective.ne ef)).1
      (cross hu hw (by rw [← a,← c]; exact Subtype.val_injective.ne eg)).1
      (cross hv hw (by rw [← b,← c]; exact Subtype.val_injective.ne fg)).1
  · intro e
    rcases kind e with ⟨g,a,old⟩|⟨i,j,a,fresh⟩
    · refine le_trans (encard_mono ?_) (budget g)
      rintro z ⟨ze,f,ne,zf⟩
      have zg : z ∈ arcInterior (arc g) := old ▸ ze
      obtain ⟨v,b,hv⟩ := getOld f z zf (upper g z zg)
      exact ⟨zg,v,by rintro rfl; exact ne (Subtype.ext (b.trans a.symm)),hv⟩
    let P := (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => alt i j p.1 p.2
    let loc := fun p : Fin 5 × Fin 5 => meet i j p.1 p.2
    have bound : P.card ≤ 2 := (five_table i j).1
    refine le_trans (encard_mono ?_) ((encard_image_le loc (P : Set (Fin 5 × Fin 5))).trans ?_)
    · rintro z ⟨ze,f,ne,zf⟩
      have h := fresh z ze
      obtain ⟨k,l,b,g⟩ := getNew f z zf h.2.2.2
      obtain ⟨ord,eq⟩ := cross h g (by rw [← a,← b]; exact Subtype.val_injective.ne ne.symm)
      exact ⟨(k,l),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ord⟩,eq.symm⟩
    · rw [encard_coe_eq_coe_finsetCard]
      exact_mod_cast bound

/-- Removing edges does not affect any of the retained paths. -/
lemma restrict_drawing {n : ℕ} {G H : SimpleGraph (Fin n)} (sub : G ≤ H) (h : TwoPlanar H) :
    TwoPlanar G := by
  obtain ⟨pos,arc,inj,regular,avoid,triple,budget⟩ := h
  let f : G.edgeSet → H.edgeSet := fun e => ⟨e.val,edgeSet_mono sub e.prop⟩
  have fi : Function.Injective f := fun e g s => Subtype.ext (congrArg (fun a : H.edgeSet => a.val) s)
  refine ⟨pos,arc ∘ f,inj,fun e => regular (f e),fun e => avoid (f e),?_,?_⟩
  · intro e g k eg ek gk
    exact triple _ _ _ (fi.ne eg) (fi.ne ek) (fi.ne gk)
  · intro e
    refine le_trans (encard_mono ?_) (budget (f e))
    rintro z ⟨hz,g,ne,hg⟩
    exact ⟨hz,f g,fi.ne ne,hg⟩

/-- A seven-colorable fragment with an obstructed interface has an
eight-chromatic completion on the *same vertex set*. The last added
edge joins a pair forced equal by every remaining seven-coloring. -/
lemma last_edge {n : ℕ} {G H : SimpleGraph (Fin n)} (T : Fin 5 ↪ Fin n)
    (color : G.Colorable 7) (fail : ∀ c : G.Coloring (Fin 7), ¬ Function.Injective (fun i => c (T i)))
    (sub : G ≤ H) (clique : ∀ i j, i ≠ j → H.Adj (T i) (T j)) :
    ∃ J : SimpleGraph (Fin n), G ≤ J ∧ J ≤ H ∧ J.chromaticNumber = 8 := by
  classical
  let pool := (Finset.univ : Finset (SimpleGraph (Fin n))).filter fun K =>
    G ≤ K ∧ K ≤ H ∧ K.Colorable 7
  have member : G ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,sub,color⟩
  obtain ⟨K,hK,maximal⟩ := Finset.exists_max_image pool (fun K => K.edgeSet.ncard) ⟨G,member⟩
  obtain ⟨gk,kh,⟨c⟩⟩ := (Finset.mem_filter.mp hK).2
  let restrict : G.Coloring (Fin 7) := Coloring.mk c (fun h => c.valid (gk h))
  have no := fail restrict
  unfold Function.Injective at no
  push Not at no
  obtain ⟨i,j,eq,ne⟩ := no
  let J := K ⊔ edge (T i) (T j)
  have kj : K ≤ J := le_sup_left
  have gj := le_trans gk kj
  have jh : J ≤ H := sup_le kh ((edge_le_iff H).mpr (Or.inr (clique i j ne)))
  have ij : J.Adj (T i) (T j) := (sup_adj _ _ _ _).mpr (Or.inr
    ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,T.injective.ne ne⟩))
  have missing : ¬ K.Adj (T i) (T j) := fun h => c.valid h eq
  refine ⟨J,gj,jh,(chromaticNumber_eq_iff_colorable_not_colorable (n := 7)).mpr ⟨?_,?_⟩⟩
  · refine ⟨Coloring.mk (fun v => if v = T i then (0 : Fin 8) else (c v).succ) ?_⟩
    intro u v uv
    by_cases a : u = T i
    · have b : v ≠ T i := fun e => uv.ne (a.trans e.symm)
      simp [a,b,Ne.symm (Fin.succ_ne_zero (c v))]
    by_cases b : v = T i
    · simp [a,b]
    have h : K.Adj u v := by
      rcases (sup_adj _ _ _ _).mp uv with h|h
      · exact h
      rcases ((edge_adj _ _ _ _).mp h).1 with h|h
      · exact (a h.1).elim
      · exact (b h.2).elim
    simp [a,b,c.valid h]
  · intro jc
    have count := maximal J (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gj,jh,jc⟩)
    have strict : K.edgeSet ⊂ J.edgeSet := by
      refine ⟨edgeSet_mono kj,fun le => missing (K.mem_edgeSet.mp ?_)⟩
      exact le (J.mem_edgeSet.mpr ij)
    exact (Set.ncard_lt_ncard strict).not_ge count

theorem main : H1 → H2 → type_of% @OMA.S_mo_346655.main := by
  rintro ⟨n,G,T,x,pos,arc,col,obstruct,draw⟩ glue
  obtain ⟨H,sub,all,plan⟩ := glue n G T x pos arc draw
  obtain ⟨J,-,jh,eight⟩ := last_edge T col obstruct sub all
  exact ⟨n,J,restrict_drawing jh plan,Or.inl eight⟩

end OMA.R_mo_346655_R3
