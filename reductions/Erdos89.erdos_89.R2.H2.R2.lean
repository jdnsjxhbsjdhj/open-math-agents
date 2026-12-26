import OMAReductions.R_Erdos89_erdos_89_R2

/-!
Two coordinate cuts retain disjoint sets of size ⌊n/4⌋ in opposite closed quadrants.
Reflecting one set through the intersection of the cuts converts cross-distances
into norms of sums. The radial estimate below is stronger than needed since it
requires no assumptions on the block structure or incidence counts.
-/

open Finset EuclideanGeometry

namespace OMA.R_Erdos89_erdos_89_R2_H2_R2

/-- Split at an order statistic, distributing ties between the two sides. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (f : ℝ² → ℝ) (m : ℕ), 2*m ≤ S.card →
    ∃ (A B : Finset ℝ²) (t : ℝ), A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      A.card = m ∧ B.card = m ∧ (∀ x ∈ A, f x ≤ t) ∧ (∀ y ∈ B, t ≤ f y)

/-- Radial expansion of a sumset in the closed positive quadrant. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (k : ℕ) (A B : Finset (ℝ × ℝ)), 0 < k →
    A.card = B.card → (A.card : ℝ) ≤ Real.exp ((k : ℝ)^2) →
    (∀ a ∈ A, 0 ≤ a.1 ∧ 0 ≤ a.2) → (∀ b ∈ B, 0 ≤ b.1 ∧ 0 ≤ b.2) →
    A.card ≤ C*k*(((A ×ˢ B).image fun p =>
      (p.1.1+p.2.1)^2 + (p.1.2+p.2.2)^2).card + 1)

section Selection
theorem order_statistic : H1 := by
  classical
  intro S f m hm
  have aux (n : ℕ) (U : Finset ℝ²) (hn : n ≤ U.card) :
      ∃ (A : Finset ℝ²) (t : ℝ), A ⊆ U ∧ A.card = n ∧
        (∀ x ∈ A, f x ≤ t) ∧ (∀ y ∈ U, y ∉ A → t ≤ f y) := by
    induction n generalizing U with
    | zero =>
      by_cases h : U.Nonempty
      · obtain ⟨a,_,ha⟩ := exists_min_image U f h
        exact ⟨∅,f a,empty_subset _,rfl,by simp,fun y hy _ => ha y hy⟩
      · rw [not_nonempty_iff_eq_empty.mp h]
        exact ⟨∅,0,by simp⟩
    | succ n ih =>
      obtain ⟨a,ha,lo⟩ := exists_min_image U f (card_pos.mp (by omega))
      obtain ⟨A,t,sub,ac,left,right⟩ := ih (U.erase a) (by rw [card_erase_of_mem ha]; omega)
      have na : a ∉ A := fun h => (mem_erase.mp (sub h)).1 rfl
      refine ⟨insert a A,max (f a) t,insert_subset ha (sub.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem na,ac],?_,?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact le_max_left _ _
        · exact (left x hx).trans (le_max_right _ _)
      · intro y hy h
        simp only [mem_insert,not_or] at h
        exact max_le (lo y hy) (right y (mem_erase.mpr ⟨h.1,hy⟩) h.2)
  obtain ⟨A,t,sub,ac,left,right⟩ := aux m S (by omega)
  obtain ⟨B,bs,bc⟩ := exists_subset_card_eq
    (show m ≤ (S \ A).card by rw [card_sdiff_of_subset sub,ac]; omega)
  exact ⟨A,B,t,sub,bs.trans sdiff_subset,disjoint_left.mpr
    (fun _ hx hy => (mem_sdiff.mp (bs hy)).2 hx),ac,bc,left,
    fun y hy => right y (mem_sdiff.mp (bs hy)).1 (mem_sdiff.mp (bs hy)).2⟩

private theorem separated (h : H1) (S : Finset ℝ²) (m : ℕ) (hm : 4*m ≤ S.card) :
    ∃ (A B : Finset ℝ²) (u v e : ℝ), A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      A.card = m ∧ B.card = m ∧ (e = 1 ∨ e = -1) ∧
      (∀ x ∈ A, x 0 ≤ u ∧ 0 ≤ e*(v-x 1)) ∧
      (∀ y ∈ B, u ≤ y 0 ∧ 0 ≤ e*(y 1-v)) := by
  obtain ⟨L,R,u,ls,rs,d,lc,rc,lu,ru⟩ := h S (· 0) (2*m) (by omega)
  obtain ⟨A,B,v,al,bl,_,ac,bc,av,bv⟩ := h L (· 1) m lc.ge
  obtain ⟨D,E,w,dr,er,_,dc,ec,dw,ew⟩ := h R (· 1) m rc.ge
  rcases le_total v w with hv|hv
  · refine ⟨A,E,u,v,1,al.trans ls,er.trans rs,Disjoint.mono al er d,ac,ec,
      Or.inl rfl,fun x hx => ⟨lu x (al hx),?_⟩,fun y hy => ⟨ru y (er hy),?_⟩⟩
    · rw [one_mul]; exact sub_nonneg.mpr (av x hx)
    · rw [one_mul]; exact sub_nonneg.mpr (hv.trans (ew y hy))
  · refine ⟨B,D,u,v,-1,bl.trans ls,dr.trans rs,Disjoint.mono bl dr d,bc,dc,
      Or.inr rfl,fun x hx => ⟨lu x (bl hx),?_⟩,fun y hy => ⟨ru y (dr hy),?_⟩⟩
    · linarith [bv x hx]
    · linarith [dw y hy]

end Selection

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R2.H2 := by
  classical
  rintro h ⟨C,hC⟩
  refine ⟨4*C+3,?_⟩
  intro k F hk hd hl hs _ _ _ _
  let S := F.biUnion id
  let m := S.card / 4
  obtain ⟨A,B,u,v,e,asub,bsub,d,ac,bc,he,ha,hb⟩ :=
    separated h S m (by dsimp [m]; omega)
  let f := fun x : ℝ² => (u-x 0,e*(v-x 1))
  let g := fun y : ℝ² => (y 0-u,e*(y 1-v))
  have ne : e ≠ 0 := by rcases he with rfl|rfl <;> norm_num
  have fi : Function.Injective f := by
    intro x y heq
    have eq := Prod.mk.inj heq
    ext i
    fin_cases i
    · exact sub_right_inj.mp eq.1
    · exact sub_right_inj.mp (mul_left_cancel₀ ne eq.2)
  have gi : Function.Injective g := by
    intro x y heq
    have eq := Prod.mk.inj heq
    ext i
    fin_cases i
    · exact sub_left_inj.mp eq.1
    · exact sub_left_inj.mp (mul_left_cancel₀ ne eq.2)
  have af : (A.image f).card = m := (card_image_of_injective _ fi).trans ac
  have bg : (B.image g).card = m := (card_image_of_injective _ gi).trans bc
  have size : ((A.image f).card : ℝ) ≤ Real.exp ((k : ℝ)^2) := by
    rw [af,← ac]
    exact le_trans (by exact_mod_cast card_le_card asub : (A.card : ℝ) ≤ S.card) hs
  have bound := hC k (A.image f) (B.image g) hk (af.trans bg.symm) size
    (by
      intro a ha'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha'
      exact ⟨sub_nonneg.mpr (ha x hx).1,(ha x hx).2⟩)
    (by
      intro b hb'
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
      exact ⟨sub_nonneg.mpr (hb y hy).1,(hb y hy).2⟩)
  have sub : (((A.image f) ×ˢ (B.image g)).image fun p =>
      (p.1.1+p.2.1)^2 + (p.1.2+p.2.2)^2) ⊆ (distanceSet S).image (fun r => r^2) := by
    intro r hr
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨ha',hb'⟩ := mem_product.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
    have xy : x ≠ y := fun hxy => disjoint_left.mp d hx (hxy.symm ▸ hy)
    refine mem_image.mpr ⟨dist x y,mem_image.mpr ⟨(x,y),
      mem_offDiag.mpr ⟨asub hx,bsub hy,xy⟩,rfl⟩,?_⟩
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,f,g]
    rcases he with rfl|rfl <;> ring
  rw [af] at bound
  have bm : m ≤ C*k*(distinctDistances S+1) :=
    bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      ((card_le_card sub).trans card_image_le) 1))
  have sc : S.card = F.card*k := by
    change (F.biUnion id).card = _
    rw [card_biUnion hd]
    calc
      _ = ∑ _T ∈ F, k := sum_congr rfl fun T hT => (hl T hT).1
      _ = _ := by simp
  apply Nat.le_of_mul_le_mul_right _ hk
  change F.card*k ≤ (4*C+3)*(distinctDistances S+1)*k
  rw [← sc]
  calc
    _ ≤ 4*m+3 := by dsimp [m]; omega
    _ ≤ 4*(C*k*(distinctDistances S+1))+3*(k*(distinctDistances S+1)) := by
      have : 1 ≤ k*(distinctDistances S+1) := Nat.mul_pos hk (Nat.succ_pos _)
      omega
    _ = _ := by ring

end OMA.R_Erdos89_erdos_89_R2_H2_R2
