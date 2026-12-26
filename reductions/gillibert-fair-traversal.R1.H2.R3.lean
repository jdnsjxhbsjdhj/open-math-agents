import OMAReductions.R_gillibert_fair_traversal_R1

-- Reduction gillibert-fair-traversal.R1.H2.R3 of step gillibert-fair-traversal.R1.H2
-- Credit: @marksbuild

namespace OMA.R_gillibert_fair_traversal_R1_H2_R3

open SimpleGraph OMA.S_gillibert_fair_traversal Finset

-- A finite collection of strict affine inequalities in one variable.
lemma between {ι : Type} (L U : Finset ι) (q : ι → ℚ)
    (h : ∀ i ∈ L, ∀ j ∈ U, q i < q j) :
    ∃ t : ℚ, (∀ i ∈ L, q i < t) ∧ (∀ j ∈ U, t < q j) := by
  by_cases hl : L.Nonempty
  · obtain ⟨i,hi,hm⟩ := L.exists_max_image q hl
    by_cases hu : U.Nonempty
    · obtain ⟨j,hj,hn⟩ := U.exists_min_image q hu
      obtain ⟨t,a,b⟩ := exists_between (h i hi j hj)
      exact ⟨t, fun x hx => (hm x hx).trans_lt a, fun x hx => b.trans_le (hn x hx)⟩
    exact ⟨q i + 1, fun x hx => (hm x hx).trans_lt (by linarith),
      fun x hx => (hu ⟨x,hx⟩).elim⟩
  by_cases hu : U.Nonempty
  · obtain ⟨j,hj,hn⟩ := U.exists_min_image q hu
    exact ⟨q j - 1, fun x hx => (hl ⟨x,hx⟩).elim,
      fun x hx => lt_of_lt_of_le (by linarith) (hn x hx)⟩
  exact ⟨0,fun x hx => (hl ⟨x,hx⟩).elim, fun x hx => (hu ⟨x,hx⟩).elim⟩

-- C consists of attainable integral vectors (nonempty finite sums).
-- Eliminate one coordinate by pairing vectors of opposite signs.
set_option maxHeartbeats 1500000 in
lemma separate {E : Type} (C : Set (E → ℤ))
    (mix : ∀ x ∈ C, ∀ y ∈ C, ∀ m n : ℕ, 0 < m → 0 < n →
      (fun i => (m : ℤ)*x i + (n : ℤ)*y i) ∈ C)
    (s : Finset E) (avoid : ∀ x ∈ C, ¬∀ i ∈ s, x i = 0)
    (A : Finset (E → ℤ)) (ha : ∀ x ∈ A, x ∈ C) :
    ∃ w : E → ℚ, ∀ x ∈ A, 0 < ∑ i ∈ s, w i * x i := by
  classical
  induction s using Finset.induction_on generalizing C A with
  | empty =>
    exact ⟨0, fun x hx => (avoid x (ha x hx) (by simp)).elim⟩
  | @insert e s he ih =>
    let Z := {x ∈ A | x e = 0}
    let P := {x ∈ A | 0 < x e}
    let N := {x ∈ A | x e < 0}
    let pair (x y : E → ℤ) := fun i => -(y e)*x i + x e*y i
    let B := Z ∪ (P ×ˢ N).image (fun z => pair z.1 z.2)
    let D := {x ∈ C | x e = 0}
    have dm : ∀ x ∈ D, ∀ y ∈ D, ∀ m n : ℕ, 0 < m → 0 < n →
        (fun i => (m : ℤ)*x i + (n : ℤ)*y i) ∈ D := by
      intro x hx y hy m n hm hn
      exact ⟨mix x hx.1 y hy.1 m n hm hn,by simp [hx.2,hy.2]⟩
    have da : ∀ x ∈ D, ¬∀ i ∈ s, x i = 0 := by
      intro x hx hz
      exact avoid x hx.1 (by simpa using And.intro hx.2 hz)
    have db : ∀ x ∈ B, x ∈ D := by
      intro x hx
      rcases mem_union.mp hx with hz | hp
      · exact ⟨ha x (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
      obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hp
      obtain ⟨hu,hv⟩ := mem_product.mp huv
      obtain ⟨au,pu⟩ := mem_filter.mp hu
      obtain ⟨av,nv⟩ := mem_filter.mp hv
      change 0 < u e at pu
      change v e < 0 at nv
      have hh := mix u (ha u au) v (ha v av) (-v e).toNat (u e).toNat (by omega) (by omega)
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -v e), Int.toNat_of_nonneg pu.le] at hh
      exact ⟨hh,by dsimp [pair]; ring⟩
    obtain ⟨w,hw⟩ := ih D dm da B db
    let c (x : E → ℤ) := ∑ i ∈ s, w i * x i
    let q (x : E → ℤ) := -c x / x e
    have ord : ∀ x ∈ P, ∀ y ∈ N, q x < q y := by
      intro x px y ny
      have h := hw (pair x y) (mem_union_right _ (mem_image.mpr
        ⟨(x,y),mem_product.mpr ⟨px,ny⟩,rfl⟩))
      have hpos : (0 : ℚ) < x e := by exact_mod_cast (mem_filter.mp px).2
      have hneg : (y e : ℚ) < 0 := by exact_mod_cast (mem_filter.mp ny).2
      have hlin : 0 < -(y e : ℚ)*c x + (x e : ℚ)*c y := by
        unfold c
        rw [mul_sum,mul_sum,← sum_add_distrib]
        convert h using 1
        apply sum_congr rfl
        intro i _
        dsimp [pair]
        push_cast
        ring
      unfold q
      rw [div_lt_iff₀ hpos, mul_comm, ← mul_div_assoc, lt_div_iff_of_neg hneg]
      linarith
    obtain ⟨t,lo,up⟩ := between P N q ord
    refine ⟨Function.update w e t, fun x hx => ?_⟩
    rw [sum_insert he, Function.update_self]
    have eq : ∑ i ∈ s, Function.update w e t i * (x i : ℚ) = c x := by
      apply sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (show i ≠ e from fun h => he (h ▸ hi))]
    rw [eq]
    rcases lt_trichotomy (x e) 0 with hn | hz | hp
    · have h := (lt_div_iff_of_neg (by exact_mod_cast hn : (x e : ℚ) < 0)).mp
        (up x (mem_filter.mpr ⟨hx,hn⟩))
      linarith
    · rw [hz,Int.cast_zero,mul_zero,zero_add]
      exact hw x (mem_union_left _ (mem_filter.mpr ⟨hx,hz⟩))
    · have h := (div_lt_iff₀ (by exact_mod_cast hp : (0 : ℚ) < x e)).mp
        (lo x (mem_filter.mpr ⟨hx,hp⟩))
      linarith

lemma balance {E T : Type} [Fintype E] (v : T → E → ℤ)
    (fin : (Set.range v).Finite)
    (cheap : ∀ w : E → ℚ, ∃ t, ∑ e, w e * (v t e : ℚ) ≤ 0) :
    ∃ (r : ℕ) (_ : 0 < r) (p : Fin r → T), ∀ e, ∑ i, v (p i) e = 0 := by
  classical
  let C : Set (E → ℤ) := {x | ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (p : I → T),
    ∀ e, x e = ∑ i, v (p i) e}
  have mix : ∀ x ∈ C, ∀ y ∈ C, ∀ m n : ℕ, 0 < m → 0 < n →
      (fun i => (m : ℤ)*x i + (n : ℤ)*y i) ∈ C := by
    rintro x ⟨I,fi,ni,p,hp⟩ y ⟨J,fj,nj,q,hq⟩ m n hm hn
    let K := (Fin m × I) ⊕ (Fin n × J)
    refine ⟨K,inferInstance,⟨Sum.inl (⟨0,hm⟩,ni.some)⟩,
      Sum.elim (fun a => p a.2) (fun b => q b.2),fun e => ?_⟩
    simp [Fintype.sum_sum_type,Fintype.sum_prod_type,hp,hq,K]
  have z : ∃ x ∈ C, ∀ e ∈ (univ : Finset E), x e = 0 := by
    by_contra hn
    have ha : ∀ x ∈ fin.toFinset, x ∈ C := by
      intro x hx
      obtain ⟨t,rfl⟩ := fin.mem_toFinset.mp hx
      exact ⟨Unit,inferInstance,inferInstance,fun _ => t,by simp⟩
    obtain ⟨w,hw⟩ := separate C mix univ (fun x hx he => hn ⟨x,hx,he⟩) _ ha
    obtain ⟨t,ht⟩ := cheap w
    exact (hw (v t) (fin.mem_toFinset.mpr ⟨t,rfl⟩)).not_ge ht
  obtain ⟨x,⟨I,fi,ni,p,hp⟩,hx⟩ := z
  let g := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,Fintype.card_pos,p ∘ g,fun e => ?_⟩
  exact (Equiv.sum_comp g (fun i => v (p i) e)).trans ((hp e).symm.trans (hx e (mem_univ _)))

-- Existence alone, with no fairness requirement.
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

-- A positive-cost path admits a strict improvement under zero-sum prices.
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet],
    G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
    ¬ (∀ e ∈ G.edgeSet, ∀ d ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = d) →
    ∀ w : G.edgeSet → ℚ, (∑ e, w e) = 0 →
    ∀ (a b : V) (p : G.Walk a b), p.IsHamiltonian →
    0 < (∑ e, if e.val ∈ p.edges then w e else 0) →
    ∃ (c d : V) (q : G.Walk c d), q.IsHamiltonian ∧
      (∑ e, if e.val ∈ q.edges then w e else 0) <
      (∑ e, if e.val ∈ p.edges then w e else 0)

set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → OMA.R_gillibert_fair_traversal_R1.H2 := by
  classical
  intro path improve V _ _ G hc ht hn hex
  have ex := path G hc ht hn
  have na := fun h => hex ⟨h,ex⟩
  obtain ⟨a,b,p,hp⟩ := ex
  have someEdge {x y : V} (q : G.Walk x y) (hq : q.IsHamiltonian) :
      ∃ e : G.edgeSet, e.val ∈ q.edges := by
    have hl : 0 < q.edges.length := by rw [q.length_edges,hq.length_eq]; omega
    obtain ⟨e,he⟩ := List.length_pos_iff_exists_mem.mp hl
    exact ⟨⟨e,q.edges_subset_edgeSet he⟩,he⟩
  obtain ⟨d,_⟩ := someEdge p hp
  let T := Σ x y : V, {q : G.Walk x y // q.IsHamiltonian}
  let edges (t : T) := t.2.2.val.edges
  let hit (t : T) (e : G.edgeSet) : ℤ := if e.val ∈ edges t then 1 else 0
  let v (t : T) (e : G.edgeSet) : ℤ := hit t e - hit t d
  have fin : (Set.range v).Finite := by
    let f (s : Finset (Sym2 V)) (e : G.edgeSet) : ℤ :=
      (if e.val ∈ s then 1 else 0) - (if d.val ∈ s then 1 else 0)
    apply (Set.finite_range f).subset
    rintro _ ⟨t,rfl⟩
    exact ⟨(edges t).toFinset,by funext e; simp [f,v,hit]⟩
  have cheap (w : G.edgeSet → ℚ) : ∃ t, ∑ e, w e * (v t e : ℚ) ≤ 0 := by
    let u (e : G.edgeSet) := w e - if d = e then ∑ j, w j else 0
    have hu : ∑ e, u e = 0 := by simp [u,sum_sub_distrib]
    let cost (z : G.edgeSet → ℤ) := ∑ e, w e * (z e : ℚ)
    have price (t : T) : cost (v t) = ∑ e, if e.val ∈ edges t then u e else 0 := by
      have step : (∑ e, if e.val ∈ edges t then u e else 0) =
          ∑ e, u e * (hit t e : ℚ) := by
        apply sum_congr rfl
        intro e _
        by_cases h : e.val ∈ edges t <;> simp [hit,h]
      rw [step]
      simp only [cost,v,u,Int.cast_sub,mul_sub,sub_mul,sum_sub_distrib,← sum_mul,ite_mul,
        zero_mul,sum_ite_eq,mem_univ,if_true]
    have ne : fin.toFinset.Nonempty :=
      ⟨_,fin.mem_toFinset.mpr ⟨⟨a,b,p,hp⟩,rfl⟩⟩
    obtain ⟨z,hz,hmin⟩ := fin.toFinset.exists_min_image cost ne
    obtain ⟨t,rfl⟩ := fin.mem_toFinset.mp hz
    refine ⟨t,le_of_not_gt fun h => ?_⟩
    change 0 < cost (v t) at h
    rw [price] at h
    obtain ⟨x,y,q,hq,lt⟩ := improve G hc ht hn na u hu t.1 t.2.1 t.2.2.val t.2.2.property h
    let r : T := ⟨x,y,q,hq⟩
    have low := hmin (v r) (fin.mem_toFinset.mpr ⟨r,rfl⟩)
    rw [price,price] at low
    exact lt.not_ge low
  obtain ⟨r,hr,P,hP⟩ := balance v fin cheap
  let cnt (e : G.edgeSet) := #{i | e.val ∈ edges (P i)}
  have equal (e : G.edgeSet) : cnt e = cnt d := by
    have h := hP e
    simp only [v,sum_sub_distrib,hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
    exact_mod_cast sub_eq_zero.mp h
  have pos : 0 < cnt d := by
    let i : Fin r := ⟨0,hr⟩
    obtain ⟨e,he⟩ := someEdge (P i).2.2.val (P i).2.2.property
    rw [← equal e]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  exact ⟨r,cnt d,hr,pos,fun i => (P i).1,fun i => (P i).2.1,
    fun i => (P i).2.2.val,fun i => (P i).2.2.property,fun e he => equal ⟨e,he⟩⟩

end OMA.R_gillibert_fair_traversal_R1_H2_R3
