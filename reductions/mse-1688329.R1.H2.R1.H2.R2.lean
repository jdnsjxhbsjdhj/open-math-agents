import OMAReductions.R_mse_1688329_R1_H2_R1

-- Credit: @kumagi
/-!
Identify two vertices, including nonadjacent ones, in a smallest counterexample.
A cycle through the identified vertex lifts either to a cycle or to a path
between the two vertices of the same length. A common cubic neighbour is
the local obstruction to retaining minimum degree three.
Inspired by Ducoffe and Dumitru, Lemma 2.1 (the edge contraction case),
https://arxiv.org/abs/2609.28594 .
-/

namespace OMA.R_mse_1688329_R1_H2_R1_H2_R2
open OMA.S_mse_1688329 SimpleGraph Finset

/-- Cubic graphs with the pair constraint and unique common neighbours. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) →
    (∀ a b, a ≠ b → ∀ s t, G.Adj a s → G.Adj b s → G.Adj a t → G.Adj b t → s = t) →
    (∀ a b, a ≠ b → (∃ u, G.Adj a u ∧ G.Adj b u ∧ G.degree u = 3) ∨
      ∃ (p : G.Walk a b) (k : ℕ), p.IsPath ∧ p.length = 2^k ∧ 4 ≤ p.length) →
    HasPowerOfTwoCycle G

/-- The mixed case. High-degree vertices form an independent set.
A pair sharing a high-degree neighbour still needs a long dyadic path. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → (∃ v, 4 ≤ G.degree v) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a b, a ≠ b → ∀ s t, G.Adj a s → G.Adj b s → G.Adj a t → G.Adj b t → s = t) →
    (∀ a b, a ≠ b → (∃ u, G.Adj a u ∧ G.Adj b u ∧ G.degree u = 3) ∨
      ∃ (p : G.Walk a b) (k : ℕ), p.IsPath ∧ p.length = 2^k ∧ 4 ≤ p.length) →
    HasPowerOfTwoCycle G

section Lifting
variable {V W : Type} {G : SimpleGraph V} {f : V → W} {c : W}

/-- Lift a path whose only possible visit to the exceptional fibre is at the end. -/
theorem lift_path (onto : Function.Surjective f)
    (single : ∀ x y, f x = f y → f x ≠ c → x = y)
    {i j : W} (p : (G.map f).Walk i j) (hp : p.IsPath)
    (avoid : ∀ w ∈ p.support, w = c → w = j) :
    ∃ u v, f u = i ∧ f v = j ∧ ∃ q : G.Walk u v,
      q.length = p.length ∧ q.support.map f = p.support := by
  induction p with
  | @nil w =>
    obtain ⟨u,rfl⟩ := onto w
    exact ⟨u,u,rfl,rfl,.nil,rfl,rfl⟩
  | @cons i k j h p ih =>
    obtain ⟨_,u,v,e,fu,fv⟩ := (map_adj' _ _ _ _).mp h
    cases p with
    | nil => exact ⟨u,v,fu,fv,.cons e .nil,rfl,by simp [fu,fv]⟩
    | @cons k l j g r =>
      have path := (Walk.cons_isPath_iff _ _).mp hp
      have av : ∀ w ∈ (r.cons g).support, w = c → w = j :=
        fun w hw => avoid w (by simp only [Walk.support_cons]; exact List.mem_cons_of_mem _ hw)
      obtain ⟨v',z,fv',fz,q,le,s⟩ := ih path.1 av
      have kn : k ≠ j := fun eq =>
        ((Walk.cons_isPath_iff _ _).mp path.1).2 (eq.symm ▸ r.end_mem_support)
      have vc : f v ≠ c := by
        rw [fv]
        exact fun hc => kn (av k (r.cons g).start_mem_support hc)
      have eq := single v v' (fv.trans fv'.symm) vc
      subst v'
      exact ⟨u,z,fu,fz,.cons e q,by simp only [Walk.length_cons,le],
        by simp only [Walk.support_cons,List.map_cons,s,fu]⟩

theorem lift_based (onto : Function.Surjective f)
    (single : ∀ x y, f x = f y → f x ≠ c → x = y)
    {i : W} (p : (G.map f).Walk i i) (hp : p.IsCycle)
    (avoid : ∀ w ∈ p.support, w = c → w = i) (k : ℕ) (len : p.length = 2^k) :
    HasPowerOfTwoCycle G ∨ ∃ u v, u ≠ v ∧ f u = f v ∧
      ∃ q : G.Walk u v, q.IsPath ∧ q.length = 2^k ∧ 3 ≤ q.length := by
  have three := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
  cases p with
  | nil => simp at three
  | @cons i j _ h p =>
    obtain ⟨_,u,v,e,fu,fv⟩ := (map_adj' _ _ _ _).mp h
    have path := ((Walk.cons_isCycle_iff _ _).mp hp).1
    have av : ∀ w ∈ p.support, w = c → w = i :=
      fun w hw => avoid w (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hw)
    obtain ⟨v',z,fv',fz,q,le,s⟩ := lift_path onto single p path av
    have vc : f v ≠ c := by
      rw [fv]
      exact fun hc => h.ne.symm (av j p.start_mem_support hc)
    have eq := single v v' (fv.trans fv'.symm) vc
    subst v'
    have nd : (q.support.map f).Nodup := s.symm ▸ path.support_nodup
    have pq := Walk.IsPath.mk' (nd.of_map f)
    have L : (q.cons e).length = (p.cons h).length := by simp only [Walk.length_cons,le]
    have same := fu.trans fz.symm
    by_cases uz : u = z
    · subst z
      left
      refine ⟨u,q.cons e,k,Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨?_,by omega⟩,L.trans len⟩
      simpa using pq
    · right
      have nu : u ∉ q.support := fun hu =>
        uz ((List.nodup_map_iff_inj_on pq.support_nodup).mp nd u hu z q.end_mem_support same)
      exact ⟨u,z,uz,same,q.cons e,pq.cons nu,L.trans len,by omega⟩

theorem lift_cycle [DecidableEq W] (onto : Function.Surjective f)
    (single : ∀ x y, f x = f y → f x ≠ c → x = y)
    (cyc : HasPowerOfTwoCycle (G.map f)) :
    HasPowerOfTwoCycle G ∨ ∃ u v, u ≠ v ∧ f u = f v ∧
      ∃ (q : G.Walk u v) (k : ℕ), q.IsPath ∧ q.length = 2^k ∧ 3 ≤ q.length := by
  obtain ⟨i,p,k,hp,len⟩ := cyc
  suffices HasPowerOfTwoCycle G ∨ ∃ u v, u ≠ v ∧ f u = f v ∧
      ∃ q : G.Walk u v, q.IsPath ∧ q.length = 2^k ∧ 3 ≤ q.length by
    rcases this with h|⟨u,v,ne,eq,q,hq⟩
    · exact .inl h
    · exact .inr ⟨u,v,ne,eq,q,k,hq⟩
  by_cases hc : c ∈ p.support
  · exact lift_based onto single (p.rotate c hc) (hp.rotate hc) (fun _ _ e => e)
      k (by simpa using len)
  · exact lift_based onto single p hp (fun w hw e => False.elim (hc (e ▸ hw))) k len
end Lifting

section Degrees
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} {f : V → W} {c : W}

theorem unique_common {V : Type} {G : SimpleGraph V} {a b : V} (bad : ¬ HasPowerOfTwoCycle G) (ne : a ≠ b)
    {s t : V} (as' : G.Adj a s) (bs : G.Adj b s) (at' : G.Adj a t) (bt : G.Adj b t) :
    s = t := by
  by_contra st
  let p : G.Walk a a := .cons as' (.cons bs.symm (.cons bt (.cons at'.symm .nil)))
  refine bad ⟨a,p,2,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,by change 3 ≤ 4; decide⟩,rfl⟩
  simp [p,Walk.isPath_def,as'.ne.symm,bs.ne.symm,bt.ne,at'.ne.symm,st,ne.symm]

theorem erased_lower (deg : ∀ u, 3 ≤ G.degree u) (u v : V) :
    2 ≤ ((G.neighborFinset u).erase v).card := by
  have le := deg u
  by_cases h : v ∈ G.neighborFinset u
  · rw [card_erase_of_mem h,card_neighborFinset_eq_degree]; omega
  · rw [erase_eq_of_notMem h,card_neighborFinset_eq_degree]; omega

theorem degree_after [DecidableRel (G.map f).Adj]
    (deg : ∀ u, 3 ≤ G.degree u) (bad : ¬ HasPowerOfTwoCycle G)
    (ne : a ≠ b) (high : ∀ u, G.Adj a u → G.Adj b u → 4 ≤ G.degree u)
    (onto : Function.Surjective f) (fib : ∀ x, f x = c ↔ x = a ∨ x = b)
    (single : ∀ x y, f x = f y → f x ≠ c → x = y)
    (i : W) : 3 ≤ (G.map f).degree i := by
  rw [← card_neighborFinset_eq_degree]
  have inj (S : Finset V) (miss : a ∉ S ∨ b ∉ S) : Set.InjOn f ↑S := by
    intro x hx y hy e
    change x ∈ S at hx
    change y ∈ S at hy
    by_cases xc : f x = c
    · have yc := (fib y).mp (e.symm.trans xc)
      have xx := (fib x).mp xc
      grind
    exact single x y e xc
  by_cases ic : i = c
  · subst i
    let A := (G.neighborFinset a).erase b
    let B := (G.neighborFinset b).erase a
    have small : (A ∩ B).card ≤ 1 := by
      apply card_le_one.mpr
      intro s hs t ht
      simp only [A,B,mem_inter,mem_erase,mem_neighborFinset] at hs ht
      exact unique_common bad ne hs.1.2 hs.2.2 ht.1.2 ht.2.2
    have large : 3 ≤ (A ∪ B).card := by
      have ha : 2 ≤ A.card := erased_lower deg a b
      have hb : 2 ≤ B.card := erased_lower deg b a
      have := card_union_add_card_inter A B
      omega
    have avoid (x : V) (hx : x ∈ A ∪ B) : f x ≠ c := by
      simp only [A,B,mem_union,mem_erase,mem_neighborFinset] at hx
      rw [Ne,fib]
      rcases hx with ⟨h,g⟩|⟨h,g⟩
      · exact not_or.mpr ⟨g.ne.symm,h⟩
      · exact not_or.mpr ⟨h,g.ne.symm⟩
    refine large.trans (card_le_card_of_injOn f ?_ (inj _ (.inl (fun h =>
      avoid a h ((fib a).mpr (.inl rfl))))))
    intro x hx
    change f x ∈ (G.map f).neighborFinset c
    rw [mem_neighborFinset,map_adj']
    refine ⟨(avoid x hx).symm,?_⟩
    rcases mem_union.mp hx with h|h
    · exact ⟨a,x,(G.mem_neighborFinset _ _).mp (mem_erase.mp h).2,(fib a).mpr (.inl rfl),rfl⟩
    · exact ⟨b,x,(G.mem_neighborFinset _ _).mp (mem_erase.mp h).2,(fib b).mpr (.inr rfl),rfl⟩
  · obtain ⟨v,rfl⟩ := onto i
    let S := G.neighborFinset v
    have maps : Set.MapsTo f ↑S ↑((G.map f).neighborFinset (f v)) := by
      intro x hx
      have adj := (G.mem_neighborFinset v x).mp hx
      exact ((G.map f).mem_neighborFinset _ _).mpr
        (map_adj_apply' adj (fun h => adj.ne (single _ _ h ic)))
    by_cases miss : a ∉ S ∨ b ∉ S
    · have d : 3 ≤ S.card := by simpa [S] using deg v
      exact d.trans (card_le_card_of_injOn f maps (inj _ miss))
    push Not at miss
    have hv := high v ((G.mem_neighborFinset _ _).mp miss.1).symm
      ((G.mem_neighborFinset _ _).mp miss.2).symm
    have d : 3 ≤ (S.erase a).card := by
      rw [card_erase_of_mem miss.1]
      unfold S
      rw [card_neighborFinset_eq_degree]
      omega
    exact d.trans (card_le_card_of_injOn f (fun _ h => maps (mem_erase.mp h).2)
      (inj _ (.inl (notMem_erase _ _))))
end Degrees

/-- Both edges and nonedges can be identified. In the absence of an
exceptional cubic neighbour this forces a path of length at least four. -/
theorem force_pair {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (deg : ∀ u, 3 ≤ G.degree u)
    (bad : ¬ HasPowerOfTwoCycle G)
    (smaller : ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
      (H : SimpleGraph W) [DecidableRel H.Adj], Fintype.card W < Fintype.card V →
      (∀ w, 3 ≤ H.degree w) → HasPowerOfTwoCycle H)
    (a b : V) (ne : a ≠ b) :
    (∃ u, G.Adj a u ∧ G.Adj b u ∧ G.degree u = 3) ∨
    ∃ (p : G.Walk a b) (k : ℕ), p.IsPath ∧ p.length = 2^k ∧ 4 ≤ p.length := by
  classical
  by_cases low : ∃ u, G.Adj a u ∧ G.Adj b u ∧ G.degree u = 3
  · exact .inl low
  right
  have high (u) (h : G.Adj a u) (g : G.Adj b u) : 4 ≤ G.degree u := by
    have hn : G.degree u ≠ 3 := fun e => low ⟨u,h,g,e⟩
    have := deg u
    omega
  let W := {z : V // z ≠ b}
  let c : W := ⟨a,ne⟩
  let _ : Nonempty W := ⟨c⟩
  let f : V → W := fun x => if h : x = b then c else ⟨x,h⟩
  have onto : Function.Surjective f := by
    rintro ⟨w,hw⟩
    exact ⟨w,by simp [f,hw]⟩
  have fib (x) : f x = c ↔ x = a ∨ x = b := by
    by_cases h : x = b
    · simp [f,h]
    · simp [f,c,h]
      exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  have single : ∀ x y, f x = f y → f x ≠ c → x = y := by
    intro x y eq hn
    have xb : x ≠ b := fun h => hn ((fib x).mpr (.inr h))
    have yb : y ≠ b := fun h => hn (eq.trans ((fib y).mpr (.inr h)))
    simpa [f,xb,yb] using congrArg Subtype.val eq
  have size : Fintype.card W < Fintype.card V :=
    Fintype.card_subtype_lt (x:=b) (by simp)
  have cycle := smaller W (G.map f) size (degree_after deg bad ne high onto fib single)
  obtain ⟨u,v,uv,eq,p,k,hp,hk,h3⟩ := (lift_cycle onto single cycle).resolve_left bad
  have h4 : 4 ≤ p.length := by
    by_cases two : 2 ≤ k
    · rw [hk]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) two
    have : k ≤ 1 := by omega
    interval_cases k <;> norm_num at hk <;> omega
  have uc : f u = c := Classical.byContradiction fun h => uv (single u v eq h)
  have vc : f v = c := eq.symm.trans uc
  rcases (fib u).mp uc with rfl|rfl <;> rcases (fib v).mp vc with h|h
  · exact False.elim (uv h.symm)
  · subst v; exact ⟨p,k,hp,hk,h4⟩
  · subst v; exact ⟨p.reverse,k,hp.reverse,by simpa using hk,by simpa using h4⟩
  · exact False.elim (uv h.symm)

/-- Quantitative form for use in both cases. For n vertices and r cubic
vertices the n(n-1)-6r ordered pairs without a common cubic neighbour
all have dyadic paths of length at least four. Other pairs may too. -/
theorem count_pairs {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (uniq : ∀ a b, a ≠ b → ∀ s t, G.Adj a s → G.Adj b s → G.Adj a t → G.Adj b t → s = t)
    (pairs : ∀ a b, a ≠ b → (∃ u, G.Adj a u ∧ G.Adj b u ∧ G.degree u = 3) ∨
      ∃ (p : G.Walk a b) (k : ℕ), p.IsPath ∧ p.length = 2^k ∧ 4 ≤ p.length) :
    ∃ S : Finset (V × V),
      S.card + 6 * (univ.filter fun v => G.degree v = 3).card =
        Fintype.card V * (Fintype.card V - 1) ∧
      ∀ a b, (a,b) ∈ S →
        a ≠ b ∧ (¬ ∃ u, G.Adj a u ∧ G.Adj b u ∧ G.degree u = 3) ∧
        ∃ (p : G.Walk a b) (k : ℕ), p.IsPath ∧ p.length = 2^k ∧ 4 ≤ p.length := by
  let C := univ.filter fun v => G.degree v = 3
  let A := (univ : Finset V).offDiag
  let B := C.biUnion fun v => (G.neighborFinset v).offDiag
  have sub : B ⊆ A := by
    intro z hz
    obtain ⟨v,_,h⟩ := mem_biUnion.mp hz
    exact mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp h).2.2⟩
  have count : B.card = 6 * C.card := by
    unfold B
    rw [card_biUnion]
    · calc
        _ = ∑ _v ∈ C, (6 : ℕ) := by
          apply sum_congr rfl
          intro v hv
          rw [offDiag_card,card_neighborFinset_eq_degree,(mem_filter.mp hv).2]
        _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
    · intro u _ v _ ne
      apply Finset.disjoint_left.mpr
      rintro ⟨a,b⟩ hu hv
      simp only [mem_offDiag,mem_neighborFinset] at hu hv
      exact ne (uniq a b hu.2.2 u v hu.1.symm hu.2.1.symm hv.1.symm hv.2.1.symm)
  refine ⟨A \ B,?_,?_⟩
  · change (A \ B).card + 6 * C.card = _
    rw [← count,card_sdiff_add_card_eq_card sub]
    simp only [A,offDiag_card,card_univ,Nat.mul_sub_left_distrib,mul_one]
  · intro a b h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    have ne : a ≠ b := (mem_offDiag.mp ha).2.2
    have no : ¬ ∃ u, G.Adj a u ∧ G.Adj b u ∧ G.degree u = 3 := by
      rintro ⟨u,au,bu,du⟩
      exact hb (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,du⟩,mem_offDiag.mpr
        ⟨(G.mem_neighborFinset _ _).mpr au.symm,(G.mem_neighborFinset _ _).mpr bu.symm,ne⟩⟩)
    exact ⟨ne,no,(pairs a b ne).resolve_left no⟩

theorem retain_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ u, 3 ≤ G.degree u)
    {a b : V} (ha : 4 ≤ G.degree a) (hb : 4 ≤ G.degree b)
    [DecidableRel (G.deleteEdges {s(a,b)}).Adj] (v : V) :
    3 ≤ (G.deleteEdges {s(a,b)}).degree v := by
  rw [← card_neighborFinset_eq_degree]
  by_cases va : v = a ∨ v = b
  · let w := if v = a then b else a
    have hv : 4 ≤ G.degree v := by rcases va with rfl|rfl <;> assumption
    have size : 3 ≤ ((G.neighborFinset v).erase w).card := by
      by_cases h : w ∈ G.neighborFinset v
      · rw [card_erase_of_mem h,card_neighborFinset_eq_degree]; omega
      · rw [erase_eq_of_notMem h,card_neighborFinset_eq_degree]; omega
    refine size.trans (card_le_card ?_)
    intro x hx
    simp only [mem_erase,mem_neighborFinset,w] at hx
    simp only [mem_neighborFinset,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
    grind [Adj.ne]
  · have size : 3 ≤ (G.neighborFinset v).card := by simpa using deg v
    refine size.trans (card_le_card ?_)
    intro x hx
    simp only [mem_neighborFinset] at hx
    simp only [mem_neighborFinset,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
    grind

theorem all_graphs (h₁ : H1) (h₂ : H2) (n : ℕ) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n →
      (∀ v, 3 ≤ G.degree v) → HasPowerOfTwoCycle G := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ G inst size deg
    let P (K : SimpleGraph V) := ∃ _ : DecidableRel K.Adj, ∀ v, 3 ≤ K.degree v
    obtain ⟨K,le,minimal⟩ := exists_minimal_le_of_wellFoundedLT P G ⟨inst,deg⟩
    obtain ⟨dec,d⟩ := minimal.1
    let _ : DecidableRel K.Adj := dec
    suffices HasPowerOfTwoCycle K by
      obtain ⟨u,p,k,hp,hk⟩ := this
      let f := Hom.ofLE le
      exact ⟨f u,p.map f,k,hp.map (fun _ _ h => h),by rwa [Walk.length_map]⟩
    by_contra bad
    have unique (a b : V) (ab : a ≠ b) (s t : V) := unique_common bad ab (s:=s) (t:=t)
    have pairs := force_pair d bad (fun W _ _ _ H _ lt =>
      ih (Fintype.card W) (lt.trans_eq size) W H rfl)
    by_cases cubic : ∀ v, K.degree v = 3
    · exact bad (h₁ V K cubic unique pairs)
    push Not at cubic
    obtain ⟨v,hv⟩ := cubic
    have big : 4 ≤ K.degree v := by have := d v; omega
    refine bad (h₂ V K d ⟨v,big⟩ ?_ unique pairs)
    intro a b ab
    by_contra! high
    have ha : 4 ≤ K.degree a := by have := d a; omega
    have hb : 4 ≤ K.degree b := by have := d b; omega
    have hP : P (K.deleteEdges {s(a,b)}) := ⟨inferInstance,retain_degree K d ha hb⟩
    have back := minimal.2 hP (K.deleteEdges_le _)
    exact (deleteEdges_adj.mp (back ab)).2 (Set.mem_singleton _)

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R1.H2 := by
  intro h₁ h₂ V _ _ _ G _ deg _ _
  exact all_graphs h₁ h₂ _ V G rfl deg


end OMA.R_mse_1688329_R1_H2_R1_H2_R2
