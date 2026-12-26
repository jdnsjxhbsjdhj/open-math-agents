import OMAReductions.R_opg_high_connectivity_no_k_n_R1_H1_R1

-- Step opg-high-connectivity-no-k-n.R1.H1.R1.H1
-- Credit: @drdedge
/-! Minimise the number of ordinary vertices, keeping at most two adjacent connected
bags as exceptional vertices. Merging the bags forces a triangle. Each component
outside this triangle must meet all three corners by the same minimality. -/

namespace OMA.DiracBags
open SimpleGraph S_opg_high_connectivity_no_k_n
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def Hits (x : V) (A : Set V) := ∃ y ∈ A, G.Adj x y

def Join (A B : Set V) := ∃ x ∈ A, Hits G x B

lemma flip {A B : Set V} : Join G A B → Join G B A :=
  fun ⟨x,hx,y,hy,h⟩ => ⟨y,hy,x,hx,h.symm⟩

open Classical in
noncomputable def valAt (x : V) (A : Set V) : ℕ := if Hits G x A then 1 else 0

lemma val_le (x : V) (A : Set V) : valAt G x A ≤ 1 := by
  unfold valAt
  split <;> decide

lemma val_zero {x : V} {A : Set V} (h : ¬ Hits G x A) : valAt G x A = 0 := by
  simp [valAt,h]

noncomputable def countN (x : V) (S : Set V) := (G.neighborSet x ∩ S).ncard

lemma cut {S T : Set V} {c x : V}
    (h : ∀ y ∈ S, G.Adj x y → y = c ∨ y ∈ T) :
    countN G x S ≤ countN G x T + valAt G x {c} := by
  by_cases hx : G.Adj x c
  · have hv : Hits G x {c} := ⟨c,rfl,hx⟩
    simp only [valAt, if_pos hv, countN]
    apply le_trans _ (Set.ncard_insert_le c _)
    exact Set.ncard_le_ncard fun y hy => (h y hy.2 hy.1).imp id fun ht => ⟨hy.1,ht⟩
  · apply le_trans _ (Nat.le_add_right _ _)
    exact Set.ncard_le_ncard fun y hy =>
      ⟨hy.1,(h y hy.2 hy.1).resolve_left fun e => hx (e ▸ (show G.Adj x y from hy.1))⟩

structure Config (S A B : Set V) : Prop where
  alive : S.Nonempty
  sa : Disjoint S A
  sb : Disjoint S B
  ab : Disjoint A B
  ca : (G.induce A).Preconnected
  cb : (G.induce B).Preconnected
  link : A.Nonempty → B.Nonempty → Join G A B
  deg : ∀ x ∈ S, 3 ≤ countN G x S + valAt G x A + valAt G x B

lemma single (x : V) : (G.induce ({x} : Set V)).Connected :=
  R_opg_high_connectivity_no_k_n_R1.induce_singleton_connected G x

lemma rest {S A B : Set V} (d : Config G S A B) {c : V} (hc : c ∈ S) :
    (S \ {c}).Nonempty := by
  have := d.deg c hc
  have := val_le G c A
  have := val_le G c B
  obtain ⟨y,hy,hs⟩ := Set.nonempty_of_ncard_ne_zero (show countN G c S ≠ 0 by omega)
  exact ⟨y,hs,(G.ne_of_adj hy).symm⟩

lemma component {U : Set V} : U.Nonempty →
    ∃ T ⊆ U, (G.induce T).Connected ∧ ∀ x ∈ T, ∀ y ∈ U, G.Adj x y → y ∈ T := by
  rintro ⟨u,hu⟩
  let F : Set (Set V) := {T | T ⊆ U ∧ (G.induce T).Connected}
  obtain ⟨T,ht,hm⟩ := Set.exists_max_image F Set.ncard F.toFinite
    ⟨{u},Set.singleton_subset_iff.2 hu,single G u⟩
  refine ⟨T,ht.1,ht.2,fun x hx y hy hxy => ?_⟩
  by_contra hn
  exact (Set.ncard_lt_ncard (Set.ssubset_insert hn)).not_ge
    (hm _ ⟨Set.insert_subset hy ht.1,connected_induce_union (single G y).1 ht.2.1 rfl hx hxy.symm⟩)

def Least (S : Set V) := ∀ T A B, Config G T A B → ¬ T ⊂ S

lemma triangle {S A B : Set V} (d : Config G S A B) (m : Least G S) :
    ∃ c ∈ S, Hits G c A ∧ Hits G c B := by
  by_contra hn
  have promote (C : Set V) (hc : Disjoint S C) (cc : (G.induce C).Preconnected)
      (v : V) (hv : v ∈ S) (j : C.Nonempty → Hits G v C)
      (q : ∀ x ∈ S, valAt G x A + valAt G x B ≤ valAt G x C) : False := by
    refine m (S \ {v}) {v} C ⟨rest G d hv,Set.disjoint_sdiff_left,hc.mono_left Set.sdiff_subset,
      hc.mono_left (Set.singleton_subset_iff.2 hv),(single G v).1,cc,fun _ h => ⟨v,rfl,j h⟩,
      fun x hx => ?_⟩ ⟨Set.sdiff_subset,fun h => (h hv).2 rfl⟩
    have := d.deg x hx.1
    have := q x hx.1
    have := cut G (S := S) (T := S \ {v}) (c := v) (x := x)
      fun y hy _ => or_iff_not_imp_left.2 fun h => ⟨hy,h⟩
    omega
  by_cases h : ∃ v ∈ S, Hits G v (A ∪ B)
  · obtain ⟨v,hv,hj⟩ := h
    have cc : (G.induce (A ∪ B)).Preconnected := by
      rcases A.eq_empty_or_nonempty with e | ha
      · rw [e, Set.empty_union]; exact d.cb
      rcases B.eq_empty_or_nonempty with e | hb
      · rw [e, Set.union_empty]; exact d.ca
      obtain ⟨x,hx,y,hy,hxy⟩ := d.link ha hb
      exact (connected_induce_union d.ca d.cb hx hy hxy).1
    apply promote (A ∪ B) (Set.disjoint_union_right.2 ⟨d.sa,d.sb⟩) cc v hv (fun _ => hj)
    intro x hx
    have hh : Hits G x (A ∪ B) ↔ Hits G x A ∨ Hits G x B := by
      simp only [Hits, Set.mem_union]
      grind
    have no : ¬ (Hits G x A ∧ Hits G x B) := fun e => hn ⟨x,hx,e⟩
    simp only [valAt,hh]
    split_ifs <;> grind
  · obtain ⟨v,hv⟩ := d.alive
    apply promote ∅ (by simp) isEmptyElim v hv (by simp)
    intro x hx
    have ha : ¬ Hits G x A := fun ⟨y,hy,e⟩ => h ⟨x,hx,y,Or.inl hy,e⟩
    have hb : ¬ Hits G x B := fun ⟨y,hy,e⟩ => h ⟨x,hx,y,Or.inr hy,e⟩
    simp [val_zero G ha,val_zero G hb]

lemma finish {S A B : Set V} (d : Config G S A B) (m : Least G S) :
    IsMinor (⊤ : SimpleGraph (Fin 4)) G := by
  obtain ⟨c,hc,ha,hb⟩ := triangle G d m
  have na : A.Nonempty := ⟨_,ha.choose_spec.1⟩
  have nb : B.Nonempty := ⟨_,hb.choose_spec.1⟩
  have ca := d.sa.mono_left (Set.singleton_subset_iff.2 hc)
  have cb := d.sb.mono_left (Set.singleton_subset_iff.2 hc)
  have jca : Join G {c} A := ⟨c,rfl,ha⟩
  have jcb : Join G {c} B := ⟨c,rfl,hb⟩
  have sc := single G c
  obtain ⟨T,ht,ct,closed⟩ := component G (rest G d hc)
  have nt := Set.nonempty_coe_sort.1 ct.nonempty
  have ts := ht.trans Set.sdiff_subset
  have lt : T ⊂ S := ⟨ts,fun e => (ht (e hc)).2 rfl⟩
  have ta := d.sa.mono_left ts
  have tb := d.sb.mono_left ts
  have tc := Set.disjoint_sdiff_left.mono_left ht
  have lower (x : V) (hx : x ∈ T) :
      3 ≤ countN G x T + valAt G x {c} + valAt G x A + valAt G x B := by
    have := d.deg x (ts hx)
    have := cut G (S := S) (T := T) (c := c) (x := x)
      fun y hy e => or_iff_not_imp_left.2 fun n => closed x hx y ⟨hy,n⟩ e
    omega
  have jta : Join G T A := by
    by_contra hn
    refine m T {c} B ⟨nt,tc,tb,cb,sc.1,d.cb,fun _ _ => jcb,fun x hx => ?_⟩ lt
    have := lower x hx
    have := val_zero G fun h => hn ⟨x,hx,h⟩
    omega
  have jtb : Join G T B := by
    by_contra hn
    refine m T {c} A ⟨nt,tc,ta,ca,sc.1,d.ca,fun _ _ => jca,fun x hx => ?_⟩ lt
    have := lower x hx
    have := val_zero G fun h => hn ⟨x,hx,h⟩
    omega
  have jtc : Join G T {c} := by
    by_contra hn
    refine m T A B ⟨nt,ta,tb,d.ab,d.ca,d.cb,d.link,fun x hx => ?_⟩ lt
    have := lower x hx
    have := val_zero G fun h => hn ⟨x,hx,h⟩
    omega
  have := d.ab
  have := d.link na nb
  have := @Connected.mk _ _ d.ca na.coe_sort
  have := @Connected.mk _ _ d.cb nb.coe_sort
  refine ⟨![T,{c},A,B],?_,?_,?_,?_⟩ <;> intro i <;> (try intro j h; fin_cases j) <;> fin_cases i <;>
    first | assumption | cases h rfl | exact .symm ‹_› | exact flip G ‹_› | exact ⟨c,rfl⟩

end OMA.DiracBags

open OMA.DiracBags in
theorem OMA.solution : OMA.R_opg_high_connectivity_no_k_n_R1_H1_R1.H1 := by
  intro V _ G _ h
  obtain ⟨S,⟨A,B,d⟩,hm⟩ := Set.exists_min_image {S | ∃ A B, Config G S A B} Set.ncard
    (Set.toFinite _) (by
      refine ⟨Set.univ,∅,∅,Set.univ_nonempty,?_,?_,?_,isEmptyElim,isEmptyElim,?_,?_⟩ <;>
        simp [countN,valAt,Hits,h])
  exact finish G d fun T C D e lt => (Set.ncard_lt_ncard lt).not_ge (hm T ⟨C,D,e⟩)
