import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R2
/-! H1 development: uses the private-vertex and coverage proofs of @rpwr021 PR 358794.
Checks the sparse-side search via restart groups and bit-parallel type packets. -/
namespace E1182Root
open SimpleGraph Finset
open scoped Classical
lemma root_six (C:SimpleGraph (Fin 19)) (tri:C.CliqueFree 3)
    (deg: ∀ x,C.degree x ≤ 6)
    (no7: ∀ I:Finset (Fin 19),I.card=7 → ¬ C.IsIndepSet (I:Set (Fin 19)))
    (v:Fin 19) (hv:C.degree v=6) :
    ∃ A D:Finset (Fin 19),A.card=6 ∧ C.IsIndepSet (A:Set (Fin 19)) ∧ v ∉ A ∧
      (∀ a ∈ A,C.Adj v a) ∧ D.card=12 ∧
      (∀ b ∈ D,b ∉ A ∧ b ≠ v ∧ 1 ≤ (A.filter (C.Adj b)).card) ∧
      (∀ a ∈ A,(D.filter (C.Adj a)).card ≤ 5) ∧
      (∑ b ∈ D,(A.filter (C.Adj b)).card) ≤ 30 ∧
      (∑ b ∈ D,(A.filter (C.Adj b)).card) + 6 = ∑ a ∈ A,C.degree a:=by
  let A:=C.neighborFinset v
  let D:=(insert v A)ᶜ
  have memA (x):x ∈ A ↔ C.Adj v x:=C.mem_neighborFinset v x
  have hA:A.card=6:=(C.card_neighborFinset_eq_degree v).trans hv
  have hvA:v ∉ A:=C.notMem_neighborFinset_self v
  have ind:C.IsIndepSet (A:Set (Fin 19)):=fun x hx y hy ne e =>
    C.isIndepSet_neighborSet_of_triangleFree tri v ((memA x).mp hx) ((memA y).mp hy) ne e
  have memD (x):x ∈ D ↔ x ≠ v ∧ x ∉ A:=by
    simp only [D,mem_compl,mem_insert,not_or]
  have hD:D.card=12:=by
    rw [card_compl,card_insert_of_notMem hvA,hA,Fintype.card_fin]
  have pos (b) (hb:b ∈ D):1 ≤ (A.filter (C.Adj b)).card:=by
    by_contra! h
    have away (a) (ha:a ∈ A) (e:C.Adj b a):False:=by
      have:0 < (A.filter (C.Adj b)).card:=card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,e⟩⟩
      omega
    have hbA:=((memD b).mp hb).2
    apply no7 (insert b A) (by rw [card_insert_of_notMem hbA,hA])
    intro i hi j hj ne e
    rcases mem_insert.mp hi with rfl | hiA
    · rcases mem_insert.mp hj with rfl | hj
      · exact ne rfl
      · exact away _ hj e
    · rcases mem_insert.mp hj with rfl | hj
      · exact away _ hiA e.symm
      · exact ind hiA hj ne e
  have split (a) (ha:a ∈ A):(D.filter (C.Adj a)).card + 1=C.degree a:=by
    have hn:v ∉ D.filter (C.Adj a):=fun h=>((memD v).mp (mem_filter.mp h).1).1 rfl
    rw [← card_insert_of_notMem hn,← C.card_neighborFinset_eq_degree]
    congr 1
    ext x
    rw [mem_insert,mem_filter,memD,C.mem_neighborFinset a x]
    constructor
    · rintro (rfl | h)
      · exact ((memA a).mp ha).symm
      · exact h.2
    · intro e
      by_cases hx:x=v
      · exact Or.inl hx
      · exact Or.inr ⟨⟨hx,fun h=>ind ha h e.ne e⟩,e⟩
  have cap (a) (ha:a ∈ A):(D.filter (C.Adj a)).card ≤ 5:=by
    have:=split a ha
    have:=deg a
    omega
  have swap: ∑ b ∈ D,(A.filter (C.Adj b)).card = ∑ a ∈ A,(D.filter (C.Adj a)).card:=by
    simp_rw [card_filter]
    rw [sum_comm]
    simp_rw [C.adj_comm]
  have total:(∑ b ∈ D,(A.filter (C.Adj b)).card) + 6 = ∑ a ∈ A,C.degree a:=by
    rw [swap,← sum_congr rfl split,sum_add_distrib,sum_const,hA]
    rfl
  have bound: ∑ b ∈ D,(A.filter (C.Adj b)).card ≤ 30:=by
    rw [swap]
    refine (sum_le_sum cap).trans ?_
    rw [sum_const,hA]
    rfl
  exact ⟨A,D,hA,ind,hvA,fun a ha=>(memA a).mp ha,hD,
    fun b hb=>⟨((memD b).mp hb).2,((memD b).mp hb).1,pos b hb⟩,cap,bound,total⟩
end E1182Root
namespace E1182Low
open SimpleGraph Finset
open scoped Classical
noncomputable def count (C:SimpleGraph (Fin 19)) (A:Finset (Fin 19)) (k:ℕ):ℕ :=
  (Aᶜ.filter (fun b=>(A.filter (C.Adj b)).card=k)).card
end E1182Low
namespace E1182Private
open Finset SimpleGraph
open scoped Classical
def Absent (N:List (Fin 10 × Fin 10)) (i j:Fin 10):Prop :=
  (4 ≤ i.val ∧ 4 ≤ j.val) ∨ (i.val < 4 ∧ 4 ≤ j.val ∧ j.val ≠ i.val + 4) ∨
  (j.val < 4 ∧ 4 ≤ i.val ∧ i.val ≠ j.val + 4) ∨ (i,j) ∈ N ∨ (j,i) ∈ N
instance (N:List (Fin 10 × Fin 10)) (i j:Fin 10):Decidable (Absent N i j):=by
  unfold Absent; infer_instance
def cycleMap:Fin 10 → Fin 10 := ![0,4,1,2,6,3,7,5,8,9]
def clawMap:Fin 10 → Fin 10 := ![0,1,2,5,4,3,7,6,8,9]
set_option maxRecDepth 8192 in
lemma cycle_mask: ∀ i j:Fin 10,i < j →
    (618970019714747783169716278:ℕ).testBit (i.val * 10 + j.val)=false →
    Absent [(0,2),(1,3)] (cycleMap i) (cycleMap j):=by decide +kernel
set_option maxRecDepth 8192 in
lemma claw_mask: ∀ i j:Fin 10,i < j →
    (618970019714747783169716278:ℕ).testBit (i.val * 10 + j.val)=false →
    Absent [(1,3),(2,3)] (clawMap i) (clawMap j):=by decide +kernel
lemma place (C:SimpleGraph (Fin 19)) (A:Finset (Fin 19)) (ha:A.card=6)
    (indA:C.IsIndepSet (A:Set (Fin 19))) (b o:Fin 4 → Fin 19)
    (hb:Function.Injective b) (ho:Function.Injective o)
    (hbA: ∀ k,b k ∉ A) (hoA: ∀ k,o k ∈ A)
    (hp: ∀ k,∀ i ∈ A,C.Adj (b k) i → i=o k)
    (h:(¬ C.Adj (b 0) (b 2) ∧ ¬ C.Adj (b 1) (b 3)) ∨
      (¬ C.Adj (b 1) (b 3) ∧ ¬ C.Adj (b 2) (b 3))) :
    ∃ f:Fin 10 ↪ Fin 19,∀ i j,i < j →
      (618970019714747783169716278:ℕ).testBit (i.val * 10 + j.val)=false →
      ¬ C.Adj (f i) (f j):=by
  have hsub:univ.image o ⊆ A:=by
    intro x hx
    obtain ⟨k,-,rfl⟩:=mem_image.mp hx
    exact hoA k
  have hrest:(A \ univ.image o).card=2:=by
    rw [card_sdiff_of_subset hsub,card_image_of_injective _ ho,ha]; rfl
  obtain ⟨v,w,hvw,hrest⟩:=card_eq_two.mp hrest
  have hv:v ∈ A \ univ.image o:=by simp [hrest]
  have hw:w ∈ A \ univ.image o:=by simp [hrest]
  obtain ⟨hvA,hvo⟩:=mem_sdiff.mp hv
  obtain ⟨hwA,hwo⟩:=mem_sdiff.mp hw
  replace hvo: ∀ k,o k ≠ v:=fun k e=>hvo (e ▸ mem_image_of_mem o (mem_univ k))
  replace hwo: ∀ k,o k ≠ w:=fun k e=>hwo (e ▸ mem_image_of_mem o (mem_univ k))
  have hne: ∀ k,∀ x ∈ A,b k ≠ x:=fun k x hx e=>hbA k (e ▸ hx)
  let g:Fin 10 → Fin 19 := ![b 0,b 1,b 2,b 3,o 0,o 1,o 2,o 3,v,w]
  have nd:[b 0,b 1,b 2,b 3,o 0,o 1,o 2,o 3,v,w].Nodup:=by
    simp [hb.eq_iff,ho.eq_iff,hvo,hwo,hvw,hne _ _ (hoA _),hne _ _ hvA,hne _ _ hwA]
  have hg:Function.Injective g:=by
    have:=List.nodup_iff_injective_get.mp nd
    intro i j hij
    apply this
    revert hij
    fin_cases i <;> fin_cases j <;> exact id
  have gA: ∀ i:Fin 10,4 ≤ i.val → g i ∈ A:=by
    intro i hi
    fin_cases i <;> first | (exact absurd hi (by decide)) | exact hoA _ | exact hvA | exact hwA
  have cross: ∀ i j:Fin 10,i.val < 4 → 4 ≤ j.val → C.Adj (g i) (g j) →
      j.val=i.val + 4:=by
    intro i j hi hj hadj
    have key: ∀ k:Fin 10,k.val=i.val + 4 → g j=g k → j.val=i.val + 4 :=
      fun k hk e=>hg e ▸ hk
    have hjA:=gA j hj
    fin_cases i
    · exact key 4 rfl (hp 0 _ hjA hadj)
    · exact key 5 rfl (hp 1 _ hjA hadj)
    · exact key 6 rfl (hp 2 _ hjA hadj)
    · exact key 7 rfl (hp 3 _ hjA hadj)
    all_goals exact absurd hi (by decide)
  have absent: ∀ N:List (Fin 10 × Fin 10),(∀ e ∈ N,¬ C.Adj (g e.1) (g e.2)) →
      ∀ i j,Absent N i j → ¬ C.Adj (g i) (g j):=by
    rintro N hN i j (⟨hi,hj⟩ | ⟨hi,hj,hij⟩ | ⟨hj,hi,hij⟩ | hm | hm) hadj
    · exact indA (gA i hi) (gA j hj) hadj.ne hadj
    · exact hij (cross i j hi hj hadj)
    · exact hij (cross j i hj hi hadj.symm)
    · exact hN _ hm hadj
    · exact hN _ hm hadj.symm
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · refine ⟨⟨g ∘ cycleMap,hg.comp (by decide)⟩,fun i j hij hbit => ?_⟩
    refine absent [(0,2),(1,3)] ?_ _ _ (cycle_mask i j hij hbit)
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact h1
    · exact h2
  · refine ⟨⟨g ∘ clawMap,hg.comp (by decide)⟩,fun i j hij hbit => ?_⟩
    refine absent [(1,3),(2,3)] ?_ _ _ (claw_mask i j hij hbit)
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact h1
    · exact h2
lemma triple (C:SimpleGraph (Fin 19)) (tri:C.CliqueFree 3) (x y z:Fin 19) :
    ¬ C.Adj x y ∨ ¬ C.Adj x z ∨ ¬ C.Adj y z:=by
  by_contra! h
  exact tri {x,y,z} (is3Clique_triple_iff.mpr h)
lemma four_cycle_or_claw (C:SimpleGraph (Fin 19)) (tri:C.CliqueFree 3)
    (b:Fin 4 → Fin 19) : ∃ s:Fin 4 → Fin 4,Function.Injective s ∧
      ((¬ C.Adj (b (s 0)) (b (s 2)) ∧ ¬ C.Adj (b (s 1)) (b (s 3))) ∨
       (¬ C.Adj (b (s 1)) (b (s 3)) ∧ ¬ C.Adj (b (s 2)) (b (s 3)))):=by
  have aux: ∀ x y z w:Fin 4,Function.Injective ![x,z,y,w] →
      Function.Injective ![w,y,z,x] → Function.Injective ![z,y,w,x] →
      ¬ C.Adj (b x) (b y) → ∃ s:Fin 4 → Fin 4,Function.Injective s ∧
      ((¬ C.Adj (b (s 0)) (b (s 2)) ∧ ¬ C.Adj (b (s 1)) (b (s 3))) ∨
       (¬ C.Adj (b (s 1)) (b (s 3)) ∧ ¬ C.Adj (b (s 2)) (b (s 3)))):=by
    intro x y z w i1 i2 i3 hxy
    have hyx: ¬ C.Adj (b y) (b x):=fun h=>hxy h.symm
    rcases triple C tri (b x) (b z) (b w) with h | h | h
    · exact ⟨_,i2,Or.inr ⟨hyx,fun e=>h e.symm⟩⟩
    · exact ⟨_,i3,Or.inr ⟨hyx,fun e=>h e.symm⟩⟩
    · exact ⟨_,i1,Or.inl ⟨hxy,h⟩⟩
  rcases triple C tri (b 0) (b 1) (b 2) with h | h | h
  · exact aux 0 1 2 3 (by decide) (by decide) (by decide) h
  · exact aux 0 2 1 3 (by decide) (by decide) (by decide) h
  · exact aux 1 2 0 3 (by decide) (by decide) (by decide) h
lemma owner_ne (C:SimpleGraph (Fin 19)) (A:Finset (Fin 19)) (ha:A.card=6)
    (tri:C.CliqueFree 3)
    (no7: ∀ I:Finset (Fin 19),I.card=7 → ¬ C.IsIndepSet (I:Set (Fin 19)))
    (indA:C.IsIndepSet (A:Set (Fin 19))) (x y a:Fin 19) (hxy:x ≠ y)
    (hx:x ∉ A) (hy:y ∉ A) (haA:a ∈ A) (hxa:C.Adj x a) (hya:C.Adj y a)
    (px: ∀ i ∈ A,C.Adj x i → i=a) (py: ∀ i ∈ A,C.Adj y i → i=a):False:=by
  have nxy: ¬ C.Adj x y:=fun h=>tri {x,y,a} (is3Clique_triple_iff.mpr ⟨h,hxa,hya⟩)
  refine no7 (insert x (insert y (A.erase a))) ?_ ?_
  · rw [card_insert_of_notMem (by simp [hxy,hx]),card_insert_of_notMem (by simp [hy]),
      card_erase_of_mem haA,ha]
  · have nx: ∀ i ∈ A.erase a,¬ C.Adj x i:=fun i hi h =>
      (mem_erase.mp hi).1 (px i (mem_erase.mp hi).2 h)
    have ny: ∀ i ∈ A.erase a,¬ C.Adj y i:=fun i hi h =>
      (mem_erase.mp hi).1 (py i (mem_erase.mp hi).2 h)
    intro i hi j hj hij hadj
    rw [mem_coe,mem_insert,mem_insert] at hi hj
    rcases hi with rfl | rfl | hi <;> rcases hj with rfl | rfl | hj
    · exact hij rfl
    · exact nxy hadj
    · exact nx j hj hadj
    · exact nxy hadj.symm
    · exact hij rfl
    · exact ny j hj hadj
    · exact nx i hi hadj.symm
    · exact ny i hi hadj.symm
    · exact indA (mem_of_mem_erase hi) (mem_of_mem_erase hj) hij hadj
lemma four_private (C:SimpleGraph (Fin 19)) (A:Finset (Fin 19)) (ha:A.card=6)
    (tri:C.CliqueFree 3)
    (no7: ∀ I:Finset (Fin 19),I.card=7 → ¬ C.IsIndepSet (I:Set (Fin 19)))
    (indA:C.IsIndepSet (A:Set (Fin 19)))
    (many:4 ≤ (Aᶜ.filter (fun b=>(A.filter (C.Adj b)).card=1)).card) :
    ∃ f:Fin 10 ↪ Fin 19,∀ i j,i < j →
      (618970019714747783169716278:ℕ).testBit (i.val * 10 + j.val)=false →
      ¬ C.Adj (f i) (f j):=by
  obtain ⟨B,hBs,hB⟩:=exists_subset_card_eq many
  let b:Fin 4 → Fin 19:=B.orderEmbOfFin hB
  have hb:Function.Injective b:=(B.orderEmbOfFin hB).injective
  have hbm: ∀ k,b k ∉ A ∧ (A.filter (C.Adj (b k))).card=1:=by
    intro k
    simpa using hBs (B.orderEmbOfFin_mem hB k)
  choose o ho using fun k=>card_eq_one.mp (hbm k).2
  have hoA: ∀ k,o k ∈ A ∧ C.Adj (b k) (o k):=fun k =>
    mem_filter.mp (by rw [ho k]; exact mem_singleton_self _)
  have hp: ∀ k,∀ i ∈ A,C.Adj (b k) i → i=o k:=fun k i hi h =>
    mem_singleton.mp (ho k ▸ mem_filter.mpr ⟨hi,h⟩)
  have hoi:Function.Injective o:=by
    intro k l hkl
    by_contra hne
    exact owner_ne C A ha tri no7 indA (b k) (b l) (o k) (hb.ne hne) (hbm k).1 (hbm l).1
      (hoA k).1 (hoA k).2 (hkl ▸ (hoA l).2) (hp k) (hkl ▸ hp l)
  obtain ⟨s,hs,h⟩:=four_cycle_or_claw C tri b
  exact place C A ha indA (b ∘ s) (o ∘ s) (hb.comp hs) (hoi.comp hs)
    (fun k=>(hbm _).1) (fun k=>(hoA _).1) (fun k=>hp _) h
end E1182Private
namespace E1182Low
open SimpleGraph Finset
open scoped Classical
lemma from_counts (C:SimpleGraph (Fin 19)) (tri:C.CliqueFree 3)
    (A:Finset (Fin 19)) (ha:A.card=6) (ind:C.IsIndepSet (A:Set (Fin 19)))
    (enough:10 ≤ 2 * count C A 1 + count C A 2)
    (extra:count C A 1=0 → 11 ≤ count C A 2 + count C A 3)
    (no7: ∀ I:Finset (Fin 19),I.card=7 → ¬ C.IsIndepSet (I:Set (Fin 19)))
    (closeCore: ∀ A:Finset (Fin 19),A.card=6 → C.IsIndepSet (A:Set (Fin 19)) →
      ∀ p:ℕ,p ≤ 3 → ∀ P Q:Finset (Fin 19),P.card=p → Q.card=10 - 2 * p →
      (∀ b ∈ P,b ∉ A ∧ (A.filter (C.Adj b)).card=1) →
      (∀ b ∈ Q,b ∉ A ∧ (A.filter (C.Adj b)).card=2) →
      (p=0 → ∃ x,x ∉ A ∧ x ∉ Q ∧
        ((A.filter (C.Adj x)).card=2 ∨ (A.filter (C.Adj x)).card=3)) →
      ∃ f:Fin 10 ↪ Fin 19,∀ i j,i < j →
        (618970019714747783169716278:ℕ).testBit (i.val * 10 + j.val)=false →
        ¬ C.Adj (f i) (f j)) :
    ∃ f:Fin 10 ↪ Fin 19,∀ i j,i < j →
      (618970019714747783169716278:ℕ).testBit (i.val * 10 + j.val)=false →
      ¬ C.Adj (f i) (f j):=by
  by_cases many:4 ≤ count C A 1
  · exact E1182Private.four_private C A ha tri no7 ind many
  let D (k:ℕ):=Aᶜ.filter (fun b=>(A.filter (C.Adj b)).card=k)
  have mem (k:ℕ) (b) (h:b ∈ D k):b ∉ A ∧ (A.filter (C.Adj b)).card=k :=
    ⟨mem_compl.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hD (k:ℕ):(D k).card=count C A k:=rfl
  obtain ⟨Q,sub,hQ⟩:=exists_subset_card_eq
    (show 10 - 2 * count C A 1 ≤ (D 2).card by rw [hD]; omega)
  refine closeCore A ha ind (count C A 1) (by omega) (D 1) Q (hD 1) hQ (mem 1)
    (fun b hb=>mem 2 b (sub hb)) fun zero => ?_
  have disj:Disjoint (D 2) (D 3):=disjoint_left.mpr fun b h2 h3=>by
    have:=(mem 2 b h2).2
    have:=(mem 3 b h3).2
    omega
  have more:Q.card < (D 2 ∪ D 3).card:=by
    have:=extra zero
    rw [card_union_of_disjoint disj,hD,hD,hQ]
    omega
  obtain ⟨x,hx,hxQ⟩:=exists_mem_notMem_of_card_lt_card more
  rcases mem_union.mp hx with h | h
  · exact ⟨x,(mem 2 x h).1,hxQ,Or.inl (mem 2 x h).2⟩
  · exact ⟨x,(mem 3 x h).1,hxQ,Or.inr (mem 3 x h).2⟩
end E1182Low
namespace E1182Low
open SimpleGraph Finset
open scoped Classical
noncomputable def code (C:SimpleGraph (Fin 19)) (a:Fin 6 ↪ Fin 19) (b:Fin 19):ℕ :=
  ∑ i:Fin 6,if C.Adj (a i) b then 2 ^ i.val else 0
def singles:List ℕ:=[1,2,4,8,16,32]
def doubles:List ℕ:=[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]
def triples:List ℕ:=[7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56]
def domains (p:ℕ):List (List ℕ) :=
  List.replicate p singles ++ List.replicate (10 - 2 * p) doubles ++
    (if p=0 then [doubles ++ triples] else [])
private lemma mask_facts: ∀ g:Fin 6 → Bool,
    (∑ i:Fin 6,if g i=true then 2 ^ i.val else 0) < 64 ∧
    (∀ i:Fin 6,(∑ i:Fin 6,if g i=true then 2 ^ i.val else 0).testBit i.val=g i) ∧
    ((univ.filter fun i=>g i=true).card=1 →
      (∑ i:Fin 6,if g i=true then 2 ^ i.val else 0) ∈ singles) ∧
    ((univ.filter fun i=>g i=true).card=2 →
      (∑ i:Fin 6,if g i=true then 2 ^ i.val else 0) ∈ doubles) ∧
    ((univ.filter fun i=>g i=true).card=3 →
      (∑ i:Fin 6,if g i=true then 2 ^ i.val else 0) ∈ triples):=by
  decide +kernel
private lemma code_eq (C:SimpleGraph (Fin 19)) (a:Fin 6 ↪ Fin 19) (b:Fin 19) :
    code C a b = ∑ i:Fin 6,if decide (C.Adj (a i) b)=true then 2 ^ i.val else 0:=by
  simp only [code,decide_eq_true_eq]
lemma code_lt (C:SimpleGraph (Fin 19)) (a:Fin 6 ↪ Fin 19) (b:Fin 19) :
    code C a b < 64:=by
  rw [code_eq]
  exact (mask_facts fun i=>decide (C.Adj (a i) b)).1
lemma code_bit (C:SimpleGraph (Fin 19)) (a:Fin 6 ↪ Fin 19) (b:Fin 19) (i:Fin 6) :
    (code C a b).testBit i.val=true ↔ C.Adj (a i) b:=by
  rw [code_eq,(mask_facts fun i=>decide (C.Adj (a i) b)).2.1 i,decide_eq_true_eq]
lemma code_mem (C:SimpleGraph (Fin 19)) (A:Finset (Fin 19)) (a:Fin 6 ↪ Fin 19)
    (hA:univ.map a=A) (b:Fin 19) :
    ((A.filter (C.Adj b)).card=1 → code C a b ∈ singles) ∧
    ((A.filter (C.Adj b)).card=2 → code C a b ∈ doubles) ∧
    ((A.filter (C.Adj b)).card=3 → code C a b ∈ triples):=by
  have size:(A.filter (C.Adj b)).card =
      (univ.filter fun i=>decide (C.Adj (a i) b)=true).card:=by
    rw [← hA,filter_map,card_map]
    congr 1
    ext i
    simp [C.adj_comm b]
  rw [size,code_eq]
  exact (mask_facts fun i=>decide (C.Adj (a i) b)).2.2
private lemma forall₂_replicate {α β:Type*} (R:α → β → Prop) (d:β) :
    ∀ l:List α,(∀ x ∈ l,R x d) → List.Forall₂ R l (List.replicate l.length d)
  | [],_=>List.Forall₂.nil
  | x :: l,h=>List.Forall₂.cons (h x List.mem_cons_self)
      (forall₂_replicate R d l fun y hy=>h y (List.mem_cons_of_mem x hy))
private lemma forall₂_append {α β:Type*} {R:α → β → Prop} {l₁ l₂:List α}
    {m₁ m₂:List β} (h₁:List.Forall₂ R l₁ m₁) (h₂:List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂):=by
  induction h₁ with
  | nil=>exact h₂
  | cons h _ ih=>exact List.Forall₂.cons h ih
lemma encode (C:SimpleGraph (Fin 19)) (A:Finset (Fin 19)) (ha:A.card=6)
    (p:ℕ) (P Q:Finset (Fin 19)) (hP:P.card=p) (hQ:Q.card=10 - 2 * p)
    (one: ∀ b ∈ P,b ∉ A ∧ (A.filter (C.Adj b)).card=1)
    (two: ∀ b ∈ Q,b ∉ A ∧ (A.filter (C.Adj b)).card=2)
    (extra:p=0 → ∃ x,x ∉ A ∧ x ∉ Q ∧
      ((A.filter (C.Adj x)).card=2 ∨ (A.filter (C.Adj x)).card=3)) :
    ∃ bs:List (Fin 19),bs.Nodup ∧ (∀ b ∈ bs,b ∉ A) ∧
      ∀ a:Fin 6 ↪ Fin 19,(∀ i,a i ∈ A) →
        List.Forall₂ (fun b dom=>code C a b ∈ dom) bs (domains p):=by
  have onto (a:Fin 6 ↪ Fin 19) (inA: ∀ i,a i ∈ A):univ.map a=A:=by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_map,ha]; rfl)
    obtain ⟨i,-,rfl⟩:=mem_map.mp hx
    exact inA i
  have fP (a:Fin 6 ↪ Fin 19) (hA:univ.map a=A):List.Forall₂ (fun b dom=>code C a b ∈ dom) P.toList
      (List.replicate p singles):=by
    have:=forall₂_replicate (fun b dom=>code C a b ∈ dom) singles P.toList
      fun b hb=>(code_mem C A a hA b).1 (one b (mem_toList.mp hb)).2
    rwa [length_toList,hP] at this
  have fQ (a:Fin 6 ↪ Fin 19) (hA:univ.map a=A):List.Forall₂ (fun b dom=>code C a b ∈ dom) Q.toList
      (List.replicate (10 - 2 * p) doubles):=by
    have:=forall₂_replicate (fun b dom=>code C a b ∈ dom) doubles Q.toList
      fun b hb=>(code_mem C A a hA b).2.1 (two b (mem_toList.mp hb)).2
    rwa [length_toList,hQ] at this
  by_cases zero:p=0
  · obtain ⟨x,hxA,hxQ,hx⟩:=extra zero
    have hP0:P = ∅ := card_eq_zero.mp (hP.trans zero)
    refine ⟨P.toList ++ Q.toList ++ [x],?_,?_,fun a inA => ?_⟩
    · have:(Q.toList ++ [x]).Nodup :=
        List.nodup_append.mpr ⟨Q.nodup_toList,List.nodup_singleton x,fun b hb c hc e =>
          hxQ (List.mem_singleton.mp hc ▸ e ▸ mem_toList.mp hb)⟩
      simpa [hP0] using this
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact (one b (mem_toList.mp hb)).1
        · exact (two b (mem_toList.mp hb)).1
      · exact List.mem_singleton.mp hb ▸ hxA
    · have hA:=onto a inA
      rw [domains,if_pos zero]
      refine forall₂_append (forall₂_append (fP a hA) (fQ a hA)) (List.Forall₂.cons ?_ List.Forall₂.nil)
      rcases hx with h | h
      · exact List.mem_append_left _ ((code_mem C A a hA x).2.1 h)
      · exact List.mem_append_right _ ((code_mem C A a hA x).2.2 h)
  · refine ⟨P.toList ++ Q.toList,?_,?_,fun a inA => ?_⟩
    · refine List.nodup_append.mpr ⟨P.nodup_toList,Q.nodup_toList,fun b hb c hc e => ?_⟩
      have h1:=(one b (mem_toList.mp hb)).2
      have h2:=(two c (mem_toList.mp hc)).2
      rw [e] at h1
      omega
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (one b (mem_toList.mp hb)).1
      · exact (two b (mem_toList.mp hb)).1
    · rw [domains,if_neg zero,List.append_nil]
      exact forall₂_append (fP a (onto a inA)) (fQ a (onto a inA))
end E1182Low
namespace E1182Low
open SimpleGraph Finset
open scoped Classical
private lemma subperm_columns (f:Fin 19 → ℕ) (bs:List (Fin 19)) (nd:bs.Nodup)
    (r:List ℕ) (sub:List.Subperm r (bs.map f)) :
    ∃ cs:List (Fin 19),cs.Nodup ∧ (∀ b ∈ cs,b ∈ bs) ∧ r=cs.map f:=by
  obtain ⟨l,hl,hs⟩:=sub
  obtain ⟨ds,hds,rfl⟩:=List.sublist_map_iff.mp hs
  have h:Relation.Comp (fun x y=>x=List.map f y) (fun x y=>x.Perm y) r ds:=by
    rw [List.eq_map_comp_perm]
    exact hl.symm
  obtain ⟨cs,hr,hc⟩:=h
  exact ⟨cs,hc.nodup_iff.mpr (hds.nodup nd),fun b hb=>hds.subset (hc.mem_iff.mp hb),hr⟩
lemma realize (C:SimpleGraph (Fin 19)) (A:Finset (Fin 19))
    (indA:C.IsIndepSet (A:Set (Fin 19))) (a:Fin 6 ↪ Fin 19) (ha: ∀ i,a i ∈ A)
    (bs:List (Fin 19)) (nd:bs.Nodup) (out: ∀ b ∈ bs,b ∉ A) (r:List ℕ)
    (sub:List.Subperm r (bs.map (code C a))) :
    ∃ lab:Fin 19 ↪ Fin 19,
      (∀ i j:Fin 19,i.val < 6 → j.val < 6 → ¬ C.Adj (lab i) (lab j)) ∧
      (∀ i j:Fin 19,i.val < 6 → 6 ≤ j.val → j.val < 6 + r.length →
        (C.Adj (lab i) (lab j) ↔ (r[j.val - 6]?.getD 0).testBit i.val=true)):=by
  obtain ⟨cs,hcs,mem,rfl⟩:=subperm_columns (code C a) bs nd r sub
  let L:List (Fin 19):=List.ofFn a ++ cs
  have hL:L.length=6 + cs.length:=by
    rw [List.length_append,List.length_ofFn]
  have ndL:L.Nodup:=by
    refine List.nodup_append.mpr ⟨List.nodup_ofFn.mpr a.injective,hcs,fun x hx y hy e => ?_⟩
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
    exact out y (mem y hy) (e ▸ ha i)
  let s:Finset (Fin 19):=univ.filter fun i=>i.val < L.length
  have inj:Set.InjOn (fun i:Fin 19=>L.getD i.val 0) s:=by
    intro i hi j hj e
    have hi':i.val < L.length:=(mem_filter.mp hi).2
    have hj':j.val < L.length:=(mem_filter.mp hj).2
    simp only [List.getD_eq_getElem _ _ hi',List.getD_eq_getElem _ _ hj'] at e
    exact Fin.ext ((ndL.getElem_inj_iff).mp e)
  obtain ⟨g,hg⟩:=Finset.exists_equiv_extend_of_card_eq
    (t:=(univ:Finset (Fin 19))) (by simp) (subset_univ _) inj
  let lab:Fin 19 ↪ Fin 19:=g.toEmbedding.trans (Function.Embedding.subtype _)
  have left (i:Fin 19) (hi:i.val < 6):lab i=a ⟨i.val,hi⟩:=by
    have hiL:i.val < L.length:=by omega
    refine (hg i (mem_filter.mpr ⟨mem_univ _,hiL⟩)).trans ?_
    have hi':i.val < (List.ofFn a).length:=by rwa [List.length_ofFn]
    rw [List.getD_eq_getElem _ _ hiL,List.getElem_append_left hi',List.getElem_ofFn]
  have right (j:Fin 19) (hj:6 ≤ j.val) (hj':j.val - 6 < cs.length) :
      lab j=cs[j.val - 6]:=by
    have hjL:j.val < L.length:=by omega
    refine (hg j (mem_filter.mpr ⟨mem_univ _,hjL⟩)).trans ?_
    have hj6:(List.ofFn a).length ≤ j.val:=by rwa [List.length_ofFn]
    rw [List.getD_eq_getElem _ _ hjL,List.getElem_append_right hj6]
    simp only [List.length_ofFn]
  refine ⟨lab,fun i j hi hj hadj => ?_,fun i j hi hj hj' => ?_⟩
  · rw [left i hi,left j hj] at hadj
    exact indA (ha _) (ha _) hadj.ne hadj
  · rw [List.length_map] at hj'
    have hk:j.val - 6 < cs.length:=by omega
    rw [left i hi,right j hj hk,List.getElem?_map,List.getElem?_eq_getElem hk]
    exact (code_bit C a cs[j.val - 6] ⟨i.val,hi⟩).symm
end E1182Low
namespace Routes
abbrev Row:=List ℕ
abbrev Layer:=List (Row × ℕ)
def pick (p i:ℕ):=((p >>> (3*i)) % 8) % 6
def valid (p:ℕ):Bool :=
  (List.range 6).all fun i=>(List.range i).all fun j=>pick p i != pick p j
def renameCol (p m:ℕ):ℕ :=
  ((m >>> pick p 0) % 2) + ((m >>> pick p 1) % 2) * 2 + ((m >>> pick p 2) % 2) * 4 +
  ((m >>> pick p 3) % 2) * 8 + ((m >>> pick p 4) % 2) * 16 + ((m >>> pick p 5) % 2) * 32
def sub:Row → Row → Bool
  | [],_=>true
  | x::xs,ys=>ys.contains x && sub xs (ys.erase x)
def jump (targets:List Row) (r:Row) (w:ℕ):Bool :=
  let p:=(w >>> 8) % 262144
  valid p && match targets[w % 256]? with
  | none=>false
  | some t=>sub t (r.map (renameCol p))
def route (targets:List Row) (r:Row):Row → ℕ → Bool
  | [],_=>true
  | d::ds,w=>jump targets (d::r) w && route targets r ds (w >>> 26)
def checkLayer (xs:List Row) (here next:Layer) (d:Row):Bool :=
  here.all fun r=>route (next.map Prod.fst ++ xs) r.1 d r.2
end Routes
namespace Routes
open E1182Low
open scoped Classical
abbrev V:=Fin 19
abbrev Six:=Fin 6 ↪ V
def Reach (C:SimpleGraph V) (A:Finset V) (l:List V) (r:Row):Prop :=
  ∃ a:Six,(∀ i,a i ∈ A) ∧ List.Subperm r (l.map (code C a))
lemma sub_sound (x y:Row) (h:sub x y=true):List.Subperm x y:=by
  induction x generalizing y with
  | nil=>exact (List.nil_sublist _).subperm
  | cons a xs ih =>
    rw [sub,Bool.and_eq_true,List.contains_iff_mem] at h
    exact ((List.subperm_cons a).mpr (ih _ h.2)).trans (List.perm_cons_erase h.1).symm.subperm
def idx (p:ℕ) (i:Fin 6):Fin 6:=⟨pick p i.val,Nat.mod_lt _ (by decide)⟩
lemma inj (p:ℕ) (h:valid p=true):Function.Injective (idx p):=by
  have aux (i j:Fin 6) (lt:j < i):idx p i ≠ idx p j:=by
    have hn:=List.all_eq_true.mp (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)) j.val
      (List.mem_range.mpr lt)
    exact fun he=>bne_iff_ne.mp hn (congrArg Fin.val he)
  intro i j e
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (aux j i lt e.symm).elim
  · exact eq
  · exact (aux i j gt e).elim
lemma rename_code (C:SimpleGraph V) (a:Six) (p:ℕ) (h:valid p=true) (b:V) :
    renameCol p (code C a b)=code C ((⟨idx p,inj p h⟩:Fin 6 ↪ Fin 6).trans a) b:=by
  have aux (i:Fin 6):(code C a b >>> pick p i.val) % 2 =
      if C.Adj (a (idx p i)) b then 1 else 0:=by
    rw [Nat.shiftRight_eq_div_pow,← Nat.toNat_testBit]
    change ((code C a b).testBit (idx p i).val).toNat=_
    split
    · rename_i hp; rw [(code_bit _ _ _ _).mpr hp]; rfl
    · rename_i hn; rw [Bool.eq_false_iff.mpr (fun he=>hn ((code_bit _ _ _ _).mp he))]; rfl
  have sum:code C ((⟨idx p,inj p h⟩:Fin 6 ↪ Fin 6).trans a) b =
      ∑ i:Fin 6,((code C a b >>> pick p i.val) % 2) * 2 ^ i.val:=by
    unfold code at *
    apply Finset.sum_congr rfl
    intro i _
    rw [aux i]
    change (if C.Adj (a (idx p i)) b then _ else _)=_
    split <;> simp
  rw [sum]
  simp [Fin.sum_univ_succ,renameCol,add_assoc]
lemma map_sub {x y:Row} (h:List.Subperm x y) (p:ℕ) :
    List.Subperm (x.map (renameCol p)) (y.map (renameCol p)):=by
  obtain ⟨z,hz,hs⟩:=List.subperm_iff.mp h
  exact List.subperm_iff.mpr ⟨_,hz.map _,hs.map _⟩
lemma jump_sound {C:SimpleGraph V} {A:Finset V} {l:List V} {r:Row} {w:ℕ}
    {targets:List Row} (hr:Reach C A l r) (h:jump targets r w=true) :
    ∃ t ∈ targets,Reach C A l t:=by
  obtain ⟨a,ha,subr⟩:=hr
  unfold jump at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  let p:=(w >>> 8) % 262144
  have hv:valid p=true:=h.1
  have hc:=h.2
  split at hc
  · contradiction
  · rename_i t ht
    refine ⟨t,List.mem_of_getElem? ht,(⟨idx p,inj p hv⟩:Fin 6 ↪ Fin 6).trans a,
      fun i=>ha _,?_⟩
    have hh:=(sub_sound _ _ hc).trans (map_sub subr p)
    rw [List.map_map] at hh
    have he:renameCol p ∘ code C a=code C ((⟨idx p,inj p hv⟩:Fin 6 ↪ Fin 6).trans a) :=
      funext (rename_code C a p hv)
    rwa [he] at hh
lemma route_sound {targets:List Row} {r ds:Row} {w d:ℕ}
    (h:route targets r ds w=true) (hd:d ∈ ds) : ∃ k,jump targets (d::r) k=true:=by
  induction ds generalizing w with
  | nil=>contradiction
  | cons x xs ih =>
    rw [route,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hd with rfl | ht
    · exact ⟨_,h.1⟩
    · exact ih h.2 ht
inductive Walk (ban:List Row):List Row → List Row → Prop
  | nil:Walk ban [] []
  | more (here next:Layer) (d:Row) {ds:List Row}
      (ok:checkLayer ban here next d=true) (rest:Walk ban (next.map Prod.fst) ds) :
      Walk ban (here.map Prod.fst) (d::ds)
lemma walk_sound {ban rs ds:List Row} (walk:Walk ban rs ds) (C:SimpleGraph V)
    (A:Finset V) (l bs:List V)
    (allowed: ∀ a:Six,(∀ i,a i ∈ A) → List.Forall₂ (fun b dom=>code C a b ∈ dom) bs ds)
    (start: ∃ r ∈ rs,Reach C A l r) :
    ∃ t ∈ ban,Reach C A (bs.reverse ++ l) t:=by
  induction walk generalizing l bs with
  | nil=>obtain ⟨r,h,_⟩:=start; contradiction
  | more here next d ok _ ih =>
    obtain ⟨r,h,a,ha,subr⟩:=start
    obtain ⟨⟨r,w⟩,hw,rfl⟩:=List.mem_map.mp h
    cases bs with
    | nil=>cases allowed a ha
    | cons b bs =>
      have hd:=(List.forall₂_cons.mp (allowed a ha)).1
      have rr:Reach C A (b::l) (code C a b :: r):=⟨a,ha,(List.subperm_cons _).mpr subr⟩
      obtain ⟨k,hk⟩:=route_sound (List.all_eq_true.mp ok _ hw) hd
      obtain ⟨t,ht,hrt⟩:=jump_sound rr hk
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      rcases List.mem_append.mp ht with mem|bad
      · exact ih _ bs (fun a h=>(List.forall₂_cons.mp (allowed a h)).2) ⟨t,mem,hrt⟩
      · obtain ⟨e,he,hs⟩:=hrt
        refine ⟨t,bad,e,he,?_⟩
        rw [List.map_append]
        exact hs.trans (List.sublist_append_right _ _).subperm
end Routes
namespace Routes
def blocked:List Row:=[[1,1],
[1,3,3],
[3,3,3],
[1,2,3,4],
[1,2,3,5],
[1,2,4,9],
[1,2,5,9],
[1,3,5,9],
[3,3,5,5],
[3,3,5,6],
[3,3,5,9],
[1,2,4,24,24],
[1,2,5,12,12],
[1,2,12,12,20],
[1,3,5,10,10],
[1,6,6,10,20],
[3,5,9,17,33],
[1,2,5,6,12,24,40],
[1,2,5,6,12,48,48],
[1,2,5,10,12,20,36],
[1,2,5,10,12,20,40],
[1,2,5,10,12,48,48],
[1,2,5,10,20,24,36],
[1,2,5,10,20,24,48],
[1,3,5,6,10,12,18],
[1,3,5,6,10,18,36],
[1,3,5,10,12,18,34],
[1,3,5,10,12,18,36],
[1,3,5,10,12,18,40],
[1,3,6,10,12,20,36],
[1,3,6,10,12,20,40],
[1,2,3,12,20,24,36,40],
[1,2,5,6,12,20,40,48],
[1,2,5,12,20,24,36,40],
[1,2,5,12,20,24,40,48],
[1,2,12,20,24,36,40,48],
[1,3,5,6,10,18,24,40],
[1,3,5,6,10,18,40,40],
[1,3,5,6,10,18,40,48],
[1,3,5,6,10,20,24,40],
[1,3,5,6,10,20,40,40],
[1,3,5,6,10,24,48,48],
[1,3,5,10,12,18,20,24],
[1,3,5,10,12,18,48,48],
[1,3,5,10,12,24,40,48],
[1,3,5,10,12,24,48,48],
[1,3,5,10,18,24,34,40],
[1,3,5,10,18,24,36,40],
[1,3,5,10,18,24,40,48],
[1,3,5,10,18,36,40,48],
[1,3,5,10,20,24,40,48],
[1,3,6,10,12,18,36,48],
[1,3,6,10,12,18,48,48],
[1,3,6,10,18,36,40,48],
[1,3,6,10,20,24,36,40],
[1,3,6,12,20,24,36,40],
[1,6,10,12,18,20,34,36],
[1,6,10,12,18,20,34,40],
[3,3,5,10,12,20,24,36],
[3,3,5,12,20,24,36,40],
[3,5,6,9,10,12,17,34],
[3,5,6,9,10,17,18,36],
[3,5,6,9,10,17,20,34],
[3,5,6,9,10,17,34,48],
[3,5,6,9,10,17,36,48],
[3,5,6,9,17,34,40,48],
[3,3,5,10,20,20,40,40,48],
[3,5,9,18,20,24,34,36,40],
[3,5,6,9,10,12,17,18,20,24,3],
[3,5,6,9,10,12,17,18,20,24,33],
[3,5,6,9,10,12,17,18,20,24,7],
[3,5,6,9,10,12,17,18,20,24,35]]
def moves1:Row:=[1,2,4,8,16,32]
def moves2:Row:=[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]
def moves4:Row:=[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56]
def layer0_0:Layer:=[([],0x1a22c00888ac02322a008d0a402346800a888c02b22200ad08402b46000b086802c41900b116002c61100b194002c68800)]
def layer0_1:Layer:=[([3],0x1ab08028ab200a3a88028d50406354801aa3200ab88802ad40406b50801b1a200ac4c101b132006c68101b1a2006c68800)]
def layer0_2:Layer:=[([3,3],0x1ab08018ab20063a88018d50402354800aa32006b88801ad40402b50800b1a2006c4c100b132002c68100b1a2002c68809),
([3,5],0x1d8880595a20163a50048ea20123a8803b1a2016b85004ae22012b88803b194012c68804b1a200ec68802b194002c68800),
([3,12],0x2c688068454c16115a058d50416354805a444c16911a05ad40416b50805b086806c41904b116012c61104b194012c68801)]
def layer0_3:Layer:=[([3,3,5],0x1d8880295a200a3a88018ea20023a8819b1a200ab88801ae22002b88819b1a2006c68800b1a2066c68818b1a205ec68811),
([3,3,12],0x2c6880595320125688048d5040a354802b132012c68804ad4040ab50802b1a200ec4c101b132006c68101b1a2006c68811),
([3,5,6],0x1d8880795a201e3a42068ea041a3a8806b1a201eb84206ae2041ab88806b19081ac68106b1a201ac61118b194062c68818),
([3,5,9],0x2c6880a951602656500995a2026568808b116026c65009b1a2026c68808b0b401ac4c806b116066c68806b194066c68819),
([3,5,10],0x2c6880d953043256880c8ab04263a8809b130432c6880caa30426b88809b1a202ec41901b13201ac68106b194006c68800),
([3,5,24],0x2b8880eb1a203a3a500d8ea20363a880aa888c12b3020cad40432b46009b0b0832c4c10cb116026c68807b19400ac68802),
([3,12,48],0x1a22c05222ac3488ea0d6a0a435a8680d22a8c348ae20d6a88435aa600db086816c4190db116036c6110db194036c68805)]
def layer0_4:Layer:=[([3,3,5,10],0x2c6880295304065688018ab04963a8825b130406c68801aa30496b88825b1a2002c4c123b132092c68125b1a208ec6881d),
([3,3,5,12],0x2c6880695a20165688048ea20063a8825b1a2016c68804ae22006b88825b1a200ec68800b1a2096c68824b1a208ec6881d),
([3,3,5,24],0x2b88808b1a20223a88068ea200a3a8825b1a201eb88805ad40406b88825b1a2016c4c101b1a2096c68824b1a208ec6881d),
([3,3,12,12],0x2c688098454c1e115a078d5041e354807a444c1e911a07ad4041eb50807b086876c4c103b13200ec68103b1a200ec6881d),
([3,3,12,20],0x2b8880cb1a2032c6880b8d50422354808b1a202a90e207ad40416b50805a44681ec4c105b132016c68104b1a2012c6881d),
([3,3,12,48],0x1ab08098ab20323a880c6a50419a94806aa32032b8880c6ac0419ab0806b1a2026c4c106b13201ac68106b1a201ac6881d),
([3,5,6,9],0x2c6881195a204256500f95a203e56880eb1a2042c6500fb1a203ec6880eb194036c6880db116096c61124b194096c68825),
([3,5,6,24],0x2b88812b1a204a3a42118ea04463a8811a888c2ab84210ae20442b88810b190842c68110b1a2042c61124b194092c68824),
([3,5,9,17],0x2b46013b11604ec65013b1a204ec6882ba8c603ab3100ead4203a96a025b0b403ac4c80ea626096c6880ea634096a8c825),
([3,5,9,18],0x2c68817b13205ac68816b1a2056568813b132052c68814ad08412b5080eb0b4042c4c80fb116096c6880fb194096c68825),
([3,5,9,48],0x1a22c0b951605e56501795a205e346813b11605ec65017b1a205eb46013b0b4046c4c811b116096c68811b194096c68825),
([3,5,10,12],0x2c6881882a2c521ac2148ab04523a8814a222c5298c214aa30452b88814b086802c41900b116036c6110db194002c68800),
([3,5,10,20],0x2b8501ab1a20699b02178ab045e3a8816b1a2066b22205a9c0452b31010a630852c41905b132042c6110fae14006c68801),
([3,5,10,48],0x1a22c0c8a8646a3a501a89d045a354816aa0646ab8501aa9c045ab50816b1a2062c41906b132046c68111b19401ac68802),
([3,5,24,40],0x1116312444ac22162a1a898a46a3468174458c2296221aa98846ab4601722c4c5d0b0b17b116056c68812b194022c68808)]
def layer0_5:Layer:=[([3,3,5,10,12],0x2c6880295304065688018ab04d23a8834b130406c68801aa304d2b88834b1a2002c4c132b1320cec68134b1a20cac6882c),
([3,3,5,10,20],0x2c68807b1a201ac688058ab04d23a8834b1a2012c68803aa304d2b88834b1a2006c4c132b1320cec68134b1a20cac6882c),
([3,3,5,10,48],0x2c68808953041e5688078ab04d23a8834b13041ec68807aa304d2b88834b1a200ac4c132b1320cec68134b1a20cac6882c),
([3,3,5,12,12],0x2c68809868680e1a1a348ea200e3a8834a60680e981a34ae2200eb88834b0868b2c68800b0868cec21a34b0b08cac6882c),
([3,3,5,12,20],0x2b8880cb1a2032c6880b8ea20163a8834b1a202a962234ae22006b88834a6068d2c68801b1a20d2c68833a6308d2c6882c),
([3,3,5,12,24],0x2c6880fb1a203a56880c8ea201e3a8834b1a2036c6880aae22012b88834a60680ec4c101b1a20d2c68833b1a20cac6882c),
([3,3,5,12,48],0x2c6881095a203e3a880c8ea201a3a8834b1a203eb8880cae2201ab88834b1a2026c68802b1a20d2c68833b1a20cac6882c),
([3,3,5,24,24],0x2b88811b1a20463a88108ea20223a8834a888cb2b8880dad4040eb88834b1a2036c4c103b1a20d2c68833b1a20cac6882c),
([3,3,5,24,40],0x2c6881295a20463a880f8d5041e3a8834b1a2046b8880fad4041eb88834b1a203ac4c105b1a20d2c68833b1a20cac6882c),
([3,3,12,12,48],0x2c688132254c40895a106a50441a9481022c4c408b1a106ac0441ab0810b0868b2c4c109b132026c68109b1a2026c6882c),
([3,3,12,20,24],0x2b50814b132052c688148d5044a354812a428cce90e233ad4042ab5080aa4468cec4c10ab13202ac6810ab1a202ac6882c),
([3,3,12,20,36],0x1d8881495a205088ea348d5043a35480eb1a20508ae234ad4043ab5080e22c68d2c4c10eb13203ac6810bb1a202ec6882c),
([3,3,12,20,40],0x2c68815222ac4256881489d043e27480fb1320508ae210ad4043eb5080f22c682254c10c9532032c6810cb1a2032c6882c),
([3,5,6,9,10],0x2c68819953206256881895a045e568817b132062c68818b1a045ec68817b1a205ac41933b1160cec61134b1940d2c4c833),
([3,5,6,9,17],0x2b8881cb1a2072c6501bb1a206ec6883ab1a206ab85017ae2205e96a034b19405ec68817a6260d2c61133a6340d2a8c834),
([3,5,6,9,18],0x2b8811fb1a207ec6881e762046e56881bb1a2076b81118ad084d2b88817b194062c68117b1160d2b81134b1940d2b88134),
([3,5,6,9,24],0x2c68821b1a208256501f95a207e56881ca888c2ac6501db1a2076c6881ab0b4062c4c818b1160d2c61133b1940d2c68834),
([3,5,6,9,48],0x1a22c1495a20863a421f8ea047e3a881cb1a2086b8421fae2047eb8881cb194066c68819b1160d2c61133b1940d2c68834),
([3,5,6,24,40],0x2c68822444ac4a3a42218ea04863a88214458c4ab84221ae20486b88821b190882c68120b1a2082c61133b1940cec68833),
([3,5,9,17,34],0x2b50823b13208ec688238d0a42ec6883aa8c6072b3101cad4206e96a034b0b4072c4c81ba6260d2c6881ba6340d2a8c834),
([3,5,9,18,20],0x2c68827b1a209ac65025b1a2096568823b1a2092b22201ad08406b46017b0b4076c4c81db1160d2b81118b1940d2c68834),
([3,5,9,18,34],0x1a1612095320965688256a0a4d235481bb132096c688256a884d2b5081bb0b408158c11bb1160d1d8811bb1940d1ab0134),
([3,5,9,18,36],0x2c6882894b409a322a0c95a209633501cb13209ac65025ad08432b5081c94b407ec4c81fb1160d2c6881eb1940d2c68834),
([3,5,9,18,48],0x1a06c0eb1320a2c688286858482354823b13209ec688276a88416b4601bb0b4086a8c11fb1160d2b8811fb1940d2c68834),
([3,5,10,12,48],0x1a22c1582a2c9a1ac2268ab049a3a8826a222c9a98c226aa3049ab88826b08680ac41902b116066c61119b19400ac68802),
([3,5,10,20,24],0x8ad42842c2ca19b02288ab04a23a8828a118c12962204a838476b2a01da446876a81904b116076c6111dae14012c68804),
([3,5,10,20,40],0x2c68829881ac3d994228885648635482642c2ca2b2220fa9c049ab31021a6068962a1907951607ec6111fae1401ec68806)]
def layer0_6:Layer:=[([3,3,5,10,12,12],0x2c688008294cda1a1a368ab04da3a8836a214cda981a36aa304dab88836b0868bac08b34b084cdac05a35b0b08d2c6882e),
([3,3,5,10,12,20],0x2c68804b1a200ec688028ab04da3a8836b1a2006962236aa304dab88836a6068dac4c134b1320d6c68136a6308dac6882e),
([3,3,5,10,12,48],0x2c6880595304125688048ab04da3a8836b130412c68804aa304dab88836b1a2002c4c134b1320d6c68136b1a20d2c6882e),
([3,3,5,10,20,20],0x2c68808b1a201d9a22368ab04da3a8836b1a201ab2222eaa304dab22235a5888dac4c134b1320d6b22236acc08d2c6882e),
([3,3,5,10,20,24],0x2c6880ab130426c688098ab04da3a8836b13041ac68806aa304dab88836b1a2006c4c134b1320d6c68136b1a20d2c6882e),
([3,3,5,10,20,36],0x2c6880b95a2025982a368ab04da3a8836b1a20259a2236aa304dab88836b1a200ac4c134b1320d6c6813666c08dac6882e),
([3,3,5,10,20,40],0x2c6880c953041e5688098ab04da3a8836b130426c68807aa304dab88836b1a200ec4c134b1320d6c68136b1a20d2c6882e),
([3,3,5,10,20,48],0x2c6880db1a2032c6880b8ab04da3a8836b1a202ac68808aa304dab88836b1a2012c4c134b1320d6c68136b1a20d2c6882e),
([3,3,5,10,48,48],0x1a22c2e953043656880d8ab04da3a8836b130436c6880daa304dab88836b1a2016c4c134b1320d6c68136b1a20d2c6882e),
([3,3,5,12,12,48],0x2c6880e868681e1a1a368ea201e3a8836a60681e981a36ae2201eb88836b0868bac68800b0868d6c21a36b0b08d2c6882e),
([3,3,5,12,20,24],0x2b88810b1a2042c6880f8ea202e3a8836a428cd690e235ae22006b88836a4468d6c68801b1a20dac68835a6308dac6882e),
([3,3,5,12,20,36],0x1d8880f95a203c88ea368ea200a3a8836b1a203c8ae236ae2200ab8883622c68dac68802b1a20dac6423c66c08dac6882e),
([3,3,5,12,20,40],0x2c68812b1a204656880f8ea20263a8836b1a2042962236ae22012b88836a6068dac68803b1a20dac68835a6308dac6882e),
([3,3,5,12,24,24],0x8aa30d22a8cda5688118ea20363a8836a888cba90a335ad4041ab88836a444cd2846336a508cdac68835b1a20d2c6882e),
([3,3,5,12,24,40],0x2c68813222acda5688108ea202a3a883622a8cdac68810ae2202ab8883622c4cdac4c102b1a20dac68835b1a20d2c6882e),
([3,3,5,12,24,48],0x2c68814b1a204e5688128ea20323a883622a8c36b88810ad40426b88836a60681ec4c104b1a20dac68835b1a20d2c6882e),
([3,3,5,12,48,48],0x1a22c2e95a20523a8811715041e3a8836b1a2052b88811754041eb88836b1a203ac68805b1a20dac68835b1a20d2c6882e),
([3,3,5,24,24,40],0x11163354458cd23a88148d504363a8836a888cb88a9c0dad40422b8883622a8cd90a63364688cdac68835b1a20d2c6882e),
([3,3,5,24,40,48],0x110ec35444acd63a88138d5042e3a88364458cd6b88813ad4042eb88836b1a204ec4c10bb1a20dac68835b1a20d2c6882e),
([3,3,12,12,48,48],0x1a22c2e2254c38895a0e6a50439a9480e22c4c388b1a0e6ac0439ab080eb0868bac4c10eb13203ac6810eb1a203ac6882e),
([3,3,12,20,24,36],0x2b88815b1a205488ea368d5044e354813a428cd48ae236ad40442b5081022c68dac4c110b132042c6810fb1a203ec6882e),
([3,3,12,20,40,48],0x86ac05222ac163a881551d0449474812aa320548ae2057540449d5081222c681654c112953204ac68112b1a204ac6882e),
([3,5,6,9,10,12],0x2c688179510c5a56421695a045a568816b110c5ac64216b1a045ac68816b084cdac40b36b110cdac0d135b0b40d6c4c835),
([3,5,6,9,10,17],0x2c6881cb13206ec6881bb1a206ac6883cb132066c68819b1a206296a036b1a205ac41935a6260dac61136a6340daa8c836),
([3,5,6,9,10,20],0x2c68820b1a207ec6881e95a046e56881bb1a2076b22236b1a0466c68819b19085ac41935b1160d6b80a36ae108dac4c835),
([3,5,6,9,10,48],0x1a22c15953208256882095a047256881cb132082c68820b1a0472c6881cb1a205ec41935b1160d6c61136b1940dac4c835),
([3,5,6,9,17,24],0x2a2e021a8c6086c65021b1a2086c6883ca888cd6b31019ad42066a2e035b0b4066c4c819a8c60d6c61135a6340daa8c836),
([3,5,6,9,17,34],0x2b88822b1a208a3a111e8d0a4dac6883cb1a2086b8501bae2206a96a036b19406ec6881aa6260da3a1136a6340daa8c836),
([3,5,6,9,17,40],0x2c68823888ac3ec65022b1a208ac6883ca8c6086b8501cae2207296a036b0b406ec4c81ba6260dac61135a6340daa8c836),
([3,5,6,9,18,24],0x2b88125b1a2096c68824762048a568822a888c06b8111dad084dab50819b194076c4c119b1160dab81136b1940dab88136),
([3,5,6,9,18,36],0x1d811249594092322a36728446e3a501bb1a2091d80a1bad084dab8881b959086ec6811bb1160da3a0a368e908dab88136),
([3,5,6,9,18,40],0x2c68826888ac4256502472a048a568821b1a2096b81120ad084dab8881cb19407ec4c11bb1160dab81136b1940dab88136),
([3,5,6,9,24,40],0x2c68827460acda56502595a20962358214688cdac65025b1a2096a31821b0b407ac4c81e46c0cdac61135b1940dac68836),
([3,5,6,9,24,48],0x110ec13b1a209e56502695a209a5688234688c2eb84225ae20496a2e021b0b4082c4c820b1160dac61135b1940dac68836),
([3,5,6,24,40,48],0x110ec35444acd63a42278ea049e3a88274458cd6b84227ae2049eb88827b19089ec68127b1a209ec61135b1940d6c68835),
([3,5,9,17,34,36],0x2b88828b1a20a2322a028d0a40ac6883ca8c608eb31022ad4208a96a036b0b408ac4c822a6260da3a111ea6340daa8c836),
([3,5,9,18,20,24],0x568c28b1160a6c65029b1a20a6568828a1170da865436a1a30dab46018a606876a8191db1160dab8111db1940dac68836),
([3,5,9,18,20,34],0x1a16125b1a20a9ab01296a0a4da354822b1a20a6b222036a884dab4601bb0b409558c122b1160d9d8111bb1940d9ab0136),
([3,5,9,18,20,40],0x2c6882b888ac4ac6502ab1a20aa235823b1160a6b22204ad08412b4601cb0b4092c4c824b1160dab81120b1940dac68836),
([3,5,9,18,20,48],0x1846c36b1a20ad91622568584963a882815a30a18a543662a30dab4601aa630896a8c125b1160dab8111fb1940dac68836),
([3,5,9,18,36,48],0x1846c0a94b40ad982a09684a49632a822b1320ad9162256a88426b4602294b409ac4c826b1160d9d81124b1940dac68836),
([3,5,10,20,40,48],0x86ac0c421ac30b12a26503a49a34682a08d8c999a220ca9884a9d2a026a6068aa2a190c951609ac61126ae14032c6880c)]
def layer0_7:Layer:=[([3,3,5,10,12,12,48],0x2c688008294c961a1a258ab04963a8825a214c96981a25aa30496b88825b086876c08b23b084c96c05a24b0b088ec6881d),
([3,3,5,10,12,20,24],0x2c68801b130556c688558ab04963a8825a428c9290e224aa30496b88825a446892888b25b132092c68125a630896c6881d),
([3,3,5,10,12,20,36],0x2c6880295a215488ea258ab04963a8825b1a21548ae225aa30496b8882522c6896c4c123b132092c6422b66c0896c6881d),
([3,3,5,10,12,20,40],0x2c68803811ac965688558ab04963a8825b130556962225aa30496b888258294c960a8b25b132092c68125a630896c6881d),
([3,3,5,10,12,20,48],0x2c68804b1a200ec688028ab04963a8825b1a2006962225aa30496b88825a606896c4c123b132092c68125a630896c6881d),
([3,3,5,10,12,48,48],0x1a22c1d95304125688048ab04963a8825b130412c68804aa30496b88825b1a2002c4c123b132092c68125b1a208ec6881d),
([3,3,5,10,20,20,24],0x8ad425b1a20159a22258ab04963a8825a43508eb2221da195096961425a438892c4c123b132092b22225acc088ec6881d),
([3,3,5,10,20,20,40],0x2c68807b1a20199a22258ab04963a8825b1a2016b2221daa30496b22224a588896c4c123b132092b22225acc088ec6881d),
([3,3,5,10,20,20,48],0x1915423b1a201d9162248ab04963a882522b5096b2221d62950959a1425a588896c4c123b132092b22225acc088ec6881d),
([3,3,5,10,20,24,36],0x2c68809b1a2021982a258ab04963a8825b1304159a2225aa30496b88825b1a2156c4c123b132092c6812566c0896c6881d),
([3,3,5,10,20,24,48],0x86ac25b130426c688098ab04963a882522a70948ad425aa30496b88825b1a2006c4c123b132092c68125b1a208ec6881d),
([3,3,5,10,20,36,48],0x190ac2495a2025912a248ab04963a8825b1a2025916224aa30496b88825b1a200ac4c123b132092c6812566c0896c6881d),
([3,3,5,10,20,40,48],0x2c6880a953041e5688098ab04963a8825b130426c68807aa30496b88825b1a200ec4c123b132092c68125b1a208ec6881d),
([3,3,5,10,20,48,48],0x1a22c1db1a202990ac248ab04963a882521ab095915423611b095942c25b1a2012c4c123b132092c68125b1a208ec6881d),
([3,3,5,12,12,48,48],0x1a22c1d868681a1a1a258ea201a3a8825a60681a981a25ae2201ab88825b086876c68800b086892c21a25b0b088ec6881d),
([3,3,5,12,20,24,36],0x2b88856b1a215888ea258ea200a3a8825a428c908ae225ae22156b8882522c6896c68855b1a2096c6422b66c0896c6881d),
([3,3,5,12,20,24,40],0x2c6880b222ac96c688568ea20263a882522a8c9690e224ae22006b8882522c4c96c4c155b1a2096c68824a630896c6881d),
([3,3,5,12,20,40,40],0x88ab04888ac7610ab248d504163a8825222ac96962225ae22012b888258454c8e046b25850ac96c68824a630896c6881d),
([3,3,5,12,20,40,48],0x86ac04222ac123a88568ea20223a8825b1a202e962225ae2200eb88825a606896c68803b1a2096c68824a630896c6881d),
([3,3,5,12,24,40,48],0x110ec24444ac9256880b8d504263a88254458c92c6880bad40426b8882522c4c96c4c102b1a2096c68824b1a208ec6881d),
([3,3,5,12,24,48,48],0x1a22c1d443b09086a504715041e3a8825445708c86ac25419b095162c25a60681ac4c104b1a2096c68824b1a208ec6881d),
([3,3,12,20,24,36,40],0x2c6880c842ac9210ea248d5042e35480b22a8c948ae225ad4042eb5080b8456892c4c156b13215ac68156b1a215ac6881d),
([3,5,6,9,10,12,17],0x2c6880eb11615ec65057b1a215ec6882bb116036c6500db1a203696a025b084c96c40b25b110c96c0d124a634096a8c825),
([3,5,6,9,10,12,48],0x1a22c0c9510c3a56420e95a043a56880eb110c3ac6420eb1a043ac6880eb084c96c40b25b110c96c0d124b0b4092c4c824),
([3,5,6,9,10,17,18],0x2b50858b132162c68858b1a04aec6882baa32036b8880da1a849696a025b1a2036889925a62609688d125a634096b50824),
([3,5,6,9,10,17,20],0x2b85010b1a2042b85059b1a2166c6882bb1a203eb22224ae22036b2a024b194036c41924a626096b80a25acc4092a8c825),
([3,5,6,9,10,17,34],0x2c6885a953056656815981aa496c6882bb132166c68859b1a04ae96a025b1a215e0a9925a6260960ad125a6340962ac125),
([3,5,6,9,10,17,36],0x2c6885bb1a2046322a2595a0566c6882bb132042b85059b1a216296a025b19415ec41924a6260963a0a25a634096a8c825),
([3,5,6,9,10,17,48],0x1a22c56b13216ec6885bb1a216ac6882baa16042b85010ad4216296a025b1a203ac41924a626096c61125a634096a8c825),
([3,5,6,9,10,20,24],0x2c68813b13204ac6881295a0446568811a888c96b22225b1a043ec6880fb086836a80b25aa10c96b80a25ae10896c4c824),
([3,5,6,9,10,20,36],0x2c6881495a2049886a258e845663a5059b1a20498a6225ae04566b85059b1908aec41924b1160918b0a2566c0896c4c824),
([3,5,6,9,10,20,40],0x2c68815888ac96568812953044254c810b13204ab22225b1a0442c68810b08695e2a0b258a90c96b80a25ae10896c4c824),
([3,5,6,9,10,20,48],0x190ac0bb1a2056c6881495a056e56885bb1a204eb22225ae04442b85010b19083ac41924b116092b80a25ae10896c4c824),
([3,5,6,9,17,24,34],0x2b88816b1a205a3a11148d0a496c6882ba888c92b31010ad42166a2e024b0b4042c4c859a8c60923a1125a634096a8c825),
([3,5,6,9,17,34,40],0x2c6885c888ad563a11128d0a496c6882bb1a205ab8505bae2216a96a025b19404654c159a6260963a1125a634096a8c825),
([3,5,6,9,17,40,48],0x1162c02460ac0ac6505cb1a2172c6882b4688c52b3105bad4216e96a025b0b416ec4c85ba626096c61124a634096a8c825),
([3,5,6,9,18,24,36],0x2b88117b1a205e322a25728456e3a505ba888c05d80a11ad08496b508109590846c4c110b1160963a0a258e90896b88125),
([3,5,6,9,18,24,40],0x2c68818460ac96c6881776205725688164688c96b81113ad08496a66010b0b404aa8195946c0c96b81125b194096b88125),
([3,5,6,9,18,40,48],0x1066c09460ac263a421772a045a3a8816b1a2062b81115ad08496b5085bb194056c4c15bb116096b81125b194096b88125),
([3,5,6,9,24,40,48],0x110ec24444ac9256501895a2061182b144458c92c65018b1a20611a2314b0b4052c4c81446c0c96c61124b194096c68825),
([3,5,9,17,34,36,40],0x2c68819811749606552581a3496c6882ba8c6172b3105cad4217296a025868684a2a1912a6260963a1112a634096a8c825),
([3,5,9,18,20,24,34],0x354c5cb13206ac6881a6a0a49635485ca117096865425a1a3096b46058a60684d581911b116095d81111b194095ab0125),
([3,5,9,18,20,34,40],0x1a16117888ac0e56881a6a0a49626685bb13206ab222036a88496b4605bb0b405d4a195bb116095d8115bb194095ab0125),
([3,5,9,18,20,40,48],0x1846c25460ac21916217685845e22e85c08d71718a542562a3096b4605aa63085ea8c117b116096b81115b194096c68825)]
def layer0_8:Layer:=[([3,3,5,10,12,12,48,48],0x1a22c068294c3a1a1a0e8ab043a3a880ea214c3a981a0eaa3043ab8880eb08681ac08b0cb084c3ac05a0db0b0832c68806),
([3,3,5,10,12,20,24,48],0x86ac0e06a8d108ae2448ab043a3a880e22a70388ad40eaa3043aa7083ea446836888b0eb132036c6810ea63083ac68806),
([3,3,5,10,12,20,36,48],0x190ac0d223a911912a0d2c4a914b82a4422b891191620d2c58914ba224422c683ac4c10cb132036c6421466c083ac68806),
([3,3,5,10,12,20,40,48],0x2c68800811ac3888ea448ab043a3a880e06a8d1296220eaa3043ab8880e8294c3a0a8b0e94a0d12c0ca44a63083ac68806),
([3,3,5,10,12,20,48,48],0x1a22c06b1a200190ac0d8ab043a3a880e21ab03991540c611b039942c0ea60683ac4c10cb13203582ac3fa63083ac68806),
([3,3,5,10,20,20,24,40],0x8ad40e421ac399a220e8ab043a3a880ea435032b22206a19503a96140ea4388350b0b0ea4350fab2220eacc0832c68806),
([3,3,5,10,20,20,40,40],0x2c68846888ac199a220e881ac363a880e421ac3ab22206aa3043ab2220d811ac3a214b0c888ac3ab2220eacc0832c68806),
([3,3,5,10,20,20,40,48],0x191540cb1a211991620d8ab043a3a880e22b503ab2220662950399a140ea58883ac4c10cb132036b2220eacc0832c68806),
([3,3,5,10,20,24,36,40],0x2c68801421ac39982a0e8ab043a3a880e4298c399a220eaa3043ab8880e22c690d0b0b0e5610d15d80a4566c083ac68806),
([3,3,5,10,20,24,36,48],0x190ac0db1a2005912a0d8ab043a3a880e22a703991620daa30438ba144422b8912c4c10cb132036c6810e66c083ac68806),
([3,3,5,10,20,40,48,48],0x1a22c06444743086a50e419943916250e443b03591540c611b039942c0eb1a2002c4c10cb132036c6810eb1a2032c68806),
([3,3,5,12,20,24,40,48],0x110ec0d444ac363a883f8ea20063a880e4458c348ad40e06a7112a7083f22c4c381aa344aa320fec6880da63083ac68806),
([3,3,12,20,24,36,40,48],0x86a50e222743888d50e6a504fda9483f4458c3591620d6ac04fdab083f84568362ac13f8ab20fe3a813f8ea20fec68806),
([3,5,6,9,10,12,17,18],0x2b50841b10650ac61142b1a0452a8c142b13200ac68802a1a843a96a00eb084c3ac40b0eb110c3a88d10ea63403ab5080d),
([3,5,6,9,10,12,17,48],0x1162c3f9484d12521a449506512c68814a8c6106b31041ad4210696a00eb084c3ac40b0eb110c3ac0d10da63403aa8c80e),
([3,5,6,9,10,17,20,24],0x294e042a8c610ab31042b13210ac68814a50703a96140ead4200a96840eb0b400aa80b0ea8c6036b80a0eacc4036a8c80e),
([3,5,6,9,10,17,20,40],0x2b31044888ac39d302458a865114a5844a8c610ab2220db132106b2a00db08690a2a0b0e8a90c3ab80a0eacc4036a8c80e),
([3,5,6,9,10,17,36,40],0x2c45845888ac3a322a0e953050ac6881454c0d15d30245aa3051296a00e94869062a0b0e8a90c3a3a0a0ea63403aa8c80e),
([3,5,6,9,10,20,24,36],0x19162455602d15886a0e7052915c34245a888c398a620eac4450ab31042b190852a80b0eaa10c398b0a0e66c083ac4c80d),
([3,5,6,9,10,20,24,48],0x86ac0e4458d15916245950651654584522a70388ad40ea13850a94e042a446906a80b0eaa10c3ab80a0eae1083ac4c80d),
([3,5,6,9,10,20,36,48],0x190ac0d644a915912a0d621a911982a44645891591620d62989119a2244b190852c4190db1160358b0a0e66c083ac4c80d),
([3,5,6,9,10,20,40,48],0x86ac01888ac39912a4588565122358444458d16b2220eac44512b31044b08690e2a0b0e8a90c3ab80a0eae1083ac4c80d),
([3,5,6,9,17,24,34,40],0x2c68845460ac3aa318458d0a438a958444688c3a94e0447540512a2e00d3620d114a0b4246c0c3a3a110ea63403aa8c80e),
([3,5,6,9,18,24,36,40],0x2c68803460ac3a322a0e702a51614e8444688c39d06245ad0843aa2e044868690d510b4546c0c3a3a0a0e8e9083ab8810e),
([3,5,6,9,18,24,40,48],0x110ec0d444ac36c6880376205165688454458c34235c4542b30391a1c442858d150a634446c0c3ab8110eb19403ab8810e),
([3,5,9,17,34,36,40,48],0x86a50e222743888d50e423343a34451408b951432a5450d1951696a00e10a7514445d45a626038465545a63403aa8c80e),
([3,5,9,18,20,24,34,36],0x32ac44b1a211d982a0e6a0a43a32a844a11703a86540ea1a303a9684443446911511944b1160398b0a4466c0839ab010e)]
def layer0_9:Layer:=[([3,3,5,10,12,20,40,48,48],0x1a22c03444742486a50b419942d16250b443b029915409611b02d942c0b8294c2e0a8b0b21394ec16ac3ba63082ec68803),
([3,3,5,10,20,24,36,40,48],0x86a50b222742c88d50b05a950484e5414458c2991620a05ab10484ec4122c68f50b0b0b5610d09d80a4266c082ec68803),
([3,5,6,9,10,12,17,18,20],0x2b0623fb0168fec64211a1c28fe97023fb1a2002b2140bad0302eb4440bb084c2ec40b0bb110c2eb1110aacc402ab5080a),
([3,5,6,9,18,24,36,40,48],0x86a50b222742c88d50b08b9504a11d414458c2833543f42b302d115c413054cfd03634146c0c2e3a0a0b8e9082eb8810b)]
def layer0_10:Layer:=[([3,5,6,9,10,12,17,18,20,24],0x2a22347ac8891eb42147ad1811ec21a47b10651ec45847b18451ec65047b1a211e911a46a84651aa31846ac4451ab31046ad4211ac0d146b0b411ac4c846b1a211ab44445b110d16c64245b1a0516c68845a888d12b22244ad08512b46044b086912c41944b116112c61144b194112c68844)]
def layer1_1:Layer:=[([1],0x1a3600188d60063350018d52006346800a8c6006b31001ad42006b46000b0b4006c4c801b116002c68801b194002c68800)]
def layer1_2:Layer:=[([1,3],0x1ab08028ab200a3a88028d52006354800aa3200ab88802ad42006b50800b1a200ac4c801b132002c68801b1a2002c68807),
([1,6],0x1d8880595a20163a50048ea2012346802b1a2016b85004ae22012b46002b194012c68804b11600ac68803b194006c68801)]
def layer1_3:Layer:=[([1,3,5],0x1d8880295a200a3a50018ea20063a8817b1a200ab85001ae22006b88817b194006c68801b1a205ec68800b194046c68811),
([1,3,6],0x1d8880695a201a3a88058ea2012354801b1a201ab88805ae22012b50801b1a2016c68804b132006c68803b1a2002c68811),
([1,3,12],0x2c6880995320225688088d5201a354802b132022c68808ad4201ab50802b1a201ec4c805b116006c68805b194006c68811),
([1,6,6],0x1d8880b95a202e3a500a8ea202a346807b1a202eb8500aae2202ab46007b19402ac6880ab11601ec61112b19400ec68803),
([1,6,10],0x2c6880f953203a56880e95a2036346808b13203ac6880eb1a2036b46008b1a2032c4c80ab116016c6880ab194016c68804),
([1,6,24],0x11ae00f46c603e3a500f8ea203e346809a8c602eb3100ead4203aa2e006b0b403ac4c80ea8c601ac6880bb19401ac68806)]
def layer1_4:Layer:=[([1,3,5,6],0x1d8880195a20063a50008ea20023a882bb1a2006b85000ae22002b8882bb194002c68800b1a20aec6112db1940b6c6882d),
([1,3,5,10],0x2c6880695a201656880495a200e3a882bb1a2016c68804b1a200eb8882bb1a200ac68832b1a20aec68800b194096c68825),
([1,3,5,24],0x2b88808b1a20223a50068ea201a3a882bb1a201eb85005ae22016b8882bb194016c68805b1a20aec68801b194096c68825),
([1,3,6,6],0x1d8880a95a202a3a88098e844ba354832b1a202ab88809ae044bab50832b1a2026c6112eb1320cac61126b1844b6c6812c),
([1,3,6,10],0x2c6880e953203656880d95a2032354803b132036c6880db1a2032b50803b1a202ec4192eb132002c6112eb1a2002c6812e),
([1,3,6,12],0x2c6881295a20465688108ea2036354805b1a2046c68810ae22036b50805b1a203ec6880bb13200ac68809b194002c68825),
([1,3,6,24],0x2b88814b1a20523a88128ea203a354806b1a204eb88811ad42036b50804b1a2046c4c80db132012c6880ab1a2006c68825),
([1,3,12,12],0x2c6881695320565688158d5204e354807b132056c68815ad4204eb50807b08689ac4c80fb1160cac6880fb1940cac68825),
([1,3,12,20],0x2b88819b1a2066c688188d52052354808b1a205eb88815ad42046b46005b1a2056c4c811b116016c68810b19400ec68825),
([1,3,12,48],0x1ab08168ab20663a88196a52049a86806aa32066b888196ac2049aa6006b1a205ac4c812b11601ac68812b19401ac68825),
([1,6,6,10],0x2c6881b95a206a56883382b44ba346815b1a206ac68833a2344bab46015b0344b6c0d12cb11603ec61126b194026c6112e),
([1,6,6,24],0x2b8881db1a20763a501b8ea206e346816b1a2072b8501aae2206aa2e013b19406ac6881aa8c604ec61126b19402ac6880a),
([1,6,10,12],0x2c6881f951607a56501e95a207a346817b11607ac6501eb1a207ab46017b0168b6c0992db11602ec0d12db19402ec6880b),
([1,6,10,18],0x2b50821b132086c68821b1a2082346818aa3207ab8881ea1a84bab46010b1a207a88992eb11604288d12eb194042c6880c),
([1,6,10,20],0x2b85023b1a208dd8502195a2086346819b1a208ab3101aae2207ab2a011b19407ac4c81ab116046c68833ae14036c6880d),
([1,6,10,48],0x1a3601d8a9608e3a50238d52085a32814aa1608eb85023ad42085a36014b1a207ec4c81bb11604ac6881bb19404ac6880e)]
def layer1_5:Layer:=[([1,3,5,6,10],0x2c6880495a200e56880295a20063a8844b1a200ec68802b1a2006b88844b1a2002c41947b1a2112c61147b19411ac68147),
([1,3,5,6,24],0x2b88806b1a201a3a50048ea20123a8844b1a2016b85003ae2200eb88844b19400ec68803b1a2112c61146b19411ac68846),
([1,3,5,10,12],0x2c6880995a202256500795a201e3a8844b1a2022c65007b1a201eb88844b19412ec6884bb1a2112c68800b1940fac6883e),
([1,3,5,10,18],0x2b8880db1a2036c6880cb1a202e3a8844b1a202ab88807a98851eb88844b1a201ea81947b1a2112c68801b1940faa8c147),
([1,3,5,10,20],0x2b8500fb1a203dd8500c95a20323a8844b1a203ab8504bae2201eb88844b19401ec6884bb1a2112c68802b1940fac6883e),
([1,3,5,10,24],0x2c68812b1a204656880f95a20363a8844b1a2042c6880eb1a202ab88844b1a2022c6884bb1a2112c68803b1940fac6883e),
([1,3,5,10,48],0x2c6881395a204a3a500f8ea20363a8844b1a204ab8500fae22036b88844b1a2026c6884bb1a2112c68804b1940fac6883e),
([1,3,5,24,24],0x2b88814b1a20523a50138ea204e3a8844a888cfeb85010ae2204296a04bb194042c68810a62612ec68805b1940fac6883e),
([1,3,5,24,40],0x2c6881595a20523a50128ea204a3a8844b1a2052b85012ae2204ab88844b194046c68811b1a2112c68806b1940fac6883e),
([1,3,6,6,12],0x2c6881795a205a0aca478e8451e35484bb1a205a88ca47ae0451eb5084bb032916c0d146b13212ec6113fb18291ec68145),
([1,3,6,6,24],0x2b88819b1a20663a88178e8451e35484bb1a2062b88816ae0451eb5084bb1a205ac61147b13212ec6113fb18451ac68145),
([1,3,6,10,12],0x2c6881c953206e56881b95a206a35480ab13206ec6881bb1a206ab5080ab01691ac09946b132002c0d146b1a2002c68147),
([1,3,6,10,18],0x2b5081db132076c6881db1a053635480baa3206ab8881aa1a851eb50801b1a206a889947b13200688d147b1a2006a8c147),
([1,3,6,10,20],0x2c68822b1a2086c6882095a207635480db1a207ec6881eae2206ab50807b1a206ec41947b13200ec61147b1a200ac68147),
([1,3,6,10,48],0x2c68823953208a5688228d5207635480cb13208ac68822ad42076b5080cb1a2072c41947b132012c61147b1a2012c68147),
([1,3,6,12,12],0x2c6882494b41320a5a478ea207a354810b0b4132885a47ae2207ab50810b0868fec05a46b11612ec0ca45b08691ec6883e),
([1,3,6,12,20],0x2b88827b1a209ec688268ea2082354811b1a2096866247ae2206eb50808a21691ec6881bb13202288ca47b194006c6883e),
([1,3,6,12,24],0x2c6882ab1a20a65688278ea208a354812b1a20a2c68825ae2207eb5080eb0b4132c4c81bb11601ec68816b19400ec6883e),
([1,3,6,12,48],0x2c6882b95a20aa3a88278ea2085c5480fb1a20aab88827ae22085d5080fb1a2092c6881cb132026c68817b194012c6883e),
([1,3,6,24,24],0x2b8882cb1a20b23a882b8ea208e354813a888cfeb88828ad4207aa6604bb1a20a2c4c81eaa1612ec68818b1a2016c6883e),
([1,3,6,24,40],0x2c6882d95a20b23a882a8d5208a26680fb1a20b2b8882aad4208aa6600fb1a20a6c4c8205616032c68819b1a201ac6883e),
([1,3,12,12,20],0x2c6882e36341308b1a478d520b2354814a44691a911a45ad420a2b46010b0868fe98d04cb11612e885a47a60691ec6883e),
([1,3,12,12,48],0x2c6882f95320ba56882e6a520ada86813b1320bac6882e6ac20adaa6013b0868fec4c824b11612ec68824b19412ec6883e),
([1,3,12,20,24],0x2b50830b1320c2c688308d520b6354815a428d1a90e246ad42096b4600aa44691ac4c825b11602ac68825b19402ac6883e),
([1,3,12,20,36],0x1d8883095a20c088ea478d520a6346811b1a20c08ae247ad420a6b4601122c691ec4c829b116046c68826b19402ec6883e),
([1,3,12,20,40],0x2c688318ab20ba56883089d20aa266812b1320c2b8882ead420aab46012363413254c8279516036c68827b194036c6883e),
([1,6,6,10,24],0x2c68834b1a20ce56884c82b451e34682eb1a20cac6884ca23451ea2e028b03451ac0d145aa1607ac6113fb19405ac61147),
([1,6,6,10,48],0x2c6883595a20d256884c82b451da3282cb1a20d2c6884ca23451da3602cb03451ac0d145b116092c6113fb19405ec61147),
([1,6,6,24,24],0x11ae03546c60d63a50358ea20d634682fa888cfeb85032ae220caa2e018b1940cac68832a8c6062c6113fb194062c68818),
([1,6,6,24,40],0x2c6883646560d63a50348ea20d118e82b46c60d6b85034ae220d11ae02bb1940cec6883346c608ec6113fb194066c68819),
([1,6,10,12,18],0x2c6883ab1320e6c68839b1a20e2346830b1320dec68837a1a851eb46025b01691a889947b11606e88d147b19406ec6881a),
([1,6,10,12,48],0x1a3603695160ea56503a95a20e9a3282db1160eac6503ab1a20e9a3602db01691ac09946b116072c0d146b194072c6881c),
([1,6,10,18,34],0x1ab08388ab20e23a8838423a51e346826aa320e2b8883842b851eb46026b1a20e10b1947b1160998b1147b19409ac6814d),
([1,6,10,18,36],0x2b8883bb1a20ee3350338ea20e232a829aa320eab88839a1a851eb46027b1a20e6889947b11609e88d1478e94082c6881d),
([1,6,10,20,24],0xd6a03b56160edd8503b95a20ee346831a8c6132b3104cad420de96a01fb0b40dec4c84caa1607ec6884cae1407ec6881f),
([1,6,10,20,40],0x2c6883c88d60d1ca503b8ab20ea22e82a56160eeb31034ae220eab2a02ab0b40e654c84c8a9608ac6884cae1408ac68821)]
def layer1_6:Layer:=[([1,3,5,6,10,12],0x2c6880195a200256505a95a216a3a8849b1a2002c6505ab1a216ab88849b01692ec0994bb1a2126c0d14bb190932c6814c),
([1,3,5,6,10,18],0x2b88803b1a200ec6885bb1a054a3a8849b1a200ab8885aa1a8532b88849b1a216a88994cb1a212688d14cb19412ea8c14c),
([1,3,5,6,10,20],0x2b85005b1a2015d8505b95a216e3a8849b1a2012b2224cae2216ab88849b19416ac4194cb1a2126b80a4cae10932c6814c),
([1,3,5,6,10,24],0x2c68808b1a201e56880595a200e3a8849b1a201ac68804b1a200ab88849b1a2002c4194cb1a2126c6114cb19412ec6814c),
([1,3,5,6,10,48],0x2c6880995a20223a50058ea200e3a8849b1a2022b85005ae2200eb88849b1a2006c4194cb1a2126c6114cb19412ec6814c),
([1,3,5,6,24,24],0x2b8880ab1a202a3a50098ea20263a8849a888d12b85006ae2201a96a050b19401ac68806a626142c6114bb19412ec6884b),
([1,3,5,6,24,40],0x2c6880b95a202a3a50088ea20223a8849b1a202ab85008ae22022b88849b19401ec68807b1a2126c6114bb19412ec6884b),
([1,3,5,10,12,18],0x2c6880eb1a217ac6885db1a21723a8849b1a2036c6880ca988532b88849b194142a8194cb1a2126c6885ab19410ea8c14c),
([1,3,5,10,12,24],0x2c68810b1a203e56505e95a217a3a8849a118d32c6500db1a2036b88849a214d32888b4cb1a2126c68800b19410ec68843),
([1,3,5,10,12,48],0x2c6881195a204256500e95a203a3a8849b1a2042c6500eb1a203ab88849b194142c68850b1a2126c68801b19410ec68843),
([1,3,5,10,18,24],0x2b88814b1a2052c68813b1a204a3a8849a818d2eb8880da83852eb88849b1a2036a1194bb1a2126c68802b19410ea8c14c),
([1,3,5,10,18,34],0x1d8881295a204a3a885c423a5323a8849b1a204ab8885c42b8532b88849b1a21710b194cb1a2126c68152b19410dab014c),
([1,3,5,10,18,36],0x2b88815b1a20563a50508ea21723a8849b1a204eb8885da988532b88849b1a2176a8194cb1a2126c6885bb19410ea8c14c),
([1,3,5,10,18,40],0x2c68817b1a205ac6881595a204a3a8849b1a2052b8880ea988532b88849b1a217aa8194cb1a2126c68803b19410ea8c14c),
([1,3,5,10,20,24],0x2b85018b1a2061d8501595a20563a8849a8c6146b85050ae22036b88849b194036c68850b1a2126c68804b19410ec68843),
([1,3,5,10,20,40],0x2c6881ab1a2065ca501595a204e3a8849b1a2062b85050ae2203ab88849b19417ac68850b1a2126c68805b19410ec68843),
([1,3,5,10,24,24],0x15318514298d3256881995a205a3a8849a888d12a31851a818d2e96a050a118d32a10b4aa888d32c68806b19410ec68843),
([1,3,5,10,24,40],0x2c6881b421ad3256881895a20523a88494298d32c68818b1a2052b88849b1a203d0b0b4cb1a2126c68807b19410ec68843),
([1,3,5,10,24,48],0x2c6881cb1a206e56881a95a205e3a884954c6146b85018ae22052b88849b1a2042c68850b1a2126c68808b19410ec68843),
([1,3,5,10,48,48],0x1a22c4495a20723a50198ea205998a850b1a2072b85019ae220599aa050b1a2046c68850b1a2126c68809b19410ec68843),
([1,3,5,24,24,40],0x111634b4458d2a3a501c8ea20723a8849a888d10ab185146c614696a05022a8d310a634c4688d32c6880ab19410ec68843),
([1,3,5,24,40,48],0x110ec4b444ad2e3a501b8ea206e3a88494458d2eb8501bae2206eb88849b19406ec6881bb1a2126c6880bb19410ec68843),
([1,3,6,6,12,24],0x2c6881fb1a207a0aca4c8e84532354850b1a207688ca4cae04532b50850b03292ac0d14bb132142c61144b182932c6814a),
([1,3,6,6,12,48],0x2c6882095a207e0aca4c8e84532354850b1a207e88ca4cae04532b50850b03292ac0d14bb132142c61144b182932c6814a),
([1,3,6,6,24,24],0x2b88821b1a20863a88208e84532354850a888d12b8881dae04532a66050b1a2076c6114caa16142c61144b18452ec6814a),
([1,3,6,6,24,40],0x2c6882295a20863a881f8e84532354850b1a2086b8881fae04532b50850b1a207ac6114cb132142c61144b18452ec6814a),
([1,3,6,10,12,18],0x2c68825b132092c68824b1a054a354812b13208ec68823a1a8532b50802b01692e88994cb13216a88d14cb1a216aa8c14c),
([1,3,6,10,12,20],0x2c68827b1a2182c6885f95a2092354814b1a209a86624cb1a208eb5080da216932c0994bb13200288ca4cb19416ac6814c),
([1,3,6,10,12,48],0x2c68828953209e56882795a2096354813b13209ec68827b1a2096b50813b01692ec0994bb132006c0d14bb1a2006c6814c),
([1,3,6,10,18,36],0x2b8882ab1a20aac68829b1a054a35485caa32096b88824a1a8532b50803b1a209288994cb13200e88d14cb1a216ea8c14c),
([1,3,6,10,20,20],0x1d31051b1a20ad8a624c95a20a6354816acc4146b22244ac1892eb46050a198932c4194cb13201ab10a4aac88932c6814c),
([1,3,6,10,20,24],0x2c6882db1320b2c6882c95a20aa354817a8c6146b31051ad4208eb5080cb1a209ac4194cb132012c6114cb1a2012c6814c),
([1,3,6,10,20,36],0x2c6882e95a20b1886a4c8ea209235485eb1a20b18a624cae22092b5085eb1a217ec4194cb13201d8b0a4c761416ec6814c),
([1,3,6,10,20,40],0x2c6882f95320ae56882c8ab209627480eb1320b2c6882bae22096b5080eb1a2182c4194c9532016c6114cb1a2016c6814c),
([1,3,6,10,20,48],0x2c68830b1a20bec6882e8ea20aa354815b1a20b5d31051ad42092b5085db1a209ec4194cb132022c6114cae14016c6814c),
([1,3,6,10,48,48],0x1a22c4495320c25688308d520a5a86850b1320c2c68830ad420a5aa6050b1a20a2c4194cb132026c6114cb1a2026c6814c),
([1,3,6,12,12,48],0x2c6883194b41460a5a4c8ea20adc54819b0b4146885a4cae220add50819b086912c05a4bb116142c0ca4ab086932c68843),
([1,3,6,12,20,24],0x2b88833b1a20cec688328ea20ba35481ba428d2e90e24bae2209ab4600da44692ec68826b11603688ca4cb19400ac68843),
([1,3,6,12,20,36],0x1d8883295a20c888ea4c8ea217e35480fb1a20c88ae24cae2217eb5080f22c6932c6885fb13203d8b0a4cb19094ac68843),
([1,3,6,12,20,40],0x2c68835b1a20d25688328ea20b2354818b1a20ce86624cae2209eb50810a216932c68860951617a88ca4cb19400ec68843),
([1,3,6,12,24,24],0xd5185122a8d325688348ea20c235481ca888d1290a34ba546146a66050a444d2a84634ca508d32c6881db19401ac68843),
([1,3,6,12,24,40],0x2c68836222ad325688338ea20b626681822a8d32c68833ae220b6a6601822c4d32c4c85fb116172c6881eb19401ec68843),
([1,3,6,12,24,48],0x2c68837b1a20da5688358ea20bdc5481a3546146b88833ad420b1566015b0b4146c4c827b11603ac6881fb194022c68843),
([1,3,6,12,48,48],0x1a22c4495a20de3a883471520ada86850b1a20deb8883475420adaa6050b1a20c6c68828b132046c68820b194026c68843),
([1,3,6,24,24,40],0x111634b4458d2a3a88378d520c2266819a888d10ab185146c6146a6605022a8d310a634c4688d32c68821b1a202ac68843),
([1,3,6,24,40,48],0x110ec4b444ad2e3a88368d520b94668134458d2eb88836ad420b9566013b1a20dac4c82e561604ec68822b1a202ec68843),
([1,3,12,12,20,48],0x2c6883836341448b1a4c6a520dda8681ca44692e911a4a75420d1d46016b08691298d051b116142885a4ca606932c68843),
([1,3,12,12,48,48],0x1a22c4495320e25688386a520c5a86850b1320e2c688386ac20c5aa6050b086912c4c831b116142c68831b194142c68843),
([1,3,12,20,24,36],0x2b88839b1a20e488ea4c8d520da34681ba428d2c8ae24cad420ceb4601422c6932c4c833b116052c68832b19404ac68843),
([1,3,12,20,40,48],0xb5605131561463a883951d20d5466817aa320e4d7105175420d5d46017363414654c835951605ec68835b19405ec68843),
([1,6,6,10,24,24],0x15318514298d3256885182b4532346838a888d12a31851a818d2ea2e01da118d32a10b4aa888d32c61144b194076c6114c),
([1,6,6,10,24,40],0x2c6883a421ad3256885182b453142e8344298d32c68851a23453152e034b03452d0b0b4c56160a6c61144b19407ac6114c),
([1,6,6,10,24,48],0x2c6883bb1a20ea56885182b453117283754c6146c68851a2345311ae030b03452ec0d14aaa160aec61144b19407ec6114c),
([1,6,6,10,48,48],0x1a22c4495a20ee56885182b4531a32821b1a20eec68851a234531a36021b03452ec0d14ab1160c6c61144b194082c6114c),
([1,6,6,24,40,48],0x110ec4b444ad2e3a503a8ea20e918e8284458d2eb8503aae220e91ae028b1940eac6883a46c60a2c61144b19408ac68822),
([1,6,10,12,18,20],0x2b8883eb1a20fac6503db1a20f6346839b1a20f2b0624bac2852eb46026a21693288994cb11609ab1114bb19408ec68823),
([1,6,10,12,18,34],0x2c6883f95320f656883d423a532346832b1320f6c6883d42b8532b46032b01692d0b194cb11617d8b114cb19417ec68152),
([1,6,10,12,18,36],0x2c6884094b40fa066a4c95a20f632a833b1320fac6503da1a8532b46033829693288994cb1161820aca4c9594092c68824),
([1,6,10,12,18,48],0x1a3603ab132102c68840b1a20fda32836aa320fab8883ea1a8531aa602eb01692e88994cb11609e88d14cb19409ec68825),
([1,6,10,18,36,40],0x2c6884188d61463350518d520f616a82daa32102b88840a1a8532b4603594b40fa88994c8a960b288d14c8e940b2c6882a),
([1,6,10,20,40,48],0xb5605150d614599504089d210118e82f46c6101d31051ad421019aa02fb0b410254c8518a960bec68851ae140bec6882f)]
def layer1_7:Layer:=[([1,3,5,6,10,12,24],0x2c68800b0b40b656882e95940ba3a8817a118c6ac65028b1a20a2b88817a214c6a888b1ab0a60a2c0d119b19086ac6811a),
([1,3,5,6,10,12,48],0x2c6880195a200256502895a20a23a8817b1a2002c65028b1a20a2b88817b016866c09919b1a205ec0d119b19086ac6811a),
([1,3,5,6,10,18,24],0x2b88834b1a20d2c68829b1a04823a8817a818c66b88828a838466a70828b1a20a2a11919aa320a288d11ab194066a8c11a),
([1,3,5,6,10,18,40],0x2c68836b1a20d6c68829b1a048227482ab1a20d2b88828a1a846ab88817b1940ba88991a94a60b288d11ab194066a8c11a),
([1,3,5,6,10,20,24],0x2b85037b1a20ddd8502995a20a63a8817a8c607eb2221aae220a2b88817b1940a2c4191ab1a205eb80a1aae1086ac6811a),
([1,3,5,6,10,20,40],0x2c68802b1a20e1d8502995a20a63a8817b1a20deb2221aae220a2b88817b1a20bac4191ab0b40aeb80a1aae1086ac6811a),
([1,3,5,6,10,24,24],0x153181f4298c6a56883895a20d63a8817a888c4aa3181fa818c6696a01ea118c6aa10b18a888c6ac6111ab194066c6811a),
([1,3,5,6,10,24,40],0x2c68803421ac6a56883795a20d227482c4298c6ac68837b1a20d2a7082cb0b40b50b0b1ab0a60aac6111ab194066c6811a),
([1,3,5,6,10,24,48],0x2c68839b1a200e56880295a20da3a881754c607eb85037ae220d2a7082bb1a2002c4191ab1a205ec6111ab194066c6811a),
([1,3,5,6,10,48,48],0x1a22c1295a20e63a50388ea20d598a81eb1a20e6b85038ae220d59aa01eb1a2006c4191ab1a205ec6111ab194066c6811a),
([1,3,5,6,24,24,40],0x11163194458c623a50398ea20e63a8817a888c48ab181f46c607e96a01e22a8c690a631a4688c6ac61119b194066c68819),
([1,3,5,6,24,40,48],0x110ec19444ac663a50038ea200e3a88174458c66b85003ae2200eb88817b19400ec68803b1a205ec61119b194066c68819),
([1,3,5,10,12,18,20],0x2b8502cb1940b2b8502a76220ae3a8817b1a20ea96221aa98846ab88817a60686aa8191ab1a205eb85028a63086aa8c11a),
([1,3,5,10,12,18,24],0x2a8c82eaa320b656502c95a20b23a8817a818c66c6883aa838466b88817a214c6aa11919aa160a2c68828b194046a8c11a),
([1,3,5,10,12,18,48],0x2c6883bb1a20b2c6882bb1a20aa3a8817aa320bab8502ca98846ab88817b19407aa8191ab1a205ec68828b194046a8c11a),
([1,3,5,10,12,24,40],0x2c6883c222ac6a1ad02d8ab20b63a881722a8c6a98d02daa320b6b8881722c4c690b0b1ab110c82c2d02db194046c68811),
([1,3,5,10,12,24,48],0x2c6883db1a20f256502c95a20b23a8817a118c6a98d02eaa320b8d6a02ca214c6a888b1ab1a205ec68800b194046c68811),
([1,3,5,10,12,48,48],0x1a22c1295a20f656503b95a20ed98a81eb1a20f6c6503bb1a20ed9aa01eb19407ac6881eb1a205ec68801b194046c68811),
([1,3,5,10,18,24,34],0x2b8883eb1a20fa3a882a423a46a3a8817a818c65d8882c42b846957082895a20b10b191a56320a2c68120b194045ab011a),
([1,3,5,10,18,24,36],0x2b8883fb1a20fe3a501e8ea20aa3a8817a818c65d8502ca838466b8881795940b2a11919b1a205ec68829b194046a8c11a),
([1,3,5,10,18,24,40],0x2c68840421ac6ac6883fb1a20fa3a88174298c6958c82ea838466b88817aa320b50b0b1a56160a2c68834b194046a8c11a),
([1,3,5,10,18,36,40],0x2c6884188d607e3a501e72a20b147482bb1a20feb8882ba98846ab88817b1a20b2a8191ab1a205ec68829b194046a8c11a),
([1,3,5,10,18,40,40],0x143581f888ac4a23581f881ac6616a81e421ac6ab8883ba98846ab88817811ac6a214b18888ac6ac68835b194046a8c11a),
([1,3,5,10,18,40,48],0x133601f50d607ec688418ea20fa3a8817b1a2102b8882ca98846ab88817b1a20b2a8191ab1a205ec68836b194046a8c11a),
([1,3,5,10,20,24,40],0x2c68842421ac69d8504195a20fe3a88174298c6ab8501e56320baa6602ca6340b50b0b1aa6260aac68837b194046c68811),
([1,3,5,10,20,40,40],0x143581f888ac4a23581f881ac6616a81e421ac6ab8501eae220eeb88817811ac6a214b18888ac6ac68838b194046c68811),
([1,3,5,10,20,40,48],0xb5601f50d607dca503f8ea20fe3a8817b1a210ab8501eae220b2b88817b1940b2c6881eb1a205ec68802b194046c68811),
([1,3,5,10,24,40,48],0x110ec19444ac6656884295a21023a88174458c66c68842b1a2102b88817b1a20f10b0b1ab1a205ec68803b194046c68811),
([1,3,5,10,24,48,48],0x1a22c12443b064a7601f45d807d98a81e445706086ac1a419b069162c1ab1a20f6c6881eb1a205ec68839b194046c68811),
([1,3,6,6,12,24,24],0xd5181f22a8c6a0aca1a8e8446a35481ea888c4a90a319ae0446aa6601ea444c6284631aa508c6ac61112b18286ac68118),
([1,3,6,6,12,24,40],0x2c68804222ac6a0aca1a8e8446a35481e22a8c6a88ca1aae0446ab5081e22c4c6ac0d119b1160aac61112b18286ac68118),
([1,3,6,6,12,24,48],0x2c68805b1a20120aca1a8e8446a35481e354607e88ca1aae0446ab5081eb032862c0d119b13207ac61112b18286ac68118),
([1,3,6,6,12,48,48],0x1a22c1295a20160aca1a8e84469a8681eb1a201688ca1aae04469aa601eb032862c0d119b13207ac61112b18286ac68118),
([1,3,6,6,24,24,40],0x11163194458c623a88058e8446a35481ea888c48ab181fae0446aa6601e22a8c690a631a4688c6ac61112b184466c68118),
([1,3,6,6,24,40,48],0x110ec19444ac663a88048e8446a35481e4458c66b88804ae0446ab5081eb1a2012c6111ab13207ac61112b184466c68118),
([1,3,6,10,12,18,20],0x2b8882eb1a20bab8882db1a048235483eb1a201ab06219ac28466b50828a21686a88991ab1320a2b11119ae140a2a8c11a),
([1,3,6,10,12,18,36],0x2c68843b1a201e066a1ab1a0481c5482c95a20bab8882da1a846ab50834829686a88991ab1160ba0aca1ab1a20aea8c11a),
([1,3,6,10,12,18,48],0x2c68844b13210ec68843b1a0481a9482aaa320bab8882ea1a846ab50829b01686688991ab1320a288d11ab1a20a2a8c11a),
([1,3,6,10,12,20,24],0x2c68808b1320b656882e95a201e354840a428c6690e219b1a201ab5083aa446866888b1ab1160a288ca1ab1940a2c6811a),
([1,3,6,10,12,20,48],0x2c68809b1a20bac6882d95a210e35483fb1a202286621aae220b9d4602ca21686ac09919b13200288ca1ab1940a2c6811a),
([1,3,6,10,12,48,48],0x1a22c12953202656880995a2111a8681eb132026c68809b1a2111aa601eb016866c09919b132006c0d119b1a2006c6811a),
([1,3,6,10,18,36,36],0x1c3501f8cd407e322a128c1a86634681eaa32111886a1aa1a846ab50835819a86a88991ab1320d6314a188c8a86aa8c11a),
([1,3,6,10,18,36,40],0x2c6884588d607e33501fb1a048147482baa3210eb88843a1a846ab50836b1a201e88991ab1320a688d11ab1a20a6a8c11a),
([1,3,6,10,20,20,40],0x1d3101fb1a20298a621a8ab211227483bacc407eb22212ac18866b4601ea19886ac4191a95320e2b10a18ac8886ac6811a),
([1,3,6,10,20,24,36],0x2c6880bb1a2119886a1a8ea210e35482ca8c607d8a621a76220bab4602c95a20bac4191ab1320dd8b0a1a76140a6c6811a),
([1,3,6,10,20,24,48],0x86ac1ab13202ec6880b95a211635484122a70688ad41aa9c20b6a6602ab1a2022c4191aaa160dec6111aae140dec6811a),
([1,3,6,10,20,36,48],0x190ac1995a202d912a198ea201e35482bb1a202d916219ae2201eb5082bb1a20b6c4191ab13200d8b0a1a76140a6c6811a),
([1,3,6,10,20,40,48],0xb5601f50d607e56880b89d210e27482bb13202dd3101fad4210eb5082bb1a20bac4191a953200ac6111ab1a200ac6811a),
([1,3,6,10,20,48,48],0x1a22c122d5807d90ac19655807da8681e21ab069915418611b069942c1ab1a2026c4191ab1320e6c6111aae140e2c6811a),
([1,3,6,12,12,48,48],0x1a22c1294b407e0a5a1a8ea2029a8681eb0b407e885a1aae22029aa601eb08684ac05a19b11607ac0ca18b08686ac68811),
([1,3,6,12,20,24,36],0x2b88847b1a211c88ea1a8ea20b635483ca428c648ae21a76220ba96a02d22c686a56882ea6260b58b0a1ab190882c68811),
([1,3,6,12,20,24,40],0x2c6880c222ac6ac688478ea202e35484222a8c6a90e219ae2202296a02e22c4c6ac4c82db1160aa88ca1ab1940d2c68811),
([1,3,6,12,20,40,40],0xc5581f888ac4a10ab19855607e26681e222ac6a86621aae22026b5083d8454c62046b1a850ac6a88ca1ab1940d6c68811),
([1,3,6,12,20,40,48],0xb5601f315607e3a88478ea2119466841b1a203286621aae220b9d4602ca21686ac6882e95160b288ca1ab1940dac68811),
([1,3,6,12,24,40,48],0x110ec19444ac6656880c8d5202d46683f4458c66c6880cad4202d56603f22c4c6ac4c82db1160aac68804b19400ec68811),
([1,3,6,12,24,48,48],0x1a22c12443b064a7601f45d807da8681e445706086ac1a419b069162c1ab0b407ec4c809b1160eec68805b1940e6c68811),
([1,3,12,12,20,48,48],0x1a22c122d5807d90ac19655807da8681e21ab069915418611b069942c1ab08684a98d01fb11607a885a1aa60686ac68811),
([1,3,12,20,24,36,40],0x2c6880d842ac6610ea198d5203234684022a8c688ae21aad42032b460408456866c4c847b1160fac68847b1940fac68811),
([1,6,6,10,24,40,48],0x110ec19444ac6656881f82b446918e8094458c66c6881fa2344691ae009b0344650b0b1a46c6112c61112b194012c6111a),
([1,6,6,10,24,48,48],0x1a22c12443b064a7601f82b4469172805445706086ac1a419b069162c1ab034466c0d118aa1602ac61112b194016c6111a),
([1,6,10,12,18,20,24],0x2b4600eb11603ac6500eb1a203a34680da11706a86541aa1a306ab46006a446866a11919b11601ab11119b19401ac68806),
([1,6,10,12,18,20,34],0x2b88849b1a2126c68848423a46a346847b1a203ab0621942b8469d4602ea2168690b191a95160b98b111aae140b6c68120),
([1,6,10,12,18,20,40],0x2c6880f811ac6ac65049b1a212622e80cb11603ab06219ac28466b460088294c6a0a8b1a951601eb11119b1940bac6882e),
([1,6,10,12,18,34,48],0x1a06c198ab21263a8849684a465a8682daa32126b888496858465aa602db0168650b191ab1160b58b111ab1940b6c68120),
([1,6,10,12,18,36,48],0x1a3601f94b403e066a1a8ea212598a80bb13203eb85049a1a8469aa600b829686a88991ab1160ba0aca1a959410ec68843),
([1,6,10,18,36,40,48],0x86a51a222746888d51a8d52120c6a84554c603dd3100fa1a8469aa604694b403e88991a8a9611a88d11a8e9411ac68845)]
def layer1_8:Layer:=[([1,3,5,6,10,12,24,48],0x2c6882db0b407650ca40943450217502fa118c2a98d01eaa32078d6a01ca214c2a888b0ab0a6062c0d109b19082ac6810a),
([1,3,5,6,10,12,48,48],0x1a22c0295a20b582a53b61194ed98a80eb1a20b582ac3b611b0ed9aa00eb016826c09909b1a201ec0d109b19082ac6810a),
([1,3,5,6,10,20,40,48],0xb5600f50d603d99503389d20cd99501bb1a20cab2220aac44502b5081bb032902c4190ab0b406eb80a0aae1082ac6810a),
([1,3,5,6,10,24,40,48],0x110ec09444ac2656883295a20c0c6a82f4458c26c68832b1a20c0d6a02fb0b40750b0b0ab0a606ac6110ab194026c6810a),
([1,3,6,6,12,24,40,48],0x110ec09444ac260aca0a8e8442946682f4458c2688ca0aae0442956602f22c4c2ac0d1092ac60d2c61102b18282ac68108),
([1,3,6,6,12,24,48,48],0x1a22c02443b0260aca0a8e84429a8680e445702086ac0a419b029162c0ab032822c0d109b1160aec61102b18282ac68108),
([1,3,6,10,12,18,20,24],0x286a13ca2264f288d13cb1a0441474830a11702a86540aa1a302aa66018a446826a11909aa16062b11109b1a20aaa8c10a),
([1,3,6,10,12,18,36,40],0x2c68835842ac2610ea09b1a044147481b1622cf858ca3ea1a842ab5082684568260a8b0a9422cfa0aca0a94328faa8c10a),
([1,3,6,10,12,20,24,48],0x86ac0aa6260e698d03995a20d547483222a70288ad40aa1a84f2a6601aa446826888b0aa62607a88ca0aa63407ac6810a),
([1,3,6,10,12,20,48,48],0x1a22c022d5803d90ac090d194e9a8680e21ab029915408611b029942c0aa21682ac09909b1160a688ca0a60ab0eec6810a),
([1,3,6,10,20,20,40,40],0x143580f888ac098a620a881ac2626680e421ac2ab22202ac18826b4600e811ac2a214b08888ac2ab10a08ac8882ac6810a),
([1,3,6,10,20,24,36,48],0x190ac09b1a20d9912a098d520cd98a81e22a702991620915a30f8b15441a6340e6c4190ab1320c98b0a0a66c40cec6810a),
([1,3,6,12,20,24,40,48],0x110ec09444ac263a88378ea20d94668304458c248ad40aa5a80e48a9c4022c4c2a98983922a8d0288ca0ab1940c2c68801),
([1,3,12,20,24,36,40,48],0x86a50a222742888d50a6a520dda8682e4458c259162096ac20ddaa602e84568262ac83756160c23a883776140c2c68801),
([1,6,10,12,18,20,24,34],0x156603956160e5d85039423a429a86837a11702a86540aa1a302856a13ca4468250b190a16264f18b110a16344f2c68110),
([1,6,10,12,18,20,40,48],0x1846c0a811ac299b10396ac20e518e836a8c60e18a540a62a3029d460358294c2a0a8b0a95160d6b11109a6340daa8c836)]
def layer2_2:Layer:=[([1,2],0x1ab08028ab200a3a88028d50406354801aa3200ab88802ad40406b50801b1a200ac4c101b132006c68101b1a2006c68800)]
def layer2_3:Layer:=[([1,2,3],0x1ab08008ab20023a88008d5043235480caa32002b88800ad40432b5080cb1a2002c4c10cb132032c6810cb1a2032c68109),
([1,2,5],0x1d8880495a20123a88038ea200a3a880eb1a2012b88803ae2200ab8880eb1a200ec68802b1a203ac68801b194026c6880c),
([1,2,12],0x2c68807953201a5688068d50412354804b13201ac68806ad40412b50804b1a2016c4c103b13200ec68103b1a200ec68800)]
def layer2_4:Layer:=[([1,2,3,12],0x2c6880295320065688018d50456354815b132006c68801ad40456b50815b1a2002c4c115b132056c68115b1a2056c68112),
([1,2,5,6],0x1d8880495a20123a88038ea045e3a8817b1a2012b88803ae2045eb88817b1a200ec68117b1a205ec61112b19404ac68115),
([1,2,5,10],0x2c68807953041a5688068ab045e3a8817b13041ac68806aa3045eb88817b1a2016c41912b1a205ec68117b19404ac4c115),
([1,2,5,12],0x2c6880a95a20265688088ea201a3a8817b1a2026c68808ae2201ab88817b1a2076c68805b1a205ec68803b19404ac68815),
([1,2,5,24],0x2b8880cb1a20323a880a8ea201e3a8817b1a202eb88809ad4041ab88817b1a2026c4c106b1a205ec68804b19404ac68815),
([1,2,12,12],0x2c6880d953207a56881e8d5042e35480bb13207ac6881ead4042eb5080bb08684ec4c11db132076c6811db1a2076c68800),
([1,2,12,20],0x2b88810b1a2042c6880f8d5043235480cb1a203ab8881ead40426b50809b1a207ac4c109b132026c68108b1a2022c68801),
([1,2,12,48],0x1ab080d8ab20423a88106a50429a9480aaa32042b888106ac0429ab080ab1a2036c4c10ab13202ac6810ab1a202ac68802)]
def layer2_5:Layer:=[([1,2,3,12,12],0x2c68800953209e5688278d5047a35481eb13209ec68827ad4047ab5081eb086872c41928b1160a2c61128b1940a2c6811b),
([1,2,3,12,20],0x2b88803b1a200ec688028d5047a35481eb1a2006b88827ad4047ab5081eb1a209ec4c11eb13207ac6811eb1a207ac6811b),
([1,2,3,12,48],0x1ab08008ab200e3a88038d5047a35481eaa3200eb88803ad4047ab5081eb1a2002c4c11eb13207ac6811eb1a207ac6811b),
([1,2,5,6,12],0x2c6880695a20165688048ea04823a8820b1a2016c68804ae20482b88820b086892c68120b1a2082c60a24b190892c6811e),
([1,2,5,6,24],0x2b88808b1a20223a88068ea04823a8820b1a201eb88805ae20482b88820b1a2016c68120b1a2082c6111bb19406ec6811e),
([1,2,5,10,12],0x2c6880a95304265688098ab04823a8820b130426c68809aa30482b88820b13049ac4191bb1a2082c68120b19406ec4c11e),
([1,2,5,10,20],0x2c6880eb1a2036c6880c8ab04823a8820b1a202eb88826aa30482b88820b1a2026c4191bb1a2082c68120b19406ec4c11e),
([1,2,5,10,48],0x2c6880f953043a56880e8ab04823a8820b13043ac6880eaa30482b88820b1a202ac4191bb1a2082c68120b19406ec4c11e),
([1,2,5,12,20],0x2b88812b1a204ac688118ea20323a8820b1a2042962224ae22026b88820a606892c68809b1a2082c68804a630892c6881e),
([1,2,5,12,24],0x2c68814b1a204e5688128ea203a3a8820aa3209ec68810ae2202eb88820b0344a6c4c109b1a2082c68805b19406ec6881e),
([1,2,5,12,48],0x2c6881595a20523a88128ea20363a8820b1a2052b88812ae22036b88820b1a209ac6880ab1a2082c68806b19406ec6881e),
([1,2,5,24,24],0x1570827563209e3a88158ea203e3a8820a888c72a70827a9c049a96a028aa3209ea8c126a6260a2c68807b19406ec6881e),
([1,2,5,24,40],0x2c6881652b209e3a88148d5043a3a8820563209eb88814ad4043ab88820b1a204ec4c10cb1a2082c68808b19406ec6881e),
([1,2,12,12,48],0x2c68817953209e5688276a50455a94815b13209ec688276ac0455ab0815b086872c4c126b13209ac68126b1a209ac68800),
([1,2,12,20,24],0x2b50818b132062c688188d5045a354816a428c8e90e223ad40442b50810a44688ec4c110b132042c68110b1a2042c68801),
([1,2,12,20,36],0x1d8881895a206088ea248d5044e354813b1a20608ae224ad4044eb5081322c6892c4c113b13204ec68111b1a2046c68802),
([1,2,12,20,40],0x2c688198ab209e56881889d0452274814b132062b88827ad40452b5081416344a654c112953204ac68112b1a204ac68803)]
def layer2_6:Layer:=[([1,2,3,12,12,48],0x2c68800953207656881d8d50452354814b132076c6881dad40452b50814b08684ac4191eb11607ac6111eb19407ac68111),
([1,2,3,12,20,24],0x2b50801b132006c688018d50452354814a428c6690e219ad40452b50814a446866c4c114b132052c68114b1a2052c68111),
([1,2,3,12,20,36],0x1d8880195a200488ea1a8d50452354814b1a20048ae21aad40452b5081422c686ac4c114b132052c68114b1a2052c68111),
([1,2,3,12,20,40],0x2c688028ab20765688018d50452354814b132006b8881dad40452b50814163447ec4c114b132052c68114b1a2052c68111),
([1,2,5,6,12,20],0x2b88804b1a2012c642208ea045a3a8816b1a200e86621aae2045ab88816a21686ac68116b1a205a88ca1aa63086ac68114),
([1,2,5,6,12,24],0x2c68805b1a20865688048ea045a3a8816aa32076c68803ae2045ab88816b08686ac68116b1a205ac60a1ab19086ac68114),
([1,2,5,6,12,48],0x2c6882295a20163a88048ea045a3a8816b1a2016b88804ae2045ab88816b08686ac68116b1a205ac60a1ab19086ac68114),
([1,2,5,6,24,24],0x157081d56320763a88228ea045a3a8816a888c4aa7081da1a847a96a01eaa3207688991ea62607ac61111b194046c68114),
([1,2,5,6,24,40],0x2c6880652b20763a88058ea045a3a88165632076b88805ae2045ab88816b1a2086c68116b1a205ac61111b194046c68114),
([1,2,5,10,12,20],0x2c68808b1a2092c688238ab045a3a8816b1a201e96221aaa3045ab88816a60686ac41911b1a205ac68116a63086ac4c114),
([1,2,5,10,12,48],0x2c6882595304225688088ab045a3a8816b130422c68808aa3045ab88816b130472c41911b1a205ac68116b194046c4c114),
([1,2,5,10,20,24],0x2c68827b13049ac688268ab045a3a8816a8c607eb1111faa3045ab88816b1a201ec41911b1a205ac68116b194046c4c114),
([1,2,5,10,20,36],0x2c6880995a2099982a1a8ab045a3a8816b1a20999a221aaa3045ab88816b1a208ec41911b1a205ac6811666c086ac4c114),
([1,2,5,10,20,40],0x2c6880a8ab04725688268ab045a3a8816b13049ab8881caa3045ab88816b1a2092c41911b1a205ac68116b194046c4c114),
([1,2,5,10,20,48],0x1ab081db1a202ac688098ab045a3a8816b1a209dd1111faa3045ab88816b1a2022c41911b1a205ac68116b194046c4c114),
([1,2,5,10,48,48],0x1a22c124e52075a9481d423a47998a81e4ec2075ab081d42b84799aa01eb1a2096c41911b1a205ac68116b194046c4c114),
([1,2,5,12,20,24],0x2b8880cb1a2032c6880b8ea20263a8816a428c6690e219ae2201eb88816a446866c68807b1a205ac68803a63086ac68814),
([1,2,5,12,20,36],0x1d8880b95a202c88ea1a8ea208e3a8816b1a202c8ae21aae2208eb8881622c686ac68823b1a205ac6422066c086ac68814),
([1,2,5,12,20,40],0x2c6880d8ab207656880b8ea209a3a8816b1a203296221aae22022b88816a60686ac68824b1a205ac68804a63086ac68814),
([1,2,5,12,24,40],0x2c6880e222ac6a56880c8ea209e3a881622a8c6ac6880cae2209eb8881622c4c6ac4c123b1a205ac68821b194046c68814),
([1,2,5,12,24,48],0x13b081db1a203a56880d8ea202a3a8816154647eb8880cad4049ab88816b03447ec4c108b1a205ac68805b194046c68814),
([1,2,5,12,48,48],0x1a22c124e52075a9481d6a5047198a81e4ec2075ab081d6ac04719aa01eb1a2072c68825b1a205ac68822b194046c68814),
([1,2,5,24,40,48],0x110ec19444ac663a880e8d504263a88164458c66b8880ead40426b88816b1a203ac4c109b1a205ac68806b194046c68814),
([1,2,12,12,48,48],0x1a22c124e52075a9481d6a50471a9481c4ec2075ab081d6ac0471ab081cb08684ac4c11cb132072c6811cb1a2072c68800),
([1,2,12,20,24,36],0x2b8880fb1a203c88ea1a8d5043a35480ea428c648ae21aad40432b5080c22c686ac4c10cb132032c6810bb1a202ec68801),
([1,2,12,20,40,48],0x35611f115647e3a880f51d043547480daa3203c57111f7540435d5080d163447e54c10d9532036c6810db1a2036c68802)]
def layer2_7:Layer:=[([1,2,3,12,12,48,48],0x1a22c024e52035a9480d6a0a439a8680e4ec2035ab080d6a88439aa600eb08680ac4190eb11603ac6110eb19403ac68101),
([1,2,3,12,20,24,36],0x2b8881fb1a207c88ea0a8d50412354804a428c248ae20aad40412b5080422c682ac4c104b132012c68104b1a2012c68101),
([1,2,3,12,20,40,48],0x35610f115643e3a881f8d50412354804aa3207c57110fad40412b50804163443ec4c104b132012c68104b1a2012c68101),
([1,2,5,6,12,20,24],0x2b88811b1a2046c642108ea041a3a8806a428c2690e209a1c4462971018a44682688d118a63406288ca0aa63082ac68104),
([1,2,5,6,12,20,40],0x2c688208ab2036c6421081d446a17501ab1a204686620aae2041ab88806a21682ac0d119b0b406688ca0aa63082ac68104),
([1,2,5,6,12,24,48],0x13b080db1a20465688208ea041a3a8806154643eb88811a1c446e97101bb08682ac68106b1a201ac60a0ab19082ac68104),
([1,2,5,6,24,40,48],0x110ec09444ac263a88118ea041a3a88064458c26b88811ae2041ab88806b1a2046c68106b1a201ac61101b194006c68104),
([1,2,5,10,12,20,24],0x288991ea63407688991d8ab041a3a8806a428c2690e209aa3041ab88806a446826888b0aa62606288d118a63082ac4c104),
([1,2,5,10,12,20,48],0x1ab080db1a2052c688138ab041a3a8806a22647a96220a1538472a70816a60682ac41901b1a201ac68106a63082ac4c104),
([1,2,5,10,20,36,48],0x190ac0995a205d912a098ab041a3a8806b1a205d916209aa3041ab88806b1a204ec41901b1a201ac6810666c082ac4c104),
([1,2,5,10,20,40,48],0x35610f50d603e5688178ab041a3a8806b1a205dd1110faa30419570816b1a2052c41901b1a201ac68106b194006c4c104),
([1,2,5,12,20,24,36],0x2b88821b1a208488ea0a8ea204e3a8806a428c248ae20aa1a8474d7101822c682a88991d3634062c6421066c082ac68804),
([1,2,5,12,20,24,40],0x2c68822222ac2ac688218ea205e3a880622a8c2a90e209a1a847ab8880622c4c2a98d01d3626062c68811a63082ac68804),
([1,2,5,12,20,40,48],0x35610f115643e3a8821715045a3a8806b1a208a96220aae22052b88806a60682ac68814b1a201ac68820a63082ac68804),
([1,2,5,12,24,40,48],0x110ec09444ac265688228d5045a3a88064458c26c68822ad4045ab8880622c4c2ac4c113b1a201ac68811b194006c68804),
([1,2,12,20,24,36,40],0x2c68823842ac2610ea098d5048a35482222a8c288ae20aad4048ab508228456826c4c121b132086c68121b1a2086c6881f)]
def layer3_3:Layer:=[([1,2,4],0x1d8880095a20023a42068ea041a3a8806b1a2002b84206ae2041ab88806b19081ac68106b1a201ac61104b194012c68804)]
def layer3_4:Layer:=[([1,2,4,24],0x2b88800b1a20023a42068ea041a3a8806b1a2032b84206ae2041ab88806b19081ac68106b1a201ac61104b194012c68804)]
def layer3_5:Layer:=[([1,2,4,24,40],0x2c6880012b443a3a42068ea041a3a8806163443ab84206ae2041ab88806b19081ac68106b1a201ac61104b194012c68804)]
def layer3_6:Layer:=[([1,2,4,24,40,48],0x110ec09444ac263a42058ea04163a88054458c26b84205ae20416b88805b190816c68105b1a2016c61103b19400ec68803)]
def init0:Layer:=[([],0x8d11402b44400b110c02c64200b1a0402c68800)]
def init1:Layer:=[([1],0x8d1a002b46000b116002c65000b1a2002c68801)]
def init2:Layer:=[([1,2],0x8d52002b50800b132002c68800b1a0406c68801)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer0_0:checkLayer blocked layer0_0 layer0_1 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer0_1:checkLayer blocked layer0_1 layer0_2 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer0_2:checkLayer blocked layer0_2 layer0_3 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer0_3:checkLayer blocked layer0_3 layer0_4 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer0_4:checkLayer blocked layer0_4 layer0_5 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer0_5:checkLayer blocked layer0_5 layer0_6 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer0_6:checkLayer blocked layer0_6 layer0_7 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer0_7:checkLayer blocked layer0_7 layer0_8 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer0_8:checkLayer blocked layer0_8 layer0_9 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer0_9:checkLayer blocked layer0_9 layer0_10 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer0_10:checkLayer blocked layer0_10 [] moves4=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer1_1:checkLayer blocked layer1_1 layer1_2 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer1_2:checkLayer blocked layer1_2 layer1_3 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer1_3:checkLayer blocked layer1_3 layer1_4 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer1_4:checkLayer blocked layer1_4 layer1_5 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer1_5:checkLayer blocked layer1_5 layer1_6 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer1_6:checkLayer blocked layer1_6 layer1_7 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer1_7:checkLayer blocked layer1_7 layer1_8 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer1_8:checkLayer blocked layer1_8 [] moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer2_2:checkLayer blocked layer2_2 layer2_3 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer2_3:checkLayer blocked layer2_3 layer2_4 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer2_4:checkLayer blocked layer2_4 layer2_5 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer2_5:checkLayer blocked layer2_5 layer2_6 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer2_6:checkLayer blocked layer2_6 layer2_7 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer2_7:checkLayer blocked layer2_7 [] moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer3_3:checkLayer blocked layer3_3 layer3_4 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer3_4:checkLayer blocked layer3_4 layer3_5 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer3_5:checkLayer blocked layer3_5 layer3_6 moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_layer3_6:checkLayer blocked layer3_6 [] moves2=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_init0:checkLayer blocked init0 layer1_1 moves1=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_init1:checkLayer blocked init1 layer2_2 moves1=true:=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma check_init2:checkLayer blocked init2 layer3_3 moves1=true:=by decide +kernel
end Routes
namespace E1182Partial
abbrev V:=Fin 19
def column (row:ℕ) (x:V):ℕ:=(row >>> (6 * (x.val - 6))) % 64
def Matches (C:SimpleGraph V) (lab:V ↪ V) (n row:ℕ):Prop :=
  (∀ i j:V,i.val < 6 → j.val < 6 → ¬ C.Adj (lab i) (lab j)) ∧
  (∀ i j:V,i.val < 6 → 6 ≤ j.val → j.val < 6 + n →
    (C.Adj (lab i) (lab j) ↔ (column row j).testBit i.val=true))
private def mask:ℕ:=618970019714747783169716278
private def Fits (C:SimpleGraph V):Prop :=
  ∃ f:Fin 10 ↪ V,∀ i j,i < j →
    mask.testBit (i.val * 10 + j.val)=false → ¬ C.Adj (f i) (f j)
private def absent (n r:ℕ) (x y:V):Bool :=
  if x.val < 6 + n ∧ y.val < 6 + n then
    if x.val < 6 then
      if y.val < 6 then true else !(column r y).testBit x.val
    else if y.val < 6 then !(column r x).testBit y.val
    else (column r x &&& column r y) != 0
  else false
variable {C:SimpleGraph V} {lab:V ↪ V} {n r:ℕ}
private theorem absent_sound (ht:C.CliqueFree 3) (hm:Matches C lab n r)
    {x y:V} (h:absent n r x y=true) : ¬ C.Adj (lab x) (lab y):=by
  intro e
  unfold absent at h
  split at h
  case isFalse=>contradiction
  rename_i bounds
  split at h <;> rename_i hx
  · split at h <;> rename_i hy
    · exact hm.1 x y hx hy e
    · simp [(hm.2 x y hx (le_of_not_gt hy) bounds.2).mp e] at h
  split at h <;> rename_i hy
  · simp [(hm.2 y x hy (le_of_not_gt hx) bounds.1).mp e.symm] at h
  apply (bne_iff_ne.mp h)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi:i < 6
  · rw [Nat.testBit_and]
    by_contra! hb
    obtain ⟨h₁,h₂⟩:=Bool.and_eq_true _ _ |>.mp (Bool.eq_true_of_not_eq_false hb)
    let z:V:=⟨i,by omega⟩
    exact ht {lab z,lab x,lab y} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(hm.2 z x hi (le_of_not_gt hx) bounds.1).mpr h₁,(hm.2 z y hi (le_of_not_gt hy) bounds.2).mpr h₂,e⟩)
  · apply Nat.testBit_lt_two_pow
    apply Nat.and_lt_two_pow
    exact lt_of_lt_of_le (Nat.mod_lt _ (by decide:0 < 64))
      (Nat.pow_le_pow_right (by decide:2 > 0) (le_of_not_gt hi))
private def Records (bits:ℕ) (R:V → V → Prop):Prop :=
  ∀ x y:V,bits.testBit (19 * x.val + y.val)=true → R x y
private def addPair (bits:ℕ) (x y:V):ℕ :=
  bits ||| 2 ^ (19 * x.val + y.val) ||| 2 ^ (19 * y.val + x.val)
private theorem addPair_sound {bits:ℕ} {R:V → V → Prop} {x y:V}
    (h:Records bits R) (hxy:R x y) (hyx:R y x):Records (addPair bits x y) R:=by
  intro i j hij
  simp only [addPair,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq] at hij
  have uniq (a b:V) (h:19 * a.val + b.val=19 * i.val + j.val):i=a ∧ j=b:=by
    rcases lt_trichotomy i.val a.val with hlt|heq|hgt
    · omega
    · exact ⟨Fin.ext heq,Fin.ext (by omega)⟩
    · omega
  rcases hij with (old | fwd) | rev
  · exact h i j old
  · obtain ⟨rfl,rfl⟩:=uniq x y fwd
    exact hxy
  · obtain ⟨rfl,rfl⟩:=uniq y x rev
    exact hyx
private def neighbors (yes:ℕ) (x:V):ℕ:=(yes >>> (19 * x.val)) % 2^19
private def blocked (yes no:ℕ) (x y:V):Bool :=
  no.testBit (19 * x.val + y.val) || (neighbors yes x &&& neighbors yes y) != 0
variable {yes no:ℕ}
private theorem blocked_sound (ht:C.CliqueFree 3)
    (hy:Records yes (fun i j=>C.Adj (lab i) (lab j)))
    (hn:Records no (fun i j => ¬ C.Adj (lab i) (lab j)))
    {x y:V} (h:blocked yes no x y=true) : ¬ C.Adj (lab x) (lab y):=by
  unfold blocked at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hn x y h
  intro e
  apply bne_iff_ne.mp h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_contra! hb
  have hi:=Bool.eq_true_of_not_eq_false hb
  simp only [Nat.testBit_and,neighbors,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Bool.and_eq_true,decide_eq_true_eq] at hi
  let z:V:=⟨i,hi.1.1⟩
  exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,hy x z hi.1.2,hy y z hi.2.2⟩)
private def atLabel (w i:ℕ):V :=
  ⟨((w >>> (5 * i)) % 32) % 19,Nat.mod_lt _ (by decide)⟩
private def check (k m n r w yes no:ℕ):Bool :=
  (List.range k).all fun j=>(List.range j).all fun i =>
    let x:=atLabel w i
    let y:=atLabel w j
    (x.val != y.val) && (m.testBit (i * 10 + j) || absent n r x y ||
      blocked yes no x y)
private theorem check_sound (ht:C.CliqueFree 3) (hm:Matches C lab n r)
    (hy:Records yes (fun i j=>C.Adj (lab i) (lab j)))
    (hn:Records no (fun i j => ¬ C.Adj (lab i) (lab j))) {k m w:ℕ}
    (hc:check k m n r w yes no=true) :
    ∃ f:Fin k ↪ V,∀ i j,i < j →
      m.testBit (i.val * 10 + j.val)=false → ¬ C.Adj (f i) (f j):=by
  let f:=fun i:Fin k=>lab (atLabel w i.val)
  have pairs (i j:Fin k) (hij:i < j):f i ≠ f j ∧
      (m.testBit (i.val * 10 + j.val)=false → ¬ C.Adj (f i) (f j)):=by
    have h:=List.all_eq_true.mp (List.all_eq_true.mp hc j.val (List.mem_range.mpr j.isLt))
      i.val (List.mem_range.mpr hij)
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at h
    refine ⟨fun he=>h.1 (congrArg Fin.val (lab.injective he)),?_⟩
    intro hb
    rcases h.2 with ((h|h)|h)
    · simp [hb] at h
    · exact absent_sound ht hm h
    · exact blocked_sound ht hy hn h
  have hf:Function.Injective f:=by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact ((pairs i j h).1 he).elim
    · exact h
    · exact ((pairs j i h).1 he.symm).elim
  exact ⟨⟨f,hf⟩,fun i j hij=>(pairs i j hij).2⟩
private inductive Tree where
  | indep (w:ℕ)
  | ft (w:ℕ)
  | sp (x y:V) (edge nonedge:Tree)
private def replay (n r:ℕ):Tree → ℕ → ℕ → Bool
  | .indep w,yes,no=>check 7 0 n r w yes no
  | .ft w,yes,no=>check 10 mask n r w yes no
  | .sp x y edge nonedge,yes,no =>
    replay n r edge (addPair yes x y) no && replay n r nonedge yes (addPair no x y)
private theorem replay_sound (ht:C.CliqueFree 3)
    (h7: ∀ I:Finset V,I.card=7 → ¬ C.IsIndepSet (I:Set V))
    (hm:Matches C lab n r) (t:Tree)
    (hy:Records yes (fun i j=>C.Adj (lab i) (lab j)))
    (hn:Records no (fun i j => ¬ C.Adj (lab i) (lab j)))
    (hc:replay n r t yes no=true):Fits C:=by
  induction t generalizing yes no with
  | ft w=>exact check_sound ht hm hy hn (k:=10) (m:=mask) (w:=w) hc
  | indep w =>
    obtain ⟨f,hf⟩:=check_sound ht hm hy hn (k:=7) (m:=0) (w:=w) hc
    exfalso
    apply h7 (Finset.univ.map f) (by simp)
    intro x hx y hy' hxy
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
    obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp hy'
    rcases lt_trichotomy i j with h|h|h
    · exact hf i j h (Nat.zero_testBit _)
    · exact (hxy (congrArg f h)).elim
    · exact fun e=>hf j i h (Nat.zero_testBit _) e.symm
  | sp x y edge nonedge ih₁ ih₂ =>
    simp only [replay,Bool.and_eq_true] at hc
    by_cases e:C.Adj (lab x) (lab y)
    · exact ih₁ (addPair_sound hy e e.symm) hn hc.1
    · exact ih₂ hy (addPair_sound hn e (fun h=>e h.symm)) hc.2
private def casesX:List ((ℕ × ℕ) × Tree):=[ ((2,0x41),(.indep 0x1cc520c41)),((3,0x30c1),(.indep 0x20e629062)),((3,0x30c3),(.indep 0x20e629062)),((4,0x103081),(.sp 6 7 (.sp 7 9 (.ft 0x832892141807) (.ft 0x832892041c26)) (.indep 0x20e629062))),((4,0x143081),(.ft 0x83289263a020)),((4,0x244081),(.sp 7 8 (.sp 7 9 (.ft 0xa410d213a0c0) (.ft 0xa408d2241cc0)) (.ft 0xa4104e04a066))),((4,0x245081),(.ft 0xa4189013a4c0)),((4,0x2450c1),(.ft 0xa4104e61a120)),((4,0x1450c3),(.indep 0x250731483)),((4,0x1850c3),(.indep 0x250731483)),((4,0x2450c3),(.ft 0xa4189060a4e0)),((5,0x18604081),(.sp 7 8 (.sp 6 8 (.ft 0xa2080c351c89) (.ft 0xa1100c352089)) (.ft 0xa0104e352089))),((5,0xc305081),(.sp 6 7 (.sp 7 8 (.sp 7 9 (.sp 6 10 (.ft 0xa4184e042846) (.indep 0x292831481)) (.ft 0xa4184e042446)) (.ft 0xa4004e352049)) (.ft 0xa4080c251c69))),((5,0x1430c081),(.sp 7 10 (.sp 6 10 (.ft 0xa4080c249c68) (.ft 0xa1200c34a848)) (.ft 0xa0204e34a848))),((5,0xa2850c1),(.ft 0xa438903504c9)),((5,0x14286181),(.sp 9 10 (.sp 6 10 (.ft 0xa4180c242427) (.ft 0xa3200c142847)) (.ft 0xa020d2712901))),((5,0x21449143),(.ft 0xc1188e44a145)),((7,0x2860c185081),(.sp 6 10 (.sp 7 8 (.sp 7 10 (.sp 6 9 (.sp 6 11 (.sp 9 12 (.sp 8 11 (.ft 0x164015814a847) (.ft 0x1640810562542)) (.ft 0x1215010460cab)) (.sp 6 12 (.sp 9 11 (.sp 7 11 (.ft 0x1640958042846) (.ft 0x164080c261caa)) (.ft 0x1215010460cab)) (.ft 0xc0104e36148b))) (.ft 0x832980249c28)) (.ft 0xa4184e042846)) (.ft 0xa418109128e1)) (.ft 0xa4180c14a847))),((7,0x30c0c185081),(.sp 6 7 (.sp 6 10 (.ft 0xa4184e042846) (.ft 0xa4180c14a847)) (.ft 0x62080c461cab))),((7,0x2450c285081),(.sp 7 8 (.sp 8 9 (.sp 6 11 (.sp 6 12 (.sp 6 10 (.sp 7 12 (.sp 7 11 (.sp 7 10 (.sp 6 9 (.ft 0x1642810153069) (.ft 0xa430d22400e1)) (.ft 0x143201013ad85)) (.ft 0xa3204e042c46)) (.ft 0x83284e043046)) (.ft 0x8128d48130c0)) (.ft 0x612158812cc0)) (.ft 0x6129168130c0)) (.ft 0x1002916153069)) (.ft 0x10020d413ad85))),((7,0x2850c285081),(.sp 7 10 (.sp 7 12 (.sp 6 10 (.sp 6 11 (.sp 6 12 (.sp 7 11 (.sp 7 8 (.ft 0x185201014ad42) (.ft 0xa438903484c0)) (.ft 0xa3204e042c46)) (.ft 0x82280c14b067)) (.ft 0xa119168128c0)) (.ft 0xa120d4812cc0)) (.ft 0x80115891a8e1)) (.ft 0x80289491b0e1))),((7,0x30c0c285081),(.sp 6 7 (.sp 6 10 (.ft 0xa4184e042846) (.ft 0xa4100c14a867)) (.ft 0x62080c461cab))),((7,0x24614285081),(.sp 6 10 (.sp 6 12 (.sp 6 11 (.sp 7 12 (.sp 7 11 (.sp 7 10 (.sp 7 8 (.sp 6 9 (.ft 0x1855010159069) (.ft 0xa430d22400e1)) (.ft 0xa438903484c0)) (.ft 0xa3204e042846)) (.ft 0xa2380c358489)) (.ft 0x83284e043046)) (.ft 0xa2200c14ac67)) (.ft 0x6121588128c0)) (.ft 0x6129148130c0))),((7,0x30614285081),(.sp 6 11 (.sp 7 10 (.sp 7 12 (.sp 6 12 (.sp 7 11 (.sp 6 10 (.sp 7 8 (.sp 6 9 (.ft 0x1855810148d42) (.ft 0xa430d22400e1)) (.ft 0xa438903484c0)) (.ft 0xa3304e250088)) (.ft 0xa2380c358489)) (.sp 6 10 (.sp 6 9 (.sp 7 11 (.sp 7 8 (.ft 0x18508d6042846) (.ft 0xa438903484c0)) (.ft 0xa2380c358489)) (.ft 0xc0188a4624e1)) (.ft 0x612980253088))) (.sp 7 11 (.sp 7 8 (.sp 6 10 (.sp 6 9 (.sp 6 12 (.ft 0x185009414ac67) (.ft 0x185080c259c6a)) (.ft 0xa430d22400e1)) (.ft 0xa3304e250088)) (.ft 0xe118904618a0)) (.ft 0x4029c235b089))) (.ft 0xa3204e042846)) (.ft 0xa2200c14ac67))),((7,0x1230a1850c1),(.sp 6 9 (.sp 7 11 (.sp 6 10 (.sp 6 12 (.sp 8 12 (.sp 8 10 (.sp 6 11 (.ft 0x184280e25a869) (.ft 0xa408d68124c0)) (.ft 0x1432918042447)) (.ft 0xa3209070b0c0)) (.ft 0xa2191870a8c0)) (.ft 0xa220d470b0c0)) (.ft 0xe0291825a869)) (.indep 0x250731483))),((7,0x2448a1850c1),(.sp 6 9 (.sp 7 12 (.sp 6 10 (.sp 6 11 (.sp 6 12 (.ft 0x143200e262ca9) (.ft 0x8309588124c0)) (.ft 0xa2191670a8c0)) (.ft 0xa220d470acc0)) (.ft 0xe020d4262ca9)) (.indep 0x250731483))),((7,0x2248c2850c1),(.sp 7 10 (.sp 6 11 (.sp 6 12 (.sp 6 9 (.sp 8 12 (.sp 8 11 (.sp 8 9 (.sp 6 10 (.ft 0x164280e253069) (.ft 0xa430d4138102)) (.ft 0x1232916043047)) (.ft 0xa3209070acc0)) (.ft 0x83289070b0c0)) (.ft 0x8228d270b0c0)) (.ft 0x62215870acc0)) (.ft 0x62291670b0c0)) (.ft 0xe02916253069))),((7,0x2448c2850c1),(.sp 6 10 (.sp 6 12 (.sp 6 9 (.sp 6 11 (.ft 0x164480e260caa) (.ft 0xa2191670a4c0)) (.ft 0xa220d270acc0)) (.ft 0x8119588128c0)) (.ft 0x8128d48130c0))),((7,0x2848c2850c1),(.sp 6 9 (.sp 6 11 (.sp 8 11 (.sp 7 10 (.sp 8 9 (.sp 6 10 (.sp 11 12 (.ft 0x1852052042846) (.ft 0x164480e260caa)) (.ft 0xa430d4138102)) (.ft 0xa4189070a4c0)) (.ft 0xa4184e8128c0)) (.ft 0xa3209070acc0)) (.ft 0xa2191670a4c0)) (.ft 0xa220d270acc0))),((7,0x2450c2860c1),(.sp 6 8 (.sp 6 10 (.sp 7 10 (.sp 6 9 (.sp 9 11 (.ft 0x1641850032985) (.ft 0x164281481b121)) (.ft 0xa410d270a0c0)) (.ft 0x1432916043027)) (.ft 0x1432050032d85)) (.ft 0x10120d4032d85))),((7,0x2850c2860c1),(.sp 6 8 (.sp 6 9 (.sp 7 10 (.sp 9 11 (.sp 7 11 (.sp 6 10 (.sp 6 12 (.sp 11 12 (.ft 0x185200e952041) (.ft 0x1642850033143)) (.sp 11 12 (.ft 0x185209403a426) (.ft 0x164280c153068))) (.sp 6 12 (.sp 11 12 (.ft 0x185200e952041) (.ft 0x164500c160ca8)) (.ft 0xc0204a362c4a))) (.ft 0x16428d403a026)) (.sp 7 11 (.sp 11 12 (.sp 8 12 (.ft 0x185209403a426) (.ft 0x185200e952041)) (.ft 0x164281491b101)) (.ft 0x164280e852461))) (.sp 7 11 (.sp 7 12 (.sp 6 10 (.sp 9 11 (.sp 6 12 (.ft 0x1642850033143) (.ft 0x164280c153068)) (.ft 0x164281491b101)) (.ft 0x142215803a426)) (.ft 0xe0291491b102)) (.ft 0xe0291684a862))) (.ft 0xa410d270a0c0)) (.ft 0xa4189070a4c0))),((8,0xa24614303081),(.sp 6 7 (.sp 10 13 (.sp 11 12 (.sp 6 9 (.sp 8 9 (.sp 7 11 (.sp 7 10 (.sp 6 13 (.sp 6 12 (.sp 8 10 (.ft 0x1a52092042c27) (.ft 0x14428d2043026)) (.ft 0xc0184a262c8a)) (.ft 0xc0104a36a88b)) (.ft 0xe1180a46244a)) (.sp 7 13 (.sp 7 12 (.sp 6 11 (.sp 6 10 (.sp 8 10 (.ft 0x1a52092042c26) (.ft 0x14428d2043027)) (.ft 0xc018482634aa)) (.ft 0xc0104836b0ab)) (.ft 0xe1180a262c8a)) (.ft 0xe1100a46a46b))) (.ft 0x1222916043427)) (.sp 8 9 (.sp 6 11 (.sp 6 10 (.sp 7 13 (.sp 7 12 (.sp 7 9 (.sp 8 10 (.ft 0x1a52092042c26) (.ft 0x14428d2043027)) (.ft 0x122280c15b487)) (.ft 0xe1180a262c8a)) (.ft 0xe1100a36a88b)) (.ft 0xc0184a46244a)) (.sp 6 13 (.sp 6 12 (.sp 7 11 (.sp 7 10 (.sp 7 9 (.sp 8 10 (.ft 0x1a52092042c27) (.ft 0x14428d2043026)) (.ft 0x122200c16aca7)) (.ft 0xe118082634aa)) (.ft 0xe1100836b0ab)) (.ft 0xc0184a262c8a)) (.ft 0xc0104a46a46b))) (.ft 0x1222916043426))) (.ft 0x204ac8d50985)) (.ft 0x204a88c58da5)) (.indep 0x20e629062))),((8,0xc2850c185081),(.sp 7 10 (.sp 7 11 (.sp 8 13 (.sp 8 12 (.sp 7 8 (.sp 6 10 (.ft 0xe1100c36948c) (.ft 0xa120d4812cc0)) (.ft 0x10020d414aca7)) (.ft 0x1002052362caa)) (.ft 0x100185246a8ab)) (.ft 0xa019169128e1)) (.ft 0xa020d4912ce1))),((8,0xa24614305081),(.sp 10 13 (.sp 11 12 (.sp 8 13 (.sp 8 11 (.sp 7 8 (.sp 6 10 (.ft 0x1a50916031d22) (.ft 0x6129148130c0)) (.ft 0x10020d213a985)) (.ft 0x1002854923163)) (.ft 0x100205892a9a3)) (.ft 0x204ac8d50985)) (.ft 0x204a88c58da5))),((8,0xc28614305081),(.sp 9 13 (.sp 10 12 (.sp 6 9 (.sp 6 10 (.sp 6 7 (.ft 0xa3204e042846) (.ft 0xc0104e36948c)) (.ft 0x612980253488)) (.ft 0xa120d28128c0)) (.ft 0x205a84d48d85)) (.ft 0x205a44c511a5))),((8,0xc2891850c081),(.sp 8 13 (.sp 9 12 (.sp 10 11 (.sp 6 10 (.sp 6 12 (.sp 6 7 (.sp 6 8 (.ft 0xe1100a46206a) (.ft 0xc0184a45a049)) (.ft 0xc0184e259489)) (.sp 6 13 (.sp 6 9 (.sp 6 7 (.ft 0xe1100a36a48a) (.ft 0xc0204e259468)) (.ft 0xc0184825b0a9)) (.ft 0xc0104836acac))) (.sp 6 11 (.sp 6 9 (.sp 6 7 (.sp 6 8 (.ft 0xe1180a45a049) (.ft 0xc0104a46206a)) (.ft 0xc0104e36148a)) (.sp 6 12 (.sp 6 13 (.sp 6 7 (.ft 0xe1100836acac) (.ft 0xc0284e249068)) (.ft 0xc0104a36a48a)) (.ft 0xc0104a36248a))) (.sp 6 12 (.ft 0xc0184a25a889) (.ft 0xc01048362caa)))) (.ft 0x204288c48965)) (.ft 0x204248b50d85)) (.ft 0x204a06b511a5))),((8,0xa1848a1850c1),(.sp 6 9 (.sp 7 13 (.sp 7 12 (.sp 6 10 (.sp 6 11 (.sp 9 13 (.sp 9 12 (.sp 8 11 (.sp 8 10 (.sp 11 13 (.ft 0x1a52054043046) (.ft 0x164100e36a4aa)) (.ft 0x1432916042447)) (.ft 0xa3209070acc0)) (.ft 0x122280e362c8a)) (.ft 0x122200e36acaa)) (.ft 0xa2191670a8c0)) (.ft 0xa220d470acc0)) (.ft 0xe02892362c8a)) (.ft 0xe0209236acaa)) (.indep 0x250731483))),((8,0xa2848a1850c1),(.sp 6 9 (.sp 7 12 (.sp 7 13 (.sp 6 10 (.sp 6 11 (.sp 9 12 (.sp 9 13 (.ft 0xc4104e36a0ac) (.ft 0x122200e36acaa)) (.ft 0x122200e362caa)) (.ft 0xa2191670a8c0)) (.ft 0x82080c56a86c)) (.ft 0xe0209236acaa)) (.ft 0xe02092362caa)) (.indep 0x250731483))),((8,0xc2848a1850c1),(.sp 6 9 (.sp 7 13 (.sp 7 12 (.sp 6 10 (.sp 6 11 (.sp 9 13 (.sp 9 12 (.sp 8 11 (.sp 10 13 (.sp 8 10 (.sp 8 12 (.ft 0x164100e3624aa) (.ft 0x102304e36948c)) (.ft 0x1432916042447)) (.ft 0x143100e46a4ab)) (.ft 0xa3209070acc0)) (.ft 0x122200e362caa)) (.ft 0x122180e46a8ab)) (.ft 0xa2191670a8c0)) (.ft 0xa220d470acc0)) (.ft 0xe02092362caa)) (.ft 0xe0189246a8ab)) (.indep 0x250731483))),((8,0xa1850a1850c1),(.sp 6 9 (.sp 7 11 (.sp 6 11 (.sp 8 10 (.sp 6 10 (.sp 7 12 (.sp 9 12 (.sp 8 12 (.sp 8 13 (.sp 9 13 (.sp 11 13 (.ft 0x1a5111803a826) (.ft 0x1a5600c15904a)) (.sp 11 13 (.ft 0x1a5100e462541) (.ft 0x16448103684aa))) (.sp 11 13 (.ft 0x1a5104e4620c0) (.ft 0x1642810153469))) (.ft 0x1842854043446)) (.sp 9 13 (.sp 6 12 (.sp 11 13 (.ft 0x1a5111803a826) (.ft 0x1a51054032d84)) (.ft 0x184280c153449)) (.ft 0x122500e468cac))) (.sp 7 13 (.sp 8 13 (.sp 9 13 (.ft 0x1a51054032d84) (.ft 0x16448103684aa)) (.ft 0x1642810153469)) (.ft 0xe05092468cac))) (.ft 0xa410d470a4c0)) (.ft 0xa4189070a8c0)) (.ft 0xa309168124c0)) (.ft 0xa3204e812cc0)) (.indep 0x250731483))),((8,0xa2850a1850c1),(.sp 6 9 (.sp 6 10 (.sp 7 11 (.sp 6 11 (.sp 8 10 (.sp 7 12 (.sp 11 13 (.sp 6 12 (.ft 0x16448103604aa) (.ft 0xc4104e36a0ac)) (.ft 0x164081036a4ac)) (.sp 7 13 (.sp 11 12 (.sp 6 13 (.ft 0x16448103684aa) (.ft 0xc4104e36a0ac)) (.ft 0x164081036a4ac)) (.ft 0xe0209256a86c))) (.ft 0x143291693a002)) (.ft 0xa309168124c0)) (.ft 0xa3204e812cc0)) (.ft 0x82080c56a86c)) (.indep 0x250731483))),((8,0xc3060a1850c1),(.sp 6 9 (.sp 6 11 (.sp 8 10 (.sp 6 10 (.sp 7 12 (.sp 8 12 (.sp 9 12 (.sp 6 13 (.ft 0x122500e468cab) (.ft 0xc3104e46a0ac)) (.ft 0x122500e460cab)) (.sp 8 13 (.sp 9 13 (.sp 6 12 (.ft 0x122500e460cab) (.ft 0xc3104e46a0ac)) (.ft 0x122500e468cab)) (.ft 0x102184e4698ac))) (.sp 7 13 (.sp 9 12 (.sp 7 11 (.sp 6 13 (.ft 0x122500e468cab) (.ft 0xc3104e46a0ac)) (.ft 0xe11958242cc4)) (.ft 0x122280e35b08a)) (.ft 0xe0189246a8ac))) (.ft 0xa410d470a4c0)) (.ft 0xa4189070a8c0)) (.ft 0x41180c56ac8c)) (.indep 0x250731483))),((8,0x61448c2850c1),(.sp 9 12 (.sp 10 11 (.sp 6 10 (.ft 0xa2191670a4c0) (.ft 0xa120d48130c0)) (.ft 0xa06a84961161)) (.ft 0xa06a42a59182))),((8,0xc3048c2850c1),(.sp 6 11 (.sp 6 9 (.sp 8 11 (.sp 7 10 (.sp 8 9 (.sp 6 10 (.sp 7 12 (.sp 8 12 (.sp 9 13 (.sp 6 12 (.sp 10 13 (.ft 0x1a51890659c20) (.ft 0x1a51856042846)) (.ft 0xc3104e46a0ac)) (.ft 0x123100e56ac8c)) (.sp 8 13 (.sp 9 12 (.ft 0x1851856042846) (.ft 0x123100e56ac8c)) (.ft 0x102184e4698ac))) (.sp 7 13 (.sp 8 12 (.sp 9 13 (.ft 0x1a51856042846) (.ft 0x123100e56ac8c)) (.sp 8 13 (.sp 9 12 (.ft 0x1851890659c20) (.ft 0x123100e56ac8c)) (.ft 0x102184e4698ac))) (.ft 0xe010d256ac8c))) (.ft 0xa430d4138102)) (.ft 0xa4189070a4c0)) (.ft 0xa4184e8128c0)) (.ft 0xa3209070acc0)) (.ft 0xa220d270acc0)) (.ft 0x62080c56ac8c))),((8,0xc2860c2850c1),(.sp 9 13 (.sp 6 9 (.sp 8 9 (.sp 8 12 (.sp 8 11 (.sp 10 13 (.sp 6 10 (.sp 7 10 (.ft 0x1a4104e3620c0) (.ft 0x142291604b027)) (.ft 0x1422052032d85)) (.ft 0x1420818b2a5a4)) (.ft 0x102195a13acc4)) (.ft 0x102191a13b0c5)) (.ft 0x1212916053048)) (.ft 0x1212094032d85)) (.ft 0x1211018b2a9a4))),((8,0xc3060c2850c1),(.sp 6 11 (.sp 7 10 (.sp 8 9 (.sp 6 10 (.sp 6 9 (.sp 7 12 (.sp 10 13 (.sp 7 11 (.sp 6 12 (.sp 9 13 (.ft 0x1a5104e35a0c0) (.ft 0x1211018b2a9a4)) (.ft 0xc3104e46a0ac)) (.ft 0xe1195a242cc4)) (.ft 0x142005256ac8c)) (.sp 7 13 (.sp 10 12 (.sp 7 11 (.sp 6 13 (.sp 9 12 (.ft 0x185104e35a0c0) (.ft 0x121101ab2a984)) (.ft 0xc3104e46a0ac)) (.ft 0xe11958242cc4)) (.ft 0x142005256ac8c)) (.ft 0xe118904698ac))) (.ft 0xa430d22400e1)) (.ft 0xa430d4138102)) (.ft 0xa4189070a4c0)) (.ft 0xa4184e8128c0)) (.ft 0x41180c56ac8c))),((8,0xa226122850c1),(.sp 10 13 (.sp 11 12 (.sp 7 13 (.sp 7 11 (.sp 6 10 (.sp 6 12 (.sp 6 9 (.sp 8 12 (.ft 0x1642852043446) (.ft 0x83289070b0c0)) (.ft 0xc01052b234a3)) (.ft 0x62215870a8c0)) (.ft 0x62291470b0c0)) (.ft 0xe02894923163)) (.ft 0xe0209892a9a3)) (.ft 0x404ac8d50585)) (.ft 0x404a88c58da5))),((8,0xa246122850c1),(.sp 6 9 (.sp 6 10 (.sp 7 12 (.sp 6 12 (.sp 8 10 (.sp 8 9 (.sp 10 13 (.ft 0x1a52052042c46) (.ft 0x144480e268cac)) (.ft 0x1232914043047)) (.ft 0xa3209070a8c0)) (.ft 0x833158138102)) (.ft 0x83284e8130c0)) (.ft 0xa2191470a4c0)) (.ft 0xa220d270a8c0))),((8,0xc286122850c1),(.sp 9 13 (.sp 10 12 (.sp 6 9 (.sp 6 10 (.sp 8 10 (.ft 0x1852052042c46) (.ft 0xa3209070a8c0)) (.ft 0x622980153487)) (.ft 0xa220d270a8c0)) (.ft 0x405a82d48d85)) (.ft 0x405a42c511a5))),((8,0xc289122850c1),(.sp 6 9 (.sp 6 10 (.sp 7 11 (.sp 6 11 (.sp 10 12 (.sp 9 13 (.sp 8 10 (.ft 0x183091a042c46) (.ft 0xa3209070a8c0)) (.ft 0x1620348153069)) (.ft 0x1620306153489)) (.ft 0x833156138102)) (.ft 0x83284e812cc0)) (.ft 0xa2191470a4c0)) (.ft 0xa220d270a8c0))),((8,0xc286142850c1),(.sp 7 10 (.sp 6 10 (.sp 8 9 (.sp 6 9 (.sp 9 13 (.ft 0x1a508d6042846) (.ft 0x121101ab2a984)) (.ft 0xa430d22400e1)) (.ft 0xa4189070a4c0)) (.ft 0xa33114138102)) (.ft 0xa3204e8128c0))),((8,0xc2448c2860c1),(.sp 7 13 (.sp 7 12 (.sp 7 10 (.sp 6 9 (.sp 6 11 (.sp 8 13 (.sp 6 8 (.sp 9 13 (.sp 9 12 (.sp 6 10 (.ft 0x164280e252468) (.ft 0xc0184a46a84c)) (.ft 0x123200e262ca8)) (.ft 0x123100e46a0ab)) (.ft 0x10220d203aca6)) (.ft 0x102180e46a4ab)) (.ft 0xa2191670a4c0)) (.ft 0xa220d270acc0)) (.ft 0xe02916252468)) (.ft 0xe020d2262ca8)) (.ft 0xe0189046a4ab))),((8,0xc3048c2860c1),(.sp 7 12 (.sp 7 13 (.sp 7 10 (.sp 6 11 (.sp 6 9 (.sp 8 12 (.sp 8 13 (.sp 6 8 (.sp 6 10 (.ft 0x164280e252468) (.ft 0xc0104a46a86c)) (.ft 0x10220d203aca6)) (.ft 0x102180e46a4ab)) (.ft 0x102180e4624ab)) (.ft 0xa220d270acc0)) (.ft 0x62080c56ac8c)) (.ft 0xe02916252468)) (.ft 0xe0189046a4ab)) (.ft 0xe018904624ab))),((8,0xc289122860c1),(.sp 7 13 (.sp 7 12 (.sp 7 11 (.sp 6 9 (.sp 6 10 (.sp 8 13 (.sp 8 12 (.sp 6 8 (.sp 6 11 (.ft 0x123200e25a8a8) (.ft 0xc0104836acac)) (.ft 0x10220d203a8a6)) (.ft 0x102200e3628a9)) (.ft 0x102180e46a4aa)) (.ft 0xa2191470a4c0)) (.ft 0xa220d270a8c0)) (.ft 0xe020d225a8a8)) (.ft 0xe020903628a9)) (.ft 0xe0189046a4aa))),((8,0xa246142860c1),(.sp 6 8 (.sp 6 9 (.sp 7 11 (.sp 7 10 (.sp 8 11 (.sp 6 12 (.sp 9 10 (.sp 6 13 (.sp 10 13 (.ft 0x1a5100e45a121) (.ft 0x1441850033585)) (.ft 0xc0104a36a88b)) (.ft 0x123400e4608aa)) (.sp 6 13 (.sp 6 10 (.ft 0x144020236b0a9) (.ft 0xc0184a262c8a)) (.ft 0xc0104836b0ab))) (.sp 8 13 (.sp 6 11 (.sp 7 13 (.sp 6 10 (.ft 0x1a51052032964) (.ft 0x144180c1634a8)) (.ft 0x1a5111603a426)) (.ft 0x164280c14b448)) (.ft 0x102480e468cab))) (.sp 7 12 (.sp 9 10 (.ft 0x144195803a026) (.ft 0x144180e562501)) (.ft 0xe040d24608aa))) (.sp 7 13 (.sp 8 11 (.ft 0x164115a03a426) (.ft 0x164100e56a121)) (.ft 0xe04890468cab))) (.ft 0xa410d270a0c0)) (.ft 0xa4189070a4c0))),((8,0xa246143060c1),(.sp 10 13 (.sp 11 12 (.sp 8 13 (.sp 8 11 (.sp 6 8 (.sp 6 12 (.sp 6 10 (.sp 6 9 (.sp 7 9 (.sp 7 10 (.ft 0x1a5209203ac26) (.ft 0x14428d2043027)) (.ft 0x1232914043027)) (.ft 0xc0104a46a46b)) (.ft 0xc0104a36a88b)) (.ft 0xc0104836b0ab)) (.ft 0x10120d2032985)) (.ft 0x1012814923163)) (.ft 0x101201892a9a3)) (.ft 0x204ac8d50985)) (.ft 0x204a88c58da5))),((8,0x92251230a181),(.sp 10 13 (.sp 11 12 (.sp 8 13 (.sp 9 12 (.sp 8 11 (.sp 9 10 (.sp 6 7 (.sp 6 8 (.ft 0x164280c14b467) (.ft 0x103208e032985)) (.ft 0xe120d2032da5)) (.ft 0xa03a46b40544)) (.ft 0xa03a06a48964)) (.ft 0x803a46d40585)) (.ft 0x803a06c489a5)) (.ft 0x603ac8d50585)) (.ft 0x603a88c589a5))),((8,0xa2251230a181),(.sp 7 13 (.sp 9 12 (.sp 8 11 (.sp 9 10 (.sp 6 7 (.sp 6 8 (.sp 6 10 (.ft 0xc0204a36ac49) (.ft 0xc0105436aca4)) (.ft 0x103208e032985)) (.ft 0xe220d0032985)) (.ft 0xa03a46b40544)) (.ft 0xa03a06a48964)) (.ft 0x804244d38585)) (.ft 0x8041c4c48da5))),((8,0x91850c2850c3),(.sp 8 12 (.sp 8 9 (.sp 6 10 (.sp 7 10 (.sp 9 11 (.sp 6 11 (.sp 7 11 (.sp 12 13 (.sp 9 13 (.sp 6 13 (.sp 7 12 (.ft 0x1a520d4042c27) (.ft 0x184289403a426)) (.ft 0x1a520d4042c26)) (.ft 0x1a52010152c69)) (.ft 0x1a50810362c8a)) (.ft 0x16428d4043427)) (.ft 0x16428d4043426)) (.ft 0x1642810153469)) (.ft 0x1432916043427)) (.ft 0x1432916043426)) (.ft 0x1002916153469)) (.ft 0x1002856a23583))),((8,0xa246143050c3),(.sp 10 13 (.sp 11 12 (.sp 8 13 (.sp 8 11 (.sp 6 9 (.sp 7 9 (.sp 6 10 (.sp 7 10 (.ft 0x1a5209203ac26) (.ft 0x14428d2043027)) (.ft 0x14428d2043026)) (.ft 0x1232914043027)) (.ft 0x1232914043026)) (.ft 0x1002854923163)) (.ft 0x100205892a9a3)) (.ft 0x204ac8d50985)) (.ft 0x204a88c58da5))),((8,0x89130a246143),(.sp 6 11 (.sp 7 13 (.sp 7 10 (.sp 8 12 (.sp 8 9 (.sp 9 13 (.sp 10 12 (.sp 11 12 (.sp 12 13 (.ft 0x1a5200c25a868) (.ft 0x184188e16a4a6)) (.ft 0x184284c25a467)) (.ft 0x1432890063486)) (.ft 0x123208e16b0a6)) (.ft 0x102291461b520)) (.ft 0x10228d4063486)) (.ft 0xe22918152466)) (.ft 0xe220d216b0a6)) (.ft 0xc0291481b562))),((8,0x91244a246143),(.sp 6 13 (.sp 9 12 (.sp 10 11 (.sp 7 12 (.sp 7 10 (.sp 8 11 (.sp 8 9 (.sp 9 13 (.ft 0x184180c26a8a8) (.ft 0x123204c26aca7)) (.ft 0x102291804a866)) (.ft 0x10228d405b086)) (.ft 0xe22916152466)) (.ft 0xe228d2162c86)) (.ft 0xa23286c48164)) (.ft 0xa23246b50584)) (.ft 0xc020d426b0a8))),((8,0x89444a246143),(.sp 6 12 (.sp 7 13 (.sp 7 10 (.sp 8 11 (.sp 8 9 (.sp 9 12 (.sp 9 13 (.ft 0x1a5180c262888) (.ft 0x123208e16aca6)) (.ft 0x123284c262c87)) (.ft 0x102291461b520)) (.ft 0x10228d405b486)) (.ft 0xe22916152466)) (.ft 0xe220d216aca6)) (.ft 0xc028d4263488))),((8,0xc2244a246143),(.sp 6 13 (.sp 7 13 (.sp 7 12 (.sp 7 10 (.ft 0x143100c46a0ac) (.ft 0xe22916152466)) (.ft 0xe220d2162ca6)) (.ft 0xe2184c46a4ab)) (.ft 0xc0189046a8ac))),((8,0xc2444a246143),(.sp 6 13 (.sp 6 12 (.sp 7 13 (.sp 7 10 (.sp 9 13 (.sp 9 12 (.sp 8 9 (.sp 8 11 (.sp 10 12 (.sp 10 11 (.ft 0x164184c2624a7) (.ft 0x143289005b486)) (.ft 0x143400c4688ac)) (.ft 0x10228d405b486)) (.ft 0x1232916141c46)) (.ft 0x123204c262ca7)) (.ft 0x123104c469cab)) (.ft 0xe22916152466)) (.ft 0xe2184c46a4ab)) (.ft 0xc120d2262ca7)) (.ft 0xc1188e46a4ab))),((8,0xc28891246143),(.sp 6 13 (.sp 6 12 (.sp 7 13 (.sp 7 12 (.sp 7 11 (.sp 9 13 (.sp 9 11 (.sp 8 9 (.sp 8 12 (.sp 10 12 (.ft 0x14428d2141c46) (.ft 0x144104c361ca9)) (.ft 0x102580c36948c)) (.ft 0x1232914141c46)) (.ft 0x123208e15a8a6)) (.ft 0x123104c469caa)) (.ft 0xe220d215a8a6)) (.ft 0xe2204c3628a9)) (.ft 0xe2184c46a4aa)) (.ft 0xc1208e3628a9)) (.ft 0xc1188e46a4aa))),((9,0x30a285142850c3),(.sp 9 14 (.sp 8 14 (.ft 0xa4189060a4e0) (.ft 0x612810a23962)) (.ft 0x402052c2b9a3))),((9,0x28922614489143),(.sp 6 14 (.sp 6 11 (.sp 7 14 (.sp 7 11 (.sp 8 13 (.sp 8 10 (.sp 6 10 (.sp 10 12 (.sp 11 12 (.ft 0x185188e44a0c0) (.ft 0x181201026adc3)) (.ft 0x144680e17146c)) (.sp 6 13 (.sp 10 12 (.sp 11 12 (.ft 0x185188e44a0c0) (.ft 0x181201026adc3)) (.ft 0x142280c35b121)) (.ft 0xc138d04688aa))) (.sp 8 9 (.sp 7 9 (.ft 0x124600c27146d) (.ft 0x121280e35b542)) (.ft 0x1001052572964))) (.sp 8 12 (.sp 11 13 (.ft 0x1a5184c4520e0) (.ft 0x1a22010162dc3)) (.ft 0x100105845b5c5))) (.sp 7 9 (.sp 8 9 (.sp 11 13 (.sp 6 10 (.ft 0x1c55810151049) (.ft 0xc138d04688aa)) (.ft 0x163280e14b542)) (.ft 0x1212810253963)) (.ft 0xe0185256ad44))) (.sp 7 12 (.sp 7 11 (.sp 8 12 (.sp 10 14 (.sp 6 13 (.ft 0x164701016944c) (.ft 0xc138d04688aa)) (.ft 0x1c3200e1629a2)) (.ft 0x181201026adc3)) (.ft 0xe2404c470cab)) (.ft 0xe018584539a5))) (.sp 6 10 (.sp 8 10 (.sp 11 12 (.sp 7 14 (.sp 10 12 (.sp 8 13 (.sp 8 9 (.sp 6 13 (.sp 7 9 (.ft 0x1210284572c6d) (.ft 0x121280e35b542)) (.ft 0xc0489a359185)) (.ft 0x103308e4604a9)) (.ft 0x100105845b5c5)) (.ft 0x144680e17146c)) (.ft 0x1c3200e1629a2)) (.ft 0x163280c253121)) (.ft 0x142281014b963)) (.ft 0xc01894562d24))) (.sp 6 13 (.sp 6 11 (.sp 8 13 (.sp 7 11 (.sp 9 14 (.sp 11 12 (.sp 7 14 (.ft 0xe230d04604a9) (.ft 0xe018584539a5)) (.ft 0x164701016944c)) (.ft 0x1c3200c26a581)) (.ft 0x163280e14b542)) (.ft 0x1a22010162dc3)) (.ft 0xc1408e470cab)) (.ft 0xc0189a44b985)))),((11,0x361449130a246143),(.indep 0x41ac31462)),((11,0x2161449130a246143),(.ft 0xc1188e462605)),((11,0x761449130a246143),(.indep 0x410731483)),((11,0x2361449130a246143),(.ft 0xe220d21830a6))
]
def rows:List (ℕ × ℕ):=casesX.map Prod.fst
set_option maxHeartbeats 6000000 in
private theorem checked:(casesX.all fun p=>replay p.1.1 p.1.2 p.2 0 0)=true:=by
  decide +kernel
lemma terminal (C:SimpleGraph (Fin 19)) (ht:C.CliqueFree 3)
    (h7: ∀ I:Finset (Fin 19),I.card=7 → ¬ C.IsIndepSet (I:Set (Fin 19)))
    (lab:Fin 19 ↪ Fin 19) (n row:ℕ) (hr:(n,row) ∈ rows) (hm:Matches C lab n row) :
    ∃ f:Fin 10 ↪ Fin 19,∀ i j,i < j →
      (618970019714747783169716278:ℕ).testBit (i.val * 10 + j.val)=false →
        ¬ C.Adj (f i) (f j):=by
  obtain ⟨⟨⟨k,r⟩,t⟩,hp,he⟩:=List.mem_map.mp hr
  change (k,r)=(n,row) at he
  cases he
  have empty (R:V → V → Prop):Records 0 R:=by simp [Records]
  exact replay_sound ht h7 hm t (empty _) (empty _) (List.all_eq_true.mp checked _ hp)
end E1182Partial
namespace Routes
open E1182Low
open scoped Classical
set_option maxHeartbeats 2000000 in
lemma walk_all (p:ℕ) (hp:p ≤ 3):Walk blocked [[]] (domains p):=by
  interval_cases p
  · exact .more _ _ _ check_layer0_0 (.more _ _ _ check_layer0_1 (.more _ _ _ check_layer0_2
      (.more _ _ _ check_layer0_3 (.more _ _ _ check_layer0_4 (.more _ _ _ check_layer0_5
      (.more _ _ _ check_layer0_6 (.more _ _ _ check_layer0_7 (.more _ _ _ check_layer0_8
      (.more _ _ _ check_layer0_9 (.more _ _ _ check_layer0_10 .nil))))))))))
  · exact .more _ _ _ check_init0 (.more _ _ _ check_layer1_1 (.more _ _ _ check_layer1_2
      (.more _ _ _ check_layer1_3 (.more _ _ _ check_layer1_4 (.more _ _ _ check_layer1_5
      (.more _ _ _ check_layer1_6 (.more _ _ _ check_layer1_7 (.more _ _ _ check_layer1_8 .nil))))))))
  · exact .more _ _ _ check_init0 (.more init1 _ _ check_init1 (.more _ _ _ check_layer2_2
      (.more _ _ _ check_layer2_3 (.more _ _ _ check_layer2_4 (.more _ _ _ check_layer2_5
      (.more _ _ _ check_layer2_6 (.more _ _ _ check_layer2_7 .nil)))))))
  · exact .more _ _ _ check_init0 (.more init1 _ _ check_init1 (.more init2 _ _ check_init2
      (.more _ _ _ check_layer3_3 (.more _ _ _ check_layer3_4 (.more _ _ _ check_layer3_5
      (.more _ _ _ check_layer3_6 .nil))))))
def unpack (q:ℕ × ℕ):Row:=(List.range q.1).map fun j=>(q.2 >>> (6*j)) % 64
set_option maxHeartbeats 1000000 in
lemma agree:blocked=E1182Partial.rows.map unpack:=by decide +kernel
lemma coverage (C:SimpleGraph V) (tri:C.CliqueFree 3)
    (S:Finset V) (hs:S.card=6) (hi:C.IsIndepSet (S:Set V))
    (enough:10 ≤ 2 * count C S 1 + count C S 2)
    (more:count C S 1=0 → 11 ≤ count C S 2 + count C S 3)
    (no7: ∀ I:Finset V,I.card=7 → ¬ C.IsIndepSet (I:Set V)) :
    ∃ f:Fin 10 ↪ V,∀ i j,i < j →
      (618970019714747783169716278:ℕ).testBit (i.val * 10 + j.val)=false →
        ¬ C.Adj (f i) (f j):=by
  apply from_counts C tri S hs hi enough more no7
  intro A hA ind p hp P Q hP hQ one two extra
  obtain ⟨bs,nd,out,allowed⟩:=encode C A hA p P Q hP hQ one two extra
  have start: ∃ r ∈ ([[]]:List Row),Reach C A [] r :=
    ⟨[],List.mem_singleton_self _,(A.orderEmbOfFin hA).toEmbedding,
      A.orderEmbOfFin_mem hA,(List.nil_sublist _).subperm⟩
  obtain ⟨r,hr,a,ha,hsub⟩:=walk_sound (walk_all p hp) C A [] bs allowed start
  rw [List.append_nil] at hsub
  obtain ⟨lab,hin,hcol⟩:=realize C A ind a ha bs.reverse (List.nodup_reverse.mpr nd)
    (fun b hb=>out b (List.mem_reverse.mp hb)) r hsub
  rw [agree] at hr
  obtain ⟨⟨n,w⟩,hw,rfl⟩:=List.mem_map.mp hr
  refine E1182Partial.terminal C tri no7 lab n w hw ⟨hin,?_⟩
  intro i j hi hj hjn
  have lt:j.val - 6 < n:=by omega
  have hlen:(unpack (n,w)).length=n:=by simp [unpack]
  have col:=hcol i j hi hj (by rwa [hlen])
  simpa [unpack,List.getElem?_range lt,E1182Partial.column] using col
end Routes
namespace E1182Root
open SimpleGraph Finset E1182Low
open scoped Classical
abbrev V:=Fin 19
def Fits (C:SimpleGraph V):Prop :=
  ∃ f:Fin 10 ↪ V,∀ i j,i < j →
    (618970019714747783169716278:ℕ).testBit (i.val * 10 + j.val)=false →
      ¬ C.Adj (f i) (f j)
lemma sparse_counts (C:SimpleGraph V) (A D:Finset V) (hd:D.card=12)
    (outside: ∀ b ∈ D,b ∉ A) (pos: ∀ b ∈ D,1 ≤ (A.filter (C.Adj b)).card)
    (total: ∑ b ∈ D,(A.filter (C.Adj b)).card ≤ 26) :
    10 ≤ 2 * count C A 1 + count C A 2 ∧
    (count C A 1=0 → 11 ≤ count C A 2 + count C A 3):=by
  let d (b:V):=(A.filter (C.Adj b)).card
  change ∑ b ∈ D,d b ≤ 26 at total
  have indicator (k:ℕ):(∑ b ∈ D,if d b=k then 1 else (0:ℕ)) ≤ count C A k:=by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact card_le_card fun b h=>mem_filter.mpr
      ⟨mem_compl.mpr (outside _ (mem_filter.mp h).1),(mem_filter.mp h).2⟩
  have packed:(∑ _b ∈ D,(3:ℕ)) ≤ ∑ b ∈ D,
      (d b + 2 * (if d b=1 then 1 else 0) + (if d b=2 then 1 else 0)):=by
    apply sum_le_sum
    intro b hb
    have hh:1 ≤ d b:=pos _ hb
    split_ifs <;> omega
  rw [sum_const,hd,smul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum] at packed
  have extra:(∑ _b ∈ D,(4:ℕ)) ≤ ∑ b ∈ D,
      (d b + 3 * (if d b=1 then 1 else 0) + 2 * (if d b=2 then 1 else 0) +
        (if d b=3 then 1 else 0)):=by
    apply sum_le_sum
    intro b hb
    have hh:1 ≤ d b:=pos _ hb
    split_ifs <;> omega
  rw [sum_const,hd,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum] at extra
  have h1:=indicator 1
  have h2:=indicator 2
  have h3:=indicator 3
  omega
lemma heavy (C:SimpleGraph V) (tri:C.CliqueFree 3) (deg: ∀ x,C.degree x ≤ 6)
    (no7: ∀ I:Finset V,I.card=7 → ¬ C.IsIndepSet (I:Set V))
    (avoid: ¬ Fits C) (v:V) (hv:C.degree v=6) :
    33 ≤ ∑ a ∈ C.neighborFinset v,C.degree a:=by
  obtain ⟨A,D,ha,ind,_,vadj,hd,props,_,_,sum⟩:=root_six C tri deg no7 v hv
  have eq:A=C.neighborFinset v:=eq_of_subset_of_card_le
    (fun a h=>(C.mem_neighborFinset v a).mpr (vadj a h))
    (by rw [C.card_neighborFinset_eq_degree,hv,ha])
  rw [← eq]
  by_contra! h
  obtain ⟨enough,more⟩:=sparse_counts C A D hd (fun b hb=>(props b hb).1)
    (fun b hb=>(props b hb).2.2)
    (Nat.le_of_add_le_add_right (sum.trans_le (Nat.le_of_lt_succ (n:=32) h)))
  exact avoid (Routes.coverage C tri A ha ind enough more no7)
lemma dense_six (C:SimpleGraph V) (tri:C.CliqueFree 3) (deg: ∀ x,C.degree x ≤ 6)
    (no7: ∀ I:Finset V,I.card=7 → ¬ C.IsIndepSet (I:Set V))
    (avoid: ¬ Fits C) (v:V) (hv:C.degree v=6) :
    3 ≤ ((C.neighborFinset v).filter fun a=>C.degree a=6).card:=by
  have h:=heavy C tri deg no7 avoid v hv
  have bound: ∑ a ∈ C.neighborFinset v,C.degree a ≤
      ∑ a ∈ C.neighborFinset v,(5 + if C.degree a=6 then 1 else 0):=by
    apply sum_le_sum
    intro a _
    have:=deg a
    split <;> omega
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    C.card_neighborFinset_eq_degree,hv] at bound
  omega
end E1182Root
namespace E1182Orient
open SimpleGraph Finset
open scoped Classical
noncomputable def cross (C:SimpleGraph (Fin 19)) (S T:Finset (Fin 19)):ℕ :=
  ∑ x ∈ S,(T.filter (C.Adj x)).card
noncomputable def twiceEdge (C:SimpleGraph (Fin 19)) (D:Finset (Fin 19)):ℕ :=
  ∑ x ∈ D,(D.filter (C.Adj x)).card
lemma cross_comm (C:SimpleGraph (Fin 19)) (S T:Finset (Fin 19)) :
    cross C S T=cross C T S:=by
  unfold cross
  simp_rw [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _=>sum_congr rfl fun x _=>by simp only [C.adj_comm y x]
lemma cross_union_right (C:SimpleGraph (Fin 19)) (S T U:Finset (Fin 19))
    (h:Disjoint T U):cross C S (T ∪ U)=cross C S T + cross C S U:=by
  unfold cross
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_union,card_union_of_disjoint (disjoint_filter_filter h)]
lemma twiceEdge_union (C:SimpleGraph (Fin 19)) (Y Z:Finset (Fin 19)) (h:Disjoint Y Z)
    (ind: ∀ x ∈ Y,∀ y ∈ Y,¬ C.Adj x y) :
    twiceEdge C (Y ∪ Z)=2 * cross C Z Y + cross C Z Z:=by
  have zero:cross C Y Y=0:=sum_eq_zero fun x hx =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun y hy=>ind x hx y hy)
  have e:twiceEdge C (Y ∪ Z)=cross C (Y ∪ Z) (Y ∪ Z):=rfl
  rw [e,cross_union_right C _ Y Z h,cross_comm C _ Y,cross_comm C _ Z,
    cross_union_right C _ Y Z h,cross_union_right C _ Y Z h,zero,cross_comm C Y Z]
  omega
lemma orient (C:SimpleGraph (Fin 19)) (tri:C.CliqueFree 3)
    (deg: ∀ x,C.degree x ≤ 6) (v w:Fin 19) (hvw:C.Adj v w)
    (hv:C.degree v=6) (hw:C.degree w=6) :
    twiceEdge C (insert v (C.neighborFinset v))ᶜ ≤ 42 ∨
      twiceEdge C (insert w (C.neighborFinset w))ᶜ ≤ 42:=by
  have no3 (x y z) (h1:C.Adj x y) (h2:C.Adj x z) (h3:C.Adj y z):False :=
    tri {x,y,z} (is3Clique_triple_iff.mpr ⟨h1,h2,h3⟩)
  obtain ⟨X,hX⟩ : ∃ X,X=(C.neighborFinset v).erase w:=⟨_,rfl⟩
  obtain ⟨Y,hY⟩ : ∃ Y,Y=(C.neighborFinset w).erase v:=⟨_,rfl⟩
  obtain ⟨Z,hZ⟩ : ∃ Z,Z=(C.neighborFinset v ∪ C.neighborFinset w)ᶜ:=⟨_,rfl⟩
  have memX (x):x ∈ X ↔ x ≠ w ∧ C.Adj v x:=by
    rw [hX,mem_erase,C.mem_neighborFinset v x]
  have memY (x):x ∈ Y ↔ x ≠ v ∧ C.Adj w x:=by
    rw [hY,mem_erase,C.mem_neighborFinset w x]
  have memZ (x):x ∈ Z ↔ ¬ C.Adj v x ∧ ¬ C.Adj w x:=by
    rw [hZ,mem_compl,mem_union,C.mem_neighborFinset v x,C.mem_neighborFinset w x,not_or]
  have cardZ:Z.card=7:=by
    have dis:Disjoint (C.neighborFinset v) (C.neighborFinset w) :=
      disjoint_left.mpr fun x h1 h2 =>
        no3 v w x hvw ((C.mem_neighborFinset v x).mp h1) ((C.mem_neighborFinset w x).mp h2)
    rw [hZ,card_compl,card_union_of_disjoint dis,C.card_neighborFinset_eq_degree,
      C.card_neighborFinset_eq_degree,hv,hw,Fintype.card_fin]
  have dXZ:Disjoint X Z:=disjoint_left.mpr fun x h1 h2 =>
    ((memZ x).mp h2).1 ((memX x).mp h1).2
  have dYZ:Disjoint Y Z:=disjoint_left.mpr fun x h1 h2 =>
    ((memZ x).mp h2).2 ((memY x).mp h1).2
  have dXY:Disjoint X Y:=disjoint_left.mpr fun x h1 h2 =>
    no3 v w x hvw ((memX x).mp h1).2 ((memY x).mp h2).2
  have Dv:(insert v (C.neighborFinset v))ᶜ=Y ∪ Z:=by
    ext x
    rw [mem_compl,mem_insert,C.mem_neighborFinset v x,mem_union,memY,memZ]
    have h1:C.Adj w x → ¬ C.Adj v x:=fun h2 h1=>no3 v w x hvw h1 h2
    have h2:x=v → C.Adj w x:=fun h=>h ▸ hvw.symm
    tauto
  have Dw:(insert w (C.neighborFinset w))ᶜ=X ∪ Z:=by
    ext x
    rw [mem_compl,mem_insert,C.mem_neighborFinset w x,mem_union,memX,memZ]
    have h1:C.Adj v x → ¬ C.Adj w x:=fun h1 h2=>no3 v w x hvw h1 h2
    have h2:x=w → C.Adj v x:=fun h=>h ▸ hvw
    tauto
  have sum:cross C Z X + cross C Z Y + cross C Z Z ≤ 42:=by
    rw [← cross_union_right C Z X Y dXY,
      ← cross_union_right C Z (X ∪ Y) Z (disjoint_union_left.mpr ⟨dXZ,dYZ⟩)]
    have bound:cross C Z (X ∪ Y ∪ Z) ≤ ∑ _z ∈ Z,6:=by
      refine sum_le_sum fun z _=>le_trans (card_le_card fun x hx => ?_)
        ((C.card_neighborFinset_eq_degree z).trans_le (deg z))
      exact (C.mem_neighborFinset z x).mpr (mem_filter.mp hx).2
    rwa [sum_const,cardZ] at bound
  rw [Dv,Dw,
    twiceEdge_union C Y Z dYZ fun x hx y hy h=>no3 w x y ((memY x).mp hx).2 ((memY y).mp hy).2 h,
    twiceEdge_union C X Z dXZ fun x hx y hy h=>no3 v x y ((memX x).mp hx).2 ((memX y).mp hy).2 h]
  omega
end E1182Orient
namespace E1182Root
open SimpleGraph Finset E1182Orient
open scoped Classical
def padded (C:SimpleGraph V) (v:V) (A B:Finset V) (T:V → Finset V) (x y:V):Prop :=
  (x ∈ B ∧ y ∈ B ∧ C.Adj x y) ∨
  (x ∈ A ∧ (y=v ∨ y ∈ T x)) ∨ (y ∈ A ∧ (x=v ∨ x ∈ T y))
def viable (C:SimpleGraph V) (v:V) (A B:Finset V):Prop :=
  ∃ T:V → Finset V,
    (∀ a ∈ A,Maximal (fun s:Finset V=>s ⊆ B ∧ C.IsIndepSet (s:Set V)) (T a)) ∧
    (∀ b ∈ B,∃ a ∈ A,b ∈ T a) ∧
    (∀ I:Finset V,I ⊆ insert v (A ∪ B) → I.card=7 →
      ¬ ∀ x ∈ I,∀ y ∈ I,x ≠ y → ¬ padded C v A B T x y) ∧
    (∀ f:Fin 10 ↪ V,(∀ i,f i ∈ insert v (A ∪ B)) →
      ¬ ∀ i j,i < j → (618970019714747783169716278:ℕ).testBit (i.val * 10 + j.val)=false →
        ¬ padded C v A B T (f i) (f j))
lemma prefix_viable (C:SimpleGraph V) (tri:C.CliqueFree 3)
    (no7: ∀ I:Finset V,I.card=7 → ¬ C.IsIndepSet (I:Set V)) (avoid: ¬ Fits C)
    (v:V) (A B:Finset V) (ha:A.card=6) (eq:A=C.neighborFinset v)
    (out: ∀ b ∈ B,b ∉ A):viable C v A B:=by
  have mem (x):x ∈ A ↔ C.Adj v x:=by rw [eq,C.mem_neighborFinset]
  have ind:C.IsIndepSet (A:Set V):=fun x hx y hy ne e =>
    C.isIndepSet_neighborSet_of_triangleFree tri v ((mem x).mp hx) ((mem y).mp hy) ne e
  have grow (a:V) : ∃ s,B.filter (C.Adj a) ⊆ s ∧
      Maximal (fun s:Finset V=>s ⊆ B ∧ C.IsIndepSet (s:Set V)) s:=by
    let fam:Set (Finset V):={s | s ⊆ B ∧ C.IsIndepSet (s:Set V)}
    have start:B.filter (C.Adj a) ∈ fam:=by
      refine ⟨filter_subset _ _,?_⟩
      intro x hx y hy ne e
      exact C.isIndepSet_neighborSet_of_triangleFree tri a (mem_filter.mp hx).2 (mem_filter.mp hy).2 ne e
    exact fam.toFinite.exists_le_maximal start
  choose T sub maxT using grow
  let P:=insert v (A ∪ B)
  have cross (a:V) (ha':a ∈ A) (x:V) (hx:x ∈ P) (e:C.Adj a x) :
      x=v ∨ x ∈ T a:=by
    rcases mem_insert.mp hx with rfl | hx
    · exact Or.inl rfl
    rcases mem_union.mp hx with h | h
    · exact (ind ha' h e.ne e).elim
    · exact Or.inr (sub a (mem_filter.mpr ⟨h,e⟩))
  have cover (x y:V) (hx:x ∈ P) (hy:y ∈ P) (e:C.Adj x y):padded C v A B T x y:=by
    by_cases h:x ∈ A
    · exact Or.inr (Or.inl ⟨h,cross x h y hy e⟩)
    by_cases k:y ∈ A
    · exact Or.inr (Or.inr ⟨k,cross y k x hx e.symm⟩)
    have bx:=(mem_insert.mp hx).resolve_left (fun he=>k ((mem y).mpr (he ▸ e)))
    have by':=(mem_insert.mp hy).resolve_left (fun he=>h ((mem x).mpr (he ▸ e.symm)))
    exact Or.inl ⟨(mem_union.mp bx).resolve_left h,(mem_union.mp by').resolve_left k,e⟩
  refine ⟨T,fun a _=>maxT a,?_,?_,?_⟩
  · intro b hb
    by_contra! no
    have away (a) (h:a ∈ A) (e:C.Adj a b):=no a h (sub a (mem_filter.mpr ⟨hb,e⟩))
    apply no7 (insert b A) (by rw [card_insert_of_notMem (out b hb),ha])
    intro i hi j hj ne e
    rcases mem_insert.mp hi with rfl | hiA
    · rcases mem_insert.mp hj with rfl | hj
      · exact ne rfl
      · exact away j hj e.symm
    · rcases mem_insert.mp hj with rfl | hj
      · exact away i hiA e
      · exact ind hiA hj ne e
  · intro I hI size empty
    exact no7 I size fun x hx y hy ne e=>empty x hx y hy ne (cover x y (hI hx) (hI hy) e)
  · intro f hf fits
    exact avoid ⟨f,fun i j lt bit e=>fits i j lt bit (cover _ _ (hf i) (hf j) e)⟩
def SparseCase:Prop := ∀ (C:SimpleGraph V) (v:V) (A D:Finset V),
  A.card=6 → v ∉ A → D=(insert v A)ᶜ → D.card=12 → C.CliqueFree 3 →
  twiceEdge C D ≤ 42 → (∀ x ∈ D,(D.filter (C.Adj x)).card ≤ 5) →
  (∀ I:Finset V,I ⊆ D → I.card=6 → ¬ C.IsIndepSet (I:Set V)) →
  ∃ B ⊆ D,¬ viable C v A B
lemma finish_sparse (small:SparseCase) (C:SimpleGraph V) (tri:C.CliqueFree 3)
    (no7: ∀ I:Finset V,I.card=7 → ¬ C.IsIndepSet (I:Set V)) (avoid: ¬ Fits C)
    (v:V) (hv:C.degree v=6) (bound:twiceEdge C (insert v (C.neighborFinset v))ᶜ ≤ 42):False:=by
  let A:=C.neighborFinset v
  let D:=(insert v A)ᶜ
  have ha:A.card=6:=(C.card_neighborFinset_eq_degree v).trans hv
  have hvA:v ∉ A:=C.notMem_neighborFinset_self v
  have hd:D.card=12:=by rw [card_compl,card_insert_of_notMem hvA,ha,Fintype.card_fin]
  have mem (b:V) (h:b ∈ D):b ≠ v ∧ b ∉ A:=not_or.mp (fun he=>mem_compl.mp h (mem_insert.mpr he))
  have alpha (I:Finset V) (hi:I ⊆ D) (sz:I.card=6) (ind:C.IsIndepSet (I:Set V)):False:=by
    have away (b) (h:b ∈ I) (e:C.Adj v b):=(mem b (hi h)).2 ((C.mem_neighborFinset v b).mpr e)
    apply no7 (insert v I) (by rw [card_insert_of_notMem (fun h=>(mem v (hi h)).1 rfl),sz])
    intro i h j k ne e
    rcases mem_insert.mp h with rfl | hiI
    · rcases mem_insert.mp k with rfl | k
      · exact ne rfl
      · exact away _ k e
    · rcases mem_insert.mp k with rfl | k
      · exact away _ hiI e.symm
      · exact ind hiI k ne e
  have deg (x) (_:x ∈ D):(D.filter (C.Adj x)).card ≤ 5:=by
    by_contra! big
    obtain ⟨I,hI,sz⟩:=exists_subset_card_eq (show 6 ≤ (D.filter (C.Adj x)).card from big)
    exact alpha I (hI.trans (filter_subset _ _)) sz fun i h j k ne e =>
      C.isIndepSet_neighborSet_of_triangleFree tri x (mem_filter.mp (hI h)).2 (mem_filter.mp (hI k)).2 ne e
  obtain ⟨B,sub,fail⟩:=small C v A D ha hvA rfl hd tri bound deg alpha
  exact fail (prefix_viable C tri no7 avoid v A B ha rfl (fun b h=>(mem b (sub h)).2))
lemma conditional_H1 (small:SparseCase) :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R2.H1:=by
  intro C tri deg no7 _ _ _ _ _ hv6
  obtain ⟨v,hv⟩:=hv6
  change Fits C
  by_contra avoid
  obtain ⟨w,hw⟩:=card_pos.mp (show 0 < ((C.neighborFinset v).filter (fun a=>C.degree a=6)).card
    from lt_of_lt_of_le (by decide:0 < 3) (dense_six C tri deg no7 avoid v hv))
  obtain ⟨adj,hw⟩:=mem_filter.mp hw
  rcases orient C tri deg v w ((C.mem_neighborFinset v w).mp adj) hv hw with hv' | hw'
  · exact finish_sparse small C tri no7 avoid v hv hv'
  · exact finish_sparse small C tri no7 avoid w hw hw'
end E1182Root
namespace E1182Orient
open Finset SimpleGraph
open scoped Classical
def budgetOK (C:SimpleGraph (Fin 19)) (B:Finset (Fin 19)):Prop :=
  ∀ y ∈ B,twiceEdge C B + 2 * (12 - B.card) * (B.filter (C.Adj y)).card ≤ 42
lemma insert_cost (C:SimpleGraph (Fin 19)) (B:Finset (Fin 19)) (x:Fin 19) (hx:x ∉ B) :
    twiceEdge C (insert x B)=2 * (B.filter (C.Adj x)).card + twiceEdge C B:=by
  have dis:Disjoint ({x}:Finset (Fin 19)) B:=disjoint_singleton_left.mpr hx
  have eq:=twiceEdge_union C {x} B dis (by simp)
  rw [singleton_union,cross_comm C B {x}] at eq
  have one:cross C {x} B=(B.filter (C.Adj x)).card:=by simp [cross]
  rw [one] at eq
  exact eq
lemma reverse_max (C:SimpleGraph (Fin 19)) (D:Finset (Fin 19)) (hd:D.card=12)
    (hc:twiceEdge C D ≤ 42) (P:Finset (Fin 19) → Prop) (base:P ∅)
    (step: ∀ B:Finset (Fin 19),∀ x ∈ D,x ∉ B → B ⊆ D → P B →
      (∀ y ∈ insert x B,((insert x B).filter (C.Adj y)).card ≤ (B.filter (C.Adj x)).card) →
      twiceEdge C B + 2 * (12 - B.card) * (B.filter (C.Adj x)).card ≤ 42 → P (insert x B)) :
    P D:=by
  have go (S:Finset (Fin 19)) (sub:S ⊆ D) (ok:budgetOK C S):P S:=by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with eq | ne
      · rwa [eq]
      obtain ⟨x,hx,high⟩:=exists_max_image S (fun y=>(S.filter (C.Adj y)).card) ne
      let B:=S.erase x
      have out:x ∉ B:=notMem_erase _ _
      have ins:insert x B=S:=insert_erase hx
      have fb:B.filter (C.Adj x)=S.filter (C.Adj x):=by
        ext y
        simp only [B,mem_filter,mem_erase]
        exact ⟨fun h=>⟨h.1.2,h.2⟩,fun h=>⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
      have sz:B.card < 12:=lt_of_lt_of_le (card_erase_lt_of_mem hx)
        ((card_le_card sub).trans hd.le)
      have cost:twiceEdge C B + 2 * (12 - B.card) * (B.filter (C.Adj x)).card ≤ 42:=by
        have bound:=ok x hx
        have eq:=insert_cost C B x out
        rw [ins] at eq
        have card:S.card=B.card + 1:=by rw [← ins,card_insert_of_notMem out]
        rw [eq,← fb,card] at bound
        have split:2 * (12 - B.card)=2 + 2 * (12 - (B.card + 1)):=by omega
        rw [split,add_mul]
        omega
      have old:budgetOK C B:=by
        intro y hy
        apply le_trans _ cost
        apply Nat.add_le_add_left
        apply Nat.mul_le_mul_left
        rw [fb]
        exact le_trans (card_le_card (filter_subset_filter _ (erase_subset x S)))
          (high y (mem_of_mem_erase hy))
      have subB:B ⊆ D:=(erase_subset x S).trans sub
      have prev:=ih B (erase_ssubset hx) subB old
      rw [← ins]
      exact step B x (sub hx) out subB prev (by rw [ins,fb]; exact high) cost
  exact go D (Subset.refl _) (by intro y _; simpa [hd] using hc)
end E1182Orient
namespace SparseBits
def widths:ℕ → ℕ → ℕ → ℕ:=Nat.rec (fun _ _=>1) fun _ prev k t =>
  match k,t with
  | _,0=>1
  | 0,_+1=>0
  | m+1,s+1=>prev m (s+1) + prev (m+1) s
def width (k t:ℕ):=widths (k+t) k t
lemma width_zero (k:ℕ):width k 0=1:=by cases k <;> rfl
lemma width_step (k t:ℕ):width (k+1) (t+1)=width k (t+1) + width (k+1) t:=by
  unfold width
  rw [Nat.add_succ (k+1) t,Nat.succ_add k t,Nat.add_succ k t]
  rfl
def ones (n:ℕ):ℕ:=(1 <<< n) - 1
def joinBits (lo hi offset:ℕ):ℕ:=(lo &&& ones offset) ||| (hi <<< offset)
lemma ones_bit (n i:ℕ):(ones n).testBit i=decide (i < n):=by
  simp [ones,Nat.shiftLeft_eq]
lemma join_low (lo hi a r:ℕ) (lt:r < a) :
    (joinBits lo hi a).testBit r=lo.testBit r:=by
  simp [joinBits,ones_bit,lt,not_le.mpr lt]
lemma join_high (lo hi a r:ℕ) :
    (joinBits lo hi a).testBit (a+r)=hi.testBit r:=by
  simp [joinBits,ones_bit]
def slots (dom:ℕ):ℕ → ℕ → ℕ → ℕ → ℕ:=Nat.rec (fun _ _ _=>0) fun _ prev k t i =>
  match k,t with
  | m+1,s+1=>if Nat.ble dom m then joinBits (prev m (s+1) i)
      (if Nat.beq i 0 then (if Nat.beq m dom then ones (width (m+1) s) else 0)
       else prev (m+1) s (i-1)) (width m (s+1)) else 0
  | _,_=>0
def slot (k t i dom:ℕ):=slots dom (k+t) k t i
lemma slot_step (k t i dom:ℕ):slot (k+1) (t+1) i dom =
    if dom ≤ k then joinBits (slot k (t+1) i dom)
      (if i=0 then (if k=dom then ones (width (k+1) t) else 0)
       else slot (k+1) t (i-1) dom) (width k (t+1)) else 0:=by
  unfold slot
  rw [Nat.add_succ (k+1) t,Nat.succ_add k t,Nat.add_succ k t]
  simp only [slots,Nat.rec_add_one,Nat.ble_eq,Nat.beq_eq]
lemma slot_coverage (k:ℕ) (xs:List ℕ) (sorted:xs.Pairwise (· ≥ ·))
    (bound: ∀ x ∈ xs,x < k) : ∃ r < width k xs.length,
    ∀ (i:ℕ) (hi:i < xs.length) (dom:ℕ),
      (slot k xs.length i dom).testBit r=decide (xs[i]=dom):=by
  match k,xs with
  | k,[]=>exact ⟨0,by simp [width_zero],fun _ h=>by simp at h⟩
  | 0,x::xs=>exact (Nat.not_lt_zero _ (bound x List.mem_cons_self)).elim
  | k+1,x::xs =>
    have hh:=List.pairwise_cons.mp sorted
    by_cases eq:x=k
    · subst x
      obtain ⟨r,lt,hr⟩:=slot_coverage (k+1) xs hh.2
        (fun y hy=>bound y (List.mem_cons_of_mem _ hy))
      refine ⟨width k (xs.length+1)+r,?_,?_⟩
      · rw [List.length_cons,width_step]; exact Nat.add_lt_add_left lt _
      intro i hi dom
      by_cases lim:dom ≤ k
      case neg =>
        have lb:=bound _ (List.getElem_mem (l:=k::xs) hi)
        have ne:(k::xs)[i] ≠ dom:=by omega
        simp [slot_step,lim,ne]
      cases i with
      | zero =>
        rw [List.length_cons,slot_step,if_pos lim,join_high]
        by_cases e:k=dom
        · subst dom; simp [ones_bit,lt]
        · simp [e]
      | succ i =>
        rw [List.length_cons,slot_step,if_pos lim,join_high]
        simpa using hr i (Nat.lt_of_succ_lt_succ hi) dom
    · have hx:=bound x List.mem_cons_self
      have sm: ∀ y ∈ x::xs,y < k:=by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · have:=hh.1 y hy; omega
      obtain ⟨r,lt,hr⟩:=slot_coverage k (x::xs) sorted sm
      refine ⟨r,?_,?_⟩
      · rw [List.length_cons,width_step]; exact Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _)
      intro i hi dom
      by_cases lim:dom ≤ k
      case neg =>
        have lb:=bound _ (List.getElem_mem (l:=x::xs) hi)
        have ne:(x::xs)[i] ≠ dom:=by omega
        simp [slot_step,lim,ne]
      rw [List.length_cons] at lt
      rw [List.length_cons,slot_step,if_pos lim,join_low _ _ _ _ lt]
      exact hr i hi dom
termination_by k + xs.length
end SparseBits
namespace SparseBits
def step (x:ℕ):ℕ → List ℕ → List ℕ
  | _,[]=>[]
  | p,c :: cs=>(c ||| (x &&& p)) :: step x c cs
def threshold (all:ℕ) (xs:List ℕ) (r:ℕ):ℕ :=
  (xs.foldl (fun cs x=>step x all cs) (List.replicate r 0)).getLastD all
private def Counts (j n:ℕ):ℕ → List ℕ → Prop
  | _,[]=>True
  | k,c :: cs=>(c.testBit j=true ↔ k ≤ n) ∧ Counts j n (k + 1) cs
private lemma counts_zero (j:ℕ) : ∀ r k,Counts j 0 (k + 1) (List.replicate r 0)
  | 0,_=>trivial
  | r + 1,k=>⟨by simp,counts_zero j r (k + 1)⟩
private lemma counts_step (j n x:ℕ) : ∀ (cs:List ℕ) (k p:ℕ),
    (p.testBit j=true ↔ k ≤ n) → Counts j n (k + 1) cs →
    Counts j (n + if x.testBit j=true then 1 else 0) (k + 1) (step x p cs)
  | [],_,_,_,_=>trivial
  | c :: cs,k,p,hp,⟨hc,hcs⟩=>by
    refine ⟨?_,counts_step j n x cs (k + 1) c hc hcs⟩
    rw [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,hc,hp]
    split_ifs with h <;> simp only [h,true_and,false_and,or_false,Bool.false_eq_true] <;> omega
private lemma step_length (x:ℕ) : ∀ (cs:List ℕ) (p:ℕ),(step x p cs).length=cs.length
  | [],_=>rfl
  | c :: cs,_=>congrArg (· + 1) (step_length x cs c)
private lemma counts_fold (all j:ℕ) (h:all.testBit j=true) :
    ∀ (xs cs:List ℕ) (n:ℕ),Counts j n 1 cs →
    Counts j (n + (xs.filter fun x=>x.testBit j).length) 1
        (xs.foldl (fun cs x=>step x all cs) cs) ∧
      (xs.foldl (fun cs x=>step x all cs) cs).length=cs.length
  | [],_,_,hc=>⟨hc,rfl⟩
  | x :: xs,cs,n,hc=>by
    obtain ⟨h1,h2⟩:=counts_fold all j h xs (step x all cs) _
      (counts_step j n x cs 0 all (by simp [h]) hc)
    refine ⟨?_,h2.trans (step_length x cs all)⟩
    have e:n + ((x :: xs).filter fun x=>x.testBit j).length =
        (n + if x.testBit j=true then 1 else 0) + (xs.filter fun x=>x.testBit j).length:=by
      rw [List.filter_cons]
      split_ifs <;> simp only [List.length_cons,Nat.add_zero]
      omega
    rw [e]
    exact h1
private lemma counts_last (j n:ℕ) : ∀ (cs:List ℕ) (k p:ℕ),
    (p.testBit j=true ↔ k ≤ n) → Counts j n (k + 1) cs →
    ((cs.getLastD p).testBit j=true ↔ k + cs.length ≤ n)
  | [],_,_,hp,_=>hp
  | c :: cs,k,p,_,⟨hc,hcs⟩=>by
    rw [List.getLastD_cons,counts_last j n cs (k + 1) c hc hcs,List.length_cons]
    omega
lemma threshold_bit (all:ℕ) (xs:List ℕ) (r j:ℕ) (h:all.testBit j=true) :
    (threshold all xs r).testBit j=true ↔
      r ≤ (xs.filter (fun x=>x.testBit j)).length:=by
  obtain ⟨h1,h2⟩:=counts_fold all j h xs (List.replicate r 0) 0 (counts_zero j r 0)
  have:=counts_last j _ _ 0 all (by simp [h]) h1
  rwa [h2,List.length_replicate,Nat.zero_add,Nat.zero_add] at this
end SparseBits
namespace SparseBits
def labels:List (Fin 6):=[0,1,2,3,4,5]
def lit {α:Type} (k:ℕ) (f:ℕ → α):α:=Nat.rec (f 0) (fun i _=>f (i+1)) k
lemma lit_eq {α:Type} (k:ℕ) (f:ℕ → α):lit k f=f k:=by cases k <;> rfl
def tryRole (f:Fin 6 → ℕ) (next:ℕ → ℕ) (mask:ℕ):List (Fin 6) → ℕ
  | []=>0
  | i :: is=>let b:=Nat.shiftLeft 1 i.val
               let a:=tryRole f next mask is
               if mask.testBit i.val then a ||| (f i &&& next (mask ^^^ b)) else a
def matchMask (all:ℕ):List (Fin 6 → ℕ) → ℕ → ℕ
  | []=>fun _=>all
  | f :: fs=>fun mask=>lit mask fun m=>tryRole f (matchMask all fs) m labels
def matchBits (all:ℕ) (roles:List (Fin 6 → ℕ)):=matchMask all roles 63
private lemma tr_ok (f:Fin 6 → ℕ) (next:ℕ → ℕ) (m j:ℕ) (is:List (Fin 6))
    (h:(tryRole f next m is).testBit j=true) :
    ∃ i,m.testBit i.val=true ∧ (f i).testBit j=true ∧ (next (m ^^^ (1 <<< i.val))).testBit j=true:=by
  induction is with
  | nil=>simp [tryRole] at h
  | cons i is ih =>
    rw [tryRole] at h
    split at h
    next p =>
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      rw [Nat.testBit_and,Bool.and_eq_true] at h
      exact ⟨i,p,h⟩
    next=>exact ih h
private lemma mt_ok (a j:ℕ) (rs:List (Fin 6 → ℕ)) (m:ℕ) (h:(matchMask a rs m).testBit j=true) :
    ∃ f:Fin rs.length ↪ Fin 6,∀ i,m.testBit (f i).val=true ∧ ((rs.get i) (f i)).testBit j=true:=by
  induction rs generalizing m with
  | nil=>exact ⟨⟨Fin.elim0,fun i=>i.elim0⟩,fun i=>i.elim0⟩
  | cons r rs ih =>
    simp only [matchMask,lit_eq] at h
    obtain ⟨i,hi,hit,u⟩:=tr_ok _ _ _ _ _ h
    obtain ⟨f,hf⟩:=ih _ u
    have ne (k):(f k).val ≠ i.val:=by
      intro e
      have b:=(hf k).1
      simp [e,Nat.shiftLeft_eq,hi] at b
    refine ⟨⟨Fin.cons i f,Fin.cons_injective_iff.mpr ⟨?_,f.injective⟩⟩,fun k => ?_⟩
    · rintro ⟨k,eq⟩; exact ne k (congrArg Fin.val eq)
    refine Fin.cases ?_ (fun k => ?_) k
    · exact ⟨hi,hit⟩
    · have b:=(hf k).1
      simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,ne k,Ne.symm (ne k)] at b
      exact ⟨b,(hf k).2⟩
lemma match_sound (all:ℕ) (roles:List (Fin 6 → ℕ)) (j:ℕ)
    (h:(matchBits all roles).testBit j=true) :
    ∃ f:Fin roles.length ↪ Fin 6,∀ i,((roles.get i) (f i)).testBit j=true:=by
  obtain ⟨f,hf⟩:=mt_ok all j roles 63 h
  exact ⟨f,fun i=>(hf i).2⟩
end SparseBits
namespace SparseBits
abbrev Cut:=ℕ × ℕ
abbrev Pattern:=List ℕ
def byType (k i d:ℕ):ℕ → ℕ:=Nat.rec 0 fun x a =>
  if d.testBit x then Nat.lor a (slot k 6 i x) else a
def plane (k dom:ℕ) (i:Fin 6):=lit k fun K=>lit i.val fun I=>lit dom fun D=>byType K I D K
lemma byType_bit (k i j y d:ℕ)
    (h: ∀ x,(slot k 6 i x).testBit j=decide (y=x)) (r:ℕ) :
    (byType k i d r).testBit j=(decide (y < r) && d.testBit y):=by
  induction r with
  | zero=>simp [byType]
  | succ r ih =>
    change (if d.testBit r then byType k i d r ||| slot k 6 i r else byType k i d r).testBit j=_
    by_cases e:y=r
    · subst y; cases u:d.testBit r <;> simp [u,ih,h]
    · have q:y < r + 1 ↔ y < r:=by omega
      cases u:d.testBit r <;> simp [u,ih,h,e,q]
def merged:List ℕ → ℕ
  | []=>0
  | x :: xs=>x ||| merged xs
lemma merged_bit {xs:List ℕ} {j:ℕ} (h:(merged xs).testBit j=true) :
    ∃ w ∈ xs,w.testBit j=true:=by
  induction xs with
  | nil=>simp [merged] at h
  | cons x xs ih =>
    rw [merged,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨x,List.mem_cons_self,h⟩
    obtain ⟨w,hw,b⟩:=ih h
    exact ⟨w,List.mem_cons_of_mem _ hw,b⟩
def cutPlane (k:ℕ) (c:Cut) :=
  threshold (ones (width k 6)) (labels.map (plane k c.1)) c.2
def patternPlane (k:ℕ) (p:Pattern) :=
  matchBits (ones (width k 6)) (p.map (plane k))
def covered (k:ℕ) (cs:List Cut) (ps:List Pattern):Bool :=
  (merged (cs.map (cutPlane k)) ||| merged (ps.map (patternPlane k))) == ones (width k 6)
def choice (xs:List ℕ) (i:Fin 6):=xs[i.val]?.getD 0
lemma covered_sound (k:ℕ) (cs:List Cut) (ps:List Pattern)
    (checked:covered k cs ps=true) (xs:List ℕ) (size:xs.length=6)
    (sorted:xs.Pairwise (· ≥ ·)) (bound: ∀ x ∈ xs,x < k) :
    (∃ c ∈ cs,c.2 ≤ (labels.filter (fun i=>c.1.testBit (choice xs i))).length) ∨
    (∃ p ∈ ps,∃ f:Fin p.length ↪ Fin 6,∀ i,
      (p.get i).testBit (choice xs (f i))=true):=by
  obtain ⟨j,lt,good⟩:=slot_coverage k xs sorted bound
  rw [size] at lt
  have all:(ones (width k 6)).testBit j=true:=by simp [ones_bit,lt]
  have valid (m:ℕ) (i:Fin 6):(plane k m i).testBit j=m.testBit (choice xs i):=by
    have hi:i.val < xs.length:=by rw [size]; exact i.isLt
    have hv: ∀ x,(slot k 6 i.val x).testBit j=decide (xs[i.val]=x):=by
      intro x; simpa only [size] using good i.val hi x
    have lb:=bound _ (List.getElem_mem hi)
    simpa only [plane,lit_eq,choice,List.getElem?_eq_getElem hi,Option.getD_some,decide_eq_true lb,Bool.true_and] using byType_bit _ _ _ _ m hv k
  unfold covered at checked
  rw [← beq_iff_eq.mp checked,Nat.testBit_or,Bool.or_eq_true] at all
  rcases all with h|h
  · obtain ⟨w,hw,hit⟩:=merged_bit h
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hw
    have ok:(ones (width k 6)).testBit j=true:=by simp [ones_bit,lt]
    rw [cutPlane,threshold_bit _ _ _ _ ok] at hit
    left
    refine ⟨c,hc,?_⟩
    simpa only [List.filter_map,Function.comp_def,valid,List.length_map] using hit
  · obtain ⟨w,hw,hit⟩:=merged_bit h
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hw
    obtain ⟨f,hf⟩:=match_sound _ _ j hit
    let e:Fin p.length ≃ Fin (p.map (plane k)).length:=finCongr (by simp)
    right
    refine ⟨p,hp,e.toEmbedding.trans f,?_⟩
    intro i
    have eq:(p.map (plane k)).get (e i)=plane k (p.get i):=by
      simp [List.get_eq_getElem,e]
    have hh:=hf (e i)
    rw [eq,valid] at hh
    exact hh
end SparseBits
namespace SparseBits
abbrev Pos:=Fin 10
def positions:=List.finRange 10
def cell (w:ℕ) (i:Pos):=Nat.mod (Nat.shiftRight w (Nat.mul 4 i.val)) 16
def forbidden (i j:Pos):Bool :=
  i != j && !(618970019714747783169716278:ℕ).testBit (10 * min i.val j.val + max i.val j.val)
def validWord (n:ℕ) (adj:ℕ → ℕ) (w:ℕ):Bool:=lit w fun w =>
  positions.all fun i=>lit (cell w i) fun x =>
    (x == 15 || x ≤ n) && positions.all fun j=>lit (cell w j) fun y =>
      (i == j || x == 15 || x != y) &&
      (!forbidden i j || (if x == 15 then y != n else x == n || y ≥ n || !(adj x).testBit y))
def roles (w:ℕ):=positions.filter (fun i=>cell w i == 15)
def avoidSet (w:ℕ) (i:Pos):=merged (positions.map fun j =>
  if forbidden i j then 1 <<< cell w j else 0)
def domain (s:ℕ):List ℕ → ℕ
  | []=>0
  | m :: ms=>(if m &&& s == 0 then 1 else 0) ||| (domain s ms <<< 1)
def pattern (opts:List ℕ) (w:ℕ):Pattern :=
  (roles w).map (fun i=>domain (avoidSet w i) opts)
def vertices (n s:ℕ):=(List.range n).filter (s.testBit ·)
def validCut (n:ℕ) (adj:ℕ → ℕ) (s:ℕ):Bool :=
  (vertices n s).all (fun i=>adj i &&& s == 0)
def cut (n:ℕ) (opts:List ℕ) (s:ℕ):Cut :=
  (domain s opts,7 - (vertices n s).length)
def fields (p shift size count:ℕ) :=
  (List.range count).map fun i=>Nat.land (Nat.shiftRight p (Nat.add shift (Nat.mul size i))) (ones size)
def words (p:ℕ):=fields p 11 40 (p % 64)
def cuts (p:ℕ):=fields p (11 + 40*(p % 64)) 12 ((p >>> 6) % 32)
def packetSpec (n:ℕ) (adj:ℕ → ℕ) (opts:List ℕ) (p:ℕ):Bool :=
  (words p).all (validWord n adj) && (cuts p).all (validCut n adj) &&
    covered opts.length ((cuts p).map (cut n opts)) ((words p).map (pattern opts))
def nib (w s:ℕ):=(w >>> s) % 16
def spread (j:Pos):=merged (positions.map fun i=>if forbidden i j then 1 <<< (16*i.val) else 0)
def table:List (ℕ × ℕ):=[(0,22301085486089920166696523540405358124072960),(4,22301085486089920167905467806482586031620096),(8,22301085480897623309370640177952089702400000),(12,22301085486089920166696523540123883147362305),(16,22301085486089920167905449359738516617101312),(20,22301085486089840938534027722530367607996416),(24,22301085486089840938534027722811842584707073),(28,22301085480897623309370640178233564679176193),(32,5192376087906286159508272029171713),(36,5192376087906286159508272029171713)]
def avoids (w:ℕ):=merged (table.map fun e=>e.2 <<< nib w e.1)
def lane (n:ℕ) (adj:ℕ → ℕ) (x:ℕ) :=
  if x=15 then 1 <<< n else if x=n then 0 else adj x &&& ones n
def lanes (n:ℕ) (adj:ℕ → ℕ) (w:ℕ) :=
  merged (table.map fun e=>lane n adj (nib w e.1) <<< (4*e.1))
def fresh (w:ℕ):List (ℕ × ℕ) → ℕ → Bool
  | [],_=>true
  | e :: es,s=>lit (nib w e.1) fun x=>if x=15 then fresh w es s else
      !s.testBit x && lit (s ||| 1 <<< x) (fresh w es)
def fastWord (n:ℕ) (adj:ℕ → ℕ) (w:ℕ):Bool:=lit w fun w =>
  (table.all fun e=>nib w e.1 == 15 || nib w e.1 ≤ n) && fresh w table 0 &&
    (avoids w &&& lanes n adj w) == 0
def fastPat (opts:List ℕ) (w:ℕ):Pattern:=lit (avoids w) fun a =>
  (table.filter fun e=>nib w e.1 == 15).map fun e =>
    lit ((a >>> (4*e.1)) &&& ones 16) fun s=>domain s opts
def packet (n:ℕ) (adj:ℕ → ℕ) (opts:List ℕ) (p:ℕ):Bool :=
  (words p).all (fastWord n adj) && (cuts p).all (validCut n adj) &&
    covered opts.length ((cuts p).map (cut n opts)) ((words p).map (fastPat opts))


lemma domain_sound {s:ℕ} {opts:List ℕ} {i:ℕ} (hit:(domain s opts).testBit i=true) :
    ∃ m,opts[i]? = some m ∧ m &&& s=0:=by
  induction opts generalizing i with
  | nil=>simp [domain] at hit
  | cons m ms ih =>
    cases i with
    | zero =>
      refine ⟨m,rfl,?_⟩
      by_contra bad
      simp [domain,bad] at hit
    | succ i =>
      have h:(domain s ms).testBit i=true:=by
        have low:(1:ℕ).testBit (i+1)=false:=by rw [Nat.testBit_succ]; simp
        by_cases e:m &&& s=0 <;> simpa [domain,e,low] using hit
      simpa using ih h
lemma disjoint_bit {x y i:ℕ} (h:x &&& y=0) (hy:y.testBit i=true):x.testBit i=false:=by
  have e:=congrArg (fun m:ℕ=>m.testBit i) h
  simpa [hy] using e
lemma avoid_bit (w:ℕ) (i j:Pos) (bad:forbidden i j=true) :
    (avoidSet w i).testBit (cell w j)=true:=by
  have aux (xs:List ℕ) (k:ℕ) (h:1 <<< k ∈ xs):(merged xs).testBit k=true:=by
    induction xs with
    | nil=>simp at h
    | cons x xs ih =>
      rcases List.mem_cons.mp h with e|mem
      · subst x; simp [merged,Nat.shiftLeft_eq,Nat.testBit_two_pow_self]
      · simp [merged,ih mem]
  exact aux _ _ (List.mem_map.mpr ⟨j,by simp [positions],by simp [bad]⟩)
end SparseBits
namespace SparseBits
open E1182Root Finset
structure Frame (n:ℕ) (adj:ℕ → ℕ) (opts xs:List ℕ) where
  C:SimpleGraph V
  v:V
  A:Finset V
  B:Finset V
  T:V → Finset V
  b:ℕ → V
  g:Fin 6 ↪ V
  root:b n=v
  outside:v ∉ B
  away:v ∉ A
  sep: ∀ x ∈ B,x ∉ A
  mem: ∀ i < n,b i ∈ B
  inj: ∀ i < n,∀ j < n,b i=b j → i=j
  lab: ∀ a,g a ∈ A
  sub: ∀ a,T (g a) ⊆ B
  edges: ∀ i < n,∀ j < n,C.Adj (b i) (b j) → (adj i).testBit j=true
  touches: ∀ a m,opts[choice xs a]? = some m → ∀ i < n,b i ∈ T (g a) → m.testBit i=true
end SparseBits
namespace SparseBits
def typeSearch (adj:ℕ → ℕ):ℕ → ℕ → ℕ → (ℕ → Bool) → List ℕ :=
  Nat.rec (fun s _ ok=>if ok s then [s] else []) fun i prev s blocked ok =>
    let row:=adj i
    if row &&& s == 0 then
      let b:=1 <<< i
      (if (row ||| blocked) &&& b == 0 then prev (s ||| b) (row ||| blocked) ok else []) ++
      (if row &&& (b - 1) == 0 then [] else
        prev s blocked (fun z=>row &&& z != 0 && ok z))
    else prev s blocked ok
def types (n:ℕ) (adj:ℕ → ℕ):List ℕ:=typeSearch adj n 0 0 (fun _=>true)
private theorem typeSearch_complete (n:ℕ) (adj:ℕ → ℕ) (m:ℕ)
    (ind: ∀ i < n,m.testBit i=true → adj i &&& m=0)
    (maximal: ∀ i < n,m.testBit i=false → adj i &&& m ≠ 0)
    (k s blocked:ℕ) (ok:ℕ → Bool) (bound:k ≤ n)
    (chosen: ∀ j,s.testBit j=(decide (k ≤ j) && m.testBit j))
    (free:blocked &&& m=0) (valid:ok m=true):m ∈ typeSearch adj k s blocked ok:=by
  induction k generalizing s blocked ok with
  | zero =>
    have:s=m:=Nat.eq_of_testBit_eq fun j=>by simp [chosen]
    subst s
    simp [typeSearch,valid]
  | succ i ih =>
    change m ∈ (if adj i &&& s == 0 then
      (if (adj i ||| blocked) &&& (1 <<< i) == 0 then
        typeSearch adj i (s ||| (1 <<< i)) (adj i ||| blocked) ok else []) ++
      (if adj i &&& ((1 <<< i) - 1) == 0 then [] else
        typeSearch adj i s blocked (fun z=>adj i &&& z != 0 && ok z))
      else typeSearch adj i s blocked ok)
    have le:i ≤ n:=by omega
    cases bit:m.testBit i with
    | true =>
      have disj:=ind i bound bit
      have hi:adj i &&& s=0:=by
        apply Nat.eq_of_testBit_eq
        intro j
        have e:=congrArg (fun x:ℕ=>x.testBit j) disj
        simp only [Nat.testBit_and,chosen,Nat.zero_testBit] at e ⊢
        cases decide (i+1 ≤ j) <;> simp [e]
      have unblocked:(adj i ||| blocked) &&& m=0:=by
        rw [Nat.and_or_distrib_right,disj,free,Nat.or_zero]
      have single:(adj i ||| blocked) &&& (1 <<< i)=0:=by
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases h:i=j
        · subst j
          simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow,bit] using
            congrArg (fun x:ℕ=>x.testBit i) unblocked
        · simp [Nat.shiftLeft_eq,h]
      rw [if_pos (beq_iff_eq.mpr hi),if_pos (beq_iff_eq.mpr single)]
      apply List.mem_append_left
      refine ih _ _ _ le ?_ unblocked valid
      intro j
      by_cases h:i=j
      · subst j; simp [chosen,Nat.shiftLeft_eq,bit]
      · have eq:i + 1 ≤ j ↔ i ≤ j:=by omega
        simp [chosen,Nat.shiftLeft_eq,h,eq]
    | false =>
      have next: ∀ j,s.testBit j=(decide (i ≤ j) && m.testBit j):=by
        intro j
        by_cases h:i=j
        · subst j; simp [chosen,bit]
        · have eq:i + 1 ≤ j ↔ i ≤ j:=by omega
          simp [chosen,eq]
      by_cases hi:adj i &&& s=0
      · have hit:=maximal i bound bit
        have lo:adj i &&& ((1 <<< i) - 1) ≠ 0:=by
          intro h
          apply hit
          apply Nat.eq_of_testBit_eq
          intro j
          by_cases lt:j < i
          · have e:=congrArg (fun x:ℕ=>x.testBit j) h
            simp [Nat.shiftLeft_eq,lt] at e
            simp [e]
          · simpa [next,Nat.le_of_not_lt lt] using congrArg (fun x:ℕ=>x.testBit j) hi
        rw [if_pos (beq_iff_eq.mpr hi),if_neg (mt beq_iff_eq.mp lo)]
        apply List.mem_append_right
        exact ih _ _ _ le next free (by simp [hit,valid])
      · rw [if_neg (mt beq_iff_eq.mp hi)]
        exact ih _ _ _ le next free valid
lemma types_complete (n:ℕ) (adj:ℕ → ℕ) (m:ℕ) (small:m < 2^n)
    (ind: ∀ i < n,m.testBit i=true → adj i &&& m=0)
    (maximal: ∀ i < n,m.testBit i=false → adj i &&& m ≠ 0):m ∈ types n adj:=by
  refine typeSearch_complete n adj m ind maximal n 0 0 (fun _=>true) le_rfl ?_ (by simp) rfl
  intro j
  by_cases h:n ≤ j
  · have lt:m < 2^j:=lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) h)
    simp [Nat.testBit_lt_two_pow lt]
  · simp [h]
end SparseBits
namespace SparseBits
lemma order_types (A:Finset (Fin 19)) (ha:A.card=6) (k:ℕ)
    (P:Fin 19 → ℕ → Prop) (haveType: ∀ a ∈ A,∃ x < k,P a x) :
    ∃ (xs:List ℕ) (g:Fin 6 ↪ Fin 19),xs.length=6 ∧ xs.Pairwise (· ≥ ·) ∧
      (∀ x ∈ xs,x < k) ∧ ∀ i,g i ∈ A ∧ P (g i) (choice xs i):=by
  classical
  choose! t ht using haveType
  let L:=A.toList.mergeSort (fun a b=>decide (t b ≤ t a))
  have perm:L.Perm A.toList:=List.mergeSort_perm _ _
  have size:L.length=6:=by rw [perm.length_eq,Finset.length_toList,ha]
  have nodup:L.Nodup:=perm.nodup_iff.mpr A.nodup_toList
  have mem (a:Fin 19) (h:a ∈ L):a ∈ A:=Finset.mem_toList.mp (perm.mem_iff.mp h)
  have sorted:L.Pairwise (fun a b=>decide (t b ≤ t a)=true) :=
    List.pairwise_mergeSort (by intro a b c; simp only [decide_eq_true_eq]; omega)
      (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) _
  refine ⟨L.map t,⟨fun i=>L[i.val]'(i.isLt.trans_eq size.symm),fun i j h =>
    Fin.ext ((nodup.getElem_inj_iff).mp h)⟩,by simp [size],?_,?_,?_⟩
  · exact List.pairwise_map.mpr (sorted.imp fun h=>of_decide_eq_true h)
  · intro x hx
    obtain ⟨a,h,rfl⟩:=List.mem_map.mp hx
    exact (ht a (mem a h)).1
  · intro i
    have hi:i.val < L.length:=i.isLt.trans_eq size.symm
    have h:=mem _ (List.getElem_mem hi)
    refine ⟨h,?_⟩
    change P (L[i.val]'hi) (choice (L.map t) i)
    simpa [choice,List.getElem?_eq_getElem hi] using (ht _ h).2
end SparseBits
namespace SparseBits
open E1182Root Finset
lemma cut_sound {n:ℕ} {adj:ℕ → ℕ} {opts xs:List ℕ} (F:Frame n adj opts xs) (s:ℕ)
    (ok:validCut n adj s=true)
    (hit:(cut n opts s).2 ≤
      (labels.filter (fun i=>(cut n opts s).1.testBit (choice xs i))).length) :
    ∃ I:Finset V,I ⊆ insert F.v (F.A ∪ F.B) ∧ I.card=7 ∧
      ∀ x ∈ I,∀ y ∈ I,x ≠ y → ¬ padded F.C F.v F.A F.B F.T x y:=by
  let S:=(vertices n s).toFinset
  let L:=(labels.filter (fun i=>(domain s opts).testBit (choice xs i))).toFinset
  have hS (i:ℕ) (h:i ∈ S):i < n ∧ s.testBit i=true:=by
    simpa [S,vertices] using h
  have hL (a:Fin 6) (h:a ∈ L):(domain s opts).testBit (choice xs a)=true :=
    (List.mem_filter.mp (List.mem_toFinset.mp h)).2
  have cS:S.card=(vertices n s).length :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  have cL:L.card=(labels.filter (fun i=>(domain s opts).testBit (choice xs i))).length :=
    List.toFinset_card_of_nodup ((show labels.Nodup by decide).filter _)
  have inB (x:V) (h:x ∈ S.image F.b):x ∈ F.B:=by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp h
    exact F.mem i (hS i hi).1
  have inA (x:V) (h:x ∈ L.map F.g):x ∈ F.A:=by
    obtain ⟨a,_,rfl⟩:=mem_map.mp h
    exact F.lab a
  have disj:Disjoint (S.image F.b) (L.map F.g) :=
    disjoint_left.mpr fun x hx hy=>F.sep x (inB x hx) (inA x hy)
  have size:7 ≤ (S.image F.b ∪ L.map F.g).card:=by
    rw [card_union_of_disjoint disj,card_map,card_image_of_injOn,cS,cL]
    · change 7 - (vertices n s).length ≤
        (labels.filter (fun i=>(domain s opts).testBit (choice xs i))).length at hit
      omega
    · intro i hi j hj e
      exact F.inj i (hS i hi).1 j (hS j hj).1 e
  have toS (x:V) (h:x ∈ S.image F.b ∪ L.map F.g) (hx:x ∈ F.B) :
      ∃ i ∈ S,F.b i=x :=
    (mem_union.mp h).elim mem_image.mp fun h=>(F.sep x hx (inA x h)).elim
  have toL (x:V) (h:x ∈ S.image F.b ∪ L.map F.g) (hx:x ∈ F.A) :
      ∃ a ∈ L,F.g a=x :=
    (mem_union.mp h).elim (fun h=>(F.sep x (inB x h) hx).elim) mem_map.mp
  have noV (h:F.v ∈ S.image F.b ∪ L.map F.g):False :=
    (mem_union.mp h).elim (fun h=>F.outside (inB _ h)) (fun h=>F.away (inA _ h))
  have noT (x y:V) (hx:x ∈ S.image F.b ∪ L.map F.g) (hy:y ∈ S.image F.b ∪ L.map F.g)
      (ha:x ∈ F.A) (e:y=F.v ∨ y ∈ F.T x):False:=by
    rcases e with rfl|e
    · exact noV hy
    obtain ⟨a,la,rfl⟩:=toL x hx ha
    obtain ⟨i,si,rfl⟩:=toS y hy (F.sub a e)
    obtain ⟨m,hm,zero⟩:=domain_sound (hL a la)
    have no:=disjoint_bit zero (hS i si).2
    rw [F.touches a m hm i (hS i si).1 e] at no
    contradiction
  obtain ⟨I,sub,card⟩:=exists_subset_card_eq size
  refine ⟨I,fun x hx => ?_,card,fun x hx y hy _ bad => ?_⟩
  · rcases mem_union.mp (sub hx) with h|h
    · exact mem_insert_of_mem (mem_union_right _ (inB x h))
    · exact mem_insert_of_mem (mem_union_left _ (inA x h))
  · rcases bad with ⟨bx,yb,e⟩|⟨ha,e⟩|⟨ha,e⟩
    · obtain ⟨i,si,rfl⟩:=toS x (sub hx) bx
      obtain ⟨j,sj,rfl⟩:=toS y (sub hy) yb
      have zero:adj i &&& s=0 :=
        beq_iff_eq.mp (List.all_eq_true.mp ok i (List.mem_toFinset.mp si))
      have no:=disjoint_bit zero (hS j sj).2
      rw [F.edges i (hS i si).1 j (hS j sj).1 e] at no
      contradiction
    · exact noT x y (sub hx) (sub hy) ha e
    · exact noT y x (sub hy) (sub hx) ha e
end SparseBits
namespace SparseBits
open E1182Root Finset
lemma assign_roles {opts xs:List ℕ} {w:ℕ}
    (f:Fin (pattern opts w).length ↪ Fin 6)
    (hit: ∀ i,((pattern opts w).get i).testBit (choice xs (f i))=true) :
    ∃ l:Pos → Fin 6,
      (∀ i j,cell w i=15 → cell w j=15 → l i=l j → i=j) ∧
      ∀ i,cell w i=15 → ∃ m,opts[choice xs (l i)]? = some m ∧ m &&& avoidSet w i=0:=by
  have idx (i:Pos) (h:cell w i=15):(roles w).idxOf i < (roles w).length :=
    List.idxOf_lt_length_iff.mpr (by simp [roles,positions,h])
  let id (i:Pos) (h:cell w i=15):Fin (pattern opts w).length :=
    ⟨(roles w).idxOf i,by simpa [pattern] using idx i h⟩
  have atId (i:Pos) (h:cell w i=15):(roles w)[(roles w).idxOf i]'(idx i h)=i :=
    List.getElem_idxOf _
  refine ⟨fun i=>if h:cell w i=15 then f (id i h) else 0,?_,?_⟩
  · intro i j hi hj e
    simp only [dif_pos hi,dif_pos hj] at e
    have he:(roles w).idxOf i=(roles w).idxOf j:=congrArg Fin.val (f.injective e)
    have eq:(⟨_,idx i hi⟩:Fin (roles w).length)=⟨_,idx j hj⟩:=Fin.ext he
    exact (atId i hi).symm.trans ((congrArg (roles w).get eq).trans (atId j hj))
  · intro i hi
    simp only [dif_pos hi]
    apply domain_sound
    have eq:(pattern opts w).get (id i hi)=domain (avoidSet w i) opts:=by
      simp [pattern,List.get_eq_getElem,id,atId i hi]
    rw [← eq]; exact hit _
lemma word_sound {n:ℕ} {adj:ℕ → ℕ} {opts xs:List ℕ} (F:Frame n adj opts xs)
    (w:ℕ) (ok:validWord n adj w=true) (f:Fin (pattern opts w).length ↪ Fin 6)
    (hit: ∀ i,((pattern opts w).get i).testBit (choice xs (f i))=true) :
    ∃ e:Fin 10 ↪ V,(∀ i,e i ∈ insert F.v (F.A ∪ F.B)) ∧
      ∀ i j,i < j → (618970019714747783169716278:ℕ).testBit (i.val * 10 + j.val)=false →
        ¬ padded F.C F.v F.A F.B F.T (e i) (e j):=by
  obtain ⟨l,linj,dom⟩:=assign_roles f hit
  simp only [validWord,lit_eq,positions,List.all_eq_true,List.mem_finRange,forall_true_left,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
  let e (i:Pos):=if cell w i=15 then F.g (l i) else F.b (cell w i)
  have labeled (i) (h:cell w i=15):e i ∈ F.A:=by simpa [e,h] using F.lab (l i)
  have fixed (i) (h:cell w i ≠ 15):e i=F.b (cell w i):=if_neg h
  have casesE (i) (h:cell w i ≠ 15) :
      (cell w i < n ∧ e i ∈ F.B) ∨ (cell w i=n ∧ e i=F.v):=by
    rw [fixed i h]
    rcases lt_or_eq_of_le ((ok i).1.resolve_left h) with a|a
    · exact Or.inl ⟨a,F.mem _ a⟩
    · exact Or.inr ⟨a,by rw [a,F.root]⟩
  have notA (i) (h:cell w i ≠ 15):e i ∉ F.A:=by
    rcases casesE i h with a|a
    · exact F.sep _ a.2
    · rw [a.2]; exact F.away
  have inB (i) (h:e i ∈ F.B):cell w i ≠ 15 ∧ cell w i < n:=by
    have a:cell w i ≠ 15:=fun he=>F.sep _ h (labeled i he)
    exact ⟨a,((casesE i a).resolve_right (fun b=>F.outside (b.2 ▸ h))).1⟩
  have unique (i j) (h:e i=e j):i=j:=by
    by_cases hi:cell w i=15
    · have hj:cell w j=15:=by_contra fun z=>notA j z (h ▸ labeled i hi)
      apply linj i j hi hj
      exact F.g.injective (by simpa [e,hi,hj] using h)
    have hj:cell w j ≠ 15:=fun z=>notA i hi (h.symm ▸ labeled j z)
    have same:cell w i=cell w j:=by
      rcases casesE i hi with a|a
      · exact F.inj _ a.1 _ (inB j (h ▸ a.2)).2 (by rw [← fixed i hi,← fixed j hj,h])
      · rcases casesE j hj with b|b
        · exact (F.outside ((h.symm.trans a.2) ▸ b.2)).elim
        · exact a.1.trans b.1.symm
    exact (((ok i).2 j).1.resolve_right (not_not.mpr same)).resolve_right hi
  have cross (i j) (bad:forbidden i j=true) (ai:e i ∈ F.A) :
      ¬ (e j=F.v ∨ e j ∈ F.T (e i)):=by
    have hi:cell w i=15:=by_contra fun z=>notA i z ai
    have ne:cell w j ≠ n:=by
      simpa [bad,hi] using ((ok i).2 j).2
    by_cases hj:cell w j=15
    · have a:=labeled j hj
      rintro (eq|mem)
      · exact F.away (eq ▸ a)
      · rw [show e i=F.g (l i) from if_pos hi] at mem
        exact F.sep _ (F.sub _ mem) a
    obtain ⟨lt,mem⟩:=(casesE j hj).resolve_right (fun x=>ne x.1)
    rintro (eq|hm)
    · exact F.outside (eq ▸ mem)
    obtain ⟨m,mv,dis⟩:=dom i hi
    rw [fixed j hj,show e i=F.g (l i) from if_pos hi] at hm
    exact Bool.false_ne_true ((disjoint_bit dis (avoid_bit w i j bad)).symm.trans (F.touches _ m mv _ lt hm))
  refine ⟨⟨e,unique⟩,?_,?_⟩
  · intro i
    change e i ∈ _
    by_cases hi:cell w i=15
    · exact mem_insert_of_mem (mem_union_left _ (labeled i hi))
    rcases casesE i hi with a|a
    · exact mem_insert_of_mem (mem_union_right _ a.2)
    · rw [a.2]; exact mem_insert_self _ _
  intro i j lt bit edge
  have bad:forbidden i j=true:=by
    have h:i.val < j.val:=lt
    simp [forbidden,ne_of_lt lt,min_eq_left h.le,max_eq_right h.le,Nat.mul_comm 10,bit]
  have rev:forbidden j i=true:=by
    have h:i.val < j.val:=lt
    simp [forbidden,ne_of_gt lt,min_eq_right h.le,max_eq_left h.le,Nat.mul_comm 10,bit]
  change padded _ _ _ _ _ (e i) (e j) at edge
  rcases edge with ⟨a,b,ad⟩ | ⟨a,t⟩ | ⟨a,t⟩
  · obtain ⟨hi,li⟩:=inB i a
    obtain ⟨hj,lj⟩:=inB j b
    rw [fixed i hi,fixed j hj] at ad
    have yes:=F.edges _ li _ lj ad
    simpa [hi,bad,ne_of_lt li,not_le.mpr lj,yes] using ((ok i).2 j).2
  · exact cross i j bad a t
  · exact cross j i rev a t
end SparseBits
namespace SparseBits
open E1182Root Finset
lemma bitmap (n:ℕ) (P:ℕ → Prop) : ∃ m:ℕ,∀ i,m.testBit i=true ↔ i < n ∧ P i:=by
  classical
  induction n with
  | zero=>exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨m,h⟩:=ih
    refine ⟨if P n then m ||| 2^n else m,fun i => ?_⟩
    by_cases eq:i=n
    · subst i; split <;> simp_all
    · have e:i < n+1 ↔ i < n:=by omega
      split <;> simp [h,e,Ne.symm eq]
lemma table_eq:table=positions.map fun j=>(4*j.val,spread j):=by decide +kernel
lemma in_table (i:Pos):(4*i.val,spread i) ∈ table:=by
  rw [table_eq]; exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
lemma or_bit (k:ℕ) (xs:List ℕ) :
    (merged xs).testBit k=true ↔ ∃ x ∈ xs,x.testBit k=true:=by
  induction xs with
  | nil=>simp [merged]
  | cons x xs ih=>simp [merged,Nat.testBit_or,ih]
lemma one_bit (c k:ℕ):(1 <<< c).testBit k=true ↔ c=k:=by
  rw [Nat.one_shiftLeft,Nat.testBit_two_pow]; exact decide_eq_true_iff
lemma mask_bit (n k:ℕ):(ones n).testBit k=decide (k < n):=by
  rw [ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
lemma pick_bit (p:Pos → Bool) (c:Pos → ℕ) (k:ℕ) :
    (merged (positions.map fun j=>if p j then 1 <<< c j else 0)).testBit k=true ↔
      ∃ j,p j=true ∧ c j=k:=by
  rw [or_bit]; constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
    by_cases hp:p j=true
    · rw [if_pos hp,one_bit] at h; exact ⟨j,hp,h⟩
    · rw [if_neg hp,Nat.zero_testBit] at h; cases h
  · rintro ⟨j,hp,h⟩
    exact ⟨_,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩,by rw [if_pos hp]; exact (one_bit _ _).mpr h⟩
lemma cell_lt (w:ℕ) (i:Pos):cell w i < 16:=Nat.mod_lt _ (by decide)
lemma avoids_bit (w:ℕ) (i:Pos) (t:ℕ) (ht:t < 16) :
    (avoids w).testBit (16*i.val+t)=true ↔ ∃ j,forbidden i j=true ∧ cell w j=t:=by
  rw [avoids,or_bit]; constructor
  · rintro ⟨x,hx,h⟩
    rw [table_eq,List.map_map] at hx
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
    change (spread j <<< cell w j).testBit _=true at h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨a,b⟩:=h
    obtain ⟨r,f,e⟩:=(pick_bit (fun r=>forbidden r j) (fun r=>16*r.val) _).mp b
    have c:=cell_lt w j
    have q:r=i:=Fin.ext (by omega)
    subst r
    exact ⟨j,f,by omega⟩
  · rintro ⟨j,f,rfl⟩
    refine ⟨_,List.mem_map.mpr ⟨_,in_table j,rfl⟩,?_⟩
    change (spread j <<< cell w j).testBit _=true
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by omega,(pick_bit (fun r=>forbidden r j) (fun r=>16*r.val) _).mpr ⟨i,f,by omega⟩⟩
lemma avoid_lane (w:ℕ) (i:Pos) :
    (avoids w >>> (4*(4*i.val))) &&& ones 16=avoidSet w i:=by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Bool.eq_iff_iff,avoidSet,pick_bit (forbidden i) (cell w),Nat.testBit_and,
    Nat.testBit_shiftRight,mask_bit,Bool.and_eq_true,decide_eq_true_eq,
    show 4*(4*i.val)=16*i.val by omega]
  constructor
  · exact fun h=>(avoids_bit w i t h.2).mp h.1
  · rintro ⟨j,f,h⟩
    have lt:t < 16:=h ▸ cell_lt w j
    exact ⟨(avoids_bit w i t lt).mpr ⟨j,f,h⟩,lt⟩
lemma fastPat_eq (opts:List ℕ) (w:ℕ):fastPat opts w=pattern opts w:=by
  simp only [fastPat,lit_eq,table_eq,List.filter_map,List.map_map]
  exact List.map_congr_left fun i _=>congrArg (domain · opts) (avoid_lane w i)
lemma fresh_ok (w:ℕ) (es:List (ℕ × ℕ)) : ∀ s,fresh w es s=true →
    (∀ e ∈ es,nib w e.1 ≠ 15 → s.testBit (nib w e.1)=false) ∧
    ∀ e ∈ es,∀ d ∈ es,e ≠ d → nib w e.1 ≠ 15 → nib w e.1 ≠ nib w d.1:=by
  induction es with
  | nil=>simp
  | cons a es ih =>
    intro s h
    simp only [fresh,lit_eq] at h
    by_cases x:nib w a.1=15
    · rw [if_pos x] at h
      obtain ⟨u,v⟩:=ih s h
      constructor
      · intro e he ne
        rcases List.mem_cons.mp he with rfl|he
        · exact (ne x).elim
        · exact u e he ne
      · intro e he d hd ed ne
        rcases List.mem_cons.mp he with rfl|het
        · exact (ne x).elim
        rcases List.mem_cons.mp hd with rfl|hd
        · exact fun q=>ne (q.trans x)
        · exact v e het d hd ed ne
    · rw [if_neg x,Bool.and_eq_true,Bool.not_eq_true'] at h
      obtain ⟨u,v⟩:=ih _ h.2
      have sep (e) (he:e ∈ es) (ne:nib w e.1 ≠ 15) :
          s.testBit (nib w e.1)=false ∧ nib w a.1 ≠ nib w e.1:=by
        have q:=u e he ne
        rw [Nat.testBit_or,Bool.or_eq_false_iff] at q
        exact ⟨q.1,fun z=>Bool.false_ne_true (q.2.symm.trans ((one_bit _ _).mpr z))⟩
      constructor
      · intro e he ne
        rcases List.mem_cons.mp he with rfl|he
        · exact h.1
        · exact (sep e he ne).1
      · intro e he d hd ed ne
        rcases List.mem_cons.mp he with rfl|het
        · rcases List.mem_cons.mp hd with rfl|hd
          · exact (ed rfl).elim
          · exact fun q=>(sep d hd (fun z=>ne (q.trans z))).2 q
        · rcases List.mem_cons.mp hd with rfl|hd
          · exact (sep e het ne).2.symm
          · exact v e het d hd ed ne
lemma fastWord_valid {n:ℕ} {adj:ℕ → ℕ} {w:ℕ} (h:fastWord n adj w=true) :
    validWord n adj w=true:=by
  simp only [fastWord,lit_eq,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨range,distinct⟩,zero⟩:=h
  simp only [validWord,lit_eq,List.all_eq_true,Bool.and_eq_true]
  intro i _
  refine ⟨range _ (in_table i),fun j _=>⟨?_,?_⟩⟩
  · by_cases ij:i=j
    · simp [ij]
    by_cases x:cell w i=15
    · simp [x]
    have ne:cell w i ≠ cell w j:=(fresh_ok w table 0 distinct).2 _ (in_table i) _ (in_table j)
      (fun q=>ij (Fin.ext (by have:=congrArg Prod.fst q; dsimp only at this; omega))) x
    simp [ne]
  · cases f:forbidden i j
    · rfl
    have no:(lane n adj (cell w i)).testBit (cell w j)=false:=by
      by_contra g
      have g:=Bool.eq_true_of_not_eq_false g
      have a:=(avoids_bit w i _ (cell_lt w j)).mpr ⟨j,f,rfl⟩
      have r:(lanes n adj w).testBit (16*i.val+cell w j)=true:=by
        refine (or_bit _ _).mpr ⟨_,List.mem_map.mpr ⟨_,in_table i,rfl⟩,?_⟩
        change (lane n adj (cell w i) <<< (4*(4*i.val))).testBit _=true
        rw [Nat.testBit_shiftLeft,show 4*(4*i.val)=16*i.val by omega,Nat.add_sub_cancel_left,g]
        simp
      have z:=congrArg (fun k=>Nat.testBit k (16*i.val+cell w j)) zero
      simp only [Nat.testBit_and,a,r,Nat.zero_testBit,Bool.and_self] at z
      cases z
    unfold lane at no
    by_cases x:cell w i=15
    · rw [if_pos x] at no
      have ne:cell w j ≠ n:=fun q=>Bool.false_ne_true (no.symm.trans ((one_bit _ _).mpr q.symm))
      simp [x,ne]
    by_cases y:cell w i=n
    · have hn:n ≠ 15:=y ▸ x
      simp [y,hn]
    rw [if_neg x,if_neg y,Nat.testBit_and,mask_bit] at no
    by_cases lt:cell w j < n
    · simp [lt] at no; simp [x,no]
    · simp [x,Nat.le_of_not_gt lt]
lemma packet_spec {n:ℕ} {adj:ℕ → ℕ} {opts:List ℕ} {p:ℕ}
    (h:packet n adj opts p=true):packetSpec n adj opts p=true:=by
  have q:fastPat opts=pattern opts:=funext (fastPat_eq opts)
  simp only [packet,packetSpec,q,Bool.and_eq_true,List.all_eq_true] at h ⊢
  exact ⟨⟨fun w hw=>fastWord_valid (h.1.1 w hw),h.1.2⟩,h.2⟩

lemma packet_sound (n:ℕ) (adj:ℕ → ℕ) (p:ℕ)
    (check:packet n adj (types n adj) p=true)
    (C:SimpleGraph V) (v:V) (A B:Finset V) (b:ℕ → V)
    (ha:A.card=6) (away:v ∉ A) (outside:v ∉ B) (sep: ∀ x ∈ B,x ∉ A)
    (root:b n=v) (mem: ∀ i < n,b i ∈ B)
    (inj: ∀ i < n,∀ j < n,b i=b j → i=j)
    (onto: ∀ x ∈ B,∃ i < n,b i=x)
    (edges: ∀ i < n,∀ j < n,C.Adj (b i) (b j) ↔ (adj i).testBit j=true) :
    ¬ viable C v A B:=by
  rintro ⟨T,maxT,_,no7,avoid⟩
  let opts:=types n adj
  let P (a:V) (x:ℕ) := ∀ m,opts[x]? = some m → ∀ i < n,b i ∈ T a → m.testBit i=true
  have has (a) (ha':a ∈ A) : ∃ x < opts.length,P a x:=by
    obtain ⟨m,hm⟩:=bitmap n (fun i=>b i ∈ T a)
    have mx:=maxT a ha'
    have small:m < 2^n:=by
      by_contra! big
      obtain ⟨i,hi,h⟩:=Nat.exists_ge_and_testBit_of_ge_two_pow big
      exact (not_lt_of_ge hi) ((hm i).mp h).1
    have covered:m ∈ opts:=by
      apply types_complete _ _ _ small
      · intro i hi bit
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hj:m.testBit j=true
        · obtain ⟨lt,memj⟩:=(hm j).mp hj
          have ne: ¬ C.Adj (b i) (b j):=fun e=>mx.1.2 ((hm i).mp bit).2 memj e.ne e
          have h:=mt (edges i hi j lt).mpr ne
          simp [h]
        · simp [hj]
      intro i hi bit dis
      have new:b i ∉ T a:=fun h=>Bool.false_ne_true (bit.symm.trans ((hm i).mpr ⟨hi,h⟩))
      have off (x:V) (hx:x ∈ T a) : ¬ C.Adj (b i) x:=by
        obtain ⟨j,hj,rfl⟩:=onto x (mx.1.1 hx)
        have z:=disjoint_bit dis ((hm j).mpr ⟨hj,hx⟩)
        exact fun e=>Bool.false_ne_true (z.symm.trans ((edges i hi j hj).mp e))
      have larger:insert (b i) (T a) ⊆ B ∧ C.IsIndepSet (insert (b i) (T a):Finset V):=by
        refine ⟨insert_subset (mem _ hi) mx.1.1,?_⟩
        intro x hx y hy ne e
        rcases mem_insert.mp hx with rfl|hx'
        · rcases mem_insert.mp hy with rfl|hy'
          · exact ne rfl
          · exact off _ hy' e
        rcases mem_insert.mp hy with rfl|hy'
        · exact off _ hx' e.symm
        · exact mx.1.2 hx' hy' ne e
      exact new (mx.2 larger (subset_insert _ _) (mem_insert_self _ _))
    obtain ⟨x,lt,ex⟩:=List.mem_iff_getElem.mp covered
    refine ⟨x,lt,?_⟩
    intro y hy i hi h
    rw [List.getElem?_eq_getElem lt,ex] at hy
    cases Option.some.inj hy
    exact (hm i).mpr ⟨hi,h⟩
  obtain ⟨xs,g,len,sorted,bound,real⟩:=order_types A ha _ P has
  let F:Frame n adj opts xs:=⟨C,v,A,B,T,b,g,root,outside,away,sep,mem,inj,
    fun a=>(real a).1,fun a=>(maxT _ (real a).1).1.1,
    fun i hi j hj=>(edges i hi j hj).mp,fun a=>(real a).2⟩
  replace check:=packet_spec check
  simp only [packetSpec,Bool.and_eq_true,List.all_eq_true] at check
  rcases covered_sound _ _ _ check.2 xs len sorted bound with ⟨c,hc,hit⟩|⟨q,hq,f,hit⟩
  · obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hc
    obtain ⟨I,sub,sz,ind⟩:=cut_sound F s (check.1.2 s hs) hit
    exact no7 I sub sz ind
  · obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hq
    obtain ⟨e,sub,good⟩:=word_sound F w (check.1.1 w hw) f hit
    exact avoid e sub good
end SparseBits
namespace SparseBits
open E1182Root Finset
def row (G i:ℕ):=Nat.land (Nat.shiftRight G (Nat.mul 12 i)) 4095
def Realized (C:SimpleGraph V) (B:Finset V) (n G:ℕ):Prop :=
  ∃ b:ℕ → V,(∀ i < n,b i ∈ B) ∧ (∀ i < n,∀ j < n,b i=b j → i=j) ∧
    (∀ x ∈ B,∃ i < n,b i=x) ∧
    ∀ i < n,∀ j < n,C.Adj (b i) (b j) ↔ (row G i).testBit j=true
lemma Realized.card {C:SimpleGraph V} {B:Finset V} {n G:ℕ} (r:Realized C B n G) :
    B.card=n:=by
  obtain ⟨b,mem,inj,onto,_⟩:=r
  have h:B=(range n).image b:=by ext x; simp only [mem_image,mem_range]; exact
    ⟨onto x,by rintro ⟨i,hi,rfl⟩; exact mem _ hi⟩
  rw [h,card_image_of_injOn (fun i hi j hj=>inj i (mem_range.mp hi) j (mem_range.mp hj)),card_range]
lemma Realized.reject {C:SimpleGraph V} {B:Finset V} {n G p:ℕ} (r:Realized C B n G)
    (ok:packet n (row G) (types n (row G)) p=true) (v:V) (A:Finset V)
    (ha:A.card=6) (away:v ∉ A) (outside:v ∉ B) (sep: ∀ x ∈ B,x ∉ A) :
    ¬ viable C v A B:=by
  obtain ⟨b,mem,inj,onto,edges⟩:=r
  let f (i:ℕ):=if i=n then v else b i
  have e (i) (h:i < n):f i=b i:=if_neg (ne_of_lt h)
  refine packet_sound n _ p ok C v A B f ha away outside sep (if_pos rfl) ?_ ?_ ?_ ?_
  · intro i hi; rw [e _ hi]; exact mem i hi
  · intro i hi j hj; rw [e _ hi,e _ hj]; exact inj i hi j hj
  · intro x hx; obtain ⟨i,hi,eq⟩:=onto x hx; exact ⟨i,hi,(e i hi).trans eq⟩
  · intro i hi j hj; rw [e _ hi,e _ hj]; exact edges i hi j hj
lemma Realized.independent {C:SimpleGraph V} {B:Finset V} {n G s:ℕ} (r:Realized C B n G)
    (ok:validCut n (row G) s=true) (size:(vertices n s).length=6) :
    ∃ I ⊆ B,I.card=6 ∧ C.IsIndepSet (I:Set V):=by
  obtain ⟨b,mem,inj,_,edges⟩:=r
  let S:=(vertices n s).toFinset
  have h (i:ℕ) (hi:i ∈ S):i < n ∧ s.testBit i=true:=by simpa [S,vertices] using hi
  refine ⟨S.image b,?_,?_,?_⟩
  · intro x hx; obtain ⟨i,hi,rfl⟩:=mem_image.mp hx; exact mem _ (h i hi).1
  · rw [card_image_of_injOn (fun i hi j hj=>inj i (h i hi).1 j (h j hj).1)]
    exact (List.toFinset_card_of_nodup (List.nodup_range.filter _)).trans size
  · intro x hx y hy _ ad
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hy
    have z:=beq_iff_eq.mp (List.all_eq_true.mp ok i (List.mem_toFinset.mp hi))
    exact Bool.false_ne_true ((disjoint_bit z (h j hj).2).symm.trans ((edges i (h i hi).1 j (h j hj).1).mp ad))
end SparseBits
namespace SparseBits
open E1182Root Finset
def tab (w:ℕ) (f:ℕ → ℕ):ℕ → ℕ → ℕ:=Nat.rec (fun _=>0) fun _ prev a =>
  joinBits (f a) (prev (a+1)) w
lemma tab_bit (w:ℕ) (f:ℕ → ℕ) (k a i j:ℕ) (hi:i < k) (hj:j < w) :
    (tab w f k a).testBit (w*i+j)=(f (a+i)).testBit j:=by
  induction k generalizing a i with
  | zero=>omega
  | succ k ih =>
    change (joinBits (f a) (tab w f k (a+1)) w).testBit _=_
    cases i with
    | zero=>simpa using join_low (f a) (tab w f k (a+1)) w j hj
    | succ i =>
      rw [show w*(i+1)+j=w+(w*i+j) by rw [Nat.mul_succ]; omega,join_high,ih _ i (by omega)]
      rw [show a+1+i=a+(i+1) by omega]
def matrix (k:ℕ) (e:ℕ → ℕ → Bool) :=
  tab 12 (fun i=>tab 1 (fun j=>(e i j).toNat) k 0) k 0
lemma row_bit (G i j:ℕ) (h:j < 12):(row G i).testBit j=G.testBit (12*i+j):=by
  change ((G >>> (12*i)) &&& ones 12).testBit j=_
  simp [ones_bit,h]
lemma matrix_bit (k:ℕ) (e:ℕ → ℕ → Bool) (lim:k ≤ 12) (i j:ℕ) (hi:i < k) (hj:j < k) :
    (row (matrix k e) i).testBit j=e i j:=by
  rw [row_bit _ _ _ (hj.trans_le lim),matrix,tab_bit _ _ _ _ _ _ hi (hj.trans_le lim),Nat.zero_add]
  have eq:=tab_bit 1 (fun t=>(e i t).toNat) k 0 j 0 hj (by decide)
  cases h:e i j <;> simpa [h] using eq
def digit (p i:ℕ):=Nat.mod (Nat.shiftRight p (Nat.mul 4 i)) 16
def inverseHint (p:ℕ):ℕ → ℕ:=Nat.rec 0 fun i acc=>Nat.lor acc (Nat.shiftLeft i (Nat.mul 4 (digit p i)))
def validMap (n k p q:ℕ):=lit q fun q=>(List.range k).all fun i=>Nat.ble (digit q i + 1) (min n 12) && Nat.beq (digit p (digit q i)) i
def colMask (j:ℕ):=tab 12 (fun _=>2^j) 12 0
def columns (U q:ℕ):ℕ → ℕ:=Nat.rec 0 fun j a =>
  Nat.lor a (Nat.land (Nat.shiftLeft (Nat.shiftRight U (digit q j)) j) (colMask j))
def pull (k G q:ℕ):=columns (tab 12 (fun i=>row G (digit q i)) k 0) q k
lemma columns_bit (U q k i j:ℕ) (hi:i < 12) (hj:j < 12) :
    (columns U q k).testBit (12*i+j) =
      (decide (j < k) && U.testBit (12*i+digit q j)):=by
  induction k with
  | zero=>simp [columns]
  | succ k ih =>
    change (columns U q k ||| (((U >>> digit q k) <<< k) &&& colMask k)).testBit _=_
    rw [Nat.testBit_or,ih,Nat.testBit_and,colMask,tab_bit _ _ _ _ _ _ hi hj,Nat.testBit_two_pow]
    by_cases e:k=j
    · subst k
      rw [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.add_sub_cancel,Nat.add_comm (digit q j)]
      simp
    · have iff:j < k+1 ↔ j < k:=by omega
      simp [e,iff]
lemma pull_bit (k G q i j:ℕ) (lim:k ≤ 12) (hi:i < k) (hj:j < k) (dj:digit q j < 12) :
    (row (pull k G q) i).testBit j=(row G (digit q i)).testBit (digit q j):=by
  rw [row_bit _ _ _ (hj.trans_le lim),pull,columns_bit _ _ _ _ _ (hi.trans_le lim) (hj.trans_le lim),
    tab_bit _ _ _ _ _ _ hi dj,Nat.zero_add,decide_eq_true hj,Bool.true_and]
lemma Realized.pullback {C:SimpleGraph V} {B:Finset V} {n G k p q:ℕ}
    (r:Realized C B n G) (lim:k ≤ 12) (ok:validMap n k p q=true) :
    ∃ S ⊆ B,Realized C S k (pull k G q):=by
  obtain ⟨b,mem,inj,_,edges⟩:=r
  simp only [validMap,lit_eq,Nat.ble_eq,Nat.beq_eq,show ∀ a b:ℕ,a+1 ≤ b ↔ a < b from fun _ _=>Iff.rfl,lt_min_iff,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  let a (i:ℕ):=b (digit q i)
  refine ⟨(range k).image a,?_,a,fun i h=>mem_image_of_mem _ (mem_range.mpr h),?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    exact mem _ (ok i (mem_range.mp hi)).1.1
  · intro i hi j hj e
    have eq:=inj _ (ok i hi).1.1 _ (ok j hj).1.1 e
    exact (ok i hi).2.symm.trans ((congrArg (digit p) eq).trans (ok j hj).2)
  · intro x hx; simpa using hx
  · intro i hi j hj
    rw [pull_bit _ _ _ i j lim hi hj (ok j hj).1.2]
    exact edges _ (ok i hi).1.1 _ (ok j hj).1.1
lemma Realized.permute {C:SimpleGraph V} {B:Finset V} {n G p q:ℕ}
    (r:Realized C B n G) (lim:n ≤ 12) (ok:validMap n n p q=true) :
    Realized C B n (pull n G q):=by
  obtain ⟨S,sub,t⟩:=r.pullback lim ok
  rwa [eq_of_subset_of_card_le sub (by rw [t.card,r.card])] at t
end SparseBits
namespace SparseBits
def exts (G cap:ℕ) (deg:ℕ → ℕ):ℕ → ℕ → ℕ → ℕ → List ℕ :=
  Nat.rec (fun s d lo=>if lo ≤ d then [s] else []) fun i prev s d lo =>
    let a:=deg i
    (if max lo a ≤ min cap (d+i) then prev s d (max lo a) else []) ++
    (if d < cap && a < cap && row G i &&& s == 0 then
       prev (s ||| (1 <<< i)) (d+1) (max lo (a+1)) else [])
def valence (n G i:ℕ):=(vertices n (row G i)).length
def cost (n G:ℕ):=((List.range n).map (valence n G)).sum
def extensions (n G:ℕ) :=
  exts G (min 5 ((42 - cost n G) / (2 * (12-n)))) (valence n G) n 0 0 0
lemma extensions_complete (n G m D:ℕ) (hn:n < 12) (small:m < 2^n)
    (sz:(vertices n m).length=D) (bound:D ≤ 5)
    (budget:cost n G + 2 * (12-n) * D ≤ 42)
    (high: ∀ i < n,valence n G i + (m.testBit i).toNat ≤ D)
    (ind: ∀ i < n,m.testBit i=true → row G i &&& m=0):m ∈ extensions n G:=by
  let cap:=min 5 ((42 - cost n G) / (2 * (12-n)))
  have le:D ≤ cap:=by
    refine le_min bound ((Nat.le_div_iff_mul_le (by omega:0 < 2 * (12-n))).mpr ?_)
    rw [Nat.mul_comm]; omega
  have go (k s d lo:ℕ) (hk:k ≤ n) (hl:lo ≤ D) (num:d + (vertices k m).length=D)
      (sel: ∀ j,s.testBit j=(decide (k ≤ j) && m.testBit j)) :
      m ∈ exts G cap (valence n G) k s d lo:=by
    induction k generalizing s d lo with
    | zero =>
      have eq:s=m:=Nat.eq_of_testBit_eq fun j=>by simp [sel]
      simp [vertices] at num
      simp [exts,eq,num,hl]
    | succ i ih =>
      let a:=valence n G i
      change m ∈ (if max lo a ≤ min cap (d+i) then exts G cap (valence n G) i s d (max lo a) else []) ++
        (if d < cap && a < cap && row G i &&& s == 0 then
          exts G cap (valence n G) i (s ||| (1 <<< i)) (d+1) (max lo (a+1)) else [])
      have hi:i ≤ n:=by omega
      have h:a + (m.testBit i).toNat ≤ D:=high i hk
      cases bit:m.testBit i with
      | false =>
        have num':d + (vertices i m).length=D:=by
          simpa [vertices,List.range_succ,bit] using num
        have len:(vertices i m).length ≤ i:=by simpa [vertices] using (List.length_filter_le (m.testBit ·) (List.range i))
        simp [bit] at h
        apply List.mem_append_left
        rw [if_pos (by omega:max lo a ≤ min cap (d+i))]
        refine ih _ _ _ hi (max_le hl h) num' ?_
        intro j
        by_cases eq:i=j
        · subst j; simp [sel,bit]
        · have e:i+1 ≤ j ↔ i ≤ j:=by omega
          simp [sel,e]
      | true =>
        have num':d + 1 + (vertices i m).length=D:=by
          simpa [vertices,List.range_succ,bit,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using num
        have dis:row G i &&& s=0:=by
          apply Nat.eq_of_testBit_eq
          intro j
          have e:=congrArg (fun x:ℕ=>x.testBit j) (ind i hk bit)
          simp only [Nat.testBit_and,sel,Nat.zero_testBit] at e ⊢
          cases decide (i+1 ≤ j) <;> simp [e]
        simp [bit] at h
        apply List.mem_append_right
        rw [if_pos (by simp [dis,show d < cap by omega,show a < cap by omega])]
        refine ih _ _ _ hi (max_le hl h) num' ?_
        intro j
        by_cases eq:i=j
        · subst j; simp [sel,Nat.shiftLeft_eq,bit]
        · have e:i+1 ≤ j ↔ i ≤ j:=by omega
          simp [sel,Nat.shiftLeft_eq,eq,e]
  refine go n 0 0 0 le_rfl (Nat.zero_le _) (by simpa using sz) ?_
  intro j
  by_cases h:n ≤ j
  · simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) h))]
  · simp [h]
end SparseBits
namespace SparseBits
open E1182Root E1182Orient Finset
open scoped Classical
def attachRow (n G m i:ℕ):=if i=n then m else joinBits (row G i) (m.testBit i).toNat n
def attach (n G m:ℕ):=tab 12 (attachRow n G m) (n+1) 0
lemma attach_bit (n G m i j:ℕ) (hi:i ≤ n) (hj:j < 12) :
    (row (attach n G m) i).testBit j=(attachRow n G m i).testBit j:=by
  rw [row_bit _ _ _ hj,attach,tab_bit _ _ _ _ _ _ (Nat.lt_succ_of_le hi) hj,Nat.zero_add]
lemma deg_eq {C:SimpleGraph V} {B:Finset V} {n:ℕ} {b:ℕ → V}
    (mem: ∀ i < n,b i ∈ B) (inj: ∀ i < n,∀ j < n,b i=b j → i=j)
    (onto: ∀ x ∈ B,∃ i < n,b i=x) (x:V) (s:ℕ)
    (adj: ∀ j < n,C.Adj x (b j) ↔ s.testBit j=true) :
    (vertices n s).length=(B.filter (C.Adj x)).card:=by
  let S:=(vertices n s).toFinset
  have h (i:ℕ):i ∈ S ↔ i < n ∧ s.testBit i=true:=by simp [S,vertices]
  have eq:B.filter (C.Adj x)=S.image b:=by
    ext y
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hy,e⟩; obtain ⟨j,hj,rfl⟩:=onto _ hy
      exact ⟨j,(h j).mpr ⟨hj,(adj j hj).mp e⟩,rfl⟩
    · rintro ⟨j,hj,rfl⟩; obtain ⟨lt,bit⟩:=(h j).mp hj
      exact ⟨mem _ lt,(adj j lt).mpr bit⟩
  rw [eq,card_image_of_injOn (fun i hi j hj=>inj i ((h i).mp hi).1 j ((h j).mp hj).1)]
  exact (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm
lemma Realized.grow {C:SimpleGraph V} {B:Finset V} {n G:ℕ} (r:Realized C B n G)
    (tri:C.CliqueFree 3) (hn:n < 12) (x:V) (out:x ∉ B)
    (bound:(B.filter (C.Adj x)).card ≤ 5)
    (maximal: ∀ y ∈ insert x B,((insert x B).filter (C.Adj y)).card ≤ (B.filter (C.Adj x)).card)
    (budget:twiceEdge C B + 2 * (12 - B.card) * (B.filter (C.Adj x)).card ≤ 42) :
    ∃ m ∈ extensions n G,Realized C (insert x B) (n+1) (attach n G m):=by
  rw [r.card] at budget
  obtain ⟨b,mem,inj,onto,edges⟩:=r
  obtain ⟨m,bit⟩:=bitmap n (fun i=>C.Adj x (b i))
  have link (i) (hi:i < n):C.Adj x (b i) ↔ m.testBit i=true:=by simp [bit,hi]
  have small:m < 2^n:=by
    by_contra! big
    obtain ⟨j,hj,h⟩:=Nat.exists_ge_and_testBit_of_ge_two_pow big
    exact (not_lt_of_ge hj) ((bit j).mp h).1
  have deg (i) (hi:i < n):valence n G i=(B.filter (C.Adj (b i))).card :=
    deg_eq mem inj onto _ _ (edges i hi)
  have costEq:cost n G=twiceEdge C B:=by
    have image:B=(range n).image b:=by
      ext y; simp only [mem_image,mem_range]; exact ⟨onto y,by rintro ⟨i,hi,rfl⟩; exact mem _ hi⟩
    have conv (k:ℕ):((List.range k).map (valence n G)).sum = ∑ i ∈ range k,valence n G i:=by
      induction k with
      | zero=>simp
      | succ k ih=>simp [List.range_succ,sum_range_succ,ih]
    unfold cost twiceEdge
    rw [conv]
    conv=>rhs; lhs; rw [image]
    rw [sum_image (fun i hi j hj=>inj i (mem_range.mp hi) j (mem_range.mp hj))]
    exact sum_congr rfl fun i hi=>deg i (mem_range.mp hi)
  refine ⟨m,extensions_complete n G m _ hn small (deg_eq mem inj onto x m link) bound
    (by rwa [costEq]) ?_ ?_,?_⟩
  · intro i hi
    rw [deg i hi]
    have a:=maximal (b i) (mem_insert_of_mem (mem i hi))
    rw [filter_insert] at a
    cases h:m.testBit i with
    | true =>
      rw [if_pos ((link i hi).mpr h).symm,card_insert_of_notMem (fun h=>out (mem_filter.mp h).1)] at a
      exact a
    | false =>
      rw [if_neg (fun e=>Bool.false_ne_true (h.symm.trans ((link i hi).mp e.symm)))] at a
      exact a
  · intro i hi h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj:m.testBit j=true
    · obtain ⟨lt,e⟩:=(bit j).mp hj
      have no: ¬ C.Adj (b i) (b j):=fun a =>
        C.isIndepSet_neighborSet_of_triangleFree tri x ((link i hi).mpr h) e a.ne a
      have z:=mt (edges i hi j lt).mpr no
      simp [z]
    · simp [hj]
  · let f (i:ℕ):=if i=n then x else b i
    have old (i) (h:i < n):f i=b i:=if_neg (ne_of_lt h)
    have new:f n=x:=if_pos rfl
    have ne (i) (h:i < n):b i ≠ x:=fun e=>out (e ▸ mem i h)
    refine ⟨f,?_,?_,?_,?_⟩
    · intro i hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
      · rw [old _ h]; exact mem_insert_of_mem (mem i h)
      · rw [new]; exact mem_insert_self _ _
    · intro i hi j hj eq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a|rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.mp hj with c|rfl
      · rw [old _ a,old _ c] at eq; exact inj i a j c eq
      · rw [old _ a,new] at eq; exact (ne _ a eq).elim
      · rw [new,old _ c] at eq; exact (ne _ c eq.symm).elim
      · rfl
    · intro y hy; rcases mem_insert.mp hy with rfl|h
      · exact ⟨n,by omega,new⟩
      obtain ⟨i,hi,rfl⟩:=onto _ h
      exact ⟨i,by omega,old i hi⟩
    · intro i hi j hj
      rw [attach_bit _ _ _ _ _ (by omega) (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a|rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.mp hj with c|rfl
      · rw [old _ a,old _ c,attachRow,if_neg (ne_of_lt a),join_low _ _ _ _ c]; exact edges _ a _ c
      · rw [old _ a,new,attachRow,if_neg (ne_of_lt a)]
        have eq:=join_high (row G i) (m.testBit i).toNat j 0
        rw [Nat.add_zero] at eq
        rw [eq,C.adj_comm,link i a]; cases m.testBit i <;> decide
      · rw [new,old _ c,attachRow,if_pos rfl]; exact link _ c
      · rw [new,attachRow,if_pos rfl]; simp [bit]
end SparseBits
namespace SparseBits
open E1182Root E1182Orient Finset
open scoped Classical
def Possible (C:SimpleGraph V) (v:V) (A B:Finset V):Prop :=
  A.card=6 ∧ v ∉ A ∧ v ∉ B ∧ (∀ x ∈ B,x ∉ A) ∧
  (∀ I ⊆ B,I.card=6 → ¬ C.IsIndepSet (I:Set V)) ∧ ∀ S ⊆ B,viable C v A S
lemma Possible.down {C:SimpleGraph V} {v:V} {A B S:Finset V}
    (p:Possible C v A B) (h:S ⊆ B):Possible C v A S:=by
  obtain ⟨a,b,c,d,e,f⟩:=p
  exact ⟨a,b,fun k=>c (h k),fun x hx=>d x (h hx),fun I hi=>e I (hi.trans h),
    fun I hi=>f I (hi.trans h)⟩
def Resolves (n G:ℕ) (survive:List ℕ):Prop :=
  ∀ C v A B,Possible C v A B → Realized C B n G → ∃ H ∈ survive,Realized C B n H
def Dead (n G:ℕ):=Resolves n G []
lemma dead_packet {n G p:ℕ} (ok:packet n (row G) (types n (row G)) p=true):Dead n G:=by
  rintro C v A B ⟨a,b,c,d,_,f⟩ r
  exact (r.reject ok v A a b c d (f B (Subset.refl _))).elim
lemma dead_ind {n G s:ℕ} (ok:validCut n (row G) s=true) (sz:(vertices n s).length=6) :
    Dead n G:=by
  rintro C v A B ⟨_,_,_,_,e,_⟩ r
  obtain ⟨I,sub,size,ind⟩:=r.independent ok sz
  exact (e I sub size ind).elim
lemma dead_delete {n G p q:ℕ} (lim:n ≤ 12) (ok:validMap (n+1) n p q=true)
    (dead:Dead n (pull n G q)):Dead (n+1) G:=by
  intro C v A B poss r
  obtain ⟨S,sub,t⟩:=r.pullback lim ok
  obtain ⟨_,h,_⟩:=dead C v A S (poss.down sub) t
  simp at h
lemma resolve_perm {n G p q:ℕ} {ss:List ℕ} (lim:n ≤ 12) (ok:validMap n n p q=true)
    (done:Resolves n (pull n G q) ss):Resolves n G ss :=
  fun C v A B poss r=>done C v A B poss (r.permute lim ok)
def Layer (n:ℕ) (prev next:List ℕ):Prop :=
  ∀ G ∈ prev,∀ m ∈ extensions n G,Resolves (n+1) (attach n G m) next
lemma sparse_of_layers (ss:ℕ → List ℕ) (initial:0 ∈ ss 0) (last:ss 12=[])
    (step: ∀ n < 12,Layer n (ss n) (ss (n+1))):SparseCase:=by
  intro C v A D ha away eq size tri budget deg alpha
  by_contra! allV
  have out (x) (hx:x ∈ D):x ≠ v ∧ x ∉ A:=by
    rw [eq] at hx; simpa using hx
  have poss:Possible C v A D :=
    ⟨ha,away,fun h=>(out _ h).1 rfl,fun x h=>(out x h).2,alpha,allV⟩
  let P (B:Finset V) := ∃ G ∈ ss B.card,Realized C B B.card G
  have base:P ∅ := ⟨0,initial,fun _=>v,by simp⟩
  have grow (B:Finset V) (x:V) (hx:x ∈ D) (fresh:x ∉ B) (sub:B ⊆ D) (old:P B)
      (high: ∀ y ∈ insert x B,((insert x B).filter (C.Adj y)).card ≤ (B.filter (C.Adj x)).card)
      (cost:twiceEdge C B + 2 * (12 - B.card) * (B.filter (C.Adj x)).card ≤ 42):P (insert x B):=by
    have sub':insert x B ⊆ D:=insert_subset hx sub
    have lt:B.card < 12:=by
      have le:=card_le_card sub'; rw [card_insert_of_notMem fresh,size] at le; omega
    have bound:=(card_le_card (filter_subset_filter (C.Adj x) sub)).trans (deg x hx)
    obtain ⟨G,hG,real⟩:=old
    obtain ⟨m,hm,new⟩:=real.grow tri lt x fresh bound high cost
    unfold P; rw [card_insert_of_notMem fresh]
    exact step B.card lt G hG m hm C v A _ (poss.down sub') new
  have endP:=reverse_max C D size budget P base grow
  unfold P at endP
  simp [size,last] at endP
end SparseBits
namespace SparseBits
inductive Ticket where
  | live | blocked | lower (H:ℕ) | same (H:ℕ) | error
def judge (n G code c:ℕ):Ticket :=
  let tag:=code % 8
  let p:=code / 8
  if tag=0 then .live
  else if tag=2 then
    if validCut (n+1) (row G) p && (vertices (n+1) p).length == 6 then .blocked else .error
  else if tag=4 then
    let q:=inverseHint p (n+1)
    if validMap (n+1) (n+1) p q then .same (pull (n+1) G q) else .error
  else if tag=5 then
    let q:=inverseHint p (n+1)
    if validMap (n+1) n p q then .lower (pull n G q) else .error
  else
    let w:=if tag=3 then 1 + (p <<< 11) else c
    if packet (n+1) (row G) (types (n+1) (row G)) w then .blocked else .error
def Correct (n G:ℕ):Ticket → Prop
  | .live | .error=>True
  | .blocked=>Dead (n+1) G
  | .lower H=>Dead n H → Dead (n+1) G
  | .same H => ∀ ss,Resolves (n+1) H ss → Resolves (n+1) G ss
lemma judge_correct (n G code c:ℕ) (lim:n < 12):Correct n G (judge n G code c):=by
  unfold judge
  dsimp only
  split
  · trivial
  split
  · split
    · next h=>exact dead_ind (Bool.and_eq_true_iff.mp h).1 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2)
    · trivial
  split
  · split
    · next h=>exact fun _=>resolve_perm lim h
    · trivial
  split
  · split
    · next h=>exact dead_delete lim.le h
    · trivial
  split <;> split
  · next h=>exact dead_packet h
  · trivial
  · next h=>exact dead_packet h
  · trivial
abbrev Report:=List (ℕ × Ticket)
def scan {σ:Type} (read:σ → ℕ × ℕ × σ) (n:ℕ):List ℕ → σ → Report
  | [],_=>[]
  | G::gs,s =>
    let d:=read s
    (G,judge n G d.1 d.2.1) :: scan read n gs d.2.2
def reportOK (n:ℕ) (gs:List ℕ) (r:Report):Prop :=
  (∀ G ∈ gs,∃ t,(G,t) ∈ r) ∧ ∀ G t,(G,t) ∈ r → Correct n G t
lemma scan_ok {σ:Type} (read:σ → ℕ × ℕ × σ) (n:ℕ) (lim:n < 12) (gs:List ℕ) (s:σ) :
    reportOK n gs (scan read n gs s):=by
  induction gs generalizing s with
  | nil=>simp [reportOK,scan]
  | cons G gs ih =>
    rw [scan]
    obtain ⟨cov,ok⟩:=ih (read s).2.2
    constructor
    · intro H h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨_,List.mem_cons_self⟩
      obtain ⟨t,ht⟩:=cov H h
      exact ⟨t,List.mem_cons_of_mem _ ht⟩
    · intro H t ht
      rcases List.mem_cons.mp ht with eq|h
      · cases eq; exact judge_correct _ _ _ _ lim
      · exact ok H t h
def live (r:Report):=r.filterMap fun e=>match e.2 with
  | .live=>some e.1
  | _=>none
def blocked (r:Report):=r.filterMap fun e=>match e.2 with
  | .blocked | .lower _=>some e.1
  | _=>none
def requests (r:Report):=r.filterMap fun e=>match e.2 with
  | .same H=>some H
  | _=>none
def deletions (r:Report):=r.filterMap fun e=>match e.2 with
  | .lower H=>some H
  | _=>none
def valid (r:Report):=r.all fun e=>match e.2 with
  | .error=>false
  | _=>true
def expanded (n:ℕ) (prev:List ℕ):=prev.flatMap fun G=>(extensions n G).map (attach n G)
lemma layer_sound {n:ℕ} {prev:List ℕ} {r:Report}
    (ok:reportOK n (expanded n prev) r) (good:valid r=true)
    (down: ∀ H ∈ deletions r,Dead n H)
    (same: ∀ H ∈ requests r,H ∈ live r ++ blocked r) :
    Layer n prev (live r) ∧ (∀ G ∈ blocked r,Dead (n+1) G):=by
  have dead (G) (h:G ∈ blocked r):Dead (n+1) G:=by
    obtain ⟨⟨x,t⟩,mem,eq⟩:=List.mem_filterMap.mp h
    have proof:=ok.2 x t mem
    cases t <;> simp at eq
    · subst G; exact proof
    · subst G; exact proof (down _ (List.mem_filterMap.mpr ⟨_,mem,rfl⟩))
  have done (H) (h:H ∈ live r ++ blocked r):Resolves (n+1) H (live r):=by
    intro C v A B p real
    rcases List.mem_append.mp h with h|h
    · exact ⟨H,h,real⟩
    obtain ⟨_,bad,_⟩:=dead H h C v A B p real
    simp at bad
  refine ⟨?_,dead⟩
  intro G hG m hm
  obtain ⟨t,ht⟩:=ok.1 (attach n G m) (List.mem_flatMap.mpr ⟨G,hG,List.mem_map.mpr ⟨m,hm,rfl⟩⟩)
  cases t with
  | live=>exact done _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,ht,rfl⟩))
  | blocked | lower=>exact done _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,ht,rfl⟩))
  | same H=>exact ok.2 _ _ ht _ (done H (same H (List.mem_filterMap.mpr ⟨_,ht,rfl⟩)))
  | error=>have e:=List.all_eq_true.mp good _ ht; contradiction
def included (xs ys:List ℕ):=xs.all (ys.contains ·)
lemma included_sound {xs ys:List ℕ} (h:included xs ys=true) (x:ℕ) (hx:x ∈ xs):x ∈ ys :=
  List.contains_iff_mem.mp (List.all_eq_true.mp h x hx)
def passed (prev r:Report):Bool :=
  valid r && included (deletions r) (blocked prev) && included (requests r) (live r ++ blocked r)
lemma advance {n:ℕ} {prev r:Report} (ok:reportOK n (expanded n (live prev)) r)
    (checked:passed prev r=true) (prior: ∀ G ∈ blocked prev,Dead n G) :
    Layer n (live prev) (live r) ∧ (∀ G ∈ blocked r,Dead (n+1) G):=by
  simp only [passed,Bool.and_eq_true] at checked
  exact layer_sound ok checked.1.1 (fun H h=>prior H (included_sound checked.1.2 _ h))
    (included_sound checked.2)
end SparseBits
namespace E1182Graph
private def header:ℕ:=0x51240000210000160000200010a400001f00001600002d0010b50051350000160151a400002400001f00001605522c0051240000210000160000200010a400001f00001600102a00002a05523d0000160151a400002400001f0000160101b20051240000210000160000200010a400001f00001600002d0040ba0151b50000160151a400002400001f00001605522c0051240000210000160000200010a400001f00001600102a00002a0020720000160151a400002400001f0000161552bc0051240000210000160000200010a400001f00001600002d0010b50051350000160151a400002400001f00001605522c0051240000210000160000200010a400001f00001600102a00002a000a3b0000160151a400002400001f0000160101b20051240000210000160000200010a400001f00001600002d0080fa0151b50000160151a400002400001f00001605522c0051240000210000160000200010a400001f00001600102a00002a0020720000160151a400002400001f0000161552bd
private def indep:ℕ:=0x1e063c626f413a116ac35c2d25a8a3649a4b88ec879269a54b3c24b26648da4b5a4c2dc337043aba08789b4b4d0d89a17d83c1be036170af0586b6422e9e1689b21748b9a63a16d0a4cd334a54c175d21d12d8c1d3619350ee446cb262f0f41d12f041ee0c7c03e0f87c1f001f
private def widths:ℕ:=0x733593d8931040
private def shorts:ℕ:=0x3730400067bac00008a1000009da000006280000031400000130000000200000008000000080000000
def blocks:List ℕ:=[0x1cc,
  0x1c5cc,
  0xe71cc2515705cc,
  0xe77c97cb55bf317bc5c30fcc148f68245091519c05cc,
  0xe26aa70e29ea989e619fb5cbaefdc9e5cc70dc0fa1e4a66734f52f40e7ef9efe1f7e60551fa484949ed4228652ca614e29d4068310721e44089112b80240c81dc00b87,
  0x1c770b198e76c190442592377a729e82da052616e13d4d41b179b2222fe157692068bfb1f02b8e557e36b4d56a0599cf34165cbcbb63cd3dcccac7410e4b3f1123258d070d34cca0973277d9d87becd5856c3f13f3330eff309092185b45a52295511816a7bdbd5b1317dbc883bef35ed4f79859b9a60261a4b98e464021bfc0d44365ac00959331bef30155305034d3050b0fd414af30b02b434c0017312c9530553169d28bca3d2da351416b23d4440550544c1890d24c38130fc4c40dc300e4c0a93031730c01dcc,
  0x3e5dae4f31679834045a0209fcec14b1f1f2f1cba5c37fccbfccdd0242119a1566887b7b9f3257ce557bc54fc01ca7ed34d8fc6936e504965434a69a525a492f232eeacbc0e32e0acb88be98de65784218f9299991f1e5f65e1781f998d99b984ebf0cd24399989a2696a2b0d55f6aaa75219a91ad7f4c00e29e0805453ef71ff4000b98e54eb91bb5d95b08ad86d6b7ab5c75adca80105e49e80e50206824393b419df09899db67995e617bf7f93f983e7f8dbc6b745bd897d634df105a977f0a454262a523f998d981584c24a0a0e180087327803993b219d809fafafb6df6ac3957dcb7ffaa9e57fff004cc33210cc843213330cb4cc23ca9095482ea745d2a3c952043d3a0a279515c3d4f0a2807a8212b889544baa26b576f15b10babbcca2095772946830d58a601c13722981504b3792981887bcc2cd3ca600e1c3482e646,
  0x7dee96fc8d1250fc8c16fb1398d87625362f5810c14cc32c146da9e16a0857d44c1acbf12afb6abcb156f8afe00bf482a461031e8fb467ad0be8f8fd885703f30b9faf6ebf307f31ff1bacdefb3138ab691309c89f4e6664e874149d7e808df4f63de66619f782792e2812da6637e66661c6948b1a3e8dfd7306b7c394231a0a8e60481a07afd78080db18d034106288706308a2a45317aa696c0e63326d8925ddb5e3f982f0ab1283c32aa8b7a75b5398667998ea66679888de7dbd8ac5e4b76f44c44779c7ef8d8d1ce24265b465cc6dd4733333fffd905c84f448412430169d04ece277316d1554ad28b41e111802dbd8b549a60cd17a21476125fb7a220e17b505de1d37b897e0c281945fa5571014691209041b2e06917331c8c178af5ac6d6a14b5025a8034049667059a119d84b2e42cbb887e3e40d3c27995e34b86fc004ac260152462112000245e1989a37b7b7b7b7b4935146f4f05014,
  0x6020d540df3e706f3f832fc6caffd0b817af2c8b4d5b9f436bc1c2edd6b90e2e19eb624316152f64265a0ed96b4baa139290cc65a3472067fda38a0d27e8e50d30e36f2d6b96fb0a1f95c01a00d07b015f9258386647f64fe05eff417130fc04201f7d9fe609c330d03a9a47ffdf425748994c65e46a1c9ba986b6699acb8dccc6783794900f73004bc718871ae193add32cb0ff13dbc1,
  0x33a565b0126559bc2dc126da34aed98f9996f21b607332a412927828f964683b61950284374ca082ce712498b0ed653ef1b61437528904ca062c92e509b35e242a7b0194650281374c3ec2a865012e9941058a24dd300090ebb4c54ee2328a6ec41029b5d942a76818c5e379c6bf99867599af999d7d9866de4a1b083c12a694327618504c872c250a0e98f333bc2c5a066a4a3281409ba60d84a31c290b82694327518604cd7af33b7cc94a363a0e858e83407dfd73edebbeed65ec7aaa5b1aba99ccfb33751da30a66ba3b0714f80f838fb3ed46087aaeeb8c28712ae049944107ab6ca872c250a0e99850e41e09530d0730ca81421ba661538940724d98c264ea91209984c9d52241319999c2928ca05026e9a514e1881c5330a1c294b82661438529704d2864ea30c09a50c9d46181335dae16752157927ac953d494ee49345492f64ae7ad0b3e50aff50946509074680e5e5e9afd29c3c2b9a129c1cace1554da015c5294d905672a2c61a02bb660f25260e29304072f0f125152c864e44b457d73ca5908ac8929afaf754f82080ae5e7d967e2fa080b2dcd992cfa6740e1e5ba3134bc100d037b7b7b93281c8a4266f61327548904ca042c72e909ab1e0693b9054a5492c3d094c01f8651940a04dd30ec449d892a4eb4b921c28cb0260ec4561327498504ca042c70f2899af4b9f046,
  0x122822985a289217a48921e61e661e65fe6079cf2ff30fb2033187cb75cfcb6fefe5f666df62bd5b85e47e0aec6b7368a3936ae39998666270ccccced333334ebdbe269d9f7947f7f6713a961e7d99e4a193b0c2826ccc0531bccedb6db7bfbf8daede25776f2d98799735bb265a440fb11e066dee9992864ec30a0991619999999986665a7ff0372514e1c8185364a29c39030a6ffffeb5c1ce25fa07254892249a2093baec28a5021b0cf949074d8484a48920781d5caa4f75fa0a96adcf690b350d4e9186540a10dd32848b1421ba600241d76e0a9de84121af09153d389299f2163a0e95ef8f96ab3a56d55f6aaaf256ccb432f61b3273fb09a9d848ce1d78c286f250a09952e7b8c328650a0e995269aa92bdc61950284374cc2a91260e498cd64cc61437528904cda4a3281409ba694650281374cc2a865012e99e47d0bcf3f7e57050641a0cf919fb031ab332c1c9a4be07acbc498d4bacb,
  0x39999b90cccccccc3afdd1081f9f0b2bbfdfae71b4ffdf420876eba659b379c50926487314ced6a14f17cb667d532665cf9b48c32453774152d2ab94b0e66199978a086ec51229b1410dd8a24536429999876443dca29bb1040a6e2788dfe7e78b047c504381f5978dec4daf30b00805392514e1881c531698d713e03f9db13e056ded95d173277c0435fe1567ec8b406044280eb9d575ee2988501dac22eda010389d3ee3609ee07f115843413dc17c2250a5d40e5d8a1053180012e281cbb1420a6c50392178464d7fe07dd69b9cf4dd278a7239e0bcd69d94f4ece789f42d7c531454836dd7725c8fa549981e75e75f8a1978a4792604928d4f3e3c77f9d263ce3014d6155c4d9291729e4c43082e14c9a85d05dc548afe68b2b6bef697447d6f2be9ed4927262255623bd621c543cfaee59e014fc5659f697fb47a7d2f2ceb8bfca7dfe226ac4c2f724c1713f40ea84040682e54e82020f7b2ee37170af40e1877d9579aca59dd94e2ec9755b6dbaefefc02406bebf30efcebebccb9f7f9f9f9fd9332eca4d764a8a79987989e410c,
  0xcfcfe57d7b1407fc90e3e48ddf2240f913b6bde74977462822d7a6c1646d3e15e7ef39badf6f377af3732e43bd1f79cb9acbaf8f6cfc642fade89f5e8965e6a74de69e47ceb2dbd3cb6f33f72280bfb923371c89bb998e23fdf9141baf23817f499f9fde608822078fe1e1e62fe66029ff8121ff9e661e618433301e0d9e63298030c79d01ffffff3af764ad3dd0bdfbf2f7cdbf7f7f7fd4f52bcfcfcf3bfc50294386174d5979f5e5e79cfd695a4a82208995a5695a1d48d26617525485d286ba1caf1e120482275d62734ddc5cbfafc7e3d9ed53bdca9e2d53ec2533ec012c101f49a1356a259040b9b331151b4dce3ee19d9d6999d9c4bb2449b7a2314c5734629c0b8b2d714124861cd935fb13c97189f22e28c5cbf95189e035f5ea09242f06c9864ed37f52d7bcf0d49669afc0998a086ec51229b4f5023b0cd3b4898f97a899e2ca1bfc,
  0x4b14c730b1f676352dfd7cd9d844c3dfdff23e3f0c4cccacb651fcb610d3cc4313b9f9fcafafafc310243b9851782522d1b094d377173356a336662f4c297515aba7b17f84b3db589ed8cc8fe649e88b6a26d9b5554e29c0e07ed8b97389f238bedede6da7e636c62474cccd7850da99aecb1b914009adefe63a78d73333330f5e2a7049b4fb65274bcc225479bb99e80453ccc333cccc3b225cc62736e9d9f53d3d8d5d6fdb3fbfc8fc7c2eebe2734e02009d5785eadbaaa488a5294a4ea4bcbfe5e67d23305a1e88a1d8ca1579200fc383b1527620b98d3739f87dcb88e35a7653f13a9713beb5f3f3f3d64ccab2935592a2aac1155662aaaf25cd3bd0a9de874f4e2a7a719fd3b40aa8d1de968d8c97b395159c4ea1dac261d88279993f987670aab55dd5a33f3d19f98cf301d9b4519b57115ea915d897a85483934838a4bf1b27000494c642f31a221a0000b989ffcd5002ecfb91f45c907b3f3f3e0004b95eed3c2e2b9571600a9da0589e4ac4f9162780b1b2058dea2c6fbd635b0b1af358d67a0009200242c5045c,
  0x4787f4eed57f0bea0126bd9d2569212e046e68ec64b83b05720ef89df9f8eb9aa0140cb26687e6f559359ba9b80bd12f33517e87bb374935e49f2f5d833b8e0381426d145615eec1ea5a56ad088b4ccf5eb513f72297f42eb5e4ebe56c7cbb63f16297af14c0494e6292b315156c6a39e7720b8ed412310c49d89d58667a4314f4eaa7685c36df936f19376f9ce2810b140878a5e2c52f14f2d0b4f4f50246b7b3f0ae811e740912de65ededef8b3d0e802986be658886bebebf9f8df9afc76b05411da795c56e2f2713c047e7e7fb6573f8e093286661c0bdbc4fc5b80fbfc31f4762059f7d2fa05e1c980a6647ba8897d4462ea1918f8f8faf03b24732b8f8f8f8f018179df194ef8cb6caf63daf05391f07f837e66bb3255d992a77117f75ceaf8b0066209e0395ecd6b6d634861878799050c3afd93b0f92fbed3d3d8a703df71305dc5ca80277bed7cd3c3ccebc7c706be28773becbcefc3ccd7f3bccc40821433333330ec887330a11c474cc793c5923e28a11f3acb5f3f2c24acf4,
  0xe9ca35a4e72a0b491ed23404b773f62ca7dd9644381f7a4978230f28ff069ff9d8bf8057baa2ad5b75ee060ffde85e10c3f0ba97c2e6f712c79da1b350e6c5c9a7afafec37b7331525d2ea666697b64f432d0cc4e7c7a9b3f6f6fcdfc82b98646402d394e517cb48fdde54f2426ccb53bc52ed63dcf17e83c14ad2ad5785ff208e96855ca0b42619998cfd3dfc4e48640f473199710cfdb3926f7c4d8f5573330245d1da3eadf5fba0412f6baa0fb4816b7b448a77c47ed7fa24ffaa2ab3410333e165ebaa8f5e3070ded803985fffff5c1e9ac36cd11a02a138455c95d74c2527b49b66f3d4f49bbd9c53fe89817a2b5c78718a544e101d37627b748e72da328a5edd7fe70a8e7b3e3979fb721a35ba67aea824a363355a28a3d1af92d543c4e749b349a12b126e560581f68f89ce8f53f19bbfd4f186d086da8b38b79324e84fe492e8fed54b52b4a6788c52a27080e99464981e0d1326ed0f625c5a20e398fe7e1d235efdbb76705e7ce17201250859288549c8fe5a8f9fe92d80940a692924b38504f4d84f32850c2c515fe50a7c5aadea97c2ab457a96eabd0ff54ec01542ad5d0a96ba98a72a0b3f2b79c95a6039825850ac839a8bcb294b1ec1d100b5f72d2d630a9a42692f5741127e17677efadbf4b3c4c1012a16fc3ed612e727d5e2fccf5038d16f212f72556b,
  0x1bd0cc6467498b3c0cdff02222169010f3252f56d8577833bbc19290e205a276927cc92bff0697f9d2bf7fd5fef2bffb6dffc06ffeff79b952ced0d66c5c99b7ce551cccc090cde43ad86661d840e84670a8b3f03a20dac307980cc840261201a235c037039ff1f0e6669c9f7ee472fffed37280bc05e06506f6f2380ac05607fa0c7004f80bebe7c08ac6bf9635b4e689e2c093221158815a128462c70b16147c1dc39ba569d3a89efefefef54030cfc145d82e5fdae549ae2661d3dd4e9ec6665e254bba2ec172ec3b241050810419cb9bea7397b7e467552f7faf9b5420ec3257076ab83d97b61e0ed1eefd6f780f7c20e266569d3eb4ec37ce1d3a796efc6b3ce959e86bef03b83cbd87dd1db37e23986fa306d47337a9bbe0fd9713b69c04c9c0dcb799f01e9415bd8d6b2eeb83e2c996f6f6f6bec4b7ea9358e2f47cae4479721f4bba50f150a78a7321e9eba4794f718b0b8c3470dbcf1654f8b0643cc3d74a12ed86b750ccd4710bb62ad667746b998ed66b5f99999893060e1125bf13f8657d60109103ebcce3e3f1e43337feca949a689df014efd0829b2a55c4d0d24c62532a7e174b41054,
  0x2df03f1cf01f160c9d3d2e7fef789e22b10ba5a3e3c76b76b35d12b6ffc49ebb0ecd67624b9c5399713b697f397b5d449be9db16db4ea68f89417a134ac9f2ba5e44049685a39428828996a2b716332fa21d5ab272ba1700b873e1559c95bd6ba56aa4eeb2d4559fb2f433d795dafb9f95d715be0bf56ee5eebaf3612f14ea397a74f3ad44581db13819175ceabcbd848bbc6407c7736735f6c537c4efaca378a766d2fb6403dfffffdef4f70f80f4da94ba06de329e1c3433e71e5b13e46b6f36f3d5fc62780c7e7f1bfc70ebf75e8f943cfbf24809f921c714ee2275d65f99839e9abf1e090cc75334ebdb356eb3592aa1cb9831a17b3febd94b4d7f3c6139e0392d13b75a5238f7cb900ca96826113070ea3f4ffca42911449373e2bb9c456be40ad17a568cf2f76c5fb20efaaea5888d2c419952cbcf88785892a2c4681d3aeeb54745545c86eae383574ce8122ae6ca573773e0ec1f1330a7e3df84c9c8abb06ebb0fefae7473c182bdfbc5d15289ef66d7e7c4c24f9c2a27c8c256f06eb0600b3d375f72ba4b602ecd5d375d9370393f076880090e61f25494ebee4ec3666ad466b1c6bc2f4e51b1e5ece1e5cc2f33ff81a5b1eaae61b7d6c8c1536df97f3fc2d4dd226a76813eca949b38557654abce92d36e1d7203dcc,
  0x272693f0547feaab0fd4fc54abe1276102ab9d15752a2a964c4040124e56644768c2fb9297bf1ca87b2a40eda9ffcd0d1da1eac5d65ef0e2edc284347b93ec062efb4134246fa5ebe230434dbd1ac0eea9c0cc8a81d88b8a005d6d837e3e5bf0d2fefea5e4d670a0b3e3858b9cbc5ce56fc3eb37535fa1faeb5cd05802c1c1d82e2661632f2f19794e0264e06e67c14,
  0x1c5d8d97d85db7ce2db4a25cb76db975edbefd3632d6e3bc2c2c458ce92a3856c7154ddb9df848f697aee77f5b62bfd17dbb870647ec4dffbb79377f393768bd8eb6467c29bedd9ba450da9b6d8de616ee0b31f6333acdf8958b60f37cdb105d18b1cbd362c35b0e63e5777742e8d0d0070070070462fb1f67fc8fcd53661e66665d7af9b192a8c3cdf8aa8140027658c8ced176aa13521fc0ec581d9ed1f376f6c3ea41c06e827b800169a3b15d3881e5f3a37d7f63e6eeb025e5979f78911058bc3f05dff67b98bbf2d3ccbad2dfb7b4a543317defd4820a52c709afcb1287782fb2f3ccb0ccc12cbe75b5d066a549c09e1f98cb4637d56d3836dc7547c7f7cbef36eb2cffbecbf03db6ff25948271249ff9b7d5b5a4fb72f13fb373774cdaf51b0c7defeda22241906be1a8520ff7fe8341d23fbf6cebcd7e9807fb3774192c9412e7bcb24ff1933fef0bcba418754fca412d54eb011240a2697cddbb687d54fb79607033f37dd16736aaf009aeddb442dda903d9b7ba7f1be64c970d66f44c0a7229099229a84b9f32db196bd9afd86c6f5b06c7df07e6ede6d5f7eb6893d198ff3ecdd4d82e0cf7562d96ce48ac663fddb730a4e88b13c9dc5f0ff6666ff6f6edb176ae6c02535f33b0dfb8dfb30df3a91814a44e131f9963599ddbede789765b97c62dc5f1bf17dcc34a05287098b2edcf5f773b6ec6ffddc67599ef9999fdb2ce8bbb6e8e4667fddb71a2c7ba79b16009b62c05c52765bf9f6ef5fab3bb5dbe6f0360fe32c0f1e2b76fc5f01d885ea2650391484cde0f9efd86c3b36c9b1f79dbd07aef7c1ba3e08ebcc98d410ed96e665f8ee62dfb66318362d6918298c8a0fd197be665d787e660b49c0f95ecee3a63d871cb189f4993816464389bf7cce877157c38aaa16e85acfa1c937852c6f590b1eb1bd78aacaac6f9ea2c7ea09311f036672db36cfb331a032eb36c7eff9bd59e3549376b2c5b998fe326eda5caebda3e00d8fb35f17b04bc6e2f339522840400009584db18f73330016838c8a111669f32b0baf94d7,
  0xf1967fda886ffddc5f71bf57ddc59099e73fe3bdb232bcd0927cd1fa7944513bbf48a61f49001e3ef9dfa46e9536ef6da3b7a56fdc661fdcef91f75bdcacf1aae3eccbdbd702517b1dae01d2b5f3e9da63fbb39beef7556af3b815834af3f17877b64510ff06c4cb0340d30bfbfb707bfcd870dbe016ab2ee03b3baec05836c48b1b7ddddc12cdb6210e7f3f707f9a44e8f9f8ac63f8a123da27a999c6de26ddc076785de7d0e48f5b0000584675e7247dd6bb3392590882c473f859639ce5733b7dcc54b426bb5daf19b3396d9961e78dcfe0e9669b1f8f6e3d62b994cb1c19aad86b00015d0e0195333f4637d5eec8f60d231ebaf77718c832b18c3cbfd88cccc005a0e318c8a0fd5b15a49afd9dd5b766606b7708b66614818e59f99999cb7369a93af833527834ba6c135546667867860e96a5b3f762eb36eece48a6a11b804ee53fec4ebff62759800004acefffffd244dae860c1fdc581d9ed36f233b44df701d8856d8b4ea4650291384d02109599973ede08d2c586814a50e13766666efe65b3feda512e7196fe69b7651b02948a42633377f33d8a4093bcc2dbcd76e2fca4605291384c66ebe65b009bf5f7724de06996dc0005a7b942984a50e131ba450da9dbf6f694f6df92f6676724ddacbbb338df36c417491420239b6ddb2da6dbf15657b6f0538dda79addb17233332d70dab4cbeea5f9a4a8e1e,
  0x1ccfd8bf031ccb6f38e7c0266180918bccd6a6b9361ad92cd86b24f48ce197ddd9da26f2de66376333fccffffe96d8e32860c1830639b785a6761e94e19331b64557bcc6c2801748e36f48ddc9baff936acf1fa4207736f8db37676275e9bec45676c4a1321338306399dfcce6dec1e9531a315c958354fcad562582865e70cbc42ac2c41e23181a9d49fdf7ec4b11819702c9f48a617484118c0a4664bea07f10200200206fb13887b127a408014818d7d89d5bdd89ec3cca701057dc6ebf45d8ec3a6c760d0002d3c4ee3ac89f439c4efa2c8a0ab8b638aa183210060c222c41bb65b47ccccb008368341d283433a5b664d0ee7fcc0db30df21cff738f2bc8ac514d2b606a10c1cd3625b3fc3047b5333304215aebf2bf39b6c36ee7f2fffcd5d01544258871c6c312256f4a6073eceeaeffaffb8b2eb6eee332fee37c8ce11eeeeadbd245f390fc79998d9fe5ff6617bb766193c333bbb3226d772283f4fe6849263e66666d8ac305607860e96a0000956fddddd99d9dfffffafffffa1bb333c2dbcd7f05f66665af97f6667c5afaff3ba47dd6bb3332dbc3ffcccf33f338dfb8b58ccb190346f75e034cf9c2a333b6e6d353e68fd21e6503c2fefed0de0fff9199b746b50a597598e01950dbb3f30b6c3fd5c69212f647dc7861f9859355618521e67490a45a2fe7d3b56bb6db75d6bfded99cb310dbe0cd49e0d2e92507cc06ae6ff8cfc086e4bdea83bc4ffa04d0f4d8fb31fc7fd2f68f805aaec895ca8914d433acfe5e1e7adbcb75c48796e0492b971ede1e3ea21d7f68cc79d7f3bc9fc60face586aaa50d3eca58122b9022ef2dddf258980d52980a82b67d99d30371e4a097249fe327d98514c99d6928299d68fb2d502ff57f416a01ac9180a8c805a258f2cbeefe4cffff4bf45f6cb3ffa5d2c8799d35f3e9da4cf3e8727b8bee48a1017000b41e,
  0x3995f59f6575e77f8667869fb67c4bb67ae35f98fe667de110ec32c3cc74ecbebc441f39e0e430ad984db22aa31b84632c3cbb4e3453aebef1d7d24f4ce90df947af7b965d4da2e6d747ebb2bc39d2758ccf0e54b603e9b6049d5675f60f4a92bd65b2c908974db092125705e28fad8bb4b6b63742bae37adb34bb2952dda952d80979d18dff67deb2e67183cb6554f41b53e72eb31ab2dfda374b891b4a6d795c51f6dc523a5c75e956c7ef9eea5bbe7fe17af3956fb43496b48016b47d46ac640706c58026f3cd17db65b2dbff2d6851e6adadb2fb2d6e5a633890a2f3c9d9525e1f4713faeec3f331fe2feee2c7cc3fb33fcfbf3804eecc150c543f9a142a30f9cf8e46d8b01619c918148cc97d24442dda7738da72a6d7df78ec8438a563271f7479f6661f98a986ded8e32e4508887cfd9684721b62c22cc1dbb1ff3bbb3b32f6cf382b61cf814e0963e215618ddc126748e36f48ddce24f4e699f776776049c873172eeeee48a1b5c6d882e8b23b0a9e3ffb10d8aff4f8a82bd2cf342491cf2f4c15642e361caab37d6098b1667bd5e592ccd9f6b922d71ae67651de58b3224e29c13d76667636c4124b2c91420273e1e3462b99cb2dfcccfbe319cfbb299052c616ee0b07aad519b30f33332fb33e0f2c9412e4be8d5344dc148189bdae7b8e093f94b3333b30ccc8ef2856c715719141d2c78cd15b15a49b62ed68ec52472f6ce3fb39e7066a4fd1dac8700700f97cad562dac5994ac59ee9655618a556022df197dd9c93d2335ddbbc2b0fb0f5b0ef5db0fa92d87d49d1deb2f661e666000169e,
  0xf66776666666676777636c417582a1ccdbc532bc0d8679a3f4f9a1d8e178d1dbd2e32fb330027729bcec00002519e99c18320cd5ee216e2cbf999a7f666658f9d6aa1a8858087ff5bd06cabcb655562168c6ffadbd57bcbd532ad78a3edb8a474b8a3c0a7227dd1d1ee5d1f3abd06d4e5d1c6a87b7794382362c0157121cfe19785b8b386bfe57a93e5684be68492f476b21c11e666bfd99996de63f1f98221998ff7199691436a65d7a450808f9cf38335250abaa70f88558630291992d1c9105be91c6de91bb9afb3ac1481880016949e9cdc49e919,
  0x1490541fcc4f5f5fcaeb4d9dc5c5d0bf8fb3192bd229a878dd7d7dae3e05067ce015f41a05d66637a31ecee639b80ebfe6666666624508ae47e24535aa43ccee43cc49ebebddf3a7e7f1db1c44d1e852d1dd13d986df999998e2244daed7a4507ed79d8b5ac6bfbf33a7c14ccaf38b0016d3426178c554f3871a66644da4e3d782e45074e3da529eb31f6f921cd0336c842130c1d2d7bbb31ff6277ff6276b33fffffd7ffffd0d9263239257e26e95ba12c21ae9ddddc607b3c612f242ddd844b338456727a5db33b611e047dee3c4ffdecd44aedb6c2fe06369d4583ec758402f5be56a89e57029308d9a2cb30bacb3bfa3fd87fc60763c6078bdc612a3c612cb4bbb9800029c0ccd90a65b86cb0ac1eb0ac28e65b59cb0aeeeb0aef8b5fb12b5da598624ea07b0a7fe44a7fc178be4e70f5a84fe62897e628e70896143778087f3e1edea3033aefe64992bcbccecac8eded57f2b4ceff18306c44d7230dd7dad2f8f43836c634b7da550bda604b58c9da5532d8a9c8276981cbb994c011907495907445908b15908ac467676998ceb8500b9ea65e5fd995aaaacd6c110d4991331a9052016e35a4ec3fcf6c64191b193ee4296bafb0fffe090b053becfeeec9938c74010c742138c74213b6e044f979a30293010536e2b8c8dadcc95d7d878f8290311f0e817a3c000654f2a8ba77660002d13250005a098e8426196420c88106ccb3d8360f06eb191d40f2f9b3581dc0ca18ba3679c1fcca049860a08997e5ba8587dfae407f27f1e46fabac021dda3c313f0fb834df153864c210a4228068d9240b211b44b11a8967d6b1d0741d06e03e3d0e1686608dd25acf3ab110e45fc6f7ce4c9f2ce49fefbfb435243f5db31bf1717b3512d0ef37b79ff6666667767e57e5fe6f9c8a03fc02605c1bc308008170e33eeeee3eecc21134dfe6cf45b1c55e750b5b16b59f38099f83edf8910cfccfd533fbb0cbcceeeedf23bca16d90a1e5b16013997baf01ad9bc07f094c338706758e2e2fc0ae31dcae2f0cf19f766777188b62ed38b63742183647aa8aa07999997cd92825c966ef4db86ef372d9e6179bf878daa992237c69f8f9e25e49ff9a66649fe327e6ee99bc5b786ee833d97808d354d8091f8789eaabc0279dc833693c7a20cdfef5fcf989dd9c9ac785b67d85e3fe1e27f620cd5ee179df9580b7376d10c7f71f799d85d67d8d97d7e1e4f809e914c3c41e23df83f9bf9bede376a40b76c5c8a987df6666765e14b377ebf8580b0fb07a54e626d998bf8bb20ce12e666776666666121961ec2f2bf0f27cfe6850a6ed96dcaf2bf1bb4f35bb4c670bcc9bb696197dd9d9190e23cecc0002d291436b85e450889228404fc1a5d2f34249cece0cd49cf347e9f34951e,
  0x39818360cd4ce501e08989f996bb2f65b799f996de65e626332d2b33167e9945bf9a7996fe69edf008bf9f85a799fa0b165e63fd86df99c0a1829dc52194872b9f9f18b315e3d44f256253ffd11c8a1543d3432862554a0b344d1b09866b662b66585c2befcf6a6d7fbc71cf6c3f23550b4e48a0ed19f187df3cc2da9fdce66677766eddfdd812cfe7256cdb0f839232fc557d2be149e4b78a71086d60f92cdcd18ca0f65ee148b1653b93b233054b47744e7760b58f23f79ab05c6d39accee4d3ef577cb43cb0825e449a5b68ec57711770e474bf65c923b1493f6a82abadfc3e33340bf15874576c546fc6453f722e09091c8b7d701458b351c68ef51ff68ef3dc3af00005059919da3999df9136abd2a5eb6c41771d4ec33ccc2f19003e739bf031c3cae5ebeff3f5223f2732baf512b960a54865c4802179f5e58b32cc88d8b4c86d9ea82402418cad63cd0df4ece43063e2b3fcc3e248572c64332f722ebdbe4c61ce56b3de91c5962ecd1e9e36a225b875e666320068948c2896db22e661980990ad98183060c18f3e57393f1b539992c612bd23a529cc9c47f4ae58c9fe65b07d8e86805ec94e61ad744ae5f9a12eb7996e6e0637e5f504488fe1364dc9a8d997a9ca35510472265e3790a0c402dd2f4631297c19a92240240240241f67532328546931277d2c315bb9ffb11a6628d1789d455fb9a90c2401830662d6b16b848123ee1e8e621990a202a897e769e914d6a914d43d5d6c5aef380000a52284570d228404c005a0b3e700b3e70ae36c58099f4e859f4ed5aed72cbece419a9541a035ee,
  0x56b0bd4d26199893da1bac7adc48a6a16092c6def51391127345cd3cc151db7e9fbed9ac645872be56c1752ee59765d9765f1503e555054d71ad3b44720a10af30b0016d21f85e3a8fbce19c989a7fa2c001683b4480b970d8866d14d2ed8af4ed8afeb2e72bf7b281fbfbf8ed8e224119432f233b4504af487991afeeeeefeef46c879ff3b6c2a57dfe326178390caf6c8a21fd9db6930bb692e39b687ca625e9860000a733310583a01d0c3367250e86496a7f4a73258c2572cbec7d02089000b74a370b930c96588660c2017a5b67dac6f2241dac71a2dab18e4dab189433041bc140932b7f31fc43321c2fbc31f5487165967988d6b3f4cb86598c828e1d7a5d9809aaaf5a961f883352a83406b9f724424f07375bdcccc2d064c1d0c64ce3c33c333c3050741d0db419b49786d4cbb4638891d331d4d8e06d32cbdbba67d9edbe71a3ea851d1d48fee6f0ebcb65f850d064cffaf308e056c5806b651066af40207a31c5880998a02c3638484cb2cbb65f71a3ea71b1338f0bc3530040f2516c6e85c4253b091b4cc7370317375d132cb6cfba3e4e524321bdb71a34712339d6cb3cb8678660a621da1caa95992d36c093a3ebf72122d031124dfef3fee456731cdc0777ccb2cb2e8f9346d9674730be9af151e1e379e440fcefefeef68f4f1613bb3924ce3cedb8e5ee6d8b15719f16b6376a7cdeb62c2b59e1936c57fa77917f317d7f204111a3bcf7b33bbb3bbbaeb1f078f9bcedf814a3f1fd93e9fb3f3624536cbd999d99964a02a153b38fc89b070bc403096f3b7ea21968740fe5f1930d8c6849a269ddd9db7d0b9999d998db216b95e7bfad44ccbff347fdcc3ec332f33134c323bcb5cedb10493631b57f48a1013aea5d2dff6ff985fe68fd38d1dea3d986477943999d9bf586bb620bb9141fa7336d83ec77cd0927307dbf0d8b004d1e9bad1dd13999986f6267399d99981831ccdbafcd097733833527834ba730fbb0fb0bcdb43d1c323b715ee,
  0x27e8222627c98c3baf3138a81f2aa82a6b88b59c26a158ba8860a65e6b6d0e7093da1ce,
  0x7995b379971b4cb25064ec29338e4453ffe97504c7af093116e06a1ce7ee15f53b2b530b154f6b5daed76b8121255f384c71111e008f0052834a14374a14644b6f1f32a2c79253c08af2a3920ca394dcb7fb2daa078fa6bcfad2291fc1626120762a7e612173e9c367fc3825050256aa1844b0a8d859287fc3bd84564a8d90d288077ad7290a4293717df7718ed77178576dccf76dddd76dc757b6c5da56c5da5bde60d26d8b00bcc184bb0584aa26da38a41e1dda62ad8fed8dd0d76d11136d0faa8961b4b4f4f3603e94fbf4fbf32fbfece4d1445d07dcd1fb47cba4a8e10fea3bca1ce4fd887067588941546c76a90531b58ba5b27824f183ce42109de2709490c623816320fbe969c7cafa64f4e4e4f48ae3b256a0991fb1391f9ab90a1dafa6676991436a91436b99142026305b1d05c3ca0ddbca0dd7d0d4fef4e1f87791e4c1f721013b3aee4571bdaecb04ce34668ae9cec677729ecceeda241d4131ed2f51ed2f4e73c68d19bcea82bd2aa0452126a38deaa38e0c6ece833692850f13983ee3a83ee4319ba41875449a4a3f69c662893a34c14816ece47ce3accc9c89b56a73908bb2799c000017b88ef2876890676890248b11a79941158f69738f69526a7e12458a3a7efb0fe656f50f3869c37313e7234ac252425f10ea5f0f8262635d9b0b5d956960767a40ec40b6139ce1e98da26f39e7ffc3e7ffba7fe26127fe277a1831ccbcfe9cbd0be9cb74ea96e9d15e8468d1a91d244fcad513c54b925e70cac2526ac2524b180bd929fdf7e27d46b24b8164b9cf1ab9cf12c601722a02deb7af81d408008008013b9af626fcf624e0810009eb5ed3a39ed36010202c4cba589967b13ab4000b4b0c578b0c570e30c5d2b0c5cab08e52860c18306f6f4e1e48419dfe139e76c711645649afdfe2a15fb4d1fb9235c431cde92299c4326dfb9159fb90a5c432816f6f0117c046e740137c7f10dd1710c6953d861dfdf3e82749156a09d23a1b86c582a8a27efb91704afdccab6e450d28a47f48e9087433846042269f7244398865f37f2a337f2a0bede6a27e7e7e7f97f340b7f33e37f28ca77f28a2a3ba4aa3ba22ff5f886643f72e43f72f5bf72303f7241bd23722fe66daf81c0bd7ecda57ecfd7d42d310dfe7a46ee47c7c7c7f10cc36c6f51710c96564afbeec6f244f3bb83c3601f0e3e3cc03871b79d9997f3433edf3725b6659f9b788715b7f3572759fe65fca3cb6658799e66567d995e6269f7a9f7d9dc24efa7b3b9229ad43db32eb2c760f2766389ddffddc72b8fcc93263477a8983ec758402f494ec3c03372929da08c0943c138c8edc578fd7d95d9285b6c85a8e9c5b6c58a997120893e3e83352a83406b88f5623a87acba8860b47c9cbddb2ce8d1f5388882251f26886871f8a224508ae1c893e5829ff858287de70513f0441131914844d42b14d44197bb0bfb6fa17b6f9c73b6e394e7f3b39611ab5509a1b5e222d8ddad42690f36b62c2b50a583fe75919461e9a93fedb8d1ce0cd49e0d2e9260260353313f6d26176d25c736d0f94f6d0f478f7eafe4f7eb034005a0ad8dd0e2d8b00f636340893037b7b7b7d6bebebebe2665163c02dd2e66b6dae6b6d0e46a38e46768e269ff2a69fe8a45350a45080e6661e776000029ece3b6a81f2b872b893da15d4ba55d4bb9,
  0x382a6178c6c8da799a21e69f7af199e438f63516d14d5674b62bfd38fe1dff294a533042da71042e071ffbcccccececcc5b105d7512283f63cee21fe1e94cf4f37d3f050dfa37fdc01f29c71157b7773395af25c9bf7bd99999d987b4481279141fa739f833244cf5eb83f4eb83feeaf6eeb7ae5ffea611c0ea0fc8e1f18e2272e99c56e99f271b90ea5007cb70b63f711c93356a2c84cebe97d11cef1c77df5de55619e77712547aed1202ac25bad1d8aef64507cda9fd49fb2e4d162849f78df0554067730fef7052dbffa795af683ef8389ed7680388d32938799127739136aed882ea201849fb0881f9967ef6fd0ba77d765a70dbe657816bb34dc3074b5ca65391ccc27fccbc7d764abf6c412aa1fffffe860c7abd6bd395ca153969227d2b0729cb656b41156e23c54bba5d7db909958c96817b253fbefc496ea35ea4c9a7a5b79944ef12daf8464bd160961e64946ab9de7fc4968b13ced2c7d4b0c56e893bed74ec31662821c618ba56bb2557b62090c183060d5f980256326604998f5e121e5f97ff548ea86f2d25f9e8341d2380654bcfa1c936c26388e258244e66093a85cccd3e4148a101e14dc5e330d1c3dc4543dc5d3800b41c381d8a9e0cd49e0d2e9ce1b99de1bf3dcce,
  0x1e341049df4f666279a02ce6a02c8ca7fe6c4ea80196f1fa549a7a801a0a02a16e2029497122fdaa046e62914e2023aa7d1aa18a3de06a3db368feb97fef4d27e96febe5bf9879ed5998ed5c689bfd65bfaf968a1b7bf8ab6b2a1e6b29f16977f1f02c649f33e7a6d34f5982cc0928d54860150c75df218881b8c2af7d65b73e7adf96dceeab3e090ebb9a1ebb4018fc45339774ec4e20b804aa892f171b3ed71b28573424a4d44f4f511443a3bfaf8ac1af8a0db8070b1382bdb09440aa07152b38a9be48538e6290add0dd7989cb5c9319186625d7ed92308d925d8e76bfe088822665b8878e1bfea4dbfea48a82a24c97a94269ae0681102852d5b6265d3f256deac9c254ea75d3d765f71b62c071aee6d5841f6c9435013ab1f071b5ffa404e80275e9fee6ff5eabb8977ae24800b4148a6a1ccd0e1e7f7b1c10d30f1cf75044484f931d733daed0647cf4eacd615d30d4e808150530cf4ccceca2c509a3b15de19d69284e2b4dd70ad165549f78dfa43d89f784ff8a0d3e9da2b85d36a85d36b91ed7682b8d58faa0220da91c68032901004eccdfb1d55fb1d53db15fd3d6780938f8f97a79ddf7d85d47bb59765ca72de5503e555054d53466849569e10d69db6dc6770e9636a21636481e3ec99093ed855d3da24093da29a9750b5f498d55336e7cbfb2c3d51c9873194f5e4c3d6c6e856c58043c3f330ff93d701fd4fcfd6436d44ce63646def93ed4fea5b591bce293aecd340ec54e764f54bc7cca9999b74258cae499d683352bd1e993d1de526665e66bfa1e999b799d1dcea7cf50261e2d01f1fce69dab9cc75d981e30932283f4baf33338bf347e9ccccec93834ba4c1d2d7b09ff32fffffe8a82a0498c6fab8850dd3e332527e0d0fd4271ee15f5d9cc911fca359d11f9f2f8fb1c2962905fc1fb1fd0bf1c3df7df849ce335bd0fdd3bbd49378df04bd89e0b59f4ed518e2c710a1bf7c67a8730515b7f50976b4b4e291fc1fc5cb5ced133cc6f27eca0aa45af27baa7f26fded7a40886e31c449e78e364fb3204e15b4ee66674be7ee6637875e199780207ef4c3eaaaf5af63e7f7ff548ea021961e5fe552bb995e63af18b75f6e4256325a580adabe79a7deb8669142038b7b3fba540627e7cd36c093a7c3f066a4b7c3733be9da7a5f7b4a4893bede03e35ce657816bb351cd852c1,
  0x2683cfb6a15c36a61d6346e6766b32a88987d7f86eb0864d4e7e73042a85fb2e49542b1f3c2f0a83e8cc4e0c99ea05b3baa24a820b7ae821fa8a32c950a3c270e3bffae3bff0e391096f64c7ce7630f4b4b64c86b64c7ca4507ee4507e86f98960cd352f2ec2c371d3baa2225b2b594931d96aa219aaa214ab72f05d4b752aacb966bbcd4c2381cbfc1d0904538c710bf2d13251cc47e953a45ea4ca158dafa7c46bd1bf6fa8176b6fc0bbbfb7dd20908e564b48764b4c71e15f7bf969617a59adefa3801ee74fd512cf7f15937a5eba7cd5a23f9c47b49953db49e64b71d4c7859f191b9f1d81ac0143729cc3ea10d5b3880e808e08474544345bf23c401c3d6d5c2b5512d0ad814161ebd0bb885baaa8f60ea620c59c550ff1547261d1fdd9d5375151195ace5bdd64195bdb75b7c5cee56b3932d964ca4fd506fd59ade97506d071e8f1570b781710ada97232185e9fae249538a7d4d34dd09ad1621ce218b5cda29aad67864db15fee75d8ae7bcb2e745fce72efae247f10d69378e38919e0b8470c2f333b08c46beb5ed1ce89e5dc0d5d6c3c09ac541541c60cd494ff390f9780121cf47cad7540adcf4a331f3b2a5612a69cec6c2311e652016e9b26c7e1dd17bfacddb5acdb449c62272b4fd77d6db473a1dbe5a1c894b63b571e62545e9d697cf7b643060c183600ec4d0762a2113b6449df489d9711629222d8d57004ec481d8a99fcffc0c2a0a82a35e183b1f7f386023cb0978f995471da9a3f269f920f5468019044eda8a8bc38a3cfa95c75349bd7b1e87759b5e7d9f2b7d50629b51eb87ada4a7901a29c8d0bc220882235f95d665af5fd06a4bd1a56fd08c0b30ab9253d0a1ba724c987107a5652a539732b5ec72bfc0595d6c730e7b070f2b8402762e6cecee6e226a6d1aae671d96e79370a72072e334c4ef35ffef3d628b5fb04fd07844c3192947bbf9431929d1e1216456212fdfb3419f0f5fb341ef47875544e456d56ffa7829813e9e055a01d858d920782bdb0a8f09088c334fbd6b2c3a0150ee493b08a987833525f15836fda78155d76bb5d4e364813b0c1a33a1d5b62ed7e42a26e11258d284dce6d14d44dd708d8c75eb5dc80be2aacb7b4efd087d1db80e092dd15b16b5ebb8fdac646185e1bf69e05969e069543da19f9fc2baf13ebd1b91436a91436a1a06859d4ea7d7ad4faf4a96780a9675ee978e8020083f875846a7585d3dceedbd771d3c6cbd21a30f6d4b224ba9f9fb47a0aaa1f84c7e45080aa87ec1ba59e1923f5e9febbe429f9888077a68a6a35da85ce9ffdb15ef7ebb5d3c6d442c6c8daed7fbbcad513d1e82be279ebd764a36a82d28f6cb28f6cd31e7ebf732bd96bf67eadf650348f96b63742b62c026a82d26a82ab5d78f6b6a1e1e1ed940d3fe34abfe296bdded8dd0ed8b00b6502a800b41ee333333c48a101eeeee,
  0x27e83369283352b8383ea7e7fa39cfb7e7eaabd6a7eddb442c1e95be6e09ab86e3a6cb40ab505a81b024e98ff296a15c26a21038db720a89049819797afd616e61fa31b2f09d21b42b368764c7cada2029f787c1f69bffb04bfc4eaa66b0c1c885341c899c367a6512111b0db4f1ed2a7b1f138307d04c6802468c1e932c1f69a2270dc7cb07d56f07d04f68fdd94affb02b8fe2622fa28c2fc4e8a6fffec290f24b90f24a6fa75e28d90ab8d90ab59643fcbd507f03711574e53bf189707ba87be6945b7e01913a526a36c834361452bc24537039fe1c4a919e0b9c7148b322a98a8e22edf8e361b69a9cfce23da4ce2ee0ad8c704da9fd48346d130deeb25b5f52c371d25b07cfc983a0cb3284eb2c5fc96d5baa8366aa849b896a0e53a5f0772a182ea0100a7066a44c2e484e0e44ae16a78b842c8e0f746b7cd20928310bf76ace3b04e9926c0ebe8a8ae34dfc967f9afffd449b1024805c094879154c77a563697932cf8a5fd36193539e5e46c845c8791125c62ab05284f6c371f25aa98589fb09981b9f3839292c3733be8670bf0f9c27c8dab8fc0b925e5d870d4fd14857f1399ce367635d36c98f947b4a9b62bfd5f111cdadaff35bd2e7d3b4e11c48699a45080a43cce997a0cef965932958b9d5ccc1d6d9b88061279141fb5bf7464befe44e667db104997914ae8e667ffffeb61e5ec19a92cb251b9c19a939c3dccbbaa24b85b202c3d2aadb2c950e3c220824239,
  0xb39e6eb25304947f60a5fab6a5fb1094cb10b186e2a4af4ca4afa6808215c373390b78b3f2d26a1204850709a7def9e5eceda5e58e05dee315ff62a5f80305f1581403462a6981ca69876e1ea7a958fb8f22462a69b92a69bece22017cf14f04a5c634a5c68ea6c3b9b601559a3b6fdadca2967226d36bdd3a76e37ffe93504ade04fb72283b59607707727997fd7f1e8ee8530f2cc4ffffedffabc9ecebff0e357fff4d250cd761d86134036fe0cc917b3b917234e160c791b4dcdd5f2e99eb85fffd45b43381bdc3833515ecf075ff65c4d389f5fc3897a76b64a07ca4b2f474dffffb4038005b944c1d2958334d586e306c1d065bb8227bc1fa7b298879590c58a9136a5b9257ee3153f5486b20010096b218383bbf73142f6788a7c8c22e62a635d089112b7cbf871cfdd6d2d6934afffd3c88d1b9c878ed2fbd8dffff4dc9860536264dc48a0eddb3c7d838705282a31beabcc92cd7d7d7f86c8ea1da30a1d7c4a91aaaa18b68e188f2a96972e9771ce92854ef38e8e5fe68a31c44fd41c0b2dc86ac5d44dcbd0eb6dcdcad8e92e5fe0e97f32b08be8a42b2b268bd3ae8e1edde9ba135acf0c9e56a89f7e6adfa70e523be257b62adc67419dd67199c403bd0f1f6457a52fdb3d61375c2a892ef7ee5c870bfdbcdc6b211edc1d73b51e2a5fb97d5f6f425c4d44b1bf952551e1f1c1f78f9953336f54dd477cf054c24cd6bd99a3a8b3824efa7324a1db0983d580a3c89353c4e2ca06d3369d4086b5b1601251343f550efefefcd4489b7924b5fa73f1b08f284d2db539f948c77d5472613,
  0xe31b284e8985f0238839426e8afb7ab2fb7242c5d9728f67a2a70ab2ffb17a9f876d7b8775eba260929b17eb8d44eb8d4382cbf4b2cad512be6d15471b1e84c0a06c02adaed3ca3f2c7025706d63d1fe00c169dab12cbc693d15a05216d257ad62210629f9d6008c9,
  0x25fb979e77f85d9240163c3f6619355434aa45b18c5bcc239a162dce5ab2fdcb2f32fc1ab33e667cc7e1d936771da5580e191c8dcdc9a3efe9762f3ceb3fd6b096bd426cf5dbed8fd8debc46cb2c7fe6d54425af0e7aa4e1ad22c8197e276111960d0a8ff9ef992f79bcd7623749ccdb631efbb16d7daddd56f7b58ca21537c286109e63fc6ec8599960de68ff02d03a7cd84c576e1d09ea79665efc8a77ac36a569bcb872aefb53febfffe0a41d9bc42611be2421084187fa1afb699a78293a161a17e6df182666836172b887497f2c23bce5b9bcd61980dc2814cb0ae3205630fb90cd3c144503ccbb90cccff06e6b1f8299705e3535e6f259b217540265847a100b565e74f5652cd77568979c415647db70b496a8314d42d970a036bf7f2a84a5018cd59ec15b0cb0ade5960e004cb0ebcb9a9b7aab332cd96d6e99b6d23a375fcd965b280b1fb4946aab3677050140308772c46099d50000f790d9dea76d46fe86af6212d369f4c4d23659582d99eca74bdfd765105e6de20bebb384a75dd23504b3bcc239799ff7660181ae8edacd5d7060d5d715851bbbd52b8b9dfde6d36dcb18f7e006c79a9845402c06d87767a0e929845452000005265838027ee3f1a658190a6583792,
  0x25a35abc188ca8b3cab888b45226351826b9ba70778c63dcccfb32c1c52bee6a0aa9b05c2bee669aaff8e64115f3d2c179b595aaf9e8848b0cd5b93ddf961a06819a7944b0d034006c48b55e97e412c3efdc99c5e08ef022580483fde79ee64fb1c97a2586a100d3ad1734c59bbd98b188abf1b2fa297b7ec3c341743265931357129f21f6ad9b1e93328fef9e7a8999966fdc1a802578defb98ca89a83cab2c1c14845a66a9dd284f465459f4f9baa3a5f6f9b9ac2377ff731fd9184e168dae21770cd306e1f0734f9153ec9b60368bba872cb7537a5c5dd2813f9c6134c560dd65943e9659362aecc0228ccebeccb4cb279afe5c61254d6318c2cb174d1b8cb62dd958cbb73ddba453824ee67a4ab2cb167acd9eb1b966e5b61f96e691597c6de8b6eb66dcd402f43ac665fef6e29a2cbbbbc6306e5b67d86e63c2cb19970459d9b66a9928132b245177823b528ddc09fe44ef039bdf06bb79b5e6d63ba0562d68d963db60abc56d9d1a8e559eb60b6ef1877edb6d876adcd3e40517713046f5f0b62dfb6d8dd639490a2e9b908b9d6cf863a96af78bb82a2b7aeb8c2472a9dab,
  0x868f53df34f8097811ac2813372108423aec509f79a8519cb2a9139654b47ddbf36f1e1382076eee6a80c2823b7656d069f2c1ed1e32babb4ef420dbf3cfb27380becfba8dbddf06e3b1bbba17adc163f4da145d44e145d44b92c736e177caa1d6d32ca931363fcf9a8f6a2dcd619a4bedb3ef5406839a9fc29984d6683d969c44b2c1cdce6dbb561fcf9a8db26f3ee4433edf4cb19092cb18d22661322a0f65a6da2cf6d0f0490e6670f8b1107b8143388bedf328bc4301ee599971fd33f7732c1f73f9a6d026583b7242108476c7442aeda1f6823bc516d6d7be2eb87c0b0701ec9efe4968abd8cb350c7fdc360fd965564f779428f774f683419528b5445651462f3cb4f2f3ba329a104839747045c46c02d75ce5fd72bcaa226d75c680380380382316d9f5cb9f6faeb1f335199a5b66d99a8b15af5feac7ccb9544d2b227d372b5cdf5503d21465ca347bf525be970fe0762c01b1fe8fd90a62536d09e5720e0a4f7db25d1ad25c9400006e7a0ef9250bf7914e6a111aad9ae0656e949c18c3bf7ddef6416236e891c5b9659bfda65bffadcc394238033adaedf80f3a4e0032985af29d3fd174b0b134ccb0db8c350126a466b18533a26a129a116b1c2,
  0x1c1a8f206c5061c04690722023aacddddcd3e776fcbf349748c15ff60cdcd4cfc7be79ded9b3be7e7dbbc99f7a079b6ea4fb9303de6115dc8699adea055b3bd7d786b508620dbf2515bf4ed7ee8c0f776774ed75271261391143166cef270252038b6eb53c0dcdc3cdf2e14e2c7e3df06ddecbb1db80e679b1281bf1dbb06e320898f7c1b622ceebe09998c00f3626babe5965999ffc5b74163ad9806e2af625076b7ead8bb374b63dcdcddb7d9dfb7ee26fa0dbf3e1584f3597626fdc419b9df16f6fd804007066bfb56fd6702cd41367e258d6b79bb0cacaf005cdc83987caa1f6576cf4675626c3db3dfeecf15e48b6d7f2e536ddf627f5772a15663b7874813c82b6493670287214089da9060fa617b9921f811af86d7cd440459bb652d7d898f55fdd4269abb4f24a396cd048042f9cc47d180936d15e6e1974d82771f002f86d2b7691549c36459b379b13128b967e6ccb06fe47a563e7afcf370d7f0109a989a07293900289d9db51432e942400037041b74ede552682e722091ac86d90a95bb8522624e020f7ee270a65837a239d7e2278626d8cb07f08b0d1ed8a333,
  0x9c2e6581cccdd30397acbd877ec9846f8b1803864725200001ef2bf2baf46cb2d95c81ecb0474bfcf38ed7667da79aead198c87df7b0c66dd7060d0677bd8dcddddb6fc8fa011b6d23a3757b1b98b19d62b00de86bedab7370d69c62b77d9dec45ae89b6daf6378b6662a339fbb4d09a1be493615877ab9a88af77dbd7789a5ebbb55ab04f91ab96ab2aaa273500bd4c330ed19a6997c6d04183f36305b7fa140e8dc4336316e8adb1e86af62b7c60dd960e00935b003980b320ccff4c61572dd0801b1f880000da8ff8749a2d9965975976e26a34f57cddbc1b975b17323f6757fd56f38218f82f76c17fd7f46acf37691b2cac3edef8c7ec5cc2a5e9172ed88d59fdec31c20c7ab8770aefb7c55cb73d000f7d2c1bdf2b65d60dfa89b016b07b4c22a29317415517308a7450a317befd063f63a342aff18f73737666925341f4addb18c16df71df627fffffd32c2b793fffff490842031cb6a8d2312fdcccd572dcee0dd557cc28dc0000d8b1c00000a482df3638e4df9b788296df9b78f0cf999ffc5b3c5792cb07372dafe5caacddddcd3e7772c1c00b300dc57823f308c049cc8cb07dccc22a0165c280d,
  0x188b429a96b7682e40072f794679f30d463530d0854b2c64158c6309431965d86b9f26909b515da68296ec753cc1f36e169529a40f5369bce479fdf4969d6a62c6f4a6115d49dfb73cc2acd033faa954dc026cb331da4271cbb70e5e4906c6c900e4a408276eefb3b91e6af0b1a6fc59b290360d98e37983cc6cf229f0d7ff482d6f48c76b5dc9e65bcd837ecf3e8988c736ecd2117baaeed3bd08eec30a8aef1ffe1fbd285e3685dff16825df785649dea5649d927f335fb96aeed3be28f6f3b228e4e4aca85fdddfbed1b36176910e3433d64ad8eb6eb4935cdb6b9ef6f81acc517d9c2e70b9b67d999970b9b2daddac0c229eb01b0ac0ccfd4969ae9ddf7e4545dad8c600732902901ae9805cc78a7673a735850d76d8c6308ad308e6858c63de611cbc998fdec059aeb8ac28ff2138da0da6f35d89b6c5f2b7f1784327eb183777cda8b346ccd98cc47ee3f126581902c5f393476967e4579ac27a83db97a82400d8fb400006b537970e4efdbbdbffae8b49deb8d90842107b7734f901777daa7658773406132eddfff27065f0c5a0214cd7e13990588b1cbeb6a5c535cbece17,
  0xb54c93e8e5fe7c2b09965e549f4dbc3baaddfdde005cd02c610700001f5c5fff843a029b1028be1fff0825feb368a6f618cd063b667cc033330606306fffc9d8a64cc5c00ffffffd2e0021b2f2f8d07e4b7ca36cb08ef37e4f397f59f9e1f172a7c5fa6d7fa42a45423ac7589b33be0b5b0ef7f96124b57b5ff7321f196df6a0aa01533173048b85837afaf6fcea09bb9d3d594c205aad71bd19e2f4f05acdffef72a1db17c3b9e500e4cfadf6740e659165d65fe9c1988b9f32d306f5e047302b1d7767ef85e1d271aea917dd4ec5b98cbe8a04bee669ace8d4720ecd0760cf528299f9530a8008c0a9f6f34aab507c0238342c9f5c79445ac7ca0666395e30f9b7b61f80fdb9b3916d9965e67cda7fba134c8cb6d819e7c3b06e5f8c0008b6139a55c8b18cb07052332c3af2cae8045e9efa0a0dbc4254550a4ba3537b9d9711bea6adf1d877416ed8dccb07d8b065838a508c7934cb070a5634b624657fa158ba946836f1094394507d3e826bdd1694ec9e3c7aeb16e8557905dfb8932a27dabac1961da118123dd77b4ab6b21ed68b2c142cb2c1442c50181c07576b1a77347b4eb3b9e8ee3b36d22c5e5ebe4f4056503c3cb719726157cb0ed85dcd7ac7,
  0x4f05b799b89663fbfbf394b749d212b764fb8cd7665b28bd99173e66f3b17cfcf9e4b37fb14c6bb1c1d9b84b3172fb28345dfb7308aeb492cdf7f7e7fc35e59578c68b7089fec41eaf5d94151ae62c042e62c6f6b15f769a096ed3bce9fe07c924d76dae73dbb3332df6071900374efa0dab1f3526115d897db64da7dc996a126cd336d4408123bb9f77737e2dc258358e7b35dae723c0078ffe7bf409b6c845f9a1f2f2829aee5e54317e72ec25877ee62c6f88763169d449222fef8034007df6c18b3f71f5d248d627c523fbf823f9ebad589b01c5780ee6d60d63bbdbf3c8d1ff059a44ef2928ca5fec43a2c60f639ccfec41c284f5be2fec400a95cd7da2440612731b92e6c1b8e4001f31bcc229f96005004480658190a60512347376cefefcebb8dece0134cee4665c7c48b003b79e1e5b686688c06fe3c630787fafbb4d0aa0c7afaf2ffd8a2c466fe08ef028dbbb801b8c0a6153b6b0596c017ca2806a800c770e55b119a98e77c1de00007c96bbb11a1ccccb,
  0x508420306496f67cbed491242f758f8ce5b18e32c158c432bde1acae80f4f1bc5b1295a74c487f8674f5d9f4e57b3332c9e062a2498370fc0008b6139a55c891591432c3af2cae80447ad5b7823f309e8783ee31677785e8697c2f4289172e6152f48a4cb0ae328b9cfbe84668d7884a1ca303c0cb070097e9edb1a376033337600397acb9d3d5970001efa5845c9a83ca9960e009f6cb07003c8ba4b7b3e218f68de50c7b77dccd34663d205dd1b5b8007d717765837f565838292f995fe85bb3f7baefe08fe7b6f6efc7b1837e9bdceca374db065838a5960dfe42680814ccdfff439db0cb07094f232c1c2936cea3a8fa389c598d9ffd33133e51bd98b79856dca6b05df14c0a6f1379856ac2d25da58d5bb3f80a12327a6b1f70912ab2e745b1f6c7d56169eaac1dc501e8b225848ba71ad56552c9b2dadd2c079b0c9b2cb652d32d0c69a65921532d4f4d2aa9e8add5570d6aabe0014abba3d5dcc122d978749c6f873292e7a1abd8f66e2659ec557072346f5f60004676adfbc7be0dc0007bcacb19056301b5da6829bb4ef42f8e1ef2c76f58bd99e0b3f6f0b7b9a44dc7c7e0beccf059f9e315dda6825bb4ef3bf3976122e611cbccc22a01,
  0x7172c1831dbc7f3d88a8180d3edee6db9b8c81e666e9f6fe253edee89df9d1b336d3cd4b65eec2f734ce79d55616a64cad3cb5c65bb4c61bed4c61a35458481d458b7d501698457c2984545236e6303bca6115dc9e81a3460c19080306eb9faeb7b5585d7018d96a37eb871747575c05f87abaedbb18122d6152dc3e2c64869f1ba32b0927cb04ee61f80da2caad680235faa61cd8083dabb2e158007e06ac4c605c11afe1abc25941831e670d7aadfb7c32ffb48dd4b316dbb57cd9ce762efaece97dc58eaa7c3d64389179f393319d32663a8431de493675efeeb15fabf0cb0752734f90100000292aaf7cd36ee4f4ae4f3737897ab4bad6197f5d8b8bf5d8bac7fdc77da90842031cddcf64c4beab10b933350b808b83dbbcde0b65d6be89bc3fffffe9faec94507a2a318a3a203e7976318c5bc6330cb0702ee0c2c865f9df1a2ec2203cc90103609530b9dfb3db334144d96432c8421080c739ce7020020020020020339f9cccbce0c00c00c00c11a319d42df4699896307106006033a203b0d3306159e20c00c05d65b5e8fee81001001016860f0150c1d26810214c75d06c7dbe69f1ebee3c244f69cdd23f745b20200000372f9a7c5242108,
  0x18f0c748fbdda81205a559c3956c4007b4d4d9efc5aaedf17c3e660c89c4216c5db95bb4da0c80440319cccae66666667333333966e5a47e0a52ad63f90cfbcbac624f362f8bfffc20ab18c3e66136bfff0874d9de3e2c5f18376a9fed961fff082418f2d9a7fdd05c84d8e8d3a6aa079127efd713f34f1ebb98cc827e5c616bf34f534f21eb4c1adbd21084063cc41aa348c6f6c56cab97495bb63b6ecad46d51defa11bbffff848190022c8421018e7395ce770e5d6d3ecae588ef63ec3af730cd855cb7423aae5d2127f097927efd9d60199ebe828e1c4b186acc915d805d989edb8fcb8d096306fffffffafcd3e293fffff4908421080c5ff3b55a8b8f3f71bcc0c4a3651efe137f463e4ad1f1e1baf7b76ee4f2df87e08f30d66bfa4f5b5232f77c5472bfbf0c7ebf5e18d8fc8561d7f56ebfcb176207d7ac219250b73904667ff9630d1b872ff5dc3948bdc3964218cbbf2d081766c24ed7a52521019eb7e72cd962383f9dccd475c6dfad0faa7e76ab5175965216d9969f50f153ea106a102864dc55b987c9914a560f0ee1f3b4bef584fa8422c760b72a8db4,
  0x130d6fdeedf457bc916369e3b1b71577ad63cc31ed80dabc1f36c7eaac6dab662d0c310b72de6afbe660d270bb1f8d801176e5731195bb4d3308a0566114e6860d87200fe4ec42af1dbac6f7feea3440850842034466ec06e6ee8dcd81ec07fffff2a3af3cf40645a7b62b0b5ccd869cac6df9b788c9d4ff0c665f66665df9619faa16f476f1733ecf08293c159fa355858f9babbd864372ff72d3e5b84a7cb55186ff6cb87733fc1ecb1ed0151f9f41709868865858e4b3237f4f96afa8ba86220c18ef89a2a2bf06075c90a25d8dc1813dbc58b165260db58d53b2cf5f0c7c96710ce0dee6375fec51620dd261a6ab08297588a6296ec6468854dcc324e133099151b74bbb4e5fffe18af183060c18375cfd7ebfbf5faefb75ddd7452587760f293ce2400a35bf762668d46465164927cb15d7bc6ff46de3b45b413d3166c5679e4dca3e7f8c6043316022fb7b0c68abea346c0ba72f1a43060c1831de4a50d59f9b77e68054af95a409b730585dc6d16e69b46468175819ca451ffae3c7236ef6bf,
  0xbfffffe865bf862de48ef2cd48412e4ba108421073af9e3462b9ce7229d04278d18ae739dfdfa93c68c573396da00120548ac9c267bf18e77f3c68c573396d86a100d15ec5d266bf18ce5aaaf9910047d150939fe380000052f0f833546abd5eaf57abd5eaf57abd5eae00006b5573f729e3570cb25f3571963063e69f01aab9960fb9fcd366d24566992104bd5d0825d0825d08412e841fb75c79791efc8d20993600e0ef151159254af4e69dfb7726137628d293df6cd7aeb667d2fb6d553961f5b5a851cdfdb1da8d3967e67dbf9fe108ffe78e023603600e0e0fb7e2d4af5aea95e9a537afdc7f86700188cff36767a9791ba7e06595888c65958ab72a874e4cb06914e1ed2d0baacb96a2a827bf74eff28382bf7e0d1f13a0cb2cba4f7cd35a506594d9210842213ce8cf3e6a36ca7999971f83337aeb0cf4d35e3172dec7bccccb05307d86dcd561052e7c8eacd79b9bc49b781d8dba5dda727fec319a8b15e37661359a595076580001b9777ea612b308a805984c8acc22bb9,
  0x17974fcd12e4bf1b8be671626133f23ac8bfac52b2104ba10841c0f37bfef5894d0dc291a7a6aba89b042902d408bb9960edc9c08d614f9a6d02e41fbf9e3823179afb7308a8a4fc15d326db692143ebf370f3742e63fa33e51b82586fa39eb68c67dd6d7cb16c4b2dcd87b662830a3d25bb3db3a4f66d25908421083f1e25a31987b2c1c0126e1e117bdeb4c6a715af05897efda7dd86a8bf8590825d0841ce59e3462b9c7e31ce31cefe78d18ae672dbf91557bec99afc63396039be4c1308ac039a355eaf57abd5eaf57abe2ae0d9aae75e3fffffa48412e8412e8421073f6d18cfb096469e9a26279c3ae1d6eeee5f84bb0563c5d3eec34452cd9ab2108421073f5541fe8f18fd9fb7535e436dc955eac73fd4273a8f1a319cccccd3d557cc28e00fc0d47816e346fe20202ac1ec82f85549159a3465f87fe4e2d20245d112e4b92e4b83986d10ecd9ed8123f72a3233df,
  0xf4351d48b63bd1bfc48a83b06e9005774db3f0ba211503f0c9993333c196dbfd8f2373db86ddfd803e2e2d95b37e59f9697a04b99996380025cbed602cd7edc78c8b98e31d67f758bd90cb0ea00fab6dd93c563c1c54a466664bf199f373e0398ccd4666921f96974bec7b912e4be1619964b0968f705857fa17238ab3e12bd13c23f6c8765fcd7b1bded3b76ec6659eb187be2c5ad317ce213fcd85fc9e3a96c4e69f3ba2dbb758df76616f37386560b3b996f2c61efdc4e04cb06fe47f9b11fd62dcddf7f8cf45b5b8eb6245b05b527bd211722c6723f7137d32c1bd11f06fd8054823fbbae3c4e9d776e85140e0647f19b8c17bc95e0c517d23b5624ae8bcbb8de1fa670db92b52bad2d757f81113bb5f5fe4bab73761ddbe987ea93c58eb01964c8412ce4602351211dc52b769a507eb807fd0646faa8130d0b0e45faa5865837fa3fd68c70be3a96b5d837c4f5a1ab70dbd17a98c346ac2cd87db85a259cd3e40475bf7135932c1bf51cdd65bb09b73e5c258b8977d8dfebb0485e2d073a41ce02c78c78d6396d18feeb15fa3d8d36b12bf3e1584733cc36040446e499b03b6138ba26bf2df435f214a638,
  0x2ef17254746e5d2b1d792d960e007b81b30edc784d9760dbb858eb4c20b02cb06f35dfaf6ea938dc36c76b23bab20cc7b40e19cc77c0fcd3681720f117c915d79541c0a0bcd2b9f4752f96ed46de1dcc3d285b9c96f6ab0bbd19f059da2d75769de8472a0e1dadf63d0b2b8db8b29df2c950653cdcdca77942d5633c5b9e7d18977509a6aeb8ac28e9b7823f30a3b32ee6ca89312258f6d2323479b9515d15f97075a98457523bf8b2693ab35507a377e762323ce890a3bc84eb0af66275a9af02502506594a17b3d1bca8734ed8f9a6cf13b3d52083e2e4b6eaf68b92e0ae7fe7e93589f828e6ee2d5b781205880000d4ba4b4f6595d0174fffffaac79a5d848f6caf746298453aa0bcd308a7e4fdc4e152199edf0ff45e0e63c1999996eb4fff466ee62c0b98b4ccc5f4b1999997b198cf1ee739cce79ba958ff360f0666665b5cb2b48cbda199e05718ade465e5cb6cd36fafcdcb773c701d71b0ec5f67dc4666659f9a7d51852f93b1cbb0dfed97182d9dfa3f463e8fbbc05c6d17e73c4d1bf27cc4f527d51898f358e6d93d17720a8f0ac92b1cd4441303eed14f97342799b1d1a75ddbd039af16f16333332d458cb,
  0x1bd93dd660bbc36cd1e42926d7e87f646a7cde0f9a8db27cd4f859f38fae769f932294ac19f8681a1941e9a6bc62e6484868612367b2fe30be57017a8f8ab70c84791f1f2125cb8fc12662d097cb073721f057fa16bdb9929a50c51dae3f3f30fccee5efebb222c210842175bb2e5b669ea84ba2b2fe3c5a11e483c2b8ced462da2e64828182fcbbac1e4a38fbfc2c6a9b1197308aee5e48b96fb23fbac57ea3202425124b0eb3796d989f0a9fe046cca5f1561964210841cde37823f3093709049c08ff6531aa33663538aab51da912e00000a55f8016412e8420e733c68c5739718eaabd88631fb8c672c36008fa2a453a084dfc45c454e0481628d57abd5eaf57abbbd5c0000dcf9a7c7488a75c8bcd3e0348412e842107fa85479465341ef2be58b627cd46ed3bf7654b5c9bfb31a46ee69f1fa65838020d9084211d77b2b98d81ebfc2c2c73f5e306e5a7bbc9d19dbcfc279d19e6277d3b82c942df6c60b734f9011d72a875b53edf16cdb73ed99a8b157cb9b8a372c76339845402cb07002f249b3aee02b5d330991579b9c32f9b9bc4e5cb515e,
  0x27999d3715cb2c1b20b21f436b2c1b22e5837fd05e321199a160452cf9c7cf8493f88fc47cf9c7b6c1b600c11e6ff86accff8190dbdbcd7db604b983a724dc43060862e6be990734757162fe69745a74cc3505f822fbfbfbfbedb05c11bd4a262fb5d822db3af7f2e564ba88ba516c4232dfac5ec51fbfbfbfbedb05c11cd23a6702493116d9d7bfbffe01ea2e0cb28b9835c2a32f2c1c14a3daa348c5c4710346f6084a392b74de1dc4d22d06b150e2eda7eb8f8afe65d4c9f32eac58bbffe0fa9b889274575176cee0cdacaf7417e915c3d23e9468b2ccd4666df96f252a222c358db6084a392b74ce1db5626dc176936db78bd7d9de043f33effb8b84c3c3d3d40cb07dcfe67c50b17e372dabf1a701b9b51f585cf09fbde0dea2e8b9c9be7239a7ceedbf903728bc091e945e6d9fcef8be2635fff840a2ccc6e56493e77ccb06e68c0e010bb9ed06dff097ff4fa252e91c700a32c1fc2000f7d2cfc78116d88ddfff0815ccb076e5c32c0e261bb6c4a04773d931eab10b95d30422fa3c2e7d9d91960cb44f488be902b8b6421a91a44a47ea8bfd83d80e43ea217bc150539a5d848172c5331997d9999620fe5f63c17f7f1c63b5386b3b8abcb85883cdcdfdf06fd88123fd22e198426420fdf15cd2e8b47ef75438a05c94fb4ef51060550b9f,
  0x27bee3efd7ae3b9cc270d701d0081ff9c487a1bb042549bd9262634c0a28aca62f10ffffc04ef691c4ff6187bca94f01313ad750cba39175498c1bf6dc39adbd44c49c344c26ec4dbea82474050141d8081b09113409e00baec144071c63b5561b65b8edd9d661cd4efa19728322622f320181308a8102eb10c855c325884f99bf84988d8f05bc40d3df6572c56200c0e503116802050a5bbbaf2c4ec665c5cbb1d62640f256560560360af338f0d3b32d4ab6f68b5f34fb1209e5e6b0f4f81360060cf33afb7eceb5bbbe6258d76139f1e5957d54bed87fcaa7334e049292710cda43ff676b997b3d0d48b6cf65dd16e21b2872b96be3f86b50a4d57b506f5cbfa06583804b0565605605603603602c023f6699b7da7685902c22d4787f4e32568cac138b8dc36ecf635d4ff285b3e335c2710775211a99e3f808006799d7cc97ee696672caf58e2caf74ba2efcebcde05b367206e513812442f8c0e3f885834a99eef2a7153ea7dcd86d3bd5e5033d0b48379c8bdcfb1d0f277e9fe92d3d91ecf398ea4d3946d2e787d76d5f2a31d36c53a16402b391960dfd79055ed02e65838a5d89e2555bee45977ba8969f,
  0x38af06d9a3fb0c77c3291546d1ec2dddc666f3085b058adbafcaf54bbb4e53e3e18e310fcf85613fbff57d94d48b466edf8377ede70b54f97863966fea74b0fe66fbb2a232c8de04c1bbc55deb936de18fdba8b225e18f9b4279e79877d84bfec5162eee94b1873a504d9512044ef308b5a55db8295b0289335df515781c472fb18165f63c886386385500de18e29cb1c0ac6f3cf40655b7e7bed2acb250d4c58fa91bbfaec1aa94524e8459749835c22512de56ee12b022d308a74418e779831cdffa828443b3bf36ef22dcdbffe11e8deb06254ba6bd533d2ab1c7cebbc4902992494d76d394ad5ead45ca4c161b6984508b308a7f431f06e5a12b717d690e14c32a9b8007b8c816005513c48bf5958b2cadda6d5e912063fba0b86f548806fba2a74aade16575ab25398c1263bfb333e9fa91fd5855bbfc2ec6059009217215ffe8ada1acdc2e8002a861afffc21d029927545facac90656ee10cc228153ffe104831dc3956c4623c055cb742be56902c1b403bff93b15fffffca7cd3e3d7fffffebfffff490db0336fafeccbb962f3431f05014592b6050145903cf6ee9aa750286021808515d984fea7ccaac98dabe86618fe8043ff010c047d804,
  0xbec3d80e9835c1acb06f9af741721e22fa3c2ec15e6ee6cfcd2ec7517734bb0927999f61a6316e5c7f69798ef9ba6fa31b20b31b771996d35d0bac6305cf97b5029ce8ef9b97829f696afb29e6caa5f248a969f8c3bf696b42b797dab276d1cb58b4e6fbff83e24977fe4d55253183725fb1d15fe85c8f19dd745163045e86947d67fb0c9ad84f3cf22f3efccc06a4972e6116b49ff938c532d0c6acb26c55964a1a9f325fba8dc0e7b5f8c755fe9388eeeb157ac12fba1628bee97d8953cff8c60b110442d63bbdb1ddf91e15bdf69df7597cdcc47d67f621bd7f627c17fcde08fe7b0a79b788c9dcd7e40f83ca4b1f149fadd5450207dd4e6a6dea951b11690a7e832a1281a2c688d516c5f31b4e69f202770e55b177795f3a8f837bdb01b1ac2f8d5e89fd88387b89a83caa19fc068cb44f4abc2358a7f3aecb195ef0346f21503e656ee108f61fb6a663fbae8a2804e6f933eb8692efb3fff0c5bc9f862a85073c639bc639960e0139bdc661b6cc9a2fccd1c67ccd18f7ccc25944bdab6dc2bf3040364538b41cea09742107fdacefd768de50df66eeeeecfcde045ed27f5d91122df06de2df065a6663379543adaecff7270ea24874ae7b65653806d1e0dcb58cf05f0b61b3be1af908e4ec7760de614b368cf066fdd4269aacee1cbada7451851052b0381df145c67ff19ed5d6f9b3cacf4aac2e7acadd9465aca309a629cb16a85f4a466f67830f4767e75f127e7627a65173227893b753534ccff1abba1ebf2a3dbffb1458bfba0157bf7e44f0edeb64093ba5db32116ee7c122cb159559e1bb9625f63dc9b580f14ca2e6d47a17fe1a3c3f98494a6bd216306f923bf9b97eabf3e1215dff3e18f4421d8373d9dccbb7334f116c4c22a292c6950d57d2c9841605f6734f9dd3bbda9c92509f5dd8c638f1de12c1ad0a1c77306b574f2653fce5df29be773562f2860a6ff9efb4a6f2f967d58c60dcb6d8348b92db28b92d5ac45c97053f7137d56b1dd351c85d048f8a6c54eed5b1dc453bb98d90b1642aded5bbfb144e9144c38beab7ff627a926137627ed37251ba2b1bfb82b33ef828bd9ea9a4d102fda1fe7fe7e945c951d45c96d534507569fb89a89960dfe9ddfc4e418f98aeec1be6dd08d752a0e69b0d82b36b379fbe729956f42ff5547fc029717e7c2b0f60760539f2e38b7194f74441b3fffffeab665838023a5a76ac86dcc23504598be712b1308a7e4fdc4d64cb06f447f7417e9762ab5ead58de9060931ff059d54fd491a2e4d9761138343500bc11f615d251a828786f8a6efa99577e69ac6abc29728cb45d09aa0d2aa76c657ba81377ccf481598be6349960d0a9fb89c29960de68ed048042f4d8ca5f74170d56dc726133f2f047e6170edcd51a462988f914b1f07158056c4526c5005900000293186b553952f08d78565535e68a4a6114e6836e8a0f9d19592111dcdcbf547f7cb16c56fc354b425f93a6f2f20ab3946ddfffffca41d964cce9b6e4fc7b065838a43a3fc85e668f8af34f8e51f9a7c7eb9a7c74912348265308aee4ce6115009308a8100001b9,
  0x1bee632a3eeee00003736fdf60f5da3037cda2f5f62ea15af74172137f047e61ec72e6eee9845772f34f8e5765837cd45037ed33333c60cf0666586c6666db300de9391a319196cb07775dc6665935170d60cb26133f2333eebfbda6d2452f1ffd7a558ccf1832d96053c8cceb32877629ddffe3dba3337a71318a33c199d6cf0eeffe95a17770610a093c60cf0666dbb9ec98f739590cef7777630678333bfc16d8ad81d9d8f2595fec531a5fffca1c2333ffda95cdb4aec0eb577cf7715184d9f474e8c24e0bdce9aab5596320a87b6a326f87d2665ba8bbb3f812a91d146144ccff1ab3eba3b54c50b5616f8c6c8428f9999b672d184d31532d0c6acb250de2f21fb17ae499aefa051ced61a6905370dc0721d99a79f55992530c28268f1b87f61fe8b76a82c5346e9bfd8a2c43ccccd32c90afbc61254d7963c3d04737dec3d6b804e873b0ea3d7478857d36cd484418549e926cd34ab94896318c5b82c3f3e1587f3df69718c6065905abcb073c23906df9228b8d9f4856734f9dd79a7cf69c9de2d5ddddcf200eb26166a834b27833411443b413f00bf669cf291fa6d8cdf9cc47d77fa7c0eb8deb6c1bfe7c31ee1dfd23e3c62e0d8c9769835c229854bd2751c88250995d0069dd361405d050b4a6583802b62c10a523bf18d90b13fa97f09df83308328c12e949dfc11f614330834965976f48f841948603a2b74df200edae691e68b8c5ccae80f5a5bb9c763f55ddddc82cf0bd0d2f900f2922f8336111739e7f54a6f4fba0b86bea365e4d3978dbfb3351af9cbcc16154a739b24ce52cf9aeeefff06c91bfe7bf40bbb5860aebe17a1448bacb15957954a1888246bcb2c1cdcf22e73ea9100d6a94ded336fdd05ff5dde4f6d2ae2cdfb9b4dbbe17a4b5dfe67c509176bae08d0dbf375658380132c1f73fff840a45cb6ec760b6e7bdc58d39569089dfbb21f51087f9df8cb07f08003df4bbb18ee37f0e938de9845402e32c1c52eee,
  0x7f3e1587f3df3279f8b80583732cc00000a4b2c9b15599e63381fb70d51f2442dfbca4a754fb37dd6e3700dd49eda19f6508d75260e49b058a863f8777023fd97781db06e9fdd877c465d33c6fdc6eefddd87732c1c52e6fbb1ee5fdd7cacb050b022953ccccb2d306d87e66f32d9faf1056d42d0bca16c96b7060f6f571a4bba65fbe0dbcb16672af5f69daafd7ba0b86d6c0f007877b2c568fb2bef6bb07fee8d4bffc15abfe0dbffdd1bd5fa7f4ef408bb9ec98ded7f7f7b57d2f73554c90df296ff836cc9169eabd7ed83c56a65a65baac20941e17dcc654df4c12f69e7ffc145169836e60d57ca443518ba8549e346f109bf57d36c66fd46cbcec8ffe1f52e777ff4d859826292008d7eaed1b5c1f3ed9c1c1bc9912b906d306b2c5960e7840232c1bd13175261386cc2a94e71649bf666a3615fbd6a15fbd2ca832a1e1fc72ab7823bc0f823ec2f823ae4935079507f6cee6bac4cfc5a7a734f91507a7e5839b9658379acb07002c5d42b4e69f2025ac5ad7fe08fcc3cdf79a0052b9def02855eef784b245dbff59a554c22bb998454028b9cb8dd52201a75c63559ca42d561052645b5c85dd83ca7babf3474bd3b079a3dce8007be900001b9eb0bb5922e4655324e2c8d3271645c1716469d45fc3a4e35e212872767c36ded1bca1,
  0x77f7f7db97aa06a1a80256bf3f18df7d7ab8afe3e053b748a8e0c4dd2bfbdb4201a56d4b0b13696154af7ecefec556211e5283bf74080c012f9a7e8c3f6b3bf5dbba4f27eddfc33a7fdddfb2e3b1555827867356ddcd51a463cf350a329706fa085da6820442bd40888ea93cb8f7bfa55e502215c8a73e3514e7fdaf484cebf45e22ae843825630efeec00c0a58c161d98ccc343c68dd39e363ecff31be55294aea4cff8ae41cdf7333003f035060f3853ee067bda368126e1e6e8598df360cb055c8cb07dcb9a7ceee5838291f1ec1d9fe64716ab5ebb18c631837ac8114ac199868010bee858ac60ccff1ab2a6a449cd3e0e58c46d8be71e4bf8c6318c631832c1fc2c465ff3c6e9b6318c60def9526cb1c3f9b18c6316f95ef045960df44f4d35e25f675b958fb522c3e99079f6ce222b542d3b7675e09a8c62bb32c984dd88b5f33f72163000f0a9593f82ecacfe0a3c1bf665b2ba079167e7dfaf3c72bda7c2e51fcfa7760dfb32f2c22f28b8f30f6accd6a149a15cd5b0f050f9773b955d479735418cd3c16821888768240217edd1e89a72d2c5f397612c2974e72a499caa70852b2806581d9960e008f6fcf863d,
  0x18da6114e48e57f2ae3bd76cd65cd0bfd551dba71feb600006a4183e2a57f95d0175f3977cb6231465f3979838f34bb0958661080657ba314c229d54c229d14c229f93b3de3cf729efa9a400fbb4edfb736721d1fd8a275dc666f30c93858377ec357d1478f863fe1d2689959f45d194bebedf62e66ebe6f8bfe588388dcda05e18eb507776bf0e5611459be4b94f1ae776f98646522e2ca12e885a2ca13ec5944350c7332cbc3fbfb6c5f15b354455e8ed95cd56b12099f1cb2d23ef60d7fd06c00b96afce61d0e2e005c475f3306455be66136b17ddbf33fd540708b94ca20c7c3bbd25600865838170e55b12457605777e5c68cfe69f1ca18de7ca99b1bcddd2e2ea33a9bccb6cdff14fcd84c5108a30adabccccdbd964d94bb8cccd7dc18ba95ad0767bbb1f2b21b1591bf453334fe6583ed2eee3332f090fcfcfcccbc97e3dbbbe8ba875fb5a16a2f2f2f18cc61fdc1b1fe6eee1f3c80ff52c3a0deee1d8d33773bae8a48c42f323d28aa1dc86f5465dc7b77654d58d6fb6c6ef9977ebf7e2ea1828db75b9922cf37fcfedfdfdf,
  0x3f99f11a996395c7da83c687a74c4c704b3216a49504df3988fbdffe861d25bffa6a4996a102ff33dec499686362dcfb09f33e1e4f99f11a9835c7a311c882669ac5f39582005a1695ee3b1faa7ccb9d53c5cf76fae84593b8336b28ae665b6e0bb48bffd99a45f4db1c23b85fb93db56be67dff4d3ef90e2e9964857f3dfa07a9a5255cd2e4f4f997562c5dfff07d5fff0825f5d06fb1e9274575177d95d8d3f3f3781b9eddd8c7bbecae589f9f9f9bf0669d4d76036be54a0a5d00369d5d2f4f7a00b4e5abc9bf7117d2050ede697632e03f2923c7f748ccf6548d0d4466fde3182ebc16c7ff628b1ec15825bff84095ffc9c0aef06ed402b6a2ebb7ea203f139ed59bf1a3966d3bf7fffffcabd90842107395cfd5507fa8c738ab07b4d59f69ccd1bc41845785e668e0af34f82514c3cd3e3a4e69f1aaf34f80d2108421072dfd8a5e645bb32e2ca4228de7d7c55aed4296bb0679157f3b1ee49f891d0dab96b116b9a3c1bf678c1ec9b5d715851db596fc360113f8c69b19523adfd3bcc22ba90485c59349d60059f9d89eb28b9b5395e85ff8a8ed8e803fffe124deffcb113f971c8a7cb8f0d0a605b9c8321499b4d5d7653e1affe832c97cd27bcf9657402a5922e4b6eb11725c1498408444a3f713811b6032c1bf9767bb9d3fb4fd12ef663db976e,
  0x6bcc003c28c878708322bd296c61b4e46fd99bbe5845c12ed82faf050144f0c1ede2193d53af8d8c246fea19e0ddff03fd3de493fee54bde2ef6763e171edf345ab22d8bd044d61fec066b03106634757bfb4fca482e6f9fdc8b2ef7482d7cacb1472b8fa7e6bd1e7aca9615fbe6cab94e10d4049a675f823bc0f823ec2f823ae4bf87bffdd1ca60cf388c5b1960e0a51f6a1307b053b3e13eb2b9e853b3dd6087c6cba12883582f506b13ae2e1a80255be7dcd1d5c58befaaf63fd2af629d55ec8aa8baeb7884a1c9a72f167b46f28696162697e01849b3b7ffe0ee844fffc2094c1ac5d658361d3d83d7693ccfdf6572c4f495802de545b63cff3c00b8e36e9845772f7ef69d29846400acb06fa2e195ef0bdffb3351a7d9d86d3b3e1acf823f30d7de027c134b0aa548435186b421ace245dec1e8f5e03f0aa00003737cad1440bdfdfdf9a92a71962dd1b75832e2dced49bdda852d1997e7e7e7d686364217a69b634183dc74be9a6e6960cb8b73ec38c1997cfcfcfcfff95ee0bbb34dc258bf669c60b0678be30667e52c527b4fd809ff93bc5abb9364d9f69845402395e8734eabf666da6c8c5a9254137ce5e60cfcab9489e3ee0a3a8b73b5a096fcf7e81fcf8561fcf7da5fccf7b13045d4a139a68b832ca8b73e6a9835c2ac4c2a5e932c1a453b3de3cf6188c49a72edf595d01cb4e59e0f8749c69b4eae97a7bd005a72d5e5c9de2d419a7534ece4dc28b73e720cd1842,
  0x219e209ac5e4954b6de1e3bb8c3c86e9aac1f22c334006579c7598aa0d43cd41a58deacb6cdb8b3d53323f734dd11f6bdd11f9397c6d0418bdc19b9045e5fda36b82d9eee725e5e011f45523e6de8bcbcbcbcfdffc3a51a5f4958035f5f5f5f45033e8d804e6a64c7d1bf527af3932933fe92cef53d3d3d3f8cb552e93fa4c80e8bcd2ae95e7993fda80415da0bebe19614e7bb9f6ef74170df73e8a579a7e3976bf0e576bf8a13d0f45d83811c7cf3623a32b623e10833e25518b76cdf783a5beef98fafc5f8b2d37014c2b8d134f335199a5b309915335162acf88847d1e5c67d1e7477d1e55866ee53ecc2b7190fb9a805eafc0d89de9981b12052d31c13324a40023a950f04482c236e9578e6db17cc82bbc1b9591581772f261149a38ed1a635542cc6b68d325df60f0f7d904ba10839e315ce4535bc631cefeef8c63849cff18d57abd5eaf5700006e20003de42525d8904ba1083fed63a0a337dcd9824ca98d4e2ab93b3dd5949b2108421d9eee7636c19e17fcd2c9c5d95cc38478c1b7bdb824d36b38e08b919a6dde69f1d2e32b242acb06faa32c1b9a32c188239f7bdc8ca7f83e1db9c08be04e6d750a1289bbaf9526caf95280ac690ac8cb06fe82f88cbfe58eea58741a74dc8324db9d37238b8db340b65837fd05d14,
  0x79fdfcbceefae1763700f90024f6f5daed6f618cd385c0daa348c71b6e4fc5b6e6eb7b1572dcf5d52d308a7e4f6f72955ddbd58a0c77c366dd7dba434bf05bca5f6d38b226a3645e2085c40545d43554e30345547ee053546cf6e0496a548def90bec80007a49ee1f24656b05ea6114facaddc514c229fd65818fa0c7a5caed73d2e5997c8a98f39b670a1af95cd60358bb9ec98bb9f076ba9299bef5aa46325aa482175477dfff177e07ad4d25d5e9eb599fc4b59a3a29665a6d77b4f32d5553eef96c2eef96f265a6cc7ddf4c75ddf4cd697e867f0da391dd152cb2ca9313ba276d27818fb54d3e4f54d3eee18be7289aa6be17aa6be65ae7a5d7dc91172401f9454c3f6b3587f522928e4b5efaeee5fac7aef80cb20568fad9084210739cf4bd2f4bd2e7a5cf4b9601fcf76b3c2f0bc2f0bc2f0b81c31e570e55b170e5d6d85e1700fc8cad8e8ce2d8e9c5b0bc2e3f4f6a57ed61feb2c5d8756630cb5662529bf5666eab566630d2e8421084210841e97207ffea1fa91f2f7b7c6c32e415af20513605ca48425960e009ccd1f24000016f95691eb0e55a4524210805cdc80cbdc98c23bebdfb2c1217b2c11d8e9e5b2f79cfbaf9b5164a4292a057b6b75da0ad6d5f5f6fd59241a13ce66fd8652e99e01dd3a07e5c1b981fda22f65fff2f4c1245ef49ae6a0d360d41a561afaf6e88fe157d7b74484886fb0c2a184f588a677c99646d6b8e9047580097b307b57cec312f7a5ceb7f7ed596bbb7f7b5fdfdbf57a9,
  0x4c0a2488fdf7efcdb76ec838080200b00b19ccea9779a7894ba3f9084210739cae739ac05e0799b955750485a02d072ad42537c0932baecc2b7aeca3c4cb0716ffae8b680bce20ae9febb25242108420e4a1296ee04fbb255c989affc8f21b742fbfe027aa17ecb6f32c7eb6f6f6fc17d96fe659787b68da1dab1fb14e439217e37ef2ebcefce5e6d736b9c3c7ffec92a50bbf919a4bff164550ba9e017553c0293ff91e73624c239a5efea529657fe7b561d86b28aa3d6690fd1cd21f939a43ff73487fab28aa196515422ca2e645945cc49fcfec735fdfe35bbfffe115d3089fa5d308e5e4cb5f3f5f5f3c2f168d25094ee418f99ae253b8653dc497feff5dda77713ace6ba5072b7699fe4fea506ba7ec02b9216eeffff0891284a771bf76c00000a5308e7356328ff4653daedcd79cd4c229d1984545bcc5efc14c5f39f47777420d1f1fee3399d02e1283fffc20bbe4210841c3c14053b845bba3f90739fddd057473fbba0a28a8a238b4352b88c1f2697d5434dcbfa69b97d4dc984540bfffe0a46030e786255d210842107ff7940136f,
  0x34f222266b8334cc2b731120134236a0181f7aa77f6b3359e4e4240c70a26fca3f4ce39bd15e624768b8ccc32c1d6a48d7f5611f596e8dc9845569521a7ea19c6ccbae3cc35baecd6660cf58848108421019cffd935ae140c9097a4acdb529656717c4acdb3c973e5cfa7b9fd8dcb5c7f0e56357a192368fec8683da2fc16fe5bf9ffbba08cb5c3df66fc45797478882270f9bf4c22a2d2c043f77741316b87becff86f81e4dee367377b854cd8c94e1eb8c796229929c413255772ef25004d7bcc8b82bccaa7272ad42575def7f9bbcd592ffc7b32d22c1ca9ab6aca9ab1b95356e5ce1aa840bb5c282ddf5b3887f5b38d63ccbff378f776b988623bc6fc66d95843a277e6a82dcb73032fd4cb1f41acde6d10ad1caed76bb5daed70a00a00a00a00a0cc0391a0a0acc6e548ab72a7df50ff34412b497cc0d7aae583829181a321303621232c0007d286986acd3ed0fe6d108135daefeff8ec5bd7c1939aa56328ff45a79bb9f9b6cbbb5f119720e233db977a6cde5595125d9bea687643dadd000002d32bfd0232bfca2658372646d6b8cc94a19996dd6dd02667dbfbecd1a4c7e3edd093332e5669d4999a7e7ff5e26cfc82f36c290a18015496a85f2cc272995428cccccccc3dc4fc4d24143c7595168395913ce3bbb8cccccce7f2c9f78b5ee292469af2cb98b4f864242f046f9a5e505349733f6716cabc9f908a890b993d2b325858edeb15596dfc8b6eb6f5d3fa6b7289caa359e018954cb27ddaaa3ecfefefeaa7777719999997a497e4235b98669092b0fee5ddc057ae85c421caed76bc9747097bf1ef09de025545f28e46547d84abc05034b908fd27ce3ad145e54315fe74ef48fe2de6f986822622f62cb070aacb0705b2b57c144265856ed65847a51d6bb3f7637e32278c9e524433dddd3b42872b87b6df122da9febd57a2d222253e879af7d91777600045b0924fd9ab192fd9dd0945b9112797372b582f443032c3b4ac5d4af5d8e9e6a01a23a46ca641c05fd55357bb76f9a36d93f8675928f95fa9b8cb7c5c4b047ccb0716ff10c888d430b5320e5a205f1abdddcdb7b513ea749231cfaea644b4e3688eb05b3a542849a62fe68d7f7b3cbeb4827c98a2e5b3548c64c4459f52f77032b7421dbbbbb6d9df04415bdbc36ebe68362b7f33daeeee7ed2f6bc6583744cb06fe87dd9fbd90ff7c10ed888b3f3d9edddddd960dff5c3a7125ef69d36282bf18ee45354c2ec87b5b2c16c2c5c7999f775c1826eb8ac09e3e3f1c6e1860387058e8661f2ed2115945522b28b9bd3988621b98b63b19e72bb5dae78f7f42a0d3f0ea1eb01504abfd746247a3546cf6b2c1c014bb57c51e87a73eff5e9fd72a4656df909fcc2397958e4b626f95b99ba95b9a0a9b38c82ee89e54620000f7965818aac5f39f4cb06f34edb727e2db7375a6ee04fbb2c7626115009caff4dc33aebb30adbb4d09a3ffb14c69fafe8846bdb865174cf75fec43a26a8d2317f620e16f812657fb27a2bb155db7b153ec68970f696392ee8000014a939010b21b642a56ee14b77cce8a6114fce58380162f7e0a,
  0x3287a7c7b5bdab1a5a50b8c52fb3332c3c7c31ce82bebf9fbf7fe4e823ab85ed6f9d4fd4cbeccdb99994823e5e18efd789e2afafe96b76daf9294f9eac958cbecba7bd012659f986386d1f1fc22179ce517738d942d4a026734f90117db7d5caf032ed8e35b1184bec7bd0c74da7e7fbfd66e95e443e523993b976fb8b1c1fc2d95d39f86812cb26634562e53268638a6603801c10b308f81d966dddd25aacaa26c3ca88fb97a2f0866464a3a44858d5890b1432b76b066114e486395fbc01d44189845568ef609bc22d8f60f3a3027b8bad11f06ac57c3f568b0849a83086e05b08f82316384b971c9b156187bc03c3595eaa846e1960f55f85b2e27cd004927c47dce54991159631121629589331a3286812d3172994482060c72bd6d7a8afa0d0c70f8477b04e9107a1a94497db813a9363e3b97e3345732e400eea996d5231925e1b7e130329f9212ef3c33bbe9acd0195af534e5c00000a467f8fffc21d4ad5f0553e524195bb58a2e1a04b6a1a04cecfe7cc229fd4f860c70f8518abfbffb6b1c56119ca2c84806a0a33283d0f77c1287b6415dd7dee1cf948c1f7163da5cd679398f0c72567f7fe156f23d01d3fff93b70aa7989d7fe4e62e084fc317698671bba8421018f308a8045a169c0284c8402a8104cfd1a45fcaf6fb8efb17b8efb575146883c90842031ce73bbb99c68e57e3fd8f750ab2db949a4028fd3b15cccbdb66941549ab7c9101d889ff273d4d766343877713f0c5d45f71df9a604c4f48421084063f63a3b09aa348c5acbe735cd4fe649235fd5ddbb267c6317ff276efe69f12b88fffffcb6ce92b4700990842031ce7399cccce65979967ff5e22d160ccb6a4dff3347ab9df80335246bf8e0fbcf16b8b6c545f93e18ba8ffffffc9f34f8a48d22925f71df6a4210842031ce739dbac2433961e6c566e1348a98fce7287a895b55cb73a9089324c7c68dc1894d0632a7f0b91c12c975974d3154d18144f397fffffd7fffffe94d06349aba32d508421080c6730691b62579da198b3dadec69f209cd47ec2530cb075b362fc66713502f738d9404d22a6ab8776ae,
  0x136db68665f90f9db78f19592307771e5e08dbeecaf590aa50fd98b17a1d43ad0b6632fb9f0c3e6483f6effbeca7f6e8a1197905a20f678f47b533e318938fe3a84b361adfebb0c24210841ce739cae7efe3a96642a71fc8f3fc4e479fc22b99996781b7a4d3c6732b2933e344be427895d251d9a4dd1563df0343aec550a13dc739080000c48d3ff0c3b95f861da231ee04ea8421084210841db2309b32e6a7f3240ff9850d374a9a89c461371440ff9a488a0730a3a08eae17b26682c5f3a9facadefe92fb2faba33d4cdebec306b7c94a7cf57f92294a32fb2e9ef404b6dd48f6a0fac37c413d0bfaf17af77451f4ad2ed40f6ae5799976c7734c937b62aea1ecbec7b90c5b36c75fdd0ce361619c6eec47dd15a7ca5335cc2299d4addabdec30eb77761965498bf0b66266114faa9348050ec5a3f93b7cf3fe4e6efdc77e690aabe605ddfd03432cb07004ffc9dbbffffff28389a115d2bd7d7d7d7f63a3b0d5c3b5d9d92942eecd9b8650a73f3c482681736afdb9b7735bc415a431ea3f63e8aed51a462d523192d65f39ad6680cb4f90645fddae3a47d65ba0513ce53dd3b2d5c3bb54ad5ef1775d9a0f7aed6e890210840636ceb332fb3332e6b3c9ccc22a010c7ebf5fae942e315d7,
  0x7fd005b596314c57c76f4f4869faafc4e792e05f8a06a7c6de3dcd57534b40f869771aa5d3971d123d0d9f273585a0359c90727cd5b75d920df68bf054255164f03c60cdb5eb1b92cf3da9a1f3bae3bf6badadf55fe7e452a167f3ffbd4a65cfd19b6e7ece6a301eea2336dcfc8275d03242a3e787f336277098e94bb0af15e6d4d5714b7b2f5f28ccdc5f31999bf48472a8cf80d86205e738a5d299b1d6df2877bc8cdcf3a3ce8c3f3487e8d9e18757e76232ca2e6f4e22c3b777377aca5515b09ba0cca5dde927af2fc30ea512fefb919cfcc22a293f71355658379a778ea59923022fa7115d27791778d7de2bbb2bd62cb21ade0e57acb12305cd7badeef9ac16ef9ad96e53de17f38de68369f02aabeb84e33620a3b352d2ed59d3d776b7e187c08ff0c3eb442d46b50842107b7156f2588fd7956d9692465169c961cb5c69b9745e1898841964d35f9a6cfa542bf0a8421083b4b4224adc8a75c09c82d167bc6d87d4453b385e668fbbe69f1cae69f1fae69f1cbe69f1fa4210805ce7f117c8657fd72f37aaacf8e9c71a5be6c6c52fbc19af9899e7afa5718a184ef4702526f74d92bf97618a223cdd5fe5bbd28db9d8f3ea668cdb8b251126d450e9167f924f3d7bc7fc9273098e1a4d0bd11f2ee1606c1f305139711b7dafd2722c1dac05ca5f3d6b2c0a7026636f9f5b21adcabb7c569023,
  0x21eb1a44dfd66a05176ef99fd86812db2b76b166114fe86399f9a7a6dddf97182bf862e9bfebb0baf9a7c4a8ef70150842031ccbb80bebebfdd5f5e6f9a7c52839ce76a8d9ed6bd457d1d246bf8fd27942d61960eb7c3957179572de29dcf64c5e9a8ab5f2e3425f2e3414b7fffffdfcd3e250522d13296d0e74a09908420375e9050fd370ceabc274bf8d9b9f9f050db9f9f5f3e830fdc2d53817a4ebd411926202b62502f050db4f4f0f6f9b7f32d36629e6d92c1760880a70135be7d9145dc31c8d24b8f8da3d8f488497149c7c63664aab72ff28a723a04d23d340f60cd0aa8f4f8f613947a2da3ce3f473594385437ecb7f7d9ff05b1ac1b4b3864de2a6d66ee6faab3a116b72881cb2487b4d311494883ab75101fa9caffe02a327409242c124050dfb77b8b596acd21f527778849fd81125145f51cae590ca1df42ee71b2894a504d943bdf530adcc5db3348ac5bcb49f09cd23e8b67861c4973325558debff2bd92a7b642dde93ca2a7bbca10e85c78ab60b196d1f2348134e836e17fdffa76e1b7052010ba3779f734f901603d885696cf96b7ecd1ae9549c913c62ddfd1e0ff81db36439cb140f39cb07003fb2b98a4f557a78b80a91658b0bb66d1469,
  0x86384b3f50516814fe7ca360fe861da7e94ea9ff6298d7facdbebfd883d4a200d8aa14af0e9c5debd8b157f59b35395abdbafd67cd326255d52b77155308a74466908b94cea18efb2b96232f5be01f82c78c1484277a7c9db1dff5d84d20efd98d7dbdbdb650b9c5a0e047dbf9a7c1a5d8b4477b8628421018efe6120681a78142d4976fc9d51d7f41ce7396dc1c69a7ede9a6bc7b6eabc92e1cab62a6831954d064687ff275465febb09265037f5d861374021084063af9969ef82392db727e3dc9dc0af41ce7399c1badd584eab96e77e9a6c16b878d3229a724577611e9f4d4583ffc9dbbf971a3247032287e69f1cffffffe90842031308aad71b7eeb1cd55466dd27adad375f89a8f8639cf8a958a9cf96134a2fbc19b61edc3a4321f0c7fbaab81190742c74eeef06bf16508b4fdda18b52c01269da3c5218f142cdf613ce60c3bea416e50b6f6f7523c99d36eed4a624aae36e69cfa5997d8bf21f8aba8728b28823165102431dfed4251b7fe4191892e3fe56e9d7788b1729926242c50caddac16f0c73290cb2d6eee210478a1c814c922a2fd79b2031216297fe2e5328863f548806f599bd4f72fc5cb6cd214b5eaf4ab61ab7c9febd6007f5ed115b62b4a079354c6a664297804508b9b2fd6e75a,
  0xec9d3b53027b0487e7e7e1206610b1e6a203dd507eb874e249a9b89a4049d27fb3f0fa7ba23ecb2bfd669f54a0eac5f12b1ec376bf9c87d12a3037d8a32c1bfbfec9407a4ab29f7c11c96f2a5f23effddd960dff481c150fcd4228aff01ec7b6047617cd06c509230a8eec8e1f2a937d30801cc6c75084c329ea10b1837ed7f2f96318cd6ea00c415c637ad1caf9e1e215e9efbba3ff9f5b28a024dcb97e1ec1e142113fd75e253a90df7fd761340a1df641e61fcb1750dd7e6c2768ab3ba38413037d6173e60d0645b82de658d30f272b9b677f3ea49168e69d0fffb14b0bfb10dee1b15429444ec5508d4c363533f9ca467f76fcd2711010a1356a193d9e59e00aceb998be714b037d89606fabab1a2407d9f0a477d5925509caedf396b250316a48b24c6d9d19013ad5ce83bb1c1532261a231c5e3af349c81e5fbd818e436cdde56eef99e55b92c51e5264b9af3f2659bb7e318c638b35c6288d3dc86363b342583089509e0f18776a014154bebbadb76a0520d1df44be149fdc2c183c3cb256e071ed7e93916057f6d82aff18f4f2ad324cb772ed2662d64710cc57ea6da95ae9e88a3da85e50535bb7fffc90bfb14bcf6f9bfebad369f86240445806881dd94998b65696bd69331713bfbb1caea064d75082997e15c5da14f02722d5fd490422187ff43088861c7d40f2a936d2c725dd39549aca2e99eed12d0e91f500373777c9fc91c1cd3e404658e5509f31b1d52ef2f8ffe4a4c1997dc3a2722e5f5dc48fdc628653febd5d68d435087373f33d99c313dd4a842263377051b5e8b06bcd43f69b3e2ba045266ba7a0e9e145fff3ec2524b3ff246edbc25d6fe0ceaaf9d3d2503e86535f0bebb1cf4bfd79045683f746adac6a658380162f99327fa4f1a9c10e4b770088091a96325785dc782e429f068c9d103fb5d66ed1fcaf954c570d3c174269922272a39cdfd41452effe586dfc35fe57e65c429748075e5bf5d89a502dabf55e11474f5d23f2194f02af9ac32d933171a93316c293316ba1000e6f381901bc6ace9886fcd1d35c26fdd0c48bc485bbffffc15807ef9cb4150b6c49a6ff16a7856313a5ffec02cd7184bbd751529d5e150f55e151a40ac6fdec17721b66c9bc6aa290603bbe6ab5214f78403007a85cd7b5d1dc18a2145e5e5b77be03209faec2c4144f629fd7613507c183b400ac878edc0513d85dc01c041e7dbab6e2a7ffddc6389ecb6cc94eb0667dc55c4c57e76282ca2e6e4e1e6e1fb416fcecedaba6bcd15d3928ee4a1e98ec08872ba85990c52326ebb3189a1ec2427afe9ba565fd803e2c4d1004bd74fcb8e2d4ea9e72fffffe97ec3e425294b6da71b7b5c88246a61a25d95bb8aa58cc620407ee26fa6d98e1eee1fe3d88523b77faec949072f2d0bcbc8206d6bb01b009c8421083868f1393ea1a1f9bfe4e6b098b20e739de79b7157064a24f95087a5db2af80281be92d45b0ae80765b7d3756f75354bac262cde41535a47799727592384d3a084210841c7c7c7d78f4a49dfe3093cc61d0fcd3a5ea0e3ff0c600a5a839408c26e29ccd1f77cd3e3e50dfc65ac735551bb665a787b40c90cbf9dfdb7feead3e2e43ca9b32cfc7da4235f4e607a50ba13b8fcde7cebce5e5cf879cc3dfeac2f5cdda90bca451a653c21da8e1f7262474fcdf98a9d4a52ca3151a73e964984d12b3487e8cd301c9b3c30eb4e253b5f9d88ca5da311651737ab0cd8d4f89eba64731f94d7ae2fcd8ca93e5c7848da1234bf978de0dd6405053dba0c68bcefedce7de6b0c64a58dbc3037d8d4e86a32c1bfd2f9e24e8d39063e66badcdfa1892549749ef496547ee26b2ba1dbe729f40250f61253fe014ae9b2431c828c36721148a99063e7c814edb9bc1c77c0d24abc2afaaf6eb194ab20c9ce027b77d5516c558b308a745ddf33a2c14e67ee26ab735e6947c59a8b5204126ba4ef2267c3fe93fe01510bd731305e1cab8bc22c290fc1da65e441980a7772a938179549c0baeef3b28ebc2a629bcadda9509e662f998afdc4e15960dfc9c7db1fe534375ae2dffffff41964c9790842107ed572de4bb6e5017b80000148dfb90ffc6782e3cd7ee5bb5e8b563e3ceed7580b1f1f1fdc9744294432e628b8f333dba936567a423646ed3bce9df44dd049e9e9fdd9ae6a382c341fea51fe93cab1085e3a0ae6ee7db763f5052eed0f614d3ff9a7ca6bed117e6e2b848d2fb94ba2152f86bffa1b034fa4d013ad1149293de7cff5d8628be867f12a3f214f774f8b11258be6609fe93a7b474e213bb805a56ed628f6f89c9547eeea5dd0b6f23c909c1d7e0b3b68984cfc854e9c798ba15054e6bb29e5fc30ecd6085b1ffffffa018b7ba862432b735e735308a7f4fe429f04bf71381658379a386cd51b3da1ed27720c69d5cd90739ce7fd7b3693b9f0769fb872ad8f7e5c79093db6e6eb50634bea0c69750000312fb8e7497186592f9ff5d86110b4fa121084210fe921999b6a24eea2c1330f0c76d68f877d482f20bec2fd80573dc6665cd864b53332f0c7fbaab8138f7135afb3fe050b52e18e27aa673edc232b315780e69926f6c55d43d97d8f7218ffb346ba36f7f7feee95abd0a2a4ad60956eb756133f0d0b40c7110c4411044eee7f984540272b863fe194ec9fa82c255bc31c50c8d2041f9acae974279cc12622f626c558617f59a599fd03623ff59a6d95abdba95bb53a95bb53295bb57a7308a7e431ddcf64c7f5ed115aa348c5aa46325b6e4fc7bbbfd66d262e533a9cafd76520a,
  0xf6c510abfee76091c3ee4c4b36b1e,
  0x3d38d83af2a929152720796436b251e0ccfdef730cafaedddd214f0b5e55a29a30285ba75cc606fa5465e606faf5ef730e8f8edddcc4f750a1289bbbb17ccb0b0da5f08b60023dee6453f3ff0227c973ce63217773ecfd98b6b7c4d8d21857880bdbdaac1088739957dd3bb2fe1773bb3039643e8bd67cd32dea02feadeda7ec2c06dce26f3e4bb42d2ba349318333d13fbc16042197e510cf14a943654ae7d1daf353d3c3b8edac85b6266acae050b2a19881564d1012b67de0ce2721690d8b630de3a8e1f725f16ca4c485cc91ecd6373757a72ee443a1c370453cea1565a72cf043688102fac06c12dde55a292c1a78ed90fa3145648824983d8095417683799d29b480b891eee5dbc81d517af9527edf2a4d95f2a501b1a42b22b820b02ebb78e33a09d93c62bba94252ab9dd98e2e5837f520cc5d0450176eadb8a8f1da3f8c21833cf33732542d26dd71f6f1e7c19880a5dfe206355d3967aa3b689d9532da436c5f3313f0c600becf75abbb77ddef7ca9414f1125ba0ba309b950ff75284a2903c01e0110493cac8a3524ef63d8f11e0cf43c1a296c1e364ff0cd3f2a3ffc2601308683d825e504864d17ce9f19e7b041225b1b7cbbcfa8bf343b8d14988bee891f6acb92665a48f2c1c00bce8bc9b60f1ab5d1e17524491d9f09f67c642f8b0cc21badf2b581a721f44e9eea86b46ea4376db17f7f743d56affd9f87d3ddd87feec758d86ed79ac87d1322b2441a65837f4c0df60bb9ec98fbe08e4b7953256f113128ea0bba941d6ebbbb1d9a7b2c1be8b2c1bfe8caf78532c1bf2d51a462d523193f823f9bdb7280b7cd0777877276ca25239944a447244a478a8bbdd50ecf9549aab21f460e5837f905feeaae05a9b89a5c4d6bef7b95913cf7f0c7121d2fff73b354a0eac5b855604cb3244ecb308a806d87970f5052eeba2ab84e12e361a1dc73b5d1e1662859bea858b1cd21266eabffbecf85225e50537c0a16a6919e50d893c1953d1cf33049f64330858d8dbe31,
  0xf6745114500441a452b81973aca2fed4945fdd55f30f5cb4e32b969d17c5f63c7c5dd194fcbf2fcbf2efb32fcb97d97d9965e597879db4f95a1290f0776f7e02997f96c61d0f06f97be71f6782346cf047ebf3b1197e7812275900e11024d94b260827d565e234f28bba241dd0be2b6657c4b32b5cc22a2db499b92ba26872bb2ecbb2ecbb2e7e5f97e5f97e5ce570f7a38129fa3813d65d9765d97e5f97e5ce7cc0cb97512142d7ebe5cd57df8bd12da0fd12daa97bd1317efd13188da2a245e89092baa50d576529308a811aaec797b6d17a72a029d211b2387c5aaa2613a425535973ae8f213c7a78721a539fb41ee2d3f9532ed25aafae79017b5f9017c9153fa8f8855c5ca64d8b94cf3308e5e4443b413a468aecbbec1a1c766d8707950a20ae3e97ce57c62dc96932ecbc5436c552fa1853ae6648bbe4043b4d19369a68ca309706583a93c80876a037812faea726b7cb6f9af0a9826a070bbd8e890b1aaea91f163029a4235f5f16abe9a4254e4ee9a6bc2e9a7b3ad930772c3d99748acd12e313f0c3eb45fe18bb4908421078f296873a1baef11bea165eb61b7bdfad01b52438a8f25f34da05f34f8f5084210739ce72c7fb65f3cfc3ff16f4d21e03f397df6cbb2e6fda48c8cd0f00f071aa5f75354be93f193eba58000fa50001ef29821e945fddbdf7b28421084210841ce7837abe272524f1505d2e5e2259acb8cee2e93cc65a4effc82adeb0f20ab5242108920395dfdfd78b87830cfe4e3130adcc5767efb65a4f9a9bcbb57b53764aab72737392173785c4437549466236f348fa4e691f751d3a880fd4f82c572cef796a845b0fda7576ffcb10be58e9d2cf32d36ba6dfb40494bb4048a99969b31b76fcdfa8ea6595262890aacae9cbb9169cbb7d658347a58d30a23a303fbffba1de1853fe57b8b9657acb123056ddf355addf33fb735ee16b3fbc56ca9f9f9ec831e314227e18ad8bf6216a35a4210841dddce634f43d1dcd37ababbe032cb06aca8577e5084210739fddce69472b9def2d7cb872ad8b0fdc7d006b1314fb97eefa8d372febe18b94be18b4c4c85a11abc25d689084210839ce5fd58591268431611d260779ac319010699d42ee632012112175f6b0ff590fd3da935d9302f5d930c90b4fa17027dd942108420fef15b225e5e136c345c00000b4367022f69216a30a8421083fbc75b8bfdbe37f125640c63dbe69efe2e69f013e69f1f2216a3624210805ce0d236c4ae5b548c64b546918bdc7d30b6dc9f8bf5de10f617d86323ad863212241340ba653332ff666654ef5f21c88692226d3d08edbb2957486bccace30e99ac735551af9a7fd278d48c9224fcfcfcfc081df537c6ee6de67ff49d3dade356747a0feaa37f474ddcf773d1b66c9dcea8262497c1a6ad14f76801597bdcc8a7fc7e7fdddd7b75ebd2c518f2a8264aaef5b4d9b15de49ea82fffd77bdfe5f997eaf773d61034e54d3f939c3fed738803395356f417f4f7ddd0507f9a558850328228133333c1987c7c7888e65f883943b71466667833edb66f5acaf73dcd509764cccf0663f9b188ca79a5a20bbd2416f4e920baa333c198e8770b3be915faaaf9b44124464d04f80232c1c035b0503850b0085019223f9e9c1cf967dfea973eff5e83cc0a092ba2095f49835c89a9a6705960e0a5d102c0b960e00735f288f3811ba0bb3dd60bf968e69de6c6f15536863e13686491064e6d532db3c9fc467308a805ef352cdbdaac1f0285a9ee,
  0x81544f122ed51157bfeb34aa0289e73308a7f418e5f716b977fd7aaf50bff406541a00e3e5019cfcfe6faa7d5d6bb9ad51e2e56b05e83680c5d4af47f0e938dec7844d6ad0a0d3687568526ffb33b69de04b15c9ede24c00b7e9c83cff40a26c0f3585d3ebbde066f585d48a2ee55288ae552893feb36bae55191a45ce57efc8233106583ad37ee615b989a947e573487e4d9e08f5a50b6fd1307137d092c03c09403555280820c7b7971f1e4a6a47494dc4ab8699cca3e3c330858f637c92a941d6e971f1f90f99850702ca41d1f5d9404ecf75831ee00f0c37bcdba4ee8d254e979d054a128a6941d58fd3293ab0d9e1eb037682b17c4dee2f993538837962713f7022f855ebe295d538fd7a80bb8b6b78496d6f35e19609da770628853e8f970e3abc345baefe6676d2de66ef3998641d8efa25f0a9908fbc6e8f02500af14a01cc25a1c88fb376942c1dafc2fbdafd2727e2b97f6e8236a7cef4702521f7cb7f61791fa2170c53592d30d8d4a61a2317cd84d9932f7daed11cf98e1be0ac51aa226d4d39678275f2fa8bf3cd7d052a933161a90a7803d25a9a864cc59cc853db135e691c88b50272f9392b1fa0252293652d3abfaec2145b3f5d470bf5d84ea108420e7395cedb3c5b27fa4e9edc539b294af465838b7faea3d45b8b4158b8b3d7aa108421074f9968da3e3e5809802a3dea8547ec19f9f4b4861a1912ecad892d19cea5a43153febd5d68c5bc4140c41a18945aa3049802a4566a05adbe9c87243407ad41faa9141faabd433f83d8680f6a7aebeaaccb1edd8e71e3a455b0d32d556f30a455ae19602600f7a498ad0000f790807a9a3f77afa9364b50cfe0461a03c49fbc3ebd5cc9a73e965b3ef0678981beefb77c6143407855707ee8d5110350f52783144c9e928d05da00565c09f767b303225ee3bb17ee3bb67b906a97d25281b2de9d44c1e7ed0a2e7ed07abebf58a82a2fafb6b67cb85dc8f057d7e58d4a9cb18a6367822a6cd5344d9aa6b5cb08ef3960e004201d8284dc3f119cab7a36f7aa568168168168168108422b80cfb6f6ffe9192d904d44adac91edd055b092b6fe024a032fcda2d4b9b459e4aeedeaadbecc168f2aa5690dbc9e90dbddae4839cfc8695cbbefd52d5f6dcd51d55cd4fe64b2931db68b1ba9960e00bbe5b5654780fa078c376786126cf0c3aafd97d16936fb8b211212c64d5763cd294a79f90dcad26e8ac7db645cde3c0fe93ddf862e7bea63f0c5da4842108e70fc7e577000002de32c3af3f34f8f242108476df6df7d97db61ed042877b65971aa74d39715387f976df2d28c5fb8aa299b71fda5a9f27fda6279a391479612419d59776ec3f48619162fe4cc908780917b38b998324969067574b8f160d912d215c8eed76782f1d5c929da4a2d68e200601e6928ee516cd26141fb8ad7b8b9ad3e257dd9f9acf69307eea249841605f169e09e7e7fcd51da5f8080a589b1c2f75fdcd6bc80b6c96ce2317c80b76baeaafaa242b8ec485715ebcd2397ee45f2f8b4f14776bac0574d35e1e3bfebad058a37b8eedd3fc3168d4210841fea166e5f160ccaee70e16c17271ecfd079d2e13dc7782b67b6e0bcd3e3ea108420e739cf5e77e76de2c19f4cb0ae9476ff723ae5c46c024c7db371924f2dbb02d95342b81960e52e354ddda0514524672ae4999961da558c169a477b7ba7b8eef10403b114210842108421b65f97eda07d5296d0427c5a07d3c97308a8b6611500cc23979,
  0x879db165cf4cff3824a21c08a0f3e614722d528e41cc6610d2e9e73bfeb036e114483222c2567f8351caf349d4c4e5da18b514a8264b9483a5c0aef5547212831239ad66afc06c5ca49d741fba854c20b02e9cbb914c2267a7efb2fe53d38ca42201354526808f430e9748ff211aa6eedf495035028a292cfc82ca6587697d9f0a45634c3eb7ceff7022d77d7ab545103b197c2be0c5d9c84354f4752bf8f43ea91e85e62e91f082354beebe9290f26a97d25d2521940007bcb4e5dbea60991134e59e09cafd4db52ad9efe91a60a8ccd4f473cb2b9e5d984503bd3cc5e2cb72d2acb06fe4b1a2364d4e2efa3f964680adf1b0acfb134d1d9df68e889ddd6d4f505ffffffafc1a34d5b92c794adda697746dba1399960d228fe307f02c47732addbd74bc77b611d12f83e362b13fdc98c7d39a5d84badaa044db92e3125426114fedeb19592111caf43d852472e7f95b7fa9dbca883d95d00aa2e4b6ea2e4b6aaa414a01964be5960dfa8e570c750b4a183274d2348105faedb5a0cb07022b9bbf340077f33fdb62e154aa2dd76ca2e532a8000016c3409bd45ca6750639ce7ec2db2539a48d7f18505033f249cc3e5995c3df71df62f71df93f9a7c724268262421080c7eda11db85db7c516c4ca01669134a8c119ca635c25a9e9e1d36cc0df60b2c1c1487a20729aa5d3973f209df560d306050c147cc94a1a3d1fd7ab55c5e50b65fd49a65ccd2784e91ff4a2fcbdaa9d4505279bf863d306b7957ac5b802d785995d0069ea5eda6bfaf5c2ba5419509f757cee6af17a56af8297d84e9662ea2027ae8f10bfebd7327c35ffde9506492e525222eeeeadba60d71eb2c1c00b17ccc1732ba03d1fbe52d8af92ffaf55eafdbdd3013ad0f18f43ed5f48f8f179bf5fbd306b845c7edc97595d01c9faa44037accdea78472138bd6ffb0ff45e18c395b727b6adeef85e8511e85ebbf0bd0fa8bbc2f4a2bffe104bfff0877fff0815173d4c570d3ff600e2b6fec52f2fffffe51f7c00000a5c5f4addac54c22a011f58d120a056388b3905e8ae6493d91df43eeafbcaa4e050936ec2b4099b95cc4656ed36efb2c1bd118142ad1db95f3f5aeca796d8ec808efd803bbde5635a2eef34bb1d4fe7791657bc35eef9ad94c229d162f998a12c65648f4739faa349c73214a68e7f20faf12f801affa8a9e69f1caf2ad1617956898a108420eefb74aacc949b36c76b94ff7270ea5e50c17013baccae7b65777e69b40bfd68c17a2e4b7ec5c96d945c97017ee26b265837fa38796d5220435b75f89a9febd5d4556efeea9990a5fec01f12f8007ab08144f39,
  0x3f9a8f6248aebc26c11b19020006c482f9a7c4a421080c72ba810bd2459a6,
  0x31a307b2b34e5e8e9dfd0c406935036d2694652dcd1eed53117e8f72b988cc226b932c1a197fb72585a3f6dc9f8884285fe988ede11867fd0c407b9f2f09a7a2ee186ba6114fab7bfbf71385f9638639b6c30927ccfa60c69707ba958996ba2e533aacc1a734c229fd063c6773da61a344cff6627caafb811b32908421073c68c78c78c78c5b03b872ad8b880368f8120589c3b8c67c3b8c66355eaf57abd5eae84210841e33666094c09aee6cc505d068278c4292108420f183f3793b7908fe05909fc0cd9bdbb78280b3e85082c50a108402e788be482ebf812808cbb78f9ee2b37c0cbb774197db302d83b6422f6f467b137b79c15ac4c2251e89337df18a35653807d377b8a6b6f8c5f6e0cf65f5f39500641bf2b8dba9f85d108a8329de52e571ee5c1bedd1db8e375c5574f5b0f42df63a8994f17512f61ed329e9cb164cc44a22602f68932acc2286d7567ee26b2cb06f44f18ba168c59ff6ac260e04a02a010eb798f931379a649d32e51a2dc5c957945c97057595538bf7137d7589f829d24e3dbbbff93857ffffcd5073c639e31df095e8bff8451475d1740d6b7d8e9212c4b00595e2d2d071f2eaee2307861f34d6f484210841e33bc10c6e1725c7a906037a51af921f93aaa98d4e2330d1346611502949e4e41da2e0e81df9d1e31b7d3b000015d0fb27a25d366dde4b67b674a108420e73c68d18f18f18e73c68d183356e49dd34f9e5d3bbe6432c97cba6e5f0fa6e5f0c600235a27c465ff389a48e5c3e0c958912b27122566c6abd5eaf57abd5eaf57abd5d0842108421083c7c7c7be51160b71f56553f6aca9a29504c58c4139845403db97f23de8cda3de8cf5a18e621893ef1d5b02d87c8c35ef998032f99742b16e78a516126a62e13a8d282721edcb6e59845033be18f1a3063f70b98be7bedff95f0613cf3cb6e082ebba334c89729457cc8ae98b75462001f1ba98d0daac0cec0b4a0a3662e52788e611422cc229d10c76a8d2316aa83516a95f996b4aa4170f8af97f93b10a7ba73d4f7366b6e9014d22a9834afb0865fd21421080c7006c483d3cad3d6795a78c630cb0702e009112,
  0x1ff59aadee72223a34f1d287affd286fcd40c7afb750d4418fdc2e616d1ff8dcf0192e8e5b09e7304b6245cffacce882991f11351a7bcfc18955c66e18928134adda9195bb27295bb53267700c7f7df9bd1ec18f5ff568cca215840f7fa187ec3bebfdfeaff259298fdbcd7d02c2eebc81efb3fa1336bd75a56ed62caddac18b94ca218f521a00679e8a8b74c2e0f7b9ca4a8040a279ec962b2971b068a9424d165081582c5e12a4d34f18b71a5ce4bb2663444c40c736ea31110a9587f68319cce666665c3f4e41af83d26589edd21f7aa420e45ffa9362986e8e3dc5ce5727e9cce5cfff82931650fa7b16ef65cfc5bda98453ea77c5cdd6552fa98453aaf5326658b94c9a98453f21831dbfddf37102fcb99330d1cbda915d6d4ab96f15fd0342a3fdc0827fe4eddfcd3e25421080d6644165bacbfc6e2989ec2165c17bd5aa987ad55b2a0ca871d779cd79a087dc070e87af0e3714d216f414877053be9fb59e3d6fdd74a6f3bc04be8b4187b03ef2860a1f705c386e0646d044fe7fec9a6bb5ce5e50534bca862e461f3135487fe24b8cc2394167192f95c81e92fae104ca2a865e6d546b2ed2105945522b28b9bd3b5dae7750cbc856f1a67ca4ea24613366c4c21a853ce75113181ec76db93f1e6a81dfa92085fd0a4c7bbbbba6114e4b2c1bd170832c0c852fe697fc4c394a7be6bda2c338d6d0890b5b6e3d97c6f2afc3d7869b8a68fa726589d6e61c3a2398cbe89cdee765e8930b9acef0a702759e002e593eed76898195f6d5652d37f0f7af9de17c427e143d6add4bc8021cac02720a57ce835c72fd90cc2e13b01a6bde1c4fb8ccbff2f0490f5e256e29a28848ed120baf010d5bdc4b13aab58fe67dacf2227f14403489f9c6e3bc014ebff4b34fff59b8a6c344c741a67d227eae3df307a5ae00018af99732be6597ea665c1b732c1c00bbb254efb5509087b78d5a14425ebfc120943bcdac7c6222d14b763fb0978fc3b80a6c2abb2c1be88742be8601942dd59c8371201c78c621ddc60701d4cb06e8981c0796a99945b8b5c527954fc7a720c9f9043908fd35ff2b4666a5c038acaa7e415ecd0227f7f7d9fce6001754c00aa6f794048096cca29aa8559766819fc177a2feeb7b088add705bdbae2a6a78139bc0195b05378cd8e9ed5874ba6bb5ce5e504a4bca8509b2cb652fc0e9e346bda3e4c8787499100613f7f2678915054691b2caff418bd98472f2b23145cbd003626dce66d139e7ecf59da63d5887d2cb10fa5162213a2c442724f02cd76b9db32ccbe45499997b931954b6fbfff5602d0852d52faa34662cdf2efcea24654adcd014adcb794d9c645cdfa8fb315e3c4e84c32c1bfd1fdf7fe55aa348c5dc4ac77b78661ff42941e773d93184f5be3ddc6ab99557b1aae6597756d308a73525a6114fe96cb031558be73c8ed7ef62c463332a67866dc27c97cc7379de7f599a94d9d9c998b18db308a8046462f9c9276dacbe304d7ecbebb4d05239cffacbe304d76b96d997b1613a1c84cce2072f594b72a4f093ec0437f0f79a3ad0f65740593fae408b93e56ed78bbb449635a2858f4d8bdf68dc98db15c98bf93b5c0007bcb92fb6ab8c0a26c2aae4c297fe4790a698ab890842107,
  0xbf71385441954239ffee4092a89c6ffd29dea9ebf2b57d76538be89cb42d1e55cac61b2800b647c38a428305755cb73d8aab0539f4bbafe62aeff6c55d439ef0c7edef47576ec098a768efe863c86e94142aff59fc925bd7e3ba4c818d3acba49f28ce19a795ee2f250f46f7cb8e14cc22a016e118bd97d8f7271578696992720cbec7bd0c76a8d231eaa83656b4aaf1eee2589de,
  0xf12c199dca8a5f23914e1dac7052a900d1a814bf4eed759326deafe56a7b01ded856e2f451fff29d47a157facfd0ebccf4a064e97f9450d772b71d2f2516d6b8960512c5955adf645979ed2ce414bec78d593e2593b354e134e21e14b0c9a64fa0aff4e94e5ec03391c42e611a89377ffe0a288e80d2317cc911e603538ba89cfb30eb7a6c16cbc216c76b8477f59ba918d905dff5a19117db2ddc5620f2d38cbd2e0c1e703f972babd3019000e666d8be6609a796ff461814099395634482f589f76b037f413f954a528ecd57c9d9ab01e4dd34aa7082ab484210839fb3f59795eba09ef647389c00e9b01b20795684e8439cfd087368ae69ee9a734f8291a38fa2346e167cd3e09484210841d8e1d76c69812ede344b97db30a5ebf141b4be35405d8e470b3018946a24d8fd47744d033331d85481830550ebefe4ff935e5c067beb9281a7a3c8b557e273c9702fc50353ba5110e9f7f5f93b6f7769de54fdb63e5c03ffc7e5fc33a45d6b1e9569d9ba9a2f29579fcadeda6f5cbbf6b67d1e43f2d21a68a5c1d07217a75fdfec145fda18d0d4a6486564cbed2d5d1762040bb4ef8a7f13bbb2a21ac998b1db0d81a9d9fe568404ff94ed3c9f04f817e0b42d2766faa7064e4cd88b0a57c9c57d3f3c4990c9e8e58b2af7b1b7696afe9ee0c29593f1a5b356d0365d4fa5f9d8a0a5da3196517372b0cd844ff1d4b33ffcaf83dcf319a9ae194f5db9f308a734120fdc4df5960dfa9d75addb34cd0c00691e217df89ff96225160fd41483d6ed99a7b10750c966486616c60972d3b69d94c229d573cd4ac2ee581bec4d908f6946cc9841615960dfca2c0ff9f999a75e6f9d39cbf26f5f58d882200e09407fe57ad3fad19ce3f502561e0705c3c0a9a7df972dbb49c47d62e4b6e960740e8a0f715bccd627e0a7cfee7113b35efffffe941ced51a2a239cff1686b3e69767a3ef9c55da1df3c0df52781b7d43469209ad2abc7e5c6ce6ca0a100d1ca521a386e508421083e8c0eb71d123dee41ce73b6f5bba9fe2d10c552072c829c1c4cad27c4ca9a4f037d69dd0d65ef9723e57971c15a780d529e9e19ccad27592395468810a10842107b0843ec121ebe02641d9537b0b2fb6cd5f51470b147dfd3f6c19e1def618cd5f090eeb58d9bef9c7e2500e874880880831c24d6e402e73d178122bfec5053dfd66077c254e287ff273ffcb1337218925fdc7fa22bf06255c19a7b476e2ed240e2199c4793ff71ee030b10843e5c70a4c3fa469bcbec7b9af8ab8982fcec515945cde9ee0cf9cae0cf86aba7a109de568405f219b82ffca779e855fe5b09047cc2d0f6382e1bca0da2376f0890a0d06ad9f318b2692a7d9d883323a9f62ae24cbee84ba4df9d88c9b28b9913f413e5aae10670d0bfebd3c42fbed43ff965ff431d984f3982c095ae4e54e67efb3d260bbd6c35062afaa6e493f9c796c83ff6a56ec9ca7709e2b037d8db49b9d26fdc4e14e22073afa7e1ff504b63b5ca752be2135ffab618bfd002b4880883bb94af886be1c2ac7d9db434db4507b0baf344d7af344c6550eb29ac4fc24ed8fdc21a9d4fa1ec24a7fc0295d43ffb1d7483546918e2e3695717c93d441954274cc875a187df8fd650ffed26896928f77cd56f450b8cb841c20fdc4d6612da9ce54531dfcbdc744d24766ac97ba78db468e3d29ff93b77f34d9a508421072fac773c522b31cb8f61d0f73faec3c90774eeee9f89c225efb9f2735841590739cf5f6755cb73b0ffe64440ff984ee44caa2df8995a2f88c3f09aa5d3db700853cf2e47a2f2b438bf939ac286c9faad01acf438acba51de6328f7022142108420f15b7564c3faf34065b25691932c3cbd8a00148e58eecd3d5a5d8b9a09a02205b40eaade65affb1191fe8edc5d740ebe48ea57c385d6a015a2cad032a57ca44440440db6fe7a4b25a7a79702fc50311cbf90c6054ffffc345785f75486b653d42d3665d2b1f655f7fbb4ef423fcc662cf73954a54a54a0fca54e758bb3b674b9fd666a4d3cb9b3cffd132020041960de69ccc347ab2b8e89a69c7b0d84dd3c6e2e4cfabfa7fb8ec50842107f8a06fd7c4e4f0bc40bf09572dd09c746484e3a22f2e1b11903533d9148421087b5d54137f332dfd360d1447f3c2aec1987e5b2b0b75207af29ca645be5dbc66b72aa3004444d9b5e8b67a423694743fd0e804b7f7fe53b2f5631a1aa62c506697359e4f45b5ff75094cdda779d3f512afeb41f3f4f7738465cefe59db29fb6bf4b29deada017e33d1e79fd0c404cbeea9f7222052611500bb5e8ba5a423656e314309fad191d7afad116d8ed869dedd5844eb8efdae7f430e9877d7fb86895964aee10c95dbf9eebcee00bd1725c04e2e4b82c1fab117ee26aa65837fa70f2dcec996a1013779418a8f5fe0ed3ead041a4de8933dbc330b72be6898144f3df03f031ee6943fdd76db14295bb583308a7f6dc9610c853e09,
  0x1e65740323eed3c9b3e9efbbaaae5fb730a14cdc4f51d5c19f09e9f880ea9beda7f13762fa04e17fbc3ce187782dc26c5b7067c3464ecb6deeb0892ef75846f2c347adecd90e7a8a07be45fb6beb488c0bda8ba9064c3338f7cd175cfa98fc296eba8ada7ebe6204812737f3f6877532c1b52f4768e5f4260f5fa65837d41483799cb77083b6420c78b13c0e1ef6691d7898861368690d787d81d3037de2606fb14983d6c9960dd187364e306f343536efeeea99ec8a016c87d18a5648834983d82e28bf06f33853e420c8ee2bebd9ee6f969b37ca93f6f9526cdf2a505b1a42b2a13ac773c417bb841826d70f6d6b8c6abddd960dfd72c1be8dc97202f0efa917be3077857ebcae3422fefefeffd4bb27ad51a46220fe0861b28009485a776f9921955012ad38aed462221691b4e9d6c65b4326517a04cdb0dbf2b835d036820d06f449b9fdaff64d9b609ebe7785f106bf4dd57b452ff9067b9144d5a9fb21987097242994f011ca88702ffee3cb9510e1782f607af54ce6a17c5d3eacb070036c1e4056c1dde53f9cd3e404de54ca5bab3907bbbaa4c230c23200586edac2606fb06c690c28cb06febb9ec98b60302573a4952f6df062dd8fec2743d644e00df0a0ddc7d3fa059af715242f60f423f75435b90fa3072c1bfe82e7ebf729ca6f6b976f1a32aa30043db0289e7ac5d4c85ee7b0128947a34d908be843f29ea16af721ce97da5aba3308a8066b3c9e9a796c8570b55a477fca769e,
  0x198453f21569dc278ac0df634359fced6566aae72fc9bd6a0f3bd69258277b78e1db3018946a24d8fd4775432eccb801af1cbb9ffa315a283dd62e4b82bf713556f3b6dc9f8f50f61293bdfdb26bf44b80f639063e8eabc2bc4cc229f56f7f7ee270a65837fa7a6857ba18f23487e4fd414527c16f293f93fe6bf57f72f774fe84cd45ca64998453a32b76b166114fe869005012ca47b1613a12fa4882fd24b8b2f69cf7bbc2fa5fd3ef44b75a95524f33fa5014e8476dd6f9584343cbf2f8d4a5c42ea51a093166f3c634a4c945f84ab13af7b98853fb97e5a0830f404a881ca9ab237af4b0463caa2e081a2480bdd1f845786947aee8e5521efe9029e731bbf39534eb4e6377f72a6adc82f2009f7615c882cc9f047f3a5e50c1637dc00ff492d6df109759f332eeb4880aedd44ecd22a42b910d1527fc971e464a3aae9738b15ae0e78afe66bfde83d725eaba95bdeada015bdde95d45cd3e407ccd45c7b9610c12eff19996cd44ecaa3e3ff02395bd6e713a3fdd2f8d6178245f5f776f5117b0428b747e947bbbf4b615bbc3007b8c955c8c07fb5125a318a64aaee7a8957f5a9ec077cfc8275ddcc417bedf1348a3380aaa677556a35d3cf45d153d63b9e2beb592074880880cb7eb1e392dca32dc4bcb4e0ecfa68e54c3ff9396a2ea41ebe32cca6abbf0f4ccbe1ffcc8c4081497319f8d6d70f6d6e3a01112f6c6532432aa66667308a804dbb89ea92b833e129f6480ae734299dae38f72a30babc2fbaa79899ad8b709b16b814db6e53d42d654435572207a2355733fad34d783c6486607eef1024f554dc961a4dee583801fc79c01,
  0x53e1d627c2a77ce1b9950f61491ff05a1867e933ff6f455e5d9a4e23eb1725ac62e4b6ac5c97017883f71351658379277ce13dd063c8d20413dba4ae9ecf9c67f05c0756e1f99664b31a07d66af408c5ca6554eb405d868137a7f806216af68476e1bf881029a42d2a50107298d70faf79289796e58e5cca334e62041849f1f37e614299bfd0c325ed6e7142faf7a15db4fdd587a882ca9406def9683bdb64f38a47119dbcff1020cd5ced629258933b6beb68897fa5646ba3c2e9ac1c325c6f18005a163ecd61ca7a843d2b380d7ba1d6106f00702d83c6ae055a1173e0086dc52f85842cb83eac71cadd57b36541950bfa1876bff2c44bb1086edb26a4deeb5e101bf7e4b73d6c1e404f1b36f57f2bf9cc6c750b1db590e544069b04f293d2fb6ce72f7c3cb312d62d9e187136517322ca2deb47b4237516a04dd04f7b2590e5f28d84a024debffdd3ef4bb78d1e7df6ede7fee9d4add9393037d61bd6e7fe6e162f993273505f70a1f6c76ba4f6207128d449b1fa8d88f9ff96275432ee29af368079f7c715be8a0f5d2539ffa266813274b2c1bd13b6eede9f2e9837135b5521ce9fe807ba4bca0a6aaa7505ffe0afd160e751a8dda07b5fa4e42c0afedb055fe31e8ff9c27b268114893d0ff43a0126001734fd0b24349a7b865f5ea2cea33d9933170b2662d865f5dc4a4cc5c4b6c7adb3e6375a3df478d0f032e51f5a2537bba40f7a2a56ed60ba49dc2e6adeb1a2415bcf025080c39a6ff1ba783c2c2a7d3b9bc514167f4946caddabd95bb533214f83442317ccc53b6f5bbacf9def81825febd925df93bbd3609e73662c41c9ecae584ee497d8f7272fb1e462ae2629f9d8a2b28b9bd1eba7a109df05a125fe863ba7ea0a41fcb8f0974279cc19fce3ca,
  0x276ce76face35273d4ee264533e1f8feab76ec227f318752f3188da19cca723395de5084210839ce7ee574216deafb91cb0fca778b4c053f912ebef899156d28781fd25e630e94f2e47ca354a7a46c3e6e8e2b2bd1ede4fa84210841ce12752c4e76c03d4d3bc5a6049dc385b15cf2e47d2d982a5a346e21468dc168ce593119cab8284210841f1e1cbbe04478fff2f784da45fb4bfcb696aeab696aecc593809011a19b6d4e027cab962f55faf0b830da091f0c9116023f28abdac7052af18e945812d19a2a5a42bd1fbdbfbee11d60bcd1b7ede1be552b128bb6e4a8f6242adcc1fba61e90954d7c5a7327ea256296822ee1f76fce14cfab63dfa39a2f862bba839ce76fb4d65f47046023488b9742bd7a734deb32fbfb5ca781fd45f500b32f34e9baf31aa3a9ba68a537456ebc82a72871527ea10842107104a0c2db5a7850c0a42c565c412074f447bc9906cd1211fd7b0d3d440007bcbf722d127e78f43de8099b97c4ca5df4f7ddd13cd499ff048880e440865960dd48eb03994669e88439a72edf5a73c5b5a72cf06941f1fe80d849ef45188d14875239a19721e8baaae5fb4ccb836f59e2c41771ff3f1444b707f7f3aec3ff82524ffc141ae97db67bd40287a6f32dec09945cdcb51bb2af51020e9dd596e15d3d11473000ba2a4d3dbb2fae6b66afae8cc2281dea889b165b96c165837f20d1a9c5df47fcfcccd7560a50d38640fbff96276c64abacc229a92e0f3567e83958d11a2221fdf6e5873917c4d7191b5397ca395fffb2bde976f19b3a90d55acac1842f0cdfc7ea2f0,
  0x1f6bf2b170d339da17fd723bfffc309e69b5f73601e89a798b743780b211ed2b5835444ce9d9eeb04e75c68db4e3bb43d8484e9156fc5e95e375781783a9a66f5d3cc5e26a881f969e62f53544112b5444f09cfe85b654cd275313c6887913ec1600a934bfec58c179012034f31f2a1d686183f750a9841605409d0c68139669c7300ee4598bdcaebb3e18bc02ae9c9527cf7cd2fa569432a9aa0474bdb696ea867ee12ef9b3b136da1deb6da5bc9df71e1e49409405f4ca1669b7f486a10f478e10d0fee45a1ffb7a74283b95b8ef72ebc0fdc11252ec9eea5d93d56d2cd3d2fecf9b179f4af9d5e05e056b224a658b04c239790f3ba89fcf34da4bdf3672381a0144663236da1d0b6da5ae9c360f3c7a482ecdb4ed7007f016eb2108420e1e1e78f4917b36d3a5359bf487b801e90842107f72ae01e062454cf88f22c0a854674840b02107f6d5d2984ad02a1374ef7b303185d9818924f181728421083df88894058f8fa7a70053be1d350fd1c094f7f6e1180b972d0044bb27a3da2399bda59a7aaada67555bc8a9cfdeb46497aac49c7be69d3c4a18e506c83b6d2d756408906024ac8e1055923dc9dac64184020d52c27bde94f12dfd9c12df01dba8386b25036b35b1b56d7aa097b479554f486deec7475014901f97ee5df99acabf698016d1249d98b18dbf504bb27b26cfb2511de3ab975c319685e68dc0729eb34fe67fc29b4495e6dc95faf72b90ebf722cdee3ffd13f71b26473394cfaba2991d3c5084210774d35e13c7c37bf31874a1b118aaa3438f50842107,
  0x16bd10059331a9af09761387ac455ac4fbb738d138825274d08736c2c4033994872cab0093e0fe91b11be25721c547b8102b1023af23629e64875acc8e0485852950268a7d342be92ea950c4c7867e760ad806bd934411f68b05a27a428e8d235fb986c1ed49dcd279028086fe5ed41fe47ac57ddbc61ba0451b0396753edc82b5f9e7ea7a5699eb87e958ee97ca1ac47431965f416541e7bef5c9457c395a5ecbb34c175869e781cd3de7c1ee896810dddf5caa9adb82c9a1eb18e7b03966447c7a4b5ec5e4c338c51aa5430b5430f64370333d6d05fb603fb521e2a4d5c153dd4968702439ebf730911d33b3d7167ba80dd72da4746e9b4586716cd3ccfb0dd7ebf5faf1fd79459f032551487068c249b66fe663e18647e30fb55107a1afb68e8fd31b231a38926880cfb398b18db2134ee6a91b7a9f86fd92785ed3d615ea3dd34f6a4a577249fb94696eae80dbdc9c86f7afcf3e5ca34e35ae1fa5588033fd70c8f6e4e835c721a71ff74583d49cfa65902b4c17576a89edad3de7bd9b4a6ba19fdb116eb603741316ef959992b6045e7af315f0c4515ed86c5b2ff96f0cfef4c4e6a831673ae8fee7e154dd627a23223c4ed7ad362144788fee08ebb153230d8069f0f850a2f1081cd7c262baa7d198bd6bb70418424033d519939487bbdbd7cc82fd43cb863df289aaf71627a9e0eef9aad0dd51a45bdfd4c04cadda08daa4252742ab52d545a62003052ba9eea4155a271fe7d7f427312a15f5d6200dd7735d559f387da9738f96173f3f29f3fbaddce015139c1d385cd3f717cd5e5e72ddf60e5c2919cb0b64396315e72c24b6866584b12e834ce3e85b7033279985d049d866bb860cd9dba59b4aed3cbbf23fed7dfaa134bf8665f12554d3d6bf9a7fadba18cb18908843b9eb95545189c08a33a2f56db92e17901055439d1b287d4ef5af53797882e3985ac3409450c6587db661151484238daa1cea5d123f82a8a9d2f5f9a7bd7c6893043ed66ea1625857c829d9efbafa5fb8efa16ec7571de00d0b2e7951041cb62234ccb5e181c69d087c6ac806fdba2a797801b136f9b77daf39a9f40b766c6973500a1738fbc16b8500500500500507fa9ce4bfa0234d6c5c92e58b9a16b17afc95f738f41d6bb13a9116f9389a5b2a8fb652a8cb478c78f1cb9c725ef8e9326cc2a5c50ff81c40587924426bbf9a8127bb99623299a379eb33f379fbd3425069e6af8f2e6d63b2e6ddf72efc1e3ad75f5acca92b5b8435e81ca9f57580e3ecafc769d4e9c6a27a0605e822c0dbf55cfc9d85df81de5aebf89a42b57e40d480b956172f732f8db1f20a2e932b24136347ef5db9e1fa135ee0c478b8e319cf8e508ccc22a0119687a13c346d978b641acc025c5a03c608007bc5b6758a40934c0b9ce73f72bdee9fea6df0538f77090b41b54210841ce7389a0b27ae1e722743992abfbcbdea991de85faea7a484210839ce10c7664ed79b3ca77f280bd2d203eaffcb13a9c7bc3538f782bf5d8d29084210739c81ff309cee4b910bce6340ca69b995410121c4201d58a108420ef9c27baf7dbb19,
  0x49a80f0972ab96e5995d627c53fd0878efba7ed522edbff8c1b3ff1fe3ae00e682641dec3043d5bb85264174ecb057fbdef2d02bffe198a7be69dd8b7cd964fe69eb29dea5127be701b68a07fe709e0b9cc5ba301cd9bcd592edd4a46783bbe6a74142d85474f37d5347043a34dcc2a8094884c815ad56eaa15f3d320412b5d41de3aba7bcb7e1150167e4bbf47356ea1759900bbfca668fe89b84c35a3955fffe6030f68d2d305714582df9a44737a0e23f61df51eb7b892f950125d4772e49de69fcb760925d8e358b92742bf164d1253d3d3e79e0dcfa79b8698471157f8ff49766d90c9907e5c292b5b437e9905d7152d558355414ca48c725e84300de6fb3c617cd34d18b2689bbfbfbe525b15f258503422f4dc382fea3fd3fd5fe4ae5479fa001f5c45e6f397fb3e2a5aef6aa5fd64b27a453e15e68da27446b17cd17feb330717f551542f4714a50504f5fffc287b1be2f5fd75ab4c5d3dd737f1dcb17cc994183a684c8e78f43d6b53e75b63b5d2aa3f9f544bfcfc5345ead1957f9d8653c79f8be94193de5737ebd8b2c1bd1fd7f1817bf1bb8fa2ab8ea89dd03412266b33845590bca09097d3725795495ef952b62f7cdd4af7cc2b2b9549c2b21b696f77cd56a2427db4cc4b7aaaf6e554553e7e9015dd731e5fcfb055faaf503ffc91bb2faf516755f88cadda999f62f99833f74cba86d8ed86b0924414650bb585653588ebeac114f4be41b96f9b2d99fddeba72b76b15dd13c2a7e7edd6afcf786954b0905b5805bc6a96b08a683197984ef9baa9ff5d849ff5d8617b77bdd95bb57ac5f33163eba7a0ec279cbdad8ad2695c4d309a8d3d2aa25fbf9a5d92ff1649b767f76d29cc229fd79ced7abfbff804571cc94a0bd69a13ad69258323487d7b6f1a9fafe76873fe80133fe7f3d309e7305a5e0c15e4114e66114e8b3ff458cf9ec2dd6bd8b786884fd34d769e41b242f8b872ad897d3571e34187717c1220f6ef973308a7d4ba005002837e3fcd7136ca249d5a5781557d8ba8acb45e036f401726a8b3f002c23f4d829f80ed4903db4b207b6b53c160aa2ab7ffe1a2b045d0b9caa6fdfe1d16514382d8df18bffffe4a62ea253123538ba8bb9ec8cbb5d9c4f413e50e642941bad09636c76b961df5fac1742297f59ba931b20aa6bb99a7f7fa684b47344b2892496504c02d8de212ca0a447ffff924c5d44b58ba7bccc21a5d3538c16b037f45cfb92f59caa4eb7f7f87579afa0c85caa4e5721b5bcbbbe67053605fb5d9ce9a43b355b2766e94499f5684c8128148a950aec299023dcf64b40e1c70a1a74560b68a02cf9d07821058a148820173689cd030ae7c85fc147ffac54252d22145fcc279e7582e844be86bedae82bc82fe7e4332a6b6f5f791ee53da5e08a4c4a1d178102d03af929efc1cf697522fce45931fae5c5f8263162effa7ccf917e8b41968d69fdadc81a29fd41593a01009779bc45b0582e069e4d5336ea964cbea3356512b1ac11752a2e69a6114e6b60cf10b2c1bf5c920ba8d0f41ad24dfad5f99749392316cdce095d6756dfffffe586246db07eb9d5960dfeb54690cb786c02b743488aae5b9d2ffb5ce596ff018157f019cd440e0a865aa860e34a8ad355b1fad51a4630ae7c9649c916e20dc0def7e3ead8a6bb23759d666f25430f39549c0ffffffed78545186246d307eb2f6e6bcc298143012fea12d14c3f913a8f9e8d905dddc7467f5c4cc5148c26d09b296cb48416967f00c3e4805fa09f2c5ef730ca7b13bbf972acaa1ea485be2f102e0be4151daebaa65390f9b95ef88a4a1202f70623c6e0cdecb7be572b96ed1d732afb3f10a9f2e40d7d2eecbfa5dd5a2682edede11325ed3b028285a74564e71ae29b584b752388cc22a015fb564f2abed65f38abeb5b4d35e83fd73c254b5c10b637b10a864a553d03030389a5642b2d627dda9ff6b996ad047da3dbf5e4ac4efd07bb93ab04cb903662981432dee57301b9af6cbd51a45aec968d5e207ed7c49c396e10d6ea2b6a710e8fd9540c641a36fc2148929f6485a8b2a01791e1e93f893a53dbcff0b89507962c9a64c4015b5736f32d7910b91cb18b43d6d1d6b6423c86dfb982ff5ba74b8cd4ecbf0aa6eb86ec609969ba1f8edb15e,
  0x96f61722a1fc891417ef2581c57226611eb10065201731346cbaf4d26320bf78117cebbe03e9500b90382a1c40b2f374bfa16d73576c8cb5ed87eb46306b1927fa25f570b6f30ff38e6cc4855253cd5113f6ef7b2dcae633735e76400b0685572d0ef59975cac8d548892ba7e95166bf9f5b2bfff852d16ad014cb49fac5d44a7b1bfe24d4e305bfafe4bbf3a161b42df786b05270c8d21f582e844b0bb5f1653588e861eb010c1e7021a61775826e1cd68530ca7b11194f2bb3086974d4e30b2355cb6f36eb57e685b736fecae56c17519d7abaca53872ad8fffff7cbffe198b7cdd58fffff70bdbbe5acc229d543123393bac4c4bba0f2ee78669dcf1e87b5d1a036b8c8dac8d203d91b5bbbff8464aff18253ffc7f2bff2591b3089ba7a959ad65c006cf5029d69ff421860adf1c2ed7191b184f397af796825fcfb055c8887d4d7bc3881c40c9,
  0xb66de59ec81855aa5b96b37fda3fe605bed218ebad89768fa2a8d55dbdee4b7940d8b404a54ebe5d832fa00f22eb4465edfcfeb3cb0fe47f76eb08a88be1e535c12162a7f5369984ea68c29c466725fe7c73d2b91495b3c6341fe02341393f3e9989e6103b8e3966972f64406f873eae50994677a263fb98e05a79fd507f754d76975bfe6544e378fa0ad2034e0a3332c762fc25a4aa8bfecff73a1ce9d5341d17c813b9323083afeee909a2646113543cc24b5df976255aa590bf439e8baabbfeb5ae8036ab4d1c4f14958be1bbf49e3dd164dfb032a40a810f077df7db24d9c5678c2a7441faaf6483f55e081c3f9557ea8aecb9f082aa09f04b2f841dbf077d4dc0dc0dc0dc0dc0842108400ca7d03e41c071e725dc08dcc10046665f506624163117c456382438a3df8d7a1fbcd578dae4d579390dd1bd5c4f31515d94be932951fa57f5ca6b919655edf9feb962122cabdc22ee279dda39cf4bd2f4b9e973d2e576b9ce73d2f4bd2f4b9e973d2ed40d40d40785e1785e176a085da8217660660660660660a5d08421080e7480040f15c451349b71207d8854efed8645e169c2e3c6e1ad2465879965b1a42ec823b366592dbab7dacd2176a162dcc6b0dca96cf5e46213260835b3dbec45975f1414599f26755169fddf06012978ed2f96c0bb7c3e1729457b3cf245906e145d3be02d24094cc883709aa87e4670e3d5c4ead6d601e8147d0438966200000845a56e3d0817c18475c220562de478dcc10ab67be006888b5be4800029438c02afd3da]
private def unrank:ℕ → ℕ → ℕ → ℕ:=Nat.rec (fun _ pool=>pool) fun k prev r pool =>
  let j:=Nat.mul 4 (Nat.mod r (Nat.succ k))
  let hi:=Nat.shiftRight pool j
  let rest:=Nat.lor (Nat.mod pool (Nat.shiftLeft 1 j)) (Nat.shiftLeft (Nat.shiftRight hi 4) j)
  Nat.lor (Nat.mod hi 16) (Nat.shiftLeft (prev (Nat.div r (Nat.succ k)) rest) 4)
structure Cursor where
  bits:ℕ:=1
  tail:List ℕ:=blocks
  used:ℕ:=0
  page:ℕ:=0
  pages:List ℕ:=[]
def start:Cursor:={}
def startAt (block:ℕ):Cursor:={ tail:=blocks.drop block }
private def back (s:Cursor) (i:ℕ):ℕ :=
  if Nat.ble (Nat.succ i) s.used then Nat.mod (Nat.shiftRight s.page (Nat.mul 48 i)) 281474976710656
  else
    let j:=i - s.used
    (s.pages.getD (j / 64) 0 >>> (48*(j%64))) % 281474976710656
private def push (s:Cursor) (v:ℕ):Cursor :=
  let p:=Nat.lor (Nat.shiftLeft s.page 48) v
  if Nat.beq s.used 63 then {s with used:=0,page:=0,pages:=p :: s.pages}
  else {s with used:=Nat.succ s.used,page:=p}
def read (n:ℕ) (s:Cursor):ℕ × Cursor :=
  let s:=if Nat.beq s.bits 1 then {s with bits:=s.tail.headD 1,tail:=s.tail.drop 1} else s
  let h:=Nat.mod (Nat.shiftRight header (Nat.mul 24 (Nat.mod s.bits 128))) 16777216
  let t:=Nat.mod h 8
  let x:=Nat.shiftRight s.bits (Nat.mod (Nat.shiftRight h 3) 8)
  if Nat.ble 6 t then
    let b:=(widths >>> (5*(n-2)))%32
    let cut:=(shorts >>> (30*(n-2)))%1073741824
    let y:=Nat.shiftRight x b
    let q:=Nat.mod x (Nat.shiftLeft 1 b)
    let short:=Nat.ble (Nat.succ q) cut
    let p:=unrank n (if short then q else 2*q+y%2-cut) 0xba9876543210
    (Nat.add (Nat.mul 8 p) (Nat.sub t 2),push {s with bits:=if short then y else Nat.shiftRight y 1} p)
  else
    let b:=Nat.mod (Nat.shiftRight h 6) 64
    let a:=Nat.add (Nat.shiftRight h 12) (Nat.mod x (Nat.shiftLeft 1 b))
    let s':={s with bits:=Nat.shiftRight x b}
    if Nat.ble 4 t then
      let p:=back s a
      (Nat.add (Nat.mul 8 p) t,push s' p)
    else
      let v:=if Nat.beq t 2 then Nat.lor (Nat.mod (Nat.shiftRight indep (Nat.mul 11 a)) 2048) (1 <<< (n-1)) else a
      (Nat.add (Nat.mul 8 v) t,s')
end E1182Graph
namespace SparseBits
abbrev Stream:=E1182Graph.Cursor × List ℕ
def tick (n:ℕ) (s:Stream):ℕ × ℕ × Stream :=
  if n=0 then (0,0,s) else
  let z:=E1182Graph.read (n+1) s.1
  if Nat.beq (Nat.mod z.1 8) 1 then (z.1,s.2.headD 0,z.2,s.2.drop 1) else (z.1,0,z.2,s.2)
def history (src:ℕ → Stream):ℕ → Report:=Nat.rec [(0,.live)] fun n prev =>
  scan (tick n) n (expanded n (live prev)) (src n)
def verifies (src:ℕ → Stream) (n:ℕ):=passed (history src n) (history src (n+1))
lemma replay {src:ℕ → Stream} (k:ℕ) (lim:k ≤ 12)
    (checks: ∀ n < k,verifies src n=true) :
    (∀ n < k,Layer n (live (history src n)) (live (history src (n+1)))) ∧
    (∀ G ∈ blocked (history src k),Dead k G):=by
  induction k with
  | zero=>simp [history,blocked]
  | succ k ih =>
    obtain ⟨prior,dead⟩:=ih (by omega) (fun n h=>checks n (by omega))
    have ok:reportOK k (expanded k (live (history src k))) (history src (k+1)) :=
      scan_ok (tick k) k lim _ (src k)
    obtain ⟨layer,bad⟩:=advance ok (checks k (by omega)) dead
    refine ⟨fun n h => ?_,bad⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
    · exact prior n h
    · exact layer
end SparseBits
namespace SparseBits
namespace Chunk
abbrev Job:=(ℕ × Ticket) × Bool
abbrev Jobs:=List Job
def defer (n G code c:ℕ):Job :=
  let tag:=Nat.mod code 8
  let p:=Nat.shiftRight code 3
  if Nat.beq tag 0 then ((G,.live),true)
  else if Nat.beq tag 2 then
    ((G,.blocked),validCut (n+1) (row G) p && (vertices (n+1) p).length == 6)
  else if Nat.beq tag 4 then
    let q:=inverseHint p (n+1)
    ((G,.same (pull (n+1) G q)),validMap (n+1) (n+1) p q)
  else if Nat.beq tag 5 then
    let q:=inverseHint p (n+1)
    ((G,.lower (pull n G q)),validMap (n+1) n p q)
  else
    let w:=if Nat.beq tag 3 then 1 + (p <<< 11) else c
    ((G,.blocked),lit G fun g=>packet (n+1) (row g) (types (n+1) (row g)) w)
lemma first (n G code c:ℕ):(defer n G code c).1.1=G:=by
  unfold defer; simp only [lit_eq]; split_ifs <;> rfl
lemma correct (n G code c:ℕ) (lt:n < 12) (ok:(defer n G code c).2=true) :
    Correct n G (defer n G code c).1.2:=by
  unfold defer at *; simp only [lit_eq] at *
  split_ifs at *
  · trivial
  · exact dead_ind (Bool.and_eq_true_iff.mp ok).1 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2)
  · exact fun _=>resolve_perm lt ok
  · exact dead_delete lt.le ok
  · exact dead_packet ok
  · exact dead_packet ok
def tickets (js:Jobs):Report:=js.map Prod.fst
def check (js:Jobs):=js.all Prod.snd
def batch (n:ℕ):List ℕ → Stream → Jobs
  | [],_=>[]
  | G::gs,s =>
    let d:=tick n s
    defer n G d.1 d.2.1 :: batch n gs d.2.2
lemma batch_ok (n:ℕ) (lt:n < 12) (gs:List ℕ) (s:Stream)
    (ok:check (batch n gs s)=true):reportOK n gs (tickets (batch n gs s)):=by
  induction gs generalizing s with
  | nil=>simp [reportOK,tickets,batch]
  | cons G gs ih =>
    rw [batch] at ok ⊢
    simp only [check,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨a,b⟩:=ok
    obtain ⟨cov,sound⟩:=ih (tick n s).2.2 b
    simp only [tickets,List.map_cons]
    constructor
    · intro H h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨_,List.mem_cons.mpr (.inl (Prod.ext (first _ _ _ _).symm rfl))⟩
      obtain ⟨t,ht⟩:=cov H h
      exact ⟨t,List.mem_cons_of_mem _ ht⟩
    · intro H t h
      rcases List.mem_cons.mp h with e|h
      · rw [show H=G from (congrArg Prod.fst e).trans (first _ _ _ _),
            show t=_ from congrArg Prod.snd e]
        exact correct _ _ _ _ lt a
      · exact sound H t h
abbrev Restart:=List (ℕ × Stream)
def reboot (n:ℕ):Restart → List ℕ → Jobs
  | [],gs=>batch n gs (E1182Graph.start,[])
  | (k,s)::xs,gs=>batch n (gs.take k) s ++ reboot n xs (gs.drop k)
lemma reboot_ok (n:ℕ) (lt:n < 12) (xs:Restart) (gs:List ℕ)
    (ok:check (reboot n xs gs)=true):reportOK n gs (tickets (reboot n xs gs)):=by
  induction xs generalizing gs with
  | nil=>exact batch_ok n lt _ _ ok
  | cons p ps ih =>
    rcases p with ⟨k,s⟩
    simp only [check,reboot,List.all_append,Bool.and_eq_true] at ok
    obtain ⟨ca,sa⟩:=batch_ok n lt _ s ok.1
    obtain ⟨cb,sb⟩:=ih (gs.drop k) ok.2
    simp only [reboot,tickets,List.map_append]
    constructor
    · intro G h
      rw [← List.take_append_drop k gs,List.mem_append] at h
      rcases h with h|h
      · obtain ⟨t,ht⟩:=ca G h; exact ⟨t,List.mem_append_left _ ht⟩
      · obtain ⟨t,ht⟩:=cb G h; exact ⟨t,List.mem_append_right _ ht⟩
    · intro G t h; exact (List.mem_append.mp h).elim (sa G t) (sb G t)
abbrev Plan:=List (ℕ × ℕ × Restart)
def parts (n:ℕ):Plan → List ℕ → ℕ → List Jobs
  | [],gs,d=>[batch n ((expanded n gs).drop d) (E1182Graph.start,[])]
  | (p,k,s)::ps,gs,d =>
    let left:=expanded n (gs.take p) ++ (expanded n (gs.drop p)).take k
    reboot n s (left.drop d) :: parts n ps (gs.drop p) k
lemma seam (n p k d:ℕ) (gs:List ℕ) (G:ℕ)
    (h:G ∈ (expanded n gs).drop d) :
    G ∈ (expanded n (gs.take p) ++ (expanded n (gs.drop p)).take k).drop d ∨
    G ∈ (expanded n (gs.drop p)).drop k:=by
  have e:expanded n gs=(expanded n (gs.take p) ++ (expanded n (gs.drop p)).take k) ++
      (expanded n (gs.drop p)).drop k:=by
    rw [List.append_assoc,List.take_append_drop]
    unfold expanded; rw [← List.flatMap_append,List.take_append_drop]
  rw [e,List.drop_append,List.mem_append] at h
  exact h.imp_right List.mem_of_mem_drop
lemma parts_ok (n:ℕ) (lt:n < 12) (ps:Plan) (gs:List ℕ) (d:ℕ)
    (ok:check (parts n ps gs d).flatten=true) :
    reportOK n ((expanded n gs).drop d) (tickets (parts n ps gs d).flatten):=by
  induction ps generalizing gs d with
  | nil =>
    simp only [parts,List.flatten_cons,List.flatten_nil,List.append_nil] at ok ⊢
    exact batch_ok n lt _ _ ok
  | cons p ps ih =>
    rcases p with ⟨p,k,s⟩
    simp only [check,parts,List.flatten_cons,List.all_append,Bool.and_eq_true] at ok
    obtain ⟨ca,sa⟩:=reboot_ok n lt s _ ok.1
    obtain ⟨cb,sb⟩:=ih (gs.drop p) k ok.2
    simp only [parts,List.flatten_cons,tickets,List.map_append]
    constructor
    · intro G h
      rcases seam n p k d gs G h with h|h
      · obtain ⟨t,ht⟩:=ca G h; exact ⟨t,List.mem_append_left _ ht⟩
      · obtain ⟨t,ht⟩:=cb G h; exact ⟨t,List.mem_append_right _ ht⟩
    · intro G t h; exact (List.mem_append.mp h).elim (sa G t) (sb G t)
lemma collect_ok (n:ℕ) (lt:n < 12) (ps:Plan) (gs:List ℕ)
    (ok:check (parts n ps gs 0).flatten=true) :
    reportOK n (expanded n gs) (tickets (parts n ps gs 0).flatten):=by
  simpa only [List.drop_zero] using parts_ok n lt ps gs 0 ok
lemma splitCheck (k:ℕ) {js:Jobs} (left:check (js.take k)=true)
    (right:check (js.drop k)=true):check js=true:=by
  rw [← List.take_append_drop k js,check,List.all_append,Bool.and_eq_true]
  exact ⟨left,right⟩
end Chunk
end SparseBits
namespace SparseBits
def bucket:ℕ → List ℕ → List ℕ → Bool:=Nat.rec included fun d next xs ys =>
  if xs.isEmpty then true else
  let pred:=fun x:ℕ=>Nat.beq (Nat.land (Nat.mod x 65521) (Nat.shiftLeft 1 d)) 0
  next (xs.filter pred) (ys.filter pred) &&
    next (xs.filter (fun x => !(pred x))) (ys.filter (fun x => !(pred x)))
lemma bucket_sound (d:ℕ) {xs ys:List ℕ} (h:bucket d xs ys=true) (x:ℕ) (hx:x ∈ xs) :
    x ∈ ys:=by
  induction d generalizing xs ys with
  | zero=>exact included_sound h x hx
  | succ d ih =>
    let pred:=fun x:ℕ=>Nat.beq (Nat.land (Nat.mod x 65521) (Nat.shiftLeft 1 d)) 0
    change (if xs.isEmpty then true else
      bucket d (xs.filter pred) (ys.filter pred) &&
      bucket d (xs.filter (fun x => !(pred x))) (ys.filter (fun x => !(pred x))))=true at h
    rw [if_neg (by cases xs <;> simp_all),Bool.and_eq_true] at h
    cases e:pred x with
    | true=>exact (List.mem_filter.mp (ih h.1 (List.mem_filter.mpr ⟨hx,e⟩))).1
    | false=>exact (List.mem_filter.mp (ih h.2 (List.mem_filter.mpr ⟨hx,by simp [e]⟩))).1
end SparseBits
namespace SparseBits.Chunk
def Chain (n:ℕ) (gs bad:List ℕ):Prop :=
  (∃ ss:ℕ → List ℕ,0 ∈ ss 0 ∧ ss n=gs ∧ ∀ i < n,Layer i (ss i) (ss (i+1))) ∧
  ∀ G ∈ bad,Dead n G
lemma begin8 {src:ℕ → Stream} {gs:List ℕ}
    (old: ∀ n < 8,verifies src n=true) (eq:live (history src 8)=gs):Chain 8 gs []:=by
  exact ⟨⟨fun i=>live (history src i),List.mem_cons_self,eq,(replay 8 (by decide) old).1⟩,
    by simp⟩
lemma finish (h:Chain 12 [] []):E1182Root.SparseCase:=by
  obtain ⟨⟨ss,z,last,steps⟩,_⟩:=h
  exact sparse_of_layers ss z last steps
def work (n:ℕ) (ps:Plan) (gs:List ℕ):=(parts n ps gs 0).flatten
def carry (n:ℕ) (ps:Plan) (gs:List ℕ):=tickets (work n ps gs)
lemma move {n:ℕ} {gs bad next:List ℕ} (ps:Plan) (lt:n < 12)
    (prior:Chain n gs bad) (truth:check (work n ps gs)=true)
    (validity:valid (carry n ps gs)=true)
    (eq:live (carry n ps gs)=next)
    (down: ∀ H ∈ deletions (carry n ps gs),H ∈ bad)
    (same: ∀ H ∈ requests (carry n ps gs),H ∈ next ++ blocked (carry n ps gs)) :
    Chain (n+1) next (blocked (carry n ps gs)):=by
  subst next
  obtain ⟨⟨ss,z,last,steps⟩,dead⟩:=prior
  obtain ⟨lay,closed⟩:=layer_sound (collect_ok n lt ps gs truth) validity
    (fun G h=>dead G (down G h)) same
  refine ⟨⟨fun i=>if i ≤ n then ss i else live (carry n ps gs),by simpa using z,
    by simp,?_⟩,closed⟩
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
  · simpa only [if_pos (Nat.le_of_lt h),if_pos (Nat.succ_le_of_lt h)] using steps i h
  · simpa only [if_pos le_rfl,if_neg (Nat.not_succ_le_self _),last,carry,work] using lay
lemma discard {n:ℕ} {gs bad:List ℕ} (h:Chain n gs bad):Chain n gs []:=⟨h.1,by simp⟩
end SparseBits.Chunk
namespace SparseBits.Chunk
def early:ℕ → Stream
  | 1=>(E1182Graph.startAt 0,[])
  | 2=>(E1182Graph.startAt 1,[])
  | 3=>(E1182Graph.startAt 2,[])
  | 4=>(E1182Graph.startAt 3,[])
  | 5=>(E1182Graph.startAt 4,[])
  | 6=>(E1182Graph.startAt 5,[])
  | 7=>(E1182Graph.startAt 6,[])
  | _=>(E1182Graph.start,[])
def g8:=[0x4002001000000080040020,0x50020010000000800400a0,0x70020010000000800c00a0,0xc002001000080080040020,0xd0020010000800800400a0,0x1c002001080080080040020,0x60030010000000800c0060,0x70030010000000800c00e0,0xc003001000080080040060,0xd0030010000800800400e0,0xe0030010000800800c0060,0x1c003001080080080040060,0x220030810000000000c0060,0x260030810000000800c0060,0x60060010000000c00c0020,0x70060010000000c00c00a0,0xa0060010000800400c0020,0xb0060010000800400c00a0,0xe0060010000800c00c0020,0x18006001080080040040020,0x190060010800800400400a0,0x1a0060010800800400c0020,0x58086001080080040040020,0x70070010000000c00c00e0,0xb0070010000800400c00e0,0xe0070010000800c00c0060,0x190070010800800400400e0,0x1a0070010800800400c0060,0x260070810000000c00c0060,0x2a0070810000800400c0060,0x38007081080080040040060,0xe00e0010000c00c00c0020,0x1600e0010800400c00c0020,0xc003003000080080060060,0xd0030030000800800600e0,0x1c003003080080080060060,0x60050030000000c00a0060,0x70050030000000c00a00e0,0xa0050030000800400a0060,0xb0050030000800400a00e0,0xe0050030000800c00a0060,0x18005003080080040020060,0x190050030800800400200e0,0x1a0050030800800400a0060,0x2c0050830000800c0020060,0x38005083080080040020060,0x70070030000000c00e00e0,0xb0070030000800400e00e0,0xd0070030000800c00600e0,0x190070030800800400600e0,0x1c0070030800800c0060060,0x2c0070830000800c0060060,0x38007083080080040060060,0x700c0030000400c00a00a0,0x1300c0030800400400a00a0,0x1500c0030800400c00200a0,0xd00d0030000c00c00200e0,0xe00d0030000c00c00a0060,0x1500d0030800400c00200e0,0x1600d0030800400c00a0060,0x1c00d0030800c00c0020060,0x3400d0830800400c0020060,0x1c01c0030c00c00c0020020,0x70070070000000e00e00e0,0xb0070070000800600e00e0,0x190070070800800600600e0,0xd00b0070000c00a00600e0,0x1300b0070800400200e00e0,0x1500b0070800400a00600e0,0x1c00b0070800c00a0060060,0x70040020010000c00a0090,0x8004002001080040020010,0x9004002001080040020090,0xb0040020010800400a0090,0xa0050020010800400a0050,0xb0050020010800400a00d0,0xc0050020010800c0020050,0xd0050020010800c00200d0,0xe0050020010800c00a0050,0x140050020810000c0020050,0x160050020810000c00a0050,0x1c0050020810800c0020050,0xb0070020010800400e00d0,0xd0070020010800c00600d0,0x160070020810000c00e0050,0x1a0070020810800400e0050,0x1c0070020810800c0060050,0x340070820810000c0060050,0x38007082081080040060050,0x700c0020010400c00a0090,0xc00c0020010c00c0020010,0xd00c0020010c00c0020090,0xd00d0020010c00c00200d0,0xe00d0020010c00c00a0050,0x1c00d0020810c00c0020050,0xc0060030010800c0060030,0xd0060030010800c00600b0,0xe0060030010800c00e0030,0x140060030810000c0060030,0x160060030810000c00e0030,0x1a0060030810800400e0030,0x1c0060030810800c0060030,0xe0070030010800c00e0070,0x160070030810000c00e0070,0x1a0070030810800400e0070,0x1c0070030810800c0060070,0xc00c0030010c00c0020030,0xd00c0030010c00c00200b0,0xe00c0030010c00c00a0030,0x1200c0030810400400a0030,0x1600c0030810400c00a0030,0x5208c0030810400400a0030,0xe00d0030010c00c00a0070,0x1600d0030810400c00a0070,0x1c00d0030810c00c0020070,0x2c00d0830010c00c0020070,0xe00e0030010c00c00e0030,0x1600e0030810400c00e0030,0x1c00e0030810c00c0060030,0x160160030c10000c00e0030,0x1a0160030c10800400e0030,0xb0070060010800600e00d0,0xe0070060010800e00e0050,0x1a0070060810800600e0050,0x700a0060010400a00e0090,0xc00a0060010c00a0060010,0xd00a0060010c00a0060090,0xe00a0060010c00a00e0010,0xd00b0060010c00a00600d0,0xe00b0060010c00a00e0050,0x1a00b0060810c00200e0050,0x1c00b0060810c00a0060050,0xe00e0060010c00e00e0010,0xc00c0030030c00c0030030,0xd00c0030030c00c00300b0,0x1c0060050830800e0050030,0xc00a0050030c00a0050030,0xd00a0050030c00a00500b0,0x1c00a0050830c00a0050030,0x38007084082081060050048]
def load (n:ℕ):List ℕ → ℕ → List ℕ
  | [],_=>[]
  | g::gs,x =>
    let k:=x % 64
    (fields x 6 n k).map (attach n g) ++ load n gs (x >>> (6 + n*k))
def g9:=load 8 g8 0x2a040000000006810000001c0400000001c04701007012c1c1a0cb070583006810148582521608584821c04b0702342c08b07021c04b070200038342c1c10b0706831c1a180c01c0470100038341c1a10000b07022c2908b0a494338342c1c1a16187011c04d070200e0d0b070685861c1a087068605842c1c1a16107058503381c08783c3830f05c0e02006811c04583821a047010070100701381c0870682341c150cd070583841a16150c70544c31c1915130d14000e0702382c1c1a10e0d0b0706858387342c1c0cb0702014928258382c1c1a14e06821a190e0b0714e0d0686458386585238342c1c1a160e256148d0b0705854504c3430b2c1a08b0646031c04d0b070583851c15140d0c14681160e0800002c261c1a10a898238322a261a19160e20d0c8b0987058387382a261a0e1401c04e068643591e0f0b07146864383583834322c2a1c1a191615130e0d3b45647874705c544c3c383430c58382a1a190b186c643c32a26083c1261c08d0c8b0987058387544c34322c261c160e26ca8a4cd8c8b898887874705c5854504c3c38343142c261c1a0e1664e8b8b098907874706c6864603c34f0f04f0d8b8785c5869317130fa2e1b1a190e8e0b874706c64c2e1b1a0c0
def g10:=load 9 g9 0x124100000000000580800000000000000f0400000000000000000000000068080003c1000000005208000b011a0200e011c0200038047008d05810e011a0b020000000001c02341604016011c025a04782d0f03c401a4782d0f041a02381a0b031c0d05818e0682c0d68a51e0d05a1e078f295a294782d148c0f043c0f08d23c1683c43c0f03c1bc168963c0f03c35c1e0b44b1e0d23c168789781e0781e103c09e0b44b1e0781e300000000000000000000000000000006410000e020001c0d040000000000000000003804000000016070200700800000003804702c0801c02873c168781e0e86c1e421cf03c0788873c0f03c1b0d0642c41e0b43c0e87051e020160a4116070340c7008e011c020000160a41160a4116070340cb0381a0b042c0e0682c10680ad078170788b44a8f03c1d0d8c953c168b0521e0783a1b0b83cb3c168a417078af03c168a43c1a0743843c16895489e0b4581e0e0681e0e06c3273c168782d1607034160783a1b0d18f05a254f03c0f06c7963c0f05a1e0d0583a54b4521e0e06830f068170ca44a08b0381607522d148943c0e86c7742e132981c0b061e0b0361800002c045808d010e8702e0f11e074360f0681d0e0e930e8703360f0681e102e08000000026045808d011c0200000038045426087008e03210e01006832087034160632160983820d01160200d0581000005904b21e0d83c43c164702e0f07063c0e8702e078a8704b21e094c873c164741e0b8f343c1646c2e0f05c2a44e14c782c8e8702e15078361907985904b23817078361a0c85c1e496415a0d85c17078a782c8f074381b0b83c1b0b83cb2c9603617078a590f06c2e0f14b2580f06c2e0f18b2580f0742e0f18f038190a845a1e0b23a1c0b063c0e87036190b8581d0b92591b0b8581e0e86c32170794b43c164b038170b0541e0d94b43c1647438170b03c1c2568782c8f074381b0d03c1d0d8642e153968782c9606c2e150782e162805a254f019641689e0b21b44b213c1a2b44a8e83633c168782c8f05c1e0e83c9781e0b23c170783a1c0792d13c16478360f05c72c8742993c1a2782c8f06c34190b83c1d0e05c2a1340b21709703a0f06c1e2ae074381707856c2e0f0592c0f074381b0d05c2c0f07436174170591d0e05c2c0f074381b29b0b82c960742e15078361a28b2361a0600e036190788e868b24b220d85c1d0b83c50d826c07841d043a1c07862e0f05c1e21d0d8361703c5190b83c17078a783a1b074381b0d05c2c0d85c1e61b0b81d0e087836170702e160c74361705c2c0b8da2170783a1b0b83c7d10b83c17078ab21c0b83a1b0b83c786ac8e86c1b0d05c1d0b83ca591d0d85c1e0d0642e160782e5d6232b23c1d0d85c2c15098381b0d0642e160a83a1b0b83d5591d0d85c2a0f064260e8702e5ac8e86c2a13070361a0c85c2c150983a0f3d647436170a834190b84c17296408d85c17078802c92612c92636190b83a170790b2498b83590e85c2a0e86c1e383c14982b2499703c1d15261e0e8702e2bc164742e0b83a1b1de06c2e0d85c2e8a54b2511e0d85c2c0f07436190b83a1c0da1a20f074381b0c8607590c83c1ac9267436170782e0f05c9b82892674380f05c260f05c2c5e8ae0f05124ce870170782e505c2610d8682e16078363464d8640d88d805d0d85c1e0d85c2c0e8702e1606cc361705c2c0e8a990404c9d0d81a646c340d85c500000001322e09d0b84c9e046c265306c170783a3a641741d0d85c0f0743639b0b8360f06c50003c0e823a1b06c18074361646c2e0d8c78360e85c1b140782c8f0740d8af0380400000d85c1b0f303a170659040783a17055268e865c0202e01b21b09a3a1707863a1b06c1b60d82e0c0
def g11:=[0x19801b4264070031016006001803c02e0,0x6c06c0260076037010006007801c00e0,0x5c05c00f00c603001600780780140160,0x6c00f0a210c403501000680680340260,0x2e04c02600d2035010006807805400e0,0x2e02e04c00d1036010007807806400e0,0x380190190060064017007000c00c0320,0x13403640b0070066016001006c03c01a0,0x11502c42a0070063014003006c01c04a0,0x5905900e00e6060016007801c01c0620,0x13801e407018006401680680340340120,0x8705901e418206001380380540540620,0x15203c42c0064053036003003c04a0060,0x1b04a02c0062051034007001c06a0460,0x9904a02c4062051034007001c02a0460,0x15204a42c0066051034003001c06a0060,0x5a05a02c0066051036007001c06a0060,0x19105a42c4062051036003001c02a0460]
def p9:Plan:=[(31,6,[(1024,E1182Graph.startAt 9,[0x802190b2fbc82190b4fb82842,0x8021b13af8c821b13ac8f82190b4fb82843,0x8021ca80bf9321c93a8fb0042,0x8021b28148fba1b28178cb842,0x8021c93a8fb021a93cf830842,0x801924f8ba831924fabb081924f8338a9924fbab009924fb0ba8045,0x801924f8ba831924f8338a9924fbab00843])]),(69,1,[(1024,E1182Graph.startAt 13,[])]),(40,0,[(1024,E1182Graph.startAt 17,[])])]
def j9:=work 8 p9 g8
def r9:=carry 8 p9 g8
set_option maxHeartbeats 8000000 in
lemma prefix8: ∀ n < 8,verifies early n=true:=by
  intro n hn; interval_cases n <;> decide +kernel
set_option maxHeartbeats 8000000 in
lemma snap8:live (history early 8)=g8:=by decide +kernel
lemma chain8:Chain 8 g8 []:=begin8 prefix8 snap8
set_option maxHeartbeats 8000000 in
lemma t9_0:check (j9.take 256)=true:=by decide +kernel
set_option maxHeartbeats 8000000 in
lemma t9_1:check ((j9.drop 256).take 768)=true:=by decide +kernel
set_option maxHeartbeats 8000000 in
lemma t9_2:check (((j9.drop 256).drop 768).take 1024)=true:=by decide +kernel
set_option maxHeartbeats 8000000 in
lemma t9_3:check (((j9.drop 256).drop 768).drop 1024)=true:=by decide +kernel
lemma truth9:check j9=true:=splitCheck 256 t9_0 (splitCheck 768 t9_1 (splitCheck 1024 t9_2 (t9_3)))
set_option maxHeartbeats 8000000 in
lemma tag9:(valid r9 && included (deletions r9) [])=true:=by decide +kernel
set_option maxHeartbeats 8000000 in
lemma snap9:live r9=g9:=by decide +kernel
set_option maxHeartbeats 8000000 in
lemma perm9:bucket 7 (requests r9) (g9 ++ blocked r9)=true:=by decide +kernel
lemma chain9:Chain 9 g9 (blocked r9) :=
  move p9 (by decide) chain8 truth9 (Bool.and_eq_true_iff.mp tag9).1 snap9
    (included_sound (Bool.and_eq_true_iff.mp tag9).2) (bucket_sound 7 perm9)
end SparseBits.Chunk
namespace SparseBits.Chunk
def p10:Plan:=[(33,5,[(591,E1182Graph.startAt 19,[0x100391ad37c20a819537c20842,0x1002819537c20b0993a57a8283121f8d43929c327d0844,0x80181387cb1fd27fffc00f94fffb47fafb97c7fcfbffb7fc7b3ffafb0a921f85421b02978d7a1d0294fb0a188297b54889,0x18021d13b0fa82188297b57842,0x1807fffc78cf87ffc7fbcfaffcc7fbffb7fff8fc87c7fffc4fbf89928b27857a188297b5799082a7b57848,0x1807fffc78fc87ffc7fbcfaffcc7fbffb7fff8fc87c2188297b57a1a8b17857846,0x1c01807cffc78ff87ffc7fbcfb7ffc7fbcfafffcff8c7819328278d7a188297b57886,0x1807ffc7fbcfb7ffc7fbcfafffcff8c78329b957c27a188297b57845,0x1802188297b57a1d13b0fa821d13a8fb0043,0x1e00d000f8c01007c7ffcf878fc7fff8fc81928b27857a810b57c21a1d13b0fa821d13a8fb0146,0x1e00d018000f9c07c7ffcf878fc7fff8fc821a8b17857a1d13b0fa821d13a8fb0145,0x802810b57c21a1d13a8fb021d148378a843,0x8021d13a8fb02810b57c21a151c8378a843,0x18000f9c07c7cff8ff819328278d7a1d13a8fb021d13b0fa80c4,0x8021d13a8fb02151c8378a842,0xf98021d13a8fb021d13b0fa8082,0x1c018000ffffc7fb8fafffcfc7bf821d13b0fa87ff8ff94787fcc7fbffb1928b278578c6,0x18000ffffc7fb8fafff8ff94787ffcfc7bf821d13b0fa87fcc7fbffb21a8b17857886,0x1807f8fc797c87fcc7fff8ba1d13b0fa87ffc7fbcfb19302a78d799082a7b57846,0x18000fff8fc797c87fcc7fff8bfffc7fbcfb21d13b0fa821b02978d7885,0x1c000f9807fcc7fff8b8817d27c9ffffc7fbcfb19328278d7a1d13b0fa80c5,0xc000f9007cf8ff947821d13b0fa821b28178d3fffc7fbcfb21b02978d78c5,0x1807fff8fcafbffffc7acf8ffffc794f8ffcc7fbffb7fff8fc2fbb84c1b7a57a128b1f8579928b27857a810b1fd27849,0x7ffcfc7bf8fffcff9478fffc7fbcfb1928b27857a1b02978d7a1d3083f92806,0x1807fff84f8c7fffcfc7bf8ffffcfbc7afffcff8c787ffc7fbcfb1928b2785799328278d7847,0x1401807fff84f8c7a810b1fd27fcff8ff87c7ffcfc7bf8ffffc7bcfafcffff8fc07ffcff8c787ffc7fbcfb213281f8d79928b2785788a,0x1007ffcffac78a1b02978d7fffcfc7878fffc7fbcfb109a857ca7a1b28178d3846,0xd08380f9e008188021d280bf937c7fbffcf8a1b28178d3a1a8b17857984,0xe000398000ffc7cfff8fba1a8b17857a1d13b0fa821b28178d3904,0x839e000f9807c7fbcfff8a1d13a8fb021b28178d3a1a8b17857904,0x839e01801928b27857fc7fbffcf8a1b28178d3a1a8b178578c4,0x28e01807c7cfffbf8b09029fd24101b0d7c27a1a8b17857a1d280bf9321b28178d38c6,0x38e01807c7cfffbf8b09029fd2421b02978d7a1a8b17857a1d280bf9321b28178d38c6,0x38e01807c7cfffbf899328278d7a1a8b17857b09029d7a421d280bf9321b28178d38c6,0x1401807ffcfbfc78fcffffc0f87ffc08794fffffc7bcfafcffff8fc07ffc7fbcfb7fff84f8c799328278d7a1d280bf9321a8b1785788a,0x1007ffcffac78a1b02978d7fffcfc7878fffc7fbcfb21a8b17857a1b28178d3846,0x1c01807ffbfcfc7afffbfcfc7b7c7cff8ff87cfc7f8ff87fcc7f8ff8213281f8d799328278d7887,0x10021a8b17857b8afd27c1fb09029d7a4ffffabfb7cffcc7f8ff87ffc7fcbf819328278d7a1b28178d3848,0x10019328278d43952428fb02810b253f9843,0x18039d2428fb03952482fb09920b57a87843]),(433,E1182Graph.startAt 20,[0x1001801411c03922ffd78b210829fb57fbfcfff8fc7ffcffc3fb28194327d0fbfcffc7fb7cffbc7b7f99302a78d7f8ff997f849920b57a87a128b1f85799082a7b579922857b0f90d,0x1009807cfc7fbffa9920b57a87a10829fb57883,0x1e00c01807ffbfc2cf899082a7b57fbffcffc78fc7bfcfb7afffcfc7bf87ffcff9478210829fb57a1a8b178578c8,0x1011a01c07fbc7fb7cafcffb7f84799082a7b57fcffbff8fc7cffbc7b7f99302a78d7a10829fb579922857b0ff8ff987a179920b57a878ca,0x1c01807fcc7fbffaffff9078fcffff907b7c7fffcc7bf87fffc4fbf819082a7b5799302a78d7a13029f8d7a10829fb57889,0x1009c07cffc78bf878ff987a1799082a7b5799302a78d7fc7fabfb4ffffcfffc03fcfc7fbffa99230d7a87a10829fb57889,0xe01c01807cff87c0fbfbfcfffc78fbfc7ffcfb7c7bffb4fafcffc797f87ffc7fbcfafffcff94787b07a1ff9799082a7b57a1b28178d7a10829fb578cb,0xc01807fbfcfafc09920b57a8799302a78d7fc7bfcfb7affcc7fff839928b2785799082a7b57887,0xc01807fbfcfafc098314fd7fa1920b57a87fc7bfcfb7affcc7fff83a128b1f85799082a7b57887,0x790100618028157b1c20fcffbc7b7f9922857b0f9920b57a87904,0x100080180fcfc7fbffab09252fb9830a13a9fd07c7cffbffa99202d7b0f9922857b0f8c6,0xc018098078f87c9ff919302a78d7fc7fbfcb787c7bffb4fafc7fcfbffaa8157b2418fffc7fbcfa9920b57a8799328278d799082a7b578ca,0xc018098078f87c9ff919302a78d7fc7fbfcb787c7bffb4fafc7fcfbffaa8157b1c20fffc7fbcfa99082a7b579920b57a87a13281f8d78ca,0x10101014118078fffc98797cffb4787fffbfc7afc899302a78d7fcfc7fbffb7cff847b7ff8afff9fb9192280ffd31922857b0f9928b2785790a,0x1809401e014118078af997fa7fb7c11ff84fbfcfffc78fbcc7ffffb7cff847b7ffcffb4787ff8af997fa399082a7b5799302a78d7a128b1f8579922857b0f94b,0x1410e01c01807bfc7ffcfb7bfcfffc78ffcc7f9ff87c7cff9ff87cfc7f9ff8213281f8d7a128b1f857907,0x3e04002e81f1804c32ffd7fbcc3affd7fb4c3b7fd7fafbcc7fb7faf8ffa07997f87fa0f997a10829fb5799082a7b57948,0x4103e1c01804ac37fd7ba404b7fd7ba7bfc7fcafb7bfcffc07b7bcc7ffffb19207fd7b099202d7b0ff8ffa97a1f9928b27857f8ffa1781f9920ffd7a819082a7b5790c,0x4103e1c01807fcbffc7837fbc7fb7cafbcc7ffffb19202d7b0f9920ffd7a87bffb4f847fbffb47acfa128b1f85799207fd7b0f8ffa1781ff8ffa979a799082a7b5790c,0xf01411409801c078ffa1781cf87fa1789cfbfc7ffcfafbfc7ffcfb19207fd7b099202d7b0f9920b57a8799328278d799082a7b579920ffd7a814a,0xf01411409801c078ffa1781cf87fa1789cfbfc7ffcfafbfc7ffcfb1920b57a8799202d7b0f9920ffd7a819207fd7b0a13281f8d799082a7b5794a,0x1c07bcc7fb7faf87fff94f8a1882d7b97fcff87c7fba1a93d7830aa31c7d0b93951cb27a87ff87f94f8b2c4a5793f849,0x160100c17fa2f8b7fcffbc7fb7c12a7fd78b4ab41d78bffcffc7f8f808194fd7fa3039ffd14a3884a57c1fa1a93fd030a1a93d7830aa5309479b90982a7fd7fffc7fbcfb7ff87fc978a80a51fb97b921fb57a83b2c1d7ca7891,0x100391b057ca2a1d280bf932a51c317b8843,0x1002a31c7d0b921a93d7830a1d280bf93043,0x8010010982a7fd7bb2c1d7ca7fffcffc07ba1a93d7830aa5309479bffffc794f8a80a51fb97887,0x10021d280bf932a51c317b8842,0x10021a93d7830aa51c317b8842,0x1002a51c317b8a1d280bf93042,0xe0180787cff97f8fc7fbb7afcaa51c317b8fffcff9478fffcff8c7821b395782f90982d7ca7887,0x800e01078f81007ffcff8c787ffcff94789950b24fa87c3b7faffa144,0x9f01c010008797fa479fc4bfff87b7c4fffb87b3931c5782a7c7cbb7afffc4bffb7faa1882d7b97a1b395782fb0d14aa7c1909,0x1f01b01c09004b43ffd7faffc07f97c8cc7bffb07af87f90ffc4fc7cb2fbffa1a93d7830fc7cffbb7821b395782fa1882d7b97909,0x802818bd7c2130994d7c22b929c578324918357c20b8982d7c24b039c5794a21d2cb17b8847,0x80219578348aa1bd7830cab039c5794a21d2cb17b8a1a93d7830845,0x1003092457ca9b929c578323951c2a7b02818bd7c2141a93d7830845,0x10021a93d7830c1a93d7830842,0x80301b957c24a1882d7b94a1d2cb17b8843,0x80219578348aa1bd7830cab01b957c24a1d2cb17b8844,0x9f0180395301c7a2b0d2994fa43951c2a7b030a94c27d1fffcffb87b78f87fa4f9a1882d7b978c7,0x8021d028cf93a19578348aa1bd7830caa1d03397c8844,0x1001019c07c7cfff8fba018bfd4f93021cbd7f90879ca7d7949a033ffd09920b2ffd07c7cffbffb0817d27c9fa1a93d7830b95281c7a33951c2a7b030957c24a9a918b57c278cd,0x1801007fc4b3ffafb95301c7a2a1a93d7830b951c2a7b07ff87f94f8ffffc3fb4ff8f87fa4f9b021ffd7b930a921ffd421882d7b9788a,0x8021d028cf93b95281c7a321857b9348a1882d7b94844,0x830c00e01007c7cfffbf8fc7cff97f8a1ad7b9030a1882d7b97a1b395782fa1a93d7830906,0xc00e01007c7fbfcff8fc7cff97f8a1d280bf9321ad7b9030ffcc7f97f8a1882d7b97a1b395782f8c7,0x80219578348aa1bd7830caa1d03397c8843,0x8021857b9348a1882d7b94842,0x1c07bcc7fb7faf87fc797f8fc7f87cffbf87fff97c0fff87f9478a1882d7b97b2cc25793faa51cb17b8848,0x1801002190b2ffd021a93d7830b05391cfa43929c5783221882d7b97885,0x1801002190b2ffd03931c5782a21882d7b97883,0x1801002190b2ffd021a93d7830a1882d7b97883,0x10b00800b21002018bfd4f929a3097fd3fc7f84fbffb951c2a7b01920b2ffd021a93d7830a8193d7c20947,0x10b00800b210029a3097fd3fc7f84fbff9920b2ffd021882d7b97a1a93d7830a8193d7c20946,0x18010021a93d7830a190b2ffd021882d7b97b931c5782a084,0x8021882d7b94a1d0b2cf90042,0x10b00800b21002018bfd4f91920b2ffd029a3097fd3fc7f84fbffa1a93d7830b951c2a7b0146,0x8021882d7b94a1d0b2cf90042,0x1803951c327a821882d7b97842,0x18021a93d7830a1882d7b97842,0x18021a93d7830a1882d7b97b951c327a8043,0x800b21002018bfd4f97ffc7cfbfb21a93d7830b951c2a7b07ffcff8c7832993d7c279920b2ffd00c7,0xe018007c7ffcff8c787ffcff9478fbfc7fb4faa1882d7b97a1a93d78308c5,0x10007c7ffc7fb4faa1d280bf937ffcff8c787ffc7fbcfb21882d7b97885,0x1807fcc7faff97ffcff8c787ffc7fbcfb21882d7b97a1b395782f845,0x1f01e008000f9807ffc7fc8fb787fc797f8f8f87f9c797878ff9c794b3afc57fa21a93d7830a1d13b0fa8147,0x18021a93d7830a1882d7b97b951cb27a8043,0xf98030d2994fa421d13b0fa8082,0xf98021a93d7830b05391cfa421d13a8fb0083,0xa000f8807c7cff8ff821d13a8fb0305391cfa43929d278379920b2ffd021a93d7830a818bd7c210c7,0x100080305391cfa421d13a8fb01920b2ffd021a93d7830a818bd7c21085,0x7c00f8a07c7cff8ff8391b057ca2a818bfd421305391cfa421a93d78308c5,0x8007c1002818bfd421305391cfa42190b2ffd021a93d78308c4,0xa000f8801920b2ffd021a93d7830fc7cff8ff83929d27837a1d13b0fa80c5,0x7c00f8a07c7cff8ff821a93d7830a1d13a8fb0391d7834a28c4,0xe00807c7fff8fc8219578338ab0d2994fa430a944a7d1a1b395782fa1882d7b97a1d13b0fa8087,0x7c00f8a07c7cff8ff82818bfd42121a93d7830a1d13b0fa80c4,0x8021d13a8fb02150b1cfa82151c8378a843,0xf98021d13b0fa8081,0xf98021a93d7830a1d13b0fa8082,0x79000807ffc7fc8fb9920b2ffd021a93d7830a1d13b0fa87fcc7fbffb10ffa1fa878c6,0x100080391b07d4a2a190b2ffd021d280bf93083,0x18000fa1a93d7830a1d13b0fa8082,0x10180f90008021a93d7830fffc7fbcfb7bfc7fb4faffff80f94ffffc12f8b7b929d278379920b2ffd021d13b0fa8108,0x10010187c00ffffc7fbcfb7ffcff9478a1a93fd030b91d7834a2fbfc7fb4faa1a93d7830906,0x1000807fffc4ff88219578338aa1d13b0fa830a944a7d1fffc7fbcfb21b395782fa1882d7b97887,0x10007c00ffffc7fb4fafffcff8c787ffc7fbcfb21d280bf9321d13b0fa80c5,0xf98021a93d7830881])]),(27,20,[(566,E1182Graph.startAt 21,[0x1807900080787fc794f8ffcc7fbffb10ffa1fa879920b2ffd021a93d7830905,0x100080281d7b9420a190b2ffd021a93d7830883,0x18000fa1a93d7830a1d13b0fa8082,0xf8803929d27837fc7fcfb3fa8817d27c9f9920b2ffd021a93d7830ffffc797c8ffcc7fbff8087,0x10387c00ffffc7fb4faffcc7fbff821a93d78308c3,0xc08807fff90f84fa1b395782fffffc7cf80a19578338aa1a93d7830fffc7fb87b7fcc7fb7faa1882d7b97888,0x10021882d7b9421c037d138a1d029478b843,0x10021d028c793a19578340aa1d03397c0843,0x10021a93d7830a1d13a8fb021d03417b8843,0x10021a93d7830a1d2c317b8842,0x8100f9007ffcffc0fb9920b2ffd07c7cffbffb0817d27c1fa1a93d7830f87fff9478fffcffbc7b78ff997facc2b4a578bfb929d27837a1d13b0fa80cb,0x1c088100f9007cfbffc2fb7c7cffbffb7fc07cffb8b929d27837fcffbb7c2ff87fcf94788817d27c1f90ffa1fa879920b2ffd021a93d783090a,0x7c100303ca57947fc7f8fff84a9a3097fd3c2b7d278bfb91b057ca2a809d27b97a1a93d7830a1d280bf93088,0x801007fffc794f8ffcc7fbff87fcc7fbffb10a281ffd7a1a93d7830909a827fd7a920b1ffd7a918b27fd7888,0x107c10029a3097fd3fcfc7fbffb2809d27b97a1a93d7830a1d280bf930c5,0x1000801920b2ffd021a93d7830a818bd7ca121d13b0fa8084,0x10007c080391b07d422a818bfd4a12190b2ffd021a93d78308c4,0x10008040f8497d7ffc7fffbfcb780fffa3f9b8a1ffd782a1b395782fb092a1ffd4a1d280bf9321a93d7830888,0x1f01e017018016000f9007878ff9cf921d13b0fa81c2,0xf8079f0001fcfc7fb87b32d391cfa4102,0x79e00017fcc7fbf837ff87fcc78fc7cffbffb7878ff9fc93091ffd4aa280a7fd411a1d13a8fb032a391ffd421d280bf9310982a7fd7bb2c1d7ca78cb,0x1c0100787fcf97f8fc7fbb7acffc7cffbffb780fff9cf9280a7fd411f87fcf9478a1d280bf9310982a7fd7909a827fd7bb2c1d7ca7aa5309479b88b,0x10021d13a8fb02a51c317b8a1d280bf93043,0x10021d13a8fb02a51c317b8a1d280bf93043,0x10021d280bf9321d13a8fb0042,0x7c1f01e017018014000f9007878ffa4f9a1d13b0fa8202,0x9f000f9c000d9007ff87f9478a190b2ffd07cc3ffb7faa1d13b0fa8184,0xd9f000f8019007cfc7fb87b2190b2ffd021d13a8fb0143,0x10021d280bf9321d13a8fb0042,0x8021d148378aa18d7cab8121d0b2cf90043,0x8021d148378aa18d7cab8121d0b2cf90043,0x1e01f00c000f9807878ffa479a1d13b0fa8142,0xf98021d13b0fa8081,0xf98021d13b0fa8081,0xf98021d13b0fa8081,0xf00078e000f8807c7fc87f8fa1d280bf9321d13b0fa8143,0xe01000078801920b2ffd07c7fcf8ff821d280bf9321d13b0fa8104,0x7c00f8e07c7cff8ff821d280bf9321d13b0fa80c3,0x1000802190b2ffd021d280bf9321d13b0fa8083,0x18000fa1d13b0fa8081,0x18000fa1d13b0fa8081,0x8021d0b14fa821d13a8fb021d148378a843,0x78f00e00b000f8807c7fc87f8fa1d280bf9321d13b0fa8183,0x7c00f8e07c7cff8ff821d280bf9321d13b0fa80c3,0x7c00f8e07c7cff8ff821d280bf9321d13b0fa80c3,0x8021d13a8fb02151c8378a842,0x10021d280bf9321d13a8fb0219578340a843,0x10021d13a8fb021d2c317b8a1d280bf93043,0x10021d280bf9321d13a8fb0042,0x10021d30947aba1d13b0fa8042,0x16000f9701007ffcffc0fbfffc7bfb487cfbffc2fb0817d27c1fa1d280bf937fff8c7c87997fa0fa87a1d13b0fa8108,0x107c1000747f87c797c8fcffffbc7b7cffc3fb7fa1d13a8fb02990b27fd7a1d280bf93106,0x10021d280bf9321d13a8fb0042,0x130249947d3caa31947d3b024c39fd14aa3439fd1044,0x10028209947d3b0a29947d3a820c39fd130a2c39fd1044,0x10028209947d3b0a29947d3842,0x10028209947d3b0aa1947d3a820c39fd130aa439fd1044,0x10028209947d3b0aa1947d3a820c39fd130aa439fd1044,0x1c0407bffa4f8f87fcf9ff97cff87c7fbf87fff9fc97ff87f9cf930aa1947d3b0aa439fd120902d7b9fb2c4a579bf849,0x7ff87f9cf97ffcffc07bf87fff9fc930a29947d3b0a2c39fd12810d27b9fcac35279bf807,0x10020d281479bb0aa1947d3a0ad7b984130aa439fd1044,0x10030aa1947d3b0aa439fd120d281479b843,0x10020d281479ba0ad7b984130aa439fd1043,0x10020d281479bb0aa1947d3a0ad7b984130aa439fd1044,0x100285210c79baa5309479ba820c39fd12a357b98c1044,0x2007901ffcc7fbff87cffb47bfffcffffc1fb7fcfb47fbfb0a9bd7ca12a130d7b9fa85210c79b8c7,0x100285210c79baa5309479b842,0x100285210c79baa5309479ba820c39fd12a357b98c1044,0x800f81078c07cf87f9c797ffc7fb4faf87cff9c791950b2cfa0104]),(458,E1182Graph.startAt 22,[0x1a000f900787fff9fc97fffbc7b4ffb42ffb97a7cff87fbfc2810fa53f9fcffffbfc07ffcffc07b997a80fd27997828fd2790982a7fd7aa5309479b8cb,0x801078f81007ffcff8c787ffcff9c791950b24fa87c3b7faffa104,0x419e00b61007bffc48ff87fbc887fa79920b2ffd07bfcffc07b1947d2f8b7995280c7a3106,0x100195280c7a3395280c7a31952428fb03952428fb0044,0x100195280c7a3395280c7a31952428fb03952428fb0044,0x100195280c7a31952428fb0042,0xf9e048b82d7947b0a1bafc5139a0b2fc5030a1bad479411d78348ab9524b0fa849b145782f887,0x10028509947a3b0a1bafc512818d27b9430a1bad479044,0x10030aa457b9930aa439fd12820d1fc13843,0xe80f9f0006c129cfd7b0fffcffc07bb0a1bafc5139a0b2fc5030a1bad479392578348ab9524b0fa8107,0x1801f00079007cc37fbffa9920f857faa101ffd378fcfc7fb3fab0a1bafc51787fcf9ff97ff97fa3787bcb7fc7fafffcffc07bfff87f9cf97ff87fa4f929930d7c27a0902d7b9f90d,0x180101a7fd4f8cabb7c57fa49937fd47a7cffc797f87ffcffc07bb92578348aa11d78348ab0a9bc27d139d280c7a330a9bd7c2139257cab00a810d27b9fb04a7951fb84d,0xf98003e1c01018ffd4fa787fcf9ff9192280ffd37cffb8fc07997828fd27997a7830fa901fd0fca7b0197fd4fa7b7fcf9c794ac30d793f990a7fd782b9d2428fb0395248378aca013d7b0fc11b0d7caf90f,0x1c07bcc7fb7faf87fc79ff97c7f87cffbf87fff9fc17ff87f9c7920902d7b9fb2cc2579bfaa53094f9b848,0x1f00f9801920b2ffd039a578340ab9aa457830b92578348ab92a4d78308c5,0x1801001920b2ffd039a578340ab9524a8fb020902d7b9f884,0x1e07b7fcc1ff930d2994fa3b0aa4b9fd14131ffd07ac0c82d79bfcc3b7fd7fac231bd782fa0902d7b9fb1a947d7fa049,0x1f01804131ffd07ac231bd782fb1a947d7fa1920f857fafc7f87fbfcfffc7fc87b9018ffd7fa20902d7b9fb0d24a9fb9089,0x1f014090018010987fd7fa4c7bffb07aa118b2ffd07cfc7fb3fa997b0a7d2ff87f98fa17a092857b9fa0902d7b9f908,0x18008030aa79579bb0a1baffd139d280c7a3211d78348ab92578348ab9257acb082809bd7c21087,0x41180980787bffa478fbfc7fcafb3afb0a7d7c411cab7fd04149fb52f830aa197fd3b92578348a992578348aa80d7b9c212809bd7c213049bd7a4110982a7fd7a092857b9f8cd,0xf00a00b018008194fd7fa4131ffd7fac0839d7acffc7cffbb7879f8794a78a809bd7c21392280ffd37c7cff9ff83920b2ffd07c7cffbff830a1bd7ca9211a80ffd32118b2ffd02a130d7b9fa0902d7b9f90f,0x1c01000807cf87c7fb8fc7b7cffbafc7cffbb78101fd0fca7a809bd7c2130a13d7ca9b920b57ca830a13fd4a9990a7fd782992a7fd7b0b9d2428fb00cb,0x1f00f9801920b2ffd0392578348ab9257b0ca839aa4578308c4,0x21c003603e1804131ffd07afcffb87c0f90987fd7fa7cf87c7fb8ffc37fbfcafcfc7fb87b197b0a7d2fb0a57b9ca92809bd7c217c7f84fbff992a7fd7b0990a7fd782a0902d7b9f94d,0x1418b00a01409c0180329947d7fa192a7fd7b0fbfc7cf87b7bfcff8c787bfc7fb4fab920b2ffd02118b2ffd0197b0a7d2ff9f8794a78fc7cff9ff87c7cffbff87990ffa4f820902d7b9faa130d7b9fc131ffd7fa98f,0xf83e1807c7f84fbfb7cf87c7fb89920b2ffd0190a7fd782901fd0fca7b9d2428fb0395248378ab950b24fa87ffc7fb4fa992a7fd7b08ca,0x418e00c0fbffc78ff87c7bffb7fafbfc7ff87b411cab7fd04149fb52f83920b2ffd07bfc7fb7fa992578348a99257acb082092857b9fa0902d7b9fc990357c278cc,0xf01809801018cfd7fa7cfc11fb0790982a7fd7bafb0a7d7c4149fb52f8411cab7fd03920b2ffd07bfc7fb7faa80d7b9c21192578348a99257b0ca8787bffa478c22b9d7837a092857b9fa0902d7b9f8cf,0x419f01807bfcffc07b1920b2ffd0197b0a7d2fa9f9432578f87f98fa17a0902d7b9f8c6,0x419e01807bffc48ff87bfcffc07b29f9432578b920b2ffd0197b0a7d2ff9f878fa14a118b2ffd020902d7b9fa092857b9f8c9,0x1f00f9801920b2ffd0392578348ab9d2428fb00c3,0x3e1807fcc7fbffb192280ffd33197d2fc27fffcff8c7820902d7b9f885,0x1c000f83e1807fffbcf847ffffbc7b4f990a7fd782901fd0fca7b9d2428fb0395248378a992a7fd7b0907,0x80219578348aa1957b0ca828509947a3b0d29947a3b05491c7a3845,0x10028509947a3b0d29947a3842,0x1f180192578348a99257b0ca83054a1479ba80a439fd130aa439fd1085,0x10030d29947a3b0aa439fd12850a1479b843,0x10028509947a3b0d29947a3a80a439fd130aa439fd1044,0xf9801007fb47fbfca9932ffd7fa7fffcf9c79197828fd27b0d29947a3ffcc7fbffb7ffcffc07ba810d27b9f992028ffd78c9,0x180100787fff9fc91932ffd7fa7fb47fbfcaffb7c79fc97cff87fbfc197828fd27fffcffc07bfcffffbfc079f97fa2f81018ffd7fa211828ffd7a0902d7b9fb0d2429fb908d,0xf010000680f83e1807ffb7c1cf97b7fa17a9f990a7fd78299327fd07a9932ffd7fa197828fd27992a7fd7b0992280ffd37ffcffc07bfffcff8c787ffcffc37bfb7fcf9c7918c,0x408700807bffc7fb787bfc7fb7fa9937d2782f99082a7fd4995248378a8c5,0x1f00f9801920b2ffd00c1,0x180780f98008030aa79579bffcc7fbffb192a78d07b787fc79cf9197fa0fa879920b2ffd0146,0xf980280d7b9c212118b2ffd02092857b9f883,0x1c003e00f9807fc87fbfc0ffc37fbfcaffb7cf9fc17c7cffbb781920b2ffd0190a7fd782992a7fd7b0907,0x8001f18020fa817d1ba80d7b9c21192578348ab0aa197fd38c4,0x80195248378a9950b24fa8042,0x1c08078361801007cfbffb47af878cffbf97fffc07bcffaff8979fc90987fd7fa7bfcffb7c2b0a13affd1fcfc7fbb7830aa79579b90fa81fd27997a80fd27a19578340ab05411cfa3992a78d07b1920b2ffd02810d27b9f950,0x1e01c09201809001807992ffb78a7990ffa7a87992ffa7b0fcfc7fbff87cfc7fbffb2092857b9f9920b2ffd0192a78d07b7990ffaf822810d27b9fb092d27b9f98b,0x1c090001f1807cffbb7c2ffcfbffb47ab0aa197fd3a0fa817d1f997a80fd27a80d7b9ca1192578340a997828fd27f847ff9fc9109])]),(33,27,[(177,E1182Graph.startAt 23,[0x1802092857b9f841,0x1f18039a578340ab9a57b0c28392578348ab9257b0ca8084,0x18801c000f800f87fcf97f8fc4bffb7fab2bca579c7fff87f9478fcff87c7fb90a1f857fafff87f9cf93920b2ffd7aa5309479b949,0x1f01c000f9007ff87f9cf91920b2ffd02a5309479b903,0x809a01c01007990ffaf82109a827fd7f87fc79fc9787fcf97f8a80a7fd411fc7bfcffb2fc7cffb87b197828fd279920b2ffd040bfd2782f90982a7fd7aa5309479b90c,0x1018809009410079c010003e7c7bffb4fafbc37faffa780fff9fc97cffb47bff992280ffd3197fa2f8b79920b2ffd07c7b7fbcfaf87fc79cf9197828fd27aa5309479b99082a7fd7a0c,0x10088080f80b88490280d81f0019f0049180840787f90f9a7f810ffa7f9909a7fd782fc7cfff87bfc7b7fb9faf80f91ffa7fcfb7fb97af918b27faff87f90fa1ffcc3ffb7faf87f98fa17fc4bffb7faa190b2ffd0387fc7a4f8b87fcfa478b01947d4fa39aa47d7b0b92a4fd7b0b52,0xb80f80994000d9f0000900084a0997fd782fc4bffb7faa118b2ffd07c7f87cffb90a1f857faf80f997fa7fbfcffc7fb392a4fd7b0fff87f9c79797820f9ffcc3b7fd7fa88217fd7f9a4c,0x8000b80a90180f9009f003e7ff87f9cf94131ffd07af879ffa4791018ffd7fa7cc3ffb7faf87fa17f9c2109ffd782fbffffc27b7cff87c7fb30d2994fa3b0aa4b9fd17ffc7fc87b9020ffd7f9fcbfc37fafa0e,0xb80f9401f01801002097d2fb9f997b0a7d2fa118b2ffd07ff87f9cf9787fa0f997f80f997fa7cc3b7fd7fab0a13ad7f9988,0xf004100198000f90280b81f100180fc7b7fb9faf918b27faff80f91ffa7ffc3ffb7cafc7cffffb810a07fd7f9a0997fd782fbffcffc78fcfc7fb87b7bfcffc7fb21a978d07b39aa437fd0fc7bffb4faf918ffaf822809ffd421301947d4fa1978b27d2fb927d37ca8a190b2ffd0780f997fa7a94,0xf001f0801809001c010183e7c7b7fb9fa90987fd7fa1018ffd7fa7c7bffb4fac131ffd07aa097d2fb9ffc7cfff87b990a7fd782ffc3ffb7caf80f997fa7a109ffd78299027fd378fcfc7fb87b197828fd27997b0a7d2fb0a57b9ca97cffffc3fb210829ffd7a12,0x801c000e81f080980f87fa1789f9021ffd7f8ffc3ffcfb2b021ffd4797c7b7fb9fab9aa4357f8a11b0affd799327fd07afc7fffc87bc9902d7c0ffc7bffb4fab9aa437fd0fffc7fc87ba118b2ffd0392a48ffd310982d7ca790a02d7c9f991]),(847,E1182Graph.startAt 24,[0x18010080e80a8801401c010190018083e7bffac7cb7fc7fffc87bfff87fa4f9307c11fd7ff80f997fa7ff87cf9fc110987fd7fa7bffffc4fb7fff887c97990a7fd782f887a17f9ffbffffc27b2097d2fb9fffffbc7b4ff87fa17f8cffbc7fb7ca9907d27b0ff87fa17f9c787f8979a7fc7fabfcb7f87fa0f997aa313fd0f9a118b2ffd07fbcb47faffc7cfff87b997b0a7d2ffffcffb878fffc7fc87bfc7b7fb9fac131ffd07a9021ffd7f8a11b0affd79020ffd7f9a109ffd782ae2,0x18090280f9c0103980100fc7cfffbf8780f997fa7fbfcfff8fc7bffffc4fb2a130d7b9ffc7cfff87ba118b2ffd07fffcfc3fb7bfc7fb4fab978b27d2cf810fca7f9a178b1fd28101fd0fca7fc7b7fb9fafc7bffb4fa997b0a7d2fa10829ffd7aa1b0d7b979018ffd4fa1d3,0x1809f003e00f97000690019207fd7f8990a7fd782b0d29947a3fffcffc07bfc4b7fbffa9c5,0x819a00008069c01002810ffd41a7c7fcf8ff87c7cfff87b197828fd27992280ffd3192028ffd7b0d29947a3987,0x18002e00e98080f9e02810ffd421990a7fd782f87fffa4797c7bffb4fa9810ffd4fa7cfc7fbf80a11a80ffd37ffcff8bf87fc4ff8fb87ffcffc37b997828fd27c901ffd378aa130d7b9fa11828ffd7fb7f997aa798f,0x819a00009c01007c7bffb7ca90982a7fd7a810ffd421fc787ffcf8fc7cfff87b197828fd27b0d29947a3b0aa439fd12129f8d07b211a80ffd3211828ffd794b,0x21801809007bff8fcffc7bfcffc7fb7cffffbb7afcffabfb7ffcfbffb47afcfc7fb87b7ff87cfc78b0a13ad7f990fa81fd27a19578340a997828fd27992a78d07b7810ffa7f990d,0x1009e00410511001081ffd2fa18902a7fd7fbfcffc7fb7bffc7fcf8fbffffacf8fffbfcb47aa190b2ffd02897d27b9f90fa81fd27fcfc7fbffb7ffcffc07bffffbc7b4f992a78d07b4118357ca7a1a978d07b30a1bad7f939aa7fd40b2990b27fd7f918ffaf827929ffb78a154,0x1809c01007cfc7bfb787bfcffc7fb7ffbfcb47affbb7fcfac7bfcfff8fc7cfc7fb87b30a13ad7f9997828fd2790fa81fd2790f829fd279978b27d2f997b0a7d2fffffbc7b4ff8f87f9cf9192a78d07b7810ffa7f9a1957b0c280d1,0x261c00818361007c7cfff87b7997a0fa87f9f97f8af879907fa7f8ffbfc4ffb2fcffffc3f87ffbfcb47a997a80fd27997828fd27fffcffc07ba81920ffd7aa10b57b9fb0d229479b94d,0x18001f1809007ff87cfc78fcfbffb47a997828fd27fcfc7fb87b20fa817d1faa78b17d1b992578340a907,0x591e01868407bffffc8fc195028cfa419503427c8903,0x1e010001f180100fcffc78bf82a78b17d1ba820997fd7997828fd27b0a57b9ca97fffbc7b4f99257b0c28147,0x8020ad7c98392a0d7b9b492a50b14f9ba0d2814f9b844,0x14118001f1001c0086fc7fffcb7bf8f87f9cf97bfafca7f8ffffabf8cfa0fa817d1ffcffbfc0f87bfaffa348ffbca0f82ffc7cfff87b992037d4789978b27d28307c217d1faa78b17d1b99257b0c287fffbc7b4ffc7b7f9bf97c787f9cf9197828fd27992,0x8020d2814f9ba0ad7c98392a0d7b9b49043,0x18080f80b9c01007c7cfff87bfcfbffb47af87fcfa7f9197828fd279817d0fc27b0a1bd7c292129f8d07b210829ffd7aa130d7b9f949,0x1809807ffbfcb47aa11a80ffd37cfc7f9b787ffcffc07b90982a7fd7aa10b57b9faa130d7b9f887,0x1a00858078401801007c7fcf8bf87927987f8ac101cfd378fffbfcb47ab0a1bfd4297ffcffc07ba129f8d07b21a978d07b219280ffd32a130d7b9fb9a0b57c2f98b,0x1601801007cfc7bfb787b2f997fa7997828fd27fcfc7f8bf82129f8d07b211a80ffd32a130d7b9f8c7,0x2e1500a01801c01007b7fffa3f97fcc7f8fb87c7f8cfb87fc7cffbf809810ffd47a197828fd27fffc7fcb7bc101ffd378a11a80ffd32810ffd4a1fb7f997aa7aa130d7b9fa11828ffd798d,0x1401800360a01000e07c7cffbf80fc7fffbcfb307c11fd7ffb7affa7b9281920ffd7ffcc7f8fb81937d2782fb9ab0d7c27992287d78b7c7fb7fbfcfc7cff8bf84101ffd378fc7f8cfb879810ffd47a7c7f8879cffffc7fcb7b99082a7fd7a11a80ffd32a10b57b9fb92a7fd7b0aa130d7b9ffb7fa179af996,0x1001009807bfffc7b4ff990f82cfa7bffc4f8fffb7fffb97ab92a7fd78b211a80ffd37c7cffbf8098d0294fa42a130d7b9f8c9,0xa40c00a01001800811cfd47a7bffcfaffa7b7f9279affc7cff8bf87c7f8879cffc7fcffbfb211a80ffd32a10b57b9ffb7faa793faa130d7b9faa1b0d7b9794b,0x10020d281479baa50b1479b842,0xc11029809001c0160100922327f97b9faf887a1ff97fb2f997fa7997b0a7d2fffbfc7cfab7cffb7fbfc7bffffc4f8fcffffb3f97cffff947849f8317d7c7cffffc37bfcff87fc7bfffcffc37bfffcffc07ba19028ffd7a17828fd1f98902d7c2798a2857c17aa130d7b9fa13,0x79c07cbfffb7c29920b2ffd043b24d782ff80fff9fc9190a7fd782c3b4a5782fb092ffd49a2a5309479b997fa2f8b7889,0xc09000079c01920f857fa9920b2ffd03092ffd49a307a19457bfcffc3fb7f99087fd7fa106,0x1c00079001920b2ffd02a5309479b8c2,0x1010f83091ffd4aa7cffc3fb7f98907fd4fa2a5309479ba85210c79b885,0x100285210c79baa5309479b842,0x3600790183e1007cffc3fb7fa85210c79baa5309479b997fa2f8b7944,0x78039c0140787fc797f8fc7f87cffbf87f90f9ff90a1f857fa9920b2ffd032cc2579bfaa53094f9b907,0x8004000d81f00580994000780f8019f00c09000821ffd7f9329947d4fa32a13fd4f9f9f8b17a2ff87f90ffa3fbcc7fb7faf87f90fa1ff978ff9a78787f90ff9c787f90f9a7fa78b179affc4bffb7fa9920b2ffd010a1f857fab4e,0x1f00171c083a00b80798014010183e00f9017cc7ffbf837cbfffc783329fd27b9410a1ffd7a87878ffa4f97cfc7fb87b7c4fbb7faffa179afb0fa118b2ffd07cc3ffb7fa9978b27d2fb9b245782ffbcfc37faffcfbffc07b1920b2ffd030f,0x1701f010100b98000f8c09001020ffd7f9ff87897f9c7c4bffb7fab092ffd49a7b7fcfa3f978907fa7f9fb7fcf9c797bcc7fb7faa118b2ffd03021bfd47910a1f857faa0b,0x1801f01400079c01002118b2d7f8787f98fa179920b2d7f82118b2ffd01920b2ffd0185,0xf000100f94018001f1e01c090010a07fd7f990987fd7fa2190b2ffd07bfc7b7acfa1a978d07b7f8798ff94fbfcfffc787909f87fa2f978b279afa09029ffd7fc7bffb4fa98902a7fd7fbfc7fb4faa118b2ffd07978b1fa2fffc3fcb7fab9aa457837a09281ffd7f87f98fa179892827fd7a54,0x1400f000f98003e00b9e00171c0900329fd27b947f87997f8c90a07fd7f9ff87a17f8cfcffbf8c781920b2d7f810987fd7fa32a7d1fc13fbfc7fb4faa118b2d7f82118b2ffd0190a7fd782a8c,0x1f00070818810068079c01b000614019230affd7cbfb7fac7a780fff9fc17c7fb4ffb87c7fbb7acf9920b2ffd0190a7fd782aa53094f9ba88,0x8080b80780f82e1400009f003e16008190010987fd7fa3092ffd41a2109ffd782909a7fd7a81018ffd7fa190a7fd78299230affd7fc7cffb3fafc7bffc87b1920b2ffd030a,0x1f000f83e180140100190a7fd7829920b2d7f8787fa1789f9920b2ffd0184,0x818079c01808807c4bffff8310fa81fd27a978b1fd279978b27d2fa19578348ab05491c7a3a1957b0ca87c7bffb4fa9920b2ffd0149,0x1819808e00f000783600f83e01702e0261c08800067c7cffb87b197fa0fa87992a7b57f8992028ffd7fbffc87a7f990a7fd782cab42578bfb884257acffc7cffbb787c7bffc87b7878fc9c797b7afb9c791978b27d2f997a80fd279920b2ffd0192280ffd3197fa2f8b7b91,0x1008b00810260061c008002e0078171601c0807100192028ffd7fc3fffb7ca9978b27d2ffc7cffbb78192280ffd37c7cffb87b1920b2ffd0197fa2f8b7b88,0x819c00079808807c4bffff831920b2d7f820fa817d1faa78b17d1f9978b27d2f992578348ab054a1479b99257b0ca87c7bffb4fa9920b2ffd014a,0x1c01808e00021818f000e8c003a08183e00f98002e00b9e01c08260807fbb7fc7caffc87fc7b8fbfcffc3782129ffd7b0fab7997fa3909a827fd7a921fb57f8909a7fd782a11828ffd7887c91fd7c787c91ff8c7bfc7fb4fafc7bffc87b1920b2ffd0211a80ffd332fb927d7c1978b27d2fa17a80fd1fb2293fd7f99810ffd4fa4d4,0x1300b8801c08f01a000781b10008183e00f8817c4fffbf837990f87fa2f997a2fb0ffc7bffb4fab9b24fd07aa118b2ffd07c7bffc87b1920b2ffd07c7cffbb78211a80ffd31978b27d2fb4b,0x8182602e1c000603e160180192a7b57f8ffc87fc7b8fbfb7cffc29920b2ffd07bfcffc3787c7cffb87b190a7fd782a07,0x1809c08f00e002e03a18180e8b000f83e1409807bffb7cc78787c91ff8c7878fc9c792921fb57f8990a7fd78299230affd7fc7bfcf87b7bfc7fb4fafcf87bffc0fffbffb4fab2fb927d7c1978b27d2f9920b2ffd01810ffd4fa32293fd7f9b4f,0x1501011c01701007faf997f8c98127fd4789018ffd7fa192028ffd7fb7fcf9c797ff87bfc78fcfbffb47afbfcffb47ab07c11fd239920b2ffd010fa81fd2790f829fd27a19578340afcffc3fb7fffffbc7c87f8907fa7f9950,0x1809c00079007fffbcff80fcc3ffff837cfbffb47a90fa81fd27a978b1fd279978b27d2fa19578340a9920b2ffd0108,0x1e01c00079007cffbf8c787ffbfcb47afcc3ffff831920b2ffd010fa81fd27a1957b0c282978b1fd279978b27d2f908,0xc09c01101011007ffcb3fac7fcffbf8c78190a7fd7a87fffc3fb4ffab17fa7f9f8f9187a7fffffbc784ff8907fa7f9fcffbc787fffc87bffc0fbffab7a7fb07c11fd23a978b1fd279978b27d2fa19578340aa1957b0c287ffc7fcb7bfafb7f9bf978f97fa079953,0x1600c00079700c083e00600f8171e00361007afb797a1bfcffffb3fa992280ffd37897a07c1f9920f857fab07a19457bfffcffc0fbffc3ffcf837cfbffc2fb7cfbffb47afbffc07a7f9920b2ffd07cffc3fb7f997a80fd27ffff8c7c87997fa0fa8799082a7fd7b11,0x401e01c083601b0078501c01007c7cfbfb7ffbfcfc787ff990b2ffa7a920b1ffd7fbcc7fffb0109fd27a87fc4bffff837bffcff87af87c10ffa3fc7fbf8cf87bffc7b4fafffbfcb47afffc7c8bf87cc3ffff8330927fd429c2b7d278bfb887d27ac7997a80fd279978b27d2f992a78d07b109a827fd7f990ffa7a810982a7fd7f992ffb78a2918b27fd7a91b0a7fd7a5a,0x15017004080180101f0191007fff87cbfc7c7fb4f9ff9920b2ffd0280a7fd391fbffffc4f87878ff9ff920817fd2f9c210357b9ff87f997c0fa129f8d07b1009ffd47a42b491ffd3fcfbffb47ab1a94fd47a20fa817d1f992578340afbffb2fa4fffffbc7c87fbfcffc2fb7bfcffb47a90982a7fd7a15,0xa615008681f101100787f9978c7ffff87cc7b997828fd27fb7c7f9cf97bfcffb47afcfbffb47ab07c217d1ba0fa817d1f992578340afbffb2fa4fffffbc7c87f8f87f9a791920b2ffd018d,0x1809c00079007fffbcff80fcc3ffff8320fa817d1faa78b17d1f9978b27d2ffcfbffb47a9920b2d7f8192578340a9920b2ffd0109,0x1e01c00079007cffbf8c787ffbfcb47afcc3ffff8320fa817d1f99257b0c282a78b17d1f9978b27d2f9920b2d7f81920b2ffd0109,0xc08c001f0a60869011007ffcb3fac7997828fd27ffffc3fb4ffcffc78bf878ff817a1fffffbc784fffc87bffc0a820bf9cf97bffc7cfb29920b2d7f8307c217d1ba878997d249978b27d2faa78b17d1f992578340a99257b0c287c7fff9b797ab27f9fb97afb7f9bf91d3,0x1a00409e00c08c001300780f8851400859007978ff9a78087941fd7a2098297fd798a17fd78298927fd7a87fffbc7c87a129f8d07b7bfcffb47afbffb2fa4ffc7fcf8bf832a13fd4f9fcfbffb47a9920b2ffd030d,0x1c01600361400c098100f83e1002129ffd7b0909a827fd7a129f8d07b7fc3ffcf837bcb7fffc29810ffd47a7b7fcf9c797887a17f9c280a7fd391fcfbffb47a887941fd7a3021bfd479217a80fd1fffff8c7c87fbfcffb47aa11a80ffd31920b2ffd032293fd7f999082a7fd7a53,0x1f05001d0c09e00780859001c08800587ffcab793ffffc887947fcfbffc07b209a817fd7909fd27a8790982a7fd7a92309ffd7f978b1fa2ff920fa9ff818a17fd7a87c7fbf8cf87bffc7b4faa129f8d07b407fbf9cf8bb7fc7acfa7ffc7c8bf87ffbfcb47ab091ffd42a1978b27d2fa17a80fd1fa1a978d07b2d5,0x3e00f9f01c09e000e7ffcffc07bb0d29947a3982,0x1f0c0013219578348aa1957b0ca8305491c7a38c3,0x10028509947a3b0d29947a3842,0x411c004080794017001f041fbfcffc2fb7bfcffb47af8907fa7f9a19037d478a978b1fd27fbffb4ffc03978b2fd7fa810ffd39a7bfc7cfb78219578340a9978b27d2f90fa81fd27a1957b0c287bfc7fc87b20e,0xc004084000d97000e90001f04188cfab17fa7c9fbfcffb47af8907fa7f9fbfaffc8fb7bfc7cfb78297b09fd24a19578340a90fa81fd27a1957b0c287bfc7fc87b28a,0x1f140013219578340ab05411cfa3a1957b0c280c3,0x4021d028cf9421d3094fac219578340ab05411cfa3a1957b0c28045,0x100011c00407bffc4ff80fbffc4ffb2fbffcfb47afbffcf8c7810fa81fd2798fa817d27a11d7b0ca8304c1251fba978b1fd27a9f8b17d27a11d78348ab04c1279d390c,0x1c01400402978b1fd279920b2ffd0192a78d07b219578340ab05411cfa3a1957b0c280c6,0x1400402190b2d7f8219578340ab05411cfa3a1957b0c282190b2ffd021a978d07b086,0x1900080192578ba83192578338affcc7fbffb7fcc7fb7faffff87c8fc10982a7fd79020b9ffd79018ba7fd790a029ffd78c9,0x1807fffbc7b4ffffc7fbcfb7ffc7cfbfb7fffc7acf8fffc7fb4fafffcff8c781810bd7ca7b212bd7c1f848,0x10021d028c793a19578338aa1d03397c0843,0x10021d028c793a1d30947aba19578338a843,0x10021d028c793a1d30ac793842,0x1c081f1007ffcffc2fbfcffc7b3fa90fa81fd2798fa817d27a11d78340aa9f8b17d27a978b1fd27ffff847bcfffff83fc4f8c9,0x100282190bfd32a51c317b8842,0xf81078e07ffcff9478a82190bfd30c2,0x71e008000ffc7fff94f8a82190bfd32051cb17b8903,0xf86c9007fffc17c8ffc7fff97c8fc7cffbffb7ffcffbc7b282190bfd32821bb17d0f928ffa7c1f81f8fbfa3218a857b178c9,0x18021882d7b17841,0x6c98021902d7b0fa1882d7b17882,0x10031807cfc7fbffb7c7cffbffb7fcc7fbffb218a857b17a1882d7b178c5,0x8200307c0807cfc7fbffb7c7cffbffb7fcc7fbffb282190bfd32190ffd7a821882d7b17906,0x1031807ffc7fbcfb21b02d78bfa1882d7b17883,0x1807ffc7fbcfb7ffcff9478fc7fffbfcb21b28578bfa1882d7b17845,0x10021d280bf932a51c397b0842,0x10021d280bf932a51c397b0842,0x10021d280bf932a51c397b0842,0x10390008306c1008c000f87c7cffc3fb7ffbffcfa7f9fc7fff94f8a1d280bf9321fafb9378a1ad7b1038fcfc7f93f8f81f90ffa7a08,0x10007c00f86c7fffcfbc7b7ffcff9478a1d280bf9321ad7b1038904,0xd01c010107c1807abfffa0f9f8f97fa2f9fffc907c0fffc3ffb7cafcfc7fb87b7c7cffb87b7c7cffb7b821882d7b17a192857b0fa18a857b1794a,0xd018090390010307c1c07c7cb7f83fa1882d7b17fc7cfffbf87abfa1f8b7fcffc79078fc7bfffcfafcf87f9478f80ffca791fbffcfa7f9fbb2ffa7c1a819357c20bafb7fa479bb7affa479a1baffd0fb218a857b179cf,0x8021d280bf932a51cb97b0842,0x8387c08301f7c7fbf97c8fffcffbc7b7bfafca379f900ffa7c1a1882d7b17a1d280bf93106])]),(32,36,[(427,E1182Graph.startAt 25,[0x11318386c07c01f1830e000f85c1087cfa7c1a850b1cfa12851c8b7927bfb7fa479fc7cff93f8a45,0x8302c87c0e000f86c0a081f150083fc7fcfbffb21afb797b8a1ad7b1038fc7cff93f8fbfb7fa479a1d280bf93286,0x8384007c18005c7c7cff93f890d029cfa4142,0x7c18018301f06c0e01838407bfaffa379fafbffa379fc7cff9078ffff847b4ffc7fbf97f8fc4fff93f8a1fafb9378a851c8b792208,0x1808d000318009307c1c000ffc7fff94f8fffc7c9078fc7cfffbf87c7f90f87cfc7fcfbffab239cfd07aa850b1c7a12851c0b7927cffbb7a7f90faffa479fbb7ffa7c9909a857c27a0c,0x1e01c01a00079001801014c32ffd7fbcc3affd7fb7ff8ff94f87ff8ff9cf810f9ffa2f818f97fa2f878f9907a7ffcfc7fbffb78f9187a7f90987fd7fa19087fd7fa18907fd7fa21182d7b8fcc3b7fd7fac3cb7fd7fac34bffd7faf8997fa7f81d1,0xe00801078f810028193253f8fffcff9478fffcff9c78fc3b7faffa144,0x1e021882d7b17a1082d7b9fb153984fa2b9d24317a831524b9fa808197fd7fa414af8d1fbb0d1cc27a838d144a7a8049,0x8518031524b9fa87c7f8fcffbffcc7fbffb21082d7b9fa1882d7b17885,0x18001f1f078794ff8bfa1082d7b9f909a7fd7a84a382d78b7b892857ca7c10affd3f9f87f98fa17b9d24297b039d31047a2cbc37fd7fafaf8fc1cf938902d7ca7b0d1cc27a849c0b5782f8ce,0x1c008500f8801007c7fcf9ff8a819327bd0b0a1fad478100a4fd3f9a8193253f8b9d24297b031382a79d4fc7cfff8fba0997fd7a8149,0x801c008530a1fad4782819327bd0b1382a79d4ffcc7fbffb7c7f8fcffbfc7fcf9ff8a0997fd7a821082d7b9f8c8,0x18039d24317a821082d7b9f842,0x1a01c001f180109a7fd782f98f817fa7f87f98fa17ff9fb47fa8c04b7fd1fbf897a9ffa7fafc0fcf9b789781ffa7f89fa97fa7f8f9ffa079109a7fd7a87cfc7fb3fafaff90c9fc7878ffa1f97ffcffbc787fcc7fbffaa1082d7b9fcc3b7fd7fa912,0x301f1803897d07ca7b9d24297b07ffcffc0fb7fcc7fbffb7fff90f9fc789781ffa7f897a9ffa7a1082d7b9f8c8,0x1807ffc7cfbfb39d24317a87ffc7fb4f9fffcff9478a1082d7b9fa1882d7b17846,0xffffc7fbfcb100a4fd3f9fffc7cfbfb39d24297b028193253f8fffc7fb4f9ffffbc7b4fa18a857b17ffffcf9c78fffcff947884a,0x318001f0811787c7fb4faf8fc7fb3f84ffc7fb3facffc7fab7bcffc7f8fc87bfc7fbb784ffc7fb2fbcfa1182d7b8fb121b87fd2b09a857c27b0982d7c27b8902d7c27b892857c27f8ff97c1f878ff9fc17878f97fa2f9f8f97fa079bb4c25782ff8f9ffa2f978f9ffa07978997faffa78997fa7f8156,0x1c01a01f001f180109a7fd782fc7faff8cfb892857c27b09a857c27b0982d7c27909a7fd7a8787f98fa17f8f9ffa2f978f97fa2f9f8f9ffa0794c3b7fd7faf8f97fa079b8902d7c27a1082d7b9fb9d24b17a814f,0x1811c01a01f01807bfc7cb7f87b7c7cbff87acfbfc178cb43ffd7faf8997faffa4bc37fd7facc7fb7abf8cc7fbfab78facfb7c1f8f8f97fa079f8f9ffa07978faf97a1cf87f897a1fcc3b7fd7fa990a7fd7a8190a7fd782b09a857c27b892857c27b8902d7c27b0982d7c27b121b87fd2a1182d7b8ffaf8fc9c79211a857b8f958,0x18021182d7b8f841,0x111c01a001f18019087fd7fa7b4c7fbffafbcc7fb7fa909a7fd782f897a9ffa7f89fa97fa7990a7fd7a84c3b7fd7faf89781ffa7f89f817fa7cbc37fd7facb43ffd7faa1182d7b8ff8997fa7f814e,0x50031811807c7cffbffb7cfc7fbffb7fcc7fbffb7897a9ffa7f89781ffa7f89f817fa7f89fa97fa7a1182d7b8fa11a857b8f909,0x781810807afbffb17a7afb7fb9fa180ca17fd7ffb3fc7faa78907ca7f9fc7fcfbffb7b7bffafc27bfb7fafc27fbb7c2ffa1920f854fa90fca07d1f98fca07d17a8193253f8fffc7fbcfb201937d3f8990ca07fd78d0,0x401900e008018000ffacf90ff9c7afc90f9fc48a9ffd7f948a97fd7f9f87fc79b7890a9ffd7ca7fbb7c27f87fb07fbfc27fb87fb7c2109a4affd018fca17d2f90fca1fd2f900fd27b9f90f9fca2f818f97ca2f81887d17ca79087d1fca7fc7fbb787ffc7fffbb787c7fffb3f87ffc7fbcfb7afc98f97c7fff98f84ffcff98fafc10aca1ffd7fcff90fafc7fff90f84f98aca17fd799c]),(578,E1182Graph.startAt 26,[0x19e01c01209029a0100a1882d7b179810ffd7fa08197fd7fa7cffb3fac7f87f90fa1fcbc37fd7faa18a857b17f818ffa7f97cc3ffb7faf87fff94f8c3b2ffd7ca18927fd782bac4a57937c12b8fd7a4b1182d7ca7b09a7fd402b0a1c7d7a81d1,0x68048038018059600079400009007ff87fb179c13affd0ca7810ffa7f9f818ffa7f978197fa7f8b09a7fd402ffcfb47fbffb4c7fbffaf9187fa7f8f9087fa7f9cc3b7fd7facbc37fd7fa9810ffd7fa21882d7b17bac4a57937a8f,0x1e01c00f810fa81fd27ffffb4f84798097fd4fa7fffbc7b4f98f8297d27fcff987fb47cffffc17bb0fa429d782a438fd17b43fb7facfa30a1c7d7a810f829fd27b8f9427d2fb11d7cab8218902a7fd7fffc7fbcfac8907fd7f9fbfc7fab7a38c2ffd17a0d3,0x1019601209811039421e01a00f81c0100f818ffa7f978197fa7f8fcfc7fff8bfcfbfff97c18f8297d279920ffd7a87ffbffc97c7ffc7fc8fbfb7cfbfc7830a1c7d7a87b7bffc4faf918ffaf822a339fd17c2a341fd0fbfb7c7fbcfaf8997faf823121bfd7a8218a857b17f8907cfff988197fd4fa1018ffd4fa7b47aa79bffb3faa79c7c3fb7facfa10f829fd27fb43ffaffa7810ffa7f9b8a9457ca7adc,0x800248079029e01601401001c0100fcffbc7b783b7c7facfa78197fa7f890fa81fd27fb7cffc07bf918ffaffa7b7bffc4faf9787f9cf8b8c2ffd17a218a857b17fcffffc17bfffcffb7c043fb7facfa18f8297d27fffc7fbcfa99087fd7fa7818ffa7f97918ffaf8218907fd7fa7b43ffaffa30a1c7d7a8295,0x1d0180901803f810f9ffa7fff8ff9cf82192857b0ffcfc7fb87b7cffb3fac7fcc3ffb7faf8997fa7f83121baffd078997faffa21902d7b0fb0982d7ca7fcc7ffb7b8433ca5782fb892ffd4fa10e,0x1a016000b8079f000098014010010a1f857fab121bafc504b43ffd7fafffcffc0fbfff8ffa4f87ff8ff9cf84bc37fd7facc3b7fd7faa1882d7b17a49,0x1a01601001e010181f7fffc3fb4ffffcffc07b7cff8fc7fbffffbc7b4fa0907fd7f9fcffbf8b787ffcffb87b18907fd7fa7cffc78b7810f829fd27fcffbffc7890fa81fd27b121bad47821882d7b1798e,0x1a01401f0180080787f98f927b0a1fad4787897987fa7c07fcf9b78b897d2fc27f87f98fa17a0997fd7a818927fd782fcc3ffb7faa1882d7b17fc7fffc8fbb1524b9fa87ff8ff9c784c3b7fd7faca3935782f94f,0x810011029e01801009401421002091ffd782f80fa17f9fffc3fcffb288197fd7fa7bfcfffc797c7fcf9ff8ffffc3fb4ff920f82ff990a1ffd782ffffbc7b4ffc7cffbffb7c7fcffbf898927fd782b09fd27a8421882d7b17b1203fd4f9fcffc7ffb910fa81fd27fffcffb4783897d2fc2798f8297d27a17828fd1ffcffffc3fb7cffc3fb7ff9787f9cf8a18a857b17a5a,0x1a09c004a05a1f010181f1407878ffa4f9210fd2fb9ff8907fa7f9a1902d7b0fa109ffd782fcfc7fb3f839aa437fd1109a7fd782fffcffb8fac9c02d78b7cc3b7fd7fab892ffd4fa7cc3ffb7faa0d,0x1809039801011a010301f7cffbc7b7ffcffffbf8949887fd47939aa4357f939aa437fd17c7fcfbffafcffffc3fb7cffff93f8909a7fd782a851a0c7931ca,0x1a00f00d01801809c01007f8798ff94b8f92a7d7ff978ffa9fa210fd2fb9ffbfcfffc797bfcfff97c290fd27b9fa091ffd782fc7fffbcfab8a17fd7fafc7cffb3f87ffcffc3fb7fff847b4ff920bfffa9aa10bfd7f9f879f8c27b7fffc4f87898927fd78290a1ffd7a82851a0c79310987fd7fa218a857b179d6,0x1809019801c01011007c7bffb4fafc7cffb3f8789781ffa7a10fd2fb9ffc7cfffbf87bffcfa7f9190a7fd782fbfcffc7fb7fc49878b7fbffcffc797c7fcfbffaa85190c7a37cffc37bfffffcffc3fb10a1ffd7a878ff97c9f82109ffd78290987fd7fa78f97fa9fa2192857b0f994,0x1000e018010118080f81f7ffc7fbcfaf87cff9478c9887fd4797fffbb7fc4ffab897ca7b9aa4357f939aa437fd17fffcfc3fb7c7fcfbffaffff8379c7fc7b7fb9fafcffff93f8fffcff93f8fcffffbf897ffcff8c782851a0c793109a7fd7829d1,0x1601009801209f001f30982d7ca7f879ff9278c940ffd07aa1882d7b17fcff87bffb7cfc7fb8faf87fa1789fb8a94c7fd238a94c57fa3152429fb87ffcffb87b4b43ffd7faf8f87fa4f9fb4bffc7faa1902d7b0f98f,0x79401f01a01601001807cffc7b3f87f878fcf9b781f90ffa7ff947fbf8affb7a1ff84f818ffa7f97fbc947faffbffcfc7f9187a7f9378b89422ffd7f87fcf97f8fcc3ffb7fa909fd2fc27fcfc7fbb7aa978bc2579fffcffb87b787f90fa1fcb43ffd7faa1882d7b17cc3b7fd7facbc37fd7fa9d5,0x10496008302c9401007c7cffbffb0811ffd4fa21f828fd17b89422ffd7ffffc3fb4fa920bfd479fbffcfc7f97c7cfff8fb187a4f9378987ca37d7890fa81fd27b15281c7a3b152429fb8309d7cac02109a7fd782a1882d7b17990,0x1a000790081f1801007fb47fbfcaf81f90ffa7fb7bffc27affb7a1ff84fcff87c37ba1f828fd17f818ffa7f97fffb3fc4ffb7fc49ff87c7bffb7cafbffcfc7f92978bc2579b89422ffd790fa81fd27b15281c7a3909fd2fc27b152429fb87b787ca7f9f8f87fa4f9a1882d7b17994,0x10482c8830401007b7cff9c78389422ffd7fc7cfff8fb7fff84fb7b987a4f9378a920bfd479987ca37d78fc7fffbfcb7fffc3fb7cffffc4fb7b90fa81fd27a1f828fd17b15281c7a3b152429fb8309d7cac027fbf947faf909a7fd7828811ffd4fa7fffb079cfa1882d7b17954,0x1800078011c00019e0003805880978100781fffb78a787fff97c0fc7fabf94fcbc37fd7faf87fa1fb0fcc3b7fd7fa88197fd7fa7c7cffbffafc3fffafc97878ffa7f9fc3fffb7ca98a17fd7a8780fffa799787fa0f91ffc7fabfb4fa1882d7b1798907fd7fa3acc257937ad2,0x1a01c00010809f01801007878ffa1f979087fa7f9fb4c7fbffaf8907fa7f9f87f98fa17f878b1fa7fa18a857b17c23935782fbacc7fd17b7c7bffafc918927fd782f80fffa7997c7f87fb7cfffc7fc87b787f98f927cc3b7fd7fa88197fd7fa21882d7b17fc4bffb7fa9d3,0x1a00079001804c397fd7faf818ffa7f94bc17fd7facc3b7fd7facbc37fd7faf87fa1fb0ff87f90fa1ff81fffb78a3acb157a47bac9357a47a1882d7b1790b,0x1f01019001c01807810f9ffa7cbc2ffd7fb18907fd7fa780fa1fb7cfcfc7fb87b21882d7b1798927fd782b892ffd4fa4c3b7fd7fab0982d7ca7a18a857b17b152439fa814c,0x1a01401001804bc2ffd7fb3897d2fca7a18a857b17bacc7fd17b780fffa79918927fd782b09fd2fca7b152439fa8787fa1fb0fcc3b7fd7faa1882d7b1790b,0x1208011f01a01c010018078f97fa079f978ffa079f818ffa7f9290fd27b9ffcfc787b7bf89fa97fa7fcfc7fbb7a98927fd782f87f90fa1ff87fa1fb0ff878ffa179a18a857b17a1882d7b17cc3b7fd7facbc2ffd7fb1cf,0x71a01000d00050d27fb47fbfcaf8997fa7f818907fd7fa7c7bffb7ca98f97fa87a7c7f84fb7fb84c257937fc7fb3facff90fa2fb9fffc3ffb7cafcfc7fb87b7c7f93ffafffc784ffb7a90fd27b9fffffc4f878a819357c2098927fd7a8218a857b17a1882d7b17993,0x11a018080f8d21059c07c7bffb7cafc7f93ffaff87ca1fb0ff8ff98794ffc7fb3facfa18a857b17ffc3ffb7cafcf87fb409fcfc7fb87b180a4fd3792819357c20a90fd27b9fb152429fb8422935783fa091ffd7a810a1ffd7a81d0,0x79a01001808017fc4ffb7b87f9fb4ff80fffc7fbcfaf879fca378fc7fb3facfb84c7fd17b41c87fd17b422935783fffc3ffb7cafcfc7fb87b7c7bffb7caf879ffb48a7c7f93ffafa90fd27b9fa819357c20ffffc4f87890a1ffd7a818907fd7fa2091ffd7a8218a857b17a1882d7b17955,0x1a01c010198010078ff97c9f87fc3ffb7cafcffc78b787cfc7fb87b290fd27b9fb12a45783998907fd7fa21882d7b17a18a857b17f89fa97fa794a,0x1d00819f0081080978140007fffc7fc8fbfafb9a7b14fc4bffb7fa98907fd7fa7c7fbcfb783121baffd0190a7fd782f8907fa7f9fc7fb3facfb0982d7c27b892ffd47a7c7fcbfaff9920ffd7a878f9187a7ff87fa1789fcc3b7fd7faa1902d7b0fa11,0x1400c01f018000b8819001020ffd7f99018ffd7fa7c7fbcfb7839aa4b7fd130982d7c27990a7fd782b892ffd47a210fd2fb9ff87f98fa17cc3b7fd7faa1902d7b0ff8907fa7f9fc4bffb7fa9cd,0x14001f1807810f9ffa798907fd7fa21882d7b17b892ffd47a787f90fa1fcc3b7fd7facbc2ffd7fb30982d7c27b1524b9fa80c9,0x1f1f01804abc7fd0fb3897d2fca7b121baffd03121bad7f830982d7c27990a7fd7829920ffd7a8787f897a1fcc3b7fd7fafc4bffb7faa1902d7b0f8cb,0x1c01001807810f9ffa7fafb9a7b17f87f897a1fa192857b0fb0982d7c27b892ffd47a190a7fd782a1902d7b0fcc3b7fd7fafc4bffb7fa8ca,0x1e00d01007c7fabfb7cf897a1ffafffcc7fbf837fc7bf8fc818f97fa87a78997faffa19087fd7fa7c7cffb3f81920ffd782b9a9327fd7ffc3ffb7cab11a7fd382b0982d7c27fcfc7fb87b7c7fffc8f83892ffd47a2818b57c2118907fd7fa2192857b0f8d3,0x18094000680201b1048d005a0c000f9801007879fca3797afb9a7b17fbffcfa7f97fc7bf8fc878f97fa9fa7c7bffb7caffbc7cffb2b0982d7c27ffc3ffb7cab11a7fd382fcfc7fb87b7c7fffc8f87c7cffb3f82192857b0fb892ffd47a10a1ffd7a8109a7fd782a118ffd782f8f9187a7fb13,0xd000f9c01807c7cffb3f87810f9ffa7a18a857b17ffc3ffb7cab892ffd47a7cfc7fb87b31257b9ca83125783c9af80fa1fb7c30982d7c2798927fd78290b,0x1819a01811a09c0180100787f897a1ffafb9a7b17cabc7fd0fb4c7fbf8b783121baffd07fc3ffb7cafcfc7fb0f8211fd2fb8fa818b57c21190a7fd782a192857b0f9cb,0x1800c00a088000790002c8038e0080fc7f87fb7bc148baffd7cb43ffd7faf87fffa1799810ffd7fa7fc7cfb7b87c7bffb7cafb787fa479f879ff9278fc7fabfb4ffc7fffb3f87879ffb17a787f897a1fa1882d7b17a97a4b9d78fc7cffb8fa990a7fd782fc7bffcb7ab0982d7c27ffbc7fcfb2b121bad7f87fffcfc3fb7c787ffb78b8a944ffd23121baffd07c7f87bffb7c7fff8fc87c7fffc878a1902d7b0fa9d,0x171c01600078041e01401007b4bffffc2ffff8c7c87f8907fa7f99978ffa2f87cffc37bff90ffa1fa87ffff8c784fa1902d7b0fffffb4784fb121baffd07fc7bcffb07fcbffb17afcfbffb47ab847d27937881fd27c17997a80fd27fffcffb8faffffc3fb4ff897a07c1fc2bca578b7f97fff89f83992ffd37a7891ffa7a87891ffaf8278997fa7f8219,0x1a016018017000794010020fa817d1fffffb4784fc0907fd7f9ffffbc7b4fffc7bcffb03121bd7c2818f8297d2790f829fd27fffcf8fafbfffcffb8faffff8fc4f87fffc3fb4f909a7fd782a1882d7b179ce,0x1601801e010005a1407bfafca3797fcfbfc1788811ffd47a19082a7fd79810ffd47a7bffc7fcf9309d7c2c827fffc3fb4fa1902d7b0f909a7fd78298a,0x1601a014018081f15000f85a0859c01007fcbffb7c2b8f92a7d7fc178987d7f8811ffd47a10aa7fd7f9fffbffcc7b10f829fd27a90fd27b9fa17a80fd1ffc787fb489fbfaffb4927cffbfc3787cffc7bb7afbfafca3797cfbffb47afcfc7fb3f87c787c9b78fc7cffb87b0817d1fc2790fa81fd27f898797fa4792a7f9fb8ffcfabffb7ffcf847fb7ffffc37bcff8ff987947f97fa2f8bf90a1ffd7a8109a7fd782add,0x16003c1e01c01a00839007b7ffcc3f87fab7ca7b9b2fb9a7d7c98f8297d27fb7bffacfa7cfbffb47ab09fd2fca0081fd17c27a1fa80fd17f8997faf827fff8c784fa1882d7b17b125783c1a90f9c07d7a38a94fd47a7fffc3fb4ff89079ffa419082a7fd7a192857b0fa1902d7b0f9d4,0x10088182498008382c9201c001f1809601401007cffbfc3787cffc7b3f87afc7b94f8fcffabfb7ff809ffa3797818ffa4797b7cffbffaf87f90fc1ff87fa1fb0ff87fa0f91fffbcfc7fab7c7cffbffaf80fc7a791f821ff97b0b09a7fd782c1897fd782f87b7fa4f9ffcbffb7c2f87c7f94f8fafb7ba4f9b9a2ffd7b13892ffd7c27cffc3fafff87fa1f8b7f87f90f9c7ffab7ca7b9ffac7c97b8fbfcfb7afc7a8fc7a791fa9fb797a0aa79bb1578a978bc2579f87f90ffc4f87fa1ffb488797fa479987a7f9378a1882d7b1790982d7c27b66,0xd00c001f1e009300f8837afc7f93f8fbffffca7839b24857fafbffc7cff87bfcffb478285210bf9b7ffcffbc7b7fffcf947890a1ffd7a8109a7fd7829ca,0x1600c00930831007cffbb7c7ff81f90ffa7909fd2fc27b9b27fd782ffb07ca7b9ffbc7fb7cafcfbffc07b2821bb17d0a85210bf9b7ffcffc17bfc7cffbffb78278fbf9b790fa1ffac7928ffa7c1a18a857b1798927fd782950,0x608e010314000f81f08310390010ffc7a4f9fcffff9478fbfb7fafc2109fd2fc27ffffc3fcb7ffb2fc27b990fc1afd7cfb7fffc1faa85210bf9b2821bb17d0fffcff9478b9b27fd782b9b27fd7a87821ff97b0a4e,0x1d01f00031001c01807978ffa079b9b24affd0109a7fd7a818927fd782f978ffa1f87c7bffb7c842382d793790a1ffd78298a97fd7fa21882d7b1790987fd7fa218a857b17fc4bffb7fa98d,0x1f01c01807ff84c7b90fff97c7848cbc2ffd7fb787f90fa1ff87fbf97c0c83c7fd17b18927fd7a87bfcffc7fafc7cbb7afff90fa9ffa7ffff98f97cfaf97c9c78a18a857b17a1882d7b178ce,0x1c000f80102c18000210000378997faffa190a7fd7a818927fd782f8997fa7f8790fa1ff87a18a857b17fc4bffb7fafc4bffb7f83b482d7a47bb4a857a47f897a1ffafbb402d7a4fbb42857a4ff897a1ff87a0e,0x79f00171c010018010f9ffa2f8787f897a1f990a7fd7a818f97fa2f839b27fd782fc4bffb7faf897a1ff87fc7bffb4f821902d7b0fa1882d7b17a18a857b1798b,0x1d01c09c00011804c7bffb2f84c7bffb07a98907fd7fa18a97fd7fa21882d7b17a18a857b1798927fd78298927fd7a83b4a857a47bb482d7a4794a,0x2c84390001f1804c3b7fd7fa987a7f9378f87fa0f91fcbc37fd7fac092ffd7ba08797fa3f9b9882d7b17fbffcc7b784c32ffd7a3fbffb47acfa1882d7b17fb4faa79c7c2cba5793790982d7ba794e]),(19,E1182Graph.startAt 27,[0x1a0109a857ba7f8f97fabf9c1aa7fd7b13992857b0fb9882d7b17c9a07fd7b0c093a57cafa818b57ba17fffcb7c3fb12a3d7841b0a02d7b9cc04ba57937cac3a578b7c1aa7fd79349827fd78b10982d7ba7850,0xf98001f08794fa3f9c0f94bfd7a987a4f9378c1fa4b7d7affcc7fbffb312a3d7841ba29357840b1523a9fc030982d7ba4b9882d7b148ca])]),(59,21,[(724,E1182Graph.startAt 28,[0x18010982d7ba7841,0x1e004381f1807ffc7fb4fa4c3b7fd7fafb7c1a7afcfbfc897afc21882d7b1790982d7ba7906,0x1807fcc7fb7fa7fffc794f8ffcc7fbffb109a857ba790982d7ba7845,0x1807bffb47acffbffb4f847fffc7facfa7ffcff9c7841fa4b7d7aca79c37d787fffc794f8ffcc7fbffb10a2857b9f90982d7ba784a,0x8012c8d31002818b57ba17ffcffb4787ffc7fbcfaa1cb7fd2f810c2ffd1fba1f87c937890c3ffd07afc7bff92f8908,0x1e01c002c8d300f9f00c343fafc9378f81fff97a0fff87fa4f9ffffb4fb87c3caffd0fb43ffcf92f89c6,0x1a01801401000078809f002cf80fa1ff97cc3b7fd7faf81fffb78a21f87f9378fc7fabf94ff879ffb0fa7ffc097abff81fff97a0909fd2fba7fffc7fc87b7c7bffafc9787fa0f91fa18a857b17c0b97fd07afc4bffb7faa1882d7b17a10,0x1a014018002cf81fff97a0a1f87f9378f928cba7f9f87fffa0f9cbac7fd7b12978cba579cc3b7fd7faa18a857b17cbc17fd7faa1882d7b1790a,0xf00809a01c010002c941180781f90ffa7f879ffa378a8f94ba579fc3fffb7cafb7c7fc87bf87fffa0f9a1897fd7a87c7fabf94ffc7cffbb7ab0faa1cd7ba1882d7b17cc3b7fd7faa1902d7b0fa0d,0x5302c9807fc83978c7a1f87f9378f9787ca479ffc3ffb7caffb07ca7c1ffc3ffafc97bf97c7ac8fb7cffc3f8787b7ca479fcfc7fb87b21882d7b17a18a857b178cc,0x7000c1000d21800537b4c7bfff87b7bffc4faffc3ffb7caffb07ca7c1fcfc7fb87b40b94fd07aa81937d420a1882d7b17a18a857b17a192857b0f98a,0x79f003c18002c0401c01b00c00811007c3fffcf83311a857ba7f897a1ff87fbfc7b7acf98927fd782fbfc7b784ff90fa1ff87fbfc7cfb7821902d7b0ffbcc7fb7faa1882d7b1798a17fd7a81920ffd7a82cd,0x19015202c12003c1c01427b7c7cffb87c3fffb7caf8f979f827fb7c7bf84ff8f979faa7fc3fffb7c82190ffd7a84bc37fd7faa1902d7b0fa18a857b17a1882d7b179cb,0x1001c04c3b7fd782cc3b7fd7a8218a857b17a1882d7b17a1902d7b0fa192857b0ff8f979faa7f8f979f827888,0x1e010398081710021d280bf932a51c317b8bb7affa47990f9ffa87a144,0x6c1e00829f007c0607c7cffb87b21897fd782a190ffd782f80fffa791f8797fa479f878ffa4f9986,0x1808641e007c0e016079a2f93f8b10ffa1f82ff878ffa7c9f9aa7b17b8fc7fffbcfb3b7fcfac79fc7cffb87b49087fd47a41fabb7d7928097fd41a0817d27c9fa997d27b0fc9fa083d7b21d280bf933b7affa47998f,0x1e01038f010187c00f8607ab7a1f8bffcf87f9478a1d280bf931c3,0x1039e001f1007cffffb8fb21d280bf9321d2c317b8903,0x341039e007c7cffffb8fb3b7fcfac79a1d280bf93103,0x18380f87c0039e0140,0x78021f00e000710180f9008058030c01809018ffd7fa3129ba7fd7ffcfb78fc07fcfbf8fc04bc37fd7faf87f997f8cbb42ffd7ca190a7fd782c1b27fd07afcfc7fb87b309affd4fa3b2c7fd7ca7878ff9cf97c3b7fcffaaa1937d3f8fcffab7c3ff87fa1789fb11,0x1019001c01050f80170039e0003160105980c3fb7facfa7b43ffaffa7cffbf9fb090f829fd27bab7d27947f87f90f9fcf87f98fc97aa17d1fb0b98f8297d27fc7bffb4faa80a7fd41190982a7fd790f9ffa87a7c3b7faffa30e,0x16000b9a000a90080f80e8401808009f001f101f818f97fa7cb43ffd7fab13a7fd1faff8797cf8c312a7bd7f9fbcfab7fc7bafb127d7c990a7fd782fcfc7fb87b3897d2fca7a109ffd782f878ffa4f97c4b7fbffab9aa437fd14c3b7fd7fab4f,0xf1c000790190001f1e0180f810ffa7f988127fd4f9f87fa0f997fcffbffb7890a1ffd7a87c7b7fcafba0907fd4f990f829fd278817d27c9f90987fd7fa7c7fffc87bfc7b7fb9fafc7fbb7cafff87cfc789b8927fd4fafc7bffb4faf878ffa4f939b2ffd1422809ffd41239ab127fd418f8297d27ffffcb7bc7b12a7bd7f990a029ffd790a281ffd7a19,0x10181f1809001e0078103fc7b7fb9faa09281ffd7fbfcffc7fb7cff8fc78310a07fd4f9fb7c22fb9faa79339d7890f829fd27f878ffa4f92a1fd17b8b7c7b7fbcfaa809ffd421789079ffa498f8297d27ffffcb7bc7a09029ffd79d0,0x1a01c01049058d018184a00f85a4c7fb78bf87abb1279ffffcc7fbf8379897faf8218f8297d27ff81ffa7c97fc3ffb7cafcfc7878fbb12a7bd7f9990a7fd782fc7cfbfb782109ffd782fc7cffb87b7bffcfa7f92a1937d3f8bafb127d7c217a80fd1f9927d0fa87ffffc078cfa53,0x1c008081f00b96000f9f01e0103780fa1ff97fbcc7fb7faf87fbf9278fc7b7fc9fabb4c7fd7faf87fc791f8c9fa90c57b10a7d2fc9ffbcfc37faf909a7fd782b9b245782fc87fbf9478c87fc793f8c3cb7fd7faa4e,0x1200c001f0079e004080582c1f0790fa1ffac4b43ffd7fac3cb7fd7fac07c897d7fffb242f8b9fb7fffc9fc7fc132f9c8fff87fa3f9c8c17fd07a98a17fd782fbfb7fafc2109fd2fc27fbb7cc7faf98927fd782b09fd2fc27fcc7bb7faff81fff94f8f80fffa3f9b07b9a7d7cc07c897d7bfcff947afffbffa37afff80fa1ff97f81f90ffa7cbc37fd7faa59,0x1408d00830010e001f1e00930f0019407fbf94f890a1ffd782ffbb7fc7caa80a7fd3997f84897c1ffbffb2fa47f87f997c8fc07c897d7b90f829fd27c197d2fb0cfbfc7fb4fafbfb7fac7a7bfc7fcafb39a307d4fafcfbffc07b100fd1fca7909fd2fc27ffffc37cbffa0f987f9798902a7fd790982a7fd7a95,0x1600e003c0171e010381f1837bb7ffcfac787fff94f8f81f90ffa7fa29ff97b090f829fd27b9b27fd07afbc37fffca909fd07ca7fb7b9a7fac7fb39a782fb2fb9a7d7c787fffa3f9a1f828fd17fcffffb87b7fffcb7c3fc07c90fd7ffbfb7fac7a7cfc7f937890987fd4fa213,0xe80318094008281f0f000f8061f000503c1601801010e01c090182c4c3b7fd7fafc4fffbf837cc7ffbf83311affd47a18927fd782fbcb7fc7faf8797fa479fc7cfbf83798a17fd7a81920ffd7a821897fd782a190ffd782fc4fbb7faffc7cffbb784ce,0x6004010180f9c01808b00821600170038078f01e01c0ffb2ca78b9ffc83279b898a97fd7fa18907fd7fa311affd47a18a17fd78298a17fd7a8790fa9ffa7ffbcaa78b7a8097fd41a7fbb0279cf997a80fd279928ffd7fa10987fd7fa7af9bb7fa0c987d27b0ffc3fffb7caf878bcffa1f918ffaffa7c7cffbb78309fd27caff918ffa7f87c7b7fbcfa98927fd78298927fd7a87c3fffcfb07c7fffc9787c7fffb17affffcbfb47bdd,0x1809058f000794001707801f10010f9ffa87a209a817fd7c9087fd479fafa7b1bf8fc7fbb7acf98927fd7a87af97f9c78a091ffd782ffbc22f937fc7cffbb7839b24fd07a9897d07ca7fc7bffb4fa98a17fd782fc7cffb87b422b97d07b7c7fffb17affffcbfb4798a17fd7a8253,0x1c09f003c0e012002c7878ffa4f9c9382d78c7a1897fd782c3cb7fd7fafffcffb0faa18fd2fb17a190ffd782987,0x1f0030a00050600800061201e084002000e1004bb47fd7a821897fd782c34bffd7a82109ffd782f8997fa7f878997faffa78a17f9ff878a17faff9cc3b7fd782cc3b7fd7a87b43ffcffaf8a1ffaff97b43ffcff878a1ff97f834e,0xf9f00c183e1c000db9d2428fb0395248378ab9524a8fb04151c8378ac151ca8fb0185,0xf9c003e392578b482b9524a8fb0411d78b482c151ca8fb039d240378a8c5,0x3e1f010000fffffbc784fffffc3f84fb9d240378ab9524a8fb04151ca8fb07fffcf8978106,0x1c000f83e180197a78b07a997a7830fab29947d4fa3291cfd47a39a578b402b9d2428fb0392578348ab9524a8fb0108,0x1c000b80780f8039001f0001fcfc7fb3faa179f830fa997a7830fab291cfd47a39a578b402b9524a8fb0206,0x1c018014083208117000f80783e1001f003a78ffff9c79791fa07f8ffffc8bfc07fcfc7fb3faf87fcf9ff932fc11fd7ca010ffd3f9b2cc7fd1fba101ffd2f8fc7cb2fbfff80fa17f9fb0b,0x1c003600780600f98003e7ffc7fb4fafffc7fcafbfffcffc07bffc8ffbfc07fc37fbfca99782a7d789079c8fd7a197a7a8b7839d2428fb0395248378a9ca,0x3600f90198003e7ffc7fb4faffffbc7acffffcffc07b9079c8fd7a39d2428fb0395248378a946,0x38c19b000f887fc79bf97c7fff8cf819524a8fb0103,0x3600a18080200f83200b90197000783e32f93a7d79f887a17f9f992787b78ab2fc11fd7cfcfbffb0fafcfc7fb07afcfbffb47af878ffa4f92c8,0x1411400f00d00070400059c000984108000f90380d90183e00190a7d07c9fa1f97a8b787810ffa7f9b01947d4fa7bffc37caff887a17f9f901fd0fca7fc7fb2f9bfffc3ffb7cab0a13fd4f9a11f8fb782c179c8357ab2a1bfd4797bfc7fb4fafc7bffb4fafbffb2fa47f80f91ffa7b97a48b57af921f87f8afc7fbb7cafa178a9fd7819782a7d7888797fa4f9c57,0x1819f000f83e180fbc7b2ffcf99027fd2f8997f87b27a943,0x1c018008198180f8800f003e03600bf97a78798af979fafa30192a7fd07b2101ffd2f8fab7a17f9fffc0ffcfb832fb927d7c1817d0fca79907d27a8ffb2fc7a7b97887c79fc97fc4ff8fb87fc3ffb7caa12fd1f8379018ffd7fa29327fd7f9a90,0x3e1c000f8c0,0xa10920009e01d000f1b008300200100f8819f00829000034c3b7fd7facc3affd7fb4c32ffd7fbf978ffa079f8f97fa079ffc7b4ffb828193d7c27ffc7acffb83018bd7c27f87f89f927cbb2fc57fa3b4afa51fc787fc0f97ffc7fb4ffa93acb7a51fc7c7fbafb4ff810ffa7f9fc7fab7bcff9787fa0f9b2cbfa51fc78f87fa179b2bc9a7fd4416,0xa10920038030009e01d01f018007c1b014080f9007c4fab7fbffc4fb2ffbfb07b89fd24a87b91fd24a8f931fd2478907fa7f9f9087fa7f9f810ffa7f9b88,0x18010080280200f87c7ffcab7bc7ffffc0fc97f87fff94f8ffc797cfabfffc90fc07ffc3ffb7caa1ba87d17b28f931fd2421902fd3f8a1ab97d07b38d301cfa438b57ca041fc7fb3fcafcac37fd7fbfbb2ffa7c1f9787fa0f9f8797fa0f9f8f87fa4f9a899357c27f8f97fa479994]),(300,E1182Graph.startAt 29,[0x1038f00920b010290198310014080f87c1807fffb2ffc4bafb7fa479bb7affa479ffff8c7cb79078ffa4f9fbfb7fa47988797fa4f9a1902fd3f8f97cff8c787bafa1f837f8fb7fa479f9087ca7f9f97affa479fbf87fa4f9fbb7a1f82ffbfc7fb4faa8f931fd24797cffc078a18837d3f978817fa7c9a1ba87d17b21bb07d0fafbab7fa7c1fbb2ffa7c1a899357c27b2fbffa479b1a,0x1e01901800058050039b01008019a000f9409007afffcbc794c3b7fd7fac2bb7fd7ca79ffff92f87f814bfaf9f8ffff94787cfc7fb3fac33affd7ca28a1c357f941b0aa7fd7f87fcf9ff8f81798ffa7fafcc37bfff8ffff91f87ffcffb87a9810ffd7fa08197fd7fa1018ffd7fa4c32ffd7fbf8197fa7f8f818ffa7f97810ffa7f9b56,0x19000d9b01d00019f014092118000f90078987fa7f97810ffa7f9a0097fd3f9b00a4fd3f9fcfc7fbb7afcfc7fb3faf87fcf9ff8f8ffcf97f878f87fa4f9f878ffa4f97cffbafb47b121bafc50b9a132fc503121bad478ace,0x18009901801211f000f9007817a0ff9ff81798ffa798827fd3792081ffd3797cffbafb47f878ffa179fcfc7fbb7afcfb7fc0fab9a132fc507bfcc2fb7ff8ffcf97f87ff87fa3f8ffffc4fbf87ffcffc0fb7ff8ff94f84c3affd7fb210,0x4a80f8039781404b3affd7c27bfcffb47af8f87fa1f978fc7fb079fc7f8fcf83fc7fab7bcfb12289ffd3a8b1fa517c7878ffc179fcfbffb47acabb7fd7a43a4fd2f937fc7fbafb4ffa794bfaf8300c257b9fb2cc2579bfa8139d7c2788197fd7fa7810ffa7f9953,0xf8a041482d79b8a85143a7c9b1524a9fb8b12a4d78b9a8394579ca38c8357a41086,0xf9f0007c231bd7828c87940fd7bb9aa45783139aa47d031487fc793f8b1524a9fb8a8d1cb27c128139d7c27b00c257b9fca393578af8ca,0x18011f000b80f9001b0003cc3b7fd7fab15289cfa3a8394579ca31524a9fb8a85143a7c9f878cfffc1c231bd7828a07,0xf000f8b03050bc27c99978aa7d78289b127fd428b1fa517c0811cfd47a498c107fd34231bd7828b1257b9ca8b040bd7a49b9aa45783138c8357a4128139d7c278cc,0x79f000ffffcffb87aff8cffc7837ff87cfbf939d24297b028d311cfa439d28147a328d1cb27c10c7,0x1c00039e000b90098000f9007bfcffc07b7f8cffc78308197fd7fa7bfaffc17b787918fa7ff810ffa7f9fbfaffa4797ffc7cb3fafc7b7f9ac8ffc4abffb7a8f9c3257928f9a1457b39d28147a339d24297b028b1ffd7c27fffcf90f87cffb478ffa8127fd7b9fbffa17a87f81798ffa7f8f87fa4f9215,0x1e00079211f017000f9004c3b7fd7facb43ffd7fac9c37fd0fafb4c7fbffaf8ff87c9fb7c7cbafb7ff8ffcf97f82091ffd37821087fd3f9a8f9cb25797cfc7fb3fab9aa457831780fa17bfffff87f9c78a8139d7c27f810ffa7f99d0,0x1e00900020f00801c00b000f9c08b47affb97a7ffb78ffa4f9a8a1ffd7937810ffa7f9f990ffa7f87f87bc7fc8f9ffc7a8797c7fbb7acfff9fb47fa94907d27b8fffc784ffbffc7bffb4faf87fc7c9f8c9207fd78b990fd27a87fc7bffcafb498b057c27a8139d7c27fc7fbb7cafb12289ffd3cabb7fd7c238ca7fd1303121baffd0b8a034ffd17bc7ffb17ab12a79d0fbb8ca78517b305498c7a3b9d28147a37ff8ff94f84988357c27a811bd7c2790987fd7fa2a1,0x1d00a10058039b01900079c01f01101e008108080f881978787fff9c78f87918fa7ff8f9907a7f9810ffd7fa10987fd7fa7c7facffb84c32ffd7fbfbcc7fb7faf8ffff94787c7cffb3fafc7cffbb7acc3affd7fb7c7facffb0f8987fa7f978f9ffa3794abb7fd7c278797fa3f9cc3b7fd7faf8f9ffa07939a132ffd078797fa0f9fc7fb2fbcfa1182fd3f8f89f907fa7f81798ffa7fc4fffb0fafc4fffb87ab12a79d0fb88197fd7fa41d,0x19000380b8819f00c080f98041cb7fd0facc3affd7fb78ffc797f87b4c7fbffafc7b7fc8faf878ffa4797c4fffb0fab12a79d0fbfc7cffb3fa90a07fd7f9cac37fd7fbf81798ffa7b9d24a97b07810ffa7f9a0e])]),(92,19,[(527,E1182Graph.startAt 30,[0x1c013008183418012008382d18110110000ffcffb7c0fbfc7bfc92f87b7afca3f9a1f830fd791079c0fd7a7c78ff94f87b78ffa4f99820ffd7f97fffb0fc9f9810ffd7fa1018ffd47a2180ffd3797fac7fbfc97fbb7fafca434bffd7fac34affd7fbfcfaffbc7b7cfbffc37affb0ffa7c9ffc0ff97c87fcbffb7c29887d27b17f8fc7f94f8789f907fa7ffcaffc7b3f887a1ff97f8fb7fa4f9b2ffcfa3f9c3ffcf92f87887a1ff94789f907fa378987fa7f97acfc3f97ffbcfb2fa7fffbc7c97a87fab7ca7b9fb7af9cfa3ff80bc7c97fc7bf84f92ff98ab7ca7fc7bffac817b7affbc9a7810ffa7c1f9a0ff97b0081fd17c27fffcffb47afffcffc37ba8139a7fd439a2817fd378ffa1ffb4f8ff907fc4a1f8ff93781078ffa479b35,0x1c01019010049a004200d90280580f9038520808f81e0025180fb7cfc7bf8aa339fd17c787cff9478c3fb7facfa7a11bafb78fc7bffab7a7fbc12782ffb47ffbfcaf818ffa7f97c7cffb87b7979f828fa78797f9cf8b2c3ffd7fa4ab3ffd17c7fac1a7837f907ff9fc8f8797fa0f9fb7afc23f9b9aa7fd79310987fd4fa79a7887f92f87fc79cf888197fd4fa7907a1fa8fc3ab7fd4fa7810ffa7f9b2bfd279c7fc7b7fabfa7878ffc9f97b2fc7a7b9a190afd3787c7bffb4faf878ff9cf97bc2ffb7fa28127fd479b121bad7f8fb7cffc0fbc65,0x401c018084a00e80b84200f9f005a101fb43ffcffabacc7fd7fb08197fd7fa7cc3ffb7fafcfb7fb8faf879ffa479781798ffa7fc4fbaffb7f878ffa4f97cfc7fb87af887a17f9fb12a7fd0b9b9aa437fd178797fa0f9fcfbffb47ab018c7d4fa2d0,0xd82d15000c97000e90000f9f0101bacc7fd7fb39aa7fd7b139aa7fd7937878ffa4f9fcfc7fb87af887a1ff97b15289c7a3b152429fb8a88,0x1d01c018180f9f0180cc7fb3faf87fa97fa7b9ff98297fa7b121bad7f8fb47baffcfa179bafd78780f97cf9c7907a1ff8ffff87f9c78cc7fbf8b7818a,0x1c00e00401808a10f00808811d008180f801fbfc7fb4fafbfc7fcb7afc7fcaffbffc4fffbf82f8fa79f97b787fc7c8f97f8f91ff847c7f87ff8b48907fd479ffc97fbf82f8a7987f97fc7fbafb7f9009ffd4fa7c7fabfb4ff878ffa179b018ffd47a78a7907f9ffc7bffcb7affbc2378aff817a0ff9ff87fffa478ca11baffd03121baffd0fc7bffb4fab9a9327fd4c1f830fd7ca1f830fd791978c87d7a180fd17ca7fc7b7bfaf8fc7cfbfaf83020ffd479fc7cffb87afc7b7fb8fa98097fd4fa323,0x800079d01c01400019031800029010c080f9f0100000fafbffb47a10987fd7fa7810ffa7f9f878ffa179f9787fa0f9fcbfb2ffc7fbfcffb47afc4bffb7faf887997fa7fcc7b2ffbff87a7f93f8f8797fa0f9b021bfd478fbcc7fb7fafcfbffb47aa8a1357c9fa899357ca7f80fa1ff97a821bfd4797c7cffb3faf9087fa7f9bd5,0x10283c1c01d00078401801409f000f970100ff88327b9ffc7cfafb3fa89b157c27c3caffd7fb287a4b9d7978f9ffb07a28793ca579f887a1ff97fc4bffb7faf80fffa3f9a180ffd3797878ffa17998a07fd7f9315289cfa430e,0x1e00800408009c00c001e0f009204000680e88200f940fc3fffcfab7c7fbb7caf9897d07ca78811ffd4fa4900ffd4799021ffd7f8f87948f9fff927887f9aa817d27b9ffc7cffb8fb7bffb47caffc7f8cfb7bfc7fffb97af817a1ff8ffbffffc87c787f98f94ffbffb2fa47c907d0fc1fb9a7d37ca82899357c27c18fd37ac94a18357b8fffbc7cffb2ffc3faffb4a1f8297d78f80fa17f9cfc7bffb4fafbfc7fcafb31228d7c1fb00ca57b9fa8127fd3f9f9787f9a78f8797fa0f999087fd7fa18217fd7f8be3,0x14004000f1211000e002d00781e1700f00921f008210100f9c083c18043caffd7fb4bc37fd7faff87bcffc178997fa7f878797fa479cbb2ffd7fc79f8aa7937f9f93278aff978ffa079fac37fcffbcc7bffb07afab7cfa7b9f887a1ff97fb2fc7a7b9f8ffa1fb17b078bca579fc4bffb7faf97fa1fa8ff907a1ff8fa8793c2579f8f9ffa0797cc7bb7fafcd6,0x39e01d01a019010080f9f01408bc18042fb7ca3f9c37afca3f9f8797fa0f9f878ffa179f87fcfa7f9c34affd1fbc2cb7fd1fbac7,0x1a01408059901f000e80d80f9007b7ffcbc78fbcfac7978787f91f8a7ffc4a37fafffab7ca7c1ff80cbfb79fcffbafb47c2cb7fd27b88197fd3fa1078ffa3f9fcfb7fc3fa88797fa3f9b12a3d78c1f87fcfa7f9fffcffc07bffa37fc79a88197fd7fa251,0x19801e00d9b800e9f01e01d00439a00069c000f980780fff9fb908197fd7fa780fffbf994ab47fd7a3fbffb47acff8987fa7f97ac7b279cfcc2b7fd7a3f878ffa179f8797f9bf8a899357ba7cb2c7fd7a3cab47fd7ba7878ff9bf978797fa0f9b8f,0xe9e008880b99000d8c09d01a018000f8439f01000809018ffd7fa08197fd7fa7bffcf8c7879a17f8ff879187fa7f8b2cc7fd27bf9f8ff92787bffcf947810987fd3fa7b7ca2fc1ffbcc7fb7faf8797fa0f9b2cc1fd27bf878ff9bf92899357ba7f878ffa179fc7cffb3fafafca37c1ff887997fa7bd3,0x18010003c1f000fffab7ca7c1ff9043fc8fff8843fc97ffb2fca7c1fb7c7cbff8fafc7cbff928d131c7a3fffcffc07bffffcfa079949,0x1f01700f01e015000c0e01d000c9610d200f98083c787fc7a4f9f8797fa479f878ffa4f9facc7fbffb7b4c7fbffaa8d311cfa3b078a1fd7ca87921fd7c494387d0fac0cb87d17b787f89f927fcb7c3ffaffc2fcbffb7a1907fd7f8a1887fd7f938f,0x1018c001e03c00f0c280f9c09f002d7b7af9c7a3fcbfb2ffc7fff8ff94f8787979c7a3a1f97f8af8789fff97a07f84ffc78bfb7cffc0fbfcb7c3ffaff887a1ff97a87921c57bb17aa1c57ba8514ba7c1a8d,0x8010581e00b9a005a00f9818879c4fd793affb7a479797a78798affc3ffb7cafb7bffac7a7fbb1279afbafb127d7c7927bf8fa87987a17a8f8817d1fca7f9ff88794fa0b,0x1a016001e1411028e00071c00b00161039e0103180ff90aa7b9fffb41a782f88797fa4f9fbc37fffcaf8797cf8f9f80fff9fc91907d27a8f990fd27a87fbc37faffa7afb11fa7bfafb11fa7c7887ff9fc932c3ffd7fa32bfd279c7fbfb7cfc7af8797fa0f9f810ffff9cb2c7d279bfb92]),(497,E1182Graph.startAt 31,[0x16001a1c01411030e000e9200700f01028161808b007810000f9039e00b4101fbfb7fc27a9020ffd7f990a07fd7f9f8f97cff81fbfb7fac7a1018ffd7fa312a7fd7f990f87fa4f99018ffd4fa7f90aa7b9fb2fb9a7d7c7f9029fc27fc37cfa879b2fc21fd7b9978aa7d783978aa7d7c9078ffa4f9f887a17f9ff9f932ffa0b2ffc7a3f990a07fd4f9f80f997fa7fc7b7fbcfafbfb7fc4fa88797fa4f9d59,0x1b00071a010183400380500d8068600c00240829f003c00f82c180cb3affd7fc7f9932fc27f979ffa8fa7878ffa4f9fafb11ffa3fa79bb7fa97c7cffb87b21f932fd78fcfbffb0faa1f932fd787ab7cfa7b9f887a1ff97f878ffa179fcc7bb7fafc8e,0x1c01411018b00048070700e00078828f000f9e07fc8b279b8087f91fa7cfcfbffb78a10987fd7fa7ab7ffa7b99810ffd7fa7c7bffb4fafcfbf8fa7b797f87ac79f87f97cc78fffc19782ffffc08794fffa9ba78b1197f80fa7affbb0a79cf9907d27a8fb80cffd47a7878ffcf9a4abb7fd7a47c7b7fcafbb11affd47a7979ffaf8a0817d27c9fb9fb0a7d7afc7b7fbcfaa09fd07c97c0f83cfd7930bfd279cffc37ffcfabfc3fffb7caf8f8797a1cf91f80ffa2f80f91ffa4f9f9787a0afafb79fa7bfc7affb97b7c7cffb87b365,0x1018c00161c00e018080b81200e8030f008201a0019e000f882fc7b7fbcfafc7fbb7affffb39a78af9810ffd4fa7907ffa789f92780ff9a8879ffa4f97bffb2fa47ffa9ba78b11817d0fca7fc7bffb4fafb7bffac7a7c7cffb87b7887a1ff97fa79fafb100811ffd4fa7c7affb97b79a1787f8afbfc7fb4faf810ffa7f9fbfb7fac7a7c7fbb7acfb9a30fd4fa98f9487d7a0817d1fca7c59,0x10180d9c00f01a010383c0b000c80f9e0182a18fd17a87b2ffc7a3f9b9b27fd0faf8ff9079cff887ff9fc94084ffd3f91018ffd4fa18a07fd7f97bfc7fb4fa9078c4fd79fbfb7fac7a087fcfa179fa1fb797a87c7cffb87b7bfb7cffc2ffb39a78afb2fb9a7d7c21fa817d7b101fd0fca7b13,0x14100f00e80d00c9f010180f9e003c7bc37fcffaa1ff8fb17af887a1ff97fcb7bc7fafa1887fd7f9494387d0fab17aa1c57bfcfc7fb07afcfbffb0faa89,0x1018078018341410240058800e01e002c7b7c7fcffbfb7fc3faffb07c9a7d7c7bc37fffcaa18fd17a87fb7bffcffc1018ffd7fa7878ffa7c9fbfc7af937fbfc7affb4a09fd07c97f887a1ff97a01fd0fc97fb7fffc4fba187d17a8fa8997fd3fa7c3b7fffcafb7affc1fbf80fa1ff97fb7fc7abf9c9083fd47a0879ca7d7979f9787a0afcffffc07bffffb3fcc7ffffabf947f91f887fa788197fd7fa2dc,0xf98180d9f003c180cc33ffd0fafff97f8bf821ff87b17afbc7b2ffcfa1817fd2f8f91f887fa7cc7b80fd7b187,0x10301e01a1038f00801610e016000f9e00787c2fffbf9b48ff97b87b7f87a17f9c7c7fbb7afff80f997fa7f9a7907f8fca78bb15787c7fbb7cfff878f97a1ffc7affb9fb28fa3b1d797c7cffb87b4a78903d7b7c7fbb7caffc7afb7fb9fc7cfb7fb8417829fd7c99782a7d7890f9c87d7a217829fd78a8fa193d7b101fd0fca7a811ffd47a1018ffd4fa318,0x1e002100697008100b9d011200d8019f01408681b008500f9028a11020ffd7f9a8793cfd79fb43ffcffafc4fbb7faffb3fc2ffcffcc3ffb7faf8997fa7f87c4fab7fbfc27b18bd7afcfbffc07b78797f9cf8a8793ca579f878ffa179fbb7caffc7a8f9b4257948f,0xb00680140069e016010192005810301e0160e000f9029a10f07b43ffffacfc7fb3facfffa9b478f978797fa0f9f997ffaf827817ffcf98c37fafcbf8fbffffc87c7c7fffb9fa9907d27a8ffc7cffb8fb107fa7c9f8901fd0fca7a8f9b425791027d0fc9fc22b1fd0fb99087fd7fa7bffb47cafa8127fd3f9f9f97f8a787c7b7fbcfab8cb07d27c456,0x1e01b000b9d000c80780d88282804400f9611f001e180b2c3ffd7fcf818ffa7f97820ff9ff9787979fa7c4b43ffd7fabb4c7fd7faf878ffa4f9f8797a79fc4bfb7fc0faa1887fd7f97b43ffcffaf97a7f9af8a179ff8af87c2fcbffb7fb7bfcf8c7fa0798ff97a8a1b7d3f97c7cffb87b7921f87f8ffc2fcb7fbff979ffa2f8fb4bffffc0f8797fa479f8797fa0f9fb4bffc7fabd9,0x28018031f000380f83c7c3fb2ffcffcbfb2ffc7fbfc7fb17afbfcffb0fafbc7b2ffcffc7cffb07a9c6,0x1018f009006003802801800e8410098541b000b8c00141e00828450a200f9f001c180fbfcfc7b78b2cc7fd7fbfafb7fca7c7afbffc9fc7878ffa4f9f8ff97ba79f9fa7f92f878797fa479f97a7f9b78fbfcffc0fb7b2fcc7fbff907a1ff8ff89f907fa7fbafcc7fb7dce,0x830828819701681581781000879c07c7f90f87cfc7f8178fccbaa7fd7fb4bb2ffd7fa4bb27fd7fafc7f9078fcfc107f9ff8fc087f9ff97c10ff9ff82a3b7fd7c9b23affd7c9b2ba7fd7c9fc7fcf8ff82010a9fb57a8e,0x1029019009078800f810078c9787f9fc13acfd07a40bb4fd07a43ffab7a7cc3ffb2fa7cc810ffd7f9ffbcff97c09848ffd3797bfc7fb4faf87cff9478c87f89f97c3a437fd0fa98497fd2f8ba42ffd17b7c7fb27abffffc7fb4fab990aa7b54a051c297b0a8993253f81d3,0x1420e01000800401802010a9d37cb151ba0fa828b021f9542010a9fb54c1b07fd7a8c9897fd7824990ffd7a041837fd78ab9aa7fd7b139a2ffd7937bfc7ffcfb7bfcfffc7918c,0x420157b9ca8b1257b9ca8a0157cab89b8cd7a431038cd78341241057b9ca8b0457cab89b8cd7b142030457b9ca8c2357b9ca884a,0xb1257cab89b12578bc9ac2357cab89c23578bc9ab1257b9ca8c2357b9ca8846,0x100289d79420339ad794203289d78341239ad783412044,0x2d00580200f1210031018129c0842803929787bf94afc78fa7fc9fb78797f9af8f879fc12f8fcfb7fb8c2498b7fd47a7cffbc7b07a0ff97c9fb7f817f9fa8fcffffc0f878ffa4fb7ffcfb7c23f8f8ffff94f87f83fcafc17f81f8c792f8fcfffb7878ffcff87978fcffb7fa4232cbd7f9fbf87cafc13042cbd7f9a8993257f8787bfaf944cb7b8a7d7c4abc237fd02899327fd07bfcac7b07f978a9fa07f9f8a97a07f8fa7949fb7c7cabfb07b9ad7a431030457ca8b9b9ad783412201578bc9af8fcfff87b787cffc0fbb25,0x1c08c000400212101281e00f0061801290169819a1007b87acc7d79287b997d7c297f87a3f9f8fcffc27b28993257f87fa879479ba0f9cb7d797fc8ffb7c278797fabf9a979b87d7a4b7f8fc27bf847ffc9f8a0fb11fd7cb87c12fd7cfc7cabfb07ff907fbf9aa899327fd0787c7fcbf8b04c7bd2f8c234abffd0f9f9327a8ff8f9ffa079787c7fc8fba0197ad3f8b9a9327fd04abc237fd03121baffd0b121bad7f8c24b7bd2f8a01578bc9aa89d783412304578b9cab8cd7831423e1])]),(79,0,[(1024,E1182Graph.startAt 32,[0x103002100797fa7fafcb9b28d782440bb0579cfa0128d7b9fc232ffd7b9c22b7fd79bf97fffa7c8a8a1bd783130439d78acc1287fd7f9c0c83579bf8cb,0x78f87fc3f97acbffc07b7acb7fb9fa79787fc1f8f979ffa078fafa7fb149fafc7fb94842328d793cb118ad7c27a010ad7b9fa0128d7b9fb900ad7a47b9028d7a47c180ad7b17b11a8d7c27c1828d7b17f97fa879c7f97fa9f827f8f9ffb17a78f87fc17bf8797fac79f9f97f8a7878797f9c78f9f97faa787fff80f997fafc7c93f87afa7c9b797afc7cbb787afa7cb3f9cbab7fd7c24b2bffd7a448bb7fd7c248b3ffd7a43b4a4578afbb4c2578af823,0x1a01c00f00c007802c03c0340e01601038169e0182f8fa7ffbf9fbb7a7c8fc3b7fa7cafc7fcc7fbf83289a017fd7fff9ba7ab7f9ffa790f87bfc7b7afcfafb79ffa3ff98ff97a078ff9079cff89fff97a07fc8ff97b820197fd78acab47fd07bfb7afc23f9a0197fd7a8b0fb9a7d7cfcffc37bfff8ffffa3f9fcfc78797b29fa017d7b7fb39a78affbc37fffcaf8ff907c9ff8ff997a07fbfb7fac7a7a79ffab797cfc7f93787f9978afa07f88217a9fffb2f9c7a390f821fd7cb2fb9a7d7c1078c4fd79bb7c22fd7cfcffffb8fb39b27fd0faffcc7b7fb87ab7ffa7b9fbfb7cc7fafaffbb7a47baa,0x1038e007000f00c00700580390307818081c1e01601c005800783c01e1829411a090180b00d7fb242ffb9ffc37bcfa839aa7fd0fb7b79ffa87a4084ffd3f97fabffc7a340c97fd7f828a17fd7f9ffc3783fca907f9fc8fc7bffb47cafb2ffc7a3f9fbffffcc78f8ffffcbf87fc3ffb7cab1402fd1fcfbfaffb47a78f87fc9f9437b84fd7af8ffffbcfa197f87a8fa7bffcff8fa797affa479fb7fc4f83fc37fafcbf8790fa7cf987b7bfaca7c78f97fa079f97c7fcaf878ffffa3f9a89a7fd3f97c7cffb87b32fb9a7d7c7978f824f9fb3fcfafc21078c4fd79b844ffd0fb7a7affb179f8ff91fa07fbffb47acffbffb2fc27fb7faa7b9ff8ff9079cfffbb7c784aff90a9ffa07f9078cf9c7fb2fba7c1bb7c22fd7c90f821fd7cbb7acc7d7a10f9c87d7a7afa7bfb79e74,0x1c09c010187001c0070e000e00398083810381e18183c10f821fd7cb2fa43fd79887c997d7c3b7acc7d7a197a00fd7a9978aa7d7832fb9a7d7c4c7b887d7b10f9c87d7a43fcab7d783ca,0xd0061e01c08020038380059c000e0341818078f003c0167a7fff94f8f97fffabfa43fcab7d784c7b887d7b797fa1f8afa018ffd4f97a7f91fa8ffcffc3f837a1fa897d7b787fff98f9197fa78af821ff97b0fafbffcc7b07fbfc7affb4f979f87f8a38c07fd17ccac37fd27ba1f932fd78fcfc78ff83997a00fd7afa79fb7fa94c7fb78bf843ff87b4faf979ffa8fa7bfc7fcb787afb7fa479f878ffc9fc41b])])]
def j10:=work 9 p10 g9
def r10:=carry 9 p10 g9
def p11:Plan:=[(48,13,[(1024,E1182Graph.startAt 35,[0x803825f8cd1b30993a7da8209df83d12843,0x1002190b2fbd82810b1fda53959c2a7b0843,0x1000f00400008804b2bffdfc238cad279dc209dfd2c814850ffdffa3831ffdd7a21d950378ab0995afc20147,0x1050180101dfd348a7c7cfffbfd21a8b1785f9928b2785f8c4,0x3801c018039b2ffdffa51087fdffa31baffd97a30995a7a87a8195a7b0f9050ffd9fa53cc7fdffa19302a78dfa9bb7fd97a10d07fd9fa1928b2785f8cb,0x20781807c7cfffbfd1958b257a819302a78df9928b2785f99082a7b5d0c5,0x1000120230038a9ffdc7a384c3279dd21a8b1785f9928b2785ffcff857b7ffcffb5787fc2f8b9fda7c34b8279dd108,0x1300230038d2c279dfc2d0ba79dfc3483a79dfb84b4279dfd32bffdcfa500c7fdcfa19302a78df9928b2785fc2d38a79dfb8d42a79df8ca,0x2300309029fda7b84b4279dfa810b1fda7c2d389fa5fb8d2c1fa5fd32bffdcf9fcff87fb7d7cfd7fc7fbd00c7fdcf99928b2785fa13029f8dfb0a921f85ffffafb7b9542d0b9fa5fc3483a79df88f,0x2122031000cc109a85fd27a1d940b782fcffbffc7d3099587d22a810b1fda5105,0x8387438034030041087fdffa1040ffd9fa29bb7fd97a7fc7897f84ffbfb1ffad54c3ffdffa1928b2785f99302a78df948,0x192000401002128b1f85fa10829db7c7bcc7d7fff9025fc3509fdb029509cb9b2cfdffa41087fdd7a2159c0b782a1b28178db909,0x2aa101208c020010038aa55fc1fc1087fdffa7810fc7fa7fc7f817f8d215829c7b0fbfca9fd37fbcc7d7fffa158b1c7a8210829fb5c189,0x30000fb8019328278dc32c5fb9a512820b17d9b8c3,0x2002810b27bd9995a428fb0042,0x141300180213281f8dfcb5405fb9fd0c87fd979fbfc7fb4fac054b5fb9f9815f8d4a3195a532f80a810b5fb9a78fafa793f8c9,0x18000fb80195a532f80b9da428fb039082a7b5c8c3,0x980300500f80bbe000100d8072007bffcd7c78c11b7fdc82fbcc7fd7fb3922ffdc8b2811db7c20a85,0x510053e000324030010a1ffdf82a1a8b1785f9920b5fa87fbffcc7d78c131d7df82a811db7c20986,0x10039adfd340a39adf8c5232811db7c20843,0x10030a13a9fd82811db7c20b9adf8c523043,0x180210829fb5ff90879fffa54c3ffdffb2188297b5f9928b2785f99302a78df846,0x803c0209fbfd7cfc78fbcc7d7ffb19082a7b5f99302a78df99328278df8c5,0x3004057db7c9fa10829fb5fd4c3ffdffb19082a7b5fb9dad427b0a128b1f85f846,0x2002c03407bfd7cfc78a011ffdf8b21b02978dffbcc7d7ffb19302a78df9928b2785f99082a7b5fb84a7fd8fb0c8,0x20080bb003403c07b79fc12f87bfd7cfc7899202b7fd8c8d7da7b8799302a78dffbcc7d7ffb19328278df9928b2785f99082a7b5f949,0x20138019302a78df99082a7b5ffbcc7d7ffb7da1cb2c01210829fb5f9928b2785fa13281f8df887,0x2c01803c028078f97f9af8210829fb5fcac37fdfb9f87fa0fd1799302a78dfb0a13a9fd839dacb27c0907,0x340301a80300213281f8dfb9adfc2530fbfcffd47899302a78df99202b7fd8905,0x3808513a09800594c537fdf8399082a7b5fd44bffdffb1928b2785f944,0x3c0051385c0d4fa319302a78dff8f97f9af87bfc7fcd7b19082a7b5fd344a5fb8799328278df9928b2785f888,0x30138019302a78df88194fdd7a7bfc7d7cfb21b28178dfa13281f8df9928b2785f886])]),(51,10,[(1024,E1182Graph.startAt 39,[0x3001801380003cc3b7d5ffaaa5b09479bc1da53afb0b959cb27a8144,0x200100282139ffd8c1dacb27b8a821f8df93aa5b09479b884,0x20030a921cfdc2818bdfc21042,0x48018009007c7cffbd7b18a0297fdfa935fd20c1a809da7b97a1a93df830905,0x1000803002018bfdc790879c27df9295b09d7a4a1a93df830b959caa7b041a033ffd88c6,0x20021a93df830841,0x20021d93a8fb038a1c05cfab021c3dcf9043,0x2103013001820bfdcf929230dfd1ffc7cfffd787c7d7ffcfb41b8327fdca918b5fd27a1a93df8308c7,0x3008700e00038f00073c038001630180783643fb54fa7ad4fc087a7bd048ffdffa10987fdffa29f93b7a78cc7d33fa78306,0x380007a001920b2ffd821d93b0fa80c2,0x300870003807b80b800070171e020183629f93b7a78c3fcab7a7d54c07fdffa10987fdffa2c4,0x300b00380870203b800740172018071e010f9d07a7abb7acc7a79d4c07fdffa2c3,0xfb0021d93b0fa8081,0x7b01b80a0190043b2ffdcfa1920b2ffd821d93b0fa8143,0xf8200a01b0043b2ffdcfa2a5b09479ba1d93b0fa81920b2ffd8104,0x70007b800070f0300bc003610987fdffa32fb91fa7c54c07fdffa203,0x200b2cb95f9c7a1da80bf93042,0x1f020186c3801c000d9e07fd04c7f90f878ffa579a190b2ffd821bfdaf8b7cc3fdafd379c5,0x38028010020018a0297fdffda2cb9d309920b2ffd821d93b0fa8104,0x2803400171e0201fc7cffd07b9920b2ffd832993dfc27fdba29d0b4944,0x203a01bc007c140507fcf947888197fdd7a21d93a8fb0392dfc2531cabb7fdfc221da80bf93146,0xda8000f8f0380203b001e0201fc7f857fcbfa09d07f92b29b95fc27a43,0x30007c300a1da80bf930c1,0x30007c300a1da80bf930c1,0x38010021bfdaf8b7a190b2ffd821da80bf93083,0x300329b95fc27a1da80bf93042,0x30000f900301a1ab097fdba1d93b0fa8102,0xe030190021da80bf937da148340afd9950340aa1d93a8fb0329b95fc278c5,0x20030021da80bf9329a3097fdbb29b95fc27883,0x2803002158b1d7a8329b95fc278825197fdc883,0x30007c301a1da80bf930c1])]),(42,2,[(1024,E1182Graph.startAt 43,[0x1022018c7dd797cfd7fc7fba195f8340ab2993dfca7a1da80bf93045,0x120103008320303018702001000137fc7d7bfcb7fc7cfbfd37cfd7fc07bfd7cffc07bfd7cffc3f832993a7fdfb2a139ffdfa91b0a7fdffbfb5479faf8f95079faf8f9487a7afbfb4c7a7aa1da80bf9340849dfd27a1d93a8fb0292309ffdfa90,0x260180100901a131c02703002018c7dcf97cffd7c0f8291b0dfd27f8f97851fafbfb7c51faa195f8340aa1b5fc2839207,0x1e030020d829579c0857da79c7b2993dfca7883,0x200201b001e0281c1fa3b0df821d93a8fb041fa083dfb49b2ffdfb921da80bf93145,0x380817001bb54a5fac79920b2ffd80c2,0x10021da80bf9321d93a8fb041a5f83d0b043,0x1601001920b2ffd80857da7947a1d93a8fb020d829579c084,0x10041da503f8b21d93a8fb021da80bf93043,0x1be0181a0018029d7db793fa0d8294f9c142,0x700038360173c03808163807fcf857fc7997a80fa7b29f93b7a78ffd7bcffc7a04,0x3000303c0003b40180a003802931ffd8fa799280ffa3325b92cf9c203,0x354bc1df837b1db92d7a4842,0x10003a01b1602819e00123000807c4fffbfd3291b0a7fdfa918b27fdffc7d7f8fc832a139ffdf90a281ffdfa1d93a8fb021da80bf93248,0xfb0043a5f8350ab0aa1947db882,0xfb00085a539fc132a5f9c493882,0x2002820c39fd930aa439fd9042,0x2000360163c0006b002820f95f9bb25acc1fb930a29947db983,0x206b002064abb7c5ffa30253c9fd9400bffdcfa2810da7b9fb0a2c39fd930a29947db8c6,0xb02078a04857dbfc0f885d214f9b9958b2d7a00c3,0x280107aa01958b2cfa00c1,0xf003e0f803603054b87fdfc0c9187fdd78942,0x2001925facb081925fb0ca8042,0x2a018009803001920f85ffafcfc1b7afd4a435af9bf9018ffdffa4c53ffdb7ab2da4c1fb920902dfb9f947,0x2800261002009920b2ffd85387da7c0f9018ffdffa20d829579bb2c4a5f9bf905,0x1003a0049a06800b0018043ffb2fa4fb2c4a5f9bfaa35fb98c11925f8350af87d7f9ff978f82a793fa0902dfb9f9c7,0x3c000f8361000078064c37dbfd2fffd4ffc783aa5b09479b983,0x2002a5b09479bb25acc1fb9042,0x1009001c03804aa47fdfbb7857ff9fc93092da7b9ffd37cf9fc119087fdd7a2820997fdbaa35fb98c1107,0x7bc030183e30090030019327fd87affc4ffd7b3992a7b5ff8a8589957a39c4,0x3003c0200b8043fcb2fdfd3129ffdffa7f9fb7d7907bfc7cb57aaa130dfb9f992a7b5ff89810ffdd7a107,0x2002858994fa3a80a4b9fd92a35fb98c1043])]),(38,9,[(1024,E1182Graph.startAt 47,[0x20020d8294f9ba085fb9ac92a35fb98c1043,0xf83002a1b0dfb97aa130dfb9f882,0xc01000d8101b000f81803129ffdd7a787d7c9ff97c7b7afa3d2a5b09479bb9da48378a9925fb0d281c6,0xf80593060c03068807c7fbfd2fcf84fff9fd1195828d7a4983,0x2019f0200c37afc9bf9434affd97ba0d829579b995a428fb00c4,0x200195a80c7a3195a428fb0042,0x40195a428fb0195828d7a49958c82fd2195844a7d0995acb27c0845,0x200195a428fb0195a80c7a3042,0xfb0039a0b2fc5830a1bafc59082,0xe3c010039a0b2fc58395a4b0fa84159cb0fa820902dfb9f98902dfc278c5,0x20028589947a3b0a1bafc59042,0x1001925f8350a9925fd2b00842,0x10012043dc8837d2b0a1bafc5920902dfb9f98902dfc27884,0x20028589947a3b0a1bafc59042,0xe9003c0006b00395a4b0fa820902dfb9fc129cfdfb0b9a0b2fc58144,0x3c000e90002e380190a7fdf82c129cb5ff8b9a0b2fc58395a4b0fa820902dfb9f945,0x10000e806bc003e3004129cfdfb0b9a0b2fc58395a4b0fa820902dfb9f984,0x1001925f8350ab9a0b2fc58042,0x2002858994fa3b0a1bafc59042,0x24980eb80002a00a179f830facbd47fdb78a9930dfc27c2cb0df9bf944,0x3e20082e00eb80006b9da428fb042cb0df9bfb95a50378a983,0x7a0ab00006a00a810da7b9fcbc7db7d2fb0527959fbc2cb0df9bfb9da80c7a33925f8350af87fff9d7930a9cc27d9148,0x80305a549fb93925f8350aa11df8350a843,0x24000fa40b0493dfa51b9a0b2fc5830a1bafc5930aa439fd94159d4afb08c5,0x28000fa003925f8348aa820997fdbb05ca1579bb0a1bafc590c4,0x340926100ad130a1bafc591925f8348ac8d8451fb92858a1579bcadb541fb9105,0x20030a1bafc5939da428fb01925fb0ca8043,0x20030a1bafc591925fb0ca8042,0x1001925f8350ab0a1bafc5930aa439fd939a0b2fc58044,0x30190030099327fd87aa131ffd87aa9930dfc27c3d4adfb0fa8589957a38c5,0x3e3c002e380498942ffd8101fd8fca7b9da430fa8395a48378a904,0x3c00262810da7b9cc98df84512b9da430fa8395a48378ab0aa439fd9085,0x2002858994fa3b0a1bafc59042,0x1c0206a820d97c9bc129cdfd0b39da430fa8395a48378a884,0x22e1801925f8350ab9da430fa8395a48378a883,0x2002858a14f9ba80a4b9fd930aa439fd9043,0x2002858994fa3b9da80c7a330a9bc27d930a9bdfc21044,0x1c0100080211dfb0d282810da7b9fb0a9bdfc2130a9bc27d93925fd2b00fbfcb57a7848b847dffa7b2fff9fc15197da7b07a058d49fb90ca,0x10030a1badc791925fb0d2839da428fb0043,0x2001925f8ca831925f8348a842,0xba802c01020c9ffdfb0aa439fd9304a55fb9949db0157a431dca957a40c5,0x2001925f8348a9925fcab00842,0x8030524959fb9925f8348ab925f8350a843,0x3808807c7fab7fbc9958b257a8085a514f9ba91b0a7fdfa09285fb9f885,0x49800880280240980005a00a0902dfb9fcc7d2b7dbfc129cfdffb7bcc7d37fa9920b2ffd8205,0x2418841a01807bd7c78fc820902dfb9fa0982dfb97903,0x410013001e00498804131cd5ffafbffc78cf81925f8350ab95a80cfa3184,0x1001b0300049880101d20ffdf995a50378a9958b257a8395a4a8fb07bcc7fb7fa945,0x3c003e3804c3d32ffdf9021ffdff899207fdff8d0cbffd87affb7a17f9c20902dfb9fffc4ffd7b39018ffdffa0c8,0x1f02009b03c01e00a038028053fc80fdfc79f8795278f9f9437afa79907fa578a0902dfb9faa130dfb9fa06,0x41a068009804c3fdb7d2fb0aa4b9fd91925f8350ad37c11fdfcc131fd5ffaa0902dfb9f906,0x3016001b80348b000170038061920b2ffd85483ffdc7a54b3ffdfc2243,0x1a03009e028038079f8f952781810ffdd7a79faf9427b31a947dffa192280ffdb1920b2ffd82a130dfb9ffbfd7c8c784129ffdffb20902dfb9f94a,0x1009e0007a801c01807bfaffc0fb2810da7b9ffb7d7c1cf948b87fdffa787f9978d7fb7c11fad7b1a947dd7a30a2997fdba820997fdba0902dfb9fb9da428fb018b,0x2039e03004232cbdff9d3fc887dfc7da390ca831957d8fa879958b2d7a00c5])]),(50,7,[(1024,E1182Graph.startAt 51,[0x2600602e3800a0190a7fdf82a0902dfb9fd48bffdf82943,0xb01418782a018008020902dfb9fc9187d5ff8fbfcff8c783920b2ffd8392280ffdb1925fb0d281925f8350a987,0xf0049b800590401925f8348ad487d9fc17b1d944afd2143,0x3c01000022c192003e3001f038020902dfb9fd403ffdcf8f9f94b7afa79f8795278a858a1479ba45,0x1c03a0206b80197828fda7cc3affdf8b102,0x18000fb80195a530fa80c1,0x2007803806b092da7b9fa195fb0c28483c7fdfd242db54a7b9904,0x4843ffdffa2810da7b9fb092da7b9fc2b27bdfc9c2bb5a79cfd3cc7fd87b2820997fdbaa35fb98c9411d25fb07809,0xe806800cb53ffdfc2c8d7daf93fb0da9957a3c2db54a7b9b9a5f8340a8c5,0x3001002195f8340aa810da7b9f9920b2ffd839a5f8340a884,0x1001925f8350ab9a5f8340ab95a80cfa3043,0x80b51280a195fb0c2842db54a7b9a8589957a3b0da994fa38c4,0x7a303000012802003b4d25fac7fbd37c7fca9920b2ffd82818da7b97a810da7b9fa11df8348ab02411cfdb987,0x236180195a80d7a3081,0x802085fb9ad12a35fb98c92a5b094f9ba0d829579b844,0x2001925fb0c283925fb0c282a5b094f9b843,0x1782800592861402869007bfcffc7ab7847ff9fd1195b0a57ac195828d7a41c4,0x200a409003004931fc5ffa9925f8340ab0a2997fdba810da7b9f9920b2ffd842b491ffdbb925f8340aa09285fb9f908,0x3001925f8340ab925f8340ab925fb0c28209285fb9f9925fb0c28045,0x59380195828d7a41925f8340ab925f8340a995b0a57ac084,0x3800590401905fc2350c2b491ffdbb925f8340a995828d7a41958b257a81958c02fd20c6,0xe9a0006280a539fd930da4a9fb940d84d1fb90c3,0x278059186240186a007bfd4c7fb2f847ff9fc9195828cfa4195b0a4fac184,0x200195828cfa41925f8340a842,0x1300012401002007bfaffc8fb42994fdfb21041ffd8fa2810da7b9fc0907fdf9a3920b2ffd830243d1fd931c14fdafa39da80cfa31925f8340a94a,0x1a0130241a001003007bfcfffd7b409059fd27d1187fdfc0b920b2ffd81925f8340ab92280ffdb1925fb0c28187,0x360262019003c0006cc7bffb57af8797f9ff8b2bca5f9c7c3b4a5fd2fc0ba7d587a9920b2ffd8186,0x26202b80b092da7b9fb021c4dff910982dfd27c0bd25f82fc3b4adfd278c5,0xf0001803001200041780fff9d7953cc7fdffb10a9ffdffa40bfda782fcab27bdfc1cabb5a79c79009ffdd7a2a5b09479bb05491fa5c189,0x1e02001a04abb5a79c7909a85fd27c0bd25f82f90982dfd27b021c4dff9325acb9fc1307c91fda42195f8348a8c8,0x1a0180b80006bc04c7fbffb5019087fdffa307a194dfc325acb9fc13092da7b9f945,0x2002a5b09479bb25acc1fb9042,0x18080fa06ba01c03808594c7fbfd3787b43ffafca19087fdd7a2a5b09479bb092da7b9f9c5,0xf906006bc0200900197cab7df84afb439df952bc0a7fdfaa5b09479bb8540a7fdcaa35fb98c11920b2ffd8187,0xc0306880195828d7a4995b0ad7a48c2,0x3008f80e000f8c0437bd4fdfaa0fa817d9b9810d7dcfa508491ffdfb0a9bdfca13051c5fa49146,0xa018902dfca7c0db84afd239d8b2d7a4843,0xa00200811d7dcfa40db84afd24909d07fdaaa5b09479b884,0x200280a4dfc194a28c7d839aa5b09479baa35fb98c1044,0x6006826384c0d7a5f99230affdff87f9978fcbac34fdffa43b2ffdcfa40cb855a7aaa5b09479bb092da7b9f8c8,0x2003c00060a030002032bfda7947aa5b09479bb2c3ffdffa40db84afd21810ffdd7a2a130dfb9ff87d11f8fc987,0x3c02000a07879ff97d099082a7fdfb84c0dfd27aa5b09479b997fa2f8b7b2bfda79479810ffdd7a40db84afd20c8,0x1c00f0206a0050f9487df9f87d7f9c797b43ffaffa40ba7cd87aaa5b09479bfda0994a83b092da7b9f907,0x3002a130dfb9f841,0x30080600683e3000f840db84afd27c7bfb52fcaa5b09479b983,0x800400f02a01000700c07d98aa4b90787c91f8d79925fb0d282a5b09479b9c4])]),(49,14,[(594,E1182Graph.startAt 55,[0x38000f9f01c020680bba0000aa10b5fb9fbafc8a7dfc10982a7fdffc7f87cd7baa35fb98c9205,0xa800cc7d2b7dbfb0aa4b9fd9082,0x30000eb801f0200a179f830faaa130dfb9fb0aa4b9fd9143,0x284a002802118b2ffd82178b1fda83978b27dafd34c7fdfb9c88525fb9faa10b5fb9fa809ffdc12425cab1fb80c8,0x1304054487fdff9c11d2b7fd8495031fa5faa10b5fb9fa809ffdc124ab39dfc27c25cab9fb01925f8350a888,0x2002195f8348ac249bb7ad8042,0x410841028010804adb9357a44adb53a7c138548a7fdc211df8348aa809d5fc212a58b1579b946,0x902000d00078360f02018940801e02c018a97fd87a3850ca7fdffafb7f9c794131cfd87a9920b2ffd87c7d7bfcf8200957dcf9992a78d87b38548a7fdc499035fc27b09ada7b97fda392d30cacc,0x40415d29cfb01925f8350ac159c837d2843,0xf003600f8803c0006b80b2fc11fdfb997fa0fa87a0d83c9fd130da294f9b9c4,0x3001c004014010a029ffdf90982a7fdf9018d7dffa20fa817d9bb051cdfa411925f8350ab0da294f9bc11d2b7fd8108,0x7be0003d4bc7fd87b39dad327c0aa10b5fb9fb059cc27d10c4,0x2019e01801c001601f1a001738080f8360078f0006192a78d87b7c7cffd3f838548a5ffc1920b2ffd87c7cffd07bfda392d30cb86,0x1a028000f806bc0380081957dffa7c54ffff83b9adfc2530aa130dfb9fb8548fda7c2118b2ffd8186,0x2803003802808019e03809402820997fdfaa78b17d9bcabb7fdfa41009ffdd7a3051cdfa41192a78d87b1925f8350afdb1bad0c1208,0x380059040411d2b7fd84951f858fb3059d427c91925f8350a8c4,0x3002a10b5fb9f841,0x3c0300100b804ac37fdf9bcc7831fdfd4ac37fdfb9f87fa0fd17aa10b5fb9fb9db0a4fac39dacb27c0907,0xba019e0200b004c57d9fb07fdb1a1482c2a10b5fb9faa130dfb9f944,0x591402a10b5fb9fcac37bdff9d04fd9f9479925f8350a884,0x10000f880102b008f07c787fd1fcb854a0ffdc2809d7dc2130a13fdca9a821d5fc0930a13dfca9986,0x260020f00802003854fa58fc1920b2ffd87c7d7fcbf82809cdfc212a58b14f9b945,0xa049882dfc2540d49dfa83a0902dfc9faa58b14f9b844,0x3000493848f0280a80300860059202980040521031ffdfc91828ffdd2818c4a7d95087d9fc97aa10b5fb9ffc7cfd787bc11d2b7fd83051f95a7c1925f8350ab09,0x3c00a0197b0a7daffda0b2d394d4883dfc27883,0xfa008b0280300006a91b0a7fdfb854f8da7c192a7fdfb0a118b2ffd87c54ffff83b9adfc2530aa130dfb9f987,0x2029403800403809497c7cfd787bf810ffa7f9d3fcb47dffaa78b17d9b9925f8350ac11d2b7fd8186,0x70009180100040411d2b7fd8504fd9f947baffc7a3789925fb0d281925f8350aaa10b5fb9f946,0x2e281a0083e0028064b43ffdfd2a109ffdf82c3cd2df8b7983,0x2c03c028183e28099327fd87a99207fdff8cc7d32fdbfa109ffdf82944,0x3c02009f000fb8018019207fdff899027fdb78992a7fdfb0c25b80b7d2984,0x28182e00280eb8028012030000a9f0006a00fbc7ffcfd37cc3ffb7d2d47fcf8bf82109ffdf82aa130dfb9fb05,0x2c002e2800069f0202a00a179f830fafcc3ffb7d2a109ffdf82aa1b0dfb979c4,0x3c0006a00aa130dfb9fbacb0dfa478c2,0xeb801c0206a0fa817d9b9925fb0d2830aa4b9fd9103,0x2d1006a03b0da9947a3b8448dfa57cadb53a7c1cadb9a57b40c4,0x2d102e380a195f8348aa8589957a44adb53a7c18c3,0x12412c1004150ffdf82c3d7dafb0fb0da9947a3a195f8348aa8589957a428094527d98c6,0x38000f83e381806be001e30099327fd87aa01,0x1c01003003c03800069e0180300997828fda7992a7fdfb0a42,0x3c03001817d8fd27aa130dfb9f882,0x3c02e002e180800a0197fdff89817d8fca7d47cb2fdbf98a02dfc97b92a535ff8bac5fb4a50946,0xf002e3c03801817d8fd27ff87a17f9d2a130dfb9f903,0x1c02069802858994fa430da9947a39925fb0d280c3,0x202003000360f000fa8030099327fd87ab129ffdffa192a7b5ff8fc54ff8ff82a130dfb9fa05,0x3002a130dfb9f841,0xf0300b002a1b0dfb97aa130dfb9f8c2,0x1000a00ffd7c4ffb8f8907fa7f9a195fb0c2842db53a7c9b07c11fda7aa5b094f9bb092da7b9f8c7,0x140100003800b80002300026200b4078faff9bf97c7cffbd7b78f97fa879d343fcdffa7887ff9fd17fd47fcf83ff80ff9fd14101ffdb7a4c33ffdd7a10a9ffd87a3092da7b9fc2cb5a79bfa8c,0x41150380001a001407b4affb97a2810ffdf9a3aca7fd8fb7c7cffbfd378797fd0f9ffaf97cf8bd3cc7fdffb411835fd2790fa81fda7f87f8fd7f9305411fa5fc2b27bdfc990982a7fdfaa35fb98c918e,0x180340300307c11fda7b24c2df9bfa195f8340affd787cf8bc34fda79bfd34affd97bf97828f9d7c118327fdf90982dfd278c9,0x2001ba4280803b00200f87f8951fc7bffc4fb57fbc7ffcfd31018ffdffa7bff8fd2fca195f8340acb539dfac7aa10b5fb9f9c8]),(430,E1182Graph.startAt 56,[0x3000009002413c020098127fdc78c2db53a7c9b07c11fda7b9aa4b5c78b092da7b9ff8907fa7f9986,0x1a4380280a41000803bc0201802b002009018ffdffa3092da7b9fc2b4a5fb9fc0a03d5ff9b9dac327c8b9db0acfa45343fcdffa78f8297a7d192287df8b78ff997a87aca,0x1600038029502008033007c7d7f9fc81817d8fd2790fa81fda7b92a7fdf8b081957dffa392a7fdfb0c2b39dfca7d34c7fdfb9c08525fb9faa10b5fb9faa130dfb9fa195fb0c281cc,0x130010982a7fdf90a029ffdfd0907fdff9b05411fa5fca3ac379dfffbafcffb09018d7dffa78ffa2f93fd3cc7fdffb48547fdff9c2cb7bda79c15031fa5f9925f8350aaa10b5fb9f88e,0x2411a0100180300307c11fda790a02dfd1ff87d7f97f8d2fb90fdfcfbfd7fc8fac17831fda790fa81fda52195f8340ab9da4b2fc0907f9fd27894a,0x3c03a014000f840007001806b00280d4c3ffdffb3b54a5fac7c087da7b9f90a9ffd87a5433ffdfca79087fa7f9b092da7b9fa87,0x38010010fa81fda7a195f8340ab9da542fb0883,0x340005800b0000fa00a878997da53092da7b9fc0f83d25f9c11fdb7ca07da13a9cb0a195fb0c2842db53a7c9b07c11fda7c8d2ffd97b989,0x2c0110150200b403007bfcffb47ab092da7b9f997a80fda32195f8340ad187da7c0fcbffd7b47ad343fcdffa3857da7c0fc997db7c2fc0f83a7dd1992287df8b1920b2ffd818c,0x4010014008217fdff9b092da7b9fa810a1ffdff9087fa579b92fda7b0cfc7d7f9cf842b39a7fdc9925f8350aca32c3dff9305411fa5f992a78d87b4159cd27b04087da7b9f9810d7dffa0ce,0xd8c01a0180080fffcfb7bc57c7b7ca3f9fcfbfc57b2f87fc7d1f8c37fcfa3f9d1f828fd9790982dfd27c087da7b9fb92dfd348a149,0x300006900001a80802d4c3ffdffb543b7fdfca78907fa7f9bb54a5fac7b0da994fa3985,0x3c03603403e03002195f8340aaa10b5fb9fb041ffd95278907fa7f9b0aa4b9fd9145,0x69e03c03410163011c0200900307c11fda7f8fafc9bf952b8ffdfca533c7fdfca4131ffd87a30da994fa3997a80fda7c0dd184fa3a48,0x2069503001411701001511009ffdd7a53cc7fdffb7c7d7f9cf878907fa7f9a0fa817d9b9925f8350ab05411fa5f9c7,0x1e00ac1201c03001802195f8340aa19037dc78fc7b7ca7b9d0cfdaf93fc2fb4ba5f9b07c11fda7d0fa814dfbcbd7dafb0ff87c7fa7f9901fd8fd2790982dfd2798b,0x502012810da7d1fb92b7fdcfa4c53ffdffa4131ca785fb09ada7b97d34bda7ac7b84d5a78c7c118327cdfa818da7d17889,0x2012002c025053ffafc8fc304c1279dfb092da7b9fb84d25f8c7992a78d87b2810ffdd1a211dfb0ca84118327cdf908,0x500102012c0005a0005143d4ffdb7a7bfd7fc8fc1928ffdffa3019427cdfa810f9dffa10a9ffd87a4bb47fdd7a18a97fd87a309ada7b97c2bb7fd9fa4118327cdfb84d5a78c7c131ca785fb092da7b9f9ce,0x10100417fcf857fc3a8ff97b9fa7fc7857fcb992a78d87b4c3b7fdd7a3847da78cfb84fda78c7cab27bdff942b27bdff9d0987fdff950907fdff9d3c37fdffcb92a7fdc8b304c1279dd39aa7fdc0b4118327cdd3092da7b9f8d1,0x2102012702000c078987fa7f97fcf87d7c3a195f8340ab04c1279dfcbc37fdd7a39aa7fdc0b2918b5fd27c9c032795fb952cb7a58949,0x4ab395fd27b04c1279dfc88525fb97a818d97d27b09ada7b97805,0x801c34d25f9bfb9db0ad7a439dac327d0b0a2cb9fd942b525fb9f885,0x161e001003640d03cda79b0a2cb9fd9384d25fc0fc0d03cfa59c9d83457a0905,0x1e0202a0039aa7b5c78b9b27ad8fc30a2cb9fd940d83ca7d1b0da194faba195fb0c280c6,0x2000400504c3b7fdd7a2810ffdf9a78f8297a7cc9dc0857a3380cffdc7a192a78d87b3051cc7a59305411fa5c9932d7dffa30a2cb9fd90ca,0x3c0251340380300537bcc7dfa9018ffdffa7a7879489c7fd07c7fc890a9ffd87a307c11fda4b092da7b9fa810ffdd1a2195fb0c28149,0x780680603654c07fdffa4c53ffdffa4abb7fdffa4bc37fdffa787f97d0fccc507fdffa10a9ffd87a4bd47fdb7a4c33ffdd7a1900ffdafa3092da7b9fb84d5a78c790c,0x3c01e87f90ff9fa8408525fb9f9810ffdd7a081957dffa4c33ffdd7a2195fb0c2849847fdb523092da7b9fb84d25f8c7889,0x380a00203b8078f97d2f81cc7bffb57a192a78d87b434fda79bfb84d25f8c7b092da7b9fa195fb0c28107,0x14000105004128a13fdff9a820997fdfa918b27fdfd0907fdff9a897da7b9ffb7bcc7a7afff87c7d4890982a7fdf9009ffdd7a4c3b7fdd7a10a9ffd87a305411fa5cb092da7b9f90d,0x300340100980787f97cf9c4abb7d5ffa3021cc5ff91081ffdafa2918b5fd27b84fda78c7b0a93d27d9907,0x2501801403403007810ffff9d787d7f94f8909a85fd27b9a30affdc307c11fda490982dfd27c34fda79bfa195fb0c283092da7b9f949,0x1068190013000117bffcc7b57d34b9dfac7c11835fca790fa81fda7fbffc4fb57c2d37bda79d04c7fdff9c3539dfa4faa10b5fb9fca5c103f9b14a,0x251001a0053cc7fdffb304c11fa5fd3c7db7acf90fa81fda79925f8348aca4301d97b987944fdf8b0aa539fd90c8,0x110503402c0384a417ff8fd7b82d34c7fdfb9fbfd7fc8fc2878997da7984d17d8fc5344ffdfb9aa10b5fb9fca4301f95b9925fb0ca8189,0x180080000980d228b5fb97cab5197fdba1a978d87b395d20cfab30aa539fd9395acd27b0906,0x10200050392a7fdfb0cc537fdbf9c91d0fdf832a10b5fb9fb05411fa5cb0a5fb9ca93041dd794a4084a5fb9f8c8,0x2002195fb0c282195f8340aca41bdf8b0043,0x2102501003c02513802007887a17f9f90fa81fda7d3ffafc8fc187f894a7c307c11fda4a195fb0c2839db0a4fac1c7,0x380007a018023c0036184b000123808039e0300900197a80fda7b041ffd94a7992ffb78a4c79d07dfb7992ffa7b0992287df8b7bfd7cfc78b9db0acfa47bfcffc57b2810ffdf9a2a10b5fb9fb092da7b9fb8c,0x23c03803004c7d7f9bf879f828fa15392a7fdf8b2195fb0c282a130dfb9f90fa81fda7906,0x3802002810a1ffdfb9db0a4fac2195fb0c2839da4b2fc0b0a13affd9885,0x10503001c005114054fc7f9b7854c07fdff9aa10b5fb9f9925f8350ab05411fa5cf8ff92fa7bd1c835f947987,0x2a0040a03cdff9b9db0ad7a439dac327d0a195f8340acb3d25fc2fa0da814f9b886,0x200101b092da7b9fa810da7c9fd1937fdc7acb3d25fc2fc0a03cdff9a0da814f9ba195f8340a887,0x100b003c02a034032542df9bfa195f8340ac918ffdf82aa5b09579b944,0x300000b412403019427fdfc918ffdf82b07c11fda798902dfca7b0aa539fd942bb4df9d242db4ba7d1907,0x38098902dfca7b854a5f8c7b0427fd951c2b39dfca7a810d9fca7b092da7b9f846,0x1000e0080a810d9fca7b0a93d27d9c918ffdd02b0a13afd59b92d237fd8b07c11fda7c2b39dfca7c084a5fb9f8c8,0xb92dfa530cc2db9a57b4c2db4ba7d1b92dfcb50a044,0x1501133c03803928b27fdcb021d45ff94357da79bfb854a5f8c790982dfca7b092da7b9f906,0x2e38035108481f0205148ffdf82c0d83ca7d1fc7fcd7fbb42db9a57b4a80954a7d9985,0x15030035103e7c7fd4ffbb7c7cffd07bc0c83dfa5799327fd87aa8589957a4905,0x21501003c0219037dc78faffff9b493011ffdc7a2195fb0c28197b0a7dafd2b8fcdffa3854a5fc0ffab17fa7f9c0d83ca7d1c0dd184fa3a810ffdc9a307c11fda790c,0x50284bc03002810ffdc9a7bffd4ffc37d7cffb878a17a80fd9b78f8795279a19037dc78b922ffdfb0fc7d7f9cf83092da7b9fa195fb0c2810a,0x3c0340300b00384c0dfa57f87d78fc9790a9ffd87a21a97b5ff8c17831fda542fb4ba5f9a195fb0c283092da7b9f908,0x1400591101c0100151507fcf9c79787fd7cf90aa10b5fb9ffc7cfd787ba897da7b9fb092da7b9ffc7d7f9cf8411835fd279925fb0d28189,0x30008c8803501004087da7b9cd4baffdff8987f97c0fa54b8ffdffab07c11fda7a810ffdc9a2195fb0c282195f8340a987f897a7c30a13afd5994a,0x35008010050cfdaf93fc2fb4ba5f9b07c11fda7a195fb0c287d90b2539aa8589957a48c6,0x284ac00261c02000700320302931ffdffa2810ffdf9a7bffd4ffc340d03cfa59c98525fc0ffc7d7f9cf83092da7b9fa195fb0c28392fda7b0fb84d25fc0fa0a,0x2028160103c00a438020049087d5ffa40dc9857a3997b0a7daf9018ffdd7a39b27ad8fc384d25fc0fa195fb0c2842b7da7b9fb092da7b9f9c9,0x2001010593008e00503801001402918b27fdfb92fda7b0ff8797fd0f9d0f9487df9d2b17fdff9a820997fdffafb7f9bf97fcc7fd7b82810ffdf9a28a13fdff9b84fda7c0ffbffaff8fcfc7d7f9cf810a9ffd87a30a2997fdbf8faff9bf93092da7b9fc11d25fb07b05411fa5fb01945fd27a54,0x140180084b00180fbfd7fcaf8a91b0dfd27b84fda7c0fffcfbd7f88307c11fda7c9a07fdfc0a195fb0c287fd3fb7c2ca195f8340acb43ffdd7a30a93dfd21b0a93d27d9d192ffdfb0d192ffdf8b392d25fb0f94f,0x212200a501403410800a40e01802007ab17fa7f9b041ffd97a42b7da7b9f909a85fd27b011ffdc7a7fd4ff8fb87ffbfc7b4d7a1b7c2bf9411fda7b07d0f8297dfcb092da7b9fb07c11fda7cb43ffdffa7bfcffd478a81958fd27c9087fdfd239a30affdc5197d8fa87a195fb0c28293,0x3c02c001701f200301b80870300518490ffdc3928ffdd7a217a80fd9b39a5fc2cb0a195fb0c28245,0x3003008503848591407aff90fa7bfff8fcfb82fc54ff9ff82a10b5fb9fb92a7fdfb0d0c87fd979c2b27bdff9d4c07fdff9985497d8fc411d237fd82a313fd8f9f87c90f9fd1925fb0d283092da7b9f98e,0x100a001058e00a01001810ffdcfa7b57a979ffb0a93d27d9fb7bfc527aa195fb0c2839a5fc2cb0b0a13afd59c121fb5ff8392d237fd8c084a5fb9f98a,0x180240301a1234020049187fdd78c9087fdfd1fbfc7b7a7cc121ffdfb0219037dc78b928b27fdd2195fb0c2839a5fc2cb0988,0xc00e000707030084039aa7b5c789018d7dcfa7bffaff8fc9925fb0d28415031fa5cb05411fa5f986,0x8010d829d7a49085fd22c9b958b2d7a4843,0x25024018030aa539fd93928b5fd279925f8348aa810a1ffdfb0a93d27d9c2b39a7fdfcab5197fdfc087da7b9fc887d97d1fd228b5fb97b04c11fa5f8cb,0x2502412407929ffb78a39aa7b5c78fbfd7faff8fcfc7fb079c2b39a7fdfffc784fd7bffcfb47bfd4885197fdfd19028ffdcff8bffafd27fad7f97b8c8907d5ff9c2b27bdff9b9fa432df8c11835fca7b04c11fa5f8d0,0x8170019702003c00062809018ffdffa54c3ffdffb192287df8b3b54a5fac7f8f97fa879d433ffdfca10a1ffdf82a9b14fdffa208,0x32036000b806280be0281a00787f9950fc54bb7fdffc3197dafca7992287df8b192280ffdb205,0x220180088090020028099027fdb789018ffdffa7887997fa4192028ffdffc7cffbfd331a94fdffa30da1947ab992280ffdb42bdfca5309c9,0x36170006bc028090032fc91fdfb997fa0fa87a0d829579c20d83c1fd1184,0x797005930000fba0089a0681f081fc7fcf8d782810ffdf9a10a029ffdffc7d7fc87b30a2c39fd9192a78d87b7c7cffd3fb31a94fdd7a288,0x6543ca5f837841,0x38000f83e300190a7fdf82992a7fdfb0902,0x2603e02e00f83600eb8080630da1947abf87fcf9d7942bdfca530a03,0x1e012010054083dfca7997fa0fa87b0da1947aba0d829579c0c4,0x38080fa819703c0300192287df8b4c7b857dfb192a7fdfb0aa130dfb9f9817d8fd27985])]),(61,2,[(1024,E1182Graph.startAt 57,[0x20020d8294f9c30da1947aba0d83c1fc930da439fc9044,0x2063808702003800361e0206992280ffdb4c2380ffdb202,0x26036380120380f87f9978fd1932ffdffa192a7b5ff8f87fcf9d7948c03dfd27d37bcc7dfa992280ffdb2810ffdd1a307a194dfc149,0x380806a000361e80267f89fd2f8148c03dfd27cc33ffdd7a192280ffdb2931ffdffa185,0x50100226200180b807b7cabfa7c787f9978d7cc7fbfd3781932d7dffa7b7bcc7a7a997a80fda7b0da1947aba810ffdf9a48c03a7fdfb0a2c39fd918a,0x10020d83c1fd130a2c39fd930da1947aba0d829579c044,0x326380b06b0042a3ffdf8b30da1947ab995828d7a4903,0x1f380b800590c00401810d7dcfa192a78d87b42ba7fdfb09925fb0d28491d087fdb1925f8350ab051c5fa49187,0x10098000603e026381806d34bffdafc4bd47fdb78992280ffdb1c3,0x683e10038080fb819e0300087d11fdfcfb7f997a2f992280ffdb203,0x3818263007c54ff8ff819327fd87afab17fa7f9d04c7fdff8fc7fd4ffbb2a130dfb9f992028ffdfa810ffdc9a0c8,0x20030da1947aba0d8294f9c20d83c1fc930a2c39fd9044,0x1800703000e029a17b5ff8d4f838fdc7aa130dfb9fc9187fdd78992280ffdb105,0xa6041000886006bc04bb52a7fdc2a35fb98c91920b2ffd8787f9978c7984,0x86a00cbd7db7ac7aa10b5fb9faa35fb98c9083,0x209a019e0340086aa5b094f9bc2fb194dfbfc7d7cfbf8197828fda7aa35fb98c9145,0x6807a01a009782007cb3ffafc21925fb0c282a5b094f9b983,0x140286900195828d7a40c1,0x493a010000b859000a0010982a7fdfd4c3ffdffb1009ffdc7a42b491ffdbfc54ffbffb20fa817d9fb9dac327c8b9db0a4fac1c8,0x980780930000fbe0059280d14031ffdffbffc4fb57fbffcd7c78aa10b5fb9fa04,0xd80fb80001be028080b859282d4c3ffdffb39db0a4fac7bd4ffc7fb20fa817d9fa44,0x241080a49300086800a007bfcffc2fb2178b1fda8192287df8b39db0a4fac39dac327c8c2b491ffdb9c6,0x24100f9702019e030038000b8497c07ff9fd11925f8340afbfd7fc8fc51187fdfc0a0fa817d9ffbfcffc57b2a130dfb9f9925fb0c28248,0x59040543491ffdf995828d7a41925f8340ad407d9fc97884,0x340086997828fda7b0da994fa3882,0x86a00aa10b5fb9fcbd7db7ac7b0aa4b9fd9083,0x60513800a607001f059017340086c297db7b9fa820997fdffc7cffbd7b20fa817d9ffc7cffd3f8192287df8b7c7cffd07bb0a2997fdba88,0xa605038080f8591a0300bc0340407d11fdfccabb7fdffa4c7fb7d3f83092da7b9f980957dc7a7c54ffff83b0a2997fdba0fa817d9ff87d11fc0faa130dfb9fa4a,0x86b4020da81579bb0a29957db882,0x101b402783e0180a5810982a7fdfd3cc7fdffb4918347fd8aa10b5fb9fb0194c5ffa1925fb0c28186,0x38005920fa817d9f881,0x3808361e03800593404941ffdf83197a80fda7c37c91fdfbfbfd7cfc78a0fa817d9ffc7c91fb07aa10b5fb9f987,0x1c03808593002a130dfb9fcc7d7f9bf81925fb0c2820fa817d9f904,0x36070086bc03400a6380fbfcffd478b0aa197fdba0d83c9fd120d829579c9c4,0x3e05903a0100580a60360204afba0fdfffbffcd7fc37c54ffff83a0fa817d9fb84d20ffdc7d8829521cc0dd104f9bc0d83c9fd1208,0x502869402a6280547fb7c9787f8bffafca195b0a57ac195828d7a4144,0x3c003c059380b4001f3018787bfc7d7cfb49187c5d78fbffcd7fc320fa817d9ffbffd4ffc340d49059fb9925fb0c28207,0x2809781603001001404b7bd47dfa9810d7dc7a4118357fd8d08411ffdfa0fa817d9b9925f8350a9925fb0d28187,0x3000583800403a41702808591404b547fdbf9f8ffaa793fc151f858fb1925fb0d281925f8350aa45,0x30014020fa817d9b992a78d87b1810d7dc7a3051cdfa4130a9bdfc21085,0x3e00f81e3c02787da0d39c287da0d394a84101cdfb0f992280ffdb144,0x401925fb0d281925f8350ac118357cd8b019455cfa044,0xd1006a26040200007a069c043a8ffdffa7fc787cf8bffc7cf8fb87ff87f9c7930157fdf9a4bb2ffdc7a787fff9d7952935a7c9fcbc2ffdffa43caffdffa19507fdffa20b,0x3002a58b1479ba0902dfc1f842,0x1701003c030031a94fdffa7bfc7af8cf997fa0fa8790987fdffa4931ffdffaa810da7c1fa0902dfc1f9920b2ffd838450a7fdffcfd7fc7fb90a,0x38003e200281a0902dfc1fffcd7fc7b3a0da81479bb197dafca7904,0x3002009203c0547b80fdfc9817d8fd27b9adfca530c18dfd2c822a130dfb9fa0902dfc1f906,0x16012412000f970202bc0300547b80fdfc907f9fd278cbffd7b47afbfd7fc4f8901fd8fd27a0da81479b881257dc79b197dafca7aa1b0dfb97a09,0xfb002a58b1479b881,0x3003c0200100197fa0fa87aa58b1479b9920b2ffd8103,0x30083e00fb003c02a58b1479bffb7d79fc9192a7fdfb0990a7fdf82944,0x1809600c03002260c10d0300a069000d11c0380c7fdcfa432bffdcfa19507fdffa38c2ffdffa19537fdafa7b57ff9fc953cb7fdffa54487fdffa7857ff9fc97bc7cfab78fc3fcfa8789928ffdffa19507fd8fa52937fdf9a43a8ffdffa787d7f9cf97b7d7f9cf950907fdf9a7c7fcfbffafbffcfc7f8a810da7c1f99537fdffa42b8ffdffa3092da7b9fb18,0x300200cbb2d5fc27989285fc2798902dfc27883,0x200425a80cf9baa5b094f9b842,0x3403c0120200b803007b2a7c9fb92131ffd87a98902dfc27f87f8c79d7c25a80cf9baa130dfb9f986,0x34003e0223c00009402809202131ffd87a99327fd87ad4c3ffdffa98902dfc27b24fdaf93fa05,0x1782001203c0380324fdaf93ffa7b0179fcd47f8879fc98902dfc27a137d9f82f945,0x1600262000203c0178200b403002131ffd87acbfc32fdfd2137d9f82faa1b0dfb97c118f85d7aa45,0x24000e80ba0000ac354daf9bfd4bb7fdffa98902dfc27d4c3ffdffaa118f85ffab9adfa4b0c146,0x3803c03202007bd4fb7ffc302157dff990a029ffdffffc7cfbd0217828fd9ffbffac78cfc17828fd9fb9adfc348a39adfa4b0c787fffa7d12a130dfb9f98902dfc279021ffdff890d,0x300360006b4000fb203802007c7d7fc87ba137d9f82fa10829ffdff887d79fc12179f830faa17828fd9faa130dfb9fb9adfb44a0a08,0xeb0002a00680abc00029203807afb9278b530925afb9fb857d8fa47f87fd7a7f954c3ffdffad3ac7fdfc8b9adfb44a0aa130dfb9f9021ffdff8a49,0x3c030010030925afb9f98902dfc27fbfcffc7b2fa317fa879f9817fa378c20dfd2b81c20df83d1ab9adfca430b9adfb44a0b850ffdfc27bfb44faff9907da7b0fa137d9f82faa130dfb9f8ce,0x2000b802b40380300200101fd8fd27fffcfc7bd32179f830fab850ffda7c39adfb44a0907fa7d1f8aa130dfb9f9c7,0xc13001000809800407cfbffc37afbfc7ffcf8b1952dfca7ffc3ffafc89020d1ffdf9051ffd8fa7cfbffb47ac11828ffdf902509ffdfaa130dfb9fa810d9fc27b922ffdf8b3922ffdfb0fbfffcfb479925fd2b00f87d7fa7f91925f8350ad12031ffdff878ffa479193,0x30018a02dfc17fda13a9cb0842,0x30018902dfc27989285fc27b0a13affd9c20df83d1a844,0x36034002e3c0200920380300211837dff8d47fcf8bf82a130dfb9f9817d8fc27b92a4b5ff898a02dfc17a06,0x3c012200ab8002e300120006b857d8fa47d44bffdffa9817d8fc27d47b80fdfc987f97c278d4c3ffdffab92a4b5ff898a02dfc17a08,0x806b40200360787fc79d797c7d7fc87bfb7f997afc9817d8fc2798902dfc27992028ffdfb0da994fa3947,0x14034020030da994fa3f99028fc27b0aa4b9fd90c3,0x600a30000682a3217dafb9fcbc52dfb0f9817d8fc27943,0x1f00fb001920b2ffd80c1,0x30030a13affd9c20df83d1a98902dfc27989285fc27844,0xfb00200aa130dfb9ffda8cc20392118b2ffd80c3,0x30097000ebc036038030000faa130dfb9f9920b2ffd8787f997a7ca03,0x300189285fc27841,0x3801203c0300b0030a13adff998902dfc27b079cd25f954ff87bc7b2a130dfb9f989285fc27c20dfb9ca8147,0x72c0a019920b2ffd843b4a5fd2fffa9fc97b08c3,0x20032da4b9fc12a5b09479b842,0x2f0236101995a80d7a343db04d7a28c2,0x78e0301bc000fb002a5b09479bb07a1945fb992a7b5ff8983,0x3e3002c00070f80260223c09810ffdd7a192a7b5ff8c3fcb2fdfd7ab279479ba04,0x3018073c003e0f03c0ff8511ff8cffa97f9fb0c3b7da7caf983,0xf83002a5b09479b881,0x3000f82a5b09479b881,0x7b4000fa001978b27dafb05a439fc9423b05f9ca9920b2ffd8104,0x380340380b40803300a004abb7fdfa454c3ffdff82918b27fdfa118b2ffd8423b05f9ca9c5,0xe0380006060190a7fdf82b8d425fa84b0da994fa4103,0x200325ac39fc92a5b094f9b842,0x200325ac39fc92a5b094f9b842,0x1700334010001320042b39dfca7faff90f9fc90982a7fdff98fa07c17d043ffdffa109a827fdfd3fc7fa4f81920b2ffd8280a7fdb91b9dc2b27c818a,0x32c0b00203a007bfcfd347a9920b2dff839c24b5af82195f8340aa129f8d87b145,0x1300130079401702001001e0201faf97c9fb098907fdffa4bffd7b47ad3fc7fa4f84057da79bf9978b27da81920b2ffd839a42b7fd87affbc9378a49,0x3001c010010fa81fda798f8297da52195f8340aa17a80fd9b39da5037c28c5])]),(57,1,[(1024,E1182Graph.startAt 61,[0x1d03c303bc0ac0b0342b39a7fdfcbd47fdb781920b2dff810d829d7a4b9a42b7fd8185,0x3a0173c00123c09e001310029327fd8f9cbd47fdff82978b1fda798f8297da51978b27dafb9da543782a06,0x2038173402032c02013007918b2ffa7cc53ffdff84bd47fdff82978b1fda7b9c27b5af818a17fdfa839a42b7fd81c7,0x70017340030200036013544bffdff842b39a7fdf992a78d87b2195fb0c284bd47fdff810ffafd1f8484525f8bfb9c27b5af81c8,0x3c0b038303c003c3030e03002978b1fda7d487bf97c0d4f878c17ba03,0x7281bc0280a000364bfb547dfa992280ffdb325ac39fc9183,0x5803889801881d4bb7fdfc2b2994fdd7a08197fdffa143,0x36000fb003e0281836200109a7fdfa8192280ffdb1c2,0x1e02001002c00e0280970300081bc0547b887dfcf878bc7d21197a80fda310982a7fdfcbffc7b57ab2994fdffa547fbf8cf8192280ffdb3b7c2a7dfca91b0a7fdf9920b2ffd8799280ffa34a32c3dff9881957dffa28e,0x1502008078173404bffd7b47a9920b2ffd84097d87d1fc2fb194dfbaa5b094f9b945,0x10017000f930140787d11fc0faa5b094f9b942,0x340a000103c083003a0323c020101f1400173402918b27fdfaa78b17d9ffc54ffbff83b7caa7dfc30a17adff9f87d11fc0f980957dc7a347,0x700110361a034003001b1e001f3c081020038fd2a7df81978b27dafc941ffdfb01920b2ffd82920b1ffdffbd4ffc7f84941ffdf83307,0x14005803c01f01b0783c09e0019209a817fdf9009d7dc7a7bd4ffc7f87d994c2d30a44,0x7b402a5b094f9bfdab09d414882,0x39783c03a03801583603002129f8d87b7878d47f992a5b094f9ba03,0xfa81a808073401e0007a01bc00367a1280ff9b10982a7fdfa11a80ffdb4bb7da7d2ffc578fcf83b2cfda793ff990ffa7a8287,0x1201102002859301401007878fd1fc12a5b094f9b98d82957a41c3,0x700180381f38000b80f00b081b707d43ffcf8342b5f9d0cba129f8d87b283,0x300b81f2c0be0017081a80a7fdb91a129f8d87b3b4d2fda7c7c54ffbffb109a827fdf9920b2ffd81c6,0x1a003b6003e28197000bd44bffd87b7db1d428c9211a80ffdb1c3,0x18003e00f83a20193034001f2c09001703c0160036281909a827fdfa9327fdff9fbfcffc2fb082157dff9fc7cfd7fbb211a80ffdb1920b2ffd810982a7fdfbc8,0x15000f81a544b05f9bfd44835f9bf9920b2ffd80c3,0x17038094000f83e30010982a7fdf9920b2ffd8182,0x134bd305fa47d44835f9bf842,0x682e2009f02c18263c00c0192a7b5ff8990a7fdf82a02,0x3c01f02c02129ffdfb0ff87a17f9d0c2,0x2e34028589957a3a195f8340a882,0x79a00013801807f80ff9fd13aa34c1fd91978b2fa78143,0xcc20010043ffcfa579f9087d27f9f932fca7f9a1db0947aba1d828c7938c5,0x13402011920b2ffd810f829fda7cb4525fabfa11df8340afdb24398490c5,0x2c020001f2c0b00192a78d87b7af8ff9d797db2439849211df8340aa11dfb0c28145,0x1700224001100718001600780581311020143d4ffdffa53cc7fd87a29897fdb7a4843fd5ffa2931ffd8fa18817fdafa4bb47fdd7a40d07fd97a53847fdcfa544bffd87a30997adffa49ab7fdbfa4c33ffdd7a1081ffdafa30e,0x1201c0160201130200340110300497ac27db7f8ff92f9fd32294fdc79a918b27fdfc2cb7fd97a4843fd5ffa78f9fd2879434fda793f992a78d87b217a80fd9b41b832795d24b,0x2c020001f2c0b007af8ffa579211df8340ac1da4b17b82129f8d87b144,0x3c00113802001003003092a1ffdfa09a817fdfffbd7fc7c878f97ad2783ab1fcdffa18fa817da7a129f8d87b39403279dd41da4b17b8189,0x3103013c000fb1130439279dfd4ff8fc2fb942,0x3001002118b2ffd82129f8d87b30439279dd211df8340a884,0x30131000f81f3c0201b1154ff8fc2fba11dfb0c281920b2ffd830439279df9c4,0x2f006c81f1833e028000f87c10ffc7a4f9bb7854a5f9a02,0x2d0124a00100120b007f8790ff9cb834a1ffdf88197fdffa7c7d33facff9f83b7a48909a7fdf82c1da4b2fb9409522ffdfa1da80bf93189,0x380300409522ffdf90982dfd27f9f83b7a48fcfffc7bd790a285fd1fc1db124fabc1da4b2fb9285a50b791888,0x20090318030043ffb7ca7af87d7fb0f990982a7fdfa920c7dcf9c2bfda7934987a5315f8ca293c7fd8980fda7b157cfd7ff8fbfcfffc7bfd31ba57d87aa1da813f8b51f83b7df890d,0x3e000100338351a7fdcbb5ad427c98c2,0x7c3209400d009306c7b43d4fffacc3b7fdd7ac054897fdb4b3fdc7d2fc8c17d587aa1882dfb17a1fafb9378987,0x3e000ff978cc7fa9ffc7d797c8b239d7d87a883,0x1f0200860395ad427c9a1da80bf937d92a1cb8c0c3,0x20021da80bf93315a81cfa47d92a1cb8c7db2a1c93c044,0x5c30006c1607fc57f97c8a1adfb1038a1882dfb17fd92a1cb8c104,0x38006c2039602958cc27d1a1882dfb17902,0x3e00033b5ad427c9b87b54a5f9882,0xc800d44fdaf8bffd8aa1d3943adb5427c9883,0x2831e007c16005c38014000f90ffc7a579a1fafb9378f87d7f94f8cb3fdc7d2fa04,0x2039601f038000f9e006c787d7f94f8c2fd3c95f8fd9a90bc237d8aa1d3941c4,0xfa8049a03b7fd921da80bf9349a03b5ff9083,0x8307c302be00d020000f881387b54a5f9fc57bb7fcff90fa1ffac7c53ffcffb21da80bf93205,0x2832912810e028000fa934ac395fa5338349a7fdfbb79c2fdfa4890457fda2858b1d7a12859d0b7921c6,0xfa8049a03b5ff949a03b7fd921da80bf93083,0x300320a8316030081f06c0802000c04178cd7dfa90fc1afdfd49a03b7fd97b3af9ffa43b7fc7a4f9900fda7c9d21da80bf9321adfb1038a88,0x16006c28000f8f0300a937ac7b3d1f8b8349a7fdfd140cfd87afbb2fc27f9c9a03b7fd92858b1d7a12859d0b7921c7,0x833e009349a03b7d5fa1da80bf930c2,0x8336030009320010f9c2fdfa425acb17b8a1da80bf93143,0x2c96000fad0120900547fcf93f890d7daf9c790da81d7a4183,0x5c20001f0171e028300ffc57ff97c890f9c2fdfa7c4fffbfd33239cfd87aa1adfb10389c5,0x16004010038000f86c7fcc7bffb510d7daf9c7a859d0b7927d9a90bc23184,0x300218a85fb17841,0x1007d8aa1d3947dbaa1d0b421da80bf93043,0x1e000f07c30006c7c57ff97c8a1fafb9378a1da80bf93143,0x38300f86c2039d02004b3c7fdd7aa1adfb1038fd8aa1cb9410da81cfa4184,0x1f3a086c05c4c3b7fdd7acc7b7d387aa1902dfb0fa1882dfb17c0d14dfa87905,0x3e000100338351a7fdc3b5ad4a7c18c2,0x28287c01f06c38010118a17fdfa821882dfb17a1902dfb0fcbc37fdfd2984,0x80cd44fdaf93ffd8aa1d394badb54a7c1883,0x2031c002c81f180d44fdaf93fa1882dfb17badb54a7c1943,0x2039f00033803afb7ca479a1882dfb17a1baffd8fb4c57db7b87904])]),(48,14,[(597,E1182Graph.startAt 65,[0x28001f1e02032d038018a17fdf8290f9d2fdfa38349a7fdc281935fc20fda2cb9d30a079cb15f8b84b7a59fc187,0x3801e050497fd8fc780fa1ff97b95acc27d1a1882dfb17b87b21cdfc21b7daf8bfa18a85fb17887,0x2c8c02a087c38001f06c1400607a8ffca791fabb7fa7c1fcfafb947890f84d25f9fb787d2479a1afb797b8c0c97d587aa81dfb1420fab3ffa7c1a1882dfb17a4a,0x20021da80bf9329da4b97b0842,0x20029da4b17b8a1da80bf93042,0x20021da80bf9329da4b97b0842,0x14001f00715036030040907fdd7a109a7fdfa83125fac4987da03b1d40a1da80bf93185,0xfb0041a03b7fd941a03b5ff921da80bf93083,0x140100100fda7c1d7da03c1d30a1da80bf93083,0x140100100fda7c1d7db25038c1a1da80bf93083,0x10028080f9403003b7fcfa479909a85fd27fbb2fca7f9c1a03b5ff941a03b7fd940907fdfd22858b1d7a12859d0b792148,0x1f3000153e0003100fda7c1fcbd37fdfac7da03b1d41143,0x10021da80bf9341a03b7d59042,0x38007c01f2829503e00039700031014bd37fdafc18a17fdfa8544fdb783fb15a502fc198a97fdffa18927fdf82a86,0x1f38000711136030040907fdd7a109a7fdfa87daa4b1c397da03b1d4121da813f8b185,0x10000fb0041a03b7fd921da80bf930c2,0x6414017028080fb00109a85fd27bb7fcfa479c90d7fdc7afbab7fa7c9a858b1d7a141a03b7fd92859d0b792187,0x100730000f81500354b47fdfb87daa4b1c39182,0x3801e000fa0335030010f9d2fdfa289fd97d27d34bffdfc2fd2fcf97b8b87b4c25f9fabb79ffa4900fda7c1fa1da80bf93188,0x1f20380707c1702033afb7fa4f9a1da80bf93385b5427c9983,0x3c000f874385c1a57b4c0814d7fda109a85fd27c0907d5cfa4c3385fd278c5,0x1a02132003121c7df82b0a1cfdf82c0814dfd27a1da80bf93325b842fc98c5,0x2000700170103b2fda7c1fbb2fda7c9fc0907d5cfa21da80bf93385b5427c9905,0x1601707c200014434bd7dffa3b2fda7c9fa8997fdffa40d1487a5fbb2fda7c1fa98fda7b97fb7bd47cfac04d25f937948,0x3c034025020018a97fdffa404fda7937900fda7c1fb25b842fc9a1da80bf93105,0x380200203298fda7b17bb2fda7c9fa1da80bf93385b5427c98c4,0x3808033e038020010ffa1f82fb8a9ffdcfa2a17d9fb8fb85b4c27d1c2b7da793d4ab7d9f8bd21da80bf9341a03b7cd9148,0x50010495078d9fc40907d5cfa21da80bf93385b5427c9884,0x1f1e0280013315a542f81c95078d9fc30d9d4af8241da4b17b841db124f83ca5b09c783906,0x20006001f04040907d5cfa40d0795a7cc95078d9fc41db124f83ca5b09c783c1da4b17b8285a50b791a859d0b792108,0x20041a03b7cd941a03b5cf921da80bf93043,0x1f3002802003c020310a1fadff83b2fd9fca7bb29ffdcfa385b5427c9a1da80bf93185,0x7c01b380203ba081505001920001120310a1fadff87cb7857fc3a98fda7b97fb7cabf9fd7f957fc7887bb7a2ff9ccc57db7b87c1da4b17b84b547fdbf83b2fd9fca7aca,0x38020307c30010a285fd1f909a85fd27c1da4b17b87fcc7bffb57bb7a2ff9ca85a50b791906,0x300218a85fb17c1da5317b84a5c093f83043,0x1001301707c01454b47fdfb840907cdd7a142,0x300218a85fb17b15a4c2f81842,0x1e020318007c300218a85fb17a9ba7fd8fb21da80bf93143,0x3821c007c3004c7d7f9378298fda7b97a1da80bf93103,0x6c3821c01600501e038294078a97d27f9cc7fd7b87b29bfda78b7a859d0b792204,0x300219285fb0f841,0x1e021325000f3c010021da80bf93387b4c25f9c0814fdd7a289fd97d27fda2c39d3121da813f8b186,0x1e038007c30010ffa1f82d29ba7fd8fb21da80bf93103,0x38001301730007c0504c537fdbf87d7c907c0fa9ba7fd8fb21da80bf93184,0x30007c160140219285fb0fb239c7d87a909a85fd27c0907d5cfa104,0x2e020026024021882dfb179078c4a5f9909a85fca7fb3fffafd1c0907fdfca2859c8b7922858b1cfa1107,0x1030e0082b0107c20000fbb7d1afdfc41a3107fdbfcd7ffafb8fc57ffbfcb7c7cffd17ba859c8b79241a03b7fd92858b1cfa11c8,0x2a0b80b4007c00fbc02603b2fda7c1fc0907cdd7a408154ffda109a85fca7b85c1a57b49c5,0x30041a03b5ff92079c315f8a1da80bf93043,0x28030307c3007abfa1f8b4fab7ffa7b9b87b5425f9b239c7d87afd9021d30c21da80bf93106,0x2001007c7bffb4fa28997fdcfa7fc7cfbfd3498affdbf940904d5ffa4978c57dfaa1adfb1038b15a502fc1b239c7d87a889,0x7c3000603131403239c7d87ab8341a7fdffbfb7fa2f9d148c7d87aa859d0b7927d9021d30c146,0x3e00033b7ad4a5f9b85b4c27d1882,0x3c007c38014001f1078d425f9941,0x83218a85fb17cb5385fa47842,0x542838504c57db7b8790d829d7a40c2,0x1f3e018307c380017180,0x1f38007c0c0,0x8336008000fa002858b1c7a12a59cb97b0942,0x2002858b1c7a12859c0b7922a59cb97b0843,0x38006c30021882dfb17a1902dfb0f8c2,0x38008396030021b7daf8bfb95ad427c9a1882dfb17fd92a1cb8c104,0x16008388307c3803004bffb7d2fc21b7daf93fa1882dfb17fd92a1cb8c184,0x354bb45f82f841,0x7c38034000fb6010ffc7a079f87d097fc4a18a85fb17943,0x1d030007c09316028300fb2081f380781fb797a0fb7cffbd7a90c7d879d7bb7fcfa2f9a1afb797b89087c7a7d1a86,0x38001f07c3002859c0b7922858b1c7a121afb797b8903,0x20620230043fb7ca2f843cb7fd87ab0a9c2785d30d9c057a2ba402df937a0902dfc1f8c6,0x2020e0a0614030043fb7ca2f810d1ffd87ac1b28278dcc1db084fa2ba402df937a0902dfc1f946]),(427,E1182Graph.startAt 66,[0x720030a1c2ffd84b547fdafbcb53ffdafc303fda79c539a312ffd8109fdafca7c3b5fd2c8238d9404fa2c3b2d7dcfa38a942785cb1182a7bdfb0982a7c5f88c,0x30038a142fcd831182a7bdfc13a4af8d841b252f8d8044,0x10020030038a942785cb121baffd8413a4ad8f841b02a78dd0c4,0x2c02a0007be000188930000fae000120028018a17fdf82cc3b7d5ffa90a1ffdf82b159b84fa2c89fdafc17c897dafc1fb06,0x2002819327bd8ca42db79b8842,0x20030d9c4a7a839da4a97b02819325bf8843,0x1e0201a059c0282135fb98b8a142ffd841dad4a7b0b9db104fa2904,0x5a03000b80003cc3b7fdffacc37dafd3fb8a142ffd841adfd348a39db104fa2945,0x20030028dd214f9c3121b87fdaa1182dfb8fca430df82b884,0x1f00f801007300109a7fdfa838aa4df84130da4a9fc0109a7fdf82b121b87d5ac034a5f8bfc03ca5f8b7b1182a7bdd42bca5f8b7c2b4a5f8bf94a,0xfb012004034a5f8bfa11a85fb8f90fd207d9ffcffbb7ac7b121b87fdaca3285f8bc0c6,0x10000fb00180109a7fdf82b0da4a9fc031182a7bdd103,0x1f00f980001300100109a7fdf82c10affdbfa109a7fdfa818927fdf8298a17fdfa810a1ffdfa83b44a5f82f900fd9fd27980fd97d27b1182a7bdd418affdb7a18b,0x20001f30000128031182a7bdc98a17fdfa810a1ffdfa83b5405fa4f944,0x2004a58431fb92821bdfb10b1182a7bdc843,0x2002819325bf8b0a1c5fca839b02a795c843,0x1e00079c000fc1dd20cfab38a147dfa839b02a795cc1dacd27b0b0d9c527a8105,0x2053008f808030030d9c2d7a07c3fa2ffb490a1ffdfa8412a7fdf8baa3c17d8fb2819327bd8b9b02a795c947,0x2911e020301f2803002014ac533ffd8c034a5f8bff8f8797a1cb9b02a795fb0a5f8449aa819325bf8fdaa53b411a819327bd89c8,0x380301b002819327bd8c128bdfd279920ffdfa832c7da79bfc04b8dfa5339a3107fdab0a5fc1ca80c7,0x1f3003121b87d5ab8a5fc14a830a5fc1ca8083,0x20010000f8078e030048d7daf947b9a02dfb17b1202dfb9fb9b02a795fb0d9c527a838d944a7a8186,0xe02058a020030d9c2d7a0412ca3ffd8b123987fdab8d944a7a82819325bf8a819327bd8906,0x20010008030030a1c2ffd838da4a97c0787fa0f91ffafc1a7b0fb9b02a795d31182a7bdd106,0x3000f82819325bf8b0d9c2d7a038d942cfa02819327bd8884,0x34001f30018a17fdfa838a5fc14a830a1c7dfa839b250795a8c4,0xe00e820008050997cdff87bfb7c5278289ca5fc17c3b2ffdffa2894a5fc1fc87d097d9f98c97fd87a90c9ffd87afb7bfc527831182a7bdd433affdffa48ff97c1fac8ff9fc17a90d])]),(60,26,[(1024,E1182Graph.startAt 67,[0xfb033c0100200309a7fdf82909fd87d27c1b27fdf82c9a8ffdff92821c317d8b895fca5283895fd2c822819325bf8881fd97d27909fdafca7c3b7dafca7c3b7d87d27f87f8fc51b7cfd7ff8fc3047da79bfb09a7fdfa841b27fdfa8151,0x801032001003007cfd7ff8fc21082dfb9fb2402df9bfb1202dfb9fb9a02dfb17a1882dfb17ba402df937947,0x18020020580310038038927fdf82b2c4a5f9bff8ff9d787938927fdfa843b4a2ffdfc3fca2fdb7f9887d27f94c3affdffb21082dfb9fa82135fb98d118ffdff818b,0x68a031a018038078f97d79f843cb7fdffac8d1ffdffa90d1ffd87ab9db104fa2ffd790ff9ccc3b7fdffaa1082dfb9fc3aca37fdf949,0x3002018341802012038052033807affcb1fc098927fdf8288197fdd7a10f9ffa87a42bb7fdfca218a85fb17bb44a5f82fa47,0x1c02001002010803800035049ffd8fb1897dafd27b8927fdfa84a3043dff9d3c7db7cafc03b7cdffa41b522ffdcfbfc037a4fcb7c03fdfd39da482fb14ac37d59fbd118ffdffaf817ffbf8a282135fb989ce,0x3001c01e00030f838079ffa8d17cd1c87fd8fb18907fdd7a79f8cd7f813ac7da7937d07c89fdfb4ac37fd9fbc03b7cdd7a78548fb7f990a9ffdffa210a85fb9f98b,0x2011c01a028010038043ffafca7b10a9fd5ffa50a97fdff9cac357d9fbb9b02a795cc03b7cdffa2821339fd8909d22ffdf988,0x1c0201101a801a01007a1fb7ac78fafd7c13f8b895fd24a87daa53b411c03b7cdffa109fdafd27a819325bf8a819327bd8988,0x1e00043000f83801a018f97fa87a18a17fdfa8403b54dffa32c7da79bf98a97fdffa10987fdd7a1920ffdfa838d94d2f82188,0x1800e01000a038039a315fa87fd7cff9478fbc34fffaa08197fdd7a21882dfb17c9a8ffdff93242ffd9fbfac37fb9fa18927fdf82d1887fdff93895fca5283895fd2c822821bb17d8c3b7dafca7d294ffdc0bc03b57dffa2821bdfb10951,0x2053001031002000803013807c7fbfd4fb7fcd7fc78abb427fd87a9810ffdffa1018ffdffa327843fdf9fd7cffafc0f8f9ffa1783a78437df94b47dafd3ff8f9787a7cc9d0ffd97af8f97fa1f853c7dafcb7fd7fc79cf8a1082dfb9fb9a02dfb17b1202dfb9fc2bb4fdd7a7bc4fff97ac03b7fdffa08197fdffa21882dfb17a17,0x2a02059d020510330008030138038a17adcf8180fda7b157f98ff97d053fc037dfcb9a02dfb17bb427fd87afc7cffbd7af87d79fb0ffcfafc13f8987a5315f8bac7da7934987d237df8a819327bd8a819325bf8f85798f97fa4f,0x2a01c01000901032050f83802804b7c057dfbb8a17fdca8412bffdcfa7cf8797b8d7c7fb7fad4aa7c13fdfb42bb7fdffa78fd1079cfaa3fdb79c17c7fafd3fb78fc987957aa37dbf941c03b4fdd7a081957dcfa30a1ffdd282819327bd8a50,0x2002821bdfb10c232dbf949842,0x1c012000f9401e02013801f030008517fda79cc32ffdffb8851ffda797850ff9fc928324fd8b9990dfad4203121badc783121bafc58248,0x1f200120b4030040a9d7dff942d3fcdb797ad40979fcf87f90f9a7c0d17fd9fab121bafc5839b242f95821882dfb17948,0x200340a019f03402013004053fcdb7918927fdf82c09fd97d2fd2c7d978bcc2cb7fd9fbb121bdfc02a1882dfb17b9b242d978218a85fb179c9,0x340168b0029540fd9fbffc4ffbfd338a17fdd02b9b242f95840f9d17dafc0d17fd9faa1882dfb178c7,0x2003121bdfc02c25acb1fb92821bdfb10843,0x148928801160968940b0018907d5ffa081521ffdfc0997d5ffac8327fdffb90987d5ffa2819327bd89928c7dd7a404b57d9fbc04bd7d97b425acb1fb9190dfad420309a827fdfb892827fdfcab3ffdfc24abb7fdfc21cf,0x30039b242d978218a85fb17842,0x100190dfad4203121badc782819327bd8843,0x10030018021882dfb17b895fd2c8230a1ffdf82b9b242d97839b242f9580c5,0x38030038a17fdc82a1882dfb17b9b242f958313a42f9d8084,0x2a030038a17fdca8313a42d9f8510c9dfc07b09a507fdab9b242d9782821bdfb10886,0x2002821339fd8a82135fb98c25acb9fb0843,0xfb0039db1047a2b0d9cc27a839da4297b0083,0x2019201a0202a0089534000fb80005340a03b00200787d18f97cd2c7dbf948c2cb7fd9fbd34bffdfc0298fda7b1478578fcf93a18a85fb17b9da4297b02819325bf8b89,0x1489202001689a010038d94527a810a1ffdf82c152f8d9fba819327bd8b9db1047a2c25b09cfab986,0x200425acb1fb8c25b09cfaba819325bf8843,0x20039da4297b02821339fd8c25acb9fb0a82135fb98844,0x1f30000fa0039db1047a2b09df844a2b9da4317a8103,0x30001f200309dfc24a82819325bf8b9da4297b00c3,0x1002821339fd8b9da4297b02819327bd89895fad420044,0x10039da4317a839db1047a2b09df84522843,0x100309dfc25282819325bf8b9da4297b0043,0x2011e038000088197fdffa49c2fd597b414afd59fbcc3b7fdffab15a4b9fa839da4317a84c37dafd3fcc3fdafd37c9d2fc5b794152fcdbf9a1882dfb17a1082dfb9f90c,0x801001e02011c01f03804c32ffdffbc14ad7d9fb8851ffda7908517fda79a821bb17d8a821339fd89c6,0xa02002011c01001409e03001805010cfdff9d298c7dff951a8c7dff97bffab7a47b1382a79dcfb787fca7b909a57dfa82821bb17d8f87ffc93f8989252ffd824a,0x4a3801800c079faf8ca14309dfca52849c52df8b7cc3529ffdf98f84d25f9309dfd2c8278797fa7b8d2c4d9f8b7b1239dfa87a1082dfb9f90a,0x10201f0e081e4148bdf82ffaf8fc9c5131202dfb9fd3c34affdfa1182dfb8fb8d944a7a830d9c527a8107,0x1f00fa0410200f3000e020010030d9c52f827c7f8cfad7fc7f8d784fb8d944a7a838a945f84a3123987fdab9a312ffd830982dfc25248,0x2800689800078e07d47a8f9cfa1182dfb8fb0d9c527a838d944a7a8144,0x8000f9800e0200528c1fdb7c9897d87d27b09dfd2c0279887d27f92819325bf8a819327bd8b123987fdab8d944a7a8148,0x173800e0180309dfd2c0239a3107fdab9a285fb17a1182dfb8fb895fcac02309dfad4203895facc2041fad0fdfb4afc13fdf8881957dcfa109fd87ca790b,0xa020018010038043fcb2fdfd4853fc5ff908197fdd7a787fc79b50f87f90fa1d7fc4b2ffbd7a9fb797a098927fdfa843fd307dfcfaf9ffa378f89fffa5782821bb17d8a1882dfb17a18a85fb17b895fd2c823895fca52839a315fa87b09a7fdf82952,0xa0807a000e0b01080b80423b785ffaf87f8979a7f878ffa179cb47dafd3fd3c7dafcb7a8f9cd25f97ad498f97c28f954a5f9b1202dfb9fb9a02dfb17a1882dfb17a1082dfb9f9cc,0x2803002203807afd21f8b7b09a52ffd831202dfb9ffb7d7faff9b9a315fa87a821bdfb10b895fc24a85140ffd9cafad418f97fd079c8fdfb3895fcac0240497fdfb890c,0x304b2080f80bb00040380324b00a0038f9427dafca5b3a9fc0109a7fdf82c3b2ffdfca284,0x2810058249d01601a024200fa03b80124340201a001018ffdd7a43b2fcdffa10f829fda7fbcc7d7ffb7da1c28cb07da1ba94b0386,0x1f0002200006a008401c03000424c3b7fdd7ad1187fdff8b8a147dffa90ff9a7a878811ffdd7a43b2ffdfca2a10bfdc79b09dfd2c027da1ba94b01817d8fd27a4a,0x240058f82812421601f0300bc030001f081fd97d27f87d7978fcb121bfdfa87810fd27f9c3fca2fdb7a81dfb14a0ac6,0x3209f03008020401c03001817d8fd27b8f9427dafc3b2ffdfca109a7fdf82aa3c17d8fb309dfd2c02281dfb14a09c7,0x2000f80241603028f0537b84fdfc488525fc17a809da7b17b0a1c7dfa83125f9ca83c15b8ad7a4986,0x3c0024806805803900ff8797cf9b7f878fcf9b43b4adfd27b8a9455ffa1810ffdffa185,0x2422002029603803c001f3007879cb7a7ffaffc79b78b0a1c7dfa8437caa7dbff87fd798f91018ffdd7a38a945fd27c3fcaa7db7fda311ca83fda309ca8420a,0x20004030000fb20c1a8b5fd27997fa0f82fcc3b7fdd7a7b3cac7fa7c3cb7fdafa413affd8fa7da311ca83b09dfd2c021810ffdd7a404d25f8b794a,0x324bc03002a10bfdc7990a1ffdfa80c2,0x120b00104bc0124900909a7fdf82c3fd34fdfaa1f828fd93109fdafd2038a9455ffa185,0xd0380205b249c030038f9427daffb7cfbd4781810ffdd7a10fa81fda7a17a80fd9baa3c17d8fb10a1ffdfa87da1bb14a8188,0x2ca00024a00f87f90fc9fc3b2d5fca7c990ffdf82c3b52dfca7b8a944ffda2858b1cfa12859c8b79238a944dffa108,0x200a000207b47aa79bfc3b2ffdcfa0857d979cf9057d8f9cfa85931cfa0a858b1cfa138c942fa5d0c7,0x204a008f8224a0043b2ffdcfa412b8cffda4a10badc78285931cfa0944,0x7800a0000420082c8e0024820987f97b0fa7ff97c9bd07ff8fc9c501018ffdd7a43b7dafca788197fdd7a7bfc7b52fcfc7bfb52fcc3b2ffdcfa311a7fdb82b09a7fdc02b8c942fa5d24c,0x10002ca00a249c00e0220a007b7ffbd7c07fcfabffc5787b7fa579c3ffb7ca7a9810ffdd7a311a7fdb8299082a7fdfbac7da7934b09dfd2c0238c942fa5fa0a,0x300a200f820000f9c043b2ffdffa2a339fd97c7da0b91ca8081957dcfa3121bfdfa838f9427dacd1187fdcf8b09dfd2c02188,0xf8c01810d7dcfa311dfd2b82309dfcac027d98aa4c10084,0x401e0007a0010a07fdff9c3ab7fdfca10a1ffdf82c33fdcfd2fca5ac39fb0b847da7937c90fdafb9fb09dfd2c82412fda783fa85a10c79b10a,0x203200437ca2fdbfa85a10c79b7da1ba94b0a821c317d8884,0x39000401f020014000343b4a2ffdf90f9ffa87a787fa0f997c3b2fcdffa285a10c79b41b5fd2c825118ffdff8413a7fd87a9c8])]),(60,7,[(1019,E1182Graph.startAt 71,[0x2d01e02031009a01003c01a0ff8790ff9c909fdafd27b8a97d5ffa4c7f87d37bd2fb897dfc109a7fdf82a85a10c79b207,0x1b1e02010d83803002c0787d7c9478c1b07cdffa51887fdcf94c7b507dfbb845fd314a4abfdb79c790a1ffdfa82821c317d89c8,0xf00030d03008f80503000521c0081957dffa285a10c79b797fa2f8bf90a1ffdfa854b07fdfc1a45,0x3018500f830001f0f030354887fdc7939aa7fdf93285a10c79b384c15fa532821c317d89c5,0x1a01002978bd25f9c13dfca852109fdafd27a821c317d8fda2c39d30a85a10c79b086,0x1e01a03803000f83c039aa7fdf937978cd7f8198a17fdfa82821c317d8a85a10c79b185,0x10001f0033a09c03003125fb9ca82821c317d8fda309c52b90a1ffdfa8184,0x1c03c01a01007818ffa7f9109fdafd27a821c317d8a978bd25f9fdaa53b411a85a10c79b106,0x1e01a01c03800f830078d797c9f82a79bb15f8b9aa7fdf93285a10c79b1920ffdfa82821c317d8986,0x1e005a01f100301ba0b001c0285a10c79b7fa97f9fb8d4f87fc0fb3ac7da79379920ffdfa810a1ffdfa8206,0x30330120038a97cdd7a41b27fdf82881fd97d27c3b7dafca7a85a10c79b7da9324b98c13dfd284a2821c317d88c8,0xf83002a79bb15f8a85a10c79b2821c317d8883,0x300aa001f0173019000f810330043b2ffdffa10f9cfa87a7c7fcfbd7aaa3fdb79c12a79bb15f8fc7bffacfa2a17d9fb0ba85a10c79b2821c317d8a49,0x3009e001f20080fb01d2bc95f8c32818b7dca1495d2b8fc039aa417fdb184,0xf80932094038001f301d2c49df8b790a1ffdf82cb43d7dffab0982dfca5109a7fdf82b892ffdcfa315a429fb83121bafc581c8,0x1801f0201a0021882dfb17cbfc7fb57ab9aa417fdb3121bafc583121badc78281dfb14a0906,0xd20133a000b20198000b8013209d038030010021882dfb17cb3fdc7d2ff87fcf9578a10fdafb9ffcfc7d3b7ab15a429fb8787f90fa7ca927d9fc0bb48,0x1098009e0001ad23002012809da7b17fc7d33facfa1882dfb17fcfd7fc0fbc23b12f9dcb159baa7c01c6,0x200040425b994fab425acb9fb149dd20478b49d84527b0a821f8df93085,0x128900a00120801b4030038d17fda7ac0d17fd9fafc7d33facfa9540fd9fbc23b12f9dcb121bafc5840f9d17dafa1882dfb179c8,0x1801120b803402007878ff9fd11892827fdfcabb7fdfc23121bafc58787f98f97d21882dfb17c25acb1fb93121badc78188,0x320840200300280a59fb17d207d9fb0cf878ffd179b9a935fc27fc7bffacf9425b994fab425acb9fb12821f8df9310a1ffdf82f878ff9fd110a,0x3320080201b0054b03a7fdf98907fdffa10fa81fda7a918c7dffa54b3827fdfb159baa7c04bd37fdc7a384a7fd95339a935fc27d04fda78b794a,0xfb00af001f3e0101b9aa417fdb4abdf950c3281dfb1520983,0xe030130383c01f0d0301cbd47fdb794c53ffdb7921882dfb17d49787c78bb9aa417fdb10d829d7a49c6,0xc920801900909fdafd2010a7dafd18218a85fb17c3d2cdfb17f87a7fb0f9f879ffb0fa43d4adfb17907,0x180140201b007878cd797a7878cd7979f87b7fa4f9d4c3ffdff921882dfb17a18a85fb17b9aa417fdb39aa435ff9108,0x22480b8d2200900205a00140201b0043caffdb7939b242f95ff87a51f8b7887f9279fd30a1f85d7ad10fd9fc048827d9fd17fc4bffaff9294b8fda7c3121badc78787f8fd7a3787f9b7a57c22b9b7fd928d,0xc0380340301b00bc230383c0f054c3ffdff954887fdff921882dfb17a43,0x1c01018f02201004abfd978c7f848fd7ff94b7d3c7df8280a59fb17d10c9dfc07b0f829fda53121badc7839aa435ff9422b9b7fd9149,0x3000401800130802400c0291fda7b8c081fda7d14d10fda7b878827d9fc9510a1ffdfa8490fd9fc07b15a429fb830da482fd1b159baa7c030d9d02fca1ca,0x100380001b4018010a1ffdf82c25b09d7abb15a4b9fa8143,0x19521420034051ffd8fb434d2df9bfa1882dfb17fc7fd4fbf8b15a4b9fa8105,0x203b00434fdaf9bfc15ad39fc8a1882dfb17b15a4b9fa8084,0x3380140109a7fdf82b15a4b9fa8309dfd2c020c3,0x3a00019d008500781f30000f8013e00058037810ffa7f9d4ffc7b3f84178bafdf9cc33ffdfd2b857da7934b05,0x2021209001e0028807b00100cbc37fdffac079cb7df8b8d2f95a7c4bfd32fdc7a1902dfb0fa1882dfb17fd90baa451b8a9455ffa208,0x3208079f001f00f90005a380002140787fa0f997b87b127dfccc3b7fdd7a90a1ffdf82c10fdafb9f909a7fdf82b09dfd2c024b3fdc7d2fa88,0xf3e009500bac02003125fcab81b897dafc27c25acb9fb0a821f8df9349d84527b1185,0x1c00a03c028100f800f8f9ffa47838ad217fdc3125fcab81c15d18cfabcabdfc2531185,0x2000400031c02801402821f8df93425acb9fb0b125fcab81b09dfc252849d84527b1109a7fdfa810a1ffdf82987,0x280219285fb0fd2483fd930d2483df930c232cdf8b9844,0x30001f00b803300be0007bc010a07fdff9c10affdbf9a897d9fc27c079cb7dd0b87a537dc9425acb9fb0b9dad427b1207,0x2131208079401288039e03001807821fb17f8c079cb7df8c128bd7fd9b8d2f95a7c5343fcdffab84a7fd97b21902dfb0fc25b09cfabc152f8d9fba49,0x16001f003200040300281259fb0fc10affdbf998907fdd7a10a1ffdf82a821f8df937fcc7fbfd3410fdafb9f9897d87d27cabb7fdfc2109a7fdfa8384fda7937c25acb9fb0b09dfd2c0218d,0xd01c001708130008510987fdffa18f8297da7cabb7c5ffa18f97fa2f87bfcffd7c37b4fa079d7cbd37fdc7a18907fdffa217828fd9d2809da7b17b84d5a7937a0794d1df8b8a947dffa18d,0x200000b125f83c9ab09df844a2a1fa80fd9338a9455cfa4ac38d795b39aa437fd94229bb7fd8b9aa435ff9088,0x40309df84522c98df84512b09dfd2c02043,0x20030002038dca157ac415c98d7abb9aa435ff938d944afd221902dfb0fa1882dfb178c6,0xc028010020084079a1782ff8fb787fa7d18817d9fd27a81259fb0fd201ffdfb0b8caf95a7c4b3fdc7d2fd107d8fc9fa1902dfb0fb9aa437fd9412c98ffdbb8a944dffa309df84522b09dfd2c024051ffdfb0ca297fdfb8950,0x38000dbc03038f030083c34054f840fdf910d829d7a4fbfb7fc27ad4ffbf94784078b1d5fca1902dfb0fb8d944afd2207,0x1c005a2800f0078380040103940510498ffdfc232fbdff9fb7d7fc079fbffb24af93897dafc24b127d9fa83fc7bffb4fab9aa437fd90817d9fd24d1087cdff9b09df84522cb7d3c7df8309dfd2c0224d,0x2008903000401000c0240180401cffdf8b52a3ffdf9310a1ffdf82c10fdafb9fa821f8df93109a7fdfa85097d87ca7909a7fdf8290a1ffdfa83125fd2b81b125fb9d28309dfc24a8309dfcac0220d,0x3a000b005be0003101109a7fdf82cc33ffdfd2c235f83d1a983,0x808848a08a48009804bfd32fdc7909a7fdf82a1902dfb0fb8a94d5ffa184,0x3d00013c03401a0a033802920bfdd79b079cc7dfa787f90f9a7909a7fdf82cc7b52fdbf9c5,0x120b0028038020038a97d5ffa52fb897dfc10a1ffdfa8109a7fdf82c235f83c9a90a1ffdf82946,0x1809a0984bc01a4fbfd347acfb8d17fda7a909a7fdf82943,0x20000480ba008833807c7cffd3fb21882dfb17cb3d2df9c7c23af958fb184,0x36032020088197fdffa787fd797f8c3cd2df937a18a85fb17c3cad5f937a09029ffdfc879d37dff8c7,0x201a001a002482ca81200b8030038c17fda52cc3b57dffad47fcf93f8a1882dfb17b9aa4b5ff9245,0x782cb801f000496021882dfb17fb7f87c9fc21902dfb0fb8d94c2fd2184,0x100ad24ac38dfa53315a81c7a390da81d7a4083,0x33e032000fb0020010fa81fda7f87fd791f8c25b894fab183,0x4893360320b403802001892827fdffb43fcffd2f909ffa7a8787f98f97d21882dfb17c25b894fab425acb17b89c7,0x1e010002ca00120cabb7fdfc2787f90fd1fa079cf9378d47fcf93f8b15a429fb8315a81c7a3c25acb17b8b8a97c5d7a282190ffdb149,0x3802f0124aa048817fdc79d33cadf9c7a1882dfb17c23af958fb422b897fdb4ad39df934106,0x1801a0124c23affd8b1544bffdff948d17859fc39a315fcafa1882dfb17b89422ffdd0c6,0xd001b0833c032489330054ff87c37b909a7fdf829c2,0x200104b20a802c2300307ca1fdfd43d7db7acf90a1ffdfa8218a85fb17a1882dfb17c22b897fdb186,0x36018300fb00be020088197fdcfa38a97c5cfa4ac3897fdb282190ffdb425b8957ab425ad317b8986,0x1801208a003c3c2300b8010018902a7fdff87b7fa4f9cbd47fdb79787b79ffa4b2fb9a7dfc7b79ffa2f810f829fda5389422ffdd21882dfb17fd90bc2529a0a,0x25200500420028018907fdffa5343ffdfcab89525fcafa009cfdb79423b15f82ca81935fc20a81937dc20cabdfa50b4148,0xd1a083c20000425021faff9378a1882dfb17b84315fa4fcadd3397c0c0d17cd87a985,0x2031e01a082c80500c980f818ffa7f97879ffb0fa218a85fb17c3d4adfb179c4,0x2010241a000c0059204ac3ffdfb1081fd97d27d04fd978c7a18a85fb17cc5385fb17985,0x1000203c0380423b15f82fa18a85fb17bacc7fdb797879ffa378c0c97d587afd90bca529c854097fdfa1882dfb17908,0x2c9d020480fb80300423b15f82fa18a85fb17980a57db797c4bffaff92920bfdcf9f87d21f8b7b15a429fb8187,0xfb818e03008f00604850ffdfc12818b7dc21219285fb0fb8d944afd2789079d7a4985,0xb80fa8081f2003c00013004bd37fdafc48537fd9fc4b57dbfac7c0907fdd7a7bfcffb7d2909a7fdfa83125fac398207,0x3002401e0100080d34bffdfc2c087d97d27b125f83c1afc7bffd4f92809da7b17b9aca37fdffc7bffcd7b787f98f97fd18affdcf942bdfd349279887fa7f921882dfb17c2bdfca53114d,0x150160203203b40240300109fd87d27c085217fdf9892827fdfb9b2fcdffa7bfd7fc4f9081fd97d27ca32c3ffd9fbfcfd7fc3100fda7c1d3125f9c283fbfcffb57aa18a85fb17c0907d5ffa2809da7b179ce,0x9e02011a01003007fcd7fafb8fc7bffcd7b2809da7b17c1827fdf93109fdafd2021882dfb17b125f9c283b8a94d5ffa3125f83c1ac1827fdfb118a,0x1e03c0150100109fd87d27b9a2ffdfb1218a85fb17d34fdc783ff8faf9fa7c90f829fda5100fda7c1d4bffafd37c081fd97d27b125f9c283b125f83c1a90b,0x1809001a0a079c79378d1a8ffdff9507c097dfc98fa817da7a89fd97d27b125f83c1aa1882dfb17c2bdfca53142bdfd34920c9]),(5,E1182Graph.startAt 72,[0x2003125f83c1aca15f83c0aa859c8b7922858b1cfa1044])]),(56,1,[(348,E1182Graph.startAt 73,[0x2007003c2003c010030008197fdd7a7837ffa7c1b09a827fdfb0982a7fdff87f89fa7b7aff89fa7b7fbfcd7fc340904d5ffa7bfc7fb57a3894a2ffdd54c3ffdff94857d97c0fb9a2ffdfb12809da7b17c1a07fdfb1309a7fdf82b8a97cdd7a309a7fdfa81d2,0x3801e0200201b403004bfac27db7f878fd1ff94b7fa3fc2fa809da7b17b121badff81928ffdffa4b43ffdffa78f97d2879c10d25fb87b0a1c07fda98a,0x1402a0803be001f00fb70380003280b0079ff90f87c90a1ffdf82d4bb7fdfac109a7fdfa82c4,0x3e000339dad4a7b141d84d27b0882,0x3802812c03e001f003300281a809da7b17cbd37fdafc190a7fdf82d44bffdffb109a7fdfa839afda7b14a06,0xa001801243001e04957daf9bfc1827fdf8b2809da7b17fbfd7fafc9518fdafc97fc7bffcd7b109fdafd207c7fcf8fd03121baffd821882dfb17b89525fc2ffda1ba94b018c,0x3a015228194000f81f300109a7fdf82b0da502fc1b15a4a9fb81c3,0x1a03521800041e0300389525fc2fa809da7b17909fdafd204bfd7fac7941827fdf8b21882dfb17b15a81cfa3f879fff97b188,0x3c1a01702001003401e03007bfc7fb57a2809da7b17d2f94bfdf890f829fda541a07fdfb0c15d204f8bb15a4a9fb8315a81cfa3a08,0x172521a08079000040049e030041827fdfb098927fdfa84c7fd7b3f80817da7c1fffbd7fafc9534bffdfc2909fdafd20109fdafd27c1827fdf8b3121baffd8389525fc2fa1882dfb17a81dfb14a0a4d,0x240080bc02e0352181d3caffdb792858b1cfa141a07fdfb0b15a529fb82859c8b792185,0x202859c8b7924148bdfa5038c945fa52843,0x6002052c97fdfb8c1a3087fdfb121badff87c7d7f8cf84150bdfa48282190ffdb38c945fa52a809da7b17888,0x3502001c01e02010a4bc01810c7dffa187f8fc27b493d22ffdc7c7f987fb4d23affd8c918902a7fdfb121bdfc287c7cffbd7b21882dfb179c9,0x150201178158340534c7fd87bb0a1ffdfa87c37ff9fc87cbb7fafc21009d7dc7a4095187fdfa18a85fb17b121bdfc28209281ffdf949,0x200000ca2b7fdfb9c9542df9bfd210baffdfc8437fdff9b121bdfc2821882dfb17c2cb9df935087,0x280a03a402800012c0100200787d7fc78930a1ffdfa87878ffa7d17bffb2fa4fb121bdfc2821882dfb17a820b1ffd939b2c5f94a208,0x382203805b0018020138054c3ffdff94a3affdfb14a3affdf933b7ca2fdfc30a1ffdfa8218a85fb17fc54ffbff921882dfb179c8,0x18001f3502033c01a09002014c7f87d37ba8a7d97d1f90a1ffdfa87c7cffbd7b281dfb14a0b121bdfc2821882dfb17a07,0x2483c30102c82030a281ffdfb1ffc7a87a421b15fb87b9a315fc2fd4c3ffdff93894a2ffdd7d90a1d284c095187fdc948,0x2809502a497800f81b007be00033c010a1ffdfa84057d9f8b7bacfda7937a83,0x1e0078033e0281b401920ffdfa83acfda7937b0d9d02fc2183,0x28101b17802cb000a4807b502031e000f885b407c7d7cfbf8fdb23a99483a7c92fdfb7c7cffbd7b10a1ffdfa8425b084f9bb46,0xfb0001f34008585a380003200100109a7fdf82fbd4ffc7fb2821f8df9339dac4a7b142583d1fb0a85,0xa007a8180f85a3e00037bffcd7c7930d9d02fc239db124fac1c3,0x816008582cb8020325228100b8a4a420811ffdc7a7c7d7fc8fba17a80fd9fa920bfdd79909a7fdf82fbfcffc57b21882dfb17fc7cffbd7b39db124fac2c9,0x1b00fb8020010a07fdd79b12281ffdbb9db124fac7d9b084c22b9dac327c9105,0xa4a0302c8849e03521807c7d7cfbf8a1882dfb17b15a4a9fb81c3,0x1e181250181880425b08579bd3fb7fac7a4a59528fb82858b1cfa12859c8b792145,0x207d90a1d284b8dca157ac415d184f8bb8d944afd2044,0x1b0079780839803e015808301f4bd37fdafc41887fdd797c54ffbffb7da1cb0d28244,0x83320083be0280bc01783807b4fc57fbaf978d47f81a18a85fb17a03,0x17828128383c1203c078f87c7951fda14b9d2890d829d7a4183,0x414036000101f3000173c000f9502809da7b17fda1d32c80fc54ffbffb79ff80f97cc2583d17b0a85,0x3e000339dad327c97d9b0a5284c1d84d17b0883,0x32008300f83c280ac2124300083b6028079087c7d79fb4fc57fbaa18a85fb17b9aa4b7fd92c4,0x83800801880a18a85fb17d34bffdfc2b9aa4b7fd921882dfb17c2db894fd342dd3397c8b9aa4b5ff9107,0xf08188381f370005fd437fcf83a81dfb1520c2bdf950cb183,0x1f3800170013b4d2fda7c4a3ad37fd921882dfb17fc54ffbffb1892827fdf905,0x1b300140081209281ffdfca3affdfb1218a85fb17fc54ffbffb21882dfb17905,0x281280bc001f281cbd37fdafc315a4a9fb830d829d7a4143,0x83880900024804a1882dfb17b279bafdf87b7f9fcf84787f90fa1fcbd42dfb17a1f828fd97f81fff97a0d040ffdff94bd2c5fb17949,0x15003c283a81bc27b2ffca7b990d829d7a45407d97c8fcc53ffdb79218a85fb17a1882dfb17946,0x281280b00281a804bd37fdafc219285fb0fa81dfb14a0943,0x83881b0001f180d34bffdfc2a1882dfb17b9a2ffdfb1281dfb14a0c2db894fd342dd3397c8946,0x28396003c00f9503809703c001f789079d7a44bffafd37c54087fdcf9281dfb14a0a44]),(676,E1182Graph.startAt 74,[0x1734025038028303c200547fcf93f898927fdfa81892827fdfc1887fdb797c7cffb3f808197fdc7a218a85fb17b9a2ffdfb121882dfb17c2583b17c8fc7cfd7bfb282190ffdb1cc,0x7028103c120100004050547fbf94f8d4087fdcf939aa7fdf937bc7ffcfd37d4790ff84a18a85fb17b84c25f93510d829d7a41c8,0x28112003c38039aa7fdfb1547fcf93f8a18a85fb17b8f92a55fc10d829d7a4105,0x181180983a7818181f3c07b53fc7fcab0d829cfa41c2,0x3c1603c21a0a1fa80fd97fbd4ffc7f97b7fc4ff81cc53ffdb7921882dfb17b9a2ffdfb1218a85fb17c1548fd87b908,0x18180796003c380180d34bffdafc39aa7b5ff97b7fc4ff81a1882dfb17a19285fb0fb8d94c2fd238dd214fac187,0x16038192003c380219285fb0fb0d829cfa438d94c2fd2143,0x43803c001f3007879f8b17a7d7fbcffb190982dfc27c2594a8fb8144,0x83b801783007879ffb0fa4bfb7fad7a309a7fdf8290982dfc27c2594a8fb83892ffdfc22858b1c7a1107,0x3c012028130078f87c7951cbfb7fad7a324fdaf9bfb121baffd810982dfc27a859c0b79242594a8fb8107,0x140201968281a20978200493affdfc24bb2ffdc7a787c7d17f8bacfda7937a858b1c7a12859c0b792187d237df8c2594a8fb81c8,0x2c920000b0039aa4b5ff97c7fcf93f838a9545ffa21902dfb0f90a02dfc1f905,0x34022000fb6038030052bca37fdc2079d315f8909a85fc27f9ff80f97cc215f83d0a985,0x2249c0100200285a40b79190982dfc27b9dad327c92858b1c7a139db1257acc210baffd8106,0x12c0380100300309a7fdf82d47fcf93f810a02dfc1fa1882dfb17a858b1c7a14210baffd83125f83d1ab9aa4b5ff9148,0x281280a402c0380360180281b004bfb457dfac210baffd85178bc7df87bd4ffffc339aa4b7fd921882dfb17a46,0x5a1407c7d7f8cf81820b7dd794a32ffdf9b90a02dfc1fd2187fdfb0a85a40b791c18dfd2c81087,0x3004215fb8ca8109a85fc27842,0x32000530010a9c7dffa39a2ffdfb1218a85fb17b892ffdfc252c3ffdb792859c0b7922858b1c7a1385495fa430c8,0x3c030021882dfb17b121badff87c57ff8fc839aa7fdf932858b1c7a12859c0b792109a85fc27887,0x30010a285fc1f841,0xe0a0002c01703c0e8b0302cbc043b2ffdcfa10987fdd7a109fdafca7c3b7dafca7a44,0x8300fac038010a1ffdf82b9a37fdc82902,0x2001000f00e083c02cb030e07821ff97b0faa1ff97b0b9b27fdfa839b27fdf82c3fcb2fdfd43fd307dfcd2cc097fdbc0c97d587a98927fdf8298927fdfa84854097fdba1882dfb17a18a85fb17c0d17cdaf820e,0x2002818b5fba12a59cc17b0842,0x3e008400f880094415ad3a7c9c853f958fb52bb15fa4c483d097fdb51a0437fd92818b5fba1146,0x1f20080f435ad4a7b9cbdad417b08c2,0xf8a010d84ba7d190dad4a7b9882,0x9c01f18024388c4b47dbfd2fb950cfdaf821882dfb17c853ffdfb1144,0x20302c94080f780fa1ff97d3cfdaf8c7c07b7ca3f9c2db54a7b9904,0x3e004380f940b09a85fba7909a85fba79078cfa3f9c0349a7fdbc15acba7d1c04b7a59fbcad315fa3c107,0xd00300f3e00012007bd7b47fa89078cfa3f9b1202dfb9cc9a0437fd92818b5fba1435acd27b9986,0xbc3e02a000fa0018a17fdfa8398a85fb179078cfa3f9c9a0437fd92818b5fba1435acd27b9cac3a5f935147,0x3e03000f000f090200109a85fba7c8907fdfba29c27fd8fb2818b5fba1405b54a7b9985,0x2012003241cfd87acac3a5f93540349a7fdbb1202dfb9ca858b1bfa1085,0x20301f1409e009c24300fa079cb15f890fafd23f9fbfd347acfb241cfd87acac353dffa40349a7fdb9c6,0x3e010081f143aa000fa1fafc1378cadbd417b0982,0x3e03c001f0bc48907fdd7bc05b54a7b9902,0xac02c9a03c000fa858b1bfa17c37ffa7c9fc7fcfa579a18a85fb17b950cfd87a945,0x8022001f02021afb797c090dad3a7c990d84d27b9903])]),(59,11,[(605,E1182Graph.startAt 75,[0x610508a00904382ca00be001f20041aa4b7fd940a94bffda2818b5fba1315a3c1fa830d9bca7a87810f9fffa286,0x2003403c03000857d97a3fa1882dfb17a858b1bfa141aa4b7fd941aa4b5ff9105,0x1d01f004314021882dfb17a818b5fba148537fdbf990a02dfb9fc1da4b2fd141aa4b7d59106,0x18010a02dfb9fb9882dfb1530982dfba5043,0x1201b03009a001f340a0010041a2ffdfb1785790ffbca1882dfb17b12a3df841d2bc097fdca05,0xf18000f89a0804bc37fdd7acb43ffdd7a887957a3f9987a579378c092ffdfba41a2ffdfb139882dfb1530982dfba5148,0x24390002ca43300109a85fba7fbd790ff8498a17fdf82b0982dfba7a818b5fba14ac37fdfba41a2ffdfb1404ba5f935148,0x1003c001f30030982dfba7c1fa4b7dfab12a3df841d1f8c87df92858b1bfa13a2935f840a818b5fba1107,0x200315a3a9fc0312a3df841a958c4a7b9843,0xb014390030010982dfba7b0982dfba7cb7d3c7df8312a3df841a858b1bfa13948c7daf841a2d37fd93251c7daf84abc097fdf909,0x2c81f18053cc7fdffb41b24affdf90a02dfb9f90982dfba78c4,0x2c00b8079040883402c002c98000f9a03907bcc7d37fa90d3ffd87af87fa0f997b03,0x24398010a02dfb9f90982dfba7882,0x22c8033a02800431802820b5fb9940537fdbfa52c37cd9fa10a02dfb9f90982dfba7985,0x2c81f3c0203404b7fda7bc1b27fdffacc3d32ffdf90982dfba7badd3417c8905,0x24380c1a03c038001f53f84495f8fafc1a7fb490982dfba7983,0x22c8c00533a004318001f40537cdbfa52b41a7fdc90982dfba79c3,0x25300c02c82c3c01a018021ffb792f890d2ffd9fbd03c897fdffb7fa1f87c90982dfba7cad3fc5b793950cfd87aa18a85fb17f81f90ffa79c9,0x802818b5fba11058cd27b9842,0x2a002c9c028010cbffd87a90982dfba7aa59c517b0903,0x1f1c010318052b41a7fdf90982dfba7c0534fdbfa3251c7daf87da290c39b105,0xd320090da81c7a3c3dad497b0882,0xd3200c3dad497b090da81c7a3882,0x3200c300cbc030000f8d354ff87c37b9c1,0x3e000cb2000fb008d33002c0790af9c7a3d4ff87c37ba18a85fb17a03,0x1007d8aa1c31390da81c7a390dad3a7c1843,0x2e020c1209c310080fa3c00090dacba7c1c3adfb14d0fd8aa1c513a03,0x1f000c384c0d795b40b94d587a882,0x10430513a0b0000f8530037821cb7d78d4c37fdfb8202,0xc05002c534c7fdf83c0d17bdaf87c7bfcfd32a18a85fb17a81dfb1420a1882dfb17b85d3417c8b85c094fd30c8,0xf1c021d280f95b21d028f95b082,0x3e001f32034008390f829fda7c9b252ffdfc2dbd497b0943,0xc083b7001f28080fcb53ffdfc2a81dfb1520c2dbd497b0983,0x5308380fbe03c001f0c3109fd87c27d2cb7fdfa3c8357fdfa47bffb4fad7c2584b17d09c5,0x30028080f83c00c50c17fdfb8547c837dfba1fa80fd97aa79cf9378cb57dbfac7fc7d09783fa18a85fb17947,0xf00e080c0200e07aff89f924f87f89f92521902dfb0fa19285fb0fa1882dfb17a18a85fb17b8c945587a947,0x160150170702038744c7d33fdf83b4c7fdffa21da80bf93183,0x3808703002803e02007a9a793f8b7aa1f8bf9321da80bf9341a5f83c93184,0x1010783e028280387028007c2007a7abb7f98bb7ca9fdfd10ffa1f82ffcd7bb7fc7fa10fa9ff821da80bf93246,0x38096001a060280b0087c2001e0203bb29ffdcfa3b2a7fdc79f9fabb7fa17aa1f8bf933b7ac9fdfa7c7d7fc97821da80bf93287]),(405,E1182Graph.startAt 76,[0xf0301a039e00a003c2003808e00241a01928ffdffa4c3b57dffa291fda7b8fc90525fb8f88197fdd7a32bfda79c7f918ffa7a82c7,0x180b0080301b105be0380a003a0003b9db124fac7cffbd7b78bb452fda7cfa10ff9fa839dacb27c1285,0x2a03a0380ae0105be0180a00790a7faf81b9db124fac7920ff9fa839dacb27c1204,0x3e005a301a17a80fd9f8c1,0xf9f0381b9b27fd97acc7d33fdf82858a1cf940c3,0x33a0080380be008180f9a02803892ffdc7a18907fdffa7daa431cb8f978a1fa87aa1fd97b8b7db253a949fdca539930247,0x2c000ea813e030081f360281d47c887dfb43d37fdafc990a7fdf82b9a312ffdca04,0x1a006001e38005200fa8181f0f01e005a380ffcc783fd310fa81fda7c88521ffdc41d5f8ca833892ffdc7a4ab39a7fdc0817d9fd27fdc9ba5130308,0x1600f9818422243c02802602e020050c87fd9fc1920ffdfa84c7d087dfb78f8797a1c990a7fdfa8425cab8fb0286,0x281ae0006381be0300a803121baffdf990a7fdf829c2,0x700060163803c000eb40200281997a80fda7cc7d378bf80817da7c9d7c7cfd387b3129ba7fdfc25cab0fb8246,0x2f000380fb80a8098a17fdf82d343ffdfacd43b7fdfacb121bdfcaf944,0x1700b81f0f000c891380803be0081a11828ffdfcc7d7fb87b3129bdfca7d4fc7fb87b18097fdcfa3121bdfcaf98a17fdf82c27ad37db8909a7fdfa87c54fb7fb87db24ba951a8b,0x12a00c000fa800f03808802178bafdf810982a7fdffc3b7cffd2a0997fdf82b9db1257aca05,0x1300fa039e02003b4c7fdffa08197fdd7a4c3b57dffa490d25fb87b9b27ad97c197a80fda7fda1c8340ac0c87fd9d2148,0x2000160120e001305253fcc37dfffaf933fa78f97a80fa7bbb4c7fdffa797fbf8af82918ffdffa4c3b7fdd7a312b9a7fdfc9d0347a58c0849dfd27b13affd9fa18b,0x26001b2702005343ffdffcd4bb7fdffc10f829fda798f8297da7ca5c083f9b105,0x270380a602a020010fa81fda790f829fda7b9db124fac4a5c083f9b144,0x3019a0380a0010f829fda7d343ffdffca17a80fd9f90fa81fda7b9da4b2fc14a5c083f9b39db124fac107,0x320003805b6010008797fa4f9fd9a530c2839aa535c79143,0x30001f3602703a0103aa02007c54ffbffb10f829fda7cafb8955fb08197fdcfa7978a1fa87aa1fd97b8b206,0x3e000349d83417d0b9da532fc17d9a542b00883,0x7ba00a40113e0005b007b7ac27b9fc87d097dfc315b9a57aca810a1ffdf90fa81fda7fc37d4ffbfc1583ca7d1b9aa7b5c791c8,0x10301f0133203400032003e003c301fc4fbb7fd790fa81fda7d4bb7fdffc39aa7b5c797918faffa021fa80fd97a86,0x3008002034003c3000a054f8c07df954ffbf9478aa1fd97b8b54f8b97df810d829d7a49c5,0x48e01e000580080d8801039a00ac101a818ffdfa179f87f9478ffcfb47fbd10f829fda7b15acba7d1fcfc7fb87b21fa80fd97fcffbb7d47cad3897fdb315b9a57acaca,0x5b80ac0280be028018097fdcfa1018cfdffa42b7da78bd79897faf827909ffaf823129bdfca7986,0x33e0003bb7c2a7dfd41d83527c8b9db12d7a48c3,0x387801f2c048d07fd9fc7d8a542b01fd8a542b8120fa817d9ffcd7bb7fc7b129bdfca7906,0x6000f8201e03b7fcfac7a1009d7dcfa20fa817d9fa190fadff842b7da78bfb9ab15fca7ffcfc37fbd4885197fdc7a18fa97f848d07fd9c141503dfa4890b,0x1a00898058039e0001880081881a7fdc792810ffdf9a522b15fb9f90f829fda7fcfc7fb87b087f9fc17a7cffbb7d47a820997fdfa0fa817d9ffcffb3fd47b129bd5cfa20b,0x2c02a028030024001f01b380a703e02000811ffdcfa2a79339df8ca5c183f8b7990ffa7a82c4,0x1059a00800038059e0101881d22933ffd990a029ffdfb12a53dff9887f97c9fc7cffbb7d47b9d312da7ca06,0x3c001700f8f830303c2c0909fd87d27f87f90fd1fc3b7dcfd2f909fdafca79c4,0xf83c08e030301f43fb54fdfa941,0x3e000b80780703c00fb403c08780b41038f030054c3ffdf83109a7fdfa810a1ffdfa8343,0x3e000339b254d87a881,0x10029310c900a8343d7db7cafd42fbf97b090da81d7a4143,0xf01500d8f000781d00fbe00057b547fcffb98a97fdffa303fda79cd7b43ffd7fcc0793cfdd0c1f8b2fdf9307a53fdc9a47,0x3436000f960200260289fd97c27c88157dc7a78997fa7a8425acb17b8984,0xa00342039600f000400fb4086018a97fd87a4ab425f93ffcfbfd37824054895ffbfc7b7fcafb98a17fdf82d204897fdba8997fdc7a100fda7c9d7afb7fbf9a4054897fdba4b,0x205343ffdffca1fa80fd97a1f828fd97c0903d7cda49083d5c7998fa817da7846,0x20002c2f01c0a20285921c78ba09fd87c97a85918c7a3943]),(14,E1182Graph.startAt 77,[])]),(52,2,[(412,E1182Graph.startAt 78,[0xc1a07a019f00c9b1a94fdd7a141,0x4083604003e10041598837d2b2f93a7df9fbcfb2ffc7995a50378a944,0x280abc10363401b0381032197a7830fafc7cb2ffbd7878fd1a790857da793fa04,0x1300321f003e10038000aa019b003a7bcc7affb57d0fc4ffb8780fa17f9d79907fa578a84,0x36040b800781001009ffdfd27bcfb2ffc7995a50378a943,0x3200f83a1f02c183600b887d11fdfc7cc7b2ffbf9c2,0x3e3802c1a039340362819f000fa40,0x3e00780681e0363e001632bfda7947f8f879579c98907fdcfa32c7da793fb850c5fa4f9c5,0x680f83e0078f801a03619327fd87af878f9fc9543ab57dcfa3850c5fa4f9c4,0xf00078020030f800680700f803bc00363019907da7a8fa8127fdc79bac37fdffa32c3ffdffa2931ffdffa7997887fa2b2bfda7947fcfd7fc07bb2c7da793f990fda7a87b850c27fdcb0b,0x163e0301807bc0006992fda78b7b2fc11fdfbb854f8da7c30da539fc9184,0x2800b001620007030180683634000220183e00fa8083a006192787b78ab2fc11fdfbf80fd7a7c9192a7fd87b3854f8da7c087f99527c9927af8fb07c7d33fcafc08,0x3028003203e30183607000fbc04abb7fdfa44179b2fdf832f93a7df9a9327fdff99817d8fd278811ffdd7a3854f8da7c2931ffdffa7990ffa5787c7fbb7cafd2083cffd9c0d03cffd9a4c,0x34003c0b42018b03c020383e3018f0016192787b78ac179d035fa887d197dfcb848c57fda437acbfdf9992fda78b7fdba50b14aac7]),(548,E1182Graph.startAt 79,[0x17000da8386008797d2479a8d931d7a4285939d7a42895fc2351a815fc23d1905,0x23b5acd27c1b020bcdc79b048ba79dc043,0x23020bcdc79b048ba79dc3b5acd27c1843,0x100303048ba79dc405497d8fbc9da5037b8b020bdfc1ca8193dfc25085,0x3002003020bcfc59b11a8dfc27a85939d7a4289935fc27b8b244f859885,0x10020038b244d879c25c90bf833020bdfc1cb8b244f859b929c5785a3929c5587a289935fc27887,0x3c00f830282a9200f07c49087fdd7c50907fdcfc3058bc27c9c3d4afdb783058b9cfa4285939d7a41c6,0x7c0034abb545ffa4abb527fdc38cb0259fc39528259fc39528279dc38cb0279dc086,0xfb80003395281fa5c289935fc27b95281da7c4235f8b94ab8cb0279dc49b83258fd0c6,0x542028f0203b929ffd87a38dc9847a328d93427d1cabb7c5d7a3048ba79dd305c9a57b8906,0x3000f028200080f8742803929ffd87a0817da7c9fa8d93427d1a1902fdbf899027fdaf8b8cb0279dc4ab3d47fda38dc9847a31c8,0x38005c00e8028f00d0203a8193a7fdfffbc7fcfab3929ffd87a3048ba79dd310dfc22d1b05c9a57b89c6,0x38000e8f0202b11a8dfc27fc7affb97b3b2fda7c9fb8cb0279dc2895fc2351b8cb0259fc106,0x18000f901395281fa5c41adf938d37db9ca5302b8cb0259fc395281da7c0c5,0x180100289935fc2521ba87d97b38dc9847a341dd3a97b0d21935fa8f885,0x3830f020084020007c18021ba87d97b21bb07d8fab9b2ffdffa4c517fdaf8cc50ffdb7928d93427c990dd184fa41c7,0x3e000390017028191000fb000024bd7db7ac7f899787fa7b979caa5f8190a7fdaf83040ba79dd21902fdbf8a190afdb787817a1fbfff897a1fb7ffabb7ca7f9d44b7fd8fbd44bffd87b24c,0x1701e000131200fb007907ffa789f810ffa7f9f918ffa7f842bb54dffa3179caa5f8b92dfd2049b020bc7fd9fdb24b9c28988,0x17007c30000f9102190afdb787fd17f8fc80817da7c1d797affa4f9b8c03259fd38c03279dd146,0x1701501303023102039e007c30000fb12797d7f8cf87810ffa7d1fb2bffa7c9caffb7d3f978907fa7d1fbab7fa7c9b020bc7fd9ac7,0x1a000fb001001300037c78ffa7f87878ffc17a533afcdff98817da7c1ff97d0fc9fac37fcfa3f8a899327fdfb040ba79df900fd9fd27fc7f8ffb7cb8b27c5879b95281fa5c98c,0x202b000023502021897da7b07b929d7d87a289fdb7ca142bb54dffa287939fda50817da7c1fa8193dfd27b8c30279dc948,0x330002b1000f80254c0ffdffb7cfd3b7c2fc2bb7cdd7a19027fdaf8fdba4b1c2838c30279dc946,0x2039503002031702021105190ffdb7879087d27f9a9ba7fd97b41087d5ffa101fd8fd27d4c37fdff8a1ab97d87b3b2fda7c1cc9ab7fd8fba87939fda7b040ba79dd1cb,0x202180300080170000802950080a83a7fd979d3b2ffdfc9a8dd214f9b3921fadff828d9cd27b138da4c1fb00817da7c1fa8d311fa5ca48,0x3802022103007fcd087947a8193dfd27faffa1fb17a1ab17d8fbb040ba79dcb8b24c5879906,0x3898327c5fd040ca795fa8493a79dfb1528a79dfc2bb4a7d5f805,0x320000142bb4d5ffa42d3fb5a7cb020bc7fd9c1d830cfa3b94a81fa5d4a5829479bc1da4837b88c7,0x270300002380b5000fa8023010230438a79dd3129ffd8fa42d3fb5a7ca190afdb78305c18d7a3c1da4837b8b05a541fb8a859d4a7b9248,0x1603020054c3ffdff87fd4887947b929fcd87a28f931fda7b040ba79dd4a5829479bca5b91c7a838b25458798c8,0x28020028193a7fdcb11a8dfd27ca3829d97c41b83278dcc1b83258fc885,0x21020202d38023020310004ca001c080f87c3127c7d78fb7cfc7cfbf87d3929cfd87a311a8dfd27b8b27c5879c2bb4fdd7a4100cfdd7a3020bc7fd9a87939fda4a8f931fda534a,0x1e0068038078023e00d008287c00f81621afdb78b93058c4a7d1fc7fcd7f817c3fcd7fb2b05c98d7a42c5,0x2808e0007ad0074380816203a01ac00f02829e007c00fa923b7fc7a4f9a1f8ab15f8087fd7a4f9c3fd34fdfaa1b7daf938a09837dcf9507c0cfdf97abfa1ffb7c9a0bb7fd8409,0x280280ac007c38087400fa82f91f887fa7d343ffdfcaf8797d7c79fc7d33fcafa1b7daf938fc7d33facfc9a0bb7fd8207,0x280a03a01874301ac0282a8000f87c29b27fd97bc3fb54fdfaa1f8ab15f8107d18fdfc547fbf94f87da0bc9d30286,0x1028038020387c0d000fa029078c57df9a9ba7fd97b3affc7a379bafb7fa479b058c4a7d1b05c98d7a4206,0x201a008f0203a8000fb0187c282887fd7a4f9bafb7fa479fafc7fbd7b3b7fc7a4f9a1b7daf938f810ffa7d1faffb3ffc549a0bb7fd8248,0x160100281521ffdc7da1ba9530c1dd3297b8100fd9fd27c1da813fd3085,0x3a70001350000ae000f804a0051baffd97b7810ffa7f9d1b7daf93fb952ffd9fcf97f98f87d79087fa7f9cb3d25fc2fc1a0bb7fd842bd25fcb7a49,0x300a80a40006b80807102803881805b5000320001600fbb29d7dffa787f8979fd29bfda7937b1bfda78aff87f9fd78c384c7d5ffa3ab1d7dffa787f98f97d42bd25fcb7cb3d25fc2ff810ffa7f9bcb,0x3c034030087405000fa01806b80807b000542800162e0281a007bff9fd7acb92c9a7fdf88197fdffa3844ffdfd27b3affa7f9fbfd2fc4fb7abfa1f937f8ff997f8578578fc97c190fda7a87fb29ffbffa7b7bfaf9fd7f87c57fc92817da7c9fc8c07fd9524b43ffdad278197fa7f8a1afdb78b97b7bffd2fc787f97d1f8c9a13affd8289fda7b17b11fda7a8fc9aa79587bc58,0x7c0200818010e00800a17cfd7fb97ab020ffdfc19018d7dffa78ff847a7b7fbfcd7fab7f87cd7f90b8a37fdfc1f8ffb7947842b3ffdcfa0817da7c1fc9d13afa5849d13ada783ab1ffdd7a50907fdff9d33affdff9a81525fc9fb92d25fc9f9d1,0x3b123022e0007881a00350000fd7cb3fac7887f97c1fa7b7a53fac0887a7f9c79437b8a7dfd100fd9fca7b929d4dffa209837dc797810ffa7f9c2bd237fdccb3d1affdc7db1d2a138a4c,0x380a80803802a00106889a0087c2e011600fb50300ff87cd7fc0a8a1ffdfb13afd1cfdfb3078d47dfa7b7a53fac0900fd9fca7b121ffdf8acb3d1affdc42bd237fdcf810ffa7f9c2bb4d5ffa3929ffdfca38b27fdfc1b8d,0x26000bb80aa02e01163c0281fcffc57f817cffbaf9f938b2545ff999202fdcf8bab7d9fca7f9fb7aa3f8f810ffa7f9a89a7fdf937fd4b3fac7ffd4887947b11a7fdfa8a811ffdfca3929ffdfca7cff8179faa1afdb78b95240bb7fd8210,0x3c00073c0a00285b9957a43121baffd8c15a528fb841d8ab4fa03048bc7a59905,0x250007a5241d8ab4fa0315a89d7a3b048bc7a59b048bc5a79b8dc104fa30c5,0x200230007a1641202bffd8b9da8157a33058bc27c9b05c18cfa3b8dc104fa3105,0x300100200285b9947d239d932d7a038da4b17c028a1c37fd9305c18cfa38c5,0xf9e00078f83409c05259429fb828a311ffdc4a30bdf841c90509ffdbc1b5fcad0a525a81479b986,0x4006004b8001430134081e534c7bdaf8fcf8fd3041b9a5fb14a8490518ffdbd344abffd8d259428fb84a30bdf841a07,0x3018f005203000780681e01005a24280fb810f801640538dfa4ffbfc7ad7b4c2bb7fdffa28127fdfb9d34c7fdfb8ca30bdf841b9a5fb14a8312289ffdbd1887fdfc97bcf87c7d3490518ffdba8a1c37fd938c,0xd005a1e000f8c00a10f8080200242b8da4b17c042bb7fdffa5081ffdf94fbfafc23794a30bdf841b00ca5fb9fc90509ffdbb9d0295a7ca8a1c37fd9289,0xf9a10f8342805cc7b53fdf8a8a1c35ff941b0aa7fdfcad3fc5b7939a2817fdb287953a5f9a8a1c37fd9413dfca8d23125f8bc9a88197fdcfa48517fd8fb94b,0x20000e82d10080db801a13c0100787fd79fc8f878ffa179f878f9fa7ca8a1c35ff97bfcfd407b78197fa7f8f89f907fa7f818ffa7f9287953a5f9a8a1c37fd943b2cfdd7a7daa53b411a4c,0x301b0000f9a10f83c034083c380534c7fdfb8b22c1fd8fbff80f9d79488197fdd7a78d7c797c839aa79587b28a1c37fd939a2817fdb248]),(64,E1182Graph.startAt 80,[0x69e0300205b01900201a00c3b2cfdffa4c537fdbf8fbff817a7ad0cfdb79c7bac7da7937a8127fdfb9a8a1c37fd939aa79587b7d98aa5413209,0x20680db001a02001019007fcfb47fbd7b7c1a7a8ff878ffa179a8a1c37fd939aa51587b38da4b17c028139dfd279c7,0x300025201805bc020018ff87b17a38da5317c039aa49587b28a1c37fd939da8137ca185,0xf00038014b52fc5bf9a85954bf9a4a59439fa82849b95a7d41db4d27a8a8d9c327d1525b00c79a8c7,0x2801803800a0053c2fcdffb38fa4315f839d9324fa839da483792ca59439fa841dd20cfb2c1db4d27a8947,0x201a003ac7da7937b2428fd9fbca59429fb841b5fd2c8a39da8137ca085,0x2a000e9c010294280194090098217fdff8c2bb4fdd7a7878f97a1ff82179ff8bcbffc792f81887da7b17d3c2fcdffb78fd07c1fb28d9c327d141b0adfd27a0a,0x5800880200907f8fd27bca30adfc1fb8fa1045fb78f9c37a485087d9fc97cbc7dafd37fafbfc237938fa4315f808197fdffa300a7fdbf9fcffffc7d2a8d9c327c939da8137d252102dfb9f90e])]),(60,5,[(809,E1182Graph.startAt 81,[0xda90200304a78d9fbc95b8857a43020bcffd9c9584527b8b15a89c7a3c25acb1fb90c6,0x10005a00120005425acb1fb93159baa7c0b15a89c7a3b9da8147a3495d20478bc9584527b8b8d834d7a1147,0x3003e03a000fbc0301b8c835fa57d1c8c37fd828127fdfb9b15a429fb8984,0x1012d012500ba8217bdd79b00ca5fb9fa81253ffd9cac353ffd9c958451fb8b15a429fb8906,0xfbc01a03800101257c7f93fd2fd2017fdf8bb121bafc58b9da4297b03885fca351300ca5fb9fc95045f9b8987,0x90518835fca7b048bd5a79b8dd104fa3043,0xdad20b400520010043d2cfdb79787fcf9d78cac353ffdff878ffa4f9b121badc78b9a132fc583121bafc58987,0x3c0380100100a57dbf9b885fca351081fd97d27a89a7fdfb13121bafc58b9da4297b00c6,0x200090007b159baa7c0b15a89c7a3b9da8147a33058bca7d1b05d18cfa3b8dd104fa30c6,0x2a02201d0380200140a01b00087fa7d179887f9279fd4bffc792f84229bdfb17f87d7f9cf8d2b47fdcf9b94a87da7c7878ffd279b15a429fb8b121badc78a0a,0x1400212019d210020038078797bd248887a517d9ff98d207f97881521ffdfd0987fdff939da824793087d217d9fb9da4297b042cbffdb793acc7fdb7940497d59fbf98d7f9478422b15fb9fb8827fdb79300a7fdbf9a8a1fb5ff91d0,0x90007a00080190180340b0038a0357fd97bfb7d427ac0497fd9fbfb7fc2ff98b05278d9fbffc4b3fd2fd18a7fdfb05107da7b8cf878ffd1fa39da8147a33159baa7c0f878ffa7d1b15a89c7a3a0d,0x201903880221101b801401c0100225301881fd97ca5087fa7d17c887fa7d1fcd218ffdfb07fb47d3cfaa8127fdfb9fc7b7fd2f9fc7f93fcaffb7affc27bd1049dfc0fa89a7fdfb14a017fdfb8b121badc78b15a429fb8b9da4297b02cf,0xf009020028a1ffdfb140497fd9fbc98fd97c078817da7d1cb9da8147a3315a89c7a3b159baa7c0b8dd1037ca38d8354fa1305278d9fb8ca,0xfb0039da4297b04231bdf828b15a4a9fb8883,0xf1f020028139dfc27b00c25fb9fd0794bfdf8d078cc7df928b1fa597c289b127fdc312289ffdbb9da4297b04231bdf828b9aa45f8310ca,0xfb00218937daf82190afdb784231bdf828b9aa45f831084,0x100003802cabb7d5ffc28b1ffdfc23040bdfa49b058bc27c9b9aa45f831315a529fb88c6,0x2001003003040bdfa49a89b127fdc39aa45f83121582d1fb88c4,0x38000f9f00a5342907d18fdfc88197fdd7a4bfd347df828a1fb5c7939da4297b0315a4a9fb8946,0x2002800a530000f9f00254a3affdf9378fd7f947828127fdfb9d37c4bfdf8d3fc817dfc78ff907a57a8a1fb5c79315a4a9fb8b9da4297b01c9,0x3a020180f84284ab80002800f80fa17f9d4bfaffc17b4c3b7fdd7ac357d9fa8c98d7db7a40315a4a9fb8a06,0x5800cbfd32fdc7b9da8147a328d9cb27c1083,0x30000fa00b9da4297b039da8147a328d9cb27c10c3,0x1a2502d01a525200fa8a1fb5c7918cfdb7a40490518ffdbd344abffd888194fdd7a281253ffd9b9da8147a338dc9047d339da4297b038d844a7d118a,0x7a02a5200fac02001a518cfdb7a40289b127fdc397d22fdf853fa817dfc7810ffa7f9b00ca5fb9fcac353ffd9c8c1ffd87b4a0835fb9fa89a437fd9312289ffdbcac353dff9a8217bdd799cd,0x2428521a500f85a28a1fb5c797f93fad7a04ac37fdfb9b12289ffdbb8dc9047d3518844ffd938d844a7d1147,0xb002d0a5342b8000fd084ffdc794a00bdfb17cabd347fd9289a437fd939da8147a339da4297b0186,0x3801d02a5280301a8217bdcf9bafca17dfc289dfc24b14a102bffd898fa5315f839da8147a339da4297b0147,0x2e03012a000fa8052bb7c5ffc88197fdffa483d17d8fc312a4fd8b9b9aa45f831312a4df8b9946,0x1f0201cbc2d7d97b3895fca350289b15fca7b9da4297b0084,0x1009a8030000fa01cc537fdafbcc53ffdafb0821ffdff939aa45f831315a4a9fb8985,0xfb80100a57dbf9b15a89cfa3c231bdf82fb15a4a9fb8884,0x3020034098000fb40001380100a57dbf9cbfc7d307ab9da4297b079f8aa7937a04,0x2011c000305a0023809f010028139dfc27f87950f9fa4c2b7fdd7bc34ad7d9fbd2c37fdfc9f878f952798817d9fd27b9aa45f83128a1ffdf93305c0d4f9bb12a7fd8b9a0b,0x190380a011f010038032fca3fdfc7810fd27f990fa507d9fb9aa45f831312289ffdbb12a79d8fb986,0xbbc0803003a000017afbfb54217b79faca40c3cd37daf840c9ffdfb04ac353ffd9b12289ffdba85943a7d1b049bdfa40988,0xb2b4303007b884a5fb17c9d8c317d0289a517fdb4ac3d5f937b9da4297b0105,0x1c014000f9c0a8a1fb5d79100a4fdbf9a89a537fd939da4297b049d8c517b0105,0xbb0002900100b00f10128a1ffdf937a78a9f937a0907fdff9c0fc9b7df841502df9bff8f87979a4d34c7fdafbd4c07fdffbf878d7fc9243cd37daf8289a7fdfb139aa45f831285943a7d19cd,0x2b43a010030128139dfc27f810ffa7f9c352cfdbf9a8a1ffdd1339aa45f831105,0xb014038084a8102001e0301ba010000fb8078178fbcfa3afb127dfc2190afdb78787bf94a7c21087fdbf9f878f95279c0d49b7fd828139dfc27b12289ffdbb9aa45f83128927fdb79b0b,0x2018b010002000fa00225201312a7fd8b9c1482df9bfa8a1fb5ff94b7bd47dfafbfafcb4124a397fdfa839da4297b040d031ffdcc0d1c87fdb285943a7c9b12289ffdba83945f9ca39aa45f8314a13887fdaa0e,0x38002d02900ba00003220142b0000f80128a1fb5d7953cc7fdb7ac0d1ffd87b787978cfa3f878a179ffc2d34fdbf9f8797fbc8a285943a7c9ac8,0xf8b014020038022520128a1fb5ff90817d9fd27b12a7fdfb9ca13ffdf82ca397fdfa8285943a7c9c0d1ffdf834b7bd47dfab9aa45f831312289ffdba83945f9ca1cb,0xa000fb000207fbfc37facc9d415fa87ffafbcffc3087d217d9fb12289ffdbca13ffdf82fc7f84fbd7ca397fdfa839da4297b05218907fdfb9aa45f83118fd207d97c1482df9bd10d,0x1c00a0200009142b018b01403801007c7cffbd784878b97dfd312a79d8fba8a1ffdf937bfaffb47a28139dfc27fc7b7fd2f9b9aa45f83128a1fb5ff90817d9fd24c0d1c87fdb39da4297b0312289ffdba8d,0x2a0000b8028020020097fdbf9c3fd2b7df8190fda7a84a107d9fa8fb12a49f8dba89ca17fdb312a49d8fbb9aa45f831148,0xf9900042029a148547fdfb8c8547fdf8bcac3ffdffb4c37dbfd2ff907a1ff8d38d84c27d139a2817fdb3121badff8a8db11cfa4149,0x3c020238000f0b020018103c00fb058bc27c9cc53ffdb787afd7fbc7979a17f8fa87c7cff8fd0285b9957a4312289ffdba85943a7d1b048bdfa41a49,0x3402c02400d38000501e3c0a5200f9a148547fd8fbd33acc7fdfcc7d087dfbc3d4afdb7878f9ffb17a5343ffdfcaa85b9957a42c7,0x100f3c0aa000fb8002d20102548f81955fc43d4ffdaf848d07fd9fc3058bc27d1c37d2bfdf8a85943a7c9a85ca1479bb9d9324fa8248,0xe000f8c01009ffdcfa41d5f8c832a8d9c327d139da483792a8db11d7a439d9324fa8285943a7c98c7,0x2011c000328180d201a250f041d5fb4a88300dfc23d1c88511ffdc39d9324fa8284b995a7c285943a7c9a06,0x4a30004202c00d90222400f801cb3affdd7c28d9c327d128db11d7a47c7cb2fd3fa85b994fa4285943a7c9a46]),(215,E1182Graph.startAt 82,[0x7003002028180f0f003c00fb80225201aa0205413cffdfa84a397fdfa850fc1b7df83121baffd8fc7d7f8fc8285943a7c9b12289ffdba85b994fa4348,0x1042021142002123800013c000fb001347c7cffbfd341f8cb25f8534ac3ffdf990a7fdaf87fc7cf8fd07878ffa479c2bb54dffa08197fdffa3020bc7fd9a89fda7b17c18fdb7ca042bca37fdd3121baffd8c107da7b8d39da814fa32cf,0x12000f93012430013442bb7cdffa2190afdb7808197fdd7a410525fb8fb9da4a97b038dc1037d239da814fa338d83457a1188,0x2010120038c0807b3420000242bb7cdd7a41027fdfb8d3cb7fdfc2c2cb7bda7d38a0347fd939da814fa341d8cd27b0207,0x2000101c00021107b4ac3fa7fb9da4a97b0081957dffa520835fc1fc1d8cd27b041dd204f8b3058bc57a1b8c278597b39da814fa3149,0x80f9c01807b7d7c9af8c107da7b8fb8c278597b315a89bfd238a0347fd93159bad7a0b9da814fa342bb7cdffa1887d97d27a89d25fb1790a,0x5b1000d807aa00013020bc7fd9c2d3fb5a7cb9da8137ca39d932cfa0315a89d7a3c15854a7b8986,0x3c00252a020002d38022138dc1057a34a5829479b9897da7b07a814a5fb9fb9d932cfa038da5317c039da8137ca4a59402fb99c8,0x2102302003020bc7fd9c89857dc793020bc5ff9c1038a7fdcca382979dc39da8137ca0c6,0xf1c001039da8137ca39d932cfa0488511ffdc41dd20cfb041d8cd378238a4107fdb3058bc57a18c7,0x110102b101c0b80225152180a001005179cafdf8a8497fd9fbc1487fd8fbd230a9ffdc7affcf9fd13020bc7fd9fafcffbd797c7d7fb4f8b9a132ffd838a0347fd97afd7fb4f9c107da7b8ca817da7b9ca89fda7b15418fda7b057d88321bc17d99320ba842bb4fdd7a292,0x3801428101423001005218fb5c787c7d7cff80fbcfff97c05178c87df9b9aa79587b28a1ffdfb13121baffd8b12289ffdbfafcffbff9305c18bfd2418d25fb07b058bc57a1b12a79d8fb98d,0x289d25fb17c9d0ffd8794104a5fb8fb15a89bfd238dc1037ca50197fdcf8b8d8344fa13159bad7a0c2bb7fdffa009,0x280802b40007be038000080fa81d1c0ffdfb07bcaffb17a7bd4ffc2fb51c0ffdf832190afdb782a794bfdf9fbfcd47b7ab040bdfa51a48,0x310138007b5028080f9780857878ffa479f97fd79af8fc7fbd784fc20b05fb9ff9f8aa7937c25b00cf9bfc7d7fbfc82190afdb787c7fbcfb57d23a817fdca0a,0x1a0100281b8000f8a501e3c07c78ff9fd0534c7fd8fbffac93fd27b9a5fb1428497baa7dfd289a7fdfb17bfc7cd37828127fdfb98811d7dc7a2190afdb787b4affbffa3885fc2351410518ffdba0d,0x7b50081085a428a530000fa0008518ffc7a3797bd797cf8428217bdd79c20b05fb9fa190afdb787857b97a7ffc7d7fbcf842cb53dff9f8797fd27ba89a7fdfb152397fdfa87810ffa7f9b00c25fb9fc2cb53ffd9b12289ffdba8f,0x7ac0203930242b0000fb8028127fdfb9ca32ffdf9b907a579bf8fbd47cfb78100a57dbf9ca2b7fdfb9fbfd7c94781020ffdd79c89fdc7d37b885fc23517bfc7d487b410518ffdbb12289ffdba89a7fdfb139da4a97b020f,0x3500a53521a000fb00c25fb9fb15a4a9fb8c1584d1fb8943,0x20001000f9a0420b05fb9fb00a45fb9fc83d7fdf9439a5fb142841584d1fb8c15d184f8bb00c25fb9fb15a4a9fb8908,0x140081ba000084ab80042c0d1ffd87b40d7d9f837a107d9fa8fc2d37cdbf9b15a4a9fb89c5,0x7b808853c038000fa00001420b05fb9ffafbfb54a179f8aa7937fc7fbcfb57b05c20cf9bb12289ffdba8594ba7d1a07,0x140900885ba005a1003301c0aa530000ffb5478ff9cf87918fa7f887fc7a1f9781798ffa7ffbaffa7c9787bffa4f928f9d325f95078cc7df9f87fa17fbcf810ffa7f9b12289ffdbc2d37cdbf9acc,0x2429a1010007300007bc0252202b8003001e3c0a007b47ff9fc8c9c0ffdfb049c0ffdf837bfd7c94787bd7c4ff81312289ffdba89a7fdfb17bfd21782fb040bdfa49b89,0x3520a100f808cb542df9bfc2d34df9bfb15a529fb8c158549fb8904,0x3c027000120014280f85a1810cfdc7a41487fdfb9a89fdb7d214a1285fb9fc10489ffdbcb542df9bfc20b05fb9fb12289ffdba814a1ffdb9c9,0x7814280fa00102b00c25fb9fb887da7b17b12a7fd8b9cb542dfb9fc2d4b5fb9fca139dfa87c20b05fb9fa89b127fdd4898547fd9149,0x100050002150010312289ffdbd18c25fb07b8dd1047a31810cfdc7a312a79d8fbb8da4317d03040bd7a59b040bd5a79948,0x181007aa000523038018180fa804b542bffdfaa79d37df9410498ffdbc25b00d79bca59528fb8245])]),(67,13,[(1024,E1182Graph.startAt 83,[0x3500a53522a000fb9a5fb1428300c25fb9fb15a529fb8c158549fb8944,0x704a28505a142981a251422a528217bdcf9b12289ffdbb121badff8c2d34fdbf9d3fcb2fdfc3885fa4b14289df954a3410498ffdbb885fc234939a5fb142824a,0x40225285042a3038020514285a2a5487c13fdf8b2ffd7b9fa7f93facfa03885fc2349410498ffdbb12289ffdbb9a5fb14287d90a9cd204b547fdbf8c2d37fdbf9a8a,0x38000180fb003c03200012007bd4fb7afc218fd97a87980fd97c27b15a89cfa3a81421ffdbb9aa41587b206,0xf007001544bffd87ad4fb42fdbfa85953a7c18c3,0x2d201b0000fb01300a57dbf9ffc4ffbfd2a8f9cb25f928fa4b1df9289fdb7ca139aa41587b146,0x3301202000078c29003212081ffdb791020ffdff9c34afd59fb98fa5315f839d93247a842102dfb9fd3cfdafc37f8ffcf957839da4037929c9,0x5a0c293000f9c020197022510028139dfc27d0ff87c9fb7b7cffbd7ad1407fd8f9c2102bffd9fb7cf8fd7b980957dc7a39d93247a839aa41587b249,0x73c002d38000130000fb20201312a79d8fb9978c07dfa7b7d7fc8fba8594ba7c1b9d93247a8245,0x1600c280bb00003a2500142102dfb9fb9d93247a87b7d7f9cf8c087d9fd17fb7f8fcd7bc352fcdbf9a8594ba7c19c7,0x1c02000012019702253001200817d9fd27d209ffdfb040987d5ff97b7f8fcd7b980957dc7a493c7fdfa839d93247a82843995a7cb12289ffdba8594ba7c1a0a,0x300312a79d8fb9927d87c0ab9aa41587b043,0x1c0200180001225001b211003017878ff9a797b7cfd78fbf810ffa7f9c352cfdbf9a81421ffdba8139dfc27a89a537fd939aa41587b38824fdb79249,0xc29c022520010049d0c07fdb300dfca3d1b12a79d8fbfb7fa2ffbcf80fa17f9d39d93247a828417bda79fd98295420b12289ffdbb9aa41587b14a,0x20190001e38020013028002d0251783c000fa81b207fd47f8fc8289a7fdfb178f9ffb17a18907fdffa081fd97c27a18fd97a8352cbffdfc33acfda7937fa79cb7af8f8ffc07957b2cfda79bfc2594a8fb838c,0x178390005b30225083b2000fffd37f9fc8d231caffd8d3caffdfc378ff907fc542594b8fa87dba3291c8206,0x25281b8002d30000fa0118fa7f93787fc4ffbfd2900a47dbf9d47fcf8bf82190afdb7839da4a97b01c6,0x4aa2500b8c0b801d0080b3430000f8c2c354ffdbfaf9f8cd7b78289dfd24317cfd3afb47f8f87fc27939da4a97b02c6,0x1c000f900201b803001d020018048fd31fdfc5218ffdfb00817d9fd2418fa5315f839da814fa34213887fdab9da4a97b0247,0x20001e04a900225397a847dfa787c9478bfc9407fdf8bb885fca3415048ffd9fc7b7afd3f9a4354afdbf8b1fd22fdf8f8d4ffffb449407fdfb8b9a2817fdb289df954233885fa4b1428139a7fdc14e,0x3801400f030180f9250f8160201bc02190afdb783121badff8aa339fd97c7878fd7949d259428fb84a5b00c79ba86,0x3c02d0007807413d25f82fb00ca5fc1ff810ffa7f9d343fcdffab12289ffdbfda3439ca8ca5b00c79b907,0x30185038080fa033c00f82190afdb783121baffd8b00ca5fc1f8811d7dcfa385417da7cfc7bfcfd32ca5b00c79bb12289ffdb9c8,0xf01292002503c000fa027c3fcfb7d2cabb545ffa300c9dfc27c907da7b8d312289ffdba811d7dc7a3121baffd8fdb242cb98c98835fc279c9,0xf8400100d00f005208127fdcf99020ffdff9ffc3d4ffb2fc7f857fcba190afdb78417a81fdfbcabb7fdfc27a1780fcfbfa1780ff9ad20835fc9fc0d035fc9fc98835fc2538ca7fd97b3048c559fa51187fdff898f,0x2000802800039e0284980202b8ca7fd97b087f97c9fa312a7fd8b9900fd9fd27b00c9dfc27cabb7fdfc27878ffc97a39adfd341239adf94523209,0x6b01be000280aa0005a00243d7db7acfa10fd9fa87baffc7a3790811ffdcfa39db124fac3058c4a7d1a06,0x9807803ad024200fa00487c09fdfd4ac353dff9d3ff97cafc7920ff9ff83018c4ffda39dacb27c139db124fac1c7,0xf34003c3c000b82d00b00fa0987fdff939aa435ff95343ffdfcad4fb817dfc39aa437fd93125fb9ca8c155f839cac155fac9b83018c7dcfa209,0x1030782803800580d007000f9d005a3018f01527c7bffb4faca79083dfad20831ffdfb121baffd890a07fdcf9fcfd7fc0f83affc7a4f939aa437fd95100ffdfc9b018c57fda40d031ffdcb4b,0xd0280200a001e00141a000fa80fb79ffa7a8a8a1ffdfb14abb7fdfc243fad17dfb787fa0fc9ffc57bf92f8533fdcf8c7c9a0fb5ff8315a429fb8c9503dfa40b15a89c7a388197fdd7a24c,0x28000fa00315a429fb8c23df9482b7db250bc9ab15a89c7a3b05498da7c0c5,0xf9251211e001c2d2120081fd97d27fafbffc57b315a89c7a3b15a429fb8c95d18478bc9583c1fd09c6,0x38092100f9052d2101a8a1ffdfb118f87fa4f943d2ffdb7949583c1fd0b15a89c7a3985,0x1251601241211e001828080f92018a07fdcf97fc3817a52fc7bfcfd32f878ffca79b15a89c7a3b15a429fb8c95d18478bc9583c1fd0a48,0x22000d00db80a2100fa004878c57df952bc7fdfb4b15a89c7a3b15a429fb8fda94c20399c5,0x1e03c003c0c002d105a0280ead00f018185a1a100fb80faf97d23f9f927bf9fa8fafb9a7b17a190afdb7818824fdb79312289ffdbfc7cabfd37bafd217dfc79278fbf9acc7d087dfbf80fa7cf9c3cb,0x40048f002d00c00c82500f83c50c87fdfc139aa7fdf9321887fdff9415cab8fd05343ffdfcac15d083fcaa46,0xc38180fb078a1d5fc52c3ffdfcb52c3ffdfb4b121badff8f87cfc78d12179bafdf83078d425f9fc7d2bfcb78c8,0x2a031000f80380bbc00017c787fa4f8b00a7fdfc198097fdcfa20f8347df97c7fd78cf842bd237fdcb9adfa5314b9adfcb5121c8,0x49502e000580eb801163502813c010680faa1300102c37d20fdfbcaf953fdf9fbfd7fc4fb1907da7a8c987f8fca794a15f83c1ab00a7fdfc1d47f8fcb7b9079ffa4f8c2bd237fdcb121baffd8fdaa5318b93cc,0x813c0280902b800011162c010480f8a9270380ae0081b5018097fdcfa7cfd7fc2fbfb7c7fd0fb98907fdffa547f87bcfb1907da7a8fb9a9327fdcf87cff9d797810ffa7f9b078d425f9c2bd237fdcb121baffd8c0c,0x2a0003a40000b40004005bc02002e035000f981c2bd237fdc9018ffdcfa39afda7b1579ff88797d081fd97ca7c1fa530df87cfd7fc2fbb121baffd8ca59403f8ab49,0x1002000009018042e03502702a149817fdaf898217fdff8a97fcfa3f9d3ffafc4fb4104a5fb8fa09837dc791810ffdffa39aa7fdf934b542bffd8f887a1ff94b121badff8b8c5fcb15242bd237fdcb121baffd8a4e,0x3008162c00523c00042e027020000f981b5030018907fdffa08197fdffa3854ffd97c7bfd7fcb7c39a2ffdfb1081fd97ca7f810ffa7f9f810ffa7c9b078d425f9c2bd237fdcb121baffd8b4b,0x2403502102523100203c035203c0167c4fff8fd041a300ffdfd4ff87bc7ad0c87fdf9450c87fdfc13279bafdf8a09837dc797afbfd7cfb7aff9fd37cc1483dfa50a8a,0x3100e8200103881b50005a70312089981901fbd4ffaff9087f9fca7c54baffdff941a0fb5ff87b7bfc527ac104a5fb8fb9ad237fd93159baa7d0b121bafd58b09,0x2e03802c0000a702213502a105a24008580f881f8ff97d7841079ffa4f8fc7f987c8ffbfafd24f978a07f9ff942bcb5f9d7d27b8b7dfa98a037dc7979787fa0f9c8f8541df97bfd7fc4fb312289ffdbca1281ffdbb4d,0x2818100a100fa4002905a02039adfb4c217c7d7fc87bb009ffdfc27bfaffa37941548859fbfd9029d4a0c1583c9fd0a07,0x38000f805a783c008197fdcfa425b00d79bca59528fb8143,0x9b8000f981b504c7fd78bf84a793a8df8087fcfa47998a037dc7939db1257ac39dac327d1146,0x10081c2c00a40522a105835028001e102ae03c005a27000f83c15225040f854fdf9b9aa7fdf93797affa3f9f810ffa7c9fd7c2bfb4f881947dcfa21f8297df8d3ffcfc2fb08197fdcfa3009ffdfc2081fd97ca479fa7faf813afa497dfb4b542bffd8f8c8547ff92a7b9b7df94c7d00fdfb98a037dc794d2,0x3802d0160013800b401a2d0302340025103a1200b0073c092130000ff87978fa4d78797d24f8c3cd37daf8787978f9cd2190afdb787bfd347caff9f8aa7937fcd07bffc139b245f82fb9aa45f837cca,0x6ac024080c0500e00f000580f81c02c00ebc000ca1f8ff937808197fdcfa7afbffc57b32fb9a7dfc21887fdff97bfd7fc87c404d097fdbb158a9cfa4388,0x2920f028007800f8073c0a004a0b05fb9fa190afdb78497818d5fc7bfc7b7cad305ca0c79ba8593c27d1a06,0x20002d1c000700f0011e010590049087fdc7998ff97ca7b79f8aa7937fb7cffc0fba8593c27d1c23a85795b28213d7c59a47,0x2d3803c00340f00e022103c3078bd25f9909fd87ca7a1f8ff937852bb4c7fdfc8540fd97bfa1f8fb792a8593c27c9a07,0x3c027848c07fd979a190afdb7842d4b5f9bfc25b00d79bca5a81579b885,0x2110223400b00380100200310a1ffdff87bffab7a57a190afdb781810cfdc7a42d4b1ffdbc2d349ffdbd232ffdfb9d04c7fdfb9cb539dfc2fc2d39dfcb7b00a45fb9fca102dfb9fa0c,0x818812e020030200127000fbc03952ffda7cca1285fb9fb12a7fd8f9ca102dfb9fc178549df8a8124dfb9fb17a529df8c2d4b5f9bfb00c25fb9fc20b05fb9fa4a,0xc002902001a0e024003c0703c00784899407d5ffbfd7fcc7854c3ffdff87a7f92f9fb41487d58f9ca1285fb9ffbfd7fc4f8420b05fb9fc8c07d5979a190afdb787d8831d42128b,0x300e01c00010a048c07fd979a8b27fd979fafcffd17bfafcff9d79180947dcfa2190afdb787bff84fd47b00c25fb9fb118aa7fdffbffa2fd37c20b05fb9fa8213d7cd9ca293d5879a8493d5a7994e,0x2e00023c024000f81a03c1039c0a70100181a343501078ffa4f9b97ca2fdf832fd21fdfb8817d9fc27a190afdb78397a84fdfa41087cdff9f9af97d7a3300c25fb9f9897da7b07c2d39b7fdcca013fdaf8fbd7afcfb439b5fc285238e,0xd9032e03503123c027038025021f9328df83b7d22fdfc4178d49df87810ffa7c9fbd7b7cfac317a529df8b12289ffdfb94fdafa50109fd87ca7c21b05fb8fb00c25fb9fa4b,0x340202bc009c00f80e8bc2197d8fb02a1f8c37df87fc3fd4fab7fb87c97d0cbfd087dfc53fc907dfc21ff88797c1c7,0x2438071b02002802433c0a404bfc7d307a90a7d87d1ffcfbfafc35789079ffa5289935fba7c1aa4df837c1b24df82fa07,0x1c230101b801402a02901439c0a3430000f9809078fca3f9a9d27fd97b4352ffdbfa1048ffd9fbd32a7c5ff9a1b7daf950f810ffcf9bf810fcffb9b48,0x20c1c000d800b8020000c802a2c00fa901009e100c7810f9ffa3a1f952fdf87ad7a1ffb7b8cc07d97b4ac37d5ffbf8f843f94fc34bd7daf8f97821f8ffb88,0x22c20c00ea3c1c021c00ffc7bf97a84c0cbf8597b7ad7a1ffb7c9387fdfc0fb2d7fa7c1b058c3a7c9a1f8d37df81c7,0x2b020c1001c2a2029018280f9c023c102a0021f8d37df852fb7fa479c8397fdf8c315a89c7a3b04])]),(77,4,[(469,E1182Graph.startAt 87,[0xd000d38222185404c1f000f85c21f93afdf83afb1a7dfc88197fdd7a4c3b7fdd7ac2bcffd97b20987fdb797b4bd7ffc2f9187fa578b108455cfa4050c97fdb24a,0xc00308304c1e0008003a0000101e21fb8b7dfab159c0af8221bb7fd8fac9057fdfc2f978fa79fc42dd3397c8797a7fa8f9d34b85fc2fc2dc953f837c7d7cfbf928a,0x1e1e005c202208300248380340201a897fdb32b9cfd87a289935fa07fc7d7cfbf910fd1a7dfc3832c4ffd9b8349affdc310821dafc310821fadc249,0x5c1c004030230007c7c7fcfbd7b79aa7b7fbfb8a357dc79b10821fadc387b4c2df9a01a897fdb7c7cffd3f97c7c897d07b10821dafc189,0x28115005830000f10001e07c380bc0420fd9fb97faff97ca7bffcbffb7d2ffd47f8fc83121fad878fffbfcfc527afbffcfa37b2a4bfff9c0907fdd79fafa7f9bf92010a9fb5fc211ffdbf8aa3fd9f937fc578fc978385b44afd1a899307fda290,0x74170300130283100078200130ffd790ffc4ffcfb2ffbd7fcfab7fbd7fd7897fc4f8c17fffd038349dfc2fc20d1dfb97b82c9dfc37c2151dfb8ffa32fbfff9a899307fda24b,0x1c01a01011019e010021e2003801952ffd87a19527fd8fac0bb7cdffa2a5147dbf9bb48c7da782a51c7db79784fb3fafff8cfb3fa7ff84fbb7afff8cfbb7a7ffa541afb7ffa5412fbfff87c90fbfff87c98fb7fc04b7fdafbc04bffdafb310821fadba010a9db7ba52,0x8020620038051a97fdff85129ffdff840cb7fda7bc0cbffda7b3b48c7da7850987fdcf950907fdcf9bb424fd8fac12a57dffbc1aa57dffb407acb7dbd40bb7cdffa4a3b7c5ff8c04b57dafbcac3d7d87b4ac357d87bc04bd7dafb2010a9fb5bf9fd7f92f8797d7f9af82899307bda115,0x300a90100380b00413affdd7a7f95087c9fbb424fd8fac0cb7bda782059c297b0c0b4a3ffd8289935fb8239a135fa8f948,0x1002078d8380c0dca3d7b0289935fb822059c297b0b9a135fa8f904,0x3000f8300980289935fb822059c297b0b9da51378a903,0x2000f8207980200ba42cfd97b3a434fd8faa059c297b090dd239fc8144,0x1002899325bf832dc1d3f82042,0x4a0f81001430d0300487d10fdfc78f9ba7b7d0851cfd97b2059c297b0ba42ffd97b41b2d07fda289935fb8240db4d3f82188,0xf83002059c297b0a899325bf8082,0x8020720042fca37dbfd1887fdff943fca2fdb7a899325bf80c4,0x3008801e020690020050907fdcf9d1187fdffacac7db783d40bca37fdfc12a57dffbb9a135fa8fd0197fdffad3fc12fdfcd1907fdffaa899327bd83b424fd8fad37844adf9c0b4a3ffdfa899325bf83118aa7bd818f,0xd8300a000801c038019507fdaf8bb424fd8faba42ffd97b501fd8fc97b129ba58f82899327bd8186,0x1421412001029019031c030090038041b522ffdfc1ad237fdfff8bffa7c97f93ffa7c8d232fc5ff9c1b2fd5ffa7f907f9fc8ff887f9fc932d7d9fa0432c7da79bd4a13ffdc78ca0bffdc793a42ffd97b3a437fd8fa98537fd8fa9852ffd97b2899325bf8291]),(555,E1182Graph.startAt 88,[0x79a0b80880380412d7fdfb87bfd7c2cf95344a87fdbfbfcfc3578f87d7c2cf94a38ffdffb201935fa8fc232ffdffbf87af9d17c385c0cd7b2f878f9f97cf8997a7ff878a179fffba018adfb17b9a0adfb17b9a135fa8fa89935fb82151,0x1092420042029002521a12001817c7d7fbcfad213ffdcfab842fd597b78f9ff927828d821479b382d347fd9315a00bf9ab159ba0fa828d9c027b14234abffd8a4a,0x4300000b842ffd97b28d9c027b138dc9547a328d821479b425cabd7b0b8dd3427c939a2ffdf934ab3ffdfc20c8,0x301200200b0039aa7fdf9328d9c027b128d821479b38cdfd3142424b7bdaf8b842d7d97b3159ba0fa839a2ffdf93108,0x1003020f030028b021f95c38cdfc235141b07fdfa8a8b021d97c3159ba0fa8105,0x2597024a00f1a090020052a3ffdcf938d245fb17a01a8dfb17c1887fdf9348847fdd7b4a7ad3fdfb7b7c7c8bf87922f9f87bb9aa7fdfb1310821dafc7b787c9fc0c250bdfb17d2fa4bfdf95078cc7df942c83df937b8d425fb17a89825fb17b84ac5f937c2538dfb17a018ab7fd9289a037fd91d5,0x3a0007b80483d17d8fc3125fcab89b045f9d0abb9adfc230139adf834123125f8bc9ab125facb988c7,0xa410b1a00b00949093000908051292003042ffdf9bfcfd7f9478c15b9857aca89a017fdb4232cbffd9b125f9ca8bb9adfb142041584d2fb9b8dc8537922c9,0x128109c00020038d080290078ffcf957839adf94203409d7fdf8378fa7fc97b5230ffdfc9a899327fd878fd7fc87b40d1cb7fd84abfdb7c27b05c0d3f9ab9adf8341220b,0x3100090a030070804102ffdfb9d34a7fdf8bcabb7c5ffa7b7cffc0fbc98b7fdc7a39adfb14202015fd2b89b9adf834122015f8bd1ab8dd3497a018a,0x7b001803125fd2b89b8d5f9482339adfc23013045f9c8abb125fad398a02979d8fbb9adf834123125f8bd1a8c8,0x1290802021210d0a428c092d40fc81fdfb5293ffdf8240c9ffd87b534a7fdbf8a015f8bd1ab9adfb142039adfc23012015fd2b89a08,0x203978300158207b8043caffd87b1950ffda784b7c22fdbfb121baffd8b9a9327fd8185,0x2d0f000c00630010000401e00f00e534c7fdf8bf8fb79ca7c39a9327fd841052bffd8b9aa017fdb289dfb1420424b7bdaf8b8dc2357c8289df8341248547fdf8bb121baffd8c234abffd8d2b87fdfc138dc8437d228e,0x40280a012421292032c010100139aa435ff928d931d7a0490fdd7b8242339affdcc0c837d9fd40cfd879d3518142ffd8b121baffd8cadb8437d24adc2357b824a,0x2100b00900138b27fdffcc9b0c7d87a787fc57fc8c1783afdd1d187dafc17b85412ffdccadb8437d24adc2357b87dab9a5314109,0x168016b80b010f0301a03bc07d787948fc28a1f9587b7bfc237acd3121badff8c087dcfb51c90d27dbf838cfda793538452fd97ca899327fd842339affdcfdb1c8c022a0b,0x2801a000583c0041e020028281c280929201968380907d18fdfc52903c7fdfc9fb00fdfa7878fd7cf9c955f8c203f8fcffb57a4abb7fdfc23845297fdcb15a89c7a3b15a429fb8b8a,0xd12512105a1e002d02051887fdfc9201289ffdfc23affdfb149583c1fd0b15a429fb8b845297fdca89a017fdb495d18478b9c8,0x38081e00212500f048181a0280e1e00083c0007d33c7fdfac98fa4b7df9797fbafd27f97fd7a3f8b121baffd8fbffa7d17cb04c1dfa8ffbfd7c7cf93009c5facfc18b05facff97a79f8fbc18835facffbfd7fc97c797f89f827f97a7f9bf8d343ffdfcab85412ffdcb51,0x4900200820230000b0691950ffda7879d17f8a7853c87fdfc0c129ffdd7839b28df82430439df8acc232ffdfb9cabc7fdfb028a1bdf83140c835f9bd1ca,0x206a06200324affd9fbb24bffd8facbfc22fdb7a8d9ba17b00c4])]),(22,0,[(1024,E1182Graph.startAt 89,[0x202158130283a00b801103004b2bffdfa450907fdf9c50817fdf9c7da1bb1028a04,0x100007a868162861f00619950ffda783b4fda78af9957d8fa079c3])])]
def j11:=work 10 p11 g10
def r11:=carry 10 p11 g10
def p12:Plan:=[(18,0,[(1024,E1182Graph.startAt 90,[0x60000fa000818017e3b01d8a44b5bfc627ac2db4bfa67a8493a79e53929ca7865145,0x18040120203800303038b1c27865b929ca786554487fe5fba8493a79e53040ba79e5985])])]
def j12:=work 11 p12 g11
def r12:=carry 11 p12 g11
set_option maxHeartbeats 8000000 in
lemma truth12:check j12=true:=by decide +kernel
set_option maxHeartbeats 8000000 in
lemma tag12:valid r12=true:=by decide +kernel
set_option maxHeartbeats 8000000 in
lemma snap12:live r12=[]:=by decide +kernel
set_option maxHeartbeats 8000000 in
lemma perm12:included (requests r12) (blocked r12)=true:=by decide +kernel
lemma lastStep {bad:List ℕ} (h:Chain 11 g11 bad)
    (down: ∀ H ∈ deletions r12,H ∈ bad):E1182Root.SparseCase :=
  finish (discard (move p12 (by decide) h truth12 tag12 snap12 down (included_sound perm12)))
end SparseBits.Chunk
namespace SparseBits.Chunk
lemma wellFormed (n:ℕ) (gs:List ℕ) (s:Stream):valid (tickets (batch n gs s))=true:=by
  induction gs generalizing s with
  | nil=>rfl
  | cons G gs ih =>
    simp only [valid,tickets,batch,List.map_cons,List.all_cons,Bool.and_eq_true]
    refine ⟨?_,ih _⟩
    unfold defer; simp only [lit_eq]; split_ifs <;> rfl
lemma wr (n:ℕ) (xs:Restart) (gs:List ℕ):valid (tickets (reboot n xs gs))=true:=by
  induction xs generalizing gs with
  | nil=>exact wellFormed _ _ _
  | cons p ps ih =>
    rcases p with ⟨k,s⟩
    rw [reboot,tickets,List.map_append,valid,List.all_append,Bool.and_eq_true]
    exact ⟨wellFormed _ _ _,ih _⟩
lemma validParts (n:ℕ) (ps:Plan) (gs:List ℕ) (d:ℕ) :
    valid (tickets (parts n ps gs d).flatten)=true:=by
  induction ps generalizing gs d with
  | nil =>
    rw [parts,List.flatten_cons,List.flatten_nil,List.append_nil]
    exact wellFormed _ _ _
  | cons p ps ih =>
    rcases p with ⟨p,k,s⟩
    rw [parts,List.flatten_cons,tickets,List.map_append,valid,List.all_append,Bool.and_eq_true]
    exact ⟨wr _ _ _,ih _ _⟩
end SparseBits.Chunk
namespace SparseBits.Chunk
lemma grouped (xs:List Jobs) (cap:ℕ) (sz:xs.length ≤ cap)
    (h: ∀ i < cap,check (xs.getD i [])=true):check xs.flatten=true:=by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨ys,mem,m⟩:=List.mem_flatten.mp hx
  obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp mem
  have good:=h i (hi.trans_le sz)
  rw [List.getD,List.getElem?_eq_getElem hi,eq] at good
  exact List.all_eq_true.mp good x m
end SparseBits.Chunk
namespace SparseBits.Chunk
def bands:List ℕ → Jobs → List Jobs
  | [],xs=>[xs]
  | w::ws,xs=>xs.take w :: bands ws (xs.drop w)
lemma bandSpec (ws:List ℕ) (xs:Jobs) :
    (bands ws xs).flatten=xs ∧ (bands ws xs).length=ws.length + 1:=by
  induction ws generalizing xs with
  | nil=>simp [bands]
  | cons w ws ih =>
    obtain ⟨a,b⟩:=ih (xs.drop w)
    simp [bands,a,b]
lemma partsDone (ws:List ℕ) (k:ℕ) (size:ws.length < k) {xs:Jobs}
    (h: ∀ i < k,check ((bands ws xs).getD i [])=true):check xs=true:=by
  obtain ⟨a,b⟩:=bandSpec ws xs
  rw [← a]
  exact grouped _ k (b.le.trans size) h
def blocks10:=parts 9 p10 g9 0
lemma bound10:blocks10.length ≤ 8:=by decide +kernel
def blocks11:=parts 10 p11 g10 0
lemma bound11:blocks11.length ≤ 19:=by decide +kernel
end SparseBits.Chunk
namespace SparseBits.Chunk
lemma splitLive (k:ℕ) {xs:List Jobs} {gs:List ℕ}
    (a:live (tickets (xs.headD []))=gs.take k)
    (b:live (tickets xs.tail.flatten)=gs.drop k):live (tickets xs.flatten)=gs:=by
  have e:xs.flatten=xs.headD [] ++ xs.tail.flatten:=by cases xs <;> rfl
  rw [e,tickets,List.map_append,live,List.filterMap_append]
  change live (tickets (xs.headD [])) ++ live (tickets xs.tail.flatten)=gs
  rw [a,b,List.take_append_drop]
end SparseBits.Chunk
namespace SparseBits.Chunk
set_option maxRecDepth 10000 in
lemma ordered10:live r10=g10:=by
  change live (tickets blocks10.flatten)=g10
  refine splitLive 76 (by decide +kernel) ?_
  refine splitLive 134 (by decide +kernel) ?_
  refine splitLive 212 (by decide +kernel) ?_
  refine splitLive 206 (by decide +kernel) ?_
  refine splitLive 148 (by decide +kernel) ?_
  refine splitLive 138 (by decide +kernel) ?_
  refine splitLive 43 (by decide +kernel) ?_
  decide +kernel
end SparseBits.Chunk
namespace SparseBits.Chunk
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma ordered11:live r11=g11:=by
  change live (tickets blocks11.flatten)=g11
  refine splitLive 0 (by decide +kernel) ?_
  refine splitLive 0 (by decide +kernel) ?_
  refine splitLive 3 (by decide +kernel) ?_
  refine splitLive 0 (by decide +kernel) ?_
  refine splitLive 1 (by decide +kernel) ?_
  refine splitLive 1 (by decide +kernel) ?_
  refine splitLive 1 (by decide +kernel) ?_
  refine splitLive 2 (by decide +kernel) ?_
  refine splitLive 1 (by decide +kernel) ?_
  refine splitLive 0 (by decide +kernel) ?_
  refine splitLive 0 (by decide +kernel) ?_
  refine splitLive 2 (by decide +kernel) ?_
  refine splitLive 1 (by decide +kernel) ?_
  refine splitLive 6 (by decide +kernel) ?_
  refine splitLive 0 (by decide +kernel) ?_
  refine splitLive 0 (by decide +kernel) ?_
  refine splitLive 0 (by decide +kernel) ?_
  refine splitLive 0 (by decide +kernel) ?_
  decide +kernel
end SparseBits.Chunk
namespace SparseBits.Chunk
def link (xs:List Jobs) (prev gs:List ℕ) (ts:List (List ℕ)) (i:ℕ) :=
  let r:=tickets (xs.getD i [])
  bucket 5 (ts.getD i []) (blocked r) && bucket 7 (deletions r) prev &&
    bucket 8 (requests r) (gs ++ (ts.take (i+1)).flatten)
lemma locate {α:Type} {x:α} {xs:List (List α)} {k:ℕ} (le:xs.length ≤ k)
    (h:x ∈ xs.flatten) : ∃ i < k,x ∈ xs.getD i []:=by
  obtain ⟨ys,mem,m⟩:=List.mem_flatten.mp h
  obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp mem
  exact ⟨i,Nat.lt_of_lt_of_le hi le,by rw [List.getD,List.getElem?_eq_getElem hi,e]; exact m⟩
lemma localize {xs:List Jobs} {k x:ℕ} {f:ℕ × Ticket → Option ℕ} (le:xs.length ≤ k)
    (h:x ∈ (tickets xs.flatten).filterMap f) :
    ∃ i < k,x ∈ (tickets (xs.getD i [])).filterMap f:=by
  obtain ⟨y,mem,e⟩:=List.mem_filterMap.mp h
  obtain ⟨j,m,rfl⟩:=List.mem_map.mp mem
  obtain ⟨i,hi,b⟩:=locate le m
  exact ⟨i,hi,List.mem_filterMap.mpr ⟨_,List.mem_map.mpr ⟨j,b,rfl⟩,e⟩⟩
lemma liftBlocked {xs:List Jobs} {x i:ℕ} (h:x ∈ blocked (tickets (xs.getD i []))) :
    x ∈ blocked (tickets xs.flatten):=by
  obtain ⟨y,mem,e⟩:=List.mem_filterMap.mp h
  obtain ⟨j,m,rfl⟩:=List.mem_map.mp mem
  by_cases lt:i < xs.length
  · rw [List.getD,List.getElem?_eq_getElem lt] at m
    have a:j ∈ xs.flatten:=List.mem_flatten.mpr ⟨xs[i],List.getElem_mem lt,m⟩
    exact List.mem_filterMap.mpr ⟨_,List.mem_map.mpr ⟨j,a,rfl⟩,e⟩
  · simp [List.getD,List.getElem?_eq_none (Nat.le_of_not_lt lt)] at m
def Links (xs:List Jobs) (prev gs:List ℕ) (ts:List (List ℕ)) :=
  (∀ H ∈ ts.flatten,H ∈ blocked (tickets xs.flatten)) ∧
  (∀ H ∈ deletions (tickets xs.flatten),H ∈ prev) ∧
  (∀ H ∈ requests (tickets xs.flatten),H ∈ gs ++ blocked (tickets xs.flatten))
lemma link_sound {xs:List Jobs} {prev gs:List ℕ} {ts:List (List ℕ)} {k:ℕ}
    (size:xs.length ≤ k) (bound:ts.length ≤ k)
    (ok: ∀ i < k,link xs prev gs ts i=true):Links xs prev gs ts:=by
  simp only [link,Bool.and_eq_true] at ok
  have sub (H) (h:H ∈ ts.flatten):H ∈ blocked (tickets xs.flatten):=by
    obtain ⟨i,hi,m⟩:=locate bound h
    exact liftBlocked (bucket_sound 5 (ok i hi).1.1 H m)
  refine ⟨sub,?_,?_⟩
  · intro H h
    unfold deletions at h
    obtain ⟨i,hi,m⟩:=localize size h
    exact bucket_sound 7 (ok i hi).1.2 H m
  · intro H h
    unfold requests at h
    obtain ⟨i,hi,m⟩:=localize size h
    apply List.mem_append.mpr
    apply (List.mem_append.mp (bucket_sound 8 (ok i hi).2 H m)).imp_right
    intro h'
    obtain ⟨ys,mem,hit⟩:=List.mem_flatten.mp h'
    exact sub H (List.mem_flatten.mpr ⟨ys,List.mem_of_mem_take mem,hit⟩)
end SparseBits.Chunk
namespace SparseBits.Chunk
def makeHint (n g m:ℕ) :=
  g ||| (((0x4008010020040080100200400801 * m) &&& 0x1001001001001001001001001001001) <<< n) ||| (m <<< (12*n))
def unpackHints (n:ℕ):List ℕ → ℕ → List ℕ
  | [],_=>[]
  | g::gs,x =>
    let k:=x % 64
    (fields x 6 n k).map (makeHint n g) ++ unpackHints n gs (x >>> (6+n*k))
def ts9:List (List ℕ):=[unpackHints 8 ((g8.drop 1).take 21) 0x68100381581608058161407103811e1a180c01d1c08000000a813c2a0e0c1074702342c1d1c150f0e0d207470543c341c6783c2c2a260f0d0b20f0b0987874703c38349,
  unpackHints 8 ((g8.drop 72).take 2) 0x1a0468602,
  []]
def ts10:List (List ℕ):=[unpackHints 9 ((g9.drop 0).take 34) 0x3c0ae1327836170783a170783a53a1326c34130782e160a83c1d0e06c1e0e3db0b83c1b0b83c1d0783a1b2ac8c8361a0c85c260e05c2c0f074380f3ac926742e0d0642e1609838160a84c1c0d8681e0e4a4d2491224742e160a84c240f074381b0d064300f07034180b59e0d85c264f03c1d0d85c4a64a84c1e0e87034190b8582a13074381a0ba074360f06c2e0e85c1e40f03a0f0ce84d1e0d83a0f189a3c170741e29d0d85c268f06c2e0f0741e51e0b855268f0741e0e85c1e53c164641e0e06c34160983a1c0c83c1c0d3d643c170741e2a4cd83c1d0d85c1d0b83c9b24b164b03a19078361a0c85c2c130742e15078340e985c12e0f01e1ba170783a1b078170790f05c0c84c1d0b83c1a43a054260e86c1e0d0590d85c1e0d85c1e0e81e43a17078361a0b04d261247438170b0541e0d83c1c0d05a8d83c1d0d85c2c8f06c2e0b83cb74360f06c2e1649a3c1d0b83c1d079ae85c1b0d0641e0e8702e160a84c1d0e03c1a0b45d06c1e0e85c1d0d83c874361706832164b04c1c0b054260e870361a0783922e1549a3c170783a170792e855268b24d078c6c2e1649a4c248b858260f074381b0d0641e0e0682d3,
  unpackHints 9 ((g9.drop 33).take 28) 0x1e046c0a892636190782e071d261d0b81c4782c87836170786780f06c2e1344b2510d8642e1303c0e4a4cf03c1d0d83c171ed0b2511d07434190a84c1e0e870361a0b8581e8da1e0933a190a8381a0a84c1e0d05c2c0f3d64a249a49223a170a84c220d03c1c0d0581d01b0d05c260b8af01b0743591b0c85c2a0d868320e8702a5cc9646c2e15078361a0c858260e858d1b0c85c26110783a38f074321507452e130783a170786742e0d8642e130783a1c0b8582a0f074381b42c864260f03c1d0e0e54260f074381b0d03c1c24780a64783a0cb83c1d0d85c2e4626891e0e8642e160a83c1d0b03c1c71e0d8682e0f05c2c0e83c90e86c1e0d058a993c1b0b83c1d0b87,
  unpackHints 9 ((g9.drop 61).take 33) 0x360f0706e805b0782c0f043c0e021e0e8701b60f0591e0e83c1d0d903a170783423c1b0780c3c08e85c1e0e88742e0f02e20e85c2a13078360f1f442e1307841d074361970781e0e85c51b074278170781e0e8a741e0d86832170b04c1e0b83cb1e0e83c1d0e06c1e38f06c340f0743830e811b07423c1d0d85c1e0e86c340f134c32170983c1907871b0741e1bc0d03c1d0785d11306c34170b03c0f22d0782e160783a0f070361a0b858c260f06c2c0f07438162005924c3c1d1001d0d82,
  unpackHints 9 ((g9.drop 93).take 33) 0x34160a82c0f070d580d04580f074381b0b8d263c0e86c16143c087810e82f05a0783a23c03a107410d82591e0e86c2e0f074381b0b83cb1e0d8682e0f074381b0b83ca5a0f0682a0f0706a49e0b03c1d0e03838e83410f03a11603810e870320d868501a25909a21e09e03c0f07442c0783a170b03c63c16478360f0742e3da254d15225474381b0d054260e06c34190b8591b4345a0361a05c67807422c1243c1c13a0682c05842c1243c16105c0e09b0782c9604,
  unpackHints 9 ((g9.drop 126).take 59) 0xb83c2160742290f03818e0581a07881d0e041e0458080000781e0783078200000d03810e0381009304f0380f06c34286c321807880000000000001c04000000000682c0e06381906830c8200000000d011c0b03818d03810e011c023804702c0e063804b01e0d8681e2803c1d074360f143c0a981006c2e0d83c4,
  unpackHints 9 ((g9.drop 187).take 90) 0x16022c045a29083409a05210006c01001e0ae010000000e020000000001c04000701a0800070080000000000000000000000007011607020000001c0d0581c107008e010001a020000000000001c0400e02007836105c1e107810f020001c04681a0832080000000014838107010e0238043a085c1,
  unpackHints 9 ((g9.drop 281).take 53) 0x2c0400001c0200000000000000e010000000000000000000000000000001c02000000000000000000000003c1a10e01]
def ts11:List (List ℕ):=[unpackHints 10 ((g10.drop 0).take 49) 0xd81e03c31e0741704d0f02e0781d03c90f02e0781d03c51e0741b05c1343a0d81e0740f28781d05c1343c0e81e0740f24781d06c1704d0f03a0781d03ca0f03a07831e0741b05c164551343c0e8360781d03cd1e0741b05c164551343c0e8360b81e0741738f01d06c1703c0d82e1cf02c83c0d81d03c61e06c1343c0d81e07471e0741b0360781718b21e0741b0591543c0e8360781d05cc3c0b21e06c0f03a0d82e203c0b81d0cf0164550b81e03c62c8930d82e0741703c72c8930e8360b81d05c0f20f02c8740f0360b865912c2c8740f83c0d82e07417296c5912c2c83e0d8320b82607c1d05c1503c0d01d01b03c0e83607853c0d82e0550d81e0741703c9454b80f03a0d82e0740f201d06c0f0d983a03a0781d06c0f1d983c0e8164551343a0d81e0741b05c0f34b81b03c0e81d03c61e0741b03c0b81e06c70b81e0741b05c0f18781d06c1643c0d82e0780f24e82e06c0f02e0741b03c83c0e82e0741b03c0d82e0741b05cb3c0e8360b81e0741b0591544d0f01d306c1342e0740f146c1644d0e82e0781d06c0f24e81640f0d6405643c0d82e0741b05c1d64498e81b04d0e80f1d641d06c164551343a0d81d06ca591263a06c1343a0b870b81e0741703c50b81e0741703c51b05c1342e0781d03c71644d0e81e0741b03c71d013609a1d06c1643a0d81e06c9,
  unpackHints 10 ((g10.drop 48).take 52) 0x3c0781d0cd82e01e0cf03a0d82e0781d063a0d82e0781b01d19640e82e0781d06c0f1ce8360b81e06c1703c1cb81b0641604c0e8380b80f25643c0e8360b81e0741b05c0f01d2cd82e070190581504c0e8380d02c0701b35643a0d82e0781b05c1c6c0f03a0d81e05c6360781d06c1703619d03a0b81e0741b05c0f0884c741b05c1603c0e8380781d06c1730741b05c0f03a0b860e81e08990e8360781d05c62643c0e82e0781d18990f03a0d81e074644c3a0b81e0740f18e82e0991e06c1703c0781d259144c890f83c0e82e07c1e0741b0681903c0b3c991d0360781b14d8264741b05c0f03a0d82e24e8360781b05c0f01e1cd82e0991d06c1703c0748170360b81e10e82e06c0b81e03c63a0b81b02e0780f18e82e0991b05c0b81e03c83a00f09263a0781704c9b22591260f83a0b82c0a82607c1e0741c03c0e40f0360991e0741706360991d06c0d81b19263a0d82646c0b86498e8360781b05c0f02e23264983e0e82e07c1e0740f241704e8360991e0740f0360b883c0e8360991e0741b03c0d82e28e81e0741b05c0f0360b883a0d82e0781d06c1703c20e8360b81d06c1703a1c741b05c0f042643c0e82e07453a0781b03c0b851d06c1703c0e81d18d81d06c1703c0d861d06c1703c0e8360b872c8360780f10f01d02,
  unpackHints 10 ((g10.drop 100).take 41) 0xf02c8931d06c0d863c0b224c741703c0d81d20f02c8931d05c0f0361cb224c741b05c0f0361cf02c8781d06c1703c0e882c83609b03c0b224c741903e0f0360d02e07c1e05c153d702c8360d7024c781d05c0d81d1ca2248740d8340c81705485c0931d05c0d81d197024c740f03614b224c7c1e0741c05c1603e0f03a0e03607c1e0741b064174d702c8931d03c0d82e1d702c8931e0741b05c0f03a0d82e2cd02c8b01d070146c0d822c85c0f03611a24c8360e156c9923c0b224c3e0d8340b82c0981f0781d05c1645a23c0b20da25c1323c0931e0740f0362532288740d8340c82607017058a689704c8f024c740d87689703c0931d05c0b871e0741703a0d853c0b224c740d850f83c0d8340c82e09872e0741703c0e836183c0e82e0781d06c0f1cb81d05c0f03a0d81d1f12c45130f03a0d81e0741b05ca1d06c1703c0d82e0787360b81e0741b05c0e8360b81e285c0f03a0b81e15191d05c0f03a0d81e1c1d06c0f0ce8360b81b05c0f061b05c0b81e0741b183c0781d0d640f01e0744,
  unpackHints 10 ((g10.drop 141).take 39) 0x3c0d81e05c43c0b224c741703c0e8360b81e28f02c8781d05c0f03a0d82e24f02c8741703c0d82e1c03c03c0781d05c53c0740f01e0741703c73c06c1703c0740f18f02c8931d06c1703c0d81d05ca1d01703c31d01703c36892a0a19834f02c8930f83a0d82e0a82607c1e05c0f3da24a8b21d046892a3c0b21e0740781721a24a8f02c8781d01e1da25a12a28893248360981f0781b068170580f03906892a2c8781b05c07876892a2c8781b05c0f076892a2c8781b05c0f03a0789288580c82c0a82606c1a21a24a8b21e06c1703c0e836078172da25a12a3c0b21e06c0f03a0d82e2ea2288360c84689684a8f02c8781d06c1703c0e8360b8d2c8930b81f03c5688f02c8931b02e1ba2688f02c8931b03c0b882c893248910f83a0b82a21a23c0b224c6c1703c0b88a88f0340b22c0a224c921b0680b82c0a8d2c893248910f82e0987590740d82e05c51d0540f83c0d8340b81f0781729643c0b21d03614b20d81d0c3604b224c781d03607462c8930d83,
  unpackHints 10 ((g10.drop 179).take 51) 0x3607822c8781d03c0d852c8740f0360781d18f02c8741b05c0f03607882c8781d05c0f0360b81e20b21d0701b05c160380b81e068a2c8741c0641504c0d8340b01c28b21d06c1703616582c8741c05c1603a0e08740b21e0741b05c0f02e201e04930e81e07440d81e07430e8360b81d06c524c740d82e05c52c83a07830e83606c34341e081e050d2c8930784c37054343607c1e0741c05c0f034b2c8930d81e10f02c8360b81d14f02c8931703a0d82e0781d06ca3c0b21d05c0d82e07472c83607830d812c8930d81e074524c1e05c32c8930781710b224c3a0f91c4591464932443607c1e074a2c8931703c0e82e0781720b21703a0d82e0781d05c82c8781703c0e81b1af03c0b21f0741b03e0f036074172c360b8170cb20d82e0c3c0d82e0cb224c360b842c8931703c0d82e18f02c8360c3604f024c360cf024c3c0d82e1493248910f8360c82e1da23c0931d06c1703c0d82e243c0e83605c42c83a0d81e05c52c8930d81e05c53c0b21703,
  unpackHints 10 ((g10.drop 230).take 49) 0xb21d06c1703c0d82e1cb21e0741b05c0f03a0d82e078a0f03a07833c03c0e81e11584643c0e81e1558464b21e03c0e86561192c8781d03c0787561193c0b21e0740f03a0789561192c8781d06c1703c07891e0741701d06c1703c74642e0781d06c1703c7a49190d81e0741b05c0f20b21d06c0f03a0d8171d58464f02c8781d06c1703c0e81e2d192c8781d03c0e82e0781d05ca93158464781d0581303a0781d06c173158464f02c8781d06c1703a0d81e2cb21e0741703c0d81e0741b05ca74158464f02c8741504c0f0360781d05cd741582c8781d06c1703c0e8360b81e31583c0b21e0741b05c0f03a0d82e078c560f02c8781d06c1703c0e8360b81e31582c8781d06c17060d812c8781d0360b81e19a22c8740d81e03c62c8740d82e07853c02e06c0f10b21d06c0d82e07861d04c0d8340c82c05c7962191d05c1603c0e0360c82a06c1730b21d03c0d84688360c83688b21e0741b05c0f03a0d82e28780e81e06c1715682c8741703c07862c8781d06c1703c0781b20b21e06c1703c0781b06885a0b21e0740f0360b81e06c1a28b21303807042c8741b05c0f03a0d81e06c92c8741b0580f0380b81d068993068160541303a0e0360d02e0781d0701b38b21d06c1703c0d81e06c82c86c1603c0e0360c81d06c1a2a542c868190581504c0e8380d8340b01e0741c06d0864b21d0681603c0e8380781d06cb5a0b21e0741b05c0f03a0d82e29682c8741b05c0b86,
  unpackHints 10 ((g10.drop 279).take 61) 0x7416442e0781d06c1719d03c02a45d0644f007453c0781d06c1703c07473c0781d06c1703c0747740f01e0741b05c18740f0360781703c61d06c0d82e05c51d06c1703c0d82e18741c06c0d840e80f08781d06c0f03a0781d06c1724f01e06c1703c0741b1cf01b03a0e02e14f01e0741b05c07461d05c0e03607453c0781d03c0d81e18740f03607443c0741b05c0f03607471d05c0f01d12130f0360781d05c6741b03c0781d06c180688360b836883c0d82e07850f03a0d82e07856885c0f03a0d82e0787688781b05c0f03a0d82e07893c0781d06c1703c0e8360b81e283607426883607436883c0d82e0785688781d03c0e8360b81e21a207821e0741b03a0d852c8360b81703c52c8781d06c1703c0e8360b81e28b21d06c1703c0d82e1cb20b822c8741b05c0f0360b872c8741b05c0f03a0d82e205c07824343c07835310d2c8781d05c0f075310d2c8741b05c0f07434b21e0741b03a07871e0741b02e0740f194c434b21d06c0d81e1cb21d06c1703c0d82e0788530b21e0741b05c0e8360b81e294c2c8741b05c0f0360b81e243603c22c8780e8360740f18b20d81d0cb21d0360740f14b21d05c0d81d14b21703a0d82e0781d05c82c8741b03c0d81718b21d06c1703c0d863c0b21d03c0d81e0747,
  unpackHints 10 ((g10.drop 339).take 57) 0xd82e0590cb81643a0b842e0580e82e10d82e03c0c01e012e07808e82e0780b84360b81643a10d82e0590e83614d82e0591603a0e0360d01e06ca360b81643a0b85360b81e03c0e82e18b80e8380b82c15342e0780f03a14d82e0781643c14d81c0591603c0e8381c1f0781b03c0e14e81e03a0b840f83a0b831e03a081e05c207810781360991e05911910591043c0d82e0781d14781703c0744740741703c07451e03c07430741708741b03c0c6c1703c0b81e06c0f1c2e042e04741b05c0f0360b861e05c0d81d06c51703c0d82e106c1703c0d82e0781b1c741b05c0f03a0d82e07881e03c0781b05c51d03c0781710f01e0741b01d14f01d06c07441d06c0f03834360781d0701703c7644360743170360b831d05c0f03a0d81e06c71d05c0d81e05c51e03c07831e05c0f01e07453c0781d03c0781d19d03c0781d06c07461e0740f01c06c1719d03c0781d06c1706,
  unpackHints 10 ((g10.drop 396).take 48) 0x13205323c024c8d12d0951e054c8f0344781643c19323c0d12d0951e0591c3c0e02925701e07016458124360d01729323c0d10f03615323c0d11e03c15323c0781642e15704c8d01e070164361d323c0d12d0951e02e1cd12d095164580f83a0d8320b82a2c78164580f83c0d8340b882d0950f81f07853c0d12d0951e0591803a02e08e82e03a0b81e14e82e03c0e82e0781d1cb80e83607841641b03c33603c06c0f10490e82e06c1903c0e02c8360b81e03a0d81b18d82e03a0b81b140007804d82e07816440d81e06c3360b81e0590f053a0d82e0781643c183c0d81e06c1714d82e0781643c15d03a0d82e0781603a0b81e06c0f2ce81e0590f043a0b81e0580785740e8360b81e0590f07360b81e0590f03a0d81e20e8360b81e0590f06360b81e0590f01d187804b81e02360b81e0590f053a0580b81b03c5360b81e0590f051603c0e8380d85,
  unpackHints 10 ((g10.drop 444).take 61) 0x701602740780f032d0780f03a10b41e021e0590b832d07808b40b820f01d08b41e03a06c42d0780e83a90b41e03a0c82e06c72d0781643a0d853c0b41e0590e851e03c08f02d0780cb41e022d02e08590402541708b4254780d817141d04b40781d0cd12d0951e03c078171c3605c23443c0b830f01e08360781d0cf01e0590f01e07462d0781643c0d85344781641d10f0344780f0400f00d823c0b408b41e023c0b41e0590f03618f02d0951e0590f063c0b41e0590f053c0b41e03c0d853c0b41e02e11680d8170cf02d022d0951e035a0f01e0590d81719683c0d11e0590f065a0f0344781643c19683c0780f0360b865a0d01e0701a059144490d83428781643c0c1d04b41e01d0cb4254780cf03447816443c0d12d0951e05918d11e03c0cf0344b41e041e01e08590404c81,
  unpackHints 10 ((g10.drop 505).take 60) 0x5c17405908781643a07441e0590f0307411e0590f03a0b81e0741b201d04f02d05907443c0b41641d10360b81e06c1714b40f0360b81e05c0f1cb41e03c0d82e15a42d0781641d14590b81d0c590e81d0cb40f021e03c07830f0340b832d0780e8360785498380d8340b81e05c72d0780f03a0d81e18590f03a0744690b41e03610b41e03a0d841e03a09491e0590d491e0590f04524591601d03c55247816431643c0e82e10780f020e838080003a04b41e03a0cb41e03a0cf02d0590b843c0b41643a0e02e06c1a03c94a8b41e0590f03a0d871603c0e0320781d0687164580e0360d01e0741c20b41e0590e82e152a2d0780e8360b860f01d08b41e01d0da42d03c0da42d0781643c14f02d02e0d2c2d0781643c14590e8380d83415a42d0780f042d03a0e02e0b0500b41e022d07808b41e0590cb41e0590cb41e0590e842d0781643,
  unpackHints 10 ((g10.drop 565).take 54) 0x29815a13829878107816421641f06c0f038529878164300a61e0590e82e15684e0780f045e1681e0680b82a19381e03a0d82e14780f03a0d81d05c61e03a09263445906c1703c071c781643a0c781643a0b841e03a0d831e01c89260e831643a08780b821e01e0800d81e083c0e8360b81e14b40f03a0d82e0781d1cb40f03a0d84074107411e05907431e0590f01d11070b81d03c41e0590f03a10781643c0e83607461e0590f03a0d82e18781643c0e8360b81e1c781643c0e8360b81e1c781643c0e8360b81b1c7807423c0b405c0f10781643a07841e0590f03a0b852d0781643c0e836187807423c05907433c0780f033c0781643c10781643c0c781643a0744a90590781d06c17185907421e0590f03a07851e0590f03a0d81e187804780e82,
  unpackHints 10 ((g10.drop 621).take 59) 0x930f021e00f0985074170c7803c25600f0878074170540f16151e03c0e83416190e8380d840e82e03c33c07806c31e0360b833c01d05c0f038544c780f0360781d05c744c780f0360781719192d0780f03a0d81e06c1725d01e01e0741b14b41e01d0c780d8340b81e05c684c780f0360c8171a192d03c0e8380d861e0360c830f03a0e02e10780d81d05c4740780e81e06c0f19d03a0780c780e82e03c40059045907821e03a0b81e05c50f01d03c301a406c0f0c781643605c41e05908780e826881b08081c3a0b81e06c5688780e81b11a20d82e0c7804000029812988706c3298870d82e10781641d0ca61e0590ca621c781643a0b8600a605704d0a61e044d07816431e014d07816434d0a621c781643c19704d078164580b82c0a88,
  unpackHints 10 ((g10.drop 679).take 52) 0x548f0089504952502548b41e05a12851683c0744548781605211521e02c0e4a44d031e05a1283c07c1e0741b0681739b03c0b425478143c0781b0d520f01e06c40781d083c0781d0700f1652360b81e05a1603c1c0015244c3c0781b1401681644b82645a11521e05a0f04003c04e82e03c0784c903c0781b103c0781d03c0e16912e099260581484a1c5a074294a135085a1484a07c1d06c0f2ce81e05a0f04a481d03c31e074170580f051b05c1603c06c17183c049304740f020003c01e06c31d01e06c306c1c296824c1d06c1718f01d06c0c3c0e0200f024c6c0c930401b011701d086c05b03c02,
  unpackHints 10 ((g10.drop 731).take 61) 0xf062c3c0216812545a085a04951e05a0f01e147816821e05a0f0364412d010191548b4254781686001704f006c22d010078168200f01e03c0f421e0200f00742005a0f022d09508f02d09507445a05a0f02c10b4254781684244100f02d0780c01e03c08780f020000f012d01000160520f01d05c55a07814833c07808781683c0cb41e03c0d4a1e05a0f0401680568528f00cf02540f0d4a42cf02d07814f02d0951e045a10b3c0b4254780f07074107414b0b40781d112c3c0b40d2c1e05a07444b0781683c12525a0781684,
  unpackHints 10 ((g10.drop 791).take 68) 0x3c10f01e06c369017080008704021c121c5a0f031683c083c04781682008704871e0200021c100870478048716821e0121c100000021c3c081e03c23c017094a1e01b0641703c60f01024a045a040001d05c21e01d09131681e07417141e074170c016813c0b414830f01d03c3005a16022d07808b4045a045a1603c0e522d05a16041e05a1603c10007412d0950f032d0950f0305c100b42543c0cb42543c0cb42543c07840f010095049504f01e03c05c4,
  unpackHints 10 ((g10.drop 863).take 73) 0x78100000f004f01e02d0c000d204f00400000000078041e040168580802d01684b4081e04f01e02684a50f033c010005a014a4b409683c0b40d291e03c0cf01e05a0c690401e0100781a45a0c7812c2005a04000000961e023c0d208f00400006c0b409b03c0b425846c1703c0b42587819703c0d20d703c0d20f046c1703c0b41a43c18000d230c238410f010001e0112c11a45a08780782003c043c04b814c2,
  unpackHints 10 ((g10.drop 935).take 20) 0x3c03c0803c078080f040000000000000000078103c10780f080c141]
end SparseBits.Chunk
namespace SparseBits.Chunk
set_option maxRecDepth 10000 in
lemma subset9:bucket 6 ts9.flatten (blocked r9)=true:=by decide +kernel
set_option maxRecDepth 10000 in
lemma down12:bucket 7 (deletions r12) ts11.flatten=true:=by decide +kernel
end SparseBits.Chunk
namespace SparseBits.Chunk
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma linked10:Links blocks10 ts9.flatten g10 ts10:=by
  refine link_sound (k:=8) (by decide +kernel) (by decide +kernel) ?_
  intro i hi; interval_cases i <;> decide +kernel
end SparseBits.Chunk
namespace SparseBits.Chunk
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma linked11:Links blocks11 ts10.flatten g11 ts11:=by
  refine link_sound (k:=19) (by decide +kernel) (by decide +kernel) ?_
  intro i hi; interval_cases i <;> decide +kernel
end SparseBits.Chunk
namespace SparseBits.Chunk
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma twoRemaining (a:check blocks10.flatten=true) (f:check blocks11.flatten=true):OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R2.H1:=by
  apply E1182Root.conditional_H1
  have x:=move p10 (by decide) chain9 a (validParts 9 p10 g9 0) ordered10
    (fun H h=>bucket_sound 6 subset9 H (linked10.2.1 H h)) linked10.2.2
  have y:=move p11 (by decide) x f (validParts 10 p11 g10 0) ordered11
    (fun H h=>linked10.1 H (linked11.2.1 H h)) linked11.2.2
  exact lastStep y (fun H h=>linked11.1 H (bucket_sound 7 down12 H h))
end SparseBits.Chunk
namespace SparseBits.Chunk
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma all10:check blocks10.flatten=true:=by
  apply grouped _ 8 bound10
  intro u hu
  interval_cases u
  · apply partsDone [244,347,108,158,129] 6 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [278,288,180,97] 5 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [177,126,125,66,101,150] 7 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [310,117,98,58,23,43,185,171] 9 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [187,74,265,198,224] 6 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [166,126,235,60,229,165] 7 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [439] 2 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [] 1 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma all11:check blocks11.flatten=true:=by
  apply grouped _ 19 bound11
  intro u hu
  interval_cases u
  · apply partsDone [443,421] 3 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [512,410] 3 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [446,512] 3 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [512,268] 3 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [451,383] 3 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [132,225,237,23,55,74,123,48,74] 10 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [206,149,182,36,378] 6 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [268,199,381] 4 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [170,129,298,242] 5 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [114,127,167,178,148,121] 7 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [161,92,92,109,215,176,174] 8 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [130,88,130,125,368] 6 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [229,376,119,61,225] 6 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [412,95,127,102,62,98,64] 8 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [64,89,226,193,64,173,64,50,56] 10 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [89,74,66,81,102,33,94,54] 9 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [158,122,189,38,84,38,136,112] 9 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [] 1 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
  · apply partsDone [] 1 (by decide)
    intro i hi; interval_cases i <;> decide +kernel
end SparseBits.Chunk

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R2.H1 :=
  SparseBits.Chunk.twoRemaining SparseBits.Chunk.all10 SparseBits.Chunk.all11
