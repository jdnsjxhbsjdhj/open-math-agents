import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Independently classify the balanced bipartite case. Any nonembedding
maximal triangle-free graph containing nine independent vertices has
another independent nine-set, and maximality makes it complete bipartite.
The two remaining numerical templates have different edge counts. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1

set_option maxHeartbeats 3000000 in
theorem low_vertex (P:SimpleGraph (Fin 18)) (S:Finset (Fin 18))
    (hS:S.card=9) (hI:P.IsIndepSet (S:Set (Fin 18))) (w:Fin 18) (hw:w∉S)
    (hlo:(S.filter (P.Adj w)).card≤4) :
    ∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j) := by
  classical
  obtain ⟨V,hNV,hVS,hV⟩:=exists_subsuperset_card_eq (filter_subset (P.Adj w) S) hlo (by omega)
  let W:=S\V
  have hW:W.card=5:=by rw [show W=S\V from rfl,card_sdiff_of_subset hVS,hS,hV]
  let J:Finset (Fin 10):={1,2,4,5}
  let K:Finset (Fin 10):=univ\insert 0 J
  have hJ:J.card=4:=by decide
  have hK:K.card=5:=by decide
  have h0:(0:Fin 10)∉J:=by decide
  let a:J≃V:=Fintype.equivOfCardEq (by simp [hJ,hV])
  let b:K≃W:=Fintype.equivOfCardEq (by simp [hK,hW])
  let F (i:Fin 10):Fin 18:=if h:i=0 then w else if h':i∈J then (a ⟨i,h'⟩).val
    else (b ⟨i,mem_sdiff.mpr ⟨mem_univ _,by simp [h,h']⟩⟩).val
  have hFS (i:Fin 10) (hi:i≠0):F i∈S:=by
    by_cases hh:i∈J
    · simp only [F,dif_neg hi,dif_pos hh]
      exact hVS (a ⟨i,hh⟩).property
    · simp only [F,dif_neg hi,dif_neg hh]
      exact (mem_sdiff.mp (b _).property).1
  have fi:Function.Injective F:=by
    intro i j hh
    by_cases hi:i=0 <;> by_cases hj:j=0
    · exact hi.trans hj.symm
    · have hmem : F i∈S := hh.symm ▸ hFS j hj
      exact (hw (by simpa [F,hi] using hmem)).elim
    · have hmem : F j∈S := hh ▸ hFS i hi
      exact (hw (by simpa [F,hj] using hmem)).elim
    · by_cases hI:i∈J <;> by_cases hJ':j∈J
      · simp only [F,dif_neg hi,dif_neg hj,dif_pos hI,dif_pos hJ'] at hh
        exact congrArg Subtype.val (a.injective (Subtype.ext hh))
      · simp only [F,dif_neg hi,dif_neg hj,dif_pos hI,dif_neg hJ'] at hh
        exact ((mem_sdiff.mp (b ⟨j,mem_sdiff.mpr ⟨mem_univ _,by simp [hj,hJ']⟩⟩).property).2
          (hh ▸ (a ⟨i,hI⟩).property)).elim
      · simp only [F,dif_neg hi,dif_neg hj,dif_neg hI,dif_pos hJ'] at hh
        exact ((mem_sdiff.mp (b ⟨i,mem_sdiff.mpr ⟨mem_univ _,by simp [hi,hI]⟩⟩).property).2
          (hh.symm ▸ (a ⟨j,hJ'⟩).property)).elim
      · simp only [F,dif_neg hi,dif_neg hj,dif_neg hI,dif_neg hJ'] at hh
        exact congrArg Subtype.val (b.injective (Subtype.ext hh))
  let f:Fin 10 ↪ Fin 18:=⟨F,fi⟩
  refine ⟨f,?_⟩
  intro i j hij hbit
  have hj:j≠0:=by omega
  by_cases hi:i=0
  · subst i
    have hJbit : ∀ j:Fin 10,j∈({1,2,4,5}:Finset (Fin 10))→(72057645653176374:Nat).testBit j.val=true:=by decide
    have hn:j∉J:=by
      intro h
      simp at hbit
      exact Bool.noConfusion (hbit.symm.trans (hJbit j h))
    have hfj:F j∈W:=by
      simp only [F,dif_neg hj,dif_neg hn]
      exact (b _).property
    intro had
    have ha':P.Adj w (F j):=by simpa [f,F] using had
    exact (mem_sdiff.mp hfj).2 (hNV (mem_filter.mpr ⟨(mem_sdiff.mp hfj).1,ha'⟩))
  · exact hI (hFS i hi) (hFS j hj) (fi.ne hij.ne)

set_option maxHeartbeats 3000000 in
theorem complete_bipartite (P:SimpleGraph (Fin 18))
    (hm:Maximal (fun D:SimpleGraph (Fin 18)=>D.CliqueFree 3) P)
    (hn:¬∃ f:Fin 10 ↪ Fin 18,∀ i j,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j))
    (S:Finset (Fin 18)) (hS:S.card=9) (hI:P.IsIndepSet (S:Set (Fin 18))) :
    ∃ e:Fin 18 ≃ Fin 18,∀ i j,P.Adj i j ↔ (e i).val≠(e j).val ∧
      (0x1ff0000ff01fe07f83fc3fc7f9feffff0000000:Nat).testBit (max (e i).val (e j).val*(max (e i).val (e j).val-1)/2+min (e i).val (e j).val)=true := by
  classical
  have hbig (w:Fin 18) (hw:w∉S):5≤(S.filter (P.Adj w)).card:=by
    by_contra! h
    exact hn (low_vertex P S hS hI w hw (by omega))
  let T:Finset (Fin 18):=univ\S
  have hT:T.card=9:=by rw [show T=univ\S from rfl,card_sdiff_of_subset (subset_univ S),hS];decide
  have hTI:P.IsIndepSet (T:Set (Fin 18)):=by
    intro u hu v hv hne had
    have dis:Disjoint (S.filter (P.Adj u)) (S.filter (P.Adj v)):=by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact (P.isIndepSet_neighborSet_of_triangleFree hm.1 z) (mem_filter.mp hz).2.symm (mem_filter.mp hz').2.symm hne had
    have hc:=card_le_card (union_subset (filter_subset (P.Adj u) S) (filter_subset (P.Adj v) S))
    rw [card_union_of_disjoint dis,hS] at hc
    have hu':=hbig u (mem_sdiff.mp hu).2
    have hv':=hbig v (mem_sdiff.mp hv).2
    omega
  let D : SimpleGraph (Fin 18) :=
    { Adj := fun i j => (i ∈ S ∧ j ∉ S) ∨ (j ∈ S ∧ i ∉ S)
      symm := ⟨fun i j h => h.symm⟩
      loopless := ⟨by simp⟩ }
  have hle:P≤D:=by
    intro i j had
    by_cases hi:i∈S <;> by_cases hj:j∈S
    · exact (hI hi hj had.ne had).elim
    · exact Or.inl ⟨hi,hj⟩
    · exact Or.inr ⟨hj,hi⟩
    · exact (hTI (mem_sdiff.mpr ⟨mem_univ _,hi⟩) (mem_sdiff.mpr ⟨mem_univ _,hj⟩) had.ne had).elim
  have htf:D.CliqueFree 3:=by
    intro t ht
    let k:Fin 3≃t:=Fintype.equivOfCardEq (by simp [ht.card_eq])
    have had (i j:Fin 3) (h:i≠j):D.Adj (k i).val (k j).val :=
      ht.isClique (k i).property (k j).property (fun he=>h (k.injective (Subtype.ext he)))
    have h01:=had 0 1 (by decide)
    have h02:=had 0 2 (by decide)
    have h12:=had 1 2 (by decide)
    dsimp [D] at h01 h02 h12
    tauto
  have heq:P=D:=hm.eq_of_le htf hle
  let Q:Finset (Fin 18):=univ.filter (fun i=>i.val<8∨i.val=17)
  have hQ:Q.card=9:=by decide
  have hqc:Qᶜ.card=9:=by rw [card_compl,hQ];decide
  have hsc:Sᶜ.card=9:=by rw [card_compl,hS];decide
  let a:S≃Q:=Fintype.equivOfCardEq (by simp [hS,hQ])
  let b:{i:Fin 18 // i∉S} ≃ {i:Fin 18 // i∉Q}:=Fintype.equivOfCardEq (by
    change Fintype.card {i:Fin 18 // i∉S}=Fintype.card {i:Fin 18 // i∉Q}
    simpa [Fintype.card_subtype_compl,hS,hQ])
  let f (i:Fin 18):Fin 18:=if hi:i∈S then (a ⟨i,hi⟩).val else (b ⟨i,hi⟩).val
  have fmem (i:Fin 18): f i∈Q ↔ i∈S:=by
    by_cases hi:i∈S
    · simp only [f,dif_pos hi,iff_true_intro hi];exact iff_true_intro (a _).property
    · simp only [f,dif_neg hi,iff_false_intro hi];exact iff_false_intro (b _).property
  have fi:Function.Injective f:=by
    intro i j h
    by_cases hi:i∈S <;> by_cases hj:j∈S
    · simp only [f,dif_pos hi,dif_pos hj] at h
      exact congrArg Subtype.val (a.injective (Subtype.ext h))
    · exact (hj ((fmem j).mp (h ▸ (fmem i).mpr hi))).elim
    · exact (hi ((fmem i).mp (h.symm ▸ (fmem j).mpr hj))).elim
    · simp only [f,dif_neg hi,dif_neg hj] at h
      exact congrArg Subtype.val (b.injective (Subtype.ext h))
  let e:Fin 18 ≃ Fin 18:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  refine ⟨e,?_⟩
  have canonical : ∀ i j:Fin 18, ((i.val<8∨i.val=17)∧¬(j.val<8∨j.val=17)∨
       (j.val<8∨j.val=17)∧¬(i.val<8∨i.val=17)) ↔
      i.val≠j.val ∧ (0x1ff0000ff01fe07f83fc3fc7f9feffff0000000:Nat).testBit (max i.val j.val*(max i.val j.val-1)/2+min i.val j.val)=true := by decide
  intro i j
  rw [heq]
  change ((i∈S∧j∉S)∨(j∈S∧i∉S)) ↔ _
  rw [←fmem i,←fmem j]
  simpa [Q,e] using canonical (e i) (e j)

def H1 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤8) →
  Nat.card P.edgeSet ≤ 46 →
  ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ (0x102780187c2148488a90d11556a2002080105a8 : ℕ).testBit (c (e i).val (e j).val)=true

def H2 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  (∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤8) →
  47 ≤ Nat.card P.edgeSet →
  ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ (0xc229c119110c223403fc003412254a2900d080 : ℕ).testBit (c (e i).val (e j).val)=true

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1.H3 := by
  classical
  intro h1 h2 P hm hn
  by_cases h : ∃ S:Finset (Fin 18),S.card=9 ∧ P.IsIndepSet (S:Set (Fin 18))
  · obtain ⟨S,hS,hI⟩:=h
    obtain ⟨e,he⟩:=complete_bipartite P hm hn S hS hI
    exact ⟨0x1ff0000ff01fe07f83fc3fc7f9feffff0000000,by simp,e,he⟩
  · have ha:∀ S:Finset (Fin 18),P.IsIndepSet (S:Set (Fin 18))→S.card≤8:=by
      intro S hI
      by_contra! hc
      obtain ⟨V,hVS,hV⟩:=exists_subset_card_eq (show 9≤S.card by omega)
      exact h ⟨V,hV,hI.mono hVS⟩
    by_cases he:Nat.card P.edgeSet≤46
    · obtain ⟨e,hf⟩:=h1 P hm hn ha he
      exact ⟨0x102780187c2148488a90d11556a2002080105a8,by simp,e,hf⟩
    · obtain ⟨e,hf⟩:=h2 P hm hn ha (by omega)
      exact ⟨0xc229c119110c223403fc003412254a2900d080,by simp,e,hf⟩
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1
