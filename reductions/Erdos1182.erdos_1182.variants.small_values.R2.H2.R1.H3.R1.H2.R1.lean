import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1
import Mathlib
-- Credit: @kumagi
/-! Independent-set and two-exterior-vertex pruning for the second mask.
The parent reduction is by @kumagi, building on @CharlesDardaman. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H2_R1
open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1


theorem independent_ten (G : SimpleGraph (Fin 11))
    (hg : (univ.filter (G.Adj 2)).card = 5) (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 21)) (hS : S.card=10) (hI : C.IsIndepSet (S : Set (Fin 21))) :
    G ⊑ Cᶜ := by
  classical
  let T := (univ : Finset (Fin 21)) \ S
  have hTc : T.card=11 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hS]
  by_cases hTI : C.IsIndepSet (T : Set (Fin 21))
  · exact independent_copy G C T hTI (by simp [hTc])
  · rw [SimpleGraph.isIndepSet_iff,Set.Pairwise] at hTI
    push Not at hTI
    obtain ⟨x,hx,y,hy,_,hxy⟩:=hTI
    have hxS : x∉S := (mem_sdiff.mp hx).2
    have hyS : y∉S := (mem_sdiff.mp hy).2
    have hno : Disjoint (S.filter (C.Adj x)) (S.filter (C.Adj y)) := by
      apply Finset.disjoint_left.mpr
      intro z hzx hzy
      have hzx' := (mem_filter.mp hzx).2
      have hzy' := (mem_filter.mp hzy).2
      exact (C.isIndepSet_neighborSet_of_triangleFree ht z) hzx'.symm hzy'.symm hxy.ne hxy
    have hb : (S.filter (C.Adj x)).card+(S.filter (C.Adj y)).card≤10 := by
      rw [←card_union_of_disjoint hno,←hS]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    by_cases h : (S.filter (C.Adj x)).card≤5
    · apply independent_plus_one G C 2 S x hS hxS hI
      omega
    · apply independent_plus_one G C 2 S y hS hyS hI
      omega

set_option maxHeartbeats 1200000 in
theorem independent_nine_shared (G : SimpleGraph (Fin 11))
    (ga : ∀ i ∈ ({0,3,5,6} : Finset (Fin 11)), ¬G.Adj 2 i ∧ ¬G.Adj 4 i)
    (C : SimpleGraph (Fin 21))
    (S : Finset (Fin 21)) (x y : Fin 21) (hS : S.card=9)
    (hI : C.IsIndepSet (S : Set (Fin 21))) (hx : x∉S) (hy : y∉S)
    (hxy : x≠y) (hN : ¬C.Adj x y)
    (hU : (S.filter (fun z=>C.Adj x z ∨ C.Adj y z)).card≤4) :
    G ⊑ Cᶜ := by
  classical
  let A : Finset (Fin 11) := {0,3,5,6}
  let B : Finset (Fin 11) := {1,7,8,9,10}
  let F := S.filter (fun z=>C.Adj x z ∨ C.Adj y z)
  have hFS : F ⊆ S := filter_subset _ _
  have hF : F.card≤4 := hU
  have hd : 4-F.card ≤ (S \ F).card := by
    rw [card_sdiff_of_subset hFS,hS]
    omega
  obtain ⟨T,hT,htc⟩ := exists_subset_card_eq hd
  let U := F ∪ T
  have hFT : Disjoint F T := by
    refine disjoint_left.mpr ?_
    intro z hz hzt
    exact (mem_sdiff.mp (hT hzt)).2 hz
  have hUc : U.card=4 := by
    rw [card_union_of_disjoint hFT,htc]
    omega
  have hUS : U ⊆ S := union_subset hFS (hT.trans sdiff_subset)
  let V := S \ U
  have hVc : V.card=5 := by rw [card_sdiff_of_subset hUS,hS,hUc]
  have hAc : A.card=4 := by decide
  have hBc : B.card=5 := by decide
  let ea : A ≃ U := Finset.equivOfCardEq (hAc.trans hUc.symm)
  let eb : B ≃ V := Finset.equivOfCardEq (hBc.trans hVc.symm)
  have partition (i : Fin 11) (i2 : i≠2) (i4 : i≠4) (inA : i∉A) : i∈B := by
    fin_cases i <;> simp_all [A,B]
  let f (i : Fin 11) : Fin 21 :=
    if i2 : i=2 then x else if i4 : i=4 then y else
      if ia : i∈A then (ea ⟨i,ia⟩).val else (eb ⟨i,partition i i2 i4 ia⟩).val
  have f2 : f 2=x := by simp [f]
  have f4 : f 4=y := by simp [f]
  have fA (i : Fin 11) (hi : i∈A) : f i=(ea ⟨i,hi⟩).val := by
    have h2 : i≠2 := by intro h; subst i; simpa [A] using hi
    have h4 : i≠4 := by intro h; subst i; simpa [A] using hi
    simp [f,h2,h4,hi]
  have fB (i : Fin 11) (hi : i∈B) : f i=(eb ⟨i,hi⟩).val := by
    have h2 : i≠2 := by intro h; subst i; simpa [B] using hi
    have h4 : i≠4 := by intro h; subst i; simpa [B] using hi
    have ha : i∉A := by fin_cases i <;> simp_all [A,B]
    simp [f,h2,h4,ha]
  have fmA (i : Fin 11) (hi : i∈A) : f i∈U := by rw [fA i hi]; exact (ea _).property
  have fmB (i : Fin 11) (hi : i∈B) : f i∈V := by rw [fB i hi]; exact (eb _).property
  have fS (i : Fin 11) (i2 : i≠2) (i4 : i≠4) : f i∈S := by
    by_cases ha : i∈A
    · exact hUS (fmA i ha)
    · exact (mem_sdiff.mp (fmB i (partition i i2 i4 ha))).1
  have inj : Function.Injective f := by
    intro i j h
    by_cases i2 : i=2
    · subst i
      by_cases j2 : j=2
      · exact j2.symm
      by_cases j4 : j=4
      · subst j; rw [f2,f4] at h; exact (hxy h).elim
      · exact (hx (by simpa [←h,f2] using fS j j2 j4)).elim
    by_cases i4 : i=4
    · subst i
      by_cases j2 : j=2
      · subst j; rw [f4,f2] at h; exact (hxy h.symm).elim
      by_cases j4 : j=4
      · exact j4.symm
      · exact (hy (by simpa [←h,f4] using fS j j2 j4)).elim
    by_cases j2 : j=2
    · subst j; exact (hx (by simpa [h,f2] using fS i i2 i4)).elim
    by_cases j4 : j=4
    · subst j; exact (hy (by simpa [h,f4] using fS i i2 i4)).elim
    by_cases ia : i∈A <;> by_cases ja : j∈A
    · rw [fA i ia,fA j ja] at h
      exact congrArg Subtype.val (ea.injective (Subtype.ext h))
    · have hh := (mem_sdiff.mp (fmB j (partition j j2 j4 ja))).2
      exact (hh (h ▸ fmA i ia)).elim
    · have hh := (mem_sdiff.mp (fmB i (partition i i2 i4 ia))).2
      exact (hh (h.symm ▸ fmA j ja)).elim
    · rw [fB i (partition i i2 i4 ia),fB j (partition j j2 j4 ja)] at h
      exact congrArg Subtype.val (eb.injective (Subtype.ext h))
  have hsafe (i : Fin 11) (hi : i∈B) : ¬C.Adj x (f i) ∧ ¬C.Adj y (f i) := by
    have hv := mem_sdiff.mp (fmB i hi)
    have hnf : f i∉F := fun hf => hv.2 (mem_union_left _ hf)
    simp [F,hv.1] at hnf
    exact hnf
  have edge (i j : Fin 11) (h : G.Adj i j) : ¬ C.Adj (f i) (f j) := by
    by_cases i2 : i=2
    · subst i
      by_cases j2 : j=2
      · subst j; exact (h.ne rfl).elim
      by_cases j4 : j=4
      · subst j; simpa [f2,f4] using hN
      by_cases ja : j∈A
      · exact ((ga j ja).1 h).elim
      · simpa [f2] using (hsafe j (partition j j2 j4 ja)).1
    by_cases i4 : i=4
    · subst i
      by_cases j2 : j=2
      · subst j; simpa [f2,f4,C.adj_comm] using hN
      by_cases j4 : j=4
      · subst j; exact (h.ne rfl).elim
      by_cases ja : j∈A
      · exact ((ga j ja).2 h).elim
      · simpa [f4] using (hsafe j (partition j j2 j4 ja)).2
    by_cases j2 : j=2
    · subst j
      by_cases ia : i∈A
      · exact ((ga i ia).1 h.symm).elim
      · simpa [f2,C.adj_comm] using (hsafe i (partition i i2 i4 ia)).1
    by_cases j4 : j=4
    · subst j
      by_cases ia : i∈A
      · exact ((ga i ia).2 h.symm).elim
      · simpa [f4,C.adj_comm] using (hsafe i (partition i i2 i4 ia)).2
    exact hI (fS i i2 i4) (fS j j2 j4) (fun he=>h.ne (inj he))
  exact ⟨⟨⟨f,fun h => (compl_adj C _ _).mpr ⟨fun he=>h.ne (inj he),edge _ _ h⟩⟩,inj⟩⟩


/-- Hosts whose independent sets have at most eight vertices. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤8) →
    let G : SimpleGraph (Fin 11) :=
      { Adj := fun i j => i ≠ j ∧ (9444734656926049394710 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

/-- Remaining hosts with independence number exactly nine and large shared attachments. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9) →
    (∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∀ (S : Finset (Fin 21)) (x y : Fin 21), S.card=9 →
        C.IsIndepSet (S : Set (Fin 21)) → x∉S → y∉S → x≠y → ¬C.Adj x y →
        5≤(S.filter (fun z=>C.Adj x z ∨ C.Adj y z)).card) →
    let G : SimpleGraph (Fin 11) :=
      { Adj := fun i j => i ≠ j ∧ (9444734656926049394710 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

theorem main : H1 → H2 →
  OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1.H2 := by
  classical
  intro h1 h2 C ht hd
  let G : SimpleGraph (Fin 11) :=
      { Adj := fun i j => i ≠ j ∧ (9444734656926049394710 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
        loopless := ⟨by simp⟩ }
  change G ⊑ Cᶜ
  have hg : (univ.filter (G.Adj 2)).card=5 := by
    have he : (univ.filter (G.Adj 2)) = ({4,7,8,9,10} : Finset (Fin 11)) := by
      ext i
      rw [mem_filter]
      change (i ∈ (univ : Finset (Fin 11)) ∧ (2 : Fin 11) ≠ i ∧
        (9444734656926049394710 : ℕ).testBit ((min (2:Fin 11) i).val*11+(max (2:Fin 11) i).val)=false) ↔ i∈({4, 7, 8, 9, 10} : Finset (Fin 11))
      simp only [mem_univ,true_and,mem_insert,mem_singleton]
      fin_cases i <;> decide
    rw [he]
    decide
  have ga (i : Fin 11) (hi : i∈({0,3,5,6} : Finset (Fin 11))) : ¬G.Adj 2 i ∧ ¬G.Adj 4 i := by
    fin_cases i <;> simp_all [G] <;> decide
  by_cases h : ∃ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) ∧ 10≤S.card
  · obtain ⟨S,hi,hc⟩:=h
    obtain ⟨T,hTS,hTc⟩:=exists_subset_card_eq hc
    apply independent_ten G _ C ht T hTc (hi.mono hTS)
    convert hg using 1 <;> congr 4 <;> apply Subsingleton.elim
  · have h9 : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9 := by
      intro S hi
      by_contra! hC
      exact h ⟨S,hi,by omega⟩
    by_cases he : ∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21))
    · by_cases b : ∃ (S : Finset (Fin 21)) (x y : Fin 21), S.card=9 ∧
          C.IsIndepSet (S : Set (Fin 21)) ∧ x∉S ∧ y∉S ∧ x≠y ∧ ¬C.Adj x y ∧
          (S.filter (fun z=>C.Adj x z ∨ C.Adj y z)).card≤4
      · obtain ⟨S,x,y,hS,hi,hx,hy,hxy,hn,hb⟩:=b
        exact independent_nine_shared G ga C S x y hS hi hx hy hxy hn hb
      · apply h2 C ht hd h9 he
        intro S x y hS hi hx hy hxy hn
        by_contra! bad
        exact b ⟨S,x,y,hS,hi,hx,hy,hxy,hn,by omega⟩
    · apply h1 C ht hd
      intro S hi
      have := h9 S hi
      by_contra! hC
      exact he ⟨S,by omega,hi⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H2_R1
