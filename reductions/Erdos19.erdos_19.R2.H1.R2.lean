import OMAReductions.R_Erdos19_erdos_19_R2

namespace OMA.R_Erdos19_erdos_19_R2_H1_R2
open Finset
open scoped Classical

-- Adapt the parent projection to count surviving large traces.
theorem restrictBounded {n : ℕ} (S : Finset (Finset (Fin n))) (W : Finset (Fin n))
    (hs : ∀ a ∈ S, 2 ≤ (a ∩ W).card)
    (hl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a ∩ b ⊆ W)
    (colorable : ∀ T : Finset (Finset (Fin W.card)),
      (∀ A ∈ T, 2 ≤ A.card) →
      (∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1) →
      (T.filter (fun a => 3 ≤ a.card)).card ≤ (S.filter (fun a => 3 ≤ a.card)).card →
      ∃ c : T → Fin W.card, ∀ A B : T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : S → Fin W.card, ∀ A B : S, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  let f : Fin W.card ↪ Fin n := W.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let trace (a : Finset (Fin n)) := (univ : Finset (Fin W.card)).filter (fun x => f x ∈ a)
  have hmap (a : Finset (Fin n)) : (trace a).map f = a ∩ W := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp hy).2,(W.equivFin.symm y).2⟩
    · intro hx
      obtain ⟨hxa,hxW⟩ := mem_inter.mp hx
      let y := W.equivFin ⟨x,hxW⟩
      have he : f y = x := congrArg Subtype.val (W.equivFin.symm_apply_apply ⟨x,hxW⟩)
      exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,he ▸ hxa⟩,he⟩
  have hcard (a : Finset (Fin n)) : (trace a).card = (a ∩ W).card := by
    rw [← hmap,card_map]
  have linearTrace (a) (ha : a ∈ S) (b) (hb : b ∈ S) (hne : a ≠ b) :
      (trace a ∩ trace b).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have hpoint {i : Fin W.card} (hi : i ∈ trace a ∩ trace b) : f i ∈ a ∩ b :=
      mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hi).1).2,(mem_filter.mp (mem_inter.mp hi).2).2⟩
    exact f.injective (card_le_one.mp (hl a ha b hb hne) _ (hpoint hx) _ (hpoint hy))
  let T := S.image trace
  obtain ⟨c,hc⟩ := colorable T (by
    rintro A hA
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    exact (hcard a).symm ▸ hs a ha) (by
    intro A hA B hB hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    exact linearTrace a ha b hb (fun e => hne (congrArg trace e))) (by
    refine le_trans (card_le_card ?_) (card_image_le (f := trace) (s := S.filter (fun a => 3 ≤ a.card)))
    intro A hA
    obtain ⟨h,h3⟩ := mem_filter.mp hA
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rw [hcard] at h3
    exact mem_image_of_mem trace (mem_filter.mpr ⟨ha,h3.trans (card_le_card inter_subset_left)⟩))
  let g (A : S) : T := ⟨trace A.1, mem_image_of_mem trace A.2⟩
  refine ⟨fun A => c (g A), ?_⟩
  intro A B hne hmeet
  have hAB : A.1 ≠ B.1 := fun e => hne (Subtype.ext e)
  apply hc
  · intro he
    have eqTr : trace A.1 = trace B.1 := congrArg Subtype.val he
    have h1 := linearTrace _ A.2 _ B.2 hAB
    rw [← eqTr,inter_self,hcard] at h1
    have h2 := hs _ A.2
    omega
  · obtain ⟨x,hx⟩ := hmeet
    have hxW := hm _ A.2 _ B.2 hAB hx
    let y := W.equivFin ⟨x,hxW⟩
    have he : f y = x := congrArg Subtype.val (W.equivFin.symm_apply_apply ⟨x,hxW⟩)
    refine ⟨y,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    · exact he ▸ (mem_inter.mp hx).1
    · exact he ▸ (mem_inter.mp hx).2

/-- If smaller orders are colorable, only the outside points and the points
of the distinguished block incident with multiple other large blocks are
needed to color the outside family. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
    (b ∈ L) → (3 ≤ b.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ((univ \ b).card + ((L.filter (fun a => 3 ≤ a.card)).card-1)/2 < b.card) →
    (∀ t < n, ∀ T : Finset (Finset (Fin t)),
      (∀ a ∈ T, 2 ≤ a.card) →
      (∀ a ∈ T, ∀ c ∈ T, a ≠ c → (a ∩ c).card ≤ 1) →
      (T.filter (fun a => 3 ≤ a.card)).card < (L.filter (fun a => 3 ≤ a.card)).card →
      ∃ col : T → Fin t, ∀ A B : T, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) →
    ∃ col : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B

theorem projection : H1 := by
  intro n L b hb hb3 hsize hlin hcov hroom smaller
  classical
  let U := univ \ b
  let S := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let big := (L.filter (fun a => 3 ≤ a.card)).erase b
  let R := b.filter (fun x => 2 ≤ (big.filter (fun a => x ∈ a)).card)
  let W := U ∪ R
  have hbig : big.card + 1 = (L.filter (fun a => 3 ≤ a.card)).card :=
    card_erase_add_one (mem_filter.mpr ⟨hb,hb3⟩)
  have hrB : R ⊆ b := filter_subset ..
  have bound : R.card * 2 ≤ big.card := by
    have count := card_nsmul_le_card_nsmul (s := R) (t := big)
      (fun (x : Fin n) (a : Finset (Fin n)) => x ∈ a) (m := (2:ℕ)) (n := (1:ℕ))
      (fun x hx => (mem_filter.mp hx).2) (by
        intro a ha
        apply (card_le_card (show R.bipartiteBelow (fun (x : Fin n) (c : Finset (Fin n)) => x ∈ c) a ⊆ a ∩ b from
          fun x hx => mem_inter.mpr ⟨(mem_filter.mp hx).2,hrB (mem_filter.mp hx).1⟩)).trans
        exact hlin a (mem_filter.mp (mem_erase.mp ha).2).1 b hb (mem_erase.mp ha).1)
    simpa using count
  have hW : W.card ≤ U.card + R.card := card_union_le ..
  have hfin : W.card < b.card := by
    change U.card + _ < b.card at hroom
    omega
  have hn : W.card < n := lt_of_lt_of_le hfin (by simpa using card_le_univ b)
  have hs (a) (ha : a ∈ S) : (a ≠ b ∧ a ∈ L) ∧ 2 ≤ (a ∩ U).card :=
    ⟨mem_erase.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have toBig (a) (ha : a ∈ S) (x) (hx : x ∈ a) (hxB : x ∈ b) : a ∈ big := by
    have hxU : x ∉ a ∩ U := fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 hxB
    have hsub : insert x (a ∩ U) ⊆ a :=
      insert_subset hx inter_subset_left
    have le := card_le_card hsub
    rw [card_insert_of_notMem hxU] at le
    exact mem_erase.mpr ⟨(hs a ha).1.1,mem_filter.mpr ⟨(hs a ha).1.2,by have := (hs a ha).2; omega⟩⟩
  refine E19NearBlock.color_of_small_outside (k := W.card) L b hb hsize hlin hcov
    ∅ (empty_subset _) (by simp) (by simp) ?_ hfin
  rw [sdiff_empty]
  apply restrictBounded S W
  · intro a ha
    exact (hs a ha).2.trans (card_le_card (show a ∩ U ⊆ a ∩ W from fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_union_left _ (mem_inter.mp hx).2⟩))
  · intro a ha c hc hne
    exact hlin a (hs a ha).1.2 c (hs c hc).1.2 hne
  · intro a ha c hc hne x hx
    obtain ⟨hxa,hxc⟩ := mem_inter.mp hx
    by_cases hxB : x ∈ b
    · apply mem_union_right U
      apply mem_filter.mpr
      refine ⟨hxB,one_lt_card_iff.mpr ⟨a,c,mem_filter.mpr ⟨toBig a ha x hxa hxB,hxa⟩,
        mem_filter.mpr ⟨toBig c hc x hxc hxB,hxc⟩,hne⟩⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hxB⟩)
  · intro T ht lt hcount
    apply smaller _ hn T ht lt
    have sub : S.filter (fun a => 3 ≤ a.card) ⊆ big := by
      intro a ha
      obtain ⟨ha,h3⟩ := mem_filter.mp ha
      exact mem_erase.mpr ⟨(hs a ha).1.1,mem_filter.mpr ⟨(hs a ha).1.2,h3⟩⟩
    exact lt_of_le_of_lt (hcount.trans (card_le_card sub)) (by omega)

/-- Cover uncovered pairs by matchings, reserving one index per large block.
Disjoint blocks may reserve the same index. -/
def H2 : Prop := ∀ (n : ℕ) (D : Finset (Finset (Fin n))) (b : Finset (Fin n)),
    (∀ a ∈ D, 3 ≤ a.card) →
    (∀ a ∈ D, ∀ c ∈ D, a ≠ c → (a ∩ c).card ≤ 1) →
    b ∈ D → (∀ a ∈ D, a.card ≤ b.card) →
    3 ≤ D.card → D.card ≤ 5 → n ≤ 4*D.card + (D.card-1)/2 →
    n-b.card ≤ 2*D.card → b.card ≤ n-b.card+(D.card-1)/2 →
    ∃ (r : D → Fin n) (M : Fin n → Finset (Finset (Fin n))),
      (∀ a c : D, a ≠ c → r a = r c → Disjoint a.val c.val) ∧
      (∀ i, ∀ p ∈ M i, ∀ q ∈ M i, p ≠ q → Disjoint p q) ∧
      (∀ a : D, ∀ p ∈ M (r a), Disjoint a.val p) ∧
      (∀ p : Finset (Fin n), p.card = 2 → (∀ a ∈ D, ¬ p ⊆ a) → ∃ i, p ∈ M i)

theorem bounded (project : H1) (pack : H2) :
    ∀ n, ∀ H : Finset (Finset (Fin n)), (∀ a ∈ H, 2 ≤ a.card) →
    (∀ a ∈ H, ∀ c ∈ H, a ≠ c → (a ∩ c).card ≤ 1) →
    (H.filter (fun a => 3 ≤ a.card)).card ≤ 5 →
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n smaller =>
    intro H hs hl hcount
    obtain ⟨L,hsub,hsize,hlin,hcov,hold⟩ := E19Completion.complete_family H hs hl
    suffices good : ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B by
      obtain ⟨c,hc⟩ := good
      refine ⟨fun A => c ⟨A.1,hsub A.2⟩,fun A B hne hi => hc _ _ ?_ hi⟩
      exact fun e => hne (Subtype.ext (congrArg (fun x : L => x.1) e))
    by_cases hn : n = 0
    · subst n
      have empty (A : L) : False := by
        have := hsize A.1 A.2
        have hcard : A.1.card ≤ 0 := by simpa only [Fintype.card_fin] using card_le_univ A.1
        omega
      exact ⟨fun A => (empty A).elim,fun A => (empty A).elim⟩
    let large := L.filter (fun a => 3 ≤ a.card)
    let k := large.card
    by_cases few : k ≤ 2
    · obtain ⟨e,he⟩ := EFLInterval.relabel_at_most_two L few
      apply E19Transfer.pullback_support_coloring L e
      obtain ⟨ls,ll⟩ := E19Transfer.relabel_support_bounds L e hsize hlin
      exact EFLInterval.color_family (by omega) _ ll ls he
    have hpos : large.Nonempty := card_pos.mp (by change 0 < k; omega)
    obtain ⟨b,hb,hmax⟩ := large.exists_max_image Finset.card hpos
    obtain ⟨hbL,hb3⟩ := mem_filter.mp hb
    have hbn : b.card ≤ n := by simpa using card_le_univ b
    have huEq : (univ \ b).card = n-b.card := by
      rw [card_sdiff_of_subset (subset_univ b),card_univ,Fintype.card_fin]
    by_cases wide : 2*k+1 ≤ n-b.card
    · apply OptMCVC.hypergraph_efl_of_card_large_half L hsize hlin (by change 2 ≤ k; omega)
      intro a ha
      have hle := hmax a ha
      change 2*k+a.card+1 ≤ n
      omega
    have hk : k ≤ 5 := by
      apply le_trans (card_le_card ?_) hcount
      intro a ha
      obtain ⟨ha,h3⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hold a ha h3,h3⟩
    by_cases room : n-b.card+(k-1)/2 < b.card
    · apply project n L b hbL hb3 hsize hlin hcov
      · rwa [huEq]
      intro t ht T hsT hlT hcT
      exact smaller t ht T hsT hlT (le_trans hcT.le hk)
    obtain ⟨r,M,hr,hm,hd,hcover⟩ := pack n large b
      (fun a ha => (mem_filter.mp ha).2)
      (fun a ha c hc => hlin a (mem_filter.mp ha).1 c (mem_filter.mp hc).1)
      hb hmax (by change 3 ≤ k; omega) hk
      (by change n ≤ 4*k+(k-1)/2; omega) (by change n-b.card ≤ 2*k; omega) (le_of_not_gt room)
    have pick (a : L) : ∃ i : Fin n,
        (∀ h : a.val ∈ large, i = r ⟨a.val,h⟩) ∧ (a.val ∉ large → a.val ∈ M i) := by
      by_cases ha : a.val ∈ large
      · exact ⟨r ⟨_,ha⟩,fun _ => rfl,fun h => (h ha).elim⟩
      have h2 : a.val.card = 2 := by
        have := hsize _ a.property
        have hn3 : ¬ 3 ≤ a.val.card := fun h => ha (mem_filter.mpr ⟨a.property,h⟩)
        omega
      obtain ⟨i,hi⟩ := hcover a.val h2 (by
        intro c hc sub
        have hne : a.val ≠ c := fun e => ha (e.symm ▸ hc)
        have h := hlin _ a.property _ (mem_filter.mp hc).1 hne
        rw [inter_eq_left.mpr sub,h2] at h
        omega)
      exact ⟨i,fun h => (ha h).elim,fun _ => hi⟩
    choose col hcol using pick
    refine ⟨col,?_⟩
    intro a c ne meet eq
    have diff : a.val ≠ c.val := fun e => ne (Subtype.ext e)
    have dis : Disjoint a.val c.val := by
      by_cases ha : a.val ∈ large
      · by_cases hc : c.val ∈ large
        · exact hr ⟨_,ha⟩ ⟨_,hc⟩ (fun e => diff (congrArg (fun x : large => x.val) e))
            (((hcol a).1 ha).symm.trans (eq.trans ((hcol c).1 hc)))
        · apply hd ⟨_,ha⟩
          rw [← (hcol a).1 ha,eq]
          exact (hcol c).2 hc
      · by_cases hc : c.val ∈ large
        · apply Disjoint.symm
          apply hd ⟨_,hc⟩
          rw [← (hcol c).1 hc,← eq]
          exact (hcol a).2 ha
        · exact hm _ _ ((hcol a).2 ha) _ (by rw [eq]; exact (hcol c).2 hc) diff
    obtain ⟨x,hx⟩ := meet
    exact disjoint_left.mp dis (mem_inter.mp hx).1 (mem_inter.mp hx).2

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2.H1 := by
  intro project pack n k L b hs hl _ hk _ _ _ _ casesK
  apply bounded project pack n L hs hl
  rw [hk]
  omega

end OMA.R_Erdos19_erdos_19_R2_H1_R2
