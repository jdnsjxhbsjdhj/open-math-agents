import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3

open Finset SimpleGraph

namespace BK5

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Critical : Prop :=
  ¬ G.Colorable 4 ∧ ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4

omit [Fintype V] [DecidableRel G.Adj] in
lemma outside (hc : Critical G) {S : Finset V} (hne : S.Nonempty) :
    ∃ c : V → Fin 4, ∀ x ∉ S, ∀ y ∉ S, G.Adj x y → c x ≠ c y := by
  classical
  let U := {x : V | x ∉ S}
  have hn : (⊤ : G.Subgraph).induce U ≠ ⊤ := by
    obtain ⟨x,hx⟩ := hne
    intro h
    have hx' : x ∈ ((⊤ : G.Subgraph).induce U).verts := by rw [h]; trivial
    exact hx' hx
  have h := hc.2 _ hn
  obtain ⟨c⟩ := h
  refine ⟨fun x => if hx : x ∈ U then c ⟨x,hx⟩ else 0, ?_⟩
  intro x hx y hy hxy
  dsimp only
  rw [dif_pos (show x ∈ U from hx), dif_pos (show y ∈ U from hy)]
  exact c.valid (show ((⊤ : G.Subgraph).induce U).coe.Adj ⟨x,hx⟩ ⟨y,hy⟩ from ⟨hx,hy,hxy⟩)

def KernelOn (D : V → V → Prop) (S : Finset V) : Prop :=
  ∃ K : Finset V, K ⊆ S ∧ (∀ x ∈ K, ∀ y ∈ K, ¬ G.Adj x y) ∧
    ∀ x ∈ S, x ∉ K → ∃ y ∈ K, D x y

lemma kernel (A : Finset V) (ha : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (D : V → V → Prop) (hd : ∀ x y, G.Adj x y → D x y ∨ D y x)
    (hb : ∀ x y, x ∉ A → y ∉ A → G.Adj x y → D x y)
    (S : Finset V) : KernelOn G D S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ x ∈ S, x ∉ A → ∃ y ∈ S ∩ A, D x y
    · refine ⟨S ∩ A, inter_subset_left, fun x hx y hy =>
        ha x (mem_inter.mp hx).2 y (mem_inter.mp hy).2, ?_⟩
      exact fun x hx hx' => h x hx fun hxa => hx' (mem_inter.mpr ⟨hx,hxa⟩)
    push Not at h
    obtain ⟨x,hx,hxa,hn⟩ := h
    let T := S.filter fun y => y ≠ x ∧ ¬ G.Adj x y
    have ht : T ⊂ S := ⟨filter_subset _ _, fun h' => (mem_filter.mp (h' hx)).2.1 rfl⟩
    obtain ⟨K,hk,hi,hk'⟩ := ih T ht
    refine ⟨insert x K, insert_subset hx (hk.trans ht.1), ?_, ?_⟩
    · intro y hy z hz
      rcases mem_insert.mp hy with rfl | hyk <;> rcases mem_insert.mp hz with rfl | hzk
      · exact G.loopless.irrefl _
      · exact (mem_filter.mp (hk hzk)).2.2
      · exact fun he => (mem_filter.mp (hk hyk)).2.2 he.symm
      · exact hi y hyk z hzk
    · intro y hy hy'
      rw [mem_insert, not_or] at hy'
      by_cases he : G.Adj x y
      · refine ⟨x,mem_insert_self _ _,?_⟩
        by_cases hya : y ∈ A
        · exact (hd x y he).resolve_left (hn y (mem_inter.mpr ⟨hy,hya⟩))
        · exact hb y x hya hxa he.symm
      · obtain ⟨z,hz,hdz⟩ := hk' y (mem_filter.mpr ⟨hy,hy'.1,he⟩) hy'.2
        exact ⟨z, mem_insert_of_mem hz, hdz⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma listColor (D : V → V → Prop) [DecidableRel D] (hk : ∀ S, KernelOn G D S)
    (S : Finset V) (L : V → Finset (Fin 4))
    (hl : ∀ v ∈ S, (S.filter (D v)).card < (L v).card) :
    ∃ c : V → Fin 4, (∀ v ∈ S, c v ∈ L v) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_lt_of_lt (hl v hv))
    let P := S.filter fun x => a ∈ L x
    have hvp : v ∈ P := mem_filter.mpr ⟨hv,ha⟩
    obtain ⟨K,hkp,hki,hkd⟩ := hk P
    have hne : K.Nonempty := by
      by_cases hvk : v ∈ K
      · exact ⟨v,hvk⟩
      obtain ⟨x,hx,_⟩ := hkd v hvp hvk
      exact ⟨x,hx⟩
    let T := S \ K
    have ht : T ⊂ S := by
      obtain ⟨x,hx⟩ := hne
      exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (mem_filter.mp (hkp hx)).1)).2 hx⟩
    have hlt : ∀ x ∈ T, (T.filter (D x)).card < ((L x).erase a).card := by
      intro x hx
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
      have hsub : T.filter (D x) ⊆ S.filter (D x) := filter_subset_filter _ ht.1
      have h := hl x hs
      by_cases hax : a ∈ L x
      · obtain ⟨y,hy,hdy⟩ := hkd x (mem_filter.mpr ⟨hs,hax⟩) hn
        have hsy : y ∈ S.filter (D x) := mem_filter.mpr ⟨(mem_filter.mp (hkp hy)).1,hdy⟩
        have hh := card_lt_card (show T.filter (D x) ⊂ S.filter (D x) from
          ⟨hsub,fun e => (mem_sdiff.mp (mem_filter.mp (e hsy)).1).2 hy⟩)
        rw [card_erase_of_mem hax]
        omega
      · rw [erase_eq_of_notMem hax]
        exact lt_of_le_of_lt (card_le_card hsub) h
    obtain ⟨c,hc,he⟩ := ih T ht (fun x => (L x).erase a) hlt
    refine ⟨fun x => if x ∈ K then a else c x, ?_, ?_⟩
    · intro x hx
      dsimp only
      split
      next h => exact (mem_filter.mp (hkp h)).2
      next h => exact mem_of_mem_erase (hc x (mem_sdiff.mpr ⟨hx,h⟩))
    · intro x hx y hy hxy
      by_cases h : x ∈ K <;> by_cases h' : y ∈ K <;> simp only [h,h', if_true, if_false]
      · exact (hki x h y h' hxy).elim
      · exact (mem_erase.mp (hc y (mem_sdiff.mpr ⟨hy,h'⟩))).1.symm
      · exact (mem_erase.mp (hc x (mem_sdiff.mpr ⟨hx,h⟩))).1
      · exact he x (mem_sdiff.mpr ⟨hx,h⟩) y (mem_sdiff.mpr ⟨hy,h'⟩) hxy

lemma noReduction (hc : Critical G) (S : Finset V) (hne : S.Nonempty)
    (D : V → V → Prop) [DecidableRel D] (hd : ∀ x y, D x y → G.Adj x y)
    (hk : ∀ T, KernelOn G D T)
    (ho : ∀ x ∈ S, ∃ E : Finset V, E ⊆ S ∧ E ⊆ G.neighborFinset x ∧
      (∀ y ∈ E, ¬ D x y) ∧ G.degree x < E.card + 4) : False := by
  obtain ⟨c,hc'⟩ := outside G hc hne
  let N := fun x => G.neighborFinset x \ S
  let L := fun x => (univ : Finset (Fin 4)) \ (N x).image c
  have hl : ∀ x ∈ S, (S.filter (D x)).card < (L x).card := by
    intro x hx
    obtain ⟨E,hes,hen,hed,heg⟩ := ho x hx
    have hdis : Disjoint (S.filter (D x)) E := by
      exact disjoint_left.mpr fun y hy hey => hed y hey (mem_filter.mp hy).2
    have hs : S.filter (D x) ∪ E ⊆ G.neighborFinset x ∩ S := by
      intro y hy
      rcases mem_union.mp hy with h | h
      · exact mem_inter.mpr ⟨G.mem_neighborFinset _ _ |>.mpr (hd x y (mem_filter.mp h).2),
          (mem_filter.mp h).1⟩
      · exact mem_inter.mpr ⟨hen h,hes h⟩
    have hcard := card_le_card hs
    rw [card_union_of_disjoint hdis] at hcard
    have hdeg : (N x).card + (G.neighborFinset x ∩ S).card = G.degree x :=
      card_sdiff_add_card_inter _ _
    have him : ((N x).image c).card ≤ (N x).card := card_image_le
    have htot : (L x).card + ((N x).image c).card = 4 := by
      unfold L
      rw [card_sdiff_add_card_eq_card (subset_univ _)]
      simp
    omega
  obtain ⟨f,hf,he⟩ := listColor G D hk S L hl
  have hn : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → f x ≠ c y := by
    intro x hx y hy hxy h
    exact (mem_sdiff.mp (hf x hx)).2 (mem_image.mpr
      ⟨y,mem_sdiff.mpr ⟨by simpa using hxy,hy⟩,h.symm⟩)
  apply hc.1
  refine ⟨SimpleGraph.Coloring.mk (fun x => if x ∈ S then f x else c x) ?_⟩
  intro x y hxy
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [hx,hy,if_true,if_false]
  · exact he x hx y hy hxy
  · exact hn x hx y hy hxy
  · exact (hn y hy x hx hxy.symm).symm
  · exact hc' x hx y hy hxy

lemma minDegree (hc : Critical G) (x : V) : 4 ≤ G.degree x := by
  by_contra! h
  apply noReduction G hc {x} (singleton_nonempty _) G.Adj (fun _ _ h => h)
    (kernel G ∅ (by simp) _ (fun _ _ h => .inl h) (fun _ _ _ _ h => h))
  intro y hy
  rw [mem_singleton] at hy
  subst y
  exact ⟨∅, empty_subset _, empty_subset _, by simp, by simpa using h⟩

def cap (A : Finset V) (b : V) : ℕ := (A.filter (G.Adj b)).card - 2

lemma impossibleMatch (hc : Critical G) (A B : Finset V) (hne : A.Nonempty)
    (ha : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (h4 : ∀ a ∈ A, G.degree a = 4) (h5 : ∀ b ∈ B, G.degree b = 5)
    (f : V → V) (hf : ∀ a ∈ A, f a ∈ B ∧ G.Adj (f a) a ∧ 0 < cap G A (f a))
    (hcap : ∀ b, (A.filter fun a => f a = b).card ≤ cap G A b) : False := by
  classical
  let S := A ∪ B.filter (fun b => 0 < cap G A b)
  let D := fun x y => G.Adj x y ∧ (if x ∈ A then f x ≠ y else y ∉ A ∨ f y = x)
  have hd : ∀ x y, G.Adj x y → D x y ∨ D y x := by
    intro x y h
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact (ha x hx y hy h).elim
    · by_cases e : f x = y
      · exact .inr ⟨h.symm,by simp [hy,e]⟩
      · exact .inl ⟨h,by simp [hx,e]⟩
    · by_cases e : f y = x
      · exact .inl ⟨h,by simp [hx,e]⟩
      · exact .inr ⟨h.symm,by simp [hy,e]⟩
    · exact .inl ⟨h,by simp [hx,hy]⟩
  apply noReduction G hc S (hne.mono subset_union_left) D (fun _ _ h => h.1)
    (kernel G A ha D hd (fun x y hx hy h => ⟨h,by simp [hx,hy]⟩))
  intro x hx
  by_cases h : x ∈ A
  · obtain ⟨hb,he,hp⟩ := hf x h
    exact ⟨{f x},singleton_subset_iff.mpr (mem_union_right _ (mem_filter.mpr ⟨hb,hp⟩)),
      singleton_subset_iff.mpr (by simpa using he.symm),by simp [D,h],by simp [h4 x h]⟩
  obtain ⟨hb,hp⟩ := mem_filter.mp ((mem_union.mp hx).resolve_left h)
  let T := A.filter (G.Adj x)
  let F := A.filter fun a => f a = x
  refine ⟨T \ F,sdiff_subset.trans ((filter_subset _ _).trans subset_union_left),?_,?_,?_⟩
  · intro y hy
    simpa using (mem_filter.mp (mem_sdiff.mp hy).1).2
  · intro y hy he
    have ha' := (mem_filter.mp (mem_sdiff.mp hy).1).1
    have hh := he.2
    simp only [h, if_false] at hh
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨ha',hh.resolve_left (not_not.mpr ha')⟩)
  · have hu : F.card ≤ T.card - 2 := hcap x
    change 0 < T.card - 2 at hp
    have hl : T.card ≤ (T \ F).card + F.card := card_le_card_sdiff_add_card
    rw [h5 x hb]
    omega

lemma capacityBound (hc : Critical G) (A B : Finset V)
    (ha : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (h4 : ∀ a ∈ A, G.degree a = 4) (h5 : ∀ b ∈ B, G.degree b = 5) :
    ∑ b ∈ B, cap G A b ≤ A.card := by
  classical
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp [cap]
    let slots (b : V) := ({b} : Finset V) ×ˢ range (cap G A b)
    let t (a : ↥A) := (B.filter fun b => G.Adj b a).biUnion slots
    by_cases hall : ∀ s : Finset ↥A, s.card ≤ (s.biUnion t).card
    · obtain ⟨p,hp,hpt⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
      let g (a : V) := if h : a ∈ A then p ⟨a,h⟩ else (a,0)
      have hg : ∀ a ∈ A, (g a).1 ∈ B ∧ G.Adj (g a).1 a ∧ (g a).2 < cap G A (g a).1 := by
        intro a h
        dsimp only [g]
        rw [dif_pos h]
        obtain ⟨b,hb,hs⟩ := mem_biUnion.mp (hpt ⟨a,h⟩)
        obtain ⟨e,v⟩ := mem_product.mp hs
        rw [mem_singleton] at e
        rw [e]
        exact ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2,mem_range.mp v⟩
      exfalso
      apply impossibleMatch G hc A B hne ha h4 h5 (fun a => (g a).1)
        (fun a h => ⟨(hg a h).1,(hg a h).2.1,Nat.zero_lt_of_lt (hg a h).2.2⟩)
      intro b
      have hs : (slots b).card = cap G A b := by simp [slots]
      rw [← hs]
      apply card_le_card_of_injOn g
      · intro a h
        obtain ⟨ha',he⟩ := mem_filter.mp h
        exact mem_product.mpr ⟨mem_singleton.mpr he,mem_range.mpr (he ▸ (hg a ha').2.2)⟩
      · intro a h a' h' e
        dsimp only [g] at e
        rw [dif_pos (mem_filter.mp h).1,dif_pos (mem_filter.mp h').1] at e
        exact congrArg Subtype.val (hp e)
    push Not at hall
    obtain ⟨X,hx⟩ := hall
    let T := X.image Subtype.val
    have ht : T ⊆ A := by
      intro a h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact x.2
    have htc : T.card = X.card := card_image_of_injective _ Subtype.val_injective
    have htn : T.Nonempty := card_pos.mp (by omega)
    let U := B.filter fun b => ∃ a ∈ T, G.Adj b a
    have hu : U ⊆ B := filter_subset _ _
    have hsub : U.biUnion slots ⊆ X.biUnion t := by
      intro v hv
      obtain ⟨b,hb,hv⟩ := mem_biUnion.mp hv
      obtain ⟨hb,a,ha',hadj⟩ := mem_filter.mp hb
      obtain ⟨x,hx',rfl⟩ := mem_image.mp ha'
      exact mem_biUnion.mpr ⟨x,hx',mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,hadj⟩,hv⟩⟩
    have hdis : (U : Set V).PairwiseDisjoint slots := by
      intro b _ c _ hbc
      apply Finset.disjoint_left.mpr
      intro v hv hw
      exact hbc ((mem_singleton.mp (mem_product.mp hv).1).symm.trans
        (mem_singleton.mp (mem_product.mp hw).1))
    have hbnd := card_le_card hsub
    rw [card_biUnion hdis] at hbnd
    simp only [slots,card_product,card_singleton,card_range,one_mul] at hbnd
    have hs : A \ T ⊂ A := by
      obtain ⟨a,h⟩ := htn
      exact ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (ht h))).2 h⟩
    have hrec := ih _ hs (B \ U) (fun x h y h' => ha x (hs.1 h) y (hs.1 h'))
      (fun a h => h4 a (hs.1 h)) (fun b h => h5 b (mem_sdiff.mp h).1)
    have heq : ∑ b ∈ B \ U, cap G A b = ∑ b ∈ B \ U, cap G (A \ T) b := by
      refine sum_congr rfl fun b hb => ?_
      have hf : A.filter (G.Adj b) = (A \ T).filter (G.Adj b) := by
        ext a
        simp only [mem_filter,mem_sdiff]
        exact ⟨fun h => ⟨⟨h.1,fun hat => (mem_sdiff.mp hb).2
          (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,a,hat,h.2⟩)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
      unfold cap
      rw [hf]
    rw [← sum_sdiff hu,heq]
    have := card_sdiff_add_card_eq_card ht
    omega


def low : Finset V := univ.filter fun x => G.degree x = 4

def isolatedLow : Finset V := (low G).filter fun x => ∀ y ∈ low G, ¬ G.Adj x y

def five : Finset V := univ.filter fun x => G.degree x = 5

omit [DecidableEq V] in
lemma low_degree {x : V} (hx : x ∈ low G) : G.degree x = 4 := (mem_filter.mp hx).2

omit [DecidableEq V] in
lemma count_le (x : V) (S : Finset V) : (S.filter (G.Adj x)).card ≤ G.degree x := by
  apply card_le_card (t := G.neighborFinset x)
  intro y hy
  exact (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2

omit [DecidableEq V] in
lemma sum_count (S : Finset V) :
    ∑ x, (S.filter (G.Adj x)).card = ∑ y ∈ S, G.degree y := by
  calc
    _ = ∑ x, ∑ y ∈ S, if G.Adj x y then 1 else 0 := by simp
    _ = ∑ y ∈ S, ∑ x, if G.Adj y x then 1 else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x y]
    _ = _ := by
      refine sum_congr rfl fun y _ => ?_
      have e : univ.filter (G.Adj y) = G.neighborFinset y := by ext; simp
      simp only [sum_boole,e,G.card_neighborFinset_eq_degree,Nat.cast_id]

def SparseLow : Prop :=
  (∀ x ∈ low G, ((low G).filter (G.Adj x)).card ≤ 1) ∧
  (∀ x ∈ five G, 4 ≤ ((low G).filter (G.Adj x)).card →
    (((low G) \ isolatedLow G).filter (G.Adj x)).card ≤ 1)

lemma charge (hc : Critical G) (hl : SparseLow G) (x : V) :
    ((low G).filter (G.Adj x)).card + (if x ∈ isolatedLow G then 1 else 0) + 27 ≤
      6 * G.degree x + (if x ∈ five G then cap G (isolatedLow G) x else 0) +
        (if x ∈ low G then 4 else 0) := by
  have hm := minDegree G hc x
  by_cases hx : x ∈ low G
  · rw [if_pos hx, low_degree G hx]
    by_cases hi : x ∈ isolatedLow G
    · have he : (low G).filter (G.Adj x) = ∅ := by
        exact filter_eq_empty_iff.mpr fun y hy => (mem_filter.mp hi).2 y hy
      rw [he,card_empty,if_pos hi]
      omega
    · rw [if_neg hi]
      have := hl.1 x hx
      omega
  have hi : x ∉ isolatedLow G := fun h => hx (mem_filter.mp h).1
  rw [if_neg hx,if_neg hi]
  have hn : G.degree x ≠ 4 := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
  by_cases hd : G.degree x = 5
  · have hf : x ∈ five G := mem_filter.mpr ⟨mem_univ _,hd⟩
    rw [if_pos hf,hd]
    by_cases hn' : 4 ≤ ((low G).filter (G.Adj x)).card
    · have h := hl.2 x hf hn'
      have hs : (low G).filter (G.Adj x) ⊆
          ((low G) \ isolatedLow G).filter (G.Adj x) ∪ (isolatedLow G).filter (G.Adj x) := by
        intro y hy
        obtain ⟨hy',he⟩ := mem_filter.mp hy
        by_cases hi' : y ∈ isolatedLow G
        · exact mem_union_right _ (mem_filter.mpr ⟨hi',he⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy',hi'⟩,he⟩)
      have hcard := (card_le_card hs).trans (card_union_le _ _)
      unfold cap
      omega
    · omega
  · have := count_le G x (low G)
    omega

lemma discharge (hc : Critical G) (hl : SparseLow G) :
    18 * Fintype.card V ≤ 8 * G.edgeSet.ncard := by
  have ha : ∀ x ∈ isolatedLow G, ∀ y ∈ isolatedLow G, ¬ G.Adj x y :=
    fun x hx y hy => (mem_filter.mp hx).2 y (mem_filter.mp hy).1
  have hb := capacityBound G hc (isolatedLow G) (five G) ha
    (fun _ h => low_degree G (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have h := sum_le_sum (s := univ) (fun x _ => charge G hc hl x)
  have hlow : ∑ y ∈ low G, G.degree y = (low G).card * 4 := by
    rw [sum_congr rfl (g := fun _ => 4) (fun y hy => low_degree G hy),sum_const,smul_eq_mul]
  have hedge : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← G.coe_edgeFinset,Set.ncard_coe_finset]
  simp only [sum_add_distrib,sum_count,hlow,← mul_sum,G.sum_degrees_eq_twice_card_edges,
    hedge,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,card_univ] at h
  omega


def LocalCliques : Prop :=
  ∀ x ∈ low G, ∀ y ∈ low G, G.Adj x y →
    ∃ Q : Finset V, Q.card = 3 ∧ G.IsClique Q ∧
      ∀ z ∈ Q, G.Adj x z ∧ z ∉ low G

lemma count_union (x : V) (Q : Finset V)
    (hq : ∀ z ∈ Q, G.Adj x z ∧ z ∉ low G) :
    ((low G).filter (G.Adj x)).card + Q.card ≤ G.degree x := by
  have hd : Disjoint ((low G).filter (G.Adj x)) Q :=
    Finset.disjoint_left.mpr fun z hz hz' => (hq z hz').2 (mem_filter.mp hz).1
  rw [← card_union_of_disjoint hd]
  apply card_le_card (t := G.neighborFinset x)
  intro z hz
  rw [G.mem_neighborFinset]
  rcases mem_union.mp hz with h | h
  · exact (mem_filter.mp h).2
  · exact (hq z h).1

lemma local_sparse (h : LocalCliques G) : SparseLow G := by
  constructor
  · intro x hx
    rcases ((low G).filter (G.Adj x)).eq_empty_or_nonempty with he | ⟨y,hy⟩
    · simp [he]
    obtain ⟨hy',hxy⟩ := mem_filter.mp hy
    obtain ⟨Q,hq,_,hz⟩ := h x hx y hy' hxy
    have := count_union G x Q hz
    rw [low_degree G hx, hq] at this
    omega
  · intro b hb hcnt
    suffices (((low G) \ isolatedLow G).filter (G.Adj b)) = ∅ by simp [this]
    apply filter_eq_empty_iff.mpr
    intro x hx hbx
    obtain ⟨hxl,hxi⟩ := mem_sdiff.mp hx
    have hn : ¬ ∀ y ∈ low G, ¬ G.Adj x y := fun e => hxi (mem_filter.mpr ⟨hxl,e⟩)
    push Not at hn
    obtain ⟨y,hy,hxy⟩ := hn
    obtain ⟨Q,hq,hcl,hz⟩ := h x hxl y hy hxy
    have hdeg : G.degree b = 5 := (mem_filter.mp hb).2
    have hbl : b ∉ low G := fun hh => by have := low_degree G hh; omega
    have hbq : b ∈ Q := by
      by_contra hnq
      have ht := count_union G x (insert b Q) (by
        intro z hzz
        rcases mem_insert.mp hzz with rfl | hh
        · exact ⟨hbx.symm,hbl⟩
        · exact hz z hh)
      rw [card_insert_of_notMem hnq,hq,low_degree G hxl] at ht
      have hp := card_pos.mpr (show ((low G).filter (G.Adj x)).Nonempty from
        ⟨y,mem_filter.mpr ⟨hy,hxy⟩⟩)
      omega
    have ht := count_union G b (Q.erase b) (by
      intro z hzz
      obtain ⟨hne,hzq⟩ := mem_erase.mp hzz
      exact ⟨hcl hbq hzq hne.symm,(hz z hzq).2⟩)
    rw [card_erase_of_mem hbq,hq,hdeg] at ht
    omega

def Ore (U : Type) (J : SimpleGraph U) : Prop :=
  ∀ P : (W : Type) → SimpleGraph W → Prop,
      (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) →
      (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
        (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
        P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
        (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) →
        (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') →
        (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
          B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) → P W K) →
      P U J

noncomputable def arc {W : Type} (K : SimpleGraph W) (x y : W) : ℕ := by
  classical
  exact if K.Adj x y then 1 else 0

lemma arc_symm {W : Type} (K : SimpleGraph W) (x y : W) : arc K x y = arc K y x := by
  by_cases h : K.Adj x y
  · simp [arc,h,h.symm]
  · have hn : ¬ K.Adj y x := fun he => h he.symm
    simp [arc,h,hn]

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma arc_sum : ∑ x, ∑ y, arc G x y = 2 * G.edgeSet.ncard := by
  classical
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← G.coe_edgeFinset,Set.ncard_coe_finset]
  rw [← he,← G.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun x _ => ?_
  have e : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  simp only [arc,sum_boole,e,card_neighborFinset_eq_degree,Nat.cast_id]

lemma edge_remove {M W : Type} [Fintype M] (A : SimpleGraph M) (K : SimpleGraph W)
    (x y : M) (f : M → W) (hxy : A.Adj x y)
    (h : ∀ a b, K.Adj (f a) (f b) ↔ A.Adj a b ∧ s(a,b) ≠ s(x,y)) :
    (∑ a, ∑ b, arc K (f a) (f b)) + 2 = 2 * A.edgeSet.ncard := by
  classical
  have he : ∀ a b, arc A a b = arc K (f a) (f b) +
      (if a = x then if b = y then 1 else 0 else 0) +
      (if a = y then if b = x then 1 else 0 else 0) := by
    intro a b
    have hn := hxy.ne
    by_cases h1 : a = x ∧ b = y
    · obtain ⟨rfl,rfl⟩ := h1
      simp [arc,h,hxy,hn]
    by_cases h2 : a = y ∧ b = x
    · obtain ⟨rfl,rfl⟩ := h2
      simp [arc,h,hxy.symm,hn,hn.symm]
    have hn' : s(a,b) ≠ s(x,y) := fun e => (Sym2.eq_iff.mp e).elim h1 h2
    have h3 : (if a = x then if b = y then 1 else 0 else 0 : ℕ) = 0 := by
      split_ifs <;> simp_all
    have h4 : (if a = y then if b = x then 1 else 0 else 0 : ℕ) = 0 := by
      split_ifs <;> simp_all
    simp only [h3,h4,add_zero,arc,h,hn',ne_eq,not_false_eq_true,and_true]
  rw [← arc_sum A]
  simp_rw [he,sum_add_distrib]
  simp [sum_ite_irrel,add_assoc]

lemma split_sum {N : Type} [Fintype N] [DecidableEq N] (B : SimpleGraph N) (z : N) :
    (∑ a : {n // n ≠ z}, ∑ b : {n // n ≠ z}, arc B a b) +
      2 * ∑ a : {n // n ≠ z}, arc B z a = 2 * B.edgeSet.ncard := by
  rw [← arc_sum B,Fintype.sum_eq_add_sum_subtype_ne (fun a => ∑ b, arc B a b) z]
  have he : ∀ a, ∑ b, arc B a b = arc B z a + ∑ b : {n // n ≠ z}, arc B a b := by
    intro a
    rw [Fintype.sum_eq_add_sum_subtype_ne _ z,arc_symm B a z]
  have hz : arc B z z = 0 := by simp [arc]
  simp_rw [he,hz,sum_add_distrib]
  omega

lemma ore_edges {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
    (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W)
    (hxy : A.Adj x y)
    (hm : ∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y))
    (hn : ∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n')
    (hmn : ∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
          B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) :
    K.edgeSet.ncard + 1 = A.edgeSet.ncard + B.edgeSet.ncard := by
  classical
  let f := fun m => e (.inl m)
  let g := fun n => e (.inr n)
  have hc : ∀ n : {n : N // n ≠ z}, ∑ m, arc K (f m) (g n) = arc B z n := by
    intro n
    by_cases hs : n.val ∈ S
    · have h1 : ∀ m, arc K (f m) (g n) = if m = x then arc B z n else 0 := by
        intro m
        by_cases h : m = x <;> simp [arc,f,g,hmn,hs,h]
      simp [h1]
    · have h1 : ∀ m, arc K (f m) (g n) = if m = y then arc B z n else 0 := by
        intro m
        by_cases h : m = y <;> simp [arc,f,g,hmn,hs,h]
      simp [h1]
  have he : ∀ n n' : {n : N // n ≠ z}, arc K (g n) (g n') = arc B n n' := by
    intro n n'
    simp only [arc,g,hn]
  have hr : ∀ n : {n : N // n ≠ z}, ∑ m, arc K (g n) (f m) = arc B z n := by
    intro n
    rw [← hc n]
    exact sum_congr rfl fun m _ => arc_symm K _ _
  have hh : ∑ a, ∑ b, arc K (e a) (e b) = 2 * K.edgeSet.ncard := by
    rw [← arc_sum K]
    exact Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b => rfl
  simp only [Fintype.sum_sum_type,sum_add_distrib] at hh
  change (∑ a, ∑ b, arc K (f a) (f b)) + (∑ b, ∑ a, arc K (g b) (f a)) +
    ((∑ a, ∑ b, arc K (f a) (g b)) + ∑ a, ∑ b, arc K (g a) (g b)) = _ at hh
  have hu : ∑ a, ∑ b, arc K (f a) (g b) = ∑ n : {n // n ≠ z}, arc B z n := by
    rw [sum_comm]
    simp_rw [hc]
  simp_rw [hu,hr,he] at hh
  have h1 := edge_remove A K x y f hxy hm
  have h2 := split_sum B z
  omega

lemma ore_potential {U : Type} [Fintype U] (J : SimpleGraph U) (ho : Ore U J) :
    18 * Fintype.card U = 8 * J.edgeSet.ncard + 10 := by
  classical
  let P := fun (W : Type) (K : SimpleGraph W) =>
    Finite W ∧ ∀ [Fintype W], 18 * Fintype.card W = 8 * K.edgeSet.ncard + 10
  suffices h : P U J from h.2
  apply ho P
  · rintro W K ⟨e⟩
    refine ⟨Finite.of_equiv _ e.toEquiv.symm,?_⟩
    intro i
    have h1 := Fintype.card_congr e.toEquiv
    have h2 := e.card_edgeFinset_eq
    have h3 : K.edgeSet.ncard = K.edgeFinset.card := by
      rw [← K.coe_edgeFinset,Set.ncard_coe_finset]
    rw [h1,h3,h2,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
    decide
  · intro M N W A B K x y z S e hA hB hxy _ _ hm hn hmn
    let _ : Finite M := hA.1
    let _ : Finite N := hB.1
    let _ := Fintype.ofFinite M
    let _ := Fintype.ofFinite N
    refine ⟨Finite.of_equiv _ e,?_⟩
    intro i
    have h1 := ore_edges A B K x y z S e hxy hm hn hmn
    have h2 := Fintype.card_congr e
    rw [Fintype.card_sum] at h2
    have h3 := Fintype.sum_eq_add_sum_subtype_ne (fun _ : N => (1 : ℕ)) z
    simp only [sum_const,card_univ,smul_eq_mul,mul_one] at h3
    have h4 : 18 * Fintype.card M = 8 * A.edgeSet.ncard + 10 := hA.2
    have h5 : 18 * Fintype.card N = 8 * B.edgeSet.ncard + 10 := hB.2
    omega


abbrev Rank := ℕ ×ₗ (ℕ ×ₗ ℕ)

noncomputable def rank {U : Type} [Fintype U] (J : SimpleGraph U) : Rank :=
  toLex (Fintype.card U, toLex (J.edgeSet.ncard,
    {p : U × U | insert p.1 (J.neighborSet p.1) ≠ insert p.2 (J.neighborSet p.2)}.ncard))

def Bad {U : Type} [Fintype U] (J : SimpleGraph U) : Prop :=
  Critical J ∧ ¬ Ore U J ∧ 8 * J.edgeSet.ncard + 4 < 18 * Fintype.card U

def MinimalBad {U : Type} [Fintype U] (J : SimpleGraph U) : Prop :=
  Bad J ∧ ∀ (W : Type) [Fintype W] (K : SimpleGraph W), rank K < rank J → ¬ Bad K

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma smaller (h : MinimalBad G) {W : Type} [Fintype W] (K : SimpleGraph W)
    (hr : rank K < rank G) (hk : Critical K) :
    18 * Fintype.card W ≤ 8 * K.edgeSet.ncard + 4 ∨
      Ore W K ∧ 18 * Fintype.card W = 8 * K.edgeSet.ncard + 10 := by
  by_cases he : Ore W K
  · exact Or.inr ⟨he,ore_potential K he⟩
  exact Or.inl (le_of_not_gt fun hn => h.2 W K hr ⟨hk,he,hn⟩)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma smaller_order (h : MinimalBad G) {W : Type} [Fintype W] (K : SimpleGraph W)
    (hr : Fintype.card W < Fintype.card V) (hk : Critical K) :
    18 * Fintype.card W ≤ 8 * K.edgeSet.ncard + 10 := by
  have hd : rank K < rank G := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hr)
  rcases smaller G h K hd hk with ht | ⟨_,ht⟩ <;> omega

lemma failure_of_local (h : Bad G) : ¬ LocalCliques G := by
  intro hq
  have := discharge G h.1 (local_sparse G hq)
  exact (not_lt.mpr (this.trans (Nat.le_add_right _ 4))) h.2.2

lemma exists_minimal (h : ¬ OMA.R_opg_the_borodin_kostochka_conjecture_R3.H1) :
    ∃ (U : Type) (_ : Fintype U) (J : SimpleGraph U), MinimalBad J := by
  classical
  let S : Set Rank := {r | ∃ (U : Type) (_ : Fintype U) (J : SimpleGraph U), Bad J ∧ rank J = r}
  have hn : S.Nonempty := by
    by_contra he
    apply h
    intro U i J h1 h2 h3
    by_contra! h4
    exact he ⟨rank J,U,i,J,⟨⟨h1,h2⟩,h3,h4⟩,rfl⟩
  obtain ⟨r,hr,hm⟩ := wellFounded_lt.has_min S hn
  obtain ⟨U,i,J,hj,rfl⟩ := hr
  exact ⟨U,i,J,hj,fun W j K hk hb => hm (rank K) ⟨W,j,K,hb,rfl⟩ hk⟩

theorem of_local_cliques
    (step : ∀ (U : Type) [Fintype U] [DecidableEq U] (J : SimpleGraph U)
      [DecidableRel J.Adj], MinimalBad J → LocalCliques J) :
    OMA.R_opg_the_borodin_kostochka_conjecture_R3.H1 := by
  classical
  by_contra hn
  obtain ⟨U,i,J,h⟩ := exists_minimal hn
  exact failure_of_local J h.1 (step U J h)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma no_critical_composition (h : MinimalBad G) {M N : Type} [Fintype M] [Fintype N]
    (A : SimpleGraph M) (B : SimpleGraph N) (x y : M) (z : N) (S : Set N)
    (e : M ⊕ {n : N // n ≠ z} ≃ V) (ha : Critical A) (hb : Critical B)
    (hxy : A.Adj x y) (hs : ∃ n ∈ S, B.Adj z n) (ht : ∃ n ∉ S, B.Adj z n)
    (hm : ∀ m m', G.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x,y))
    (hn : ∀ n n', G.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n')
    (hmn : ∀ m n, G.Adj (e (.inl m)) (e (.inr n)) ↔
      B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) : False := by
  classical
  have he := ore_edges A B G x y z S e hxy hm hn hmn
  have hv := Fintype.card_congr e
  rw [Fintype.card_sum] at hv
  have hu := Fintype.sum_eq_add_sum_subtype_ne (fun _ : N => (1 : ℕ)) z
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at hu
  have hM : 1 < Fintype.card M := Fintype.one_lt_card_iff.mpr ⟨x,y,hxy.ne⟩
  have hN : 1 < Fintype.card N := by
    obtain ⟨n,_,hz⟩ := hs
    exact Fintype.one_lt_card_iff.mpr ⟨z,n,hz.ne⟩
  have hm' : Fintype.card M < Fintype.card V := by omega
  have hn' : Fintype.card N < Fintype.card V := by omega
  have h1 := smaller G h A (Prod.Lex.toLex_lt_toLex.mpr (.inl hm')) ha
  have h2 := smaller G h B (Prod.Lex.toLex_lt_toLex.mpr (.inl hn')) hb
  have h3 := h.1.2.2
  rcases h1 with h1 | ⟨oA,h1⟩
  · rcases h2 with h2 | ⟨_,h2⟩ <;> omega
  rcases h2 with h2 | ⟨oB,h2⟩
  · omega
  apply h.1.2.1
  exact fun P k c => c M N V A B G x y z S e (oA P k c) (oB P k c) hxy hs ht hm hn hmn


omit [DecidableEq V] [DecidableRel G.Adj] in
lemma critical_subgraph (hn : ¬ G.Colorable 4) :
    ∃ H : G.Subgraph, Critical H.coe := by
  classical
  have ht : ¬ (⊤ : G.Subgraph).coe.Colorable 4 := by
    rintro ⟨c⟩
    apply hn
    refine ⟨SimpleGraph.Coloring.mk (fun x => c ⟨x,trivial⟩) ?_⟩
    intro x y hxy
    exact c.valid (show (⊤ : G.Subgraph).coe.Adj ⟨x,trivial⟩ ⟨y,trivial⟩ from hxy)
  obtain ⟨H,hm⟩ := exists_minimal_of_wellFoundedLT
    (fun T : G.Subgraph => ¬ T.coe.Colorable 4) ⟨⊤,ht⟩
  refine ⟨H,hm.prop,?_⟩
  intro T hT
  by_contra h
  have hu : ¬ (H.coeSubgraph T).coe.Colorable 4 := by
    rintro ⟨c⟩
    apply h
    let f : T.verts → (H.coeSubgraph T).verts :=
      fun x => ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
    refine ⟨SimpleGraph.Coloring.mk (fun x => c (f x)) ?_⟩
    intro x y hxy
    apply c.valid
    exact (SimpleGraph.Subgraph.coeSubgraph_adj T _ _).mpr ⟨x.val.property,y.val.property,hxy⟩
  have he : H.coeSubgraph T = H := le_antisymm (SimpleGraph.Subgraph.coeSubgraph_le T)
    (hm.le_of_le hu (SimpleGraph.Subgraph.coeSubgraph_le T))
  apply hT
  rw [← SimpleGraph.Subgraph.restrict_coeSubgraph T,he]
  ext <;> simp [SimpleGraph.Subgraph.restrict,SimpleGraph.Subgraph.comap]


noncomputable def mass {U : Type} (K : SimpleGraph U) (S : Finset U) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ S, arc K x y

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma mass_bound (S : Finset V) : mass G S ≤ S.card * (S.card - 1) := by
  classical
  unfold mass
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  have hs : S.filter (G.Adj x) ⊆ S.erase x := by
    intro y hy
    obtain ⟨hy',hxy⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨hxy.ne.symm,hy'⟩
  have h := card_le_card hs
  rw [card_erase_of_mem hx] at h
  simpa only [arc,sum_boole,Nat.cast_id] using h

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma small_block (h : MinimalBad G) {W : Type} [Fintype W] (K : SimpleGraph W)
    (hw : Fintype.card W < Fintype.card V) (hn : ¬ K.Colorable 4) :
    ∃ S : Finset W, 5 ≤ S.card ∧ 18 * S.card ≤ 4 * mass K S + 10 ∧
      ¬ ∃ c : W → Fin 4, ∀ x ∈ S, ∀ y ∈ S, K.Adj x y → c x ≠ c y := by
  classical
  obtain ⟨H,hc⟩ := critical_subgraph K hn
  let S := H.verts.toFinset
  have hs : Fintype.card H.verts < Fintype.card V :=
    lt_of_le_of_lt (Fintype.card_le_of_injective _ (Subtype.val_injective (p := H.verts))) hw
  have h5 : 5 ≤ Fintype.card H.verts := by
    by_contra! hl
    exact hc.1 (SimpleGraph.Colorable.mono (by omega : Fintype.card H.verts ≤ 4)
      H.coe.colorable_of_fintype)
  have h1 := smaller_order G h H.coe hs hc
  have hcard : S.card = Fintype.card H.verts := Set.toFinset_card _
  have h2 : 2 * H.coe.edgeSet.ncard ≤ mass K S := by
    rw [← arc_sum H.coe]
    unfold mass
    rw [sum_subtype S (p := H.verts) (fun _ => Set.mem_toFinset)]
    apply sum_le_sum
    intro x _
    rw [sum_subtype S (p := H.verts) (fun _ => Set.mem_toFinset)]
    apply sum_le_sum
    intro y _
    by_cases hxy : H.coe.Adj x y
    · have hxy' : K.Adj x y := H.adj_sub hxy
      simp only [arc,if_pos hxy,if_pos hxy',le_refl]
    · simp only [arc,if_neg hxy,Nat.zero_le]
  refine ⟨S,by omega,by omega,?_⟩
  rintro ⟨c,hc'⟩
  apply hc.1
  exact ⟨SimpleGraph.Coloring.mk (fun x => c x.val) (fun {x y} hxy =>
    hc' x (Set.mem_toFinset.mpr x.property) y (Set.mem_toFinset.mpr y.property) (H.adj_sub hxy))⟩

abbrev Exterior {U : Type} (R : Finset U) := {x : U // x ∉ R}

def foldGraph {U : Type} (J : SimpleGraph U) (R : Finset U) (c : U → Fin 4) :
    SimpleGraph (Exterior R ⊕ Fin 4) where
  Adj
    | .inl x, .inl y => J.Adj x y
    | .inr i, .inr j => i ≠ j
    | .inl x, .inr i => ∃ y ∈ R, J.Adj x y ∧ c y = i
    | .inr i, .inl x => ∃ y ∈ R, J.Adj x y ∧ c y = i
  symm.symm := by
    intro x y h
    cases x <;> cases y
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact Ne.symm h
  loopless.irrefl := by
    intro x
    cases x with
    | inl x => exact J.loopless.irrefl x
    | inr i => exact fun h => h rfl

omit [Fintype V] [DecidableRel G.Adj] in
lemma fold_uncolorable (hc : Critical G) (R : Finset V) (c : V → Fin 4)
    (h : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y) :
    ¬ (foldGraph G R c).Colorable 4 := by
  rintro ⟨f⟩
  apply hc.1
  let g : V → Exterior R ⊕ Fin 4 := fun x =>
    if hx : x ∈ R then .inr (c x) else .inl ⟨x,hx⟩
  refine ⟨SimpleGraph.Coloring.mk (fun x => f (g x)) ?_⟩
  intro x y hxy
  apply f.valid
  by_cases hx : x ∈ R <;> by_cases hy : y ∈ R <;> simp only [g,hx,hy,dite_true,dite_false]
  · exact h x hx y hy hxy
  · exact ⟨x,hx,hxy.symm,rfl⟩
  · exact ⟨y,hy,hxy,rfl⟩
  · exact hxy

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
lemma fold_cross (R : Finset V) (c : V → Fin 4) (x : Exterior R) (C : Finset (Fin 4)) :
    ∑ i ∈ C, arc (foldGraph G R c) (.inl x) (.inr i) ≤ ∑ y ∈ R, arc G x y := by
  classical
  let K := foldGraph G R c
  have hs : (C.filter fun i => K.Adj (.inl x) (.inr i)) ⊆ (R.filter (G.Adj x)).image c := by
    intro i hi
    obtain ⟨y,hy,hxy,e⟩ := (mem_filter.mp hi).2
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩,e⟩
  have hh := (card_le_card hs).trans card_image_le
  simpa only [arc,sum_boole,Nat.cast_id,K] using hh

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
lemma sum_reverse (S T : Finset V) :
    ∑ x ∈ S, ∑ y ∈ T, arc G x y = ∑ y ∈ T, ∑ x ∈ S, arc G y x := by
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => arc_symm G x y

omit [Fintype V] [DecidableRel G.Adj] in
lemma mass_union (S T : Finset V) (hd : Disjoint S T) :
    mass G (S ∪ T) = mass G S + mass G T + 2 * ∑ x ∈ S, ∑ y ∈ T, arc G x y := by
  unfold mass
  simp only [sum_union hd,sum_add_distrib]
  rw [sum_reverse G T S]
  omega

lemma mass_sum {U W : Type} (K : SimpleGraph (U ⊕ W)) (S : Finset (U ⊕ W)) :
    mass K S = mass K (S.toLeft.map .inl) + mass K (S.toRight.map .inr) +
      2 * ∑ x ∈ S.toLeft, ∑ y ∈ S.toRight, arc K (.inl x) (.inr y) := by
  have h : ∀ f : U ⊕ W → ℕ, ∑ x ∈ S, f x =
      (∑ x ∈ S.toLeft, f (.inl x)) + ∑ y ∈ S.toRight, f (.inr y) := by
    intro f
    conv_lhs => rw [← S.toLeft_disjSum_toRight,sum_disjSum]
  have hrev : (∑ y ∈ S.toRight, ∑ x ∈ S.toLeft, arc K (.inr y) (.inl x)) =
      ∑ x ∈ S.toLeft, ∑ y ∈ S.toRight, arc K (.inl x) (.inr y) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => arc_symm K _ _
  unfold mass
  simp only [h,sum_add_distrib,sum_map,Function.Embedding.inl_apply,Function.Embedding.inr_apply]
  omega

omit [Fintype V] [DecidableRel G.Adj] in
lemma fold_lift (R : Finset V) (c : V → Fin 4) (S : Finset (Exterior R ⊕ Fin 4)) :
    ∃ T : Finset V, R ⊆ T ∧ T.card = R.card + S.toLeft.card ∧
      T = S.toLeft.map (Function.Embedding.subtype _) ∪ R ∧
      mass (foldGraph G R c) S + mass G R ≤
        mass G T + S.toRight.card * (S.toRight.card - 1) := by
  let K := foldGraph G R c
  let X := S.toLeft.map (Function.Embedding.subtype _)
  have hd : Disjoint X R := by
    apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.2
  refine ⟨X ∪ R,subset_union_right,by rw [card_union_of_disjoint hd,add_comm]; simp [X],rfl,?_⟩
  have hL : mass K (S.toLeft.map .inl) = mass G X := by
    simp only [mass,X,sum_map,Function.Embedding.inl_apply,Function.Embedding.coe_subtype]
    rfl
  have hR := mass_bound K (S.toRight.map .inr)
  rw [card_map] at hR
  have hC : (∑ x ∈ S.toLeft, ∑ i ∈ S.toRight, arc K (.inl x) (.inr i)) ≤
      ∑ x ∈ X, ∑ y ∈ R, arc G x y := by
    unfold X
    rw [sum_map]
    exact sum_le_sum fun x _ => fold_cross G R c x S.toRight
  change mass K S + _ ≤ _
  rw [mass_sum K S,hL,mass_union G X R hd]
  omega


lemma small_mass {U : Type} (K : SimpleGraph U) (S : Finset U)
    (hp : 0 < S.card) (hl : S.card ≤ 4) :
    4 * mass K S + 18 ≤ 18 * S.card := by
  have := mass_bound K S
  generalize S.card = n at *
  interval_cases n <;> omega

omit [DecidableRel G.Adj] in
lemma fold_block (h : MinimalBad G) (R : Finset V) (hr : 5 ≤ R.card)
    (c : V → Fin 4) (hcr : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y) :
    ∃ S : Finset (Exterior R ⊕ Fin 4), 5 ≤ S.card ∧
      18 * S.card ≤ 4 * mass (foldGraph G R c) S + 10 ∧ 0 < S.toRight.card := by
  classical
  let K := foldGraph G R c
  have hsmall : Fintype.card (Exterior R ⊕ Fin 4) < Fintype.card V := by
    rw [Fintype.card_sum,Fintype.card_fin]
    have he : Fintype.card (Exterior R) = Fintype.card V - R.card := by
      unfold Exterior
      rw [Fintype.card_subtype_compl (fun x => x ∈ R),Fintype.card_coe]
    have := R.card_le_univ
    omega
  obtain ⟨S,hs,hm,hs'⟩ := small_block G h K hsmall (fold_uncolorable G h.1.1 R c hcr)
  have hp : 0 < S.toRight.card := by
    by_contra! hz
    obtain ⟨d,hd⟩ := outside G h.1.1 (show R.Nonempty from card_pos.mp (by omega))
    have no : ∀ i, Sum.inr i ∉ S := fun i hi =>
      (Nat.not_lt_of_ge hz) (card_pos.mpr ⟨i,mem_toRight.mpr hi⟩)
    apply hs'
    refine ⟨Sum.elim (fun x => d x.val) (fun _ => 0),?_⟩
    rintro (x | i) hx (y | j) hy hxy
    · exact hd x x.property y y.property hxy
    · exact (no j hy).elim
    · exact (no i hx).elim
    · exact (no i hx).elim
  exact ⟨S,hs,hm,hp⟩

omit [DecidableRel G.Adj] in
lemma extension (h : MinimalBad G) (R : Finset V) (hr : 5 ≤ R.card) (hn : R ≠ univ) :
    ∃ T : Finset V, R ⊂ T ∧
      18 * T.card + 4 * mass G R + 8 ≤ 18 * R.card + 4 * mass G T := by
  classical
  have hc : Rᶜ.Nonempty := by
    by_contra! hh
    exact hn (by simpa using congrArg (fun s : Finset V => sᶜ) hh)
  obtain ⟨c,hc'⟩ := outside G h.1.1 hc
  have hcr : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y := by
    intro x hx y hy
    exact hc' x (by simpa using hx) y (by simpa using hy)
  let K := foldGraph G R c
  obtain ⟨S,hs,hm,hp⟩ := fold_block G h R hr c hcr
  change 18 * S.card ≤ 4 * mass K S + 10 at hm
  have hl : S.toRight.card ≤ 4 := by simpa using S.toRight.card_le_univ
  have hcard : S.toLeft.card + S.toRight.card = S.card := card_toLeft_add_card_toRight
  have hb : 4 * (S.toRight.card * (S.toRight.card - 1)) + 18 ≤ 18 * S.toRight.card := by
    generalize S.toRight.card = n at hp hl ⊢
    interval_cases n <;> decide
  obtain ⟨T,hsub,ht,_,hc''⟩ := fold_lift G R c S
  change mass K S + _ ≤ _ at hc''
  refine ⟨T,⟨hsub,fun e => ?_⟩,by omega⟩
  have := card_le_card e
  omega

omit [DecidableRel G.Adj] in
lemma proper_bound (h : MinimalBad G) (R : Finset V) (hr : R.Nonempty) (hn : R ≠ univ) :
    4 * mass G R + 14 ≤ 18 * R.card := by
  classical
  by_contra! he
  let F : Finset (Finset V) := univ.filter fun T =>
    T.Nonempty ∧ T ≠ univ ∧ 18 * T.card < 4 * mass G T + 14
  have hmem : R ∈ F := mem_filter.mpr ⟨mem_univ _,hr,hn,he⟩
  obtain ⟨T,_,hm⟩ := F.exists_le_maximal hmem
  obtain ⟨ht,ht',ht''⟩ := (mem_filter.mp hm.prop).2
  have h5 : 5 ≤ T.card := by
    by_contra! h4
    have := small_mass G T (card_pos.mpr ht) (by omega)
    omega
  obtain ⟨U,hu,hb⟩ := extension G h T h5 ht'
  have hneq : U ≠ univ := by
    rintro rfl
    have hv : mass G univ = 2 * G.edgeSet.ncard := arc_sum G
    have hh := h.1.2.2
    rw [card_univ,hv] at hb
    omega
  exact hu.2 (hm.le_of_ge (mem_filter.mpr ⟨mem_univ _,ht.mono hu.1,hneq,by omega⟩) hu.1)


omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
lemma fold_missed (R : Finset V) (c : V → Fin 4) (x : Exterior R) (C : Finset (Fin 4))
    (y : V) (hy : y ∈ R) (he : G.Adj x y) (hi : c y ∉ C) :
    ∑ i ∈ C, arc (foldGraph G R c) (.inl x) (.inr i) < ∑ z ∈ R, arc G x z := by
  classical
  let K := foldGraph G R c
  have hs : (C.filter fun i => K.Adj (.inl x) (.inr i)) ⊂ (R.filter (G.Adj x)).image c := by
    constructor
    · intro i h
      obtain ⟨z,hz,hxz,e⟩ := (mem_filter.mp h).2
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hxz⟩,e⟩
    · intro h
      exact hi (mem_filter.mp (h (mem_image_of_mem c (mem_filter.mpr ⟨hy,he⟩)))).1
  have hh := (card_lt_card hs).trans_le card_image_le
  simpa only [arc,sum_boole,Nat.cast_id,K] using hh

omit [DecidableRel G.Adj] in
lemma fold_loss (R : Finset V) (c : V → Fin 4) (S : Finset (Exterior R ⊕ Fin 4))
    (hall : S.toLeft.map (Function.Embedding.subtype _) ∪ R = univ)
    (x : V) (hx : x ∉ R) (y : V) (hy : y ∈ R) (he : G.Adj x y) (hi : c y ∉ S.toRight) :
    mass (foldGraph G R c) S + mass G R + 2 ≤
        mass G univ + S.toRight.card * (S.toRight.card - 1) := by
  let K := foldGraph G R c
  let X := S.toLeft.map (Function.Embedding.subtype _)
  have hd : Disjoint X R := by
    apply Finset.disjoint_left.mpr
    intro a ha
    obtain ⟨z,_,rfl⟩ := mem_map.mp ha
    exact z.2
  have hL : mass K (S.toLeft.map .inl) = mass G X := by
    simp only [mass,X,sum_map,Function.Embedding.inl_apply,Function.Embedding.coe_subtype]
    rfl
  have hR := mass_bound K (S.toRight.map .inr)
  rw [card_map] at hR
  have hC : (∑ v ∈ S.toLeft, ∑ i ∈ S.toRight, arc K (.inl v) (.inr i)) <
      ∑ v ∈ X, ∑ z ∈ R, arc G v z := by
    unfold X
    rw [sum_map]
    apply sum_lt_sum (fun v _ => fold_cross G R c v S.toRight)
    have hx' : x ∈ X := (mem_union.mp (show x ∈ X ∪ R by rw [hall]; simp)).resolve_right hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx'
    exact ⟨v,hv,fold_missed G R c v _ y hy he hi⟩
  have hu := mass_union G X R hd
  rw [hall] at hu
  change mass K S + _ + 2 ≤ _
  rw [mass_sum K S,hL,hu]
  omega

omit [DecidableRel G.Adj] in
lemma monochrome (h : MinimalBad G) (R : Finset V) (hr : 5 ≤ R.card)
    (hd : 18 * R.card ≤ 4 * mass G R + 18)
    (c : V → Fin 4) (hcr : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y) :
    ∃ i, ∀ x ∉ R, ∀ y ∈ R, G.Adj x y → c y = i := by
  classical
  obtain ⟨S,hs,hm,hp⟩ := fold_block G h R hr c hcr
  have hl : S.toRight.card ≤ 4 := by simpa using S.toRight.card_le_univ
  have hcard : S.toLeft.card + S.toRight.card = S.card := card_toLeft_add_card_toRight
  have hb : 4 * (S.toRight.card * (S.toRight.card - 1)) + 18 ≤ 18 * S.toRight.card := by
    generalize S.toRight.card = n at hp hl ⊢
    interval_cases n <;> decide
  obtain ⟨T,hsub,ht,heq,hc⟩ := fold_lift G R c S
  have hu : T = univ := by
    by_contra hh
    have hp' := proper_bound G h T ((card_pos.mp (by omega : 0 < R.card)).mono hsub) hh
    omega
  rw [hu,card_univ] at ht
  rw [hu] at hc
  have hv : mass G univ = 2 * G.edgeSet.ncard := arc_sum G
  have hh := h.1.2.2
  have hone : S.toRight.card = 1 := by
    by_contra! hne
    have hb' : 4 * (S.toRight.card * (S.toRight.card - 1)) + 24 ≤ 18 * S.toRight.card := by
      generalize S.toRight.card = n at hp hl hne ⊢
      interval_cases n <;> first | contradiction | decide
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hone
  refine ⟨i,?_⟩
  intro x hx y hy he
  by_contra hne
  have hmiss : c y ∉ S.toRight := by simpa [hi] using hne
  have hd' := fold_loss G R c S (heq.symm.trans hu) x hx y hy he hmiss
  omega


omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
lemma plus_edge_bound (S : Finset V) (a b : V) :
    mass (G ⊔ SimpleGraph.edge a b) S ≤ mass G S + 2 := by
  classical
  let E := G ⊔ SimpleGraph.edge a b
  let d (x y : V) : ℕ := if x = y then 1 else 0
  have hd (y : V) : ∑ x ∈ S, d x y ≤ 1 := by
    simp only [d,sum_ite_eq']
    split <;> simp
  have he : ∀ x y, arc E x y ≤ arc G x y + d x a * d y b + d x b * d y a := by
    intro x y
    by_cases hx : E.Adj x y
    · have h := hx
      rw [show E = G ⊔ SimpleGraph.edge a b from rfl,sup_adj,edge_adj] at h
      rcases h with h | ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩
      · simp only [arc,if_pos h,if_pos hx]; omega
      · simp only [arc,if_pos hx,d,if_pos rfl,mul_one]; omega
      · simp only [arc,if_pos hx,d,if_pos rfl,mul_one]; omega
    · simp only [arc,if_neg hx,Nat.zero_le]
  have hn := sum_le_sum (s := S) (fun x _ => sum_le_sum (s := S) (fun y _ => he x y))
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at hn
  have h1 := Nat.mul_le_mul (hd a) (hd b)
  have h2 := Nat.mul_le_mul (hd b) (hd a)
  unfold mass
  change (∑ x ∈ S, ∑ y ∈ S, arc E x y) ≤ _
  omega

omit [DecidableRel G.Adj] in
lemma forced_pair_set (h : MinimalBad G) (R : Finset V) (hn : R ≠ univ)
    (a b : ↥R) (hab : a ≠ b)
    (hf : ∀ c : V → Fin 4, (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y) → c a = c b) :
    ∃ T : Finset V, T ⊆ R ∧ 5 ≤ T.card ∧ 18 * T.card ≤ 4 * mass G T + 18 ∧
      (∀ c : V → Fin 4, (∀ x ∈ T, ∀ y ∈ T, G.Adj x y → c x ≠ c y) → c a = c b) := by
  classical
  let J := G.induce (R : Set V)
  let K := J ⊔ SimpleGraph.edge a b
  have hnc : ¬ K.Colorable 4 := by
    rintro ⟨c⟩
    let f : V → Fin 4 := fun x => if hx : x ∈ R then c ⟨x,hx⟩ else 0
    have hv : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → f x ≠ f y := by
      intro x hx y hy hxy
      simp only [f,hx,hy,dite_true]
      exact c.valid (show K.Adj ⟨x,hx⟩ ⟨y,hy⟩ from Or.inl hxy)
    have he := hf f hv
    simp only [f,a.property,b.property,dite_true,Subtype.coe_eta] at he
    exact c.valid (show K.Adj a b from Or.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hab⟩)) he
  have hw : Fintype.card ↥R < Fintype.card V := by
    rw [Fintype.card_coe,← card_univ]
    exact card_lt_card (ssubset_univ_iff.mpr hn)
  obtain ⟨S,hs,hm,hu⟩ := small_block G h K hw hnc
  let T := S.map (Function.Embedding.subtype _)
  have ht : T ⊆ R := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_map.mp hx
    exact v.property
  have hct : T.card = S.card := card_map _
  have hmg : mass G T = mass J S := by
    simp only [mass,T,sum_map,Function.Embedding.coe_subtype]
    rfl
  have hme : mass K S ≤ mass J S + 2 := plus_edge_bound J S a b
  refine ⟨T,ht,by omega,by omega,?_⟩
  intro c hc
  by_contra he
  apply hu
  refine ⟨fun x => c x.val,?_⟩
  intro x hx y hy hxy
  rcases (sup_adj ..).mp hxy with hxy' | hxy'
  · exact hc x (mem_map.mpr ⟨x,hx,rfl⟩) y (mem_map.mpr ⟨y,hy,rfl⟩) hxy'
  · rcases ((edge_adj ..).mp hxy').1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact he
    · exact Ne.symm he


def Away (x y : V) := (G.neighborFinset x).erase y

lemma away_card {x y : V} (hx : x ∈ low G) (he : G.Adj x y) :
    (Away G x y).card = 3 := by
  unfold Away
  rw [card_erase_of_mem ((G.mem_neighborFinset x y).mpr he),card_neighborFinset_eq_degree,
    low_degree G hx]

lemma away_out {x y z : V} (h : z ∈ Away G x y) : z ∉ ({x,y} : Finset V) := by
  obtain ⟨h1,h2⟩ := mem_erase.mp h
  have := ((G.mem_neighborFinset x z).mp h2).ne.symm
  simp [this,h1]

lemma pair_extension (hc : Critical G) {x y : V} (he : G.Adj x y)
    (c : V → Fin 4) (hv : ∀ a ∉ ({x,y} : Finset V), ∀ b ∉ ({x,y} : Finset V),
      G.Adj a b → c a ≠ c b)
    (i j : Fin 4) (hi : i ∉ (Away G x y).image c) (hj : j ∉ (Away G y x).image c) :
    i = j := by
  by_contra hij
  let f := fun a => if a = x then i else if a = y then j else c a
  have hf : ∀ a ∉ ({x,y} : Finset V), f a = c a := by
    intro a ha
    simp only [mem_insert,mem_singleton,not_or] at ha
    simp [f,ha.1,ha.2]
  have hx : ∀ b, G.Adj x b → f x ≠ f b := by
    intro b hb
    by_cases h : b = y
    · subst b; simpa [f,he.ne.symm] using hij
    have hh : b ∈ Away G x y := mem_erase.mpr ⟨h,(G.mem_neighborFinset x b).mpr hb⟩
    rw [hf b (away_out G hh),show f x = i by simp [f]]
    exact fun e => hi (mem_image.mpr ⟨b,hh,e.symm⟩)
  have hy : ∀ b, G.Adj y b → f y ≠ f b := by
    intro b hb
    by_cases h : b = x
    · subst b; exact (hx y he).symm
    have hh : b ∈ Away G y x := mem_erase.mpr ⟨h,(G.mem_neighborFinset y b).mpr hb⟩
    have h' : b ∉ ({x,y} : Finset V) := by simp [h,hb.ne.symm]
    rw [hf b h',show f y = j by simp [f,he.ne.symm]]
    exact fun e => hj (mem_image.mpr ⟨b,hh,e.symm⟩)
  apply hc.1
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro a b hab
  by_cases ha : a ∈ ({x,y} : Finset V)
  · simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hx b hab
    · exact hy b hab
  by_cases hb : b ∈ ({x,y} : Finset V)
  · simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact (hx a hab.symm).symm
    · exact (hy a hab.symm).symm
  rw [hf a ha,hf b hb]
  exact hv a ha b hb hab

omit [Fintype V] [DecidableEq V] in
lemma missing {A : Finset V} (h : A.card = 3) (c : V → Fin 4) :
    ∃ i, i ∉ A.image c := by
  have hi : (A.image c).card ≤ A.card := card_image_le
  by_contra! hn
  have he : A.image c = univ := eq_univ_of_forall hn
  rw [he,card_univ,Fintype.card_fin] at hi
  omega

lemma pair_colors (hc : Critical G) {x y : V} (hx : x ∈ low G) (hy : y ∈ low G)
    (he : G.Adj x y) (c : V → Fin 4)
    (hv : ∀ a ∉ ({x,y} : Finset V), ∀ b ∉ ({x,y} : Finset V), G.Adj a b → c a ≠ c b) :
    (Away G x y).image c = (Away G y x).image c ∧ Set.InjOn c (Away G x y) := by
  obtain ⟨i,hi⟩ := missing (away_card G hx he) c
  obtain ⟨j,hj⟩ := missing (away_card G hy he.symm) c
  have h := pair_extension G hc he c hv
  have e := h i j hi hj
  subst j
  have h1 : (Away G x y).image c = univ.erase i := by
    ext k
    simp only [mem_erase,mem_univ,and_true]
    exact ⟨fun hk heq => hi (heq ▸ hk),fun hne => Classical.byContradiction fun hn => hne (h k i hn hj)⟩
  have h2 : (Away G y x).image c = univ.erase i := by
    ext k
    simp only [mem_erase,mem_univ,and_true]
    exact ⟨fun hk heq => hj (heq ▸ hk),fun hne => Classical.byContradiction fun hn => hne (h i k hi hn).symm⟩
  refine ⟨h1.trans h2.symm,card_image_iff.mp ?_⟩
  rw [h1,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,away_card G hx he]

def DenseProper : Prop :=
  ∃ T : Finset V, T ≠ univ ∧ 5 ≤ T.card ∧ 18 * T.card ≤ 4 * mass G T + 18

lemma shared_neighbors (h : MinimalBad G) (hd : ¬ DenseProper G)
    {x y : V} (hx : x ∈ low G) (hy : y ∈ low G) (he : G.Adj x y)
    (hc : 2 ≤ (Away G x y ∩ Away G y x).card) : Away G x y = Away G y x := by
  classical
  let X := Away G x y
  let Y := Away G y x
  have hX : X.card = 3 := away_card G hx he
  have hY : Y.card = 3 := away_card G hy he.symm
  by_contra hne
  have hn : ¬ X ⊆ Y := fun hs => hne (eq_of_subset_of_card_le hs (le_of_eq (hY.trans hX.symm)))
  obtain ⟨u,hu,hnu⟩ := not_subset.mp hn
  have hny : ¬ Y ⊆ X := fun hs => hne (eq_of_subset_of_card_le hs (le_of_eq (hX.trans hY.symm))).symm
  obtain ⟨v,hv,hnv⟩ := not_subset.mp hny
  have hyc : (Y \ X).card ≤ 1 := by
    have hh := card_sdiff_add_card_inter Y X
    rw [inter_comm] at hh
    change 2 ≤ (X ∩ Y).card at hc
    omega
  let R := ({x,y} : Finset V)ᶜ
  have hr : R ≠ univ := by
    intro heq
    have : x ∈ R := heq.symm ▸ mem_univ x
    exact (mem_compl.mp this) (mem_insert_self _ _)
  have hur : u ∈ R := mem_compl.mpr (away_out G hu)
  have hvr : v ∈ R := mem_compl.mpr (by rw [pair_comm]; exact away_out G hv)
  have huv : (⟨u,hur⟩ : ↥R) ≠ ⟨v,hvr⟩ := fun e => hnv ((show u = v from congrArg Subtype.val e) ▸ hu)
  apply hd
  have hf : ∀ c : V → Fin 4, (∀ a ∈ R, ∀ b ∈ R, G.Adj a b → c a ≠ c b) → c u = c v := by
    intro c hv'
    obtain ⟨heq,hin⟩ := pair_colors G h.1.1 hx hy he c
      (fun a ha b hb => hv' a (mem_compl.mpr ha) b (mem_compl.mpr hb))
    have hcy : c u ∈ Y.image c := by rw [← show X.image c = Y.image c from heq]; exact mem_image_of_mem c hu
    obtain ⟨w,hw,hwu⟩ := mem_image.mp hcy
    have hnw : w ∉ X := fun h' => hnu ((hin h' hu hwu) ▸ hw)
    have hwv : w = v := card_le_one_iff.mp hyc (mem_sdiff.mpr ⟨hw,hnw⟩)
      (mem_sdiff.mpr ⟨hv,hnv⟩)
    exact hwu.symm.trans (congrArg c hwv)
  obtain ⟨T,ht,h5,hp,_⟩ := forced_pair_set G h R hr _ _ huv hf
  exact ⟨T,fun e => hr (Subset.antisymm (subset_univ R) (show univ ⊆ R by rw [← e]; exact ht)),h5,hp⟩

def DistinctLow : Prop :=
  ∀ x ∈ low G, ∀ y ∈ low G, G.Adj x y → Away G x y ≠ Away G y x

def LowInClique : Prop :=
  ∀ x ∈ low G, ∀ y ∈ low G, G.Adj x y →
    ∃ Q : Finset V, Q.card = 3 ∧ G.IsClique Q ∧ ∀ z ∈ Q, G.Adj x z

lemma local_of_structure (h : MinimalBad G) (hd : ¬ DenseProper G)
    (ht : DistinctLow G) (hc : LowInClique G) : LocalCliques G := by
  intro x hx y hy hxy
  obtain ⟨Q,hq,hcl,hxq⟩ := hc x hx y hy hxy
  refine ⟨Q,hq,hcl,?_⟩
  intro z hz
  have he := hxq z hz
  refine ⟨he,fun hzl => ht x hx z hzl he (shared_neighbors G h hd hx hzl he ?_)⟩
  have hs : Q.erase z ⊆ Away G x z ∩ Away G z x := by
    intro w hw
    obtain ⟨hwz,hw'⟩ := mem_erase.mp hw
    have he' := hxq w hw'
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨hwz,(G.mem_neighborFinset x w).mpr he'⟩,
      mem_erase.mpr ⟨he'.ne.symm,(G.mem_neighborFinset z w).mpr (hcl hz hw' hwz.symm)⟩⟩
  have hh := card_le_card hs
  rw [card_erase_of_mem hz,hq] at hh
  exact hh

theorem of_structure
    (step : ∀ (U : Type) [Fintype U] [DecidableEq U] (J : SimpleGraph U)
      [DecidableRel J.Adj], MinimalBad J → ¬ DenseProper J ∧ DistinctLow J ∧ LowInClique J) :
    OMA.R_opg_the_borodin_kostochka_conjecture_R3.H1 := by
  apply of_local_cliques
  intro U i d J r h
  obtain ⟨hd,ht,hc⟩ := step U J h
  exact local_of_structure J h hd ht hc


abbrev Hue := Fin 4

def Paint {U : Type} (J : SimpleGraph U) (a b : U) (c : U → Hue) :=
  ∀ u v, J.Adj u v → s(u,v) ≠ s(a,b) → c u ≠ c v

def Flexible {U : Type} (J : SimpleGraph U) (a b : U) :=
  ∀ d u v : U, u ≠ v → u ≠ d → v ≠ d → ∃ c : U → Hue, c u ≠ c v ∧
    ∀ i j, i ≠ d → j ≠ d → J.Adj i j → s(i,j) ≠ s(a,b) → c i ≠ c j

def TripleFree {U : Type} (J : SimpleGraph U) :=
  ∀ a b w : U, J.Adj a b → w ≠ a → w ≠ b → Flexible J a b →
    ∀ c, Paint J a b c → ∃ d, Paint J a b d ∧ d w ≠ d a

private lemma align {i j k l : Hue} (h : i ≠ j) (h' : k ≠ l) :
    ∃ e : Equiv.Perm Hue, e i = k ∧ e j = l := by
  let f := Equiv.swap i k
  have hi : f i = k := Equiv.swap_apply_left _ _
  have hj : f j ≠ k := fun he => h (f.injective (hi.trans he.symm))
  exact ⟨f.trans (Equiv.swap (f j) l), by simp [hi,Equiv.swap_apply_of_ne_of_ne hj.symm h'],
    by simp⟩

section Decomp

variable {M N W : Type} (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
  (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W)
  (hxy : A.Adj x y)
  (hm : ∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m,m') ≠ s(x,y))
  (hn : ∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n')
  (hmn : ∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
    B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S))


include hn hmn in
private lemma split_diff (hb : ¬ B.Colorable 4) (c : W → Hue)
    (hr : ∀ i j, K.Adj (e (.inr i)) (e (.inr j)) → c (e (.inr i)) ≠ c (e (.inr j)))
    (hc : ∀ m n, K.Adj (e (.inl m)) (e (.inr n)) → c (e (.inl m)) ≠ c (e (.inr n))) :
    c (e (.inl x)) ≠ c (e (.inl y)) := by
  classical
  intro he
  let d := fun u : N => if h : u ≠ z then c (e (.inr ⟨u,h⟩)) else c (e (.inl x))
  have hd (u : N) (hu : B.Adj z u) : d z ≠ d u := by
    let n : {n // n ≠ z} := ⟨u,hu.ne.symm⟩
    simp only [d,dif_neg (not_not.mpr (rfl : z = z)),dif_pos hu.ne.symm]
    by_cases hs : u ∈ S
    · exact hc x n ((hmn x n).mpr ⟨hu,.inl ⟨rfl,hs⟩⟩)
    · rw [he]
      exact hc y n ((hmn y n).mpr ⟨hu,.inr ⟨rfl,hs⟩⟩)
  apply hb
  refine ⟨SimpleGraph.Coloring.mk d ?_⟩
  intro u v huv
  by_cases hu : u = z
  · subst u; exact hd v huv
  by_cases hv : v = z
  · subst v; exact (hd u huv.symm).symm
  simp only [d,dif_pos hu,dif_pos hv]
  exact hr _ _ ((hn ⟨u,hu⟩ ⟨v,hv⟩).mpr huv)

include hm hn hmn in
private lemma comp_ncol (ha : ¬ A.Colorable 4) (hb : ¬ B.Colorable 4) : ¬ K.Colorable 4 := by
  rintro ⟨c⟩
  have he := split_diff B K x y z S e hn hmn hb c (fun _ _ h => c.valid h) (fun _ _ h => c.valid h)
  apply ha
  refine ⟨SimpleGraph.Coloring.mk (fun u => c (e (.inl u))) ?_⟩
  intro u v huv
  by_cases h : s(u,v) = s(x,y)
  · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact he
    · exact he.symm
  exact c.valid ((hm u v).mpr ⟨huv,h⟩)

private lemma neRL (n : {n // n ≠ z}) (m : M) : e (.inr n) ≠ e (.inl m) := by simp

private lemma pairL {a b i j : M} :
    s(e (.inl i),e (.inl j)) = s(e (.inl a),e (.inl b)) ↔ s(i,j) = s(a,b) := by simp

include hm hmn in
private lemma splice {a b : M} (d : M → Hue) (hd : Paint A a b d)
    (c : W → Hue) (hx : c (e (.inl x)) = d x) (hy : c (e (.inl y)) = d y)
    (hr : ∀ i j, K.Adj (e (.inr i)) (e (.inr j)) → c (e (.inr i)) ≠ c (e (.inr j)))
    (hc : ∀ m n, K.Adj (e (.inl m)) (e (.inr n)) → c (e (.inl m)) ≠ c (e (.inr n))) :
    ∃ f, Paint K (e (.inl a)) (e (.inl b)) f ∧ (∀ i, f (e (.inl i)) = d i) ∧ ∀ j, f (e (.inr j)) = c (e (.inr j)) := by
  let f := fun u => Sum.elim d (fun n => c (e (.inr n))) (e.symm u)
  have fl (i) : f (e (.inl i)) = d i := by simp [f]
  have fr (i) : f (e (.inr i)) = c (e (.inr i)) := by simp [f]
  have fc (i j) (h : K.Adj (e (.inl i)) (e (.inr j))) : f (e (.inl i)) ≠ f (e (.inr j)) := by
    rw [fl,fr]
    have ht := hc i j h
    rcases ((hmn i j).mp h).2 with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rwa [← hx]
    · rwa [← hy]
  refine ⟨f,?_,fl,fr⟩
  intro u v h he
  obtain ⟨i | i,rfl⟩ := e.surjective u
  all_goals obtain ⟨j | j,rfl⟩ := e.surjective v
  · rw [fl,fl]
    exact hd i j ((hm i j).mp h).1 (fun hh => he ((pairL z e).mpr hh))
  · exact fc i j h
  · exact (fc j i h.symm).symm
  · rw [fr,fr]; exact hr i j h

include hm hn hmn in
private lemma flex_left (hb : ¬ B.Colorable 4) (a b : M)
    (hf : Flexible K (e (.inl a)) (e (.inl b))) : Flexible A a b := by
  intro d u v huv hu hv
  obtain ⟨c,hc,h⟩ := hf (e (.inl d)) (e (.inl u)) (e (.inl v)) (by simpa) (by simpa) (by simpa)
  refine ⟨fun i => c (e (.inl i)),hc,?_⟩
  intro i j hi hj hij he
  by_cases hp : s(i,j) = s(x,y)
  · have hxd : x ≠ d ∧ y ≠ d := by
      rcases Sym2.eq_iff.mp hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all only [ne_eq,not_false_eq_true,and_self]
    have hs := split_diff B K x y z S e hn hmn hb c
      (fun i j h' => h _ _ (neRL z e i d) (neRL z e j d) h' (by simp))
      (fun m n h' => h _ _ (by
        rcases ((hmn m n).mp h').2 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [hxd.1,hxd.2])
        (neRL z e n d) h' (by simp))
    rcases Sym2.eq_iff.mp hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hs
    · exact hs.symm
  exact h _ _ (by simpa) (by simpa) ((hm i j).mpr ⟨hij,hp⟩) (fun hh => he ((pairL z e).mp hh))
end Decomp
end BK5

namespace BK5

private lemma hue_avoid2 (i j : Hue) : ∃ k : Hue, k ≠ i ∧ k ≠ j := by
  revert i j; decide

private lemma hue_avoid3 (i j k : Hue) : ∃ l : Hue, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  revert i j k; decide

private lemma paint_eq {U : Type} (J : SimpleGraph U) (hn : ¬ J.Colorable 4)
    {a b : U} {c : U → Hue} (hc : Paint J a b c) : c a = c b := by
  by_contra hne
  apply hn
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro u v huv
  by_cases h : s(u, v) = s(a, b)
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact Ne.symm hne
  · exact hc u v huv h

private lemma paint_perm {U : Type} (J : SimpleGraph U) {a b : U} {c : U → Hue}
    (hc : Paint J a b c) (π : Equiv.Perm Hue) : Paint J a b (fun u => π (c u)) :=
  fun u v huv hne => π.injective.ne (hc u v huv hne)

private lemma paint_symm {U : Type} (J : SimpleGraph U) {a b : U} {c : U → Hue}
    (hc : Paint J a b c) : Paint J b a c :=
  fun u v huv hne => hc u v huv (fun h => hne (h.trans Sym2.eq_swap))

private lemma flex_symm {U : Type} (J : SimpleGraph U) {a b : U}
    (hf : Flexible J a b) : Flexible J b a := by
  intro d u v huv hud hvd
  obtain ⟨c, huv, hc⟩ := hf d u v huv hud hvd
  exact ⟨c, huv, fun i j hid hjd hij hne => hc i j hid hjd hij (fun h => hne (h.trans Sym2.eq_swap))⟩

private lemma exists_ne_two {M : Type} (A : SimpleGraph M) (ha : ¬ A.Colorable 4) (x y : M) :
    ∃ m : M, m ≠ x ∧ m ≠ y := by
  classical
  by_contra! hall
  apply ha
  refine ⟨SimpleGraph.Coloring.mk (fun m => if m = x then 0 else 1) ?_⟩
  intro u v huv
  have hne : u ≠ v := huv.ne
  by_cases hu : u = x <;> by_cases hv : v = x
  · exact (hne (hu.trans hv.symm)).elim
  · simp [hu, hv]
  · simp [hu, hv]
  · exact (hne ((hall u hu).trans (hall v hv).symm)).elim

section DecompMore

variable {M N W : Type} (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
  (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W)
  (hxy : A.Adj x y)
  (hm : ∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m,m') ≠ s(x,y))
  (hn : ∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n')
  (hmn : ∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
    B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S))

private lemma pairR {a b i j : {n : N // n ≠ z}} :
    s(e (.inr i), e (.inr j)) = s(e (.inr a), e (.inr b)) ↔ s(i.val, j.val) = s(a.val, b.val) := by
  simp [Subtype.ext_iff]

include hm hn hmn in
private lemma left_paint (hb : ¬ B.Colorable 4) {a b : M} {c : W → Hue}
    (hc : Paint K (e (.inl a)) (e (.inl b)) c) :
    c (e (.inl x)) ≠ c (e (.inl y)) ∧ Paint A a b (fun m => c (e (.inl m))) := by
  have hdiff : c (e (.inl x)) ≠ c (e (.inl y)) :=
    split_diff B K x y z S e hn hmn hb c
      (fun i j hij => hc _ _ hij (by simp))
      (fun m n h' => hc _ _ h' (by simp))
  refine ⟨hdiff, fun u v huv hne => ?_⟩
  by_cases hp : s(u, v) = s(x, y)
  · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdiff
    · exact hdiff.symm
  · exact hc _ _ ((hm u v).mpr ⟨huv, hp⟩) (fun hh => hne ((pairL z e).mp hh))

include hxy hm hn hmn in
private lemma comp_triple_left_left (hb : ¬ B.Colorable 4) (htfA : TripleFree A)
    {a b w : M} (hab : K.Adj (e (.inl a)) (e (.inl b)))
    (hwa : w ≠ a) (hwb : w ≠ b) (hf : Flexible K (e (.inl a)) (e (.inl b)))
    (c : W → Hue) (hc : Paint K (e (.inl a)) (e (.inl b)) c) :
    ∃ f, Paint K (e (.inl a)) (e (.inl b)) f ∧ f (e (.inl w)) ≠ f (e (.inl a)) := by
  obtain ⟨habA, hne_xy⟩ := (hm a b).mp hab
  obtain ⟨hdiff, hcA⟩ := left_paint A B K x y z S e hm hn hmn hb hc
  have hfA := flex_left A B K x y z S e hm hn hmn hb a b hf
  obtain ⟨d, hd, hdw⟩ := htfA a b w habA hwa hwb hfA _ hcA
  have hdxy : d x ≠ d y := hd x y hxy hne_xy.symm
  obtain ⟨π, hπx, hπy⟩ := align hdxy hdiff
  obtain ⟨f, hfP, hfl, _⟩ := splice A B K x y z S e hm hmn (fun m => π (d m)) (paint_perm A hd π) c
    hπx.symm hπy.symm
    (fun i j hij => hc _ _ hij (by simp))
    (fun m n h' => hc _ _ h' (by simp))
  refine ⟨f, hfP, ?_⟩
  rw [hfl w, hfl a]
  exact π.injective.ne hdw

include hxy hm hn hmn in
private lemma comp_triple_left_right (ha : ¬ A.Colorable 4) (hb : ¬ B.Colorable 4)
    (htfA : TripleFree A) {a b : M} {n0 : {n : N // n ≠ z}}
    (hab : K.Adj (e (.inl a)) (e (.inl b))) (hf : Flexible K (e (.inl a)) (e (.inl b)))
    (c : W → Hue) (hc : Paint K (e (.inl a)) (e (.inl b)) c) :
    ∃ f, Paint K (e (.inl a)) (e (.inl b)) f ∧ f (e (.inr n0)) ≠ f (e (.inl a)) := by
  classical
  by_cases halready : c (e (.inr n0)) ≠ c (e (.inl a))
  · exact ⟨c, hc, halready⟩
  push Not at halready
  obtain ⟨habA, hne_xy⟩ := (hm a b).mp hab
  obtain ⟨hdiff, hcA⟩ := left_paint A B K x y z S e hm hn hmn hb hc
  have hab_eq : c (e (.inl a)) = c (e (.inl b)) := paint_eq A ha hcA
  have hcr : ∀ i j, K.Adj (e (.inr i)) (e (.inr j)) → c (e (.inr i)) ≠ c (e (.inr j)) :=
    fun i j hij => hc _ _ hij (by simp)
  have hcc : ∀ m n, K.Adj (e (.inl m)) (e (.inr n)) → c (e (.inl m)) ≠ c (e (.inr n)) :=
    fun m n h' => hc _ _ h' (by simp)
  by_cases hhit : (a = x ∨ b = x) ∨ (a = y ∨ b = y)
  · obtain ⟨m0, hm0x, hm0y⟩ := exists_ne_two A ha x y
    let p : M := if a = x ∨ b = x then x else y
    have hpm0 : p ≠ m0 := by
      dsimp only [p]; split_ifs <;> [exact hm0x.symm; exact hm0y.symm]
    have hp_col : c (e (.inl p)) = c (e (.inl a)) := by
      dsimp only [p]
      split_ifs with hpx
      · rcases hpx with rfl | rfl
        · rfl
        · exact hab_eq.symm
      · rcases hhit.resolve_left hpx with rfl | rfl
        · rfl
        · exact hab_eq.symm
    obtain ⟨g, hgp, hg⟩ := hf (e (.inl m0)) (e (.inl p)) (e (.inr n0))
      (by simp) (by simpa using hpm0) (neRL z e n0 m0)
    have hgr : ∀ i j, K.Adj (e (.inr i)) (e (.inr j)) → g (e (.inr i)) ≠ g (e (.inr j)) :=
      fun i j hij => hg _ _ (neRL z e i m0) (neRL z e j m0) hij (by simp)
    have hgc : ∀ m n, K.Adj (e (.inl m)) (e (.inr n)) → g (e (.inl m)) ≠ g (e (.inr n)) := by
      intro m n h'
      have hmm0 : e (.inl m) ≠ e (.inl m0) := by
        rcases ((hmn m n).mp h').2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · simpa using hm0x.symm
        · simpa using hm0y.symm
      exact hg _ _ hmm0 (neRL z e n m0) h' (by simp)
    have hgdiff : g (e (.inl x)) ≠ g (e (.inl y)) :=
      split_diff B K x y z S e hn hmn hb g hgr hgc
    obtain ⟨π, hπx, hπy⟩ := align hdiff hgdiff
    have hπp : π (c (e (.inl p))) = g (e (.inl p)) := by
      dsimp only [p]; split_ifs <;> [exact hπx; exact hπy]
    obtain ⟨f, hfP, hfl, hfr⟩ := splice A B K x y z S e hm hmn
      (fun m => π (c (e (.inl m)))) (paint_perm A hcA π) g hπx.symm hπy.symm hgr hgc
    refine ⟨f, hfP, ?_⟩
    rw [hfr n0, hfl a, ← hp_col, hπp]
    exact hgp.symm
  · push Not at hhit
    obtain ⟨⟨hax1, hbx1⟩, ⟨hay1, hby1⟩⟩ := hhit
    have hfA := flex_left A B K x y z S e hm hn hmn hb a b hf
    by_cases hax : c (e (.inl a)) = c (e (.inl x))
    · obtain ⟨d, hd, hdx⟩ := htfA a b x habA (Ne.symm hax1) (Ne.symm hbx1) hfA _ hcA
      obtain ⟨π, hπx, hπy⟩ := align (hd x y hxy hne_xy.symm) hdiff
      obtain ⟨f, hfP, hfl, hfr⟩ := splice A B K x y z S e hm hmn
        (fun m => π (d m)) (paint_perm A hd π) c hπx.symm hπy.symm hcr hcc
      refine ⟨f, hfP, ?_⟩
      rw [hfr n0, hfl a, halready, hax, ← hπx]
      exact π.injective.ne hdx
    · by_cases hay : c (e (.inl a)) = c (e (.inl y))
      · obtain ⟨d, hd, hdy⟩ := htfA a b y habA (Ne.symm hay1) (Ne.symm hby1) hfA _ hcA
        obtain ⟨π, hπx, hπy⟩ := align (hd x y hxy hne_xy.symm) hdiff
        obtain ⟨f, hfP, hfl, hfr⟩ := splice A B K x y z S e hm hmn
          (fun m => π (d m)) (paint_perm A hd π) c hπx.symm hπy.symm hcr hcc
        refine ⟨f, hfP, ?_⟩
        rw [hfr n0, hfl a, halready, hay, ← hπy]
        exact π.injective.ne hdy
      · obtain ⟨l, hlx, hly, hla⟩ :=
          hue_avoid3 (c (e (.inl x))) (c (e (.inl y))) (c (e (.inl a)))
        let π := Equiv.swap (c (e (.inl a))) l
        have hπx : c (e (.inl x)) = π (c (e (.inl x))) :=
          (Equiv.swap_apply_of_ne_of_ne (Ne.symm hax) hlx.symm).symm
        have hπy : c (e (.inl y)) = π (c (e (.inl y))) :=
          (Equiv.swap_apply_of_ne_of_ne (Ne.symm hay) hly.symm).symm
        obtain ⟨f, hfP, hfl, hfr⟩ := splice A B K x y z S e hm hmn
          (fun m => π (c (e (.inl m)))) (paint_perm A hcA π) c hπx hπy hcr hcc
        refine ⟨f, hfP, ?_⟩
        rw [hfr n0, hfl a, halready]
        dsimp only [π]
        rw [Equiv.swap_apply_left]
        exact hla.symm

include hxy hm in
private lemma comp_flex_cross_false (hs : ∃ n ∈ S, B.Adj z n) (ht : ∃ n ∉ S, B.Adj z n)
    (ha : ¬ A.Colorable 4) (m0 : M) (n0 : {n : N // n ≠ z}) :
    ¬ Flexible K (e (.inl m0)) (e (.inr n0)) := by
  intro hf
  obtain ⟨n1, hn1S, hzn1⟩ := hs
  obtain ⟨n2, hn2S, hzn2⟩ := ht
  let s1 : {n : N // n ≠ z} := ⟨n1, hzn1.ne.symm⟩
  let s2 : {n : N // n ≠ z} := ⟨n2, hzn2.ne.symm⟩
  have hs12 : s1 ≠ s2 := fun h => hn2S ((show n1 = n2 from congrArg Subtype.val h) ▸ hn1S)
  have hex : ∃ n' : {n : N // n ≠ z}, n' ≠ n0 := by
    by_cases h1 : s1 = n0
    · exact ⟨s2, fun h2 => hs12 (h1.trans h2.symm)⟩
    · exact ⟨s1, h1⟩
  obtain ⟨n', hn'⟩ := hex
  obtain ⟨g, hgxy, hg⟩ := hf (e (.inr n')) (e (.inl x)) (e (.inl y))
    (by simpa using hxy.ne) (neRL z e n' x).symm (neRL z e n' y).symm
  apply ha
  refine ⟨SimpleGraph.Coloring.mk (fun m => g (e (.inl m))) ?_⟩
  intro u v huv
  by_cases hp : s(u, v) = s(x, y)
  · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hgxy
    · exact hgxy.symm
  · exact hg _ _ (neRL z e n' u).symm (neRL z e n' v).symm ((hm u v).mpr ⟨huv, hp⟩) (by simp)

include hm hn hmn in
private lemma flex_right (ha : ¬ A.Colorable 4) (a b : {n : N // n ≠ z})
    (hf : Flexible K (e (.inr a)) (e (.inr b))) : Flexible B a.val b.val := by
  classical
  intro d0 u v huv hud hvd
  by_cases hd0 : d0 = z
  · subst hd0
    obtain ⟨g, hguv, hg⟩ := hf (e (.inl x)) (e (.inr ⟨u, hud⟩)) (e (.inr ⟨v, hvd⟩))
      (by simpa [Subtype.ext_iff] using huv) (neRL d0 e _ x) (neRL d0 e _ x)
    refine ⟨fun w => if hw : w ≠ d0 then g (e (.inr ⟨w, hw⟩)) else 0,
      by simp [hud, hvd, hguv], ?_⟩
    intro i j hi hj hij hne
    simp only [dif_pos hi, dif_pos hj]
    exact hg _ _ (neRL d0 e _ x) (neRL d0 e _ x) ((hn ⟨i, hi⟩ ⟨j, hj⟩).mpr hij)
      (fun hh => hne ((pairR d0 e).mp hh))
  · let emb : N → W := fun w => if hw : w ≠ z then e (.inr ⟨w, hw⟩) else e (.inl x)
    have emb_inj : Function.Injective emb := by
      intro w1 w2 h
      by_cases h1 : w1 ≠ z <;> by_cases h2 : w2 ≠ z
      · simp only [emb, dif_pos h1, dif_pos h2, EmbeddingLike.apply_eq_iff_eq,
           Sum.inr.injEq, Subtype.mk.injEq] at h
        exact h
      · simp only [emb, dif_pos h1, dif_neg h2] at h
        exact (neRL z e _ x h).elim
      · simp only [emb, dif_neg h1, dif_pos h2] at h
        exact (neRL z e _ x h.symm).elim
      · exact (not_not.mp h1).trans (not_not.mp h2).symm
    have hemb_d0 : emb d0 = e (.inr ⟨d0, hd0⟩) := dif_pos hd0
    obtain ⟨g, hguv, hg⟩ := hf (emb d0) (emb u) (emb v)
      (emb_inj.ne huv) (emb_inj.ne hud) (emb_inj.ne hvd)
    have hgA : Paint A x y (fun m => g (e (.inl m))) := by
      intro m1 m2 hm12 hne_xy
      refine hg _ _ ?_ ?_ ((hm m1 m2).mpr ⟨hm12, hne_xy⟩) (by simp)
      · rw [hemb_d0]; exact (neRL z e _ m1).symm
      · rw [hemb_d0]; exact (neRL z e _ m2).symm
    have hgxy : g (e (.inl x)) = g (e (.inl y)) := paint_eq A ha hgA
    have hgz : ∀ (w : N) (hw : w ≠ z), w ≠ d0 → B.Adj z w → g (emb z) ≠ g (emb w) := by
      intro w hw hwd hzw
      have hez : emb z = e (.inl x) := dif_neg (not_not.mpr rfl)
      have hew : emb w = e (.inr ⟨w, hw⟩) := dif_pos hw
      rw [hez, hew]
      have hwd' : e (.inr ⟨w, hw⟩) ≠ emb d0 := by rw [← hew]; exact emb_inj.ne hwd
      by_cases hws : w ∈ S
      · refine hg _ _ ?_ hwd' ((hmn x ⟨w, hw⟩).mpr ⟨hzw, .inl ⟨rfl, hws⟩⟩) (by simp)
        rw [hemb_d0]; exact (neRL z e _ x).symm
      · rw [hgxy]
        refine hg _ _ ?_ hwd' ((hmn y ⟨w, hw⟩).mpr ⟨hzw, .inr ⟨rfl, hws⟩⟩) (by simp)
        rw [hemb_d0]; exact (neRL z e _ y).symm
    refine ⟨fun w => g (emb w), hguv, ?_⟩
    intro i j hid hjd hij hne
    by_cases hi : i = z
    · subst hi; exact hgz j hij.ne.symm hjd hij
    · by_cases hj : j = z
      · subst hj; exact (hgz i hij.ne hid hij.symm).symm
      · have hei : emb i = e (.inr ⟨i, hi⟩) := dif_pos hi
        have hej : emb j = e (.inr ⟨j, hj⟩) := dif_pos hj
        refine hg _ _ (emb_inj.ne hid) (emb_inj.ne hjd) ?_ ?_
        · rw [hei, hej]; exact (hn ⟨i, hi⟩ ⟨j, hj⟩).mpr hij
        · rw [hei, hej]; exact fun hh => hne ((pairR z e).mp hh)

include hm hn hmn in
private lemma splice_right {a b : {n : N // n ≠ z}} (dA : M → Hue) (hdA : Paint A x y dA)
    (dB : N → Hue) (hdB : Paint B a.val b.val dB) (hx : dA x = dB z) (hy : dA y = dB z) :
    ∃ f, Paint K (e (.inr a)) (e (.inr b)) f ∧
      (∀ i, f (e (.inl i)) = dA i) ∧ ∀ j, f (e (.inr j)) = dB j.val := by
  let f : W → Hue := fun u => Sum.elim dA (fun n => dB n.val) (e.symm u)
  have fl (i) : f (e (.inl i)) = dA i := by simp [f]
  have fr (j) : f (e (.inr j)) = dB j.val := by simp [f]
  have fc (i : M) (j : {n : N // n ≠ z}) (h : K.Adj (e (.inl i)) (e (.inr j))) :
      f (e (.inl i)) ≠ f (e (.inr j)) := by
    rw [fl, fr]
    obtain ⟨hzj, hside⟩ := (hmn i j).mp h
    have hzne : s(z, j.val) ≠ s(a.val, b.val) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact a.property h1.symm
      · exact b.property h1.symm
    have hdz : dB z ≠ dB j.val := hdB z j.val hzj hzne
    rcases hside with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rwa [hx]
    · rwa [hy]
  refine ⟨f, ?_, fl, fr⟩
  intro u v huv hne
  obtain ⟨i | i, rfl⟩ := e.surjective u
  all_goals obtain ⟨j | j, rfl⟩ := e.surjective v
  · rw [fl, fl]
    exact hdA i j ((hm i j).mp huv).1 ((hm i j).mp huv).2
  · exact fc i j huv
  · exact (fc j i huv.symm).symm
  · rw [fr, fr]
    exact hdB i.val j.val ((hn i j).mp huv) (fun hh => hne ((pairR z e).mpr hh))

include hm hn hmn in
private lemma comp_triple_right (ha : ¬ A.Colorable 4) (htfB : TripleFree B)
    {a b : {n : N // n ≠ z}} (hab : K.Adj (e (.inr a)) (e (.inr b)))
    (u3 : W) (h3a : u3 ≠ e (.inr a)) (h3b : u3 ≠ e (.inr b))
    (hf : Flexible K (e (.inr a)) (e (.inr b)))
    (c : W → Hue) (hc : Paint K (e (.inr a)) (e (.inr b)) c) :
    ∃ f, Paint K (e (.inr a)) (e (.inr b)) f ∧ f u3 ≠ f (e (.inr a)) := by
  classical
  have hcA : Paint A x y (fun m => c (e (.inl m))) := fun m1 m2 hm12 hne_xy =>
    hc _ _ ((hm m1 m2).mpr ⟨hm12, hne_xy⟩) (by simp)
  have hcxy : c (e (.inl x)) = c (e (.inl y)) := paint_eq A ha hcA
  let cB : N → Hue := fun w => if hw : w ≠ z then c (e (.inr ⟨w, hw⟩)) else c (e (.inl x))
  have hcBz : ∀ (w : N) (hw : w ≠ z), B.Adj z w → cB z ≠ cB w := by
    intro w hw hzw
    simp only [cB, dif_neg (not_not.mpr rfl), dif_pos hw]
    by_cases hws : w ∈ S
    · exact hc _ _ ((hmn x ⟨w, hw⟩).mpr ⟨hzw, .inl ⟨rfl, hws⟩⟩) (by simp)
    · rw [hcxy]
      exact hc _ _ ((hmn y ⟨w, hw⟩).mpr ⟨hzw, .inr ⟨rfl, hws⟩⟩) (by simp)
  have hcB : Paint B a.val b.val cB := by
    intro u v huv hne
    by_cases hu : u = z
    · subst hu; exact hcBz v huv.ne.symm huv
    · by_cases hv : v = z
      · subst hv; exact (hcBz u huv.ne huv.symm).symm
      · simp only [cB, dif_pos hu, dif_pos hv]
        exact hc _ _ ((hn ⟨u, hu⟩ ⟨v, hv⟩).mpr huv) (fun hh => hne ((pairR z e).mp hh))
  have hfB : Flexible B a.val b.val := flex_right A B K x y z S e hm hn hmn ha a b hf
  have habB : B.Adj a.val b.val := (hn a b).mp hab
  obtain ⟨m | w0, rfl⟩ := e.surjective u3
  · obtain ⟨dB, hdB, hdz⟩ :=
      htfB a.val b.val z habB a.property.symm b.property.symm hfB cB hcB
    by_cases hmx : c (e (.inl m)) = c (e (.inl x))
    · let π := Equiv.swap (c (e (.inl x))) (dB z)
      have hx' : π (c (e (.inl x))) = dB z := Equiv.swap_apply_left _ _
      have hy' : π (c (e (.inl y))) = dB z := by rw [← hcxy]; exact hx'
      obtain ⟨f, hfP, hfl, hfr⟩ := splice_right A B K x y z S e hm hn hmn
        (fun i => π (c (e (.inl i)))) (paint_perm A hcA π) dB hdB hx' hy'
      refine ⟨f, hfP, ?_⟩
      rw [hfl m, hfr a, hmx, hx']
      exact hdz
    · obtain ⟨k, hkz, hka⟩ := hue_avoid2 (dB z) (dB a.val)
      obtain ⟨π, hπx, hπm⟩ := align (Ne.symm hmx) hkz.symm
      have hy' : π (c (e (.inl y))) = dB z := by rw [← hcxy]; exact hπx
      obtain ⟨f, hfP, hfl, hfr⟩ := splice_right A B K x y z S e hm hn hmn
        (fun i => π (c (e (.inl i)))) (paint_perm A hcA π) dB hdB hπx hy'
      refine ⟨f, hfP, ?_⟩
      rw [hfl m, hfr a, hπm]
      exact hka
  · have hwa : w0.val ≠ a.val := Subtype.coe_ne_coe.mpr (by simpa using h3a)
    have hwb : w0.val ≠ b.val := Subtype.coe_ne_coe.mpr (by simpa using h3b)
    obtain ⟨dB, hdB, hdw⟩ := htfB a.val b.val w0.val habB hwa hwb hfB cB hcB
    let π := Equiv.swap (c (e (.inl x))) (dB z)
    have hx' : π (c (e (.inl x))) = dB z := Equiv.swap_apply_left _ _
    have hy' : π (c (e (.inl y))) = dB z := by rw [← hcxy]; exact hx'
    obtain ⟨f, hfP, _, hfr⟩ := splice_right A B K x y z S e hm hn hmn
      (fun i => π (c (e (.inl i)))) (paint_perm A hcA π) dB hdB hx' hy'
    refine ⟨f, hfP, ?_⟩
    rw [hfr w0, hfr a]
    exact hdw

include hxy hm hn hmn in
private lemma comp_triple (hs : ∃ n ∈ S, B.Adj z n) (ht : ∃ n ∉ S, B.Adj z n)
    (ha : ¬ A.Colorable 4) (hb : ¬ B.Colorable 4)
    (htfA : TripleFree A) (htfB : TripleFree B) : TripleFree K := by
  intro u1 u2 u3 h12 h31 h32 hf c hc
  obtain ⟨a | a, rfl⟩ := e.surjective u1
  all_goals obtain ⟨b | b, rfl⟩ := e.surjective u2
  · obtain ⟨w | n0, rfl⟩ := e.surjective u3
    · exact comp_triple_left_left A B K x y z S e hxy hm hn hmn hb htfA h12
        (by simpa using h31) (by simpa using h32) hf c hc
    · exact comp_triple_left_right A B K x y z S e hxy hm hn hmn ha hb htfA h12 hf c hc
  · exact (comp_flex_cross_false A B K x y z S e hxy hm hs ht ha a b hf).elim
  · exact (comp_flex_cross_false A B K x y z S e hxy hm hs ht ha b a (flex_symm K hf)).elim
  · exact comp_triple_right A B K x y z S e hm hn hmn ha htfB h12 u3 h31 h32 hf c hc

end DecompMore

private lemma fin5_triple_aux (a b w : Fin 5) (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) :
    ∃ d : Fin 5 → Hue, d w ≠ d a ∧ ∀ u v : Fin 5, u ≠ v → s(u, v) ≠ s(a, b) → d u ≠ d v := by
  let R : Finset (Fin 5) := ((univ.erase a).erase b).erase w
  have hba : b ∈ (univ : Finset (Fin 5)).erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
  have hwab : w ∈ ((univ : Finset (Fin 5)).erase a).erase b :=
    mem_erase.mpr ⟨hwb, mem_erase.mpr ⟨hwa, mem_univ _⟩⟩
  have hR : R.card = 2 := by
    dsimp only [R]
    rw [card_erase_of_mem hwab, card_erase_of_mem hba, card_erase_of_mem (mem_univ a)]
    decide
  obtain ⟨p, q, hpq, hR_eq⟩ := card_eq_two.mp hR
  let d : Fin 5 → Hue := fun u =>
    if u = a ∨ u = b then 0 else if u = w then 1 else if u = p then 2 else 3
  have hmem : ∀ u : Fin 5, (u = a ∨ u = b) ∨ u = w ∨ u = p ∨ u = q := by
    intro u
    by_cases h1 : u = a ∨ u = b
    · exact .inl h1
    push Not at h1
    by_cases h2 : u = w
    · exact .inr (.inl h2)
    have huR : u ∈ R :=
      mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1.2, mem_erase.mpr ⟨h1.1, mem_univ u⟩⟩⟩
    rw [hR_eq, mem_insert, mem_singleton] at huR
    exact .inr (.inr huR)
  have hda : d a = 0 := by simp [d]
  have hdw : d w = 1 := by simp [d, hwa, hwb]
  refine ⟨d, by rw [hdw, hda]; decide, ?_⟩
  intro u v huv hne
  have hp_not : ¬ (p = a ∨ p = b) ∧ p ≠ w := by
    have hpR : p ∈ R := by rw [hR_eq]; simp
    simp only [R, mem_erase] at hpR
    exact ⟨not_or.mpr ⟨hpR.2.2.1, hpR.2.1⟩, hpR.1⟩
  have hq_not : ¬ (q = a ∨ q = b) ∧ q ≠ w := by
    have hqR : q ∈ R := by rw [hR_eq]; simp
    simp only [R, mem_erase] at hqR
    exact ⟨not_or.mpr ⟨hqR.2.2.1, hqR.2.1⟩, hqR.1⟩
  have hdp : d p = 2 := by simp [d, hp_not.1, hp_not.2]
  have hdq : d q = 3 := by simp [d, hq_not.1, hq_not.2, hpq.symm]
  have hdu : (u = a ∨ u = b) ∧ d u = 0 ∨ u = w ∧ d u = 1 ∨ u = p ∧ d u = 2 ∨ u = q ∧ d u = 3 := by
    rcases hmem u with h | rfl | rfl | rfl
    · exact .inl ⟨h, if_pos h⟩
    · exact .inr (.inl ⟨rfl, hdw⟩)
    · exact .inr (.inr (.inl ⟨rfl, hdp⟩))
    · exact .inr (.inr (.inr ⟨rfl, hdq⟩))
  have hdv : (v = a ∨ v = b) ∧ d v = 0 ∨ v = w ∧ d v = 1 ∨ v = p ∧ d v = 2 ∨ v = q ∧ d v = 3 := by
    rcases hmem v with h | rfl | rfl | rfl
    · exact .inl ⟨h, if_pos h⟩
    · exact .inr (.inl ⟨rfl, hdw⟩)
    · exact .inr (.inr (.inl ⟨rfl, hdp⟩))
    · exact .inr (.inr (.inr ⟨rfl, hdq⟩))
  rcases hdu with ⟨hu0, eu⟩ | ⟨rfl, eu⟩ | ⟨rfl, eu⟩ | ⟨rfl, eu⟩ <;>
    rcases hdv with ⟨hv0, ev⟩ | ⟨rfl, ev⟩ | ⟨rfl, ev⟩ | ⟨rfl, ev⟩
  · exfalso
    rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
    · exact huv rfl
    · exact hne rfl
    · exact hne Sym2.eq_swap
    · exact huv rfl
  all_goals first | exact (huv rfl).elim | (rw [eu, ev]; decide)

lemma ore_ncol_triple {U : Type} (J : SimpleGraph U) (ho : Ore U J) :
    ¬ J.Colorable 4 ∧ TripleFree J := by
  apply ho (fun W K => ¬ K.Colorable 4 ∧ TripleFree K)
  · rintro W K ⟨iso⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨c⟩
      have hinj : Function.Injective (fun i : Fin 5 => c (iso.symm i)) := by
        intro i j hij
        by_contra hne
        exact c.valid (iso.symm.map_rel_iff.mpr hne) hij
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    · intro a b w hab hwa hwb _ _ _
      obtain ⟨d, hdw, hd⟩ := fin5_triple_aux (iso a) (iso b) (iso w)
        (iso.injective.ne hab.ne) (iso.injective.ne hwa) (iso.injective.ne hwb)
      refine ⟨fun u => d (iso u), ?_, hdw⟩
      intro u v huv hne
      refine hd (iso u) (iso v) (iso.injective.ne huv.ne) ?_
      intro heq
      apply hne
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [iso.injective h1, iso.injective h2]
      · rw [iso.injective h1, iso.injective h2, Sym2.eq_swap]
  · intro M N W A B K x y z S e hA hB hxy hs ht hm hn hmn
    exact ⟨comp_ncol A B K x y z S e hm hn hmn hA.1 hB.1,
      comp_triple A B K x y z S e hxy hm hn hmn hs ht hA.1 hB.1 hA.2 hB.2⟩

end BK5

namespace BK5

section Step2

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def border (R : Finset V) : Finset V := by
  classical
  exact R.filter fun y => ∃ x ∉ R, G.Adj x y

lemma mem_border {R : Finset V} {y : V} :
    y ∈ border G R ↔ y ∈ R ∧ ∃ x ∉ R, G.Adj x y := by
  classical
  simp [border]

lemma border_subset (R : Finset V) : border G R ⊆ R := by
  intro y hy
  exact (mem_border G |>.mp hy).1

lemma compl_nonempty_of_ne_univ {R : Finset V} (hn : R ≠ univ) : Rᶜ.Nonempty := by
  by_contra! hh
  exact hn (by simpa using congrArg (fun s : Finset V => sᶜ) hh)

lemma border_ge_two (hc : Critical G) (R : Finset V) (hR : 2 ≤ R.card) (hn : R ≠ univ) :
    2 ≤ (border G R).card := by
  classical
  have hRc : Rᶜ.Nonempty := compl_nonempty_of_ne_univ hn
  have hRne : R.Nonempty := card_pos.mp (by omega)
  obtain ⟨c1, hc1⟩ := outside G hc hRc
  have hc1' : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c1 x ≠ c1 y :=
    fun x hx y hy => hc1 x (by simpa using hx) y (by simpa using hy)
  by_contra! hlt
  have hle : (border G R).card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · obtain ⟨c2, hc2⟩ := outside G hc hRne
    apply hc.1
    refine ⟨SimpleGraph.Coloring.mk (fun x => if x ∈ R then c1 x else c2 x) ?_⟩
    intro x y hxy
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R <;> simp only [hx, hy, if_true, if_false]
    · exact hc1' x hx y hy hxy
    · exfalso
      have hxb : x ∈ border G R := (mem_border G).mpr ⟨hx, y, hy, hxy.symm⟩
      exact (card_eq_zero.mp h0 ▸ hxb : x ∈ (∅ : Finset V)) |> notMem_empty x
    · exfalso
      have hyb : y ∈ border G R := (mem_border G).mpr ⟨hy, x, hx, hxy⟩
      exact (card_eq_zero.mp h0 ▸ hyb : y ∈ (∅ : Finset V)) |> notMem_empty y
    · exact hc2 x hx y hy hxy
  · obtain ⟨v, hv⟩ := card_eq_one.mp h1
    have hvR : v ∈ R := border_subset G R (hv ▸ mem_singleton_self v)
    have hRer : (R.erase v).Nonempty := by
      refine card_pos.mp ?_
      rw [card_erase_of_mem hvR]
      omega
    obtain ⟨c2, hc2⟩ := outside G hc hRer
    let π := Equiv.swap (c1 v) (c2 v)
    apply hc.1
    refine ⟨SimpleGraph.Coloring.mk (fun x => if x ∈ R then π (c1 x) else c2 x) ?_⟩
    intro x y hxy
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R <;> simp only [hx, hy, if_true, if_false]
    · exact π.injective.ne (hc1' x hx y hy hxy)
    · have hxb : x ∈ border G R := (mem_border G).mpr ⟨hx, y, hy, hxy.symm⟩
      rw [hv, mem_singleton] at hxb
      subst x
      dsimp only [π]
      rw [Equiv.swap_apply_left]
      exact hc2 v (notMem_erase v R) y (fun hy' => hy (mem_of_mem_erase hy')) hxy
    · have hyb : y ∈ border G R := (mem_border G).mpr ⟨hy, x, hx, hxy⟩
      rw [hv, mem_singleton] at hyb
      subst y
      dsimp only [π]
      rw [Equiv.swap_apply_left]
      exact hc2 x (fun hx' => hx (mem_of_mem_erase hx')) v (notMem_erase v R) hxy
    · exact hc2 x (fun hx' => hx (mem_of_mem_erase hx'))
        y (fun hy' => hy (mem_of_mem_erase hy')) hxy

def contractGraph {U : Type} (J : SimpleGraph U) (R S_in : Finset U) :
    SimpleGraph (Exterior R ⊕ Unit) where
  Adj
    | .inl x, .inl y => J.Adj x y
    | .inr _, .inr _ => False
    | .inl x, .inr _ => ∃ y ∈ S_in, J.Adj x y
    | .inr _, .inl x => ∃ y ∈ S_in, J.Adj x y
  symm.symm := by
    intro x y h
    cases x <;> cases y
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact h
  loopless.irrefl := by
    intro x
    cases x with
    | inl x => exact J.loopless.irrefl x
    | inr _ => exact id

end Step2

lemma mass_even {W : Type} [Fintype W] (K : SimpleGraph W) (S : Finset W) :
    ∃ m : ℕ, mass K S = 2 * m := by
  classical
  refine ⟨(K.induce (S : Set W)).edgeSet.ncard, ?_⟩
  rw [← arc_sum (K.induce (S : Set W))]
  unfold mass
  rw [sum_subtype S (p := fun x => x ∈ S) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_subtype S (p := fun x => x ∈ S) (fun _ => Iff.rfl)]
  rfl

lemma subgraph_mass_le {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W)
    (H : K.Subgraph) :
    2 * H.coe.edgeSet.ncard ≤ mass K (by classical exact H.verts.toFinset) := by
  classical
  let S := H.verts.toFinset
  change 2 * H.coe.edgeSet.ncard ≤ mass K S
  rw [← arc_sum H.coe]
  unfold mass
  rw [sum_subtype S (p := H.verts) (fun _ => Set.mem_toFinset)]
  refine sum_le_sum fun x _ => ?_
  rw [sum_subtype S (p := H.verts) (fun _ => Set.mem_toFinset)]
  refine sum_le_sum fun y _ => ?_
  by_cases hxy : H.coe.Adj x y
  · simp only [arc, if_pos hxy, if_pos (H.adj_sub hxy), le_refl]
  · simp only [arc, if_neg hxy, Nat.zero_le]

lemma subgraph_eq_top_of_mass {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W)
    (H : K.Subgraph) (hv : (by classical exact H.verts.toFinset) = univ)
    (hm : mass K univ ≤ 2 * H.coe.edgeSet.ncard) : H = ⊤ := by
  classical
  have hverts : ∀ u : W, u ∈ H.verts := by
    intro u
    have : u ∈ H.verts.toFinset := by rw [hv]; exact mem_univ u
    exact Set.mem_toFinset.mp this
  ext u v
  · simp [hverts u]
  · simp only [Subgraph.top_adj]
    refine ⟨fun h => H.adj_sub h, fun huv => ?_⟩
    by_contra hnot
    have hlt : 2 * H.coe.edgeSet.ncard < mass K univ := by
      rw [← arc_sum H.coe, ← hv]
      unfold mass
      rw [sum_subtype H.verts.toFinset (p := H.verts) (fun _ => Set.mem_toFinset)]
      refine sum_lt_sum (fun x _ => ?_) ⟨⟨u, hverts u⟩, mem_univ _, ?_⟩
      · rw [sum_subtype H.verts.toFinset (p := H.verts) (fun _ => Set.mem_toFinset)]
        refine sum_le_sum fun y _ => ?_
        by_cases hxy : H.coe.Adj x y
        · simp only [arc, if_pos hxy, if_pos (H.adj_sub hxy), le_refl]
        · simp only [arc, if_neg hxy, Nat.zero_le]
      · rw [sum_subtype H.verts.toFinset (p := H.verts) (fun _ => Set.mem_toFinset)]
        refine sum_lt_sum (fun y _ => ?_) ⟨⟨v, hverts v⟩, mem_univ _, ?_⟩
        · by_cases hxy : H.coe.Adj ⟨u, hverts u⟩ y
          · simp only [arc, if_pos hxy, if_pos (H.adj_sub hxy), le_refl]
          · simp only [arc, if_neg hxy, Nat.zero_le]
        · have hnot' : ¬ H.coe.Adj ⟨u, hverts u⟩ ⟨v, hverts v⟩ := fun hh => hnot hh
          simp only [arc, if_neg hnot', if_pos huv]
          decide
    omega

lemma iso_colorable {W1 W2 : Type} {K1 : SimpleGraph W1} {K2 : SimpleGraph W2}
    (iso : K1 ≃g K2) {n : ℕ} (hc : K2.Colorable n) : K1.Colorable n := by
  obtain ⟨c⟩ := hc
  exact ⟨SimpleGraph.Coloring.mk (fun x => c (iso x)) (fun h => c.valid (iso.map_rel_iff.mpr h))⟩

lemma iso_critical {W1 W2 : Type} {K1 : SimpleGraph W1} {K2 : SimpleGraph W2}
    (iso : K1 ≃g K2) (hc : Critical K1) : Critical K2 := by
  refine ⟨fun h => hc.1 (iso_colorable iso h), ?_⟩
  intro T hT
  let T1 : K1.Subgraph :=
    { verts := iso ⁻¹' T.verts
      Adj := fun x y => T.Adj (iso x) (iso y)
      adj_sub := fun h => iso.map_rel_iff.mp (T.adj_sub h)
      edge_vert := fun h => T.edge_vert h
      symm := ⟨fun _ _ h => T.symm.symm _ _ h⟩ }
  have hT1 : T1 ≠ ⊤ := by
    intro heq
    apply hT
    ext u v
    · obtain ⟨x, rfl⟩ := iso.surjective u
      have : x ∈ T1.verts := by rw [heq]; trivial
      simpa [T1] using this
    · obtain ⟨x, rfl⟩ := iso.surjective u
      obtain ⟨y, rfl⟩ := iso.surjective v
      have h1 : T1.Adj x y ↔ K1.Adj x y := by rw [heq]; simp
      simpa [T1, iso.map_rel_iff] using h1
  obtain ⟨c⟩ := hc.2 T1 hT1
  refine ⟨SimpleGraph.Coloring.mk (fun u => c ⟨iso.symm u.val, by simp [T1, u.property]⟩) ?_⟩
  intro u v huv
  apply c.valid
  change T1.Adj (iso.symm u.val) (iso.symm v.val)
  simpa [T1] using huv

lemma iso_ore {W1 W2 : Type} {K1 : SimpleGraph W1} {K2 : SimpleGraph W2}
    (iso : K1 ≃g K2) (ho : Ore W1 K1) : Ore W2 K2 := by
  intro P hbase hcomp
  let Q : (W : Type) → SimpleGraph W → Prop := fun W K =>
    ∀ (W' : Type) (K' : SimpleGraph W'), (K ≃g K') → P W' K'
  suffices hQ : Q W1 K1 from hQ W2 K2 iso
  apply ho Q
  · intro W K ⟨e⟩ W' K' e'
    exact hbase W' K' ⟨e'.symm.trans e⟩
  · intro M N W A B K x y z S e hA hB hxy hs ht hm hn hmn W' K' iso'
    exact hcomp M N W' A B K' x y z S (e.trans iso'.toEquiv)
      (hA M A (RelIso.refl _)) (hB N B (RelIso.refl _)) hxy hs ht
      (fun m m' => (iso'.map_rel_iff).trans (hm m m'))
      (fun n n' => (iso'.map_rel_iff).trans (hn n n'))
      (fun m n => (iso'.map_rel_iff).trans (hmn m n))

def topCoeIso {W : Type} (K : SimpleGraph W) : (⊤ : K.Subgraph).coe ≃g K where
  toFun := Subtype.val
  invFun := fun x => ⟨x, trivial⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun _ => rfl
  map_rel_iff' := Iff.rfl

lemma contract_cross_le {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (R S_in : Finset V) (hSR : S_in ⊆ R) (x : Exterior R) (C : Finset Unit) :
    ∑ u ∈ C, arc (contractGraph G R S_in) (.inl x) (.inr u) ≤ ∑ y ∈ R, arc G x.val y := by
  classical
  let K := contractGraph G R S_in
  have hC : ∑ u ∈ C, arc K (.inl x) (.inr u) ≤ arc K (.inl x) (.inr ()) := by
    have hsub : C ⊆ ({()} : Finset Unit) := fun u _ => mem_singleton.mpr ( Subsingleton.elim u () )
    calc ∑ u ∈ C, arc K (.inl x) (.inr u)
        ≤ ∑ u ∈ ({()} : Finset Unit), arc K (.inl x) (.inr u) := sum_le_sum_of_subset hsub
      _ = arc K (.inl x) (.inr ()) := sum_singleton _ _
  refine hC.trans ?_
  by_cases hadj : K.Adj (.inl x) (.inr ())
  · obtain ⟨y, hyS, hxy⟩ := hadj
    have hyR : y ∈ R := hSR hyS
    have h1 : 1 ≤ arc G x.val y := by simp [arc, hxy]
    have hadj' : K.Adj (.inl x) (.inr ()) := ⟨y, hyS, hxy⟩
    rw [show arc K (.inl x) (.inr ()) = 1 by simp [arc, hadj']]
    exact h1.trans (single_le_sum (fun _ _ => Nat.zero_le _) hyR)
  · simp [arc, hadj]

lemma contract_lift {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (R S_in : Finset V) (hSR : S_in ⊆ R) (S : Finset (Exterior R ⊕ Unit)) :
    let X := S.toLeft.map (Function.Embedding.subtype _)
    Disjoint X R ∧ (X ∪ R).card = R.card + S.toLeft.card ∧ S.toRight.card ≤ 1 ∧
      mass (contractGraph G R S_in) S + mass G R ≤ mass G (X ∪ R) := by
  let K := contractGraph G R S_in
  let X := S.toLeft.map (Function.Embedding.subtype _)
  have hd : Disjoint X R := by
    refine Finset.disjoint_left.mpr fun a ha => ?_
    obtain ⟨y, _, rfl⟩ := mem_map.mp ha
    exact y.2
  have hcard : (X ∪ R).card = R.card + S.toLeft.card := by
    rw [card_union_of_disjoint hd, add_comm, card_map]
  have hRcard : S.toRight.card ≤ 1 := by
    simpa using S.toRight.card_le_univ
  have hL : mass K (S.toLeft.map .inl) = mass G X := by
    simp only [mass, X, sum_map, Function.Embedding.inl_apply, Function.Embedding.coe_subtype]
    rfl
  have hR0 : mass K (S.toRight.map .inr) = 0 := by
    unfold mass
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    obtain ⟨u', _, rfl⟩ := mem_map.mp hu
    obtain ⟨v', _, rfl⟩ := mem_map.mp hv
    simp [arc, K, contractGraph]
  have hC : (∑ x ∈ S.toLeft, ∑ u ∈ S.toRight, arc K (.inl x) (.inr u)) ≤
      ∑ x ∈ X, ∑ y ∈ R, arc G x y := by
    dsimp only [X]
    rw [sum_map]
    exact sum_le_sum fun x _ => contract_cross_le G R S_in hSR x S.toRight
  refine ⟨hd, hcard, hRcard, ?_⟩
  change mass K S + _ ≤ _
  rw [mass_sum K S, hL, hR0, mass_union G X R hd]
  omega

lemma contract_lift_strict {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (R S_in : Finset V) (hSR : S_in ⊆ R) (S : Finset (Exterior R ⊕ Unit))
    (x0 : Exterior R) (hx0 : x0 ∈ S.toLeft)
    (hstrict : arc (contractGraph G R S_in) (.inl x0) (.inr ()) < ∑ y ∈ R, arc G x0.val y) :
    mass (contractGraph G R S_in) S + mass G R + 2 ≤
      mass G (S.toLeft.map (Function.Embedding.subtype _) ∪ R) := by
  let K := contractGraph G R S_in
  let X := S.toLeft.map (Function.Embedding.subtype _)
  have hd : Disjoint X R := (contract_lift G R S_in hSR S).1
  have hL : mass K (S.toLeft.map .inl) = mass G X := by
    simp only [mass, X, sum_map, Function.Embedding.inl_apply, Function.Embedding.coe_subtype]
    rfl
  have hR0 : mass K (S.toRight.map .inr) = 0 := by
    unfold mass
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    obtain ⟨u', _, rfl⟩ := mem_map.mp hu
    obtain ⟨v', _, rfl⟩ := mem_map.mp hv
    simp [arc, K, contractGraph]
  have hx0_lt : ∑ u ∈ S.toRight, arc K (.inl x0) (.inr u) < ∑ y ∈ R, arc G x0.val y := by
    refine lt_of_le_of_lt ?_ hstrict
    have hsub : S.toRight ⊆ ({()} : Finset Unit) :=
      fun u _ => mem_singleton.mpr (Subsingleton.elim u ())
    calc ∑ u ∈ S.toRight, arc K (.inl x0) (.inr u)
        ≤ ∑ u ∈ ({()} : Finset Unit), arc K (.inl x0) (.inr u) := sum_le_sum_of_subset hsub
      _ = arc K (.inl x0) (.inr ()) := sum_singleton _ _
  have hC : (∑ x ∈ S.toLeft, ∑ u ∈ S.toRight, arc K (.inl x) (.inr u)) <
      ∑ x ∈ X, ∑ y ∈ R, arc G x y := by
    dsimp only [X]
    rw [sum_map]
    exact sum_lt_sum (fun x _ => contract_cross_le G R S_in hSR x S.toRight) ⟨x0, hx0, hx0_lt⟩
  change mass K S + _ + 2 ≤ _
  rw [mass_sum K S, hL, hR0, mass_union G X R hd]
  omega

lemma contract_dense_critical {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : MinimalBad G) (R : Finset V)
    (hR5 : 5 ≤ R.card) (_hRn : R ≠ univ) (hd : 18 * R.card ≤ 4 * mass G R + 18)
    (hnc : ¬ (contractGraph G R R).Colorable 4) :
    Critical (contractGraph G R R) ∧ ∀ x : Exterior R, ∑ y ∈ R, arc G x.val y ≤ 1 := by
  classical
  let A := contractGraph G R R
  have hsmall : Fintype.card (Exterior R ⊕ Unit) < Fintype.card V := by
    rw [Fintype.card_sum, show Fintype.card Unit = 1 from rfl]
    have he : Fintype.card (Exterior R) = Fintype.card V - R.card := by
      unfold Exterior
      rw [Fintype.card_subtype_compl (fun x => x ∈ R), Fintype.card_coe]
    have := R.card_le_univ
    omega
  obtain ⟨H, hHcrit⟩ := critical_subgraph A hnc
  let S := H.verts.toFinset
  let X := S.toLeft.map (Function.Embedding.subtype _)
  let U := X ∪ R
  have hHc_lt : Fintype.card H.verts < Fintype.card V :=
    lt_of_le_of_lt (Fintype.card_le_of_injective _ (Subtype.val_injective (p := H.verts))) hsmall
  have hScard : S.card = Fintype.card H.verts := Set.toFinset_card _
  have hRpos : 0 < S.toRight.card := by
    by_contra! hz
    obtain ⟨d, hd_out⟩ := outside G h.1.1 (card_pos.mp (by omega : 0 < R.card))
    have no : ∀ u : Unit, Sum.inr u ∉ S := fun u hu =>
      (Nat.not_lt_of_ge hz) (card_pos.mpr ⟨u, mem_toRight.mpr hu⟩)
    apply hHcrit.1
    refine ⟨SimpleGraph.Coloring.mk (fun v => Sum.elim (fun x => d x.val) (fun _ => 0) v.val) ?_⟩
    intro v1 v2 hv12
    have h1 : v1.val ∈ S := Set.mem_toFinset.mpr v1.property
    have h2 : v2.val ∈ S := Set.mem_toFinset.mpr v2.property
    have hadj : A.Adj v1.val v2.val := H.adj_sub hv12
    rcases hv1 : v1.val with x1 | u1 <;> rcases hv2 : v2.val with x2 | u2
    · rw [hv1, hv2] at hadj
      simpa [hv1, hv2] using hd_out x1.val x1.property x2.val x2.property hadj
    · exact (no u2 (hv2 ▸ h2)).elim
    · exact (no u1 (hv1 ▸ h1)).elim
    · exact (no u1 (hv1 ▸ h1)).elim
  obtain ⟨hdisj, hUcard, hRle, hmlift⟩ := contract_lift G R R (Subset.refl R) S
  change U.card = R.card + S.toLeft.card at hUcard
  change mass A S + mass G R ≤ mass G U at hmlift
  have hSsplit : S.toLeft.card + S.toRight.card = S.card := card_toLeft_add_card_toRight
  have hHmass : 2 * H.coe.edgeSet.ncard ≤ mass A S := subgraph_mass_le A H
  have hbadG := h.1.2.2
  have huniv_mass : mass G univ = 2 * G.edgeSet.ncard := arc_sum G
  have hHore : Ore H.verts H.coe ∧ 18 * S.card = 8 * H.coe.edgeSet.ncard + 10 := by
    rcases smaller G h H.coe (Prod.Lex.toLex_lt_toLex.mpr (.inl hHc_lt)) hHcrit with hle | hore
    · rw [← hScard] at hle
      by_cases hUu : U = univ
      · rw [hUu, card_univ] at hUcard
        rw [hUu, huniv_mass] at hmlift
        omega
      · have hp := proper_bound G h U (card_pos.mp (by omega : 0 < U.card)) hUu
        omega
    · rwa [← hScard] at hore
  have hUu : U = univ := by
    by_contra hUu
    have hp := proper_bound G h U (card_pos.mp (by omega : 0 < U.card)) hUu
    omega
  rw [hUu, card_univ] at hUcard
  rw [hUu] at hmlift
  have hSuniv : S = univ := by
    apply eq_of_subset_of_card_le (subset_univ S)
    rw [card_univ, Fintype.card_sum, show Fintype.card Unit = 1 from rfl]
    have he : Fintype.card (Exterior R) = Fintype.card V - R.card := by
      unfold Exterior
      rw [Fintype.card_subtype_compl (fun x => x ∈ R), Fintype.card_coe]
    omega
  obtain ⟨mA, hmA⟩ := mass_even A univ
  have hno_gap : ¬ (2 * H.coe.edgeSet.ncard + mass G R + 2 ≤ mass G univ) := by
    intro hgap
    omega
  rw [hSuniv] at hHmass hmlift
  have hHeq : H = ⊤ := subgraph_eq_top_of_mass A H hSuniv (by omega)
  have hAcrit : Critical A := iso_critical (topCoeIso A) (hHeq ▸ hHcrit)
  refine ⟨hAcrit, fun x => ?_⟩
  by_contra! hgt
  have hxl : x ∈ S.toLeft := by rw [hSuniv]; simp
  have hlt : arc A (.inl x) (.inr ()) < ∑ y ∈ R, arc G x.val y := by
    change (if A.Adj (.inl x) (.inr ()) then 1 else 0) < ∑ y ∈ R, arc G x.val y
    split_ifs <;> omega
  have hstrict := contract_lift_strict G R R (Subset.refl R) S x hxl hlt
  change mass A S + mass G R + 2 ≤ mass G U at hstrict
  rw [hSuniv, hUu] at hstrict
  omega

lemma plus_edge_min_ore {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : MinimalBad G) (T : Finset V)
    (hTn : T ≠ univ) (_hT5 : 5 ≤ T.card)
    (hTmin : ∀ T' : Finset V, T' ≠ univ → 5 ≤ T'.card → T'.card < T.card →
      4 * mass G T' + 18 < 18 * T'.card)
    (a b : ↥T) (hab : a ≠ b)
    (hf : ∀ c : V → Fin 4, (∀ x ∈ T, ∀ y ∈ T, G.Adj x y → c x ≠ c y) → c a.val = c b.val) :
    let K := G.induce (T : Set V) ⊔ SimpleGraph.edge a b
    ¬ G.Adj a.val b.val ∧ Critical K ∧ Ore ↥T K ∧ Flexible K a b := by
  classical
  let J := G.induce (T : Set V)
  let K := J ⊔ SimpleGraph.edge a b
  have hnot_adj : ¬ G.Adj a.val b.val := by
    intro hadj
    obtain ⟨c0, hc0⟩ := outside G h.1.1 (compl_nonempty_of_ne_univ hTn)
    have hc0' : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → c0 x ≠ c0 y :=
      fun x hx y hy => hc0 x (by simpa using hx) y (by simpa using hy)
    exact hc0' a.val a.property b.val b.property hadj (hf c0 hc0')
  have hnc : ¬ K.Colorable 4 := by
    rintro ⟨c⟩
    let f : V → Fin 4 := fun x => if hx : x ∈ T then c ⟨x, hx⟩ else 0
    have hv : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → f x ≠ f y := by
      intro x hx y hy hxy
      simp only [f, hx, hy, dite_true]
      exact c.valid (Or.inl hxy)
    have he := hf f hv
    simp only [f, a.property, b.property, dite_true] at he
    exact c.valid (Or.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, hab⟩)) he
  have hTw : Fintype.card ↥T < Fintype.card V := by
    rw [Fintype.card_coe, ← card_univ]
    exact card_lt_card (ssubset_univ_iff.mpr hTn)
  obtain ⟨H, hHcrit⟩ := critical_subgraph K hnc
  let S := H.verts.toFinset
  let T' := S.map (Function.Embedding.subtype _)
  have hT'sub : T' ⊆ T := by
    intro x hx; obtain ⟨v, _, rfl⟩ := mem_map.mp hx; exact v.property
  have hHc_lt : Fintype.card H.verts < Fintype.card V :=
    lt_of_le_of_lt (Fintype.card_le_of_injective _ (Subtype.val_injective (p := H.verts))) hTw
  have h5 : 5 ≤ Fintype.card H.verts := by
    by_contra! hl
    exact hHcrit.1 (SimpleGraph.Colorable.mono (by omega : Fintype.card H.verts ≤ 4)
      H.coe.colorable_of_fintype)
  have hScard : S.card = Fintype.card H.verts := Set.toFinset_card _
  have hT'card : T'.card = S.card := card_map _
  have hT'n : T' ≠ univ := fun e => hTn (eq_univ_iff_forall.mpr fun x => hT'sub (e ▸ mem_univ x))
  have hHmass : 2 * H.coe.edgeSet.ncard ≤ mass K S := subgraph_mass_le K H
  have hmg : mass G T' = mass J S := by
    simp only [mass, T', sum_map, Function.Embedding.coe_subtype]; rfl
  have hme : mass K S ≤ mass J S + 2 := plus_edge_bound J S a b
  have hpT' : 4 * mass G T' + 14 ≤ 18 * T'.card :=
    proper_bound G h T' (card_pos.mp (by omega)) hT'n
  have hHore : Ore H.verts H.coe ∧ 18 * T'.card = 8 * H.coe.edgeSet.ncard + 10 := by
    rcases smaller G h H.coe (Prod.Lex.toLex_lt_toLex.mpr (.inl hHc_lt)) hHcrit with hle | hore
    · rw [← hScard, ← hT'card] at hle; omega
    · rwa [← hScard, ← hT'card] at hore
  have hT'eq : T' = T := by
    by_contra hne
    have hlt : T'.card < T.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT'sub, hne⟩)
    have := hTmin T' hT'n (by omega) hlt
    omega
  have hSuniv : S = univ := by
    apply eq_of_subset_of_card_le (subset_univ S)
    simp [← hT'eq, hT'card]
  obtain ⟨mK, hmK⟩ := mass_even K univ
  obtain ⟨mG, hmG⟩ := mass_even G T
  rw [hSuniv] at hHmass hme hmg
  rw [hT'eq] at hmg hpT' hHore
  have hHeq : H = ⊤ := subgraph_eq_top_of_mass K H hSuniv (by omega)
  have hKcrit : Critical K := iso_critical (topCoeIso K) (hHeq ▸ hHcrit)
  have hKore : Ore ↥T K := iso_ore (topCoeIso K) (hHeq ▸ hHore.1)
  refine ⟨hnot_adj, hKcrit, hKore, ?_⟩
  intro d u v huv hud hvd
  let R0 := T.erase d.val
  have hR0sub : R0 ⊂ T := erase_ssubset d.property
  have hR0n : R0 ≠ univ := fun e => hTn (eq_univ_iff_forall.mpr fun x => hR0sub.1 (e ▸ mem_univ x))
  have huR0 : u.val ∈ R0 := mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hud, u.property⟩
  have hvR0 : v.val ∈ R0 := mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hvd, v.property⟩
  have hex : ∃ c : V → Fin 4,
      (∀ x ∈ R0, ∀ y ∈ R0, G.Adj x y → c x ≠ c y) ∧ c u.val ≠ c v.val := by
    by_contra! hall
    obtain ⟨T'', hT''sub, hT''5, hT''d, _⟩ :=
      forced_pair_set G h R0 hR0n ⟨u.val, huR0⟩ ⟨v.val, hvR0⟩
        (fun e => huv (Subtype.ext (congrArg (Subtype.val : ↥R0 → V) e))) hall
    have hT''n : T'' ≠ univ := fun e => hR0n (eq_univ_iff_forall.mpr fun x => hT''sub (e ▸ mem_univ x))
    have hT''lt : T''.card < T.card := card_lt_card (lt_of_le_of_lt hT''sub hR0sub)
    have := hTmin T'' hT''n hT''5 hT''lt
    omega
  obtain ⟨c, hcR0, hcuv⟩ := hex
  refine ⟨fun w => c w.val, hcuv, ?_⟩
  intro i j hid hjd hij hne
  rcases (sup_adj ..).mp hij with hijJ | hijE
  · exact hcR0 i.val (mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hid, i.property⟩)
      j.val (mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hjd, j.property⟩) hijJ
  · exfalso
    rcases ((edge_adj ..).mp hijE).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hne Sym2.eq_swap

lemma not_denseProper {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G) : ¬ DenseProper G := by
  classical
  rintro ⟨T0, hT0n, hT05, hT0d⟩
  let P : Finset (Finset V) :=
    univ.filter fun T => T ≠ univ ∧ 5 ≤ T.card ∧ 18 * T.card ≤ 4 * mass G T + 18
  obtain ⟨T, hTP, hTmin0⟩ :=
    P.exists_min_image Finset.card ⟨T0, mem_filter.mpr ⟨mem_univ _, hT0n, hT05, hT0d⟩⟩
  obtain ⟨hTn, hT5, hTd⟩ := (mem_filter.mp hTP).2
  have hTmin : ∀ T' : Finset V, T' ≠ univ → 5 ≤ T'.card → T'.card < T.card →
      4 * mass G T' + 18 < 18 * T'.card := by
    intro T' h1 h2 hlt
    by_contra! h3
    exact not_le_of_gt hlt (hTmin0 T' (mem_filter.mpr ⟨mem_univ _, h1, h2, h3⟩))
  obtain ⟨B2, hB2, hB2c⟩ := exists_subset_card_eq (border_ge_two G h.1.1 T (by omega) hTn)
  obtain ⟨y1, y2, hy12, rfl⟩ := card_eq_two.mp hB2c
  obtain ⟨hy1T, x1, hx1T, hx1y1⟩ := (mem_border G).mp (hB2 (mem_insert_self y1 {y2}))
  obtain ⟨hy2T, x2, hx2T, hx2y2⟩ :=
    (mem_border G).mp (hB2 (mem_insert_of_mem (mem_singleton_self y2)))
  let a : ↥T := ⟨y1, hy1T⟩
  let b : ↥T := ⟨y2, hy2T⟩
  have hab : a ≠ b := fun e => hy12 (congrArg Subtype.val e)
  have hf : ∀ c : V → Fin 4, (∀ x ∈ T, ∀ y ∈ T, G.Adj x y → c x ≠ c y) → c a.val = c b.val := by
    intro c hc
    obtain ⟨i, hi⟩ := monochrome G h T hT5 hTd c hc
    exact (hi x1 hx1T y1 hy1T hx1y1).trans (hi x2 hx2T y2 hy2T hx2y2).symm
  obtain ⟨hnot_adj, hKcrit, hKore, hKflex⟩ :=
    plus_edge_min_ore G h T hTn hT5 hTmin a b hab hf
  let K_in := G.induce (T : Set V) ⊔ SimpleGraph.edge a b
  obtain ⟨c0, hc0⟩ := outside G h.1.1 (compl_nonempty_of_ne_univ hTn)
  have hc0T : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → c0 x ≠ c0 y :=
    fun x hx y hy => hc0 x (by simpa using hx) y (by simpa using hy)
  by_cases hB3 : ∃ w ∈ border G T, w ≠ y1 ∧ w ≠ y2
  · obtain ⟨w, hwB, hwy1, hwy2⟩ := hB3
    obtain ⟨hwT, xw, hxwT, hxww⟩ := (mem_border G).mp hwB
    have hc0P : Paint K_in a b (fun u => c0 u.val) := by
      intro u v huv hne
      rcases (sup_adj ..).mp huv with huvG | huvE
      · exact hc0T u.val u.property v.val v.property huvG
      · exfalso
        rcases ((edge_adj ..).mp huvE).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne rfl
        · exact hne Sym2.eq_swap
    obtain ⟨d, hdP, hdw⟩ := (ore_ncol_triple K_in hKore).2 a b ⟨w, hwT⟩
      (Or.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, hab⟩))
      (fun e => hwy1 (congrArg Subtype.val e))
      (fun e => hwy2 (congrArg Subtype.val e)) hKflex _ hc0P
    let d' : V → Fin 4 := fun u => if hu : u ∈ T then d ⟨u, hu⟩ else 0
    have hd'T : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → d' x ≠ d' y := by
      intro u hu v hv huv
      simp only [d', hu, hv, dite_true]
      refine hdP ⟨u, hu⟩ ⟨v, hv⟩ (Or.inl huv) ?_
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot_adj (congrArg Subtype.val h1 ▸ congrArg Subtype.val h2 ▸ huv)
      · exact hnot_adj (congrArg Subtype.val h1 ▸ congrArg Subtype.val h2 ▸ huv.symm)
    obtain ⟨i, hi⟩ := monochrome G h T hT5 hTd d' hd'T
    have h1 := hi xw hxwT w hwT hxww
    have h2 := hi x1 hx1T y1 hy1T hx1y1
    simp only [d', hwT, hy1T, dite_true] at h1 h2
    exact hdw (h1.trans h2.symm)
  · push Not at hB3
    let B := contractGraph G T T
    have hAnc : ¬ B.Colorable 4 := by
      rintro ⟨f⟩
      obtain ⟨i, hi⟩ := monochrome G h T hT5 hTd c0 hc0T
      let π := Equiv.swap i (f (.inr ()))
      apply h.1.1.1
      refine ⟨SimpleGraph.Coloring.mk
        (fun x => if hx : x ∈ T then π (c0 x) else f (.inl ⟨x, hx⟩)) ?_⟩
      intro u v huv
      by_cases hu : u ∈ T <;> by_cases hv : v ∈ T <;>
        simp only [hu, hv, dite_true, dite_false]
      · exact π.injective.ne (hc0T u hu v hv huv)
      · rw [hi v hv u hu huv.symm]
        dsimp only [π]
        rw [Equiv.swap_apply_left]
        exact (f.valid (show B.Adj (.inl ⟨v, hv⟩) (.inr ()) from ⟨u, hu, huv.symm⟩)).symm
      · rw [hi u hu v hv huv]
        dsimp only [π]
        rw [Equiv.swap_apply_left]
        exact f.valid (show B.Adj (.inl ⟨u, hu⟩) (.inr ()) from ⟨v, hv, huv⟩)
      · exact f.valid (show B.Adj (.inl ⟨u, hu⟩) (.inl ⟨v, hv⟩) from huv)
    obtain ⟨hAcrit, hone⟩ := contract_dense_critical G h T hT5 hTn hTd hAnc
    have hnot_both : ∀ x : Exterior T, ¬ (G.Adj x.val y1 ∧ G.Adj x.val y2) := by
      intro x ⟨h1, h2⟩
      have hsub : ({y1, y2} : Finset V) ⊆ T := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact hy1T
        · exact mem_singleton.mp hy ▸ hy2T
      have hle := sum_le_sum_of_subset (f := fun y => arc G x.val y) hsub
      rw [sum_pair hy12] at hle
      have ha1 : arc G x.val y1 = 1 := by simp [arc, h1]
      have ha2 : arc G x.val y2 = 1 := by simp [arc, h2]
      rw [ha1, ha2] at hle
      have := hone x
      omega
    let z : Exterior T ⊕ Unit := .inr ()
    let S_cut : Set (Exterior T ⊕ Unit) :=
      {m | ∃ x : Exterior T, m = .inl x ∧ G.Adj x.val y1}
    let toV : ↥T ⊕ {n : Exterior T ⊕ Unit // n ≠ z} → V
      | .inl u => u.val
      | .inr ⟨.inl x, _⟩ => x.val
      | .inr ⟨.inr (), hn⟩ => (hn rfl).elim
    let fromV : V → ↥T ⊕ {n : Exterior T ⊕ Unit // n ≠ z} := fun v =>
      if hv : v ∈ T then .inl ⟨v, hv⟩ else .inr ⟨.inl ⟨v, hv⟩, by simp [z]⟩
    let e : ↥T ⊕ {n : Exterior T ⊕ Unit // n ≠ z} ≃ V :=
      { toFun := toV
        invFun := fromV
        left_inv := by
          rintro (⟨u, hu⟩ | ⟨x | ⟨⟩, hn⟩)
          · simp [toV, fromV, hu]
          · simp [toV, fromV, x.property]
          · exact (hn rfl).elim
        right_inv := by
          intro v
          by_cases hv : v ∈ T <;> simp [toV, fromV, hv] }
    have hSubL : ∀ n : {n : Exterior T ⊕ Unit // n ≠ z}, ∃ x : Exterior T, n.val = .inl x := by
      rintro ⟨x | ⟨⟩, hn⟩
      · exact ⟨x, rfl⟩
      · exact (hn rfl).elim
    apply no_critical_composition G h K_in B a b z S_cut e hKcrit hAcrit
      (Or.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, hab⟩))
    · exact ⟨.inl ⟨x1, hx1T⟩, ⟨⟨x1, hx1T⟩, rfl, hx1y1⟩, ⟨y1, hy1T, hx1y1⟩⟩
    · refine ⟨.inl ⟨x2, hx2T⟩, ?_, ⟨y2, hy2T, hx2y2⟩⟩
      rintro ⟨x', hx', hxy1⟩
      cases hx'
      exact hnot_both ⟨x2, hx2T⟩ ⟨hxy1, hx2y2⟩
    · intro u v
      change G.Adj u.val v.val ↔ K_in.Adj u v ∧ s(u, v) ≠ s(a, b)
      refine ⟨fun huv => ⟨Or.inl huv, ?_⟩, fun ⟨huv, hne⟩ => ?_⟩
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot_adj huv
        · exact hnot_adj huv.symm
      · rcases (sup_adj ..).mp huv with huvG | huvE
        · exact huvG
        · exfalso
          rcases ((edge_adj ..).mp huvE).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne rfl
          · exact hne Sym2.eq_swap
    · intro n1 n2
      obtain ⟨x1', hx1'⟩ := hSubL n1
      obtain ⟨x2', hx2'⟩ := hSubL n2
      cases n1 with | mk v1 hn1 =>
      cases n2 with | mk v2 hn2 =>
      subst hx1' hx2'
      rfl
    · intro m n
      obtain ⟨x', hx'⟩ := hSubL n
      cases n with | mk vn hnn =>
      subst hx'
      change G.Adj m.val x'.val ↔
        (∃ y ∈ T, G.Adj x'.val y) ∧ (m = a ∧ (.inl x' : Exterior T ⊕ Unit) ∈ S_cut ∨
          m = b ∧ (.inl x' : Exterior T ⊕ Unit) ∉ S_cut)
      have hS_iff : (.inl x' : Exterior T ⊕ Unit) ∈ S_cut ↔ G.Adj x'.val y1 :=
        ⟨fun ⟨x'', hx'', hxy1⟩ => by cases hx''; exact hxy1, fun hxy1 => ⟨x', rfl, hxy1⟩⟩
      rw [hS_iff]
      refine ⟨fun hmx => ?_, fun ⟨hy_ex, hside⟩ => ?_⟩
      · have hmB : m.val ∈ border G T := (mem_border G).mpr ⟨m.property, x'.val, x'.property, hmx.symm⟩
        refine ⟨⟨m.val, m.property, hmx.symm⟩, ?_⟩
        by_cases hmy1 : m.val = y1
        · exact .inl ⟨Subtype.ext hmy1, hmy1 ▸ hmx.symm⟩
        · have hmy2 : m.val = y2 := hB3 m.val hmB hmy1
          refine .inr ⟨Subtype.ext hmy2, fun hxy1 => ?_⟩
          exact hnot_both x' ⟨hxy1, hmy2 ▸ hmx.symm⟩
      · rcases hside with ⟨rfl, hxy1⟩ | ⟨rfl, hnxy1⟩
        · exact hxy1.symm
        · obtain ⟨y, hyT, hxy⟩ := hy_ex
          have hyB : y ∈ border G T := (mem_border G).mpr ⟨hyT, x'.val, x'.property, hxy⟩
          by_cases hy1 : y = y1
          · exact (hnxy1 (hy1 ▸ hxy)).elim
          · have hy2 : y = y2 := hB3 y hyB hy1
            exact (hy2 ▸ hxy).symm

end BK5

namespace BK5

lemma no_forced_pair {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hRn : R ≠ univ) {a b : V} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) :
    ∃ c : V → Fin 4, (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y) ∧ c a ≠ c b := by
  by_contra! hall
  obtain ⟨T, hTR, hT5, hTd, _⟩ :=
    forced_pair_set G h R hRn ⟨a, ha⟩ ⟨b, hb⟩ (fun e => hab (congrArg Subtype.val e)) hall
  exact not_denseProper G h
    ⟨T, fun e => hRn (eq_univ_iff_forall.mpr fun x => hTR (e ▸ mem_univ x)), hT5, hTd⟩

lemma border_ge_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hR5 : 5 ≤ R.card) (hRn : R ≠ univ) :
    3 ≤ (border G R).card := by
  classical
  have hge2 := border_ge_two G h.1.1 R (by omega) hRn
  by_contra! hlt
  have heq2 : (border G R).card = 2 := by omega
  obtain ⟨x, y, hxy, hBeq⟩ := card_eq_two.mp heq2
  have hxR : x ∈ R := border_subset G R (hBeq ▸ by simp)
  have hyR : y ∈ R := border_subset G R (hBeq ▸ by simp)
  obtain ⟨c1, hc1, hxy1⟩ := no_forced_pair G h R hRn hxR hyR hxy
  let R2 : Finset V := Rᶜ ∪ {x, y}
  have hR2n : R2 ≠ univ := by
    intro he
    have hc1' : R2.card ≤ Rᶜ.card + ({x, y} : Finset V).card := card_union_le _ _
    have hc2' : Rᶜ.card + R.card = Fintype.card V := by
      rw [card_compl, Nat.sub_add_cancel R.card_le_univ]
    have hc3' : ({x, y} : Finset V).card = 2 := card_pair hxy
    rw [he, card_univ] at hc1'
    omega
  have hxR2 : x ∈ R2 := mem_union_right _ (by simp)
  have hyR2 : y ∈ R2 := mem_union_right _ (by simp)
  obtain ⟨c2, hc2, hxy2⟩ := no_forced_pair G h R2 hR2n hxR2 hyR2 hxy
  obtain ⟨π, hπx, hπy⟩ := align hxy1 hxy2
  apply h.1.1.1
  refine ⟨SimpleGraph.Coloring.mk (fun u => if u ∈ R then π (c1 u) else c2 u) ?_⟩
  intro u v huv
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp only [hu, hv, if_true, if_false]
  · exact π.injective.ne (hc1 u hu v hv huv)
  · have huB : u ∈ border G R := (mem_border G).mpr ⟨hu, v, hv, huv.symm⟩
    rw [hBeq, mem_insert, mem_singleton] at huB
    have hvR2 : v ∈ R2 := mem_union_left _ (mem_compl.mpr hv)
    rcases huB with rfl | rfl
    · rw [hπx]; exact hc2 u hxR2 v hvR2 huv
    · rw [hπy]; exact hc2 u hyR2 v hvR2 huv
  · have hvB : v ∈ border G R := (mem_border G).mpr ⟨hv, u, hu, huv⟩
    rw [hBeq, mem_insert, mem_singleton] at hvB
    have huR2 : u ∈ R2 := mem_union_left _ (mem_compl.mpr hu)
    rcases hvB with rfl | rfl
    · rw [hπx]; exact hc2 u huR2 v hxR2 huv
    · rw [hπy]; exact hc2 u huR2 v hyR2 huv
  · exact hc2 u (mem_union_left _ (mem_compl.mpr hu))
      v (mem_union_left _ (mem_compl.mpr hv)) huv

lemma proper_bound_twenty {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hR5 : 5 ≤ R.card) (hRn : R ≠ univ) :
    4 * mass G R + 20 ≤ 18 * R.card := by
  by_contra! hlt
  obtain ⟨m, hm⟩ := mass_even G R
  have h18 : 18 * R.card ≤ 4 * mass G R + 18 := by omega
  exact not_denseProper G h ⟨R, hRn, hR5, h18⟩

lemma sum_arc_eq_card_filter {W : Type} [DecidableEq W] (K : SimpleGraph W)
    (T : Finset W) (u : W) [inst : DecidablePred (K.Adj u)] :
    ∑ v ∈ T, arc K u v = (@Finset.filter W (K.Adj u) inst T).card := by
  unfold arc
  rw [card_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : K.Adj u v <;> simp [h]

lemma clique_of_full_mass {W : Type} [DecidableEq W] (K : SimpleGraph W)
    (R : Finset W) (hm : R.card * (R.card - 1) ≤ mass K R) : K.IsClique R := by
  classical
  intro x hx y hy hxy
  by_contra hnot
  have hx_lt : ∑ z ∈ R, arc K x z < R.card - 1 := by
    have hs : R.filter (K.Adj x) ⊆ (R.erase x).erase y := by
      intro z hz
      obtain ⟨hzR, hxz⟩ := mem_filter.mp hz
      refine mem_erase.mpr ⟨fun hzy => hnot (hzy ▸ hxz), mem_erase.mpr ⟨hxz.ne.symm, hzR⟩⟩
    have hy_mem : y ∈ R.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem hy_mem, card_erase_of_mem hx] at hc
    have hpos : 0 < R.card - 1 := by
      have : 1 < R.card := one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
      omega
    have hsum : (R.filter (K.Adj x)).card = ∑ z ∈ R, arc K x z := by
      simp [arc, sum_boole]
    omega
  have hall : ∀ u ∈ R, ∑ z ∈ R, arc K u z ≤ R.card - 1 := by
    intro u hu
    have hs : R.filter (K.Adj u) ⊆ R.erase u := by
      intro z hz
      obtain ⟨hzR, huz⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨huz.ne.symm, hzR⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem hu] at hc
    simpa [arc, sum_boole] using hc
  have hlt : mass K R < R.card * (R.card - 1) := by
    unfold mass
    rw [← smul_eq_mul, ← sum_const]
    exact sum_lt_sum hall ⟨x, hx, hx_lt⟩
  omega

lemma small_card_bound {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W)
    (R : Finset W) (h2 : 2 ≤ R.card) (h4 : R.card ≤ 4) :
    4 * mass K R + 24 ≤ 18 * R.card ∧
      (18 * R.card ≤ 4 * mass K R + 24 → R.card = 4 ∧ K.IsClique R) := by
  have hmb := mass_bound K R
  obtain ⟨m, hm⟩ := mass_even K R
  refine ⟨?_, fun hle => ?_⟩
  · generalize R.card = n at h2 h4 hmb ⊢
    interval_cases n <;> omega
  · have hrc : R.card = 4 ∧ mass K R = 12 := by
      generalize R.card = n at h2 h4 hmb hle ⊢
      interval_cases n <;> omega
    exact ⟨hrc.1, clique_of_full_mass K R (by rw [hrc.1, hrc.2])⟩

lemma card_ge_six {V : Type} [Fintype V] (G : SimpleGraph V) (h : Bad G) :
    6 ≤ Fintype.card V := by
  classical
  have h5 : 5 ≤ Fintype.card V := by
    by_contra! hle
    exact h.1.1 (SimpleGraph.Colorable.mono (by omega : Fintype.card V ≤ 4) G.colorable_of_fintype)
  by_contra! hlt
  have heq5 : Fintype.card V = 5 := by omega
  by_cases hall : ∀ a b : V, a ≠ b → G.Adj a b
  · apply h.2.1
    intro P hbase _
    let e := Fintype.equivFinOfCardEq heq5
    refine hbase V G ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro a b
    rw [top_adj]
    exact ⟨fun hne => hall a b (fun heq => hne (congrArg e heq)), fun hadj => e.injective.ne hadj.ne⟩
  · push Not at hall
    obtain ⟨a, b, hab, hnab⟩ := hall
    have hba : b ∈ (univ : Finset V).erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
    have hc3 : (((univ : Finset V).erase a).erase b).card = 3 := by
      rw [card_erase_of_mem hba, card_erase_of_mem (mem_univ a), card_univ, heq5]
    obtain ⟨p, q, r, hpq, hpr, hqr, hset⟩ := card_eq_three.mp hc3
    let col : V → Fin 4 := fun u =>
      if u = p then 1 else if u = q then 2 else if u = r then 3 else 0
    have hp_ab : p ≠ a ∧ p ≠ b := by
      have hp : p ∈ ((univ : Finset V).erase a).erase b := by rw [hset]; simp
      exact ⟨(mem_erase.mp (mem_erase.mp hp).2).1, (mem_erase.mp hp).1⟩
    have hq_ab : q ≠ a ∧ q ≠ b := by
      have hq : q ∈ ((univ : Finset V).erase a).erase b := by rw [hset]; simp
      exact ⟨(mem_erase.mp (mem_erase.mp hq).2).1, (mem_erase.mp hq).1⟩
    have hr_ab : r ≠ a ∧ r ≠ b := by
      have hr : r ∈ ((univ : Finset V).erase a).erase b := by rw [hset]; simp
      exact ⟨(mem_erase.mp (mem_erase.mp hr).2).1, (mem_erase.mp hr).1⟩
    have hclassify : ∀ u : V,
        (u = a ∨ u = b) ∧ col u = 0 ∨ u = p ∧ col u = 1 ∨ u = q ∧ col u = 2 ∨ u = r ∧ col u = 3 := by
      intro u
      by_cases hu : u = a ∨ u = b
      · refine .inl ⟨hu, ?_⟩
        rcases hu with rfl | rfl
        · simp [col, hp_ab.1.symm, hq_ab.1.symm, hr_ab.1.symm]
        · simp [col, hp_ab.2.symm, hq_ab.2.symm, hr_ab.2.symm]
      · push Not at hu
        have hm : u ∈ ((univ : Finset V).erase a).erase b :=
          mem_erase.mpr ⟨hu.2, mem_erase.mpr ⟨hu.1, mem_univ u⟩⟩
        rw [hset, mem_insert, mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact .inr (.inl ⟨rfl, by simp [col]⟩)
        · exact .inr (.inr (.inl ⟨rfl, by simp [col, hpq.symm]⟩))
        · exact .inr (.inr (.inr ⟨rfl, by simp [col, hpr.symm, hqr.symm]⟩))
    apply h.1.1
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro u v huv
    rcases hclassify u with ⟨hu0, eu⟩ | ⟨rfl, eu⟩ | ⟨rfl, eu⟩ | ⟨rfl, eu⟩ <;>
      rcases hclassify v with ⟨hv0, ev⟩ | ⟨rfl, ev⟩ | ⟨rfl, ev⟩ | ⟨rfl, ev⟩
    · exfalso
      rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
      · exact huv.ne rfl
      · exact hnab huv
      · exact hnab huv.symm
      · exact huv.ne rfl
    all_goals first | exact (huv.ne rfl).elim | (rw [eu, ev]; decide)

lemma no_almost_k5 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (T : Finset V) (hc : T.card = 5) : mass G T < 18 := by
  by_contra! hge
  have h6 := card_ge_six G h.1
  have hTn : T ≠ univ := by
    intro he; rw [he, card_univ] at hc; omega
  exact not_denseProper G h ⟨T, hTn, by omega, by omega⟩

noncomputable def cluster {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V := by
  classical
  exact (low G).filter fun y => insert x (G.neighborSet x) = insert y (G.neighborSet y)

lemma mem_cluster {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} :
    y ∈ cluster G x ↔ y ∈ low G ∧ insert x (G.neighborSet x) = insert y (G.neighborSet y) := by
  classical
  simp [cluster]

lemma sameClosed_iff_away {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : x ≠ y) :
    insert x (G.neighborSet x) = insert y (G.neighborSet y) ↔
      G.Adj x y ∧ Away G x y = Away G y x := by
  refine ⟨fun heq => ?_, fun ⟨hadj, haway⟩ => ?_⟩
  · have hy_mem : y ∈ insert x (G.neighborSet x) := heq ▸ Set.mem_insert y _
    have hadj : G.Adj x y := (Set.mem_insert_iff.mp hy_mem).resolve_left hxy.symm
    refine ⟨hadj, ?_⟩
    ext z
    simp only [Away, mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨hzy, hxz⟩
      have hz : z ∈ insert y (G.neighborSet y) := heq ▸ Set.mem_insert_of_mem x hxz
      exact ⟨hxz.ne.symm, (Set.mem_insert_iff.mp hz).resolve_left hzy⟩
    · rintro ⟨hzx, hyz⟩
      have hz : z ∈ insert x (G.neighborSet x) := heq.symm ▸ Set.mem_insert_of_mem y hyz
      exact ⟨hyz.ne.symm, (Set.mem_insert_iff.mp hz).resolve_left hzx⟩
  · ext z
    simp only [Set.mem_insert_iff, mem_neighborSet]
    by_cases hzx : z = x
    · subst hzx; exact ⟨fun _ => .inr hadj.symm, fun _ => .inl rfl⟩
    by_cases hzy : z = y
    · subst hzy; exact ⟨fun _ => .inl rfl, fun _ => .inr hadj⟩
    have hiff := Finset.ext_iff.mp haway z
    simp only [Away, mem_erase, mem_neighborFinset] at hiff
    have hiff' : G.Adj x z ↔ G.Adj y z :=
      ⟨fun h => (hiff.mp ⟨hzy, h⟩).2, fun h => (hiff.mpr ⟨hzx, h⟩).2⟩
    simp [hzx, hzy, hiff']

lemma cluster_card_le_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    {x : V} (hx : x ∈ low G) : (cluster G x).card ≤ 2 := by
  classical
  by_contra! hgt
  obtain ⟨C3, hC3, hC3c⟩ := exists_subset_card_eq hgt
  obtain ⟨x1, x2, x3, h12, h13, h23, rfl⟩ := card_eq_three.mp hC3c
  let T : Finset V := insert x (G.neighborFinset x)
  have hTcard : T.card = 5 := by
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, low_degree G hx]
  have hcl_adj : ∀ u ∈ cluster G x, u ∈ T ∧ ∀ v ∈ T, v ≠ u → G.Adj u v := by
    intro u hu
    obtain ⟨_, heq⟩ := (mem_cluster G).mp hu
    have huT : u ∈ insert x (G.neighborSet x) := heq ▸ Set.mem_insert u _
    have huT' : u ∈ T := by
      rcases Set.mem_insert_iff.mp huT with hux | hxu
      · rw [hux]; exact mem_insert_self x _
      · exact mem_insert_of_mem ((G.mem_neighborFinset x u).mpr hxu)
    refine ⟨huT', fun v hv hvu => ?_⟩
    have hv_set : v ∈ insert x (G.neighborSet x) := by
      rcases mem_insert.mp hv with hvx | hxv
      · rw [hvx]; exact Set.mem_insert x _
      · exact Set.mem_insert_of_mem x ((G.mem_neighborFinset x v).mp hxv)
    rw [heq] at hv_set
    exact (Set.mem_insert_iff.mp hv_set).resolve_left hvu
  let S3 : Finset V := {x1, x2, x3}
  have hS3T : S3 ⊆ T := by
    intro u hu; exact (hcl_adj u (hC3 hu)).1
  have hS3c : S3.card = 3 := by
    rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  have hTsdiff : (T \ S3).card = 2 := by
    have := card_sdiff_add_card_eq_card hS3T
    omega
  have hm1 : 12 ≤ ∑ u ∈ S3, ∑ v ∈ T, arc G u v := by
    have h4 : ∀ u ∈ S3, 4 ≤ ∑ v ∈ T, arc G u v := by
      intro u hu
      obtain ⟨huT, hadj⟩ := hcl_adj u (hC3 hu)
      have hsub : T.erase u ⊆ T.filter (G.Adj u) := fun v hv =>
        mem_filter.mpr ⟨mem_of_mem_erase hv, hadj v (mem_of_mem_erase hv) (mem_erase.mp hv).1⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem huT, hTcard, ← sum_arc_eq_card_filter G T u] at hc
      exact hc
    calc 12 = ∑ _u ∈ S3, 4 := by rw [sum_const, hS3c]; rfl
      _ ≤ ∑ u ∈ S3, ∑ v ∈ T, arc G u v := sum_le_sum h4
  have hm2 : 6 ≤ ∑ w ∈ T \ S3, ∑ v ∈ T, arc G w v := by
    have h3 : ∀ w ∈ T \ S3, 3 ≤ ∑ v ∈ T, arc G w v := by
      intro w hw
      obtain ⟨hwT, hwS⟩ := mem_sdiff.mp hw
      have hsub : S3 ⊆ T.filter (G.Adj w) := fun u hu =>
        mem_filter.mpr ⟨hS3T hu, ((hcl_adj u (hC3 hu)).2 w hwT (fun e => hwS (e ▸ hu))).symm⟩
      have hc := card_le_card hsub
      rw [hS3c, ← sum_arc_eq_card_filter G T w] at hc
      exact hc
    calc 6 = ∑ _w ∈ T \ S3, 3 := by rw [sum_const, hTsdiff]; rfl
      _ ≤ ∑ w ∈ T \ S3, ∑ v ∈ T, arc G w v := sum_le_sum h3
  have hmass : 18 ≤ mass G T := by
    unfold mass
    rw [← sum_sdiff hS3T]
    omega
  exact not_lt_of_ge hmass (no_almost_k5 G h T hTcard)

lemma clique4_same_cluster {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    {Q : Finset V} (hQc : Q.card = 4) (hQ : G.IsClique Q)
    {u v : V} (huQ : u ∈ Q) (huL : u ∈ low G) (hvQ : v ∈ Q) (hvL : v ∈ low G) :
    v ∈ cluster G u := by
  rw [mem_cluster]
  refine ⟨hvL, ?_⟩
  by_cases huv : u = v
  · subst huv; rfl
  have hadj : G.Adj u v := hQ huQ hvQ huv
  refine (sameClosed_iff_away G huv).mpr ⟨hadj, shared_neighbors G h (not_denseProper G h) huL hvL hadj ?_⟩
  have hsub : (Q.erase u).erase v ⊆ Away G u v ∩ Away G v u := by
    intro w hw
    obtain ⟨hwv, hwu⟩ := mem_erase.mp hw
    obtain ⟨hwu', hwQ⟩ := mem_erase.mp hwu
    exact mem_inter.mpr
      ⟨mem_erase.mpr ⟨hwv, (G.mem_neighborFinset u w).mpr (hQ huQ hwQ hwu'.symm)⟩,
       mem_erase.mpr ⟨hwu', (G.mem_neighborFinset v w).mpr (hQ hvQ hwQ hwv.symm)⟩⟩
  have hc := card_le_card hsub
  have hv_er : v ∈ Q.erase u := mem_erase.mpr ⟨Ne.symm huv, hvQ⟩
  rw [card_erase_of_mem hv_er, card_erase_of_mem huQ, hQc] at hc
  exact hc

lemma clique4_cluster_subset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    {Q : Finset V} (hQc : Q.card = 4) (hQ : G.IsClique Q)
    {u : V} (huQ : u ∈ Q) : cluster G u ⊆ Q := by
  intro w hw
  by_contra hwQ
  have hwu : u ≠ w := fun e => hwQ (e ▸ huQ)
  obtain ⟨_, heq⟩ := (mem_cluster G).mp hw
  obtain ⟨huw, _⟩ := (sameClosed_iff_away G hwu).mp heq
  let T := insert w Q
  have hTc : T.card = 5 := by rw [card_insert_of_notMem hwQ, hQc]
  have hTcl : G.IsClique T := by
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | haQ <;> rcases mem_insert.mp hb with rfl | hbQ
    · exact (hab rfl).elim
    · by_cases hbu : b = u
      · exact hbu ▸ huw.symm
      · have hb_in : b ∈ insert u (G.neighborSet u) :=
          Set.mem_insert_of_mem u (hQ huQ hbQ (Ne.symm hbu))
        rw [heq] at hb_in
        exact (Set.mem_insert_iff.mp hb_in).resolve_left hab.symm
    · by_cases hau : a = u
      · exact hau ▸ huw
      · have ha_in : a ∈ insert u (G.neighborSet u) :=
          Set.mem_insert_of_mem u (hQ huQ haQ (Ne.symm hau))
        rw [heq] at ha_in
        exact ((Set.mem_insert_iff.mp ha_in).resolve_left hab).symm
    · exact hQ haQ hbQ hab
  have hmass : 20 ≤ mass G T := by
    have h4 : ∀ a ∈ T, 4 ≤ ∑ b ∈ T, arc G a b := by
      intro a ha
      have hsub : T.erase a ⊆ T.filter (G.Adj a) := fun b hb =>
        mem_filter.mpr ⟨mem_of_mem_erase hb, hTcl ha (mem_of_mem_erase hb) (mem_erase.mp hb).1.symm⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem ha, hTc, ← sum_arc_eq_card_filter G T a] at hc
      exact hc
    calc 20 = ∑ _a ∈ T, 4 := by rw [sum_const, hTc]; rfl
      _ ≤ mass G T := sum_le_sum h4
  have := no_almost_k5 G h T hTc
  omega

lemma clique4_low_le_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    {Q : Finset V} (hQc : Q.card = 4) (hQ : G.IsClique Q) :
    (Q ∩ low G).card ≤ 2 := by
  rcases (Q ∩ low G).eq_empty_or_nonempty with he | ⟨u, hu⟩
  · simp [he]
  · obtain ⟨huQ, huL⟩ := mem_inter.mp hu
    have hsub : Q ∩ low G ⊆ cluster G u := fun v hv =>
      clique4_same_cluster G h hQc hQ huQ huL (mem_inter.mp hv).1 (mem_inter.mp hv).2
    exact (card_le_card hsub).trans (cluster_card_le_two G h huL)

def NoDenseAway {W : Type} (J : SimpleGraph W) (u : W) : Prop :=
  ∀ T : Finset W, u ∉ T → 5 ≤ T.card → 4 * mass J T + 18 < 18 * T.card

lemma arc_row_eq_degree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ w : V, arc G v w = G.degree v := by
  classical
  rw [sum_arc_eq_card_filter G univ v]
  have e : univ.filter (G.Adj v) = G.neighborFinset v := by ext; simp
  rw [e, card_neighborFinset_eq_degree]

lemma ore_special_clique {W : Type} [Fintype W] (J : SimpleGraph W) (ho : Ore W J)
    (u : W) (hu : NoDenseAway J u) :
    ∃ Q : Finset W, Q.card = 4 ∧ J.IsClique Q ∧ u ∉ Q ∧
      ∀ v ∈ Q, ∑ w : W, arc J v w = 4 := by
  classical
  let P : (W0 : Type) → SimpleGraph W0 → Prop := fun W0 K =>
    Finite W0 ∧ ¬ K.Colorable 4 ∧
      ∀ [Fintype W0], 18 * Fintype.card W0 = 8 * K.edgeSet.ncard + 10 ∧
        ∀ u0 : W0, NoDenseAway K u0 →
          ∃ Q : Finset W0, Q.card = 4 ∧ K.IsClique Q ∧ u0 ∉ Q ∧
            ∀ v ∈ Q, ∑ w : W0, arc K v w = 4
  suffices hP : P W J from (hP.2.2).2 u hu
  apply ho P
  · rintro W0 K ⟨iso⟩
    have hnc : ¬ K.Colorable 4 := by
      rintro ⟨c⟩
      have hinj : Function.Injective (fun i : Fin 5 => c (iso.symm i)) := by
        intro i j hij; by_contra hne
        exact c.valid (iso.symm.map_rel_iff.mpr hne) hij
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    refine ⟨Finite.of_equiv _ iso.toEquiv.symm, hnc, ?_⟩
    intro instW0
    have hcard5 : Fintype.card W0 = 5 := by
      simpa using Fintype.card_congr iso.toEquiv
    have hpot : 18 * Fintype.card W0 = 8 * K.edgeSet.ncard + 10 := by
      have h2 := iso.card_edgeFinset_eq
      have h3 : K.edgeSet.ncard = K.edgeFinset.card := by
        rw [← K.coe_edgeFinset, Set.ncard_coe_finset]
      rw [hcard5, h3, h2, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    refine ⟨hpot, fun u0 _ => ?_⟩
    let _ : DecidableEq W0 := Classical.decEq W0
    let Q : Finset W0 := univ.erase u0
    have hQc : Q.card = 4 := by rw [card_erase_of_mem (mem_univ u0), card_univ, hcard5]
    have hQcl : K.IsClique Q := fun a _ b _ hab => iso.map_rel_iff.mp (iso.injective.ne hab)
    refine ⟨Q, hQc, hQcl, notMem_erase u0 univ, fun v _ => ?_⟩
    have hv_adj : ∀ w : W0, K.Adj v w ↔ w ≠ v := fun w =>
      ⟨fun h => h.ne.symm, fun h => iso.map_rel_iff.mp (iso.injective.ne h.symm)⟩
    have hfilt : (univ : Finset W0).filter (K.Adj v) = univ.erase v := by
      ext w; simp [hv_adj]
    simp only [arc, sum_boole, hfilt, Nat.cast_id]
    rw [card_erase_of_mem (mem_univ v), card_univ, hcard5]
  · intro M N W0 A B K x y z S e hA hB hxy hs ht hm hn hmn
    let _ : Finite M := hA.1
    let _ : Finite N := hB.1
    let _ := Fintype.ofFinite M
    let _ := Fintype.ofFinite N
    let _ : DecidableEq M := Classical.decEq M
    let _ : DecidableEq N := Classical.decEq N
    have hKnc : ¬ K.Colorable 4 := comp_ncol A B K x y z S e hm hn hmn hA.2.1 hB.2.1
    refine ⟨Finite.of_equiv _ e, hKnc, ?_⟩
    intro instW0
    let _ : DecidableEq W0 := Classical.decEq W0
    obtain ⟨hApot, _⟩ := hA.2.2
    obtain ⟨hBpot, hBspec⟩ := hB.2.2
    have hKpot : 18 * Fintype.card W0 = 8 * K.edgeSet.ncard + 10 := by
      have h1 := ore_edges A B K x y z S e hxy hm hn hmn
      have h2 := Fintype.card_congr e
      rw [Fintype.card_sum] at h2
      have h3 := Fintype.sum_eq_add_sum_subtype_ne (fun _ : N => (1 : ℕ)) z
      simp only [sum_const, card_univ, smul_eq_mul, mul_one] at h3
      omega
    refine ⟨hKpot, fun u0 hu0 => ?_⟩
    have hM5 : 5 ≤ Fintype.card M := by
      by_contra! hle
      exact hA.2.1 (SimpleGraph.Colorable.mono (by omega : Fintype.card M ≤ 4) A.colorable_of_fintype)
    let embL : M ↪ W0 := ⟨fun m => e (.inl m), fun _ _ h => by simpa using e.injective h⟩
    let embR : {n : N // n ≠ z} ↪ W0 := ⟨fun n => e (.inr n), fun _ _ h => by simpa using e.injective h⟩
    let TM : Finset W0 := univ.map embL
    have hTMc : TM.card = Fintype.card M := by simp [TM]
    have hTMmass : mass K TM + 2 = 2 * A.edgeSet.ncard := by
      have her := edge_remove A K x y (fun m => e (.inl m)) hxy hm
      unfold mass
      simp only [TM, sum_map]
      exact her
    have hu0TM : u0 ∈ TM := by
      by_contra hnot
      have := hu0 TM hnot (by omega)
      omega
    obtain ⟨mu, _, rfl⟩ := mem_map.mp hu0TM
    have hBz : NoDenseAway B z := by
      intro TB hzTB hTB5
      let toSubB : ↥TB ↪ {n : N // n ≠ z} :=
        ⟨fun p => ⟨p.val, fun h => hzTB (h ▸ p.property)⟩,
          fun p1 p2 h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      let subB : Finset {n : N // n ≠ z} := TB.attach.map toSubB
      let TW : Finset W0 := subB.map embR
      have hTWc : TW.card = TB.card := by simp [TW, subB]
      have hu0TW : embL mu ∉ TW := by
        intro hmem
        obtain ⟨n, _, hn_eq⟩ := mem_map.mp hmem
        exact neRL z e n mu hn_eq
      have hTWmass : mass K TW = mass B TB := by
        unfold mass
        simp only [TW, subB, sum_map]
        rw [← sum_attach (s := TB)]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_attach (s := TB)]
        refine sum_congr rfl fun b _ => ?_
        change arc K (e (.inr ⟨a.val, fun h => hzTB (h ▸ a.property)⟩))
          (e (.inr ⟨b.val, fun h => hzTB (h ▸ b.property)⟩)) = arc B a.val b.val
        simp only [arc, hn]
      have hlt := hu0 TW hu0TW (by omega)
      omega
    obtain ⟨QB, hQBc, hQBcl, hzQB, hQBdeg⟩ := hBspec z hBz
    let toSubQ : ↥QB ↪ {n : N // n ≠ z} :=
      ⟨fun p => ⟨p.val, fun h => hzQB (h ▸ p.property)⟩,
        fun p1 p2 h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    let subQ : Finset {n : N // n ≠ z} := QB.attach.map toSubQ
    let QW : Finset W0 := subQ.map embR
    have hQWc : QW.card = 4 := by simp [QW, subQ, hQBc]
    have hu0QW : embL mu ∉ QW := by
      intro hmem
      obtain ⟨n, _, hn_eq⟩ := mem_map.mp hmem
      exact neRL z e n mu hn_eq
    have hQWcl : K.IsClique QW := by
      intro v1 hv1 v2 hv2 hne
      obtain ⟨n1, hn1, rfl⟩ := mem_map.mp hv1
      obtain ⟨p1, _, rfl⟩ := mem_map.mp hn1
      obtain ⟨n2, hn2, rfl⟩ := mem_map.mp hv2
      obtain ⟨p2, _, rfl⟩ := mem_map.mp hn2
      dsimp only [Function.Embedding.coeFn_mk, embR] at hne ⊢
      refine (hn _ _).mpr (hQBcl p1.property p2.property ?_)
      intro heq
      exact hne (by simp [Subtype.ext heq])
    refine ⟨QW, hQWc, hQWcl, hu0QW, fun v hv => ?_⟩
    obtain ⟨n, hn_mem, rfl⟩ := mem_map.mp hv
    obtain ⟨p, _, rfl⟩ := mem_map.mp hn_mem
    dsimp only [Function.Embedding.coeFn_mk, embR]
    let n0 : {n : N // n ≠ z} := ⟨p.val, fun h => hzQB (h ▸ p.property)⟩
    change ∑ w : W0, arc K (e (.inr n0)) w = 4
    have hsumW : ∑ w : W0, arc K (e (.inr n0)) w =
        (∑ m : M, arc K (e (.inl m)) (e (.inr n0))) +
          ∑ n' : {n : N // n ≠ z}, arc K (e (.inr n0)) (e (.inr n')) := by
      rw [← Fintype.sum_equiv e _ (fun w => arc K (e (.inr n0)) w) (fun _ => rfl),
        Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) (sum_congr rfl fun m _ => arc_symm K _ _) rfl
    have hcross : ∑ m : M, arc K (e (.inl m)) (e (.inr n0)) = arc B z n0.val := by
      by_cases hs0 : n0.val ∈ S
      · have h1 : ∀ m, arc K (e (.inl m)) (e (.inr n0)) = if m = x then arc B z n0.val else 0 := by
          intro m; by_cases hmx : m = x <;> simp [arc, hmn, hs0, hmx]
        simp [h1]
      · have h1 : ∀ m, arc K (e (.inl m)) (e (.inr n0)) = if m = y then arc B z n0.val else 0 := by
          intro m; by_cases hmy : m = y <;> simp [arc, hmn, hs0, hmy]
        simp [h1]
    have hright : ∑ n' : {n : N // n ≠ z}, arc K (e (.inr n0)) (e (.inr n')) =
        ∑ n' : {n : N // n ≠ z}, arc B n0.val n'.val :=
      sum_congr rfl fun n' _ => by simp only [arc, hn]
    have hBsum : ∑ w : N, arc B n0.val w =
        arc B z n0.val + ∑ n' : {n : N // n ≠ z}, arc B n0.val n'.val := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ z, arc_symm B n0.val z]
    rw [hsumW, hcross, hright, ← hBsum]
    exact hQBdeg p.val p.property

end BK5

namespace BK5

lemma extend_inj_perm (X : Finset Hue) (g : Hue → Hue)
    (hinj : ∀ i ∈ X, ∀ j ∈ X, g i = g j → i = j) :
    ∃ π : Equiv.Perm Hue, ∀ i ∈ X, π i = g i := by
  induction X using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨π0, hπ0⟩ := ih (fun i hi j hj =>
      hinj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    let π := π0.trans (Equiv.swap (π0 a) (g a))
    refine ⟨π, fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl | his
    · dsimp only [π, Equiv.trans_apply]
      exact Equiv.swap_apply_left _ _
    · have hia : i ≠ a := fun e => ha (e ▸ his)
      have h1 : π0 i ≠ π0 a := π0.injective.ne hia
      have h2 : π0 i ≠ g a := by
        rw [hπ0 i his]
        exact fun e => ha (hinj i (mem_insert_of_mem his) a (mem_insert_self a s) e ▸ his)
      dsimp only [π, Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact hπ0 i his

noncomputable abbrev ActiveHue {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (c : V → Hue) : Finset Hue :=
  (border G R).image c

def activeFold {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (c : V → Hue) :
    SimpleGraph (Exterior R ⊕ ↥(ActiveHue G R c)) where
  Adj
    | .inl x, .inl y => G.Adj x.val y.val
    | .inr i, .inr j => i ≠ j
    | .inl x, .inr i => ∃ y ∈ R, G.Adj x.val y ∧ c y = i.val
    | .inr i, .inl x => ∃ y ∈ R, G.Adj x.val y ∧ c y = i.val
  symm.symm := by
    intro x y h
    cases x <;> cases y
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact Ne.symm h
  loopless.irrefl := by
    intro x
    cases x with
    | inl x => exact G.loopless.irrefl x.val
    | inr _ => exact fun h => h rfl

lemma activeFold_uncolorable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : Critical G) (R : Finset V) (c : V → Hue)
    (hcr : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y) :
    ¬ (activeFold G R c).Colorable 4 := by
  classical
  rintro ⟨f⟩
  let X := ActiveHue G R c
  let g : Hue → Hue := fun i => if hi : i ∈ X then f (.inr ⟨i, hi⟩) else 0
  have hinj : ∀ i ∈ X, ∀ j ∈ X, g i = g j → i = j := by
    intro i hi j hj heq
    simp only [g, dif_pos hi, dif_pos hj] at heq
    by_contra hne
    exact f.valid (show (activeFold G R c).Adj (.inr ⟨i, hi⟩) (.inr ⟨j, hj⟩) from
      fun e => hne (congrArg Subtype.val e)) heq
  obtain ⟨π, hπ⟩ := extend_inj_perm X g hinj
  apply hc.1
  refine ⟨SimpleGraph.Coloring.mk
    (fun u => if hu : u ∈ R then π (c u) else f (.inl ⟨u, hu⟩)) ?_⟩
  intro u v huv
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp only [hu, hv, dite_true, dite_false]
  · exact π.injective.ne (hcr u hu v hv huv)
  · have huB : u ∈ border G R := (mem_border G).mpr ⟨hu, v, hv, huv.symm⟩
    have hcuX : c u ∈ X := mem_image_of_mem c huB
    rw [hπ (c u) hcuX]
    simp only [g, dif_pos hcuX]
    exact (f.valid (show (activeFold G R c).Adj (.inl ⟨v, hv⟩) (.inr ⟨c u, hcuX⟩) from
      ⟨u, hu, huv.symm, rfl⟩)).symm
  · have hvB : v ∈ border G R := (mem_border G).mpr ⟨hv, u, hu, huv⟩
    have hcvX : c v ∈ X := mem_image_of_mem c hvB
    rw [hπ (c v) hcvX]
    simp only [g, dif_pos hcvX]
    exact f.valid (show (activeFold G R c).Adj (.inl ⟨u, hu⟩) (.inr ⟨c v, hcvX⟩) from
      ⟨v, hv, huv, rfl⟩)
  · exact f.valid (show (activeFold G R c).Adj (.inl ⟨u, hu⟩) (.inl ⟨v, hv⟩) from huv)

lemma activeFold_cross_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (c : V → Hue)
    (x : Exterior R) (C : Finset ↥(ActiveHue G R c)) :
    let Cval := C.map (Function.Embedding.subtype _)
    (∑ i ∈ C, arc (activeFold G R c) (.inl x) (.inr i)) +
      (∑ y ∈ R.filter (fun y => c y ∉ Cval), arc G x.val y) ≤
      ∑ y ∈ R, arc G x.val y := by
  classical
  let K := activeFold G R c
  let Cval := C.map (Function.Embedding.subtype _)
  let N_R := R.filter (G.Adj x.val)
  let Rin := N_R.filter (fun y => c y ∈ Cval)
  let Rout := N_R.filter (fun y => c y ∉ Cval)
  have hsplit : Rin.card + Rout.card = N_R.card := card_filter_add_card_filter_not _
  have hNR : N_R.card = ∑ y ∈ R, arc G x.val y :=
    (sum_arc_eq_card_filter G R x.val).symm
  have hRout : Rout.card = ∑ y ∈ R.filter (fun y => c y ∉ Cval), arc G x.val y := by
    have he : Rout = (R.filter (fun y => c y ∉ Cval)).filter (G.Adj x.val) := by
      ext y; simp only [Rout, N_R, mem_filter]; tauto
    rw [he]
    exact (sum_arc_eq_card_filter G (R.filter (fun y => c y ∉ Cval)) x.val).symm
  have hsub : (C.filter (fun i => K.Adj (.inl x) (.inr i))).map (Function.Embedding.subtype _) ⊆
      Rin.image c := by
    intro col hcol
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hcol
    obtain ⟨hiC, y, hyR, hxy, hcy⟩ := mem_filter.mp hi
    have hiCval : i.val ∈ Cval := mem_map.mpr ⟨i, hiC, rfl⟩
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨hyR, hxy⟩, hcy ▸ hiCval⟩, hcy⟩
  have h1 : ∑ i ∈ C, arc K (.inl x) (.inr i) =
      (C.filter (fun i => K.Adj (.inl x) (.inr i))).card := by
    unfold arc
    rw [card_filter]
  have h2 : (C.filter (fun i => K.Adj (.inl x) (.inr i))).card ≤ Rin.card := by
    rw [← card_map (Function.Embedding.subtype _)]
    exact (card_le_card hsub).trans card_image_le
  change (∑ i ∈ C, arc K (.inl x) (.inr i)) +
    (∑ y ∈ R.filter (fun y => c y ∉ Cval), arc G x.val y) ≤ ∑ y ∈ R, arc G x.val y
  omega

lemma activeFold_lift {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (c : V → Hue)
    (S : Finset (Exterior R ⊕ ↥(ActiveHue G R c))) :
    let WL := S.toLeft.map (Function.Embedding.subtype _)
    let Cval := S.toRight.map (Function.Embedding.subtype _)
    Disjoint WL R ∧ (WL ∪ R).card = R.card + S.toLeft.card ∧
      mass (activeFold G R c) S + mass G R +
        2 * ∑ x ∈ WL, ∑ y ∈ R.filter (fun y => c y ∉ Cval), arc G x y ≤
      mass G (WL ∪ R) + S.toRight.card * (S.toRight.card - 1) := by
  let K := activeFold G R c
  let WL := S.toLeft.map (Function.Embedding.subtype _)
  let Cval := S.toRight.map (Function.Embedding.subtype _)
  have hd : Disjoint WL R := by
    refine Finset.disjoint_left.mpr fun a ha => ?_
    obtain ⟨y, _, rfl⟩ := mem_map.mp ha
    exact y.2
  have hcard : (WL ∪ R).card = R.card + S.toLeft.card := by
    rw [card_union_of_disjoint hd, add_comm, card_map]
  have hL : mass K (S.toLeft.map .inl) = mass G WL := by
    simp only [mass, WL, sum_map, Function.Embedding.inl_apply, Function.Embedding.coe_subtype]
    rfl
  have hR := mass_bound K (S.toRight.map .inr)
  rw [card_map] at hR
  have hC : (∑ x ∈ S.toLeft, ∑ i ∈ S.toRight, arc K (.inl x) (.inr i)) +
      (∑ x ∈ WL, ∑ y ∈ R.filter (fun y => c y ∉ Cval), arc G x y) ≤
      ∑ x ∈ WL, ∑ y ∈ R, arc G x y := by
    dsimp only [WL]
    rw [sum_map, sum_map, ← sum_add_distrib]
    exact sum_le_sum fun x _ => activeFold_cross_le G R c x S.toRight
  refine ⟨hd, hcard, ?_⟩
  change mass K S + mass G R +
    2 * ∑ x ∈ WL, ∑ y ∈ R.filter (fun y => c y ∉ Cval), arc G x y ≤
    mass G (WL ∪ R) + S.toRight.card * (S.toRight.card - 1)
  rw [mass_sum K S, hL, mass_union G WL R hd]
  omega

lemma ore_top_decomp {W : Type} [Fintype W] (K : SimpleGraph W) (ho : Ore W K) :
    Fintype.card W = 5 ∨
      ∃ (M N : Type) (_ : Fintype M) (_ : Fintype N) (A : SimpleGraph M) (B : SimpleGraph N)
        (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
        Ore M A ∧ Ore N B ∧ A.Adj x y ∧ (∃ n ∈ S, B.Adj z n) ∧ (∃ n ∉ S, B.Adj z n) ∧
        (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) ∧
        (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') ∧
        (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
          B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) := by
  classical
  let P : (W0 : Type) → SimpleGraph W0 → Prop := fun W0 J =>
    Finite W0 ∧ Ore W0 J ∧
      ((∀ [Fintype W0], Fintype.card W0 = 5) ∨
        ∃ (M N : Type) (_ : Finite M) (_ : Finite N) (A : SimpleGraph M) (B : SimpleGraph N)
          (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W0),
          Ore M A ∧ Ore N B ∧ A.Adj x y ∧ (∃ n ∈ S, B.Adj z n) ∧ (∃ n ∉ S, B.Adj z n) ∧
          (∀ m m', J.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) ∧
          (∀ n n', J.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') ∧
          (∀ m n, J.Adj (e (.inl m)) (e (.inr n)) ↔
            B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)))
  have hP : P W K := by
    apply ho P
    · rintro W0 J ⟨iso⟩
      refine ⟨Finite.of_equiv _ iso.toEquiv.symm, fun P' hb _ => hb W0 J ⟨iso⟩,
        .inl (by
          intro inst
          have hc := @Fintype.card_congr _ _ inst _ iso.toEquiv
          simpa using hc)⟩
    · intro M N W0 A B J x y z S e hA hB hxy hs ht hm hn hmn
      let _ : Finite M := hA.1
      let _ : Finite N := hB.1
      refine ⟨Finite.of_equiv _ e,
        fun P' hb hc => hc M N W0 A B J x y z S e (hA.2.1 P' hb hc) (hB.2.1 P' hb hc)
          hxy hs ht hm hn hmn,
        .inr ⟨M, N, hA.1, hB.1, A, B, x, y, z, S, e, hA.2.1, hB.2.1, hxy, hs, ht, hm, hn, hmn⟩⟩
  rcases hP.2.2 with h5 | ⟨M, N, fM, fN, A, B, x, y, z, S, e, rest⟩
  · exact .inl h5
  · let _ := Fintype.ofFinite M
    let _ := Fintype.ofFinite N
    exact .inr ⟨M, N, inferInstance, inferInstance, A, B, x, y, z, S, e, rest⟩

lemma activeFold_deg_of_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (c : V → Hue) (x : Exterior R)
    (heq : ∑ i : ↥(ActiveHue G R c), arc (activeFold G R c) (.inl x) (.inr i) =
      ∑ y ∈ R, arc G x.val y) :
    ∑ w : Exterior R ⊕ ↥(ActiveHue G R c), arc (activeFold G R c) (.inl x) w =
      G.degree x.val := by
  let K := activeFold G R c
  rw [Fintype.sum_sum_type]
  change (∑ y : Exterior R, arc G x.val y.val) +
    (∑ i : ↥(ActiveHue G R c), arc K (.inl x) (.inr i)) = G.degree x.val
  rw [heq]
  have hcompl : ∑ y : Exterior R, arc G x.val y.val = ∑ y ∈ Rᶜ, arc G x.val y := by
    rw [← sum_subtype Rᶜ (p := fun y => y ∉ R) (fun _ => mem_compl)]
  have hcu : Rᶜ ∪ R = univ := by ext z; by_cases hz : z ∈ R <;> simp [hz]
  rw [hcompl, ← sum_union disjoint_compl_left, hcu, arc_row_eq_degree G x.val]

private lemma activeFold_no_right_pure {V M N : Type} [Fintype V] [DecidableEq V]
    [Fintype M] [Fintype N] (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hRne : R.Nonempty) (c : V → Hue)
    (B : SimpleGraph N) (hOreB : Ore N B) (x y : M) (z : N) (S : Set N)
    (e : M ⊕ {n : N // n ≠ z} ≃ Exterior R ⊕ ↥(ActiveHue G R c))
    (hn : ∀ n n', (activeFold G R c).Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n')
    (hmn : ∀ m n, (activeFold G R c).Adj (e (.inl m)) (e (.inr n)) ↔
      B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S))
    (hdeg : ∀ v : Exterior R, ∑ w, arc (activeFold G R c) (.inl v) w = G.degree v.val)
    (hpure : ∀ (n : {n : N // n ≠ z}) (i : ↥(ActiveHue G R c)), e (.inr n) ≠ .inr i) :
    False := by
  classical
  let _ : DecidableEq N := Classical.decEq N
  let K := activeFold G R c
  have hfR_ex : ∀ n : {n : N // n ≠ z}, ∃ v : Exterior R, e (.inr n) = .inl v := by
    intro n
    rcases he : e (.inr n) with v | i
    · exact ⟨v, rfl⟩
    · exact (hpure n i he).elim
  choose fR hfR using hfR_ex
  have hfR_inj : Function.Injective (fun n : {n : N // n ≠ z} => (fR n).val) := by
    intro n1 n2 heq
    have h1 : fR n1 = fR n2 := Subtype.ext heq
    have h2 : e (.inr n1) = e (.inr n2) := (hfR n1).trans (h1 ▸ (hfR n2).symm)
    simpa using e.injective h2
  let embV : {n : N // n ≠ z} ↪ V := ⟨fun n => (fR n).val, hfR_inj⟩
  have hadj_emb : ∀ n1 n2 : {n : N // n ≠ z}, B.Adj n1.val n2.val ↔ G.Adj (embV n1) (embV n2) := by
    intro n1 n2
    rw [← hn n1 n2, hfR n1, hfR n2]
    rfl
  have hBz : NoDenseAway B z := by
    intro TB hzTB hTB5
    let toSubB : ↥TB ↪ {n : N // n ≠ z} :=
      ⟨fun p => ⟨p.val, fun hz => hzTB (hz ▸ p.property)⟩,
        fun p1 p2 hp => Subtype.ext (by simpa using congrArg Subtype.val hp)⟩
    let subB : Finset {n : N // n ≠ z} := TB.attach.map toSubB
    let TV : Finset V := subB.map embV
    have hTVc : TV.card = TB.card := by simp [TV, subB]
    have hTVn : TV ≠ univ := by
      obtain ⟨r0, hr0⟩ := hRne
      intro heq
      have : r0 ∈ TV := heq ▸ mem_univ r0
      obtain ⟨n, _, hn_eq⟩ := mem_map.mp this
      have hfn : (fR n).val = r0 := hn_eq
      exact (fR n).property (hfn ▸ hr0)
    have hTVmass : mass B TB = mass G TV := by
      unfold mass
      simp only [TV, subB, sum_map]
      rw [← sum_attach (s := TB)]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_attach (s := TB)]
      refine sum_congr rfl fun b _ => ?_
      let na : {n : N // n ≠ z} := ⟨a.val, fun hz => hzTB (hz ▸ a.property)⟩
      let nb : {n : N // n ≠ z} := ⟨b.val, fun hz => hzTB (hz ▸ b.property)⟩
      change arc B na.val nb.val = arc G (embV na) (embV nb)
      simp only [arc, hadj_emb]
      by_cases h' : G.Adj (embV na) (embV nb) <;> simp [h']
    have h20 := proper_bound_twenty G h TV (by omega) hTVn
    omega
  obtain ⟨QB, hQBc, hQBcl, hzQB, hQBdeg⟩ := ore_special_clique B hOreB z hBz
  let toSubQ : ↥QB ↪ {n : N // n ≠ z} :=
    ⟨fun p => ⟨p.val, fun hz => hzQB (hz ▸ p.property)⟩,
      fun p1 p2 hp => Subtype.ext (by simpa using congrArg Subtype.val hp)⟩
  let subQ : Finset {n : N // n ≠ z} := QB.attach.map toSubQ
  let QV : Finset V := subQ.map embV
  have hQVc : QV.card = 4 := by simp [QV, subQ, hQBc]
  have hQVcl : G.IsClique QV := by
    intro u1 hu1 u2 hu2 hne
    obtain ⟨n1, hn1, rfl⟩ := mem_map.mp hu1
    obtain ⟨p1, _, rfl⟩ := mem_map.mp hn1
    obtain ⟨n2, hn2, rfl⟩ := mem_map.mp hu2
    obtain ⟨p2, _, rfl⟩ := mem_map.mp hn2
    refine (hadj_emb _ _).mp (hQBcl p1.property p2.property ?_)
    intro heq
    exact hne (by dsimp [embV] at *; congr 2; exact Subtype.ext heq)
  have hQVlow : QV ⊆ QV ∩ low G := by
    intro u hu
    refine mem_inter.mpr ⟨hu, mem_filter.mpr ⟨mem_univ u, ?_⟩⟩
    obtain ⟨n0, hn0, rfl⟩ := mem_map.mp hu
    obtain ⟨p, _, rfl⟩ := mem_map.mp hn0
    let n : {n : N // n ≠ z} := ⟨p.val, fun hz => hzQB (hz ▸ p.property)⟩
    change G.degree (fR n).val = 4
    rw [← hdeg (fR n), ← hfR n]
    have hsumW : ∑ w, arc K (e (.inr n)) w =
        (∑ m : M, arc K (e (.inl m)) (e (.inr n))) +
          ∑ n' : {n : N // n ≠ z}, arc K (e (.inr n)) (e (.inr n')) := by
      rw [← Fintype.sum_equiv e _ (fun w => arc K (e (.inr n)) w) (fun _ => rfl),
        Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) (sum_congr rfl fun m _ => arc_symm K _ _) rfl
    have hcross : ∑ m : M, arc K (e (.inl m)) (e (.inr n)) = arc B z n.val := by
      by_cases hs0 : n.val ∈ S
      · have h1 : ∀ m, arc K (e (.inl m)) (e (.inr n)) = if m = x then arc B z n.val else 0 := by
          intro m; by_cases hmx : m = x <;> simp [arc, K, hmn, hs0, hmx]
        simp [h1]
      · have h1 : ∀ m, arc K (e (.inl m)) (e (.inr n)) = if m = y then arc B z n.val else 0 := by
          intro m; by_cases hmy : m = y <;> simp [arc, K, hmn, hs0, hmy]
        simp [h1]
    have hright : ∑ n' : {n : N // n ≠ z}, arc K (e (.inr n)) (e (.inr n')) =
        ∑ n' : {n : N // n ≠ z}, arc B n.val n'.val :=
      sum_congr rfl fun n' _ => by simp only [arc, K, hn]
    have hBsum : ∑ w : N, arc B n.val w =
        arc B z n.val + ∑ n' : {n : N // n ≠ z}, arc B n.val n'.val := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ z, arc_symm B n.val z]
    rw [hsumW, hcross, hright, ← hBsum]
    exact hQBdeg p.val p.property
  have hle2 := clique4_low_le_two G h hQVc hQVcl
  have hge4 := card_le_card hQVlow
  omega

private lemma activeFold_no_left_pure {V M N : Type} [Fintype V] [DecidableEq V]
    [Fintype M] [Fintype N] (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hRne : R.Nonempty) (c : V → Hue)
    (A : SimpleGraph M) (hOreA : Ore M A) (B : SimpleGraph N) (x y : M) (z : N) (S : Set N)
    (e : M ⊕ {n : N // n ≠ z} ≃ Exterior R ⊕ ↥(ActiveHue G R c))
    (hm : ∀ m m', (activeFold G R c).Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y))
    (hmn : ∀ m n, (activeFold G R c).Adj (e (.inl m)) (e (.inr n)) ↔
      B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S))
    (hdeg : ∀ v : Exterior R, ∑ w, arc (activeFold G R c) (.inl v) w = G.degree v.val)
    (u0 v0 : M) (huv0 : u0 = x ∧ v0 = y ∨ u0 = y ∧ v0 = x)
    (hpure : ∀ m : M, m ≠ u0 → ∀ i : ↥(ActiveHue G R c), e (.inl m) ≠ .inr i) :
    False := by
  classical
  let _ : DecidableEq M := Classical.decEq M
  let K := activeFold G R c
  have hfL_ex : ∀ m : {m : M // m ≠ u0}, ∃ v : Exterior R, e (.inl m.val) = .inl v := by
    intro m
    rcases he : e (.inl m.val) with v | i
    · exact ⟨v, rfl⟩
    · exact (hpure m.val m.property i he).elim
  choose fL hfL using hfL_ex
  have hfL_inj : Function.Injective (fun m : {m : M // m ≠ u0} => (fL m).val) := by
    intro m1 m2 heq
    have h1 : fL m1 = fL m2 := Subtype.ext heq
    have h2 : e (.inl m1.val) = e (.inl m2.val) := (hfL m1).trans (h1 ▸ (hfL m2).symm)
    exact Subtype.ext (by simpa using e.injective h2)
  let embV : {m : M // m ≠ u0} ↪ V := ⟨fun m => (fL m).val, hfL_inj⟩
  have hne_xy : ∀ m1 m2 : {m : M // m ≠ u0}, s(m1.val, m2.val) ≠ s(x, y) := by
    intro m1 m2 heq
    rcases huv0 with ⟨hx, _⟩ | ⟨hy, _⟩
    · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact m1.property (h1.trans hx.symm)
      · exact m2.property (h2.trans hx.symm)
    · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact m2.property (h2.trans hy.symm)
      · exact m1.property (h1.trans hy.symm)
  have hadj_emb : ∀ m1 m2 : {m : M // m ≠ u0}, A.Adj m1.val m2.val ↔ G.Adj (embV m1) (embV m2) := by
    intro m1 m2
    have h1 := hm m1.val m2.val
    rw [hfL m1, hfL m2] at h1
    exact ⟨fun ha => h1.mpr ⟨ha, hne_xy m1 m2⟩, fun hg => (h1.mp hg).1⟩
  have hAu0 : NoDenseAway A u0 := by
    intro TA hu0TA hTA5
    let toSubA : ↥TA ↪ {m : M // m ≠ u0} :=
      ⟨fun p => ⟨p.val, fun hu => hu0TA (hu ▸ p.property)⟩,
        fun p1 p2 hp => Subtype.ext (by simpa using congrArg Subtype.val hp)⟩
    let subA : Finset {m : M // m ≠ u0} := TA.attach.map toSubA
    let TV : Finset V := subA.map embV
    have hTVc : TV.card = TA.card := by simp [TV, subA]
    have hTVn : TV ≠ univ := by
      obtain ⟨r0, hr0⟩ := hRne
      intro heq
      have : r0 ∈ TV := heq ▸ mem_univ r0
      obtain ⟨m, _, hm_eq⟩ := mem_map.mp this
      have hfm : (fL m).val = r0 := hm_eq
      exact (fL m).property (hfm ▸ hr0)
    have hTVmass : mass A TA = mass G TV := by
      unfold mass
      simp only [TV, subA, sum_map]
      rw [← sum_attach (s := TA)]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_attach (s := TA)]
      refine sum_congr rfl fun b _ => ?_
      let ma : {m : M // m ≠ u0} := ⟨a.val, fun hu => hu0TA (hu ▸ a.property)⟩
      let mb : {m : M // m ≠ u0} := ⟨b.val, fun hu => hu0TA (hu ▸ b.property)⟩
      change arc A ma.val mb.val = arc G (embV ma) (embV mb)
      simp only [arc, hadj_emb]
      by_cases h' : G.Adj (embV ma) (embV mb) <;> simp [h']
    have h20 := proper_bound_twenty G h TV (by omega) hTVn
    omega
  obtain ⟨QA, hQAc, hQAcl, hu0QA, hQAdeg⟩ := ore_special_clique A hOreA u0 hAu0
  let toSubQA : ↥QA ↪ {m : M // m ≠ u0} :=
    ⟨fun p => ⟨p.val, fun hu => hu0QA (hu ▸ p.property)⟩,
      fun p1 p2 hp => Subtype.ext (by simpa using congrArg Subtype.val hp)⟩
  let subQ : Finset {m : M // m ≠ u0} := QA.attach.map toSubQA
  let QV : Finset V := subQ.map embV
  have hQVc : QV.card = 4 := by simp [QV, subQ, hQAc]
  have hQVcl : G.IsClique QV := by
    intro u1 hu1 u2 hu2 hne
    obtain ⟨m1, hm1, rfl⟩ := mem_map.mp hu1
    obtain ⟨p1, _, rfl⟩ := mem_map.mp hm1
    obtain ⟨m2, hm2, rfl⟩ := mem_map.mp hu2
    obtain ⟨p2, _, rfl⟩ := mem_map.mp hm2
    refine (hadj_emb _ _).mp (hQAcl p1.property p2.property ?_)
    intro heq
    exact hne (by dsimp [embV] at *; congr 2; exact Subtype.ext heq)
  let QA' := QA.erase v0
  have hQA'c : 3 ≤ QA'.card := by
    dsimp only [QA']
    have := pred_card_le_card_erase (s := QA) (a := v0)
    omega
  let toSubQA' : ↥QA' ↪ {m : M // m ≠ u0} :=
    ⟨fun p => ⟨p.val, fun hu => hu0QA (hu ▸ mem_of_mem_erase p.property)⟩,
      fun p1 p2 hp => Subtype.ext (by simpa using congrArg Subtype.val hp)⟩
  let subQ' : Finset {m : M // m ≠ u0} := QA'.attach.map toSubQA'
  let QV' : Finset V := subQ'.map embV
  have hQV'c : 3 ≤ QV'.card := by simpa [QV', subQ'] using hQA'c
  have hQV'low : QV' ⊆ QV ∩ low G := by
    intro u hu
    obtain ⟨m0, hm0, rfl⟩ := mem_map.mp hu
    obtain ⟨p, _, rfl⟩ := mem_map.mp hm0
    have hpQA : p.val ∈ QA := mem_of_mem_erase p.property
    have hpv0 : p.val ≠ v0 := (mem_erase.mp p.property).1
    have hpu0 : p.val ≠ u0 := fun hu => hu0QA (hu ▸ hpQA)
    have hpxy : p.val ≠ x ∧ p.val ≠ y := by
      rcases huv0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hpu0, hpv0⟩
      · exact ⟨hpv0, hpu0⟩
    let m : {m : M // m ≠ u0} := ⟨p.val, hpu0⟩
    have huQV : embV m ∈ QV :=
      mem_map.mpr ⟨m, mem_map.mpr ⟨⟨p.val, hpQA⟩, mem_attach _ _, rfl⟩, rfl⟩
    refine mem_inter.mpr ⟨huQV, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    change G.degree (fL m).val = 4
    rw [← hdeg (fL m), ← hfL m]
    have hsumW : ∑ w, arc K (e (.inl p.val)) w =
        (∑ m' : M, arc K (e (.inl p.val)) (e (.inl m'))) +
          ∑ n' : {n : N // n ≠ z}, arc K (e (.inl p.val)) (e (.inr n')) := by
      rw [← Fintype.sum_equiv e _ (fun w => arc K (e (.inl p.val)) w) (fun _ => rfl),
        Fintype.sum_sum_type]
    have hzero : ∑ n' : {n : N // n ≠ z}, arc K (e (.inl p.val)) (e (.inr n')) = 0 := by
      refine sum_eq_zero fun n' _ => ?_
      have hn_adj : ¬ K.Adj (e (.inl p.val)) (e (.inr n')) := by
        intro hadj
        rcases ((hmn p.val n').mp hadj).2 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hpxy.1 h1
        · exact hpxy.2 h2
      simp [arc, hn_adj]
    have hleft : ∑ m' : M, arc K (e (.inl p.val)) (e (.inl m')) =
        ∑ m' : M, arc A p.val m' := by
      refine sum_congr rfl fun m' _ => ?_
      have hne_p : s(p.val, m') ≠ s(x, y) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hpxy.1 h1
        · exact hpxy.2 h2
      simp [arc, K, hm, hne_p]
    rw [hsumW, hzero, add_zero, hleft]
    exact hQAdeg p.val hpQA
  have hle2 := clique4_low_le_two G h hQVc hQVcl
  have hge3 := card_le_card hQV'low
  omega

lemma activeFold_card_five {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hRne : R.Nonempty) (c : V → Hue)
    (ho : Ore (Exterior R ⊕ ↥(ActiveHue G R c)) (activeFold G R c))
    (hdeg : ∀ v : Exterior R, ∑ w, arc (activeFold G R c) (.inl v) w = G.degree v.val) :
    Fintype.card (Exterior R ⊕ ↥(ActiveHue G R c)) = 5 ∧
      (activeFold G R c).IsClique (↑(univ : Finset (Exterior R ⊕ ↥(ActiveHue G R c)))) := by
  let K := activeFold G R c
  rcases ore_top_decomp K ho with h5 |
    ⟨M, N, _, _, A, B, x, y, z, S, e, hOreA, hOreB, hxy, _, _, hm, hn, hmn⟩
  · refine ⟨h5, clique_of_full_mass K univ ?_⟩
    have hpot := ore_potential K ho
    have hsum : mass K univ = 2 * K.edgeSet.ncard := arc_sum K
    rw [card_univ, h5]
    omega
  · exfalso
    by_cases hright : ∀ (n : {n : N // n ≠ z}) (i : ↥(ActiveHue G R c)), e (.inr n) ≠ .inr i
    · exact activeFold_no_right_pure G h R hRne c B hOreB x y z S e hn hmn hdeg hright
    push Not at hright
    obtain ⟨n0, i0, hn0⟩ := hright
    have hm_not : ∀ m : M, m ≠ x → m ≠ y → ∀ i : ↥(ActiveHue G R c), e (.inl m) ≠ .inr i := by
      intro m hmx hmy i hmi
      have hii0 : i ≠ i0 := fun he => neRL z e n0 m (hn0.trans (he ▸ hmi.symm))
      have hadj : K.Adj (e (.inl m)) (e (.inr n0)) := by
        rw [hmi, hn0]; exact hii0
      rcases ((hmn m n0).mp hadj).2 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hmx h1
      · exact hmy h2
    by_cases hyv : ∀ i : ↥(ActiveHue G R c), e (.inl y) ≠ .inr i
    · exact activeFold_no_left_pure G h R hRne c A hOreA B x y z S e hm hmn hdeg x y
        (.inl ⟨rfl, rfl⟩) (fun m hmx => by
          by_cases hmy : m = y
          · exact hmy ▸ hyv
          · exact hm_not m hmx hmy)
    · push Not at hyv
      obtain ⟨iy, hiy⟩ := hyv
      have hxv : ∀ i : ↥(ActiveHue G R c), e (.inl x) ≠ .inr i := by
        intro ix hix
        have hixy : ix ≠ iy := fun he => hxy.ne (by
          have : e (.inl x) = e (.inl y) := hix.trans (he ▸ hiy.symm)
          simpa using e.injective this)
        have hadj : K.Adj (e (.inl x)) (e (.inl y)) := by rw [hix, hiy]; exact hixy
        exact ((hm x y).mp hadj).2 rfl
      exact activeFold_no_left_pure G h R hRne c A hOreA B x y z S e hm hmn hdeg y x
        (.inr ⟨rfl, rfl⟩) (fun m hmy => by
          by_cases hmx : m = x
          · exact hmx ▸ hxv
          · exact hm_not m hmx hmy)

lemma erase_univ_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G) (v0 : V) :
    4 * mass G (univ.erase v0) + 8 * G.degree v0 ≤ 18 * (univ.erase v0).card + 12 := by
  have hd : Disjoint (univ.erase v0) ({v0} : Finset V) := by simp
  have hun : univ.erase v0 ∪ {v0} = (univ : Finset V) := by
    ext z; by_cases hz : z = v0 <;> simp [hz]
  have hmu := mass_union G (univ.erase v0) {v0} hd
  rw [hun] at hmu
  have hm1 : mass G ({v0} : Finset V) = 0 := by simp [mass, arc]
  have hcross : ∑ u ∈ univ.erase v0, ∑ v ∈ ({v0} : Finset V), arc G u v = G.degree v0 := by
    simp only [sum_singleton]
    have h1 : ∑ u ∈ univ.erase v0, arc G u v0 = ∑ u ∈ univ.erase v0, arc G v0 u :=
      sum_congr rfl fun u _ => arc_symm G u v0
    have h2 : arc G v0 v0 = 0 := by simp [arc]
    rw [h1, ← add_zero (∑ u ∈ univ.erase v0, _), ← h2, sum_erase_add _ _ (mem_univ v0),
      arc_row_eq_degree G v0]
  have hcard : (univ.erase v0).card + 1 = Fintype.card V := by
    rw [card_erase_of_mem (mem_univ v0), card_univ]
    have := card_ge_six G h.1
    omega
  have hum : mass G univ = 2 * G.edgeSet.ncard := arc_sum G
  have hbad := h.1.2.2
  omega

lemma activeFold_case1_reduce {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hR5 : 5 ≤ R.card) (hRc2 : 2 ≤ Rᶜ.card)
    (hR24 : 18 * R.card ≤ 4 * mass G R + 24)
    (c : V → Hue) (hcr : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y)
    (hno1 : ∀ col : Hue, ((border G R).filter (fun u => c u = col)).card ≤ 1 ∨
      18 * R.card ≤ 4 * mass G R + 12 +
        8 * ∑ x ∈ Rᶜ, ∑ y ∈ R.filter (fun y => c y ≠ col), arc G x y) :
    Rᶜ.card = 3 ∧ 18 * R.card = 4 * mass G R + 24 ∧
      18 * Fintype.card V = 8 * G.edgeSet.ncard + 6 ∧
      G.IsClique Rᶜ ∧ ∀ x ∈ Rᶜ, x ∈ low G ∧ ∑ y ∈ R, arc G x y = 2 := by
  classical
  let X := ActiveHue G R c
  let K := activeFold G R c
  have hXle4 : X.card ≤ 4 := by simpa using X.card_le_univ
  have hKsmall : Fintype.card (Exterior R ⊕ ↥X) < Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_coe]
    have he : Fintype.card (Exterior R) = Fintype.card V - R.card := by
      unfold Exterior
      rw [Fintype.card_subtype_compl (fun x => x ∈ R), Fintype.card_coe]
    have := R.card_le_univ
    omega
  obtain ⟨H, hHcrit⟩ := critical_subgraph K (activeFold_uncolorable G h.1.1 R c hcr)
  let S := H.verts.toFinset
  let WL := S.toLeft.map (Function.Embedding.subtype _)
  let Cval := S.toRight.map (Function.Embedding.subtype _)
  let U := WL ∪ R
  have hHc_lt : Fintype.card H.verts < Fintype.card V :=
    lt_of_le_of_lt (Fintype.card_le_of_injective _ (Subtype.val_injective (p := H.verts))) hKsmall
  have hScard : S.card = Fintype.card H.verts := Set.toFinset_card _
  have hRpos : 0 < S.toRight.card := by
    by_contra! hz
    obtain ⟨d, hd_out⟩ := outside G h.1.1 (card_pos.mp (by omega : 0 < R.card))
    have no : ∀ i : ↥X, Sum.inr i ∉ S := fun i hi =>
      (Nat.not_lt_of_ge hz) (card_pos.mpr ⟨i, mem_toRight.mpr hi⟩)
    apply hHcrit.1
    refine ⟨SimpleGraph.Coloring.mk (fun v => Sum.elim (fun x => d x.val) (fun _ => 0) v.val) ?_⟩
    intro v1 v2 hv12
    have h1 : v1.val ∈ S := Set.mem_toFinset.mpr v1.property
    have h2 : v2.val ∈ S := Set.mem_toFinset.mpr v2.property
    have hadj : K.Adj v1.val v2.val := H.adj_sub hv12
    rcases hv1 : v1.val with x1 | i1 <;> rcases hv2 : v2.val with x2 | i2
    · rw [hv1, hv2] at hadj
      simpa [hv1, hv2] using hd_out x1.val x1.property x2.val x2.property hadj
    · exact (no i2 (hv2 ▸ h2)).elim
    · exact (no i1 (hv1 ▸ h1)).elim
    · exact (no i1 (hv1 ▸ h1)).elim
  have hRle4 : S.toRight.card ≤ 4 :=
    (S.toRight.card_le_univ).trans (by rw [Fintype.card_coe]; exact hXle4)
  obtain ⟨hdisj, hUcard, hmlift⟩ := activeFold_lift G R c S
  change U.card = R.card + S.toLeft.card at hUcard
  change mass K S + mass G R +
    2 * ∑ x ∈ WL, ∑ y ∈ R.filter (fun y => c y ∉ Cval), arc G x y ≤
    mass G U + S.toRight.card * (S.toRight.card - 1) at hmlift
  have hSsplit : S.toLeft.card + S.toRight.card = S.card := card_toLeft_add_card_toRight
  have hHmass : 2 * H.coe.edgeSet.ncard ≤ mass K S := subgraph_mass_le K H
  have hHpot10 : 18 * S.card ≤ 8 * H.coe.edgeSet.ncard + 10 := by
    rw [hScard]; exact smaller_order G h H.coe hHc_lt hHcrit
  have hb18 : 4 * (S.toRight.card * (S.toRight.card - 1)) + 18 ≤ 18 * S.toRight.card := by
    generalize S.toRight.card = n at hRpos hRle4 ⊢
    interval_cases n <;> decide
  have hUu : U = univ := by
    by_contra hUu
    have hp20 := proper_bound_twenty G h U (by omega) hUu
    omega
  have hWL_eq : WL = Rᶜ := by
    ext x
    rw [mem_compl]
    refine ⟨fun hx hxR => Finset.disjoint_left.mp hdisj hx hxR, fun hx => ?_⟩
    have hxu : x ∈ U := hUu ▸ mem_univ x
    exact (mem_union.mp hxu).resolve_right hx
  have huniv_mass : mass G univ = 2 * G.edgeSet.ncard := arc_sum G
  have hbadG := h.1.2.2
  rw [hUu, card_univ] at hUcard
  rw [hUu, huniv_mass, hWL_eq] at hmlift
  have hRge2 : 2 ≤ S.toRight.card := by
    by_contra! hlt2
    have heq1 : S.toRight.card = 1 := by omega
    obtain ⟨i0, hi0⟩ := card_eq_one.mp heq1
    have hCval_eq : Cval = {i0.val} := by simp [Cval, hi0]
    let Bcol := (border G R).filter (fun u => c u = i0.val)
    rcases hno1 i0.val with hle1 | hmissed
    · obtain ⟨u0, hu0B, hcu0⟩ := mem_image.mp i0.property
      have hu0_mem : u0 ∈ Bcol := mem_filter.mpr ⟨hu0B, hcu0⟩
      have hBeq : Bcol = {u0} := by
        obtain ⟨a0, ha0⟩ := card_eq_one.mp (le_antisymm hle1 (card_pos.mpr ⟨u0, hu0_mem⟩))
        have hau : u0 = a0 := mem_singleton.mp (ha0 ▸ hu0_mem)
        exact hau ▸ ha0
      have hRer_ne : (R.erase u0).Nonempty := by
        refine card_pos.mp ?_
        have := border_subset G R hu0B
        rw [card_erase_of_mem this]; omega
      obtain ⟨d, hd_out⟩ := outside G h.1.1 hRer_ne
      apply hHcrit.1
      let toV : Exterior R ⊕ ↥X → V
        | .inl x => x.val
        | .inr _ => u0
      refine ⟨SimpleGraph.Coloring.mk (fun v => d (toV v.val)) ?_⟩
      intro v1 v2 hv12
      have h1 : v1.val ∈ S := Set.mem_toFinset.mpr v1.property
      have h2 : v2.val ∈ S := Set.mem_toFinset.mpr v2.property
      have hadj : K.Adj v1.val v2.val := H.adj_sub hv12
      have hinr : ∀ i : ↥X, Sum.inr i ∈ S → i = i0 := fun i hi =>
        mem_singleton.mp (hi0 ▸ mem_toRight.mpr hi)
      rcases hv1 : v1.val with x1 | i1 <;> rcases hv2 : v2.val with x2 | i2
      · rw [hv1, hv2] at hadj
        exact hd_out x1.val (fun h' => x1.property (mem_of_mem_erase h'))
          x2.val (fun h' => x2.property (mem_of_mem_erase h')) hadj
      · rw [hv1, hv2] at hadj
        obtain ⟨y, hyR, hx1y, hcy⟩ := hadj
        have hyB : y ∈ Bcol := mem_filter.mpr
          ⟨(mem_border G).mpr ⟨hyR, x1.val, x1.property, hx1y⟩,
           hcy.trans (congrArg Subtype.val (hinr i2 (hv2 ▸ h2)))⟩
        have hyu0 : y = u0 := mem_singleton.mp (hBeq ▸ hyB)
        exact hd_out x1.val (fun h' => x1.property (mem_of_mem_erase h'))
          u0 (notMem_erase u0 R) (hyu0 ▸ hx1y)
      · rw [hv1, hv2] at hadj
        obtain ⟨y, hyR, hx2y, hcy⟩ := hadj
        have hyB : y ∈ Bcol := mem_filter.mpr
          ⟨(mem_border G).mpr ⟨hyR, x2.val, x2.property, hx2y⟩,
           hcy.trans (congrArg Subtype.val (hinr i1 (hv1 ▸ h1)))⟩
        have hyu0 : y = u0 := mem_singleton.mp (hBeq ▸ hyB)
        exact hd_out u0 (notMem_erase u0 R)
          x2.val (fun h' => x2.property (mem_of_mem_erase h')) (hyu0 ▸ hx2y).symm
      · rw [hv1, hv2] at hadj
        exact (hadj ((hinr i1 (hv1 ▸ h1)).trans (hinr i2 (hv2 ▸ h2)).symm)).elim
    · have hCeq : R.filter (fun y => c y ∉ Cval) = R.filter (fun y => c y ≠ i0.val) := by
        ext y; simp [hCval_eq]
      rw [hCeq] at hmlift
      rw [heq1] at hmlift hSsplit
      omega
  have hb24 : 4 * (S.toRight.card * (S.toRight.card - 1)) + 24 ≤ 18 * S.toRight.card := by
    generalize S.toRight.card = n at hRge2 hRle4 ⊢
    interval_cases n <;> decide
  have hHore : Ore H.verts H.coe ∧ 18 * S.card = 8 * H.coe.edgeSet.ncard + 10 := by
    rcases smaller G h H.coe (Prod.Lex.toLex_lt_toLex.mpr (.inl hHc_lt)) hHcrit with hle | hore
    · rw [← hScard] at hle; omega
    · rwa [← hScard] at hore
  have hRuniv : S.toRight = univ := by
    by_contra hne
    have hne_sdiff : (univ \ S.toRight).Nonempty := by
      by_contra! hemp
      exact hne (eq_univ_iff_forall.mpr fun i => by
        by_contra hnm
        exact notMem_empty i (hemp ▸ mem_sdiff.mpr ⟨mem_univ i, hnm⟩))
    obtain ⟨i0, hi0⟩ := hne_sdiff
    have hi0_not : i0.val ∉ Cval := by
      intro hm
      obtain ⟨j, hjS, hjeq⟩ := mem_map.mp hm
      exact (mem_sdiff.mp hi0).2 (Subtype.ext hjeq ▸ hjS)
    obtain ⟨u0, hu0B, hcu0⟩ := mem_image.mp i0.property
    obtain ⟨hu0R, x0, hx0R, hx0u0⟩ := (mem_border G).mp hu0B
    have hx0Rc : x0 ∈ Rᶜ := mem_compl.mpr hx0R
    have hu0_filt : u0 ∈ R.filter (fun y => c y ∉ Cval) :=
      mem_filter.mpr ⟨hu0R, hcu0.symm ▸ hi0_not⟩
    have hpos1 : 1 ≤ arc G x0 u0 := by simp [arc, hx0u0]
    have hpos2 : 1 ≤ ∑ y ∈ R.filter (fun y => c y ∉ Cval), arc G x0 y :=
      hpos1.trans (single_le_sum (f := fun y => arc G x0 y) (fun _ _ => Nat.zero_le _) hu0_filt)
    have hpos3 : 1 ≤ ∑ x ∈ Rᶜ, ∑ y ∈ R.filter (fun y => c y ∉ Cval), arc G x y :=
      hpos2.trans (single_le_sum (f := fun x => ∑ y ∈ R.filter (fun y => c y ∉ Cval), arc G x y)
        (fun _ _ => Nat.zero_le _) hx0Rc)
    omega
  have hLuniv : S.toLeft = univ := by
    apply eq_of_subset_of_card_le (subset_univ S.toLeft)
    have h1 : WL.card = S.toLeft.card := card_map _
    rw [hWL_eq, card_compl] at h1
    rw [card_univ]
    unfold Exterior
    rw [Fintype.card_subtype_compl (fun x => x ∈ R), Fintype.card_coe]
    omega
  have hSuniv : S = univ := by
    apply eq_of_subset_of_card_le (subset_univ S)
    rw [card_univ, Fintype.card_sum, ← card_univ, ← card_univ, ← hLuniv, ← hRuniv, hSsplit]
  obtain ⟨mK, hmK⟩ := mass_even K univ
  have htl : (univ : Finset (Exterior R ⊕ ↥X)).toLeft = univ := by rw [← hSuniv, hLuniv]
  have htr : (univ : Finset (Exterior R ⊕ ↥X)).toRight = univ := by rw [← hSuniv, hRuniv]
  have hXcoe : (univ : Finset ↥X).card = X.card := by rw [card_univ, Fintype.card_coe]
  have hLcoe : (univ : Finset (Exterior R)).card = Rᶜ.card := by
    rw [card_univ, card_compl]
    unfold Exterior
    rw [Fintype.card_subtype_compl (fun x => x ∈ R), Fintype.card_coe]
  rw [hLuniv, hLcoe] at hUcard
  rw [hSuniv] at hHmass hmlift hSsplit hHore
  rw [htl, htr, hLcoe, hXcoe] at hSsplit
  rw [htr, hXcoe] at hmlift
  rw [hRuniv, hXcoe] at hb24 hRge2 hRle4
  rw [← hSsplit] at hHore
  have hHeq : H = ⊤ := subgraph_eq_top_of_mass K H hSuniv (by omega)
  have hKore : Ore (Exterior R ⊕ ↥X) K := iso_ore (topCoeIso K) (hHeq ▸ hHore.1)
  have hcross_le : ∀ v : Exterior R, ∑ i : ↥X, arc K (.inl v) (.inr i) ≤ ∑ y ∈ R, arc G v.val y := by
    intro v
    have hcl := activeFold_cross_le G R c v univ
    change (∑ i : ↥X, arc K (.inl v) (.inr i)) + _ ≤ ∑ y ∈ R, arc G v.val y at hcl
    omega
  have hcross_eq : ∀ v : Exterior R, ∑ i : ↥X, arc K (.inl v) (.inr i) = ∑ y ∈ R, arc G v.val y := by
    intro v
    by_contra hne
    have hlt : ∑ i : ↥X, arc K (.inl v) (.inr i) < ∑ y ∈ R, arc G v.val y :=
      lt_of_le_of_ne (hcross_le v) hne
    have hsum_lt : (∑ x : Exterior R, ∑ i : ↥X, arc K (.inl x) (.inr i)) <
        ∑ x ∈ Rᶜ, ∑ y ∈ R, arc G x y := by
      have hmap : ∑ x ∈ Rᶜ, ∑ y ∈ R, arc G x y = ∑ x : Exterior R, ∑ y ∈ R, arc G x.val y := by
        rw [← sum_subtype Rᶜ (p := fun x => x ∉ R) (fun _ => mem_compl)
          (f := fun x => ∑ y ∈ R, arc G x y)]
      rw [hmap]
      exact sum_lt_sum (fun x _ => hcross_le x) ⟨v, mem_univ v, hlt⟩
    have hms := mass_sum K univ
    have hL : mass K ((univ : Finset (Exterior R ⊕ ↥X)).toLeft.map .inl) = mass G Rᶜ := by
      rw [← hSuniv, ← hWL_eq]
      simp only [mass, WL, hLuniv, sum_map, Function.Embedding.inl_apply,
        Function.Embedding.coe_subtype]
      rfl
    have hRbnd := mass_bound K ((univ : Finset (Exterior R ⊕ ↥X)).toRight.map .inr)
    rw [card_map, htr, hXcoe] at hRbnd
    have hmu := mass_union G Rᶜ R disjoint_compl_left
    have hcu : Rᶜ ∪ R = univ := by ext z; by_cases hz : z ∈ R <;> simp [hz]
    rw [hcu, huniv_mass] at hmu
    rw [hL, htl, htr] at hms
    change (∑ x : Exterior R, ∑ y : ↥(ActiveHue G R c), arc K (.inl x) (.inr y)) <
      ∑ x ∈ Rᶜ, ∑ y ∈ R, arc G x y at hsum_lt
    omega
  have hdeg : ∀ v : Exterior R, ∑ w, arc K (.inl v) w = G.degree v.val :=
    fun v => activeFold_deg_of_eq G R c v (hcross_eq v)
  obtain ⟨hcard5, hKcl⟩ :=
    activeFold_card_five G h R (card_pos.mp (by omega)) c hKore hdeg
  have hRc_X : Rᶜ.card + X.card = 5 := by
    have h1 := hcard5
    rw [Fintype.card_sum, Fintype.card_coe] at h1
    have h2 : Fintype.card (Exterior R) = Rᶜ.card := by
      rw [card_compl]
      unfold Exterior
      rw [Fintype.card_subtype_compl (fun x => x ∈ R), Fintype.card_coe]
    dsimp only [X]
    omega
  have hKmass : mass K univ = 20 := by
    have hp := ore_potential K hKore
    have hs : mass K univ = 2 * K.edgeSet.ncard := arc_sum K
    omega
  have hX2 : X.card = 2 := by
    by_contra hne2
    have hX3 : X.card = 3 := by omega
    rw [hX3] at hmlift hRc_X
    omega
  have hRc3 : Rᶜ.card = 3 := by omega
  rw [hX2] at hmlift
  have hRc_cl : G.IsClique Rᶜ := by
    intro a ha b hb hab
    have ha' : a ∉ R := by simpa using ha
    have hb' : b ∉ R := by simpa using hb
    have hne : (.inl ⟨a, ha'⟩ : Exterior R ⊕ ↥X) ≠ .inl ⟨b, hb'⟩ :=
      fun he => hab (by simpa using he)
    exact hKcl (mem_univ _) (mem_univ _) hne
  refine ⟨hRc3, by omega, by omega, hRc_cl, fun a ha => ?_⟩
  let v : Exterior R := ⟨a, mem_compl.mp ha⟩
  have hv_deg : G.degree a = 4 := by
    rw [← hdeg v]
    have h1 : ∀ w : Exterior R ⊕ ↥X, w ≠ .inl v → arc K (.inl v) w = 1 := fun w hw => by
      have hadj : K.Adj (.inl v) w := hKcl (mem_univ _) (mem_univ _) hw.symm
      simp [arc, hadj]
    have h0 : arc K (.inl v) (.inl v) = 0 := by simp [arc]
    rw [← sum_erase_add _ _ (mem_univ (.inl v)), h0, add_zero]
    rw [sum_congr rfl (g := fun _ => 1) (fun w hw => h1 w (mem_erase.mp hw).1),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, hcard5]
    rfl
  have hv_R : ∑ y ∈ R, arc G a y = 2 := by
    change ∑ y ∈ R, arc G v.val y = 2
    rw [← hcross_eq v]
    have h1 : ∀ i : ↥X, arc K (.inl v) (.inr i) = 1 := fun i => by
      have hadj : K.Adj (.inl v) (.inr i) := hKcl (mem_univ _) (mem_univ _) (by simp)
      simp [arc, hadj]
    rw [sum_congr rfl (g := fun _ => 1) (fun i _ => h1 i), sum_const, card_univ,
      Fintype.card_coe, hX2]
    rfl
  exact ⟨mem_filter.mpr ⟨mem_univ a, hv_deg⟩, hv_R⟩

lemma proper_bound_twenty_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hR5 : 5 ≤ R.card) (hRc2 : 2 ≤ Rᶜ.card) :
    4 * mass G R + 22 ≤ 18 * R.card := by
  classical
  by_contra! hlt
  obtain ⟨mR, hmR⟩ := mass_even G R
  have hR20 : 18 * R.card ≤ 4 * mass G R + 20 := by omega
  have hRn : R ≠ univ := by intro he; rw [he, compl_univ, card_empty] at hRc2; omega
  obtain ⟨B2, hB2, hB2c⟩ := exists_subset_card_eq (border_ge_two G h.1.1 R (by omega) hRn)
  obtain ⟨a1, a2, ha12, rfl⟩ := card_eq_two.mp hB2c
  obtain ⟨ha1R, x1, hx1R, hx1a1⟩ := (mem_border G).mp (hB2 (mem_insert_self a1 {a2}))
  obtain ⟨ha2R, x2, hx2R, hx2a2⟩ :=
    (mem_border G).mp (hB2 (mem_insert_of_mem (mem_singleton_self a2)))
  obtain ⟨c, hcr, hca12⟩ := no_forced_pair G h R hRn ha1R ha2R ha12
  have hno1 : ∀ col : Hue, ((border G R).filter (fun u => c u = col)).card ≤ 1 ∨
      18 * R.card ≤ 4 * mass G R + 12 +
        8 * ∑ x ∈ Rᶜ, ∑ y ∈ R.filter (fun y => c y ≠ col), arc G x y := by
    intro col
    refine .inr ?_
    have hmiss : 1 ≤ ∑ x ∈ Rᶜ, ∑ y ∈ R.filter (fun y => c y ≠ col), arc G x y := by
      by_cases hc1 : c a1 ≠ col
      · have ha1f : a1 ∈ R.filter (fun y => c y ≠ col) := mem_filter.mpr ⟨ha1R, hc1⟩
        have h1 : 1 ≤ arc G x1 a1 := by simp [arc, hx1a1]
        have h2 : arc G x1 a1 ≤ ∑ y ∈ R.filter (fun y => c y ≠ col), arc G x1 y :=
          single_le_sum (f := fun y => arc G x1 y) (fun _ _ => Nat.zero_le _) ha1f
        have h3 : (∑ y ∈ R.filter (fun y => c y ≠ col), arc G x1 y) ≤
            ∑ x ∈ Rᶜ, ∑ y ∈ R.filter (fun y => c y ≠ col), arc G x y :=
          single_le_sum (f := fun x => ∑ y ∈ R.filter (fun y => c y ≠ col), arc G x y)
            (fun _ _ => Nat.zero_le _) (mem_compl.mpr hx1R)
        omega
      · push Not at hc1
        have hc2 : c a2 ≠ col := hc1 ▸ hca12.symm
        have ha2f : a2 ∈ R.filter (fun y => c y ≠ col) := mem_filter.mpr ⟨ha2R, hc2⟩
        have h1 : 1 ≤ arc G x2 a2 := by simp [arc, hx2a2]
        have h2 : arc G x2 a2 ≤ ∑ y ∈ R.filter (fun y => c y ≠ col), arc G x2 y :=
          single_le_sum (f := fun y => arc G x2 y) (fun _ _ => Nat.zero_le _) ha2f
        have h3 : (∑ y ∈ R.filter (fun y => c y ≠ col), arc G x2 y) ≤
            ∑ x ∈ Rᶜ, ∑ y ∈ R.filter (fun y => c y ≠ col), arc G x y :=
          single_le_sum (f := fun x => ∑ y ∈ R.filter (fun y => c y ≠ col), arc G x y)
            (fun _ _ => Nat.zero_le _) (mem_compl.mpr hx2R)
        omega
    omega
  have ⟨_, h24, _, _, _⟩ := activeFold_case1_reduce G h R hR5 hRc2 (by omega) c hcr hno1
  omega

private lemma outlier_one_impossible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hR5 : 5 ≤ R.card) (_hRc2 : 2 ≤ Rᶜ.card)
    (hR24 : 18 * R.card ≤ 4 * mass G R + 24)
    (c : V → Hue) (hcr : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y)
    (vstar : V) (hvB : vstar ∈ border G R)
    (hw1 : ∑ x ∈ Rᶜ, arc G x vstar = 1)
    (col0 : Hue) (hcol0 : ∀ u ∈ (border G R).erase vstar, c u = col0)
    (hvcol : c vstar ≠ col0) : False := by
  classical
  obtain ⟨hvR, qstar, hqR, hqv⟩ := (mem_border G).mp hvB
  have hq_uniq : ∀ x : V, x ∉ R → G.Adj x vstar → x = qstar := by
    intro x hxR hxv
    by_contra hne
    have hsub : ({x, qstar} : Finset V) ⊆ Rᶜ := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_compl.mpr hxR
      · exact mem_singleton.mp hz' ▸ mem_compl.mpr hqR
    have hle := sum_le_sum_of_subset (f := fun z => arc G z vstar) hsub
    rw [sum_pair hne] at hle
    have h1 : arc G x vstar = 1 := by simp [arc, hxv]
    have h2 : arc G qstar vstar = 1 := by simp [arc, hqv]
    omega
  let S_in := R.erase vstar
  let A := contractGraph G R S_in
  have hAnc : ¬ A.Colorable 4 := by
    rintro ⟨f⟩
    have hk_ex : ∃ k : Hue, k ≠ f (.inr ()) ∧ k ≠ f (.inl ⟨qstar, hqR⟩) := by
      have hne : ((univ : Finset Hue) \ {f (.inr ()), f (.inl ⟨qstar, hqR⟩)}).Nonempty := by
        refine card_pos.mp ?_
        have hle2 : ({f (.inr ()), f (.inl ⟨qstar, hqR⟩)} : Finset Hue).card ≤ 2 :=
          (card_insert_le _ _).trans (by simp)
        have hsd := card_sdiff_add_card_eq_card
          (subset_univ ({f (.inr ()), f (.inl ⟨qstar, hqR⟩)} : Finset Hue))
        have hu4 : (univ : Finset Hue).card = 4 := by simp
        omega
      obtain ⟨k, hk⟩ := hne
      exact ⟨k, by simpa using (mem_sdiff.mp hk).2⟩
    obtain ⟨k, hkz, hkq⟩ := hk_ex
    obtain ⟨π, hπ0, hπ1⟩ := align hvcol.symm hkz.symm
    apply h.1.1.1
    refine ⟨SimpleGraph.Coloring.mk
      (fun u => if hu : u ∈ R then π (c u) else f (.inl ⟨u, hu⟩)) ?_⟩
    intro u v huv
    by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp only [hu, hv, dite_true, dite_false]
    · exact π.injective.ne (hcr u hu v hv huv)
    · by_cases huvs : u = vstar
      · subst huvs
        have hvq : v = qstar := hq_uniq v hv huv.symm
        subst hvq
        rw [hπ1]; exact hkq
      · have huB : u ∈ (border G R).erase vstar :=
          mem_erase.mpr ⟨huvs, (mem_border G).mpr ⟨hu, v, hv, huv.symm⟩⟩
        rw [hcol0 u huB, hπ0]
        exact (f.valid (show A.Adj (.inl ⟨v, hv⟩) (.inr ()) from
          ⟨u, mem_erase.mpr ⟨huvs, hu⟩, huv.symm⟩)).symm
    · by_cases hvvs : v = vstar
      · subst hvvs
        have huq : u = qstar := hq_uniq u hu huv
        subst huq
        rw [hπ1]; exact hkq.symm
      · have hvB' : v ∈ (border G R).erase vstar :=
          mem_erase.mpr ⟨hvvs, (mem_border G).mpr ⟨hv, u, hu, huv⟩⟩
        rw [hcol0 v hvB', hπ0]
        exact f.valid (show A.Adj (.inl ⟨u, hu⟩) (.inr ()) from
          ⟨v, mem_erase.mpr ⟨hvvs, hv⟩, huv⟩)
    · exact f.valid (show A.Adj (.inl ⟨u, hu⟩) (.inl ⟨v, hv⟩) from huv)
  have hsmall : Fintype.card (Exterior R ⊕ Unit) < Fintype.card V := by
    rw [Fintype.card_sum, show Fintype.card Unit = 1 from rfl]
    have he : Fintype.card (Exterior R) = Fintype.card V - R.card := by
      unfold Exterior
      rw [Fintype.card_subtype_compl (fun x => x ∈ R), Fintype.card_coe]
    have := R.card_le_univ
    omega
  obtain ⟨H, hHcrit⟩ := critical_subgraph A hAnc
  let S := H.verts.toFinset
  let WL := S.toLeft.map (Function.Embedding.subtype _)
  let U := WL ∪ R
  have hHc_lt : Fintype.card H.verts < Fintype.card V :=
    lt_of_le_of_lt (Fintype.card_le_of_injective _ (Subtype.val_injective (p := H.verts))) hsmall
  have hScard : S.card = Fintype.card H.verts := Set.toFinset_card _
  have hRpos : 0 < S.toRight.card := by
    by_contra! hz
    obtain ⟨d, hd_out⟩ := outside G h.1.1 (card_pos.mp (by omega : 0 < R.card))
    have no : ∀ u : Unit, Sum.inr u ∉ S := fun u hu =>
      (Nat.not_lt_of_ge hz) (card_pos.mpr ⟨u, mem_toRight.mpr hu⟩)
    apply hHcrit.1
    refine ⟨SimpleGraph.Coloring.mk (fun v => Sum.elim (fun x => d x.val) (fun _ => 0) v.val) ?_⟩
    intro v1 v2 hv12
    have h1 : v1.val ∈ S := Set.mem_toFinset.mpr v1.property
    have h2 : v2.val ∈ S := Set.mem_toFinset.mpr v2.property
    have hadj : A.Adj v1.val v2.val := H.adj_sub hv12
    rcases hv1 : v1.val with x1 | u1 <;> rcases hv2 : v2.val with x2 | u2
    · rw [hv1, hv2] at hadj
      simpa [hv1, hv2] using hd_out x1.val x1.property x2.val x2.property hadj
    · exact (no u2 (hv2 ▸ h2)).elim
    · exact (no u1 (hv1 ▸ h1)).elim
    · exact (no u1 (hv1 ▸ h1)).elim
  obtain ⟨hdisj, hUcard, hRle, hmlift⟩ := contract_lift G R S_in (erase_subset _ _) S
  change U.card = R.card + S.toLeft.card at hUcard
  change mass A S + mass G R ≤ mass G U at hmlift
  have hSsplit : S.toLeft.card + S.toRight.card = S.card := card_toLeft_add_card_toRight
  have hHmass : 2 * H.coe.edgeSet.ncard ≤ mass A S := subgraph_mass_le A H
  have hHpot10 : 18 * S.card ≤ 8 * H.coe.edgeSet.ncard + 10 := by
    rw [hScard]; exact smaller_order G h H.coe hHc_lt hHcrit
  have hUu : U = univ := by
    by_contra hUu
    have hp20 := proper_bound_twenty G h U (by omega) hUu
    omega
  rw [hUu, card_univ] at hUcard
  have hSuniv : S = univ := by
    apply eq_of_subset_of_card_le (subset_univ S)
    rw [card_univ, Fintype.card_sum, show Fintype.card Unit = 1 from rfl]
    have he : Fintype.card (Exterior R) = Fintype.card V - R.card := by
      unfold Exterior
      rw [Fintype.card_subtype_compl (fun x => x ∈ R), Fintype.card_coe]
    omega
  let qext : Exterior R := ⟨qstar, hqR⟩
  have hq_lt : arc A (.inl qext) (.inr ()) < ∑ y ∈ R, arc G qext.val y := by
    by_cases hadj : A.Adj (.inl qext) (.inr ())
    · obtain ⟨y, hyS, hqy⟩ := hadj
      obtain ⟨hyv, hyR⟩ := mem_erase.mp hyS
      have hsub : ({y, vstar} : Finset V) ⊆ R := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · exact hyR
        · exact mem_singleton.mp hz' ▸ hvR
      have hle := sum_le_sum_of_subset (f := fun z => arc G qstar z) hsub
      rw [sum_pair hyv] at hle
      have hqy' : G.Adj qstar y := hqy
      have h1 : arc G qstar y = 1 := by simp [arc, hqy']
      have h2 : arc G qstar vstar = 1 := by simp [arc, hqv]
      have hadj' : A.Adj (.inl qext) (.inr ()) := ⟨y, hyS, hqy⟩
      have ha : arc A (.inl qext) (.inr ()) = 1 := by simp [arc, hadj']
      change arc A (.inl qext) (.inr ()) < ∑ z ∈ R, arc G qstar z
      omega
    · have h1 : arc G qstar vstar = 1 := by simp [arc, hqv]
      have hle : 1 ≤ ∑ z ∈ R, arc G qstar z :=
        h1 ▸ single_le_sum (fun _ _ => Nat.zero_le _) hvR
      have ha : arc A (.inl qext) (.inr ()) = 0 := by simp [arc, hadj]
      change arc A (.inl qext) (.inr ()) < ∑ z ∈ R, arc G qstar z
      omega
  have hstrict1 := contract_lift_strict G R S_in (erase_subset _ _) S qext
    (by rw [hSuniv]; exact mem_toLeft.mpr (mem_univ _)) hq_lt
  change mass A S + mass G R + 2 ≤ mass G U at hstrict1
  have huniv_mass : mass G univ = 2 * G.edgeSet.ncard := arc_sum G
  have hbadG := h.1.2.2
  rw [hSuniv, hUu, huniv_mass] at hstrict1
  rw [hSuniv] at hHmass
  have hHore : Ore H.verts H.coe ∧ 18 * S.card = 8 * H.coe.edgeSet.ncard + 10 := by
    rcases smaller G h H.coe (Prod.Lex.toLex_lt_toLex.mpr (.inl hHc_lt)) hHcrit with hle | hore
    · rw [← hScard] at hle; omega
    · rwa [← hScard] at hore
  obtain ⟨mA, hmA⟩ := mass_even A univ
  rw [hSuniv] at hHore
  have hHeq : H = ⊤ := subgraph_eq_top_of_mass A H hSuniv (by omega)
  have hAore : Ore (Exterior R ⊕ Unit) A := iso_ore (topCoeIso A) (hHeq ▸ hHore.1)
  have hdeg_other : ∀ x : Exterior R, x.val ≠ qstar →
      ∑ w : Exterior R ⊕ Unit, arc A (.inl x) w = G.degree x.val := by
    intro x hxq
    have hnot_v : ¬ G.Adj x.val vstar := fun hxv => hxq (hq_uniq x.val x.property hxv)
    have hsum_R : ∑ y ∈ R, arc G x.val y ≤ 1 := by
      by_contra! hgt2
      have hx_lt : arc A (.inl x) (.inr ()) < ∑ y ∈ R, arc G x.val y := by
        change (if A.Adj (.inl x) (.inr ()) then 1 else 0) < ∑ y ∈ R, arc G x.val y
        split_ifs <;> omega
      have hxq_ext : x ≠ qext := fun e => hxq (congrArg Subtype.val e)
      have hcross2 : (∑ v : Exterior R, arc A (.inl v) (.inr ())) + 2 ≤
          ∑ v : Exterior R, ∑ y ∈ R, arc G v.val y := by
        have hpair : ({x, qext} : Finset (Exterior R)) ⊆ univ := subset_univ _
        have hrest : ∀ v ∈ (univ : Finset (Exterior R)) \ {x, qext},
            arc A (.inl v) (.inr ()) ≤ ∑ y ∈ R, arc G v.val y := by
          intro v _; simpa using contract_cross_le G R S_in (erase_subset _ _) v {()}
        have hs1 := sum_le_sum hrest
        have heqA := (sum_sdiff hpair (f := fun v => arc A (.inl v) (.inr ()))).symm
        have heqG := (sum_sdiff hpair (f := fun v => ∑ y ∈ R, arc G v.val y)).symm
        rw [sum_pair hxq_ext] at heqA heqG
        omega
      have hms := mass_sum A univ
      have hLA : mass A ((univ : Finset (Exterior R ⊕ Unit)).toLeft.map .inl) = mass G Rᶜ := by
        have he : (univ : Finset (Exterior R ⊕ Unit)).toLeft.map (Function.Embedding.subtype _) = Rᶜ := by
          ext z; simp [mem_compl]
        rw [← he]
        simp only [mass, sum_map, Function.Embedding.inl_apply, Function.Embedding.coe_subtype]
        rfl
      have hRA : mass A ((univ : Finset (Exterior R ⊕ Unit)).toRight.map .inr) = 0 := by
        unfold mass
        refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
        obtain ⟨u', _, rfl⟩ := mem_map.mp hu
        obtain ⟨v', _, rfl⟩ := mem_map.mp hv
        simp [arc, A, contractGraph]
      have hmu := mass_union G Rᶜ R disjoint_compl_left
      have hcu : Rᶜ ∪ R = univ := by ext z; by_cases hz : z ∈ R <;> simp [hz]
      rw [hcu, huniv_mass] at hmu
      have hCA : (∑ v ∈ (univ : Finset (Exterior R ⊕ Unit)).toLeft,
          ∑ u ∈ (univ : Finset (Exterior R ⊕ Unit)).toRight, arc A (.inl v) (.inr u)) =
          ∑ v : Exterior R, arc A (.inl v) (.inr ()) := by
        have htl : (univ : Finset (Exterior R ⊕ Unit)).toLeft = univ := by ext; simp
        have htr : (univ : Finset (Exterior R ⊕ Unit)).toRight = {()} := by
          ext u; simp [Subsingleton.elim u ()]
        rw [htl, htr]; simp
      have hCG : ∑ v ∈ Rᶜ, ∑ y ∈ R, arc G v y = ∑ v : Exterior R, ∑ y ∈ R, arc G v.val y := by
        rw [← sum_subtype Rᶜ (p := fun v => v ∉ R) (fun _ => mem_compl)
          (f := fun v => ∑ y ∈ R, arc G v y)]
      rw [hLA, hRA, hCA] at hms
      rw [hCG] at hmu
      omega
    have harc_eq : arc A (.inl x) (.inr ()) = ∑ y ∈ R, arc G x.val y := by
      by_cases hadj : A.Adj (.inl x) (.inr ())
      · obtain ⟨y, hyS, hxy⟩ := hadj
        have h1 : 1 ≤ arc G x.val y := by simp [arc, hxy]
        have hge : 1 ≤ ∑ z ∈ R, arc G x.val z :=
          h1.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_of_mem_erase hyS))
        have hadj' : A.Adj (.inl x) (.inr ()) := ⟨y, hyS, hxy⟩
        have ha : arc A (.inl x) (.inr ()) = 1 := by simp [arc, hadj']
        omega
      · have h0 : ∑ y ∈ R, arc G x.val y = 0 := by
          refine sum_eq_zero fun y hyR => ?_
          by_cases hyv : y = vstar
          · subst hyv; simp [arc, hnot_v]
          · have hn : ¬ G.Adj x.val y := fun hxy => hadj ⟨y, mem_erase.mpr ⟨hyv, hyR⟩, hxy⟩
            simp [arc, hn]
        rw [h0]; simp [arc, hadj]
    rw [Fintype.sum_sum_type, show (∑ u : Unit, arc A (.inl x) (.inr u)) = arc A (.inl x) (.inr ()) by simp,
      harc_eq]
    have hcompl : ∑ y : Exterior R, arc A (.inl x) (.inl y) = ∑ y ∈ Rᶜ, arc G x.val y := by
      change ∑ y : Exterior R, arc G x.val y.val = ∑ y ∈ Rᶜ, arc G x.val y
      rw [← sum_subtype Rᶜ (p := fun y => y ∉ R) (fun _ => mem_compl)]
    have hcu2 : Rᶜ ∪ R = univ := by ext z; by_cases hz : z ∈ R <;> simp [hz]
    rw [hcompl, ← sum_union disjoint_compl_left, hcu2, arc_row_eq_degree G x.val]
  have hAz : NoDenseAway A (.inr ()) := by
    intro TA hzTA hTA5
    have hf_ex : ∀ w ∈ TA, ∃ x : Exterior R, w = .inl x := by
      intro w hw
      rcases w with x | ⟨⟩
      · exact ⟨x, rfl⟩
      · exact (hzTA hw).elim
    let TV : Finset V := TA.toLeft.map (Function.Embedding.subtype _)
    have hTA_eq : TA = TA.toLeft.map .inl := by
      ext w
      rcases w with x | ⟨⟩
      · simp
      · simp [hzTA]
    have hTVc : TV.card = TA.card := by
      have h1 : TA.card = TA.toLeft.card := by
        conv_lhs => rw [hTA_eq]
        exact card_map _
      rw [card_map, h1]
    have hTVn : TV ≠ univ := by
      intro heq
      have : vstar ∈ TV := heq ▸ mem_univ vstar
      obtain ⟨x, _, hxeq⟩ := mem_map.mp this
      have hxv : x.val = vstar := hxeq
      exact x.property (hxv ▸ hvR)
    have hTVmass : mass A TA = mass G TV := by
      rw [hTA_eq]
      simp only [mass, TV, sum_map, Function.Embedding.inl_apply, Function.Embedding.coe_subtype]
      rfl
    have h20 := proper_bound_twenty G h TV (by omega) hTVn
    omega
  obtain ⟨QA, hQAc, hQAcl, hzQA, hQAdeg⟩ := ore_special_clique A hAore (.inr ()) hAz
  have hQA_eq : QA = QA.toLeft.map .inl := by
    ext w; rcases w with x | ⟨⟩ <;> simp [hzQA]
  let QV : Finset V := QA.toLeft.map (Function.Embedding.subtype _)
  have hQVc : QV.card = 4 := by
    have h1 : QA.card = QA.toLeft.card := by
      conv_lhs => rw [hQA_eq]
      exact card_map _
    rw [card_map, ← h1, hQAc]
  have hQVcl : G.IsClique QV := by
    intro u1 hu1 u2 hu2 hne
    obtain ⟨x1, hx1, rfl⟩ := mem_map.mp hu1
    obtain ⟨x2, hx2, rfl⟩ := mem_map.mp hu2
    have h1 : (.inl x1 : Exterior R ⊕ Unit) ∈ QA := mem_toLeft.mp hx1
    have h2 : (.inl x2 : Exterior R ⊕ Unit) ∈ QA := mem_toLeft.mp hx2
    exact hQAcl h1 h2 (fun he => hne (by simpa using congrArg Subtype.val (Sum.inl.inj he)))
  let QV' := QV.erase qstar
  have hQV'c : 3 ≤ QV'.card := by
    dsimp only [QV']
    have := pred_card_le_card_erase (s := QV) (a := qstar)
    omega
  have hQV'low : QV' ⊆ QV ∩ low G := by
    intro u hu
    obtain ⟨huq, huQV⟩ := mem_erase.mp hu
    obtain ⟨x, hxL, rfl⟩ := mem_map.mp huQV
    have hxQA : (.inl x : Exterior R ⊕ Unit) ∈ QA := mem_toLeft.mp hxL
    refine mem_inter.mpr ⟨huQV, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    change G.degree x.val = 4
    rw [← hdeg_other x huq]
    exact hQAdeg (.inl x) hxQA
  have hle2 := clique4_low_le_two G h hQVc hQVcl
  have hge3 := card_le_card hQV'low
  omega


lemma case1_coloring_exists {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hR5 : 5 ≤ R.card) (hRc2 : 2 ≤ Rᶜ.card)
    (hR24 : 18 * R.card ≤ 4 * mass G R + 24) :
    ∃ c : V → Hue, (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y) ∧
      ∀ col : Hue, ((border G R).filter (fun u => c u = col)).card ≤ 1 ∨
        18 * R.card ≤ 4 * mass G R + 12 +
          8 * ∑ x ∈ Rᶜ, ∑ y ∈ R.filter (fun y => c y ≠ col), arc G x y := by
  classical
  have h22 := proper_bound_twenty_two G h R hR5 hRc2
  obtain ⟨mR, hmR⟩ := mass_even G R
  have hRn : R ≠ univ := by intro he; rw [he, compl_univ, card_empty] at hRc2; omega
  obtain ⟨B2, hB2, hB2c⟩ := exists_subset_card_eq (border_ge_two G h.1.1 R (by omega) hRn)
  obtain ⟨u1, u2, hu12, rfl⟩ := card_eq_two.mp hB2c
  have hu1B : u1 ∈ border G R := hB2 (mem_insert_self u1 {u2})
  have hu2B : u2 ∈ border G R := hB2 (mem_insert_of_mem (mem_singleton_self u2))
  obtain ⟨c, hcr, hcu12⟩ :=
    no_forced_pair G h R hRn (border_subset G R hu1B) (border_subset G R hu2B) hu12
  refine ⟨c, hcr, fun col0 => .inr ?_⟩
  by_contra! hlt
  have hMle1 : ∑ x ∈ Rᶜ, ∑ y ∈ R.filter (fun y => c y ≠ col0), arc G x y ≤ 1 := by omega
  rw [sum_comm] at hMle1
  let Bneq := (border G R).filter (fun u => c u ≠ col0)
  have hBneq_sub : Bneq ⊆ R.filter (fun y => c y ≠ col0) := fun u hu =>
    mem_filter.mpr ⟨border_subset G R (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
  have hBneq_pos : 1 ≤ Bneq.card := by
    by_cases h1 : c u1 ≠ col0
    · exact card_pos.mpr ⟨u1, mem_filter.mpr ⟨hu1B, h1⟩⟩
    · push Not at h1
      exact card_pos.mpr ⟨u2, mem_filter.mpr ⟨hu2B, h1 ▸ hcu12.symm⟩⟩
  have hw_ge1 : ∀ z ∈ Bneq, 1 ≤ ∑ x ∈ Rᶜ, arc G x z := by
    intro z hz
    obtain ⟨_, x, hxR, hxz⟩ := (mem_border G).mp (mem_filter.mp hz).1
    have h1 : 1 ≤ arc G x z := by simp [arc, hxz]
    have h2 : arc G x z ≤ ∑ x' ∈ Rᶜ, arc G x' z :=
      single_le_sum (f := fun x' => arc G x' z) (fun _ _ => Nat.zero_le _) (mem_compl.mpr hxR)
    omega
  have hBneq_le : Bneq.card ≤ ∑ y ∈ Bneq, ∑ x ∈ Rᶜ, arc G x y := by
    calc Bneq.card = ∑ _z ∈ Bneq, 1 := by simp
      _ ≤ ∑ y ∈ Bneq, ∑ x ∈ Rᶜ, arc G x y := sum_le_sum hw_ge1
  have hsum_sub : ∑ y ∈ Bneq, ∑ x ∈ Rᶜ, arc G x y ≤
      ∑ y ∈ R.filter (fun y => c y ≠ col0), ∑ x ∈ Rᶜ, arc G x y :=
    sum_le_sum_of_subset hBneq_sub
  have hBneq1 : Bneq.card = 1 := by omega
  obtain ⟨vstar, hvstar_eq⟩ := card_eq_one.mp hBneq1
  have hvstar_mem : vstar ∈ Bneq := hvstar_eq ▸ mem_singleton_self vstar
  obtain ⟨hvB, hvcol⟩ := mem_filter.mp hvstar_mem
  have hw1 : ∑ x ∈ Rᶜ, arc G x vstar = 1 := by
    have hge := hw_ge1 vstar hvstar_mem
    have hle : ∑ x ∈ Rᶜ, arc G x vstar ≤ ∑ y ∈ Bneq, ∑ x ∈ Rᶜ, arc G x y :=
      single_le_sum (f := fun y => ∑ x ∈ Rᶜ, arc G x y) (fun _ _ => Nat.zero_le _) hvstar_mem
    omega
  have hcol0 : ∀ u ∈ (border G R).erase vstar, c u = col0 := by
    intro u hu
    obtain ⟨huv, huB⟩ := mem_erase.mp hu
    by_contra hne
    have : u ∈ Bneq := mem_filter.mpr ⟨huB, hne⟩
    exact huv (mem_singleton.mp (hvstar_eq ▸ this))
  exact outlier_one_impossible G h R hR5 hRc2 hR24 c hcr vstar hvB hw1 col0 hcol0 hvcol

lemma mass_inter_add_mass_union {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) :
    mass G (A ∩ B) + mass G (A ∪ B) =
      mass G A + mass G B + 2 * ∑ x ∈ A \ B, ∑ y ∈ B \ A, arc G x y := by
  have hd1 : Disjoint A (B \ A) := disjoint_sdiff
  have hu1 : A ∪ (B \ A) = A ∪ B := union_sdiff_self_eq_union
  have hm1 := mass_union G A (B \ A) hd1
  rw [hu1] at hm1
  have hd2 : Disjoint (A ∩ B) (B \ A) :=
    disjoint_of_subset_left inter_subset_left disjoint_sdiff
  have hu2 : (A ∩ B) ∪ (B \ A) = B := by
    ext z; by_cases h : z ∈ A <;> simp [h]
  have hm2 := mass_union G (A ∩ B) (B \ A) hd2
  rw [hu2] at hm2
  have hd3 : Disjoint (A \ B) (A ∩ B) := disjoint_sdiff_inter A B
  have hu3 : (A \ B) ∪ (A ∩ B) = A := sdiff_union_inter A B
  have hs3 : ∑ x ∈ A, ∑ y ∈ B \ A, arc G x y =
      (∑ x ∈ A \ B, ∑ y ∈ B \ A, arc G x y) + ∑ x ∈ A ∩ B, ∑ y ∈ B \ A, arc G x y := by
    have h' := sum_union (f := fun x => ∑ y ∈ B \ A, arc G x y) hd3
    rwa [hu3] at h'
  omega


def cloneGraph {V : Type} (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧
    ((a ≠ y ∧ b ≠ y ∧ G.Adj a b) ∨
     (a = y ∧ (b = x ∧ G.Adj x y ∨ G.Adj x b)) ∨
     (b = y ∧ (a = x ∧ G.Adj x y ∨ G.Adj x a)))
  symm.symm := by
    rintro a b ⟨hne, h1 | h2 | h3⟩
    · exact ⟨hne.symm, .inl ⟨h1.2.1, h1.1, h1.2.2.symm⟩⟩
    · exact ⟨hne.symm, .inr (.inr h2)⟩
    · exact ⟨hne.symm, .inr (.inl h3)⟩
  loopless.irrefl := fun _ h => h.1 rfl

lemma cloneGraph_adj_of_ne {V : Type} (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y)
    {a b : V} (ha : a ≠ y) (hb : b ≠ y) :
    (cloneGraph G x y).Adj a b ↔ G.Adj a b := by
  refine ⟨?_, fun hab => ⟨hab.ne, .inl ⟨ha, hb, hab⟩⟩⟩
  rintro ⟨_, h1 | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
  · exact h1.2.2
  · exact (ha rfl).elim
  · exact (hb rfl).elim

lemma cloneGraph_adj_xy {V : Type} (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    (cloneGraph G x y).Adj x y :=
  ⟨hxy.ne, .inr (.inr ⟨rfl, .inl ⟨rfl, hxy⟩⟩)⟩

lemma cloneGraph_adj_y {V : Type} (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y)
    {b : V} (hb : b ≠ y) :
    (cloneGraph G x y).Adj y b ↔ b = x ∨ G.Adj x b := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨hy, _⟩ | ⟨_, ⟨rfl, _⟩ | hxb⟩ | ⟨rfl, _⟩⟩
    · exact (hy rfl).elim
    · exact .inl rfl
    · exact .inr hxb
    · exact (hb rfl).elim
  · rintro (rfl | hxb)
    · exact ⟨hxy.ne.symm, .inr (.inl ⟨rfl, .inl ⟨rfl, hxy⟩⟩)⟩
    · exact ⟨hb.symm, .inr (.inl ⟨rfl, .inr hxb⟩)⟩

lemma cloneGraph_closed_y {V : Type} (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    insert y ((cloneGraph G x y).neighborSet y) = insert x (G.neighborSet x) := by
  ext z
  simp only [Set.mem_insert_iff, mem_neighborSet]
  by_cases hzy : z = y
  · subst hzy
    exact ⟨fun _ => .inr hxy, fun _ => .inl rfl⟩
  · rw [cloneGraph_adj_y G hxy hzy]
    simp [hzy]

lemma cloneGraph_closed_preserve {V : Type} (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y)
    {u v : V} (hu : u ≠ y) (hv : v ≠ y)
    (heq : insert u (G.neighborSet u) = insert v (G.neighborSet v)) :
    insert u ((cloneGraph G x y).neighborSet u) =
      insert v ((cloneGraph G x y).neighborSet v) := by
  ext z
  by_cases hzy : z = y
  · subst z
    simp only [Set.mem_insert_iff, mem_neighborSet, hu.symm, hv.symm, false_or]
    rw [(cloneGraph G x y).adj_comm u y, (cloneGraph G x y).adj_comm v y,
      cloneGraph_adj_y G hxy hu, cloneGraph_adj_y G hxy hv]
    have hx : x ∈ insert u (G.neighborSet u) ↔ x ∈ insert v (G.neighborSet v) := by rw [heq]
    simpa [Set.mem_insert_iff, mem_neighborSet, eq_comm, adj_comm] using hx
  · simp only [Set.mem_insert_iff, mem_neighborSet]
    rw [cloneGraph_adj_of_ne G hxy hu hzy, cloneGraph_adj_of_ne G hxy hv hzy]
    have hz : z ∈ insert u (G.neighborSet u) ↔ z ∈ insert v (G.neighborSet v) := by rw [heq]
    simpa [Set.mem_insert_iff, mem_neighborSet] using hz

lemma cloneGraph_uncolorable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : Critical G)
    {x y : V} (hx : x ∈ low G) (hy : y ∈ low G) (hxy : G.Adj x y) :
    ¬ (cloneGraph G x y).Colorable 4 := by
  rintro ⟨f⟩
  have hv : ∀ a ∉ ({x, y} : Finset V), ∀ b ∉ ({x, y} : Finset V), G.Adj a b → f a ≠ f b := by
    intro a ha b hb hab
    have hay : a ≠ y := fun e => ha (by simp [e])
    have hby : b ≠ y := fun e => hb (by simp [e])
    exact f.valid ((cloneGraph_adj_of_ne G hxy hay hby).mpr hab)
  obtain ⟨_, hinj⟩ := pair_colors G hc hx hy hxy f hv
  let Img := (Away G x y).image f
  have hImg3 : Img.card = 3 := by
    rw [card_image_of_injOn hinj, away_card G hx hxy]
  have hfx_not : f x ∉ Img := by
    intro hm
    obtain ⟨z, hz, hfz⟩ := mem_image.mp hm
    obtain ⟨hzy, hxz⟩ := mem_erase.mp hz
    exact f.valid ((cloneGraph_adj_of_ne G hxy hxy.ne hzy).mpr
      ((G.mem_neighborFinset x z).mp hxz)) hfz.symm
  have hfy_not : f y ∉ Img := by
    intro hm
    obtain ⟨z, hz, hfz⟩ := mem_image.mp hm
    obtain ⟨hzy, hxz⟩ := mem_erase.mp hz
    exact f.valid ((cloneGraph_adj_y G hxy hzy).mpr (.inr ((G.mem_neighborFinset x z).mp hxz)))
      hfz.symm
  have hfxy : f x ≠ f y := f.valid (cloneGraph_adj_xy G hxy)
  have h5 : (insert (f x) (insert (f y) Img)).card = 5 := by
    rw [card_insert_of_notMem (by simp [hfxy, hfx_not]), card_insert_of_notMem hfy_not, hImg3]
  have hle4 : (insert (f x) (insert (f y) Img)).card ≤ 4 := by
    simpa using (insert (f x) (insert (f y) Img)).card_le_univ
  omega

end BK5

namespace BK5

lemma cloneGraph_edges_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} (hx : x ∈ low G) (hy : y ∈ low G) (hxy : G.Adj x y) :
    (cloneGraph G x y).edgeSet.ncard = G.edgeSet.ncard := by
  let K := cloneGraph G x y
  have hmG : mass G univ = 2 * G.edgeSet.ncard := arc_sum G
  have hmK : mass K univ = 2 * K.edgeSet.ncard := arc_sum K
  have hd : Disjoint (univ.erase y) ({y} : Finset V) := by simp
  have hun : univ.erase y ∪ {y} = (univ : Finset V) := by
    ext z; by_cases hz : z = y <;> simp [hz]
  have huG := mass_union G (univ.erase y) {y} hd
  have huK := mass_union K (univ.erase y) {y} hd
  rw [hun] at huG huK
  have hsub : mass K (univ.erase y) = mass G (univ.erase y) := by
    unfold mass
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have hay := (mem_erase.mp ha).1
    have hby := (mem_erase.mp hb).1
    simp only [arc, K, cloneGraph_adj_of_ne G hxy hay hby]
    by_cases h' : G.Adj a b <;> simp [h']
  have hm1G : mass G ({y} : Finset V) = 0 := by simp [mass, arc]
  have hm1K : mass K ({y} : Finset V) = 0 := by simp [mass, arc]
  have hcG : ∑ a ∈ univ.erase y, ∑ b ∈ ({y} : Finset V), arc G a b = 4 := by
    simp only [sum_singleton]
    have h1 : ∑ a ∈ univ.erase y, arc G a y = ∑ a ∈ univ.erase y, arc G y a :=
      sum_congr rfl fun a _ => arc_symm G a y
    have h0 : arc G y y = 0 := by simp [arc]
    rw [h1, ← add_zero (∑ a ∈ univ.erase y, _), ← h0, sum_erase_add _ _ (mem_univ y),
      arc_row_eq_degree G y, low_degree G hy]
  have hcK : ∑ a ∈ univ.erase y, ∑ b ∈ ({y} : Finset V), arc K a b = 4 := by
    simp only [sum_singleton]
    have hx_mem : x ∈ univ.erase y := mem_erase.mpr ⟨hxy.ne, mem_univ x⟩
    rw [← sum_erase_add _ _ hx_mem]
    have hxyK : arc K x y = 1 := by simp [arc, K, cloneGraph_adj_xy G hxy]
    have hrest : ∑ a ∈ (univ.erase y).erase x, arc K a y =
        ∑ a ∈ (univ.erase x).erase y, arc G x a := by
      have her : (univ.erase y).erase x = (univ.erase x).erase y := by
        ext z; simp [and_comm]
      rw [her]
      refine sum_congr rfl fun a ha => ?_
      have hay : a ≠ y := (mem_erase.mp ha).1
      have hax : a ≠ x := (mem_erase.mp (mem_erase.mp ha).2).1
      rw [arc_symm K a y]
      have hadj : K.Adj y a ↔ G.Adj x a := by
        rw [cloneGraph_adj_y G hxy hay]
        simp [hax]
      simp only [arc, hadj]
      by_cases h' : G.Adj x a <;> simp [h']
    have hy_mem : y ∈ univ.erase x := mem_erase.mpr ⟨hxy.ne.symm, mem_univ y⟩
    have hxyG : arc G x y = 1 := by simp [arc, hxy]
    have h0 : arc G x x = 0 := by simp [arc]
    have hsumx : (∑ a ∈ (univ.erase x).erase y, arc G x a) + 1 = 4 := by
      rw [← hxyG, sum_erase_add _ _ hy_mem, ← add_zero (∑ a ∈ univ.erase x, _), ← h0,
        sum_erase_add _ _ (mem_univ x), arc_row_eq_degree G x, low_degree G hx]
    omega
  change K.edgeSet.ncard = G.edgeSet.ncard
  omega

lemma sameClosed_mem_cluster {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x u : V} (hx : x ∈ low G)
    (heq : insert u (G.neighborSet u) = insert x (G.neighborSet x)) :
    u ∈ cluster G x := by
  rw [mem_cluster]
  refine ⟨mem_filter.mpr ⟨mem_univ u, ?_⟩, heq.symm⟩
  have hfeq : insert u (G.neighborFinset u) = insert x (G.neighborFinset x) := by
    ext z
    simp only [mem_insert, mem_neighborFinset]
    have hz : z ∈ insert u (G.neighborSet u) ↔ z ∈ insert x (G.neighborSet x) := by rw [heq]
    simpa only [Set.mem_insert_iff, mem_neighborSet] using hz
  have hcard := congrArg Finset.card hfeq
  rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, low_degree G hx] at hcard
  omega

lemma cloneGraph_rank_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} (hx : x ∈ low G) (hy : y ∈ low G) (hxy : G.Adj x y)
    (hne_away : Away G x y ≠ Away G y x)
    (hcl_le : (cluster G y).card ≤ (cluster G x).card) :
    rank (cloneGraph G x y) < rank G := by
  classical
  let K := cloneGraph G x y
  refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,
    Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨cloneGraph_edges_eq G hx hy hxy, ?_⟩)⟩)
  let eqG : Finset (V × V) :=
    univ.filter fun p => insert p.1 (G.neighborSet p.1) = insert p.2 (G.neighborSet p.2)
  let neqG : Finset (V × V) :=
    univ.filter fun p => insert p.1 (G.neighborSet p.1) ≠ insert p.2 (G.neighborSet p.2)
  let eqK : Finset (V × V) :=
    univ.filter fun p => insert p.1 (K.neighborSet p.1) = insert p.2 (K.neighborSet p.2)
  let neqK : Finset (V × V) :=
    univ.filter fun p => insert p.1 (K.neighborSet p.1) ≠ insert p.2 (K.neighborSet p.2)
  have hncG : {p : V × V | insert p.1 (G.neighborSet p.1) ≠ insert p.2 (G.neighborSet p.2)}.ncard =
      neqG.card := by
    have hs : {p : V × V | insert p.1 (G.neighborSet p.1) ≠ insert p.2 (G.neighborSet p.2)} =
        (neqG : Set (V × V)) := by ext p; simp [neqG]
    rw [hs, Set.ncard_coe_finset]
  have hncK : {p : V × V | insert p.1 (K.neighborSet p.1) ≠ insert p.2 (K.neighborSet p.2)}.ncard =
      neqK.card := by
    have hs : {p : V × V | insert p.1 (K.neighborSet p.1) ≠ insert p.2 (K.neighborSet p.2)} =
        (neqK : Set (V × V)) := by ext p; simp [neqK]
    rw [hs, Set.ncard_coe_finset]
  have htotG : eqG.card + neqG.card = (univ : Finset (V × V)).card :=
    card_filter_add_card_filter_not _
  have htotK : eqK.card + neqK.card = (univ : Finset (V × V)).card :=
    card_filter_add_card_filter_not _
  have haway_le : (eqG.filter fun p => p.1 ≠ y ∧ p.2 ≠ y).card ≤
      (eqK.filter fun p => p.1 ≠ y ∧ p.2 ≠ y).card := by
    refine card_le_card fun p hp => ?_
    obtain ⟨hpG, hp12⟩ := mem_filter.mp hp
    have heq := (mem_filter.mp hpG).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ p,
      cloneGraph_closed_preserve G hxy hp12.1 hp12.2 heq⟩, hp12⟩
  let embL : V ↪ V × V := ⟨fun u => (y, u), fun _ _ h => (Prod.mk.inj h).2⟩
  let embR : V ↪ V × V := ⟨fun u => (u, y), fun _ _ h => (Prod.mk.inj h).1⟩
  have hy_cl : y ∈ cluster G y := (mem_cluster G).mpr ⟨hy, rfl⟩
  have hy_le : (eqG.filter fun p => ¬ (p.1 ≠ y ∧ p.2 ≠ y)).card ≤
      1 + 2 * ((cluster G y).card - 1) := by
    let Cy := (cluster G y).erase y
    have hsub : (eqG.filter fun p => ¬ (p.1 ≠ y ∧ p.2 ≠ y)) ⊆
        insert (y, y) (Cy.map embL ∪ Cy.map embR) := by
      intro ⟨a, b⟩ hp
      obtain ⟨hpG, hny⟩ := mem_filter.mp hp
      have heq := (mem_filter.mp hpG).2
      by_cases hay : a = y
      · subst a
        by_cases hby : b = y
        · subst b; exact mem_insert_self _ _
        · have hb : b ∈ Cy := mem_erase.mpr ⟨hby, sameClosed_mem_cluster G hy heq.symm⟩
          exact mem_insert_of_mem (mem_union_left _ (mem_map_of_mem embL hb))
      · have hby : b = y := Classical.not_not.mp fun hby => hny ⟨hay, hby⟩
        subst b
        have ha : a ∈ Cy := mem_erase.mpr ⟨hay, sameClosed_mem_cluster G hy heq⟩
        exact mem_insert_of_mem (mem_union_right _ (mem_map_of_mem embR ha))
    have hc1 := (card_le_card hsub).trans (card_insert_le _ _)
    have hc2 := card_union_le (Cy.map embL) (Cy.map embR)
    have hc3 : Cy.card = (cluster G y).card - 1 := card_erase_of_mem hy_cl
    rw [card_map, card_map, hc3] at hc2
    omega
  have hx_closed : insert x (K.neighborSet x) = insert x (G.neighborSet x) := by
    ext z
    by_cases hzy : z = y
    · subst z
      simp only [Set.mem_insert_iff, mem_neighborSet]
      exact ⟨fun _ => .inr hxy, fun _ => .inr (cloneGraph_adj_xy G hxy)⟩
    · simp only [Set.mem_insert_iff, mem_neighborSet]
      rw [cloneGraph_adj_of_ne G hxy hxy.ne hzy]
  have hu_ne_y : ∀ u ∈ cluster G x, u ≠ y := by
    intro u hu rfl
    exact hne_away ((sameClosed_iff_away G hxy.ne).mp ((mem_cluster G).mp hu).2).2
  have hy_ge : 1 + 2 * (cluster G x).card ≤
      (eqK.filter fun p => ¬ (p.1 ≠ y ∧ p.2 ≠ y)).card := by
    let Cx := cluster G x
    have hdisj : Disjoint (Cx.map embL) (Cx.map embR) := by
      refine Finset.disjoint_left.mpr fun p hpL hpR => ?_
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hpL
      obtain ⟨v, _, hv⟩ := mem_map.mp hpR
      exact hu_ne_y u hu (Prod.mk.inj hv).2.symm
    have hyy_not : (y, y) ∉ Cx.map embL ∪ Cx.map embR := by
      intro hm
      rcases mem_union.mp hm with hL | hR
      · obtain ⟨u, hu, he⟩ := mem_map.mp hL
        exact hu_ne_y u hu (Prod.mk.inj he).2
      · obtain ⟨u, hu, he⟩ := mem_map.mp hR
        exact hu_ne_y u hu (Prod.mk.inj he).1
    have hsub : insert (y, y) (Cx.map embL ∪ Cx.map embR) ⊆
        eqK.filter fun p => ¬ (p.1 ≠ y ∧ p.2 ≠ y) := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hLR
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, by simp⟩
      · rcases mem_union.mp hLR with hL | hR
        · obtain ⟨u, hu, rfl⟩ := mem_map.mp hL
          have huK : insert u (K.neighborSet u) = insert y (K.neighborSet y) := by
            rw [cloneGraph_closed_preserve G hxy (hu_ne_y u hu) hxy.ne ((mem_cluster G).mp hu).2.symm,
              hx_closed, cloneGraph_closed_y G hxy]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, huK.symm⟩,
            fun h' => h'.1 (show (embL u).1 = y from rfl)⟩
        · obtain ⟨u, hu, rfl⟩ := mem_map.mp hR
          have huK : insert u (K.neighborSet u) = insert y (K.neighborSet y) := by
            rw [cloneGraph_closed_preserve G hxy (hu_ne_y u hu) hxy.ne ((mem_cluster G).mp hu).2.symm,
              hx_closed, cloneGraph_closed_y G hxy]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, huK⟩,
            fun h' => h'.2 (show (embR u).2 = y from rfl)⟩
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hyy_not, card_union_of_disjoint hdisj, card_map, card_map] at hc
    dsimp only [Cx] at hc
    omega
  have hspG : (eqG.filter fun p => p.1 ≠ y ∧ p.2 ≠ y).card +
      (eqG.filter fun p => ¬ (p.1 ≠ y ∧ p.2 ≠ y)).card = eqG.card :=
    card_filter_add_card_filter_not _
  have hspK : (eqK.filter fun p => p.1 ≠ y ∧ p.2 ≠ y).card +
      (eqK.filter fun p => ¬ (p.1 ≠ y ∧ p.2 ≠ y)).card = eqK.card :=
    card_filter_add_card_filter_not _
  have hy_pos : 1 ≤ (cluster G y).card := card_pos.mpr ⟨y, hy_cl⟩
  change {p : V × V | insert p.1 (K.neighborSet p.1) ≠ insert p.2 (K.neighborSet p.2)}.ncard < _
  omega


private lemma fin4_lists_forced (A1 A2 A3 : Finset Hue)
    (h1 : A1.card ≤ 2) (h2 : A2.card ≤ 2) (h3 : A3.card ≤ 2)
    (hno : ¬ ∃ k1 k2 k3 : Hue, k1 ∉ A1 ∧ k2 ∉ A2 ∧ k3 ∉ A3 ∧
      k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3) :
    A1.card = 2 ∧ A1 = A2 ∧ A2 = A3 := by
  let L1 : Finset Hue := univ \ A1
  let L2 : Finset Hue := univ \ A2
  let L3 : Finset Hue := univ \ A3
  have hu4 : (univ : Finset Hue).card = 4 := by simp
  have hL1_sd := card_sdiff_add_card_eq_card (subset_univ A1)
  have hL2_sd := card_sdiff_add_card_eq_card (subset_univ A2)
  have hL3_sd := card_sdiff_add_card_eq_card (subset_univ A3)
  have hL1_ge : 2 ≤ L1.card := by dsimp only [L1]; omega
  have hL2_ge : 2 ≤ L2.card := by dsimp only [L2]; omega
  have hL3_ge : 2 ≤ L3.card := by dsimp only [L3]; omega
  have pick3 : ∀ (X Y Z : Finset Hue), 3 ≤ X.card → 2 ≤ Y.card → 2 ≤ Z.card →
      ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    intro X Y Z hX hY hZ
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < Y.card)
    have hZy : 0 < (Z.erase y).card := by
      have := pred_card_le_card_erase (s := Z) (a := y); omega
    obtain ⟨z, hz⟩ := card_pos.mp hZy
    obtain ⟨hzy, hzZ⟩ := mem_erase.mp hz
    have hXyz : 0 < ((X.erase y).erase z).card := by
      have h1 := pred_card_le_card_erase (s := X) (a := y)
      have h2 := pred_card_le_card_erase (s := X.erase y) (a := z)
      omega
    obtain ⟨x, hx⟩ := card_pos.mp hXyz
    obtain ⟨hxz, hxy0⟩ := mem_erase.mp hx
    obtain ⟨hxy, hxX⟩ := mem_erase.mp hxy0
    exact ⟨x, hxX, y, hy, z, hzZ, hxy, hxz, hzy.symm⟩
  have hL1_2 : L1.card = 2 := by
    by_contra hne
    obtain ⟨k1, hk1, k2, hk2, k3, hk3, h12, h13, h23⟩ := pick3 L1 L2 L3 (by omega) hL2_ge hL3_ge
    exact hno ⟨k1, k2, k3, (mem_sdiff.mp hk1).2, (mem_sdiff.mp hk2).2, (mem_sdiff.mp hk3).2,
      h12, h13, h23⟩
  have hL2_2 : L2.card = 2 := by
    by_contra hne
    obtain ⟨k2, hk2, k1, hk1, k3, hk3, h21, h23, h13⟩ := pick3 L2 L1 L3 (by omega) hL1_ge hL3_ge
    exact hno ⟨k1, k2, k3, (mem_sdiff.mp hk1).2, (mem_sdiff.mp hk2).2, (mem_sdiff.mp hk3).2,
      h21.symm, h13, h23⟩
  have hL3_2 : L3.card = 2 := by
    by_contra hne
    obtain ⟨k3, hk3, k1, hk1, k2, hk2, h31, h32, h12⟩ := pick3 L3 L1 L2 (by omega) hL1_ge hL2_ge
    exact hno ⟨k1, k2, k3, (mem_sdiff.mp hk1).2, (mem_sdiff.mp hk2).2, (mem_sdiff.mp hk3).2,
      h12, h31.symm, h32.symm⟩
  have diff2 : ∀ (X Y Z : Finset Hue), X.card = 2 → Y.card = 2 → Z.card = 2 → X ≠ Y →
      ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    intro X Y Z hX hY hZ hne
    have hnsub : ¬ X ⊆ Y := fun hs => hne (eq_of_subset_of_card_le hs (by omega))
    obtain ⟨x, hxX, hxY⟩ := not_subset.mp hnsub
    have hZx : 0 < (Z.erase x).card := by
      have := pred_card_le_card_erase (s := Z) (a := x); omega
    obtain ⟨z, hz⟩ := card_pos.mp hZx
    obtain ⟨hzx, hzZ⟩ := mem_erase.mp hz
    have hYz : 0 < (Y.erase z).card := by
      have := pred_card_le_card_erase (s := Y) (a := z); omega
    obtain ⟨y, hy⟩ := card_pos.mp hYz
    obtain ⟨hyz, hyY⟩ := mem_erase.mp hy
    exact ⟨x, hxX, y, hyY, z, hzZ, fun e => hxY (e ▸ hyY), hzx.symm, hyz⟩
  have hL12 : L1 = L2 := by
    by_contra hne
    obtain ⟨k1, hk1, k2, hk2, k3, hk3, h12, h13, h23⟩ := diff2 L1 L2 L3 hL1_2 hL2_2 hL3_2 hne
    exact hno ⟨k1, k2, k3, (mem_sdiff.mp hk1).2, (mem_sdiff.mp hk2).2, (mem_sdiff.mp hk3).2,
      h12, h13, h23⟩
  have hL23 : L2 = L3 := by
    by_contra hne
    obtain ⟨k2, hk2, k3, hk3, k1, hk1, h23, h21, h31⟩ := diff2 L2 L3 L1 hL2_2 hL3_2 hL1_2 hne
    exact hno ⟨k1, k2, k3, (mem_sdiff.mp hk1).2, (mem_sdiff.mp hk2).2, (mem_sdiff.mp hk3).2,
      h21.symm, h31.symm, h23⟩
  have comp_eq : ∀ (S T : Finset Hue), univ \ S = univ \ T → S = T := by
    intro S T heq
    ext u
    have hiff := Finset.ext_iff.mp heq u
    simp only [mem_sdiff, mem_univ, true_and] at hiff
    tauto
  refine ⟨by dsimp only [L1] at hL1_2; omega, comp_eq A1 A2 hL12, comp_eq A2 A3 hL23⟩

private lemma triangle_list_forced {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnc : ¬ G.Colorable 4)
    (R : Finset V) (v1 v2 v3 : V)
    (hRc : Rᶜ = {v1, v2, v3})
    (hP1c : (R.filter (G.Adj v1)).card ≤ 2)
    (hP2c : (R.filter (G.Adj v2)).card ≤ 2)
    (hP3c : (R.filter (G.Adj v3)).card ≤ 2)
    (c : V → Hue) (hcr : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y) :
    ((R.filter (G.Adj v1)).image c).card = 2 ∧
      (R.filter (G.Adj v1)).image c = (R.filter (G.Adj v2)).image c ∧
      (R.filter (G.Adj v2)).image c = (R.filter (G.Adj v3)).image c := by
  let P1 := R.filter (G.Adj v1)
  let P2 := R.filter (G.Adj v2)
  let P3 := R.filter (G.Adj v3)
  refine fin4_lists_forced (P1.image c) (P2.image c) (P3.image c)
    (card_image_le.trans hP1c) (card_image_le.trans hP2c) (card_image_le.trans hP3c) ?_
  rintro ⟨k1, k2, k3, hk1, hk2, hk3, h12, h13, h23⟩
  apply hnc
  let f : V → Hue := fun u =>
    if u ∈ R then c u else if u = v1 then k1 else if u = v2 then k2 else k3
  have hv_out : ∀ u : V, u ∉ R →
      (u = v1 ∧ f u = k1) ∨ (u = v2 ∧ f u = k2 ∧ u ≠ v1) ∨
        (u = v3 ∧ f u = k3 ∧ u ≠ v1 ∧ u ≠ v2) := by
    intro u hu
    have huRc : u ∈ ({v1, v2, v3} : Finset V) := hRc ▸ mem_compl.mpr hu
    have hfu : f u = if u = v1 then k1 else if u = v2 then k2 else k3 := if_neg hu
    by_cases h1 : u = v1
    · exact .inl ⟨h1, by rw [hfu, if_pos h1]⟩
    by_cases h2 : u = v2
    · exact .inr (.inl ⟨h2, by rw [hfu, if_neg h1, if_pos h2], h1⟩)
    have h3 : u = v3 := by simpa [h1, h2] using huRc
    exact .inr (.inr ⟨h3, by rw [hfu, if_neg h1, if_neg h2], h1, h2⟩)
  have hcross : ∀ u ∈ R, ∀ v : V, v ∉ R → G.Adj u v → f u ≠ f v := by
    intro u hu v hv huv
    have hfu : f u = c u := if_pos hu
    rcases hv_out v hv with ⟨hv1, hfv⟩ | ⟨hv2, hfv, _⟩ | ⟨hv3, hfv, _, _⟩
    · subst v; rw [hfu, hfv]; exact fun e => hk1 (e ▸ mem_image_of_mem c (mem_filter.mpr ⟨hu, huv.symm⟩))
    · subst v; rw [hfu, hfv]; exact fun e => hk2 (e ▸ mem_image_of_mem c (mem_filter.mpr ⟨hu, huv.symm⟩))
    · subst v; rw [hfu, hfv]; exact fun e => hk3 (e ▸ mem_image_of_mem c (mem_filter.mpr ⟨hu, huv.symm⟩))
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro u v huv
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
  · simp only [f, hu, hv, if_true]; exact hcr u hu v hv huv
  · exact hcross u hu v hv huv
  · exact (hcross v hv u hu huv.symm).symm
  · rcases hv_out u hu with ⟨hu1, eu⟩ | ⟨hu2, eu, _⟩ | ⟨hu3, eu, _, _⟩ <;>
      rcases hv_out v hv with ⟨hv1, ev⟩ | ⟨hv2, ev, _⟩ | ⟨hv3, ev, _, _⟩
    all_goals
      subst u; subst v
      first | exact (huv.ne rfl).elim | (rw [eu, ev]; assumption) |
        (rw [eu, ev]; exact Ne.symm (by assumption))


private lemma plus_edge_eq_of_notMem {W : Type} [DecidableEq W] (J : SimpleGraph W)
    (S : Finset W) (u v : W) (hnot : ¬ (u ∈ S ∧ v ∈ S)) :
    mass (J ⊔ SimpleGraph.edge u v) S = mass J S := by
  unfold mass
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have hne : ¬ (SimpleGraph.edge u v).Adj x y := by
    intro hadj
    rcases ((edge_adj ..).mp hadj).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot ⟨hx, hy⟩
    · exact hnot ⟨hy, hx⟩
  simp only [arc, sup_adj, hne, or_false]
  by_cases h' : J.Adj x y <;> simp [h', hne]

private lemma plus_two_edges_set {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hRc2 : 2 ≤ Rᶜ.card)
    (a b1 b2 : V) (haR : a ∈ R) (hb1R : b1 ∈ R) (hb2R : b2 ∈ R)
    (hab1 : a ≠ b1) (hab2 : a ≠ b2) (hb12 : b1 ≠ b2)
    (hforced : ∀ c : V → Hue, (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y) →
      c a = c b1 ∨ c a = c b2) :
    ∃ R' : Finset V, R' ⊆ R ∧ 5 ≤ R'.card ∧
      18 * R'.card = 4 * mass G R' + 26 ∧
      a ∈ R' ∧ b1 ∈ R' ∧ b2 ∈ R' ∧
      (∀ w ∈ R', w ≠ a → w ≠ b1 → w ≠ b2 → 4 ≤ ∑ z ∈ R', arc G w z) ∧
      3 ≤ ∑ z ∈ R', arc G b1 z := by
  classical
  let J := G.induce (R : Set V)
  let ea : ↥R := ⟨a, haR⟩
  let eb1 : ↥R := ⟨b1, hb1R⟩
  let eb2 : ↥R := ⟨b2, hb2R⟩
  let K1 := J ⊔ SimpleGraph.edge ea eb1
  let K2 := K1 ⊔ SimpleGraph.edge ea eb2
  have hnc : ¬ K2.Colorable 4 := by
    rintro ⟨f⟩
    let c : V → Hue := fun x => if hx : x ∈ R then f ⟨x, hx⟩ else 0
    have hv : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y := by
      intro x hx y hy hxy
      simp only [c, hx, hy, dite_true]
      exact f.valid (.inl (.inl hxy))
    rcases hforced c hv with he1 | he2
    · simp only [c, haR, hb1R, dite_true] at he1
      exact f.valid (.inl (.inr ((edge_adj ..).mpr
        ⟨.inl ⟨rfl, rfl⟩, fun e => hab1 (congrArg Subtype.val e)⟩))) he1
    · simp only [c, haR, hb2R, dite_true] at he2
      exact f.valid (.inr ((edge_adj ..).mpr
        ⟨.inl ⟨rfl, rfl⟩, fun e => hab2 (congrArg Subtype.val e)⟩)) he2
  have hRw : Fintype.card ↥R < Fintype.card V := by
    have hRn : R ≠ univ := by intro he; rw [he, compl_univ, card_empty] at hRc2; omega
    rw [Fintype.card_coe, ← card_univ]
    exact card_lt_card (ssubset_univ_iff.mpr hRn)
  obtain ⟨H, hHcrit⟩ := critical_subgraph K2 hnc
  let S := H.verts.toFinset
  let R' := S.map (Function.Embedding.subtype _)
  have hR'sub : R' ⊆ R := fun x hx => by obtain ⟨v, _, rfl⟩ := mem_map.mp hx; exact v.property
  have hHc_lt : Fintype.card H.verts < Fintype.card V :=
    lt_of_le_of_lt (Fintype.card_le_of_injective _ (Subtype.val_injective (p := H.verts))) hRw
  have h5 : 5 ≤ Fintype.card H.verts := by
    by_contra! hl
    exact hHcrit.1 (SimpleGraph.Colorable.mono (by omega : Fintype.card H.verts ≤ 4)
      H.coe.colorable_of_fintype)
  have hScard : S.card = Fintype.card H.verts := Set.toFinset_card _
  have hR'card : R'.card = S.card := card_map _
  have hR'5 : 5 ≤ R'.card := by omega
  have hR'c2 : 2 ≤ R'ᶜ.card := hRc2.trans (card_le_card (compl_subset_compl.mpr hR'sub))
  have hp22 := proper_bound_twenty_two G h R' hR'5 hR'c2
  obtain ⟨m', hm'⟩ := mass_even G R'
  have hHmass : 2 * H.coe.edgeSet.ncard ≤ mass K2 S := subgraph_mass_le K2 H
  have hmg : mass G R' = mass J S := by
    simp only [mass, R', sum_map, Function.Embedding.coe_subtype]; rfl
  have hm1 : mass K1 S ≤ mass J S + 2 := plus_edge_bound J S ea eb1
  have hm2 : mass K2 S ≤ mass K1 S + 2 := plus_edge_bound K1 S ea eb2
  have hHore : Ore H.verts H.coe ∧ 18 * R'.card = 8 * H.coe.edgeSet.ncard + 10 := by
    rcases smaller G h H.coe (Prod.Lex.toLex_lt_toLex.mpr (.inl hHc_lt)) hHcrit with hle | hore
    · rw [← hScard, ← hR'card] at hle; omega
    · rwa [← hScard, ← hR'card] at hore
  have heq26 : 18 * R'.card = 4 * mass G R' + 26 := by omega
  have hab1_mem : ea ∈ S ∧ eb1 ∈ S := by
    by_contra hn
    have he := plus_edge_eq_of_notMem J S ea eb1 hn
    change mass K1 S = mass J S at he; omega
  have hab2_mem : ea ∈ S ∧ eb2 ∈ S := by
    by_contra hn
    have he := plus_edge_eq_of_notMem K1 S ea eb2 hn
    change mass K2 S = mass K1 S at he; omega
  have hdegS : ∀ v ∈ S, 4 ≤ ∑ u ∈ S, arc K2 v u := by
    intro v hvS
    have hvH : v ∈ H.verts := Set.mem_toFinset.mp hvS
    have hd4 := minDegree H.coe hHcrit ⟨v, hvH⟩
    rw [← arc_row_eq_degree H.coe ⟨v, hvH⟩] at hd4
    have hsub_map : (univ : Finset H.verts).map (Function.Embedding.subtype _) ⊆ S := by
      intro u hu
      obtain ⟨u', _, rfl⟩ := mem_map.mp hu
      exact Set.mem_toFinset.mpr u'.property
    have hle : ∑ u : H.verts, arc H.coe ⟨v, hvH⟩ u ≤ ∑ u ∈ S, arc K2 v u :=
      calc ∑ u : H.verts, arc H.coe ⟨v, hvH⟩ u
          ≤ ∑ u : H.verts, arc K2 v u.val := sum_le_sum fun u _ => by
            unfold arc
            split_ifs with h1 h2
            · rfl
            · exact (h2 (H.adj_sub h1)).elim
            · exact Nat.zero_le 1
            · rfl
        _ = ∑ u ∈ (univ : Finset H.verts).map (Function.Embedding.subtype _), arc K2 v u := by
            rw [sum_map]; rfl
        _ ≤ ∑ u ∈ S, arc K2 v u := sum_le_sum_of_subset hsub_map
    exact hd4.trans hle
  refine ⟨R', hR'sub, hR'5, heq26,
    mem_map.mpr ⟨ea, hab1_mem.1, rfl⟩,
    mem_map.mpr ⟨eb1, hab1_mem.2, rfl⟩,
    mem_map.mpr ⟨eb2, hab2_mem.2, rfl⟩, ?_, ?_⟩
  · intro w hw hwa hwb1 hwb2
    obtain ⟨vw, hvwS, rfl⟩ := mem_map.mp hw
    have hd := hdegS vw hvwS
    have heq_sum : ∑ u ∈ S, arc K2 vw u = ∑ z ∈ R', arc G vw.val z := by
      dsimp only [R']
      rw [sum_map]
      refine sum_congr rfl fun u _ => ?_
      have hne1 : ¬ (SimpleGraph.edge ea eb1).Adj vw u := by
        intro hadj
        rcases ((edge_adj ..).mp hadj).1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwa (congrArg Subtype.val h1)
        · exact hwb1 (congrArg Subtype.val h1)
      have hne2 : ¬ (SimpleGraph.edge ea eb2).Adj vw u := by
        intro hadj
        rcases ((edge_adj ..).mp hadj).1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwa (congrArg Subtype.val h1)
        · exact hwb2 (congrArg Subtype.val h1)
      have hadj : K2.Adj vw u ↔ G.Adj vw.val u.val := by
        simp [K2, K1, J, sup_adj, hne1, hne2]
      simp only [arc, hadj]
      by_cases h' : G.Adj vw.val u.val <;> simp [h']
    change 4 ≤ ∑ z ∈ R', arc G vw.val z
    omega
  · have hd := hdegS eb1 hab1_mem.2
    have hsplit_ea := sum_erase_add S (fun u => arc K2 eb1 u) hab1_mem.1
    rw [← hsplit_ea] at hd
    have h1 : arc K2 eb1 ea ≤ 1 := by unfold arc; split_ifs <;> omega
    have hrest : ∑ u ∈ S.erase ea, arc K2 eb1 u = ∑ u ∈ S.erase ea, arc G b1 u.val := by
      refine sum_congr rfl fun u hu => ?_
      have huea : u ≠ ea := (mem_erase.mp hu).1
      have hne1 : ¬ (SimpleGraph.edge ea eb1).Adj eb1 u := by
        intro hadj
        rcases ((edge_adj ..).mp hadj).1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hab1.symm (congrArg Subtype.val h1)
        · exact huea h2
      have hne2 : ¬ (SimpleGraph.edge ea eb2).Adj eb1 u := by
        intro hadj
        rcases ((edge_adj ..).mp hadj).1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hab1.symm (congrArg Subtype.val h1)
        · exact hb12 (congrArg Subtype.val h1)
      have hadj : K2.Adj eb1 u ↔ G.Adj b1 u.val := by
        simp [K2, K1, J, eb1, sup_adj, hne1, hne2]
      simp only [arc, hadj]
      by_cases h' : G.Adj b1 u.val <;> simp [h']
    have hsub_sum : ∑ u ∈ S.erase ea, arc G b1 u.val ≤ ∑ z ∈ R', arc G b1 z := by
      dsimp only [R']
      rw [sum_map]
      exact sum_le_sum_of_subset (erase_subset ea S)
    omega


private lemma disjoint_pair_clone_set {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V)
    (hVeq : 18 * Fintype.card V = 8 * G.edgeSet.ncard + 6)
    (v1 v2 v3 : V) (hv12 : G.Adj v1 v2) (hv13 : G.Adj v1 v3) (_hv23 : G.Adj v2 v3)
    (hRc : Rᶜ = {v1, v2, v3})
    (hv1L : v1 ∈ low G) (hv2L : v2 ∈ low G)
    (a1 a2 b1 b2 : V) (ha12 : a1 ≠ a2)
    (hP1 : R.filter (G.Adj v1) = {a1, a2})
    (hP2 : R.filter (G.Adj v2) = {b1, b2})
    (hd12 : Disjoint (R.filter (G.Adj v1)) (R.filter (G.Adj v2)))
    (hd23 : Disjoint (R.filter (G.Adj v2)) (R.filter (G.Adj v3))) :
    ∃ W0 : Finset V, v2 ∉ W0 ∧ v1 ∈ W0 ∧ v3 ∈ W0 ∧ a1 ∈ W0 ∧
      4 ≤ W0.card ∧ 2 ≤ W0ᶜ.card ∧ 18 * W0.card ≤ 4 * mass G W0 + 24 ∧
      (4 * mass G W0 + 22 ≤ 18 * W0.card → 18 * W0.card = 4 * mass G W0 + 24) := by
  classical
  have hv1R : v1 ∉ R := mem_compl.mp (hRc ▸ by simp)
  have hv2R : v2 ∉ R := mem_compl.mp (hRc ▸ by simp)
  have hv3R : v3 ∉ R := mem_compl.mp (hRc ▸ by simp)
  have ha1P1 : a1 ∈ R.filter (G.Adj v1) := hP1 ▸ mem_insert_self a1 {a2}
  have ha2P1 : a2 ∈ R.filter (G.Adj v1) := hP1 ▸ mem_insert_of_mem (mem_singleton_self a2)
  have hb1P2 : b1 ∈ R.filter (G.Adj v2) := hP2 ▸ mem_insert_self b1 {b2}
  obtain ⟨ha1R, hv1a1⟩ := mem_filter.mp ha1P1
  obtain ⟨ha2R, hv1a2⟩ := mem_filter.mp ha2P1
  obtain ⟨hb1R, hv2b1⟩ := mem_filter.mp hb1P2
  have hnv1b1 : ¬ G.Adj v1 b1 := fun hadj =>
    Finset.disjoint_left.mp hd12 (mem_filter.mpr ⟨hb1R, hadj⟩) hb1P2
  have hnv3b1 : ¬ G.Adj v3 b1 := fun hadj =>
    Finset.disjoint_right.mp hd23 (mem_filter.mpr ⟨hb1R, hadj⟩) hb1P2
  have hne_away : Away G v1 v2 ≠ Away G v2 v1 := by
    intro heq
    have hb1_in : b1 ∈ Away G v2 v1 :=
      mem_erase.mpr ⟨fun e => hv1R (e ▸ hb1R), (G.mem_neighborFinset v2 b1).mpr hv2b1⟩
    have hb1_in' : b1 ∈ Away G v1 v2 := heq ▸ hb1_in
    exact hnv1b1 ((G.mem_neighborFinset v1 b1).mp (mem_of_mem_erase hb1_in'))
  have hcl_v2 : cluster G v2 = {v2} := by
    ext u
    rw [mem_singleton]
    refine ⟨fun hu => ?_, fun e => e.symm ▸ (mem_cluster G).mpr ⟨hv2L, rfl⟩⟩
    by_contra huv2
    obtain ⟨hv2u, haw⟩ := (sameClosed_iff_away G (Ne.symm huv2)).mp ((mem_cluster G).mp hu).2
    by_cases huR : u ∈ R
    · have huP2 : u ∈ R.filter (G.Adj v2) := mem_filter.mpr ⟨huR, hv2u⟩
      have hv1_in : v1 ∈ Away G v2 u :=
        mem_erase.mpr ⟨fun e => hv1R (e ▸ huR), (G.mem_neighborFinset v2 v1).mpr hv12.symm⟩
      have hv1_in' : v1 ∈ Away G u v2 := haw ▸ hv1_in
      have huP1 : u ∈ R.filter (G.Adj v1) :=
        mem_filter.mpr ⟨huR, ((G.mem_neighborFinset u v1).mp (mem_of_mem_erase hv1_in')).symm⟩
      exact Finset.disjoint_left.mp hd12 huP1 huP2
    · have huRc : u ∈ ({v1, v2, v3} : Finset V) := hRc ▸ mem_compl.mpr huR
      rcases mem_insert.mp huRc with hu1 | hu23
      · subst u; exact hne_away haw.symm
      rcases mem_insert.mp hu23 with hu2 | hu3
      · exact huv2 hu2
      have rfl_u : u = v3 := mem_singleton.mp hu3
      subst u
      have hb1_in : b1 ∈ Away G v2 v3 :=
        mem_erase.mpr ⟨fun e => hv3R (e ▸ hb1R), (G.mem_neighborFinset v2 b1).mpr hv2b1⟩
      have hb1_in' : b1 ∈ Away G v3 v2 := haw ▸ hb1_in
      exact hnv3b1 ((G.mem_neighborFinset v3 b1).mp (mem_of_mem_erase hb1_in'))
  have hcl_le : (cluster G v2).card ≤ (cluster G v1).card := by
    rw [hcl_v2, card_singleton]
    exact card_pos.mpr ⟨v1, (mem_cluster G).mpr ⟨hv1L, rfl⟩⟩
  let K := cloneGraph G v1 v2
  have hrank : rank K < rank G := cloneGraph_rank_lt G hv1L hv2L hv12 hne_away hcl_le
  obtain ⟨H, hHcrit⟩ := critical_subgraph K (cloneGraph_uncolorable G h.1.1 hv1L hv2L hv12)
  let W := H.verts.toFinset
  have hWcard : W.card = Fintype.card H.verts := Set.toFinset_card _
  have hv2W : v2 ∈ W := by
    by_contra hnv2
    obtain ⟨d, hd⟩ := outside G h.1.1 (singleton_nonempty v2)
    apply hHcrit.1
    refine ⟨SimpleGraph.Coloring.mk (fun w => d w.val) ?_⟩
    intro w1 w2 hw12
    have hw1 : w1.val ≠ v2 := fun e => hnv2 (e ▸ Set.mem_toFinset.mpr w1.property)
    have hw2 : w2.val ≠ v2 := fun e => hnv2 (e ▸ Set.mem_toFinset.mpr w2.property)
    exact hd w1.val (by simp [hw1]) w2.val (by simp [hw2])
      ((cloneGraph_adj_of_ne G hv12 hw1 hw2).mp (H.adj_sub hw12))
  have hKedges : K.edgeSet.ncard = G.edgeSet.ncard := cloneGraph_edges_eq G hv1L hv2L hv12
  have hWn : W ≠ univ := by
    intro hWu
    have hHmass : 2 * H.coe.edgeSet.ncard ≤ mass K W := subgraph_mass_le K H
    have hmK : mass K univ = 2 * K.edgeSet.ncard := arc_sum K
    rw [hWu] at hHmass
    have hWu_card : Fintype.card H.verts = Fintype.card V := by
      rw [← hWcard, hWu, card_univ]
    by_cases heq_e : 2 * H.coe.edgeSet.ncard = mass K univ
    · have hHeq : H = ⊤ := subgraph_eq_top_of_mass K H hWu (by omega)
      have hKcrit : Critical K := iso_critical (topCoeIso K) (hHeq ▸ hHcrit)
      rcases smaller G h K hrank hKcrit with hle | ⟨_, hore⟩ <;> omega
    · have hrankH : rank H.coe < rank G :=
        Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨hWu_card, Prod.Lex.toLex_lt_toLex.mpr (.inl (by omega))⟩)
      rcases smaller G h H.coe hrankH hHcrit with hle | ⟨_, hore⟩ <;> omega
  have hHc_lt : Fintype.card H.verts < Fintype.card V := by
    rw [← hWcard, ← card_univ]
    exact card_lt_card (ssubset_univ_iff.mpr hWn)
  have hHsmaller := smaller G h H.coe (Prod.Lex.toLex_lt_toLex.mpr (.inl hHc_lt)) hHcrit
  let W0 := W.erase v2
  let Nv2 : Finset V := {v1, v3, a1, a2}
  have hv1a1_ne : v1 ≠ a1 := fun e => hv1R (e ▸ ha1R)
  have hv1a2_ne : v1 ≠ a2 := fun e => hv1R (e ▸ ha2R)
  have hv3a1_ne : v3 ≠ a1 := fun e => hv3R (e ▸ ha1R)
  have hv3a2_ne : v3 ≠ a2 := fun e => hv3R (e ▸ ha2R)
  have hNv2_c : Nv2.card = 4 := by
    have h1 : v1 ∉ ({v3, a1, a2} : Finset V) := by simp [hv13.ne, hv1a1_ne, hv1a2_ne]
    have h2 : v3 ∉ ({a1, a2} : Finset V) := by simp [hv3a1_ne, hv3a2_ne]
    dsimp only [Nv2]
    rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_pair ha12]
  have hNv1_eq : G.neighborFinset v1 = {v2, v3, a1, a2} := by
    ext u
    rw [mem_neighborFinset]
    by_cases huR : u ∈ R
    · have hiff : u ∈ R.filter (G.Adj v1) ↔ u ∈ ({a1, a2} : Finset V) := by rw [hP1]
      have h1 : u ≠ v2 := fun e => hv2R (e ▸ huR)
      have h2 : u ≠ v3 := fun e => hv3R (e ▸ huR)
      simp only [mem_filter, huR, true_and] at hiff
      simp [hiff, h1, h2]
    · have huRc : u ∈ ({v1, v2, v3} : Finset V) := hRc ▸ mem_compl.mpr huR
      have h1 : u ≠ a1 := fun e => huR (e ▸ ha1R)
      have h2 : u ≠ a2 := fun e => huR (e ▸ ha2R)
      rcases mem_insert.mp huRc with hu_v1 | hu23
      · subst u; simp [hv12.ne, hv13.ne, hv1a1_ne, hv1a2_ne]
      rcases mem_insert.mp hu23 with hu_v2 | hu3
      · subst u; simp [hv12]
      have hu_v3 : u = v3 := mem_singleton.mp hu3
      subst u; simp [hv13]
  have hK_v2 : ∀ u : V, u ≠ v2 → (K.Adj v2 u ↔ u ∈ Nv2) := by
    intro u huv2
    rw [cloneGraph_adj_y G hv12 huv2, ← G.mem_neighborFinset v1 u, hNv1_eq]
    simp [Nv2, huv2]
  have hNv2_sub : Nv2 ⊆ W0 := by
    have hv2H : v2 ∈ H.verts := Set.mem_toFinset.mp hv2W
    have hd4 := minDegree H.coe hHcrit ⟨v2, hv2H⟩
    rw [← arc_row_eq_degree H.coe ⟨v2, hv2H⟩] at hd4
    have hsub_map : (univ : Finset H.verts).map (Function.Embedding.subtype _) ⊆ W := by
      intro u hu
      obtain ⟨w, _, rfl⟩ := mem_map.mp hu
      exact Set.mem_toFinset.mpr w.property
    have hle1 : ∑ w : H.verts, arc H.coe ⟨v2, hv2H⟩ w ≤ (W0 ∩ Nv2).card := by
      calc ∑ w : H.verts, arc H.coe ⟨v2, hv2H⟩ w
          ≤ ∑ w : H.verts, arc K v2 w.val := sum_le_sum fun w _ => by
            unfold arc
            split_ifs with h1 h2
            · rfl
            · exact (h2 (H.adj_sub h1)).elim
            · exact Nat.zero_le 1
            · rfl
        _ = ∑ u ∈ (univ : Finset H.verts).map (Function.Embedding.subtype _), arc K v2 u := by
            rw [sum_map]; rfl
        _ ≤ ∑ u ∈ W, arc K v2 u := sum_le_sum_of_subset hsub_map
        _ = (W.filter (K.Adj v2)).card := sum_arc_eq_card_filter K W v2
        _ ≤ (W0 ∩ Nv2).card := card_le_card fun u hu => by
            obtain ⟨huW, hadjK⟩ := mem_filter.mp hu
            have huv2 : u ≠ v2 := hadjK.ne.symm
            exact mem_inter.mpr ⟨mem_erase.mpr ⟨huv2, huW⟩, (hK_v2 u huv2).mp hadjK⟩
    have hc4 : 4 ≤ (W0 ∩ Nv2).card := hd4.trans hle1
    have heq : W0 ∩ Nv2 = Nv2 := eq_of_subset_of_card_le inter_subset_right (by omega)
    rw [← heq]
    exact inter_subset_left
  have hHmass : 2 * H.coe.edgeSet.ncard ≤ mass K W := subgraph_mass_le K H
  have hW_un : W0 ∪ {v2} = W := by
    ext z; by_cases hz : z = v2 <;> simp [W0, hz, hv2W]
  have hKW : mass K W ≤ mass G W0 + 8 := by
    have hmu := mass_union K W0 {v2} (by simp [W0])
    rw [hW_un] at hmu
    have hm0 : mass K W0 = mass G W0 := by
      unfold mass
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      have hx2 : x ≠ v2 := (mem_erase.mp hx).1
      have hy2 : y ≠ v2 := (mem_erase.mp hy).1
      simp only [arc, K, cloneGraph_adj_of_ne G hv12 hx2 hy2]
      by_cases h' : G.Adj x y <;> simp [h']
    have hm1 : mass K ({v2} : Finset V) = 0 := by simp [mass, arc]
    have hcr : ∑ u ∈ W0, ∑ v ∈ ({v2} : Finset V), arc K u v ≤ 4 := by
      simp only [sum_singleton]
      have h1 : ∑ u ∈ W0, arc K u v2 = (W0.filter (K.Adj v2)).card := by
        calc ∑ u ∈ W0, arc K u v2 = ∑ u ∈ W0, arc K v2 u :=
              sum_congr rfl fun u _ => arc_symm K u v2
          _ = (W0.filter (K.Adj v2)).card := sum_arc_eq_card_filter K W0 v2
      have h2 : W0.filter (K.Adj v2) ⊆ Nv2 := fun u hu =>
        (hK_v2 u (mem_erase.mp (mem_filter.mp hu).1).1).mp (mem_filter.mp hu).2
      have h3 := (card_le_card h2).trans hNv2_c.le
      omega
    omega
  have hW0_c : W0.card + 1 = W.card := by
    dsimp only [W0]
    rw [card_erase_of_mem hv2W]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨v2, hv2W⟩)
  have hW0c2 : 2 ≤ W0ᶜ.card := by
    obtain ⟨z0, hz0⟩ := compl_nonempty_of_ne_univ hWn
    have hz0W : z0 ∉ W := mem_compl.mp hz0
    have hz0v2 : z0 ≠ v2 := fun e => hz0W (e ▸ hv2W)
    have hsub : ({z0, v2} : Finset V) ⊆ W0ᶜ := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu'
      · exact mem_compl.mpr fun hm => hz0W (mem_of_mem_erase hm)
      · exact (mem_singleton.mp hu') ▸ mem_compl.mpr (notMem_erase v2 W)
    exact (card_pair hz0v2) ▸ card_le_card hsub
  obtain ⟨m0, hm0⟩ := mass_even G W0
  rw [← hWcard] at hHsmaller
  refine ⟨W0, notMem_erase v2 W,
    hNv2_sub (by simp [Nv2]), hNv2_sub (by simp [Nv2]), hNv2_sub (by simp [Nv2]),
    hNv2_c ▸ card_le_card hNv2_sub, hW0c2, ?_, ?_⟩
  · rcases hHsmaller with hle | ⟨_, hore⟩ <;> omega
  · intro hp22
    rcases hHsmaller with hle | ⟨_, hore⟩ <;> omega


private lemma disjoint_pair_pin_mass {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (_hR5 : 5 ≤ R.card)
    (hRmin : ∀ R' : Finset V, 5 ≤ R'.card → 2 ≤ R'ᶜ.card → R'.card < R.card →
      4 * mass G R' + 26 ≤ 18 * R'.card)
    (hReq : 18 * R.card = 4 * mass G R + 24)
    (hVeq : 18 * Fintype.card V = 8 * G.edgeSet.ncard + 6)
    (v1 v2 v3 : V) (hv12 : G.Adj v1 v2) (hv13 : G.Adj v1 v3) (hv23 : G.Adj v2 v3)
    (hRc : Rᶜ = {v1, v2, v3})
    (hv1L : v1 ∈ low G) (hv2L : v2 ∈ low G)
    (hP1c : (R.filter (G.Adj v1)).card = 2)
    (hP3c : (R.filter (G.Adj v3)).card = 2)
    (b1 b2 : V) (hb12 : b1 ≠ b2) (hP2 : R.filter (G.Adj v2) = {b1, b2})
    (hd12 : Disjoint (R.filter (G.Adj v1)) (R.filter (G.Adj v2)))
    (hd13 : Disjoint (R.filter (G.Adj v1)) (R.filter (G.Adj v3)))
    (hd23 : Disjoint (R.filter (G.Adj v2)) (R.filter (G.Adj v3))) :
    mass G R = mass G (R \ {b1, b2}) + 10 := by
  classical
  obtain ⟨a1, a2, ha12, hP1⟩ := card_eq_two.mp hP1c
  obtain ⟨W0, hv2W0, hv1W0, hv3W0, ha1W0, hW04, hW0c2, hW0_24, hW0_eq24⟩ :=
    disjoint_pair_clone_set G h R hVeq v1 v2 v3 hv12 hv13 hv23 hRc hv1L hv2L
      a1 a2 b1 b2 ha12 hP1 hP2 hd12 hd23
  have hv1R : v1 ∉ R := mem_compl.mp (hRc ▸ by simp)
  have hv3R : v3 ∉ R := mem_compl.mp (hRc ▸ by simp)
  have ha1P1 : a1 ∈ R.filter (G.Adj v1) := hP1 ▸ mem_insert_self a1 {a2}
  have hb1P2 : b1 ∈ R.filter (G.Adj v2) := hP2 ▸ mem_insert_self b1 {b2}
  have hb2P2 : b2 ∈ R.filter (G.Adj v2) := hP2 ▸ mem_insert_of_mem (mem_singleton_self b2)
  have ha1R : a1 ∈ R := (mem_filter.mp ha1P1).1
  have hb1R : b1 ∈ R := (mem_filter.mp hb1P2).1
  have hb2R : b2 ∈ R := (mem_filter.mp hb2P2).1
  have hnv3a1 : ¬ G.Adj v3 a1 := fun hadj =>
    Finset.disjoint_left.mp hd13 ha1P1 (mem_filter.mpr ⟨ha1R, hadj⟩)
  have hW05 : 5 ≤ W0.card := by
    by_contra! hlt5
    have hcl := ((small_card_bound G W0 (by omega) (by omega)).2 hW0_24).2
    exact hnv3a1 (hcl hv3W0 ha1W0 (fun e => hv3R (e ▸ ha1R)))
  have hR_le_W0 : R.card ≤ W0.card := by
    by_contra! hlt
    have := hRmin W0 hW05 hW0c2 hlt
    omega
  have hW0_24' : 18 * W0.card = 4 * mass G W0 + 24 :=
    hW0_eq24 (proper_bound_twenty_two G h W0 hW05 hW0c2)
  have hW0_ub : W0.card ≤ Fintype.card V - 1 := by
    have hsub : W0 ⊆ univ.erase v2 := fun u hu =>
      mem_erase.mpr ⟨fun e => hv2W0 (e ▸ hu), mem_univ u⟩
    have hc := card_le_card hsub
    rwa [card_erase_of_mem (mem_univ v2), card_univ] at hc
  have hRc3 : Rᶜ.card = 3 := by
    rw [hRc, card_insert_of_notMem (by simp [hv12.ne, hv13.ne]), card_pair hv23.ne]
  have hV_R : R.card + 3 = Fintype.card V := by
    have := R.card_le_univ
    rw [card_compl] at hRc3
    omega
  have hW0_eq_R : W0.card = R.card ∧ mass G W0 = mass G R := by
    obtain ⟨m0, hm0⟩ := mass_even G W0
    obtain ⟨mR, hmR⟩ := mass_even G R
    clear hRmin hW0_eq24 hVeq
    omega
  clear hRmin hW0_eq24 hVeq hW0_24 hReq
  have hb_not : ∀ b ∈ R.filter (G.Adj v2), b ∉ W0 := by
    intro b hbP2 hbW0
    obtain ⟨hbR, hv2b⟩ := mem_filter.mp hbP2
    let U2 := W0 ∪ {v2}
    have hdU2 : Disjoint W0 ({v2} : Finset V) := by simp [hv2W0]
    have hU2c : U2.card = R.card + 1 := by
      dsimp only [U2]
      rw [card_union_of_disjoint hdU2, card_singleton, hW0_eq_R.1]
    have hU2n : U2 ≠ univ := by intro he; rw [he, card_univ] at hU2c; omega
    have hmu := mass_union G W0 {v2} hdU2
    have h3sub : ({v1, v3, b} : Finset V) ⊆ W0 := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have hv1b_ne : v1 ≠ b := fun e => hv1R (e ▸ hbR)
    have hv3b_ne : v3 ≠ b := fun e => hv3R (e ▸ hbR)
    have h3le := sum_le_sum_of_subset (f := fun u => arc G u v2) h3sub
    rw [sum_insert (by simp [hv13.ne, hv1b_ne]), sum_pair hv3b_ne] at h3le
    have ha_v1 : arc G v1 v2 = 1 := by simp [arc, hv12]
    have ha_v3 : arc G v3 v2 = 1 := by simp [arc, hv23.symm]
    have ha_b : arc G b v2 = 1 := by simp [arc, hv2b.symm]
    simp only [sum_singleton] at hmu
    change mass G U2 = _ at hmu
    exact not_denseProper G h ⟨U2, hU2n, by omega, by omega⟩
  let R0 := R \ {b1, b2}
  have hP2_sub : ({b1, b2} : Finset V) ⊆ R := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu'
    · exact hb1R
    · exact (mem_singleton.mp hu') ▸ hb2R
  have hR0_c : R0.card + 2 = R.card := by
    have hsd := card_sdiff_add_card_eq_card hP2_sub
    rw [card_pair hb12] at hsd
    dsimp only [R0]; omega
  have hd_R0_v : Disjoint R0 ({v1, v3} : Finset V) := by
    refine Finset.disjoint_right.mpr fun u hu huR0 => ?_
    rcases mem_insert.mp hu with hu1 | hu'
    · exact hv1R (hu1 ▸ (mem_sdiff.mp huR0).1)
    · exact hv3R ((mem_singleton.mp hu') ▸ (mem_sdiff.mp huR0).1)
  have hW0_set : W0 = R0 ∪ {v1, v3} := by
    apply eq_of_subset_of_card_le
    · intro u hu
      by_cases huR : u ∈ R
      · refine mem_union_left _ (mem_sdiff.mpr ⟨huR, ?_⟩)
        intro hub
        rcases mem_insert.mp hub with hub1 | hub'
        · exact hb_not b1 hb1P2 (hub1 ▸ hu)
        · exact hb_not b2 hb2P2 ((mem_singleton.mp hub') ▸ hu)
      · have huRc : u ∈ ({v1, v2, v3} : Finset V) := hRc ▸ mem_compl.mpr huR
        refine mem_union_right _ ?_
        rcases mem_insert.mp huRc with hu1 | hu23
        · exact hu1 ▸ mem_insert_self v1 {v3}
        rcases mem_insert.mp hu23 with hu2 | hu3
        · exact (hv2W0 (hu2 ▸ hu)).elim
        · exact mem_insert_of_mem hu3
    · rw [card_union_of_disjoint hd_R0_v, card_pair hv13.ne, hW0_eq_R.1]
      omega
  rw [← hW0_eq_R.2, hW0_set, mass_union G R0 {v1, v3} hd_R0_v]
  have hm_v13 : mass G ({v1, v3} : Finset V) = 2 := by
    unfold mass
    rw [sum_pair hv13.ne, sum_pair hv13.ne, sum_pair hv13.ne]
    simp [arc, hv13, hv13.symm]
  have hcr1 : ∑ x ∈ R0, arc G x v1 = 2 := by
    have h1 : ∑ x ∈ R0, arc G x v1 = (R0.filter (G.Adj v1)).card := by
      calc ∑ x ∈ R0, arc G x v1 = ∑ x ∈ R0, arc G v1 x :=
            sum_congr rfl fun x _ => arc_symm G x v1
        _ = (R0.filter (G.Adj v1)).card := sum_arc_eq_card_filter G R0 v1
    have h2 : R0.filter (G.Adj v1) = R.filter (G.Adj v1) := by
      ext z
      simp only [R0, mem_filter, mem_sdiff]
      refine ⟨fun ⟨⟨hzR, _⟩, hzv1⟩ => ⟨hzR, hzv1⟩, fun ⟨hzR, hzv1⟩ => ⟨⟨hzR, ?_⟩, hzv1⟩⟩
      intro hzb
      exact Finset.disjoint_left.mp hd12 (mem_filter.mpr ⟨hzR, hzv1⟩) (hP2 ▸ hzb)
    rw [h1, h2, hP1c]
  have hcr3 : ∑ x ∈ R0, arc G x v3 = 2 := by
    have h1 : ∑ x ∈ R0, arc G x v3 = (R0.filter (G.Adj v3)).card := by
      calc ∑ x ∈ R0, arc G x v3 = ∑ x ∈ R0, arc G v3 x :=
            sum_congr rfl fun x _ => arc_symm G x v3
        _ = (R0.filter (G.Adj v3)).card := sum_arc_eq_card_filter G R0 v3
    have h2 : R0.filter (G.Adj v3) = R.filter (G.Adj v3) := by
      ext z
      simp only [R0, mem_filter, mem_sdiff]
      refine ⟨fun ⟨⟨hzR, _⟩, hzv3⟩ => ⟨hzR, hzv3⟩, fun ⟨hzR, hzv3⟩ => ⟨⟨hzR, ?_⟩, hzv3⟩⟩
      intro hzb
      exact Finset.disjoint_right.mp hd23 (mem_filter.mpr ⟨hzR, hzv3⟩) (hP2 ▸ hzb)
    rw [h1, h2, hP3c]
  have hcr : ∑ x ∈ R0, ∑ y ∈ ({v1, v3} : Finset V), arc G x y = 4 := by
    rw [sum_comm, sum_pair hv13.ne, hcr1, hcr3]
  change _ = mass G R0 + 10
  omega

private lemma disjoint_pair_deg3 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hR5 : 5 ≤ R.card)
    (hRmin : ∀ R' : Finset V, 5 ≤ R'.card → 2 ≤ R'ᶜ.card → R'.card < R.card →
      4 * mass G R' + 26 ≤ 18 * R'.card)
    (hReq : 18 * R.card = 4 * mass G R + 24)
    (hVeq : 18 * Fintype.card V = 8 * G.edgeSet.ncard + 6)
    (v1 v2 v3 : V) (hv12 : G.Adj v1 v2) (hv13 : G.Adj v1 v3) (hv23 : G.Adj v2 v3)
    (hRc : Rᶜ = {v1, v2, v3})
    (hv1L : v1 ∈ low G) (hv2L : v2 ∈ low G)
    (hP1c : (R.filter (G.Adj v1)).card = 2)
    (hP3c : (R.filter (G.Adj v3)).card = 2)
    (b1 b2 : V) (hb12 : b1 ≠ b2) (hP2 : R.filter (G.Adj v2) = {b1, b2})
    (hd12 : Disjoint (R.filter (G.Adj v1)) (R.filter (G.Adj v2)))
    (hd13 : Disjoint (R.filter (G.Adj v1)) (R.filter (G.Adj v3)))
    (hd23 : Disjoint (R.filter (G.Adj v2)) (R.filter (G.Adj v3))) :
    G.Adj b1 b2 ∧ ∑ z ∈ R, arc G b1 z = 3 ∧ ∑ z ∈ R, arc G b2 z = 3 := by
  classical
  have hpin := disjoint_pair_pin_mass G h R hR5 hRmin hReq hVeq v1 v2 v3 hv12 hv13 hv23 hRc
    hv1L hv2L hP1c hP3c b1 b2 hb12 hP2 hd12 hd13 hd23
  clear hRmin hReq hVeq
  let R0 := R \ {b1, b2}
  change mass G R = mass G R0 + 10 at hpin
  have hb1P2 : b1 ∈ R.filter (G.Adj v2) := hP2 ▸ mem_insert_self b1 {b2}
  have hb2P2 : b2 ∈ R.filter (G.Adj v2) := hP2 ▸ mem_insert_of_mem (mem_singleton_self b2)
  have hb1R : b1 ∈ R := (mem_filter.mp hb1P2).1
  have hb2R : b2 ∈ R := (mem_filter.mp hb2P2).1
  have hP2_sub : ({b1, b2} : Finset V) ⊆ R := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu'
    · exact hb1R
    · exact (mem_singleton.mp hu') ▸ hb2R
  have hR_un : R0 ∪ {b1, b2} = R := sdiff_union_of_subset hP2_sub
  have hd_R0_b : Disjoint R0 ({b1, b2} : Finset V) := sdiff_disjoint
  have hR_mass : mass G R =
      mass G R0 + 2 * arc G b1 b2 + 2 * ∑ x ∈ R0, (arc G b1 x + arc G b2 x) := by
    conv_lhs => rw [← hR_un]
    rw [mass_union G R0 {b1, b2} hd_R0_b]
    have hmb : mass G ({b1, b2} : Finset V) = 2 * arc G b1 b2 := by
      unfold mass
      rw [sum_pair hb12, sum_pair hb12, sum_pair hb12, arc_symm G b2 b1]
      have h01 : arc G b1 b1 = 0 := by simp [arc]
      have h02 : arc G b2 b2 = 0 := by simp [arc]
      omega
    have hcb : ∑ x ∈ R0, ∑ y ∈ ({b1, b2} : Finset V), arc G x y =
        ∑ x ∈ R0, (arc G b1 x + arc G b2 x) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_pair hb12, arc_symm G x b1, arc_symm G x b2]
    omega
  have hdR_b1 : ∑ z ∈ R, arc G b1 z = (∑ x ∈ R0, arc G b1 x) + arc G b1 b2 := by
    conv_lhs => rw [← hR_un]
    rw [sum_union hd_R0_b, sum_pair hb12]
    have h0 : arc G b1 b1 = 0 := by simp [arc]
    omega
  have hdR_b2 : ∑ z ∈ R, arc G b2 z = (∑ x ∈ R0, arc G b2 x) + arc G b1 b2 := by
    conv_lhs => rw [← hR_un]
    rw [sum_union hd_R0_b, sum_pair hb12, arc_symm G b2 b1]
    have h0 : arc G b2 b2 = 0 := by simp [arc]
    omega
  have hsum_R0 : ∑ x ∈ R0, (arc G b1 x + arc G b2 x) =
      (∑ x ∈ R0, arc G b1 x) + ∑ x ∈ R0, arc G b2 x := sum_add_distrib
  have hdeg_b : ∀ b ∈ R.filter (G.Adj v2), 3 ≤ ∑ z ∈ R, arc G b z := by
    intro b hbP2
    have hd4 : 4 ≤ G.degree b := minDegree G h.1.1 b
    rw [← arc_row_eq_degree G b] at hd4
    have hcu : Rᶜ ∪ R = univ := by ext z; by_cases hz : z ∈ R <;> simp [hz]
    rw [← hcu, sum_union disjoint_compl_left] at hd4
    have hnv1b : ¬ G.Adj v1 b := fun hadj =>
      Finset.disjoint_left.mp hd12 (mem_filter.mpr ⟨(mem_filter.mp hbP2).1, hadj⟩) hbP2
    have hnv3b : ¬ G.Adj v3 b := fun hadj =>
      Finset.disjoint_right.mp hd23 (mem_filter.mpr ⟨(mem_filter.mp hbP2).1, hadj⟩) hbP2
    have hv2b : G.Adj v2 b := (mem_filter.mp hbP2).2
    have hout1 : ∑ z ∈ Rᶜ, arc G b z = 1 := by
      rw [hRc, sum_insert (by simp [hv12.ne, hv13.ne]), sum_pair hv23.ne]
      have h1 : ¬ G.Adj b v1 := fun h' => hnv1b h'.symm
      have h3 : ¬ G.Adj b v3 := fun h' => hnv3b h'.symm
      simp [arc, h1, hv2b.symm, h3]
    omega
  have hge1 := hdeg_b b1 hb1P2
  have hge2 := hdeg_b b2 hb2P2
  have harc_le : arc G b1 b2 ≤ 1 := by unfold arc; split_ifs <;> omega
  have harc1 : arc G b1 b2 = 1 := by omega
  have hadj_b12 : G.Adj b1 b2 := by
    by_contra hn; simp [arc, hn] at harc1
  exact ⟨hadj_b12, by omega, by omega⟩


private lemma subcase_two_equal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hRc2 : 2 ≤ Rᶜ.card)
    (hReq : 18 * R.card = 4 * mass G R + 24)
    (v1 v2 v3 : V) (hv12 : G.Adj v1 v2) (hv13 : G.Adj v1 v3) (hv23 : G.Adj v2 v3)
    (hRc : Rᶜ = {v1, v2, v3})
    (hP1c : (R.filter (G.Adj v1)).card = 2)
    (hP2c : (R.filter (G.Adj v2)).card = 2)
    (hP3c : (R.filter (G.Adj v3)).card = 2)
    (hP23 : R.filter (G.Adj v2) = R.filter (G.Adj v3))
    (hd12 : Disjoint (R.filter (G.Adj v1)) (R.filter (G.Adj v2))) : False := by
  classical
  obtain ⟨a1, a2, _, hP1⟩ := card_eq_two.mp hP1c
  obtain ⟨b1, b2, hb12, hP2⟩ := card_eq_two.mp hP2c
  have ha1P1 : a1 ∈ R.filter (G.Adj v1) := hP1 ▸ mem_insert_self a1 {a2}
  have hb1P2 : b1 ∈ R.filter (G.Adj v2) := hP2 ▸ mem_insert_self b1 {b2}
  have hb2P2 : b2 ∈ R.filter (G.Adj v2) := hP2 ▸ mem_insert_of_mem (mem_singleton_self b2)
  obtain ⟨ha1R, hv1a1⟩ := mem_filter.mp ha1P1
  obtain ⟨hb1R, hv2b1⟩ := mem_filter.mp hb1P2
  obtain ⟨hb2R, hv2b2⟩ := mem_filter.mp hb2P2
  have hv3b1 : G.Adj v3 b1 := (mem_filter.mp (hP23 ▸ hb1P2)).2
  have hv3b2 : G.Adj v3 b2 := (mem_filter.mp (hP23 ▸ hb2P2)).2
  have hab1 : a1 ≠ b1 := fun e => Finset.disjoint_left.mp hd12 ha1P1 (e ▸ hb1P2)
  have hab2 : a1 ≠ b2 := fun e => Finset.disjoint_left.mp hd12 ha1P1 (e ▸ hb2P2)
  have hforced : ∀ c : V → Hue, (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y) →
      c a1 = c b1 ∨ c a1 = c b2 := by
    intro c hcr
    have ⟨_, h12_img, _⟩ :=
      triangle_list_forced G h.1.1.1 R v1 v2 v3 hRc hP1c.le hP2c.le hP3c.le c hcr
    have hmem : c a1 ∈ (R.filter (G.Adj v2)).image c :=
      h12_img ▸ mem_image_of_mem c ha1P1
    rw [hP2] at hmem
    simpa [eq_comm] using hmem
  obtain ⟨R', hR'sub, hR'5, hR'26, ha1R', hb1R', hb2R', _, _⟩ :=
    plus_two_edges_set G h R hRc2 a1 b1 b2 ha1R hb1R hb2R hab1 hab2 hb12 hforced
  have hR'ne : R' ≠ R := fun he => by subst he; omega
  let U := R' ∪ Rᶜ
  have hdU : Disjoint R' Rᶜ := disjoint_of_subset_left hR'sub disjoint_compl_right
  have hUn : U ≠ univ := by
    have hnsub : ¬ R ⊆ R' := fun hs => hR'ne (Subset.antisymm hR'sub hs)
    obtain ⟨z0, hz0R, hz0R'⟩ := not_subset.mp hnsub
    intro he
    have hz0U : z0 ∈ U := he ▸ mem_univ z0
    rcases mem_union.mp hz0U with h1 | h2
    · exact hz0R' h1
    · exact (mem_compl.mp h2) hz0R
  have hRc3 : Rᶜ.card = 3 := by
    rw [hRc, card_insert_of_notMem (by simp [hv12.ne, hv13.ne]), card_pair hv23.ne]
  have hUc : U.card = R'.card + 3 := by
    dsimp only [U]; rw [card_union_of_disjoint hdU, hRc3]
  have hmu := mass_union G R' Rᶜ hdU
  change mass G U = _ at hmu
  have hmRc : mass G Rᶜ = 6 := by
    rw [hRc]
    unfold mass
    have hn1 : v1 ∉ ({v2, v3} : Finset V) := by simp [hv12.ne, hv13.ne]
    rw [sum_insert hn1, sum_pair hv23.ne]
    rw [sum_insert hn1, sum_pair hv23.ne]
    rw [sum_insert hn1, sum_pair hv23.ne]
    rw [sum_insert hn1, sum_pair hv23.ne]
    simp [arc, hv12, hv12.symm, hv13, hv13.symm, hv23, hv23.symm]
  have hcr5 : 5 ≤ ∑ x ∈ R', ∑ y ∈ Rᶜ, arc G x y := by
    rw [sum_comm, hRc, sum_insert (by simp [hv12.ne, hv13.ne]), sum_pair hv23.ne]
    have h1 : 1 ≤ ∑ x ∈ R', arc G x v1 := by
      have ha : arc G a1 v1 = 1 := by simp [arc, hv1a1.symm]
      have hl := single_le_sum (f := fun x => arc G x v1) (fun _ _ => Nat.zero_le _) ha1R'
      omega
    have hpair_sub : ({b1, b2} : Finset V) ⊆ R' := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu'
      · exact hb1R'
      · exact (mem_singleton.mp hu') ▸ hb2R'
    have h2 : 2 ≤ ∑ x ∈ R', arc G x v2 := by
      have hl := sum_le_sum_of_subset (f := fun x => arc G x v2) hpair_sub
      rw [sum_pair hb12] at hl
      have hb1a : arc G b1 v2 = 1 := by simp [arc, hv2b1.symm]
      have hb2a : arc G b2 v2 = 1 := by simp [arc, hv2b2.symm]
      omega
    have h3 : 2 ≤ ∑ x ∈ R', arc G x v3 := by
      have hl := sum_le_sum_of_subset (f := fun x => arc G x v3) hpair_sub
      rw [sum_pair hb12] at hl
      have hb1a : arc G b1 v3 = 1 := by simp [arc, hv3b1.symm]
      have hb2a : arc G b2 v3 = 1 := by simp [arc, hv3b2.symm]
      omega
    omega
  exact not_denseProper G h ⟨U, hUn, by omega, by omega⟩


private lemma subcase_all_disjoint {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hR5 : 5 ≤ R.card) (hRc2 : 2 ≤ Rᶜ.card)
    (hRmin : ∀ R' : Finset V, 5 ≤ R'.card → 2 ≤ R'ᶜ.card → R'.card < R.card →
      4 * mass G R' + 26 ≤ 18 * R'.card)
    (hReq : 18 * R.card = 4 * mass G R + 24)
    (hVeq : 18 * Fintype.card V = 8 * G.edgeSet.ncard + 6)
    (v1 v2 v3 : V) (hv12 : G.Adj v1 v2) (hv13 : G.Adj v1 v3) (hv23 : G.Adj v2 v3)
    (hRc : Rᶜ = {v1, v2, v3})
    (hv1L : v1 ∈ low G) (hv2L : v2 ∈ low G) (hv3L : v3 ∈ low G)
    (hP1c : (R.filter (G.Adj v1)).card = 2)
    (hP2c : (R.filter (G.Adj v2)).card = 2)
    (hP3c : (R.filter (G.Adj v3)).card = 2)
    (hd12 : Disjoint (R.filter (G.Adj v1)) (R.filter (G.Adj v2)))
    (hd13 : Disjoint (R.filter (G.Adj v1)) (R.filter (G.Adj v3)))
    (hd23 : Disjoint (R.filter (G.Adj v2)) (R.filter (G.Adj v3))) : False := by
  classical
  obtain ⟨a1, a2, ha12, hP1⟩ := card_eq_two.mp hP1c
  obtain ⟨b1, b2, hb12, hP2⟩ := card_eq_two.mp hP2c
  obtain ⟨c1, c2, hc12, hP3⟩ := card_eq_two.mp hP3c
  have hRc_213 : Rᶜ = {v2, v1, v3} := by ext z; rw [hRc]; simp [or_left_comm]
  have hRc_132 : Rᶜ = {v1, v3, v2} := by
    ext z; rw [hRc]; simp only [mem_insert, mem_singleton]; tauto
  obtain ⟨_, hd_b1, _⟩ :=
    disjoint_pair_deg3 G h R hR5 hRmin hReq hVeq v1 v2 v3 hv12 hv13 hv23 hRc hv1L hv2L
      hP1c hP3c b1 b2 hb12 hP2 hd12 hd13 hd23
  obtain ⟨hadj_a12, hd_a1, hd_a2⟩ :=
    disjoint_pair_deg3 G h R hR5 hRmin hReq hVeq v2 v1 v3 hv12.symm hv23 hv13 hRc_213 hv2L hv1L
      hP2c hP3c a1 a2 ha12 hP1 hd12.symm hd23 hd13
  obtain ⟨_, hd_c1, hd_c2⟩ :=
    disjoint_pair_deg3 G h R hR5 hRmin hReq hVeq v1 v3 v2 hv13 hv12 hv23.symm hRc_132 hv1L hv3L
      hP1c hP2c c1 c2 hc12 hP3 hd13 hd12 hd23.symm
  have ha1P1 : a1 ∈ R.filter (G.Adj v1) := hP1 ▸ mem_insert_self a1 {a2}
  have ha2P1 : a2 ∈ R.filter (G.Adj v1) := hP1 ▸ mem_insert_of_mem (mem_singleton_self a2)
  have hb1P2 : b1 ∈ R.filter (G.Adj v2) := hP2 ▸ mem_insert_self b1 {b2}
  have hb2P2 : b2 ∈ R.filter (G.Adj v2) := hP2 ▸ mem_insert_of_mem (mem_singleton_self b2)
  have hc1P3 : c1 ∈ R.filter (G.Adj v3) := hP3 ▸ mem_insert_self c1 {c2}
  have hc2P3 : c2 ∈ R.filter (G.Adj v3) := hP3 ▸ mem_insert_of_mem (mem_singleton_self c2)
  have ha1R : a1 ∈ R := (mem_filter.mp ha1P1).1
  have ha2R : a2 ∈ R := (mem_filter.mp ha2P1).1
  have hb1R : b1 ∈ R := (mem_filter.mp hb1P2).1
  have hb2R : b2 ∈ R := (mem_filter.mp hb2P2).1
  have hc1R : c1 ∈ R := (mem_filter.mp hc1P3).1
  have hc2R : c2 ∈ R := (mem_filter.mp hc2P3).1
  have hforced_a : ∀ a ∈ R.filter (G.Adj v1),
      ∀ c : V → Hue, (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → c x ≠ c y) → c a = c b1 ∨ c a = c b2 := by
    intro a haP1 c hcr
    have ⟨_, h12_img, _⟩ :=
      triangle_list_forced G h.1.1.1 R v1 v2 v3 hRc hP1c.le hP2c.le hP3c.le c hcr
    have hmem : c a ∈ (R.filter (G.Adj v2)).image c := h12_img ▸ mem_image_of_mem c haP1
    rw [hP2] at hmem
    simpa [eq_comm] using hmem
  have ha1_ne_b1 : a1 ≠ b1 := fun e => Finset.disjoint_left.mp hd12 ha1P1 (e ▸ hb1P2)
  have ha1_ne_b2 : a1 ≠ b2 := fun e => Finset.disjoint_left.mp hd12 ha1P1 (e ▸ hb2P2)
  have ha2_ne_b1 : a2 ≠ b1 := fun e => Finset.disjoint_left.mp hd12 ha2P1 (e ▸ hb1P2)
  have ha2_ne_b2 : a2 ≠ b2 := fun e => Finset.disjoint_left.mp hd12 ha2P1 (e ▸ hb2P2)
  obtain ⟨R1, hR1sub, hR1_5, hR1_26, ha1R1, hb1R1, _, hdeg4_1, hdb1_1⟩ :=
    plus_two_edges_set G h R hRc2 a1 b1 b2 ha1R hb1R hb2R ha1_ne_b1 ha1_ne_b2 hb12
      (hforced_a a1 ha1P1)
  obtain ⟨R2, hR2sub, hR2_5, hR2_26, ha2R2, hb1R2, _, hdeg4_2, hdb1_2⟩ :=
    plus_two_edges_set G h R hRc2 a2 b1 b2 ha2R hb1R hb2R ha2_ne_b1 ha2_ne_b2 hb12
      (hforced_a a2 ha2P1)
  have hnot_low3 : ∀ (R' : Finset V) (a : V), R' ⊆ R →
      (∀ w ∈ R', w ≠ a → w ≠ b1 → w ≠ b2 → 4 ≤ ∑ z ∈ R', arc G w z) →
      ∀ w : V, w ≠ a → w ≠ b1 → w ≠ b2 → ∑ z ∈ R, arc G w z = 3 → w ∉ R' := by
    intro R' a hsub hdeg4 w hwa hwb1 hwb2 hd3 hwR'
    have h4 := hdeg4 w hwR' hwa hwb1 hwb2
    have hle := sum_le_sum_of_subset (f := fun z => arc G w z) hsub
    omega
  have ha2_not1 : a2 ∉ R1 := hnot_low3 R1 a1 hR1sub hdeg4_1 a2 ha12.symm ha2_ne_b1 ha2_ne_b2 hd_a2
  have ha1_not2 : a1 ∉ R2 := hnot_low3 R2 a2 hR2sub hdeg4_2 a1 ha12 ha1_ne_b1 ha1_ne_b2 hd_a1
  have hc1_ne : c1 ≠ a1 ∧ c1 ≠ a2 ∧ c1 ≠ b1 ∧ c1 ≠ b2 :=
    ⟨fun e => Finset.disjoint_right.mp hd13 hc1P3 (e ▸ ha1P1),
     fun e => Finset.disjoint_right.mp hd13 hc1P3 (e ▸ ha2P1),
     fun e => Finset.disjoint_right.mp hd23 hc1P3 (e ▸ hb1P2),
     fun e => Finset.disjoint_right.mp hd23 hc1P3 (e ▸ hb2P2)⟩
  have hc2_ne : c2 ≠ a1 ∧ c2 ≠ a2 ∧ c2 ≠ b1 ∧ c2 ≠ b2 :=
    ⟨fun e => Finset.disjoint_right.mp hd13 hc2P3 (e ▸ ha1P1),
     fun e => Finset.disjoint_right.mp hd13 hc2P3 (e ▸ ha2P1),
     fun e => Finset.disjoint_right.mp hd23 hc2P3 (e ▸ hb1P2),
     fun e => Finset.disjoint_right.mp hd23 hc2P3 (e ▸ hb2P2)⟩
  have hc1_not1 : c1 ∉ R1 := hnot_low3 R1 a1 hR1sub hdeg4_1 c1 hc1_ne.1 hc1_ne.2.2.1 hc1_ne.2.2.2 hd_c1
  have hc2_not1 : c2 ∉ R1 := hnot_low3 R1 a1 hR1sub hdeg4_1 c2 hc2_ne.1 hc2_ne.2.2.1 hc2_ne.2.2.2 hd_c2
  have hc1_not2 : c1 ∉ R2 := hnot_low3 R2 a2 hR2sub hdeg4_2 c1 hc1_ne.2.1 hc1_ne.2.2.1 hc1_ne.2.2.2 hd_c1
  have hc2_not2 : c2 ∉ R2 := hnot_low3 R2 a2 hR2sub hdeg4_2 c2 hc2_ne.2.1 hc2_ne.2.2.1 hc2_ne.2.2.2 hd_c2
  let Nb1 := insert b1 (R.filter (G.Adj b1))
  have hNb1_c : Nb1.card = 4 := by
    dsimp only [Nb1]
    rw [card_insert_of_notMem (by simp), ← sum_arc_eq_card_filter G R b1, hd_b1]
  have hNb1_sub : ∀ R' : Finset V, R' ⊆ R → b1 ∈ R' → 3 ≤ ∑ z ∈ R', arc G b1 z → Nb1 ⊆ R' := by
    intro R' hsub hb1_in h3 z hz
    rcases mem_insert.mp hz with rfl | hzF
    · exact hb1_in
    obtain ⟨hzR, hb1z⟩ := mem_filter.mp hzF
    by_contra hz_not
    have hsub_er : R' ⊆ R.erase z := fun u hu =>
      mem_erase.mpr ⟨fun e => hz_not (e ▸ hu), hsub hu⟩
    have hle := sum_le_sum_of_subset (f := fun u => arc G b1 u) hsub_er
    have hadd := sum_erase_add R (fun u => arc G b1 u) hzR
    have ha1 : arc G b1 z = 1 := by simp [arc, hb1z]
    omega
  have hNb1_inter : Nb1 ⊆ R1 ∩ R2 :=
    subset_inter (hNb1_sub R1 hR1sub hb1R1 hdb1_1) (hNb1_sub R2 hR2sub hb1R2 hdb1_2)
  have hinter_ge4 : 4 ≤ (R1 ∩ R2).card := hNb1_c ▸ card_le_card hNb1_inter
  have hunion_sub : R1 ∪ R2 ⊆ (R.erase c1).erase c2 := by
    intro u hu
    rcases mem_union.mp hu with h1 | h2
    · exact mem_erase.mpr ⟨fun e => hc2_not1 (e ▸ h1),
        mem_erase.mpr ⟨fun e => hc1_not1 (e ▸ h1), hR1sub h1⟩⟩
    · exact mem_erase.mpr ⟨fun e => hc2_not2 (e ▸ h2),
        mem_erase.mpr ⟨fun e => hc1_not2 (e ▸ h2), hR2sub h2⟩⟩
  have hunion_lt : (R1 ∪ R2).card < R.card := by
    have hc := card_le_card hunion_sub
    have hc2_er : c2 ∈ R.erase c1 := mem_erase.mpr ⟨hc12.symm, hc2R⟩
    rw [card_erase_of_mem hc2_er, card_erase_of_mem hc1R] at hc
    omega
  have hunion_5 : 5 ≤ (R1 ∪ R2).card := hR1_5.trans (card_le_card subset_union_left)
  have hunion_c2 : 2 ≤ (R1 ∪ R2)ᶜ.card :=
    hRc2.trans (card_le_card (compl_subset_compl.mpr (union_subset hR1sub hR2sub)))
  have hinter_c2 : 2 ≤ (R1 ∩ R2)ᶜ.card :=
    hunion_c2.trans (card_le_card (compl_subset_compl.mpr (inter_subset_left.trans subset_union_left)))
  have hpot_union : 4 * mass G (R1 ∪ R2) + 26 ≤ 18 * (R1 ∪ R2).card :=
    hRmin (R1 ∪ R2) hunion_5 hunion_c2 hunion_lt
  have hpot_inter : 4 * mass G (R1 ∩ R2) + 24 ≤ 18 * (R1 ∩ R2).card := by
    by_cases hi5 : 5 ≤ (R1 ∩ R2).card
    · have hilt : (R1 ∩ R2).card < R.card :=
        lt_of_le_of_lt (card_le_card (inter_subset_left.trans subset_union_left)) hunion_lt
      have := hRmin (R1 ∩ R2) hi5 hinter_c2 hilt
      omega
    · exact (small_card_bound G (R1 ∩ R2) (by omega) (by omega)).1
  have hcross1 : 1 ≤ ∑ x ∈ R1 \ R2, ∑ y ∈ R2 \ R1, arc G x y := by
    have ha1_sd : a1 ∈ R1 \ R2 := mem_sdiff.mpr ⟨ha1R1, ha1_not2⟩
    have ha2_sd : a2 ∈ R2 \ R1 := mem_sdiff.mpr ⟨ha2R2, ha2_not1⟩
    have h1 : 1 ≤ arc G a1 a2 := by simp [arc, hadj_a12]
    have h2 : arc G a1 a2 ≤ ∑ y ∈ R2 \ R1, arc G a1 y :=
      single_le_sum (f := fun y => arc G a1 y) (fun _ _ => Nat.zero_le _) ha2_sd
    have h3 : (∑ y ∈ R2 \ R1, arc G a1 y) ≤ ∑ x ∈ R1 \ R2, ∑ y ∈ R2 \ R1, arc G x y :=
      single_le_sum (f := fun x => ∑ y ∈ R2 \ R1, arc G x y) (fun _ _ => Nat.zero_le _) ha1_sd
    omega
  have hsubmod := mass_inter_add_mass_union G R1 R2
  have hcard_iu := card_inter_add_card_union R1 R2
  omega

lemma proper_bound_twenty_four {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    (R : Finset V) (hR2 : 2 ≤ R.card) (hRc2 : 2 ≤ Rᶜ.card) :
    4 * mass G R + 24 ≤ 18 * R.card ∧
      (18 * R.card ≤ 4 * mass G R + 24 → R.card = 4 ∧ G.IsClique R) := by
  classical
  have hno5 : ∀ T : Finset V, 5 ≤ T.card → 2 ≤ Tᶜ.card → 4 * mass G T + 26 ≤ 18 * T.card := by
    by_contra! hbad
    obtain ⟨R0, hR05, hR0c2, hR0_lt⟩ := hbad
    obtain ⟨m0, hm0⟩ := mass_even G R0
    let P : Finset (Finset V) :=
      univ.filter fun T => 5 ≤ T.card ∧ 2 ≤ Tᶜ.card ∧ 18 * T.card ≤ 4 * mass G T + 24
    obtain ⟨T, hTP, hTmin0⟩ :=
      P.exists_min_image Finset.card ⟨R0, mem_filter.mpr ⟨mem_univ _, hR05, hR0c2, by omega⟩⟩
    obtain ⟨hT5, hTc2, hT24⟩ := (mem_filter.mp hTP).2
    have hTmin : ∀ T' : Finset V, 5 ≤ T'.card → 2 ≤ T'ᶜ.card → T'.card < T.card →
        4 * mass G T' + 26 ≤ 18 * T'.card := by
      intro T' h1 h2 hlt
      obtain ⟨m', hm'⟩ := mass_even G T'
      by_contra! h3
      exact not_le_of_gt hlt (hTmin0 T' (mem_filter.mpr ⟨mem_univ _, h1, h2, by omega⟩))
    obtain ⟨c, hcr, hno1⟩ := case1_coloring_exists G h T hT5 hTc2 hT24
    obtain ⟨hTc3, hTeq, hVeq, hTc_cl, hTc_low⟩ :=
      activeFold_case1_reduce G h T hT5 hTc2 hT24 c hcr hno1
    obtain ⟨v1, v2, v3, h12, h13, h23, hTc⟩ := card_eq_three.mp hTc3
    have hv1Tc : v1 ∈ Tᶜ := hTc ▸ by simp
    have hv2Tc : v2 ∈ Tᶜ := hTc ▸ by simp
    have hv3Tc : v3 ∈ Tᶜ := hTc ▸ by simp
    have hv1T : v1 ∉ T := mem_compl.mp hv1Tc
    have hv2T : v2 ∉ T := mem_compl.mp hv2Tc
    have hv3T : v3 ∉ T := mem_compl.mp hv3Tc
    have hv12 : G.Adj v1 v2 := hTc_cl (by simpa using hv1T) (by simpa using hv2T) h12
    have hv13 : G.Adj v1 v3 := hTc_cl (by simpa using hv1T) (by simpa using hv3T) h13
    have hv23 : G.Adj v2 v3 := hTc_cl (by simpa using hv2T) (by simpa using hv3T) h23
    have hv1L : v1 ∈ low G := (hTc_low v1 hv1Tc).1
    have hv2L : v2 ∈ low G := (hTc_low v2 hv2Tc).1
    have hv3L : v3 ∈ low G := (hTc_low v3 hv3Tc).1
    have hP1c : (T.filter (G.Adj v1)).card = 2 := by
      rw [← sum_arc_eq_card_filter G T v1]; exact (hTc_low v1 hv1Tc).2
    have hP2c : (T.filter (G.Adj v2)).card = 2 := by
      rw [← sum_arc_eq_card_filter G T v2]; exact (hTc_low v2 hv2Tc).2
    have hP3c : (T.filter (G.Adj v3)).card = 2 := by
      rw [← sum_arc_eq_card_filter G T v3]; exact (hTc_low v3 hv3Tc).2
    have pair_eq_or_disj : ∀ (x y z : V), x ∈ low G → y ∈ low G → G.Adj x y →
        G.Adj x z → G.Adj y z → x ∉ T → y ∉ T → z ∉ T →
        T.filter (G.Adj x) = T.filter (G.Adj y) ∨
          Disjoint (T.filter (G.Adj x)) (T.filter (G.Adj y)) := by
      intro x y z hxL hyL hxy hxz hyz hxT hyT hzT
      by_cases hd : Disjoint (T.filter (G.Adj x)) (T.filter (G.Adj y))
      · exact .inr hd
      · refine .inl ?_
        obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.mp hd
        obtain ⟨huT, hxu⟩ := mem_filter.mp hu1
        have hyu : G.Adj y u := (mem_filter.mp hu2).2
        have hsub : ({z, u} : Finset V) ⊆ Away G x y ∩ Away G y x := by
          intro w hw
          rcases mem_insert.mp hw with hwz | hw'
          · subst w
            exact mem_inter.mpr
              ⟨mem_erase.mpr ⟨hyz.ne.symm, (G.mem_neighborFinset x z).mpr hxz⟩,
               mem_erase.mpr ⟨hxz.ne.symm, (G.mem_neighborFinset y z).mpr hyz⟩⟩
          · rw [mem_singleton.mp hw']
            exact mem_inter.mpr
              ⟨mem_erase.mpr ⟨fun e => hyT (e ▸ huT), (G.mem_neighborFinset x u).mpr hxu⟩,
               mem_erase.mpr ⟨fun e => hxT (e ▸ huT), (G.mem_neighborFinset y u).mpr hyu⟩⟩
        have hzu_ne : z ≠ u := fun e => hzT (e ▸ huT)
        have hc2 : 2 ≤ (Away G x y ∩ Away G y x).card :=
          (card_pair hzu_ne) ▸ card_le_card hsub
        have haw := shared_neighbors G h (not_denseProper G h) hxL hyL hxy hc2
        ext w
        simp only [mem_filter]
        refine ⟨fun ⟨hwT, hxw⟩ => ⟨hwT, ?_⟩, fun ⟨hwT, hyw⟩ => ⟨hwT, ?_⟩⟩
        · have hwA : w ∈ Away G y x := haw ▸
            mem_erase.mpr ⟨fun e => hyT (e ▸ hwT), (G.mem_neighborFinset x w).mpr hxw⟩
          exact (G.mem_neighborFinset y w).mp (mem_of_mem_erase hwA)
        · have hwA : w ∈ Away G x y := haw.symm ▸
            mem_erase.mpr ⟨fun e => hxT (e ▸ hwT), (G.mem_neighborFinset y w).mpr hyw⟩
          exact (G.mem_neighborFinset x w).mp (mem_of_mem_erase hwA)
    have hnot_all_eq : ¬ (T.filter (G.Adj v1) = T.filter (G.Adj v2) ∧
        T.filter (G.Adj v2) = T.filter (G.Adj v3)) := by
      rintro ⟨he12, he23⟩
      have hb_sub : border G T ⊆ T.filter (G.Adj v1) := by
        intro u hu
        obtain ⟨huT, x, hxT, hxu⟩ := (mem_border G).mp hu
        have hxTc : x ∈ ({v1, v2, v3} : Finset V) := hTc ▸ mem_compl.mpr hxT
        rcases mem_insert.mp hxTc with rfl | hx23
        · exact mem_filter.mpr ⟨huT, hxu⟩
        rcases mem_insert.mp hx23 with rfl | hx3
        · rw [he12]; exact mem_filter.mpr ⟨huT, hxu⟩
        · rw [he12, he23, ← mem_singleton.mp hx3]; exact mem_filter.mpr ⟨huT, hxu⟩
      have hTn : T ≠ univ := fun he => by rw [he, compl_univ, card_empty] at hTc2; omega
      have hc3 := border_ge_three G h T (by omega) hTn
      have hle2 := (card_le_card hb_sub).trans hP1c.le
      omega
    rcases pair_eq_or_disj v2 v3 v1 hv2L hv3L hv23 hv12.symm hv13.symm hv2T hv3T hv1T with e23 | d23
    · rcases pair_eq_or_disj v1 v2 v3 hv1L hv2L hv12 hv13 hv23 hv1T hv2T hv3T with e12 | d12
      · exact hnot_all_eq ⟨e12, e23⟩
      · exact subcase_two_equal G h T hTc2 hTeq v1 v2 v3 hv12 hv13 hv23 hTc hP1c hP2c hP3c e23 d12
    · rcases pair_eq_or_disj v1 v3 v2 hv1L hv3L hv13 hv12 hv23.symm hv1T hv3T hv2T with e13 | d13
      · rcases pair_eq_or_disj v1 v2 v3 hv1L hv2L hv12 hv13 hv23 hv1T hv2T hv3T with e12 | d12
        · exact hnot_all_eq ⟨e12, e12.symm.trans e13⟩
        · have hTc' : Tᶜ = {v2, v1, v3} := by ext z; rw [hTc]; simp [or_left_comm]
          exact subcase_two_equal G h T hTc2 hTeq v2 v1 v3 hv12.symm hv23 hv13 hTc'
            hP2c hP1c hP3c e13 d12.symm
      · rcases pair_eq_or_disj v1 v2 v3 hv1L hv2L hv12 hv13 hv23 hv1T hv2T hv3T with e12 | d12
        · have hTc' : Tᶜ = {v3, v1, v2} := by
            ext z; rw [hTc]; simp only [mem_insert, mem_singleton]; tauto
          exact subcase_two_equal G h T hTc2 hTeq v3 v1 v2 hv13.symm hv23.symm hv12 hTc'
            hP3c hP1c hP2c e12 d13.symm
        · exact subcase_all_disjoint G h T hT5 hTc2 hTmin hTeq hVeq v1 v2 v3 hv12 hv13 hv23 hTc
            hv1L hv2L hv3L hP1c hP2c hP3c d12 d13 d23
  by_cases hR5 : 5 ≤ R.card
  · have h26 := hno5 R hR5 hRc2
    exact ⟨by omega, fun hle => by omega⟩
  · exact small_card_bound G R hR2 (by omega)

end BK5

namespace BK5

private lemma clique4_mass {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hSc : S.card = 4) (hScl : G.IsClique S) : mass G S = 12 := by
  have hmb := mass_bound G S
  rw [hSc] at hmb
  have hge : 12 ≤ mass G S := by
    have hrow : ∀ u ∈ S, 3 ≤ ∑ v ∈ S, arc G u v := by
      intro u hu
      have hsub : S.erase u ⊆ S.filter (G.Adj u) := fun v hv =>
        mem_filter.mpr ⟨mem_of_mem_erase hv, hScl hu (mem_of_mem_erase hv) (mem_erase.mp hv).1.symm⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem hu, hSc, ← sum_arc_eq_card_filter G S u] at hc
      exact hc
    unfold mass
    calc 12 = ∑ _u ∈ S, 3 := by rw [sum_const, hSc]; rfl
      _ ≤ ∑ u ∈ S, ∑ v ∈ S, arc G u v := sum_le_sum hrow
  omega

private lemma cloneGraph_edges_lt_of_deg_gt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {x v : V} (hx : x ∈ low G) (hdeg : 5 ≤ G.degree v) (hxv : G.Adj x v) :
    (cloneGraph G x v).edgeSet.ncard < G.edgeSet.ncard := by
  let K := cloneGraph G x v
  have hmG : mass G univ = 2 * G.edgeSet.ncard := arc_sum G
  have hmK : mass K univ = 2 * K.edgeSet.ncard := arc_sum K
  have hd : Disjoint (univ.erase v) ({v} : Finset V) := by simp
  have hun : univ.erase v ∪ {v} = (univ : Finset V) := by
    ext z; by_cases hz : z = v <;> simp [hz]
  have huG := mass_union G (univ.erase v) {v} hd
  have huK := mass_union K (univ.erase v) {v} hd
  rw [hun] at huG huK
  have hsub : mass K (univ.erase v) = mass G (univ.erase v) := by
    unfold mass
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have hav := (mem_erase.mp ha).1
    have hbv := (mem_erase.mp hb).1
    simp only [arc, K, cloneGraph_adj_of_ne G hxv hav hbv]
    by_cases h' : G.Adj a b <;> simp [h']
  have hm1G : mass G ({v} : Finset V) = 0 := by simp [mass, arc]
  have hm1K : mass K ({v} : Finset V) = 0 := by simp [mass, arc]
  have hcG : 5 ≤ ∑ a ∈ univ.erase v, ∑ b ∈ ({v} : Finset V), arc G a b := by
    simp only [sum_singleton]
    have h1 : ∑ a ∈ univ.erase v, arc G a v = ∑ a ∈ univ.erase v, arc G v a :=
      sum_congr rfl fun a _ => arc_symm G a v
    have h0 : arc G v v = 0 := by simp [arc]
    rw [h1, ← add_zero (∑ a ∈ univ.erase v, _), ← h0, sum_erase_add _ _ (mem_univ v),
      arc_row_eq_degree G v]
    exact hdeg
  have hcK : ∑ a ∈ univ.erase v, ∑ b ∈ ({v} : Finset V), arc K a b = 4 := by
    simp only [sum_singleton]
    have hx_mem : x ∈ univ.erase v := mem_erase.mpr ⟨hxv.ne, mem_univ x⟩
    rw [← sum_erase_add _ _ hx_mem]
    have hxvK : arc K x v = 1 := by simp [arc, K, cloneGraph_adj_xy G hxv]
    have hrest : ∑ a ∈ (univ.erase v).erase x, arc K a v =
        ∑ a ∈ (univ.erase x).erase v, arc G x a := by
      have her : (univ.erase v).erase x = (univ.erase x).erase v := by ext z; simp [and_comm]
      rw [her]
      refine sum_congr rfl fun a ha => ?_
      have hav : a ≠ v := (mem_erase.mp ha).1
      have hax : a ≠ x := (mem_erase.mp (mem_erase.mp ha).2).1
      rw [arc_symm K a v]
      have hadj : K.Adj v a ↔ G.Adj x a := by
        rw [cloneGraph_adj_y G hxv hav]; simp [hax]
      simp only [arc, hadj]
      by_cases h' : G.Adj x a <;> simp [h']
    have hv_mem : v ∈ univ.erase x := mem_erase.mpr ⟨hxv.ne.symm, mem_univ v⟩
    have hxvG : arc G x v = 1 := by simp [arc, hxv]
    have h0 : arc G x x = 0 := by simp [arc]
    have hsumx : (∑ a ∈ (univ.erase x).erase v, arc G x a) + 1 = 4 := by
      rw [← hxvG, sum_erase_add _ _ hv_mem, ← add_zero (∑ a ∈ univ.erase x, _), ← h0,
        sum_erase_add _ _ (mem_univ x), arc_row_eq_degree G x, low_degree G hx]
    omega
  change K.edgeSet.ncard < G.edgeSet.ncard
  omega

private lemma big_neighbors_core {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    {x y a b v : V} (hx : x ∈ low G) (hy : y ∈ low G) (hxy : G.Adj x y)
    (haw : Away G x y = Away G y x)
    (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v)
    (hset : Away G x y = {a, b, v})
    (hv_not_low : v ∉ low G)
    (hcond : ¬ G.Adj a b ∨ G.Adj v a ∨ G.Adj v b) :
    6 ≤ G.degree v := by
  classical
  have hd4 : 4 ≤ G.degree v := minDegree G h.1.1 v
  have hd_ne4 : G.degree v ≠ 4 := fun e => hv_not_low (mem_filter.mpr ⟨mem_univ v, e⟩)
  by_contra! hlt6
  have hdv5 : G.degree v = 5 := by omega
  have haA : a ∈ Away G x y := hset ▸ by simp
  have hbA : b ∈ Away G x y := hset ▸ by simp
  have hvA : v ∈ Away G x y := hset ▸ by simp
  have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp (mem_of_mem_erase haA)
  have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (mem_of_mem_erase hbA)
  have hxv : G.Adj x v := (G.mem_neighborFinset x v).mp (mem_of_mem_erase hvA)
  have hya : G.Adj y a := (G.mem_neighborFinset y a).mp (mem_of_mem_erase (haw ▸ haA))
  have hyb : G.Adj y b := (G.mem_neighborFinset y b).mp (mem_of_mem_erase (haw ▸ hbA))
  have hyv : G.Adj y v := (G.mem_neighborFinset y v).mp (mem_of_mem_erase (haw ▸ hvA))
  let K := cloneGraph G x v
  have hKlt : K.edgeSet.ncard < G.edgeSet.ncard :=
    cloneGraph_edges_lt_of_deg_gt G hx (by omega) hxv
  have hrank : rank K < rank G :=
    Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (.inl hKlt)⟩)
  have hKnc : ¬ K.Colorable 4 := by
    rintro ⟨f⟩
    have hKxy : K.Adj x y := (cloneGraph_adj_of_ne G hxv hxv.ne hyv.ne).mpr hxy
    have hKxv : K.Adj x v := cloneGraph_adj_xy G hxv
    have hKvy : K.Adj v y := (cloneGraph_adj_y G hxv hyv.ne).mpr (.inr hxy)
    have hfxy : f x ≠ f y := f.valid hKxy
    have hfxv : f x ≠ f v := f.valid hKxv
    have hfvy : f v ≠ f y := f.valid hKvy
    let Tri : Finset Hue := {f x, f y, f v}
    have hTri3 : Tri.card = 3 := by
      dsimp only [Tri]
      rw [card_insert_of_notMem (by simp [hfxy, hfxv]), card_pair hfvy.symm]
    have hab_not_Tri : ∀ z : V, (z = a ∨ z = b) → f z ∉ Tri := by
      intro z hz
      have hzx : G.Adj x z ∧ G.Adj y z ∧ z ≠ v := by
        rcases hz with rfl | rfl
        · exact ⟨hxa, hya, hav⟩
        · exact ⟨hxb, hyb, hbv⟩
      have h1 : f x ≠ f z := f.valid ((cloneGraph_adj_of_ne G hxv hxv.ne hzx.2.2).mpr hzx.1)
      have h2 : f y ≠ f z := f.valid ((cloneGraph_adj_of_ne G hxv hyv.ne hzx.2.2).mpr hzx.2.1)
      have h3 : f v ≠ f z := f.valid ((cloneGraph_adj_y G hxv hzx.2.2).mpr (.inr hzx.1))
      simp [Tri, h1.symm, h2.symm, h3.symm]
    let Nout := G.neighborFinset v \ {x, y}
    have hxy_sub_Nv : ({x, y} : Finset V) ⊆ G.neighborFinset v := by
      intro u hu
      rcases mem_insert.mp hu with hux | hu'
      · exact hux ▸ (G.mem_neighborFinset v x).mpr hxv.symm
      · exact (mem_singleton.mp hu') ▸ (G.mem_neighborFinset v y).mpr hyv.symm
    have hNout_c : Nout.card = 3 := by
      have hsd := card_sdiff_add_card_eq_card hxy_sub_Nv
      rw [card_pair hxy.ne, card_neighborFinset_eq_degree, hdv5] at hsd
      dsimp only [Nout]; omega
    have hkv_ex : ∃ kv : Hue, kv ∉ Nout.image f := by
      have hle : (Nout.image f).card ≤ 3 := card_image_le.trans hNout_c.le
      have hsd := card_sdiff_add_card_eq_card (subset_univ (Nout.image f))
      have hu4 : (univ : Finset Hue).card = 4 := by simp
      obtain ⟨kv, hkv⟩ := card_pos.mp (by omega : 0 < ((univ : Finset Hue) \ Nout.image f).card)
      exact ⟨kv, (mem_sdiff.mp hkv).2⟩
    obtain ⟨kv, hkv⟩ := hkv_ex
    have hTri_er : 2 ≤ (Tri.erase kv).card := by
      have := pred_card_le_card_erase (s := Tri) (a := kv); omega
    obtain ⟨P2, hP2sub, hP2c⟩ := exists_subset_card_eq hTri_er
    obtain ⟨kx, ky, hkxy, rfl⟩ := card_eq_two.mp hP2c
    have hkx_er := hP2sub (mem_insert_self kx {ky})
    have hky_er := hP2sub (mem_insert_of_mem (mem_singleton_self ky))
    have hkx_kv : kx ≠ kv := (mem_erase.mp hkx_er).1
    have hky_kv : ky ≠ kv := (mem_erase.mp hky_er).1
    have hkx_Tri : kx ∈ Tri := mem_of_mem_erase hkx_er
    have hky_Tri : ky ∈ Tri := mem_of_mem_erase hky_er
    let g : V → Hue := fun u =>
      if u = v then kv else if u = x then kx else if u = y then ky else f u
    have hgv : g v = kv := by simp [g]
    have hgx : g x = kx := by simp [g, hxv.ne]
    have hgy : g y = ky := by simp [g, hyv.ne, hxy.ne.symm]
    have hg_other : ∀ u : V, u ≠ v → u ≠ x → u ≠ y → g u = f u := fun u h1 h2 h3 => by
      simp [g, h1, h2, h3]
    have hNx_other : ∀ u : V, (G.Adj x u ∨ G.Adj y u) → u ≠ v → u ≠ x → u ≠ y → u = a ∨ u = b := by
      intro u hadj huv hux huy
      have huA : u ∈ Away G x y := by
        rcases hadj with h1 | h2
        · exact mem_erase.mpr ⟨huy, (G.mem_neighborFinset x u).mpr h1⟩
        · rw [haw]; exact mem_erase.mpr ⟨hux, (G.mem_neighborFinset y u).mpr h2⟩
      rw [hset] at huA
      simpa [huv] using huA
    apply h.1.1.1
    refine ⟨SimpleGraph.Coloring.mk g ?_⟩
    intro u w huw
    by_cases huv : u = v
    · subst u; rw [hgv]
      by_cases hwv : w = v
      · exact (huw.ne hwv.symm).elim
      by_cases hwx : w = x
      · subst w; rw [hgx]; exact hkx_kv.symm
      by_cases hwy : w = y
      · subst w; rw [hgy]; exact hky_kv.symm
      rw [hg_other w hwv hwx hwy]
      exact fun e => hkv (e ▸ mem_image_of_mem f
        (mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr huw, by simp [hwx, hwy]⟩))
    by_cases hwv : w = v
    · subst w; rw [hgv]
      by_cases hux : u = x
      · subst u; rw [hgx]; exact hkx_kv
      by_cases huy : u = y
      · subst u; rw [hgy]; exact hky_kv
      rw [hg_other u huv hux huy]
      exact fun e => hkv (e.symm ▸ mem_image_of_mem f
        (mem_sdiff.mpr ⟨(G.mem_neighborFinset v u).mpr huw.symm, by simp [hux, huy]⟩))
    by_cases hux : u = x
    · subst u; rw [hgx]
      by_cases hwx : w = x
      · exact (huw.ne hwx.symm).elim
      by_cases hwy : w = y
      · subst w; rw [hgy]; exact hkxy
      rw [hg_other w hwv hwx hwy]
      exact fun e => hab_not_Tri w (hNx_other w (.inl huw) hwv hwx hwy) (e ▸ hkx_Tri)
    by_cases hwx : w = x
    · subst w; rw [hgx]
      by_cases huy : u = y
      · subst u; rw [hgy]; exact hkxy.symm
      rw [hg_other u huv hux huy]
      exact fun e => hab_not_Tri u (hNx_other u (.inl huw.symm) huv hux huy) (e.symm ▸ hkx_Tri)
    by_cases huy : u = y
    · subst u; rw [hgy]
      by_cases hwy : w = y
      · exact (huw.ne hwy.symm).elim
      rw [hg_other w hwv hwx hwy]
      exact fun e => hab_not_Tri w (hNx_other w (.inr huw) hwv hwx hwy) (e ▸ hky_Tri)
    by_cases hwy : w = y
    · subst w; rw [hgy, hg_other u huv hux huy]
      exact fun e => hab_not_Tri u (hNx_other u (.inr huw.symm) huv hux huy) (e.symm ▸ hky_Tri)
    rw [hg_other u huv hux huy, hg_other w hwv hwx hwy]
    exact f.valid ((cloneGraph_adj_of_ne G hxv huv hwv).mpr huw)
  obtain ⟨H, hHcrit⟩ := critical_subgraph K hKnc
  let W := H.verts.toFinset
  have hWcard : W.card = Fintype.card H.verts := Set.toFinset_card _
  have hvW : v ∈ W := by
    by_contra hnv
    obtain ⟨d, hd⟩ := outside G h.1.1 (singleton_nonempty v)
    apply hHcrit.1
    refine ⟨SimpleGraph.Coloring.mk (fun w => d w.val) ?_⟩
    intro w1 w2 hw12
    have hw1 : w1.val ≠ v := fun e => hnv (e ▸ Set.mem_toFinset.mpr w1.property)
    have hw2 : w2.val ≠ v := fun e => hnv (e ▸ Set.mem_toFinset.mpr w2.property)
    exact hd w1.val (by simp [hw1]) w2.val (by simp [hw2])
      ((cloneGraph_adj_of_ne G hxv hw1 hw2).mp (H.adj_sub hw12))
  have hHpot10 : 18 * W.card ≤ 8 * H.coe.edgeSet.ncard + 10 := by
    rw [hWcard]
    by_cases hWu : W = univ
    · have hWu_card : Fintype.card H.verts = Fintype.card V := by
        rw [← hWcard, hWu, card_univ]
      have hHmass' : 2 * H.coe.edgeSet.ncard ≤ mass K univ := by
        rw [← hWu]; exact subgraph_mass_le K H
      have hmK : mass K univ = 2 * K.edgeSet.ncard := arc_sum K
      have hrankH : rank H.coe < rank G :=
        Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨hWu_card, Prod.Lex.toLex_lt_toLex.mpr (.inl (by omega))⟩)
      rcases smaller G h H.coe hrankH hHcrit with hle | ⟨_, hore⟩ <;> omega
    · have hHc_lt : Fintype.card H.verts < Fintype.card V := by
        rw [← hWcard, ← card_univ]
        exact card_lt_card (ssubset_univ_iff.mpr hWu)
      exact smaller_order G h H.coe hHc_lt hHcrit
  let W0 := W.erase v
  let Nv : Finset V := {x, y, a, b}
  have hNv_c : Nv.card = 4 := by
    have h1 : x ∉ ({y, a, b} : Finset V) := by simp [hxy.ne, hxa.ne, hxb.ne]
    have h2 : y ∉ ({a, b} : Finset V) := by simp [hya.ne, hyb.ne]
    dsimp only [Nv]
    rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_pair hab]
  have hNx_eq : G.neighborFinset x = {y, a, b, v} := by
    have h1 : Away G x y = {a, b, v} := hset
    ext u
    by_cases huy : u = y
    · subst u; simp [hxy]
    · have hiff : u ∈ Away G x y ↔ u ∈ ({a, b, v} : Finset V) := by rw [h1]
      simpa [Away, huy] using hiff
  have hK_v : ∀ u : V, u ≠ v → (K.Adj v u ↔ u ∈ Nv) := by
    intro u huv
    rw [cloneGraph_adj_y G hxv huv, ← G.mem_neighborFinset x u, hNx_eq]
    simp only [Nv, mem_insert, mem_singleton, huv, or_false]
  have hNv_sub : Nv ⊆ W0 := by
    have hvH : v ∈ H.verts := Set.mem_toFinset.mp hvW
    have hdH := minDegree H.coe hHcrit ⟨v, hvH⟩
    rw [← arc_row_eq_degree H.coe ⟨v, hvH⟩] at hdH
    have hsub_map : (univ : Finset H.verts).map (Function.Embedding.subtype _) ⊆ W := by
      intro u hu
      obtain ⟨w, _, rfl⟩ := mem_map.mp hu
      exact Set.mem_toFinset.mpr w.property
    have hle1 : ∑ w : H.verts, arc H.coe ⟨v, hvH⟩ w ≤ (W0 ∩ Nv).card := by
      calc ∑ w : H.verts, arc H.coe ⟨v, hvH⟩ w
          ≤ ∑ w : H.verts, arc K v w.val := sum_le_sum fun w _ => by
            unfold arc
            split_ifs with h1 h2
            · rfl
            · exact (h2 (H.adj_sub h1)).elim
            · exact Nat.zero_le 1
            · rfl
        _ = ∑ u ∈ (univ : Finset H.verts).map (Function.Embedding.subtype _), arc K v u := by
            rw [sum_map]; rfl
        _ ≤ ∑ u ∈ W, arc K v u := sum_le_sum_of_subset hsub_map
        _ = (W.filter (K.Adj v)).card := sum_arc_eq_card_filter K W v
        _ ≤ (W0 ∩ Nv).card := card_le_card fun u hu => by
            obtain ⟨huW, hadjK⟩ := mem_filter.mp hu
            have huv : u ≠ v := hadjK.ne.symm
            exact mem_inter.mpr ⟨mem_erase.mpr ⟨huv, huW⟩, (hK_v u huv).mp hadjK⟩
    have hc4 : 4 ≤ (W0 ∩ Nv).card := hdH.trans hle1
    have heq : W0 ∩ Nv = Nv := eq_of_subset_of_card_le inter_subset_right (by omega)
    rw [← heq]; exact inter_subset_left
  have hHmass : 2 * H.coe.edgeSet.ncard ≤ mass K W := subgraph_mass_le K H
  have hW_un : W0 ∪ {v} = W := by ext z; by_cases hz : z = v <;> simp [W0, hz, hvW]
  have hKW : mass K W ≤ mass G W0 + 8 := by
    have hmu := mass_union K W0 {v} (by simp [W0])
    rw [hW_un] at hmu
    have hm0 : mass K W0 = mass G W0 := by
      unfold mass
      refine sum_congr rfl fun u1 hu1 => sum_congr rfl fun u2 hu2 => ?_
      simp only [arc, K, cloneGraph_adj_of_ne G hxv (mem_erase.mp hu1).1 (mem_erase.mp hu2).1]
      by_cases h' : G.Adj u1 u2 <;> simp [h']
    have hm1 : mass K ({v} : Finset V) = 0 := by simp [mass, arc]
    have hcr : ∑ u ∈ W0, ∑ z ∈ ({v} : Finset V), arc K u z ≤ 4 := by
      simp only [sum_singleton]
      have h1 : ∑ u ∈ W0, arc K u v = (W0.filter (K.Adj v)).card := by
        calc ∑ u ∈ W0, arc K u v = ∑ u ∈ W0, arc K v u :=
              sum_congr rfl fun u _ => arc_symm K u v
          _ = (W0.filter (K.Adj v)).card := sum_arc_eq_card_filter K W0 v
      have h2 : W0.filter (K.Adj v) ⊆ Nv := fun u hu =>
        (hK_v u (mem_erase.mp (mem_filter.mp hu).1).1).mp (mem_filter.mp hu).2
      have h3 := (card_le_card h2).trans hNv_c.le
      omega
    omega
  have hW0_c : W0.card + 1 = W.card := by
    dsimp only [W0]; rw [card_erase_of_mem hvW]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨v, hvW⟩)
  have hW0_24 : 18 * W0.card ≤ 4 * mass G W0 + 24 := by omega
  have hW0_ne_er : W0 ≠ univ.erase v := by
    intro heq
    have heb := erase_univ_bound G h v
    rw [← heq, hdv5] at heb
    omega
  have hW0c2 : 2 ≤ W0ᶜ.card := by
    have hsub_er : W0 ⊆ univ.erase v := erase_subset_erase v (subset_univ W)
    have hnsub : ¬ univ.erase v ⊆ W0 := fun hs => hW0_ne_er (Subset.antisymm hsub_er hs)
    obtain ⟨z0, hz0_er, hz0W0⟩ := not_subset.mp hnsub
    have hz0v : z0 ≠ v := (mem_erase.mp hz0_er).1
    have hsub2 : ({z0, v} : Finset V) ⊆ W0ᶜ := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu'
      · exact mem_compl.mpr hz0W0
      · exact (mem_singleton.mp hu') ▸ mem_compl.mpr (notMem_erase v W)
    exact (card_pair hz0v) ▸ card_le_card hsub2
  have hW0_ge4 : 4 ≤ W0.card := hNv_c ▸ card_le_card hNv_sub
  obtain ⟨_, hW0_cl⟩ := (proper_bound_twenty_four G h W0 (by omega) hW0c2).2 hW0_24
  have hadj_ab : G.Adj a b := hW0_cl (hNv_sub (by simp [Nv])) (hNv_sub (by simp [Nv])) hab
  rcases hcond with hnab | hva | hvb
  · exact hnab hadj_ab
  · let T5 : Finset V := insert v Nv
    have hvNv : v ∉ Nv := by simp [Nv, hxv.ne.symm, hyv.ne.symm, hav.symm, hbv.symm]
    have hT5c : T5.card = 5 := by dsimp only [T5]; rw [card_insert_of_notMem hvNv, hNv_c]
    have hmu := mass_union G Nv {v} (by simp [hvNv])
    have hun5 : Nv ∪ {v} = T5 := by ext z; simp [T5]
    rw [hun5] at hmu
    have hmNv : mass G Nv = 12 :=
      clique4_mass G hNv_c (hW0_cl.subset (coe_subset.mpr hNv_sub))
    have hcr3 : 3 ≤ ∑ u ∈ Nv, ∑ z ∈ ({v} : Finset V), arc G u z := by
      simp only [sum_singleton]
      have hsub3 : ({x, y, a} : Finset V) ⊆ Nv := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> simp [Nv]
      have hle := sum_le_sum_of_subset (f := fun u => arc G u v) hsub3
      rw [sum_insert (by simp [hxy.ne, hxa.ne]), sum_pair hya.ne] at hle
      have h1 : arc G x v = 1 := by simp [arc, hxv]
      have h2 : arc G y v = 1 := by simp [arc, hyv]
      have h3 : arc G a v = 1 := by simp [arc, hva.symm]
      omega
    have hlt18 := no_almost_k5 G h T5 hT5c
    omega
  · let T5 : Finset V := insert v Nv
    have hvNv : v ∉ Nv := by simp [Nv, hxv.ne.symm, hyv.ne.symm, hav.symm, hbv.symm]
    have hT5c : T5.card = 5 := by dsimp only [T5]; rw [card_insert_of_notMem hvNv, hNv_c]
    have hmu := mass_union G Nv {v} (by simp [hvNv])
    have hun5 : Nv ∪ {v} = T5 := by ext z; simp [T5]
    rw [hun5] at hmu
    have hmNv : mass G Nv = 12 :=
      clique4_mass G hNv_c (hW0_cl.subset (coe_subset.mpr hNv_sub))
    have hcr3 : 3 ≤ ∑ u ∈ Nv, ∑ z ∈ ({v} : Finset V), arc G u z := by
      simp only [sum_singleton]
      have hsub3 : ({x, y, b} : Finset V) ⊆ Nv := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> simp [Nv]
      have hle := sum_le_sum_of_subset (f := fun u => arc G u v) hsub3
      rw [sum_insert (by simp [hxy.ne, hxb.ne]), sum_pair hyb.ne] at hle
      have h1 : arc G x v = 1 := by simp [arc, hxv]
      have h2 : arc G y v = 1 := by simp [arc, hyv]
      have h3 : arc G b v = 1 := by simp [arc, hvb.symm]
      omega
    have hlt18 := no_almost_k5 G h T5 hT5c
    omega


private lemma big_neighbors_in_clique {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    {x y v : V} (hx : x ∈ low G) (hy : y ∈ low G) (hxy : G.Adj x y)
    (haw : Away G x y = Away G y x)
    {X : Finset V} (hXc : X.card = 4) (hXcl : G.IsClique X)
    (hxX : x ∈ X) (hyX : y ∈ X) (hvX : v ∈ X) (hvA : v ∈ Away G x y) :
    6 ≤ G.degree v := by
  classical
  have hxv : G.Adj x v := (G.mem_neighborFinset x v).mp (mem_of_mem_erase hvA)
  have hyv : G.Adj y v := (G.mem_neighborFinset y v).mp (mem_of_mem_erase (haw ▸ hvA))
  have hv_not_low : v ∉ low G := by
    intro hvL
    have hsub : ({x, y, v} : Finset V) ⊆ X ∩ low G := by
      intro u hu
      rcases mem_insert.mp hu with h1 | h23
      · exact h1 ▸ mem_inter.mpr ⟨hxX, hx⟩
      rcases mem_insert.mp h23 with h2 | h3
      · exact h2 ▸ mem_inter.mpr ⟨hyX, hy⟩
      · exact (mem_singleton.mp h3) ▸ mem_inter.mpr ⟨hvX, hvL⟩
    have hc3 : ({x, y, v} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy.ne, hxv.ne]), card_pair hyv.ne]
    have hle2 := clique4_low_le_two G h hXc hXcl
    have := card_le_card hsub
    omega
  have hc2 : ((Away G x y).erase v).card = 2 := by
    rw [card_erase_of_mem hvA, away_card G hx hxy]
  obtain ⟨a, b, hab, her⟩ := card_eq_two.mp hc2
  have ha_er : a ∈ (Away G x y).erase v := her ▸ mem_insert_self a {b}
  have hb_er : b ∈ (Away G x y).erase v := her ▸ mem_insert_of_mem (mem_singleton_self b)
  have hav : a ≠ v := (mem_erase.mp ha_er).1
  have hbv : b ≠ v := (mem_erase.mp hb_er).1
  have hset : Away G x y = {a, b, v} := by
    ext u
    by_cases huv : u = v
    · subst u; simp [hvA]
    · have hiff : u ∈ (Away G x y).erase v ↔ u ∈ ({a, b} : Finset V) := by rw [her]
      simpa [huv] using hiff
  have hX_rest : ((X.erase x).erase y).erase v ≠ ∅ := by
    have hy_er : y ∈ X.erase x := mem_erase.mpr ⟨hxy.ne.symm, hyX⟩
    have hv_er : v ∈ (X.erase x).erase y :=
      mem_erase.mpr ⟨hyv.ne.symm, mem_erase.mpr ⟨hxv.ne.symm, hvX⟩⟩
    intro hemp
    have hc0 : (((X.erase x).erase y).erase v).card = 0 := by rw [hemp, card_empty]
    rw [card_erase_of_mem hv_er, card_erase_of_mem hy_er, card_erase_of_mem hxX, hXc] at hc0
    omega
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hX_rest
  obtain ⟨hwv, hwy0⟩ := mem_erase.mp hw
  obtain ⟨hwy, hwx0⟩ := mem_erase.mp hwy0
  obtain ⟨hwx, hwX⟩ := mem_erase.mp hwx0
  have hwA : w ∈ Away G x y :=
    mem_erase.mpr ⟨hwy, (G.mem_neighborFinset x w).mpr (hXcl hxX hwX hwx.symm)⟩
  rw [hset] at hwA
  have hvab : G.Adj v a ∨ G.Adj v b := by
    rcases mem_insert.mp hwA with hwa | hwbv
    · exact .inl (hwa ▸ hXcl hvX hwX hwv.symm)
    rcases mem_insert.mp hwbv with hwb | hwv'
    · exact .inr (hwb ▸ hXcl hvX hwX hwv.symm)
    · exact (hwv (mem_singleton.mp hwv')).elim
  exact big_neighbors_core G h hx hy hxy haw hab hav hbv hset hv_not_low (.inr hvab)

lemma adjacent_low_diff_clique {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    {x y : V} (hx : x ∈ low G) (hy : y ∈ low G) (hxy : G.Adj x y)
    (hne_away : Away G x y ≠ Away G y x)
    (hcl_le : (cluster G y).card ≤ (cluster G x).card) :
    (∃ Q : Finset V, Q.card = 3 ∧ G.IsClique Q ∧ ∀ z ∈ Q, G.Adj x z) ∧
      (cluster G y).card = 1 := by
  classical
  have hex_X4 : ∃ X4 : Finset V, X4.card = 4 ∧ G.IsClique X4 ∧ x ∈ X4 := by
    by_contra! hnoX4
    let K := cloneGraph G x y
    have hrank : rank K < rank G := cloneGraph_rank_lt G hx hy hxy hne_away hcl_le
    have hKedges : K.edgeSet.ncard = G.edgeSet.ncard := cloneGraph_edges_eq G hx hy hxy
    obtain ⟨H, hHcrit⟩ := critical_subgraph K (cloneGraph_uncolorable G h.1.1 hx hy hxy)
    let W := H.verts.toFinset
    have hWcard : W.card = Fintype.card H.verts := Set.toFinset_card _
    have hyW : y ∈ W := by
      by_contra hny
      obtain ⟨d, hd⟩ := outside G h.1.1 (singleton_nonempty y)
      apply hHcrit.1
      refine ⟨SimpleGraph.Coloring.mk (fun w => d w.val) ?_⟩
      intro w1 w2 hw12
      have hw1 : w1.val ≠ y := fun e => hny (e ▸ Set.mem_toFinset.mpr w1.property)
      have hw2 : w2.val ≠ y := fun e => hny (e ▸ Set.mem_toFinset.mpr w2.property)
      exact hd w1.val (by simp [hw1]) w2.val (by simp [hw2])
        ((cloneGraph_adj_of_ne G hxy hw1 hw2).mp (H.adj_sub hw12))
    let W0 := W.erase y
    let Ny : Finset V := insert x (Away G x y)
    have hNy_c : Ny.card = 4 := by
      dsimp only [Ny]
      rw [card_insert_of_notMem (by simp [Away]), away_card G hx hxy]
    have hK_y : ∀ u : V, u ≠ y → (K.Adj y u ↔ u ∈ Ny) := by
      intro u huy
      rw [cloneGraph_adj_y G hxy huy]
      simp [Ny, Away, huy, mem_neighborFinset]
    have hNy_sub : Ny ⊆ W0 := by
      have hyH : y ∈ H.verts := Set.mem_toFinset.mp hyW
      have hdH := minDegree H.coe hHcrit ⟨y, hyH⟩
      rw [← arc_row_eq_degree H.coe ⟨y, hyH⟩] at hdH
      have hsub_map : (univ : Finset H.verts).map (Function.Embedding.subtype _) ⊆ W := by
        intro u hu; obtain ⟨w, _, rfl⟩ := mem_map.mp hu; exact Set.mem_toFinset.mpr w.property
      have hle1 : ∑ w : H.verts, arc H.coe ⟨y, hyH⟩ w ≤ (W0 ∩ Ny).card := by
        calc ∑ w : H.verts, arc H.coe ⟨y, hyH⟩ w
            ≤ ∑ w : H.verts, arc K y w.val := sum_le_sum fun w _ => by
              unfold arc; split_ifs with h1 h2
              · rfl
              · exact (h2 (H.adj_sub h1)).elim
              · exact Nat.zero_le 1
              · rfl
          _ = ∑ u ∈ (univ : Finset H.verts).map (Function.Embedding.subtype _), arc K y u := by
              rw [sum_map]; rfl
          _ ≤ ∑ u ∈ W, arc K y u := sum_le_sum_of_subset hsub_map
          _ = (W.filter (K.Adj y)).card := sum_arc_eq_card_filter K W y
          _ ≤ (W0 ∩ Ny).card := card_le_card fun u hu => by
              obtain ⟨huW, hadjK⟩ := mem_filter.mp hu
              have huy : u ≠ y := hadjK.ne.symm
              exact mem_inter.mpr ⟨mem_erase.mpr ⟨huy, huW⟩, (hK_y u huy).mp hadjK⟩
      have hc4 : 4 ≤ (W0 ∩ Ny).card := hdH.trans hle1
      have heq : W0 ∩ Ny = Ny := eq_of_subset_of_card_le inter_subset_right (by omega)
      rw [← heq]; exact inter_subset_left
    have hHmass : 2 * H.coe.edgeSet.ncard ≤ mass K W := subgraph_mass_le K H
    have hW_un : W0 ∪ {y} = W := by ext z; by_cases hz : z = y <;> simp [W0, hz, hyW]
    have hKW : mass K W ≤ mass G W0 + 8 := by
      have hmu := mass_union K W0 {y} (by simp [W0])
      rw [hW_un] at hmu
      have hm0 : mass K W0 = mass G W0 := by
        unfold mass
        refine sum_congr rfl fun u1 hu1 => sum_congr rfl fun u2 hu2 => ?_
        simp only [arc, K, cloneGraph_adj_of_ne G hxy (mem_erase.mp hu1).1 (mem_erase.mp hu2).1]
        by_cases h' : G.Adj u1 u2 <;> simp [h']
      have hm1 : mass K ({y} : Finset V) = 0 := by simp [mass, arc]
      have hcr : ∑ u ∈ W0, ∑ z ∈ ({y} : Finset V), arc K u z ≤ 4 := by
        simp only [sum_singleton]
        have h1 : ∑ u ∈ W0, arc K u y = (W0.filter (K.Adj y)).card := by
          calc ∑ u ∈ W0, arc K u y = ∑ u ∈ W0, arc K y u :=
                sum_congr rfl fun u _ => arc_symm K u y
            _ = (W0.filter (K.Adj y)).card := sum_arc_eq_card_filter K W0 y
        have h2 : W0.filter (K.Adj y) ⊆ Ny := fun u hu =>
          (hK_y u (mem_erase.mp (mem_filter.mp hu).1).1).mp (mem_filter.mp hu).2
        have h3 := (card_le_card h2).trans hNy_c.le
        omega
      omega
    have hW0_c : W0.card + 1 = W.card := by
      dsimp only [W0]; rw [card_erase_of_mem hyW]
      exact Nat.sub_add_cancel (card_pos.mpr ⟨y, hyW⟩)
    have hHbranch : 18 * W.card ≤ 8 * H.coe.edgeSet.ncard + 4 ∨
        (Ore H.verts H.coe ∧ 18 * W.card = 8 * H.coe.edgeSet.ncard + 10) := by
      rw [hWcard]
      by_cases hWu : W = univ
      · have hWu_card : Fintype.card H.verts = Fintype.card V := by
          rw [← hWcard, hWu, card_univ]
        have hmK : mass K univ = 2 * K.edgeSet.ncard := arc_sum K
        by_cases heq_e : 2 * H.coe.edgeSet.ncard = mass K univ
        · have hHeq : H = ⊤ := subgraph_eq_top_of_mass K H hWu (by omega)
          have hKcrit : Critical K := iso_critical (topCoeIso K) (hHeq ▸ hHcrit)
          rcases smaller G h K hrank hKcrit with hle | ⟨hore, heq10⟩
          · rw [hWu_card, show H.coe.edgeSet.ncard = K.edgeSet.ncard by omega]; exact .inl hle
          · refine .inr ⟨?_, ?_⟩
            · rw [hHeq]; exact iso_ore (topCoeIso K).symm hore
            · rw [hWu_card, show H.coe.edgeSet.ncard = K.edgeSet.ncard by omega]; exact heq10
        · have hHmass' := hHmass; rw [hWu] at hHmass'
          have hrankH : rank H.coe < rank G :=
            Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨hWu_card, Prod.Lex.toLex_lt_toLex.mpr (.inl (by omega))⟩)
          exact smaller G h H.coe hrankH hHcrit
      · have hHc_lt : Fintype.card H.verts < Fintype.card V := by
          rw [← hWcard, ← card_univ]; exact card_lt_card (ssubset_univ_iff.mpr hWu)
        exact smaller G h H.coe (Prod.Lex.toLex_lt_toLex.mpr (.inl hHc_lt)) hHcrit
    have hW0_24 : 18 * W0.card ≤ 4 * mass G W0 + 24 := by
      rcases hHbranch with hle | ⟨_, heq10⟩ <;> omega
    have hW0_ge4 : 4 ≤ W0.card := hNy_c ▸ card_le_card hNy_sub
    have hW0_eq_er : W0 = univ.erase y := by
      by_contra hne_er
      have hsub_er : W0 ⊆ univ.erase y := erase_subset_erase y (subset_univ W)
      have hnsub : ¬ univ.erase y ⊆ W0 := fun hs => hne_er (Subset.antisymm hsub_er hs)
      obtain ⟨z0, hz0_er, hz0W0⟩ := not_subset.mp hnsub
      have hz0y : z0 ≠ y := (mem_erase.mp hz0_er).1
      have hW0c2 : 2 ≤ W0ᶜ.card := by
        have hsub2 : ({z0, y} : Finset V) ⊆ W0ᶜ := by
          intro u hu
          rcases mem_insert.mp hu with huz | huy'
          · exact huz ▸ mem_compl.mpr hz0W0
          · exact (mem_singleton.mp huy') ▸ mem_compl.mpr (notMem_erase y W)
        exact (card_pair hz0y) ▸ card_le_card hsub2
      obtain ⟨hW04, hW0cl⟩ := (proper_bound_twenty_four G h W0 (by omega) hW0c2).2 hW0_24
      exact hnoX4 W0 hW04 hW0cl (hNy_sub (by simp [Ny]))
    have hWu : W = univ := by
      rw [← hW_un, hW0_eq_er]
      ext z; by_cases hz : z = y <;> simp [hz]
    have heb := erase_univ_bound G h y
    rw [low_degree G hy, ← hW0_eq_er] at heb
    obtain ⟨mK, hmK⟩ := mass_even K univ
    rw [hWu] at hHmass hKW
    have hHeq : H = ⊤ := by
      refine subgraph_eq_top_of_mass K H hWu ?_
      rcases hHbranch with hle | ⟨_, heq10⟩ <;> omega
    have hHore : Ore H.verts H.coe := by
      rcases hHbranch with hle | ⟨hore, _⟩
      · omega
      · exact hore
    have hKore : Ore V K := iso_ore (topCoeIso K) (hHeq ▸ hHore)
    have hKy : NoDenseAway K y := by
      intro T hyT hT5
      have hTn : T ≠ univ := fun he => hyT (he ▸ mem_univ y)
      have hmKT : mass K T = mass G T := by
        unfold mass
        refine sum_congr rfl fun u1 hu1 => sum_congr rfl fun u2 hu2 => ?_
        have h1 : u1 ≠ y := fun e => hyT (e ▸ hu1)
        have h2 : u2 ≠ y := fun e => hyT (e ▸ hu2)
        simp only [arc, K, cloneGraph_adj_of_ne G hxy h1 h2]
        by_cases h' : G.Adj u1 u2 <;> simp [h']
      have hp20 := proper_bound_twenty G h T hT5 hTn
      omega
    obtain ⟨S4, hS4c, hS4cl_K, hyS4, hS4deg⟩ := ore_special_clique K hKore y hKy
    have hS4cl : G.IsClique S4 := by
      intro u1 hu1 u2 hu2 hne
      exact (cloneGraph_adj_of_ne G hxy (fun e => hyS4 (e ▸ hu1))
        (fun e => hyS4 (e ▸ hu2))).mp (hS4cl_K hu1 hu2 hne)
    have hS4_deg_bound : ∀ w ∈ S4, G.degree w ≤ 5 ∧ (¬ G.Adj y w → w ∈ low G) := by
      intro w hwS4
      have hwy : w ≠ y := fun e => hyS4 (e ▸ hwS4)
      have hdK := hS4deg w hwS4
      rw [← sum_erase_add univ _ (mem_univ y)] at hdK
      have hdG := (arc_row_eq_degree G w).symm
      rw [← sum_erase_add univ _ (mem_univ y)] at hdG
      have hsame : ∑ z ∈ univ.erase y, arc K w z = ∑ z ∈ univ.erase y, arc G w z := by
        refine sum_congr rfl fun z hz => ?_
        simp only [arc, K, cloneGraph_adj_of_ne G hxy hwy (mem_erase.mp hz).1]
        by_cases h' : G.Adj w z <;> simp [h']
      have ha_le1 : arc G w y ≤ 1 := by unfold arc; split_ifs <;> omega
      have hd4 := minDegree G h.1.1 w
      refine ⟨by omega, fun hnadj => mem_filter.mpr ⟨mem_univ w, ?_⟩⟩
      have ha0 : arc G w y = 0 := by
        have hnyw : ¬ G.Adj w y := fun h' => hnadj h'.symm
        simp [arc, hnyw]
      omega
    have hNy_S4_le2 : (S4.filter (G.Adj y)).card ≤ 2 := by
      by_contra! hge3
      let T5 := insert y S4
      have hT5c : T5.card = 5 := by dsimp only [T5]; rw [card_insert_of_notMem hyS4, hS4c]
      have hmu := mass_union G S4 {y} (by simp [hyS4])
      have hun5 : S4 ∪ {y} = T5 := by ext z; simp [T5]
      rw [hun5] at hmu
      have hmS4 : mass G S4 = 12 := clique4_mass G hS4c hS4cl
      have hcr : 3 ≤ ∑ u ∈ S4, ∑ z ∈ ({y} : Finset V), arc G u z := by
        simp only [sum_singleton]
        have h1 : ∑ u ∈ S4, arc G u y = (S4.filter (G.Adj y)).card := by
          calc ∑ u ∈ S4, arc G u y = ∑ u ∈ S4, arc G y u :=
                sum_congr rfl fun u _ => arc_symm G u y
            _ = (S4.filter (G.Adj y)).card := sum_arc_eq_card_filter G S4 y
        omega
      have hlt18 := no_almost_k5 G h T5 hT5c
      omega
    have hNny_ge2 : 2 ≤ (S4.filter (fun w => ¬ G.Adj y w)).card := by
      have hsp := card_filter_add_card_filter_not (s := S4) (p := G.Adj y)
      omega
    obtain ⟨U2, hU2sub, hU2c⟩ := exists_subset_card_eq hNny_ge2
    obtain ⟨u1, u2, hu12, rfl⟩ := card_eq_two.mp hU2c
    have hu1F := hU2sub (mem_insert_self u1 {u2})
    have hu2F := hU2sub (mem_insert_of_mem (mem_singleton_self u2))
    have hu1S : u1 ∈ S4 := (mem_filter.mp hu1F).1
    have hu2S : u2 ∈ S4 := (mem_filter.mp hu2F).1
    have hu1L : u1 ∈ low G := (hS4_deg_bound u1 hu1S).2 (mem_filter.mp hu1F).2
    have hu2L : u2 ∈ low G := (hS4_deg_bound u2 hu2S).2 (mem_filter.mp hu2F).2
    have hu12_adj : G.Adj u1 u2 := hS4cl hu1S hu2S hu12
    have hu12_cl : u2 ∈ cluster G u1 :=
      clique4_same_cluster G h hS4c hS4cl hu1S hu1L hu2S hu2L
    have haw12 : Away G u1 u2 = Away G u2 u1 :=
      ((sameClosed_iff_away G hu12).mp ((mem_cluster G).mp hu12_cl).2).2
    have hrest_pos : 0 < ((S4.erase u1).erase u2).card := by
      have hu2_er : u2 ∈ S4.erase u1 := mem_erase.mpr ⟨hu12.symm, hu2S⟩
      rw [card_erase_of_mem hu2_er, card_erase_of_mem hu1S, hS4c]
      omega
    obtain ⟨v1, hv1_er⟩ := card_pos.mp hrest_pos
    obtain ⟨hv1u2, hv1_er1⟩ := mem_erase.mp hv1_er
    obtain ⟨hv1u1, hv1S⟩ := mem_erase.mp hv1_er1
    have hv1A : v1 ∈ Away G u1 u2 :=
      mem_erase.mpr ⟨hv1u2, (G.mem_neighborFinset u1 v1).mpr (hS4cl hu1S hv1S hv1u1.symm)⟩
    have hd6 := big_neighbors_in_clique G h hu1L hu2L hu12_adj haw12 hS4c hS4cl hu1S hu2S hv1S hv1A
    have hd5 := (hS4_deg_bound v1 hv1S).1
    omega
  obtain ⟨X4, hX4c, hX4cl, hxX4⟩ := hex_X4
  refine ⟨⟨X4.erase x, ?_, ?_, ?_⟩, ?_⟩
  · rw [card_erase_of_mem hxX4, hX4c]
  · exact hX4cl.subset (coe_subset.mpr (erase_subset x X4))
  · intro z hz
    exact hX4cl hxX4 (mem_of_mem_erase hz) (mem_erase.mp hz).1.symm
  · have hy_cl : y ∈ cluster G y := (mem_cluster G).mpr ⟨hy, rfl⟩
    have hsub_cy : cluster G y ⊆ G.neighborFinset x \ X4 := by
      intro u hu
      obtain ⟨huL, heq_yu⟩ := (mem_cluster G).mp hu
      have hux : u ≠ x := by
        rintro rfl
        exact hne_away ((sameClosed_iff_away G hxy.ne).mp heq_yu.symm).2
      have hxu_adj : G.Adj x u := by
        have hx_in : x ∈ insert u (G.neighborSet u) :=
          heq_yu ▸ Set.mem_insert_of_mem y hxy.symm
        exact ((Set.mem_insert_iff.mp hx_in).resolve_left hux.symm).symm
      have hu_not_X4 : u ∉ X4 := by
        intro huX4
        have hu_cx : u ∈ cluster G x :=
          clique4_same_cluster G h hX4c hX4cl hxX4 hx huX4 huL
        have heq_xy : insert x (G.neighborSet x) = insert y (G.neighborSet y) :=
          ((mem_cluster G).mp hu_cx).2.trans heq_yu.symm
        exact hne_away ((sameClosed_iff_away G hxy.ne).mp heq_xy).2
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset x u).mpr hxu_adj, hu_not_X4⟩
    have hX4er_sub : X4.erase x ⊆ G.neighborFinset x := fun z hz =>
      (G.mem_neighborFinset x z).mpr (hX4cl hxX4 (mem_of_mem_erase hz) (mem_erase.mp hz).1.symm)
    have hNx_sdiff : G.neighborFinset x \ X4 = G.neighborFinset x \ (X4.erase x) := by
      ext z; by_cases hzx : z = x
      · subst z; simp
      · simp [hzx]
    have hcard_sd : (G.neighborFinset x \ X4).card = 1 := by
      rw [hNx_sdiff]
      have hsd := card_sdiff_add_card_eq_card hX4er_sub
      rw [card_erase_of_mem hxX4, hX4c, card_neighborFinset_eq_degree, low_degree G hx] at hsd
      omega
    have hle1 := (card_le_card hsub_cy).trans hcard_sd.le
    have hge1 := card_pos.mpr ⟨y, hy_cl⟩
    omega


private lemma rename_cluster_away {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    {x y : V} (hx : x ∈ low G) (hy : y ∈ low G) (hxy : G.Adj x y)
    (haw : Away G x y = Away G y x) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Away G x y = {a, b, c} ∧
      ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ 6 ≤ G.degree c := by
  classical
  by_cases hex_edge : ∃ b ∈ Away G x y, ∃ c ∈ Away G x y, b ≠ c ∧ G.Adj b c
  · obtain ⟨b, hbA, c, hcA, hbc, hadj_bc⟩ := hex_edge
    have hc_er : c ∈ (Away G x y).erase b := mem_erase.mpr ⟨hbc.symm, hcA⟩
    have hc1 : (((Away G x y).erase b).erase c).card = 1 := by
      rw [card_erase_of_mem hc_er, card_erase_of_mem hbA, away_card G hx hxy]
    obtain ⟨a, ha_eq⟩ := card_eq_one.mp hc1
    have ha_er : a ∈ ((Away G x y).erase b).erase c := ha_eq ▸ mem_singleton_self a
    obtain ⟨hac, ha_erb⟩ := mem_erase.mp ha_er
    obtain ⟨hab, haA⟩ := mem_erase.mp ha_erb
    have hset : Away G x y = {a, b, c} := by
      ext u
      by_cases hub : u = b
      · subst u; simp [hbA]
      by_cases huc : u = c
      · subst u; simp [hcA]
      have hiff : u ∈ ((Away G x y).erase b).erase c ↔ u ∈ ({a} : Finset V) := by rw [ha_eq]
      simpa [hub, huc] using hiff
    have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp (mem_of_mem_erase haA)
    have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (mem_of_mem_erase hbA)
    have hxc : G.Adj x c := (G.mem_neighborFinset x c).mp (mem_of_mem_erase hcA)
    have hya : G.Adj y a := (G.mem_neighborFinset y a).mp (mem_of_mem_erase (haw ▸ haA))
    have hyb : G.Adj y b := (G.mem_neighborFinset y b).mp (mem_of_mem_erase (haw ▸ hbA))
    have hyc : G.Adj y c := (G.mem_neighborFinset y c).mp (mem_of_mem_erase (haw ▸ hcA))
    let X4 : Finset V := {x, y, b, c}
    have hX4c : X4.card = 4 := by
      dsimp only [X4]
      rw [card_insert_of_notMem (by simp [hxy.ne, hxb.ne, hxc.ne]),
        card_insert_of_notMem (by simp [hyb.ne, hyc.ne]), card_pair hbc]
    have hX4cl : G.IsClique X4 := by
      intro u1 hu1 u2 hu2 hne
      have hu1' : u1 ∈ X4 := hu1
      have hu2' : u2 ∈ X4 := hu2
      simp only [X4, mem_insert, mem_singleton] at hu1' hu2'
      rcases hu1' with h1 | h1 | h1 | h1 <;> rcases hu2' with h2 | h2 | h2 | h2
      all_goals subst u1; subst u2
      all_goals first | exact (hne rfl).elim | assumption | exact SimpleGraph.Adj.symm (by assumption)
    have hd6 : 6 ≤ G.degree c :=
      big_neighbors_in_clique G h hx hy hxy haw hX4c hX4cl
        (by simp [X4]) (by simp [X4]) (by simp [X4]) hcA
    have hno_a : ∀ z : V, (z = b ∨ z = c) → ¬ G.Adj a z := by
      intro z hz hadj_az
      let T5 := insert a X4
      have haX4 : a ∉ X4 := by simp [X4, hxa.ne.symm, hya.ne.symm, hab, hac]
      have hT5c : T5.card = 5 := by dsimp only [T5]; rw [card_insert_of_notMem haX4, hX4c]
      have hmu := mass_union G X4 {a} (by simp [haX4])
      have hun5 : X4 ∪ {a} = T5 := by ext w; simp [T5]
      rw [hun5] at hmu
      have hmX4 : mass G X4 = 12 := clique4_mass G hX4c hX4cl
      have hcr3 : 3 ≤ ∑ u ∈ X4, ∑ w ∈ ({a} : Finset V), arc G u w := by
        simp only [sum_singleton]
        have hzX4 : z ∈ X4 ∧ z ≠ x ∧ z ≠ y := by
          rcases hz with rfl | rfl
          · exact ⟨by simp [X4], hxb.ne.symm, hyb.ne.symm⟩
          · exact ⟨by simp [X4], hxc.ne.symm, hyc.ne.symm⟩
        have hsub3 : ({x, y, z} : Finset V) ⊆ X4 := by
          intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · simp [X4]
          · simp [X4]
          · exact hzX4.1
        have hle := sum_le_sum_of_subset (f := fun u => arc G u a) hsub3
        rw [sum_insert (by simp [hxy.ne, hzX4.2.1.symm]), sum_pair hzX4.2.2.symm] at hle
        have h1 : arc G x a = 1 := by simp [arc, hxa]
        have h2 : arc G y a = 1 := by simp [arc, hya]
        have h3 : arc G z a = 1 := by simp [arc, hadj_az.symm]
        omega
      have hlt18 := no_almost_k5 G h T5 hT5c
      omega
    exact ⟨a, b, c, hab, hac, hbc, hset, hno_a b (.inl rfl), hno_a c (.inr rfl), hd6⟩
  · push Not at hex_edge
    obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := card_eq_three.mp (away_card G hx hxy)
    have haA : a ∈ Away G x y := hset ▸ by simp
    have hbA : b ∈ Away G x y := hset ▸ by simp
    have hcA : c ∈ Away G x y := hset ▸ by simp
    have hnab : ¬ G.Adj a b := hex_edge a haA b hbA hab
    have hnac : ¬ G.Adj a c := hex_edge a haA c hcA hac
    have hc_not_low : c ∉ low G := by
      intro hcL
      have hxc : G.Adj x c := (G.mem_neighborFinset x c).mp (mem_of_mem_erase hcA)
      have hyc : G.Adj y c := (G.mem_neighborFinset y c).mp (mem_of_mem_erase (haw ▸ hcA))
      have hy_cx : y ∈ cluster G x :=
        (mem_cluster G).mpr ⟨hy, (sameClosed_iff_away G hxy.ne).mpr ⟨hxy, haw⟩⟩
      have hne_xc : Away G x c ≠ Away G c x := by
        intro haw_xc
        have hc_cx : c ∈ cluster G x :=
          (mem_cluster G).mpr ⟨hcL, (sameClosed_iff_away G hxc.ne).mpr ⟨hxc, haw_xc⟩⟩
        have hsub3 : ({x, y, c} : Finset V) ⊆ cluster G x := by
          intro u hu
          rcases mem_insert.mp hu with h1 | h23
          · exact h1.symm ▸ (mem_cluster G).mpr ⟨hx, rfl⟩
          rcases mem_insert.mp h23 with h2 | h3
          · exact h2.symm ▸ hy_cx
          · exact (mem_singleton.mp h3).symm ▸ hc_cx
        have hc3 : ({x, y, c} : Finset V).card = 3 := by
          rw [card_insert_of_notMem (by simp [hxy.ne, hxc.ne]), card_pair hyc.ne]
        have hle2 := cluster_card_le_two G h hx
        have := card_le_card hsub3
        omega
      have hcx_ge2 : 2 ≤ (cluster G x).card := by
        have hsub2 : ({x, y} : Finset V) ⊆ cluster G x := by
          intro u hu
          rcases mem_insert.mp hu with h1 | h2
          · exact h1.symm ▸ (mem_cluster G).mpr ⟨hx, rfl⟩
          · exact (mem_singleton.mp h2).symm ▸ hy_cx
        exact (card_pair hxy.ne) ▸ card_le_card hsub2
      have hcl_le : (cluster G c).card ≤ (cluster G x).card :=
        (cluster_card_le_two G h hcL).trans hcx_ge2
      obtain ⟨⟨Q, hQc, hQcl, hxQ⟩, _⟩ := adjacent_low_diff_clique G h hx hcL hxc hne_xc hcl_le
      have hQer : 2 ≤ (Q.erase y).card := by
        have := pred_card_le_card_erase (s := Q) (a := y); omega
      obtain ⟨P2, hP2sub, hP2c⟩ := exists_subset_card_eq hQer
      obtain ⟨u1, u2, hu12, rfl⟩ := card_eq_two.mp hP2c
      have hu1_er := hP2sub (mem_insert_self u1 {u2})
      have hu2_er := hP2sub (mem_insert_of_mem (mem_singleton_self u2))
      have hu1A : u1 ∈ Away G x y :=
        mem_erase.mpr ⟨(mem_erase.mp hu1_er).1,
          (G.mem_neighborFinset x u1).mpr (hxQ u1 (mem_of_mem_erase hu1_er))⟩
      have hu2A : u2 ∈ Away G x y :=
        mem_erase.mpr ⟨(mem_erase.mp hu2_er).1,
          (G.mem_neighborFinset x u2).mpr (hxQ u2 (mem_of_mem_erase hu2_er))⟩
      exact hex_edge u1 hu1A u2 hu2A hu12
        (hQcl (mem_of_mem_erase hu1_er) (mem_of_mem_erase hu2_er) hu12)
    exact ⟨a, b, c, hab, hac, hbc, hset, hnab, hnac,
      big_neighbors_core G h hx hy hxy haw hab hac hbc hset hc_not_low (.inl hnab)⟩


private lemma distinctLow_glue_lift {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    {x y a b c : V} (hx : x ∈ low G) (hy : y ∈ low G) (hxy : G.Adj x y)
    (haw : Away G x y = Away G y x)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hset : Away G x y = {a, b, c})
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hdc6 : 6 ≤ G.degree c) :
    let R4 : Finset V := {x, y, a, b}
    let A := contractGraph G R4 {a, b}
    c ∉ R4 ∧ mass G R4 = 10 ∧ Ore (Exterior R4 ⊕ Unit) A ∧
      18 * Fintype.card V = 4 * mass A univ + 64 ∧
      ∀ hcR4 : c ∉ R4, arc A (.inl ⟨c, hcR4⟩) (.inr ()) + 2 = ∑ w ∈ R4, arc G c w := by
  classical
  have haA : a ∈ Away G x y := hset ▸ by simp
  have hbA : b ∈ Away G x y := hset ▸ by simp
  have hcA : c ∈ Away G x y := hset ▸ by simp
  have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp (mem_of_mem_erase haA)
  have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (mem_of_mem_erase hbA)
  have hxc : G.Adj x c := (G.mem_neighborFinset x c).mp (mem_of_mem_erase hcA)
  have hya : G.Adj y a := (G.mem_neighborFinset y a).mp (mem_of_mem_erase (haw ▸ haA))
  have hyb : G.Adj y b := (G.mem_neighborFinset y b).mp (mem_of_mem_erase (haw ▸ hbA))
  have hyc : G.Adj y c := (G.mem_neighborFinset y c).mp (mem_of_mem_erase (haw ▸ hcA))
  let R4 : Finset V := {x, y, a, b}
  let Sab : Finset V := {a, b}
  have hSab_sub : Sab ⊆ R4 := fun u hu => by
    simp only [Sab, R4, mem_insert, mem_singleton] at hu ⊢
    exact .inr (.inr hu)
  have hR4c : R4.card = 4 := by
    dsimp only [R4]
    rw [card_insert_of_notMem (by simp [hxy.ne, hxa.ne, hxb.ne]),
      card_insert_of_notMem (by simp [hya.ne, hyb.ne]), card_pair hab]
  let A := contractGraph G R4 Sab
  have hAnc : ¬ A.Colorable 4 := by
    rintro ⟨f⟩
    let g : V → Hue := fun u => if hu : u ∈ R4 then f (.inr ()) else f (.inl ⟨u, hu⟩)
    have hv : ∀ u ∉ ({x, y} : Finset V), ∀ w ∉ ({x, y} : Finset V), G.Adj u w → g u ≠ g w := by
      intro u hu w hw huw
      have h_ab : ∀ z : V, z ∈ R4 → z ∉ ({x, y} : Finset V) → z ∈ Sab := by
        intro z hzR hzxy
        simp only [R4, Sab, mem_insert, mem_singleton] at hzR hzxy ⊢
        rcases hzR with h1 | h2 | h3
        · exact (hzxy (.inl h1)).elim
        · exact (hzxy (.inr h2)).elim
        · exact h3
      by_cases huR : u ∈ R4 <;> by_cases hwR : w ∈ R4 <;>
        simp only [g, huR, hwR, dite_true, dite_false]
      · exfalso
        have huS := h_ab u huR hu
        have hwS := h_ab w hwR hw
        simp only [Sab, mem_insert, mem_singleton] at huS hwS
        rcases huS with rfl | rfl <;> rcases hwS with rfl | rfl
        · exact huw.ne rfl
        · exact hnab huw
        · exact hnab huw.symm
        · exact huw.ne rfl
      · exact (f.valid (show A.Adj (.inl ⟨w, hwR⟩) (.inr ()) from
          ⟨u, h_ab u huR hu, huw.symm⟩)).symm
      · exact f.valid (show A.Adj (.inl ⟨u, huR⟩) (.inr ()) from
          ⟨w, h_ab w hwR hw, huw⟩)
      · exact f.valid (show A.Adj (.inl ⟨u, huR⟩) (.inl ⟨w, hwR⟩) from huw)
    obtain ⟨_, hinj⟩ := pair_colors G h.1.1 hx hy hxy g hv
    have haR4 : a ∈ R4 := by simp [R4]
    have hbR4 : b ∈ R4 := by simp [R4]
    have hgab : g a = g b := by simp [g, haR4, hbR4]
    exact hab (hinj haA hbA hgab)
  have hsmall : Fintype.card (Exterior R4 ⊕ Unit) < Fintype.card V := by
    rw [Fintype.card_sum, show Fintype.card Unit = 1 from rfl]
    have he : Fintype.card (Exterior R4) = Fintype.card V - R4.card := by
      unfold Exterior
      rw [Fintype.card_subtype_compl (fun u => u ∈ R4), Fintype.card_coe]
    have := R4.card_le_univ
    omega
  obtain ⟨H, hHcrit⟩ := critical_subgraph A hAnc
  let S := H.verts.toFinset
  let WL := S.toLeft.map (Function.Embedding.subtype _)
  let U := WL ∪ R4
  have hHc_lt : Fintype.card H.verts < Fintype.card V :=
    lt_of_le_of_lt (Fintype.card_le_of_injective _ (Subtype.val_injective (p := H.verts))) hsmall
  have hScard : S.card = Fintype.card H.verts := Set.toFinset_card _
  have hRpos : 0 < S.toRight.card := by
    by_contra! hz
    obtain ⟨d, hd_out⟩ := outside G h.1.1 ⟨x, mem_insert_self x _⟩
    have no : ∀ u : Unit, Sum.inr u ∉ S := fun u hu =>
      (Nat.not_lt_of_ge hz) (card_pos.mpr ⟨u, mem_toRight.mpr hu⟩)
    apply hHcrit.1
    refine ⟨SimpleGraph.Coloring.mk (fun v => Sum.elim (fun u => d u.val) (fun _ => 0) v.val) ?_⟩
    intro v1 v2 hv12
    have h1 : v1.val ∈ S := Set.mem_toFinset.mpr v1.property
    have h2 : v2.val ∈ S := Set.mem_toFinset.mpr v2.property
    have hadj : A.Adj v1.val v2.val := H.adj_sub hv12
    rcases hv1 : v1.val with u1 | z1 <;> rcases hv2 : v2.val with u2 | z2
    · rw [hv1, hv2] at hadj
      simpa [hv1, hv2] using hd_out u1.val u1.property u2.val u2.property hadj
    · exact (no z2 (hv2 ▸ h2)).elim
    · exact (no z1 (hv1 ▸ h1)).elim
    · exact (no z1 (hv1 ▸ h1)).elim
  obtain ⟨hdisj, hUcard, hRle, hmlift⟩ := contract_lift G R4 Sab hSab_sub S
  change U.card = R4.card + S.toLeft.card at hUcard
  change mass A S + mass G R4 ≤ mass G U at hmlift
  have hSsplit : S.toLeft.card + S.toRight.card = S.card := card_toLeft_add_card_toRight
  have hHmass : 2 * H.coe.edgeSet.ncard ≤ mass A S := subgraph_mass_le A H
  have hHpot10 : 18 * S.card ≤ 8 * H.coe.edgeSet.ncard + 10 := by
    rw [hScard]; exact smaller_order G h H.coe hHc_lt hHcrit
  have hd_xy_ab : Disjoint ({x, y} : Finset V) ({a, b} : Finset V) := by
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    simp only [mem_insert, mem_singleton] at hu1 hu2
    rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
    · exact hxa.ne rfl
    · exact hxb.ne rfl
    · exact hya.ne rfl
    · exact hyb.ne rfl
  have hR4_un : ({x, y} : Finset V) ∪ {a, b} = R4 := by
    ext u; simp only [R4, mem_union, mem_insert, mem_singleton, or_assoc]
  have hmR4 : mass G R4 = 10 := by
    rw [← hR4_un, mass_union G {x, y} {a, b} hd_xy_ab]
    have h1 : mass G ({x, y} : Finset V) = 2 := by
      unfold mass; rw [sum_pair hxy.ne, sum_pair hxy.ne, sum_pair hxy.ne]
      simp [arc, hxy, hxy.symm]
    have h2 : mass G ({a, b} : Finset V) = 0 := by
      unfold mass; rw [sum_pair hab, sum_pair hab, sum_pair hab]
      have hba : ¬ G.Adj b a := fun h' => hnab h'.symm
      simp [arc, hnab, hba]
    have h3 : ∑ u ∈ ({x, y} : Finset V), ∑ w ∈ ({a, b} : Finset V), arc G u w = 4 := by
      rw [sum_pair hxy.ne, sum_pair hab, sum_pair hab]
      simp [arc, hxa, hxb, hya, hyb]
    omega
  have hcR4 : c ∉ R4 := by simp [R4, hxc.ne.symm, hyc.ne.symm, hac.symm, hbc.symm]
  let cext : Exterior R4 := ⟨c, hcR4⟩
  have hcL : cext ∈ S.toLeft := by
    by_contra hncL
    have hcWL : c ∉ WL := by
      intro hm; obtain ⟨u, huL, hueq⟩ := mem_map.mp hm
      exact hncL ((Subtype.ext hueq : u = cext) ▸ huL)
    have hcU : c ∉ U := fun hm => (mem_union.mp hm).elim hcWL hcR4
    have hU24 : 18 * U.card ≤ 4 * mass G U + 24 := by omega
    have hU_ne_er : U ≠ univ.erase c := by
      intro heq
      have heb := erase_univ_bound G h c
      rw [← heq] at heb
      omega
    have hUc2 : 2 ≤ Uᶜ.card := by
      have hsub_er : U ⊆ univ.erase c := fun u hu =>
        mem_erase.mpr ⟨fun e => hcU (e ▸ hu), mem_univ u⟩
      have hnsub : ¬ univ.erase c ⊆ U := fun hs => hU_ne_er (Subset.antisymm hsub_er hs)
      obtain ⟨z0, hz0_er, hz0U⟩ := not_subset.mp hnsub
      have hz0c : z0 ≠ c := (mem_erase.mp hz0_er).1
      have hsub2 : ({z0, c} : Finset V) ⊆ Uᶜ := by
        intro u hu
        rcases mem_insert.mp hu with huz | huc
        · exact huz ▸ mem_compl.mpr hz0U
        · exact (mem_singleton.mp huc) ▸ mem_compl.mpr hcU
      exact (card_pair hz0c) ▸ card_le_card hsub2
    have ⟨_, hUcl⟩ := (proper_bound_twenty_four G h U (by omega) hUc2).2 hU24
    exact hnab (hUcl (mem_union_right _ (by simp [R4])) (mem_union_right _ (by simp [R4])) hab)
  have htr_eq : S.toRight = {()} := by
    apply eq_of_subset_of_card_le (fun u _ => by simp [Subsingleton.elim u ()])
    rw [card_singleton]; omega
  have hcext_gap : arc A (.inl cext) (.inr ()) + 2 = ∑ w ∈ R4, arc G c w := by
    have hsumR4 : ∑ w ∈ R4, arc G c w = 2 + arc G c b := by
      rw [← hR4_un, sum_union hd_xy_ab, sum_pair hxy.ne, sum_pair hab]
      have hca : ¬ G.Adj c a := fun h' => hnac h'.symm
      have h1 : arc G c x = 1 := by simp [arc, hxc.symm]
      have h2 : arc G c y = 1 := by simp [arc, hyc.symm]
      have h3 : arc G c a = 0 := by simp [arc, hca]
      omega
    have harcA : arc A (.inl cext) (.inr ()) = arc G c b := by
      have hadj : A.Adj (.inl cext) (.inr ()) ↔ G.Adj c b := by
        change (∃ w ∈ Sab, G.Adj c w) ↔ G.Adj c b
        have hca : ¬ G.Adj c a := fun h' => hnac h'.symm
        simp [Sab, hca]
      simp only [arc, hadj]
      by_cases h' : G.Adj c b <;> simp [h']
    omega
  have hlift14 : mass A S + 14 ≤ mass G U := by
    have hL : mass A (S.toLeft.map .inl) = mass G WL := by
      simp only [mass, WL, sum_map, Function.Embedding.inl_apply, Function.Embedding.coe_subtype]
      rfl
    have hR0 : mass A (S.toRight.map .inr) = 0 := by
      rw [htr_eq]; simp [mass, arc, A, contractGraph]
    have hcross_gap : (∑ v ∈ S.toLeft, ∑ u ∈ S.toRight, arc A (.inl v) (.inr u)) + 2 ≤
        ∑ v ∈ WL, ∑ w ∈ R4, arc G v w := by
      rw [htr_eq]
      simp only [sum_singleton]
      dsimp only [WL]
      rw [sum_map]
      have h1 := sum_erase_add S.toLeft (fun v => arc A (.inl v) (.inr ())) hcL
      have h2 := sum_erase_add S.toLeft (fun v : Exterior R4 => ∑ w ∈ R4, arc G v.val w) hcL
      have hrest : ∑ v ∈ S.toLeft.erase cext, arc A (.inl v) (.inr ()) ≤
          ∑ v ∈ S.toLeft.erase cext, ∑ w ∈ R4, arc G v.val w :=
        sum_le_sum fun v _ => by simpa using contract_cross_le G R4 Sab hSab_sub v {()}
      change _ + arc A (.inl cext) (.inr ()) = _ at h1
      change _ + ∑ w ∈ R4, arc G c w = _ at h2
      change (∑ x ∈ S.toLeft, arc A (.inl x) (.inr ())) + 2 ≤
        ∑ x ∈ S.toLeft, ∑ w ∈ R4, arc G x.val w
      omega
    have hms := mass_sum A S
    have hmu := mass_union G WL R4 hdisj
    change mass G U = _ at hmu
    rw [hL, hR0] at hms
    omega
  have hUu : U = univ := by
    by_contra hUn
    have hp14 := proper_bound G h U (card_pos.mp (by omega)) hUn
    omega
  have huniv_mass : mass G univ = 2 * G.edgeSet.ncard := arc_sum G
  have hbadG := h.1.2.2
  rw [hUu, card_univ] at hUcard
  rw [hUu, huniv_mass] at hlift14
  have hSuniv : S = univ := by
    apply eq_of_subset_of_card_le (subset_univ S)
    rw [card_univ, Fintype.card_sum, show Fintype.card Unit = 1 from rfl]
    have he : Fintype.card (Exterior R4) = Fintype.card V - R4.card := by
      unfold Exterior
      rw [Fintype.card_subtype_compl (fun u => u ∈ R4), Fintype.card_coe]
    omega
  have hHore : Ore H.verts H.coe ∧ 18 * S.card = 8 * H.coe.edgeSet.ncard + 10 := by
    rcases smaller G h H.coe (Prod.Lex.toLex_lt_toLex.mpr (.inl hHc_lt)) hHcrit with hle | hore
    · rw [← hScard] at hle; omega
    · rwa [← hScard] at hore
  obtain ⟨mA, hmA⟩ := mass_even A univ
  rw [htr_eq, card_singleton] at hSsplit
  rw [← hSsplit] at hHore
  rw [hSuniv] at hHmass hlift14 hSsplit
  have hHeq : H = ⊤ := subgraph_eq_top_of_mass A H hSuniv (by omega)
  have hAore : Ore (Exterior R4 ⊕ Unit) A := iso_ore (topCoeIso A) (hHeq ▸ hHore.1)
  refine ⟨hcR4, hmR4, hAore, by change 18 * Fintype.card V = 4 * mass A univ + 64; omega,
    fun _ => hcext_gap⟩

private lemma distinctLow_glue_ore {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G)
    {x y a b c : V} (hx : x ∈ low G) (hy : y ∈ low G) (hxy : G.Adj x y)
    (haw : Away G x y = Away G y x)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hset : Away G x y = {a, b, c})
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hdc6 : 6 ≤ G.degree c) :
    let R4 : Finset V := {x, y, a, b}
    let A := contractGraph G R4 {a, b}
    Ore (Exterior R4 ⊕ Unit) A ∧
      ∀ u : Exterior R4, u.val ≠ c → ∑ z : Exterior R4 ⊕ Unit, arc A (.inl u) z = G.degree u.val := by
  classical
  let R4 : Finset V := {x, y, a, b}
  let Sab : Finset V := {a, b}
  have hSab_sub : Sab ⊆ R4 := fun u hu => by
    simp only [Sab, R4, mem_insert, mem_singleton] at hu ⊢
    exact .inr (.inr hu)
  let A := contractGraph G R4 Sab
  obtain ⟨hcR4, hmR4, hAore, hV64, hgap_fn⟩ :=
    distinctLow_glue_lift G h hx hy hxy haw hab hac hbc hset hnab hnac hdc6
  change c ∉ R4 at hcR4
  change mass G R4 = 10 at hmR4
  change Ore (Exterior R4 ⊕ Unit) A at hAore
  change 18 * Fintype.card V = 4 * mass A univ + 64 at hV64
  let cext : Exterior R4 := ⟨c, hcR4⟩
  have hcext_gap : arc A (.inl cext) (.inr ()) + 2 = ∑ w ∈ R4, arc G c w := hgap_fn hcR4
  clear hgap_fn
  have huniv_mass : mass G univ = 2 * G.edgeSet.ncard := arc_sum G
  have hbadG := h.1.2.2
  refine ⟨hAore, fun u huc => ?_⟩
  have huc_ext : u ≠ cext := fun e => huc (congrArg Subtype.val e)
  have harc_eq : arc A (.inl u) (.inr ()) = ∑ w ∈ R4, arc G u.val w := by
    have hle_u : arc A (.inl u) (.inr ()) ≤ ∑ w ∈ R4, arc G u.val w := by
      simpa using contract_cross_le G R4 Sab hSab_sub u {()}
    by_contra hne_u
    have hlt_u : arc A (.inl u) (.inr ()) < ∑ w ∈ R4, arc G u.val w :=
      lt_of_le_of_ne hle_u hne_u
    have hcross3 : (∑ v : Exterior R4, arc A (.inl v) (.inr ())) + 3 ≤
        ∑ v : Exterior R4, ∑ w ∈ R4, arc G v.val w := by
      have hpair : ({u, cext} : Finset (Exterior R4)) ⊆ univ := subset_univ _
      have hrest : ∀ v ∈ (univ : Finset (Exterior R4)) \ {u, cext},
          arc A (.inl v) (.inr ()) ≤ ∑ w ∈ R4, arc G v.val w :=
        fun v _ => by simpa using contract_cross_le G R4 Sab hSab_sub v {()}
      have hs1 := sum_le_sum hrest
      have heqA := (sum_sdiff hpair (f := fun v => arc A (.inl v) (.inr ()))).symm
      have heqG := (sum_sdiff hpair (f := fun v => ∑ w ∈ R4, arc G v.val w)).symm
      rw [sum_pair huc_ext] at heqA heqG
      change _ = _ + (arc A (.inl u) (.inr ()) + arc A (.inl cext) (.inr ())) at heqA
      change _ = _ + ((∑ w ∈ R4, arc G u.val w) + ∑ w ∈ R4, arc G c w) at heqG
      omega
    have hms := mass_sum A univ
    have hLA : mass A ((univ : Finset (Exterior R4 ⊕ Unit)).toLeft.map .inl) = mass G R4ᶜ := by
      have he : (univ : Finset (Exterior R4 ⊕ Unit)).toLeft.map (Function.Embedding.subtype _) = R4ᶜ := by
        ext z; simp [mem_compl]
      rw [← he]
      simp only [mass, sum_map, Function.Embedding.inl_apply, Function.Embedding.coe_subtype]
      rfl
    have hRA : mass A ((univ : Finset (Exterior R4 ⊕ Unit)).toRight.map .inr) = 0 := by
      unfold mass
      refine sum_eq_zero fun v1 hv1 => sum_eq_zero fun v2 hv2 => ?_
      obtain ⟨u1, _, rfl⟩ := mem_map.mp hv1
      obtain ⟨u2, _, rfl⟩ := mem_map.mp hv2
      simp [arc, A, contractGraph]
    have hmu := mass_union G R4ᶜ R4 disjoint_compl_left
    have hcu : R4ᶜ ∪ R4 = univ := by ext z; by_cases hz : z ∈ R4 <;> simp [hz]
    rw [hcu, huniv_mass] at hmu
    have hCA : (∑ v ∈ (univ : Finset (Exterior R4 ⊕ Unit)).toLeft,
        ∑ z ∈ (univ : Finset (Exterior R4 ⊕ Unit)).toRight, arc A (.inl v) (.inr z)) =
        ∑ v : Exterior R4, arc A (.inl v) (.inr ()) := by
      have htl : (univ : Finset (Exterior R4 ⊕ Unit)).toLeft = univ := by ext; simp
      have htr : (univ : Finset (Exterior R4 ⊕ Unit)).toRight = {()} := by
        ext z; simp [Subsingleton.elim z ()]
      rw [htl, htr]; simp
    have hCG : ∑ v ∈ R4ᶜ, ∑ w ∈ R4, arc G v w = ∑ v : Exterior R4, ∑ w ∈ R4, arc G v.val w := by
      rw [← sum_subtype R4ᶜ (p := fun v => v ∉ R4) (fun _ => mem_compl)
        (f := fun v => ∑ w ∈ R4, arc G v w)]
    rw [hLA, hRA, hCA] at hms
    rw [hCG] at hmu
    omega
  rw [Fintype.sum_sum_type,
    show (∑ z : Unit, arc A (.inl u) (.inr z)) = arc A (.inl u) (.inr ()) by simp, harc_eq]
  have hcompl : ∑ v : Exterior R4, arc A (.inl u) (.inl v) = ∑ v ∈ R4ᶜ, arc G u.val v := by
    change ∑ v : Exterior R4, arc G u.val v.val = ∑ v ∈ R4ᶜ, arc G u.val v
    rw [← sum_subtype R4ᶜ (p := fun v => v ∉ R4) (fun _ => mem_compl)]
  have hcu2 : R4ᶜ ∪ R4 = univ := by ext z; by_cases hz : z ∈ R4 <;> simp [hz]
  rw [hcompl, ← sum_union disjoint_compl_left, hcu2, arc_row_eq_degree G u.val]

lemma distinctLow_of_minimal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G) : DistinctLow G := by
  classical
  intro x hx y hy hxy haw
  obtain ⟨a, b, c, hab, hac, hbc, hset, hnab, hnac, hdc6⟩ :=
    rename_cluster_away G h hx hy hxy haw
  let R4 : Finset V := {x, y, a, b}
  let A := contractGraph G R4 {a, b}
  obtain ⟨hAore, hdeg_other⟩ :=
    distinctLow_glue_ore G h hx hy hxy haw hab hac hbc hset hnab hnac hdc6
  change Ore (Exterior R4 ⊕ Unit) A at hAore
  change ∀ u : Exterior R4, u.val ≠ c →
    ∑ z : Exterior R4 ⊕ Unit, arc A (.inl u) z = G.degree u.val at hdeg_other
  have hAz : NoDenseAway A (.inr ()) := by
    intro TA hzTA hTA5
    let TV : Finset V := TA.toLeft.map (Function.Embedding.subtype _)
    have hTA_eq : TA = TA.toLeft.map .inl := by
      ext w; rcases w with u | ⟨⟩ <;> simp [hzTA]
    have hTVc : TV.card = TA.card := by
      have h1 : TA.card = TA.toLeft.card := by
        conv_lhs => rw [hTA_eq]
        exact card_map _
      rw [card_map, h1]
    have hTVn : TV ≠ univ := by
      intro heq
      have hxTV : x ∈ TV := heq ▸ mem_univ x
      obtain ⟨u, _, hueq⟩ := mem_map.mp hxTV
      have hux : u.val = x := hueq
      exact u.property (hux ▸ by simp [R4])
    have hTVmass : mass A TA = mass G TV := by
      rw [hTA_eq]
      simp only [mass, TV, sum_map, Function.Embedding.inl_apply, Function.Embedding.coe_subtype]
      rfl
    have h20 := proper_bound_twenty G h TV (by omega) hTVn
    omega
  obtain ⟨QA, hQAc, hQAcl, hzQA, hQAdeg⟩ := ore_special_clique A hAore (.inr ()) hAz
  have hQA_eq : QA = QA.toLeft.map .inl := by
    ext w; rcases w with u | ⟨⟩ <;> simp [hzQA]
  let QV : Finset V := QA.toLeft.map (Function.Embedding.subtype _)
  have hQVc : QV.card = 4 := by
    have h1 : QA.card = QA.toLeft.card := by
      conv_lhs => rw [hQA_eq]
      exact card_map _
    rw [card_map, ← h1, hQAc]
  have hQVcl : G.IsClique QV := by
    intro u1 hu1 u2 hu2 hne
    obtain ⟨v1, hv1, rfl⟩ := mem_map.mp hu1
    obtain ⟨v2, hv2, rfl⟩ := mem_map.mp hu2
    exact hQAcl (mem_toLeft.mp hv1) (mem_toLeft.mp hv2)
      (fun he => hne (by simpa using congrArg Subtype.val (Sum.inl.inj he)))
  let QV' := QV.erase c
  have hQV'c : 3 ≤ QV'.card := by
    dsimp only [QV']
    have := pred_card_le_card_erase (s := QV) (a := c)
    omega
  have hQV'low : QV' ⊆ QV ∩ low G := by
    intro u hu
    obtain ⟨huc, huQV⟩ := mem_erase.mp hu
    obtain ⟨v, hvL, rfl⟩ := mem_map.mp huQV
    refine mem_inter.mpr ⟨huQV, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    change G.degree v.val = 4
    rw [← hdeg_other v huc]
    exact hQAdeg (.inl v) (mem_toLeft.mp hvL)
  have hle2 := clique4_low_le_two G h hQVc hQVcl
  have hge3 := card_le_card hQV'low
  omega

lemma lowInClique_of_minimal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : MinimalBad G) : LowInClique G := by
  classical
  have hd := distinctLow_of_minimal G h
  intro x hx y hy hxy
  have hcy : cluster G y = {y} := by
    ext u
    rw [mem_singleton]
    refine ⟨fun hu => ?_, fun e => e.symm ▸ (mem_cluster G).mpr ⟨hy, rfl⟩⟩
    by_contra huy
    obtain ⟨huL, heq⟩ := (mem_cluster G).mp hu
    obtain ⟨hyu, haw⟩ := (sameClosed_iff_away G (Ne.symm huy)).mp heq
    exact hd y hy u huL hyu haw
  have hcl_le : (cluster G y).card ≤ (cluster G x).card := by
    rw [hcy, card_singleton]
    exact card_pos.mpr ⟨x, (mem_cluster G).mpr ⟨hx, rfl⟩⟩
  exact (adjacent_low_diff_clique G h hx hy hxy (hd x hx y hy hxy) hcl_le).1

end BK5

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3.H1 :=
  BK5.of_structure fun _ _ _ J _ h =>
    ⟨BK5.not_denseProper J h, BK5.distinctLow_of_minimal J h, BK5.lowInClique_of_minimal J h⟩
