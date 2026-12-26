import OMAReductions.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1_H2_R1
import Mathlib
/-! A finite packing lemma. For k=floor((e-1)/4), a block has at
most k neighbors including itself if adjacency requires agreement on
at least four vertices, or three vertices when e is a multiple of four.
For a partial final block, linearity permits taking i edges that add at
most i new vertices, for i=1,2,3. We then take a maximal separated family.
The argument also applies without a coloring or a specified center.

The small-cover and maximal-family arguments build on the earlier reductions.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4424a6bf8ff85683cc1e0be15679658ce75d27f9/reductions/Erdos1178.erdos_1178.R1.H3.R1.lean (via LTS Wiki)
-/
namespace ThinBlocks
open Finset
variable {V : Type} [DecidableEq V]

theorem onePiece (C : Finset (Finset V)) (S : Finset V)
    (lin : C.IsLinearHypergraph) (four : C.card=4)
    (three : (C.biUnion id \ S).card ≤ 3) :
    ∃ a ∈ C, (a \ S).card ≤ 1 := by
  classical
  by_contra! h
  let U := C.biUnion id \ S
  let P (a : Finset V) := (a \ S).powersetCard 2
  have dis : (C : Set (Finset V)).PairwiseDisjoint P := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro t ta tb
    obtain ⟨ta,ct⟩ := mem_powersetCard.mp ta
    have le := card_le_card (subset_inter (ta.trans sdiff_subset)
      ((mem_powersetCard.mp tb).1.trans sdiff_subset))
    have := lin ha hb ne
    omega
  have sub : C.biUnion P ⊆ U.powersetCard 2 := by
    intro t ht
    obtain ⟨a,ha,ta⟩ := mem_biUnion.mp ht
    obtain ⟨s,r⟩ := mem_powersetCard.mp ta
    refine mem_powersetCard.mpr ⟨?_,r⟩
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp (s hx)
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,ha,u⟩,v⟩
  have low : 4 ≤ (C.biUnion P).card := by
    rw [card_biUnion dis,← four]
    have e : C.card = ∑ _x ∈ C, 1 := by simp
    rw [e]
    apply sum_le_sum
    intro a ha
    obtain ⟨t,ta,st⟩ := exists_subset_card_eq (show 2 ≤ (a \ S).card from h a ha)
    exact card_pos.mpr ⟨t,mem_powersetCard.mpr ⟨ta,st⟩⟩
  have u := low.trans (card_le_card sub)
  rw [card_powersetCard] at u
  change U.card ≤ 3 at three
  interval_cases U.card <;> contradiction

theorem twoPieces (C : Finset (Finset V)) (S : Finset V)
    (lin : C.IsLinearHypergraph) (four : C.card=4)
    (three : (C.biUnion id \ S).card ≤ 3) :
    ∃ T ⊆ C, T.card=2 ∧ (T.biUnion id \ S).card ≤ 2 := by
  classical
  let U := C.biUnion id \ S
  have sub {T : Finset (Finset V)} (st : T ⊆ C) : T.biUnion id \ S ⊆ U := by
    intro x hx
    obtain ⟨m,h⟩ := mem_sdiff.mp hx
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp m
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,st ha,xa⟩,h⟩
  by_cases sm : U.card ≤ 2
  · obtain ⟨T,st,ct⟩ := exists_subset_card_eq (show 2≤C.card by omega)
    exact ⟨T,st,ct,(card_le_card (sub st)).trans sm⟩
  have someV : ∃ v ∈ U, 2 ≤ (C.filter (fun a => v ∉ a)).card := by
    by_contra! bad
    obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp (by omega : 1<U.card)
    let X := C.filter (fun a => x ∈ a)
    let Y := C.filter (fun a => y ∈ a)
    have big (v : V) (hv : v ∈ U) : 3 ≤ (C.filter (fun a => v ∈ a)).card := by
      have := C.card_filter_add_card_filter_not (fun a => v ∈ a)
      have := bad v hv
      omega
    have join : (X ∪ Y).card ≤ C.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have sx : 3 ≤ X.card := big x hx
    have sy : 3 ≤ Y.card := big y hy
    have := card_union_add_card_inter X Y
    obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (by omega : 1 < (X ∩ Y).card)
    have info (a) (h : a ∈ X ∩ Y) : a ∈ C ∧ x ∈ a ∧ y ∈ a := by
      simp only [X,Y,mem_inter,mem_filter] at h;tauto
    obtain ⟨ac,ax,ay⟩ := info a ha
    obtain ⟨bc,bx,by'⟩ := info b hb
    exact xy (card_le_one.mp (lin ac bc ab) x (mem_inter.mpr ⟨ax,bx⟩) y (mem_inter.mpr ⟨ay,by'⟩))
  obtain ⟨v,hv,big⟩ := someV
  obtain ⟨T,ht,ct⟩ := exists_subset_card_eq big
  have st := ht.trans (filter_subset _ _)
  have ss : T.biUnion id \ S ⊆ U.erase v := by
    intro z hz
    refine mem_erase.mpr ⟨?_,sub st hz⟩
    rintro rfl
    obtain ⟨a,ha,x⟩ := mem_biUnion.mp (mem_sdiff.mp hz).1
    exact (mem_filter.mp (ht ha)).2 x
  have l := card_le_card ss
  rw [card_erase_of_mem hv] at l
  change U.card ≤ 3 at three
  exact ⟨T,st,ct,by omega⟩

theorem partialBlock (C : Finset (Finset V)) (S : Finset V)
    (lin : C.IsLinearHypergraph) (four : C.card=4)
    (three : (C.biUnion id \ S).card ≤ 3) (r : ℕ) (lr : r ≤ 3) :
    ∃ T ⊆ C, T.card=r ∧ (T.biUnion id \ S).card ≤ r := by
  interval_cases r
  · exact ⟨∅,empty_subset _,rfl,by simp⟩
  · obtain ⟨a,ha,le⟩ := onePiece C S lin four three
    exact ⟨{a},singleton_subset_iff.mpr ha,by simp,by simpa using le⟩
  · exact twoPieces C S lin four three
  · obtain ⟨T,st,ct⟩ := exists_subset_card_eq (show 3≤C.card by omega)
    refine ⟨T,st,ct,le_trans (card_le_card ?_) three⟩
    intro x hx
    obtain ⟨m,h⟩ := mem_sdiff.mp hx
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp m
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,st ha,xa⟩,h⟩

abbrev Block (V : Type) := Finset (Finset V)

theorem subUnion {D E : Finset (Block V)} (sub : E ⊆ D) : E.biUnion id ⊆ D.biUnion id := by
  intro a ha
  obtain ⟨B,hB,aB⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨B,sub hB,aB⟩

theorem packed {D : Finset (Block V)} (h : (D : Set (Block V)).Pairwise Disjoint)
    (sz : ∀ B∈D, B.card=4) {E : Finset (Block V)} (sub : E ⊆ D) :
    (E.biUnion id).card = E.card*4 := by
  have pair : (E : Set (Block V)).PairwiseDisjoint id :=
    fun _ hb _ hc ne => h (sub hb) (sub hc) ne
  rw [card_biUnion pair]
  exact sum_const_nat (fun B hB => sz B (sub hB))

theorem supportBound (S : Finset V) (E : Finset (Block V))
    (bounds : ∀ C ∈ E, (C.biUnion id \ S).card ≤ 4) :
    ((E.biUnion id).biUnion id \ S).card ≤ E.card*4 := by
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul E (fun C => C.biUnion id \ S) 4 bounds)
  intro x hx
  obtain ⟨u,v⟩ := mem_sdiff.mp hx
  obtain ⟨a,ha,xa⟩ := mem_biUnion.mp u
  obtain ⟨B,hB,aB⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨B,hB,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,aB,xa⟩,v⟩⟩

theorem finish [Fintype V] {G : Block V} (S : Finset V)
    (A T : Block V) (asub : A ⊆ G) (tsub : T ⊆ G) (dis : Disjoint A T)
    {e i j : ℕ} (size : e+3 ≤ Fintype.card V) (sc : S.card=7)
    (ac : A.card=4+i) (tc : T.card=j) (ec : e=4+i+j)
    (ab : (A.biUnion id \ S).card ≤ i)
    (tb : (T.biUnion id \ S).card ≤ j) : G.ContainsSubgraph (e+3) e := by
  let M := (A.biUnion id \ S) ∪ (T.biUnion id \ S)
  have sizeM : (S ∪ M).card ≤ e+3 := by
    have := card_union_le S M
    have lim : M.card ≤ i+j := (card_union_le _ _).trans (Nat.add_le_add ab tb)
    omega
  obtain ⟨U,sub,card⟩ := exists_superset_card_eq sizeM size
  refine ⟨U,card,?_⟩
  have eq : e = (A ∪ T).card := by rw [card_union_of_disjoint dis];omega
  rw [eq]
  apply card_le_card
  intro a ha
  refine mem_filter.mpr ⟨union_subset asub tsub ha,?_⟩
  intro x hx
  apply sub
  by_cases z : x ∈ S
  · exact mem_union_left _ z
  apply mem_union_right
  rcases mem_union.mp ha with u|u
  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,u,hx⟩,z⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,u,hx⟩,z⟩)

theorem neighbors [Fintype V] {D : Finset (Block V)} {G : Block V} {e : ℕ}
    (big : 5 ≤ e) (room : e+3 ≤ Fintype.card V)
    (lin : G.IsLinearHypergraph) (free : ¬G.ContainsSubgraph (e+3) e)
    (pack : D.biUnion id = G) (dis : (D : Set (Block V)).Pairwise Disjoint)
    (sz : ∀ B∈D, B.card=4 ∧ (B.biUnion id).card=7)
    (B : Block V) (hb : B ∈ D) :
    (D.filter (fun C => (if 4 ∣ e then 3 else 4) ≤
      ((B.biUnion id) ∩ (C.biUnion id)).card)).card ≤ (e-1)/4 := by
  classical
  let S := B.biUnion id
  let z := if 4 ∣ e then 3 else 4
  let N := D.filter (fun C => z ≤ (S ∩ C.biUnion id).card)
  have size : S.card=7 := (sz _ hb).2
  have bn : B ∈ N := mem_filter.mpr ⟨hb,by
    change z ≤ (S ∩ S).card
    rw [inter_self,size]; dsimp [z];split <;> decide⟩
  have nd : N ⊆ D := filter_subset _ _
  have ext (C) (h : C ∈ N) : (C.biUnion id \ S).card ≤ 7-z := by
    have := (mem_filter.mp h).2
    have eq := card_sdiff_add_card_inter (C.biUnion id) S
    rw [inter_comm, (sz _ (nd h)).2] at eq
    omega
  by_contra! h
  change (e-1)/4 < N.card at h
  have er := card_erase_of_mem bn
  obtain ⟨E,en,ce⟩ := exists_subset_card_eq
    (show e/4-1 ≤ (N.erase B).card by omega)
  let F := insert B E
  have fn : F ⊆ N := insert_subset bn (en.trans (erase_subset _ _))
  have fd := fn.trans nd
  have cf : F.card=e/4 := by
    have be : B ∉ E := fun v => (mem_erase.mp (en v)).1 rfl
    dsimp [F]
    rw [card_insert_of_notMem be];omega
  let A := F.biUnion id
  have ag : A ⊆ G := pack ▸ subUnion fd
  have ca : A.card=4+E.card*4 := by
    have eq : A.card=F.card*4 := packed dis (fun c h => (sz c h).1) fd
    omega
  have ab : (A.biUnion id \ S).card ≤ E.card*4 := by
    have le := supportBound S E (fun C hc =>
      (ext C ((erase_subset _ _) (en hc))).trans (by dsimp [z];split <;> decide))
    apply le_trans (card_le_card ?_) le
    intro x hx
    obtain ⟨hxa,ns⟩ := mem_sdiff.mp hx
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hxa
    obtain ⟨C,hc,ac⟩ := mem_biUnion.mp ha
    rcases mem_insert.mp hc with rfl|ec
    · exact (ns (mem_biUnion.mpr ⟨a,ac,xa⟩)).elim
    · exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,mem_biUnion.mpr ⟨C,ec,ac⟩,xa⟩,ns⟩
  apply free
  by_cases div : 4∣e
  · exact finish S A ∅ ag (empty_subset _) (by simp) room size ca (j:=0)
      rfl (by omega) ab (by simp)
  have lt : F.card < N.card := by omega
  obtain ⟨C,hC,out⟩ := exists_mem_notMem_of_card_lt_card lt
  have cg : C ⊆ G := fun a ha => pack ▸ mem_biUnion.mpr ⟨C,nd hC,ha⟩
  have fresh : Disjoint A C := by
    apply disjoint_left.mpr
    intro a ha ac
    obtain ⟨R,hr,ar⟩ := mem_biUnion.mp ha
    have ne : R ≠ C := by rintro rfl;exact out hr
    exact disjoint_left.mp (dis (fd hr) (nd hC) ne) ar ac
  have cl : C.IsLinearHypergraph := fun _ ha _ ht ne => lin (cg ha) (cg ht) ne
  obtain ⟨T,sub,tc,ts⟩ := partialBlock C S cl (sz _ (nd hC)).1
    ((ext C hC).trans (by simp [z,div])) (e%4) (by omega)
  exact finish S A T ag (sub.trans cg) (fresh.mono_right sub)
    room size ca tc (by omega) ab ts

theorem extract [Fintype V] {D : Finset (Block V)} {G : Block V} {e : ℕ}
    (big : 5 ≤ e) (room : e+3 ≤ Fintype.card V)
    (lin : G.IsLinearHypergraph) (free : ¬G.ContainsSubgraph (e+3) e)
    (pack : D.biUnion id = G) (dis : (D : Set (Block V)).Pairwise Disjoint)
    (sz : ∀ B∈D, B.card=4 ∧ (B.biUnion id).card=7) :
    ∃ E ⊆ D, G.card ≤ (e-1)/4 * (E.biUnion id).card ∧
      ∀ B ∈ E, ∀ C ∈ E, B ≠ C →
        ((B.biUnion id) ∩ (C.biUnion id)).card < (if 4 ∣ e then 3 else 4) := by
  classical
  let z := if 4 ∣ e then 3 else 4
  let overlap (B C : Block V) := ((B.biUnion id) ∩ (C.biUnion id)).card
  let sep (E : Finset (Block V)) := ∀ B ∈ E, ∀ C ∈ E, B ≠ C → overlap B C < z
  let opts := D.powerset.filter sep
  have empty : ∅ ∈ opts := by simp [opts,sep]
  obtain ⟨E,hE,mx⟩ := exists_max_image opts Finset.card ⟨_,empty⟩
  obtain ⟨ed,sp⟩ := mem_filter.mp hE
  have sub := mem_powerset.mp ed
  refine ⟨E,sub,?_,sp⟩
  let near (B : Block V) := D.filter (fun C => z ≤ overlap B C)
  have covers : D ⊆ E.biUnion near := by
    intro C hc
    by_cases inE : C ∈ E
    · exact mem_biUnion.mpr ⟨C,inE,mem_filter.mpr ⟨hc,by
        dsimp [overlap,z];rw [inter_self,(sz _ hc).2];split <;> decide⟩⟩
    by_contra miss
    have low (B) (hb : B ∈ E) : overlap B C < z :=
      lt_of_not_ge (fun high => miss (mem_biUnion.mpr ⟨B,hb,mem_filter.mpr ⟨hc,high⟩⟩))
    have step : sep (insert C E) := by
      intro A ha B hb ne
      rcases mem_insert.mp ha with rfl|a
      · rcases mem_insert.mp hb with rfl|b
        · exact (ne rfl).elim
        · simpa only [overlap,inter_comm] using low B b
      · rcases mem_insert.mp hb with rfl|b
        · exact low A a
        · exact sp A a B b ne
    have := mx (insert C E) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hc sub),step⟩)
    rw [card_insert_of_notMem inE] at this
    omega
  have bound : D.card ≤ E.card*((e-1)/4) :=
    (card_le_card covers).trans (card_biUnion_le_card_mul E near _
      (fun B hb => neighbors big room lin free pack dis sz B (sub hb)))
  have count : G.card = D.card*4 := by
    rw [← pack];exact packed dis (fun c h => (sz c h).1) (Subset.refl _)
  rw [count,packed dis (fun c h => (sz c h).1) sub]
  exact (Nat.mul_le_mul_right 4 bound).trans_eq (by ring)
end ThinBlocks

theorem OMA.solution : OMA.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ e D G he room lin free eq dis sz
  exact ThinBlocks.extract he room lin free eq dis sz

