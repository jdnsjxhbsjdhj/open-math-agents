import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Write C for the sixteen vertices off the independent set A, S x for
the support of x in A, and D x for its neighbors in C. The residual
questions involve only lists of sets. The vertices are still labelled
in Fin 25, but only rows indexed by C are used.

In H1 all supports have size four or five. The lists D are determined
entirely by disjointness. In H2 at most five exceptional rows have
support size two or three. Only pairs touching those rows can require
any additional adjacency information. The key budget is obtained by
charging every profitable independent move against the unused degrees
in C. In particular three exceptional rows cannot be independent.

The cut objective counts internal edges left in C plus the smaller
of the two incidence counts at each point of A. The parent cut_score
lemma recovers exactly the required score from such a cut.
-/

open SimpleGraph Finset

open scoped Classical in
def H1 : Prop :=
  ∀ (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ),
    A.card = 9 → C.card = 16 → Disjoint A C →
    97 ≤ m → m ≤ 99 → w + 26 ≤ m → 2 * m ≤ w + 128 →
    (∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8) →
    (∀ a ∈ A, (C.filter fun x => a ∈ S x).card ≤ 8) →
    w = (∑ a ∈ A, (C.filter fun x => a ∈ S x).card) →
    w + (∑ x ∈ C, ((S x).card + (D x).card)) = 2 * m →
    (∀ x ∈ C, 4 ≤ (S x).card ∧ (S x).card ≤ 5) →
    (∀ x ∈ C, ∀ y ∈ C, y ∈ D x ↔ Disjoint (S x) (S y)) →
    ∃ T : Finset (Fin 25), T ⊆ C ∧ T.card ≤ 8 ∧
      m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card) ≤
          25 + w + (∑ x ∈ T, (D x \ T).card)

open scoped Classical in
def H2 : Prop :=
  ∀ (A C L : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ),
    A.card = 9 → C.card = 16 → Disjoint A C →
    97 ≤ m → m ≤ 99 → w + 26 ≤ m → 2 * m ≤ w + 128 →
    (∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8) →
    (∀ a ∈ A, (C.filter fun x => a ∈ S x).card ≤ 8) →
    w = (∑ a ∈ A, (C.filter fun x => a ∈ S x).card) →
    w + (∑ x ∈ C, ((S x).card + (D x).card)) = 2 * m →
    L = C.filter (fun x => (S x).card ≤ 3) → L.Nonempty → L.card ≤ 5 →
    (∀ x ∈ C, 2 ≤ (S x).card ∧ (S x).card ≤ 7) →
    (∀ x ∈ C, ∀ y ∈ C, 8 ≤ (S x).card + (S y).card →
      (y ∈ D x ↔ Disjoint (S x) (S y))) →
    (∀ x ∈ C, ∀ y ∈ D x, x ∈ D y ∧ Disjoint (S x) (S y) ∧ Disjoint (D x) (D y)) →
    (∀ I : Finset (Fin 25), I ⊆ L → I.card ≤ 3 →
      (∀ x ∈ I, ∀ y ∈ I, y ∉ D x) →
      8 * I.card + m ≤ 102 + 2 * (∑ x ∈ I, (S x).card)) →
    ∃ T : Finset (Fin 25), T ⊆ C ∧ T.card ≤ 8 ∧
      m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card) ≤
          25 + w + (∑ x ∈ T, (D x \ T).card)

lemma small_set (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (L : Finset (Fin 25))
    (tf : G.CliqueFree 3)
    (ind : ∀ I : Finset (Fin 25), I ⊆ L → I.card ≤ 3 →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 2) : L.card ≤ 5 := by
  by_contra h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
  have hN : (G.neighborFinset x ∩ L).card ≤ 2 := by
    by_contra hn
    obtain ⟨I, hI, hc⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ (G.neighborFinset x ∩ L).card by omega)
    have hsmall : I.card ≤ 2 := by
      refine ind I (fun _ hy => (Finset.mem_inter.mp (hI hy)).2) hc.le ?_
      intro y hy z hz hyz
      exact tf {x, y, z} (is3Clique_triple_iff.mpr
        ⟨(G.mem_neighborFinset x y).mp (Finset.mem_inter.mp (hI hy)).1,
         (G.mem_neighborFinset x z).mp (Finset.mem_inter.mp (hI hz)).1, hyz⟩)
    omega
  have hxD : x ∈ L \ G.neighborFinset x :=
    Finset.mem_sdiff.mpr ⟨hx, G.notMem_neighborFinset_self x⟩
  have hD : 3 ≤ ((L \ G.neighborFinset x).erase x).card := by
    rw [Finset.card_erase_of_mem hxD, Finset.card_sdiff]
    omega
  obtain ⟨J, hJ, hc⟩ := Finset.exists_subset_card_eq hD
  apply tf J
  refine ⟨?_, hc⟩
  intro y hy z hz hyz
  by_contra hn
  obtain ⟨hyx, hyD⟩ := Finset.mem_erase.mp (hJ hy)
  obtain ⟨hzx, hzD⟩ := Finset.mem_erase.mp (hJ hz)
  obtain ⟨hyL, hyN⟩ := Finset.mem_sdiff.mp hyD
  obtain ⟨hzL, hzN⟩ := Finset.mem_sdiff.mp hzD
  have hxy : ¬ G.Adj x y := fun e => hyN ((G.mem_neighborFinset x y).mpr e)
  have hxz : ¬ G.Adj x z := fun e => hzN ((G.mem_neighborFinset x z).mpr e)
  have hyx' : ¬ G.Adj y x := fun e => hxy e.symm
  have hzx' : ¬ G.Adj z x := fun e => hxz e.symm
  have hzy : ¬ G.Adj z y := fun e => hn e.symm
  have hcard : ({x, y, z} : Finset (Fin 25)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hyx.symm, hzx.symm, hyz, rfl⟩
  have hsub : ({x, y, z} : Finset (Fin 25)) ⊆ L :=
    Finset.insert_subset_iff.mpr ⟨hx, Finset.insert_subset_iff.mpr
      ⟨hyL, Finset.singleton_subset_iff.mpr hzL⟩⟩
  have hsmall : ({x, y, z} : Finset (Fin 25)).card ≤ 2 := by
    refine ind _ hsub hcard.le ?_
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact G.irrefl | assumption
  omega

lemma separate (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (A : Finset (Fin 25))
    (tf : G.CliqueFree 3) {x y : Fin 25} (xy : G.Adj x y) :
    Disjoint (G.neighborFinset x ∩ A) (G.neighborFinset y ∩ A) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  rw [mem_inter, mem_neighborFinset] at hx hy
  exact tf {x, y, z} (is3Clique_triple_iff.mpr ⟨xy, hx.1, hy.1⟩)

lemma force_pair (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (A : Finset (Fin 25))
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (ha : A.card = 9) (lo : ∀ z ∈ Aᶜ, 2 ≤ (G.neighborFinset z ∩ A).card)
    (x y : Fin 25)
    (big : 8 ≤ (G.neighborFinset x ∩ A).card + (G.neighborFinset y ∩ A).card) :
    G.Adj x y ↔ Disjoint (G.neighborFinset x ∩ A) (G.neighborFinset y ∩ A) := by
  refine ⟨separate G A tf, ?_⟩
  intro dis
  have ne : x ≠ y := by
    intro eq
    subst y
    have empty := (Finset.disjoint_self_iff_empty _).mp dis
    rw [empty, card_empty] at big
    omega
  by_contra nonedge
  obtain ⟨z, xz, yz⟩ := sat x y ne nonedge
  have outside : z ∈ Aᶜ := by
    apply mem_compl.mpr
    intro za
    exact Finset.disjoint_left.mp dis
      (mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr xz, za⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr yz, za⟩)
  have lower := lo z outside
  have dz := Finset.disjoint_union_left.mpr ⟨separate G A tf xz, separate G A tf yz⟩
  have sub : (G.neighborFinset x ∩ A) ∪ (G.neighborFinset y ∩ A) ∪
      (G.neighborFinset z ∩ A) ⊆ A :=
    union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have upper := card_le_card sub
  rw [card_union_of_disjoint dz, card_union_of_disjoint dis] at upper
  omega

lemma budget (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (A I : Finset (Fin 25)) (ha : A.card = 9)
    (deg : ∀ v, G.degree v ≤ 8) (sub : I ⊆ Aᶜ)
    (move : (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
       (∑ x ∈ A, G.degree x) + 26 ≤ G.edgeFinset.card) :
    8 * I.card + G.edgeFinset.card ≤
      102 + 2 * (∑ x ∈ I, (G.neighborFinset x ∩ A).card) := by
  have rest : (∑ x ∈ Aᶜ \ I, G.degree x) ≤ (Aᶜ \ I).card * 8 := by
    simpa only [sum_const, smul_eq_mul] using
      (show (∑ x ∈ Aᶜ \ I, G.degree x) ≤ ∑ _x ∈ Aᶜ \ I, 8 from
        sum_le_sum fun x _ => deg x)
  rw [card_sdiff_of_subset sub, card_compl, Fintype.card_fin, ha] at rest
  have eq := sum_add_sum_compl A (fun x => G.degree x)
  rw [sum_degrees_eq_twice_card_edges, ← sum_sdiff sub] at eq
  have pay : (∑ x ∈ I, G.degree x) ≤
      (∑ x ∈ I, (G.degree x - 2 * (G.neighborFinset x ∩ A).card)) +
        2 * (∑ x ∈ I, (G.neighborFinset x ∩ A).card) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by omega
  have size := card_le_card sub
  rw [card_compl, Fintype.card_fin, ha] at size
  omega

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  intro regular exceptional G _ A tf sat lo hi _sparse ind _best deg ha cap _lower move
  let C := Aᶜ
  let S := fun x => G.neighborFinset x ∩ A
  let D := fun x => G.neighborFinset x ∩ C
  let L := C.filter fun x => (S x).card ≤ 3
  let w := ∑ a ∈ A, G.degree a
  let m := G.edgeFinset.card
  have hc : C.card = 16 := by
    dsimp [C]
    rw [card_compl, Fintype.card_fin, ha]
  have ac : Disjoint A C := disjoint_compl_right
  have data (x : Fin 25) : (S x).card + (D x).card = G.degree x := by
    have split : (S x) ∪ (D x) = G.neighborFinset x := by
      ext z
      simp only [S,D,C,mem_union,mem_inter,mem_compl]
      tauto
    have sep : Disjoint (S x) (D x) :=
      ac.mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint sep, split, card_neighborFinset_eq_degree]
  have rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8 :=
    fun x _ => ⟨inter_subset_right, inter_subset_right, (data x).le.trans (deg x)⟩
  have cols (a : Fin 25) (aA : a ∈ A) :
      (C.filter fun x => a ∈ S x) = G.neighborFinset a := by
    ext x
    simp only [C,S,mem_filter,mem_compl,mem_inter,mem_neighborFinset]
    exact ⟨fun h => h.2.1.symm, fun h => ⟨fun hx => ind a aA x hx h, h.symm, aA⟩⟩
  have coldeg (a : Fin 25) (aA : a ∈ A) :
      (C.filter fun x => a ∈ S x).card = G.degree a := by
    rw [cols a aA, card_neighborFinset_eq_degree]
  have colcap : ∀ a ∈ A, (C.filter fun x => a ∈ S x).card ≤ 8 :=
    fun a h => (coldeg a h).le.trans (deg a)
  have weight : w = ∑ a ∈ A, (C.filter fun x => a ∈ S x).card :=
    sum_congr rfl fun a h => (coldeg a h).symm
  have total : w + (∑ x ∈ C, ((S x).card + (D x).card)) = 2 * m := by
    simp_rw [data]
    exact (sum_add_sum_compl A (fun x => G.degree x)).trans G.sum_degrees_eq_twice_card_edges
  have cost (I : Finset (Fin 25)) (sub : I ⊆ C) (size : I.card ≤ 8)
      (free : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
      8 * I.card + m ≤ 102 + 2 * (∑ x ∈ I, (S x).card) :=
    budget G A I ha deg sub (move I (ac.mono_right sub) size free)
  have lb (x : Fin 25) (hx : x ∈ C) : 2 ≤ (S x).card := by
    have h := cost {x} (singleton_subset_iff.mpr hx) (by simp) (by
      simp only [mem_singleton]
      rintro y rfl z rfl
      exact G.irrefl)
    rw [card_singleton, sum_singleton] at h
    change 97 ≤ m at lo
    omega
  have extnbr (x : Fin 25) (hx : x ∈ C) : ∃ y ∈ C, G.Adj x y := by
    by_contra fail
    have sub : A ⊆ G.neighborFinset x := by
      intro a h
      rw [mem_neighborFinset]
      by_contra bad
      have ne : x ≠ a := fun e => (mem_compl.mp hx) (e.symm ▸ h)
      obtain ⟨z,xz,az⟩ := sat x a ne bad
      exact fail ⟨z,mem_compl.mpr (fun hz => ind a h z hz az),xz⟩
    have e := card_le_card sub
    rw [card_neighborFinset_eq_degree] at e
    have := deg x
    omega
  have bound (x : Fin 25) (hx : x ∈ C) (k : ℕ)
      (lower : ∀ y ∈ C, k ≤ (S y).card) : (S x).card + k ≤ 9 := by
    obtain ⟨y,hy,xy⟩ := extnbr x hx
    have h := card_le_card (show S x ∪ S y ⊆ A from
      union_subset inter_subset_right inter_subset_right)
    have dis : Disjoint (S x) (S y) := separate G A tf xy
    rw [card_union_of_disjoint dis, ha] at h
    exact (Nat.add_le_add_left (lower y hy) _).trans h
  have adj (x : Fin 25) (y : Fin 25) (hy : y ∈ C) : y ∈ D x ↔ G.Adj x y := by
    simp only [D,mem_inter,mem_neighborFinset,hy,and_true]
  have force (x : Fin 25) (_hx : x ∈ C) (y : Fin 25) (hy : y ∈ C)
      (big : 8 ≤ (S x).card + (S y).card) :
      y ∈ D x ↔ Disjoint (S x) (S y) :=
    (adj x y hy).trans (force_pair G A tf sat ha lb x y big)
  suffices score : ∃ T : Finset (Fin 25), T ⊆ C ∧ T.card ≤ 8 ∧
      m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card) ≤
          25 + w + (∑ x ∈ T, (D x \ T).card) by
    obtain ⟨T,sub,sz,h⟩ := score
    have dis := ac.mono_right sub
    refine ⟨T,dis,sz,(OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1.cut_score
      G A T dis).mp ?_⟩
    have right (x : Fin 25) : D x \ T = G.neighborFinset x \ (A ∪ T) := by
      ext y
      simp only [D,C,mem_sdiff,mem_inter,mem_compl,mem_union]
      tauto
    simp_rw [right] at h
    have left : (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card) =
        ∑ a ∈ A, min (G.neighborFinset a ∩ T).card (G.neighborFinset a \ T).card := by
      refine sum_congr rfl fun a hA => ?_
      rw [cols a hA]
    rw [left] at h
    exact h
  by_cases some : L.Nonempty
  · have sub : L ⊆ C := filter_subset _ _
    have size : L.card ≤ 5 := by
      refine small_set G L tf fun I hI sz free => ?_
      have c := cost I (hI.trans sub) (by omega) free
      have s : (∑ x ∈ I, (S x).card) ≤ I.card * 3 := by
        simpa only [sum_const, smul_eq_mul] using
          (show (∑ x ∈ I, (S x).card) ≤ ∑ _x ∈ I, 3 from
            sum_le_sum fun x hx => (mem_filter.mp (hI hx)).2)
      change 97 ≤ m at lo
      omega
    refine exceptional A C L S D m w ha hc ac lo hi cap _lower rows colcap weight total
      rfl some size (fun x hx => ⟨lb x hx, by have := bound x hx 2 lb; omega⟩)
      force ?_ ?_
    · intro x hx y hy
      have xy : G.Adj x y := (G.mem_neighborFinset x y).mp (mem_inter.mp hy).1
      exact ⟨(adj y x hx).mpr xy.symm, separate G A tf xy, separate G C tf xy⟩
    · intro I hI sz free
      exact cost I (hI.trans sub) (by omega) fun x hx y hy h =>
        free x hx y hy ((adj x y (sub (hI hy))).mpr h)
  · have high (x : Fin 25) (hx : x ∈ C) : 4 ≤ (S x).card :=
      Nat.le_of_not_gt fun h => some ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩
    refine regular A C S D m w ha hc ac lo hi cap _lower rows colcap weight total
      (fun x hx => ⟨high x hx, by have := bound x hx 4 high; omega⟩) ?_
    exact fun x hx y hy => force x hx y hy (Nat.add_le_add (high x hx) (high y hy))

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1_H2_R1
