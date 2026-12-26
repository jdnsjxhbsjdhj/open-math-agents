import OMAReductions.R_Erdos159_erdos_159_R2_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R2_H1_R1_H2_R1.H1 := by
  rintro n m k G B c ⟨hc, hr⟩ h4 h3 hd hsize
  let N := B.filter (G.Adj c)
  let R := fun u => B.filter (fun z => G.Adj u z ∧ z ≠ c ∧ ¬ G.Adj c z)
  let L := N.filter (fun u => k ≤ (R u).card)
  let S := N.filter (fun u => (R u).card < k)
  have hN : 2 * N.card ≤ n := hd c hc
  have hL : k ≤ L.card := by
    by_contra! h
    have cover : B ⊆ ({c} ∪ N) ∪ (S.biUnion R ∪ L.biUnion R) := by
      intro z hz
      by_cases he : z = c
      · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr he))
      by_cases ha : G.Adj c z
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz, ha⟩))
      obtain he' | ha' | ⟨u, hu, hcu, huz⟩ := hr z hz
      · exact (he he').elim
      · exact (ha ha').elim
      have huN : u ∈ N := mem_filter.mpr ⟨hu, hcu⟩
      have hzR : z ∈ R u := mem_filter.mpr ⟨hz, huz, he, ha⟩
      apply mem_union_right
      rcases lt_or_ge (R u).card k with hs | hl
      · exact mem_union_left _ (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨huN, hs⟩, hzR⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨huN, hl⟩, hzR⟩)
    have small := card_biUnion_le_card_mul S R k
      (fun u hu => (mem_filter.mp hu).2.le)
    have large := card_biUnion_le_card_mul L R (n / 2) (by
      intro u hu
      have huB := (mem_filter.mp (mem_filter.mp hu).1).1
      have sub : R u ⊆ B.filter (G.Adj u) := by
        intro z hz
        obtain ⟨hzB, huz, _⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hzB, huz⟩
      have := card_le_card sub
      have := hd u huB
      omega)
    have hs : S.card ≤ n / 2 := by
      have : S.card ≤ N.card := card_le_card (filter_subset _ _)
      omega
    have a := small.trans (Nat.mul_le_mul_right k hs)
    have b := large.trans (Nat.mul_le_mul_right (n / 2) h.le)
    rw [Nat.mul_comm k] at b
    have bound := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
    rw [card_singleton] at bound
    have d := Nat.mul_le_mul_right k (show n / 2 + n / 2 ≤ n by omega)
    rw [Nat.add_mul] at d
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card ↥L by simpa using hL)
  have ep (i : Fin k) : (e i).val ∈ N ∧ k ≤ (R (e i).val).card :=
    mem_filter.mp (e i).property
  let p : Fin k → ↥B := fun i => ⟨_, (mem_filter.mp (ep i).1).1⟩
  have hp (i : Fin k) : G.Adj c (p i) := (mem_filter.mp (ep i).1).2
  have rows (i : Fin k) : Nonempty (Fin k ↪ ↥(R (e i).val)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (ep i).2)
  let r := fun i => Classical.choice (rows i)
  let f : Fin k × Fin k → ↥B := fun x =>
    ⟨_, (mem_filter.mp (r x.1 x.2).property).1⟩
  have hf (i j : Fin k) : G.Adj (p i) (f (i,j)) ∧
      (f (i,j)).val ≠ c ∧ ¬ G.Adj c (f (i,j)) :=
    (mem_filter.mp (r i j).property).2
  let D := G.induce (B : Set (Fin m))
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨a,b⟩ he
    have hb := (hf a b).1.symm
    rw [← he] at hb
    have eq : p i = p a :=
      OMA.R_Erdos159_erdos_159_R2.common_neighbor_unique D h4
        (x := ⟨c,hc⟩) (y := f (i,j))
        (fun h => (hf i j).2.1 (congrArg Subtype.val h.symm))
        (hp i) (hf i j).1.symm (hp a) hb
    have ia : i = a := e.injective (Subtype.ext (congrArg (fun v : ↥B => v.val) eq))
    subst a
    have jb : j = b := (r i).injective (Subtype.ext (congrArg (fun v : ↥B => v.val) he))
    subst b
    rfl
  refine ⟨⟨f, inj⟩, p, fun i j => (hf i j).1, ?_, ?_⟩
  · rintro i ⟨a,b⟩ he
    apply (hf a b).2.2
    change p i = f (a,b) at he
    rw [← he]
    exact hp i
  · intro i j l h
    exact h3 {p i, f (i,j), f (i,l)}
      (is3Clique_triple_iff.mpr ⟨(hf i j).1, (hf i l).1, h⟩)
