import OMAReductions.R_Erdos159_erdos_159_R1_H1_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

namespace OMA.ArrayExtraction
variable {V : Type} [Fintype V]

private lemma four_cycle (G : SimpleGraph V) {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : (cycleGraph 4).IsContained G := by
  let f : Fin 4 → V := fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d
  have ne₁ := ab.ne
  have ne₂ := bc.ne
  have ne₃ := cd.ne
  have ne₄ := da.ne
  exact ⟨⟨⟨f,by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | exact ab | exact bc | exact cd | exact da
      | exact ab.symm | exact bc.symm | exact cd.symm | exact da.symm
      | exfalso; revert e; decide⟩,by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f] <;> grind⟩⟩

private lemma no_second (G : SimpleGraph V) (free : ¬ (cycleGraph 4).IsContained G)
    {v x y z : V} (vy : G.Adj v y) (vz : G.Adj v z) (xv : x ≠ v)
    (xy : G.Adj x y) (xz : G.Adj x z) : y = z := by
  by_contra ne
  exact free (four_cycle G xy vy.symm vz xz.symm xv ne)


end OMA.ArrayExtraction

open OMA.ArrayExtraction

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H1_R2_H2_R1.H1 := by
  intro m d G S hs free tri deg
  obtain ⟨r, hr⟩ := hs
  have independent {a b c : Fin m} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (ab : G.Adj a b) (ac : G.Adj a c) : ¬ G.Adj b c := by
    intro bc
    exact tri {a,b,c} (by intro t ht; simp at ht; grind) (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
  obtain ⟨D, subD, sizeD⟩ := exists_subset_card_eq
    (show d ≤ (S.filter (G.Adj r)).card from le_trans (Nat.le_succ d) (deg r hr))
  let e : Fin d ≃ ↥D := (Finset.equivFinOfCardEq sizeD).symm
  let p : Fin d → Fin m := fun i => (e i).val
  have hp (i : Fin d) : p i ∈ S ∧ G.Adj r (p i) :=
    mem_filter.mp (subD (e i).property)
  have pick (i : Fin d) : ∃ B ⊆ (S.filter (G.Adj (p i))).erase r, B.card = d := by
    apply exists_subset_card_eq
    apply le_trans _ pred_card_le_card_erase
    have := deg (p i) (hp i).1
    omega
  choose F sub size using pick
  have child (i : Fin d) {x : Fin m} (hx : x ∈ F i) :
      x ≠ r ∧ x ∈ S ∧ G.Adj (p i) x := by
    obtain ⟨ne, h⟩ := mem_erase.mp (sub i hx)
    exact ⟨ne, mem_filter.mp h⟩
  refine ⟨univ.biUnion F, ?_, F, rfl, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact (child i hi).2.1
  · intro i
    refine ⟨size i, ?_⟩
    intro x hx y hy _
    exact independent (hp i).1 (child i hx).2.1 (child i hy).2.1
      (child i hx).2.2 (child i hy).2.2
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    apply hij
    apply e.injective
    apply Subtype.ext
    exact no_second G free (hp i).2 (hp j).2 (child i hx).1
      (child i hx).2.2.symm (child j hy).2.2.symm
  · intro i j _ x hx y hy z hz xy xz
    have ne : x ≠ p j := by
      intro eq
      exact independent hr (hp i).1 (hp j).1 (hp i).2 (hp j).2
        (eq ▸ (child i hx).2.2)
    exact no_second G free (child j hy).2.2 (child j hz).2.2 ne xy xz
