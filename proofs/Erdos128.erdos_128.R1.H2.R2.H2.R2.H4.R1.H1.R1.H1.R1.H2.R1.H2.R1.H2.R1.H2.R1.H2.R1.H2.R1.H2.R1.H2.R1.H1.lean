import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! Count old edges, edges to the added vertices, and edges among the added
vertices separately. Mantel's bound applies to the last group. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G a b U c n E k hTF hn hU ha hb hattach hhalf
  let s := U.toFinset
  let r : Finset V := {a, b}
  let allowed := (univ : Finset V) \ r
  have hs : #s = U.ncard := U.ncard_eq_toFinset_card'.symm
  have hsset : (s : Set V) = U := Set.coe_toFinset U
  have hsAllowed : s ⊆ allowed := by
    intro v hv
    have hvU : v ∈ U := Set.mem_toFinset.mp hv
    have hva : v ≠ a := fun h => ha (h ▸ hvU)
    have hvb : v ≠ b := fun h => hb (h ▸ hvU)
    simp [allowed, r, hva, hvb]
  have hr : #r ≤ 2 := by
    exact (card_insert_le a {b}).trans (by simp)
  have hAllowed : n/2 ≤ allowed.card := by
    dsimp [allowed]
    rw [card_sdiff_of_subset (subset_univ r), card_univ]
    change n/2 ≤ n-#r
    omega
  obtain ⟨t, hst, htAllowed, htcard⟩ :=
    exists_subsuperset_card_eq hsAllowed (hs.trans_le hU) hAllowed
  let w := t \ s
  have hw : #w = k := by
    change #(t \ s) = n/2-U.ncard
    rw [card_sdiff_of_subset hst, htcard, hs]
  let F (v : Finset V) := G.edgeFinset.filter (fun e => e.toFinset ⊆ v)
  have hF (v : Finset V) : #(F v) = E (v : Set V) := by
    change #(F v) = (G.induce (v : Set V)).edgeSet.ncard
    rw [G.card_filter_edgeFinset_toFinset_subset v, Set.ncard_eq_toFinset_card']
    rfl
  let C (x : V) := ((G.neighborFinset x) ∩ s).image (fun y => s(x,y))
  have hC (x : V) (hx : x ∈ w) : #(C x) ≤ c := by
    obtain ⟨hxt, hxs⟩ := mem_sdiff.mp hx
    have hxU : x ∉ U := fun hxU => hxs (Set.mem_toFinset.mpr hxU)
    have hxroots : x ≠ a ∧ x ≠ b := by
      simpa [allowed, r] using htAllowed hxt
    have hcount : #(G.neighborFinset x ∩ s) = (G.neighborSet x ∩ U).ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_inter, G.neighborFinset_def]
    exact card_image_le.trans (hcount.trans_le (hattach x hxU hxroots.1 hxroots.2))
  have hcross {x y : V} (hx : x ∈ w) (hy : y ∈ s) (hxy : G.Adj x y) :
      s(x,y) ∈ w.biUnion C :=
    mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨y,
      mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hy⟩, rfl⟩⟩
  have hcover : F t ⊆ F s ∪ F w ∪ w.biUnion C := by
    intro edge he
    induction edge using Sym2.inductionOn with
    | hf x y =>
      obtain ⟨heG, hends⟩ := mem_filter.mp he
      rw [Sym2.toFinset_mk_eq] at hends
      have hxt := hends (mem_insert_self x {y})
      have hyt := hends (mem_insert_of_mem (mem_singleton_self y))
      by_cases hxs : x ∈ s <;> by_cases hys : y ∈ s
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨heG, by simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, hxs, hys]⟩))
      · apply mem_union_right
        rw [Sym2.eq_swap]
        exact hcross (mem_sdiff.mpr ⟨hyt, hys⟩) hxs (G.mem_edgeFinset.mp heG).symm
      · exact mem_union_right _ (hcross (mem_sdiff.mpr ⟨hxt, hxs⟩) hys (G.mem_edgeFinset.mp heG))
      · have hxw : x ∈ w := mem_sdiff.mpr ⟨hxt, hxs⟩
        have hyw : y ∈ w := mem_sdiff.mpr ⟨hyt, hys⟩
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨heG, by simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, hxw, hyw]⟩))
  have hcrossCard : #(w.biUnion C) ≤ k*c := by
    calc
      _ ≤ ∑ x ∈ w, #(C x) := card_biUnion_le
      _ ≤ ∑ _x ∈ w, c := sum_le_sum hC
      _ = _ := by simp [hw]
  have hTFw : (G.induce (w : Set V)).CliqueFree 3 :=
    (G.cliqueFree_induce_iff _ _).mpr hTF.cliqueFreeOn
  have hMantel : #(F w) ≤ k^2/4 := by
    have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) hTFw
    dsimp only at h
    have hk : Fintype.card (w : Set V) = k := by simpa using hw
    rw [hk] at h
    have hmod : (k % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
    norm_num [hmod] at h
    rw [G.card_filter_edgeFinset_toFinset_subset w]
    exact h.trans (Nat.div_le_div_right (Nat.sub_le _ _))
  have hupper : #(F t) ≤ #(F s) + (k*c) + k^2/4 := by
    have hu := (card_le_card hcover).trans (card_union_le _ _)
    have hb := card_union_le (F s) (F w)
    omega
  rw [hF, hF, hsset] at hupper
  have htSize : (t : Set V).ncard = n/2 := by simpa using htcard
  exact (hhalf (t : Set V) (by omega)).trans_le (Nat.mul_le_mul_left _ hupper)
