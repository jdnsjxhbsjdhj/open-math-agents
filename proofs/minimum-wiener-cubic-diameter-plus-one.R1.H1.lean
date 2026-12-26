import OMAReductions.R_minimum_wiener_cubic_diameter_plus_one_R1

-- Credit: @zebramaster
-- Finite case of Question 7.1, arXiv:2612.04745.
-- Neighbors contribute one, all other distinct vertices at least two.
-- K₃,₃, the eight-vertex Möbius ladder, and the Petersen graph attain this bound.

namespace WienerSmall
open OMA.S_minimum_wiener_cubic_diameter_plus_one
open SimpleGraph Finset
open scoped Classical

private def good {n : ℕ} (s : Fin n → Finset (Fin n)) : Prop :=
  (∀ i, (s i).card = 3 ∧ i ∉ s i) ∧
  (∀ i j, j ∈ s i → i ∈ s j) ∧
  ∀ i j, i = j ∨ j ∈ s i ∨ ∃ k, k ∈ s i ∧ j ∈ s k

private lemma row {n : ℕ} (G : SimpleGraph (Fin n)) (hc : ConnCubic G) (i : Fin n) :
    (∑ j, (G.dist i j + (if G.Adj i j then 1 else 0) + (if j = i then 2 else 0))) =
      (∑ j, G.dist i j) + 3 + 2 := by
  classical
  have he : (univ.filter (G.Adj i)).card = 3 := by
    have ht : univ.filter (G.Adj i) = G.neighborFinset i := by ext; simp
    rw [ht, card_neighborFinset_eq_degree]
    exact hc.2 i
  simp only [sum_add_distrib, sum_boole, he]
  simp

private lemma realize {n : ℕ} [NeZero n] [Nontrivial (Fin n)]
    (s : Fin n → Finset (Fin n)) (hs : good s) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧
      (∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) ∧ G.diam ≤ D n + 1 := by
  classical
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => j ∈ s i
      symm := ⟨fun i j h => hs.2.1 i j h⟩
      loopless := ⟨fun i => (hs.1 i).2⟩ }
  have hd : G.ediam ≤ 2 := by
    apply ediam_le_of_edist_le
    intro i j
    rcases hs.2.2 i j with e | h | ⟨k, h, h'⟩
    · subst j; simp
    · have ha : G.Adj i j := h
      rw [edist_eq_one_iff_adj.mpr ha]
      norm_num
    · have ha : G.Adj i k := h
      have hb : G.Adj k j := h'
      apply le_trans (G.edist_triangle (v := k))
      rw [edist_eq_one_iff_adj.mpr ha, edist_eq_one_iff_adj.mpr hb]
      norm_num
  have hfin : G.ediam ≠ ⊤ := ne_of_lt (hd.trans_lt (ENat.natCast_lt_top 2))
  have hg : ConnCubic G := by
    refine ⟨connected_of_ediam_ne_top hfin, fun i => ?_⟩
    rw [← card_neighborFinset_eq_degree]
    refine Eq.trans (congrArg Finset.card ?_) (hs.1 i).1
    ext j
    rw [mem_neighborFinset]
  have h2 : G.diam ≤ 2 := by
    simpa [SimpleGraph.diam] using ENat.toNat_le_toNat hd (by simp)
  refine ⟨G, hg, ?_, ?_⟩
  · intro H hh
    apply Nat.div_le_div_right
    apply sum_le_sum
    intro i _
    suffices he : (∑ j, G.dist i j) + 3 + 2 ≤ (∑ j, H.dist i j) + 3 + 2 by omega
    rw [← row G hg i, ← row H hh i]
    apply sum_le_sum
    intro j _
    by_cases he : j = i
    · subst j; simp
    have hG : G.dist i j ≤ 2 := (dist_le_diam hfin).trans h2
    have hH : H.dist i j ≠ 0 := fun h => he (hh.1.dist_eq_zero_iff.mp h).symm
    have lo : 2 ≤ H.dist i j + (if H.Adj i j then 1 else 0) := by
      split
      · omega
      · rename_i hn
        have : H.dist i j ≠ 1 := mt dist_eq_one_iff_adj.mp hn
        omega
    apply Nat.add_le_add_right
    apply le_trans _ lo
    split
    · rename_i ha
      rw [dist_eq_one_iff_adj.mpr ha]
    · omega
  · have hD : 1 ≤ D n := by
      apply le_csInf (show {d | ∃ H : SimpleGraph (Fin n), ConnCubic H ∧ H.diam = d}.Nonempty
        from ⟨G.diam, G, hg, rfl⟩)
      rintro _ ⟨H, hh, rfl⟩
      exact Nat.one_le_iff_ne_zero.mpr
        (diam_ne_zero_of_ediam_ne_top (connected_iff_ediam_ne_top.mp hh.1))
    omega
end WienerSmall

open WienerSmall

theorem OMA.solution : OMA.R_minimum_wiener_cubic_diameter_plus_one_R1.H1 := by
  intro n hn hlo hhi
  have h : n = 6 ∨ n = 8 ∨ n = 10 := by obtain ⟨k,hk⟩ := hn; omega
  rcases h with rfl | rfl | rfl
  · exact realize ![{3,4,5}, {3,4,5}, {3,4,5}, {0,1,2}, {0,1,2}, {0,1,2}] (by
      unfold good; decide +kernel)
  · exact realize ![{1,4,7}, {0,2,5}, {1,3,6}, {2,4,7},
      {0,3,5}, {1,4,6}, {2,5,7}, {0,3,6}] (by unfold good; decide +kernel)
  · exact realize ![{1,4,5}, {0,2,6}, {1,3,7}, {2,4,8}, {0,3,9},
      {0,7,8}, {1,8,9}, {2,5,9}, {3,5,6}, {4,6,7}] (by unfold good; decide +kernel)
