import OMAReductions.R_Erdos159_erdos_159_R2

/-!
A local sparse subset criterion. Charge the closed neighborhood of a block
to an independent set inside it. The block can be much smaller than the graph.
Only induced sets with large minimum degree need the structural hypothesis.
-/

namespace OMA.R_Erdos159_erdos_159_R2_H2_R2

open scoped Classical
open Finset SimpleGraph

private lemma pack {m : ℕ} (G : SimpleGraph (Fin m)) (D : ℝ)
    (blocks : ∀ S : Finset (Fin m), S.Nonempty →
      ∃ B ⊆ S, B.Nonempty ∧ ∃ I ⊆ B, G.IsIndepSet (I : Set (Fin m)) ∧
        (((S.filter fun y => y ∈ B ∨ ∃ x ∈ B, G.Adj x y)).card : ℝ) ≤ D * I.card)
    (S : Finset (Fin m)) :
    ∃ J ⊆ S, G.IsIndepSet (J : Set (Fin m)) ∧ (S.card : ℝ) ≤ D * J.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      exact ⟨∅, by simp⟩
    obtain ⟨B, hb, ⟨x,hx⟩, I, hi, hI, hc⟩ := blocks S h
    let C := (S.filter fun y => y ∈ B ∨ ∃ x ∈ B, G.Adj x y)
    let R := S \ C
    have hbc : B ⊆ C := fun y hy => mem_filter.mpr ⟨hb hy, Or.inl hy⟩
    have hrs : R ⊆ S := sdiff_subset
    have hlt : R ⊂ S :=
      ⟨hrs, fun he => (mem_sdiff.mp (he (hb hx))).2 (hbc hx)⟩
    obtain ⟨J,hj,hJ,cj⟩ := ih R hlt
    have dis : Disjoint I J := disjoint_left.mpr fun _ a b =>
      (mem_sdiff.mp (hj b)).2 (hbc (hi a))
    have cross : ∀ a ∈ I, ∀ b ∈ J, ¬ G.Adj a b := by
      intro a ha b hbj hab
      obtain ⟨bs,bc⟩ := mem_sdiff.mp (hj hbj)
      exact bc (mem_filter.mpr ⟨bs, Or.inr ⟨a, hi ha, hab⟩⟩)
    refine ⟨I ∪ J, union_subset (hi.trans hb) (hj.trans hrs), ?_, ?_⟩
    · rw [isIndepSet_iff, coe_union]
      intro a ha b hbj hab
      rcases ha with ha | ha <;> rcases hbj with hbj | hbj
      · exact hI ha hbj hab
      · exact cross a ha b hbj
      · exact fun e => cross b hbj a ha e.symm
      · exact hJ ha hbj hab
    · rw [card_union_of_disjoint dis, Nat.cast_add, mul_add]
      have hsum : S.card ≤ R.card + C.card := card_le_card_sdiff_add_card
      have hreal : (S.card : ℝ) ≤ R.card + (C.card : ℝ) := by exact_mod_cast hsum
      change (C.card : ℝ) ≤ _ at hc
      linarith

/-- Greedy independent set bound, by deleting a vertex and its neighbors. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (B : Finset (Fin m)) (k : ℕ),
    (∀ x ∈ B, (B.filter (G.Adj x)).card ≤ k) →
    ∃ I ⊆ B, G.IsIndepSet (I : Set (Fin m)) ∧ B.card ≤ (k + 1) * I.card

/-- Find a block with a small closed neighborhood relative to its size
and internal maximum degree. The ambient graph retains the original hub. -/
def H2 : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∃ v : Fin m, n < 2 * (univ.filter (G.Adj v)).card) →
      ∀ S : Finset (Fin m), S.Nonempty →
      (∀ x ∈ S, A * (n : ℝ) ^ (1 - ε) < ((S.filter (G.Adj x)).card : ℝ) + 1) →
      ∃ B ⊆ S, B.Nonempty ∧ ∃ k : ℕ,
        (∀ x ∈ B, (B.filter (G.Adj x)).card ≤ k) ∧
        (((S.filter fun y => y ∈ B ∨ ∃ x ∈ B, G.Adj x y)).card : ℝ) * (k + 1 : ℝ) ≤
          A * (n : ℝ) ^ (1 - ε) * B.card

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R2.H2 := by
  rintro greedy ⟨ε,A,he,ha,blocks⟩
  refine ⟨ε,A,he,ha,?_⟩
  intro n m G hn h4 h3 hbad hub
  let D := A * (n : ℝ) ^ (1 - ε)
  have ha0 : 0 < A := by linarith
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 ≤ D := by unfold D; positivity
  have localBound : ∀ S : Finset (Fin m), S.Nonempty →
      ∃ B ⊆ S, B.Nonempty ∧ ∃ I ⊆ B, G.IsIndepSet (I : Set (Fin m)) ∧
        (((S.filter fun y => y ∈ B ∨ ∃ x ∈ B, G.Adj x y)).card : ℝ) ≤ D * I.card := by
    intro S hs
    by_cases h : ∀ x ∈ S, D < ((S.filter (G.Adj x)).card : ℝ) + 1
    · obtain ⟨B,hb,hne,k,hk,hc⟩ := blocks n m G hn h4 h3 hbad hub S hs h
      obtain ⟨I,hi,hI,ci⟩ := greedy m G B k hk
      refine ⟨B,hb,hne,I,hi,hI,?_⟩
      have ci' : (B.card : ℝ) ≤ (k + 1 : ℝ) * I.card := by exact_mod_cast ci
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < k + 1 by positivity)
      exact hc.trans ((mul_le_mul_of_nonneg_left ci' hd).trans_eq (by ring))
    push Not at h
    obtain ⟨x,hx,hdeg⟩ := h
    refine ⟨{x}, singleton_subset_iff.mpr hx, singleton_nonempty _, {x}, le_rfl, by simp, ?_⟩
    have sub : (S.filter fun y => y ∈ ({x} : Finset (Fin m)) ∨ ∃ a ∈ ({x} : Finset (Fin m)), G.Adj a y) ⊆ insert x (S.filter (G.Adj x)) := by
      intro y hy
      simp only [mem_filter, mem_singleton, exists_eq_left] at hy
      exact mem_insert.mpr (hy.2.imp_right fun e => mem_filter.mpr ⟨hy.1,e⟩)
    simp only [card_singleton, Nat.cast_one, mul_one]
    exact le_trans (by exact_mod_cast (card_le_card sub).trans (card_insert_le _ _)) hdeg
  obtain ⟨J,_,hJ,cj⟩ := pack G D localBound univ
  have hj : J.card ≤ n := by
    by_contra! h
    obtain ⟨K,hk,ck⟩ := exists_subset_card_eq h.le
    apply hbad
    apply ((Gᶜ).not_cliqueFree_iff_top_isContained n).mp
    intro free
    have cl : Gᶜ.IsClique (J : Set (Fin m)) := by simpa only [isClique_compl] using hJ
    exact free K ⟨cl.subset hk,ck⟩
  rw [card_univ, Fintype.card_fin] at cj
  calc
    (m : ℝ) ≤ D * n := cj.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hd)
    _ = _ := by
      unfold D
      rw [show (2 : ℝ) - ε = (1 - ε) + 1 by ring, Real.rpow_add hn0, Real.rpow_one, mul_assoc]

end OMA.R_Erdos159_erdos_159_R2_H2_R2
