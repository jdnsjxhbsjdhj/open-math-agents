import OMAReductions.R_Erdos719_erdos_719_R1_H2_R1

/-!
A packing-cover reduction on the family of simplices. A private face allows
peeling a closed neighbourhood, while a face forced in maximum packings
allows peeling its star. Both operations work on arbitrary subfamilies.
-/
namespace OMA.R_Erdos719_erdos_719_R1_H2_R1_H2_R1

open Finset

variable {n : ℕ}

/-- The intersecting case, requiring only the weaker r-face bound. -/
def H1 : Prop :=
  ∀ (m r : ℕ), 3 ≤ r → ∀ F : Finset (Finset (Fin m)), F.IsUniform (r+1) →
    (∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint (A.powersetCard r) (B.powersetCard r)) →
    ∃ C : Finset (Finset (Fin m)), (∀ S ∈ F, ∃ e ∈ C, e ∈ S.powersetCard r) ∧ C.card ≤ r

/-- Cover the residual family. Each face repeats and each can be avoided
without decreasing the packing number. -/
def H2 : Prop :=
  ∀ (m r : ℕ), 3 ≤ r → ∀ F : Finset (Finset (Fin m)), F.IsUniform (r+1) →
    (∃ A ∈ F, ∃ B ∈ F, Disjoint (A.powersetCard r) (B.powersetCard r)) →
    (∀ A ∈ F, ∀ e ∈ A.powersetCard r, ∃ B ∈ F, B ≠ A ∧ e ∈ B.powersetCard r) →
    (∀ e : Finset (Fin m), ∀ P : Finset (Finset (Fin m)),
      (P ⊆ F ∧ (P : Set (Finset (Fin m))).PairwiseDisjoint (fun S => S.powersetCard r)) →
      ∃ Q : Finset (Finset (Fin m)),
        (Q ⊆ F ∧ (Q : Set (Finset (Fin m))).PairwiseDisjoint (fun S => S.powersetCard r)) ∧
        P.card ≤ Q.card ∧ ∀ S ∈ Q, e ∉ S.powersetCard r) →
    ∃ P C : Finset (Finset (Fin m)),
      (P ⊆ F ∧ (P : Set (Finset (Fin m))).PairwiseDisjoint (fun S => S.powersetCard r)) ∧
      (∀ S ∈ F, ∃ e ∈ C, e ∈ S.powersetCard r) ∧ C.card ≤ r * P.card

lemma cover (h₁ : H1) (h₂ : H2) (r : ℕ) (hr : 3 ≤ r)
    (F : Finset (Finset (Fin n))) (hu : F.IsUniform (r+1)) :
    ∃ P C : Finset (Finset (Fin n)),
      (P ⊆ F ∧ (P : Set (Finset (Fin n))).PairwiseDisjoint (fun S => S.powersetCard r)) ∧
      (∀ S ∈ F, ∃ e ∈ C, e ∈ S.powersetCard r) ∧ C.card ≤ r * P.card := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hn : F.Nonempty
    · obtain ⟨A,hA⟩ := hn
      by_cases hi : ∀ X ∈ F, ∀ Y ∈ F, ¬ Disjoint (X.powersetCard r) (Y.powersetCard r)
      · obtain ⟨C,hC,hc⟩ := h₁ n r hr F hu hi
        exact ⟨{A}, C, ⟨by simpa using hA, by simp⟩, hC, by simpa using hc⟩
      push Not at hi
      by_cases hd : ∀ X ∈ F, ∀ e ∈ X.powersetCard r, ∃ Y ∈ F, Y ≠ X ∧ e ∈ Y.powersetCard r
      · by_contra fail
        apply fail
        apply h₂ n r hr F hu hi hd
        intro e P hp
        by_contra hbad
        let G := F.filter fun S => e ∉ S.powersetCard r
        have sub := filter_subset (fun S => e ∉ S.powersetCard r) F
        have smaller (Q : Finset (Finset (Fin n))) (hq : (Q ⊆ G ∧ (Q : Set (Finset (Fin n))).PairwiseDisjoint (fun S => S.powersetCard r))) : Q.card < P.card := by
          by_contra! hh
          exact hbad ⟨Q, ⟨hq.1.trans sub,hq.2⟩, hh, fun S hs => (mem_filter.mp (hq.1 hs)).2⟩
        have strict : G ⊂ F := by
          refine ⟨sub, fun back => ?_⟩
          exact (lt_irrefl _) (smaller P ⟨hp.1.trans back,hp.2⟩)
        obtain ⟨Q,C,hq,hC,hc⟩ := ih G strict (fun S hs => hu S (sub hs))
        apply fail
        refine ⟨P,insert e C,hp,?_,?_⟩
        · intro S hs
          by_cases he : e ∈ S.powersetCard r
          · exact ⟨e,mem_insert_self _ _,he⟩
          obtain ⟨f,hf,ht⟩ := hC S (mem_filter.mpr ⟨hs,he⟩)
          exact ⟨f,mem_insert_of_mem hf,ht⟩
        · have hm := Nat.mul_le_mul_left r (Nat.succ_le_of_lt (smaller Q hq))
          rw [Nat.mul_succ] at hm
          have := card_insert_le e C
          omega
      push Not at hd
      obtain ⟨X,hx,e,he,unique⟩ := hd
      let E := X.powersetCard r
      let G := F.filter fun S => Disjoint E (S.powersetCard r)
      have sub : G ⊆ F := filter_subset _ _
      have out : X ∉ G := fun h => disjoint_left.mp (mem_filter.mp h).2 he he
      obtain ⟨P,C,hp,hC,hc⟩ := ih G ⟨sub,fun back => out (back hx)⟩
        (fun S hs => hu S (sub hs))
      have size : (E.erase e).card = r := by
        rw [card_erase_of_mem he]
        simp [E,card_powersetCard,hu X hx]
      refine ⟨insert X P,C ∪ E.erase e,⟨insert_subset hx (hp.1.trans sub),?_⟩,?_,?_⟩
      · have sep (S) (hs : S ∈ P) : Disjoint E (S.powersetCard r) :=
          (mem_filter.mp (hp.1 hs)).2
        intro S hs T ht ne
        rcases mem_insert.mp hs with rfl | hsp <;> rcases mem_insert.mp ht with rfl | htp
        · exact (ne rfl).elim
        · exact sep _ htp
        · exact (sep _ hsp).symm
        · exact hp.2 hsp htp ne
      · intro S hs
        by_cases d : Disjoint E (S.powersetCard r)
        · obtain ⟨f,hf,ht⟩ := hC S (mem_filter.mpr ⟨hs,d⟩)
          exact ⟨f,mem_union_left _ hf,ht⟩
        by_cases eq : S = X
        · subst S
          obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (E.erase e).card by omega)
          exact ⟨f,mem_union_right _ hf,(mem_erase.mp hf).2⟩
        obtain ⟨f,hf,ht⟩ := not_disjoint_iff.mp d
        exact ⟨f,mem_union_right _ (mem_erase.mpr ⟨fun h => unique S hs eq (h ▸ ht),hf⟩),ht⟩
      · rw [card_insert_of_notMem (fun h => out (hp.1 h)), Nat.mul_succ]
        exact (card_union_le _ _).trans (Nat.add_le_add hc size.le)
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨∅,∅,by simp⟩

theorem main : H1 → H2 → OMA.R_Erdos719_erdos_719_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ m r hr H hu _
  let F := (univ : Finset (Finset (Fin m))).filter fun S =>
    S.card = r+1 ∧ S.powersetCard r ⊆ H
  obtain ⟨P,C,hp,hC,hc⟩ := cover h₁ h₂ r hr F (fun S hs => (mem_filter.mp hs).2.1)
  refine ⟨P,fun S hs => (mem_filter.mp (hp.1 hs)).2,hp.2,?_⟩
  have free : ¬ (H \ C).ContainsCompleteHypergraph r (r+1) := by
    rintro ⟨S,hS,hin⟩
    obtain ⟨e,he,hes⟩ := hC S (mem_filter.mpr ⟨mem_univ _,hS,hin.trans sdiff_subset⟩)
    exact (mem_sdiff.mp (hin hes)).2 he
  have bound : (H \ C).card ≤ Hypergraph.cliqueExtremalNumber m r (r+1) := by
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    apply le_sup (f := Finset.card)
    simp only [mem_filter, mem_powerset]
    refine ⟨fun e he => ?_, free⟩
    exact mem_powersetCard.mpr ⟨subset_univ _,hu e (mem_sdiff.mp he).1⟩
  exact (card_le_card_sdiff_add_card (s := H) (t := C)).trans (Nat.add_le_add bound hc)

end OMA.R_Erdos719_erdos_719_R1_H2_R1_H2_R1
