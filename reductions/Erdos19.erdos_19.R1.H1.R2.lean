import OMAReductions.R_Erdos19_erdos_19_R1

/-!
Complete a linear packing by adding uncovered pairs. The remaining problem
asks for a cover by partial parallel classes of a pairwise balanced design.
Classes may overlap as families, since each block can select any witness.
We retain a two-point block with at least n neighbours.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R2
open Finset

def H1 : Prop := ∀ (n : ℕ) (K : Finset (Finset (Fin n))),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    ∃ D : Finset (Finset (Fin n)), K ⊆ D ∧
      (∀ A ∈ D, 2 ≤ A.card) ∧
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) ∧
      (∀ x y : Fin n, x ≠ y → ∃ A ∈ D, x ∈ A ∧ y ∈ A)

def H2 : Prop := ∀ (n : ℕ) (D : Finset (Finset (Fin n))), 4 < n →
    (∀ A ∈ D, 2 ≤ A.card) →
    (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ x y : Fin n, x ≠ y → ∃ A ∈ D, x ∈ A ∧ y ∈ A) →
    (∃ T ∈ D, T.card = 2 ∧ n ≤ ((D.erase T).filter fun A => (T ∩ A).Nonempty).card) →
    3 ≤ (D.filter fun A => 3 ≤ A.card).card →
    (¬ ∃ e : Fin n ≃ Fin n, ∀ A ∈ D.image (Finset.map e.toEmbedding),
      3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r) →
    ∃ P : Fin n → Finset (Finset (Fin n)), (∀ A ∈ D, ∃ i, A ∈ P i) ∧
      ∀ i, ∀ A ∈ P i, ∀ B ∈ P i, A ≠ B → Disjoint A B

theorem completion : H1 := by
  classical
  intro n K sz lin
  let C := (univ : Finset (Finset (Finset (Fin n)))).filter fun D =>
    K ⊆ D ∧ (∀ A ∈ D, 2 ≤ A.card) ∧
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1)
  have hk : K ∈ C := mem_filter.mpr ⟨mem_univ _,Subset.rfl,sz,lin⟩
  obtain ⟨D,hd,mx⟩ := exists_max_image C Finset.card ⟨K,hk⟩
  obtain ⟨sub,size,linear⟩ := (mem_filter.mp hd).2
  refine ⟨D,sub,size,linear,?_⟩
  intro x y ne
  by_contra missing
  let T : Finset (Fin n) := {x,y}
  have tx : x ∈ T := by simp [T]
  have ty : y ∈ T := by simp [T]
  have nt : T ∉ D := fun h => missing ⟨T,h,tx,ty⟩
  have small (A : Finset (Fin n)) (ha : A ∈ D) : (T ∩ A).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ah b bh
    obtain ⟨at',aa⟩ := mem_inter.mp ah
    obtain ⟨bt,ba⟩ := mem_inter.mp bh
    simp only [T,mem_insert,mem_singleton] at at' bt
    rcases at' with rfl | rfl <;> rcases bt with rfl | rfl
    · rfl
    · exact False.elim (missing ⟨A,ha,aa,ba⟩)
    · exact False.elim (missing ⟨A,ha,ba,aa⟩)
    · rfl
  have bigger : insert T D ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _,Subset.trans sub (subset_insert _ _),?_,?_⟩
    · intro A ha
      rcases mem_insert.mp ha with rfl | h
      · exact one_lt_card.mpr ⟨x,tx,y,ty,ne⟩
      · exact size A h
    · intro A ha B hb diff
      rcases mem_insert.mp ha with rfl | a <;> rcases mem_insert.mp hb with rfl | b
      · exact False.elim (diff rfl)
      · exact small _ b
      · rw [inter_comm]
        exact small _ a
      · exact linear A a B b diff
  have h := mx _ bigger
  rw [card_insert_of_notMem nt] at h
  omega

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1.H1 := by
  intro complete resolve n K hn pair sz lin deg many obstruction
  obtain ⟨D,sub,size,linear,cover⟩ := complete n K sz lin
  obtain ⟨T,ht,two⟩ := pair
  have bound : n ≤ ((D.erase T).filter fun A => (T ∩ A).Nonempty).card := by
    apply (deg T ht).trans
    apply card_le_card
    intro A ha
    obtain ⟨h,m⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp h).1,sub (mem_erase.mp h).2⟩,m⟩
  obtain ⟨P,cov,dis⟩ := resolve n D hn size linear cover ⟨T,sub ht,two,bound⟩
    (many.trans (card_le_card (filter_subset_filter _ sub))) (by
      rintro ⟨e,h⟩
      exact obstruction ⟨e,fun A ha => h A (image_mono (Finset.map e.toEmbedding) sub ha)⟩)
  have pick (A : K) : ∃ i, A.val ∈ P i := cov _ (sub A.property)
  choose c hc using pick
  refine ⟨c,?_⟩
  rintro A B ne ⟨x,hx⟩ eq
  have hb := hc B
  rw [← eq] at hb
  exact disjoint_left.mp (dis _ _ (hc A) _ hb (fun h => ne (Subtype.ext h)))
    (mem_inter.mp hx).1 (mem_inter.mp hx).2

end OMA.R_Erdos19_erdos_19_R1_H1_R2
