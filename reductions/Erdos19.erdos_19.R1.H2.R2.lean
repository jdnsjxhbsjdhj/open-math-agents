import OMAReductions.R_Erdos19_erdos_19_R1

/-!
Maximize total incidence while retaining distinct supersets of the original
supports. The uncovered pairs then form a triangle-free graph, and each
support dominates the graph of covered pairs. H1 is Mantel's bound in
ordered-pair form, using linearity to count covered pairs without repetition.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H2_R2

def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ T : Finset (Fin n), T.card = 3 → ∃ B ∈ L, 1 < (T ∩ B).card) →
    n * (n - 2) ≤ 2 * ∑ A ∈ L, A.card * (A.card - 1)

def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))), 9 < n →
    (∀ A ∈ L, 3 ≤ A.card) →
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ T : Finset (Fin n), T.card = 3 → ∃ B ∈ L, 1 < (T ∩ B).card) →
    (∀ A ∈ L, ∀ x : Fin n, x ∉ A → ∃ B ∈ L, x ∈ B ∧ (A ∩ B).Nonempty) →
    n * (n - 2) ≤ 2 * ∑ A ∈ L, A.card * (A.card - 1) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1.H2 := by
  intro mantel color n r K hr hn _ sz lin _ _ _
  classical
  let valid (L : Finset (Finset (Fin n))) : Prop :=
    (∀ A ∈ L, 3 ≤ A.card) ∧
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) ∧
    ∃ f : K → Finset (Fin n), Function.Injective f ∧ ∀ A : K, f A ∈ L ∧ A.val ⊆ f A
  let pool := univ.filter valid
  have start : K ∈ pool := mem_filter.mpr ⟨mem_univ _,
    fun A ha => hr.trans (sz A ha), lin, Subtype.val, Subtype.val_injective,
    fun A => ⟨A.property,Subset.rfl⟩⟩
  obtain ⟨L,hL,maximal⟩ := exists_max_image pool
    (fun J => ∑ A ∈ J, A.card) ⟨K,start⟩
  obtain ⟨size,line,f,inj,extn⟩ := (mem_filter.mp hL).2
  have add (J : Finset (Finset (Fin n))) (sub : J ⊆ L)
      (T : Finset (Fin n)) (ht : 3 ≤ T.card)
      (ok : ∀ B ∈ J, (T ∩ B).card ≤ 1)
      (g : K → Finset (Fin n)) (gi : Function.Injective g)
      (ge : ∀ A : K, g A ∈ insert T J ∧ A.val ⊆ g A) :
      T.card + ∑ A ∈ J, A.card ≤ ∑ A ∈ L, A.card := by
    have fresh : T ∉ J := by
      intro h
      have := ok T h
      rw [inter_self] at this
      omega
    rw [← sum_insert fresh]
    apply maximal
    refine mem_filter.mpr ⟨mem_univ _,?_,?_,g,gi,ge⟩
    · intro A ha
      rcases mem_insert.mp ha with rfl | hj
      · exact ht
      · exact size A (sub hj)
    · intro A ha B hb ne
      rcases mem_insert.mp ha with rfl | a <;> rcases mem_insert.mp hb with rfl | b
      · exact (ne rfl).elim
      · exact ok B b
      · rw [inter_comm]
        exact ok A a
      · exact line A (sub a) B (sub b) ne
  have triples (T : Finset (Fin n)) (ht : T.card = 3) :
      ∃ B ∈ L, 1 < (T ∩ B).card := by
    by_contra! miss
    have := add L Subset.rfl T ht.ge miss f inj
      (fun A => ⟨mem_insert_of_mem (extn A).1,(extn A).2⟩)
    omega
  have dom (A : Finset (Fin n)) (ha : A ∈ L) (x : Fin n) (hx : x ∉ A) :
      ∃ B ∈ L, x ∈ B ∧ (A ∩ B).Nonempty := by
    by_contra miss
    let T := insert x A
    have tc : T.card = A.card + 1 := card_insert_of_notMem hx
    have ok (B : Finset (Fin n)) (hb : B ∈ L.erase A) : (T ∩ B).card ≤ 1 := by
      obtain ⟨ne,b⟩ := mem_erase.mp hb
      by_cases xb : x ∈ B
      · apply le_trans (card_le_card (t := {x}) ?_) (card_singleton x).le
        intro y hy
        obtain ⟨yt,yb⟩ := mem_inter.mp hy
        rcases mem_insert.mp yt with eq | ya
        · exact mem_singleton.mpr eq
        · exact (miss ⟨B,b,xb,y,mem_inter.mpr ⟨ya,yb⟩⟩).elim
      · apply le_trans (card_le_card ?_) (line A ha B b ne.symm)
        intro y hy
        obtain ⟨yt,yb⟩ := mem_inter.mp hy
        exact mem_inter.mpr ⟨(mem_insert.mp yt).resolve_left (fun e => xb (e ▸ yb)),yb⟩
    have fresh : T ∉ L.erase A := by
      intro h
      have := ok T h
      rw [inter_self] at this
      have := size A ha
      omega
    let g (U : K) := if f U = A then T else f U
    have recover (U : K) : (if g U = T then A else g U) = f U := by
      by_cases h : f U = A
      · simp [g,h]
      · have ne : f U ≠ T := fun e => fresh (e ▸ mem_erase.mpr ⟨h,(extn U).1⟩)
        simp [g,h,ne]
    have gi : Function.Injective g := by
      intro U V eq
      apply inj
      rw [← recover U,← recover V,eq]
    have ge (U : K) : g U ∈ insert T (L.erase A) ∧ U.val ⊆ g U := by
      obtain ⟨hu,su⟩ := extn U
      unfold g
      split
      next e =>
        rw [e] at su
        exact ⟨mem_insert_self _ _,su.trans (subset_insert _ _)⟩
      next e => exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨e,hu⟩),su⟩
    have bound := add _ (erase_subset A L) T (by have := size A ha; omega) ok g gi ge
    have total := add_sum_erase L (fun U => U.card) ha
    omega
  obtain ⟨c,hc⟩ := color n L (by nlinarith) size line triples dom (mantel n L line triples)
  let F (A : K) : L := ⟨f A,(extn A).1⟩
  refine ⟨fun A => c (F A),?_⟩
  rintro A B ne ⟨x,hx⟩
  exact hc _ _ (fun e => ne (inj (congrArg Subtype.val e)))
    ⟨x,mem_inter.mpr ⟨(extn A).2 (mem_inter.mp hx).1,(extn B).2 (mem_inter.mp hx).2⟩⟩

end OMA.R_Erdos19_erdos_19_R1_H2_R2
