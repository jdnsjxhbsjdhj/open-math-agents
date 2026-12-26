import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2
-- Credit: @winsid96

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2

open Finset

/-!
Delete the eleven lines through point nine. The remaining 100 rows
miss that point and meet pairwise exactly once. For x other than nine,
the deleted line through x is the complement of the other points
joined to x by a surviving row. Repeated copies collapse by image.

In this smaller search the 37 three-secants and 68 one-secants need
no labels. Only the six designated rows carry the prescribed layout.
-/

/-- Exclude the 100-row configuration by testing the reconstructed traces. -/
def H1 : Prop :=
  let P := Fin 19 ⊕ Fin 92
  let o : P := .inl 9
  let fill (Q : Fin 100 → P → Bool) (x : P) :=
    univ \ ((univ.filter fun a => Q a x = true).biUnion
      (fun a => (univ.filter fun p => Q a p = true).erase x))
  let blocks (Q : Fin 100 → P → Bool) := (univ.erase o).image (fill Q)
  let Index (Q : Fin 100 → P → Bool) := Fin 100 ⊕ ↥(blocks Q)
  let full (Q : Fin 100 → P → Bool) (b : Index Q) (p : P) : Bool :=
    match b with
    | .inl a => Q a p
    | .inr s => decide (p ∈ s.val)
  let valid (Q : Fin 100 → P → Bool) :=
    (∀ a, Q a o = false) ∧
    (∀ a, (univ.filter fun p => Q a p = true).card = 11) ∧
    ∀ a b, a ≠ b → ∃! p, Q a p = true ∧ Q b p = true
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [3, 4], [1, 5], [2, 3, 5], [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  ¬ ∃ Q : Fin 100 → P → Bool, valid Q ∧
    (let tr (a : Index Q) :=
       (univ.filter fun p : Fin 19 => full Q a (.inl p) = true).card
     (∀ a, tr a = 1 ∨ tr a = 3 ∨ tr a = 5) ∧
     (∀ a, tr a = 3 →
       (univ.filter fun p : Fin 9 =>
         full Q a (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2) ∧
     ∃ h : Fin 6 → Index Q, Function.Injective h ∧ (∀ i, tr (h i) = 5) ∧
       ∀ p : Fin 19, (univ.filter fun a => full Q (h a) (.inl p) = true) = layout p)

/-- The deletion and reconstruction lemma needs no trace or weight assumptions. -/
def H2 : Prop :=
  let P := Fin 19 ⊕ Fin 92
  let o : P := .inl 9
  let fill (Q : Fin 100 → P → Bool) (x : P) :=
    univ \ ((univ.filter fun a => Q a x = true).biUnion
      (fun a => (univ.filter fun p => Q a p = true).erase x))
  let blocks (Q : Fin 100 → P → Bool) := (univ.erase o).image (fill Q)
  let Index (Q : Fin 100 → P → Bool) := Fin 100 ⊕ ↥(blocks Q)
  let full (Q : Fin 100 → P → Bool) (b : Index Q) (p : P) : Bool :=
    match b with
    | .inl a => Q a p
    | .inr s => decide (p ∈ s.val)
  let valid (Q : Fin 100 → P → Bool) :=
    (∀ a, Q a o = false) ∧
    (∀ a, (univ.filter fun p => Q a p = true).card = 11) ∧
    ∀ a b, a ≠ b → ∃! p, Q a p = true ∧ Q b p = true
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  ∀ M : R → P → Bool,
    (∀ a, (univ.filter fun p => M a p = true).card = 11) →
    (∀ p q, p ≠ q → ∃! a, M a p = true ∧ M a q = true) →
    ∃ Q : Fin 100 → P → Bool, valid Q ∧
      ∃ e : R ≃ Index Q, ∀ a p, full Q (e a) p = M a p

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  rintro ban extract ⟨M,⟨size,_,_,pair,five,three,one,_,_⟩,cols,cap⟩
  obtain ⟨Q,h,e,eq⟩ := extract M size pair
  apply ban
  refine ⟨Q,h,?_,?_,fun i => e (.inl i),fun _ _ t => Sum.inl.inj (e.injective t),?_,?_⟩
  · intro a
    obtain ⟨r,rfl⟩ := e.surjective a
    simp only [eq]
    rcases r with i|i|i
    · exact .inr (.inr (five i))
    · exact .inr (.inl (three i))
    · exact .inl (one i)
  · intro a
    obtain ⟨r,rfl⟩ := e.surjective a
    simp only [eq]
    rcases r with i|i|i
    · rw [five]
      intro t
      contradiction
    · exact fun _ => cap i
    · rw [one]
      intro t
      contradiction
  · intro i
    simp only [eq]
    exact five i
  · intro p
    simp only [eq]
    exact cols p

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2
