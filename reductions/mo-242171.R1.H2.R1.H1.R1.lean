import OMAReductions.R_mo_242171_R1_H2_R1
import Mathlib

/-!
# Decompose the six-label ordering problem by strong components
The finite orientation obligation H1 admits a direct proof for transitive tournaments:
the number of predecessors gives a strictly increasing, bijective rank along every arrow.
The remaining tournaments contain a directed triangle; split according to largest strongly
connected component size. This separates the original finite problem into three genuine
structural subproblems. The off-diagonal relation is used because H1 imposes no loop condition.

Credit: the parent reduction by @GooDgRaF, which introduces the six-label finite obligation
and notes previous exhaustive computations. The structural decomposition here is a means
of separating those finite obligations for verification.
-/

namespace OMA.R_mo_242171_R1_H2_R1_H1_R1

private theorem transitiveOrder (D : Fin 6 → Fin 6 → Prop)
    (anti : ∀ i j, i ≠ j → (D i j ↔ ¬ D j i))
    (noTri : ¬ ∃ a b c : Fin 6, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      D a b ∧ D b c ∧ D c a) :
    ∃ e : Equiv.Perm (Fin 6), ∀ i j, i ≠ j → (D i j ↔ e i < e j) := by
  classical
  let R : Fin 6 → Fin 6 → Prop := fun i j => i ≠ j ∧ D i j
  have htrans : ∀ a b c, R a b → R b c → R a c := by
    intro a b c hab hbc
    have hac : a ≠ c := by
      intro eq; subst c
      exact (anti a b hab.1 |>.mp hab.2) hbc.2
    refine ⟨hac,?_⟩
    by_contra hn
    have hca := (anti c a hac.symm).mpr hn
    exact noTri ⟨a,b,c,hab.1,hbc.1,hac.symm,hab.2,hbc.2,hca⟩
  let pred (i : Fin 6) : Finset (Fin 6) := Finset.univ.filter fun j => R j i
  have hp (i j : Fin 6) : j ∈ pred i ↔ R j i := by simp [pred]
  have hlt (i : Fin 6) : (pred i).card < 6 := by
    have hsub : pred i ⊆ Finset.univ.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨((hp i j).mp hj).1,Finset.mem_univ _⟩
    have hh := Finset.card_le_card hsub
    simp at hh
    omega
  let r (i : Fin 6) : Fin 6 := ⟨(pred i).card,hlt i⟩
  have hinc (i j : Fin 6) (h : R i j) : r i < r j := by
    have hs : pred i ⊆ pred j := by
      intro x hx
      exact (hp j x).mpr (htrans x i j ((hp i x).mp hx) h)
    have hne : pred i ≠ pred j := by
      intro e
      have hi : i ∈ pred j := (hp j i).mpr h
      rw [← e] at hi
      exact ((hp i i).mp hi).1 rfl
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩)
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hn
    by_cases hD : D i j
    · exact (ne_of_lt (hinc i j ⟨hn,hD⟩)) hij
    · have hn' : i ≠ j := hn
      exact (ne_of_gt (hinc j i ⟨hn'.symm,(anti j i hn'.symm).mpr hD⟩)) hij
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e,?_⟩
  intro i j hij
  constructor
  · intro h
    exact hinc i j ⟨hij,h⟩
  · intro h
    by_contra hn
    exact (not_lt_of_ge (hinc j i ⟨hij.symm,(anti j i hij.symm).mpr hn⟩).le) h

/-- Nontransitive tournaments in which no strong component has more than four labels. -/
def H1 : Prop :=
  ∀ (F : Set (Fin 6 → Bool)) (D : Fin 6 → Fin 6 → Prop),
    (∀ i j, i ≠ j → (D i j ↔ ¬ D j i)) →
    (∀ r ∈ F, ∀ s ∈ F, ∀ i j k l : Fin 6,
      r i = true → s i = false → r j = false → s j = true →
      r k = true → s k = false → r l = false → s l = true →
      (D i j ↔ D k l)) →
    (∃ a b c : Fin 6, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ D a b ∧ D b c ∧ D c a) →
    (let R := fun i j : Fin 6 => i ≠ j ∧ D i j
     ∀ i : Fin 6, {j | Relation.ReflTransGen R i j ∧ Relation.ReflTransGen R j i}.ncard ≤ 4) →
    ∃ e : Fin 6 ≃ Fin 6, ∀ r ∈ F, ∀ s ∈ F, ∀ i j k l : Fin 6,
      r i = true → s i = false → r j = false → s j = true →
      r k = true → s k = false → r l = false → s l = true →
      (e i < e j ↔ e k < e l)

/-- Tournaments with a strong component of size five but no component of size six. -/
def H2 : Prop :=
  ∀ (F : Set (Fin 6 → Bool)) (D : Fin 6 → Fin 6 → Prop),
    (∀ i j, i ≠ j → (D i j ↔ ¬ D j i)) →
    (∀ r ∈ F, ∀ s ∈ F, ∀ i j k l : Fin 6,
      r i = true → s i = false → r j = false → s j = true →
      r k = true → s k = false → r l = false → s l = true →
      (D i j ↔ D k l)) →
    (let R := fun i j : Fin 6 => i ≠ j ∧ D i j
     let C := fun i : Fin 6 => {j | Relation.ReflTransGen R i j ∧ Relation.ReflTransGen R j i}.ncard
     (∀ i, C i ≤ 5) ∧ ∃ i, C i = 5) →
    ∃ e : Fin 6 ≃ Fin 6, ∀ r ∈ F, ∀ s ∈ F, ∀ i j k l : Fin 6,
      r i = true → s i = false → r j = false → s j = true →
      r k = true → s k = false → r l = false → s l = true →
      (e i < e j ↔ e k < e l)

/-- Strongly connected tournaments (one strong component of size six). -/
def H3 : Prop :=
  ∀ (F : Set (Fin 6 → Bool)) (D : Fin 6 → Fin 6 → Prop),
    (∀ i j, i ≠ j → (D i j ↔ ¬ D j i)) →
    (∀ r ∈ F, ∀ s ∈ F, ∀ i j k l : Fin 6,
      r i = true → s i = false → r j = false → s j = true →
      r k = true → s k = false → r l = false → s l = true →
      (D i j ↔ D k l)) →
    (let R := fun i j : Fin 6 => i ≠ j ∧ D i j
     ∃ i : Fin 6, {j | Relation.ReflTransGen R i j ∧ Relation.ReflTransGen R j i}.ncard = 6) →
    ∃ e : Fin 6 ≃ Fin 6, ∀ r ∈ F, ∀ s ∈ F, ∀ i j k l : Fin 6,
      r i = true → s i = false → r j = false → s j = true →
      r k = true → s k = false → r l = false → s l = true →
      (e i < e j ↔ e k < e l)

theorem main : H1 → H2 → H3 → OMA.R_mo_242171_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 F D anti hF
  by_cases tri : ∃ a b c : Fin 6, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      D a b ∧ D b c ∧ D c a
  · let R := fun i j : Fin 6 => i ≠ j ∧ D i j
    let C := fun i : Fin 6 => {j | Relation.ReflTransGen R i j ∧ Relation.ReflTransGen R j i}.ncard
    have hbound (i : Fin 6) : C i ≤ 6 := by
      simpa [C,Nat.card_eq_fintype_card] using
        (Set.ncard_le_card {j | Relation.ReflTransGen R i j ∧ Relation.ReflTransGen R j i})
    by_cases h6 : ∃ i : Fin 6, C i = 6
    · exact h3 F D anti hF h6
    by_cases h4 : ∀ i : Fin 6, C i ≤ 4
    · exact h1 F D anti hF tri h4
    · push Not at h4
      obtain ⟨i,hi⟩ := h4
      have h5 (j : Fin 6) : C j ≤ 5 := by
        have hne : C j ≠ 6 := fun e => h6 ⟨j,e⟩
        have hb := hbound j
        omega
      change 4 < C i at hi
      have hi5 : C i = 5 := by have := h5 i; omega
      exact h2 F D anti hF ⟨h5,i,hi5⟩
  · obtain ⟨e,he⟩ := transitiveOrder D anti tri
    refine ⟨e,?_⟩
    intro r hr s hs i j k l hi1 hi2 hj1 hj2 hk1 hk2 hl1 hl2
    have hij : i ≠ j := by intro eq; subst j; simp_all
    have hkl : k ≠ l := by intro eq; subst l; simp_all
    rw [← he i j hij,← he k l hkl]
    exact hF r hr s hs i j k l hi1 hi2 hj1 hj2 hk1 hk2 hl1 hl2

end OMA.R_mo_242171_R1_H2_R1_H1_R1
