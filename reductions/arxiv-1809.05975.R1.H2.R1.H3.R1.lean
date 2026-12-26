import OMAReductions.R_arxiv_1809_05975_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Reduction of the six-vertex case by the apex theorem and the Four Color Theorem. -/

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1

open OMA.S_arxiv_1809_05975

/-- Robertson, Seymour and Thomas, Theorem 1.2, using Wagner's formulation of planarity.
    Every K6-free graph that is minor-minimal by vertex count among graphs requiring
    more than five colors becomes planar after deleting one vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ HasCompleteMinor G 6 →
    ¬ G.Colorable 5 →
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → (∃ B : W → Set V,
          (∀ w, (B w).Nonempty ∧ (G.induce (B w)).Connected) ∧
          (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
          (∀ u v, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)) → H.Colorable 5) →
    ∃ v : V,
      let D := G.induce {u | u ≠ v}
      ¬ HasCompleteMinor D 5 ∧
        ¬ (∃ B : Fin 3 ⊕ Fin 3 → Set ↥{u : V | u ≠ v},
          (∀ w, (B w).Nonempty ∧ (D.induce (B w)).Connected) ∧
          (∀ u w, u ≠ w → Disjoint (B u) (B w)) ∧
          (∀ i j : Fin 3, ∃ x ∈ B (Sum.inl i), ∃ y ∈ B (Sum.inr j), D.Adj x y))

/-- The Four Color Theorem in the forbidden-minor formulation. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (¬ HasCompleteMinor G 5 ∧
      ¬ (∃ B : Fin 3 ⊕ Fin 3 → Set V,
        (∀ w, (B w).Nonempty ∧ (G.induce (B w)).Connected) ∧
        (∀ u w, u ≠ w → Disjoint (B u) (B w)) ∧
        (∀ i j : Fin 3, ∃ x ∈ B (Sum.inl i), ∃ y ∈ B (Sum.inr j), G.Adj x y))) → G.Colorable 4

/-- A K6 minor of a minor is a K6 minor of the original graph. -/
def H3 : Prop :=
  ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W},
    (∃ B : W → Set V,
        (∀ w, (B w).Nonempty ∧ (G.induce (B w)).Connected) ∧
        (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
        (∀ u v, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)) → HasCompleteMinor H 6 → HasCompleteMinor G 6

private theorem extend_coloring {V : Type} (G : SimpleGraph V) (v : V)
    (h : (G.induce {u | u ≠ v}).Colorable 4) : G.Colorable 5 := by
  classical
  obtain ⟨c⟩ := h
  refine ⟨SimpleGraph.Coloring.mk
    (fun u => if hu : u = v then Fin.last 4 else (c ⟨u, hu⟩).castSucc) ?_⟩
  intro x y hxy
  by_cases hx : x = v
  · have hy : y ≠ v := fun hy => hxy.ne (hx.trans hy.symm)
    simpa only [dif_pos hx, dif_neg hy] using (Fin.castSucc_ne_last (c ⟨y, hy⟩)).symm
  · by_cases hy : y = v
    · simpa only [dif_neg hx, dif_pos hy] using (Fin.castSucc_ne_last (c ⟨x, hx⟩))
    · simp only [dif_neg hx, dif_neg hy]
      exact fun heq => c.valid (show (G.induce {u | u ≠ v}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
        (Fin.castSucc_injective 4 heq)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1809_05975_R1_H2_R1.H3 := by
  intro structural four_color lift_minor
  have colorable : ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → ¬ HasCompleteMinor G 6 → G.Colorable 5 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro V _ G hcard hfree
      by_contra hbad
      obtain ⟨v, hv⟩ := structural V G hfree hbad (by
        intro W _ H hlt hminor
        exact ih (Fintype.card W) (by simpa only [hcard] using hlt) W H rfl
          (fun h => hfree (lift_minor hminor h)))
      classical
      exact hbad (extend_coloring G v (four_color _ _ hv))
  intro V _ G _ hfree _ _
  exact colorable (Fintype.card V) V G rfl hfree

end OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1
