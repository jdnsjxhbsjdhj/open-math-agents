import OMAReductions.R_mo_485458_R1
import Mathlib

/-!
Sub-reduction R1 of mo-485458.R1.H3 (non-locality of generic universal rigidity).

We localize the critical probability window and eliminate degenerate subgraph
families (empty families or families containing an edgeless graph):
- H1: Lower bound on critical probability (p <= log n / (2 n) implies
  rigidityProbability n d p -> 0, via isolated vertices).
- H2: Upper bound on critical probability (p >= n ^ (-1 / (4 d)) implies
  rigidityProbability n d p -> 1, via (d + 1)-trilateration).
- H3: Non-locality inside the window (log n / (2 n), n ^ (-1 / (4 d))) for
  nonempty families of graphs that each contain at least one edge.
-/

-- Credit: @bigdegenenergy

open MeasureTheory
open scoped ENNReal

namespace OMA.R_mo_485458_R1_H3_R1
open OMA.S_mo_485458 OMA.R_mo_485458_R1

private lemma measurableSet_singleton_graph {n : ℕ} (G : SimpleGraph (Fin n)) :
    MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
  have hEq : ({G} : Set (SimpleGraph (Fin n))) =
      ⋂ u : Fin n, ⋂ v : Fin n, {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} := by
    ext H
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro rfl u v; rfl
    · intro h; ext u v; exact h u v
  rw [hEq]
  refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
  have hm : Measurable (fun H : SimpleGraph (Fin n) => H.Adj u v) :=
    (SimpleGraph.measurable_iff_adj.mp measurable_id) u v
  exact hm (MeasurableSet.of_discrete (s := {p : Prop | p ↔ G.Adj u v}))

private lemma measurableSet_graph {n : ℕ} (A : Set (SimpleGraph (Fin n))) :
    MeasurableSet A := by
  classical
  have hA : A = ⋃ G ∈ A.toFinset, ({G} : Set (SimpleGraph (Fin n))) := by
    ext G; simp
  rw [hA]
  exact Finset.measurableSet_biUnion _ fun G _ => measurableSet_singleton_graph G

private lemma measure_compl_toReal {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (A : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) p Aᶜ).toReal =
      1 - (SimpleGraph.binomialRandom (Fin n) p A).toReal := by
  have hA : MeasurableSet A := measurableSet_graph A
  have hle : SimpleGraph.binomialRandom (Fin n) p A ≤ 1 := MeasureTheory.prob_le_one
  have hne : SimpleGraph.binomialRandom (Fin n) p A ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hle
  rw [MeasureTheory.prob_compl_eq_one_sub hA, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]
  simp

/-- H1: For p <= log n / (2 n), the probability of generic universal rigidity tends to 0. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d →
    ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ p : Set.Icc (0 : ℝ) 1,
          (p : ℝ) ≤ Real.log (n : ℝ) / (2 * (n : ℝ)) →
          (rigidityProbability n d p).toReal < δ

/-- H2: For p >= n ^ (-1 / (4 d)), the probability of generic universal rigidity tends to 1. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d →
    ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ p : Set.Icc (0 : ℝ) 1,
          (n : ℝ) ^ (-(1 : ℝ) / (4 * (d : ℝ))) ≤ (p : ℝ) →
          1 - δ < (rigidityProbability n d p).toReal

/-- H3: Non-locality inside the critical window (log n / (2 n), n ^ (-1 / (4 d)))
for nonempty families of graphs with at least one edge each. -/
def H3 : Prop :=
  ∀ d : ℕ, 0 < d →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∃ η : ℝ, 0 < η ∧
        ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∀ p : Set.Icc (0 : ℝ) 1,
            Real.log (n : ℝ) / (2 * (n : ℝ)) < (p : ℝ) →
            (p : ℝ) < (n : ℝ) ^ (-(1 : ℝ) / (4 * (d : ℝ))) →
            δ ≤ (rigidityProbability n d p).toReal →
            (rigidityProbability n d p).toReal ≤ 1 - δ →
            ∀ ℱ : Set (Σ k : Fin (K + 1), SimpleGraph (Fin k.val)),
              ℱ.Nonempty →
              (∀ h ∈ ℱ, ∃ u v, h.2.Adj u v) →
              let A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
              let B : Set (SimpleGraph (Fin n)) :=
                {G | ∃ h ∈ ℱ, ∃ f : Fin h.1.val ↪ Fin n, ∀ u v, h.2.Adj u v → G.Adj (f u) (f v)}
              η < (SimpleGraph.binomialRandom (Fin n) p ((A \ B) ∪ (B \ A))).toReal

theorem main : H1 → H2 → H3 → OMA.R_mo_485458_R1.H3 := by
  intro h1 h2 h3 d hd δ hδpos hδhalf
  obtain ⟨N₁, hN₁⟩ := h1 d hd δ hδpos
  obtain ⟨N₂, hN₂⟩ := h2 d hd δ hδpos
  obtain ⟨η₀, hη₀pos, hH3⟩ := h3 d hd δ hδpos hδhalf
  refine ⟨min η₀ (δ / 2), lt_min hη₀pos (half_pos hδpos), ?_⟩
  intro K
  obtain ⟨N₃, hN₃⟩ := hH3 K
  refine ⟨max (max K N₁) (max N₂ N₃), fun n hn p hlo hhi ℱ => ?_⟩
  have hnK : K ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  dsimp only
  set A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
  set B : Set (SimpleGraph (Fin n)) :=
    {G | ∃ h ∈ ℱ, ∃ f : Fin h.1.val ↪ Fin n, ∀ u v, h.2.Adj u v → G.Adj (f u) (f v)}
  by_cases hEmpty : ℱ = ∅
  · have hB : B = ∅ := by
      ext G; simp [B, hEmpty]
    have hAB : (A \ B) ∪ (B \ A) = A := by simp [hB]
    rw [hAB]
    have hEq : SimpleGraph.binomialRandom (Fin n) p A = rigidityProbability n d p := rfl
    rw [hEq]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · have hNonempty : ℱ.Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
    by_cases hEdgeless : ∃ h ∈ ℱ, ∀ u v, ¬ h.2.Adj u v
    · obtain ⟨h, hhℱ, hno⟩ := hEdgeless
      have hB : B = Set.univ := by
        ext G
        simp only [B, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        have hkn : h.1.val ≤ n := le_trans (Nat.lt_succ_iff.mp h.1.isLt) hnK
        refine ⟨h, hhℱ, ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩, fun u v huv => ?_⟩
        exact absurd huv (hno u v)
      have hAB : (A \ B) ∪ (B \ A) = Aᶜ := by
        rw [hB]; ext G; simp
      rw [hAB, measure_compl_toReal]
      have hEq : SimpleGraph.binomialRandom (Fin n) p A = rigidityProbability n d p := rfl
      rw [hEq]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · have hHasEdge : ∀ h ∈ ℱ, ∃ u v, h.2.Adj u v := by
        intro h hh
        by_contra hnone
        push Not at hnone
        exact hEdgeless ⟨h, hh, hnone⟩
      have hplo : Real.log (n : ℝ) / (2 * (n : ℝ)) < (p : ℝ) := by
        by_contra hle
        push Not at hle
        have := hN₁ n hn1 p hle
        linarith
      have hphi : (p : ℝ) < (n : ℝ) ^ (-(1 : ℝ) / (4 * (d : ℝ))) := by
        by_contra hge
        push Not at hge
        have := hN₂ n hn2 p hge
        linarith
      have hres := hN₃ n hn3 p hplo hphi hlo hhi ℱ hNonempty hHasEdge
      exact lt_of_le_of_lt (min_le_left _ _) hres

end OMA.R_mo_485458_R1_H3_R1
