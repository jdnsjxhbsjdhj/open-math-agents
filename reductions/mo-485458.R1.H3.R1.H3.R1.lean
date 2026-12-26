import OMAReductions.R_mo_485458_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory
open scoped ENNReal

namespace OMA.R_mo_485458_R1_H3_R1_H3_R1

open OMA.S_mo_485458

/-- The union of bounded-graph cylinders on which rigidity has conditional
failure probability below c has small measure in the upper part of the window. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ p : Set.Icc (0 : ℝ) 1,
        Real.log (n : ℝ) / (2 * (n : ℝ)) < (p : ℝ) →
        (n : ℝ) ^ (-1 + 1 / (2 * ((K + 2 : ℕ) : ℝ))) < (p : ℝ) →
        (p : ℝ) < (n : ℝ) ^ (-(1 : ℝ) / (4 * (d : ℝ))) →
        δ ≤ (rigidityProbability n d p).toReal → (rigidityProbability n d p).toReal ≤ 1 - δ →
        let μ := SimpleGraph.binomialRandom (Fin n) p
        let A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
        μ.real {G | ∃ (k : Fin (K + 1)) (F : SimpleGraph (Fin k.val)) (f : Fin k.val ↪ Fin n),
          (∃ u v, F.Adj u v) ∧ F.map f ≤ G ∧
          μ.real (Set.Ici (F.map f) \ A) < c * μ.real (Set.Ici (F.map f))} ≤ δ / 4

/-- Decreasing events are positively correlated conditional on containing
a fixed graph. The formula also covers conditioning events of measure zero. -/
def H2 : Prop :=
  ∀ (n : ℕ) (p : Set.Icc (0 : ℝ) 1) (F : SimpleGraph (Fin n)) (S T : Set (SimpleGraph (Fin n))),
    IsLowerSet S → IsLowerSet T →
    let μ := SimpleGraph.binomialRandom (Fin n) p
    μ.real (S ∩ Set.Ici F) * μ.real (T ∩ Set.Ici F) ≤
      μ.real ((S ∩ T) ∩ Set.Ici F) * μ.real (Set.Ici F)

/-- Planted graphs of bounded size are rare or have concentrated copy counts
in the sparse part of the window. -/
def H3 : Prop :=
  ∀ (d K : ℕ) (δ : ℝ), 0 < δ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
      Real.log (n : ℝ) / (2 * (n : ℝ)) < (p : ℝ) →
      (p : ℝ) ≤ (n : ℝ) ^ (-1 + 1 / (2 * ((K + 2 : ℕ) : ℝ))) →
      (rigidityProbability n d p).toReal ≤ 1 - δ →
      let μ := SimpleGraph.binomialRandom (Fin n) p
      let A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
      μ.real {G | ∃ (k : Fin (K + 1)) (F : SimpleGraph (Fin k.val)) (f : Fin k.val ↪ Fin n),
          (∃ u v, F.Adj u v) ∧ F.map f ≤ G ∧
          μ.real (Set.Ici (F.map f) \ A) < (δ / 2) * μ.real (Set.Ici (F.map f))} ≤ δ / 4

private lemma rigid_upper (n d : ℕ) : IsUpperSet ({G : SimpleGraph (Fin n) | GenericallyUniversallyRigid G d}) := by
  intro G H hGH hG x hx D hD y hy
  exact hG x hx D hD y (fun u v he => hy u v (hGH he))

theorem measurable_graph {n : ℕ} (A : Set (SimpleGraph (Fin n))) : MeasurableSet A := by
  classical
  have hSingle (G : SimpleGraph (Fin n)) : MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
    have hEq : ({G} : Set (SimpleGraph (Fin n))) =
        ⋂ u : Fin n, ⋂ v : Fin n, {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro rfl u v
        rfl
      · intro h
        ext u v
        exact h u v
    rw [hEq]
    refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
    have hm : Measurable (fun H : SimpleGraph (Fin n) => H.Adj u v) :=
      (SimpleGraph.measurable_iff_adj.mp measurable_id) u v
    exact hm (MeasurableSet.of_discrete (s := {q : Prop | q ↔ G.Adj u v}))
  have hA : A = ⋃ G ∈ A.toFinite.toFinset, ({G} : Set (SimpleGraph (Fin n))) := by
    ext G
    simp
  rw [hA]
  exact Finset.measurableSet_biUnion _ fun G _ => hSingle G

private lemma union_bound_from_cylinders (h : H2) {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    {A : Set (SimpleGraph (Fin n))} (hA : IsUpperSet A) {c : ℝ} (L : Finset (SimpleGraph (Fin n)))
    (hL : ∀ F ∈ L, c * (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici F) ≤ (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici F \ A)) :
    c * (SimpleGraph.binomialRandom (Fin n) p).real (⋃ F ∈ L, Set.Ici F) ≤ (SimpleGraph.binomialRandom (Fin n) p).real ((⋃ F ∈ L, Set.Ici F) \ A) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert F L hFL ih =>
    let C := Set.Ici F
    let U := ⋃ E ∈ L, Set.Ici E
    have hU : IsUpperSet U := isUpperSet_iUnion₂ fun E _ => isUpperSet_Ici E
    have hUC : (⋃ E ∈ insert F L, Set.Ici E) = U ∪ (C \ U) := by
      ext G
      simp [U, C, or_comm]
    have hPart : c * (SimpleGraph.binomialRandom (Fin n) p).real (C \ U) ≤ (SimpleGraph.binomialRandom (Fin n) p).real ((C \ U) \ A) := by
      by_cases hC : 0 < (SimpleGraph.binomialRandom (Fin n) p).real C
      · have hcyl := hL F (Finset.mem_insert_self _ _)
        have hcorr := h n p F Aᶜ Uᶜ hA.compl hU.compl
        have hS : Aᶜ ∩ C = C \ A := by ext G; simp [and_comm]
        have hT : Uᶜ ∩ C = C \ U := by ext G; simp [and_comm]
        have hST : (Aᶜ ∩ Uᶜ) ∩ C = (C \ U) \ A := by ext G; simp; tauto
        change (SimpleGraph.binomialRandom (Fin n) p).real (Aᶜ ∩ C) * (SimpleGraph.binomialRandom (Fin n) p).real (Uᶜ ∩ C) ≤
          (SimpleGraph.binomialRandom (Fin n) p).real ((Aᶜ ∩ Uᶜ) ∩ C) * (SimpleGraph.binomialRandom (Fin n) p).real C at hcorr
        rw [hS, hT, hST] at hcorr
        apply le_of_mul_le_mul_right _ hC
        calc
          (c * (SimpleGraph.binomialRandom (Fin n) p).real (C \ U)) * (SimpleGraph.binomialRandom (Fin n) p).real C =
              (c * (SimpleGraph.binomialRandom (Fin n) p).real C) * (SimpleGraph.binomialRandom (Fin n) p).real (C \ U) := by ring
          _ ≤ (SimpleGraph.binomialRandom (Fin n) p).real (C \ A) * (SimpleGraph.binomialRandom (Fin n) p).real (C \ U) :=
            mul_le_mul_of_nonneg_right hcyl measureReal_nonneg
          _ ≤ _ := hcorr
      · have hzero : (SimpleGraph.binomialRandom (Fin n) p).real (C \ U) = 0 :=
          le_antisymm ((measureReal_mono Set.sdiff_subset).trans (le_of_not_gt hC))
            measureReal_nonneg
        rw [hzero, mul_zero]
        exact measureReal_nonneg
    have hDisj : Disjoint U (C \ U) := Set.disjoint_sdiff_right
    have hDisj' : Disjoint (U \ A) ((C \ U) \ A) :=
      hDisj.mono Set.sdiff_subset Set.sdiff_subset
    have h1 : (SimpleGraph.binomialRandom (Fin n) p).real (U ∪ (C \ U)) = (SimpleGraph.binomialRandom (Fin n) p).real U + (SimpleGraph.binomialRandom (Fin n) p).real (C \ U) :=
      measureReal_union hDisj (measurable_graph _) (measure_ne_top _ _) (measure_ne_top _ _)
    have h2 : (SimpleGraph.binomialRandom (Fin n) p).real ((U \ A) ∪ ((C \ U) \ A)) =
        (SimpleGraph.binomialRandom (Fin n) p).real (U \ A) + (SimpleGraph.binomialRandom (Fin n) p).real ((C \ U) \ A) :=
      measureReal_union hDisj' (measurable_graph _) (measure_ne_top _ _) (measure_ne_top _ _)
    rw [hUC, Set.union_sdiff_distrib, h1, h2, mul_add]
    exact add_le_add (ih fun E hE => hL E (Finset.mem_insert_of_mem hE)) hPart

theorem main : H1 → H2 → H3 → OMA.R_mo_485458_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 d hd δ hδ hδhalf
  obtain ⟨c₀, hc₀, hN⟩ := h1 d hd δ hδ hδhalf
  let c := min c₀ (δ / 2)
  have hc : 0 < c := lt_min hc₀ (half_pos hδ)
  refine ⟨min (δ / 4) (c * δ / 8), lt_min (by positivity) (by positivity), ?_⟩
  intro K
  obtain ⟨N₁, hN₁⟩ := hN K
  obtain ⟨N₂, hN₂⟩ := h3 d K δ hδ
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn p hlo hhi hδlo hδhi ℱ _ hEdge
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
  let B : Set (SimpleGraph (Fin n)) :=
    {G | ∃ h ∈ ℱ, ∃ f : Fin h.1.val ↪ Fin n, ∀ u v, h.2.Adj u v → G.Adj (f u) (f v)}
  let E : Set (SimpleGraph (Fin n)) :=
    {G | ∃ (k : Fin (K + 1)) (F : SimpleGraph (Fin k.val)) (f : Fin k.val ↪ Fin n),
      (∃ u v, F.Adj u v) ∧ F.map f ≤ G ∧
      μ.real (Set.Ici (F.map f) \ A) < c * μ.real (Set.Ici (F.map f))}
  have hIncrease (c' : ℝ) (hc' : c ≤ c') :
      E ⊆ {G | ∃ (k : Fin (K + 1)) (F : SimpleGraph (Fin k.val)) (f : Fin k.val ↪ Fin n),
        (∃ u v, F.Adj u v) ∧ F.map f ≤ G ∧
        μ.real (Set.Ici (F.map f) \ A) < c' * μ.real (Set.Ici (F.map f))} := by
    rintro G ⟨k, F, f, hEdge, hf, hgap⟩
    exact ⟨k, F, f, hEdge, hf,
      hgap.trans_le (mul_le_mul_of_nonneg_right hc' measureReal_nonneg)⟩
  have hE : μ.real E ≤ δ / 4 := by
    by_cases hp : (n : ℝ) ^ (-1 + 1 / (2 * ((K + 2 : ℕ) : ℝ))) < (p : ℝ)
    · exact (measureReal_mono (hIncrease c₀ (min_le_left _ _))).trans
        (hN₁ n ((le_max_left _ _).trans hn) p hlo hp hhi hδlo hδhi)
    · exact (measureReal_mono (hIncrease (δ / 2) (min_le_right _ _))).trans
        (hN₂ n ((le_max_right _ _).trans hn) p hlo (le_of_not_gt hp) hδhi)
  let L : Set (SimpleGraph (Fin n)) :=
    {F | (∃ h ∈ ℱ, ∃ f : Fin h.1.val ↪ Fin n, F = h.2.map f) ∧
      c * μ.real (Set.Ici F) ≤ μ.real (Set.Ici F \ A)}
  let U := ⋃ F ∈ L.toFinite.toFinset, Set.Ici F
  have hUB : U ⊆ B := by
    intro G hG
    simp only [U, Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_Ici] at hG
    obtain ⟨F, ⟨⟨h, hh, f, rfl⟩, _⟩, hF⟩ := hG
    exact ⟨h, hh, f, (SimpleGraph.map_le_iff_le_comap f _ _).1 hF⟩
  have hBUE : B ⊆ U ∪ E := by
    rintro G ⟨h, hh, f, hf⟩
    have hF : h.2.map f ≤ G := (SimpleGraph.map_le_iff_le_comap f _ _).2 hf
    by_cases hgood : c * μ.real (Set.Ici (h.2.map f)) ≤ μ.real (Set.Ici (h.2.map f) \ A)
    · left
      simp only [U, Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_Ici]
      exact ⟨h.2.map f, ⟨⟨h, hh, f, rfl⟩, hgood⟩, hF⟩
    · exact Or.inr ⟨h.1, h.2, f, hEdge h hh, hF, lt_of_not_ge hgood⟩
  have hLU : c * μ.real U ≤ μ.real (U \ A) := by
    apply union_bound_from_cylinders h2 p (rigid_upper n d)
    intro F hF
    have hFL : F ∈ L := by simpa only [Set.Finite.mem_toFinset] using hF
    exact hFL.2
  change min (δ / 4) (c * δ / 8) < μ.real ((A \ B) ∪ (B \ A))
  by_cases hb : δ / 4 ≤ μ.real U
  · have hm : μ.real (U \ A) ≤ μ.real ((A \ B) ∪ (B \ A)) :=
      measureReal_mono ((Set.sdiff_subset_sdiff_left hUB).trans Set.subset_union_right)
    have hmul := mul_le_mul_of_nonneg_left hb hc.le
    exact lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
  · have ha : δ ≤ μ.real A := hδlo
    have hb' : μ.real B ≤ μ.real U + μ.real E :=
      (measureReal_mono hBUE).trans (measureReal_union_le _ _)
    have hDiff : μ.real A - μ.real B ≤ μ.real (A \ B) := le_measureReal_sdiff
    have hm : μ.real (A \ B) ≤ μ.real ((A \ B) ∪ (B \ A)) :=
      measureReal_mono Set.subset_union_left
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

end OMA.R_mo_485458_R1_H3_R1_H3_R1
