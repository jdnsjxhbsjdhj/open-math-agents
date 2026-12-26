import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R2

-- Step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R2.H2
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/p/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R2.H2
-- Sparse-overlap case by @bigdegenenergy, https://github.com/lefttosolve2/open-math-agents/pull/368796
-- Uses the parity, incidence-count and cycle-decomposition lemmas of @sovrana in PR #31406.

/-!
# A short cover from three perfect matchings

Write A, B for the specified pair and D for a third matching. Use the two
symmetric differences A ∆ D and B ∆ D, together with the edges belonging to
zero or two of these matchings. This last set is the cyclic core of the triple.
All three sets have even degree. Each edge is covered once, with another copy
on D and two extra copies on A ∩ B. Thus it is the overlap of the specified
pair alone that enters the bound.

Related constructions appear in Fan and Raspaud, *Fulkerson's Conjecture
and Circuit Covers* (1994), and Steffen, *1-factor and cycle covers of cubic
graphs*, https://arxiv.org/abs/1209.4510, §2 (especially Corollary 2.22).
-/

open Finset SimpleGraph
open scoped symmDiff
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1

private lemma three_sets {α : Type} [DecidableEq α] (E A B D : Finset α)
    (hA : A ⊆ E) (hB : B ⊆ E) (hD : D ⊆ E)
    (htriple : ∀ e ∈ E, e ∈ A → e ∈ B → e ∉ D) :
    let X := A ∆ D
    let Y := B ∆ D
    let Z := (E ∆ D) ∆ (A ∆ B)
    (∀ e ∈ E, e ∈ X ∨ e ∈ Y ∨ e ∈ Z) ∧
      #X + #Y + #Z = #E + #D + 2 * #(A ∩ B) := by
  let X := A ∆ D
  let Y := B ∆ D
  let Z := (E ∆ D) ∆ (A ∆ B)
  have hX : X ⊆ E := symmDiff_subset_union.trans (union_subset hA hD)
  have hY : Y ⊆ E := symmDiff_subset_union.trans (union_subset hB hD)
  have hZ : Z ⊆ E := symmDiff_subset_union.trans (union_subset
    (symmDiff_subset_union.trans (union_subset (Subset.refl E) hD))
    (symmDiff_subset_union.trans (union_subset hA hB)))
  have count (S : Finset α) (h : S ⊆ E) :
      #S = ∑ e ∈ E, if e ∈ S then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext e
    exact ⟨fun hs => mem_filter.mpr ⟨h hs, hs⟩, fun he => (mem_filter.mp he).2⟩
  have local_count (e : α) (he : e ∈ E) :
      (e ∈ X ∨ e ∈ Y ∨ e ∈ Z) ∧
      (if e ∈ X then 1 else 0) + (if e ∈ Y then 1 else 0) + (if e ∈ Z then 1 else 0) =
        1 + (if e ∈ D then 1 else 0) + 2 * (if e ∈ A ∩ B then 1 else 0) := by
    have ht := htriple e he
    by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> by_cases hd : e ∈ D <;>
      simp [X, Y, Z, mem_symmDiff, he, ha, hb, hd] at ht ⊢
  refine ⟨fun e he => (local_count e he).1, ?_⟩
  change #X + #Y + #Z = #E + #D + 2 * #(A ∩ B)
  have hs := sum_congr (rfl : E = E) (fun e he => (local_count e he).2)
  rw [count X hX, count Y hY, count Z hZ, count D hD, count (A ∩ B) (inter_subset_left.trans hA)]
  simpa only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] using hs

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R2.H2 := by
  intro V _ _ G _ _ _ cubic h
  obtain ⟨M, sub, matching, twice, sparse⟩ := h
  have no_triple (e) (he : e ∈ G.edgeFinset) (h0 : e ∈ M 0) (h1 : e ∈ M 1)
      (h2 : e ∈ M 2) : False := by
    have hs : ({0, 1, 2} : Finset (Fin 6)) ⊆ univ.filter (fun i => e ∈ M i) := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    have hc := card_le_card hs
    rw [twice e he] at hc
    exact (by decide : ¬ #({0, 1, 2} : Finset (Fin 6)) ≤ 2) hc
  obtain ⟨covers, size⟩ := three_sets G.edgeFinset (M 0) (M 1) (M 2)
    (sub 0) (sub 1) (sub 2) no_triple
  have deg (v : V) : (G.edgeFinset.filter (v ∈ ·)).card = 3 := by
    rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree, cubic]
  have third : 3 * #(M 2) = #G.edgeFinset := by
    have hM := sum_filter_mem G (M 2) (sub 2)
    have hE := sum_filter_mem G G.edgeFinset (Subset.refl _)
    simp only [matching, deg, sum_const, card_univ, smul_eq_mul, mul_one] at hM hE
    omega
  have ev (i j : Fin 6) (v : V) : Even (((M i ∆ M j).filter (v ∈ ·)).card) :=
    even_symmDiff_filter _ _ _ (by rw [matching, matching])
  have core (v : V) :
      Even ((((G.edgeFinset ∆ M 2) ∆ (M 0 ∆ M 1)).filter (v ∈ ·)).card) := by
    apply even_symmDiff_filter
    have hev : Even (((G.edgeFinset ∆ M 2).filter (v ∈ ·)).card) :=
      even_symmDiff_filter _ _ _ (by rw [deg, matching]; decide)
    exact iff_of_true hev (ev 0 1 v)
  have subpair (i j : Fin 6) : M i ∆ M j ⊆ G.edgeFinset :=
    symmDiff_subset_union.trans (union_subset (sub i) (sub j))
  have subcore : (G.edgeFinset ∆ M 2) ∆ (M 0 ∆ M 1) ⊆ G.edgeFinset :=
    symmDiff_subset_union.trans (union_subset
      (symmDiff_subset_union.trans (union_subset (Subset.refl _) (sub 2))) (subpair 0 1))
  obtain ⟨X, xc, xl⟩ := even_set_cover G _ (subpair 0 2) (ev 0 2)
  obtain ⟨Y, yc, yl⟩ := even_set_cover G _ (subpair 1 2) (ev 1 2)
  obtain ⟨Z, zc, zl⟩ := even_set_cover G _ subcore core
  refine ⟨X + Y + Z, ?_, ?_⟩
  · intro e he
    rcases covers e he with hx | hy | hz
    · obtain ⟨c, hc, hec⟩ := xc e hx
      exact ⟨c, by simp [hc], hec⟩
    · obtain ⟨c, hc, hec⟩ := yc e hy
      exact ⟨c, by simp [hc], hec⟩
    · obtain ⟨c, hc, hec⟩ := zc e hz
      exact ⟨c, by simp [hc], hec⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℚ) < 5)]
    have bound : Arxiv.«2607.06396».totalLength (X + Y + Z) * 5 ≤ 7 * #G.edgeFinset := by
      simp only [Arxiv.«2607.06396».totalLength_add]
      omega
    exact_mod_cast bound
