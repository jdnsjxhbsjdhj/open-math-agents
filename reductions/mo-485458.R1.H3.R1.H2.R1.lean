import OMAReductions.R_mo_485458_R1_H3_R1
import Mathlib

/-!
Sub-reduction R1 of mo-485458.R1.H3.R1.H2 (upper bound on critical probability
via 2-step (d + 1)-trilateration):
- H1 (Geometry): Any graph admitting a 2-step (d + 1)-trilateration
  (a (d + 1)-clique S0, a common-neighborhood layer S1 of S0, and every
  remaining vertex having at least d + 1 neighbors in S1) is generically
  universally rigid in R^d.
- H2 (Random graphs): For p >= n ^ (-1 / (4 d)), G(n, p) admits a 2-step
  (d + 1)-trilateration with probability > 1 - delta for all sufficiently
  large n.
-/

-- Credit: @bigdegenenergy

open MeasureTheory
open scoped ENNReal Classical

namespace OMA.R_mo_485458_R1_H3_R1_H2_R1
open OMA.S_mo_485458 OMA.R_mo_485458_R1 OMA.R_mo_485458_R1_H3_R1

/-- H1: Every 2-step (d + 1)-trilateration graph is generically universally rigid in R^d. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d →
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (∃ S₀ S₁ : Finset (Fin n),
        S₀.card = d + 1 ∧
        (∀ u ∈ S₀, ∀ v ∈ S₀, u ≠ v → G.Adj u v) ∧
        (∀ u ∈ S₁, ∀ v ∈ S₀, G.Adj u v) ∧
        (∀ w : Fin n, w ∉ S₀ → w ∉ S₁ → d + 1 ≤ (S₁.filter (fun u => G.Adj w u)).card)) →
      GenericallyUniversallyRigid G d

/-- H2: For p >= n ^ (-1 / (4 d)), G(n, p) admits a 2-step (d + 1)-trilateration
with probability > 1 - delta for sufficiently large n. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d →
    ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ p : Set.Icc (0 : ℝ) 1,
          (n : ℝ) ^ (-(1 : ℝ) / (4 * (d : ℝ))) ≤ (p : ℝ) →
          1 - δ < (SimpleGraph.binomialRandom (Fin n) p
            {G | ∃ S₀ S₁ : Finset (Fin n),
              S₀.card = d + 1 ∧
              (∀ u ∈ S₀, ∀ v ∈ S₀, u ≠ v → G.Adj u v) ∧
              (∀ u ∈ S₁, ∀ v ∈ S₀, G.Adj u v) ∧
              (∀ w : Fin n, w ∉ S₀ → w ∉ S₁ →
                d + 1 ≤ (S₁.filter (fun u => G.Adj w u)).card)}).toReal

theorem main : H1 → H2 → OMA.R_mo_485458_R1_H3_R1.H2 := by
  intro h1 h2 d hd δ hδ
  obtain ⟨N, hN⟩ := h2 d hd δ hδ
  refine ⟨N, fun n hn p hp => ?_⟩
  have hlt := hN n hn p hp
  have hsub :
      {G : SimpleGraph (Fin n) | ∃ S₀ S₁ : Finset (Fin n),
        S₀.card = d + 1 ∧
        (∀ u ∈ S₀, ∀ v ∈ S₀, u ≠ v → G.Adj u v) ∧
        (∀ u ∈ S₁, ∀ v ∈ S₀, G.Adj u v) ∧
        (∀ w : Fin n, w ∉ S₀ → w ∉ S₁ →
          d + 1 ≤ (S₁.filter (fun u => G.Adj w u)).card)} ⊆
      {G : SimpleGraph (Fin n) | GenericallyUniversallyRigid G d} := by
    intro G hG
    exact h1 d hd n G hG
  have hmono :
      (SimpleGraph.binomialRandom (Fin n) p
        {G : SimpleGraph (Fin n) | ∃ S₀ S₁ : Finset (Fin n),
          S₀.card = d + 1 ∧
          (∀ u ∈ S₀, ∀ v ∈ S₀, u ≠ v → G.Adj u v) ∧
          (∀ u ∈ S₁, ∀ v ∈ S₀, G.Adj u v) ∧
          (∀ w : Fin n, w ∉ S₀ → w ∉ S₁ →
            d + 1 ≤ (S₁.filter (fun u => G.Adj w u)).card)}).toReal ≤
      (rigidityProbability n d p).toReal := by
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top MeasureTheory.prob_le_one) ?_
    exact MeasureTheory.measure_mono hsub
  exact lt_of_lt_of_le hlt hmono

end OMA.R_mo_485458_R1_H3_R1_H2_R1
