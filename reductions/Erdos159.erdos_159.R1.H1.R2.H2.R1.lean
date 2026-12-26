import OMAReductions.R_Erdos159_erdos_159_R1_H1_R2

/-!
At a vertex of minimum degree d+1, take d neighbours and d children of
each neighbour, excluding the root. The absence of short cycles makes
these blocks disjoint and independent, with only matchings between blocks.
The remaining Ramsey question concerns just this balanced array of d²
vertices. No lower degree bound inside the array is needed.
-/
namespace OMA.R_Erdos159_erdos_159_R1_H1_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (m d : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), S.Nonempty →
    ¬ (cycleGraph 4).IsContained G →
    (∀ B ⊆ S, ¬ G.IsNClique 3 B) →
    (∀ x ∈ S, d + 1 ≤ (S.filter (G.Adj x)).card) →
    ∃ T ⊆ S, (
    ∃ F : Fin d → Finset (Fin m), T = univ.biUnion F ∧
        (∀ i, (F i).card = d ∧ G.IsIndepSet (F i : Set (Fin m))) ∧
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
        (∀ i j, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, ∀ z ∈ F j,
          G.Adj x y → G.Adj x z → y = z))

def H2 : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ A ∧
    ∀ (n m d : ℕ) (G : SimpleGraph (Fin m)) (T : Finset (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ B ⊆ T, ¬ G.IsNClique 3 B) → (
    ∃ F : Fin d → Finset (Fin m), T = univ.biUnion F ∧
        (∀ i, (F i).card = d ∧ G.IsIndepSet (F i : Set (Fin m))) ∧
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
        (∀ i j, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, ∀ z ∈ F j,
          G.Adj x y → G.Adj x z → y = z)) →
      (d : ℝ) ≤ A * (n : ℝ) ^ (1 - ε)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R1_H1_R2.H2 := by
  rintro extract ⟨ε, A, he, he1, ha, bound⟩
  refine ⟨ε, 16 * (A + 2), he, he1, by linarith, ?_⟩
  intro n m G S hn hc hr hd ht
  refine ⟨∅, by simp, by simp, by simp, ?_⟩
  refine le_trans (b := (S.card : ℝ)) (Nat.cast_le.mpr (card_filter_le S _)) ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp : 1 ≤ (n : ℝ) ^ (1 - ε) :=
    Real.one_le_rpow hn1 (sub_nonneg.mpr he1)
  rcases S.eq_empty_or_nonempty with hs | hs
  · rw [hs, card_empty, Nat.cast_zero]
    have : 0 < A := by linarith
    positivity
  obtain ⟨x, hx, hmin⟩ := exists_min_image S
    (fun v => (S.filter (G.Adj v)).card) hs
  let k := (S.filter (G.Adj x)).card
  have hk : (k : ℝ) ≤ A * (n : ℝ) ^ (1 - ε) + 1 := by
    by_cases h : k = 0
    · rw [h, Nat.cast_zero]
      have : 0 < A := by linarith
      positivity
    obtain ⟨T, sub, blocks⟩ := extract m (k - 1) G S hs hc ht (by
      intro y hy
      have hxy : k ≤ (S.filter (G.Adj y)).card := hmin y hy
      omega)
    have b := bound n m (k - 1) G T hn hc hr
      (fun B hb => ht B (hb.trans sub)) blocks
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at b
    linarith
  have size : (S.card : ℝ) ≤ 16 * (n : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast (hd x hx).1
  calc
    _ ≤ _ := size
    _ ≤ 16 * (n : ℝ) * ((A + 2) * (n : ℝ) ^ (1 - ε)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by
      rw [show (2 : ℝ) - ε = 1 + (1 - ε) by ring, Real.rpow_add hn0, Real.rpow_one]
      ring

end OMA.R_Erdos159_erdos_159_R1_H1_R2_H2_R1
