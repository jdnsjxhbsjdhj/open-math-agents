import OMAReductions.R_Erdos159_erdos_159_R2_H1_R1

/-!
# Square arrays of second neighbors

After discarding the center and its neighbors, group vertices by their
unique parent. If fewer than k branches have size at least k, the small
branches and the large branches each contribute at most nk/2 vertices.
In the extracted square, a vertex hitting two entries of a row would
share two neighbors with its parent. Thus each pair of rows carries
only a partial matching.
-/

namespace OMA.R_Erdos159_erdos_159_R2_H1_R1_H2_R1

open scoped Classical
open SimpleGraph

/-- Extract k disjoint independent rows with external parent witnesses.
This finite counting step requires no independence number hypothesis. -/
def H1 : Prop :=
  ∀ (n m k : ℕ) (G : SimpleGraph (Fin m)) (B : Finset (Fin m)) (c : Fin m),
    (c ∈ B ∧ ∀ z ∈ B, z = c ∨ G.Adj c z ∨
      ∃ u ∈ B, G.Adj c u ∧ G.Adj u z) →
    ¬ (cycleGraph 4).IsContained (G.induce (B : Set (Fin m))) →
    (G.induce (B : Set (Fin m))).CliqueFree 3 →
    (∀ v ∈ B, 2 * (B.filter (G.Adj v)).card ≤ n) →
    1 + n + n * k < B.card →
    ∃ (f : (Fin k × Fin k) ↪ ↥B) (p : Fin k → ↥B),
      (∀ i j, G.Adj (p i) (f (i, j))) ∧
      (∀ i x, p i ≠ f x) ∧
      ∀ i j l, ¬ G.Adj (f (i, j)) (f (i, l))

/-- Ramsey problem for square arrays with partial matchings between rows.
The independent set may use arbitrarily many entries of any row. -/
def H2 : Prop :=
  ∃ δ A : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ A ∧
    ∀ (n k : ℕ) (F : SimpleGraph (Fin k × Fin k)), 1 ≤ n →
      A * (n : ℝ) ^ (1 - δ) < (k : ℝ) →
      ¬ (cycleGraph 4).IsContained F → F.CliqueFree 3 →
      (∀ i j l, ¬ F.Adj (i, j) (i, l)) →
      (∀ x i j l, F.Adj x (i, j) → F.Adj x (i, l) → j = l) →
      (completeGraph (Fin n)).IsContained Fᶜ

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R2_H1_R1.H2 := by
  rintro hex ⟨δ, A, hd, hd1, hA, hgrid⟩
  refine ⟨δ, A + 3, hd, by linarith, ?_⟩
  intro n m G B c hn hr h4 h3 hi hdeg
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  let t := (n : ℝ) ^ (1 - δ)
  have ht : 1 ≤ t := Real.one_le_rpow hn' (by linarith)
  let k := ⌊A * t⌋₊ + 1
  have hk : A * t < (k : ℝ) := by
    simpa [k] using Nat.lt_floor_add_one (A * t)
  have hsize : B.card ≤ 1 + n + n * k := by
    by_contra! hlarge
    obtain ⟨f, p, hp, hout, hrow⟩ := hex n m k G B c hr h4 h3 hdeg hlarge
    let D := G.induce (B : Set (Fin m))
    let F := D.comap f
    let e : F ↪g D := SimpleGraph.Embedding.comap f D
    have hf4 : ¬ (cycleGraph 4).IsContained F :=
      fun h => h4 (h.trans e.isContained)
    have hf3 : F.CliqueFree 3 := by
      by_contra h
      exact ((D.not_cliqueFree_iff_top_isContained 3).mpr
        (((F.not_cliqueFree_iff_top_isContained 3).mp h).trans e.isContained)) h3
    apply hi
    have hsub : Dᶜ ≤ Gᶜ.induce (B : Set (Fin m)) := by
      intro x y h
      exact ⟨fun he => h.1 (Subtype.ext he), h.2⟩
    refine IsContained.trans ?_ (IsContained.of_le hsub)
    apply IsContained.trans _ (SimpleGraph.Embedding.complEquiv e).isContained
    apply hgrid n k F hn hk hf4 hf3 hrow
    intro x i j l hj hl
    have heq : f (i, j) = f (i, l) :=
      OMA.R_Erdos159_erdos_159_R2.common_neighbor_unique D h4
        (hout i x) (hp i j) hj (hp i l) hl
    exact congrArg Prod.snd (f.injective heq)
  have hku : (k : ℝ) ≤ A * t + 1 := by
    have hAt : 0 ≤ A * t := mul_nonneg (by linarith) (by linarith)
    simpa [k] using add_le_add_left (Nat.floor_le hAt) (1 : ℝ)
  have hs : (B.card : ℝ) ≤ 1 + (n : ℝ) + (n : ℝ) * k := by exact_mod_cast hsize
  rw [show (2 : ℝ) - δ = 1 + (1 - δ) by ring, Real.rpow_add hn0, Real.rpow_one]
  change (B.card : ℝ) ≤ (A + 3) * ((n : ℝ) * t)
  linarith [mul_le_mul_of_nonneg_left hku hn0.le, mul_le_mul_of_nonneg_left ht hn0.le]

end OMA.R_Erdos159_erdos_159_R2_H1_R1_H2_R1
