import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R1

/-!
Reduction of `chemical-graph-minimum-wiener-index-four-regular.R1.H1.R1.H3`
by exact classification of the deficit-two deficient clique.

When every vertex has degree at most `4` and `∑ v, (4 - G.degree v) = 2`,
the deficient vertices form either:
* `H1`: a single vertex of degree `2` (all other vertices have degree `4`);
* `H2`: two adjacent vertices of degree `3` (all other vertices have degree `4`).
-/

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R1_H3_R1

open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open scoped BigOperators
open Classical

private lemma deficit_two_cases {n : ℕ} (G : SimpleGraph (Fin n)) (hc : Chemical G)
    (hcl : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    (hdef : (∑ v, (4 - G.degree v)) = 2) :
    (∃ u : Fin n, G.degree u = 2 ∧ ∀ w : Fin n, w ≠ u → G.degree w = 4) ∨
    (∃ u v : Fin n, u ≠ v ∧ G.Adj u v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧
      ∀ w : Fin n, w ≠ u → w ≠ v → G.degree w = 4) := by
  let S : Finset (Fin n) := Finset.univ.filter fun v => G.degree v < 4
  have hmem : ∀ v, v ∈ S ↔ G.degree v < 4 := fun v => by simp [S]
  have hsumS : ∑ v ∈ S, (4 - G.degree v) = 2 := by
    rw [← hdef]
    refine Finset.sum_subset (Finset.subset_univ S) fun v _ hv => ?_
    have hle := hc.2 v
    have hge : ¬ G.degree v < 4 := fun h => hv ((hmem v).mpr h)
    omega
  have hpos : ∀ v ∈ S, 1 ≤ 4 - G.degree v := fun v hv => by
    have := (hmem v).mp hv; omega
  have hcard_le : S.card ≤ 2 := by
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ v ∈ S, (4 - G.degree v) := Finset.sum_le_sum hpos
      _ = 2 := hsumS
  have hcard_ne0 : S.card ≠ 0 := by
    intro h0
    have hE : S = ∅ := Finset.card_eq_zero.mp h0
    rw [hE] at hsumS
    simp at hsumS
  have hcard_12 : S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard_12 with h1 | h2
  · left
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    rw [hu, Finset.sum_singleton] at hsumS
    have hule : G.degree u ≤ 4 := hc.2 u
    refine ⟨u, by omega, fun w hw => ?_⟩
    have hnw : w ∉ S := by rw [hu]; simp [hw]
    have hge : ¬ G.degree w < 4 := fun h => hnw ((hmem w).mpr h)
    have hle := hc.2 w
    omega
  · right
    obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp h2
    rw [hS, Finset.sum_pair huv] at hsumS
    have huS : u ∈ S := by rw [hS]; simp
    have hvS : v ∈ S := by rw [hS]; simp
    have hult : G.degree u < 4 := (hmem u).mp huS
    have hvlt : G.degree v < 4 := (hmem v).mp hvS
    refine ⟨u, v, huv, hcl u v hult hvlt huv, by omega, by omega, fun w hwu hwv => ?_⟩
    have hnw : w ∉ S := by rw [hS]; simp [hwu, hwv]
    have hge : ¬ G.degree w < 4 := fun h => hnw ((hmem w).mpr h)
    have hle := hc.2 w
    omega

/-- Deficit two with a single vertex of degree `2` and all other vertices of degree `4`. -/
def H1 : Prop := ∀ n : ℕ, 45 < n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∃ u : Fin n, G.degree u = 2 ∧ ∀ w : Fin n, w ≠ u → G.degree w = 4) →
    (if n ≤ 15 then n * (n - 3) + 1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3 * n - 23) / 2) + 5 else (n * (3 * n - 23) / 2) + (2 * n - 65)) ≤ wiener G →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

/-- Deficit two with two adjacent vertices of degree `3` and all other vertices of degree `4`. -/
def H2 : Prop := ∀ n : ℕ, 45 < n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∃ u v : Fin n, u ≠ v ∧ G.Adj u v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧
      ∀ w : Fin n, w ≠ u → w ≠ v → G.degree w = 4) →
    (if n ≤ 15 then n * (n - 3) + 1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3 * n - 23) / 2) + 5 else (n * (3 * n - 23) / 2) + (2 * n - 65)) ≤ wiener G →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

theorem main : H1 → H2 → OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R1.H3 := by
  intro h1 h2 n hn G hc clique deficit bound
  rcases deficit_two_cases G hc clique deficit with hdeg2 | hdeg33
  · exact h1 n hn G hc hdeg2 bound
  · exact h2 n hn G hc hdeg33 bound

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R1_H3_R1
