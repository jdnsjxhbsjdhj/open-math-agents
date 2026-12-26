import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1

/-!
# Sparse cores need no cut

On a 23-vertex core the ordered adjacency count is twice the number of edges.
Any 2-coloring is monochromatic on at most that many ordered pairs. Once the
count is at most 38, the first cut bound holds for every coloring, and once it
is at most 40, the second cut bound holds the same way. The two hypotheses keep
the complementary ranges, still with no homomorphism onto C₅.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1_H2_R1

open Finset
open scoped Classical

/-- The 38-cut bound when the ordered count is strictly above 38. -/
def H1 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  ∀ U : Finset (Fin 25), U.card = 23 →
  ¬ (∃ g : Fin 25 → Fin 5, ∀ u v, u ∈ U → v ∈ U → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  38 < (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) →
  ((∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 174 →
      ∃ c : Fin 25 → Bool,
        (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 38)

/-- The 40-cut bound when the ordered count is strictly above 40. -/
def H2 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  ∀ U : Finset (Fin 25), U.card = 23 →
  ¬ (∃ g : Fin 25 → Fin 5, ∀ u v, u ∈ U → v ∈ U → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  40 < (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) →
  ((∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 198 →
      ∃ c : Fin 25 → Bool,
        (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 40)

lemma mono_le {G : SimpleGraph (Fin 25)} (U : Finset (Fin 25)) (c : Fin 25 → Bool) :
    (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0) ≤
      ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 := by
  refine sum_le_sum ?_
  intro u _hu
  refine sum_le_sum ?_
  intro v _hv
  by_cases huv : G.Adj u v
  · by_cases hc : c u = c v
    · simp [huv, hc]
    · simp [huv, hc]
  · simp [huv]

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro hLow hHigh G hFree U hU hno
  constructor
  · intro h174
    by_cases hsmall : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0) ≤ 38
    · exact ⟨fun _ => false, (mono_le U (fun _ => false)).trans hsmall⟩
    · exact hLow G hFree U hU hno (by omega) h174
  · intro h198
    by_cases hsmall : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0) ≤ 40
    · exact ⟨fun _ => false, (mono_le U (fun _ => false)).trans hsmall⟩
    · exact hHigh G hFree U hU hno (by omega) h198

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1_H2_R1
