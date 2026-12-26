import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Set.Card

-- Credit: @bigdegenenergy

/-! Reduction of 16 <= Erdos1182.F 9 /\ 18 <= Erdos1182.F 10 into the 9-vertex
sparse covering, the 9-vertex template Ramsey embedding, and the 10-vertex lower bound. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1
open SimpleGraph

/-- Every connected 9-vertex graph with 16 edges embeds in the 9-vertex dense template. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 9), G.Connected → G.edgeSet.ncard = 16 →
    ∃ m ∈ ([2251801971660822] : List ℕ), ∃ e : Fin 9 ↪ Fin 9, ∀ i j, G.Adj i j →
      m.testBit ((min (e i) (e j)).val * 9 + (max (e i) (e j)).val) = false

/-- Every triangle-free 17-vertex graph has the 9-vertex dense template in its complement. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j : Fin 9, i ≠ j →
      (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false → ¬ C.Adj (f i) (f j)

/-- Lower bound for F(10). -/
def H3 : Prop :=
  18 ≤ Erdos1182.F 10

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.H3 := by
  intro h1 h2 h3
  refine ⟨?_, h3⟩
  apply Erdos1182.le_F (by decide)
  intro G gc ge
  apply OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.sufficient (by decide) G gc
  intro C ht
  obtain ⟨D, hGD, hDeq⟩ := OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.enlarge G ge (by decide)
  obtain ⟨m, hm, e, he⟩ := h1 D (gc.mono hGD) hDeq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  obtain ⟨f, hf⟩ := h2 C ht
  refine ⟨⟨⟨fun i => f (e i), ?_⟩, f.injective.comp e.injective⟩⟩
  intro i j hij
  exact ⟨(f.injective.comp e.injective).ne hij.ne, hf _ _ (e.injective.ne hij.ne) (he _ _ (hGD hij))⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1
