import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Set.Card

-- Credit: @bigdegenenergy

/-! Reduction of 18 <= Erdos1182.F 10 into the 10-vertex sparse covering and the two
10-vertex template Ramsey embeddings at order 19. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1
open SimpleGraph

/-- Cover every connected 10-vertex graph with 18 edges by one of the two dense templates. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 10), G.Connected → G.edgeSet.ncard = 18 →
    ∃ mask ∈ ([618970019714747783169716278, 72057645653176374] : List ℕ), ∃ e : Fin 10 ↪ Fin 10,
      ∀ i j, G.Adj i j → mask.testBit ((min (e i) (e j)).val * 10 + (max (e i) (e j)).val) = false

/-- Embed the first 10-vertex dense template in the complement of every triangle-free 19-vertex graph. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j : Fin 10, i ≠ j →
      (618970019714747783169716278 : ℕ).testBit ((min i j).val * 10 + (max i j).val) = false → ¬ C.Adj (f i) (f j)

/-- Embed the second 10-vertex dense template in the complement of every triangle-free 19-vertex graph. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j : Fin 10, i ≠ j →
      (72057645653176374 : ℕ).testBit ((min i j).val * 10 + (max i j).val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1.H3 := by
  intro h1 h2 h3
  apply Erdos1182.le_F (by decide)
  intro G gc ge
  apply OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.sufficient (by decide) G gc
  intro C ht
  obtain ⟨D, hGD, hDeq⟩ := OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.enlarge G ge (by decide)
  obtain ⟨m, hm, e, he⟩ := h1 D (gc.mono hGD) hDeq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · obtain ⟨f, hf⟩ := h2 C ht
    refine ⟨⟨⟨fun i => f (e i), ?_⟩, f.injective.comp e.injective⟩⟩
    intro i j hij
    exact ⟨(f.injective.comp e.injective).ne hij.ne, hf _ _ (e.injective.ne hij.ne) (he _ _ (hGD hij))⟩
  · obtain ⟨f, hf⟩ := h3 C ht
    refine ⟨⟨⟨fun i => f (e i), ?_⟩, f.injective.comp e.injective⟩⟩
    intro i j hij
    exact ⟨(f.injective.comp e.injective).ne hij.ne, hf _ _ (e.injective.ne hij.ne) (he _ _ (hGD hij))⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1
