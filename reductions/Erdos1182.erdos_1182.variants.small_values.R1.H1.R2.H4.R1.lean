import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Set.Card

-- Credit: @bigdegenenergy

/-! Reduction of 23 <= Erdos1182.F 11 /\ 23 <= Erdos1182.F 12 into the 11- and 12-vertex
sparse coverings and the corresponding dense template Ramsey embeddings. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1
open SimpleGraph

/-- Cover connected 11- and 12-vertex graphs with 23 edges by the tabulated dense templates. -/
def H1 : Prop :=
  (∀ G : SimpleGraph (Fin 11), G.Connected → G.edgeSet.ncard = 23 →
    ∃ mask ∈ ([158495020111019088292975255562, 9444734656926049394710] : List ℕ), ∃ e : Fin 11 ↪ Fin 11,
      ∀ i j, G.Adj i j → mask.testBit ((min (e i) (e j)).val * 11 + (max (e i) (e j)).val) = false) ∧
  (∀ G : SimpleGraph (Fin 12), G.Connected → G.edgeSet.ncard = 23 →
    ∃ mask ∈ ([14855280693082744087392632874, 4951760378943817067685560330, 604831853708092460023990, 40564825856395375891792278241302] : List ℕ), ∃ e : Fin 12 ↪ Fin 12,
      ∀ i j, G.Adj i j → mask.testBit ((min (e i) (e j)).val * 12 + (max (e i) (e j)).val) = false)

/-- Embed the two 11-vertex dense templates in the complement of every triangle-free 21-vertex graph. -/
def H2 : Prop :=
  ∀ mask ∈ ([158495020111019088292975255562, 9444734656926049394710] : List ℕ),
    ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
      ∃ f : Fin 11 ↪ Fin 21, ∀ i j : Fin 11, i ≠ j →
        mask.testBit ((min i j).val * 11 + (max i j).val) = false → ¬ C.Adj (f i) (f j)

/-- Embed the four 12-vertex dense templates in the complement of every triangle-free 23-vertex graph. -/
def H3 : Prop :=
  ∀ mask ∈ ([14855280693082744087392632874, 4951760378943817067685560330, 604831853708092460023990, 40564825856395375891792278241302] : List ℕ),
    ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
      ∃ f : Fin 12 ↪ Fin 23, ∀ i j : Fin 12, i ≠ j →
        mask.testBit ((min i j).val * 12 + (max i j).val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.H4 := by
  intro h1 h2 h3
  refine ⟨?_, ?_⟩
  · apply Erdos1182.le_F (by decide)
    intro G gc ge
    apply OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.sufficient (by decide) G gc
    intro C ht
    obtain ⟨D, hGD, hDeq⟩ := OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.enlarge G ge (by decide)
    obtain ⟨m, hm, e, he⟩ := h1.1 D (gc.mono hGD) hDeq
    obtain ⟨f, hf⟩ := h2 m hm C ht
    refine ⟨⟨⟨fun i => f (e i), ?_⟩, f.injective.comp e.injective⟩⟩
    intro i j hij
    exact ⟨(f.injective.comp e.injective).ne hij.ne, hf _ _ (e.injective.ne hij.ne) (he _ _ (hGD hij))⟩
  · apply Erdos1182.le_F (by decide)
    intro G gc ge
    apply OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.sufficient (by decide) G gc
    intro C ht
    obtain ⟨D, hGD, hDeq⟩ := OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.enlarge G ge (by decide)
    obtain ⟨m, hm, e, he⟩ := h1.2 D (gc.mono hGD) hDeq
    obtain ⟨f, hf⟩ := h3 m hm C ht
    refine ⟨⟨⟨fun i => f (e i), ?_⟩, f.injective.comp e.injective⟩⟩
    intro i j hij
    exact ⟨(f.injective.comp e.injective).ne hij.ne, hf _ _ (e.injective.ne hij.ne) (he _ _ (hGD hij))⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1
