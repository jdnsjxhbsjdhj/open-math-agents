import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  let G : SimpleGraph (Fin 9) :=
    { Adj := fun i j => i ≠ j ∧ (2251801971660822 : ℕ).testBit ((min i j).val*9+(max i j).val) = false
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let edge := fun p i j : ℕ => i≠j ∧ p.testBit (max i j*(max i j-1)/2+min i j)=true
  ∀ P : SimpleGraph (Fin 16),
    Maximal (fun D : SimpleGraph (Fin 16) => D.CliqueFree 3) P →
    (∃ A : Set (Fin 16), ∀ i j, P.Adj i j → (i ∈ A ↔ j ∉ A)) →
    ¬G ⊑ Pᶜ → ∃ e : Fin 16 ≃ Fin 16, ∀ i j, P.Adj i j ↔ edge 0xff0003f81fc1fc3f8fe7f7ffe00000 (e i).val (e j).val

def H2 : Prop :=
  let L : List ℕ := [0xfe0000781b024c3c164d1e41010500,0xf80008d0894d21c21e01221163a960,0xf8001380a48c85c239008124239978,0xfe0004700e415431970d4e20241080,0xf8001c08d08a51582d008148429cf8,0x213504a81a81975021306508004021,0xfe0000d809c33039162d8e4040a100,0x22950c48918a15f07a00804040f0c0,0xf8000c60a48c85e00f00c124239958,0xf8001130864384a6325c0211896113,0xfe0006600cc2a84b0d255f00211200,0x614d8530164164c6d266c728000510,0x1f2193b0780fcd0cc298580c30000,0xfe0000780d8154499d0e8f00810600,0xf8001c80a88d05c20f0082282315f8,0xfe0000f00b412c439e0f0f01020840,0x8ea1c5984d834f0b0060142852a04,0x99e19b909c61d23e2088486182200,0xfc000f807c04e49cb8dc60012499b3,0x31c746e1c8dc7380180c0c000070de,0xff0003f81fc1fc3f8fe7f7ffe00000]
  let G : SimpleGraph (Fin 9) :=
    { Adj := fun i j => i ≠ j ∧ (2251801971660822 : ℕ).testBit ((min i j).val*9+(max i j).val) = false
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let edge := fun p i j : ℕ => i≠j ∧ p.testBit (max i j*(max i j-1)/2+min i j)=true
  ∀ P : SimpleGraph (Fin 16),
    Maximal (fun D : SimpleGraph (Fin 16) => D.CliqueFree 3) P →
    ¬(∃ A : Set (Fin 16), ∀ i j, P.Adj i j → (i ∈ A ↔ j ∉ A)) →
    ¬G ⊑ Pᶜ → ∃ p ∈ L, ∃ e : Fin 16 ≃ Fin 16, ∀ i j, P.Adj i j ↔ edge p (e i).val (e j).val

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro bipartite nonbipartite P maximal avoids
  by_cases h : ∃ A : Set (Fin 16), ∀ i j, P.Adj i j → (i ∈ A ↔ j ∉ A)
  · obtain ⟨e, he⟩ := bipartite P maximal h avoids
    exact ⟨0xff0003f81fc1fc3f8fe7f7ffe00000, by decide, e, he⟩
  · exact nonbipartite P maximal h avoids

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1
