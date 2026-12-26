import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1

private abbrev Space (α : Type) := α → ZMod 2

private abbrev act {α : Type} (g : Equiv.Perm α) (v : Space α) : Space α :=
  fun x => v (g⁻¹ x)

private def difference (g : Equiv.Perm (Fin 32)) : Space (Fin 32) →ₗ[ZMod 2] Space (Fin 32) where
  toFun v := act g v - v
  map_add' x y := by
    funext i
    change (x (g⁻¹ i) + y (g⁻¹ i)) - (x i + y i) = _
    change _ = (x (g⁻¹ i) - x i) + (y (g⁻¹ i) - y i)
    ring
  map_smul' c v := by
    funext i
    change c * v (g⁻¹ i) - c * v i = c * (v (g⁻¹ i) - v i)
    ring

private def augmentation (G : Subgroup (Equiv.Perm (Fin 32))) :
    Submodule (ZMod 2) (Space (Fin 32) →ₗ[ZMod 2] Space (Fin 32)) :=
  Submodule.span (ZMod 2) (difference '' (G : Set (Equiv.Perm (Fin 32))))

private abbrev Blocks := Fin 2 → Fin 2 → (Space (Fin 32) →ₗ[ZMod 2] Space (Fin 32))

private def blockMap (D : Blocks) : (Fin 2 → Space (Fin 32)) →ₗ[ZMod 2] (Fin 2 → Space (Fin 32)) :=
  LinearMap.pi (fun i => ∑ j, (D i j).comp (LinearMap.proj j))

private def RankWitness (G : Subgroup (Equiv.Perm (Fin 32))) : Prop :=
  ∃ D : Blocks, (∀ i j, D i j ∈ augmentation G) ∧
    49 ≤ Module.finrank (ZMod 2) (LinearMap.range (blockMap D))

private def cycle (xs : List (Fin 32)) : Equiv.Perm (Fin 32) := xs.formPerm

-- TransitiveGroup 32 145717
private def specialGenerators : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 29, 2, 31] * cycle [1, 28, 3, 30] * cycle [4, 9, 6, 11] * cycle [5, 8, 7, 10] * cycle [12, 18, 14, 16] * cycle [13, 19, 15, 17] * cycle [20, 24, 22, 26] * cycle [21, 25, 23, 27],
   cycle [0, 25, 2, 27] * cycle [1, 24, 3, 26] * cycle [4, 15, 6, 13] * cycle [5, 14, 7, 12] * cycle [8, 17, 10, 19] * cycle [9, 16, 11, 18] * cycle [20, 29, 22, 31] * cycle [21, 28, 23, 30],
   cycle [0, 22, 1, 23] * cycle [2, 20, 3, 21] * cycle [4, 17, 5, 16] * cycle [6, 19, 7, 18] * cycle [8, 15, 9, 14] * cycle [10, 13, 11, 12] * cycle [24, 29, 25, 28] * cycle [26, 31, 27, 30],
   cycle [0, 6] * cycle [1, 7] * cycle [2, 4] * cycle [3, 5] * cycle [8, 31] * cycle [9, 30] * cycle [10, 29] * cycle [11, 28] * cycle [12, 25] * cycle [13, 24] * cycle [14, 27] * cycle [15, 26] * cycle [16, 20] * cycle [17, 21] * cycle [18, 22] * cycle [19, 23],
   cycle [0, 3] * cycle [1, 2] * cycle [12, 14] * cycle [13, 15] * cycle [16, 18] * cycle [17, 19] * cycle [20, 21] * cycle [22, 23] * cycle [24, 25] * cycle [26, 27] * cycle [28, 31] * cycle [29, 30],
   cycle [0, 6] * cycle [1, 7] * cycle [2, 4] * cycle [3, 5] * cycle [8, 30] * cycle [9, 31] * cycle [10, 28] * cycle [11, 29] * cycle [12, 24] * cycle [13, 25] * cycle [14, 26] * cycle [15, 27] * cycle [16, 20] * cycle [17, 21] * cycle [18, 22] * cycle [19, 23],
   cycle [0, 27, 3, 24] * cycle [1, 26, 2, 25] * cycle [4, 12, 7, 15] * cycle [5, 13, 6, 14] * cycle [8, 19, 11, 16] * cycle [9, 18, 10, 17] * cycle [20, 31, 23, 28] * cycle [21, 30, 22, 29],
   cycle [0, 14, 2, 12] * cycle [1, 15, 3, 13] * cycle [4, 27, 6, 25] * cycle [5, 26, 7, 24] * cycle [8, 21, 10, 23] * cycle [9, 20, 11, 22] * cycle [16, 30, 18, 28] * cycle [17, 31, 19, 29],
   cycle [0, 16, 3, 19] * cycle [1, 17, 2, 18] * cycle [4, 20, 7, 23] * cycle [5, 21, 6, 22] * cycle [8, 24, 11, 27] * cycle [9, 25, 10, 26] * cycle [12, 31, 15, 28] * cycle [13, 30, 14, 29]]


private def model (L : List (Equiv.Perm (Fin 32))) : Subgroup (Equiv.Perm (Fin 32)) :=
  Subgroup.closure {a | a ∈ L}

private def evalVector (n : ℕ) : Fin 2 → Space (Fin 32) :=
  fun i x => if n.testBit (i.val * 32 + x.val) then 1 else 0

private def readEntry (v : Fin 2 → Space (Fin 32)) (n : Fin 64) : ZMod 2 :=
  v ⟨n.val / 32, by omega⟩ ⟨n.val % 32, Nat.mod_lt _ (by decide +kernel)⟩

private theorem rank_of_pivots (D : Blocks) (ins : Fin 49 → ℕ) (outs : Fin 49 → Fin 64)
    (h : ∀ i j, readEntry (blockMap D (evalVector (ins i))) (outs j) =
      if i = j then 1 else 0) :
    49 ≤ Module.finrank (ZMod 2) (LinearMap.range (blockMap D)) := by
  let C : LinearMap.range (blockMap D) →ₗ[ZMod 2] (Fin 49 → ZMod 2) :=
    { toFun (v : (blockMap D).range) j := readEntry v.1 (outs j),
      map_add' _ _ := rfl,
      map_smul' _ _ := rfl }
  let v (i : Fin 49) : LinearMap.range (blockMap D) :=
    ⟨blockMap D (evalVector (ins i)), ⟨evalVector (ins i), rfl⟩⟩
  have he : C ∘ v = (Pi.basisFun (ZMod 2) (Fin 49) : Fin 49 → Fin 49 → ZMod 2) := by
    funext i j
    change readEntry (blockMap D (evalVector (ins i))) (outs j) = Pi.basisFun (ZMod 2) _ i j
    rw [h, Pi.basisFun_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij]
  have hC : LinearIndependent (ZMod 2) (C ∘ v) := by
    rw [he]
    exact (Pi.basisFun (ZMod 2) (Fin 49)).linearIndependent
  simpa only [Fintype.card_fin] using (LinearIndependent.of_comp C hC).fintype_card_le_finrank

private theorem difference_mem_model (L : List (Equiv.Perm (Fin 32)))
    (a : Equiv.Perm (Fin 32)) (ha : a ∈ L) : difference a ∈ augmentation (model L) :=
  Submodule.subset_span ⟨a, Subgroup.subset_closure ha, rfl⟩

private def word (L : List (Equiv.Perm (Fin 32))) (w : List ℕ) :
    Equiv.Perm (Fin 32) := (w.map (fun i => L[i]?.getD 1)).prod

private theorem word_mem (L : List (Equiv.Perm (Fin 32))) (w : List ℕ) :
    word L w ∈ model L := by
  apply (model L).list_prod_mem
  simp only [List.mem_map]
  rintro _ ⟨i, _, rfl⟩
  by_cases hi : i < L.length
  · rw [List.getElem?_eq_getElem hi]
    exact Subgroup.subset_closure (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    exact (model L).one_mem

private def wordBlocks (L : List (Equiv.Perm (Fin 32)))
    (w : Fin 2 → Fin 2 → List (List ℕ)) : Blocks :=
  fun i j => ((w i j).map (fun a => difference (word L a))).sum

private theorem wordBlocks_mem (L : List (Equiv.Perm (Fin 32)))
    (w : Fin 2 → Fin 2 → List (List ℕ)) (i j : Fin 2) :
    wordBlocks L w i j ∈ augmentation (model L) := by
  apply (augmentation (model L)).list_sum_mem
  simp only [List.mem_map]
  rintro _ ⟨a, _, rfl⟩
  exact Submodule.subset_span ⟨word L a, word_mem L a, rfl⟩

private theorem witness_of_pivots (L : List (Equiv.Perm (Fin 32)))
    (w : Fin 2 → Fin 2 → List (List ℕ)) (ins : Fin 49 → ℕ) (outs : Fin 49 → Fin 64)
    (h : ∀ i j, readEntry (blockMap (wordBlocks L w) (evalVector (ins i))) (outs j) =
      if i = j then 1 else 0) : RankWitness (model L) :=
  ⟨wordBlocks L w, wordBlocks_mem L w, rank_of_pivots _ ins outs h⟩
private def c145717Words : Fin 2 → Fin 2 → List (List ℕ) :=
  ![![[[2]], [[1]]], ![[[8]], []]]
private def c145717Ins : Fin 49 → ℕ :=
  ![72110634350700800, 72057602627862528, 35459249995776, 18139415406953, 564049465049088, 283673999966208, 17592186044416, 35184372088832, 137438953472, 68719476736, 2199023255552, 1099511627776, 292470092988416, 568447511560192, 1234297998323116294, 1162786322937938022, 72369294461528326, 8589934592, 4294967296, 72057636987600896, 72110617170831616, 1225290799068375302, 4503599627370496, 76880238331584512, 1153830072441270022, 72368194949769476, 1162788521961259111, 1162255533695434790, 72058702140538896, 1225290657368009478, 4503676953559296, 4503741898178560, 1225290739207301382, 1162786322937938023, 72369294461528324, 327929343246336, 586586926442857, 1099511627792, 2199023255584, 1162786322933743718, 72369294469065209, 68719476992, 137438953984, 1225887692181892870, 4804943139571968, 1225290807926745350, 4503604459208704, 318858372063232, 581641651097600]
private def c145717Outs : Fin 49 → Fin 64 :=
  ![2, 3, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 38, 39, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
private def c145717Entry (i j : Fin 49) : Prop :=
  readEntry (blockMap (wordBlocks specialGenerators c145717Words) (evalVector (c145717Ins i))) (c145717Outs j) =
    if i = j then 1 else 0
private instance (i j : Fin 49) : Decidable (c145717Entry i j) := by
  unfold c145717Entry
  infer_instance
private theorem c145717Row0 : ∀ j, c145717Entry 0 j := by decide +kernel
private theorem c145717Row1 : ∀ j, c145717Entry 1 j := by decide +kernel
private theorem c145717Row2 : ∀ j, c145717Entry 2 j := by decide +kernel
private theorem c145717Row3 : ∀ j, c145717Entry 3 j := by decide +kernel
private theorem c145717Row4 : ∀ j, c145717Entry 4 j := by decide +kernel
private theorem c145717Row5 : ∀ j, c145717Entry 5 j := by decide +kernel
private theorem c145717Row6 : ∀ j, c145717Entry 6 j := by decide +kernel
private theorem c145717Row7 : ∀ j, c145717Entry 7 j := by decide +kernel
private theorem c145717Row8 : ∀ j, c145717Entry 8 j := by decide +kernel
private theorem c145717Row9 : ∀ j, c145717Entry 9 j := by decide +kernel
private theorem c145717Row10 : ∀ j, c145717Entry 10 j := by decide +kernel
private theorem c145717Row11 : ∀ j, c145717Entry 11 j := by decide +kernel
private theorem c145717Row12 : ∀ j, c145717Entry 12 j := by decide +kernel
private theorem c145717Row13 : ∀ j, c145717Entry 13 j := by decide +kernel
private theorem c145717Row14 : ∀ j, c145717Entry 14 j := by decide +kernel
private theorem c145717Row15 : ∀ j, c145717Entry 15 j := by decide +kernel
private theorem c145717Row16 : ∀ j, c145717Entry 16 j := by decide +kernel
private theorem c145717Row17 : ∀ j, c145717Entry 17 j := by decide +kernel
private theorem c145717Row18 : ∀ j, c145717Entry 18 j := by decide +kernel
private theorem c145717Row19 : ∀ j, c145717Entry 19 j := by decide +kernel
private theorem c145717Row20 : ∀ j, c145717Entry 20 j := by decide +kernel
private theorem c145717Row21 : ∀ j, c145717Entry 21 j := by decide +kernel
private theorem c145717Row22 : ∀ j, c145717Entry 22 j := by decide +kernel
private theorem c145717Row23 : ∀ j, c145717Entry 23 j := by decide +kernel
private theorem c145717Row24 : ∀ j, c145717Entry 24 j := by decide +kernel
private theorem c145717Row25 : ∀ j, c145717Entry 25 j := by decide +kernel
private theorem c145717Row26 : ∀ j, c145717Entry 26 j := by decide +kernel
private theorem c145717Row27 : ∀ j, c145717Entry 27 j := by decide +kernel
private theorem c145717Row28 : ∀ j, c145717Entry 28 j := by decide +kernel
private theorem c145717Row29 : ∀ j, c145717Entry 29 j := by decide +kernel
private theorem c145717Row30 : ∀ j, c145717Entry 30 j := by decide +kernel
private theorem c145717Row31 : ∀ j, c145717Entry 31 j := by decide +kernel
private theorem c145717Row32 : ∀ j, c145717Entry 32 j := by decide +kernel
private theorem c145717Row33 : ∀ j, c145717Entry 33 j := by decide +kernel
private theorem c145717Row34 : ∀ j, c145717Entry 34 j := by decide +kernel
private theorem c145717Row35 : ∀ j, c145717Entry 35 j := by decide +kernel
private theorem c145717Row36 : ∀ j, c145717Entry 36 j := by decide +kernel
private theorem c145717Row37 : ∀ j, c145717Entry 37 j := by decide +kernel
private theorem c145717Row38 : ∀ j, c145717Entry 38 j := by decide +kernel
private theorem c145717Row39 : ∀ j, c145717Entry 39 j := by decide +kernel
private theorem c145717Row40 : ∀ j, c145717Entry 40 j := by decide +kernel
private theorem c145717Row41 : ∀ j, c145717Entry 41 j := by decide +kernel
private theorem c145717Row42 : ∀ j, c145717Entry 42 j := by decide +kernel
private theorem c145717Row43 : ∀ j, c145717Entry 43 j := by decide +kernel
private theorem c145717Row44 : ∀ j, c145717Entry 44 j := by decide +kernel
private theorem c145717Row45 : ∀ j, c145717Entry 45 j := by decide +kernel
private theorem c145717Row46 : ∀ j, c145717Entry 46 j := by decide +kernel
private theorem c145717Row47 : ∀ j, c145717Entry 47 j := by decide +kernel
private theorem c145717Row48 : ∀ j, c145717Entry 48 j := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem c145717 : RankWitness (model specialGenerators) := by
  apply witness_of_pivots specialGenerators c145717Words c145717Ins c145717Outs
  change ∀ i j, c145717Entry i j
  intro i
  fin_cases i
  · exact c145717Row0
  · exact c145717Row1
  · exact c145717Row2
  · exact c145717Row3
  · exact c145717Row4
  · exact c145717Row5
  · exact c145717Row6
  · exact c145717Row7
  · exact c145717Row8
  · exact c145717Row9
  · exact c145717Row10
  · exact c145717Row11
  · exact c145717Row12
  · exact c145717Row13
  · exact c145717Row14
  · exact c145717Row15
  · exact c145717Row16
  · exact c145717Row17
  · exact c145717Row18
  · exact c145717Row19
  · exact c145717Row20
  · exact c145717Row21
  · exact c145717Row22
  · exact c145717Row23
  · exact c145717Row24
  · exact c145717Row25
  · exact c145717Row26
  · exact c145717Row27
  · exact c145717Row28
  · exact c145717Row29
  · exact c145717Row30
  · exact c145717Row31
  · exact c145717Row32
  · exact c145717Row33
  · exact c145717Row34
  · exact c145717Row35
  · exact c145717Row36
  · exact c145717Row37
  · exact c145717Row38
  · exact c145717Row39
  · exact c145717Row40
  · exact c145717Row41
  · exact c145717Row42
  · exact c145717Row43
  · exact c145717Row44
  · exact c145717Row45
  · exact c145717Row46
  · exact c145717Row47
  · exact c145717Row48

theorem special_witness : H4 := c145717

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1.H4 :=
  OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1.special_witness
