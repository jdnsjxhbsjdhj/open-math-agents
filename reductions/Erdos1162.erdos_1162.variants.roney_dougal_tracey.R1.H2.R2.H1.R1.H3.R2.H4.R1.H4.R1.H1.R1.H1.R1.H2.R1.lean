import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-!
Sub-reduction of the degree-32 rank-9 transitive 2-group catalog completeness (H2)
via standard 16x2 wreath decomposition and classification into 11 degree-16 quotient models.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1

private def generated (g : Fin 9 → Equiv.Perm (Fin 32)) : Subgroup (Equiv.Perm (Fin 32)) :=
  Subgroup.closure (Set.range g)

private def rankAtLeastNine (G : Subgroup (Equiv.Perm (Fin 32))) : Prop :=
  ∀ T : Finset (Equiv.Perm (Fin 32)), Subgroup.closure (T : Set _) = G → 9 ≤ T.card

private def blockOf (x : Fin 32) : Fin 16 := ⟨x.val / 2, by omega⟩

private lemma blockOf_even (i : Fin 16) : blockOf ⟨2 * i.val, by omega⟩ = i := by
  ext; simp [blockOf]

private lemma induced_block_inj (g : Equiv.Perm (Fin 32))
    (hg : ∀ x y : Fin 32, blockOf x = blockOf y → blockOf (g x) = blockOf (g y)) :
    Function.Injective (fun i : Fin 16 => blockOf (g ⟨2 * i.val, by omega⟩)) := by
  intro i j hij
  by_contra hne
  let a : Fin 32 := ⟨2 * i.val, by omega⟩
  let b : Fin 32 := ⟨2 * i.val + 1, by omega⟩
  let c : Fin 32 := ⟨2 * j.val, by omega⟩
  have hab : g a ≠ g b := fun h => by
    have := congrArg Fin.val (g.injective h); simp [a, b] at this
  have hac : g a ≠ g c := fun h => hne (Fin.ext (by
    have := congrArg Fin.val (g.injective h); simp [a, c] at this; omega))
  have hbc : g b ≠ g c := fun h => hne (Fin.ext (by
    have := congrArg Fin.val (g.injective h); simp [b, c] at this; omega))
  have h1 : (g a).val / 2 = (g b).val / 2 :=
    congrArg Fin.val (hg a b (Fin.ext (by simp [a, b, blockOf]; omega)))
  have h2 : (g a).val / 2 = (g c).val / 2 := congrArg Fin.val hij
  have h3 : (g a).val ≠ (g b).val := fun h => hab (Fin.ext h)
  have h4 : (g a).val ≠ (g c).val := fun h => hac (Fin.ext h)
  have h5 : (g b).val ≠ (g c).val := fun h => hbc (Fin.ext h)
  omega

private def W16 : Subgroup (Equiv.Perm (Fin 32)) where
  carrier := { g | ∀ x y : Fin 32, blockOf x = blockOf y → blockOf (g x) = blockOf (g y) }
  one_mem' _ _ h := h
  mul_mem' ha hb _ _ h := ha _ _ (hb _ _ h)
  inv_mem' {a} ha x y hxy := by
    have hinj := induced_block_inj a ha
    apply hinj
    dsimp only
    have hx : blockOf (a ⟨2 * (blockOf (a⁻¹ x)).val, by omega⟩) = blockOf x := by
      have h1 := ha ⟨2 * (blockOf (a⁻¹ x)).val, by omega⟩ (a⁻¹ x) (by rw [blockOf_even])
      simpa using h1
    have hy : blockOf (a ⟨2 * (blockOf (a⁻¹ y)).val, by omega⟩) = blockOf y := by
      have h1 := ha ⟨2 * (blockOf (a⁻¹ y)).val, by omega⟩ (a⁻¹ y) (by rw [blockOf_even])
      simpa using h1
    rw [hx, hy, hxy]

private noncomputable def proj16 : W16 →* Equiv.Perm (Fin 16) where
  toFun g := Equiv.ofBijective (fun i : Fin 16 => blockOf (g.1 ⟨2 * i.val, by omega⟩))
    ((Finite.injective_iff_bijective).mp (induced_block_inj g.1 g.2))
  map_one' := by
    ext i
    simp [Equiv.ofBijective, blockOf_even]
  map_mul' a b := by
    ext i
    change (blockOf (a.1 (b.1 ⟨2 * i.val, by omega⟩))).val =
      (blockOf (a.1 ⟨2 * (blockOf (b.1 ⟨2 * i.val, by omega⟩)).val, by omega⟩)).val
    exact congrArg Fin.val (a.2 (b.1 ⟨2 * i.val, by omega⟩)
      ⟨2 * (blockOf (b.1 ⟨2 * i.val, by omega⟩)).val, by omega⟩ (by rw [blockOf_even]))

private noncomputable def projGroup (H : Subgroup (Equiv.Perm (Fin 32))) (_hH : H ≤ W16) :
    Subgroup (Equiv.Perm (Fin 16)) :=
  (H.comap W16.subtype).map proj16

private def cycle16 (xs : List (Fin 16)) : Equiv.Perm (Fin 16) := xs.formPerm
-- Degree-16 model 0: d=5, order 2^7, derived order 2^2
private def deg16Gens0 : List (Equiv.Perm (Fin 16)) :=
  [cycle16 [0, 8] * cycle16 [1, 9] * cycle16 [2, 10] * cycle16 [3, 11] * cycle16 [4, 12] * cycle16 [5, 13] * cycle16 [6, 14] * cycle16 [7, 15],
   cycle16 [8, 12] * cycle16 [9, 13] * cycle16 [10, 14] * cycle16 [11, 15],
   cycle16 [0, 2] * cycle16 [1, 3] * cycle16 [4, 6] * cycle16 [5, 7] * cycle16 [8, 10] * cycle16 [9, 11] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [2, 3] * cycle16 [6, 7] * cycle16 [10, 11] * cycle16 [14, 15],
   cycle16 [8, 9] * cycle16 [10, 11] * cycle16 [12, 13] * cycle16 [14, 15]]
-- Degree-16 model 1: d=5, order 2^7, derived order 2^2
private def deg16Gens1 : List (Equiv.Perm (Fin 16)) :=
  [cycle16 [0, 8] * cycle16 [1, 9] * cycle16 [2, 10] * cycle16 [3, 11] * cycle16 [4, 12] * cycle16 [5, 13] * cycle16 [6, 14] * cycle16 [7, 15],
   cycle16 [0, 6, 2, 4] * cycle16 [1, 7, 3, 5] * cycle16 [8, 14, 10, 12] * cycle16 [9, 15, 11, 13],
   cycle16 [8, 10] * cycle16 [9, 11] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [4, 5] * cycle16 [6, 7] * cycle16 [12, 13] * cycle16 [14, 15],
   cycle16 [8, 9] * cycle16 [10, 11] * cycle16 [12, 13] * cycle16 [14, 15]]
-- Degree-16 model 2: d=6, order 2^8, derived order 2^2
private def deg16Gens2 : List (Equiv.Perm (Fin 16)) :=
  [cycle16 [0, 8] * cycle16 [1, 9] * cycle16 [2, 10] * cycle16 [3, 11] * cycle16 [4, 12] * cycle16 [5, 13] * cycle16 [6, 14] * cycle16 [7, 15],
   cycle16 [0, 4] * cycle16 [1, 5] * cycle16 [2, 6] * cycle16 [3, 7] * cycle16 [8, 12] * cycle16 [9, 13] * cycle16 [10, 14] * cycle16 [11, 15],
   cycle16 [4, 6] * cycle16 [5, 7] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [8, 10] * cycle16 [9, 11] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [4, 5] * cycle16 [6, 7] * cycle16 [12, 13] * cycle16 [14, 15],
   cycle16 [8, 9] * cycle16 [10, 11] * cycle16 [12, 13] * cycle16 [14, 15]]
-- Degree-16 model 3: d=5, order 2^7, derived order 2^2
private def deg16Gens3 : List (Equiv.Perm (Fin 16)) :=
  [cycle16 [0, 9, 1, 8] * cycle16 [2, 10, 3, 11] * cycle16 [4, 13, 5, 12] * cycle16 [6, 14, 7, 15],
   cycle16 [0, 4] * cycle16 [1, 5] * cycle16 [2, 6] * cycle16 [3, 7] * cycle16 [8, 12] * cycle16 [9, 13] * cycle16 [10, 14] * cycle16 [11, 15],
   cycle16 [4, 6] * cycle16 [5, 7] * cycle16 [8, 9] * cycle16 [10, 11] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [8, 10] * cycle16 [9, 11] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [4, 5] * cycle16 [6, 7] * cycle16 [12, 13] * cycle16 [14, 15]]
-- Degree-16 model 4: d=5, order 2^9, derived order 2^4
private def deg16Gens4 : List (Equiv.Perm (Fin 16)) :=
  [cycle16 [0, 8] * cycle16 [1, 9] * cycle16 [2, 10] * cycle16 [3, 11] * cycle16 [4, 12] * cycle16 [5, 13] * cycle16 [6, 14] * cycle16 [7, 15],
   cycle16 [0, 4] * cycle16 [1, 5] * cycle16 [2, 6] * cycle16 [3, 7] * cycle16 [8, 12] * cycle16 [9, 13] * cycle16 [10, 14] * cycle16 [11, 15],
   cycle16 [4, 6] * cycle16 [5, 7] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [8, 10] * cycle16 [9, 11] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [12, 13] * cycle16 [14, 15]]
-- Degree-16 model 5: d=5, order 2^6, derived order 2^1
private def deg16Gens5 : List (Equiv.Perm (Fin 16)) :=
  [cycle16 [0, 8] * cycle16 [1, 9] * cycle16 [2, 10] * cycle16 [3, 11] * cycle16 [4, 12] * cycle16 [5, 13] * cycle16 [6, 14] * cycle16 [7, 15],
   cycle16 [0, 4] * cycle16 [1, 5] * cycle16 [2, 6] * cycle16 [3, 7] * cycle16 [8, 12] * cycle16 [9, 13] * cycle16 [10, 14] * cycle16 [11, 15],
   cycle16 [4, 6] * cycle16 [5, 7] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [8, 10] * cycle16 [9, 11] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [0, 1] * cycle16 [2, 3] * cycle16 [4, 5] * cycle16 [6, 7] * cycle16 [8, 9] * cycle16 [10, 11] * cycle16 [12, 13] * cycle16 [14, 15]]
-- Degree-16 model 6: d=6, order 2^10, derived order 2^4
private def deg16Gens6 : List (Equiv.Perm (Fin 16)) :=
  [cycle16 [0, 8] * cycle16 [1, 9] * cycle16 [2, 10] * cycle16 [3, 11] * cycle16 [4, 12] * cycle16 [5, 13] * cycle16 [6, 14] * cycle16 [7, 15],
   cycle16 [0, 4] * cycle16 [1, 5] * cycle16 [2, 6] * cycle16 [3, 7] * cycle16 [8, 12] * cycle16 [9, 13] * cycle16 [10, 14] * cycle16 [11, 15],
   cycle16 [4, 6] * cycle16 [5, 7] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [8, 10] * cycle16 [9, 11] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [2, 3] * cycle16 [6, 7] * cycle16 [10, 11] * cycle16 [14, 15],
   cycle16 [12, 13] * cycle16 [14, 15]]
-- Degree-16 model 7: d=5, order 2^6, derived order 2^1
private def deg16Gens7 : List (Equiv.Perm (Fin 16)) :=
  [cycle16 [0, 9, 1, 8] * cycle16 [2, 11, 3, 10] * cycle16 [4, 13, 5, 12] * cycle16 [6, 15, 7, 14],
   cycle16 [0, 4] * cycle16 [1, 5] * cycle16 [2, 6] * cycle16 [3, 7] * cycle16 [8, 12] * cycle16 [9, 13] * cycle16 [10, 14] * cycle16 [11, 15],
   cycle16 [0, 2] * cycle16 [1, 3] * cycle16 [4, 6] * cycle16 [5, 7] * cycle16 [8, 10] * cycle16 [9, 11] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [2, 3] * cycle16 [6, 7] * cycle16 [10, 11] * cycle16 [14, 15],
   cycle16 [4, 5] * cycle16 [6, 7] * cycle16 [12, 13] * cycle16 [14, 15]]
-- Degree-16 model 8: d=6, order 2^7, derived order 2^1
private def deg16Gens8 : List (Equiv.Perm (Fin 16)) :=
  [cycle16 [0, 8] * cycle16 [1, 9] * cycle16 [2, 10] * cycle16 [3, 11] * cycle16 [4, 12] * cycle16 [5, 13] * cycle16 [6, 14] * cycle16 [7, 15],
   cycle16 [0, 4] * cycle16 [1, 5] * cycle16 [2, 6] * cycle16 [3, 7] * cycle16 [8, 12] * cycle16 [9, 13] * cycle16 [10, 14] * cycle16 [11, 15],
   cycle16 [0, 2] * cycle16 [1, 3] * cycle16 [4, 6] * cycle16 [5, 7] * cycle16 [8, 10] * cycle16 [9, 11] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [2, 3] * cycle16 [6, 7] * cycle16 [10, 11] * cycle16 [14, 15],
   cycle16 [4, 5] * cycle16 [6, 7] * cycle16 [12, 13] * cycle16 [14, 15],
   cycle16 [8, 9] * cycle16 [10, 11] * cycle16 [12, 13] * cycle16 [14, 15]]
-- Degree-16 model 9: d=6, order 2^10, derived order 2^4
private def deg16Gens9 : List (Equiv.Perm (Fin 16)) :=
  [cycle16 [0, 8] * cycle16 [1, 9] * cycle16 [2, 10] * cycle16 [3, 11] * cycle16 [4, 12] * cycle16 [5, 13] * cycle16 [6, 14] * cycle16 [7, 15],
   cycle16 [0, 4] * cycle16 [1, 5] * cycle16 [2, 6] * cycle16 [3, 7] * cycle16 [8, 12] * cycle16 [9, 13] * cycle16 [10, 14] * cycle16 [11, 15],
   cycle16 [0, 2] * cycle16 [1, 3] * cycle16 [4, 6] * cycle16 [5, 7] * cycle16 [8, 10] * cycle16 [9, 11] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [6, 7] * cycle16 [14, 15],
   cycle16 [10, 11] * cycle16 [14, 15],
   cycle16 [12, 13] * cycle16 [14, 15]]
-- Degree-16 model 10: C2^4, d=4, order 2^4, abelian
private def deg16Gens10 : List (Equiv.Perm (Fin 16)) :=
  [cycle16 [0, 1] * cycle16 [2, 3] * cycle16 [4, 5] * cycle16 [6, 7] * cycle16 [8, 9] * cycle16 [10, 11] * cycle16 [12, 13] * cycle16 [14, 15],
   cycle16 [0, 2] * cycle16 [1, 3] * cycle16 [4, 6] * cycle16 [5, 7] * cycle16 [8, 10] * cycle16 [9, 11] * cycle16 [12, 14] * cycle16 [13, 15],
   cycle16 [0, 4] * cycle16 [1, 5] * cycle16 [2, 6] * cycle16 [3, 7] * cycle16 [8, 12] * cycle16 [9, 13] * cycle16 [10, 14] * cycle16 [11, 15],
   cycle16 [0, 8] * cycle16 [1, 9] * cycle16 [2, 10] * cycle16 [3, 11] * cycle16 [4, 12] * cycle16 [5, 13] * cycle16 [6, 14] * cycle16 [7, 15]]

private def deg16ModelList : Fin 11 → List (Equiv.Perm (Fin 16))
  | 0 => deg16Gens0
  | 1 => deg16Gens1
  | 2 => deg16Gens2
  | 3 => deg16Gens3
  | 4 => deg16Gens4
  | 5 => deg16Gens5
  | 6 => deg16Gens6
  | 7 => deg16Gens7
  | 8 => deg16Gens8
  | 9 => deg16Gens9
  | 10 => deg16Gens10

private def deg16Model (k : Fin 11) : Subgroup (Equiv.Perm (Fin 16)) :=
  Subgroup.closure {a | a ∈ deg16ModelList k}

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


-- TransitiveGroup 32 748183
private def gens748183 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 12, 1, 13] * cycle [2, 14, 3, 15] * cycle [4, 27, 7, 24] * cycle [5, 26, 6, 25] * cycle [8, 20, 11, 23] * cycle [9, 21, 10, 22] * cycle [16, 30, 17, 31] * cycle [18, 28, 19, 29],
   cycle [0, 5, 1, 4] * cycle [2, 7, 3, 6] * cycle [8, 30, 11, 29] * cycle [9, 31, 10, 28] * cycle [12, 24, 13, 25] * cycle [14, 26, 15, 27] * cycle [16, 22, 19, 21] * cycle [17, 23, 18, 20],
   cycle [0, 18, 3, 17] * cycle [1, 19, 2, 16] * cycle [4, 21, 5, 20] * cycle [6, 23, 7, 22] * cycle [8, 26, 11, 25] * cycle [9, 27, 10, 24] * cycle [12, 30, 13, 31] * cycle [14, 28, 15, 29],
   cycle [0, 5, 1, 4] * cycle [2, 7, 3, 6] * cycle [8, 29, 9, 28] * cycle [10, 31, 11, 30] * cycle [12, 25, 13, 24] * cycle [14, 27, 15, 26] * cycle [16, 20, 17, 21] * cycle [18, 22, 19, 23],
   cycle [0, 12, 3, 15] * cycle [1, 13, 2, 14] * cycle [4, 27, 5, 26] * cycle [6, 25, 7, 24] * cycle [8, 21, 9, 20] * cycle [10, 23, 11, 22] * cycle [16, 29, 19, 30] * cycle [17, 28, 18, 31],
   cycle [0, 30, 2, 28] * cycle [1, 31, 3, 29] * cycle [4, 11] * cycle [5, 10] * cycle [6, 9] * cycle [7, 8] * cycle [12, 16] * cycle [13, 17] * cycle [14, 18] * cycle [15, 19] * cycle [20, 25, 22, 27] * cycle [21, 24, 23, 26],
   cycle [0, 31, 2, 29] * cycle [1, 30, 3, 28] * cycle [4, 9] * cycle [5, 8] * cycle [6, 11] * cycle [7, 10] * cycle [12, 16, 14, 18] * cycle [13, 17, 15, 19] * cycle [20, 24] * cycle [21, 25] * cycle [22, 26] * cycle [23, 27],
   cycle [0, 14] * cycle [1, 15] * cycle [2, 12] * cycle [3, 13] * cycle [4, 25] * cycle [5, 24] * cycle [6, 27] * cycle [7, 26] * cycle [8, 21] * cycle [9, 20] * cycle [10, 23] * cycle [11, 22] * cycle [16, 30] * cycle [17, 31] * cycle [18, 28] * cycle [19, 29],
   cycle [0, 14, 2, 12] * cycle [1, 15, 3, 13] * cycle [4, 26] * cycle [5, 27] * cycle [6, 24] * cycle [7, 25] * cycle [8, 23, 10, 21] * cycle [9, 22, 11, 20] * cycle [16, 29] * cycle [17, 28] * cycle [18, 31] * cycle [19, 30]]


-- TransitiveGroup 32 875546
private def gens875546 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 8, 26, 17] * cycle [1, 9, 27, 16] * cycle [2, 11, 24, 18] * cycle [3, 10, 25, 19] * cycle [4, 21, 13, 31] * cycle [5, 20, 12, 30] * cycle [6, 22, 15, 28] * cycle [7, 23, 14, 29],
   cycle [0, 6, 2, 4] * cycle [1, 7, 3, 5] * cycle [8, 23, 11, 20] * cycle [9, 22, 10, 21] * cycle [12, 26, 14, 24] * cycle [13, 27, 15, 25] * cycle [16, 29, 19, 30] * cycle [17, 28, 18, 31],
   cycle [0, 13] * cycle [1, 12] * cycle [2, 14] * cycle [3, 15] * cycle [4, 27] * cycle [5, 26] * cycle [6, 24] * cycle [7, 25] * cycle [8, 23, 9, 22] * cycle [10, 20, 11, 21] * cycle [16, 29, 17, 28] * cycle [18, 30, 19, 31],
   cycle [0, 31, 2, 28] * cycle [1, 30, 3, 29] * cycle [4, 17, 7, 19] * cycle [5, 16, 6, 18] * cycle [8, 15, 10, 12] * cycle [9, 14, 11, 13] * cycle [20, 24, 23, 26] * cycle [21, 25, 22, 27],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 25] * cycle [3, 24] * cycle [4, 6, 5, 7] * cycle [8, 16] * cycle [9, 17] * cycle [10, 19] * cycle [11, 18] * cycle [12, 14, 13, 15] * cycle [20, 22, 21, 23] * cycle [28, 31, 29, 30],
   cycle [0, 21, 26, 30] * cycle [1, 20, 27, 31] * cycle [2, 22, 24, 29] * cycle [3, 23, 25, 28] * cycle [4, 10, 13, 18] * cycle [5, 11, 12, 19] * cycle [6, 9, 15, 17] * cycle [7, 8, 14, 16],
   cycle [0, 20, 25, 29] * cycle [1, 21, 24, 28] * cycle [2, 23, 27, 30] * cycle [3, 22, 26, 31] * cycle [4, 10, 15, 17] * cycle [5, 11, 14, 16] * cycle [6, 9, 13, 18] * cycle [7, 8, 12, 19],
   cycle [0, 19, 2, 16] * cycle [1, 18, 3, 17] * cycle [4, 20, 6, 23] * cycle [5, 21, 7, 22] * cycle [8, 26, 11, 24] * cycle [9, 27, 10, 25] * cycle [12, 30, 14, 29] * cycle [13, 31, 15, 28],
   cycle [0, 18, 3, 17] * cycle [1, 19, 2, 16] * cycle [4, 28, 6, 30] * cycle [5, 29, 7, 31] * cycle [8, 26, 11, 25] * cycle [9, 27, 10, 24] * cycle [12, 23, 14, 21] * cycle [13, 22, 15, 20]]


-- TransitiveGroup 32 875550
private def gens875550 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 20, 3, 23] * cycle [1, 21, 2, 22] * cycle [4, 16, 6, 18] * cycle [5, 17, 7, 19] * cycle [8, 14, 10, 12] * cycle [9, 15, 11, 13] * cycle [24, 29, 27, 30] * cycle [25, 28, 26, 31],
   cycle [0, 19, 27, 10, 1, 18, 26, 11] * cycle [2, 16, 25, 9, 3, 17, 24, 8] * cycle [4, 22, 13, 28, 5, 23, 12, 29] * cycle [6, 21, 15, 31, 7, 20, 14, 30],
   cycle [0, 17, 26, 9, 1, 16, 27, 8] * cycle [2, 18, 24, 10, 3, 19, 25, 11] * cycle [4, 23, 13, 29, 5, 22, 12, 28] * cycle [6, 20, 15, 30, 7, 21, 14, 31],
   cycle [0, 7, 25, 12, 1, 6, 24, 13] * cycle [2, 4, 27, 15, 3, 5, 26, 14] * cycle [8, 30, 19, 22, 9, 31, 18, 23] * cycle [10, 29, 17, 21, 11, 28, 16, 20],
   cycle [0, 30, 26, 21, 1, 31, 27, 20] * cycle [2, 28, 24, 23, 3, 29, 25, 22] * cycle [4, 17, 12, 8, 5, 16, 13, 9] * cycle [6, 19, 14, 10, 7, 18, 15, 11],
   cycle [0, 10, 24, 17, 1, 11, 25, 16] * cycle [2, 9, 26, 18, 3, 8, 27, 19] * cycle [4, 28, 15, 21, 5, 29, 14, 20] * cycle [6, 31, 13, 22, 7, 30, 12, 23],
   cycle [0, 21, 2, 22] * cycle [1, 20, 3, 23] * cycle [4, 10, 7, 8] * cycle [5, 11, 6, 9] * cycle [12, 18, 15, 16] * cycle [13, 19, 14, 17] * cycle [24, 28, 26, 31] * cycle [25, 29, 27, 30],
   cycle [0, 27] * cycle [1, 26] * cycle [2, 25] * cycle [3, 24] * cycle [4, 13] * cycle [5, 12] * cycle [6, 15] * cycle [7, 14] * cycle [8, 10] * cycle [9, 11] * cycle [16, 19] * cycle [17, 18] * cycle [20, 23] * cycle [21, 22] * cycle [28, 30] * cycle [29, 31],
   cycle [0, 4, 27, 13, 1, 5, 26, 12] * cycle [2, 7, 25, 14, 3, 6, 24, 15] * cycle [8, 29, 17, 23, 9, 28, 16, 22] * cycle [10, 30, 19, 20, 11, 31, 18, 21]]


-- TransitiveGroup 32 955206
private def gens955206 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 16] * cycle [1, 17] * cycle [2, 19] * cycle [3, 18] * cycle [4, 21, 5, 20] * cycle [6, 22, 7, 23] * cycle [8, 30, 9, 31] * cycle [10, 29, 11, 28] * cycle [12, 26] * cycle [13, 27] * cycle [14, 25] * cycle [15, 24],
   cycle [0, 28, 2, 30, 1, 29, 3, 31] * cycle [4, 24, 7, 26, 5, 25, 6, 27] * cycle [8, 18, 11, 17, 9, 19, 10, 16] * cycle [12, 22, 15, 20, 13, 23, 14, 21],
   cycle [4, 7, 5, 6] * cycle [8, 9] * cycle [10, 11] * cycle [12, 14, 13, 15] * cycle [16, 18, 17, 19] * cycle [24, 25] * cycle [26, 27] * cycle [28, 31, 29, 30],
   cycle [0, 29, 2, 31, 1, 28, 3, 30] * cycle [4, 26, 7, 25, 5, 27, 6, 24] * cycle [8, 19, 10, 17, 9, 18, 11, 16] * cycle [12, 20, 14, 22, 13, 21, 15, 23],
   cycle [0, 17, 3, 19, 1, 16, 2, 18] * cycle [4, 23, 7, 20, 5, 22, 6, 21] * cycle [8, 30, 10, 29, 9, 31, 11, 28] * cycle [12, 25, 15, 26, 13, 24, 14, 27],
   cycle [0, 29, 1, 28] * cycle [2, 31, 3, 30] * cycle [4, 24] * cycle [5, 25] * cycle [6, 27] * cycle [7, 26] * cycle [8, 16, 9, 17] * cycle [10, 19, 11, 18] * cycle [12, 20] * cycle [13, 21] * cycle [14, 22] * cycle [15, 23],
   cycle [0, 12, 3, 15, 1, 13, 2, 14] * cycle [4, 10, 7, 9, 5, 11, 6, 8] * cycle [16, 26, 18, 24, 17, 27, 19, 25] * cycle [20, 28, 22, 30, 21, 29, 23, 31],
   cycle [0, 23, 2, 20, 1, 22, 3, 21] * cycle [4, 18, 6, 17, 5, 19, 7, 16] * cycle [8, 24, 11, 27, 9, 25, 10, 26] * cycle [12, 28, 14, 30, 13, 29, 15, 31],
   cycle [0, 7, 1, 6] * cycle [2, 5, 3, 4] * cycle [8, 13, 9, 12] * cycle [10, 15, 11, 14] * cycle [16, 21, 17, 20] * cycle [18, 22, 19, 23] * cycle [24, 31, 25, 30] * cycle [26, 28, 27, 29]]


-- TransitiveGroup 32 955207
private def gens955207 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 3, 1, 2] * cycle [4, 5] * cycle [10, 11] * cycle [12, 15, 13, 14] * cycle [16, 19, 17, 18] * cycle [22, 23] * cycle [24, 27, 25, 26] * cycle [28, 29],
   cycle [0, 6, 3, 5] * cycle [1, 7, 2, 4] * cycle [8, 13, 10, 15] * cycle [9, 12, 11, 14] * cycle [16, 20, 19, 23] * cycle [17, 21, 18, 22] * cycle [24, 28, 26, 30] * cycle [25, 29, 27, 31],
   cycle [0, 11, 1, 10] * cycle [2, 8, 3, 9] * cycle [4, 14, 5, 15] * cycle [6, 13, 7, 12] * cycle [16, 31, 17, 30] * cycle [18, 28, 19, 29] * cycle [20, 27, 21, 26] * cycle [22, 24, 23, 25],
   cycle [0, 24, 1, 25] * cycle [2, 27, 3, 26] * cycle [4, 29] * cycle [5, 28] * cycle [6, 30] * cycle [7, 31] * cycle [8, 23, 9, 22] * cycle [10, 20, 11, 21] * cycle [12, 18] * cycle [13, 19] * cycle [14, 17] * cycle [15, 16],
   cycle [0, 31] * cycle [1, 30] * cycle [2, 28] * cycle [3, 29] * cycle [4, 24, 5, 25] * cycle [6, 27, 7, 26] * cycle [8, 18, 9, 19] * cycle [10, 17, 11, 16] * cycle [12, 21] * cycle [13, 20] * cycle [14, 22] * cycle [15, 23],
   cycle [0, 7, 2, 4] * cycle [1, 6, 3, 5] * cycle [8, 15, 11, 13] * cycle [9, 14, 10, 12] * cycle [16, 20, 19, 22] * cycle [17, 21, 18, 23] * cycle [24, 30, 27, 28] * cycle [25, 31, 26, 29],
   cycle [0, 21, 3, 22] * cycle [1, 20, 2, 23] * cycle [4, 18, 6, 16] * cycle [5, 19, 7, 17] * cycle [8, 27, 10, 25] * cycle [9, 26, 11, 24] * cycle [12, 29, 15, 30] * cycle [13, 28, 14, 31],
   cycle [0, 13, 1, 12] * cycle [2, 15, 3, 14] * cycle [4, 9] * cycle [5, 8] * cycle [6, 11] * cycle [7, 10] * cycle [16, 26, 17, 27] * cycle [18, 24, 19, 25] * cycle [20, 30] * cycle [21, 31] * cycle [22, 28] * cycle [23, 29],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 7] * cycle [5, 6] * cycle [8, 11] * cycle [9, 10] * cycle [12, 15] * cycle [13, 14] * cycle [16, 17] * cycle [18, 19]]


-- TransitiveGroup 32 955209
private def gens955209 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 25] * cycle [1, 24] * cycle [2, 26] * cycle [3, 27] * cycle [4, 30] * cycle [5, 31] * cycle [6, 29] * cycle [7, 28] * cycle [8, 22, 9, 23] * cycle [10, 20, 11, 21] * cycle [12, 16, 13, 17] * cycle [14, 18, 15, 19],
   cycle [0, 12, 1, 13] * cycle [2, 15, 3, 14] * cycle [4, 9, 5, 8] * cycle [6, 11, 7, 10] * cycle [16, 25, 17, 24] * cycle [18, 27, 19, 26] * cycle [20, 28, 21, 29] * cycle [22, 31, 23, 30],
   cycle [0, 7, 2, 4, 1, 6, 3, 5] * cycle [8, 12, 11, 14, 9, 13, 10, 15] * cycle [16, 22, 18, 21, 17, 23, 19, 20] * cycle [24, 31, 27, 28, 25, 30, 26, 29],
   cycle [0, 24, 1, 25] * cycle [2, 26, 3, 27] * cycle [4, 28, 5, 29] * cycle [6, 31, 7, 30] * cycle [8, 21, 9, 20] * cycle [10, 23, 11, 22] * cycle [12, 16, 13, 17] * cycle [14, 19, 15, 18],
   cycle [0, 5, 2, 7, 1, 4, 3, 6] * cycle [8, 13, 10, 14, 9, 12, 11, 15] * cycle [16, 23, 18, 20, 17, 22, 19, 21] * cycle [24, 29, 26, 30, 25, 28, 27, 31],
   cycle [0, 27, 2, 24, 1, 26, 3, 25] * cycle [4, 31, 7, 28, 5, 30, 6, 29] * cycle [8, 21, 11, 22, 9, 20, 10, 23] * cycle [12, 17, 15, 19, 13, 16, 14, 18],
   cycle [0, 30] * cycle [1, 31] * cycle [2, 28] * cycle [3, 29] * cycle [4, 24, 5, 25] * cycle [6, 26, 7, 27] * cycle [8, 16, 9, 17] * cycle [10, 18, 11, 19] * cycle [12, 23] * cycle [13, 22] * cycle [14, 21] * cycle [15, 20],
   cycle [0, 30, 2, 29, 1, 31, 3, 28] * cycle [4, 26, 7, 25, 5, 27, 6, 24] * cycle [8, 17, 10, 18, 9, 16, 11, 19] * cycle [12, 20, 14, 22, 13, 21, 15, 23],
   cycle [0, 3] * cycle [1, 2] * cycle [6, 7] * cycle [8, 9] * cycle [12, 15] * cycle [13, 14] * cycle [16, 18] * cycle [17, 19] * cycle [20, 21] * cycle [24, 27] * cycle [25, 26] * cycle [30, 31]]


-- TransitiveGroup 32 968305
private def gens968305 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 6, 9, 29] * cycle [1, 7, 8, 28] * cycle [2, 31, 11, 4] * cycle [3, 30, 10, 5] * cycle [12, 26, 21, 17] * cycle [13, 27, 20, 16] * cycle [14, 19, 23, 24] * cycle [15, 18, 22, 25],
   cycle [0, 3, 9, 10] * cycle [1, 2, 8, 11] * cycle [4, 28, 30, 6] * cycle [5, 29, 31, 7] * cycle [12, 14, 20, 22] * cycle [13, 15, 21, 23] * cycle [16, 19, 27, 24] * cycle [17, 18, 26, 25],
   cycle [0, 8, 1, 9] * cycle [6, 28, 7, 29] * cycle [10, 11] * cycle [12, 13] * cycle [14, 23, 15, 22] * cycle [18, 24, 19, 25] * cycle [26, 27] * cycle [30, 31],
   cycle [0, 7, 1, 6] * cycle [2, 4] * cycle [3, 5] * cycle [8, 28, 9, 29] * cycle [10, 31] * cycle [11, 30] * cycle [12, 26, 13, 27] * cycle [14, 24] * cycle [15, 25] * cycle [16, 20, 17, 21] * cycle [18, 23] * cycle [19, 22],
   cycle [0, 11] * cycle [1, 10] * cycle [2, 9] * cycle [3, 8] * cycle [4, 29] * cycle [5, 28] * cycle [6, 31] * cycle [7, 30] * cycle [12, 14] * cycle [13, 15] * cycle [16, 18] * cycle [17, 19] * cycle [20, 22] * cycle [21, 23] * cycle [24, 26] * cycle [25, 27],
   cycle [0, 31] * cycle [1, 30] * cycle [2, 29] * cycle [3, 28] * cycle [4, 8] * cycle [5, 9] * cycle [6, 10] * cycle [7, 11] * cycle [12, 24] * cycle [13, 25] * cycle [14, 26] * cycle [15, 27] * cycle [16, 23] * cycle [17, 22] * cycle [18, 21] * cycle [19, 20],
   cycle [0, 2, 8, 11] * cycle [1, 3, 9, 10] * cycle [4, 7, 31, 29] * cycle [5, 6, 30, 28] * cycle [12, 15, 21, 23] * cycle [13, 14, 20, 22] * cycle [16, 25, 27, 19] * cycle [17, 24, 26, 18],
   cycle [0, 20, 8, 12] * cycle [1, 21, 9, 13] * cycle [2, 22, 10, 14] * cycle [3, 23, 11, 15] * cycle [4, 24, 30, 18] * cycle [5, 25, 31, 19] * cycle [6, 26, 28, 16] * cycle [7, 27, 29, 17],
   cycle [0, 3] * cycle [1, 2] * cycle [4, 7] * cycle [5, 6] * cycle [8, 10] * cycle [9, 11] * cycle [12, 23, 13, 22] * cycle [14, 21, 15, 20] * cycle [16, 24, 17, 25] * cycle [18, 26, 19, 27] * cycle [28, 30] * cycle [29, 31]]


-- TransitiveGroup 32 968307
private def gens968307 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 21, 8, 12, 1, 20, 9, 13] * cycle [2, 22, 11, 14, 3, 23, 10, 15] * cycle [4, 25, 31, 19, 5, 24, 30, 18] * cycle [6, 26, 29, 16, 7, 27, 28, 17],
   cycle [0, 31, 1, 30] * cycle [2, 28] * cycle [3, 29] * cycle [4, 9, 5, 8] * cycle [6, 10] * cycle [7, 11] * cycle [12, 19, 13, 18] * cycle [14, 16] * cycle [15, 17] * cycle [20, 25, 21, 24] * cycle [22, 27] * cycle [23, 26],
   cycle [0, 5, 8, 30, 1, 4, 9, 31] * cycle [2, 6, 10, 28, 3, 7, 11, 29] * cycle [12, 18, 20, 25, 13, 19, 21, 24] * cycle [14, 17, 22, 27, 15, 16, 23, 26],
   cycle [0, 16] * cycle [1, 17] * cycle [2, 18] * cycle [3, 19] * cycle [4, 15] * cycle [5, 14] * cycle [6, 13] * cycle [7, 12] * cycle [8, 27] * cycle [9, 26] * cycle [10, 24] * cycle [11, 25] * cycle [20, 28] * cycle [21, 29] * cycle [22, 31] * cycle [23, 30],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 30, 5, 31] * cycle [6, 28, 7, 29] * cycle [8, 9] * cycle [10, 11] * cycle [12, 13] * cycle [16, 27, 17, 26] * cycle [18, 24, 19, 25] * cycle [20, 21],
   cycle [0, 5, 8, 30, 1, 4, 9, 31] * cycle [2, 28, 11, 6, 3, 29, 10, 7] * cycle [12, 19, 21, 25, 13, 18, 20, 24] * cycle [14, 26, 22, 17, 15, 27, 23, 16],
   cycle [0, 11, 9, 2, 1, 10, 8, 3] * cycle [4, 29, 31, 7, 5, 28, 30, 6] * cycle [12, 15, 20, 22, 13, 14, 21, 23] * cycle [16, 24, 26, 19, 17, 25, 27, 18],
   cycle [0, 25, 9, 19, 1, 24, 8, 18] * cycle [2, 26, 11, 17, 3, 27, 10, 16] * cycle [4, 20, 31, 12, 5, 21, 30, 13] * cycle [6, 22, 28, 14, 7, 23, 29, 15],
   cycle [0, 14, 8, 23, 1, 15, 9, 22] * cycle [2, 13, 11, 21, 3, 12, 10, 20] * cycle [4, 16, 30, 26, 5, 17, 31, 27] * cycle [6, 18, 28, 24, 7, 19, 29, 25]]


-- TransitiveGroup 32 968309
private def gens968309 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 4, 8, 31] * cycle [1, 5, 9, 30] * cycle [2, 7, 11, 29] * cycle [3, 6, 10, 28] * cycle [12, 19, 20, 24] * cycle [13, 18, 21, 25] * cycle [14, 16, 23, 26] * cycle [15, 17, 22, 27],
   cycle [0, 19, 9, 24] * cycle [1, 18, 8, 25] * cycle [2, 16, 10, 26] * cycle [3, 17, 11, 27] * cycle [4, 20, 31, 13] * cycle [5, 21, 30, 12] * cycle [6, 22, 28, 14] * cycle [7, 23, 29, 15],
   cycle [0, 28, 8, 7] * cycle [1, 29, 9, 6] * cycle [2, 5, 10, 30] * cycle [3, 4, 11, 31] * cycle [12, 27, 20, 16] * cycle [13, 26, 21, 17] * cycle [14, 19, 22, 24] * cycle [15, 18, 23, 25],
   cycle [0, 4, 8, 31] * cycle [1, 5, 9, 30] * cycle [2, 7, 10, 28] * cycle [3, 6, 11, 29] * cycle [12, 19, 21, 25] * cycle [13, 18, 20, 24] * cycle [14, 17, 23, 27] * cycle [15, 16, 22, 26],
   cycle [0, 16] * cycle [1, 17] * cycle [2, 25] * cycle [3, 24] * cycle [4, 15] * cycle [5, 14] * cycle [6, 21] * cycle [7, 20] * cycle [8, 26] * cycle [9, 27] * cycle [10, 19] * cycle [11, 18] * cycle [12, 29] * cycle [13, 28] * cycle [22, 31] * cycle [23, 30],
   cycle [0, 1] * cycle [6, 7] * cycle [8, 9] * cycle [12, 13] * cycle [18, 19] * cycle [20, 21] * cycle [24, 25] * cycle [28, 29],
   cycle [0, 14, 9, 22] * cycle [1, 15, 8, 23] * cycle [2, 12, 10, 21] * cycle [3, 13, 11, 20] * cycle [4, 26, 30, 17] * cycle [5, 27, 31, 16] * cycle [6, 25, 29, 19] * cycle [7, 24, 28, 18],
   cycle [0, 21, 1, 20] * cycle [2, 23, 3, 22] * cycle [4, 19, 5, 18] * cycle [6, 17, 7, 16] * cycle [8, 13, 9, 12] * cycle [10, 15, 11, 14] * cycle [24, 30, 25, 31] * cycle [26, 28, 27, 29],
   cycle [0, 20] * cycle [1, 21] * cycle [2, 23, 3, 22] * cycle [4, 24] * cycle [5, 25] * cycle [6, 26, 7, 27] * cycle [8, 12] * cycle [9, 13] * cycle [10, 15, 11, 14] * cycle [16, 29, 17, 28] * cycle [18, 30] * cycle [19, 31]]


-- TransitiveGroup 32 968311
private def gens968311 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 10, 9, 2, 1, 11, 8, 3] * cycle [4, 7, 30, 28, 5, 6, 31, 29] * cycle [12, 14, 20, 22, 13, 15, 21, 23] * cycle [16, 18, 26, 25, 17, 19, 27, 24],
   cycle [0, 6, 8, 28, 1, 7, 9, 29] * cycle [2, 30, 11, 5, 3, 31, 10, 4] * cycle [12, 27, 20, 16, 13, 26, 21, 17] * cycle [14, 18, 23, 24, 15, 19, 22, 25],
   cycle [0, 19, 8, 25, 1, 18, 9, 24] * cycle [2, 26, 10, 16, 3, 27, 11, 17] * cycle [4, 21, 30, 12, 5, 20, 31, 13] * cycle [6, 14, 29, 22, 7, 15, 28, 23],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 12] * cycle [3, 13] * cycle [4, 16, 5, 17] * cycle [6, 24, 7, 25] * cycle [8, 14] * cycle [9, 15] * cycle [10, 21] * cycle [11, 20] * cycle [18, 28, 19, 29] * cycle [26, 31, 27, 30],
   cycle [0, 27, 8, 17, 1, 26, 9, 16] * cycle [2, 25, 11, 19, 3, 24, 10, 18] * cycle [4, 23, 30, 14, 5, 22, 31, 15] * cycle [6, 20, 28, 12, 7, 21, 29, 13],
   cycle [0, 11, 9, 2, 1, 10, 8, 3] * cycle [4, 7, 31, 28, 5, 6, 30, 29] * cycle [12, 22, 21, 15, 13, 23, 20, 14] * cycle [16, 25, 27, 19, 17, 24, 26, 18],
   cycle [0, 25] * cycle [1, 24] * cycle [2, 26, 3, 27] * cycle [4, 12, 5, 13] * cycle [6, 14] * cycle [7, 15] * cycle [8, 19] * cycle [9, 18] * cycle [10, 17, 11, 16] * cycle [20, 30, 21, 31] * cycle [22, 28] * cycle [23, 29],
   cycle [0, 17, 9, 26, 1, 16, 8, 27] * cycle [2, 19, 10, 24, 3, 18, 11, 25] * cycle [4, 14, 30, 23, 5, 15, 31, 22] * cycle [6, 12, 28, 20, 7, 13, 29, 21],
   cycle [0, 18, 9, 24, 1, 19, 8, 25] * cycle [2, 26, 10, 17, 3, 27, 11, 16] * cycle [4, 12, 30, 21, 5, 13, 31, 20] * cycle [6, 23, 28, 14, 7, 22, 29, 15]]


-- TransitiveGroup 32 968313
private def gens968313 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 23, 9, 14, 1, 22, 8, 15] * cycle [2, 12, 10, 21, 3, 13, 11, 20] * cycle [4, 16, 31, 27, 5, 17, 30, 26] * cycle [6, 25, 29, 19, 7, 24, 28, 18],
   cycle [0, 23, 1, 22] * cycle [2, 12, 3, 13] * cycle [4, 27] * cycle [5, 26] * cycle [6, 19] * cycle [7, 18] * cycle [8, 14, 9, 15] * cycle [10, 20, 11, 21] * cycle [16, 31] * cycle [17, 30] * cycle [24, 28] * cycle [25, 29],
   cycle [0, 25] * cycle [1, 24] * cycle [2, 16, 3, 17] * cycle [4, 21, 5, 20] * cycle [6, 14] * cycle [7, 15] * cycle [8, 19] * cycle [9, 18] * cycle [10, 26, 11, 27] * cycle [12, 30, 13, 31] * cycle [22, 28] * cycle [23, 29],
   cycle [0, 29, 1, 28] * cycle [2, 30] * cycle [3, 31] * cycle [4, 11] * cycle [5, 10] * cycle [6, 8, 7, 9] * cycle [12, 27, 13, 26] * cycle [14, 25] * cycle [15, 24] * cycle [16, 20, 17, 21] * cycle [18, 22] * cycle [19, 23],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 29, 5, 28] * cycle [6, 31, 7, 30] * cycle [8, 11] * cycle [9, 10] * cycle [12, 14, 13, 15] * cycle [16, 24] * cycle [17, 25] * cycle [18, 27] * cycle [19, 26] * cycle [20, 23, 21, 22],
   cycle [0, 2, 9, 10, 1, 3, 8, 11] * cycle [4, 6, 31, 29, 5, 7, 30, 28] * cycle [12, 23, 20, 15, 13, 22, 21, 14] * cycle [16, 18, 26, 24, 17, 19, 27, 25],
   cycle [0, 25, 9, 18, 1, 24, 8, 19] * cycle [2, 16, 10, 26, 3, 17, 11, 27] * cycle [4, 12, 30, 21, 5, 13, 31, 20] * cycle [6, 23, 28, 14, 7, 22, 29, 15],
   cycle [0, 24] * cycle [1, 25] * cycle [2, 16, 3, 17] * cycle [4, 13] * cycle [5, 12] * cycle [6, 23, 7, 22] * cycle [8, 19] * cycle [9, 18] * cycle [10, 27, 11, 26] * cycle [14, 28, 15, 29] * cycle [20, 31] * cycle [21, 30],
   cycle [0, 15, 9, 22, 1, 14, 8, 23] * cycle [2, 13, 11, 20, 3, 12, 10, 21] * cycle [4, 26, 31, 17, 5, 27, 30, 16] * cycle [6, 25, 28, 19, 7, 24, 29, 18]]


-- TransitiveGroup 32 968315
private def gens968315 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 10] * cycle [1, 11] * cycle [2, 8] * cycle [3, 9] * cycle [4, 7] * cycle [5, 6] * cycle [12, 22] * cycle [13, 23] * cycle [14, 20] * cycle [15, 21] * cycle [16, 18] * cycle [17, 19] * cycle [24, 26] * cycle [25, 27] * cycle [28, 31] * cycle [29, 30],
   cycle [2, 10, 3, 11] * cycle [4, 5] * cycle [6, 28, 7, 29] * cycle [8, 9] * cycle [12, 20, 13, 21] * cycle [18, 25, 19, 24] * cycle [22, 23] * cycle [26, 27],
   cycle [0, 20, 1, 21] * cycle [2, 22, 3, 23] * cycle [4, 24] * cycle [5, 25] * cycle [6, 27] * cycle [7, 26] * cycle [8, 13, 9, 12] * cycle [10, 15, 11, 14] * cycle [16, 28] * cycle [17, 29] * cycle [18, 31] * cycle [19, 30],
   cycle [2, 11, 3, 10] * cycle [4, 5] * cycle [6, 28, 7, 29] * cycle [8, 9] * cycle [12, 13] * cycle [14, 22, 15, 23] * cycle [16, 27, 17, 26] * cycle [24, 25],
   cycle [0, 11, 1, 10] * cycle [2, 8, 3, 9] * cycle [4, 29, 5, 28] * cycle [6, 30, 7, 31] * cycle [12, 22, 13, 23] * cycle [14, 21, 15, 20] * cycle [16, 25, 17, 24] * cycle [18, 26, 19, 27],
   cycle [0, 9] * cycle [1, 8] * cycle [4, 30] * cycle [5, 31] * cycle [12, 13] * cycle [14, 22] * cycle [15, 23] * cycle [16, 26] * cycle [17, 27] * cycle [20, 21],
   cycle [0, 28, 8, 7] * cycle [1, 29, 9, 6] * cycle [2, 4, 10, 31] * cycle [3, 5, 11, 30] * cycle [12, 17, 21, 27] * cycle [13, 16, 20, 26] * cycle [14, 24, 23, 18] * cycle [15, 25, 22, 19],
   cycle [0, 29, 1, 28] * cycle [2, 31] * cycle [3, 30] * cycle [4, 11] * cycle [5, 10] * cycle [6, 8, 7, 9] * cycle [12, 17] * cycle [13, 16] * cycle [14, 18, 15, 19] * cycle [20, 27] * cycle [21, 26] * cycle [22, 24, 23, 25],
   cycle [0, 28, 9, 7] * cycle [1, 29, 8, 6] * cycle [2, 30, 10, 4] * cycle [3, 31, 11, 5] * cycle [12, 27, 21, 16] * cycle [13, 26, 20, 17] * cycle [14, 25, 22, 19] * cycle [15, 24, 23, 18]]


-- TransitiveGroup 32 1067594
private def gens1067594 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 25, 1, 24] * cycle [2, 26, 3, 27] * cycle [4, 15, 5, 14] * cycle [6, 12, 7, 13] * cycle [8, 31, 9, 30] * cycle [10, 28, 11, 29] * cycle [16, 21, 17, 20] * cycle [18, 22, 19, 23],
   cycle [0, 28, 26, 22] * cycle [1, 29, 27, 23] * cycle [2, 19, 24, 11] * cycle [3, 18, 25, 10] * cycle [4, 8, 13, 17] * cycle [5, 9, 12, 16] * cycle [6, 20, 15, 31] * cycle [7, 21, 14, 30],
   cycle [0, 23] * cycle [1, 22] * cycle [2, 19, 3, 18] * cycle [4, 16] * cycle [5, 17] * cycle [6, 20, 7, 21] * cycle [8, 13] * cycle [9, 12] * cycle [10, 25, 11, 24] * cycle [14, 31, 15, 30] * cycle [26, 28] * cycle [27, 29],
   cycle [0, 1] * cycle [6, 7] * cycle [14, 15] * cycle [26, 27],
   cycle [0, 10, 26, 18] * cycle [1, 11, 27, 19] * cycle [2, 29, 24, 23] * cycle [3, 28, 25, 22] * cycle [4, 30, 13, 21] * cycle [5, 31, 12, 20] * cycle [6, 9, 15, 16] * cycle [7, 8, 14, 17],
   cycle [0, 3, 26, 25] * cycle [1, 2, 27, 24] * cycle [4, 7, 12, 15] * cycle [5, 6, 13, 14] * cycle [8, 31, 16, 21] * cycle [9, 30, 17, 20] * cycle [10, 22, 18, 28] * cycle [11, 23, 19, 29],
   cycle [0, 5, 26, 13] * cycle [1, 4, 27, 12] * cycle [2, 6, 24, 14] * cycle [3, 7, 25, 15] * cycle [8, 23, 17, 28] * cycle [9, 22, 16, 29] * cycle [10, 31, 19, 20] * cycle [11, 30, 18, 21],
   cycle [0, 9, 1, 8] * cycle [2, 20] * cycle [3, 21] * cycle [4, 28] * cycle [5, 29] * cycle [6, 19, 7, 18] * cycle [10, 14, 11, 15] * cycle [12, 22] * cycle [13, 23] * cycle [16, 26, 17, 27] * cycle [24, 30] * cycle [25, 31],
   cycle [0, 6, 1, 7] * cycle [2, 13] * cycle [3, 12] * cycle [4, 24] * cycle [5, 25] * cycle [8, 18, 9, 19] * cycle [10, 16, 11, 17] * cycle [14, 26, 15, 27] * cycle [20, 23] * cycle [21, 22] * cycle [28, 30] * cycle [29, 31]]


-- TransitiveGroup 32 1067597
private def gens1067597 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 21, 1, 20] * cycle [2, 8] * cycle [3, 9] * cycle [4, 18] * cycle [5, 19] * cycle [6, 28, 7, 29] * cycle [10, 12] * cycle [11, 13] * cycle [14, 22, 15, 23] * cycle [16, 25] * cycle [17, 24] * cycle [26, 30, 27, 31],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 24] * cycle [3, 25] * cycle [4, 12] * cycle [5, 13] * cycle [6, 14] * cycle [7, 15] * cycle [8, 16] * cycle [9, 17] * cycle [10, 18] * cycle [11, 19] * cycle [20, 30] * cycle [21, 31] * cycle [22, 28] * cycle [23, 29],
   cycle [0, 16, 27, 9, 1, 17, 26, 8] * cycle [2, 21, 25, 31, 3, 20, 24, 30] * cycle [4, 23, 13, 28, 5, 22, 12, 29] * cycle [6, 19, 14, 10, 7, 18, 15, 11],
   cycle [0, 6, 27, 15, 1, 7, 26, 14] * cycle [2, 4, 24, 13, 3, 5, 25, 12] * cycle [8, 11, 17, 19, 9, 10, 16, 18] * cycle [20, 22, 30, 28, 21, 23, 31, 29],
   cycle [0, 14, 26, 6, 1, 15, 27, 7] * cycle [2, 5, 25, 12, 3, 4, 24, 13] * cycle [8, 11, 16, 19, 9, 10, 17, 18] * cycle [20, 29, 31, 22, 21, 28, 30, 23],
   cycle [0, 23, 27, 28, 1, 22, 26, 29] * cycle [2, 18, 25, 11, 3, 19, 24, 10] * cycle [4, 8, 13, 16, 5, 9, 12, 17] * cycle [6, 30, 14, 21, 7, 31, 15, 20],
   cycle [0, 27, 1, 26] * cycle [2, 25, 3, 24] * cycle [4, 12, 5, 13] * cycle [6, 15, 7, 14] * cycle [8, 17, 9, 16] * cycle [10, 19, 11, 18] * cycle [20, 30, 21, 31] * cycle [22, 29, 23, 28],
   cycle [0, 7] * cycle [1, 6] * cycle [2, 13] * cycle [3, 12] * cycle [4, 25] * cycle [5, 24] * cycle [8, 19] * cycle [9, 18] * cycle [10, 17] * cycle [11, 16] * cycle [14, 27] * cycle [15, 26] * cycle [20, 23] * cycle [21, 22] * cycle [28, 31] * cycle [29, 30],
   cycle [0, 12, 26, 5, 1, 13, 27, 4] * cycle [2, 7, 24, 14, 3, 6, 25, 15] * cycle [8, 22, 16, 29, 9, 23, 17, 28] * cycle [10, 21, 18, 31, 11, 20, 19, 30]]


-- TransitiveGroup 32 1070784
private def gens1070784 : List (Equiv.Perm (Fin 32)) :=
  [cycle [2, 3] * cycle [8, 9] * cycle [10, 11] * cycle [12, 13] * cycle [14, 15] * cycle [22, 23] * cycle [26, 27] * cycle [30, 31],
   cycle [0, 4, 27, 13] * cycle [1, 5, 26, 12] * cycle [2, 6, 24, 14] * cycle [3, 7, 25, 15] * cycle [8, 23, 16, 29] * cycle [9, 22, 17, 28] * cycle [10, 31, 19, 20] * cycle [11, 30, 18, 21],
   cycle [0, 18, 1, 19] * cycle [2, 28, 3, 29] * cycle [4, 21, 5, 20] * cycle [6, 9, 7, 8] * cycle [10, 27, 11, 26] * cycle [12, 31, 13, 30] * cycle [14, 17, 15, 16] * cycle [22, 25, 23, 24],
   cycle [0, 9, 26, 17] * cycle [1, 8, 27, 16] * cycle [2, 30, 25, 21] * cycle [3, 31, 24, 20] * cycle [4, 29, 12, 23] * cycle [5, 28, 13, 22] * cycle [6, 10, 15, 19] * cycle [7, 11, 14, 18],
   cycle [0, 11, 1, 10] * cycle [2, 28, 3, 29] * cycle [4, 30, 5, 31] * cycle [6, 9, 7, 8] * cycle [12, 20, 13, 21] * cycle [14, 17, 15, 16] * cycle [18, 26, 19, 27] * cycle [22, 25, 23, 24],
   cycle [0, 19, 27, 10] * cycle [1, 18, 26, 11] * cycle [2, 23, 24, 29] * cycle [3, 22, 25, 28] * cycle [4, 31, 12, 21] * cycle [5, 30, 13, 20] * cycle [6, 8, 15, 17] * cycle [7, 9, 14, 16],
   cycle [0, 21, 26, 31] * cycle [1, 20, 27, 30] * cycle [2, 17, 25, 8] * cycle [3, 16, 24, 9] * cycle [4, 19, 12, 11] * cycle [5, 18, 13, 10] * cycle [6, 22, 15, 29] * cycle [7, 23, 14, 28],
   cycle [0, 31, 26, 20] * cycle [1, 30, 27, 21] * cycle [2, 8, 25, 16] * cycle [3, 9, 24, 17] * cycle [4, 19, 12, 10] * cycle [5, 18, 13, 11] * cycle [6, 23, 15, 29] * cycle [7, 22, 14, 28],
   cycle [0, 1] * cycle [2, 25, 3, 24] * cycle [6, 15, 7, 14] * cycle [8, 17, 9, 16] * cycle [12, 13] * cycle [18, 19] * cycle [20, 21] * cycle [22, 29, 23, 28]]


-- TransitiveGroup 32 1070785
private def gens1070785 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 4, 27, 12, 1, 5, 26, 13] * cycle [2, 14, 24, 6, 3, 15, 25, 7] * cycle [8, 28, 17, 23, 9, 29, 16, 22] * cycle [10, 31, 19, 20, 11, 30, 18, 21],
   cycle [0, 10, 26, 19, 1, 11, 27, 18] * cycle [2, 23, 25, 29, 3, 22, 24, 28] * cycle [4, 20, 12, 31, 5, 21, 13, 30] * cycle [6, 9, 15, 17, 7, 8, 14, 16],
   cycle [0, 9, 27, 17, 1, 8, 26, 16] * cycle [2, 31, 24, 21, 3, 30, 25, 20] * cycle [4, 29, 12, 23, 5, 28, 13, 22] * cycle [6, 10, 15, 18, 7, 11, 14, 19],
   cycle [0, 27] * cycle [1, 26] * cycle [2, 24] * cycle [3, 25] * cycle [8, 17] * cycle [9, 16] * cycle [10, 11] * cycle [12, 13] * cycle [14, 15] * cycle [20, 30] * cycle [21, 31] * cycle [22, 23],
   cycle [0, 17, 26, 8, 1, 16, 27, 9] * cycle [2, 20, 24, 30, 3, 21, 25, 31] * cycle [4, 22, 13, 29, 5, 23, 12, 28] * cycle [6, 19, 15, 11, 7, 18, 14, 10],
   cycle [0, 30, 27, 21, 1, 31, 26, 20] * cycle [2, 17, 25, 8, 3, 16, 24, 9] * cycle [4, 11, 13, 19, 5, 10, 12, 18] * cycle [6, 22, 15, 28, 7, 23, 14, 29],
   cycle [0, 16, 27, 9, 1, 17, 26, 8] * cycle [2, 20, 24, 31, 3, 21, 25, 30] * cycle [4, 28, 13, 23, 5, 29, 12, 22] * cycle [6, 11, 14, 18, 7, 10, 15, 19],
   cycle [0, 3, 1, 2] * cycle [4, 6] * cycle [5, 7] * cycle [8, 31] * cycle [9, 30] * cycle [10, 29, 11, 28] * cycle [12, 15] * cycle [13, 14] * cycle [16, 21] * cycle [17, 20] * cycle [18, 23, 19, 22] * cycle [24, 27, 25, 26],
   cycle [0, 3, 27, 25, 1, 2, 26, 24] * cycle [4, 14, 13, 7, 5, 15, 12, 6] * cycle [8, 21, 17, 31, 9, 20, 16, 30] * cycle [10, 23, 18, 28, 11, 22, 19, 29]]


-- TransitiveGroup 32 1118646
private def gens1118646 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 19, 1, 18] * cycle [2, 16, 3, 17] * cycle [4, 23] * cycle [5, 22] * cycle [6, 20] * cycle [7, 21] * cycle [8, 25] * cycle [9, 24] * cycle [10, 27] * cycle [11, 26] * cycle [12, 28, 13, 29] * cycle [14, 30, 15, 31],
   cycle [0, 28] * cycle [1, 29] * cycle [2, 31] * cycle [3, 30] * cycle [4, 10, 5, 11] * cycle [6, 9, 7, 8] * cycle [12, 19, 13, 18] * cycle [14, 16, 15, 17] * cycle [20, 25] * cycle [21, 24] * cycle [22, 26] * cycle [23, 27],
   cycle [0, 26, 1, 27] * cycle [2, 25] * cycle [3, 24] * cycle [4, 12] * cycle [5, 13] * cycle [6, 15, 7, 14] * cycle [8, 16] * cycle [9, 17] * cycle [10, 18, 11, 19] * cycle [20, 30, 21, 31] * cycle [22, 29] * cycle [23, 28],
   cycle [0, 4, 1, 5] * cycle [2, 6] * cycle [3, 7] * cycle [8, 30] * cycle [9, 31] * cycle [10, 28, 11, 29] * cycle [12, 27] * cycle [13, 26] * cycle [14, 24, 15, 25] * cycle [16, 21, 17, 20] * cycle [18, 23] * cycle [19, 22],
   cycle [0, 17, 1, 16] * cycle [2, 18, 3, 19] * cycle [4, 21, 5, 20] * cycle [6, 22, 7, 23] * cycle [8, 26, 9, 27] * cycle [10, 24, 11, 25] * cycle [12, 31, 13, 30] * cycle [14, 29, 15, 28],
   cycle [0, 17, 1, 16] * cycle [2, 18, 3, 19] * cycle [4, 21] * cycle [5, 20] * cycle [6, 23] * cycle [7, 22] * cycle [8, 26, 9, 27] * cycle [10, 25, 11, 24] * cycle [12, 31] * cycle [13, 30] * cycle [14, 29] * cycle [15, 28],
   cycle [0, 14] * cycle [1, 15] * cycle [2, 12] * cycle [3, 13] * cycle [4, 24, 5, 25] * cycle [6, 27, 7, 26] * cycle [8, 23, 9, 22] * cycle [10, 21, 11, 20] * cycle [16, 29] * cycle [17, 28] * cycle [18, 30] * cycle [19, 31],
   cycle [0, 9] * cycle [1, 8] * cycle [2, 11] * cycle [3, 10] * cycle [4, 30, 5, 31] * cycle [6, 28, 7, 29] * cycle [12, 21] * cycle [13, 20] * cycle [14, 23] * cycle [15, 22] * cycle [16, 27, 17, 26] * cycle [18, 25, 19, 24],
   cycle [0, 31, 1, 30] * cycle [2, 29] * cycle [3, 28] * cycle [4, 9, 5, 8] * cycle [6, 10] * cycle [7, 11] * cycle [12, 16] * cycle [13, 17] * cycle [14, 18, 15, 19] * cycle [20, 26] * cycle [21, 27] * cycle [22, 24, 23, 25]]


-- TransitiveGroup 32 1118724
private def gens1118724 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 20] * cycle [1, 21] * cycle [2, 23, 3, 22] * cycle [4, 18, 5, 19] * cycle [6, 16] * cycle [7, 17] * cycle [8, 14] * cycle [9, 15] * cycle [10, 13, 11, 12] * cycle [24, 28, 25, 29] * cycle [26, 31] * cycle [27, 30],
   cycle [0, 31] * cycle [1, 30] * cycle [2, 28] * cycle [3, 29] * cycle [4, 10] * cycle [5, 11] * cycle [6, 9] * cycle [7, 8] * cycle [12, 18] * cycle [13, 19] * cycle [14, 17] * cycle [15, 16] * cycle [20, 27] * cycle [21, 26] * cycle [22, 24] * cycle [23, 25],
   cycle [0, 3, 1, 2] * cycle [4, 7, 5, 6] * cycle [8, 10, 9, 11] * cycle [12, 14, 13, 15] * cycle [16, 18, 17, 19] * cycle [20, 22, 21, 23] * cycle [24, 26, 25, 27] * cycle [28, 30, 29, 31],
   cycle [0, 12] * cycle [1, 13] * cycle [2, 14] * cycle [3, 15] * cycle [4, 26, 5, 27] * cycle [6, 24, 7, 25] * cycle [8, 23] * cycle [9, 22] * cycle [10, 21] * cycle [11, 20] * cycle [16, 29, 17, 28] * cycle [18, 31, 19, 30],
   cycle [0, 7] * cycle [1, 6] * cycle [2, 5, 3, 4] * cycle [8, 30, 9, 31] * cycle [10, 28] * cycle [11, 29] * cycle [12, 24] * cycle [13, 25] * cycle [14, 27, 15, 26] * cycle [16, 21] * cycle [17, 20] * cycle [18, 23, 19, 22],
   cycle [0, 14, 1, 15] * cycle [2, 12] * cycle [3, 13] * cycle [4, 24, 5, 25] * cycle [6, 27] * cycle [7, 26] * cycle [8, 20] * cycle [9, 21] * cycle [10, 23, 11, 22] * cycle [16, 30, 17, 31] * cycle [18, 29] * cycle [19, 28],
   cycle [0, 18, 1, 19] * cycle [2, 17, 3, 16] * cycle [4, 21] * cycle [5, 20] * cycle [6, 23] * cycle [7, 22] * cycle [8, 24, 9, 25] * cycle [10, 27, 11, 26] * cycle [12, 30] * cycle [13, 31] * cycle [14, 28] * cycle [15, 29],
   cycle [0, 28, 1, 29] * cycle [2, 31, 3, 30] * cycle [4, 8, 5, 9] * cycle [6, 10, 7, 11] * cycle [12, 17] * cycle [13, 16] * cycle [14, 19] * cycle [15, 18] * cycle [20, 25] * cycle [21, 24] * cycle [22, 26] * cycle [23, 27],
   cycle [0, 10] * cycle [1, 11] * cycle [2, 9, 3, 8] * cycle [4, 31] * cycle [5, 30] * cycle [6, 29, 7, 28] * cycle [12, 21] * cycle [13, 20] * cycle [14, 23, 15, 22] * cycle [16, 24, 17, 25] * cycle [18, 26] * cycle [19, 27]]


-- TransitiveGroup 32 1118725
private def gens1118725 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 21] * cycle [1, 20] * cycle [2, 23] * cycle [3, 22] * cycle [4, 18, 5, 19] * cycle [6, 16, 7, 17] * cycle [8, 15, 9, 14] * cycle [10, 13, 11, 12] * cycle [24, 28] * cycle [25, 29] * cycle [26, 30] * cycle [27, 31],
   cycle [0, 3] * cycle [1, 2] * cycle [4, 7, 5, 6] * cycle [8, 11] * cycle [9, 10] * cycle [12, 14] * cycle [13, 15] * cycle [16, 19, 17, 18] * cycle [20, 23] * cycle [21, 22] * cycle [24, 27, 25, 26] * cycle [28, 31, 29, 30],
   cycle [0, 17] * cycle [1, 16] * cycle [2, 18] * cycle [3, 19] * cycle [4, 23] * cycle [5, 22] * cycle [6, 21] * cycle [7, 20] * cycle [8, 26, 9, 27] * cycle [10, 24, 11, 25] * cycle [12, 28, 13, 29] * cycle [14, 31, 15, 30],
   cycle [0, 29, 1, 28] * cycle [2, 31, 3, 30] * cycle [4, 9] * cycle [5, 8] * cycle [6, 11] * cycle [7, 10] * cycle [12, 17, 13, 16] * cycle [14, 18, 15, 19] * cycle [20, 25] * cycle [21, 24] * cycle [22, 26] * cycle [23, 27],
   cycle [0, 24] * cycle [1, 25] * cycle [2, 26, 3, 27] * cycle [4, 15, 5, 14] * cycle [6, 13] * cycle [7, 12] * cycle [8, 19] * cycle [9, 18] * cycle [10, 16, 11, 17] * cycle [20, 29, 21, 28] * cycle [22, 31] * cycle [23, 30],
   cycle [0, 3, 1, 2] * cycle [4, 6] * cycle [5, 7] * cycle [8, 10, 9, 11] * cycle [12, 15, 13, 14] * cycle [16, 19] * cycle [17, 18] * cycle [20, 23, 21, 22] * cycle [24, 26] * cycle [25, 27] * cycle [28, 31] * cycle [29, 30],
   cycle [0, 17] * cycle [1, 16] * cycle [2, 18, 3, 19] * cycle [4, 22] * cycle [5, 23] * cycle [6, 20, 7, 21] * cycle [8, 27] * cycle [9, 26] * cycle [10, 24, 11, 25] * cycle [12, 29] * cycle [13, 28] * cycle [14, 30, 15, 31],
   cycle [0, 30, 1, 31] * cycle [2, 29] * cycle [3, 28] * cycle [4, 10, 5, 11] * cycle [6, 9] * cycle [7, 8] * cycle [12, 19, 13, 18] * cycle [14, 16] * cycle [15, 17] * cycle [20, 27, 21, 26] * cycle [22, 25] * cycle [23, 24],
   cycle [0, 4, 1, 5] * cycle [2, 7, 3, 6] * cycle [8, 29, 9, 28] * cycle [10, 30, 11, 31] * cycle [12, 27, 13, 26] * cycle [14, 24, 15, 25] * cycle [16, 22, 17, 23] * cycle [18, 21, 19, 20]]


-- TransitiveGroup 32 1698755
private def gens1698755 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 30, 1, 31] * cycle [2, 24] * cycle [3, 25] * cycle [4, 10, 5, 11] * cycle [8, 17] * cycle [9, 16] * cycle [12, 18, 13, 19] * cycle [20, 27, 21, 26] * cycle [22, 23] * cycle [28, 29],
   cycle [0, 4, 31, 19] * cycle [1, 5, 30, 18] * cycle [2, 28, 9, 15] * cycle [3, 29, 8, 14] * cycle [6, 25, 23, 16] * cycle [7, 24, 22, 17] * cycle [10, 27, 13, 20] * cycle [11, 26, 12, 21],
   cycle [0, 27] * cycle [1, 26] * cycle [2, 8, 3, 9] * cycle [4, 19] * cycle [5, 18] * cycle [6, 15] * cycle [7, 14] * cycle [10, 13] * cycle [11, 12] * cycle [16, 25, 17, 24] * cycle [20, 31] * cycle [21, 30] * cycle [22, 28] * cycle [23, 29],
   cycle [0, 6, 20, 28] * cycle [1, 7, 21, 29] * cycle [2, 4, 17, 10] * cycle [3, 5, 16, 11] * cycle [8, 19, 25, 13] * cycle [9, 18, 24, 12] * cycle [14, 30, 22, 26] * cycle [15, 31, 23, 27],
   cycle [0, 3, 21, 17] * cycle [1, 2, 20, 16] * cycle [4, 14, 10, 22] * cycle [5, 15, 11, 23] * cycle [6, 18, 28, 12] * cycle [7, 19, 29, 13] * cycle [8, 27, 24, 30] * cycle [9, 26, 25, 31],
   cycle [0, 18, 26, 11] * cycle [1, 19, 27, 10] * cycle [2, 15, 24, 6] * cycle [3, 14, 25, 7] * cycle [4, 21, 13, 31] * cycle [5, 20, 12, 30] * cycle [8, 28, 16, 23] * cycle [9, 29, 17, 22],
   cycle [0, 11, 31, 13, 1, 10, 30, 12] * cycle [2, 14, 9, 29, 3, 15, 8, 28] * cycle [4, 27, 19, 20, 5, 26, 18, 21] * cycle [6, 16, 23, 24, 7, 17, 22, 25],
   cycle [0, 7, 21, 29] * cycle [1, 6, 20, 28] * cycle [2, 18, 16, 13] * cycle [3, 19, 17, 12] * cycle [4, 24, 11, 8] * cycle [5, 25, 10, 9] * cycle [14, 31, 22, 26] * cycle [15, 30, 23, 27],
   cycle [0, 17, 21, 3] * cycle [1, 16, 20, 2] * cycle [4, 23, 10, 14] * cycle [5, 22, 11, 15] * cycle [6, 12, 29, 18] * cycle [7, 13, 28, 19] * cycle [8, 30, 24, 27] * cycle [9, 31, 25, 26]]


-- TransitiveGroup 32 1698756
private def gens1698756 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 24, 30, 16, 1, 25, 31, 17] * cycle [2, 20, 8, 27, 3, 21, 9, 26] * cycle [4, 14, 18, 29, 5, 15, 19, 28] * cycle [6, 10, 23, 13, 7, 11, 22, 12],
   cycle [0, 20] * cycle [1, 21] * cycle [2, 17] * cycle [3, 16] * cycle [4, 11] * cycle [5, 10] * cycle [6, 28] * cycle [7, 29] * cycle [8, 25] * cycle [9, 24] * cycle [12, 19] * cycle [13, 18] * cycle [14, 22] * cycle [15, 23] * cycle [26, 30] * cycle [27, 31],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 9, 3, 8] * cycle [4, 5] * cycle [6, 28, 7, 29] * cycle [14, 22, 15, 23] * cycle [16, 25, 17, 24] * cycle [18, 19] * cycle [20, 30] * cycle [21, 31],
   cycle [0, 2, 27, 24, 1, 3, 26, 25] * cycle [4, 7, 12, 14, 5, 6, 13, 15] * cycle [8, 21, 17, 30, 9, 20, 16, 31] * cycle [10, 28, 18, 23, 11, 29, 19, 22],
   cycle [0, 6, 26, 14, 1, 7, 27, 15] * cycle [2, 19, 25, 10, 3, 18, 24, 11] * cycle [4, 17, 12, 8, 5, 16, 13, 9] * cycle [20, 28, 30, 22, 21, 29, 31, 23],
   cycle [0, 5, 27, 12, 1, 4, 26, 13] * cycle [2, 29, 25, 23, 3, 28, 24, 22] * cycle [6, 9, 14, 17, 7, 8, 15, 16] * cycle [10, 30, 19, 20, 11, 31, 18, 21],
   cycle [0, 27, 1, 26] * cycle [2, 17] * cycle [3, 16] * cycle [4, 5] * cycle [6, 22] * cycle [7, 23] * cycle [8, 24] * cycle [9, 25] * cycle [10, 11] * cycle [12, 13] * cycle [14, 28] * cycle [15, 29] * cycle [18, 19] * cycle [20, 31, 21, 30],
   cycle [0, 15, 26, 7, 1, 14, 27, 6] * cycle [2, 18, 24, 11, 3, 19, 25, 10] * cycle [4, 16, 13, 9, 5, 17, 12, 8] * cycle [20, 22, 31, 29, 21, 23, 30, 28],
   cycle [2, 25] * cycle [3, 24] * cycle [6, 14] * cycle [7, 15] * cycle [8, 17] * cycle [9, 16] * cycle [12, 13] * cycle [18, 19] * cycle [20, 21] * cycle [22, 29] * cycle [23, 28] * cycle [26, 27]]


-- TransitiveGroup 32 1813841
private def gens1813841 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 27] * cycle [1, 26] * cycle [2, 24] * cycle [3, 25] * cycle [4, 13] * cycle [5, 12] * cycle [6, 14] * cycle [7, 15] * cycle [8, 17] * cycle [9, 16] * cycle [10, 19] * cycle [11, 18] * cycle [20, 30] * cycle [21, 31] * cycle [22, 28] * cycle [23, 29],
   cycle [0, 13] * cycle [1, 12] * cycle [2, 14, 3, 15] * cycle [4, 27, 5, 26] * cycle [6, 25] * cycle [7, 24] * cycle [8, 23, 9, 22] * cycle [10, 20] * cycle [11, 21] * cycle [16, 29] * cycle [17, 28] * cycle [18, 30, 19, 31],
   cycle [0, 23, 1, 22] * cycle [2, 21] * cycle [3, 20] * cycle [4, 9, 5, 8] * cycle [6, 10] * cycle [7, 11] * cycle [12, 16, 13, 17] * cycle [14, 19] * cycle [15, 18] * cycle [24, 31] * cycle [25, 30] * cycle [26, 29, 27, 28],
   cycle [0, 11, 27, 18, 1, 10, 26, 19] * cycle [2, 9, 25, 16, 3, 8, 24, 17] * cycle [4, 21, 12, 30, 5, 20, 13, 31] * cycle [6, 23, 14, 28, 7, 22, 15, 29],
   cycle [0, 1] * cycle [4, 13, 5, 12] * cycle [6, 14, 7, 15] * cycle [20, 31, 21, 30] * cycle [22, 29, 23, 28] * cycle [26, 27],
   cycle [0, 13, 27, 5, 1, 12, 26, 4] * cycle [2, 14, 24, 7, 3, 15, 25, 6] * cycle [8, 28, 16, 23, 9, 29, 17, 22] * cycle [10, 30, 19, 20, 11, 31, 18, 21],
   cycle [0, 9, 1, 8] * cycle [2, 10, 3, 11] * cycle [4, 23, 5, 22] * cycle [6, 20, 7, 21] * cycle [12, 29, 13, 28] * cycle [14, 30, 15, 31] * cycle [16, 27, 17, 26] * cycle [18, 24, 19, 25],
   cycle [0, 15, 1, 14] * cycle [2, 13] * cycle [3, 12] * cycle [4, 25] * cycle [5, 24] * cycle [6, 26, 7, 27] * cycle [8, 31] * cycle [9, 30] * cycle [10, 29, 11, 28] * cycle [16, 20] * cycle [17, 21] * cycle [18, 22, 19, 23],
   cycle [0, 3, 1, 2] * cycle [4, 7] * cycle [5, 6] * cycle [8, 19] * cycle [9, 18] * cycle [10, 17] * cycle [11, 16] * cycle [12, 14] * cycle [13, 15] * cycle [20, 28] * cycle [21, 29] * cycle [22, 31] * cycle [23, 30] * cycle [24, 26, 25, 27]]


-- TransitiveGroup 32 1866950
private def gens1866950 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 7] * cycle [1, 6] * cycle [2, 5] * cycle [3, 4] * cycle [8, 13, 11, 14] * cycle [9, 12, 10, 15] * cycle [16, 21, 19, 22] * cycle [17, 20, 18, 23] * cycle [24, 31] * cycle [25, 30] * cycle [26, 29] * cycle [27, 28],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 7] * cycle [5, 6] * cycle [8, 10] * cycle [9, 11] * cycle [12, 13] * cycle [14, 15] * cycle [20, 22] * cycle [21, 23] * cycle [24, 26] * cycle [25, 27] * cycle [28, 29] * cycle [30, 31],
   cycle [0, 18, 2, 16] * cycle [1, 19, 3, 17] * cycle [4, 23] * cycle [5, 22] * cycle [6, 21] * cycle [7, 20] * cycle [8, 30, 11, 29] * cycle [9, 31, 10, 28] * cycle [12, 25, 13, 24] * cycle [14, 27, 15, 26],
   cycle [0, 22, 1, 23] * cycle [2, 20, 3, 21] * cycle [4, 18, 5, 19] * cycle [6, 16, 7, 17] * cycle [8, 26] * cycle [9, 27] * cycle [10, 24] * cycle [11, 25] * cycle [12, 31] * cycle [13, 30] * cycle [14, 29] * cycle [15, 28],
   cycle [0, 21] * cycle [1, 20] * cycle [2, 23] * cycle [3, 22] * cycle [4, 18, 7, 17] * cycle [5, 19, 6, 16] * cycle [8, 27] * cycle [9, 26] * cycle [10, 25] * cycle [11, 24] * cycle [12, 28, 15, 31] * cycle [13, 29, 14, 30],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 6] * cycle [5, 7] * cycle [16, 19] * cycle [17, 18] * cycle [20, 23] * cycle [21, 22],
   cycle [0, 26, 2, 24] * cycle [1, 27, 3, 25] * cycle [4, 30, 5, 31] * cycle [6, 28, 7, 29] * cycle [8, 20, 9, 21] * cycle [10, 22, 11, 23] * cycle [12, 18, 14, 16] * cycle [13, 19, 15, 17],
   cycle [0, 7] * cycle [1, 6] * cycle [2, 5] * cycle [3, 4] * cycle [8, 12, 9, 13] * cycle [10, 14, 11, 15] * cycle [16, 22, 17, 23] * cycle [18, 20, 19, 21] * cycle [24, 30] * cycle [25, 31] * cycle [26, 28] * cycle [27, 29],
   cycle [0, 4] * cycle [1, 5] * cycle [2, 6] * cycle [3, 7] * cycle [8, 15] * cycle [9, 14] * cycle [10, 13] * cycle [11, 12] * cycle [16, 20, 17, 21] * cycle [18, 22, 19, 23] * cycle [24, 28, 25, 29] * cycle [26, 30, 27, 31]]


-- TransitiveGroup 32 1997509
private def gens1997509 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 9] * cycle [1, 8] * cycle [2, 11] * cycle [3, 10] * cycle [4, 6, 5, 7] * cycle [12, 21, 13, 20] * cycle [14, 22, 15, 23] * cycle [16, 18] * cycle [17, 19] * cycle [24, 26] * cycle [25, 27] * cycle [28, 30, 29, 31],
   cycle [0, 20, 1, 21] * cycle [2, 22] * cycle [3, 23] * cycle [4, 26, 5, 27] * cycle [6, 24] * cycle [7, 25] * cycle [8, 13] * cycle [9, 12] * cycle [10, 15, 11, 14] * cycle [16, 30] * cycle [17, 31] * cycle [18, 29, 19, 28],
   cycle [0, 19] * cycle [1, 18] * cycle [2, 16, 3, 17] * cycle [4, 12] * cycle [5, 13] * cycle [6, 14, 7, 15] * cycle [8, 25] * cycle [9, 24] * cycle [10, 26, 11, 27] * cycle [20, 30] * cycle [21, 31] * cycle [22, 29, 23, 28],
   cycle [0, 23, 9, 14] * cycle [1, 22, 8, 15] * cycle [2, 20, 10, 12] * cycle [3, 21, 11, 13] * cycle [4, 16, 30, 26] * cycle [5, 17, 31, 27] * cycle [6, 19, 29, 24] * cycle [7, 18, 28, 25],
   cycle [0, 2, 1, 3] * cycle [6, 7] * cycle [8, 10, 9, 11] * cycle [12, 21] * cycle [13, 20] * cycle [14, 22] * cycle [15, 23] * cycle [16, 24, 17, 25] * cycle [18, 27, 19, 26] * cycle [28, 29],
   cycle [0, 20, 3, 22, 1, 21, 2, 23] * cycle [4, 17, 7, 18, 5, 16, 6, 19] * cycle [8, 12, 10, 15, 9, 13, 11, 14] * cycle [24, 31, 27, 29, 25, 30, 26, 28],
   cycle [0, 26, 3, 25] * cycle [1, 27, 2, 24] * cycle [4, 21, 7, 23] * cycle [5, 20, 6, 22] * cycle [8, 16, 11, 19] * cycle [9, 17, 10, 18] * cycle [12, 29, 14, 30] * cycle [13, 28, 15, 31],
   cycle [0, 7, 11, 30] * cycle [1, 6, 10, 31] * cycle [2, 4, 8, 28] * cycle [3, 5, 9, 29] * cycle [12, 19, 23, 27] * cycle [13, 18, 22, 26] * cycle [14, 16, 20, 25] * cycle [15, 17, 21, 24],
   cycle [0, 25, 8, 19] * cycle [1, 24, 9, 18] * cycle [2, 26, 10, 16] * cycle [3, 27, 11, 17] * cycle [4, 13, 31, 21] * cycle [5, 12, 30, 20] * cycle [6, 14, 29, 22] * cycle [7, 15, 28, 23]]


-- TransitiveGroup 32 1997510
private def gens1997510 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 23, 1, 22] * cycle [2, 21, 3, 20] * cycle [4, 19, 5, 18] * cycle [6, 17, 7, 16] * cycle [8, 15] * cycle [9, 14] * cycle [10, 13] * cycle [11, 12] * cycle [24, 31] * cycle [25, 30] * cycle [26, 29] * cycle [27, 28],
   cycle [0, 23, 9, 15] * cycle [1, 22, 8, 14] * cycle [2, 20, 10, 13] * cycle [3, 21, 11, 12] * cycle [4, 17, 31, 26] * cycle [5, 16, 30, 27] * cycle [6, 19, 29, 24] * cycle [7, 18, 28, 25],
   cycle [0, 6] * cycle [1, 7] * cycle [2, 5, 3, 4] * cycle [8, 29, 9, 28] * cycle [10, 31] * cycle [11, 30] * cycle [12, 19, 13, 18] * cycle [14, 17] * cycle [15, 16] * cycle [20, 25] * cycle [21, 24] * cycle [22, 26, 23, 27],
   cycle [0, 18, 3, 17, 1, 19, 2, 16] * cycle [4, 21, 7, 23, 5, 20, 6, 22] * cycle [8, 25, 10, 26, 9, 24, 11, 27] * cycle [12, 28, 15, 30, 13, 29, 14, 31],
   cycle [0, 24, 9, 18] * cycle [1, 25, 8, 19] * cycle [2, 27, 10, 17] * cycle [3, 26, 11, 16] * cycle [4, 23, 30, 15] * cycle [5, 22, 31, 14] * cycle [6, 20, 28, 13] * cycle [7, 21, 29, 12],
   cycle [0, 8] * cycle [1, 9] * cycle [2, 11] * cycle [3, 10] * cycle [4, 30] * cycle [5, 31] * cycle [6, 28] * cycle [7, 29] * cycle [12, 22, 13, 23] * cycle [14, 21, 15, 20] * cycle [16, 25, 17, 24] * cycle [18, 27, 19, 26],
   cycle [0, 10] * cycle [1, 11] * cycle [2, 9] * cycle [3, 8] * cycle [4, 5] * cycle [6, 7] * cycle [12, 14, 13, 15] * cycle [16, 27, 17, 26] * cycle [18, 24, 19, 25] * cycle [20, 22, 21, 23] * cycle [28, 29] * cycle [30, 31],
   cycle [0, 5, 1, 4] * cycle [2, 6] * cycle [3, 7] * cycle [8, 31, 9, 30] * cycle [10, 29] * cycle [11, 28] * cycle [12, 18] * cycle [13, 19] * cycle [14, 17, 15, 16] * cycle [20, 25] * cycle [21, 24] * cycle [22, 27, 23, 26],
   cycle [2, 3] * cycle [4, 5] * cycle [6, 7] * cycle [8, 9] * cycle [18, 19] * cycle [20, 21] * cycle [22, 23] * cycle [26, 27]]


-- TransitiveGroup 32 1997511
private def gens1997511 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 22, 1, 23] * cycle [2, 21] * cycle [3, 20] * cycle [4, 17, 5, 16] * cycle [6, 19] * cycle [7, 18] * cycle [8, 15, 9, 14] * cycle [10, 12] * cycle [11, 13] * cycle [24, 28] * cycle [25, 29] * cycle [26, 31, 27, 30],
   cycle [0, 7, 11, 30] * cycle [1, 6, 10, 31] * cycle [2, 4, 9, 28] * cycle [3, 5, 8, 29] * cycle [12, 16, 22, 24] * cycle [13, 17, 23, 25] * cycle [14, 19, 20, 26] * cycle [15, 18, 21, 27],
   cycle [0, 10, 1, 11] * cycle [2, 9, 3, 8] * cycle [4, 5] * cycle [12, 23, 13, 22] * cycle [14, 21, 15, 20] * cycle [28, 29],
   cycle [0, 18, 1, 19] * cycle [2, 17, 3, 16] * cycle [4, 20] * cycle [5, 21] * cycle [6, 22] * cycle [7, 23] * cycle [8, 24] * cycle [9, 25] * cycle [10, 26] * cycle [11, 27] * cycle [12, 31, 13, 30] * cycle [14, 28, 15, 29],
   cycle [0, 31, 10, 6] * cycle [1, 30, 11, 7] * cycle [2, 29, 9, 4] * cycle [3, 28, 8, 5] * cycle [12, 26, 23, 19] * cycle [13, 27, 22, 18] * cycle [14, 25, 20, 16] * cycle [15, 24, 21, 17],
   cycle [0, 18, 11, 26, 1, 19, 10, 27] * cycle [2, 17, 9, 24, 3, 16, 8, 25] * cycle [4, 15, 28, 20, 5, 14, 29, 21] * cycle [6, 13, 31, 22, 7, 12, 30, 23],
   cycle [0, 16, 10, 25, 1, 17, 11, 24] * cycle [2, 19, 8, 27, 3, 18, 9, 26] * cycle [4, 15, 29, 21, 5, 14, 28, 20] * cycle [6, 12, 30, 22, 7, 13, 31, 23],
   cycle [8, 9] * cycle [10, 11] * cycle [12, 22, 13, 23] * cycle [14, 20, 15, 21] * cycle [16, 25, 17, 24] * cycle [18, 26, 19, 27] * cycle [28, 29] * cycle [30, 31],
   cycle [0, 18, 10, 27] * cycle [1, 19, 11, 26] * cycle [2, 17, 9, 24] * cycle [3, 16, 8, 25] * cycle [4, 12, 28, 23] * cycle [5, 13, 29, 22] * cycle [6, 15, 30, 21] * cycle [7, 14, 31, 20]]


-- TransitiveGroup 32 1997512
private def gens1997512 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 28, 9, 6] * cycle [1, 29, 8, 7] * cycle [2, 31, 10, 4] * cycle [3, 30, 11, 5] * cycle [12, 24, 20, 19] * cycle [13, 25, 21, 18] * cycle [14, 26, 23, 16] * cycle [15, 27, 22, 17],
   cycle [0, 16, 9, 27, 1, 17, 8, 26] * cycle [2, 19, 11, 24, 3, 18, 10, 25] * cycle [4, 21, 31, 12, 5, 20, 30, 13] * cycle [6, 22, 29, 15, 7, 23, 28, 14],
   cycle [0, 28, 3, 31] * cycle [1, 29, 2, 30] * cycle [4, 8, 6, 10] * cycle [5, 9, 7, 11] * cycle [12, 19, 14, 16] * cycle [13, 18, 15, 17] * cycle [20, 24, 23, 26] * cycle [21, 25, 22, 27],
   cycle [0, 31, 1, 30] * cycle [2, 29, 3, 28] * cycle [4, 8, 5, 9] * cycle [6, 10, 7, 11] * cycle [12, 27, 13, 26] * cycle [14, 25, 15, 24] * cycle [16, 21, 17, 20] * cycle [18, 23, 19, 22],
   cycle [0, 23, 10, 13] * cycle [1, 22, 11, 12] * cycle [2, 20, 8, 14] * cycle [3, 21, 9, 15] * cycle [4, 24, 28, 16] * cycle [5, 25, 29, 17] * cycle [6, 27, 30, 19] * cycle [7, 26, 31, 18],
   cycle [0, 21, 2, 22, 1, 20, 3, 23] * cycle [4, 16, 7, 19, 5, 17, 6, 18] * cycle [8, 12, 11, 14, 9, 13, 10, 15] * cycle [24, 31, 27, 29, 25, 30, 26, 28],
   cycle [0, 26, 2, 24] * cycle [1, 27, 3, 25] * cycle [4, 15, 6, 13] * cycle [5, 14, 7, 12] * cycle [8, 17, 10, 19] * cycle [9, 16, 11, 18] * cycle [20, 30, 22, 28] * cycle [21, 31, 23, 29],
   cycle [0, 31, 10, 6, 1, 30, 11, 7] * cycle [2, 28, 9, 4, 3, 29, 8, 5] * cycle [12, 19, 23, 26, 13, 18, 22, 27] * cycle [14, 16, 20, 24, 15, 17, 21, 25],
   cycle [0, 12] * cycle [1, 13] * cycle [2, 15, 3, 14] * cycle [4, 17] * cycle [5, 16] * cycle [6, 18, 7, 19] * cycle [8, 21, 9, 20] * cycle [10, 22] * cycle [11, 23] * cycle [24, 29] * cycle [25, 28] * cycle [26, 31, 27, 30]]


-- TransitiveGroup 32 1997517
private def gens1997517 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 29] * cycle [1, 28] * cycle [2, 31] * cycle [3, 30] * cycle [4, 10] * cycle [5, 11] * cycle [6, 8] * cycle [7, 9] * cycle [12, 19, 13, 18] * cycle [14, 16, 15, 17] * cycle [20, 24, 21, 25] * cycle [22, 27, 23, 26],
   cycle [0, 10, 1, 11] * cycle [2, 9, 3, 8] * cycle [4, 28] * cycle [5, 29] * cycle [6, 30] * cycle [7, 31] * cycle [12, 15, 13, 14] * cycle [16, 18] * cycle [17, 19] * cycle [20, 23, 21, 22] * cycle [24, 26] * cycle [25, 27],
   cycle [0, 13, 10, 22, 1, 12, 11, 23] * cycle [2, 14, 8, 21, 3, 15, 9, 20] * cycle [4, 25, 29, 17, 5, 24, 28, 16] * cycle [6, 26, 31, 18, 7, 27, 30, 19],
   cycle [0, 6, 9, 29, 1, 7, 8, 28] * cycle [2, 4, 10, 30, 3, 5, 11, 31] * cycle [12, 25, 20, 18, 13, 24, 21, 19] * cycle [14, 27, 23, 17, 15, 26, 22, 16],
   cycle [0, 16, 2, 19] * cycle [1, 17, 3, 18] * cycle [4, 21, 7, 23] * cycle [5, 20, 6, 22] * cycle [8, 27, 11, 25] * cycle [9, 26, 10, 24] * cycle [12, 28, 15, 30] * cycle [13, 29, 14, 31],
   cycle [0, 10] * cycle [1, 11] * cycle [2, 8] * cycle [3, 9] * cycle [4, 28, 5, 29] * cycle [6, 31, 7, 30] * cycle [18, 19] * cycle [20, 21] * cycle [22, 23] * cycle [26, 27],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 20] * cycle [3, 21] * cycle [4, 25] * cycle [5, 24] * cycle [6, 27] * cycle [7, 26] * cycle [8, 14, 9, 15] * cycle [10, 12, 11, 13] * cycle [16, 29, 17, 28] * cycle [18, 31, 19, 30],
   cycle [0, 20, 10, 14] * cycle [1, 21, 11, 15] * cycle [2, 23, 8, 13] * cycle [3, 22, 9, 12] * cycle [4, 19, 28, 26] * cycle [5, 18, 29, 27] * cycle [6, 16, 30, 25] * cycle [7, 17, 31, 24],
   cycle [0, 30, 8, 5] * cycle [1, 31, 9, 4] * cycle [2, 29, 10, 6] * cycle [3, 28, 11, 7] * cycle [12, 18, 20, 24] * cycle [13, 19, 21, 25] * cycle [14, 16, 22, 26] * cycle [15, 17, 23, 27]]


-- TransitiveGroup 32 1997520
private def gens1997520 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 6, 1, 7] * cycle [2, 4, 3, 5] * cycle [8, 29] * cycle [9, 28] * cycle [10, 30] * cycle [11, 31] * cycle [12, 24] * cycle [13, 25] * cycle [14, 27] * cycle [15, 26] * cycle [16, 22, 17, 23] * cycle [18, 20, 19, 21],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 6, 5, 7] * cycle [8, 10] * cycle [9, 11] * cycle [12, 22, 13, 23] * cycle [14, 20, 15, 21] * cycle [16, 25] * cycle [17, 24] * cycle [18, 27] * cycle [19, 26] * cycle [28, 30, 29, 31],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 30, 5, 31] * cycle [6, 28, 7, 29] * cycle [8, 11] * cycle [9, 10] * cycle [12, 20] * cycle [13, 21] * cycle [14, 23] * cycle [15, 22] * cycle [16, 19] * cycle [17, 18] * cycle [24, 26] * cycle [25, 27],
   cycle [0, 9, 1, 8] * cycle [2, 10, 3, 11] * cycle [4, 6] * cycle [5, 7] * cycle [12, 20] * cycle [13, 21] * cycle [14, 22] * cycle [15, 23] * cycle [16, 19, 17, 18] * cycle [24, 27, 25, 26] * cycle [28, 30] * cycle [29, 31],
   cycle [0, 11] * cycle [1, 10] * cycle [2, 8] * cycle [3, 9] * cycle [4, 28] * cycle [5, 29] * cycle [6, 31] * cycle [7, 30] * cycle [12, 22, 13, 23] * cycle [14, 21, 15, 20] * cycle [16, 24, 17, 25] * cycle [18, 27, 19, 26],
   cycle [0, 15, 1, 14] * cycle [2, 12] * cycle [3, 13] * cycle [4, 25] * cycle [5, 24] * cycle [6, 27, 7, 26] * cycle [8, 23, 9, 22] * cycle [10, 20] * cycle [11, 21] * cycle [16, 29, 17, 28] * cycle [18, 30] * cycle [19, 31],
   cycle [0, 13, 10, 23, 1, 12, 11, 22] * cycle [2, 15, 9, 20, 3, 14, 8, 21] * cycle [4, 16, 28, 25, 5, 17, 29, 24] * cycle [6, 18, 30, 27, 7, 19, 31, 26],
   cycle [0, 15] * cycle [1, 14] * cycle [2, 12, 3, 13] * cycle [4, 27, 5, 26] * cycle [6, 24] * cycle [7, 25] * cycle [8, 23, 9, 22] * cycle [10, 20] * cycle [11, 21] * cycle [16, 30] * cycle [17, 31] * cycle [18, 28, 19, 29],
   cycle [0, 17, 1, 16] * cycle [2, 19, 3, 18] * cycle [4, 22] * cycle [5, 23] * cycle [6, 20] * cycle [7, 21] * cycle [8, 27, 9, 26] * cycle [10, 24, 11, 25] * cycle [12, 28] * cycle [13, 29] * cycle [14, 31] * cycle [15, 30]]


-- TransitiveGroup 32 1997570
private def gens1997570 : List (Equiv.Perm (Fin 32)) :=
  [cycle [2, 3] * cycle [4, 29] * cycle [5, 28] * cycle [6, 30] * cycle [7, 31] * cycle [10, 11] * cycle [14, 15] * cycle [16, 25] * cycle [17, 24] * cycle [18, 26] * cycle [19, 27] * cycle [22, 23],
   cycle [0, 13] * cycle [1, 12] * cycle [2, 14, 3, 15] * cycle [4, 24, 5, 25] * cycle [6, 27] * cycle [7, 26] * cycle [8, 21, 9, 20] * cycle [10, 22] * cycle [11, 23] * cycle [16, 29, 17, 28] * cycle [18, 31] * cycle [19, 30],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 21, 3, 20] * cycle [4, 18, 5, 19] * cycle [6, 17] * cycle [7, 16] * cycle [8, 14, 9, 15] * cycle [10, 13] * cycle [11, 12] * cycle [24, 31] * cycle [25, 30] * cycle [26, 29, 27, 28],
   cycle [0, 21] * cycle [1, 20] * cycle [2, 23, 3, 22] * cycle [4, 16] * cycle [5, 17] * cycle [6, 19, 7, 18] * cycle [8, 12, 9, 13] * cycle [10, 14] * cycle [11, 15] * cycle [24, 28] * cycle [25, 29] * cycle [26, 30, 27, 31],
   cycle [0, 30, 11, 7, 1, 31, 10, 6] * cycle [2, 29, 8, 4, 3, 28, 9, 5] * cycle [12, 25, 22, 16, 13, 24, 23, 17] * cycle [14, 26, 21, 19, 15, 27, 20, 18],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 6, 5, 7] * cycle [8, 11] * cycle [9, 10] * cycle [14, 15] * cycle [22, 23] * cycle [24, 25] * cycle [26, 27] * cycle [28, 30, 29, 31],
   cycle [0, 13, 9, 21, 1, 12, 8, 20] * cycle [2, 14, 11, 22, 3, 15, 10, 23] * cycle [4, 16, 31, 27, 5, 17, 30, 26] * cycle [6, 19, 28, 25, 7, 18, 29, 24],
   cycle [0, 15, 1, 14] * cycle [2, 12, 3, 13] * cycle [4, 25, 5, 24] * cycle [6, 27, 7, 26] * cycle [8, 23] * cycle [9, 22] * cycle [10, 20] * cycle [11, 21] * cycle [16, 28] * cycle [17, 29] * cycle [18, 30] * cycle [19, 31],
   cycle [0, 7, 1, 6] * cycle [2, 5, 3, 4] * cycle [8, 28, 9, 29] * cycle [10, 31, 11, 30] * cycle [12, 26] * cycle [13, 27] * cycle [14, 25] * cycle [15, 24] * cycle [16, 21] * cycle [17, 20] * cycle [18, 23] * cycle [19, 22]]


-- TransitiveGroup 32 2028181
private def gens2028181 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 13, 11, 23, 1, 12, 10, 22] * cycle [2, 15, 8, 20, 3, 14, 9, 21] * cycle [4, 24, 29, 16, 5, 25, 28, 17] * cycle [6, 27, 30, 18, 7, 26, 31, 19],
   cycle [0, 30, 11, 7, 1, 31, 10, 6] * cycle [2, 29, 9, 4, 3, 28, 8, 5] * cycle [12, 19, 22, 27, 13, 18, 23, 26] * cycle [14, 17, 20, 25, 15, 16, 21, 24],
   cycle [0, 4, 2, 7, 1, 5, 3, 6] * cycle [8, 31, 10, 28, 9, 30, 11, 29] * cycle [12, 25, 15, 27, 13, 24, 14, 26] * cycle [16, 20, 19, 23, 17, 21, 18, 22],
   cycle [0, 16, 1, 17] * cycle [2, 18, 3, 19] * cycle [4, 21, 5, 20] * cycle [6, 23, 7, 22] * cycle [8, 26, 9, 27] * cycle [10, 24, 11, 25] * cycle [12, 31, 13, 30] * cycle [14, 29, 15, 28],
   cycle [0, 29] * cycle [1, 28] * cycle [2, 31, 3, 30] * cycle [4, 11] * cycle [5, 10] * cycle [6, 8, 7, 9] * cycle [12, 24] * cycle [13, 25] * cycle [14, 27, 15, 26] * cycle [16, 23] * cycle [17, 22] * cycle [18, 21, 19, 20],
   cycle [0, 28, 8, 7, 1, 29, 9, 6] * cycle [2, 30, 10, 5, 3, 31, 11, 4] * cycle [12, 17, 20, 27, 13, 16, 21, 26] * cycle [14, 18, 22, 24, 15, 19, 23, 25],
   cycle [0, 11] * cycle [1, 10] * cycle [2, 8] * cycle [3, 9] * cycle [4, 31, 5, 30] * cycle [6, 29, 7, 28] * cycle [12, 23, 13, 22] * cycle [14, 20, 15, 21] * cycle [16, 27] * cycle [17, 26] * cycle [18, 25] * cycle [19, 24],
   cycle [0, 3, 1, 2] * cycle [4, 30, 5, 31] * cycle [6, 29, 7, 28] * cycle [8, 11, 9, 10] * cycle [12, 13] * cycle [14, 15] * cycle [16, 24] * cycle [17, 25] * cycle [18, 26] * cycle [19, 27],
   cycle [0, 7] * cycle [1, 6] * cycle [2, 5] * cycle [3, 4] * cycle [8, 29, 9, 28] * cycle [10, 31, 11, 30] * cycle [12, 16, 13, 17] * cycle [14, 18, 15, 19] * cycle [20, 27] * cycle [21, 26] * cycle [22, 25] * cycle [23, 24]]


-- TransitiveGroup 32 2028182
private def gens2028182 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 20, 2, 22] * cycle [1, 21, 3, 23] * cycle [4, 17, 6, 19] * cycle [5, 16, 7, 18] * cycle [8, 13, 10, 14] * cycle [9, 12, 11, 15] * cycle [24, 30, 26, 29] * cycle [25, 31, 27, 28],
   cycle [0, 24, 3, 27, 1, 25, 2, 26] * cycle [4, 14, 7, 13, 5, 15, 6, 12] * cycle [8, 19, 11, 16, 9, 18, 10, 17] * cycle [20, 30, 23, 28, 21, 31, 22, 29],
   cycle [0, 29, 11, 5] * cycle [1, 28, 10, 4] * cycle [2, 31, 9, 6] * cycle [3, 30, 8, 7] * cycle [12, 27, 22, 19] * cycle [13, 26, 23, 18] * cycle [14, 24, 21, 16] * cycle [15, 25, 20, 17],
   cycle [0, 28, 3, 31, 1, 29, 2, 30] * cycle [4, 9, 7, 10, 5, 8, 6, 11] * cycle [12, 18, 14, 16, 13, 19, 15, 17] * cycle [20, 24, 23, 26, 21, 25, 22, 27],
   cycle [0, 23, 9, 15, 1, 22, 8, 14] * cycle [2, 20, 11, 13, 3, 21, 10, 12] * cycle [4, 19, 30, 24, 5, 18, 31, 25] * cycle [6, 17, 29, 26, 7, 16, 28, 27],
   cycle [0, 22, 3, 20] * cycle [1, 23, 2, 21] * cycle [4, 16, 6, 19] * cycle [5, 17, 7, 18] * cycle [8, 15, 10, 13] * cycle [9, 14, 11, 12] * cycle [24, 30, 26, 28] * cycle [25, 31, 27, 29],
   cycle [0, 5, 8, 30, 1, 4, 9, 31] * cycle [2, 7, 11, 28, 3, 6, 10, 29] * cycle [12, 16, 21, 26, 13, 17, 20, 27] * cycle [14, 19, 23, 24, 15, 18, 22, 25],
   cycle [0, 26, 11, 19] * cycle [1, 27, 10, 18] * cycle [2, 24, 8, 16] * cycle [3, 25, 9, 17] * cycle [4, 21, 28, 15] * cycle [5, 20, 29, 14] * cycle [6, 23, 30, 13] * cycle [7, 22, 31, 12],
   cycle [0, 24, 1, 25] * cycle [2, 27] * cycle [3, 26] * cycle [4, 20, 5, 21] * cycle [6, 23] * cycle [7, 22] * cycle [8, 19] * cycle [9, 18] * cycle [10, 16, 11, 17] * cycle [12, 30] * cycle [13, 31] * cycle [14, 28, 15, 29]]


-- TransitiveGroup 32 2028187
private def gens2028187 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 10, 1, 11] * cycle [2, 9, 3, 8] * cycle [4, 28] * cycle [5, 29] * cycle [6, 30] * cycle [7, 31] * cycle [12, 21] * cycle [13, 20] * cycle [14, 23] * cycle [15, 22] * cycle [16, 27, 17, 26] * cycle [18, 24, 19, 25],
   cycle [0, 20, 8, 12] * cycle [1, 21, 9, 13] * cycle [2, 23, 10, 14] * cycle [3, 22, 11, 15] * cycle [4, 17, 31, 26] * cycle [5, 16, 30, 27] * cycle [6, 18, 28, 25] * cycle [7, 19, 29, 24],
   cycle [0, 2, 1, 3] * cycle [4, 30, 5, 31] * cycle [6, 28, 7, 29] * cycle [8, 11, 9, 10] * cycle [12, 21, 13, 20] * cycle [14, 22, 15, 23] * cycle [16, 19] * cycle [17, 18] * cycle [24, 26] * cycle [25, 27],
   cycle [0, 22, 2, 21] * cycle [1, 23, 3, 20] * cycle [4, 17, 6, 18] * cycle [5, 16, 7, 19] * cycle [8, 15, 11, 12] * cycle [9, 14, 10, 13] * cycle [24, 31, 26, 29] * cycle [25, 30, 27, 28],
   cycle [0, 15, 9, 23, 1, 14, 8, 22] * cycle [2, 12, 10, 20, 3, 13, 11, 21] * cycle [4, 18, 30, 25, 5, 19, 31, 24] * cycle [6, 17, 28, 27, 7, 16, 29, 26],
   cycle [0, 26, 3, 25] * cycle [1, 27, 2, 24] * cycle [4, 22, 7, 20] * cycle [5, 23, 6, 21] * cycle [8, 17, 10, 19] * cycle [9, 16, 11, 18] * cycle [12, 31, 14, 28] * cycle [13, 30, 15, 29],
   cycle [0, 18, 2, 16, 1, 19, 3, 17] * cycle [4, 20, 6, 22, 5, 21, 7, 23] * cycle [8, 24, 11, 27, 9, 25, 10, 26] * cycle [12, 28, 14, 31, 13, 29, 15, 30],
   cycle [0, 22, 11, 12] * cycle [1, 23, 10, 13] * cycle [2, 20, 8, 14] * cycle [3, 21, 9, 15] * cycle [4, 26, 28, 19] * cycle [5, 27, 29, 18] * cycle [6, 25, 30, 17] * cycle [7, 24, 31, 16],
   cycle [0, 23, 11, 13, 1, 22, 10, 12] * cycle [2, 20, 8, 14, 3, 21, 9, 15] * cycle [4, 27, 28, 19, 5, 26, 29, 18] * cycle [6, 24, 30, 17, 7, 25, 31, 16]]


-- TransitiveGroup 32 2028188
private def gens2028188 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 29, 11, 4] * cycle [1, 28, 10, 5] * cycle [2, 31, 8, 7] * cycle [3, 30, 9, 6] * cycle [12, 17, 22, 25] * cycle [13, 16, 23, 24] * cycle [14, 18, 21, 27] * cycle [15, 19, 20, 26],
   cycle [0, 20, 2, 23] * cycle [1, 21, 3, 22] * cycle [4, 25, 6, 27] * cycle [5, 24, 7, 26] * cycle [8, 12, 10, 15] * cycle [9, 13, 11, 14] * cycle [16, 31, 18, 29] * cycle [17, 30, 19, 28],
   cycle [0, 22, 8, 14, 1, 23, 9, 15] * cycle [2, 20, 11, 13, 3, 21, 10, 12] * cycle [4, 17, 30, 26, 5, 16, 31, 27] * cycle [6, 19, 29, 25, 7, 18, 28, 24],
   cycle [0, 10, 1, 11] * cycle [2, 9, 3, 8] * cycle [14, 15] * cycle [16, 25, 17, 24] * cycle [18, 27, 19, 26] * cycle [22, 23] * cycle [28, 29] * cycle [30, 31],
   cycle [0, 31, 10, 7, 1, 30, 11, 6] * cycle [2, 29, 9, 4, 3, 28, 8, 5] * cycle [12, 25, 22, 16, 13, 24, 23, 17] * cycle [14, 27, 21, 19, 15, 26, 20, 18],
   cycle [0, 10, 1, 11] * cycle [2, 8, 3, 9] * cycle [4, 5] * cycle [12, 21] * cycle [13, 20] * cycle [14, 23] * cycle [15, 22] * cycle [16, 18, 17, 19] * cycle [24, 26, 25, 27] * cycle [30, 31],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 29, 5, 28] * cycle [6, 31, 7, 30] * cycle [14, 15] * cycle [16, 24] * cycle [17, 25] * cycle [18, 27] * cycle [19, 26] * cycle [20, 21],
   cycle [0, 26, 9, 16, 1, 27, 8, 17] * cycle [2, 24, 10, 19, 3, 25, 11, 18] * cycle [4, 14, 30, 23, 5, 15, 31, 22] * cycle [6, 12, 29, 20, 7, 13, 28, 21],
   cycle [0, 29, 3, 31, 1, 28, 2, 30] * cycle [4, 9, 7, 10, 5, 8, 6, 11] * cycle [12, 27, 15, 24, 13, 26, 14, 25] * cycle [16, 23, 19, 21, 17, 22, 18, 20]]


-- TransitiveGroup 32 2049192
private def gens2049192 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 25, 1, 24] * cycle [2, 26, 3, 27] * cycle [4, 14] * cycle [5, 15] * cycle [6, 13] * cycle [7, 12] * cycle [8, 18] * cycle [9, 19] * cycle [10, 16] * cycle [11, 17] * cycle [20, 29, 21, 28] * cycle [22, 31, 23, 30],
   cycle [0, 27, 1, 26] * cycle [2, 24, 3, 25] * cycle [4, 6] * cycle [5, 7] * cycle [8, 18, 9, 19] * cycle [10, 17, 11, 16] * cycle [12, 14] * cycle [13, 15] * cycle [28, 29] * cycle [30, 31],
   cycle [0, 30, 24, 22, 1, 31, 25, 23] * cycle [2, 28, 26, 20, 3, 29, 27, 21] * cycle [4, 18, 15, 8, 5, 19, 14, 9] * cycle [6, 17, 13, 11, 7, 16, 12, 10],
   cycle [0, 17, 27, 8, 1, 16, 26, 9] * cycle [2, 18, 24, 10, 3, 19, 25, 11] * cycle [4, 21, 13, 30, 5, 20, 12, 31] * cycle [6, 22, 14, 28, 7, 23, 15, 29],
   cycle [0, 24, 1, 25] * cycle [2, 27, 3, 26] * cycle [4, 15, 5, 14] * cycle [6, 12, 7, 13] * cycle [8, 11, 9, 10] * cycle [16, 18, 17, 19] * cycle [20, 22, 21, 23] * cycle [28, 30, 29, 31],
   cycle [0, 15, 3, 12] * cycle [1, 14, 2, 13] * cycle [4, 27, 6, 25] * cycle [5, 26, 7, 24] * cycle [8, 29, 11, 30] * cycle [9, 28, 10, 31] * cycle [16, 23, 18, 21] * cycle [17, 22, 19, 20],
   cycle [0, 9] * cycle [1, 8] * cycle [2, 10, 3, 11] * cycle [4, 20] * cycle [5, 21] * cycle [6, 22, 7, 23] * cycle [12, 31, 13, 30] * cycle [14, 29] * cycle [15, 28] * cycle [16, 27, 17, 26] * cycle [18, 25] * cycle [19, 24],
   cycle [4, 13, 5, 12] * cycle [6, 15, 7, 14] * cycle [16, 17] * cycle [18, 19] * cycle [20, 31] * cycle [21, 30] * cycle [22, 29] * cycle [23, 28],
   cycle [0, 21, 3, 23] * cycle [1, 20, 2, 22] * cycle [4, 11, 6, 8] * cycle [5, 10, 7, 9] * cycle [12, 18, 15, 16] * cycle [13, 19, 14, 17] * cycle [24, 28, 26, 31] * cycle [25, 29, 27, 30]]


-- TransitiveGroup 32 2050300
private def gens2050300 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 12, 1, 13] * cycle [2, 15] * cycle [3, 14] * cycle [4, 27] * cycle [5, 26] * cycle [6, 25, 7, 24] * cycle [8, 29, 9, 28] * cycle [10, 30] * cycle [11, 31] * cycle [16, 22] * cycle [17, 23] * cycle [18, 21, 19, 20],
   cycle [0, 12, 2, 14, 1, 13, 3, 15] * cycle [4, 25, 6, 26, 5, 24, 7, 27] * cycle [8, 20, 10, 23, 9, 21, 11, 22] * cycle [16, 31, 18, 28, 17, 30, 19, 29],
   cycle [0, 19, 27, 10, 1, 18, 26, 11] * cycle [2, 17, 25, 8, 3, 16, 24, 9] * cycle [4, 31, 13, 20, 5, 30, 12, 21] * cycle [6, 28, 15, 23, 7, 29, 14, 22],
   cycle [0, 8, 25, 19] * cycle [1, 9, 24, 18] * cycle [2, 10, 26, 16] * cycle [3, 11, 27, 17] * cycle [4, 21, 15, 28] * cycle [5, 20, 14, 29] * cycle [6, 23, 12, 31] * cycle [7, 22, 13, 30],
   cycle [0, 24, 1, 25] * cycle [2, 26, 3, 27] * cycle [4, 13] * cycle [5, 12] * cycle [6, 14] * cycle [7, 15] * cycle [20, 23, 21, 22] * cycle [28, 31, 29, 30],
   cycle [0, 11, 26, 18, 1, 10, 27, 19] * cycle [2, 9, 24, 16, 3, 8, 25, 17] * cycle [4, 20, 12, 30, 5, 21, 13, 31] * cycle [6, 22, 14, 28, 7, 23, 15, 29],
   cycle [0, 5, 26, 13] * cycle [1, 4, 27, 12] * cycle [2, 6, 24, 14] * cycle [3, 7, 25, 15] * cycle [8, 28, 17, 22] * cycle [9, 29, 16, 23] * cycle [10, 30, 19, 20] * cycle [11, 31, 18, 21],
   cycle [0, 20, 26, 30] * cycle [1, 21, 27, 31] * cycle [2, 23, 24, 29] * cycle [3, 22, 25, 28] * cycle [4, 8, 12, 17] * cycle [5, 9, 13, 16] * cycle [6, 11, 14, 18] * cycle [7, 10, 15, 19],
   cycle [0, 19, 26, 10, 1, 18, 27, 11] * cycle [2, 16, 24, 9, 3, 17, 25, 8] * cycle [4, 20, 12, 30, 5, 21, 13, 31] * cycle [6, 23, 14, 29, 7, 22, 15, 28]]


-- TransitiveGroup 32 2051517
private def gens2051517 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 4, 27, 12, 1, 5, 26, 13] * cycle [2, 6, 25, 14, 3, 7, 24, 15] * cycle [8, 20, 16, 31, 9, 21, 17, 30] * cycle [10, 22, 18, 29, 11, 23, 19, 28],
   cycle [0, 19, 25, 9] * cycle [1, 18, 24, 8] * cycle [2, 17, 27, 11] * cycle [3, 16, 26, 10] * cycle [4, 29, 15, 21] * cycle [5, 28, 14, 20] * cycle [6, 31, 13, 23] * cycle [7, 30, 12, 22],
   cycle [0, 8] * cycle [1, 9] * cycle [2, 11, 3, 10] * cycle [4, 31, 5, 30] * cycle [6, 28] * cycle [7, 29] * cycle [12, 21, 13, 20] * cycle [14, 22] * cycle [15, 23] * cycle [16, 27] * cycle [17, 26] * cycle [18, 25, 19, 24],
   cycle [2, 3] * cycle [4, 5] * cycle [6, 7] * cycle [20, 21] * cycle [26, 27] * cycle [30, 31],
   cycle [0, 9, 25, 18, 1, 8, 24, 19] * cycle [2, 10, 26, 16, 3, 11, 27, 17] * cycle [4, 28, 15, 20, 5, 29, 14, 21] * cycle [6, 31, 12, 22, 7, 30, 13, 23],
   cycle [0, 14, 27, 7] * cycle [1, 15, 26, 6] * cycle [2, 13, 24, 5] * cycle [3, 12, 25, 4] * cycle [8, 29, 17, 23] * cycle [9, 28, 16, 22] * cycle [10, 31, 18, 20] * cycle [11, 30, 19, 21],
   cycle [0, 13, 24, 6, 1, 12, 25, 7] * cycle [2, 14, 26, 5, 3, 15, 27, 4] * cycle [8, 23, 18, 31, 9, 22, 19, 30] * cycle [10, 21, 16, 29, 11, 20, 17, 28],
   cycle [0, 14, 2, 13] * cycle [1, 15, 3, 12] * cycle [4, 26, 7, 24] * cycle [5, 27, 6, 25] * cycle [8, 28, 11, 31] * cycle [9, 29, 10, 30] * cycle [16, 22, 19, 21] * cycle [17, 23, 18, 20],
   cycle [0, 18, 3, 16] * cycle [1, 19, 2, 17] * cycle [4, 29, 7, 31] * cycle [5, 28, 6, 30] * cycle [8, 27, 10, 24] * cycle [9, 26, 11, 25] * cycle [12, 23, 15, 21] * cycle [13, 22, 14, 20]]


-- TransitiveGroup 32 2124938
private def gens2124938 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 9, 1, 8] * cycle [2, 31] * cycle [3, 30] * cycle [4, 15, 5, 14] * cycle [6, 12, 7, 13] * cycle [10, 23] * cycle [11, 22] * cycle [16, 26, 17, 27] * cycle [18, 29] * cycle [19, 28] * cycle [20, 25] * cycle [21, 24],
   cycle [0, 27, 1, 26] * cycle [2, 9, 24, 16] * cycle [3, 8, 25, 17] * cycle [4, 13, 5, 12] * cycle [6, 29, 14, 22] * cycle [7, 28, 15, 23] * cycle [18, 19] * cycle [20, 21],
   cycle [0, 28, 20, 6, 1, 29, 21, 7] * cycle [2, 5, 16, 11, 3, 4, 17, 10] * cycle [8, 19, 25, 12, 9, 18, 24, 13] * cycle [14, 27, 23, 31, 15, 26, 22, 30],
   cycle [0, 27, 1, 26] * cycle [2, 25, 3, 24] * cycle [4, 5] * cycle [6, 14, 7, 15] * cycle [8, 9] * cycle [10, 18, 11, 19] * cycle [20, 21] * cycle [22, 23],
   cycle [0, 21, 27, 30] * cycle [1, 20, 26, 31] * cycle [2, 3] * cycle [4, 5] * cycle [6, 29, 14, 23] * cycle [7, 28, 15, 22] * cycle [8, 17] * cycle [9, 16] * cycle [10, 18] * cycle [11, 19] * cycle [12, 13] * cycle [24, 25],
   cycle [0, 6, 26, 14] * cycle [1, 7, 27, 15] * cycle [2, 19, 25, 10] * cycle [3, 18, 24, 11] * cycle [4, 17, 13, 8] * cycle [5, 16, 12, 9] * cycle [20, 28, 30, 22] * cycle [21, 29, 31, 23],
   cycle [0, 19, 26, 11] * cycle [1, 18, 27, 10] * cycle [2, 14, 3, 15] * cycle [4, 20, 13, 31] * cycle [5, 21, 12, 30] * cycle [6, 25, 7, 24] * cycle [8, 28] * cycle [9, 29] * cycle [16, 22] * cycle [17, 23],
   cycle [0, 26, 1, 27] * cycle [2, 25, 3, 24] * cycle [4, 5] * cycle [6, 15, 7, 14] * cycle [8, 9] * cycle [10, 19, 11, 18] * cycle [20, 21] * cycle [28, 29],
   cycle [0, 10, 26, 18] * cycle [1, 11, 27, 19] * cycle [2, 29, 25, 22] * cycle [3, 28, 24, 23] * cycle [4, 30, 12, 20] * cycle [5, 31, 13, 21] * cycle [6, 9, 15, 16] * cycle [7, 8, 14, 17]]


-- TransitiveGroup 32 2124939
private def gens2124939 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 3, 1, 2] * cycle [4, 23] * cycle [5, 22] * cycle [6, 19] * cycle [7, 18] * cycle [8, 31, 9, 30] * cycle [10, 15] * cycle [11, 14] * cycle [12, 28] * cycle [13, 29] * cycle [16, 20, 17, 21] * cycle [24, 26, 25, 27],
   cycle [0, 12, 31, 18, 1, 13, 30, 19] * cycle [2, 15, 16, 28, 3, 14, 17, 29] * cycle [4, 20, 11, 27, 5, 21, 10, 26] * cycle [6, 8, 22, 24, 7, 9, 23, 25],
   cycle [0, 20, 1, 21] * cycle [2, 9] * cycle [3, 8] * cycle [4, 12] * cycle [5, 13] * cycle [6, 14] * cycle [7, 15] * cycle [10, 19] * cycle [11, 18] * cycle [16, 24] * cycle [17, 25] * cycle [22, 28] * cycle [23, 29] * cycle [26, 31, 27, 30],
   cycle [0, 22, 26, 28, 1, 23, 27, 29] * cycle [2, 4] * cycle [3, 5] * cycle [6, 21, 14, 30, 7, 20, 15, 31] * cycle [8, 19] * cycle [9, 18] * cycle [10, 16] * cycle [11, 17] * cycle [12, 25] * cycle [13, 24],
   cycle [0, 13, 1, 12] * cycle [2, 7, 24, 15, 3, 6, 25, 14] * cycle [4, 27, 5, 26] * cycle [8, 28, 17, 23, 9, 29, 16, 22] * cycle [10, 20, 11, 21] * cycle [18, 31, 19, 30],
   cycle [0, 4, 1, 5] * cycle [2, 22, 3, 23] * cycle [6, 17] * cycle [7, 16] * cycle [8, 15] * cycle [9, 14] * cycle [10, 31] * cycle [11, 30] * cycle [12, 26, 13, 27] * cycle [18, 20] * cycle [19, 21] * cycle [24, 28, 25, 29],
   cycle [2, 8] * cycle [3, 9] * cycle [4, 18, 5, 19] * cycle [6, 14] * cycle [7, 15] * cycle [10, 12, 11, 13] * cycle [16, 25] * cycle [17, 24] * cycle [20, 21] * cycle [22, 29] * cycle [23, 28] * cycle [26, 27],
   cycle [0, 8, 30, 2] * cycle [1, 9, 31, 3] * cycle [4, 23, 18, 7] * cycle [5, 22, 19, 6] * cycle [10, 15, 12, 28] * cycle [11, 14, 13, 29] * cycle [16, 21, 24, 26] * cycle [17, 20, 25, 27],
   cycle [0, 14, 31, 22, 1, 15, 30, 23] * cycle [2, 5, 17, 18, 3, 4, 16, 19] * cycle [6, 21, 28, 26, 7, 20, 29, 27] * cycle [8, 10, 25, 12, 9, 11, 24, 13]]


-- TransitiveGroup 32 2231382
private def gens2231382 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 24] * cycle [1, 25] * cycle [2, 27, 3, 26] * cycle [4, 31, 5, 30] * cycle [6, 28] * cycle [7, 29] * cycle [8, 16, 9, 17] * cycle [10, 18] * cycle [11, 19] * cycle [12, 23] * cycle [13, 22] * cycle [14, 21, 15, 20],
   cycle [0, 12, 1, 13] * cycle [2, 15, 3, 14] * cycle [4, 8] * cycle [5, 9] * cycle [6, 10] * cycle [7, 11] * cycle [16, 28] * cycle [17, 29] * cycle [18, 31] * cycle [19, 30] * cycle [20, 25] * cycle [21, 24] * cycle [22, 27] * cycle [23, 26],
   cycle [0, 13] * cycle [1, 12] * cycle [2, 14] * cycle [3, 15] * cycle [4, 9] * cycle [5, 8] * cycle [6, 10] * cycle [7, 11] * cycle [16, 28, 17, 29] * cycle [18, 31, 19, 30] * cycle [20, 24] * cycle [21, 25] * cycle [22, 27] * cycle [23, 26],
   cycle [0, 18] * cycle [1, 19] * cycle [2, 17] * cycle [3, 16] * cycle [4, 21] * cycle [5, 20] * cycle [6, 23] * cycle [7, 22] * cycle [8, 27] * cycle [9, 26] * cycle [10, 25] * cycle [11, 24] * cycle [12, 29, 13, 28] * cycle [14, 30, 15, 31],
   cycle [0, 30] * cycle [1, 31] * cycle [2, 29, 3, 28] * cycle [4, 26, 5, 27] * cycle [6, 24] * cycle [7, 25] * cycle [8, 20, 9, 21] * cycle [10, 23] * cycle [11, 22] * cycle [12, 16] * cycle [13, 17] * cycle [14, 18, 15, 19],
   cycle [0, 15, 1, 14] * cycle [2, 12, 3, 13] * cycle [4, 9] * cycle [5, 8] * cycle [6, 10] * cycle [7, 11] * cycle [16, 28] * cycle [17, 29] * cycle [18, 31] * cycle [19, 30] * cycle [20, 26] * cycle [21, 27] * cycle [22, 25] * cycle [23, 24],
   cycle [0, 16, 1, 17] * cycle [2, 18, 3, 19] * cycle [4, 20] * cycle [5, 21] * cycle [6, 23] * cycle [7, 22] * cycle [8, 26, 9, 27] * cycle [10, 24, 11, 25] * cycle [12, 30, 13, 31] * cycle [14, 29, 15, 28],
   cycle [4, 5] * cycle [12, 13] * cycle [20, 21] * cycle [24, 25] * cycle [26, 27] * cycle [28, 29],
   cycle [0, 19, 2, 17] * cycle [1, 18, 3, 16] * cycle [4, 20, 6, 22] * cycle [5, 21, 7, 23] * cycle [8, 25, 10, 27] * cycle [9, 24, 11, 26] * cycle [12, 30, 14, 28] * cycle [13, 31, 15, 29]]


-- TransitiveGroup 32 2231383
private def gens2231383 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 17, 1, 16] * cycle [2, 19] * cycle [3, 18] * cycle [4, 21] * cycle [5, 20] * cycle [6, 23, 7, 22] * cycle [8, 25] * cycle [9, 24] * cycle [10, 26, 11, 27] * cycle [12, 29] * cycle [13, 28] * cycle [14, 30, 15, 31],
   cycle [0, 8, 3, 10, 1, 9, 2, 11] * cycle [4, 12, 7, 14, 5, 13, 6, 15] * cycle [16, 26, 18, 24, 17, 27, 19, 25] * cycle [20, 31, 22, 29, 21, 30, 23, 28],
   cycle [0, 7, 1, 6] * cycle [2, 4] * cycle [3, 5] * cycle [8, 13] * cycle [9, 12] * cycle [10, 14, 11, 15] * cycle [16, 22] * cycle [17, 23] * cycle [18, 21, 19, 20] * cycle [24, 28, 25, 29] * cycle [26, 31] * cycle [27, 30],
   cycle [0, 5, 2, 7] * cycle [1, 4, 3, 6] * cycle [8, 15, 11, 12] * cycle [9, 14, 10, 13] * cycle [16, 21, 19, 22] * cycle [17, 20, 18, 23] * cycle [24, 31, 27, 28] * cycle [25, 30, 26, 29],
   cycle [0, 4, 1, 5] * cycle [2, 6, 3, 7] * cycle [8, 12] * cycle [9, 13] * cycle [10, 15] * cycle [11, 14] * cycle [16, 22] * cycle [17, 23] * cycle [18, 21] * cycle [19, 20] * cycle [24, 30] * cycle [25, 31] * cycle [26, 28] * cycle [27, 29],
   cycle [0, 5, 2, 6, 1, 4, 3, 7] * cycle [8, 14, 10, 13, 9, 15, 11, 12] * cycle [16, 21, 19, 23, 17, 20, 18, 22] * cycle [24, 31, 27, 29, 25, 30, 26, 28],
   cycle [0, 27, 2, 24] * cycle [1, 26, 3, 25] * cycle [4, 30, 7, 28] * cycle [5, 31, 6, 29] * cycle [8, 16, 11, 19] * cycle [9, 17, 10, 18] * cycle [12, 20, 14, 22] * cycle [13, 21, 15, 23],
   cycle [0, 21, 3, 22] * cycle [1, 20, 2, 23] * cycle [4, 18, 6, 17] * cycle [5, 19, 7, 16] * cycle [8, 31, 11, 28] * cycle [9, 30, 10, 29] * cycle [12, 25, 15, 27] * cycle [13, 24, 14, 26],
   cycle [0, 27, 3, 25, 1, 26, 2, 24] * cycle [4, 30, 6, 28, 5, 31, 7, 29] * cycle [8, 19, 10, 17, 9, 18, 11, 16] * cycle [12, 22, 15, 20, 13, 23, 14, 21]]


-- TransitiveGroup 32 2231384
private def gens2231384 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 29] * cycle [1, 28] * cycle [2, 30] * cycle [3, 31] * cycle [4, 25] * cycle [5, 24] * cycle [6, 26] * cycle [7, 27] * cycle [8, 22, 9, 23] * cycle [10, 20, 11, 21] * cycle [12, 18, 13, 19] * cycle [14, 16, 15, 17],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 21] * cycle [3, 20] * cycle [4, 16, 5, 17] * cycle [6, 18, 7, 19] * cycle [8, 29] * cycle [9, 28] * cycle [10, 30] * cycle [11, 31] * cycle [12, 27] * cycle [13, 26] * cycle [14, 25] * cycle [15, 24],
   cycle [0, 24, 1, 25] * cycle [2, 27] * cycle [3, 26] * cycle [4, 30, 5, 31] * cycle [6, 28] * cycle [7, 29] * cycle [8, 19, 9, 18] * cycle [10, 16] * cycle [11, 17] * cycle [12, 20, 13, 21] * cycle [14, 22] * cycle [15, 23],
   cycle [0, 14, 2, 13, 1, 15, 3, 12] * cycle [4, 10, 6, 9, 5, 11, 7, 8] * cycle [16, 31, 18, 28, 17, 30, 19, 29] * cycle [20, 27, 22, 24, 21, 26, 23, 25],
   cycle [0, 21, 2, 22, 1, 20, 3, 23] * cycle [4, 18, 6, 16, 5, 19, 7, 17] * cycle [8, 29, 10, 30, 9, 28, 11, 31] * cycle [12, 26, 15, 25, 13, 27, 14, 24],
   cycle [0, 7] * cycle [1, 6] * cycle [2, 5, 3, 4] * cycle [8, 15, 9, 14] * cycle [10, 13] * cycle [11, 12] * cycle [16, 22, 17, 23] * cycle [18, 20] * cycle [19, 21] * cycle [24, 30, 25, 31] * cycle [26, 28] * cycle [27, 29],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 7] * cycle [5, 6] * cycle [8, 11] * cycle [9, 10] * cycle [12, 13] * cycle [14, 15] * cycle [16, 18, 17, 19] * cycle [20, 21] * cycle [26, 27] * cycle [28, 31, 29, 30],
   cycle [0, 10, 2, 9] * cycle [1, 11, 3, 8] * cycle [4, 15, 6, 12] * cycle [5, 14, 7, 13] * cycle [16, 26, 19, 24] * cycle [17, 27, 18, 25] * cycle [20, 30, 23, 28] * cycle [21, 31, 22, 29],
   cycle [0, 15, 1, 14] * cycle [2, 12] * cycle [3, 13] * cycle [4, 8, 5, 9] * cycle [6, 11] * cycle [7, 10] * cycle [16, 28, 17, 29] * cycle [18, 30] * cycle [19, 31] * cycle [20, 26, 21, 27] * cycle [22, 24] * cycle [23, 25]]


-- TransitiveGroup 32 2231385
private def gens2231385 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 7, 1, 6] * cycle [2, 5, 3, 4] * cycle [8, 15, 9, 14] * cycle [10, 12, 11, 13] * cycle [16, 22] * cycle [17, 23] * cycle [18, 20] * cycle [19, 21] * cycle [24, 30, 25, 31] * cycle [26, 29, 27, 28],
   cycle [0, 11, 3, 8] * cycle [1, 10, 2, 9] * cycle [4, 14, 7, 12] * cycle [5, 15, 6, 13] * cycle [16, 24, 18, 26] * cycle [17, 25, 19, 27] * cycle [20, 28, 22, 31] * cycle [21, 29, 23, 30],
   cycle [2, 3] * cycle [4, 5] * cycle [6, 7] * cycle [8, 11, 9, 10] * cycle [12, 14] * cycle [13, 15] * cycle [16, 17] * cycle [24, 26, 25, 27] * cycle [28, 31] * cycle [29, 30],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 24] * cycle [3, 25] * cycle [4, 29, 5, 28] * cycle [6, 31, 7, 30] * cycle [8, 17, 9, 16] * cycle [10, 18, 11, 19] * cycle [12, 22, 13, 23] * cycle [14, 21, 15, 20],
   cycle [0, 30, 1, 31] * cycle [2, 28, 3, 29] * cycle [4, 26] * cycle [5, 27] * cycle [6, 25] * cycle [7, 24] * cycle [8, 20, 9, 21] * cycle [10, 22, 11, 23] * cycle [12, 16] * cycle [13, 17] * cycle [14, 19] * cycle [15, 18],
   cycle [0, 23] * cycle [1, 22] * cycle [2, 20] * cycle [3, 21] * cycle [4, 16, 5, 17] * cycle [6, 18, 7, 19] * cycle [8, 30, 9, 31] * cycle [10, 29, 11, 28] * cycle [12, 24, 13, 25] * cycle [14, 26, 15, 27],
   cycle [0, 28, 1, 29] * cycle [2, 31, 3, 30] * cycle [4, 26, 5, 27] * cycle [6, 24, 7, 25] * cycle [8, 22] * cycle [9, 23] * cycle [10, 21] * cycle [11, 20] * cycle [12, 17] * cycle [13, 16] * cycle [14, 19] * cycle [15, 18],
   cycle [0, 22, 1, 23] * cycle [2, 21] * cycle [3, 20] * cycle [4, 18, 5, 19] * cycle [6, 17] * cycle [7, 16] * cycle [8, 31, 9, 30] * cycle [10, 29] * cycle [11, 28] * cycle [12, 26, 13, 27] * cycle [14, 24] * cycle [15, 25],
   cycle [0, 9, 2, 11, 1, 8, 3, 10] * cycle [4, 12, 7, 15, 5, 13, 6, 14] * cycle [16, 24, 19, 27, 17, 25, 18, 26] * cycle [20, 29, 22, 31, 21, 28, 23, 30]]


-- TransitiveGroup 32 2231402
private def gens2231402 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 19] * cycle [1, 18] * cycle [2, 16] * cycle [3, 17] * cycle [4, 22] * cycle [5, 23] * cycle [6, 20] * cycle [7, 21] * cycle [8, 27, 9, 26] * cycle [10, 24, 11, 25] * cycle [12, 30] * cycle [13, 31] * cycle [14, 28] * cycle [15, 29],
   cycle [0, 24, 1, 25] * cycle [2, 26, 3, 27] * cycle [4, 31] * cycle [5, 30] * cycle [6, 29] * cycle [7, 28] * cycle [8, 18, 9, 19] * cycle [10, 17, 11, 16] * cycle [12, 20, 13, 21] * cycle [14, 23, 15, 22],
   cycle [0, 6, 2, 5] * cycle [1, 7, 3, 4] * cycle [8, 15, 10, 12] * cycle [9, 14, 11, 13] * cycle [16, 23, 19, 21] * cycle [17, 22, 18, 20] * cycle [24, 30, 26, 29] * cycle [25, 31, 27, 28],
   cycle [0, 20, 3, 22] * cycle [1, 21, 2, 23] * cycle [4, 19, 7, 17] * cycle [5, 18, 6, 16] * cycle [8, 28, 10, 31] * cycle [9, 29, 11, 30] * cycle [12, 27, 15, 25] * cycle [13, 26, 14, 24],
   cycle [0, 4, 1, 5] * cycle [2, 7] * cycle [3, 6] * cycle [8, 14, 9, 15] * cycle [10, 12] * cycle [11, 13] * cycle [16, 23, 17, 22] * cycle [18, 20] * cycle [19, 21] * cycle [24, 29, 25, 28] * cycle [26, 31] * cycle [27, 30],
   cycle [0, 5, 1, 4] * cycle [2, 6] * cycle [3, 7] * cycle [8, 12, 9, 13] * cycle [10, 15] * cycle [11, 14] * cycle [16, 23, 17, 22] * cycle [18, 21] * cycle [19, 20] * cycle [24, 31] * cycle [25, 30] * cycle [26, 29, 27, 28],
   cycle [0, 9] * cycle [1, 8] * cycle [2, 11, 3, 10] * cycle [4, 15] * cycle [5, 14] * cycle [6, 12, 7, 13] * cycle [16, 25] * cycle [17, 24] * cycle [18, 26, 19, 27] * cycle [20, 31] * cycle [21, 30] * cycle [22, 29, 23, 28],
   cycle [0, 13] * cycle [1, 12] * cycle [2, 14] * cycle [3, 15] * cycle [4, 9, 5, 8] * cycle [6, 10, 7, 11] * cycle [16, 28, 17, 29] * cycle [18, 30, 19, 31] * cycle [20, 25, 21, 24] * cycle [22, 27, 23, 26],
   cycle [0, 15, 1, 14] * cycle [2, 13] * cycle [3, 12] * cycle [4, 10, 5, 11] * cycle [6, 9] * cycle [7, 8] * cycle [16, 29] * cycle [17, 28] * cycle [18, 31, 19, 30] * cycle [20, 24] * cycle [21, 25] * cycle [22, 27, 23, 26]]


-- TransitiveGroup 32 2256146
private def gens2256146 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 27, 7, 15, 1, 26, 6, 14] * cycle [2, 25, 23, 29, 3, 24, 22, 28] * cycle [4, 13, 16, 9, 5, 12, 17, 8] * cycle [10, 20, 31, 18, 11, 21, 30, 19],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 5] * cycle [6, 7] * cycle [14, 15] * cycle [20, 21] * cycle [22, 23] * cycle [28, 29],
   cycle [0, 24, 7, 28] * cycle [1, 25, 6, 29] * cycle [2, 14, 23, 26] * cycle [3, 15, 22, 27] * cycle [4, 30, 17, 11] * cycle [5, 31, 16, 10] * cycle [8, 18, 12, 20] * cycle [9, 19, 13, 21],
   cycle [0, 20] * cycle [1, 21] * cycle [2, 16, 3, 17] * cycle [4, 22, 5, 23] * cycle [6, 18] * cycle [7, 19] * cycle [8, 29, 9, 28] * cycle [10, 26] * cycle [11, 27] * cycle [12, 25, 13, 24] * cycle [14, 31] * cycle [15, 30],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 5] * cycle [6, 7] * cycle [8, 12] * cycle [9, 13] * cycle [10, 30] * cycle [11, 31] * cycle [14, 26, 15, 27] * cycle [20, 21] * cycle [22, 23] * cycle [24, 29, 25, 28],
   cycle [0, 26, 6, 14] * cycle [1, 27, 7, 15] * cycle [2, 25, 23, 28] * cycle [3, 24, 22, 29] * cycle [4, 9, 16, 12] * cycle [5, 8, 17, 13] * cycle [10, 18, 30, 21] * cycle [11, 19, 31, 20],
   cycle [0, 23, 7, 3, 1, 22, 6, 2] * cycle [4, 18, 17, 20, 5, 19, 16, 21] * cycle [8, 31, 12, 10, 9, 30, 13, 11] * cycle [14, 24, 26, 29, 15, 25, 27, 28],
   cycle [0, 17, 1, 16] * cycle [2, 21] * cycle [3, 20] * cycle [4, 7] * cycle [5, 6] * cycle [8, 14, 9, 15] * cycle [10, 24, 11, 25] * cycle [12, 26] * cycle [13, 27] * cycle [18, 23, 19, 22] * cycle [28, 31] * cycle [29, 30],
   cycle [0, 19, 6, 21] * cycle [1, 18, 7, 20] * cycle [2, 5, 23, 17] * cycle [3, 4, 22, 16] * cycle [8, 24, 12, 28] * cycle [9, 25, 13, 29] * cycle [10, 15, 31, 27] * cycle [11, 14, 30, 26]]


-- TransitiveGroup 32 2256149
private def gens2256149 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 17] * cycle [1, 16] * cycle [2, 21] * cycle [3, 20] * cycle [4, 6, 5, 7] * cycle [8, 15, 9, 14] * cycle [10, 25, 11, 24] * cycle [12, 26] * cycle [13, 27] * cycle [18, 23, 19, 22] * cycle [28, 31] * cycle [29, 30],
   cycle [0, 6] * cycle [1, 7] * cycle [2, 3] * cycle [8, 9] * cycle [10, 31, 11, 30] * cycle [12, 13] * cycle [14, 26] * cycle [15, 27] * cycle [18, 21, 19, 20] * cycle [24, 25],
   cycle [0, 12, 1, 13] * cycle [2, 30] * cycle [3, 31] * cycle [4, 27] * cycle [5, 26] * cycle [6, 9] * cycle [7, 8] * cycle [10, 22, 11, 23] * cycle [14, 16, 15, 17] * cycle [18, 29, 19, 28] * cycle [20, 25] * cycle [21, 24],
   cycle [0, 28, 1, 29] * cycle [2, 14, 3, 15] * cycle [4, 30, 5, 31] * cycle [6, 24, 7, 25] * cycle [8, 18, 9, 19] * cycle [10, 16, 11, 17] * cycle [12, 20, 13, 21] * cycle [22, 27, 23, 26],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 20] * cycle [5, 21] * cycle [6, 22] * cycle [7, 23] * cycle [8, 31] * cycle [9, 30] * cycle [10, 13] * cycle [11, 12] * cycle [14, 25, 15, 24] * cycle [16, 18] * cycle [17, 19] * cycle [26, 29, 27, 28],
   cycle [0, 31, 7, 11] * cycle [1, 30, 6, 10] * cycle [2, 9, 22, 12] * cycle [3, 8, 23, 13] * cycle [4, 28, 17, 24] * cycle [5, 29, 16, 25] * cycle [14, 20, 26, 19] * cycle [15, 21, 27, 18],
   cycle [0, 1] * cycle [18, 19] * cycle [20, 21] * cycle [22, 23] * cycle [24, 25] * cycle [26, 27],
   cycle [0, 8, 1, 9] * cycle [2, 31] * cycle [3, 30] * cycle [4, 27, 5, 26] * cycle [6, 13, 7, 12] * cycle [10, 22] * cycle [11, 23] * cycle [14, 17, 15, 16] * cycle [18, 24, 19, 25] * cycle [20, 29, 21, 28],
   cycle [0, 16, 1, 17] * cycle [2, 19, 3, 18] * cycle [4, 7] * cycle [5, 6] * cycle [8, 26, 9, 27] * cycle [10, 24] * cycle [11, 25] * cycle [12, 15] * cycle [13, 14] * cycle [20, 22] * cycle [21, 23] * cycle [28, 30, 29, 31]]


-- TransitiveGroup 32 2259351
private def gens2259351 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 30, 3, 29, 1, 31, 2, 28] * cycle [4, 10, 7, 8, 5, 11, 6, 9] * cycle [12, 16, 14, 19, 13, 17, 15, 18] * cycle [20, 26, 23, 24, 21, 27, 22, 25],
   cycle [0, 17, 2, 18] * cycle [1, 16, 3, 19] * cycle [4, 21, 7, 22] * cycle [5, 20, 6, 23] * cycle [8, 27, 11, 25] * cycle [9, 26, 10, 24] * cycle [12, 28, 15, 31] * cycle [13, 29, 14, 30],
   cycle [0, 30] * cycle [1, 31] * cycle [2, 28, 3, 29] * cycle [4, 10] * cycle [5, 11] * cycle [6, 8, 7, 9] * cycle [12, 19] * cycle [13, 18] * cycle [14, 16, 15, 17] * cycle [20, 27] * cycle [21, 26] * cycle [22, 25, 23, 24],
   cycle [0, 9, 3, 11] * cycle [1, 8, 2, 10] * cycle [4, 28, 7, 31] * cycle [5, 29, 6, 30] * cycle [12, 21, 14, 22] * cycle [13, 20, 15, 23] * cycle [16, 27, 18, 25] * cycle [17, 26, 19, 24],
   cycle [2, 3] * cycle [4, 5] * cycle [8, 11] * cycle [9, 10] * cycle [12, 13] * cycle [14, 15] * cycle [16, 18, 17, 19] * cycle [20, 23, 21, 22] * cycle [28, 31] * cycle [29, 30],
   cycle [0, 13, 3, 15, 1, 12, 2, 14] * cycle [4, 24, 6, 26, 5, 25, 7, 27] * cycle [8, 23, 11, 20, 9, 22, 10, 21] * cycle [16, 29, 18, 31, 17, 28, 19, 30],
   cycle [0, 18, 1, 19] * cycle [2, 16] * cycle [3, 17] * cycle [4, 23, 5, 22] * cycle [6, 21] * cycle [7, 20] * cycle [8, 24, 9, 25] * cycle [10, 26] * cycle [11, 27] * cycle [12, 28] * cycle [13, 29] * cycle [14, 31, 15, 30],
   cycle [0, 31, 2, 28] * cycle [1, 30, 3, 29] * cycle [4, 10, 7, 9] * cycle [5, 11, 6, 8] * cycle [12, 18, 14, 17] * cycle [13, 19, 15, 16] * cycle [20, 24, 22, 26] * cycle [21, 25, 23, 27],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 6, 5, 7] * cycle [8, 10] * cycle [9, 11] * cycle [12, 15, 13, 14] * cycle [16, 19] * cycle [17, 18] * cycle [20, 23, 21, 22] * cycle [24, 26] * cycle [25, 27] * cycle [28, 31, 29, 30]]


-- TransitiveGroup 32 2259769
private def gens2259769 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 5, 3, 7] * cycle [1, 4, 2, 6] * cycle [8, 29, 11, 31] * cycle [9, 28, 10, 30] * cycle [12, 25, 14, 26] * cycle [13, 24, 15, 27] * cycle [16, 22, 18, 21] * cycle [17, 23, 19, 20],
   cycle [0, 15, 3, 13] * cycle [1, 14, 2, 12] * cycle [4, 26, 6, 24] * cycle [5, 27, 7, 25] * cycle [8, 21, 11, 22] * cycle [9, 20, 10, 23] * cycle [16, 30, 18, 29] * cycle [17, 31, 19, 28],
   cycle [0, 3, 1, 2] * cycle [4, 6] * cycle [5, 7] * cycle [10, 11] * cycle [16, 19, 17, 18] * cycle [20, 23] * cycle [21, 22] * cycle [26, 27],
   cycle [0, 27, 3, 24, 1, 26, 2, 25] * cycle [4, 12, 6, 15, 5, 13, 7, 14] * cycle [8, 18, 11, 16, 9, 19, 10, 17] * cycle [20, 30, 22, 29, 21, 31, 23, 28],
   cycle [0, 25] * cycle [1, 24] * cycle [2, 26] * cycle [3, 27] * cycle [4, 15, 5, 14] * cycle [6, 12, 7, 13] * cycle [8, 17, 9, 16] * cycle [10, 19, 11, 18] * cycle [20, 31] * cycle [21, 30] * cycle [22, 29] * cycle [23, 28],
   cycle [0, 31, 1, 30] * cycle [2, 29, 3, 28] * cycle [4, 9] * cycle [5, 8] * cycle [6, 11] * cycle [7, 10] * cycle [12, 18] * cycle [13, 19] * cycle [14, 17] * cycle [15, 16] * cycle [20, 24] * cycle [21, 25] * cycle [22, 27] * cycle [23, 26],
   cycle [0, 31, 2, 29] * cycle [1, 30, 3, 28] * cycle [4, 8, 7, 10] * cycle [5, 9, 6, 11] * cycle [12, 17, 15, 19] * cycle [13, 16, 14, 18] * cycle [20, 25, 22, 27] * cycle [21, 24, 23, 26],
   cycle [0, 6, 3, 5] * cycle [1, 7, 2, 4] * cycle [8, 30, 11, 28] * cycle [9, 31, 10, 29] * cycle [12, 25, 15, 27] * cycle [13, 24, 14, 26] * cycle [16, 23, 18, 21] * cycle [17, 22, 19, 20],
   cycle [0, 11, 2, 8, 1, 10, 3, 9] * cycle [4, 31, 7, 29, 5, 30, 6, 28] * cycle [12, 23, 15, 21, 13, 22, 14, 20] * cycle [16, 24, 19, 27, 17, 25, 18, 26]]


-- TransitiveGroup 32 2370806
private def gens2370806 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 23, 3, 20] * cycle [1, 22, 2, 21] * cycle [4, 17, 15, 10, 5, 16, 14, 11] * cycle [6, 19, 13, 8, 7, 18, 12, 9] * cycle [24, 31, 26, 29] * cycle [25, 30, 27, 28],
   cycle [0, 9, 1, 8] * cycle [2, 11] * cycle [3, 10] * cycle [4, 28] * cycle [5, 29] * cycle [6, 30, 7, 31] * cycle [12, 22] * cycle [13, 23] * cycle [14, 20, 15, 21] * cycle [16, 26, 17, 27] * cycle [18, 25] * cycle [19, 24],
   cycle [0, 13, 26, 5] * cycle [1, 12, 27, 4] * cycle [2, 14, 25, 7] * cycle [3, 15, 24, 6] * cycle [8, 28, 17, 22] * cycle [9, 29, 16, 23] * cycle [10, 30, 18, 21] * cycle [11, 31, 19, 20],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 5] * cycle [6, 7] * cycle [8, 9] * cycle [10, 11] * cycle [12, 13] * cycle [14, 15] * cycle [16, 17] * cycle [18, 19] * cycle [20, 28, 21, 29] * cycle [22, 30, 23, 31] * cycle [24, 27] * cycle [25, 26],
   cycle [0, 2, 1, 3] * cycle [4, 6] * cycle [5, 7] * cycle [8, 16, 9, 17] * cycle [10, 19, 11, 18] * cycle [12, 15] * cycle [13, 14] * cycle [24, 27, 25, 26],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 21] * cycle [3, 20] * cycle [4, 18, 13, 11, 5, 19, 12, 10] * cycle [6, 16, 15, 9, 7, 17, 14, 8] * cycle [24, 30, 25, 31] * cycle [26, 29, 27, 28],
   cycle [0, 23, 27, 28, 1, 22, 26, 29] * cycle [2, 21, 24, 31, 3, 20, 25, 30] * cycle [4, 8, 5, 9] * cycle [6, 11] * cycle [7, 10] * cycle [12, 16] * cycle [13, 17] * cycle [14, 19, 15, 18],
   cycle [0, 10, 27, 19] * cycle [1, 11, 26, 18] * cycle [2, 8, 24, 16] * cycle [3, 9, 25, 17] * cycle [4, 30, 13, 20] * cycle [5, 31, 12, 21] * cycle [6, 29, 14, 22] * cycle [7, 28, 15, 23],
   cycle [0, 4] * cycle [1, 5] * cycle [2, 6, 3, 7] * cycle [8, 30, 16, 20] * cycle [9, 31, 17, 21] * cycle [10, 29, 19, 22] * cycle [11, 28, 18, 23] * cycle [12, 27] * cycle [13, 26] * cycle [14, 24, 15, 25]]


-- TransitiveGroup 32 2370807
private def gens2370807 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 9, 26, 17, 1, 8, 27, 16] * cycle [2, 11, 24, 18, 3, 10, 25, 19] * cycle [4, 30] * cycle [5, 31] * cycle [6, 28, 7, 29] * cycle [12, 20] * cycle [13, 21] * cycle [14, 22, 15, 23],
   cycle [0, 11] * cycle [1, 10] * cycle [2, 9] * cycle [3, 8] * cycle [4, 31, 12, 20, 5, 30, 13, 21] * cycle [6, 28, 15, 22, 7, 29, 14, 23] * cycle [16, 25] * cycle [17, 24] * cycle [18, 26] * cycle [19, 27],
   cycle [0, 18] * cycle [1, 19] * cycle [2, 16] * cycle [3, 17] * cycle [4, 28] * cycle [5, 29] * cycle [6, 31] * cycle [7, 30] * cycle [8, 24, 9, 25] * cycle [10, 27, 11, 26] * cycle [12, 22, 13, 23] * cycle [14, 21, 15, 20],
   cycle [0, 3, 1, 2] * cycle [10, 11] * cycle [12, 13] * cycle [14, 15] * cycle [16, 17] * cycle [20, 28, 21, 29] * cycle [22, 31, 23, 30] * cycle [24, 27, 25, 26],
   cycle [0, 9, 3, 11, 1, 8, 2, 10] * cycle [4, 28, 15, 20] * cycle [5, 29, 14, 21] * cycle [6, 30, 13, 22] * cycle [7, 31, 12, 23] * cycle [16, 25, 18, 26, 17, 24, 19, 27],
   cycle [0, 15, 1, 14] * cycle [2, 12, 3, 13] * cycle [4, 24] * cycle [5, 25] * cycle [6, 27] * cycle [7, 26] * cycle [8, 28, 16, 22] * cycle [9, 29, 17, 23] * cycle [10, 30, 18, 21] * cycle [11, 31, 19, 20],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 25] * cycle [3, 24] * cycle [4, 7, 5, 6] * cycle [10, 11] * cycle [12, 14, 13, 15] * cycle [18, 19] * cycle [20, 28] * cycle [21, 29] * cycle [22, 31] * cycle [23, 30],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 24] * cycle [3, 25] * cycle [4, 15, 5, 14] * cycle [6, 12, 7, 13] * cycle [8, 19, 9, 18] * cycle [10, 17, 11, 16] * cycle [20, 21] * cycle [28, 29],
   cycle [0, 3] * cycle [1, 2] * cycle [4, 13, 5, 12] * cycle [6, 14, 7, 15] * cycle [10, 11] * cycle [18, 19] * cycle [20, 22, 21, 23] * cycle [24, 26] * cycle [25, 27] * cycle [28, 30, 29, 31]]


-- TransitiveGroup 32 2373430
private def gens2373430 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 22, 17, 4, 1, 23, 16, 5] * cycle [2, 21, 19, 7, 3, 20, 18, 6] * cycle [8, 12, 27, 30] * cycle [9, 13, 26, 31] * cycle [10, 15, 25, 29] * cycle [11, 14, 24, 28],
   cycle [0, 29, 2, 30, 1, 28, 3, 31] * cycle [4, 25, 6, 27, 5, 24, 7, 26] * cycle [8, 23, 10, 20, 9, 22, 11, 21] * cycle [12, 16, 15, 19, 13, 17, 14, 18],
   cycle [0, 19, 1, 18] * cycle [2, 16, 3, 17] * cycle [4, 23] * cycle [5, 22] * cycle [6, 20] * cycle [7, 21] * cycle [8, 24] * cycle [9, 25] * cycle [10, 26] * cycle [11, 27] * cycle [12, 30] * cycle [13, 31] * cycle [14, 28] * cycle [15, 29],
   cycle [0, 1] * cycle [4, 23] * cycle [5, 22] * cycle [6, 21] * cycle [7, 20] * cycle [8, 27] * cycle [9, 26] * cycle [10, 25] * cycle [11, 24] * cycle [14, 15] * cycle [18, 19] * cycle [28, 29],
   cycle [0, 13, 1, 12] * cycle [2, 14, 3, 15] * cycle [4, 10, 5, 11] * cycle [6, 8, 7, 9] * cycle [16, 31] * cycle [17, 30] * cycle [18, 28] * cycle [19, 29] * cycle [20, 26, 21, 27] * cycle [22, 24, 23, 25],
   cycle [0, 18] * cycle [1, 19] * cycle [2, 16] * cycle [3, 17] * cycle [4, 20] * cycle [5, 21] * cycle [6, 23] * cycle [7, 22] * cycle [8, 27] * cycle [9, 26] * cycle [10, 25] * cycle [11, 24] * cycle [12, 31] * cycle [13, 30] * cycle [14, 28] * cycle [15, 29],
   cycle [0, 31, 17, 12, 1, 30, 16, 13] * cycle [2, 29, 18, 15, 3, 28, 19, 14] * cycle [4, 10, 22, 24] * cycle [5, 11, 23, 25] * cycle [6, 9, 21, 26] * cycle [7, 8, 20, 27],
   cycle [0, 10, 3, 9, 1, 11, 2, 8] * cycle [4, 12, 7, 15, 5, 13, 6, 14] * cycle [16, 25, 19, 26, 17, 24, 18, 27] * cycle [20, 28, 22, 30, 21, 29, 23, 31],
   cycle [0, 18] * cycle [1, 19] * cycle [2, 16] * cycle [3, 17] * cycle [4, 7, 5, 6] * cycle [8, 25, 9, 24] * cycle [10, 27, 11, 26] * cycle [12, 14, 13, 15] * cycle [20, 22, 21, 23] * cycle [28, 30, 29, 31]]


-- TransitiveGroup 32 2597064
private def gens2597064 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 29] * cycle [1, 28] * cycle [2, 31, 3, 30] * cycle [4, 25, 7, 27, 5, 24, 6, 26] * cycle [8, 22, 11, 21, 9, 23, 10, 20] * cycle [12, 19] * cycle [13, 18] * cycle [14, 16, 15, 17],
   cycle [0, 23, 1, 22] * cycle [2, 20] * cycle [3, 21] * cycle [4, 16, 5, 17] * cycle [6, 18] * cycle [7, 19] * cycle [8, 13, 9, 12] * cycle [10, 15] * cycle [11, 14] * cycle [24, 28] * cycle [25, 29] * cycle [26, 30, 27, 31],
   cycle [0, 14, 17, 30] * cycle [1, 15, 16, 31] * cycle [2, 12, 19, 28] * cycle [3, 13, 18, 29] * cycle [4, 26, 21, 8, 5, 27, 20, 9] * cycle [6, 24, 23, 10, 7, 25, 22, 11],
   cycle [0, 25, 1, 24] * cycle [2, 27, 3, 26] * cycle [4, 15, 6, 12] * cycle [5, 14, 7, 13] * cycle [8, 19] * cycle [9, 18] * cycle [10, 17] * cycle [11, 16] * cycle [20, 30, 23, 28] * cycle [21, 31, 22, 29],
   cycle [0, 30, 16, 13, 1, 31, 17, 12] * cycle [2, 29, 19, 15, 3, 28, 18, 14] * cycle [4, 27, 20, 11] * cycle [5, 26, 21, 10] * cycle [6, 25, 23, 8] * cycle [7, 24, 22, 9],
   cycle [0, 15, 18, 31, 1, 14, 19, 30] * cycle [2, 13, 16, 29, 3, 12, 17, 28] * cycle [4, 26, 23, 8, 5, 27, 22, 9] * cycle [6, 24, 21, 10, 7, 25, 20, 11],
   cycle [0, 17] * cycle [1, 16] * cycle [2, 19] * cycle [3, 18] * cycle [4, 6] * cycle [5, 7] * cycle [8, 11, 9, 10] * cycle [12, 29, 13, 28] * cycle [14, 30, 15, 31] * cycle [20, 22] * cycle [21, 23] * cycle [24, 27, 25, 26],
   cycle [0, 6, 3, 5] * cycle [1, 7, 2, 4] * cycle [8, 14, 11, 13] * cycle [9, 15, 10, 12] * cycle [16, 20, 19, 23] * cycle [17, 21, 18, 22] * cycle [24, 31, 26, 29] * cycle [25, 30, 27, 28],
   cycle [0, 10, 17, 25] * cycle [1, 11, 16, 24] * cycle [2, 9, 18, 27] * cycle [3, 8, 19, 26] * cycle [4, 28, 20, 12] * cycle [5, 29, 21, 13] * cycle [6, 30, 23, 15] * cycle [7, 31, 22, 14]]


-- TransitiveGroup 32 2597067
private def gens2597067 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 1] * cycle [4, 22, 5, 23] * cycle [6, 21, 7, 20] * cycle [8, 11] * cycle [9, 10] * cycle [12, 30] * cycle [13, 31] * cycle [14, 29] * cycle [15, 28] * cycle [16, 17] * cycle [24, 26] * cycle [25, 27],
   cycle [0, 12, 1, 13] * cycle [2, 14, 3, 15] * cycle [4, 10, 7, 8, 5, 11, 6, 9] * cycle [16, 29] * cycle [17, 28] * cycle [18, 30] * cycle [19, 31] * cycle [20, 24, 22, 26, 21, 25, 23, 27],
   cycle [0, 4, 16, 21, 1, 5, 17, 20] * cycle [2, 6, 19, 23, 3, 7, 18, 22] * cycle [8, 31, 25, 13] * cycle [9, 30, 24, 12] * cycle [10, 29, 27, 14] * cycle [11, 28, 26, 15],
   cycle [0, 23, 19, 6] * cycle [1, 22, 18, 7] * cycle [2, 20, 16, 4] * cycle [3, 21, 17, 5] * cycle [8, 14, 26, 29, 9, 15, 27, 28] * cycle [10, 12, 24, 31, 11, 13, 25, 30],
   cycle [0, 26, 18, 9, 1, 27, 19, 8] * cycle [2, 24, 17, 11, 3, 25, 16, 10] * cycle [4, 15, 23, 30, 5, 14, 22, 31] * cycle [6, 12, 21, 28, 7, 13, 20, 29],
   cycle [0, 1] * cycle [4, 20, 6, 23, 5, 21, 7, 22] * cycle [8, 11, 9, 10] * cycle [12, 29, 15, 30, 13, 28, 14, 31] * cycle [16, 18] * cycle [17, 19] * cycle [24, 25] * cycle [26, 27],
   cycle [0, 17, 3, 18, 1, 16, 2, 19] * cycle [4, 20, 6, 22, 5, 21, 7, 23] * cycle [8, 10] * cycle [9, 11] * cycle [12, 13] * cycle [14, 15] * cycle [26, 27] * cycle [28, 31, 29, 30],
   cycle [0, 20, 19, 7] * cycle [1, 21, 18, 6] * cycle [2, 23, 17, 5] * cycle [3, 22, 16, 4] * cycle [8, 15, 26, 30, 9, 14, 27, 31] * cycle [10, 13, 25, 28, 11, 12, 24, 29],
   cycle [0, 29] * cycle [1, 28] * cycle [2, 31] * cycle [3, 30] * cycle [4, 27, 5, 26] * cycle [6, 24, 7, 25] * cycle [8, 23] * cycle [9, 22] * cycle [10, 20] * cycle [11, 21] * cycle [12, 19, 13, 18] * cycle [14, 17, 15, 16]]


-- TransitiveGroup 32 2643354
private def gens2643354 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 30] * cycle [1, 31] * cycle [2, 28] * cycle [3, 29] * cycle [4, 10] * cycle [5, 11] * cycle [6, 8, 7, 9] * cycle [12, 18, 13, 19] * cycle [14, 17, 15, 16] * cycle [20, 25] * cycle [21, 24] * cycle [22, 26, 23, 27],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 7, 5, 6] * cycle [10, 11] * cycle [12, 14, 13, 15] * cycle [20, 23, 21, 22] * cycle [24, 25] * cycle [28, 31, 29, 30],
   cycle [0, 19] * cycle [1, 18] * cycle [2, 16, 3, 17] * cycle [4, 23] * cycle [5, 22] * cycle [6, 20, 7, 21] * cycle [8, 26] * cycle [9, 27] * cycle [10, 25, 11, 24] * cycle [12, 28, 13, 29] * cycle [14, 31] * cycle [15, 30],
   cycle [0, 21] * cycle [1, 20] * cycle [2, 23] * cycle [3, 22] * cycle [4, 17] * cycle [5, 16] * cycle [6, 19] * cycle [7, 18] * cycle [8, 30] * cycle [9, 31] * cycle [10, 29] * cycle [11, 28] * cycle [12, 24] * cycle [13, 25] * cycle [14, 27] * cycle [15, 26],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 5] * cycle [8, 26] * cycle [9, 27] * cycle [10, 24, 11, 25] * cycle [12, 29] * cycle [13, 28] * cycle [14, 31, 15, 30] * cycle [16, 17],
   cycle [0, 11, 18, 27] * cycle [1, 10, 19, 26] * cycle [2, 8, 17, 24] * cycle [3, 9, 16, 25] * cycle [4, 12, 23, 31, 5, 13, 22, 30] * cycle [6, 14, 20, 29, 7, 15, 21, 28],
   cycle [0, 22, 2, 20, 1, 23, 3, 21] * cycle [4, 16, 6, 19, 5, 17, 7, 18] * cycle [8, 15, 11, 13, 9, 14, 10, 12] * cycle [24, 28, 26, 31, 25, 29, 27, 30],
   cycle [0, 14, 2, 13] * cycle [1, 15, 3, 12] * cycle [4, 25, 6, 27, 5, 24, 7, 26] * cycle [8, 20, 11, 23, 9, 21, 10, 22] * cycle [16, 30, 19, 29] * cycle [17, 31, 18, 28],
   cycle [0, 2, 1, 3] * cycle [4, 21, 5, 20] * cycle [6, 23] * cycle [7, 22] * cycle [8, 11] * cycle [9, 10] * cycle [12, 28] * cycle [13, 29] * cycle [14, 30, 15, 31] * cycle [16, 19] * cycle [17, 18] * cycle [24, 27, 25, 26]]


-- TransitiveGroup 32 2690202
private def gens2690202 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 14, 1, 15] * cycle [2, 12, 3, 13] * cycle [4, 27, 7, 24] * cycle [5, 26, 6, 25] * cycle [8, 21] * cycle [9, 20] * cycle [10, 23] * cycle [11, 22] * cycle [16, 29, 19, 30] * cycle [17, 28, 18, 31],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 20, 3, 21] * cycle [4, 17, 6, 19, 5, 16, 7, 18] * cycle [8, 15, 11, 12, 9, 14, 10, 13] * cycle [24, 30] * cycle [25, 31] * cycle [26, 29, 27, 28],
   cycle [0, 22, 1, 23] * cycle [2, 21, 3, 20] * cycle [4, 18, 6, 16] * cycle [5, 19, 7, 17] * cycle [8, 13, 9, 12] * cycle [10, 15, 11, 14] * cycle [24, 28, 26, 31] * cycle [25, 29, 27, 30],
   cycle [0, 8, 1, 9] * cycle [2, 11] * cycle [3, 10] * cycle [4, 28, 6, 30, 5, 29, 7, 31] * cycle [12, 21] * cycle [13, 20] * cycle [14, 23, 15, 22] * cycle [16, 27, 19, 24, 17, 26, 18, 25],
   cycle [0, 21, 3, 22] * cycle [1, 20, 2, 23] * cycle [4, 16, 6, 18] * cycle [5, 17, 7, 19] * cycle [8, 14, 11, 13] * cycle [9, 15, 10, 12] * cycle [24, 31, 26, 29] * cycle [25, 30, 27, 28],
   cycle [0, 15, 3, 12, 1, 14, 2, 13] * cycle [4, 24, 7, 27, 5, 25, 6, 26] * cycle [8, 20, 10, 22, 9, 21, 11, 23] * cycle [16, 30, 18, 29, 17, 31, 19, 28],
   cycle [0, 26, 1, 27] * cycle [2, 25, 3, 24] * cycle [4, 15, 7, 13] * cycle [5, 14, 6, 12] * cycle [8, 18] * cycle [9, 19] * cycle [10, 16] * cycle [11, 17] * cycle [20, 30, 22, 28] * cycle [21, 31, 23, 29],
   cycle [0, 9, 2, 11] * cycle [1, 8, 3, 10] * cycle [4, 30, 6, 29] * cycle [5, 31, 7, 28] * cycle [12, 21, 13, 20] * cycle [14, 23, 15, 22] * cycle [16, 26] * cycle [17, 27] * cycle [18, 25] * cycle [19, 24],
   cycle [0, 19, 1, 18] * cycle [2, 17] * cycle [3, 16] * cycle [4, 20] * cycle [5, 21] * cycle [6, 23, 7, 22] * cycle [8, 24, 11, 26, 9, 25, 10, 27] * cycle [12, 31, 15, 29, 13, 30, 14, 28]]


-- TransitiveGroup 32 2690203
private def gens2690203 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 23, 2, 20] * cycle [1, 22, 3, 21] * cycle [4, 18, 5, 19] * cycle [6, 16] * cycle [7, 17] * cycle [8, 13, 9, 12] * cycle [10, 15] * cycle [11, 14] * cycle [24, 31, 26, 28] * cycle [25, 30, 27, 29],
   cycle [0, 16, 3, 19, 1, 17, 2, 18] * cycle [4, 22, 6, 20, 5, 23, 7, 21] * cycle [8, 24, 10, 27, 9, 25, 11, 26] * cycle [12, 30, 15, 28, 13, 31, 14, 29],
   cycle [0, 19, 2, 17] * cycle [1, 18, 3, 16] * cycle [4, 23, 6, 21] * cycle [5, 22, 7, 20] * cycle [8, 25, 11, 26] * cycle [9, 24, 10, 27] * cycle [12, 28, 15, 30] * cycle [13, 29, 14, 31],
   cycle [0, 13, 3, 14, 1, 12, 2, 15] * cycle [4, 25, 5, 24] * cycle [6, 27, 7, 26] * cycle [8, 20, 10, 23, 9, 21, 11, 22] * cycle [16, 29, 17, 28] * cycle [18, 30, 19, 31],
   cycle [0, 11] * cycle [1, 10] * cycle [2, 8, 3, 9] * cycle [4, 31, 5, 30] * cycle [6, 28] * cycle [7, 29] * cycle [12, 20, 15, 22] * cycle [13, 21, 14, 23] * cycle [16, 24, 18, 26] * cycle [17, 25, 19, 27],
   cycle [0, 23] * cycle [1, 22] * cycle [2, 21] * cycle [3, 20] * cycle [4, 17, 7, 18, 5, 16, 6, 19] * cycle [8, 13, 9, 12] * cycle [10, 15, 11, 14] * cycle [24, 28, 27, 30, 25, 29, 26, 31],
   cycle [0, 23, 3, 21, 1, 22, 2, 20] * cycle [4, 17, 6, 19, 5, 16, 7, 18] * cycle [8, 15, 10, 12, 9, 14, 11, 13] * cycle [24, 31, 27, 29, 25, 30, 26, 28],
   cycle [0, 25] * cycle [1, 24] * cycle [2, 26] * cycle [3, 27] * cycle [4, 13, 5, 12] * cycle [6, 15, 7, 14] * cycle [8, 18, 9, 19] * cycle [10, 16, 11, 17] * cycle [20, 30, 21, 31] * cycle [22, 29, 23, 28],
   cycle [0, 11, 2, 9] * cycle [1, 10, 3, 8] * cycle [4, 31, 7, 28] * cycle [5, 30, 6, 29] * cycle [12, 22, 15, 20] * cycle [13, 23, 14, 21] * cycle [16, 26, 19, 25] * cycle [17, 27, 18, 24]]


-- TransitiveGroup 32 2710103
private def gens2710103 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 30, 2, 28, 1, 31, 3, 29] * cycle [4, 24, 6, 27, 5, 25, 7, 26] * cycle [8, 20, 10, 22] * cycle [9, 21, 11, 23] * cycle [12, 16, 15, 19] * cycle [13, 17, 14, 18],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 21] * cycle [3, 20] * cycle [4, 17, 5, 16] * cycle [6, 18] * cycle [7, 19] * cycle [8, 29, 9, 28] * cycle [10, 31] * cycle [11, 30] * cycle [12, 24] * cycle [13, 25] * cycle [14, 26] * cycle [15, 27],
   cycle [0, 7, 3, 5] * cycle [1, 6, 2, 4] * cycle [8, 12, 10, 14] * cycle [9, 13, 11, 15] * cycle [16, 21, 19, 22] * cycle [17, 20, 18, 23] * cycle [24, 29, 27, 31] * cycle [25, 28, 26, 30],
   cycle [0, 12, 1, 13] * cycle [2, 14] * cycle [3, 15] * cycle [4, 10] * cycle [5, 11] * cycle [6, 9] * cycle [7, 8] * cycle [16, 30] * cycle [17, 31] * cycle [18, 29, 19, 28] * cycle [20, 27, 21, 26] * cycle [22, 24, 23, 25],
   cycle [0, 14, 2, 13] * cycle [1, 15, 3, 12] * cycle [4, 11, 6, 8] * cycle [5, 10, 7, 9] * cycle [16, 30, 18, 29] * cycle [17, 31, 19, 28] * cycle [20, 25, 22, 26] * cycle [21, 24, 23, 27],
   cycle [0, 3] * cycle [1, 2] * cycle [4, 6] * cycle [5, 7] * cycle [8, 11, 9, 10] * cycle [12, 15, 13, 14] * cycle [16, 18, 17, 19] * cycle [20, 23] * cycle [21, 22] * cycle [24, 27, 25, 26] * cycle [28, 30] * cycle [29, 31],
   cycle [0, 8, 2, 10, 1, 9, 3, 11] * cycle [4, 13, 6, 15, 5, 12, 7, 14] * cycle [16, 27, 19, 25, 17, 26, 18, 24] * cycle [20, 29, 22, 31, 21, 28, 23, 30],
   cycle [0, 10, 3, 9, 1, 11, 2, 8] * cycle [4, 14, 6, 13, 5, 15, 7, 12] * cycle [16, 24, 18, 26, 17, 25, 19, 27] * cycle [20, 31, 22, 28, 21, 30, 23, 29],
   cycle [0, 6, 1, 7] * cycle [2, 4] * cycle [3, 5] * cycle [8, 12] * cycle [9, 13] * cycle [10, 14, 11, 15] * cycle [16, 20, 17, 21] * cycle [18, 23] * cycle [19, 22] * cycle [24, 29] * cycle [25, 28] * cycle [26, 31, 27, 30]]


-- TransitiveGroup 32 2780045
private def gens2780045 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 16, 3, 19, 1, 17, 2, 18] * cycle [4, 20, 5, 21] * cycle [6, 23, 7, 22] * cycle [8, 25] * cycle [9, 24] * cycle [10, 27, 11, 26] * cycle [12, 28, 15, 30] * cycle [13, 29, 14, 31],
   cycle [0, 17, 3, 18] * cycle [1, 16, 2, 19] * cycle [4, 23, 7, 21] * cycle [5, 22, 6, 20] * cycle [8, 26, 11, 25, 9, 27, 10, 24] * cycle [12, 30, 14, 29, 13, 31, 15, 28],
   cycle [0, 21, 3, 23, 1, 20, 2, 22] * cycle [4, 17, 6, 18] * cycle [5, 16, 7, 19] * cycle [8, 15, 11, 12] * cycle [9, 14, 10, 13] * cycle [24, 28, 26, 30, 25, 29, 27, 31],
   cycle [0, 17, 3, 18, 1, 16, 2, 19] * cycle [4, 22] * cycle [5, 23] * cycle [6, 20, 7, 21] * cycle [8, 25] * cycle [9, 24] * cycle [10, 26] * cycle [11, 27] * cycle [12, 29, 15, 31] * cycle [13, 28, 14, 30],
   cycle [0, 11] * cycle [1, 10] * cycle [2, 8] * cycle [3, 9] * cycle [4, 30] * cycle [5, 31] * cycle [6, 29] * cycle [7, 28] * cycle [12, 21, 13, 20] * cycle [14, 22, 15, 23] * cycle [16, 24] * cycle [17, 25] * cycle [18, 27] * cycle [19, 26],
   cycle [0, 16, 1, 17] * cycle [2, 18] * cycle [3, 19] * cycle [4, 20, 6, 23, 5, 21, 7, 22] * cycle [8, 24] * cycle [9, 25] * cycle [10, 26] * cycle [11, 27] * cycle [12, 30, 14, 29] * cycle [13, 31, 15, 28],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 24] * cycle [3, 25] * cycle [4, 15, 6, 12, 5, 14, 7, 13] * cycle [8, 19, 10, 17, 9, 18, 11, 16] * cycle [20, 31, 21, 30] * cycle [22, 29, 23, 28],
   cycle [0, 30, 3, 29, 1, 31, 2, 28] * cycle [4, 10, 7, 9, 5, 11, 6, 8] * cycle [12, 19, 13, 18] * cycle [14, 16] * cycle [15, 17] * cycle [20, 25] * cycle [21, 24] * cycle [22, 27, 23, 26],
   cycle [0, 15, 2, 13, 1, 14, 3, 12] * cycle [4, 25, 5, 24] * cycle [6, 26] * cycle [7, 27] * cycle [8, 22, 9, 23] * cycle [10, 21] * cycle [11, 20] * cycle [16, 31, 19, 29, 17, 30, 18, 28]]


private def otherGenerators : List (List (Equiv.Perm (Fin 32))) :=
  [gens748183,
   gens875546,
   gens875550,
   gens955206,
   gens955207,
   gens955209,
   gens968305,
   gens968307,
   gens968309,
   gens968311,
   gens968313,
   gens968315,
   gens1067594,
   gens1067597,
   gens1070784,
   gens1070785,
   gens1118646,
   gens1118724,
   gens1118725,
   gens1698755,
   gens1698756,
   gens1813841,
   gens1866950,
   gens1997509,
   gens1997510,
   gens1997511,
   gens1997512,
   gens1997517,
   gens1997520,
   gens1997570,
   gens2028181,
   gens2028182,
   gens2028187,
   gens2028188,
   gens2049192,
   gens2050300,
   gens2051517,
   gens2124938,
   gens2124939,
   gens2231382,
   gens2231383,
   gens2231384,
   gens2231385,
   gens2231402,
   gens2256146,
   gens2256149,
   gens2259351,
   gens2259769,
   gens2370806,
   gens2370807,
   gens2373430,
   gens2597064,
   gens2597067,
   gens2643354,
   gens2690202,
   gens2690203,
   gens2710103,
   gens2780045]

private def model (L : List (Equiv.Perm (Fin 32))) : Subgroup (Equiv.Perm (Fin 32)) :=
  Subgroup.closure {a | a ∈ L}

private def IsCatalogModel (G : Subgroup (Equiv.Perm (Fin 32))) : Prop :=
  ∃ (p : Equiv.Perm (Fin 32)) (L : List (Equiv.Perm (Fin 32))),
    L ∈ specialGenerators :: otherGenerators ∧
    G.map p.permCongrHom.toMonoidHom = model L

private lemma relabel_transitive (p : Equiv.Perm (Fin 32))
    (G : Subgroup (Equiv.Perm (Fin 32))) (ht : MulAction.IsPretransitive G (Fin 32)) :
    MulAction.IsPretransitive (G.map p.permCongrHom.toMonoidHom) (Fin 32) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨⟨a, ha⟩, hxy⟩ := ht.exists_smul_eq (p.symm x) (p.symm y)
  refine ⟨⟨p.permCongrHom a, ⟨a, ha, rfl⟩⟩, ?_⟩
  change p (a (p.symm x)) = y
  change a (p.symm x) = p.symm y at hxy
  rw [hxy, p.apply_symm_apply]

private lemma relabel_generated (p : Equiv.Perm (Fin 32)) (g : Fin 9 → Equiv.Perm (Fin 32)) :
    generated (fun i => p.permCongrHom (g i)) = (generated g).map p.permCongrHom.toMonoidHom := by
  rw [generated, generated, MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨g i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩

private lemma relabel_rankAtLeastNine (p : Equiv.Perm (Fin 32))
    (G : Subgroup (Equiv.Perm (Fin 32))) (hr : rankAtLeastNine G) :
    rankAtLeastNine (G.map p.permCongrHom.toMonoidHom) := by
  classical
  intro T hT
  let T0 : Finset (Equiv.Perm (Fin 32)) := T.image p.symm.permCongrHom.toMonoidHom
  have hcl : Subgroup.closure (T0 : Set _) = G := by
    have h1 : (G.map p.permCongrHom.toMonoidHom).map p.symm.permCongrHom.toMonoidHom = G := by
      rw [Subgroup.map_map]
      have hid : p.symm.permCongrHom.toMonoidHom.comp p.permCongrHom.toMonoidHom = MonoidHom.id _ := by
        ext a x; simp [Equiv.permCongrHom, Equiv.permCongr]
      rw [hid, Subgroup.map_id]
    rw [← h1, ← hT, MonoidHom.map_closure, Finset.coe_image]
  exact (hr T0 hcl).trans Finset.card_image_le

private lemma isCatalogModel_of_conj (p : Equiv.Perm (Fin 32))
    (G : Subgroup (Equiv.Perm (Fin 32)))
    (h : IsCatalogModel (G.map p.permCongrHom.toMonoidHom)) :
    IsCatalogModel G := by
  obtain ⟨q, L, hL, hmap⟩ := h
  refine ⟨p.trans q, L, hL, ?_⟩
  rw [← hmap, Subgroup.map_map]
  rfl

/-- Every transitive rank-9 2-subgroup of S_32 conjugates into W16 with degree-16 quotient
equal to one of the 11 explicit degree-16 models. -/
def H1 : Prop :=
  ∀ (G : Subgroup (Equiv.Perm (Fin 32))),
    IsPGroup 2 G → MulAction.IsPretransitive G (Fin 32) →
    (∃ g : Fin 9 → Equiv.Perm (Fin 32), generated g = G) →
    rankAtLeastNine G →
    ∃ (p : Equiv.Perm (Fin 32)) (k : Fin 11) (hW : G.map p.permCongrHom.toMonoidHom ≤ W16),
      projGroup (G.map p.permCongrHom.toMonoidHom) hW = deg16Model k

/-- Rank-9 transitive lifts over the 9 smaller degree-16 models (k != 2, k != 8). -/
def H2 : Prop :=
  ∀ (k : Fin 11), k ≠ 2 → k ≠ 8 →
    ∀ (H : Subgroup (Equiv.Perm (Fin 32))) (hW : H ≤ W16),
      projGroup H hW = deg16Model k →
      MulAction.IsPretransitive H (Fin 32) →
      (∃ g : Fin 9 → Equiv.Perm (Fin 32), generated g = H) →
      rankAtLeastNine H →
      IsCatalogModel H

/-- Rank-9 transitive lifts over degree-16 model 2 (d=6, order 2^8). -/
def H3 : Prop :=
  ∀ (H : Subgroup (Equiv.Perm (Fin 32))) (hW : H ≤ W16),
    projGroup H hW = deg16Model 2 →
    MulAction.IsPretransitive H (Fin 32) →
    (∃ g : Fin 9 → Equiv.Perm (Fin 32), generated g = H) →
    rankAtLeastNine H →
    IsCatalogModel H

/-- Rank-9 transitive lifts over degree-16 model 8 (d=6, order 2^7). -/
def H4 : Prop :=
  ∀ (H : Subgroup (Equiv.Perm (Fin 32))) (hW : H ≤ W16),
    projGroup H hW = deg16Model 8 →
    MulAction.IsPretransitive H (Fin 32) →
    (∃ g : Fin 9 → Equiv.Perm (Fin 32), generated g = H) →
    rankAtLeastNine H →
    IsCatalogModel H

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 P g hg htrans hrank
  have hleP : generated g ≤ (P : Subgroup (Equiv.Perm (Fin 32))) := by
    rw [generated, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hg i
  have hGp : IsPGroup 2 (generated g) := by
    intro x
    obtain ⟨r, hr⟩ := P.isPGroup' ⟨x.1, hleP x.2⟩
    refine ⟨r, Subtype.ext ?_⟩
    simpa using congrArg Subtype.val hr
  obtain ⟨p1, k, hW, hproj⟩ := h1 (generated g) hGp htrans ⟨g, rfl⟩ hrank
  let H := (generated g).map p1.permCongrHom.toMonoidHom
  have hHtrans : MulAction.IsPretransitive H (Fin 32) := relabel_transitive p1 _ htrans
  have hHgen : ∃ g' : Fin 9 → Equiv.Perm (Fin 32), generated g' = H :=
    ⟨fun i => p1.permCongrHom (g i), relabel_generated p1 g⟩
  have hHrank : rankAtLeastNine H := relabel_rankAtLeastNine p1 _ hrank
  have hcat : IsCatalogModel H := by
    by_cases hk2 : k = 2
    · exact h3 H hW (hk2 ▸ hproj) hHtrans hHgen hHrank
    · by_cases hk8 : k = 8
      · exact h4 H hW (hk8 ▸ hproj) hHtrans hHgen hHrank
      · exact h2 k hk2 hk8 H hW hproj hHtrans hHgen hHrank
  exact isCatalogModel_of_conj p1 (generated g) hcat

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
