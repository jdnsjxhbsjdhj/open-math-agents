import OMAReductions.R_Erdos579_erdos_579_R2_H2_R1_H3_R1
import Mathlib

/-!
# Proof of `Erdos579.erdos_579.R2.H2.R1.H3.R1.H1`: 4-Core Peeling Bound

By strong induction on the subset `A : Finset (Fin n)`: if every vertex in `A` has at least 4
neighbors in `A`, we keep `A' = A` with empty independent set. Otherwise, pick a vertex `x ∈ A`
with at most 3 neighbors `N` in `A`, apply the induction hypothesis to `B = A \ insert x N`,
and add `x` to the resulting independent set `I ⊆ B \ A'`. Since `insert x N` has cardinality at
most 4 and contains all neighbors of `x` in `A`, `insert x I` is independent and
`(A \ A').card ≤ 4 * (insert x I).card ≤ 4 * G.indepNum`.
-/

namespace OMA.P_Erdos579_erdos_579_R2_H2_R1_H3_R1_H1

open SimpleGraph Finset
open scoped Classical

private lemma peel_core_aux {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    ∃ (A' I : Finset (Fin n)), A' ⊆ A ∧ I ⊆ A \ A' ∧ G.IsIndepSet (I : Set (Fin n)) ∧
      (A \ A').card ≤ 4 * I.card ∧ ∀ x ∈ A', 4 ≤ (A'.filter (fun a => G.Adj x a)).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hall : ∀ x ∈ A, 4 ≤ (A.filter (fun a => G.Adj x a)).card
    · exact ⟨A, ∅, Subset.rfl, by simp, by simp, by simp, hall⟩
    · push Not at hall
      obtain ⟨x, hxA, hxdeg⟩ := hall
      let N : Finset (Fin n) := A.filter (fun a => G.Adj x a)
      have hN : N.card ≤ 3 := by dsimp only [N]; omega
      let B : Finset (Fin n) := A \ insert x N
      have hxB : x ∉ B := by simp [B]
      have hBA : B ⊆ A := sdiff_subset
      have hBss : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hBA, fun hEq => hxB (hEq.symm ▸ hxA)⟩
      obtain ⟨A', I, hA'B, hIB, hIind, hIcard, hA'deg⟩ := ih B hBss
      have hxI : x ∉ I := fun hx => hxB (sdiff_subset (hIB hx))
      have hxA' : x ∉ A' := fun hx => hxB (hA'B hx)
      have hI'ind : G.IsIndepSet ((insert x I : Finset (Fin n)) : Set (Fin n)) := by
        rw [isIndepSet_iff]
        intro u hu v hv huv hadj
        simp only [mem_coe, mem_insert] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact huv rfl
        · have hvB : v ∈ B := sdiff_subset (hIB hv)
          exact (mem_sdiff.mp hvB).2 (mem_insert_of_mem (mem_filter.mpr ⟨hBA hvB, hadj⟩))
        · have huB : u ∈ B := sdiff_subset (hIB hu)
          exact (mem_sdiff.mp huB).2 (mem_insert_of_mem (mem_filter.mpr ⟨hBA huB, hadj.symm⟩))
        · exact hIind hu hv huv hadj
      have hsub : A \ A' ⊆ (B \ A') ∪ insert x N := by
        intro y hy
        rw [mem_sdiff] at hy
        rw [mem_union, mem_sdiff]
        by_cases hyxN : y ∈ insert x N
        · exact Or.inr hyxN
        · exact Or.inl ⟨mem_sdiff.mpr ⟨hy.1, hyxN⟩, hy.2⟩
      have hcard_le : (A \ A').card ≤ 4 * (insert x I).card := by
        have h1 : (A \ A').card ≤ (B \ A').card + (insert x N).card :=
          (card_le_card hsub).trans (card_union_le _ _)
        have h2 : (insert x N).card ≤ 4 := (card_insert_le x N).trans (by omega)
        rw [card_insert_of_notMem hxI]
        omega
      have hI'sub : insert x I ⊆ A \ A' := by
        intro y hy
        rw [mem_insert] at hy
        rcases hy with rfl | hy
        · exact mem_sdiff.mpr ⟨hxA, hxA'⟩
        · have hyBA := mem_sdiff.mp (hIB hy)
          exact mem_sdiff.mpr ⟨hBA hyBA.1, hyBA.2⟩
      exact ⟨A', insert x I, hA'B.trans hBA, hI'sub, hI'ind, hcard_le, hA'deg⟩

end OMA.P_Erdos579_erdos_579_R2_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos579_erdos_579_R2_H2_R1_H3_R1.H1 := by
  intro n G A
  obtain ⟨A', I, hA'A, _, hIind, hIcard, hA'deg⟩ :=
    OMA.P_Erdos579_erdos_579_R2_H2_R1_H3_R1_H1.peel_core_aux G A
  have hle : I.card ≤ G.indepNum := hIind.card_le_indepNum
  exact ⟨A', hA'A, hIcard.trans (Nat.mul_le_mul_left 4 hle), hA'deg⟩
