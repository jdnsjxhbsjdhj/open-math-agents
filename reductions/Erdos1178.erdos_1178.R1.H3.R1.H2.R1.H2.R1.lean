import OMAReductions.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1
import Mathlib

/-! Retain at least a 1/floor((e-1)/4) fraction of the blocks while
forcing distinct supports to intersect in at most three points, or at
most two when e is a multiple of four. This is a finite thinning step.
The asymptotic question in the separated class remains. -/
namespace OMA.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1_H2_R1
open Finset Filter

def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (e : ℕ)
    (D : Finset (Finset (Finset V))) (G : Finset (Finset V)),
    5 ≤ e → e+3 ≤ Fintype.card V → G.IsLinearHypergraph →
    ¬ G.ContainsSubgraph (e+3) e →
    D.biUnion id = G → (D : Set (Finset (Finset V))).Pairwise Disjoint →
    (∀ B ∈ D, B.card=4 ∧ (B.biUnion id).card=7) →
    ∃ E ⊆ D, G.card ≤ (e-1)/4 * (E.biUnion id).card ∧
      ∀ B ∈ E, ∀ C ∈ E, B ≠ C →
        ((B.biUnion id) ∩ (C.biUnion id)).card < (if 4 ∣ e then 3 else 4)

def H2 : Prop :=
  ∀ e : ℕ, 5 ≤ e → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ G : Finset (Finset (Fin 7 × Fin n)), G.IsUniform 3 → G.IsLinearHypergraph →
      ¬ G.ContainsSubgraph (e + 3) e →
      (∃ D : Finset (Finset (Finset (Fin 7 × Fin n))), D.biUnion id = G ∧
        (D : Set (Finset (Finset (Fin 7 × Fin n)))).Pairwise Disjoint ∧
        (∀ B ∈ D, B.card = 4 ∧ (B.biUnion id).card = 7 ∧
          Set.InjOn Prod.fst (B.biUnion id : Set (Fin 7 × Fin n)) ∧
          ∃ x : Fin 7 × Fin n, 3 ≤ (B.filter (fun a => x ∈ a)).card) ∧
        ∀ B ∈ D, ∀ C ∈ D, B ≠ C →
          ((B.biUnion id) ∩ (C.biUnion id)).card < (if 4 ∣ e then 3 else 4)) →
      (G.card : ℝ) ≤ ε * (n : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1.H2 := by
  intro thin tail e he ε pos
  have ep : 0 < (e : ℝ) := by exact_mod_cast (show 0<e by omega)
  filter_upwards [tail e he (ε/e) (div_pos pos ep),eventually_ge_atTop (e+3)] with n bound hn
  intro G hu lin free pack
  obtain ⟨D,dg,dis,sz⟩ := pack
  have room : e+3 ≤ Fintype.card (Fin 7 × Fin n) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];omega
  obtain ⟨E,sub,ratio,sep⟩ := thin _ e D G he room lin free dg dis
    (fun B h => ⟨(sz B h).1,(sz B h).2.1⟩)
  let A := E.biUnion id
  have ag : A ⊆ G := by
    rw [← dg]
    intro a ha
    obtain ⟨B,hB,aB⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨B,sub hB,aB⟩
  have af : ¬ A.ContainsSubgraph (e+3) e := by
    rintro ⟨U,card,le⟩
    exact free ⟨U,card,le.trans (card_le_card (filter_subset_filter _ ag))⟩
  have small := bound A (fun a h => hu _ (ag h))
    (fun _ x _ y ne => lin (ag x) (ag y) ne) af
    ⟨E,rfl,fun _ x _ y ne => dis (sub x) (sub y) ne,fun B h => sz B (sub h),sep⟩
  have count : G.card ≤ e*A.card := ratio.trans (Nat.mul_le_mul_right _ (by omega))
  calc
    _ ≤ (e : ℝ)*A.card := by exact_mod_cast count
    _ ≤ (e : ℝ)*(ε/e*(n : ℝ)^2) := mul_le_mul_of_nonneg_left small ep.le
    _ = _ := by field_simp

end OMA.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1_H2_R1

