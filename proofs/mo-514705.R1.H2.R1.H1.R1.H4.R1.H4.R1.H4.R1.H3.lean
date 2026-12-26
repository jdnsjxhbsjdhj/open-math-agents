import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Universal pairwise joint-avoidance dominance and maximal avoidant-envelope binomial capacity
obstruction for union-closed counterexamples (mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3).

* Partitioning F by membership of two coordinates i and j shows that strict sub-abundance of both i
  and j forces strictly more members of F to avoid both coordinates than to contain both.
* For every coordinate i, the join M of all i-avoiding members of F lies in F by union-closure, and
  all i-avoiding members of F are subsets of M of cardinality other than 1 or 2, disjoint from
  M.powersetCard 1 and M.powersetCard 2 inside M.powerset.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3

open Finset

private lemma biUnion_mem {α : Type*} [DecidableEq α] {F B : Finset (Finset α)}
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F) (hsub : B ⊆ F) (hne : B.Nonempty) :
    B.biUnion id ∈ F := by
  classical
  induction B using Finset.induction_on with
  | empty => simp at hne
  | @insert X B _ ih =>
    have hXF : X ∈ F := hsub (mem_insert_self X B)
    by_cases hBne : B.Nonempty
    · rw [biUnion_insert]
      exact huc X hXF (B.biUnion id) (ih (fun Y hY => hsub (mem_insert_of_mem hY)) hBne)
    · rw [not_nonempty_iff_eq_empty.mp hBne]
      simpa using hXF

lemma prove_h3 : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
  classical
  intro m F huc hmin3 hstrict
  refine ⟨?_, ?_⟩
  · intro i j _
    let Fi := F.filter (i ∈ ·)
    let Fni := F.filter (i ∉ ·)
    let Fj := F.filter (j ∈ ·)
    have hF := card_filter_add_card_filter_not (s := F) (p := (i ∈ ·))
    have hFi := card_filter_add_card_filter_not (s := Fi) (p := (j ∈ ·))
    have hFni := card_filter_add_card_filter_not (s := Fni) (p := (j ∈ ·))
    have hFj := card_filter_add_card_filter_not (s := Fj) (p := (i ∈ ·))
    have e11 : Fi.filter (j ∈ ·) = F.filter (fun A => i ∈ A ∧ j ∈ A) := by
      ext A; simp [Fi]; tauto
    have e10 : Fi.filter (j ∉ ·) = F.filter (fun A => i ∈ A ∧ j ∉ A) := by
      ext A; simp [Fi]; tauto
    have e01 : Fni.filter (j ∈ ·) = F.filter (fun A => i ∉ A ∧ j ∈ A) := by
      ext A; simp [Fni]; tauto
    have e00 : Fni.filter (j ∉ ·) = F.filter (fun A => i ∉ A ∧ j ∉ A) := by
      ext A; simp [Fni]; tauto
    have ej11 : Fj.filter (i ∈ ·) = F.filter (fun A => i ∈ A ∧ j ∈ A) := by
      ext A; simp [Fj]; tauto
    have ej01 : Fj.filter (i ∉ ·) = F.filter (fun A => i ∉ A ∧ j ∈ A) := by
      ext A; simp [Fj]; tauto
    rw [e11, e10] at hFi
    rw [e01, e00] at hFni
    rw [ej11, ej01] at hFj
    change Fi.card + Fni.card = F.card at hF
    have hsi : 2 * Fi.card < F.card := hstrict i
    have hsj : 2 * Fj.card < F.card := hstrict j
    omega
  · intro i
    let Ai := F.filter (i ∉ ·)
    let M := Ai.biUnion id
    have hpart := card_filter_add_card_filter_not (s := F) (p := (i ∈ ·))
    change (F.filter (i ∈ ·)).card + Ai.card = F.card at hpart
    have hsi := hstrict i
    have havoid : F.card < 2 * Ai.card := by omega
    have hAne : Ai.Nonempty := card_pos.mp (by omega)
    have hMF : M ∈ F := biUnion_mem huc (filter_subset _ _) hAne
    refine ⟨hMF, ?_⟩
    let P1 := M.powersetCard 1
    let P2 := M.powersetCard 2
    have hAsub : Ai ⊆ M.powerset := by
      intro X hX
      apply mem_powerset.mpr
      intro x hx
      exact mem_biUnion.mpr ⟨X, hX, hx⟩
    have hP1sub : P1 ⊆ M.powerset :=
      fun X hX => mem_powerset.mpr (mem_powersetCard.mp hX).1
    have hP2sub : P2 ⊆ M.powerset :=
      fun X hX => mem_powerset.mpr (mem_powersetCard.mp hX).1
    have hdisj1 : Disjoint Ai P1 := by
      rw [disjoint_left]
      intro X hXA hXP
      have hXF : X ∈ F := (mem_filter.mp hXA).1
      have hX1 : X.card = 1 := (mem_powersetCard.mp hXP).2
      have hX3 : 3 ≤ X.card := hmin3 X hXF (card_pos.mp (by omega))
      omega
    have hdisj2 : Disjoint (Ai ∪ P1) P2 := by
      rw [disjoint_left]
      intro X hXAP hXP2
      have hX2 : X.card = 2 := (mem_powersetCard.mp hXP2).2
      rcases mem_union.mp hXAP with hXA | hXP1
      · have hXF : X ∈ F := (mem_filter.mp hXA).1
        have hX3 : 3 ≤ X.card := hmin3 X hXF (card_pos.mp (by omega))
        omega
      · have hX1 : X.card = 1 := (mem_powersetCard.mp hXP1).2
        omega
    have hunion_sub : (Ai ∪ P1) ∪ P2 ⊆ M.powerset :=
      union_subset (union_subset hAsub hP1sub) hP2sub
    have hle : ((Ai ∪ P1) ∪ P2).card ≤ M.powerset.card := card_le_card hunion_sub
    rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
      card_powerset] at hle
    have hc1 : P1.card = M.card := by
      dsimp [P1]
      rw [card_powersetCard, Nat.choose_one_right]
    have hc2 : P2.card = Nat.choose M.card 2 := by
      dsimp [P2]
      rw [card_powersetCard]
    rw [hc1, hc2] at hle
    have hpow : 2 ^ (M.card + 1) = 2 * 2 ^ M.card := by
      rw [Nat.pow_succ]
      ring
    change F.card + 2 * M.card + 2 * Nat.choose M.card 2 < 2 ^ (M.card + 1)
    omega

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3.prove_h3
