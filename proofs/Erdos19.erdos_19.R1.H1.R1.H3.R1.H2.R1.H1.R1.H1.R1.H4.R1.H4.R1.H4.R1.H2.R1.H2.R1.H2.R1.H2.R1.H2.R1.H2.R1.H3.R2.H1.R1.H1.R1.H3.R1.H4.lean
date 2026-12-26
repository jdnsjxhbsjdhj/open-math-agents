import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1

/-! Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_tree)

private def tree2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    color 0x794a3193a8528a93106764985a259078487a92455632751140230],
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 11],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4],
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 15,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688 : Classical.choose (branch_goal 5 [44, 2688]) :=
  from_hybrid_tree 5 [44, 2688] tree2688 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1.H4 := by
  apply (Classical.choose_spec (cover_goal 5 [44] [2688])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_goal 5 [44, 2688])).mp certify2688 ht
