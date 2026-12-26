import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1

/-! Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_tree)

private def tree2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 4,
    reject 4,
    reject 4,
    branch [
    reject 4,
    reject 4,
    reject 4,
    color 0x9a2056598473a43851964796a487a652065a84276521371140230,
    reject 12,
    reject 12,
    reject 12,
    color 0x570569694a23a196503838794428096577261a545621371140230],
    reject 16,
    reject 16,
    reject 16,
    branch [
    reject 16,
    reject 16,
    reject 16,
    color 0x28667526897a970a1284a52797498a0364798a356534311140320,
    color 0x1a08698639459486735a5a6434792a680a5894216521321410230],
    branch [
    reject 24,
    reject 24,
    reject 24,
    reject 24,
    color 0x70a241984657196a0873837657490628557816246535231140230],
    reject 24,
    reject 24,
    reject 24,
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 4,
    reject 4,
    reject 4,
    branch [
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4],
    reject 16,
    reject 16,
    reject 16,
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 16,
    reject 16],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    branch [
    ]],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240 : Classical.choose (branch_goal 5 [44, 2240]) :=
  from_hybrid_tree 5 [44, 2240] tree2240 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1.H3 := by
  apply (Classical.choose_spec (cover_goal 5 [44] [2240])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_goal 5 [44, 2240])).mp certify2240 ht
