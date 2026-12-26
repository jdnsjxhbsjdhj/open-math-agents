import OMAStatements.S_mo_396881

/-!
Source: https://mathoverflow.net/questions/396881
Credit: @Kay0k1

Normalized integral cochains of the ordered interval. The Alexander–Whitney
product has a two-sided unit, obeys Leibniz and admits an explicit bilinear
homotopy from multiplication to graded opposite multiplication in total
degree one. The final witness detects failure of strict commutativity.
Only the first coherence is treated, without a spectrum construction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_396881.main := by
  refine ⟨fun x y => -(x*y), ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simp
  · intro a b
    dsimp
    ring
  · intro x y z
    constructor <;> ring
  · intro a x
    constructor <;> dsimp <;> ring
  · exact ⟨(0,1), 1, by decide⟩
