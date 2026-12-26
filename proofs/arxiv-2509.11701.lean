import OMAStatements.S_arxiv_2509_11701
import Mathlib

open OMA.S_arxiv_2509_11701

/-- Explicit genus-2 combinatorial counterexample:
- Each side has 2 pairs of pants (`Fin 2`) and 3 essential disks (`Fin 3`).
- Disk `d` on side `V` misses cuff `d` of pants `0` (and no cuff of pants `1`).
- Disk `e` on side `W` misses cuff `e` of pants `0` (and no cuff of pants `1`).
- On pants pair `(0, 0)`, all 9 rectangle types are present except `(0, 0)`.
- Because the missing rectangle type `(0, 0)` is only needed if `d = 0` and `e = 0`
  were disjoint, we make `d = 0` and `e = 0` still meet (via pants `1` / a wave),
  so all disk pairs meet (`StronglyIrreducible`) while `hasRect 0 0 0 0` fails. -/
private def counterModel : PantsRectModel where
  P := Fin 2
  Q := Fin 2
  DiskV := Fin 3
  DiskW := Fin 3
  hasRect := fun p q i j => ¬ (p = 0 ∧ q = 0 ∧ i = 0 ∧ j = 0)
  meets := fun _ _ => True
  missesV := fun d p i => p = 0 ∧ d = i
  missesW := fun e q j => q = 0 ∧ e = j
  rect_forces_meet := fun _ _ _ _ _ _ _ _ _ => trivial
  disjoint_has_missed_cuffs := fun _ _ h => False.elim (h trivial)

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_11701.main := by
  refine ⟨?_, ⟨counterModel, rfl, rfl, rfl, rfl, ?_, ?_⟩⟩
  · intro M hrect d e
    by_contra hnot
    obtain ⟨p, q, i, j, hmv, hmw⟩ := M.disjoint_has_missed_cuffs d e hnot
    exact hnot (M.rect_forces_meet d e p q i j hmv hmw (hrect p q i j))
  · intro _ _
    trivial
  · intro hrect
    have h00 := hrect (0 : Fin 2) (0 : Fin 2) (0 : Fin 3) (0 : Fin 3)
    exact h00 ⟨rfl, rfl, rfl, rfl⟩

