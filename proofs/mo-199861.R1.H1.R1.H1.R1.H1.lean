import OMAReductions.R_mo_199861_R1_H1_R1_H1_R1

-- Step mo-199861.R1.H1.R1.H1.R1.H1
-- Credit: @sturdy4days

/-!
The symmetry test is from @Eloitor's PR #266586. Board note #2431304
reports much longer numerical simulations. Here we give a finite Lean
certificate for the east-facing cylinder in @UlteriorAI's PR #110525,
using Sudharsan Rajendiran's definitions. Four fixed pairs of cells
witness failure of half-turn symmetry at every positive time through
300, the cutoff in @walterreade's receipt 141546. Each of the four
pairs is necessary within this sample. No condition on the ant's
heading or position is needed.
-/

namespace CylinderPairs

open OMA.S_mo_199861

abbrev Cell := ZMod 0 × ZMod 6

def sample : List Cell := [(1,0), (0,2), (0,0), (0,5)]

private def differs (s : St 0) : Bool :=
  sample.any fun q => s.black ((-1, 0) - q) != s.black q

private def scan : ℕ → St 0 → Bool
  | 0, _ => true
  | n + 1, s => differs (step s) && scan n (step s)

private theorem scan_spec (n : ℕ) (s : St 0) (h : scan n s = true)
    (j : ℕ) (hj : j < n) : differs (step^[j + 1] s) = true := by
  induction n generalizing s j with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ j => exact ih (step s) h.2 j (by omega)

set_option maxRecDepth 8192 in
private theorem checked : scan 300 (st 0 (1, 0) 0) = true := by
  decide +kernel

/-- The same four pairs distinguish the board from its half-turn throughout. -/
theorem witness {t : ℕ} (h : 0 < t) (ht : t ≤ 300) :
    ∃ q ∈ sample, (st 0 (1, 0) t).black ((-1,0) - q) ≠ (st 0 (1, 0) t).black q := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have hd := scan_spec _ _ checked j (by omega)
  change differs (st 0 (1,0) (j+1)) = true at hd
  simpa only [differs, List.any_eq_true, bne_iff_ne] using hd

/-- At times 11, 54, 1 and 4 respectively, only the corresponding pair
from the sample detects the asymmetry. -/
theorem oneAtATime :
    ([11, 54, 1, 4].map fun t =>
      sample.filter fun q =>
        (st 0 (1, 0) t).black ((-1,0) - q) != (st 0 (1, 0) t).black q) =
    sample.map (fun q => [q]) := by
  decide +kernel

end CylinderPairs

theorem OMA.solution : OMA.R_mo_199861_R1_H1_R1_H1_R1.H1 := by
  intro t ht symm
  by_cases h : t = 0
  · subst t
    exact fun _ => rfl
  · obtain ⟨q, _, hq⟩ := CylinderPairs.witness (by omega : 0 < t) ht
    exact (hq (symm q)).elim
