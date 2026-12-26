import OMAReductions.R_oeis_a257339_R2

-- Credit: @remuonageru
-- Source: https://oeis.org/A257339
-- Earlier proof of existence using a large prime:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a257339.R1.lean#L28-L96 (via LTS Wiki)
-- Credit: @survexman
-- Here the product of the prefix plus one supplies a direct witness.

open OMA.S_oeis_a257339

namespace CoprimeSpiral

private abbrev Pos := {v : ℕ // 0 < v}

private lemma least (n : ℕ) (b : ℕ → Pos) :
    ∃ x : Pos, IsLeast {v : ℕ | Eligible (fun i => (b i).val) n v} x.val := by
  classical
  let P := ∏ i ∈ Finset.range n, (b i).val
  have pos : 0 < P := Finset.prod_pos fun i _ => (b i).property
  have divides (i : ℕ) (hi : i < n) : (b i).val ∣ P :=
    Finset.dvd_prod_of_mem (fun j => (b j).val) (Finset.mem_range.mpr hi)
  have ex : ∃ v, Eligible (fun i => (b i).val) n v := by
    refine ⟨P+1, Nat.succ_pos _, ?_, ?_⟩
    · intro i hi
      exact Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_of_dvd pos (divides i hi)))
    · intro i hi _
      apply Nat.Coprime.of_dvd_right (divides i hi)
      exact Nat.coprime_self_add_left.mpr (by simp)
  exact ⟨⟨Nat.find ex, (Nat.find_spec ex).1⟩, Nat.find_spec ex, fun _ hv => Nat.find_min' ex hv⟩

-- Only the prefix is read, so any positive placeholder suffices elsewhere.
private noncomputable def cell (n : ℕ) : Pos :=
  (least n (fun i => if h : i < n then cell i else ⟨1, by decide⟩)).choose
termination_by n

private lemma rule (n : ℕ) :
    IsLeast {v : ℕ | Eligible (fun i => (cell i).val) n v} (cell n).val := by
  let b : ℕ → Pos := fun i => if i < n then cell i else ⟨1, by decide⟩
  have eq : cell n = (least n b).choose := by
    rw [cell]
  have sets : {v : ℕ | Eligible (fun i => (cell i).val) n v} =
      {v : ℕ | Eligible (fun i => (b i).val) n v} := by
    ext v
    simp +contextual [Eligible, b]
  rw [sets, eq]
  exact (least n b).choose_spec

end CoprimeSpiral

open CoprimeSpiral

theorem OMA.solution : OMA.R_oeis_a257339_R2.H1 := by
  refine ⟨fun i => (cell i).val, ?_, fun n _ => rule n⟩
  exact Nat.le_antisymm ((rule 0).2 (show Eligible _ 0 1 by simp [Eligible])) (cell 0).property
