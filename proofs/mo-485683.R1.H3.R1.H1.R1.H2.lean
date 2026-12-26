import OMAReductions.R_mo_485683_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_mo_485683_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_mo_485683_R1_H3_R1_H1_R1.H2 := by
  intro B _ a ha
  classical
  let grid (n : ℕ) (k : ℤ) : ℚ := (k : ℚ) / (n.factorial : ℚ)
  have hstep (n : ℕ) (k : ℤ) :
      grid (n + 1) (k * ((n + 1 : ℕ) : ℤ)) = grid n k ∧
      a (n + 1) ^ (k * ((n + 1 : ℕ) : ℤ)) = a n ^ k := by
    refine ⟨grid_succ n k, ?_⟩
    rw [zpow_mul', zpow_natCast, ha]
  have hlift (n m : ℕ) (hnm : n ≤ m) (k : ℤ) :
      ∃ l : ℤ, grid m l = grid n k ∧ a m ^ l = a n ^ k := by
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨k, rfl, rfl⟩
    | succ m _ ih =>
      obtain ⟨l, hgrid, hpow⟩ := ih
      exact ⟨l * ((m + 1 : ℕ) : ℤ), (hstep m l).1.trans hgrid, (hstep m l).2.trans hpow⟩
  have hinj (n : ℕ) : Function.Injective (grid n) := by
    intro k l h
    have hne : (n.factorial : ℚ) ≠ 0 := by positivity
    have hc : (k : ℚ) = (l : ℚ) := (div_left_inj' hne).mp h
    exact_mod_cast hc
  have heq {n m : ℕ} {k l : ℤ} (h : grid n k = grid m l) : a n ^ k = a m ^ l := by
    obtain ⟨i, hi, hip⟩ := hlift n (max n m) (le_max_left _ _) k
    obtain ⟨j, hj, hjp⟩ := hlift m (max n m) (le_max_right _ _) l
    rw [← hip, ← hjp, hinj _ (hi.trans (h.trans hj.symm))]
  let f (q : ℚ) : B := a (grid_exists q).choose ^ (grid_exists q).choose_spec.choose
  have hf (q : ℚ) (n : ℕ) (k : ℤ) (h : q = grid n k) : f q = a n ^ k :=
    heq ((grid_exists q).choose_spec.choose_spec.symm.trans h)
  refine ⟨{
    toFun := fun q => f q.toAdd
    map_one' := ?_
    map_mul' := ?_ }, fun n k => hf _ n k rfl⟩
  · change f 0 = 1
    rw [hf 0 0 0 (by simp [grid]), zpow_zero]
  · intro p q
    change f (p.toAdd + q.toAdd) = f p.toAdd * f q.toAdd
    obtain ⟨n, k, hp⟩ := grid_exists p.toAdd
    obtain ⟨m, l, hq⟩ := grid_exists q.toAdd
    obtain ⟨i, hi, _⟩ := hlift n (max n m) (le_max_left _ _) k
    obtain ⟨j, hj, _⟩ := hlift m (max n m) (le_max_right _ _) l
    rw [hf _ _ _ (hp.trans hi.symm), hf _ _ _ (hq.trans hj.symm), ← zpow_add]
    apply hf _ (max n m) (i + j)
    rw [hp, hq]
    change grid n k + grid m l = grid (max n m) (i + j)
    rw [← hi, ← hj]
    simp only [grid, Int.cast_add, add_div]
