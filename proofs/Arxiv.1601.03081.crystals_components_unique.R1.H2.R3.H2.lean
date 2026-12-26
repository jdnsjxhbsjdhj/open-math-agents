import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3
import Mathlib

/-! Kernel check of recurrence products through one million. -/
-- Credit: @bigdegenenergy

open OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3

private def row (r i : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
    (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i

private def small (r i : ℕ) : ℕ := 2*(row r i).1 - 1

private def large (r i : ℕ) : ℕ := 2*((row r i).1 + (row r i).2) - 1

private def value (r i : ℕ) : ℕ := small r i * large r i

private def cutoff (r : ℕ) : ℕ :=
  if r = 0 then 20 else if r = 1 then 4 else if r < 4 then 3 else if r < 10 then 2 else 1

private def entries (k : ℕ) : List (ℕ × ℕ) :=
  ((List.range 60).flatMap fun r => (List.range (cutoff r)).map fun i => (r,i)).filter
    (fun p => value p.1 p.2 % 8 == k)

private theorem cutoff_bound (r : ℕ) : 1000000 < value r (cutoff r) := by
  by_cases h : r < 10
  · interval_cases r <;> decide +kernel
  · have hr : 10 ≤ r := by omega
    have hc : cutoff r = 1 := by simp [cutoff, show r ≠ 0 by omega, show r ≠ 1 by omega, show ¬ r < 4 by omega, h]
    rw [hc]
    exact lt_of_lt_of_le (show 1000000 < value 10 1 by decide +kernel)
      ((value_param_lt 1).monotone hr)

private theorem mem_entries {r i : ℕ} (h : value r i ≤ 1000000) :
    (r,i) ∈ entries (value r i % 8) := by
  have hr : r < 60 := by
    by_contra! le
    have mono : value 60 0 ≤ value r i := ((value_param_lt 0).monotone le).trans ((value_index_lt r).monotone (Nat.zero_le i))
    have gt : 1000000 < value 60 0 := by decide +kernel
    omega
  have hi : i < cutoff r := by
    by_contra! le
    have mono : value r (cutoff r) ≤ value r i := (value_index_lt r).monotone le
    have gt := cutoff_bound r
    omega
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩, by simp⟩
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem cert0 : ((entries 0).map fun p => value p.1 p.2).Nodup := by decide +kernel
private theorem cert1 : ((entries 1).map fun p => value p.1 p.2).Nodup := by decide +kernel
private theorem cert2 : ((entries 2).map fun p => value p.1 p.2).Nodup := by decide +kernel
private theorem cert3 : ((entries 3).map fun p => value p.1 p.2).Nodup := by decide +kernel
private theorem cert4 : ((entries 4).map fun p => value p.1 p.2).Nodup := by decide +kernel
private theorem cert5 : ((entries 5).map fun p => value p.1 p.2).Nodup := by decide +kernel
private theorem cert6 : ((entries 6).map fun p => value p.1 p.2).Nodup := by decide +kernel
private theorem cert7 : ((entries 7).map fun p => value p.1 p.2).Nodup := by decide +kernel

private theorem entries_nodup (k : ℕ) (hk : k < 8) :
    ((entries k).map fun p => value p.1 p.2).Nodup := by
  interval_cases k <;>
    first | exact cert0 | exact cert1 | exact cert2 | exact cert3 |
      exact cert4 | exact cert5 | exact cert6 | exact cert7

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.H2 := by
  change ∀ r s i j : ℕ, value r i ≤ 1000000 → value r i = value s j → r = s ∧ i = j
  intro r s i j h equal
  have first := mem_entries h
  have second := mem_entries (r := s) (i := j) (equal ▸ h)
  rw [← equal] at second
  have cert := entries_nodup (value r i % 8) (Nat.mod_lt _ (by decide))
  have idx : (r,i) = (s,j) := List.inj_on_of_nodup_map cert first second equal
  exact Prod.mk.inj idx
