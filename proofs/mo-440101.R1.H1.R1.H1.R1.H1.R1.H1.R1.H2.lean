import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter in
theorem OMA.solution : OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro B size bound
  let u := Filter.hyperfilter ℕ
  let entry (N i : ℕ) : Fin (B i + 1) :=
    if h : i ≤ N then
      ⟨size N ⟨i, Nat.lt_succ_of_le h⟩, Nat.lt_succ_of_le (bound N _)⟩
    else ⟨0, Nat.zero_lt_succ _⟩
  have fiber (i : ℕ) : ∃ a : Fin (B i + 1), ∀ᶠ N in (u : Filter ℕ), entry N i = a := by
    obtain ⟨a, ha⟩ := (u.map (fun N => entry N i)).eq_pure_of_finite
    refine ⟨a, ?_⟩
    change ∀ᶠ y in ((u.map fun N => entry N i) : Filter (Fin (B i + 1))), y = a
    rw [ha]
    simp
  choose a ha using fiber
  refine ⟨fun i => (a i).val, fun n => ?_⟩
  have hprefix : ∀ᶠ N in (u : Filter ℕ), ∀ i : Fin (n + 1), entry N i = a i :=
    Filter.eventually_all.mpr fun i => ha i
  have hlarge : ∀ᶠ N in (u : Filter ℕ), n ≤ N :=
    (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
      (Filter.eventually_ge_atTop n)
  obtain ⟨N, hEq, hN⟩ := (hprefix.and hlarge).exists
  refine ⟨N, hN, fun i => ?_⟩
  have hi : i.val ≤ N := (Nat.le_of_lt_succ i.isLt).trans hN
  have hv := congrArg Fin.val (hEq i)
  change size N ⟨i.val, Nat.lt_succ_of_le hi⟩ = (a i).val
  simpa only [entry, dif_pos hi] using hv
