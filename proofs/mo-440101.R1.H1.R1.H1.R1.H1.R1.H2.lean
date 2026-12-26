import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! A cofinite ultrafilter selects a compatible assignment from finite prefixes. -/

-- Credit: @bigdegenenergy

open Filter in
theorem OMA.solution : OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro F hfinite P h
  choose table hprefix using h
  let x (N i : ℕ) : F i :=
    if hi : i ≤ N then table N ⟨i, Nat.lt_succ_of_le hi⟩ else table i (Fin.last i)
  have hx (N n : ℕ) (hn : n ≤ N) : P n (fun i => x N i) := by
    have he : (fun i : Fin (n + 1) => x N i) =
        (fun i => table N (Fin.castLE (Nat.succ_le_succ hn) i)) := by
      funext i
      exact dif_pos ((Nat.le_of_lt_succ i.isLt).trans hn)
    rw [he]
    exact hprefix N n hn
  let u := Filter.hyperfilter ℕ
  have fiber (i : ℕ) : ∃ a : F i, ∀ᶠ N in (u : Filter ℕ), x N i = a := by
    obtain ⟨a, ha⟩ := (u.map (fun N => x N i)).eq_pure_of_finite
    refine ⟨a, ?_⟩
    change ∀ᶠ y in ((u.map fun N => x N i) : Filter (F i)), y = a
    rw [ha]
    simp
  choose y hy using fiber
  refine ⟨y, fun n => ?_⟩
  have hagree : ∀ᶠ N in (u : Filter ℕ), ∀ i : Fin (n + 1), x N i = y i :=
    Filter.eventually_all.mpr fun i => hy i
  have hlarge : ∀ᶠ N in (u : Filter ℕ), n ≤ N :=
    (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
      (Filter.eventually_ge_atTop n)
  obtain ⟨N, hagrees, hN⟩ := (hagree.and hlarge).exists
  exact (funext hagrees : (fun i : Fin (n + 1) => x N i) = fun i : Fin (n + 1) => y i) ▸ hx N n hN
