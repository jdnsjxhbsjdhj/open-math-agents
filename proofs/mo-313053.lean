import OMAStatements.S_mo_313053
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313053.main := by
  intro p m Y _ A _ T d ε a hd hε hT ha h0 hex
  classical
  let r : ∀ i, Y i → Y i := fun i y =>
    if Even i then T i y - y else ∑ k ∈ Finset.range p, (T i)^[k] y
  have hstep : ∀ i (y : Y i), ∃ z : Y (i + 1), (∃ w, d i w = r i y) → d i z = r i y := by
    intro i y
    by_cases h : ∃ w, d i w = r i y
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using hstep
  obtain ⟨y0, hy0⟩ := ha
  have hit : ∀ i k (y : Y (i + 1)), d i ((T (i + 1))^[k] y) = (T i)^[k] (d i y) := by
    intro i k y
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hd, ih]
  have hTN : ∀ i (y : Y i), T i (∑ k ∈ Finset.range p, (T i)^[k] y)
      - ∑ k ∈ Finset.range p, (T i)^[k] y = 0 := by
    intro i y
    rw [map_sum, ← Finset.sum_sub_distrib]
    simp only [← Function.iterate_succ_apply']
    rw [Finset.sum_range_sub (fun k => (T i)^[k] y), hT]
    simp
  have hNT : ∀ i (y : Y i), ∑ k ∈ Finset.range p, (T i)^[k] (T i y - y) = 0 := by
    intro i y
    simp only [iterate_map_sub, ← Function.iterate_succ_apply]
    rw [Finset.sum_range_sub (fun k => (T i)^[k] y), hT]
    simp
  let e : ∀ i, Y i := fun i => Nat.rec (motive := Y) y0 (fun i y => g i y) i
  refine ⟨e, hy0, ?_⟩
  intro i
  change i + 1 ≤ m → d i (g i (e i)) = r i (e i)
  induction i with
  | zero =>
    intro _
    apply hg
    apply h0
    simp [r, hε]
  | succ i ih =>
    intro hi
    have h1 : d i (e (i + 1)) = r i (e i) := ih (by omega)
    apply hg
    apply hex i (by omega)
    by_cases hev : Even i
    · have hn : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using hev
      simp only [r, if_neg hn, if_pos hev] at h1 ⊢
      rw [map_sum]
      simp only [hit, h1]
      exact hNT i (e i)
    · have hn : Even (i + 1) := by simpa [Nat.even_add_one] using hev
      simp only [r, if_pos hn, if_neg hev] at h1 ⊢
      rw [map_sub, hd, h1]
      exact hTN i (e i)
