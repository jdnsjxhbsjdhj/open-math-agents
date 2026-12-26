import OMAStatements.S_mo_285042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_285042.main := by
  intro K _ i A H B V F L D _ _ _ _ _ _ _ _ _ _ _ _ _ _
    j δ edge ev E W d q P Q hev hcop hF hB hL hq h0 hstep hedge hj
  obtain ⟨a, b, hab⟩ := hcop
  have hP (v : V) : P • v = 0 := by
    apply hev
    rw [map_smul, hF, map_zero]
  have hfix (v : V) : b • Q • v = v := by
    have h := congrArg (fun r : Polynomial K => r • v) hab
    simpa only [add_smul, mul_smul, hP, smul_zero, zero_add, one_smul] using h
  have hd (n : ℕ) (hn : n < i) : d n = 0 := by
    apply LinearMap.ext
    intro x
    have hx : b • Q • x = x := Subtype.ext (hfix x.val)
    obtain ⟨w, hw⟩ := hq n hn (d n x)
    have hw0 : Q • w = 0 := Subtype.ext (hL n hn w.val)
    calc
      d n x = d n (b • Q • x) := congrArg (d n) hx.symm
      _ = 0 := by rw [map_smul, map_smul, ← hw, ← map_smul, hw0, map_zero, smul_zero]
  have hs : Function.Surjective edge := by
    intro v
    apply (hedge v).mp
    suffices h : ∀ n ≤ i, v ∈ E n from h i le_rfl
    intro n hn
    induction n with
    | zero => rw [h0]; exact Submodule.mem_top
    | succ n ih =>
      apply (hstep n hn v).mpr
      exact ⟨ih (Nat.le_of_succ_le hn), by rw [hd n hn]; rfl⟩
  refine ⟨hd, hs, ?_⟩
  intro v
  obtain ⟨y, hy⟩ := hs v
  have hz : δ (b • Q • y) = 0 := by
    rw [map_smul, map_smul, hB, smul_zero]
  obtain ⟨x, hx⟩ := (hj _).mp hz
  exact ⟨x, by rw [LinearMap.comp_apply, hx, map_smul, map_smul, hy, hfix]⟩
