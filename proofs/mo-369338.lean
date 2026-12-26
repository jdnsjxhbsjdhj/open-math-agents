import OMAStatements.S_mo_369338
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369338.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K M Q _ _ _ _ _ _ _ q hq
    have h1 : Module.finrank K (LinearMap.ker q) + Module.finrank K Q = Module.finrank K M := by
      have h := LinearMap.finrank_range_add_finrank_ker q
      rw [LinearMap.range_eq_top.mpr hq, finrank_top] at h
      omega
    refine ⟨h1, by omega, ⟨q.quotKerEquivOfSurjective hq⟩, ?_⟩
    refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    rw [Module.finrank_prod]
    exact h1.symm
  · intro k N h
    rw [Nat.sub_sub_self h, Nat.mul_comm]
  · intro v r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have h := Nat.choose_succ_succ (v + r + 1) r
      simp only [Nat.succ_eq_add_one] at h
      have e : v + (r + 1) = v + r + 1 := by omega
      rw [e, h]
