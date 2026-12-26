import OMAStatements.S_mo_496423
import Mathlib

open OMA.S_mo_496423

theorem OMA.solution : type_of% @OMA.S_mo_496423.main := by
  refine ⟨?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro V H2 _ _ _ _ _ _ B Q H c1 hsym hHpos hneg hpres
    have hhit : ∀ D : V, B D D * B H H ≤ (B D H) ^ 2 ∧
        (B D D * B H H = (B D H) ^ 2 ↔ ∃ t : ℚ, D = t • H) := by
      intro D
      let w : V := B H H • D - B D H • H
      have hw_orth : B H w = 0 := by
        simp only [w, map_sub, map_smul, smul_eq_mul, hsym H D]
        ring
      have hw_sq : B w w = B H H * (B D D * B H H - (B D H) ^ 2) := by
        simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, hsym H D]
        ring
      have hle0 : B w w ≤ 0 := by
        by_cases hw0 : w = 0
        · rw [hw0, map_zero]
        · exact (hneg w hw_orth hw0).le
      refine ⟨by nlinarith, ?_, ?_⟩
      · intro heq
        have hw_sq0 : B w w = 0 := by rw [hw_sq, heq, sub_self, mul_zero]
        have hw0 : w = 0 := by
          by_contra hne
          exact ne_of_lt (hneg w hw_orth hne) hw_sq0
        refine ⟨(B H H)⁻¹ * B D H, ?_⟩
        have h1 : B H H • D = B D H • H := sub_eq_zero.mp hw0
        have h2 := congrArg (fun x => (B H H)⁻¹ • x) h1
        simp only [smul_smul, inv_mul_cancel₀ hHpos.ne', one_smul] at h2
        exact h2
      · rintro ⟨t, rfl⟩
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
    have hnondeg : ∀ v : V, (∀ w : V, B v w = 0) → v = 0 := by
      intro v hv
      have horth : B H v = 0 := by rw [hsym H v]; exact hv H
      by_contra hne
      exact ne_of_lt (hneg v horth hne) (hv v)
    have hinj : Function.Injective c1 := by
      intro x y hxy
      apply sub_eq_zero.mp
      apply hnondeg
      intro w
      rw [← hpres (x - y) w, map_sub, hxy, sub_self, map_zero, LinearMap.zero_apply]
    have hrank : Module.finrank ℚ V ≤ Module.finrank ℚ H2 :=
      LinearMap.finrank_le_finrank_of_injective hinj
    exact ⟨hhit, hnondeg, hinj, hrank⟩
  · intro x y
    dsimp [minkPair]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro i _; ring
  · simp [minkPair]
  · intro v horth hne
    have hv0 : v 0 = 0 := by
      simpa [minkPair] using horth
    have hsum_pos : 0 < ∑ i : Fin 21, v i.succ * v i.succ := by
      have hex : ∃ i : Fin 21, v i.succ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        funext k
        refine Fin.cases ?_ (fun i => hall i) k
        exact hv0
      obtain ⟨i0, hi0⟩ := hex
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i.succ))
        ⟨i0, Finset.mem_univ _, mul_self_pos.mpr hi0⟩
    change v 0 * v 0 - ∑ i : Fin 21, v i.succ * v i.succ < 0
    rw [hv0, mul_zero, zero_sub]
    linarith
  · exact Module.finrank_fin_fun ℚ
  · rw [Module.finrank_fin_fun ℚ]; omega
