import OMAStatements.S_mo_433367

theorem OMA.solution : type_of% @OMA.S_mo_433367.main := by
  refine ⟨?_, ?_⟩
  · intro ℓ A _
    refine ⟨⟨fun _ => by simp, fun _ => by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      exact ⟨fun n => by simp [smul_add, hx.1 n, hy.1 n],
             fun n => by simp [smul_add, hx.2 n, hy.2 n]⟩
    · intro x hx
      exact ⟨fun n => by simp [hx.1 n], fun n => by simp [hx.2 n]⟩
    · intro x hx
      have h0 := hx.1 0
      simpa using h0
    · intro x hx n k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc, pow_succ, mul_smul, hx.2 (n + k), ih]
    · intro x hx h0
      funext n
      rw [← hx.2 n]
      exact congr_fun h0 (n + 1)
  · intro K Ω T _ _ _ _ _ _ _ P hL hR
    have hPinj : Function.Injective P := by
      rw [injective_iff_map_eq_zero]
      intro ω hω
      exact hL ω (fun t => by rw [hω]; rfl)
    have hQinj : Function.Injective P.flip := by
      rw [injective_iff_map_eq_zero]
      intro t ht
      exact hR t (fun ω => LinearMap.congr_fun ht ω)
    have h1 : Module.finrank K Ω ≤ Module.finrank K T := by
      calc Module.finrank K Ω ≤ Module.finrank K (Module.Dual K T) :=
            LinearMap.finrank_le_finrank_of_injective hPinj
        _ = Module.finrank K T := Subspace.dual_finrank_eq
    have h2 : Module.finrank K T ≤ Module.finrank K Ω := by
      calc Module.finrank K T ≤ Module.finrank K (Module.Dual K Ω) :=
            LinearMap.finrank_le_finrank_of_injective hQinj
        _ = Module.finrank K Ω := Subspace.dual_finrank_eq
    have hdim : Module.finrank K Ω = Module.finrank K T := le_antisymm h1 h2
    have hdimDual : Module.finrank K Ω = Module.finrank K (Module.Dual K T) := by
      rw [Subspace.dual_finrank_eq, hdim]
    have hPsurj : Function.Surjective P :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimDual).mp hPinj
    exact ⟨⟨LinearEquiv.ofBijective P ⟨hPinj, hPsurj⟩⟩, hdim⟩
