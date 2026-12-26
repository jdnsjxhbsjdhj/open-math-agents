import OMAStatements.S_mo_256231

open OMA.S_mo_256231

theorem OMA.solution : type_of% @OMA.S_mo_256231.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro P M X _ _ _ _ ev f he
    have h : MulAction.stabilizer P f ≤ MulAction.stabilizer P (ev f) := by
      intro g hg
      change g • f = f at hg
      change g • ev f = ev f
      rw [← he, hg]
    have hd : Nat.card (MulAction.orbit P (ev f)) ∣ Nat.card (MulAction.orbit P f) := by
      rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P (ev f)),
          Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P f)]
      exact Subgroup.index_dvd_of_le h
    letI : Finite (MulAction.orbit P f) :=
      Finite.of_injective _ (MulAction.orbitEquivQuotientStabilizer P f).injective
    letI : Nonempty (MulAction.orbit P f) := ⟨⟨f, MulAction.mem_orbit_self f⟩⟩
    exact ⟨h, hd, Nat.le_of_dvd Nat.card_pos hd⟩
  · intro K LP T TX _ _ _ _ _ _ _ _ _ _ a d
    have ha := a.finrank_range_add_finrank_ker
    let b : LinearMap.range a →ₗ[K] TX := d.comp (LinearMap.range a).subtype
    have hb := b.finrank_range_add_finrank_ker
    have hr : LinearMap.range b = LinearMap.range (d.comp a) := by
      ext y
      constructor
      · rintro ⟨⟨x, ⟨z, rfl⟩⟩, rfl⟩
        exact ⟨z, rfl⟩
      · rintro ⟨z, rfl⟩
        exact ⟨⟨a z, ⟨z, rfl⟩⟩, rfl⟩
    rw [hr] at hb
    refine ⟨ha, le_min (by omega) (Submodule.finrank_le _), by omega, ?_⟩
    have hk : LinearMap.ker b = ⊥ ↔ LinearMap.range a ⊓ LinearMap.ker d = ⊥ := by
      constructor
      · intro h
        apply le_antisymm _ bot_le
        intro x hx
        have hz : (⟨x, hx.1⟩ : LinearMap.range a) ∈ LinearMap.ker b := hx.2
        rw [h] at hz
        exact (Submodule.mem_bot K).mpr (congrArg Subtype.val ((Submodule.mem_bot K).mp hz))
      · intro h
        apply le_antisymm _ bot_le
        intro x hx
        have hz : (x : T) ∈ LinearMap.range a ⊓ LinearMap.ker d := ⟨x.property, hx⟩
        rw [h] at hz
        exact (Submodule.mem_bot K).mpr (Subtype.ext ((Submodule.mem_bot K).mp hz))
    rw [← hk, ← Submodule.finrank_eq_zero]
    omega
  · intro n k hn hk
    constructor
    · have hsum : k + (n-k) = n := by omega
      have hs : n ^ 2 = k ^ 2 + (n-k) ^ 2 + k * (n-k) + k * (n-k) := by
        conv_lhs => rw [← hsum]
        ring
      have hp : 0 < k ^ 2 + (n-k) ^ 2 + k * (n-k) := by
        by_cases h : k = 0
        · have h' : 0 < n-k := by omega
          positivity
        · have h' : 0 < k := Nat.pos_of_ne_zero h
          positivity
      omega
    · have he : n * (n + 1) = n * (n - 1) + 2 * n := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring
      have hs : n ^ 2 = n * (n - 1) + n := by nlinarith [he]
      have hd : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by omega
      have hm : (n * (n - 1)) % 2 = 0 := by
        rw [Nat.mul_mod]
        rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h
        · simp [h]
        · have h' : (n - 1) % 2 = 0 := by omega
          simp [h']
      omega
