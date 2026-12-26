import OMAStatements.S_mo_474895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_474895.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ H N hHN
    refine ⟨?_, ?_, fun hN x hx ↦ hN x (hHN hx)⟩
    · constructor
      · intro hH a ⟨n, hn, hna⟩
        obtain ⟨m, hm, hma⟩ := hH (n • a) hna
        exact ⟨m * n, Nat.mul_pos hm hn, by rw [mul_comm, mul_nsmul, hma]⟩
      · intro h x hx
        exact h x ⟨1, Nat.one_pos, by simpa using hx⟩
    · intro hH V _ _ φ x hx
      obtain ⟨n, hn, hnx⟩ := hH x hx
      have h0 : (n : ℚ) • φ x = 0 := by
        rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hnx, map_zero]
      have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      have := congrArg (fun v : V ↦ (n : ℚ)⁻¹ • v) h0
      simpa [smul_smul, inv_mul_cancel₀ hne] using this
  · intro A _ deg hdeg x hx
    have hx0 : x = 0 := hdeg (by rw [show deg x = 0 from hx, map_zero])
    exact ⟨1, Nat.one_pos, by simp [hx0]⟩
  · intro A _ H hfin x hx
    letI : Fintype H := Fintype.ofFinite H
    exact ⟨Fintype.card H, Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩,
      congrArg Subtype.val (card_nsmul_eq_zero (x := (⟨x, hx⟩ : H)))⟩
