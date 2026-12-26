import OMAStatements.S_mo_117692

open OMA.S_mo_117692

theorem OMA.solution : type_of% @OMA.S_mo_117692.main := by
  have twice_half (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      change 2 * ((n + 1) * (n + 1 + 1) / 2) = (n + 1) * (n + 1 + 1)
      rw [h]
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n d
    refine ⟨?_, by decide, by decide, Nat.mul_comm n d⟩
    cases n with
    | zero => rfl
    | succ n => simpa [Nat.succ_eq_add_one, Nat.mul_comm] using twice_half n
  · intros
    ring
  · intros
    ring
  · intro c1 c2
    dsimp [chernIdeal2]
    refine ⟨by ring, by ring, Prod.ext ?_ ?_⟩ <;> dsimp <;> ring
  · intros
    constructor <;> ring
  · refine ⟨by decide, by decide, by decide, ?_⟩
    intro d B _
    unfold hilb2Rank
    rw [Nat.mul_add, twice_half, Nat.mul_assoc]
  · have htwo : (2 : ZMod 2) = 0 := by decide
    refine ⟨?_, fun x => by rw [htwo, zero_mul], ?_⟩
    · intro K _ h E
      refine ⟨E / 2, ?_, ?_⟩
      · change 2 * (E / 2) = E
        rw [mul_comm, div_mul_cancel₀ _ h]
      · intro y hy
        apply mul_left_cancel₀ h
        rw [hy, mul_comm (2 : K), div_mul_cancel₀ _ h]
    · rintro ⟨x, hx⟩
      rw [htwo, zero_mul] at hx
      exact zero_ne_one hx
