import OMAStatements.S_mo_348321
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_348321.main := by
  constructor
  · intro A B _ _ f
    let T : AddSubgroup A :=
      { carrier := {a : A | ∃ n : ℕ, 1 ≤ n ∧ n • a = 0}
        zero_mem' := ⟨1, le_rfl, smul_zero 1⟩
        neg_mem' := by
          rintro a ⟨n, hn, ha⟩
          exact ⟨n, hn, by rw [smul_neg, ha, neg_zero]⟩
        add_mem' := by
          rintro a b ⟨n₁, h1, ha⟩ ⟨n₂, h2, hb⟩
          refine ⟨n₁ * n₂, Nat.mul_pos h1 h2, ?_⟩
          rw [nsmul_add]
          have ha' : (n₁ * n₂) • a = 0 := by rw [mul_comm, mul_smul, ha, smul_zero]
          have hb' : (n₁ * n₂) • b = 0 := by rw [mul_smul, hb, smul_zero]
          rw [ha', hb', add_zero] }
    refine ⟨T, fun _ ↦ Iff.rfl, ?_, ?_⟩
    · rintro b ⟨n, hn, hb⟩
      exact ⟨n, hn, by rw [← map_nsmul, hb, map_zero]⟩
    · rintro ⟨m, hm, hall⟩ a ⟨b, rfl⟩
      exact ⟨m, hm, hall b⟩
  · intro h30 h21 h12 h03 b3 h3 h2 hb
    omega
