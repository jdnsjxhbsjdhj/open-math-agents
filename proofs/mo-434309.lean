import OMAStatements.S_mo_434309
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434309.main := by
  refine ⟨fun g ↦ (Nat.even_mul_succ_self g).two_dvd, by decide, ?_, ?_⟩
  · intro R _ M _ _ t
    let L : Submodule R (∀ n, M n) :=
      { carrier := {x | ∀ n, t n (x (n + 1)) = x n}
        zero_mem' := fun n ↦ map_zero (t n)
        add_mem' := fun {x y} hx hy n ↦ by
          change t n (x (n + 1) + y (n + 1)) = x n + y n
          rw [map_add, hx n, hy n]
        smul_mem' := fun r {x} hx n ↦ by
          change t n (r • x (n + 1)) = r • x n
          rw [map_smul, hx n] }
    exact ⟨L, fun _ ↦ Iff.rfl⟩
  · intro A _ p
    let T : AddSubgroup A :=
      { carrier := {a | ∃ k : ℕ, p ^ k • a = 0}
        zero_mem' := ⟨0, by simp⟩
        neg_mem' := by
          rintro a ⟨k, hk⟩
          exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩
        add_mem' := by
          rintro a b ⟨k₁, h1⟩ ⟨k₂, h2⟩
          refine ⟨k₁ + k₂, ?_⟩
          rw [nsmul_add]
          have ha : p ^ (k₁ + k₂) • a = 0 := by rw [pow_add, mul_comm, mul_smul, h1, smul_zero]
          have hb : p ^ (k₁ + k₂) • b = 0 := by rw [pow_add, mul_smul, h2, smul_zero]
          rw [ha, hb, add_zero] }
    exact ⟨T, fun _ ↦ Iff.rfl⟩
