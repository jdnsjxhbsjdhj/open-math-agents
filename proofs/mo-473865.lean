import OMAStatements.S_mo_473865
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473865.main := by
  constructor
  · intro p a b hp hab hle
    have h2 : 2 ≤ p := hp.two_le
    omega
  · intro K V _ _ _ _ n F hmono h0 htop
    have htel : ∀ m : ℕ, ∀ (hm : m ≤ n),
        ∑ i : Fin m, (Module.finrank K ↥(F ⟨i.val + 1, by omega⟩) -
          Module.finrank K ↥(F ⟨i.val, by omega⟩)) =
        Module.finrank K ↥(F ⟨m, by omega⟩) - Module.finrank K ↥(F ⟨0, by omega⟩) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Fin.sum_univ_castSucc]
        have h1 := ih (by omega)
        have hle1 : Module.finrank K ↥(F ⟨0, by omega⟩) ≤ Module.finrank K ↥(F ⟨k, by omega⟩) :=
          Submodule.finrank_mono (hmono (show (⟨0, _⟩ : Fin (n + 1)) ≤ ⟨k, _⟩ by simp [Fin.le_def]))
        have hle2 : Module.finrank K ↥(F ⟨k, by omega⟩) ≤ Module.finrank K ↥(F ⟨k + 1, by omega⟩) :=
          Submodule.finrank_mono (hmono (show (⟨k, _⟩ : Fin (n + 1)) ≤ ⟨k + 1, _⟩ by simp [Fin.le_def]))
        have hs : ∑ i : Fin k, (Module.finrank K ↥(F ⟨(Fin.castSucc i).val + 1, by omega⟩) -
            Module.finrank K ↥(F ⟨(Fin.castSucc i).val, by omega⟩)) =
            Module.finrank K ↥(F ⟨k, by omega⟩) - Module.finrank K ↥(F ⟨0, by omega⟩) := by
          simpa using h1
        rw [hs]
        change (Module.finrank K ↥(F ⟨k, _⟩) - Module.finrank K ↥(F ⟨0, _⟩)) +
          (Module.finrank K ↥(F ⟨k + 1, _⟩) - Module.finrank K ↥(F ⟨k, _⟩)) =
          Module.finrank K ↥(F ⟨k + 1, _⟩) - Module.finrank K ↥(F ⟨0, _⟩)
        omega
    have h := htel n le_rfl
    have hl : F ⟨n, by omega⟩ = ⊤ := htop
    have hz : F ⟨0, by omega⟩ = ⊥ := h0
    rw [hl, hz, finrank_top, finrank_bot, Nat.sub_zero] at h
    exact h
