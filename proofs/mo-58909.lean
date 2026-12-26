import OMAStatements.S_mo_58909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_58909.main := by
  intro X _ hN B hclosed hsub
  have hmul : ∀ m k, 1 ≤ m → B ((k + 1) * m) ⊆ B m := by
    intro m k hm
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul (k + 1) m]
      exact (hsub _ _ (Nat.mul_pos (Nat.succ_pos k) hm) hm).trans
        (Set.union_subset ih subset_rfl)
  have hiff : TopologicalSpace.NoetherianSpace X ↔
      WellFoundedLT (TopologicalSpace.Closeds X) :=
    (TopologicalSpace.noetherianSpace_TFAE X).out 0 1
  have hwf := hiff.mp hN
  obtain ⟨m0, hm0, hmin⟩ := (InvImage.wf (fun m => (⟨B m, hclosed m⟩ : TopologicalSpace.Closeds X))
    hwf.wf).has_min {m : ℕ | 1 ≤ m} ⟨1, le_refl 1⟩
  have heq : ∀ k, B ((k + 1) * m0) = B m0 := by
    intro k
    by_contra hne
    exact hmin ((k + 1) * m0) (Nat.mul_pos (Nat.succ_pos k) hm0)
      (lt_of_le_of_ne (hmul m0 k hm0) (fun h => hne (congrArg SetLike.coe h)))
  refine ⟨m0, hm0, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [heq k]
  ext x
  refine ⟨fun hx m hm => ?_, fun hx => hx m0 hm0⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hm0
  rw [← heq j, Nat.mul_comm] at hx
  exact hmul (j + 1) i hm hx
