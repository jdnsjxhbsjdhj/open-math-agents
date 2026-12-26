import OMAStatements.S_mo_464089
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_464089.main := by
  intro V W _ _ _ _ _ _ ks hdim hinj n R hR
  have hsurj : Function.Surjective ks :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  constructor
  · intro x y hxy
    have key : ∀ (k : ℕ) (i : Fin n), i.val = k → x i = y i := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro i hi
        have h1 : R x i = R y i :=
          hR i x y (fun j hj => ih j.val (by rw [← hi]; exact hj) j rfl)
        have h2 : ks (x i) + R x i = ks (y i) + R y i := congrFun hxy i
        rw [h1] at h2
        exact hinj (add_right_cancel h2)
    funext i
    exact key i.val i rfl
  · intro w
    have key : ∀ k : ℕ, ∃ x : Fin n → V, ∀ i : Fin n, i.val < k → ks (x i) + R x i = w i := by
      intro k
      induction k with
      | zero => exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      | succ k ih =>
        obtain ⟨x, hx⟩ := ih
        choose g hg using hsurj
        refine ⟨fun i => g (w i - R x i), fun i hi => ?_⟩
        have h1 : R (fun i => g (w i - R x i)) i = R x i := by
          apply hR
          intro j hj
          apply hinj
          have hj' : j.val < i.val := hj
          rw [hg, ← hx j (by omega)]
          exact add_sub_cancel_right _ _
        rw [h1]
        simp only [hg]
        exact sub_add_cancel _ _
    obtain ⟨x, hx⟩ := key n
    exact ⟨x, funext fun i => hx i i.isLt⟩
