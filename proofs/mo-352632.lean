import OMAStatements.S_mo_352632

open OMA.S_mo_352632

theorem OMA.solution : type_of% @OMA.S_mo_352632.main := by
  intro G _ _ k h m n hm hmn
  let S (d : ℕ) (hd : k 1 ≤ d) : Subgroup G :=
    { carrier := {x | k x ≤ d}
      one_mem' := hd
      mul_mem' := fun {x y} hx hy => (h x y).trans (max_le hx hy)
      inv_mem' := by
        intro x hx
        change k x ≤ d at hx
        change k x⁻¹ ≤ d
        have hp : ∀ r : ℕ, k (x^r) ≤ d := by
          intro r
          induction r with
          | zero => simpa using hd
          | succ r ih => rw [pow_succ]; exact (h _ _).trans (max_le ih hx)
        have e : x^(orderOf x - 1) = x⁻¹ := by
          apply mul_right_cancel (b := x)
          rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one, inv_mul_cancel]
        rw [← e]
        exact hp _ }
  have le : S m hm ≤ S n (hm.trans hmn) := fun _ hx => le_trans (show k _ ≤ m from hx) hmn
  exact ⟨Subgroup.card_dvd_of_le le, (S n (hm.trans hmn)).card_subgroup_dvd_card⟩
