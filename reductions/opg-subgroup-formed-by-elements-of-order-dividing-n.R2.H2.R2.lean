import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2

-- Reduction opg-subgroup-formed-by-elements-of-order-dividing-n.R2.H2.R2 of step opg-subgroup-formed-by-elements-of-order-dividing-n.R2.H2
-- Credit: @MacChan1203

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R2

/-- Each root preserves strictly more than two thirds of the roots. -/
def H1 : Prop := ∀ (G : Type) [Group G] [Fintype G] (n : ℕ),
    ¬ (∀ a b : G, a * b = b * a) → 0 < n → n ∣ Fintype.card G →
    {x : G | x ^ n = 1}.ncard = n → ∀ g : G, g ^ n = 1 →
    2 * n < 3 * {x : G | x ^ n = 1 ∧ (g * x) ^ n = 1}.ncard

/-- A nonroot occurs as a quotient of roots in at most n/3 ordered ways. -/
def H2 : Prop := ∀ (G : Type) [Group G] [Fintype G] (n : ℕ),
    ¬ (∀ a b : G, a * b = b * a) → 0 < n → n ∣ Fintype.card G →
    {x : G | x ^ n = 1}.ncard = n → ∀ g : G, g ^ n ≠ 1 →
    3 * {x : G | x ^ n = 1 ∧ (g * x) ^ n = 1}.ncard ≤ n

/-- Subadditivity of the number of points lost by translation.
Intersect the inputs surviving a with the outputs surviving b, then
pull the intersection back by left multiplication by the inverse of b. -/
lemma overlap_bound {G : Type} [Group G] [Fintype G] (S : Set G) (a b : G) :
    {x : G | x ∈ S ∧ a * x ∈ S}.ncard +
      {x : G | x ∈ S ∧ b⁻¹ * x ∈ S}.ncard ≤
    S.ncard + {x : G | x ∈ S ∧ (a * b) * x ∈ S}.ncard := by
  let A := {x : G | x ∈ S ∧ a * x ∈ S}
  let B := {x : G | x ∈ S ∧ b⁻¹ * x ∈ S}
  change A.ncard + B.ncard ≤ _
  rw [← Set.ncard_union_add_ncard_inter A B]
  apply Nat.add_le_add
  · refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro x hx
    rcases hx with h | h
    · exact h.1
    · exact h.1
  · refine Set.ncard_le_ncard_of_injOn (fun x : G => b⁻¹ * x) ?_ ?_ (Set.toFinite _)
    · intro x hx
      refine ⟨hx.2.2, ?_⟩
      change (a * b) * (b⁻¹ * x) ∈ S
      rw [mul_assoc, mul_inv_cancel_left]
      exact hx.1.2
    · intro x _ y _ h
      exact mul_left_cancel h

theorem main : H1 → H2 → OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2.H2 := by
  intro large small G instG instF n noncomm pos dvd count
  let S := {x : G | x ^ n = 1}
  have invClosed : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    change x ^ n = 1 at hx
    change (x⁻¹) ^ n = 1
    rw [inv_pow, hx, inv_one]
  have mulClosed : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    intro a ha b hb
    by_contra bad
    have ha' := large G n noncomm pos dvd count a ha
    have hb' := large G n noncomm pos dvd count b⁻¹ (invClosed b hb)
    have hab := small G n noncomm pos dvd count (a * b) bad
    have bound := overlap_bound S a b
    change S.ncard = n at count
    rw [count] at bound
    change {x : G | x ^ n = 1 ∧ (a * x) ^ n = 1}.ncard +
      {x : G | x ^ n = 1 ∧ (b⁻¹ * x) ^ n = 1}.ncard ≤
      n + {x : G | x ^ n = 1 ∧ ((a * b) * x) ^ n = 1}.ncard at bound
    omega
  let H : Subgroup G :=
    { carrier := S
      one_mem' := one_pow n
      mul_mem' := fun {a b} ha hb => mulClosed a ha b hb
      inv_mem' := fun {x} hx => invClosed x hx }
  exact ⟨H, fun _ => Iff.rfl⟩

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R2
