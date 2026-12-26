import OMAStatements.S_mo_354519

-- Credit: @fallen-blossom

open OMA.S_mo_354519
open AddMonoidAlgebra

private theorem mo354519_expand (s : Finset Target) :
    (∏ a ∈ s, (1 - single (-a) (1 : ℤ))) =
      ∑ t ∈ s.powerset, single (-∑ a ∈ t, a) ((-1 : ℤ) ^ t.card) := by
  classical
  simp only [sub_eq_neg_add, ← single_neg, Finset.prod_add, Finset.prod_const_one,
    mul_one, prod_single, ← Finset.sum_neg_distrib, Finset.prod_const]

theorem OMA.solution : type_of% @OMA.S_mo_354519.main := by
  classical
  intro g n m ι _ w v
  let s := (roots g n m).powerset ×ˢ (Finset.univ : Finset ι)
  let hit : Finset Target × ι → Prop := fun p =>
    restrictWeight g n m (w p.2) - ∑ a ∈ p.1, a = v
  have hexpand : multiplicity g n m w v =
      ∑ p ∈ s, if hit p then (-1 : ℤ) ^ p.1.card else 0 := by
    unfold multiplicity
    rw [mo354519_expand]
    simp only [Finset.sum_mul, Finset.mul_sum, single_mul_single, mul_one, coeff_sum,
      Finsupp.finsetSum_apply, coeff_single_apply]
    rw [show s = (roots g n m).powerset ×ˢ Finset.univ from rfl, Finset.sum_product]
    simp only [hit, sub_eq_add_neg, add_comm]
    exact Finset.sum_comm
  rw [hexpand]
  have hcount (k : ℕ) : ((choices g n m w v k).card : ℤ) =
      ∑ p ∈ s, if p.1.card % 2 = k ∧ hit p then (1 : ℤ) else 0 := by
    change (((s.filter fun p => p.1.card % 2 = k ∧ hit p).card : ℤ)) = _
    rw [← Finset.sum_filter]
    simp
  rw [hcount, hcount, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : hit p
  · rcases Nat.mod_two_eq_zero_or_one p.1.card with hp | hp <;>
      rw [neg_one_pow_eq_pow_mod_two] <;> simp [h, hp]
  · simp [h]
