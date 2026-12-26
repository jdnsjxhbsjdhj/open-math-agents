import OMAStatements.S_mo_415701

open OMA.S_mo_415701 IsNilpotent

section
variable {R : Type*} [CommRing R] [Algebra ℚ R]

lemma x_toddDen (x : R) (hx : IsNilpotent x) : x * toddDen x = 1 - exp (-x) := by
  have hN : x ^ nilpotencyClass x = 0 := pow_nilpotencyClass hx
  have hn : (-x) ^ (nilpotencyClass x + 1) = 0 := by
    rw [neg_pow, _root_.pow_succ x, hN, zero_mul, mul_zero]
  rw [exp_eq_sum hn, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  unfold toddDen
  rw [Finset.mul_sum, sub_add_cancel_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mul_smul_comm, ← smul_neg]
  congr 1
  rw [_root_.pow_succ]
  ring

lemma toddDen_unit (x : R) (hx : IsNilpotent x) : IsUnit (toddDen x) := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact isUnit_of_subsingleton _
  have h0 : 0 < nilpotencyClass x := pos_nilpotencyClass_iff.mpr hx
  obtain ⟨m, hm⟩ : ∃ m, nilpotencyClass x = m + 1 := ⟨nilpotencyClass x - 1, by omega⟩
  unfold toddDen
  rw [hm, Finset.sum_range_succ']
  simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  refine IsNilpotent.isUnit_add_one ?_
  refine isNilpotent_sum (fun k _ => ?_)
  refine IsNilpotent.smul ?_ _
  exact hx.neg.pow_succ k

lemma todd_eq (x : R) (hx : IsNilpotent x) : toddRoot x * (1 - exp (-x)) = x := by
  unfold toddRoot
  rw [← x_toddDen x hx, mul_comm x, ← mul_assoc,
    Ring.inverse_mul_cancel _ (toddDen_unit x hx), one_mul]

lemma local_factor (x : R) (hx : IsNilpotent x) :
    (1 - exp x) * toddRoot x = -(x * exp x) := by
  have h1 : exp x * exp (-x) = 1 := exp_mul_exp_neg_self hx
  have h2 : (1 - exp x) = -(exp x * (1 - exp (-x))) := by
    rw [mul_sub, mul_one, h1]; ring
  rw [h2, neg_mul, mul_assoc, mul_comm (1 - exp (-x)), todd_eq x hx, mul_comm]

lemma absorb (p y : R) (hy : IsNilpotent y) (h : p * y = 0) : p * exp y = p := by
  have hN : y ^ (nilpotencyClass y + 1) = 0 := by
    rw [_root_.pow_succ, pow_nilpotencyClass hy, zero_mul]
  rw [exp_eq_sum hN, Finset.sum_range_succ', mul_add, Finset.mul_sum]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, mul_one]
  rw [Finset.sum_eq_zero, zero_add]
  intro k _
  rw [mul_smul_comm, _root_.pow_succ', ← mul_assoc, h, zero_mul, smul_zero]

lemma key (d : ℕ) (x : Fin d → R) (hx : ∀ i, IsNilpotent (x i))
    (htop : ∀ j, (∏ i, x i) * x j = 0) :
    (∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, (-1 : R) ^ S.card * ∏ i ∈ S, exp (x i))
      * ∏ i, toddRoot (x i) = (-1) ^ d * ∏ i, x i := by
  have h1 : (∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
      (-1 : R) ^ S.card * ∏ i ∈ S, exp (x i)) = ∏ i, (1 - exp (x i)) := by
    rw [Finset.prod_one_sub_ordered] at *
    rw [← Finset.prod_one_sub_ordered]
    have := Finset.prod_add (fun i => -exp (x i)) (fun _ => (1 : R)) Finset.univ
    simp only [Finset.prod_const_one, mul_one, neg_add_eq_sub] at this
    rw [this]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.prod_neg]
  rw [h1, ← Finset.prod_mul_distrib]
  simp only [fun i => local_factor (x i) (hx i)]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib]
  congr 1
  have : ∀ T : Finset (Fin d), (∏ i, x i) * ∏ i ∈ T, exp (x i) = ∏ i, x i := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, mul_comm (exp (x a)), ← mul_assoc, ih]
      exact absorb _ _ (hx a) (htop a)
  exact this _

end

theorem OMA.solution : type_of% @OMA.S_mo_415701.main := by
  intro R _ _ d x hx htop
  refine ⟨fun i => todd_eq _ (hx i), key d x hx htop, fun r => ?_⟩
  rw [← key d x hx htop, ← mul_assoc (r : R), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun S _ => ?_)
  ring
