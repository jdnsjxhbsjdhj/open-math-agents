import OMAStatements.S_mo_345758

/- Algebraic index-two mechanism for the even subalgebra in a graded crossed product. An odd invertible element and parity averaging yield a two-sided quasi-basis of index two and a unique even-coefficient expansion. No von Neumann completion, hyperfiniteness or type computation is proved. -/
open OMA.S_mo_345758

theorem OMA.solution : type_of% @OMA.S_mo_345758.main := by
  intro R _ σ E u v uv vu su sv avg fixed cancel
  refine ⟨?_, by rw [uv, one_add_one_eq_two], ?_⟩
  · intro x
    constructor
    · apply cancel
      rw [add_add_add_comm, ← mul_add, avg, avg, map_mul, sv, neg_mul,
        mul_add, mul_neg, ← mul_assoc, uv, one_mul, ← mul_assoc, uv, one_mul]
      abel
    · apply cancel
      rw [add_add_add_comm, ← add_mul, avg, avg, map_mul, su, mul_neg,
        add_mul, neg_mul, mul_assoc, uv, mul_one, mul_assoc, uv, mul_one]
      abel
  · intro a b ha hb
    constructor
    · apply cancel
      rw [avg,map_add,map_mul,su,ha,hb,neg_mul]
      abel
    · apply cancel
      rw [mul_add, ← mul_assoc, vu, one_mul,avg,map_add,map_mul,sv,ha,hb,neg_mul]
      abel
