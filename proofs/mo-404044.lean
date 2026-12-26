import OMAStatements.S_mo_404044

theorem OMA.solution : type_of% @OMA.S_mo_404044.main := by
  intro A _ _ I J
  let M : Ideal (reesAlgebra I) :=
    { carrier := {p | ∀ k : ℕ, p.1.coeff k ∈ I ^ k * J}
      zero_mem' := by
        intro k
        exact (I ^ k * J).zero_mem
      add_mem' := by
        intro p q hp hq k
        change (p.1 + q.1).coeff k ∈ I ^ k * J
        rw [Polynomial.coeff_add]
        exact (I ^ k * J).add_mem (hp k) (hq k)
      smul_mem' := by
        intro p q hq k
        change (p.1 * q.1).coeff k ∈ I ^ k * J
        rw [Polynomial.coeff_mul]
        apply Ideal.sum_mem
        rintro ⟨i, j⟩ hij
        have h : i + j = k := by simpa using hij
        rw [← h, pow_add, mul_assoc]
        exact Ideal.mul_mem_mul ((mem_reesAlgebra_iff I p.1).mp p.2 i) (hq j) }
  exact ⟨M, fun _ => Iff.rfl, IsNoetherian.noetherian M⟩
