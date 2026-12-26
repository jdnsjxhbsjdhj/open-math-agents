import OMAStatements.S_mo_448222

-- Problem: mo-448222
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448222.main) := by ...). No sorry, no axiom, no native_decide.

-- Proof idea: glue Q := {x | ∃ i a, f i a = x ∧ a ∈ P i}. By the compatibility hypothesis,
-- membership of f i a in Q is equivalent to a ∈ P i (for every preimage). Pairwise covering
-- puts any two elements of R in the image of a single stage S k, so the ideal axioms and
-- primality of Q transfer from P k. Uniqueness: every x ∈ R is some f i a, and then
-- x ∈ Q' ↔ a ∈ Q'.comap (f i) = P i ↔ x ∈ Q.

theorem OMA.solution : type_of% @OMA.S_mo_448222.main := by
  intro R _ ι S _ f P hP hcov hcompat
  let Q : Ideal R :=
    { carrier := {x | ∃ i, ∃ a : S i, f i a = x ∧ a ∈ P i}
      add_mem' := by
        rintro x y ⟨i, a, rfl, ha⟩ ⟨j, b, rfl, hb⟩
        obtain ⟨k, c, d, hc, hd⟩ := hcov (f i a) (f j b)
        exact ⟨k, c + d, by rw [map_add, hc, hd],
          (P k).add_mem ((hcompat k i c a hc).2 ha) ((hcompat k j d b hd).2 hb)⟩
      zero_mem' := by
        obtain ⟨i, -⟩ := hcov 0 0
        exact ⟨i, 0, map_zero _, (P i).zero_mem⟩
      smul_mem' := by
        rintro r x ⟨i, a, rfl, ha⟩
        obtain ⟨k, c, d, hc, hd⟩ := hcov r (f i a)
        exact ⟨k, c * d, by rw [map_mul, hc, hd, smul_eq_mul],
          (P k).mul_mem_left c ((hcompat k i d a hd).2 ha)⟩ }
  have hmem : ∀ i (a : S i), f i a ∈ Q ↔ a ∈ P i := fun i a =>
    ⟨fun ⟨j, b, hb, hbP⟩ => (hcompat j i b a hb).1 hbP, fun ha => ⟨i, a, rfl, ha⟩⟩
  refine ⟨Q, ⟨⟨?_, ?_⟩, fun i => Ideal.ext fun a => hmem i a⟩, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    obtain ⟨i, -⟩ := hcov 1 1
    rw [← map_one (f i), hmem]
    exact (Ideal.ne_top_iff_one _).1 (hP i).ne_top
  · intro x y hxy
    obtain ⟨k, c, d, rfl, rfl⟩ := hcov x y
    rw [← map_mul, hmem] at hxy
    rw [hmem, hmem]
    exact (hP k).mem_or_mem hxy
  · rintro Q' ⟨-, hQ'⟩
    ext x
    obtain ⟨i, a, -, rfl, -⟩ := hcov x x
    rw [hmem, ← Ideal.mem_comap, hQ' i]
