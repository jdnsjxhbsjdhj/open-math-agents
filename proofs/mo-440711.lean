import OMAStatements.S_mo_440711

open Polynomial TrivSqZeroExt OMA.S_mo_440711 in
theorem OMA.solution : type_of% @OMA.S_mo_440711.main := by
  intro k _
  let pf : M k →ₐ[k] H k :=
    { toFun := fun m => inl (m.fst.coeff 0) + inr (m.fst.coeff 1)
      map_one' := by
        apply TrivSqZeroExt.ext <;> simp [coeff_one]
      map_mul' := by
        intro a b
        apply TrivSqZeroExt.ext
        · simp [mul_coeff_zero]
        · simp [coeff_mul, Finset.Nat.antidiagonal_succ, mul_comm]
      map_zero' := by
        apply TrivSqZeroExt.ext <;> simp
      map_add' := by
        intro a b
        apply TrivSqZeroExt.ext <;> simp
      commutes' := by
        intro r
        apply TrivSqZeroExt.ext <;>
          simp [TrivSqZeroExt.algebraMap_eq_inl', coeff_C] }
  have hp : Proj k pf := fun m => ⟨by simp [pf], by simp [pf]⟩
  refine ⟨?_, ⟨pf, hp, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    apply TrivSqZeroExt.ext
    · simp [d]
      ring
    · simp [d]
      ring
  · intro a
    refine ⟨f1 k a, ?_⟩
    apply TrivSqZeroExt.ext
    · rw [(hp _).1]
      simp [f1]
    · rw [(hp _).2]
      simp [f1, coeff_C]
  · intro m
    apply TrivSqZeroExt.ext
    · rw [(hp _).1]
      simp [d]
    · rw [(hp _).2]
      simp [d, coeff_X_pow_mul']
  · intro m hm h0
    have hs : m.snd = 0 := by
      have := congrArg TrivSqZeroExt.fst hm
      simpa [d] using this
    have c0 : m.fst.coeff 0 = 0 := by
      rw [← (hp m).1, h0]; rfl
    have c1 : m.fst.coeff 1 = 0 := by
      rw [← (hp m).2, h0]; rfl
    have : X ^ 2 ∣ m.fst := by
      rw [X_pow_dvd_iff]
      intro j hj
      interval_cases j <;> assumption
    obtain ⟨q, hq⟩ := this
    refine ⟨inr q, ?_⟩
    apply TrivSqZeroExt.ext
    · simp [d, hq]
    · simp [d, hs]
  · intro a
    constructor
    · apply TrivSqZeroExt.ext <;> simp [d, f1]
    · apply TrivSqZeroExt.ext
      · rw [(hp _).1]
        simp [f1]
      · rw [(hp _).2]
        simp [f1, coeff_C]
  · rintro ⟨g, -, p, hP, hs⟩
    let t : H k := DualNumber.eps
    have ht : t * t = 0 := DualNumber.eps_mul_eps
    have h2 : g t * g t = 0 := by rw [← map_mul, ht, map_zero]
    have h3 : (g t).fst * (g t).fst = 0 := by
      have := congrArg TrivSqZeroExt.fst h2
      simpa using this
    have h4 : (g t).fst = 0 := mul_self_eq_zero.mp h3
    have h5 := (hP (g t)).2
    rw [hs, h4] at h5
    simp [t] at h5
  · apply TrivSqZeroExt.ext <;> simp [f1]
  · intro a b
    apply TrivSqZeroExt.ext
    · simp [f1, f2, d]
      ring
    · simp [f1, f2, d]
  · intro a b c
    apply TrivSqZeroExt.ext
    · simp [f1, f2]
    · simp [f1, f2]
      ring
  · intro a b c e
    simp [f2]
  · intro a b
    simp [f2, mul_comm]
