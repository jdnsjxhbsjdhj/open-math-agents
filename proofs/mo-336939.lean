import OMAStatements.S_mo_336939

open Function

theorem OMA.solution : type_of% @OMA.S_mo_336939.main := by
  intro n
  unfold OMA.S_mo_336939.surface OMA.S_mo_336939.chart
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi q
    simp only [Set.mem_setOf_eq]
    have e1 : (i + 1) + (n - i) = n + 1 := by omega
    have e2 : i + (n + 1 - i) = n + 1 := by omega
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add, e1, e2, ← mul_pow]
  · intro i hi u v hv
    have e1 : n - i = (n - (i + 1)) + 1 := by omega
    have e2 : n + 1 - (i + 1) = n - (i + 1) + 1 := by omega
    have e3 : n + 1 - i = (n - (i + 1)) + 2 := by omega
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show v⁻¹ ^ (i + 1 + 1) * (u * v ^ 2) ^ (i + 1) = u ^ (i + 1) * v ^ i
      have : v⁻¹ ^ (i + 1 + 1) * (v ^ 2) ^ (i + 1) = v ^ i := by
        rw [← pow_mul, show 2 * (i + 1) = i + (i + 1 + 1) by ring, pow_add v i, mul_left_comm,
          ← mul_pow, inv_mul_cancel₀ hv, one_pow, mul_one]
      rw [mul_pow, mul_left_comm, this]
    · show v⁻¹ ^ (n - (i + 1)) * (u * v ^ 2) ^ (n + 1 - (i + 1)) = u ^ (n - i) * v ^ (n + 1 - i)
      rw [e2, e3, e1]
      generalize n - (i + 1) = m
      have : v⁻¹ ^ m * (v ^ 2) ^ (m + 1) = v ^ (m + 2) := by
        rw [← pow_mul, show 2 * (m + 1) = m + (m + 2) by ring, pow_add v m, ← mul_assoc,
          ← mul_pow, inv_mul_cancel₀ hv, one_pow, one_mul]
      rw [mul_pow, mul_left_comm, this]
    · show v⁻¹ * (u * v ^ 2) = u * v
      field_simp
  · rintro ⟨x, y, z⟩ h
    simp only [Set.mem_setOf_eq] at h
    by_cases hz : z = 0
    · subst hz
      rw [zero_pow (Nat.succ_ne_zero n)] at h
      rcases mul_eq_zero.mp h with hx | hy
      · refine ⟨n, le_rfl, (0, y), ?_⟩
        subst hx
        simp
      · refine ⟨0, Nat.zero_le _, (x, 0), ?_⟩
        subst hy
        simp
    · have hx : x ≠ 0 := by
        rintro rfl
        rw [zero_mul] at h
        exact pow_ne_zero _ hz h.symm
      refine ⟨0, Nat.zero_le _, (x, z / x), ?_⟩
      have hxz : x * (z / x) = z := mul_div_cancel₀ z hx
      refine Prod.ext (by simp) (Prod.ext ?_ hxz)
      show x ^ (n - 0) * (z / x) ^ (n + 1 - 0) = y
      rw [Nat.sub_zero, Nat.sub_zero, pow_succ, ← mul_assoc, ← mul_pow, hxz]
      refine mul_left_cancel₀ hx ?_
      rw [h, pow_succ]
      linear_combination z ^ n * hxz
  · intro i _ q hq r _ h
    simp only [Set.mem_setOf_eq] at hq
    have h1 : q.1 ^ (i + 1) * q.2 ^ i = r.1 ^ (i + 1) * r.2 ^ i := congrArg Prod.fst h
    have h3 : q.1 * q.2 = r.1 * r.2 := congrArg (fun P => P.2.2) h
    have e : ∀ s : ℂ × ℂ, s.1 ^ (i + 1) * s.2 ^ i = (s.1 * s.2) ^ i * s.1 := by
      intro s; rw [mul_pow, pow_succ]; ring
    rw [e q, e r, ← h3] at h1
    have hu : q.1 = r.1 := mul_left_cancel₀ (pow_ne_zero _ hq) h1
    have hq1 : q.1 ≠ 0 := left_ne_zero_of_mul hq
    refine Prod.ext hu (mul_left_cancel₀ hq1 ?_)
    rw [h3, hu]
  · intro hn P hP
    obtain ⟨x, y, z⟩ := P
    simp only [Set.mem_setOf_eq, Prod.mk.injEq] at hP ⊢
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    constructor
    · rintro ⟨hy, hx, hz⟩
      exact ⟨hx, hy, eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left hn1)⟩
    · rintro ⟨hx, hy, hz⟩
      refine ⟨hy, hx, ?_⟩
      rw [hz, zero_pow (by omega), mul_zero]
