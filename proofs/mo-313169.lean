import OMAStatements.S_mo_313169

theorem OMA.solution : type_of% @OMA.S_mo_313169.main := by
  intro wP wM rSq t0 χ τ b₂P b₂M
  have hD : 0 < 4 * Real.pi ^ 2 := by positivity
  have h1 : ∀ s : ℝ, 2 * OMA.S_mo_313169.cgbChi wP wM rSq s + 3 * OMA.S_mo_313169.hirzTau wP wM
      = (2 * wP + rSq - s) / (4 * Real.pi ^ 2) := by
    intro s
    unfold OMA.S_mo_313169.cgbChi OMA.S_mo_313169.hirzTau
    field_simp
    ring
  have h2 : ∀ s : ℝ, 2 * OMA.S_mo_313169.cgbChi wP wM rSq s - 3 * OMA.S_mo_313169.hirzTau wP wM
      = (2 * wM + rSq - s) / (4 * Real.pi ^ 2) := by
    intro s
    unfold OMA.S_mo_313169.cgbChi OMA.S_mo_313169.hirzTau
    field_simp
    ring
  refine ⟨h1 t0, h2 t0, ?_, ⟨by ring, by ring⟩, by norm_num, by norm_num, by ring, by ring⟩
  intro hP hM hR
  have e1 := h1 0
  have e2 := h2 0
  have p1 : 0 ≤ (2 * wP + rSq - 0) / (4 * Real.pi ^ 2) := div_nonneg (by linarith) hD.le
  have p2 : 0 ≤ (2 * wM + rSq - 0) / (4 * Real.pi ^ 2) := div_nonneg (by linarith) hD.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [e1, div_eq_zero_iff, or_iff_left hD.ne']
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h, h'⟩
      linarith
  · rw [e2, div_eq_zero_iff, or_iff_left hD.ne']
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h, h'⟩
      linarith
  · have hE : 8 * Real.pi ^ 2 ≠ 0 := by positivity
    unfold OMA.S_mo_313169.cgbChi
    rw [div_eq_zero_iff, or_iff_left hE]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h, h', h''⟩
      linarith
  · intro h
    rw [e1]
    apply div_pos _ hD
    rcases h with h | h <;> linarith
