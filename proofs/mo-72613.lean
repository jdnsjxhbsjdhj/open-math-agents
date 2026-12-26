import OMAStatements.S_mo_72613

open OMA.S_mo_72613

open scoped Pointwise

theorem tp_pow (N : ℕ) : N • ({0, 1} : Finset ℕ) = Finset.range (N + 1) := by
  induction N with
  | zero =>
    rw [zero_nsmul]
    rfl
  | succ N ih =>
    rw [succ_nsmul, ih]
    ext c
    simp only [Finset.mem_add, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      omega
    · intro hc
      by_cases h : c < N + 1
      · exact ⟨c, h, 0, Or.inl rfl, by omega⟩
      · exact ⟨N, by omega, 1, Or.inr rfl, by omega⟩

theorem tp_fill (A : Finset ℕ) (hA : A.Nonempty) (N : ℕ) (hN : A.max' hA ≤ A.min' hA + N) :
    A + Finset.range (N + 1) = Finset.Icc (A.min' hA) (A.max' hA + N) := by
  ext c
  simp only [Finset.mem_add, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    have h1 := A.min'_le y hy
    have h2 := A.le_max' y hy
    omega
  · rintro ⟨h1, h2⟩
    by_cases h : c ≤ A.min' hA + N
    · exact ⟨_, A.min'_mem hA, c - A.min' hA, by omega, by omega⟩
    · exact ⟨_, A.max'_mem hA, c - A.max' hA, by omega, by omega⟩

theorem tp_sup (A : Finset ℕ) (hA : A.Nonempty) (x : ℤ) :
    A.sup' hA (fun a => (a : ℤ) * x) =
      if 0 ≤ x then (A.max' hA : ℤ) * x else (A.min' hA : ℤ) * x := by
  split_ifs with hx
  · apply le_antisymm
    · apply Finset.sup'_le
      intro a ha
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.le_max' a ha) hx
    · exact Finset.le_sup' (fun a : ℕ => (a : ℤ) * x) (A.max'_mem hA)
  · apply le_antisymm
    · apply Finset.sup'_le
      intro a ha
      exact mul_le_mul_of_nonpos_right (by exact_mod_cast A.min'_le a ha) (by omega)
    · exact Finset.le_sup' (fun a : ℕ => (a : ℤ) * x) (A.min'_mem hA)

theorem tp_ends (A : Finset ℕ) (hA : A.Nonempty) (N m M : ℕ)
    (h : ∀ c, c ∈ A + Finset.range (N + 1) → m ≤ c ∧ c ≤ M)
    (hm : m ∈ A + Finset.range (N + 1)) (hM : M ∈ A + Finset.range (N + 1)) :
    A.min' hA = m ∧ A.max' hA + N = M := by
  have h1 : A.min' hA ∈ A + Finset.range (N + 1) :=
    Finset.mem_add.2 ⟨_, A.min'_mem hA, 0, by simp, by simp⟩
  have h2 : A.max' hA + N ∈ A + Finset.range (N + 1) :=
    Finset.mem_add.2 ⟨_, A.max'_mem hA, N, by simp, rfl⟩
  obtain ⟨y, hy, z, hz, e⟩ := Finset.mem_add.1 hm
  obtain ⟨y', hy', z', hz', e'⟩ := Finset.mem_add.1 hM
  have a1 := A.min'_le y hy
  have a2 := A.le_max' y' hy'
  have b1 := h _ h1
  have b2 := h _ h2
  rw [Finset.mem_range] at hz'
  omega

theorem OMA.solution : type_of% @OMA.S_mo_72613.main := by
  refine ⟨?_, by decide, by decide⟩
  intro A B hA hB
  simp only [tp_pow]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    rw [tp_sup A hA, tp_sup B hB] at h1 h2
    norm_num at h1 h2
    refine ⟨A.max' hA, ?_⟩
    have a := A.min'_le_max' hA
    rw [tp_fill A hA _ (by omega), tp_fill B hB _ (by omega), h1, h2]
  · rintro ⟨N, h⟩ x
    have hne : (A + Finset.range (N + 1)).Nonempty := hA.add ⟨0, by simp⟩
    set S := A + Finset.range (N + 1) with hS
    have key : ∀ c, c ∈ S → S.min' hne ≤ c ∧ c ≤ S.max' hne :=
      fun c hc => ⟨S.min'_le c hc, S.le_max' c hc⟩
    have eA := tp_ends A hA N _ _ key (S.min'_mem hne) (S.max'_mem hne)
    have eB := tp_ends B hB N (S.min' hne) (S.max' hne)
      (fun c hc => key c (h ▸ hc)) (h ▸ S.min'_mem hne) (h ▸ S.max'_mem hne)
    have e1 : A.min' hA = B.min' hB := by omega
    have e2 : A.max' hA = B.max' hB := by omega
    rw [tp_sup A hA, tp_sup B hB, e1, e2]
