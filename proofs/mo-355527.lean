import OMAStatements.S_mo_355527

open OMA.S_mo_355527

theorem OMA.solution : type_of% @OMA.S_mo_355527.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro A _ D
    refine ⟨?_, ?_, ?_⟩
    · change ∀ x : A, x ∈ D ↔ 0 + x ∈ D
      simp
    · intro a ha b hb
      change ∀ x : A, x ∈ D ↔ a + x ∈ D at ha
      change ∀ x : A, x ∈ D ↔ b + x ∈ D at hb
      change ∀ x : A, x ∈ D ↔ (a + b) + x ∈ D
      intro x
      rw [add_assoc]
      exact (hb x).trans (ha (b + x))
    · intro a ha
      change ∀ x : A, x ∈ D ↔ a + x ∈ D at ha
      change ∀ x : A, x ∈ D ↔ -a + x ∈ D
      intro x
      simpa [← add_assoc] using (ha (-a + x)).symm
  · intro A _ H D
    let q : A →+ A ⧸ H := QuotientAddGroup.mk' H
    change (∀ h ∈ H, ∀ x : A, x ∈ D ↔ h + x ∈ D) ↔
      ∃ D' : Set (A ⧸ H), D = q ⁻¹' D'
    constructor
    · intro inv
      refine ⟨q '' D, Set.ext ?_⟩
      intro x
      change x ∈ D ↔ q x ∈ q '' D
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, heq⟩
        have hz : q (x - y) = 0 := by rw [map_sub, heq, sub_self]
        have hm : x - y ∈ H := (QuotientAddGroup.eq_zero_iff (x - y)).mp hz
        simpa using (inv (x - y) hm y).mp hy
    · rintro ⟨D', rfl⟩ h hh x
      have hz : q h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
      change q x ∈ D' ↔ q (h + x) ∈ D'
      rw [map_add, hz, zero_add]
  · intro R _ d h g₁ g₂ hg hd
    have vanishes (a : R) (m n : ℕ) (hm : a ^ m = 0) (hle : m ≤ n) :
        a ^ n = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [pow_add, hm, zero_mul]
    refine ⟨vanishes d (g₁ + 1) (g₁ + g₂) hd (by omega), ?_⟩
    intro hh
    rw [add_pow, Finset.sum_eq_single g₁]
    · rw [show g₁ + g₂ - g₁ = g₂ by omega]
      ring
    · intro i hi hne
      by_cases hil : i < g₁
      · rw [vanishes h (g₂ + 1) (g₁ + g₂ - i) hh (by omega), mul_zero, zero_mul]
      · rw [vanishes d (g₁ + 1) i hd (by omega), zero_mul, zero_mul]
    · simp
