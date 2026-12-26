import OMAStatements.S_mo_424575

/-!
Source: https://mathoverflow.net/questions/424575
Credit: @Kay0k1

Relative homology test for capping a candidate homology circle filling
by a single meridional two-handle. Given the exact sequence in degrees
two and one, both absolute groups vanish precisely when the attaching
class generates H1 (coordinate ±1). This computes the algebraic step
only, without constructing fillings or classifying knots.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424575.main := by
  intro A B _ _ i q m inj sur ex₁ ex₂
  constructor
  · rintro ⟨_,hb⟩
    obtain ⟨x,hx⟩ := (ex₂ 1).mp (hb _)
    exact Int.isUnit_iff.mp ⟨⟨m,x,hx,by rw [mul_comm,hx]⟩,rfl⟩
  · intro hm
    constructor
    · intro a
      apply inj
      rw [map_zero]
      have h := (ex₁ (i a)).mp ⟨a,rfl⟩
      rcases hm with h₁ | h₁ <;> simpa [h₁] using h
    · intro b
      obtain ⟨y,rfl⟩ := sur b
      apply (ex₂ y).mpr
      exact ⟨m*y, by rcases hm with h | h <;> simp [h]⟩
