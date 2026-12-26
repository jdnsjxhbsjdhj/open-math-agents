import OMAStatements.S_mo_266667

/-!
Source: https://mathoverflow.net/questions/266667
Credit: @Kay0k1

Worked example over any field with 2 invertible: the nodal cubic y^2 = x^2 (x+1) is singular only at the origin, and one blow up of that point gives in both charts the exceptional line with multiplicity two times a strict transform that is smooth along the exceptional line and crosses it transversally in exactly two distinct points. So the reduced preimage has two components with simple normal crossings. This is one explicit plane curve in coordinates; the general normal crossings case, higher dimension and irreducibility of the cubic are not proved.
-/

theorem OMA.solution : type_of% @OMA.S_mo_266667.main := by
  intro K _ h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hf hy hx
    have y0 : y = 0 := by simpa [h2] using hy
    subst y0
    refine ⟨?_, rfl⟩
    by_contra x0
    have h1 : x + 1 = 0 := by
      have : x ^ 2 * (x + 1) = 0 := by linear_combination -hf
      simpa [x0] using this
    have h3 : 3 * x + 2 = 0 := by
      have : x * (3 * x + 2) = 0 := by linear_combination hx
      simpa [x0] using this
    have : x = 0 := by
      have hx1 : x = -1 := by linear_combination h1
      rw [hx1] at h3
      exfalso
      apply one_ne_zero (α := K)
      linear_combination -h3
    exact x0 this
  · intro x t; ring
  · intro s y; ring
  · intro t
    constructor
    · intro h
      have : (t - 1) * (t + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    · rintro (rfl | rfl) <;> ring
  · intro h
    apply h2
    linear_combination h
  · intro t ht h
    have t0 : t = 0 := by simpa [h2] using h
    subst t0
    apply one_ne_zero (α := K)
    linear_combination -ht
  · intro s y h hs
    have s0 : s = 0 := by simpa using hs
    subst s0
    apply one_ne_zero (α := K)
    linear_combination h
