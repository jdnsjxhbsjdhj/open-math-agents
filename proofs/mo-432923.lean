import OMAStatements.S_mo_432923

/-!
Source: https://mathoverflow.net/questions/432923
Credit: @Kay0k1

Spherical K-type comparison in rank one. For SL2(C) viewed as real,
the complexified compact algebra is diagonal sl2. Compute its fixed
vectors in Hom of a Verma module and a contragredient Verma module
using the E,F,H intertwining equations in PBW and dual PBW bases.
The matrix entry x i j is the coefficient of dual vector j in the
image of vector i. The answer, including singular parameters, is a
line exactly for equal highest weights and zero otherwise. This tests
the spherical condition (zero compact character difference), not an
identification of entire principal series or Langlands modules.
-/

open OMA.S_mo_432923


theorem OMA.solution : type_of% @OMA.S_mo_432923.main := by
  intro l m x
  constructor
  · rintro ⟨a,b,f,_,h⟩
    refine ⟨x 0 0, ?_, ?_⟩
    · have e : l * x 0 0 = m * x 0 0 := by simpa using h 0 0
      by_cases z : x 0 0 = 0
      · exact Or.inr z
      · exact Or.inl (mul_right_cancel₀ z e)
    · intro i
      induction i with
      | zero =>
        intro j
        cases j with
        | zero => simp [coeff]
        | succ j => simpa using a j
      | succ i ih =>
        intro j
        cases j with
        | zero => simpa using b i
        | succ j =>
          rw [f, ih]
          by_cases e : i = j
          · subst j; simp [coeff]
          · simp [e]
  · rintro ⟨c,h,hx⟩
    rcases h with rfl|rfl
    · refine ⟨by simp [hx], by simp [hx], ?_, ?_, ?_⟩
      all_goals
        intro i j
        by_cases e : i = j
        · subst j; simp [hx, coeff]
        · simp [hx, e]
    · have z : ∀ i, coeff m 0 i = 0 := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih => simp [coeff, ih]
      simp [Fixed, hx, z]
