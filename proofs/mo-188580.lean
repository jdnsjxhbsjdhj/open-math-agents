import OMAStatements.S_mo_188580

open OMA.S_mo_188580 CategoryTheory

/- Split-generation criterion in an additive homotopy category. Assume each object has an approximation by the thick closure with right-orthogonal cone and exactness on Hom from the object. If generators detect nonzero objects, the approximation splits and every object belongs to the closure. Existence of these triangles in the Fukaya setting is conditional. -/

theorem OMA.solution : type_of% @OMA.S_mo_188580.main := by
  intro C _ _ gen thick retract detect approx X
  obtain ⟨Y, Z, p, q, hy, orth, ex⟩ := approx X
  have hz := detect Z orth
  have hq : q = 0 := by
    calc
      q = q ≫ 𝟙 Z := by simp
      _ = 0 := by rw [hz]; simp
  obtain ⟨i, hi⟩ := ex (𝟙 X) (by simp [hq])
  exact retract X Y hy i p hi
