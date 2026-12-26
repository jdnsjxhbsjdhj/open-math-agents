import OMAStatements.S_mo_119906

namespace OMA.S_mo_119906

private theorem translationOrbit (K : Type*) [NormedAddCommGroup K] (x y : K) :
    SameBallTreeOrbit K x y := by
  let e : K ≃ᵢ K :=
    { toEquiv := Equiv.addRight (y - x)
      isometry_toFun := Isometry.of_dist_eq fun a b => by
        change dist (a + (y - x)) (b + (y - x)) = dist a b
        simp [dist_eq_norm, add_sub_add_right_eq_sub] }
  refine ⟨e.toEquiv, ?_, e.image_closedBall, ?_⟩
  · change x + (y - x) = y
    simp
  · intro A B
    exact Set.image_subset_image_iff e.toEquiv.injective

end OMA.S_mo_119906

theorem OMA.solution : type_of% @OMA.S_mo_119906.main := by
  refine ⟨OMA.S_mo_119906.translationOrbit, ?_⟩
  intro p _ x y _ _
  exact OMA.S_mo_119906.translationOrbit (PadicComplex p) x y
