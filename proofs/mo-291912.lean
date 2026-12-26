import OMAStatements.S_mo_291912

/-!
Source: https://mathoverflow.net/questions/291912
Credit: @Kay0k1

Model of a stack with a tame moduli space and non-finite inertia: over an algebraically closed field the torus G_m x G_m acts on the punctured line through its first factor. The action is transitive, so the quotient stack has a single point over the field and matches the one-point moduli space, every invariant function is constant, and every stabilizer is infinite. Only this point-level model is proved; the good moduli space property itself (exactness of pushforward for the linearly reductive group G_m) is not formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_291912.main := by
  intro k _ _
  refine ⟨fun x y => ⟨(y * x⁻¹, 1), by simp⟩, ?_, ?_⟩
  · intro x
    have hinf : Infinite kˣ := by
      have h : (Set.univ \ {(0:k)}).Infinite := Set.infinite_univ.sdiff (Set.finite_singleton 0)
      have hs : {y : k | y ≠ 0} = Set.univ \ {(0:k)} := by
        ext y
        simp
      have h' : {y : k | y ≠ 0}.Infinite := by
        rw [hs]
        exact h
      have : Infinite {y : k // y ≠ 0} := Set.infinite_coe_iff.mpr h'
      exact Infinite.of_injective (fun y : {y : k // y ≠ 0} => Units.mk0 y.1 y.2)
        (fun a b h => Subtype.ext (by simpa using congrArg Units.val h))
    have hinj : Function.Injective (fun t : kˣ => ((1, t) : kˣ × kˣ)) := fun a b h => by
      simpa using h
    refine Set.infinite_of_injective_forall_mem hinj ?_
    intro t
    simp
  · intro f hf x y
    have := hf (y * x⁻¹, 1) x
    simpa using this.symm
