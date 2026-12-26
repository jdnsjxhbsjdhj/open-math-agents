import OMAStatements.S_mo_460401
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460401.main := by
  refine ⟨fun i j h => ⟨by omega, fun h0 => by omega, fun h0 => by omega⟩, ?_⟩
  intro K G _ _ χ m W _ _ hχ invSub
  have key : ∀ v ∈ invSub, ∀ j : Fin (m + 1), j ≠ 0 → v j = 0 := by
    intro v hv j hj
    obtain ⟨g, hg⟩ := hχ j (fun h => hj (Fin.ext h))
    have h1 := hv g j
    have h2 : ((((χ g) ^ (-(j.val : ℤ)) : Kˣ) : K) - 1) • v j = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hg)
  refine ⟨LinearEquiv.ofBijective ((LinearMap.proj 0).comp invSub.subtype) ⟨?_, ?_⟩⟩
  · intro x y hxy
    apply Subtype.ext
    funext j
    by_cases hj : j = 0
    · subst hj
      exact hxy
    · rw [key x.1 x.2 j hj, key y.1 y.2 j hj]
  · intro w
    refine ⟨⟨Pi.single 0 w, ?_⟩, ?_⟩
    · intro g j
      by_cases hj : j = 0
      · subst hj
        simp
      · rw [Pi.single_eq_of_ne hj, smul_zero]
    · exact Pi.single_eq_same (M := W) 0 w
