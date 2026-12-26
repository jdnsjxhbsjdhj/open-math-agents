import Mathlib

namespace OMA.S_mo_95755

/- Split multiplicity-one CM representation model of the Hodge filtration. A subspace invariant under the full split endomorphism algebra is precisely a coordinate subspace. This detects a candidate filtration given an action, without establishing geometric lifting or producing CM endomorphisms. -/

theorem main :
    ∀ (K I : Type) [Field K] [Fintype I] (F : Submodule K (I → K)),
      (∀ a x : I → K, x ∈ F → (fun i => a i * x i) ∈ F) ↔
      ∃ S : Set I, ∀ x : I → K, x ∈ F ↔ ∀ i, i ∉ S → x i = 0 := by
  sorry

end OMA.S_mo_95755
