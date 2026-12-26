import OMAStatements.S_mo_515207
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515207.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R M _ _ _ g
    classical
    let toMat : Module.End R (Fin g → M) → Matrix (Fin g) (Fin g) (Module.End R M) :=
      fun φ i j ↦
        { toFun := fun m ↦ φ (Pi.single j m) i
          map_add' := fun x y ↦ by
            rw [Pi.single_add, map_add, Pi.add_apply]
          map_smul' := fun r x ↦ by
            rw [Pi.single_smul, map_smul, Pi.smul_apply]; rfl }
    let fromMat : Matrix (Fin g) (Fin g) (Module.End R M) → Module.End R (Fin g → M) :=
      fun A ↦
        { toFun := fun v i ↦ ∑ j : Fin g, A i j (v j)
          map_add' := fun u v ↦ by
            funext i; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
          map_smul' := fun r v ↦ by
            funext i
            simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
    have hsplit : ∀ v : Fin g → M, v = ∑ j : Fin g, Pi.single j (v j) := fun v ↦ by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp [Pi.single_eq_same]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    refine ⟨{
      toFun := toMat
      invFun := fromMat
      left_inv := fun φ ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
        change (∑ j : Fin g, φ (Pi.single j (v j)) i) = φ v i
        conv_rhs => rw [hsplit v]
        rw [map_sum, Finset.sum_apply]
      right_inv := fun A ↦ by
        ext i j m
        change (∑ k : Fin g, A i k (Pi.single (M := fun _ ↦ M) j m k)) = A i j m
        rw [Finset.sum_eq_single j]
        · simp [Pi.single_eq_same]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ j) h
      map_mul' := fun φ ψ ↦ by
        ext i j m
        rw [Matrix.mul_apply, LinearMap.sum_apply]
        simp only [Module.End.mul_apply, toMat, LinearMap.coe_mk, AddHom.coe_mk]
        conv_lhs => rw [hsplit (ψ (Pi.single j m))]
        rw [map_sum, Finset.sum_apply]
      map_add' := fun φ ψ ↦ by
        ext i j m; rfl }⟩
  · intro K _ g
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, sq]
  · intro K _ _ hK2 g
    rw [Module.finrank_matrix, Fintype.card_fin, hK2]
    ring
