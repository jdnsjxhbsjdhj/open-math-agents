import OMAStatements.S_mo_434874
open Equiv OMA.S_mo_434874
lemma sign_phi (n k : ℕ) (σ : Perm (Fin (n ^ k))) :
    Perm.sign (phi n k σ) = Perm.sign σ ^ n := by
  unfold phi
  rw [Perm.sign_permCongr]
  have h : prodCongr (Equiv.refl (Fin n)) σ = Equiv.prodCongrRight (fun _ => σ) := by
    ext p <;> simp
  rw [h, Perm.sign_prodCongrRight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem OMA.solution : type_of% @OMA.S_mo_434874.main := by
  refine ⟨sign_phi, fun k σ => ?_⟩
  rw [sign_phi]
  exact Int.units_sq _
