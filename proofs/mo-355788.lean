import OMAStatements.S_mo_355788
import Mathlib

open MulAut

-- Existence: descend the conjugation action along the surjection. Uniqueness: a surjection is
-- right cancellable and classes of kernel elements exhaust the abelianization.
theorem OMA.solution : type_of% @OMA.S_mo_355788.main := fun φ h =>
  existsUnique_of_exists_of_unique
    ⟨φ.liftOfSurjective h ⟨.mk' (fun x => (conjNormal x).abelianizationCongr)
      (by intros; ext ⟨⟩; simp), fun k hk => by
        ext ⟨a⟩
        exact mul_inv_cancel_comm (Abelianization.of ⟨k, hk⟩) (.of a)⟩, by simp; intros; rfl⟩
    fun _ _ b c => (MonoidHom.cancel_right h).1 (by ext x ⟨⟩; exact b x _ ▸ c x _ ▸ rfl)
