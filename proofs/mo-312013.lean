import OMAStatements.S_mo_312013

/-!
Source: https://mathoverflow.net/questions/312013
Credit: @Kay0k1

Signed trajectory complex on finite intersection generators. A sign-reversing pairing of broken trajectories forces the signed counting matrix to square to zero over the integers. The pairing is the compactified boundary input. No construction of gradient flow or compactification.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_312013.main := by
  intro X T _ _ w h D
  ext x z
  obtain ⟨e,he⟩ := h x z
  let f (p : X × T × T) := w x p.1 p.2.1 * w p.1 z p.2.2
  have h := Equiv.sum_comp e f
  rw [Finset.sum_congr rfl (show ∀ p ∈ Finset.univ, f (e p) = -f p from fun p _ => he p),Finset.sum_neg_distrib] at h
  have hz : ∑ p, f p = 0 := by omega
  simp [D, Matrix.mul_apply,Finset.sum_mul]
  simpa [f, Fintype.sum_prod_type, Finset.mul_sum] using hz
