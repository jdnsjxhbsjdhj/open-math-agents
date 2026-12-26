import OMAStatements.S_mo_472624

-- 2 is prime in the polynomial ring over the integers but not in Int(Z): it divides X * (X - 1), yet neither factor
-- (evaluate at 1 and at 0).
open Polynomial OMA.S_mo_472624 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472624.main) := by
  rintro ⟨e⟩
  have p := (MulEquiv.prime_iff e.symm).2 (prime_C_iff.2 Int.prime_two)
  rw [C_ofNat, map_ofNat] at p
  have t (w : intValued) (c : ℤ) : 2 ∣ w → ∃ m : ℤ, w.1.eval ↑c = (2 * m : ℚ) := fun ⟨v, h⟩ => (v.2 c).imp fun m k => by rw [h, ← k]; exact eval_C_mul
  have := (p.2.2 ⟨X, (⟨·, by simp⟩)⟩ ⟨X-1, (⟨·-1, by simp⟩)⟩ ⟨⟨C 2⁻¹ * (X * (X - 1)), fun n => (Int.even_mul_pred_self n).imp fun k h => by
    simp; field_simp; norm_cast; omega⟩, Subtype.ext (show _ = C 2 * _ by
      simp [← mul_assoc, ← C_mul])⟩).imp (t _ 1) (t _ 0)
  simp at this
  norm_cast at this
  omega
