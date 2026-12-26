import OMAStatements.S_mo_203148
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_203148.main := by
  intro u hu
  have hns : Quaternion.normSq u ≠ 0 := by
    intro h0; exact hu (Quaternion.normSq_eq_zero.mp h0)
  have hmul_inv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  have hnorm : ∀ q : Quaternion ℝ, Quaternion.normSq (u * q * u⁻¹) = Quaternion.normSq q := by
    intro q
    rw [map_mul, map_mul, map_inv₀]
    field_simp [hns]
  have hpure : ∀ q : Quaternion ℝ, q.re = 0 → (u * q * u⁻¹).re = 0 := by
    intro q hq
    have htr : ∀ a b : Quaternion ℝ, (a * b).re = (b * a).re := fun a b ↦ by
      simp [Quaternion.re_mul]; ring
    calc (u * q * u⁻¹).re = (u⁻¹ * (u * q)).re := htr (u * q) u⁻¹
      _ = ((u⁻¹ * u) * q).re := by rw [mul_assoc]
      _ = q.re := by rw [inv_mul_cancel₀ hu, one_mul]
      _ = 0 := hq
  refine ⟨fun q hq ↦ ⟨hpure q hq, ?_⟩, ?_⟩
  · have h := hnorm q
    rw [Quaternion.normSq_def', Quaternion.normSq_def', hpure q hq, hq] at h
    linarith
  · constructor
    · intro h
      have hcomm : ∀ q : Quaternion ℝ, q.re = 0 → u * q = q * u := fun q hq ↦ by
        calc u * q = (u * q * u⁻¹) * u := by rw [mul_assoc, inv_mul_cancel₀ hu, mul_one]
          _ = q * u := by rw [h q hq]
      have hi := hcomm ⟨0, 1, 0, 0⟩ rfl
      have hj := hcomm ⟨0, 0, 1, 0⟩ rfl
      have hiK := (Quaternion.imK_mul u ⟨0, 1, 0, 0⟩).symm.trans
        ((congrArg (fun x : Quaternion ℝ ↦ x.imK) hi).trans (Quaternion.imK_mul ⟨0, 1, 0, 0⟩ u))
      have hiJ := (Quaternion.imJ_mul u ⟨0, 1, 0, 0⟩).symm.trans
        ((congrArg (fun x : Quaternion ℝ ↦ x.imJ) hi).trans (Quaternion.imJ_mul ⟨0, 1, 0, 0⟩ u))
      have hjK := (Quaternion.imK_mul u ⟨0, 0, 1, 0⟩).symm.trans
        ((congrArg (fun x : Quaternion ℝ ↦ x.imK) hj).trans (Quaternion.imK_mul ⟨0, 0, 1, 0⟩ u))
      dsimp only at hiK hiJ hjK
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hi, hj, hk⟩ q _
      have hsc : u = (u.re : Quaternion ℝ) := by
        ext <;> simp [hi, hj, hk]
      rw [hsc]
      have hcomm : (u.re : Quaternion ℝ) * q = q * (u.re : Quaternion ℝ) := by
        ext <;> simp <;> ring
      rw [hcomm, mul_assoc, ← hsc, mul_inv_cancel₀ hu, mul_one]
