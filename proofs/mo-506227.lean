import OMAStatements.S_mo_506227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_506227.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ _ γ γ_s γ_n p q h hs hn
    have key : ∀ (x : A) (r : Polynomial K), Commute x γ → Commute x (Polynomial.aeval γ r) := by
      intro x r hx
      induction r using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add]; exact ha.add_right hb
      | monomial n a =>
        rw [Polynomial.aeval_monomial]
        have hc : Commute x (algebraMap K A a) := (Algebra.commutes a x).symm
        exact hc.mul_right (hx.pow_right n)
    refine ⟨fun x => ⟨fun hx => ⟨?_, ?_⟩, fun hx => ?_⟩, fun g => ⟨?_, ?_, ?_⟩⟩
    · rw [hs]; exact key x p hx
    · rw [hn]; exact key x q hx
    · rw [h]; exact hx.1.add_right hx.2
    · rw [h, mul_add, add_mul]
    · rintro ⟨n, hk⟩
      refine ⟨n, ?_⟩
      have := Units.conj_pow' g γ_n n
      rw [this, hk, mul_zero, zero_mul]
    · intro hc
      have e : ∀ a b : A, (↑g⁻¹ * a * ↑g : A) * (↑g⁻¹ * b * ↑g) = ↑g⁻¹ * (a * b) * ↑g := by
        intro a b
        simp [mul_assoc]
      change _ * _ = _ * _
      rw [e, e, hc.eq]
  · intro R V _ _ _ Λ γ_s γ_n h
    refine forall₂_congr fun v hv => ?_
    rw [LinearMap.add_apply]
    exact Λ.add_mem_iff_right (h v hv)
