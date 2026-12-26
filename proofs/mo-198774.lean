import OMAStatements.S_mo_198774
import Mathlib

-- Problem: mo-198774
-- Upstream: https://mathoverflow.net/questions/198774
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_198774.main := by
  intro V G
  have key : ∀ a b : Equiv.Perm (ZMod 3), a ^ 3 = 1 → b ^ 3 = 1 → a 0 = b 0 → a = b := by
    decide +kernel
  have fwd : ∀ a b : ZMod 3, a ≠ b → ∃ g : Equiv.Perm (ZMod 3),
      g * (Equiv.addRight a * (Equiv.addRight b)⁻¹) * g⁻¹ = Equiv.addRight 1 := by
    decide +kernel
  have cube : ∀ a : ZMod 3, (Equiv.addRight a) ^ 3 = 1 := by decide +kernel
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨Equiv.addRight 1, fun v => Equiv.addRight (col v), by decide +kernel,
      cube 1, fun v => cube _, fun u v h => fwd _ _ (hcol u v h)⟩
  · rintro ⟨c, f, hc, -, hf, hg⟩
    refine ⟨fun v => f v 0, fun u v h heq => ?_⟩
    obtain ⟨g, hg⟩ := hg u v h
    have := key _ _ (hf u) (hf v) heq
    rw [this, mul_inv_cancel, mul_one, mul_inv_cancel] at hg
    exact hc hg.symm
