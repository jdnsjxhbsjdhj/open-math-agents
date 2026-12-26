import OMAStatements.S_mo_145420
import Mathlib

/- Pointwise tangent space on a fixed contact plane. The linearized complex structure constraint is equivalent to being an infinitesimal conjugation. This excludes global integrability, Levi conditions and manifold topology. -/
theorem OMA.solution : type_of% @OMA.S_mo_145420.main := by
  intro R _ J A hJ hinj half
  constructor
  · intro h
    obtain ⟨B, hb⟩ := half (J * A)
    refine ⟨B, hinj ?_⟩
    change A + A = B * J - J * B + (B * J - J * B)
    have ha : A * J = -(J * A) := eq_neg_of_add_eq_zero_left (by rw [add_comm, h])
    calc
      A + A = (J * A) * J - J * (J * A) := by
        rw [mul_assoc, ha, mul_neg, ← mul_assoc, hJ]
        simp [sub_eq_add_neg]
      _ = _ := by rw [← hb]; noncomm_ring
  · rintro ⟨B, rfl⟩
    calc
      _ = B * (J * J) - (J * J) * B := by noncomm_ring
      _ = 0 := by simp [hJ]
