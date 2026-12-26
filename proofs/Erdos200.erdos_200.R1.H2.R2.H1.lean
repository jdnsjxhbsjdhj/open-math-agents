import OMAReductions.R_Erdos200_erdos_200_R1_H2_R2

/-!
# Proof of `Erdos200.erdos_200.R1.H2.R2.H1`

For a prime `p` and `d` not divisible by `p`, the image of `d` in the field `ZMod p` is nonzero
and hence invertible; taking `i = (-(a : ZMod p) * (d : ZMod p)⁻¹).val < p` yields `p ∣ a + i * d`.
-/

namespace OMA.P_Erdos200_erdos_200_R1_H2_R2_H1

theorem prove_H1 : OMA.R_Erdos200_erdos_200_R1_H2_R2.H1 := by
  intro p a d hp hndvd
  have : Fact p.Prime := ⟨hp⟩
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro h
    exact hndvd ((ZMod.natCast_eq_zero_iff d p).mp h)
  let x : ZMod p := -(a : ZMod p) * (d : ZMod p)⁻¹
  refine ⟨x.val, x.val_lt, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  simp only [x, mul_assoc, inv_mul_cancel₀ hd0, mul_one, add_neg_cancel]

end OMA.P_Erdos200_erdos_200_R1_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R1_H2_R2.H1 :=
  OMA.P_Erdos200_erdos_200_R1_H2_R2_H1.prove_H1
