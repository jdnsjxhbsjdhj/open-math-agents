import OMAReductions.R_oeis_a078611_R3_H2_R2_H1_R1

/-!
# Proof of `oeis-a078611.R3.H2.R2.H1.R1.H1`

We prove by finite kernel verification that every even integer `2 * k` with `3 ≤ k ≤ 150`
admits a prime `q < 50` (hence `q ≤ 9781`) such that `2 * k - q` is also prime.
-/

namespace OMA.P_oeis_a078611_R3_H2_R2_H1_R1_H1

private lemma goldbach_le_300 :
    ∀ k : Fin 151, 3 ≤ k.val →
      ∃ q : Fin 50, q.val.Prime ∧ q.val ≤ 9781 ∧ (k.val + k.val - q.val).Prime := by
  decide +kernel

end OMA.P_oeis_a078611_R3_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a078611_R3_H2_R2_H1_R1.H1 := by
  intro n hle heven h6 _
  rcases heven with ⟨k, rfl⟩
  obtain ⟨q, hqp, hqle, hnq⟩ :=
    OMA.P_oeis_a078611_R3_H2_R2_H1_R1_H1.goldbach_le_300 ⟨k, by omega⟩ (show 3 ≤ k by omega)
  exact ⟨q.val, hqp, hqle, hnq⟩
