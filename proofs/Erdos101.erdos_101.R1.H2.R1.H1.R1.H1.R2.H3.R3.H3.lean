import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3
import Mathlib.Algebra.MvPolynomial.PDeriv
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3.H3 := by
  intro F
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hne : MvPolynomial.coeff (s + Finsupp.single 1 1) F ≠ 0 := by
    intro h0; rw [h0] at hs; simp at hs
  have hmem : s + Finsupp.single 1 1 ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (s + Finsupp.single 1 1).sum (fun _ e => e) ≤ F.totalDegree :=
    Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e) hmem
  have hsum : (s + Finsupp.single 1 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega
