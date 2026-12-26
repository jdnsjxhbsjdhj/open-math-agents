import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1_H2_R1_H1_R1

namespace OeisA195441H1Proof

private def checkOne (t : ℕ) : Bool :=
  ([7, 11, 13, 17] : List ℕ).any (fun p =>
    decide ((60 * t) % p ≠ 0 ∧ p ≤ (Nat.digits p (60 * t - 1)).sum))

private lemma all_ok : (List.range 1000).all (fun i => checkOne (4097 + i)) = true := by
  decide +kernel

theorem main : OMA.R_OeisA195441_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro t hlo hhi _ _ _ _ _
  have h := List.all_eq_true.mp all_ok (t - 4097) (List.mem_range.mpr (by omega))
  have heq : 4097 + (t - 4097) = t := by omega
  rw [heq] at h
  unfold checkOne at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hpmem, hpok⟩ := h
  rw [decide_eq_true_eq] at hpok
  refine ⟨p, ?_, fun hdvd => hpok.1 (Nat.mod_eq_zero_of_dvd hdvd), hpok.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpmem
  rcases hpmem with rfl | rfl | rfl | rfl <;> decide

end OeisA195441H1Proof

theorem OMA.solution : OMA.R_OeisA195441_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OeisA195441H1Proof.main
