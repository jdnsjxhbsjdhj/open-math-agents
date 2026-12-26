import OMAReductions.R_oeis_a046232_R1_H1_R1

namespace OMA.P_oeis_a046232_R1_H1_R1_H1

private def checkK (k : ℕ) : Bool :=
  k == 5 || k == 17 || k == 65 || k == 257 ||
    ((Nat.digits 4 (k ^ 3)).reverse != Nat.digits 4 (k ^ 3))

private theorem check_0 : (List.range 38).all (fun i => checkK (4 * i + 5)) = true := by decide
private theorem check_1 : (List.range 37).all (fun i => checkK (4 * (i + 38) + 5)) = true := by decide

private theorem main : OMA.R_oeis_a046232_R1_H1_R1.H1 := by
  intro k hlo hhi hmod hpal
  have hge5 : 5 ≤ k := by omega
  let i := (k - 5) / 4
  have hk : k = 4 * i + 5 := by omega
  have hchk : checkK k = true := by
    rw [hk]
    by_cases hi : i < 38
    · exact List.all_eq_true.mp check_0 i (List.mem_range.mpr hi)
    · have hi2 : i - 38 < 37 := by omega
      have h := List.all_eq_true.mp check_1 (i - 38) (List.mem_range.mpr hi2)
      rwa [show i - 38 + 38 = i by omega] at h
  simp only [checkK, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with (((rfl | rfl) | rfl) | rfl) | hne
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨2, by omega, by norm_num⟩
  · exact ⟨3, by omega, by norm_num⟩
  · exact ⟨4, by omega, by norm_num⟩
  · exact absurd hpal hne

end OMA.P_oeis_a046232_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a046232_R1_H1_R1.H1 :=
  OMA.P_oeis_a046232_R1_H1_R1_H1.main
