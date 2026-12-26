import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  P p ∧ p ∣ n.descFactorial 3 ∧ ¬ p.factorial ∣ n.descFactorial 3

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (443 + 25*j + i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0005001d001d00070007000700050011001100130007000700050071000b000b000501c100070007000500250005000d0007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x000700050007003d003d0005000b000500070007000d000d00ef00350007000500070005000b000b002f000500070007000d, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x0005002b000500130007000700050011000d000b0005000b0007000700a700a70005005300070007000b000b0005000d0011, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x010f00050007000700430043004300050007000700070005000b000b000b000500070005001d001d000d000d000700070007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x0005002f0005002f000b00070007000d000d001f00050025000500070007000b0005000b003d0007000500070011001100b5, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x002500050007000700070005000d000b000b0007000700050011001100110017001700050007000b000b0005001300070007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x0007000700050011000d000d00050007000700130005000b00050007000700070257000d000d000d000500070005000b0025, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x006b0047000b00070007000500350005004f004f004f00050007000b000b0005000d00070007000700170005001f00670007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x000500130007000d000d000b0005000700070007002900290005006d000700070005000b000b00110005000700050007006b, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x00170005000d000d0007000500070005000b000b000b000700070007000d0005000d00050007000700070005004300170017, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x0005000700050007001700470005003b000700070005000b000b000b000d000700050007001100110011001d000500070007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x000700050025000b000b000700070005003d001100110005000d000700070005000b00050013000700130067016700ef00b3, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 12) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hl hu _ hdiv
  let a := n-443
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 443 + 25*(a/25) + (a%25) = n by omega] at h
  exact h.2.2 (hdiv _ (ok _ h.1) h.2.1)
