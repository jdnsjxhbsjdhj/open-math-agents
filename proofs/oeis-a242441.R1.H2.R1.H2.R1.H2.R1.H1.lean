import OMAReductions.R_oeis_a242441_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := (u >>> 16) % 65536
  0 < p ∧ p^2 < n ∧ P q ∧ q < n ∧ (p^2*q) % n = 1 % n

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (2149+25*j+i.val) (row >>> (32*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0823000d015d0017038b000f076d000b065b000200f100030773000504bd000501a5000603ad001b021d000200ad0005065500020529000b03b900100175000905cb000401a5000d01df000305ad000d06fb000a0779000301b7000700ef0003055d0006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x03d100030067000806850005003d000605030011062b000501b1000901e70003064900070841000c08710009022300020313000500ef00080751001901330008021d000b0199000400590007020b0005033d0011085f0008082900050757000d05b3000f, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x008b000405e7000503a900080529000b078d000f063d0005067f00020281000b041b000e0823000d010f000704cd000302b3000406df0007067900020049000b031d000601610005017b0008079d000b060d000805cb00070841000501c1000704d50004, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x04e100030517000d06d3000301f3000300e5000703e5000307c9000304d5001705c9000b059900050025000b00b300050419000905bf000e03d7000503d100040529000707c300080371000902b3000a06c50003022d0002085900050685000200590005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x08530004037100070493000803f1000307e10003063d000d051b000e04eb000306a300020611000b01f7000300b500050653000902590013089b000b00fb0003069d000204e1001102570008021d0005060d0004084100090233000206a3000704a30006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0013000b06bb000201c1000f050b000402dd000d03d1002107e100050503000501fd00030823000a0071000908690010033700050623000403f5001d023b00020047000f0397001605d1000703f5000303c7001d0445000503a100070239000203fd0007, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 6) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5

theorem OMA.solution : OMA.R_oeis_a242441_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  let a := n-2149
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 2149+25*(a/25)+(a%25) = n by omega] at h
  exact ⟨_,_,h.1,h.2.1,ok _ h.2.2.1,h.2.2.2⟩
