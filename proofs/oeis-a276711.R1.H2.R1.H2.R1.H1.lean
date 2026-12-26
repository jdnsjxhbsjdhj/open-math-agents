import OMAReductions.R_oeis_a276711_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := n-(p/16)^(p%16)
  P q ∧ 2 ≤ p%16 ∧ q+(p/16)^(p%16)=n

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (5201+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x002400330028003600250072002c003200230033002700520022003500250012000200540028003200230052002500530022, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x00b3002400340024003200230053002400320022003200230012000200320022001200020012000200350025001200020053, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x002700120002005300290032002300540028003500220033002500120002003300250033002b00520028003300240034002b, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x003300270012000200360024003500250053002600320023003200230052002200f200220012000200120002003400220036, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x0024001200020052002a00350024003200230054002800340022003200230012000200330022003200230012000200350022, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0033002400120002005400260035002600320023007400240055002200330025001200020032002300330025005200220036, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x0028003300260036002b00740028003600240036002500550024003400260032002300520028003200220034006400120002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x00120002005300220032002300120002003600220032002300120002003600220034002500120002003600250033002b0052, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x0023005200220032002200120002001200020032002300120002005200220035002400120002005200630034002200320023, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0012000200530022003200220012000200120002003200230012000200550022003300240012000200720024003200230032, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x00220034002500120002003300250033006200520024003300250034002700b30024003200230052002900b2002200320023, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x003400240033002b005200240034002400320023007200280032002200320023001200020055002200120002001200020033, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a276711_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _
  obtain ⟨r,f⟩ := cover ((n-5201)/25) (by omega)
  have h := f ⟨(n-5201)%25,by omega⟩
  dsimp only at h
  rw [show 5201+25*((n-5201)/25)+(n-5201)%25 = n by omega] at h
  obtain ⟨a,b,c⟩ := h
  exact ⟨_,_,_,ok _ a,b,c⟩
