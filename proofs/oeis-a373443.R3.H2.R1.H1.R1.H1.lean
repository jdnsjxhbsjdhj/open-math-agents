import OMAReductions.R_oeis_a373443_R3_H2_R1_H1_R1

/-!
# Reflected residue cover for the first A373443 band

Credit: @MonMothma1ABY. Step oeis-a373443.R3.H2.R1.H1.R1.H1.
Source: https://oeis.org/A373443
Source: https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf
Source: https://github.com/lefttosolve2/open-math-agents/pull/371134

This proves the reflected-residue step of #371134, following #370144 and
#368903. The motivating conjecture is by Somu and Tran. OEIS entry by Duc
Van Khanh Tran and Lean statement by darealpandaboi. The parent uses
ddanila's congruence approach and Ali Romman's multiplier argument.

For each of 16 intervals write n as 2L² + x + 1155z with 0 ≤ x < 1155.
The hints are stored in base 2^30. The four fields of an entry have
9, 4, 8 and 9 bits. They give an odd modulus, a binary exponent, a
starting q and a multiplier. The inverse relation for this multiplier
need not be assumed. We test the desired equalities directly.

Each bit certifies one witness. If the modulus divides 1155, one bit
can cover the entire row. Otherwise copy the mask at multiples of
the modulus and translate to account for the offset 2L²+x. The rows
are grouped in blocks of 105 for the kernel calculation. A block
certificate stores its first offset together with the proof of coverage.
-/

/-!
# A373443. Reflected roots on the first binary band
Only the bits set by checked witnesses are used. The packed hints do not
need any correctness assumption. All arithmetic is in the natural numbers.
-/

namespace RefCover

def validQ (L U A s p q : Nat) : Bool :=
  65536 == 2*A*s && 0 < s && p%2 == 1 && p ≤ 2*(2*A) && 2*q ≤ p &&
  U ≤ 2*A*p &&
  (2*A*p ≤ L+2*A*q ||
    (p ≤ 2*A && A*p ≤ L &&
    2*U^2 ≤ (L+2*A*q-A*p)*(2*(L+2*A*q-A*p)-1) + 2*(A*p)^2))

def residues (L U a p b u q₀ count : Nat) : Nat :=
  let A := 2^a
  let s := 65536/(2*A)
  Nat.rec (motive := fun _ => Nat) 0 (fun j m =>
    let q := q₀+j
    let h := (2*(2*A)*q)^2
    let r := ((h-1)*u)%p
    if validQ L U A s p q && h%p == (8*b*r+1)%p
    then m ||| (1 <<< r) else m) count

def periodic (m p Z depth : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) m (fun i v =>
    let w := p <<< i
    if w < Z+p then v ||| (v <<< w) else v) depth

def full (Z : Nat) : Nat := (1 <<< Z)-1

def entry (L U Z code x : Nat) : Nat :=
  let p := code%512
  let a := code/512%16
  let q₀ := code/8192%256
  let u := code/2097152%512
  let b := if 1155%p == 0 then 1 else 1155
  let m := residues L U a p b u q₀ (p/2+1-q₀)
  if 1155%p == 0 then
    if m.testBit (x%p) then full Z else 0
  else
    let off := (8*x*u)%p
    if (1155*off)%p == x%p then periodic m p Z 21 >>> off else 0

def row (L U Z x : Nat) : Nat → Nat → Nat → Bool
  | 0, _, acc => acc &&& full Z == full Z
  | count+1, code, acc =>
    if acc &&& full Z == full Z then true
    else row L U Z x count (code/1073741824) (acc ||| entry L U Z code x)

def block (L U size code first len : Nat) : Bool :=
  let Z := (2*U^2-2*L^2)/1155+1
  Nat.rec (motive := fun _ => Bool) true (fun i b =>
    b && row L U Z (2*L^2+(first+i)) size code 0) len

end RefCover

namespace RefCover

lemma residues_ok {L U a p b u q₀ count r : ℕ}
    (bit : (residues L U a p b u q₀ count).testBit r = true) :
    ∃ A s q : ℕ, (∃ a : ℕ, A = 2^a) ∧ 65536 = 2*A*s ∧ 0 < s ∧ Odd p ∧
      p ≤ 2*(2*A) ∧ 2*q ≤ p ∧ U ≤ 2*A*p ∧
      (2*A*p ≤ L+2*A*q ∨ p ≤ 2*A ∧ A*p ≤ L ∧
        2*U^2 ≤ (L+2*A*q-A*p)*(2*(L+2*A*q-A*p)-1) + 2*(A*p)^2) ∧
      (2*(2*A)*q)^2 ≡ 8*b*r+1 [MOD p] := by
  induction count with
  | zero => simp [residues] at bit
  | succ j ih =>
    unfold residues at bit
    dsimp only at bit
    split at bit
    · rename_i ok
      rw [Nat.testBit_or, Bool.or_eq_true] at bit
      rcases bit with old | hit
      · exact ih old
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hit
      simp only [decide_eq_true_eq] at hit
      subst r
      simp only [validQ, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨scale, sp⟩, op⟩, pp⟩, qp⟩, top⟩, win⟩, sq⟩ := ok
      refine ⟨2^a, 65536/(2*2^a), q₀+j, ⟨a,rfl⟩, scale, sp, Nat.odd_iff.mpr op,
        pp, qp, top, ?_, sq⟩
      exact win.imp_right fun w => ⟨w.1.1, w.1.2, w.2⟩
    · exact ih bit

end RefCover

namespace RefCover

/-- Each doubling translates the mask by a multiple of its period. -/
private lemma entry_periodic {m p Z depth z : ℕ}
    (h : (periodic m p Z depth).testBit z = true) :
    ∃ r : ℕ, m.testBit r = true ∧ r ≡ z [MOD p] := by
  induction depth generalizing z with
  | zero => exact ⟨z, h, Nat.ModEq.refl _⟩
  | succ i ih =>
    let w := p <<< i
    let v := periodic m p Z i
    change (if w < Z+p then v ||| (v <<< w) else v).testBit z = true at h
    split at h
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih h
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨r,bit,eq⟩ := ih h.2
      refine ⟨r,bit,eq.trans ?_⟩
      rw [Nat.modEq_iff_dvd' (Nat.sub_le z w), Nat.sub_sub_self h.1]
      exact ⟨2^i, Nat.shiftLeft_eq p i⟩
    · exact ih h

/-- A set bit in an entry always comes from a verified residue. The
offset is used only after its modular identity has been checked. -/
lemma entry_ok {L U Z code x z : ℕ} (h : (entry L U Z code x).testBit z = true) :
    ∃ a p b u q₀ count r : ℕ,
      (residues L U a p b u q₀ count).testBit r = true ∧ b*r ≡ x+1155*z [MOD p] := by
  let p := code%512
  let a := code/512%16
  let q₀ := code/8192%256
  let u := code/2097152%512
  let b := if 1155%p == 0 then 1 else 1155
  let count := p/2+1-q₀
  let m := residues L U a p b u q₀ count
  let off := (8*x*u)%p
  change (if 1155%p == 0 then
      if m.testBit (x%p) then full Z else 0
    else
      if (1155*off)%p == x%p then periodic m p Z 21 >>> off else 0).testBit z = true at h
  simp only [beq_iff_eq] at h
  refine ⟨a,p,b,u,q₀,count,?_⟩
  split at h
  · rename_i hd
    split at h
    · rename_i hm
      refine ⟨x%p,hm,?_⟩
      have dz : 1155*z ≡ 0 [MOD p] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd) _)
      rw [show b = 1 by simp [b,hd], one_mul]
      simpa only [add_zero] using (Nat.mod_modEq x p).add dz.symm
    · simp at h
  · rename_i hd
    split at h
    · rename_i ho
      rw [Nat.testBit_shiftRight] at h
      obtain ⟨r,bit,eq⟩ := entry_periodic h
      refine ⟨r,bit,?_⟩
      rw [show b = 1155 by simp [b,hd]]
      apply (eq.mul_left 1155).trans
      rw [mul_add]
      exact (show 1155*off ≡ x [MOD p] from ho).add (Nat.ModEq.refl _)
    · simp at h

end RefCover

namespace RefCover

private lemma covered_bit {Z z acc : ℕ}
    (h : (acc &&& full Z == full Z) = true) (hz : z < Z) :
    acc.testBit z = true := by
  have eq := congrArg (fun n : ℕ => n.testBit z) (eq_of_beq h)
  simpa only [Nat.testBit_and, full, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    decide_eq_true hz, Bool.and_true] using eq

/-- If the initial accumulator misses this bit, some checked entry must set it.
The row may stop as soon as all the required bits are covered. -/
private lemma row_entry_bit {L U Z x size code acc z : ℕ}
    (h : row L U Z x size code acc = true) (hz : z < Z)
    (miss : acc.testBit z = false) :
    ∃ c : ℕ, (entry L U Z c x).testBit z = true := by
  induction size generalizing code acc with
  | zero =>
    rw [row] at h
    exact False.elim (Bool.false_ne_true (miss.symm.trans (covered_bit h hz)))
  | succ size ih =>
    rw [row] at h
    split at h
    · rename_i done
      exact False.elim (Bool.false_ne_true (miss.symm.trans (covered_bit done hz)))
    · cases hit : (entry L U Z code x).testBit z with
      | true => exact ⟨code, hit⟩
      | false =>
        apply ih h
        rw [Nat.testBit_or, miss, hit]
        rfl

private lemma block_row {L U size code first len x : ℕ}
    (h : block L U size code first len = true) (lo : first ≤ x) (hi : x < first+len) :
    row L U ((2*U^2-2*L^2)/1155+1) (2*L^2+x) size code 0 = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    unfold block at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    obtain ⟨prev, last⟩ := h
    rcases lt_or_eq_of_le (show x ≤ first + len by omega) with hl | he
    · exact ih prev hl
    · rw [he]
      exact last

lemma block_ok {L U size code first len x z : ℕ}
    (h : block L U size code first len = true)
    (lo : first ≤ x) (hi : x < first+len) (hz : z < (2*U^2-2*L^2)/1155+1) :
    ∃ c : ℕ, (entry L U ((2*U^2-2*L^2)/1155+1) c (2*L^2+x)).testBit z = true := by
  exact row_entry_bit (block_row h lo hi) hz (by simp)

end RefCover

namespace RefCover

def Witness (n : ℕ) : Prop :=
    ∃ L U A s p q : ℕ, (∃ a : ℕ, A = 2^a) ∧ 65536 = 2*A*s ∧ 0 < s ∧
      Odd p ∧ p ≤ 2*(2*A) ∧ 2*q ≤ p ∧ 2*L^2 ≤ n ∧ n ≤ 2*U^2 ∧ U ≤ 2*A*p ∧
      (2*A*p ≤ L+2*A*q ∨
        p ≤ 2*A ∧ A*p ≤ L ∧
        2*U^2 ≤ (L+2*A*q-A*p)*(2*(L+2*A*q-A*p)-1) + 2*(A*p)^2) ∧
      (2*(2*A)*q)^2 ≡ 8*n+1 [MOD p]

/-- Write n as the start of its row plus 1155 times an offset. The row
is assigned to one of eleven blocks. A bit in any entry supplies a
tuple satisfying both the size inequalities and the congruence. -/
theorem window {L U size code : ℕ}
    (h : ∀ i < 11, block L U size code (i*105) 105 = true)
    (n : ℕ) (lo : 2*L^2 ≤ n) (hi : n ≤ 2*U^2) : Witness n := by
  let x := (n-2*L^2)%1155
  let z := (n-2*L^2)/1155
  have hx : x < 1155 := Nat.mod_lt _ (by decide)
  have hz : z < (2*U^2-2*L^2)/1155+1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hi _))
  have ex : 2*L^2+x+1155*z = n := by
    unfold x z
    rw [add_assoc, Nat.mod_add_div, Nat.add_sub_of_le lo]
  obtain ⟨c,bit⟩ := block_ok (x := x) (h (x/105) (by omega)) (by omega) (by omega) hz
  obtain ⟨a,p,b,u,q₀,count,r,hit,hr⟩ := entry_ok bit
  obtain ⟨A,s,q,ha,ds,sp,op,pa,qp,pu,gap,eq⟩ := residues_ok hit
  refine ⟨L,U,A,s,p,q,ha,ds,sp,op,pa,qp,lo,hi,pu,gap,?_⟩
  rw [ex] at hr
  rw [mul_assoc 8 b r] at eq
  exact eq.trans ((hr.mul_left 8).add_right 1)

end RefCover

namespace RefCover

def hints0 : ℕ := 0x541f42f933abdd4304126702026034260f6175da0434cc0def6f018850d43e4126b1e9049b5426b0b51533bd9c64670b3190cc9642e7d0df0a8458762ec2f61068fc9c54c7b0e3292ebd749cb6f5b491e43944e5b0ad0885d0ac521f43b531dc3a4c4a2f511d9cc3bca44f0a7309c43c4501d43d1409c94d0496f4b0803d87c16134294991c28c20650fb0d9ebcf4341f24f2b0c49fce83b09d849cbce44c6ef375719bccc20076133e8bc25c962b0950582d094384af251404c924800f2470a0dbc6c2232f193185c22c1c2af150484c22404036110100f00c0205a070381e02c0403a05

set_option maxHeartbeats 3500000 in
def c0_0 : { x : ℕ // block 65536 69632 61 hints0 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c0_1 : { x : ℕ // block 65536 69632 61 hints0 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c0_2 : { x : ℕ // block 65536 69632 61 hints0 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c0_3 : { x : ℕ // block 65536 69632 61 hints0 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c0_4 : { x : ℕ // block 65536 69632 61 hints0 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c0_5 : { x : ℕ // block 65536 69632 61 hints0 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c0_6 : { x : ℕ // block 65536 69632 61 hints0 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c0_7 : { x : ℕ // block 65536 69632 61 hints0 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c0_8 : { x : ℕ // block 65536 69632 61 hints0 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c0_9 : { x : ℕ // block 65536 69632 61 hints0 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c0_10 : { x : ℕ // block 65536 69632 61 hints0 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked0 : ∀ i < 11, block 65536 69632 61 hints0 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c0_0.property
  · exact c0_1.property
  · exact c0_2.property
  · exact c0_3.property
  · exact c0_4.property
  · exact c0_5.property
  · exact c0_6.property
  · exact c0_7.property
  · exact c0_8.property
  · exact c0_9.property
  · exact c0_10.property

def hints1 : ℕ := 0xdb5ebf344172fc909d8bf05c356fbb0202e035cd4efb787d0bec5773efaf8fcabe972126fa33c44be6430452671090c99576890d33b40be4406234350f9149aca27f0c719bebe347a4526d0a84d874e47b0c5069149c670eaf850ba1c37c843b261041cc3054c870e30437bdfd24850e51488d0ed046f0bf532143a692d6f7b1506d0be4ccaf751da043bcc2810f1140850f4260d617302fbdbc201161f5096c2d4207b0fb152bbd9c64570b32b0f49fc642b2598ba8bd84d6751012926bd749c96f5b1392c2b492392830884d0adf06f1070586d10cc482f5129994434a43f0a72498c43c501f253411dbd2c04078110583d0a526370a30d96bcf4341724f3a0ac2761252f391313bcdd5c46f330801584cfa1f0972586c25416074250e0abc94500b2490081e81c0403c030381e02c0403a05

set_option maxHeartbeats 3500000 in
def c1_0 : { x : ℕ // block 69632 73728 82 hints1 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c1_1 : { x : ℕ // block 69632 73728 82 hints1 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c1_2 : { x : ℕ // block 69632 73728 82 hints1 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c1_3 : { x : ℕ // block 69632 73728 82 hints1 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c1_4 : { x : ℕ // block 69632 73728 82 hints1 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c1_5 : { x : ℕ // block 69632 73728 82 hints1 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c1_6 : { x : ℕ // block 69632 73728 82 hints1 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c1_7 : { x : ℕ // block 69632 73728 82 hints1 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c1_8 : { x : ℕ // block 69632 73728 82 hints1 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c1_9 : { x : ℕ // block 69632 73728 82 hints1 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c1_10 : { x : ℕ // block 69632 73728 82 hints1 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked1 : ∀ i < 11, block 69632 73728 82 hints1 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c1_0.property
  · exact c1_1.property
  · exact c1_2.property
  · exact c1_3.property
  · exact c1_4.property
  · exact c1_5.property
  · exact c1_6.property
  · exact c1_7.property
  · exact c1_8.property
  · exact c1_9.property
  · exact c1_10.property

def hints2 : ℕ := 0x148950ed4c8f0e90c0fc99cf0f2f99140950f4768d0ef30a343c4201361f108ec994ece2f91289bc31c66daf8d082243ece46b0c52b1149fe70caf85210cc984d6851010418c3049243283042fbdfd045f0bf7c20441e92b6f7b0588510c04098111505d0bca67d10d932abdd4927b10f048f4a24260b6173027bdbc1c75115318eca2d424b0b51523bd9c801d447089bc46464470b31908c964286d11b8ba0bd84a47af5d271dbd6c4e3b0ad0883d0acc462f51290bc29c50172534115bd2c160b4294989c28c363af3d0d03c93ce81b09d848cbce44c2ef375709bccc20036130081e81c0403c030100e8140e0580b

set_option maxHeartbeats 3500000 in
def c2_0 : { x : ℕ // block 73728 77824 64 hints2 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c2_1 : { x : ℕ // block 73728 77824 64 hints2 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c2_2 : { x : ℕ // block 73728 77824 64 hints2 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c2_3 : { x : ℕ // block 73728 77824 64 hints2 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c2_4 : { x : ℕ // block 73728 77824 64 hints2 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c2_5 : { x : ℕ // block 73728 77824 64 hints2 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c2_6 : { x : ℕ // block 73728 77824 64 hints2 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c2_7 : { x : ℕ // block 73728 77824 64 hints2 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c2_8 : { x : ℕ // block 73728 77824 64 hints2 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c2_9 : { x : ℕ // block 73728 77824 64 hints2 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c2_10 : { x : ℕ // block 73728 77824 64 hints2 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked2 : ∀ i < 11, block 73728 77824 64 hints2 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c2_0.property
  · exact c2_1.property
  · exact c2_2.property
  · exact c2_3.property
  · exact c2_4.property
  · exact c2_5.property
  · exact c2_6.property
  · exact c2_7.property
  · exact c2_8.property
  · exact c2_9.property
  · exact c2_10.property

def hints3 : ℕ := 0x176fefaf0102e044ac4b27f0824c3ec3e3f26b0187d0d4d6911015d9dc34e3eeafa524924a0f20e6fa37c23c41c16254430c0dc99ca68d10d3c34be64928b10f04914a24423326531914a2cecc2f910721c454a25f0c708a1446466baf8d0a20c46ce45b0c52008511e70aaf85210ac98416116250414c30420098130427bdfc501f4494113c2fc3877125a4a5bdec541342f258e4a564c8af750982585cfa35297301fbdbd423b0b5151bbd9c64370b31906c9662e62f612916bd749c56f5b138ac2b4220b42b3110bd44a41f0a71403c94d0436f4b0581d0a526170a30081e81c0403c030100e8140e0580b

set_option maxHeartbeats 3500000 in
def c3_0 : { x : ℕ // block 77824 81920 63 hints3 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c3_1 : { x : ℕ // block 77824 81920 63 hints3 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c3_2 : { x : ℕ // block 77824 81920 63 hints3 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c3_3 : { x : ℕ // block 77824 81920 63 hints3 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c3_4 : { x : ℕ // block 77824 81920 63 hints3 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c3_5 : { x : ℕ // block 77824 81920 63 hints3 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c3_6 : { x : ℕ // block 77824 81920 63 hints3 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c3_7 : { x : ℕ // block 77824 81920 63 hints3 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c3_8 : { x : ℕ // block 77824 81920 63 hints3 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c3_9 : { x : ℕ // block 77824 81920 63 hints3 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c3_10 : { x : ℕ // block 77824 81920 63 hints3 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked3 : ∀ i < 11, block 77824 81920 63 hints3 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c3_0.property
  · exact c3_1.property
  · exact c3_2.property
  · exact c3_3.property
  · exact c3_4.property
  · exact c3_5.property
  · exact c3_6.property
  · exact c3_7.property
  · exact c3_8.property
  · exact c3_9.property
  · exact c3_10.property

def hints4 : ℕ := 0xa24c46d76defaf2009511c3e3726b14095124061b4350584d89576670d38fb2be9720c6fa30e22c494080780d25914a54302f2673e90ca5cf0b2f990802604c422b2653b28be455c7d1332893c31c669af8d131e44dce44b0c5849d44e4e83b29d9c22be14341d44f2108c984366f13d0410c304107ef7f410fc2fe9276f7b1503d0be4c6af750981d85cc05ef6f508ac2d4544ef671909c2cc64132598b90bd84a43af5d270dbd6c4e1b0ad0881d0acc422f510100f00c0205a070100f0140e0380b

set_option maxHeartbeats 3500000 in
def c4_0 : { x : ℕ // block 81920 86016 52 hints4 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c4_1 : { x : ℕ // block 81920 86016 52 hints4 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c4_2 : { x : ℕ // block 81920 86016 52 hints4 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c4_3 : { x : ℕ // block 81920 86016 52 hints4 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c4_4 : { x : ℕ // block 81920 86016 52 hints4 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c4_5 : { x : ℕ // block 81920 86016 52 hints4 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c4_6 : { x : ℕ // block 81920 86016 52 hints4 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c4_7 : { x : ℕ // block 81920 86016 52 hints4 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c4_8 : { x : ℕ // block 81920 86016 52 hints4 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c4_9 : { x : ℕ // block 81920 86016 52 hints4 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c4_10 : { x : ℕ // block 81920 86016 52 hints4 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked4 : ∀ i < 11, block 81920 86016 52 hints4 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c4_0.property
  · exact c4_1.property
  · exact c4_2.property
  · exact c4_3.property
  · exact c4_4.property
  · exact c4_5.property
  · exact c4_6.property
  · exact c4_7.property
  · exact c4_8.property
  · exact c4_9.property
  · exact c4_10.property

def hints5 : ℕ := 0x389b125531dc38c1a3b27125934a5426e2fc10b9bc37cfa4b29770b5beedcccefb7572444cc080780d1e8cc9b44c8d13787b0bec6128d1393a11ca7576befaf0d08d13c3e2f26b0da244f406174355d95c34e3eaafa5c829be8c1611629498fca8c30272671407d14cf092f99411d452c4223265290e4a9cec82f91288fc31c667af8d390ec316706af852106c98410330c10417bdfd042f0bfa495bdec540b42f9312bdd42605617300fbdbd421b0b5150bbd9c64170b31902c9662e22f61010170140403c030081681c0e0380b

set_option maxHeartbeats 3500000 in
def c5_0 : { x : ℕ // block 86016 90112 55 hints5 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c5_1 : { x : ℕ // block 86016 90112 55 hints5 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c5_2 : { x : ℕ // block 86016 90112 55 hints5 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c5_3 : { x : ℕ // block 86016 90112 55 hints5 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c5_4 : { x : ℕ // block 86016 90112 55 hints5 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c5_5 : { x : ℕ // block 86016 90112 55 hints5 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c5_6 : { x : ℕ // block 86016 90112 55 hints5 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c5_7 : { x : ℕ // block 86016 90112 55 hints5 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c5_8 : { x : ℕ // block 86016 90112 55 hints5 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c5_9 : { x : ℕ // block 86016 90112 55 hints5 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c5_10 : { x : ℕ // block 86016 90112 55 hints5 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked5 : ∀ i < 11, block 86016 90112 55 hints5 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c5_0.property
  · exact c5_1.property
  · exact c5_2.property
  · exact c5_3.property
  · exact c5_4.property
  · exact c5_5.property
  · exact c5_6.property
  · exact c5_7.property
  · exact c5_8.property
  · exact c5_9.property
  · exact c5_10.property

def hints6 : ℕ := 0x144defcfdb36bf35246b0e51034bf25264b2a35319c38c1a332710584d8a4502545309b0bf05048d14b0b97c37ca4472a770adbeecc487151732bbedc7a2b26d87a8bec4221162b5da7bebc3e2726b138f4ab49c7715b0184d0d576470d38fa2be94a47315dc821be8c080580d0c07c99cf072f991086c994ec62f91288bc31c665af8d390ac316704af852104c98410230c1040fbdfd041f0bfa48dbdec540742f930abdd42603617010170140403c030081681c0e05a0b

set_option maxHeartbeats 3500000 in
def c6_0 : { x : ℕ // block 90112 94208 49 hints6 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c6_1 : { x : ℕ // block 90112 94208 49 hints6 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c6_2 : { x : ℕ // block 90112 94208 49 hints6 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c6_3 : { x : ℕ // block 90112 94208 49 hints6 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c6_4 : { x : ℕ // block 90112 94208 49 hints6 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c6_5 : { x : ℕ // block 90112 94208 49 hints6 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c6_6 : { x : ℕ // block 90112 94208 49 hints6 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c6_7 : { x : ℕ // block 90112 94208 49 hints6 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c6_8 : { x : ℕ // block 90112 94208 49 hints6 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c6_9 : { x : ℕ // block 90112 94208 49 hints6 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c6_10 : { x : ℕ // block 90112 94208 49 hints6 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked6 : ∀ i < 11, block 90112 94208 49 hints6 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c6_0.property
  · exact c6_1.property
  · exact c6_2.property
  · exact c6_3.property
  · exact c6_4.property
  · exact c6_5.property
  · exact c6_6.property
  · exact c6_7.property
  · exact c6_8.property
  · exact c6_9.property
  · exact c6_10.property

def hints7 : ℕ := 0x2913ca9c221562b7037bf7c766f0ef3126c544521b43b1392cab41cc6fd35318c3a49c9115b0a83587544befcf2923c5776cbafcd4916c3962e8b161102cbf2464234595315c38c1a2b2711910cacc26a2fc11520459c2e4f0df0982605d423f2b570a5beedcc8efb71e88c9b4080580d301c45be1e82fb15d9fbebc3e1f26b0183d0d576370d38f9abe972066fa30c05c99cf052f991084c994ec42f912887c31c663af8d3906c316702af852102c98410130c1010170140403c030081681c0e07a0b

set_option maxHeartbeats 3500000 in
def c7_0 : { x : ℕ // block 94208 98304 52 hints7 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c7_1 : { x : ℕ // block 94208 98304 52 hints7 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c7_2 : { x : ℕ // block 94208 98304 52 hints7 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c7_3 : { x : ℕ // block 94208 98304 52 hints7 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c7_4 : { x : ℕ // block 94208 98304 52 hints7 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c7_5 : { x : ℕ // block 94208 98304 52 hints7 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c7_6 : { x : ℕ // block 94208 98304 52 hints7 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c7_7 : { x : ℕ // block 94208 98304 52 hints7 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c7_8 : { x : ℕ // block 94208 98304 52 hints7 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c7_9 : { x : ℕ // block 94208 98304 52 hints7 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c7_10 : { x : ℕ // block 94208 98304 52 hints7 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked7 : ∀ i < 11, block 94208 98304 52 hints7 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c7_0.property
  · exact c7_1.property
  · exact c7_2.property
  · exact c7_3.property
  · exact c7_4.property
  · exact c7_5.property
  · exact c7_6.property
  · exact c7_7.property
  · exact c7_8.property
  · exact c7_9.property
  · exact c7_10.property

def hints8 : ℕ := 0x2928c57686e6ff30803d87c64294598ba7c58696d6feb1913cacc260b8171406d0f45499167ce33bf9d424d2b53098c3c5c0befdf1d97c3bcc09116f1504d8bc521743b9321c5d41ca6fd35314c3a42a0b61d5127bf3f6c9afcda49f45ed244b0e51024bf25043d2bf5311c38c107517f0688c9c42682fc10b8fc37dc276fbb731bbedc7a1b26d8798bec5765efaf0f85c9ac060b4355d89c34e3e4afa5c811be8c080380d0c03c99cf032f991082c994ec22f91010170140403e030381e82c0203a07

set_option maxHeartbeats 3500000 in
def c8_0 : { x : ℕ // block 98304 102400 52 hints8 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c8_1 : { x : ℕ // block 98304 102400 52 hints8 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c8_2 : { x : ℕ // block 98304 102400 52 hints8 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c8_3 : { x : ℕ // block 98304 102400 52 hints8 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c8_4 : { x : ℕ // block 98304 102400 52 hints8 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c8_5 : { x : ℕ // block 98304 102400 52 hints8 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c8_6 : { x : ℕ // block 98304 102400 52 hints8 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c8_7 : { x : ℕ // block 98304 102400 52 hints8 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c8_8 : { x : ℕ // block 98304 102400 52 hints8 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c8_9 : { x : ℕ // block 98304 102400 52 hints8 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c8_10 : { x : ℕ // block 98304 102400 52 hints8 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked8 : ∀ i < 11, block 98304 102400 52 hints8 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c8_0.property
  · exact c8_1.property
  · exact c8_2.property
  · exact c8_3.property
  · exact c8_4.property
  · exact c8_5.property
  · exact c8_6.property
  · exact c8_7.property
  · exact c8_8.property
  · exact c8_9.property
  · exact c8_10.property

def hints9 : ℕ := 0x24c9f1759bb3bfdc20670fba4a645ee86c6ff34112cafc200d61f0424c5fc10492c12109518696b6feb1405d0f738aefe79c22c614c2530f17027bf7c764f0ef39104b14667b18d1484d0eca23d2c70721bf4d4c430e90a825875447efcfdb1ebf35243b0e5101cbf254c370e30686c9c42662fc10b8bc37dc256fbb7313bedc7a1326d0200e0361e42fb15d8fbebc3e0f26b0181d0d576170d38f8abe972026fa3010170140403e030381e82c0203a07

set_option maxHeartbeats 3500000 in
def c9_0 : { x : ℕ // block 102400 106496 47 hints9 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c9_1 : { x : ℕ // block 102400 106496 47 hints9 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c9_2 : { x : ℕ // block 102400 106496 47 hints9 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c9_3 : { x : ℕ // block 102400 106496 47 hints9 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c9_4 : { x : ℕ // block 102400 106496 47 hints9 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c9_5 : { x : ℕ // block 102400 106496 47 hints9 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c9_6 : { x : ℕ // block 102400 106496 47 hints9 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c9_7 : { x : ℕ // block 102400 106496 47 hints9 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c9_8 : { x : ℕ // block 102400 106496 47 hints9 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c9_9 : { x : ℕ // block 102400 106496 47 hints9 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c9_10 : { x : ℕ // block 102400 106496 47 hints9 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked9 : ∀ i < 11, block 102400 106496 47 hints9 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c9_0.property
  · exact c9_1.property
  · exact c9_2.property
  · exact c9_3.property
  · exact c9_4.property
  · exact c9_5.property
  · exact c9_6.property
  · exact c9_7.property
  · exact c9_8.property
  · exact c9_9.property
  · exact c9_10.property

def hints10 : ℕ := 0x292ad17b299ec434161f44341154afc10a917f210ad18410532c17c1bc41e70a3185248dca0ce44f2c519a64634a24d2c73598c404f8baffd3b24c644ac2f27f108951966eaeff70815c3ee86a6ff33c21c664200b61f0c08519c0805a0da5a5bfac501343dce23bf9cc2430f1701fbf7c763f0ef1483d0ec1c66fd3530cc3a42a0761d5117bf3f6c5afcd490ac3944052fc95309c38c1a132710990bf042e1f0df708dbeedcc2efb71e82c9b61e22fb1010170140403e030381e82c0203a07

set_option maxHeartbeats 3500000 in
def c10_0 : { x : ℕ // block 106496 110592 51 hints10 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c10_1 : { x : ℕ // block 106496 110592 51 hints10 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c10_2 : { x : ℕ // block 106496 110592 51 hints10 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c10_3 : { x : ℕ // block 106496 110592 51 hints10 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c10_4 : { x : ℕ // block 106496 110592 51 hints10 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c10_5 : { x : ℕ // block 106496 110592 51 hints10 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c10_6 : { x : ℕ // block 106496 110592 51 hints10 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c10_7 : { x : ℕ // block 106496 110592 51 hints10 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c10_8 : { x : ℕ // block 106496 110592 51 hints10 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c10_9 : { x : ℕ // block 106496 110592 51 hints10 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c10_10 : { x : ℕ // block 106496 110592 51 hints10 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked10 : ∀ i < 11, block 106496 110592 51 hints10 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c10_0.property
  · exact c10_1.property
  · exact c10_2.property
  · exact c10_3.property
  · exact c10_4.property
  · exact c10_5.property
  · exact c10_6.property
  · exact c10_7.property
  · exact c10_8.property
  · exact c10_9.property
  · exact c10_10.property

def hints11 : ℕ := 0x201e834e4592c5318fca2c1c7b11519abc634a2572c73b2ac644123b289108ad194926f10f299ac434f0a11990c0a519c161b4437c17c41c922f283c824c68e3e911a55d924b4c06136353594c4043e2346b3e26bff4ac2727f5d9ec6be6e8eff70811c3ee8686ff30802587e9676feb1403d0f7386efe7308cc3c5c05efdf1d8bc3bc520b43b0711bf4d4c230e90a815875443efcfdb0ebf35241b0e5100cbf254c170e30682c9c42622fc1010170140e09a0b0100f80c0203a07

set_option maxHeartbeats 3500000 in
def c11_0 : { x : ℕ // block 110592 114688 50 hints11 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c11_1 : { x : ℕ // block 110592 114688 50 hints11 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c11_2 : { x : ℕ // block 110592 114688 50 hints11 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c11_3 : { x : ℕ // block 110592 114688 50 hints11 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c11_4 : { x : ℕ // block 110592 114688 50 hints11 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c11_5 : { x : ℕ // block 110592 114688 50 hints11 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c11_6 : { x : ℕ // block 110592 114688 50 hints11 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c11_7 : { x : ℕ // block 110592 114688 50 hints11 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c11_8 : { x : ℕ // block 110592 114688 50 hints11 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c11_9 : { x : ℕ // block 110592 114688 50 hints11 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c11_10 : { x : ℕ // block 110592 114688 50 hints11 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked11 : ∀ i < 11, block 110592 114688 50 hints11 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c11_0.property
  · exact c11_1.property
  · exact c11_2.property
  · exact c11_3.property
  · exact c11_4.property
  · exact c11_5.property
  · exact c11_6.property
  · exact c11_7.property
  · exact c11_8.property
  · exact c11_9.property
  · exact c11_10.property

def hints12 : ℕ := 0xe22c494ecbd1911408d1240807a0d0c0bd19cf0b71992007d11c287711b0185d8d720ad1a3089cc4663eab1a55d954b4cc63728b071ac4543e2946b048cca25769d1af0101e0461e991b11e89d1b4925f10f2996c43416174437323c6ddc2871bb7c13c41c92272830b904b7cd6431013e1ebff4ac1f27f9b9bbfdc20370fba199bfcc200761fa595bfac500b43dce13bf9cc2230f1700fbf7c761f0ef1481d0ec1c26fd35304c3a42a0361d010170140e09a0b0100f80c0203c07

set_option maxHeartbeats 3500000 in
def c12_0 : { x : ℕ // block 114688 118784 50 hints12 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c12_1 : { x : ℕ // block 114688 118784 50 hints12 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c12_2 : { x : ℕ // block 114688 118784 50 hints12 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c12_3 : { x : ℕ // block 114688 118784 50 hints12 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c12_4 : { x : ℕ // block 114688 118784 50 hints12 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c12_5 : { x : ℕ // block 114688 118784 50 hints12 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c12_6 : { x : ℕ // block 114688 118784 50 hints12 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c12_7 : { x : ℕ // block 114688 118784 50 hints12 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c12_8 : { x : ℕ // block 114688 118784 50 hints12 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c12_9 : { x : ℕ // block 114688 118784 50 hints12 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c12_10 : { x : ℕ // block 114688 118784 50 hints12 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked12 : ∀ i < 11, block 114688 118784 50 hints12 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c12_0.property
  · exact c12_1.property
  · exact c12_2.property
  · exact c12_3.property
  · exact c12_4.property
  · exact c12_5.property
  · exact c12_6.property
  · exact c12_7.property
  · exact c12_8.property
  · exact c12_9.property
  · exact c12_10.property

def hints13 : ℕ := 0xc0cd19cf0c71993e91ca5c0807a0dc82fc68c06196358faf4695765f2d32590ca5416116250f8bd1ad76b51af0e1ec4961eb31b11407d1247a2d46d732ac6ddc2a51bb2006d11c286711b0b944b7c04078110898c464269d1c10689d1c4c62f28b5312cb8c1c5b115048aca24408d1c94911cb94924f10fdb2147342a0981d2992c435447f1cf0584d10df03f1072487ca0cd6331013e16bff4ac1727f9b93bfdc20270fba191bfcc200561fa58dbfac500743dce0bbf9cc2130f1010170140e09a0b0100f80c0205c07

set_option maxHeartbeats 3500000 in
def c13_0 : { x : ℕ // block 118784 122880 54 hints13 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c13_1 : { x : ℕ // block 118784 122880 54 hints13 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c13_2 : { x : ℕ // block 118784 122880 54 hints13 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c13_3 : { x : ℕ // block 118784 122880 54 hints13 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c13_4 : { x : ℕ // block 118784 122880 54 hints13 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c13_5 : { x : ℕ // block 118784 122880 54 hints13 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c13_6 : { x : ℕ // block 118784 122880 54 hints13 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c13_7 : { x : ℕ // block 118784 122880 54 hints13 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c13_8 : { x : ℕ // block 118784 122880 54 hints13 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c13_9 : { x : ℕ // block 118784 122880 54 hints13 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c13_10 : { x : ℕ // block 118784 122880 54 hints13 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked13 : ∀ i < 11, block 118784 122880 54 hints13 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c13_0.property
  · exact c13_1.property
  · exact c13_2.property
  · exact c13_3.property
  · exact c13_4.property
  · exact c13_5.property
  · exact c13_6.property
  · exact c13_7.property
  · exact c13_8.property
  · exact c13_9.property
  · exact c13_10.property

def hints14 : ℕ := 0xf8cd1ae12931395db1c6bc7a3346d1323c4de1ec51b15721c4cdccbf1b770af46ec20098130b974b7cfa3f297068bd1c426b51c1258eca554c592e30583d89524572e5102ac724386b125db29c734501b4495128c73c2a0b81d148558ed4c4f2e90727474c80174470a15c46c22531191d90cbbcc62728b7020477c1c4b1150488ca240405811248fc43ca63b10d0583d10df02f1072485ca0cd6231013e0ebff4ac0f27f9b8bbfdc20170fba189bfcc200361f010170140e09a0b0100f80c0205c07

set_option maxHeartbeats 3500000 in
def c14_0 : { x : ℕ // block 122880 126976 52 hints14 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c14_1 : { x : ℕ // block 122880 126976 52 hints14 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c14_2 : { x : ℕ // block 122880 126976 52 hints14 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c14_3 : { x : ℕ // block 122880 126976 52 hints14 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c14_4 : { x : ℕ // block 122880 126976 52 hints14 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c14_5 : { x : ℕ // block 122880 126976 52 hints14 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c14_6 : { x : ℕ // block 122880 126976 52 hints14 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c14_7 : { x : ℕ // block 122880 126976 52 hints14 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c14_8 : { x : ℕ // block 122880 126976 52 hints14 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c14_9 : { x : ℕ // block 122880 126976 52 hints14 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c14_10 : { x : ℕ // block 122880 126976 52 hints14 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked14 : ∀ i < 11, block 122880 126976 52 hints14 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c14_0.property
  · exact c14_1.property
  · exact c14_2.property
  · exact c14_3.property
  · exact c14_4.property
  · exact c14_5.property
  · exact c14_6.property
  · exact c14_7.property
  · exact c14_8.property
  · exact c14_9.property
  · exact c14_10.property

def hints15 : ℕ := 0x140ad14c3e3746b4129c52c7a3746d5db546be1ed51b1058558a5264f2a3733446ddc2cd1bb0b99cb7c26c91c1068cd1c4368b13d5318cb8c342344f0802604ce84329d1030472524612e584a0c4e42a0d81ddb2f47344c7f137512ec73d4c5d2e9072dc74d5c771331485d8ecfa372971d954bbdc0a51df258cca54c2512f1140558f4160d625ce25c79c385b1251405d126968f1eb0802607c80134470a11c46c04058110890c464c61f28b070ec454121b289248bc43ca62b10d0582d10df01f1072483ca0cd613101010170140e09a0b0100f80c0205c07

set_option maxHeartbeats 3500000 in
def c15_0 : { x : ℕ // block 126976 131072 58 hints15 x 105 = true } := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c15_1 : { x : ℕ // block 126976 131072 58 hints15 x 105 = true } := ⟨105, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c15_2 : { x : ℕ // block 126976 131072 58 hints15 x 105 = true } := ⟨210, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c15_3 : { x : ℕ // block 126976 131072 58 hints15 x 105 = true } := ⟨315, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c15_4 : { x : ℕ // block 126976 131072 58 hints15 x 105 = true } := ⟨420, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c15_5 : { x : ℕ // block 126976 131072 58 hints15 x 105 = true } := ⟨525, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c15_6 : { x : ℕ // block 126976 131072 58 hints15 x 105 = true } := ⟨630, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c15_7 : { x : ℕ // block 126976 131072 58 hints15 x 105 = true } := ⟨735, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c15_8 : { x : ℕ // block 126976 131072 58 hints15 x 105 = true } := ⟨840, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c15_9 : { x : ℕ // block 126976 131072 58 hints15 x 105 = true } := ⟨945, by decide +kernel⟩
set_option maxHeartbeats 3500000 in
def c15_10 : { x : ℕ // block 126976 131072 58 hints15 x 105 = true } := ⟨1050, by decide +kernel⟩

theorem checked15 : ∀ i < 11, block 126976 131072 58 hints15 (i*105) 105 = true := by
  intro i hi
  interval_cases i
  · exact c15_0.property
  · exact c15_1.property
  · exact c15_2.property
  · exact c15_3.property
  · exact c15_4.property
  · exact c15_5.property
  · exact c15_6.property
  · exact c15_7.property
  · exact c15_8.property
  · exact c15_9.property
  · exact c15_10.property
end RefCover

open RefCover

theorem OMA.solution : OMA.R_oeis_a373443_R3_H2_R1_H1_R1.H1 := by
  intro n lo hi
  by_cases h0 : n ≤ 9697230848
  · exact window checked0 n lo h0
  by_cases h1 : n ≤ 10871635968
  · exact window checked1 n (by omega) h1
  by_cases h2 : n ≤ 12113149952
  · exact window checked2 n (by omega) h2
  by_cases h3 : n ≤ 13421772800
  · exact window checked3 n (by omega) h3
  by_cases h4 : n ≤ 14797504512
  · exact window checked4 n (by omega) h4
  by_cases h5 : n ≤ 16240345088
  · exact window checked5 n (by omega) h5
  by_cases h6 : n ≤ 17750294528
  · exact window checked6 n (by omega) h6
  by_cases h7 : n ≤ 19327352832
  · exact window checked7 n (by omega) h7
  by_cases h8 : n ≤ 20971520000
  · exact window checked8 n (by omega) h8
  by_cases h9 : n ≤ 22682796032
  · exact window checked9 n (by omega) h9
  by_cases h10 : n ≤ 24461180928
  · exact window checked10 n (by omega) h10
  by_cases h11 : n ≤ 26306674688
  · exact window checked11 n (by omega) h11
  by_cases h12 : n ≤ 28219277312
  · exact window checked12 n (by omega) h12
  by_cases h13 : n ≤ 30198988800
  · exact window checked13 n (by omega) h13
  by_cases h14 : n ≤ 32245809152
  · exact window checked14 n (by omega) h14
  exact window checked15 n (by omega) hi.le
