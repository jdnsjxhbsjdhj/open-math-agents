import OMAReductions.R_oeis_a238570_R1_H2_R1

-- Adapt the factorial sieve of SkylerIreland (proofs/oeis-a246810.R1.H1.lean).
namespace PrimeBlock


def wheel : ℕ := 0x9a3a078a5fe0221db8a2feba6a12e61d53edf89561090b4a1c230e95837b9df60e253931ef1fe51ca6002c14ce4356218d6d874fd1ea0234eb84617c6254a1b1a2dbbb1ada7084ee2a0229a8120d562c56594a1f1e98f16a69e6837457818d1c4d4719d113d64d3e744dc8324b7e538ee68560e92d38af7e5482730a35d2b0208488a4a416ac09c9fea0c07b0cff6519a8893ddb545bde21b9472a2593914ea2b77a7a57b45789bf6dae2d538e18e19b60078c2d281a67e4d1accd70ff7684e67513b0bdfd94f1123701d4e9e7fbdf9c3ab64360c298a5759591639e8ee04b8327fd54604ae4df18f1b46cd6283e346f9487490d8a7fad430f107334f5501b18453393447da6e743375e0b0a72a86cd694700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem wheel_eq : wheel = Nat.factorial 360 := by decide +kernel

def flag (n : ℕ) : ℕ :=
  if n ≤ 360 then if 2 ≤ n ∧ n.minFac = n then 1 else 0
  else if n.gcd wheel = 1 then 1 else 0

theorem flag_eq (n : ℕ) (hn : n < 361^2) :
    flag n = if n.Prime then 1 else 0 := by
  by_cases h : n ≤ 360
  · simp only [flag, if_pos h, Nat.prime_def_minFac]
  · have eqv : n.Coprime wheel ↔ n.Prime := by
      rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hle : 361^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · intro hp
        simpa [hp.minFac_eq] using (show 360 < n by omega)
    simp only [flag, if_neg h]
    change (if n.Coprime wheel then 1 else 0) = _
    simp only [eqv]

def countInterval (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countInterval base k + flag (base+k)

theorem count_add_interval (base k : ℕ) (h : base+k ≤ 361^2) :
    Nat.count Nat.Prime (base+k) = Nat.count Nat.Prime base + countInterval base k := by
  induction k with
  | zero => simp [countInterval]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ, ih (by omega), countInterval,
      flag_eq _ (by omega), Nat.add_assoc]



-- Values at squares, packed sixteen at a time. The checked increments
-- partition the integers from 2 through 360^2, with no overlapping counts.
private def word : ℕ → ℕ
  | 0 => 0x0030002c00270022001e001900160012000f000b000900060004000200000000
  | 1 => 0x00a2009a009200890081007a007200690063005c0055004e00480042003d0036
  | 2 => 0x0149013f01320127011b0112010700fb00f000e400db00d200c800bf00b500ac
  | 3 => 0x02250214020701f701e701da01c901bd01b201a501990189017a016f01650156
  | 4 => 0x032b0319030b02f502e302d202c102b202a3028e028102700261025202420234
  | 5 => 0x0461044c04350422040e03fa03e803d603c003ab039b038a03760363034f0342
  | 6 => 0x05bf05a7058f05780565054d05380523050e04fa04e404cd04b804a1048b0476
  | 7 => 0x07550738071d070406e606cf06b306960683066e0651063a0624060b05f305da
  | 8 => 0x090608e908c808af088e0873085d08460828080907f007d407b8079c0784076c
  | 9 => 0x0ae40ac50aa90a8e0a700a4d0a2f0a1409f309d309b90998097a0958093e091e
  | 10 => 0x0ce60cca0ca90c8b0c6a0c490c230c040be30bc20ba40b870b630b430b230b02
  | 11 => 0x0f1c0efa0ed30eb50e930e6f0e480e290e010ddf0db80d940d6c0d4f0d310d0a
  | 12 => 0x11801154112c110010d910af108c106b1044101f0ff90fd40fb20f920f690f44
  | 13 => 0x13f213c9139e1372134e132312f912d512ad12871263123d121311ed11c711a3
  | 14 => 0x16a0166f1642161415eb15c21592156b1542151514ec14c6149a146d14471420
  | 15 => 0x195f1936190e18dd18b018831858182a180317d517ab17821750172616fa16cb
  | 16 => 0x1c541c261bf91bc41b911b5f1b301afe1ad51aa71a7f1a4f1a1c19ec19c3198e
  | 17 => 0x1f751f3f1f0e1ed31ea21e6d1e3f1e0e1de21daa1d781d4b1d1a1ce71cb71c84
  | 18 => 0x22a622752241220921d12198216b213a210420d520a2206f203b20061fd81fa7
  | 19 => 0x261125d5259f256c253524fa24c82491245d242c23f523bb23812351231922e0
  | 20 => 0x298f2954291b28e228af2871283a27fe27cf278f275d272626ec26b3267f264d
  | 21 => 0x2d3a2d022cc42c872c472c0a2bce2b972b5a2b212aeb2aa92a732a3b2a0429c2
  | 22 => 0x2f632f202ede2ea02e6a2e2f2df22db52d79
  | _ => 0

private def piSq (i : ℕ) := (word (i/16) >>> (16*(i%16))) % 65536

private abbrev Step (i : ℕ) : Prop :=
  piSq (i+1) = piSq i + countInterval (i^2+1) (2*i+1)

private def GroupOK (j : ℕ) : Prop := ∀ i : Fin 12, Step (12*j+i.val)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g0 : GroupOK 0 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g1 : GroupOK 1 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g2 : GroupOK 2 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g3 : GroupOK 3 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g4 : GroupOK 4 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g5 : GroupOK 5 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g6 : GroupOK 6 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g7 : GroupOK 7 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g8 : GroupOK 8 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g9 : GroupOK 9 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g10 : GroupOK 10 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g11 : GroupOK 11 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g12 : GroupOK 12 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g13 : GroupOK 13 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g14 : GroupOK 14 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g15 : GroupOK 15 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g16 : GroupOK 16 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g17 : GroupOK 17 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g18 : GroupOK 18 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g19 : GroupOK 19 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g20 : GroupOK 20 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g21 : GroupOK 21 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g22 : GroupOK 22 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g23 : GroupOK 23 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g24 : GroupOK 24 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g25 : GroupOK 25 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g26 : GroupOK 26 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g27 : GroupOK 27 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g28 : GroupOK 28 := by unfold GroupOK; decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem g29 : GroupOK 29 := by unfold GroupOK; decide +kernel

private theorem allGroups (j : ℕ) (hj : j < 30) : GroupOK j := by
  interval_cases j
  · exact g0
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · exact g5
  · exact g6
  · exact g7
  · exact g8
  · exact g9
  · exact g10
  · exact g11
  · exact g12
  · exact g13
  · exact g14
  · exact g15
  · exact g16
  · exact g17
  · exact g18
  · exact g19
  · exact g20
  · exact g21
  · exact g22
  · exact g23
  · exact g24
  · exact g25
  · exact g26
  · exact g27
  · exact g28
  · exact g29

theorem counted (n : ℕ) (hn : n ≤ 360) : Nat.primeCounting (n^2) = piSq n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have e := allGroups (n/12) (by omega) ⟨n%12,by omega⟩
    dsimp only at e
    rw [show 12*(n/12)+n%12 = n by omega] at e
    have he : n^2+1+(2*n+1) = (n+1)^2+1 := by ring
    have hle : (n+1)^2 ≤ 360^2 := Nat.pow_le_pow_left hn 2
    have hb := count_add_interval (n^2+1) (2*n+1) (by omega)
    rw [he] at hb
    change Nat.primeCounting ((n+1)^2) =
      Nat.primeCounting (n^2) + countInterval (n^2+1) (2*n+1) at hb
    rw [hb,ih (by omega)]
    exact e.symm

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private abbrev fits (n k : ℕ) : Prop :=
  0 < k ∧ k < n ∧ P (piSq (k+1) - piSq k) ∧ P (piSq n - piSq k)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem tab : ∃ row : ℕ, ∀ i : Fin 300,
    fits (61+i.val) ((row >>> (16*i.val))%65536) :=
  ⟨0x01670163015c016301630162016100f4015a015c011c015c013a015a0101011c01570147014e012200f40109010901260147014e014700e7011a010c013a014701470122013a0122011c01260122013a01220100012201220107013a0126011a01220100011a0100010c0109010c0122012600eb010901220109010c011c010c01260126010c011c00e70122011c010700f901090109011c00f4011a0109010000eb00eb00f000ff00f400da01090100010701070107010c01070109010900c6010700e701000100010001010101010000ff00fe00f000c600f400eb00f900f0008600ea00f400f400de00da009e00f000ef00eb00ea00c600eb00ea005d00de00e7004500e500da00da00b200c000c0006400de00dd008e00da00da00c0006c00c4008800c4006c00c400c0007e00c400c400c600c100c600b800a8008800c600c400c600a800c400c100c100c100c000b800b200a400a8005c008800a800b8007e00a80088008e009e00b200a800880075008e00860088008800a4007e00a80086005400a400a4007e008800740088009e009e0074007e008e007a006c0074008600740088007e0075007a00640062008e008e00880086006c007f007400880086008600740049007f007a007f007f007f007e00770074007a007a0074007800770074007500740062006b005400540064006c006c006c006b005000500064005c00620062006400140062005c0054004f003a005d005c0052004f005200450049004f000200540039005200370050004f004a004a0014003a004a0049003e00390037004500440039001a0039003d0039003e003d001a,by decide +kernel⟩

theorem hit (n : ℕ) (hl : 60 < n) (hu : n ≤ 360) : ∃ k, fits n k := by
  obtain ⟨row,f⟩ := tab
  have h := f ⟨n-61,by omega⟩
  dsimp only at h
  rw [show 61+(n-61) = n by omega] at h
  exact ⟨_,h⟩

end PrimeBlock

theorem OMA.solution : OMA.R_oeis_a238570_R1_H2_R1.H1 := by
  intro n hl hu _
  obtain ⟨k,hk,hkn,hp,hq⟩ := PrimeBlock.hit n hl hu
  refine ⟨k,hk,hkn,?_⟩
  rw [PrimeBlock.counted (k+1) (by omega),PrimeBlock.counted k (by omega),
    PrimeBlock.counted n hu]
  exact ⟨Nat.prime_def_minFac.mpr hp,Nat.prime_def_minFac.mpr hq⟩
