import OMAReductions.R_oeis_a237839_R1_H3_R1

/-!
# Counting twin-prime ranks on a sampling grid, 105 through 404

Zhi-Wei Sun, https://oeis.org/A237839. We use @eltociear's formulation,
@perturbedmuffin's reduction (PR #139612) and @walterreade's finite interval
(https://lefttosolve.com/r/134237). Earlier numerical work on the ratio is
recorded by @loisperrigon in note #1241282.

Write G(x) for the number of y from zero to x such that T(y) and T(y)+2
are prime. We bound the left side by G at the first number of the form
6k+4 at or above n². A twin-prime pair starting above 3 starts at 5 mod 6,
so T is constant on each block from 6k+5 through 6k+10. Thus both T and G
can be updated in a single step for each block.

The first table stores (T,G) at every 32nd block boundary, in 24-bit fields,
with T in the low 11 bits. The kernel checks every transition. The second
table has four 9-bit multipliers per n, with zero for unused slots. We
verify that the corresponding 824 sample points are distinct within each
row, qualify, and suffice for the rounded upper bound. Both tables start
at the least significant end.
-/

namespace A237839Counts

open OMA.S_oeis_a237839

private def cutoff (m : ℕ) : ℕ :=
  if 404 < m ∧ m < 164025 then 404 else m.sqrt

private def primeBit (m : ℕ) : Bool :=
  Nat.ble 2 m && Nat.beq (Nat.gcd m (Nat.factorial (cutoff m))) 1

private def twins (p : ℕ) : Bool := primeBit p && primeBit (p+2)

private def advance (k : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  let q := Nat.add s.1 (bif twins (6*k+5) then 1 else 0)
  (q, Nat.add s.2 (bif twins q then 6 else 0))

private def bases : ℕ := 0x99072899072499072299072199072099071e99071e99071b99071899071699071499071499071399071099070d99070c99070c9907089907069907029907019906ff9906fe9906fe9906fc9906fc9516fa9516f99516f89516f59516f49516f09516ee9516eb9516e99516e89516e79516e59516e49516e09516de9516dd9516dc9516db9516d99516d59516d59516d29516d09516cd9516cd9516cb9516c99516c89516c59516c49516c09516be9516bd93f6b893f6b693f6b593f6b393f6b193f6ad93f6ab93f6aa93f6a993f6a693f6a493f6a293669f93669a93669993669593669393668f93668e93668d93668a93668a93668993668993668893668590668290668290668090667f90667e90667990667890667490667390667390667290667190667190666e90666e90666b90666990666890666690666590666490666290665f90665d90665d90665b90665a9066579066559066548f16528f16528f164e8f164a8f16498f16498f164889464785864585864485864285864085864085863f85863d85863b85863885863685863685863685863585863485863185862d85862a85862885862885862685862585862285861e85861b85861a85861885861785861685861285861185861085860e85860c8586098586098586088586048586038586018586018585ff8585fc8585fa8585f88585f78585f58585f48585f18585f08585ed8585ed8585ec8585ea8585e78585e48585e38585e08585dd8585db8585d98585d68585d68585d48585d28585d28225cf8135cd8135cc8135cb8135ca7ec5c97a75c87a75c57a75c47a75c37a75c27a75c17a75bf7a75bd7a75bb7a75b77a75b57a75b57a75b47a75b17a75b07a75b07a75b07a75ae7775aa7775a77775a47775a077759f77759c77759977759877759677759475f59275f59275f59275f59075f58d75f58975f58875f58575f58275f58175f58075f57f75f57e75f57b75f57975f57575f57275f56f75f56d75f56c75f56a75f56975f56775f56675f56475f55f75f55d75f55c75f55975f55775f55775f55375f55275f55275f55175f55075f54d75f54b75f54875f54575f54175f54075f53e75f53c75f53a75f53975f53675f53575f53475f53275f53075f52d75f52c75f52975f52875f52875c52575c52475c52075c52075c51d75c51a75c51875c51773251572f51272f51172f50f72f50f72f50e72f50e72f50b7235097205067205047205007204fe7204fe6cf4fd6a84fc6a84f96a84f96a84f86a84f56a84f36a84f16a84ee6a84eb6a84e96a84e96a84e76a84e66a84e36a84e16a84e06a84de6a84db6a84d76a84d66a84d56a84d36a84d16a84ce6a84ce64b4cd62a4cb62a4c962a4c862a4c762a4c562a4c462a4c362a4c062a4bd62a4b962a4b762a4b562a4b462a4b362a4af62a4ab62a4a862a4a562a4a462a4a262a4a062a4a062a49e62a49d62a49b62a49962a49862a49862a49562a49462a49362a48f62a48b62a48962a48762a48362a48262a48061b47c61b47b61b47961b47561b47261b47061b47061b46e61b46e61b46c61b46b61b46661b46561b46461b46161b45f61b45d61b45b61b45961b45561b45561b45561b45461b45161b44e61b44c61b44b61b44961b44961b44460c44260c43f60c43c60c43b60c43a60c43960c43660c43460c43260c43060c42e60c42b60c42960c4275ca4255b24235b24205b241e5b241d5b241c5b241a59441859441559441559441259441059440d59440b59440857f40557f40357f40257f40057f3fd55b3fb5583f65583f35583f25583ef5583ed5583e95583e75583e65583e45583e35583e15583df5583dd5583dc5583db5583db5583d95583d55583d25583d25583cf5583ce5583cc5583ca5583c85583c65583c55583c35583c15583bf5583be5583bb5583b95583b75583b55583b45583b35583b15583b05583b05583ae5583ad5583ab5583aa5583a65583a35583a25583a055839e55839955839955839455839355839055838e55838a55838855838455838455838155837e55837d55837a55837955837755837555837455837355837250d36f50d36c50d36a50d36850d36750d36650d36550d36450d36250d35e50d35b50d35a4dd3574dd3554dd3534dd3514dd3504dd34d4dd34d4dd34c4dd3484dd3464dd3444dd3414dd33f4dd33f4dd33f4dd33e4a733b49233a49233a49233849233646533541d33241d33141d32f41d32f41d32c41d32b41d32b3ea3293cf3253cf3233cf3203cf31e3cf31d3cf31a3cf3183cf3153cf3143cf3133cf3113cf30d3cf30c3cf3093cf3073cf3033cf3023cf2ff3cf2fc3cf2fb3cf2f83cf2f53cf2f43cf2f23cf2f23cf2ef3cf2ec3cf2ec3cf2eb3cf2ea3cf2e73cf2e63cf2e33cf2e03cf2de3cf2dd3cf2dc3cf2da3cf2d83cf2d63cf2d33cf2d23cf2ce3cf2cb3cf2c83cf2c83cf2c63cf2c53cf2c33cf2bf3cf2bc3cf2ba3cf2b63cf2b23cf2af3cf2ab3cf2a83cf2a53cf2a43cf2a33cf2a33cf29d3cf29d3cf29a3cf2983cf2983cf29439329338429038428d38428c38428b38428a38428838428638428538428438428233928033927d33927a33927633927433927133927033926f33926d33926b32d26931e26731e26431e26131e25f31e25d31e25b3062572a625728b25628b25328b25228b25128b24f28b24d28b24d28b24b28b24828b24628b24528b24028b23d28b23b28b23b28b23a27c23727c23427c23127c23027c22d27c22b27c22a27c22827c22727c22627c22227c22027c21e27c21d27c21a27c21727c21527c21227c20e27c20b2762092672062672042672012671fe2671fb2671f82671f52671f02671ed2671eb2671e72671e52671e32671df2671de2671db2671da2671d72671d62671d32671d22671d02641cd20d1cc20d1ca20d1ca20d1c720d1c520d1c120d1be20d1bc20d1b820d1b420d1b220d1b01d71ad1d71a81d71a71d71a71d71a51b61a21b61a01b619e1b619c1b61991b61971b61961b61961b61951b61941b61921b61901b618c1b618a1b61881b61861b61821b61801b617b1b61791b61751b61741b61721b616c1b61691b61681b61641b61601b615d1a41591a41581a41551a41521a41501a414c1a414a1a41471a41451a41451a41431a41401a413d18c13718013318012f18012c18012a18012718012618012318012118011e18011b18011a17d11517d11517d11117d11017d10f17d10e16e10a16e10716e10616e10016e0fb16e0fb16e0f916e0f816e0f516e0f416e0f216e0f11470ed1470e91470e61470e41020e21020e01020dd1020da1020d91020d51020d21020cd1020cb1020c70ff0c30ff0c00f90bf0f00ba0f00b90f00b60e10b30d20b00d20ad0d20ac0d20a90d20a40d20a20d20a00d209b0d20960a50940a50910a508f0a508c09f08809f08309f08109f07e09f07c09f07709f07309f06e08d06906c06406c06106c05b06c05606c05206c05006c04c06c04805704505704104e03a04e03704e03204e02e02a02902702302701e01e01a01e01500f00e000001

private def base (b : ℕ) : ℕ × ℕ :=
  let w := Nat.land 16777215 (Nat.shiftRight bases (24*b))
  (w % 2048, w / 2048)

private def scan (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => base b
  | d + 1 => advance (32*b+d) (scan b d)

private def lookup (x : ℕ) : ℕ × ℕ :=
  let k := (x+1) / 6
  scan (k / 32) (k % 32)

private def factors : ℕ := 0x399b8d203218401c032a1242003248cc20034a9bc20033390420033397c2003251105a03250740c03250740c030e8540c030b8540c030b8540c03228280c03258280c03170280a03170280a03350280a03230d41403509e498033c9acb0036b288e86b35910401e238bc401e2691c5e1e360d83c11521ecc8114f1d8da110c058220f24058220b001b84e0b001b8600b000dc600b001e09e4600124421f001bc421f001e4de1f0019ca01f001c0a047001c0943100394f471002910071001ece251001449019001a49617000884017000802e12000c8401200080240b00080240b0014c240b000e8200b00180a60b00128660b001d4d833002bca823001504621000a8421a001389621001544218000d04218002c8300c001305c0c00158780c001e4ac0700090260700090260700070260700088260700088260700144441b00160a24e00218b011000d85819000f84a190013c4a020019c4602001f446020008c18020008c1802000300c02000300c02000300c020005018020022d0014000e0481400090341400090340d00208480d00174820d0020cac390014c72270020cbc2700178ae1d001085e250017ca8250017c74250006c2a040006c2a040006c2a04001642a04000ec2a04001584c04000781a04000981a04000981a04000a41a040003410040007010040007010040003810040003810040009c2c040007c2c04000a82c04002691c040011c7c0400198bc280023c66280016c501d000ac501d00259222b001704014001a0c0380021c5217000a42e0e0005c1c070005c1c07000781c07000d43c0f00258d60f0012c540f0022cd82a001085a2a00230c836001b498150018430010007c30010007c3001000ac3001000ac12010011012010009012010003c12010003c1201000801e01000801e01000401e01000642001000943201000c05a01001d05a010019c8e01000904201001b04201000c45c01000b83401000b83401001dc3401000680a01000400a01000200a01000200a01000400a01001e80a01000c00a010006c14050006c14050006c1405000601405000c41405001d06205001346205001fcea0500090381100070241100070241100204ee11000d85019001e0b633001d06625001406625001d46e1d00144841d000d0521d002186803000e04c030004c24030002c12030002c1203000481603001503c0b000d84e1e00184743600000742b00001021b000006e1f00000501f00000281300000281300000260600000260600000520600000400600000400600000400600000180600000180600000180600000180600000140600000280600000560600000803c00000bc3c000011e2200000441e000007a16000002c1500000661500000461500000460d000003e0d000007e0d000005c0d000004817000002e16000002c0b000002c0b000008207000004a07000004a07000004a07000003007000001c07000001c07000001c07000006c07000004407000003207000003204000003004000001804000001804000008e2800000682800000340f00000520f00000320f000009419000009e4a000005408000003608000009808000003408000001a08000001001000001001000001001000001001000001001000003601000003a01000005001000002201000001c01000001c01000003c01000005e09000003a09000001202000001202000001202000000a02000000a02000000a02000001202000008202000003e0200000260200000260200000680200000140200000140200000140200000280a00000280a00000280a000006e0a00000702200000441100000641500000721500000460b00000740b00000160600000160600000160600000780b000004a0b

private def samples (n : ℕ) : List ℕ :=
  let k := fun i => n * Nat.land 511 (Nat.shiftRight factors (36*(n-105) + 9*i))
  [k 0, k 1, k 2, k 3].filter (fun x => 0 < x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem blocks0 : ∀ b ∈ List.range' 0 85,
    base (b+1) = scan b 32 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem blocks85 : ∀ b ∈ List.range' 85 85,
    base (b+1) = scan b 32 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem blocks170 : ∀ b ∈ List.range' 170 85,
    base (b+1) = scan b 32 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem blocks255 : ∀ b ∈ List.range' 255 85,
    base (b+1) = scan b 32 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem blocks340 : ∀ b ∈ List.range' 340 85,
    base (b+1) = scan b 32 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem blocks425 : ∀ b ∈ List.range' 425 85,
    base (b+1) = scan b 32 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem blocks510 : ∀ b ∈ List.range' 510 85,
    base (b+1) = scan b 32 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem blocks595 : ∀ b ∈ List.range' 595 85,
    base (b+1) = scan b 32 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem blocks680 : ∀ b ∈ List.range' 680 85,
    base (b+1) = scan b 32 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem blocks765 : ∀ b ∈ List.range' 765 85,
    base (b+1) = scan b 32 := by
  decide +kernel

private theorem blocks (b : ℕ) (lo : 0 ≤ b) (hi : b < 850) :
    base (b+1) = scan b 32 := by
  by_cases h85 : b < 85
  · exact blocks0 b (List.mem_range'_1.mpr (by omega))
  by_cases h170 : b < 170
  · exact blocks85 b (List.mem_range'_1.mpr (by omega))
  by_cases h255 : b < 255
  · exact blocks170 b (List.mem_range'_1.mpr (by omega))
  by_cases h340 : b < 340
  · exact blocks255 b (List.mem_range'_1.mpr (by omega))
  by_cases h425 : b < 425
  · exact blocks340 b (List.mem_range'_1.mpr (by omega))
  by_cases h510 : b < 510
  · exact blocks425 b (List.mem_range'_1.mpr (by omega))
  by_cases h595 : b < 595
  · exact blocks510 b (List.mem_range'_1.mpr (by omega))
  by_cases h680 : b < 680
  · exact blocks595 b (List.mem_range'_1.mpr (by omega))
  by_cases h765 : b < 765
  · exact blocks680 b (List.mem_range'_1.mpr (by omega))
  exact blocks765 b (List.mem_range'_1.mpr (by omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked105 : ∀ n ∈ List.range' 105 50,
    (lookup (n^2)).2 ≤ 4*n*(samples n).length ∧
      (samples n).Nodup ∧
      ∀ x ∈ samples n, n ≤ x ∧ x ≤ n^2 ∧ x % n = 0 ∧ twins (lookup x).1 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked155 : ∀ n ∈ List.range' 155 50,
    (lookup (n^2)).2 ≤ 4*n*(samples n).length ∧
      (samples n).Nodup ∧
      ∀ x ∈ samples n, n ≤ x ∧ x ≤ n^2 ∧ x % n = 0 ∧ twins (lookup x).1 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked205 : ∀ n ∈ List.range' 205 50,
    (lookup (n^2)).2 ≤ 4*n*(samples n).length ∧
      (samples n).Nodup ∧
      ∀ x ∈ samples n, n ≤ x ∧ x ≤ n^2 ∧ x % n = 0 ∧ twins (lookup x).1 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked255 : ∀ n ∈ List.range' 255 50,
    (lookup (n^2)).2 ≤ 4*n*(samples n).length ∧
      (samples n).Nodup ∧
      ∀ x ∈ samples n, n ≤ x ∧ x ≤ n^2 ∧ x % n = 0 ∧ twins (lookup x).1 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked305 : ∀ n ∈ List.range' 305 50,
    (lookup (n^2)).2 ≤ 4*n*(samples n).length ∧
      (samples n).Nodup ∧
      ∀ x ∈ samples n, n ≤ x ∧ x ≤ n^2 ∧ x % n = 0 ∧ twins (lookup x).1 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked355 : ∀ n ∈ List.range' 355 50,
    (lookup (n^2)).2 ≤ 4*n*(samples n).length ∧
      (samples n).Nodup ∧
      ∀ x ∈ samples n, n ≤ x ∧ x ≤ n^2 ∧ x % n = 0 ∧ twins (lookup x).1 = true := by
  decide +kernel

private theorem checked (n : ℕ) (lo : 105 ≤ n) (hi : n < 405) :
    (lookup (n^2)).2 ≤ 4*n*(samples n).length ∧
      (samples n).Nodup ∧
      ∀ x ∈ samples n, n ≤ x ∧ x ≤ n^2 ∧ x % n = 0 ∧ twins (lookup x).1 = true := by
  by_cases h155 : n < 155
  · exact checked105 n (List.mem_range'_1.mpr (by omega))
  by_cases h205 : n < 205
  · exact checked155 n (List.mem_range'_1.mpr (by omega))
  by_cases h255 : n < 255
  · exact checked205 n (List.mem_range'_1.mpr (by omega))
  by_cases h305 : n < 305
  · exact checked255 n (List.mem_range'_1.mpr (by omega))
  by_cases h355 : n < 355
  · exact checked305 n (List.mem_range'_1.mpr (by omega))
  exact checked355 n (List.mem_range'_1.mpr (by omega))

private theorem primeBit_iff (m : ℕ) : primeBit m = true ↔ m.Prime := by
  rw [primeBit, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  constructor
  · rintro ⟨lo, h⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
    intro k hk hs hd
    have le : m.sqrt ≤ cutoff m := by
      unfold cutoff
      split
      · have upper : m.sqrt < 405 := Nat.sqrt_lt.mpr (by omega)
        omega
      · exact le_rfl
    have div := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (hs.trans le))
    rw [h, Nat.dvd_one] at div
    omega
  · intro prime
    refine ⟨prime.two_le, (prime.coprime_iff_not_dvd.mpr ?_).gcd_eq_one⟩
    rw [prime.dvd_factorial]
    unfold cutoff
    split
    · omega
    · exact Nat.not_le_of_lt (Nat.sqrt_lt_self prime.one_lt)

private theorem twins_iff (p : ℕ) : twins p = true ↔ p.Prime ∧ (p+2).Prime := by
  rw [twins, Bool.and_eq_true, primeBit_iff, primeBit_iff]

private theorem residue {p : ℕ} (hp : 3 < p) (h : twins p = true) : p % 6 = 5 := by
  obtain ⟨h₁,h₂⟩ := (twins_iff p).mp h
  have ho := Nat.odd_iff.mp (h₁.odd_of_ne_two (by omega))
  have h₃ : ¬ 3 ∣ p := fun hd => by
    have := (Nat.dvd_prime h₁).mp hd
    omega
  have h₄ : ¬ 3 ∣ p+2 := fun hd => by
    have := (Nat.dvd_prime h₂).mp hd
    omega
  have hmod : p % 6 = 1 ∨ p % 6 = 3 ∨ p % 6 = 5 := by omega
  rcases hmod with h | h | h <;> omega

private def G (x : ℕ) : ℕ :=
  ((Finset.range (x+1)).filter (fun y => (T y).Prime ∧ (T y+2).Prime)).card

private theorem step (f : ℕ → ℕ) (x : ℕ) :
    ((Finset.range (x+1)).filter (fun y => (f y).Prime ∧ (f y+2).Prime)).card =
      ((Finset.range x).filter (fun y => (f y).Prime ∧ (f y+2).Prime)).card +
      (bif twins (f x) then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : (f x).Prime ∧ (f x+2).Prime
  · rw [if_pos h, Finset.card_insert_of_notMem, (twins_iff _).mpr h]
    · rfl
    · simp
  · have hn := Bool.eq_false_iff.mpr (mt (twins_iff (f x)).mp h)
    rw [if_neg h, hn]
    rfl

private theorem t_step (x : ℕ) : T (x+1) = T x + (bif twins (x+1) then 1 else 0) :=
  step id (x+1)

private theorem g_step (x : ℕ) : G (x+1) = G x + (bif twins (T (x+1)) then 1 else 0) :=
  step T (x+1)

-- From 6k+5 through 6k+10 there can be a new twin pair only at 6k+5.
private theorem plateau (k x : ℕ) (lo : 6*k+5 ≤ x) (hi : x ≤ 6*k+10) :
    T x = T (6*k+5) := by
  induction x, lo using Nat.le_induction with
  | base => rfl
  | succ x lo ih =>
    have hn : twins (x+1) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have := residue (by omega) h
      omega
    rw [t_step, hn, ih (by omega)]
    rfl

private theorem g_block (k d : ℕ) (hd : d ≤ 6) :
    G (6*k+4+d) = G (6*k+4) + (bif twins (T (6*k+5)) then d else 0) := by
  induction d with
  | zero => cases twins (T (6*k+5)) <;> rfl
  | succ d ih =>
    rw [← Nat.add_assoc, g_step, ih (by omega), plateau k (6*k+4+d+1) (by omega) (by omega)]
    cases twins (T (6*k+5)) <;> rfl

private def state (k : ℕ) : ℕ × ℕ := (T (6*k+4), G (6*k+4))

private theorem state_step (k : ℕ) : state (k+1) = advance k (state k) := by
  have eq : 6*(k+1)+4 = 6*k+10 := by omega
  rw [state, eq, plateau k (6*k+10) (by omega) le_rfl]
  have hg := g_block k 6 le_rfl
  change G (6*k+10) = _ at hg
  rw [hg]
  have ht := t_step (6*k+4)
  change T (6*k+5) = _ at ht
  rw [ht]
  rfl

private theorem scan_eq {b : ℕ} (h : base b = state (32*b)) (d : ℕ) :
    scan b d = state (32*b+d) := by
  induction d with
  | zero => exact h
  | succ d ih => rw [scan, ih, ← Nat.add_assoc, state_step]

private theorem base_eq (b : ℕ) (h : b ≤ 850) : base b = state (32*b) := by
  induction b with
  | zero => decide +kernel
  | succ b ih =>
    rw [blocks b (Nat.zero_le b) h, scan_eq (ih (by omega)), Nat.mul_succ]

private theorem lookup_eq (x : ℕ) (hi : x ≤ 163216) :
    lookup x = state ((x+1)/6) := by
  dsimp only [lookup]
  rw [scan_eq (base_eq _ (by omega)), Nat.div_add_mod]

private theorem lookup_first (x : ℕ) (lo : 5 ≤ x) (hi : x ≤ 163216) :
    (lookup x).1 = T x := by
  rw [lookup_eq x hi]
  obtain ⟨k, hk⟩ : ∃ k, (x+1)/6 = k+1 := ⟨(x+1)/6-1, by omega⟩
  rw [hk]
  exact (plateau k (6*(k+1)+4) (by omega) (by omega)).trans
    (plateau k x (by omega) (by omega)).symm

end A237839Counts

open A237839Counts OMA.S_oeis_a237839

theorem OMA.solution : OMA.R_oeis_a237839_R1_H3_R1.H1 := by
  intro n lo hi
  have top : n^2 ≤ 163216 := Nat.pow_le_pow_left hi 2
  obtain ⟨bound, distinct, valid⟩ := checked n lo (by omega)
  apply le_trans _ (bound.trans (Nat.mul_le_mul_left (4*n) _))
  · rw [lookup_eq _ top]
    change _ ≤ G (6*((n^2+1)/6)+4)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx, h⟩ := Finset.mem_filter.mp hx
    have up := (Finset.mem_Icc.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
  · rw [← List.toFinset_card_of_nodup distinct]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨low, up, hd, ht⟩ := valid x (List.mem_toFinset.mp hx)
    rw [lookup_first x (by omega) (by omega)] at ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨low, up⟩, Nat.dvd_of_mod_eq_zero hd,
      (twins_iff _).mp ht⟩
