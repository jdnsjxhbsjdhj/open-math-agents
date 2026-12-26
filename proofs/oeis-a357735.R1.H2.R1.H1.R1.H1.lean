import OMAReductions.R_oeis_a357735_R1_H2_R1_H1_R1

/-!
# Predecessors of odd prime powers among the first 301 terms of A357735

We verify two stronger finite statements. Among the first 303 entries every
odd prime power is at most 289. The first 1,171 entries contain every
positive integer through 310. These imply the claim even without assuming
the predecessor is greatest.

A state records the partial sum and the previous values as bits, with zero
reserved. For each new entry m the proof checks its admissibility. To check
minimality we visit every unused positive number below m. The table maps a
power of two modulo 1373 to a candidate bit index packed into 12 bits. The
soundness argument needs no trust in this table. Each update changes only
the selected bit, the selected value fails the gcd or sum test, and the
final mask must be empty.

Source: https://oeis.org/A357735 by David James Sycamore, formalized by
Sudharsan Rajendiran. The independently generated sequence agrees with
Michael De Vlieger's table at https://oeis.org/A357735/b357735.txt.
The reductions are by @fundedkaizen (PR 111483), @dzako (receipt 99612)
and @walterreade (receipt 135709). The indexing argument follows the
reversed list convention used by @dzako and @treybeathard-jpg (PR 261285).
-/

namespace A357735Range

open OMA.S_oeis_a357735

private def indexTable : ℕ := 0x2ae2af10d2b027710e3922b14c827835410f0f73930d62b23d84c93082791f135500c1102400f83273944a50d71722b31b33d935b4ca1583094b227a0c61f210835649100d32f1114762412370f942d32831d3951674a62a60d83791730502b40c01b44963da3c735c3644cb33915909f30a4384b325b27b1860c71df1f33a11093043572334921db00e52d3302d111229f47701224253d2382e20fa1ba42e12432950d31e5133962c91685314a73112a74bc0d93fa37a48117420905106a2b54c30c13341b53ec4972f03db3f13c840e35d18e36519d4cc46e33a2d515a3470a042730b09643913b4b406025c28c27c0f01871160c817c1e04031f449c3a252210a3513053243581052342a349309c1dc1d800f12152e47e33140b2d213811351f2a047b47802a0131952432f553e02d23908f2e32260fb3ae1bb01642f1c31250d132a25650e19831f22151424d39745a2ca24616944e5322974a83e03122f82a80ba4bd5190da4d93fb54137b43f48215117503e20a0300520b206b2002b60e04c423c0c216333522f1b63f63ed09249811d2f12523dc03a3f22e63c914640f38c35e2ea18f22936613019e1aa4cd50246f0fe33b0452d626f15b3cd3483b10a11ec42839c30c3420971be43a14113c2134b514a06101925d46628d54b27d4df0f143218808911736c0c941317d1c61e137240445f1f54ec49d1283a321852300010b3903520d430600a3251703594b010632d23531b2a404e49436209d2591dd3021d92cf0102e012251152f4ba47f0683322ee40c19b2d342513928a1144015203222a11d647c13647919302b2240140cf19624b2442952f651753f14f02e1fe23a22d0902502e438a2271a80fc26d3af39a1bc21101754943036a1c445d1260000d216e32b04c2572cd50f0661992883201342222495151fc24e1a639854745b16c2cb2862471a416a1a244f4515334192984534a94f63e153531301e2f941b2a91ae0bb29a4be0eb51a4550db4fd4da4ab3fc2685424f837c4d14403e348307315253717644803f31520b2620310200535060b32fb06c07e20141d2b73810e12ab4c53d523d1b00c34731640bd33618323029c1b72c63f74c03ee46b0930ed49910211e51c2f23ab2534573dd4d603b0dd3f30372e74ff3ca33f1474dc4104e938d4ad35f2dd2eb3fe19029222a26a36704913154419f4f31ab4fa4ce44550337e4702c30ff4d333c2da0464422d71cc2703e515c1cf3ce4853495503b20750a22731ed1544293c339d53930d3e83431780980261bf44a43b15f14204113d0852143174b61d214b20d06228201a26425e3d146703328e2bf54c02227e4884e00550f248c43350818934c08a0b51181e736d2fd0ca55341406e17e4e41c70801e23b53732034050ac46041f1f60784ed2b949e0591293833a40a52190e35243ba0002ad10c2763914c73530f60d53d73071f000b23f3264a41711b235a1574b10c510749032e47523642c31c1662a537804f0bf4953c636333809e43725a1851de3a03032321da52c2d029e01153c2e11b912350c5122c85303104bb3f94802080694c23333eb2ef3f040d18d19c46d2d434642609513a05f28b0ef11517b40249b5213503231042a209b1d712047d40a13751e47a0291942f402c08e2253ad0151c20d025519722024c45924544d2963df2f70b95184d854043e15003d02f0b11ff0df23b16222e3f509111c2510392e514538b2e922812f1a95010fd04426e3cc3b01eb39b3411bd14021214901846554a4de43108836b4121c537145e4eb12721700038f0d300916f4af32c31a04d3612583012ce2df5104b90672ed19a4242894003211d51351922230ce24a29451614e1fd22c24f3891a726c39921054836945c00016d04b2cc0652871332481fb1a554616b2851a31a14504184524f553401d41a1ad2990ea4544fc4aa2674f74d03e207253644731426101f5052fa07d41c3802aa3d41af4720bc18229b2c54bf46a0ec10151b3aa4564d50dc0364fe33e4db4e84ac2dc3fd2912690485434f24f944437d2c24d22d94411cb3e41ce48454f0742721533c25383e717702544915e0400843161d120c2812633d00322be02148705448b50734b0b41e62fc55206d4e307f3b42020ab41e0772b80583820a40e23b92ac2754c60f53d61ef23e4a31b11560c448f47442b1653770be3c533743618439f23152b29d53b1b850b2c730f3f82074c13ea3ef18c46c34509405e0ee17a49a34f10309a11f40951d0282f308d3ac1c125421f45844c3de0b84d743d03c0b00de1613f411b0381442e812e5000433cb1ea34013f1484644dd0874113704ea21638e0084ae3193603002de4b82ec4233ff1d41910cd29314d22b38826b20f36855604a0641321fa5452841a04174f401c1ac0e94fb2664cf07144626050407c37f3d34711812c44691003a94d403533d4e72db2900474f14432c12d81ca1cd54e2713c13e602415d0831d02803cf2bd48648a34a1e55514e23b30aa0760570a33b82740f41ee4a215548e42a3763c443539e52a53a50a30e2063e918b34405d17934e09940802708c1c021e44b0b743c0af16011a14312d0421e913e46308636f2150073182ff4b74221d30cc14c38720e5550631f928341601b0e826507025f07b3d21804683a80344e628f4f02c01c954d3c002308227f2bc4891e44e10a90563b70f34a148d37543452950920518a05c34d40708b21d0b60ae11912c1e846236e0062fe4210cb3865541f84150e706f07a17f3a74e54ef1c83bf0812bb1e30a83b64a037452820405b40621c0ad12b4610054203851f70e60793a64ee3be2ba0a749f52705a21b12a0043840e53a53bd0a652621a0030e43bc5250023bb001000000

private def selectBit (b : ℕ) : ℕ :=
  let low := Nat.land b (Nat.xor b (Nat.sub b 1))
  Nat.mod (Nat.shiftRight indexTable (Nat.mul 12 (Nat.mod low 1373))) 4096

private def allowed (s m : ℕ) : Bool :=
  !(Nat.beq m s) && Nat.ble 2 (Nat.gcd m s)

private def reject (s : ℕ) : ℕ → ℕ → Bool
  | 0, b => Nat.beq b 0
  | k+1, b =>
    bif Nat.beq b 0 then true else
    let z := selectBit b
    !allowed s z && reject s k (Nat.xor b (Nat.pow 2 z))

private def smaller (u m : ℕ) : ℕ :=
  let r := Nat.sub (Nat.pow 2 m) 1
  Nat.xor r (Nat.land r u)

private def check (t v s u : ℕ) : List ℕ → Bool
  | [] => Nat.beq s t && Nat.beq u v
  | m :: ms =>
    !u.testBit m && allowed s m && reject s 300 (smaller u m) &&
      check t v (Nat.add m s) (Nat.lor u (Nat.pow 2 m)) ms

private theorem off (m s : ℕ) : Nat.beq m s = false ↔ m ≠ s := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

private theorem allows (s m : ℕ) : allowed s m = true ↔ m ≠ s ∧ 1 < Nat.gcd m s := by
  rw [allowed, Bool.and_eq_true, Bool.not_eq_true', off, Nat.ble_eq]
  omega

private theorem excludes {s b z : ℕ} (k : ℕ) (h : reject s k b = true)
    (bit : b.testBit z = true) : allowed s z = false := by
  induction k generalizing b with
  | zero =>
    rw [reject, Nat.beq_eq] at h
    rw [h, Nat.zero_testBit] at bit
    contradiction
  | succ k ih =>
    have ne : b ≠ 0 := by rintro rfl; simp at bit
    have e : Nat.beq b 0 = false := (off _ _).mpr ne
    rw [reject, e] at h
    change (!allowed s (selectBit b) &&
      reject s k (b ^^^ 2 ^ selectBit b)) = true at h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases eq : selectBit b = z
    · exact eq ▸ h.1
    exact ih h.2 (by rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne eq, bit]; rfl)

private def Verified (k s u : ℕ) : Prop :=
  (terms k).sum = s ∧ ∀ z, u.testBit z = false ↔ z ≠ 0 ∧ z ∉ terms k

private theorem extend {s u k t v : ℕ} (ms : List ℕ) (state : Verified k s u)
    (ok : check t v s u ms = true) : Verified (k + ms.length) t v := by
  induction ms generalizing k s u with
  | nil =>
    rw [check, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact state
  | cons m ms ih =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨free, yes⟩, skip⟩, tail⟩ := ok
    obtain ⟨total, mask⟩ := state
    let S := {j : ℕ | 0 < j ∧ j ∉ terms k ∧ j ≠ s ∧ 1 < Nat.gcd j s}
    have member : m ∈ S := by
      rw [mask] at free
      exact ⟨Nat.pos_of_ne_zero free.1, free.2, (allows s m).mp yes⟩
    have least : sInf S = m := by
      refine le_antisymm (Nat.sInf_le member) (Nat.le_of_not_gt fun lt => ?_)
      obtain ⟨pos, absent, diff, gcd⟩ := Nat.sInf_mem (show S.Nonempty from ⟨m, member⟩)
      have unseen := (mask _).mpr ⟨pos.ne', absent⟩
      have bt : (smaller u m).testBit (sInf S) = true := by
        change ((2 ^ m - 1) ^^^ ((2 ^ m - 1) &&& u) : ℕ).testBit (sInf S) = true
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
          decide_eq_true lt, unseen]
        rfl
      have no := excludes 300 skip bt
      have can : allowed s (sInf S) = true := (allows _ _).mpr ⟨diff, gcd⟩
      rw [can] at no
      contradiction
    have step : terms (k + 1) = m :: terms k := by
      rw [terms, OMA.S_oeis_a357735.next, total]
      exact congrArg (fun j => j :: terms k) least
    have updated : Verified (k+1) (m+s) (u ||| 2^m) := by
      refine ⟨by rw [step, List.sum_cons, total], ?_⟩
      intro z
      rw [step, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff, mask,
        decide_eq_false_iff_not, List.mem_cons, not_or, eq_comm (a := m)]
      tauto
    rw [List.length_cons, show k + (ms.length + 1) = k + 1 + ms.length by omega]
    exact ih updated tail

private theorem lengthTerms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms, List.length_cons, ih]

private theorem readAt {i k : ℕ} (hi : i < (terms k).length) :
    a (i+1) = (terms k).reverse.getD i 0 := by
  have grows (j : ℕ) (hj : i < (terms j).length) (d : ℕ) :
      (terms (j+d)).reverse.getD i 0 = (terms j).reverse.getD i 0 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, terms, List.reverse_cons, List.getD_append]
      · exact ih
      · rw [List.length_reverse, lengthTerms]
        rw [lengthTerms] at hj
        omega
  rw [a, if_neg (by omega), Nat.add_sub_cancel]
  rw [← grows (i+1) (by rw [lengthTerms]; omega) k, Nat.add_comm, grows k hi]

private theorem occurs {m k : ℕ} (h : m ∈ terms k) : ∃ j : ℕ, 1 ≤ j ∧ a j = m := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr h)
  refine ⟨i+1, Nat.succ_pos _, ?_⟩
  rw [readAt (k := k) (by simpa using hi), List.getD_eq_getElem _ _ hi]
  exact he

private theorem beginState : Verified 0 3 7 := by
  refine ⟨rfl, fun z => ?_⟩
  change (2^0 ||| (2^2 ||| 2^1) : ℕ).testBit z = false ↔ z ≠ 0 ∧ z ∉ [2, 1]
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, List.mem_cons, not_or]
  simp
  omega

private theorem below {k s b m : ℕ} (ok : Verified k s b)
    (hm : m ∈ terms k) : b.testBit m = true := by
  by_contra h
  exact ((ok.2 m).mp (Bool.eq_false_iff.mpr h)).2 hm

private theorem present {k s b m : ℕ} (ok : Verified k s b) (pm : m ≠ 0)
    (bit : b.testBit m = true) : m ∈ terms k := by
  by_contra h
  have eq := (ok.2 m).mpr ⟨pm, h⟩
  rw [eq] at bit
  contradiction

private def batch303 : List ℕ :=
  [6, 3, 4, 8, 9, 11, 10, 12, 14, 5, 15, 16, 18, 20, 7,
   21, 13, 24, 27, 22, 26, 28, 23, 25, 30, 32, 33, 31, 34, 35,
   40, 44, 55, 36, 37, 39, 17, 42, 45, 38, 46, 48, 50, 19, 57,
   52, 41, 62, 43, 54, 56, 58, 60, 64, 51, 63, 66, 49, 70, 77,
   68, 69, 72, 75, 74, 76, 59, 86, 61, 78, 80, 29, 81, 82, 84,
   88, 90, 92, 91, 71, 65, 85, 94, 96, 95, 100, 105, 98, 67, 104,
   112, 119, 102, 106, 79, 87, 93, 99, 73, 146, 108, 111, 110, 114, 116,
   118, 120, 122, 115, 138, 136, 117, 123, 126, 129, 124, 128, 125, 130, 132,
   133, 134, 121, 135, 140, 141, 144, 145, 53, 147, 142, 148, 150, 152, 143,
   153, 154, 156, 158, 159, 155, 160, 161, 184, 162, 165, 164, 166, 168, 170,
   172, 171, 174, 177, 176, 175, 179, 178, 180, 169, 182, 183, 151, 97, 186,
   185, 190, 195, 188, 192, 194, 47, 189, 196, 131, 127, 187, 198, 209, 200,
   202, 201, 204, 173, 206, 208, 210, 212, 214, 216, 203, 232, 261, 205, 207,
   213, 215, 217, 113, 218, 220, 222, 224, 226, 225, 230, 221, 219, 228, 231,
   234, 236, 238, 237, 240, 243, 242, 244, 246, 248, 250, 249, 252, 253, 254,
   235, 245, 247, 260, 255, 256, 258, 262, 251, 259, 264, 266, 268, 270, 272,
   274, 269, 273, 276, 265, 101, 163, 280, 227, 278, 282, 284, 267, 279, 285,
   288, 291, 239, 302, 241, 286, 287, 275, 290, 292, 294, 223, 346, 295, 296,
   89, 300, 299, 298, 263, 305, 297, 303, 304, 306, 301, 308, 315, 310, 312,
   289, 309, 314, 316, 318, 199, 229, 320, 322, 319, 109, 324, 326, 321, 327,
   328]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step303 : check 48496 0x40001d7dd77ffdff5df7ffdfffffdfffff7ffdd7fdfff7fdfdff5fffffff77ffff7ffffffffffffffffffff 3 0x7 batch303 = true := by
  decide +kernel

private theorem stage303 : Verified 301 48496 0x40001d7dd77ffdff5df7ffdfffffdfffff7ffdd7fdfff7fdfdff5fffffff77ffff7ffffffffffffffffffff := by
  have h := extend batch303 beginState step303
  rwa [show 0 + batch303.length = 301 by decide +kernel] at h

private def batch530 : List ℕ :=
  [329, 325, 330, 332, 333, 335, 334, 336, 338, 340, 339, 342, 345, 344, 348,
   350, 352, 354, 356, 358, 360, 341, 139, 362, 343, 357, 364, 351, 157, 355,
   365, 366, 368, 363, 323, 317, 191, 369, 372, 374, 385, 370, 371, 375, 376,
   378, 380, 381, 384, 387, 382, 386, 388, 390, 392, 393, 396, 377, 394, 167,
   83, 361, 399, 398, 400, 402, 404, 406, 331, 405, 408, 410, 271, 403, 412,
   149, 447, 391, 395, 293, 411, 414, 416, 413, 420, 427, 418, 417, 407, 422,
   424, 426, 428, 430, 197, 419, 423, 415, 425, 429, 432, 434, 435, 440, 444,
   481, 436, 103, 515, 438, 441, 211, 442, 446, 448, 445, 450, 453, 452, 454,
   455, 468, 494, 473, 437, 451, 456, 458, 460, 459, 383, 462, 464, 466, 465,
   470, 475, 472, 433, 480, 469, 474, 476, 478, 482, 484, 483, 490, 471, 477,
   486, 485, 488, 492, 493, 137, 495, 500, 489, 496, 497, 498, 501, 349, 505,
   502, 504, 506, 508, 507, 510, 307, 512, 513, 516, 519, 514, 518, 520, 522,
   511, 525, 524, 526, 528, 530, 532, 534, 107, 517, 527, 544, 561, 536, 535,
   533, 538, 540, 257, 509, 531, 537, 542, 546, 548, 550, 552, 539, 553, 545,
   555, 554, 543, 549, 529, 560, 558, 564, 567, 556, 562, 566, 568, 570, 559,
   565, 572]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step530 : check 146262 0x15f7df77dffff5ffff77f77f7ff75dfdf77f7fdffdfddfdff7df7f7df7fdfffffd7ffffff5dffffffffffdfffffffffdffdfffffffffffffffffffffffffffffffffffffffffffff 48496 0x40001d7dd77ffdff5df7ffdfffffdfffff7ffdd7fdfff7fdfdff5fffffff77ffff7ffffffffffffffffffff batch530 = true := by
  decide +kernel

private theorem stage530 : Verified 528 146262 0x15f7df77dffff5ffff77f77f7ff75dfdf77f7fdffdfddfdff7df7f7df7fdfffffd7ffffff5dffffffffffdfffffffffdffdfffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch530 stage303 step530
  rwa [show 301 + batch530.length = 528 by decide +kernel] at h

private def batch735 : List ℕ :=
  [551, 589, 431, 574, 573, 575, 580, 576, 579, 578, 582, 584, 581, 583, 586,
   588, 590, 592, 594, 595, 585, 591, 597, 596, 598, 487, 662, 600, 547, 602,
   401, 409, 603, 606, 605, 604, 608, 610, 609, 612, 615, 614, 616, 618, 611,
   193, 620, 463, 621, 622, 624, 601, 879, 626, 628, 630, 283, 627, 632, 634,
   397, 457, 636, 347, 629, 623, 637, 633, 639, 625, 635, 638, 640, 642, 644,
   646, 645, 648, 651, 650, 649, 654, 657, 652, 656, 658, 655, 660, 665, 664,
   666, 663, 676, 669, 668, 670, 671, 682, 672, 675, 674, 678, 680, 684, 686,
   681, 687, 688, 679, 693, 690, 692, 694, 696, 698, 700, 702, 421, 699, 697,
   685, 695, 689, 704, 706, 631, 705, 667, 713, 708, 710, 711, 599, 712, 707,
   714, 721, 716, 715, 717, 718, 720, 703, 722, 741, 724, 725, 754, 783, 726,
   728, 617, 723, 729, 731, 730, 732, 734, 735, 736, 738, 744, 677, 740, 742,
   746, 748, 750, 739, 745, 752, 747, 753, 756, 758, 760, 759, 755, 569, 461,
   762, 764, 766, 749, 763, 577, 926, 765, 768, 737, 770, 503, 771, 774, 775,
   772, 776, 778, 780, 777, 767, 782, 751, 373, 784]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step735 : check 281280 0x400000000000800000000000000000000001d7ddfddfff7fdf7f7fdfdff7f7fdffd7df75fffff7df7ffdf7fff7f7dfffdffff5fffff7f7ff7ff7fffdf77fffffffffffdff7ff7f7dfffdfffffd7ffffffddffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff 146262 0x15f7df77dffff5ffff77f77f7ff75dfdf77f7fdffdfddfdff7df7f7df7fdfffffd7ffffff5dffffffffffdfffffffffdffdfffffffffffffffffffffffffffffffffffffffffffff batch735 = true := by
  decide +kernel

private theorem stage735 : Verified 733 281280 0x400000000000800000000000000000000001d7ddfddfff7fdf7f7fdfdff7f7fdffd7df75fffff7df7ffdf7fff7f7dfffdffff5fffff7f7ff7ff7fffdf77fffffffffffdff7ff7f7dfffdfffffd7ffffffddffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch735 stage530 step735
  rwa [show 528 + batch735.length = 733 by decide +kernel] at h

private def batch900 : List ℕ :=
  [785, 790, 786, 789, 499, 571, 788, 792, 794, 795, 798, 781, 791, 801, 779,
   817, 793, 806, 799, 796, 800, 607, 491, 802, 804, 808, 807, 805, 810, 812,
   813, 816, 814, 851, 277, 803, 815, 819, 818, 820, 822, 824, 826, 828, 830,
   832, 834, 833, 840, 847, 836, 835, 846, 825, 838, 831, 837, 842, 844, 843,
   181, 848, 849, 852, 845, 850, 854, 856, 855, 858, 861, 860, 862, 864, 865,
   870, 823, 866, 868, 869, 880, 874, 867, 872, 841, 873, 876, 878, 875, 871,
   882, 884, 886, 885, 890, 891, 888, 889, 896, 902, 894, 895, 892, 719, 1018,
   903, 898, 647, 1142, 913, 900, 904, 897, 906, 909, 908, 910, 912, 901, 893,
   914, 863, 443, 915, 918, 905, 916, 920, 922, 917, 924, 931, 921, 925, 928,
   930, 932, 934, 935, 940, 945, 936, 938, 923, 927, 933, 367, 899, 939, 942,
   944, 467, 950, 946, 989, 948, 951, 954, 957, 952, 956, 958, 943, 966, 281]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step900 : check 420376 0x400000000000000000000000000000040000002000004075d7ddfdff7f77ffff75dffff5dfff7fd7dff5ffdff7ffddfddfff7fdf7fffdfdff7f7fdffd7dff5fffff7dffffdf7fffff7dfffdffff5ffffffffff7ffffffdff7fffffffffffdff7ffff7dfffdfffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 281280 0x400000000000800000000000000000000001d7ddfddfff7fdf7f7fdfdff7f7fdffd7df75fffff7df7ffdf7fff7f7dfffdffff5fffff7f7ff7ff7fffdf77fffffffffffdff7ff7f7dfffdfffffd7ffffffddffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff batch900 = true := by
  decide +kernel

private theorem stage900 : Verified 898 420376 0x400000000000000000000000000000040000002000004075d7ddfdff7f77ffff75dffff5dfff7fd7dff5ffdff7ffddfddfff7fdf7fffdfdff7f7fdffd7dff5fffff7dffffdf7fffff7dfffdffff5ffffffffff7ffffffdff7fffffffffffdff7ffff7dfffdfffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch900 stage735 step900
  rwa [show 733 + batch900.length = 898 by decide +kernel] at h

private def batch1040 : List ℕ :=
  [960, 962, 809, 523, 955, 959, 963, 969, 727, 961, 964, 968, 970, 673, 643,
   337, 949, 972, 965, 975, 974, 976, 973, 980, 978, 981, 982, 761, 984, 987,
   986, 988, 979, 990, 1001, 985, 995, 992, 994, 993, 996, 999, 998, 1000, 1002,
   1004, 1006, 1005, 829, 1008, 1007, 1011, 1010, 1012, 1014, 1015, 1020, 1025, 1016, 1022,
   1024, 701, 683, 1017, 1023, 1026, 1027, 1106, 1029, 1028, 613, 1030, 1035, 1032, 1034,
   811, 1214, 1038, 1036, 1040, 1041, 1042, 1044, 1003, 1037, 1046, 1047, 1045, 1043, 1050,
   1053, 1048, 1052, 1054, 1055, 1056, 1059, 1058, 1057, 1060, 1065, 1062, 1064, 379, 1067,
   1066, 1068, 1070, 1071, 1074, 1077, 1072, 1075, 1073, 1076, 1078, 1080, 1081, 1104, 1085,
   1082, 1083, 1086, 1079, 1084, 1088, 1090, 1089, 1092, 1095, 1094, 593, 929, 1096, 1098,
   1100, 1101, 1107, 1102, 1105]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step1040 : check 559535 0x400000000000000000400000000f75d77fffdf5ff5ff7d7fd7ddffdf7f7df77ffdf7ddffff7f77ffff75dffff5dfff7ff7dfffffdff7ffddffdfff7fdfffffdffff7ffffffd7dffdfffff7fffffff7fffff7dfffdffffdffffffffff7ffffffdff7fffffffffffdfffffff7dfffffffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 420376 0x400000000000000000000000000000040000002000004075d7ddfdff7f77ffff75dffff5dfff7fd7dff5ffdff7ffddfddfff7fdf7fffdfdff7f7fdffd7dff5fffff7dffffdf7fffff7dfffdffff5ffffffffff7ffffffdff7fffffffffffdff7ffff7dfffdfffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch1040 = true := by
  decide +kernel

private theorem stage1040 : Verified 1038 559535 0x400000000000000000400000000f75d77fffdf5ff5ff7d7fd7ddffdf7f7df77ffdf7ddffff7f77ffff75dffff5dfff7ff7dfffffdff7ffddffdfff7fdfffffdffff7ffffffd7dffdfffff7fffffff7fffff7dfffdffffdffffffffff7ffffffdff7fffffffffffdfffffff7dfffffffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch1040 stage900 step1040
  rwa [show 898 + batch1040.length = 1038 by decide +kernel] at h

private def batch1171 : List ℕ :=
  [1110, 1115, 1108, 1112, 1114, 1116, 1118, 1120, 1122, 1124, 659, 1113, 1119, 1125, 1126,
   359, 1128, 1127, 1130, 1132, 1111, 653, 1134, 1135, 1099, 1136, 1087, 541, 1138, 1131,
   1137, 1140, 1063, 1144, 1117, 1143, 1146, 1149, 1148, 1150, 1152, 1154, 1139, 1156, 1121,
   1141, 1155, 641, 953, 1158, 1160, 1162, 1161, 1164, 1167, 1166, 1168, 1170, 1172, 1174,
   1173, 1169, 1145, 1165, 1147, 1176, 1179, 1178, 1175, 1180, 1183, 353, 1157, 1182, 877,
   1190, 1207, 1184, 1186, 947, 1366, 1196, 1133, 1177, 1188, 1199, 991, 661, 1192, 1185,
   1191, 1189, 1230, 1271, 1194, 971, 1195, 1159, 1197, 1198, 1200, 1202, 1204, 1205, 521,
   1203, 1206, 1209, 967, 1216, 1235, 1208, 1210, 1211, 1212, 1215, 1218, 1220, 1222, 1219,
   1221, 1224, 1225, 1232, 1239, 1226, 1227, 1049, 1228, 1233, 233]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step1171 : check 705524 0x400000000000000000000000800000008b5f7ddffdfdf7dff7f7fd7ffffdf7ffdf7dd7ffffdfdff7ff7d7fd7ddffdfff7dffffffffddffff7f77ffff75fffff5dfff7ff7dfffffdff7ffddffdfff7fdfffffdffff7fffffffffffffffff7fffffff7fffff7dfffffffffffffffffff7ffffffdff7fffffffffffdffffffffffffffffffd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 559535 0x400000000000000000400000000f75d77fffdf5ff5ff7d7fd7ddffdf7f7df77ffdf7ddffff7f77ffff75dffff5dfff7ff7dfffffdff7ffddffdfff7fdfffffdffff7ffffffd7dffdfffff7fffffff7fffff7dfffdffffdffffffffff7ffffffdff7fffffffffffdfffffff7dfffffffffd7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff batch1171 = true := by
  decide +kernel

private theorem stage1171 : Verified 1169 705524 0x400000000000000000000000800000008b5f7ddffdfdf7dff7f7fd7ffffdf7ffdf7dd7ffffdfdff7ff7d7fd7ddffdfff7dffffffffddffff7f77ffff75fffff5dfff7ff7dfffffdff7ffddffdfff7fdfffffdffff7fffffffffffffffff7fffffff7fffff7dfffffffffffffffffff7ffffffdff7fffffffffffdffffffffffffffffffd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h := extend batch1171 stage1040 step1171
  rwa [show 1038 + batch1171.length = 1169 by decide +kernel] at h

private def earlyMask : ℕ := 0x40001d7dd77ffdff5df7ffdfffffdfffff7ffdd7fdfff7fdfdff5fffffff77ffff7ffffffffffffffffffff
private def lateMask : ℕ := 0x400000000000000000000000800000008b5f7ddffdfdf7dff7f7fd7ffffdf7ffdf7dd7ffffdfdff7ff7d7fd7ddffdfff7dffffffffddffff7f77ffff75fffff5dfff7ff7dfffffdff7ffddffdfff7fdfffffdffff7fffffffffffffffff7fffffff7fffff7dfffffffffffffffffff7ffffffdff7fffffffffffdffffffffffffffffffd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

set_option maxRecDepth 4096 in
private theorem small : ∀ m ∈ List.range 347, earlyMask.testBit m = true →
    m % 2 = 1 → m.primeFactors.card = 1 → m ≤ 289 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem complete : ∀ m ∈ List.range 311, 0 < m → lateMask.testBit m = true := by
  decide +kernel

private theorem reach (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 301) : a n ∈ terms 301 := by
  obtain _ | i := n
  · omega
  have h : i < (terms 301).length := by rw [lengthTerms]; omega
  rw [readAt h, List.getD_eq_getElem _ _ (by rwa [List.length_reverse])]
  exact List.mem_reverse.mp (List.getElem_mem _)

private theorem index_lt {i b n : ℕ} (size : b < 2^n) (bit : b.testBit i = true) : i < n := by
  by_contra! high
  have h : b < 2^i := lt_of_lt_of_le size (Nat.pow_le_pow_right (by decide) high)
  rw [Nat.testBit_eq_false_of_lt h] at bit
  contradiction

private theorem bound {m : ℕ} (hm : m ∈ terms 301) (odd : Odd m)
    (pp : IsPrimePow m) : m ≤ 289 := by
  have bit : earlyMask.testBit m = true := below stage303 hm
  have lt : m < 347 := index_lt (b := earlyMask) (by decide +kernel) bit
  exact small m (List.mem_range.mpr lt) bit (Nat.odd_iff.mp odd)
    (isPrimePow_iff_card_primeFactors_eq_one.mp pp)

private theorem target : OMA.R_oeis_a357735_R1_H2_R1_H1_R1.H1 := by
  intro n lo hi odd pp u hu
  have h : u < 289 := lt_of_lt_of_le hu.1.2.2 (bound (reach n lo hi) odd pp)
  have pos : u ≠ 0 := fun e => Nat.not_odd_zero (e ▸ hu.1.1)
  exact occurs (present stage1171 pos
    (complete u (List.mem_range.mpr (by omega)) (Nat.pos_of_ne_zero pos)))

end A357735Range

theorem OMA.solution : OMA.R_oeis_a357735_R1_H2_R1_H1_R1.H1 := A357735Range.target
