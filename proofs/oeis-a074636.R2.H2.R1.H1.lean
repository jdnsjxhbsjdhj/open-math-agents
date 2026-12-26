import OMAReductions.R_oeis_a074636_R2_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a074636 Finset

private def walk (i : ℕ) (x : ℤ) : ℕ → ℤ
  | 0 => x
  | k+1 => walk (i+1) (x - Int.fdiv (i+1) x) k

private theorem track (n i k : ℕ) :
    b n (i+k+1) = walk i (b n (i+1)) k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [walk, show i+(k+1)+1 = (i+1)+k+1 by omega, ih (i+1)]
    rw [b]

private def doneAt (i : ℕ) (x : ℤ) : Prop :=
  ∀ n, b n (i+1) = x → ∃ j, b n (j+1) = 0

private lemma closeAt (i : ℕ) : doneAt i 0 :=
  fun _ h => ⟨i,h⟩

private lemma link (i : ℕ) (x : ℤ) (k : ℕ) (y : ℤ)
    (he : walk i x k = y) (h : doneAt (i+k) y) : doneAt i x := by
  intro n hn
  apply h n
  rw [track, hn, he]

private lemma window (n : ℕ) (h : doneAt 0 n) :
    ∃ m : ℕ, 5 ≤ m ∧ ((Ico (4^m) (2*4^m)).filter fun t : ℕ =>
      3 * (t:ℤ) < 2 * b n t ^ 2).card < 2^m := by
  obtain ⟨j, hj⟩ := h n rfl
  have hz (k : ℕ) (hk : j ≤ k) : b n (k+1) = 0 := by
    induction k, hk using Nat.le_induction with
    | base => exact hj
    | succ k _ ih => rw [b, ih]; simp
  refine ⟨j+5, by omega, ?_⟩
  have empty : ((Ico (4^(j+5)) (2*4^(j+5))).filter fun t : ℕ =>
      3 * (t:ℤ) < 2 * b n t ^ 2) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨hm, hc⟩ := mem_filter.mp ht
    have hb := (mem_Ico.mp hm).1
    have he := Nat.lt_pow_self (n := j+5) (by decide : 1 < 4)
    have z : b n t = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
      exact hz k (by omega)
    rw [z] at hc
    simp at hc
    omega
  rw [empty, card_empty]
  exact Nat.pow_pos (by decide)

set_option maxRecDepth 4096 in
private lemma d61184_p3724 : doneAt 61184 (3724) :=
  link 61184 (3724) 120 (0) (by decide) (closeAt 61304)

set_option maxRecDepth 4096 in
private lemma d61056_p5375 : doneAt 61056 (5375) :=
  link 61056 (5375) 128 (3724) (by decide) d61184_p3724

set_option maxRecDepth 4096 in
private lemma d60928_p6612 : doneAt 60928 (6612) :=
  link 60928 (6612) 128 (5375) (by decide) d61056_p5375

set_option maxRecDepth 4096 in
private lemma d60800_p7646 : doneAt 60800 (7646) :=
  link 60800 (7646) 128 (6612) (by decide) d60928_p6612

set_option maxRecDepth 4096 in
private lemma d60672_p8542 : doneAt 60672 (8542) :=
  link 60672 (8542) 128 (7646) (by decide) d60800_p7646

set_option maxRecDepth 4096 in
private lemma d60544_p9327 : doneAt 60544 (9327) :=
  link 60544 (9327) 128 (8542) (by decide) d60672_p8542

set_option maxRecDepth 4096 in
private lemma d60416_p462 : doneAt 60416 (462) :=
  link 60416 (462) 128 (9327) (by decide) d60544_p9327

set_option maxRecDepth 4096 in
private lemma d60288_m1448 : doneAt 60288 (-1448) :=
  link 60288 (-1448) 128 (462) (by decide) d60416_p462

set_option maxRecDepth 4096 in
private lemma d60160_p177 : doneAt 60160 (177) :=
  link 60160 (177) 128 (-1448) (by decide) d60288_m1448

set_option maxRecDepth 4096 in
private lemma d60032_p2812 : doneAt 60032 (2812) :=
  link 60032 (2812) 128 (177) (by decide) d60160_p177

set_option maxRecDepth 4096 in
private lemma d59904_m3267 : doneAt 59904 (-3267) :=
  link 59904 (-3267) 128 (2812) (by decide) d60032_p2812

set_option maxRecDepth 4096 in
private lemma d59776_p1411 : doneAt 59776 (1411) :=
  link 59776 (1411) 128 (-3267) (by decide) d59904_m3267

set_option maxRecDepth 4096 in
private lemma d59648_p4102 : doneAt 59648 (4102) :=
  link 59648 (4102) 128 (1411) (by decide) d59776_p1411

set_option maxRecDepth 4096 in
private lemma d59520_p5605 : doneAt 59520 (5605) :=
  link 59520 (5605) 128 (4102) (by decide) d59648_p4102

set_option maxRecDepth 4096 in
private lemma d59392_m1297 : doneAt 59392 (-1297) :=
  link 59392 (-1297) 128 (5605) (by decide) d59520_p5605

set_option maxRecDepth 4096 in
private lemma d59264_p1011 : doneAt 59264 (1011) :=
  link 59264 (1011) 128 (-1297) (by decide) d59392_m1297

set_option maxRecDepth 4096 in
private lemma d59136_p1729 : doneAt 59136 (1729) :=
  link 59136 (1729) 128 (1011) (by decide) d59264_p1011

set_option maxRecDepth 4096 in
private lemma d59008_p173 : doneAt 59008 (173) :=
  link 59008 (173) 128 (1729) (by decide) d59136_p1729

set_option maxRecDepth 4096 in
private lemma d58880_m2410 : doneAt 58880 (-2410) :=
  link 58880 (-2410) 128 (173) (by decide) d59008_p173

set_option maxRecDepth 4096 in
private lemma d58752_m4613 : doneAt 58752 (-4613) :=
  link 58752 (-4613) 128 (-2410) (by decide) d58880_m2410

set_option maxRecDepth 4096 in
private lemma d58624_m6078 : doneAt 58624 (-6078) :=
  link 58624 (-6078) 128 (-4613) (by decide) d58752_m4613

set_option maxRecDepth 4096 in
private lemma d58496_m7273 : doneAt 58496 (-7273) :=
  link 58496 (-7273) 128 (-6078) (by decide) d58624_m6078

set_option maxRecDepth 4096 in
private lemma d58368_m8301 : doneAt 58368 (-8301) :=
  link 58368 (-8301) 128 (-7273) (by decide) d58496_m7273

set_option maxRecDepth 4096 in
private lemma d58240_m9201 : doneAt 58240 (-9201) :=
  link 58240 (-9201) 128 (-8301) (by decide) d58368_m8301

set_option maxRecDepth 4096 in
private lemma d58112_m10039 : doneAt 58112 (-10039) :=
  link 58112 (-10039) 128 (-9201) (by decide) d58240_m9201

set_option maxRecDepth 4096 in
private lemma d57984_m10807 : doneAt 57984 (-10807) :=
  link 57984 (-10807) 128 (-10039) (by decide) d58112_m10039

set_option maxRecDepth 4096 in
private lemma d57856_m11574 : doneAt 57856 (-11574) :=
  link 57856 (-11574) 128 (-10807) (by decide) d57984_m10807

set_option maxRecDepth 4096 in
private lemma d57728_m12214 : doneAt 57728 (-12214) :=
  link 57728 (-12214) 128 (-11574) (by decide) d57856_m11574

set_option maxRecDepth 4096 in
private lemma d57600_m12854 : doneAt 57600 (-12854) :=
  link 57600 (-12854) 128 (-12214) (by decide) d57728_m12214

set_option maxRecDepth 4096 in
private lemma d57472_m13494 : doneAt 57472 (-13494) :=
  link 57472 (-13494) 128 (-12854) (by decide) d57600_m12854

set_option maxRecDepth 4096 in
private lemma d57344_m14134 : doneAt 57344 (-14134) :=
  link 57344 (-14134) 128 (-13494) (by decide) d57472_m13494

set_option maxRecDepth 4096 in
private lemma d57216_m14684 : doneAt 57216 (-14684) :=
  link 57216 (-14684) 128 (-14134) (by decide) d57344_m14134

set_option maxRecDepth 4096 in
private lemma d57088_m15196 : doneAt 57088 (-15196) :=
  link 57088 (-15196) 128 (-14684) (by decide) d57216_m14684

set_option maxRecDepth 4096 in
private lemma d56960_m15708 : doneAt 56960 (-15708) :=
  link 56960 (-15708) 128 (-15196) (by decide) d57088_m15196

set_option maxRecDepth 4096 in
private lemma d56832_m16220 : doneAt 56832 (-16220) :=
  link 56832 (-16220) 128 (-15708) (by decide) d56960_m15708

set_option maxRecDepth 4096 in
private lemma d56704_m16732 : doneAt 56704 (-16732) :=
  link 56704 (-16732) 128 (-16220) (by decide) d56832_m16220

set_option maxRecDepth 4096 in
private lemma d56576_m17244 : doneAt 56576 (-17244) :=
  link 56576 (-17244) 128 (-16732) (by decide) d56704_m16732

set_option maxRecDepth 4096 in
private lemma d56448_m17756 : doneAt 56448 (-17756) :=
  link 56448 (-17756) 128 (-17244) (by decide) d56576_m17244

set_option maxRecDepth 4096 in
private lemma d56320_m18268 : doneAt 56320 (-18268) :=
  link 56320 (-18268) 128 (-17756) (by decide) d56448_m17756

set_option maxRecDepth 4096 in
private lemma d56192_m18768 : doneAt 56192 (-18768) :=
  link 56192 (-18768) 128 (-18268) (by decide) d56320_m18268

set_option maxRecDepth 4096 in
private lemma d56064_m19152 : doneAt 56064 (-19152) :=
  link 56064 (-19152) 128 (-18768) (by decide) d56192_m18768

set_option maxRecDepth 4096 in
private lemma d55936_m19536 : doneAt 55936 (-19536) :=
  link 55936 (-19536) 128 (-19152) (by decide) d56064_m19152

set_option maxRecDepth 4096 in
private lemma d55808_m19920 : doneAt 55808 (-19920) :=
  link 55808 (-19920) 128 (-19536) (by decide) d55936_m19536

set_option maxRecDepth 4096 in
private lemma d55680_m20304 : doneAt 55680 (-20304) :=
  link 55680 (-20304) 128 (-19920) (by decide) d55808_m19920

set_option maxRecDepth 4096 in
private lemma d55552_m20688 : doneAt 55552 (-20688) :=
  link 55552 (-20688) 128 (-20304) (by decide) d55680_m20304

set_option maxRecDepth 4096 in
private lemma d55424_m21072 : doneAt 55424 (-21072) :=
  link 55424 (-21072) 128 (-20688) (by decide) d55552_m20688

set_option maxRecDepth 4096 in
private lemma d55296_m21456 : doneAt 55296 (-21456) :=
  link 55296 (-21456) 128 (-21072) (by decide) d55424_m21072

set_option maxRecDepth 4096 in
private lemma d55168_m21840 : doneAt 55168 (-21840) :=
  link 55168 (-21840) 128 (-21456) (by decide) d55296_m21456

set_option maxRecDepth 4096 in
private lemma d55040_m22224 : doneAt 55040 (-22224) :=
  link 55040 (-22224) 128 (-21840) (by decide) d55168_m21840

set_option maxRecDepth 4096 in
private lemma d54912_m22608 : doneAt 54912 (-22608) :=
  link 54912 (-22608) 128 (-22224) (by decide) d55040_m22224

set_option maxRecDepth 4096 in
private lemma d54784_m22992 : doneAt 54784 (-22992) :=
  link 54784 (-22992) 128 (-22608) (by decide) d54912_m22608

set_option maxRecDepth 4096 in
private lemma d54656_m23376 : doneAt 54656 (-23376) :=
  link 54656 (-23376) 128 (-22992) (by decide) d54784_m22992

set_option maxRecDepth 4096 in
private lemma d54528_m23760 : doneAt 54528 (-23760) :=
  link 54528 (-23760) 128 (-23376) (by decide) d54656_m23376

set_option maxRecDepth 4096 in
private lemma d54400_m24144 : doneAt 54400 (-24144) :=
  link 54400 (-24144) 128 (-23760) (by decide) d54528_m23760

set_option maxRecDepth 4096 in
private lemma d54272_m24528 : doneAt 54272 (-24528) :=
  link 54272 (-24528) 128 (-24144) (by decide) d54400_m24144

set_option maxRecDepth 4096 in
private lemma d54144_m24912 : doneAt 54144 (-24912) :=
  link 54144 (-24912) 128 (-24528) (by decide) d54272_m24528

set_option maxRecDepth 4096 in
private lemma d54016_m25296 : doneAt 54016 (-25296) :=
  link 54016 (-25296) 128 (-24912) (by decide) d54144_m24912

set_option maxRecDepth 4096 in
private lemma d53888_m25680 : doneAt 53888 (-25680) :=
  link 53888 (-25680) 128 (-25296) (by decide) d54016_m25296

set_option maxRecDepth 4096 in
private lemma d53760_m26064 : doneAt 53760 (-26064) :=
  link 53760 (-26064) 128 (-25680) (by decide) d53888_m25680

set_option maxRecDepth 4096 in
private lemma d53632_m26448 : doneAt 53632 (-26448) :=
  link 53632 (-26448) 128 (-26064) (by decide) d53760_m26064

set_option maxRecDepth 4096 in
private lemma d53504_m26809 : doneAt 53504 (-26809) :=
  link 53504 (-26809) 128 (-26448) (by decide) d53632_m26448

set_option maxRecDepth 4096 in
private lemma d53376_m27065 : doneAt 53376 (-27065) :=
  link 53376 (-27065) 128 (-26809) (by decide) d53504_m26809

set_option maxRecDepth 4096 in
private lemma d53248_m27321 : doneAt 53248 (-27321) :=
  link 53248 (-27321) 128 (-27065) (by decide) d53376_m27065

set_option maxRecDepth 4096 in
private lemma d53120_m27577 : doneAt 53120 (-27577) :=
  link 53120 (-27577) 128 (-27321) (by decide) d53248_m27321

set_option maxRecDepth 4096 in
private lemma d52992_m27833 : doneAt 52992 (-27833) :=
  link 52992 (-27833) 128 (-27577) (by decide) d53120_m27577

set_option maxRecDepth 4096 in
private lemma d52864_m28089 : doneAt 52864 (-28089) :=
  link 52864 (-28089) 128 (-27833) (by decide) d52992_m27833

set_option maxRecDepth 4096 in
private lemma d52736_m28345 : doneAt 52736 (-28345) :=
  link 52736 (-28345) 128 (-28089) (by decide) d52864_m28089

set_option maxRecDepth 4096 in
private lemma d52608_m28601 : doneAt 52608 (-28601) :=
  link 52608 (-28601) 128 (-28345) (by decide) d52736_m28345

set_option maxRecDepth 4096 in
private lemma d52480_m28857 : doneAt 52480 (-28857) :=
  link 52480 (-28857) 128 (-28601) (by decide) d52608_m28601

set_option maxRecDepth 4096 in
private lemma d52352_m29113 : doneAt 52352 (-29113) :=
  link 52352 (-29113) 128 (-28857) (by decide) d52480_m28857

set_option maxRecDepth 4096 in
private lemma d52224_m29369 : doneAt 52224 (-29369) :=
  link 52224 (-29369) 128 (-29113) (by decide) d52352_m29113

set_option maxRecDepth 4096 in
private lemma d52096_m29625 : doneAt 52096 (-29625) :=
  link 52096 (-29625) 128 (-29369) (by decide) d52224_m29369

set_option maxRecDepth 4096 in
private lemma d51968_m29881 : doneAt 51968 (-29881) :=
  link 51968 (-29881) 128 (-29625) (by decide) d52096_m29625

set_option maxRecDepth 4096 in
private lemma d51840_m30137 : doneAt 51840 (-30137) :=
  link 51840 (-30137) 128 (-29881) (by decide) d51968_m29881

set_option maxRecDepth 4096 in
private lemma d51712_m30393 : doneAt 51712 (-30393) :=
  link 51712 (-30393) 128 (-30137) (by decide) d51840_m30137

set_option maxRecDepth 4096 in
private lemma d51584_m30649 : doneAt 51584 (-30649) :=
  link 51584 (-30649) 128 (-30393) (by decide) d51712_m30393

set_option maxRecDepth 4096 in
private lemma d51456_m30905 : doneAt 51456 (-30905) :=
  link 51456 (-30905) 128 (-30649) (by decide) d51584_m30649

set_option maxRecDepth 4096 in
private lemma d51328_m31161 : doneAt 51328 (-31161) :=
  link 51328 (-31161) 128 (-30905) (by decide) d51456_m30905

set_option maxRecDepth 4096 in
private lemma d51200_m31417 : doneAt 51200 (-31417) :=
  link 51200 (-31417) 128 (-31161) (by decide) d51328_m31161

set_option maxRecDepth 4096 in
private lemma d51072_m31673 : doneAt 51072 (-31673) :=
  link 51072 (-31673) 128 (-31417) (by decide) d51200_m31417

set_option maxRecDepth 4096 in
private lemma d50944_m31929 : doneAt 50944 (-31929) :=
  link 50944 (-31929) 128 (-31673) (by decide) d51072_m31673

set_option maxRecDepth 4096 in
private lemma d50816_m32185 : doneAt 50816 (-32185) :=
  link 50816 (-32185) 128 (-31929) (by decide) d50944_m31929

set_option maxRecDepth 4096 in
private lemma d50688_m32441 : doneAt 50688 (-32441) :=
  link 50688 (-32441) 128 (-32185) (by decide) d50816_m32185

set_option maxRecDepth 4096 in
private lemma d50560_m32697 : doneAt 50560 (-32697) :=
  link 50560 (-32697) 128 (-32441) (by decide) d50688_m32441

set_option maxRecDepth 4096 in
private lemma d50432_m32953 : doneAt 50432 (-32953) :=
  link 50432 (-32953) 128 (-32697) (by decide) d50560_m32697

set_option maxRecDepth 4096 in
private lemma d50304_m33209 : doneAt 50304 (-33209) :=
  link 50304 (-33209) 128 (-32953) (by decide) d50432_m32953

set_option maxRecDepth 4096 in
private lemma d50176_m33465 : doneAt 50176 (-33465) :=
  link 50176 (-33465) 128 (-33209) (by decide) d50304_m33209

set_option maxRecDepth 4096 in
private lemma d50048_m33721 : doneAt 50048 (-33721) :=
  link 50048 (-33721) 128 (-33465) (by decide) d50176_m33465

set_option maxRecDepth 4096 in
private lemma d49920_m33977 : doneAt 49920 (-33977) :=
  link 49920 (-33977) 128 (-33721) (by decide) d50048_m33721

set_option maxRecDepth 4096 in
private lemma d49792_m34233 : doneAt 49792 (-34233) :=
  link 49792 (-34233) 128 (-33977) (by decide) d49920_m33977

set_option maxRecDepth 4096 in
private lemma d49664_m34489 : doneAt 49664 (-34489) :=
  link 49664 (-34489) 128 (-34233) (by decide) d49792_m34233

set_option maxRecDepth 4096 in
private lemma d49536_m34745 : doneAt 49536 (-34745) :=
  link 49536 (-34745) 128 (-34489) (by decide) d49664_m34489

set_option maxRecDepth 4096 in
private lemma d49408_m35001 : doneAt 49408 (-35001) :=
  link 49408 (-35001) 128 (-34745) (by decide) d49536_m34745

set_option maxRecDepth 4096 in
private lemma d49280_m35257 : doneAt 49280 (-35257) :=
  link 49280 (-35257) 128 (-35001) (by decide) d49408_m35001

set_option maxRecDepth 4096 in
private lemma d49152_m35513 : doneAt 49152 (-35513) :=
  link 49152 (-35513) 128 (-35257) (by decide) d49280_m35257

set_option maxRecDepth 4096 in
private lemma d49024_m35769 : doneAt 49024 (-35769) :=
  link 49024 (-35769) 128 (-35513) (by decide) d49152_m35513

set_option maxRecDepth 4096 in
private lemma d48896_m36025 : doneAt 48896 (-36025) :=
  link 48896 (-36025) 128 (-35769) (by decide) d49024_m35769

set_option maxRecDepth 4096 in
private lemma d48768_m36281 : doneAt 48768 (-36281) :=
  link 48768 (-36281) 128 (-36025) (by decide) d48896_m36025

set_option maxRecDepth 4096 in
private lemma d48640_m36537 : doneAt 48640 (-36537) :=
  link 48640 (-36537) 128 (-36281) (by decide) d48768_m36281

set_option maxRecDepth 4096 in
private lemma d48512_m36793 : doneAt 48512 (-36793) :=
  link 48512 (-36793) 128 (-36537) (by decide) d48640_m36537

set_option maxRecDepth 4096 in
private lemma d48384_m37049 : doneAt 48384 (-37049) :=
  link 48384 (-37049) 128 (-36793) (by decide) d48512_m36793

set_option maxRecDepth 4096 in
private lemma d48256_m37305 : doneAt 48256 (-37305) :=
  link 48256 (-37305) 128 (-37049) (by decide) d48384_m37049

set_option maxRecDepth 4096 in
private lemma d48128_m37561 : doneAt 48128 (-37561) :=
  link 48128 (-37561) 128 (-37305) (by decide) d48256_m37305

set_option maxRecDepth 4096 in
private lemma d48000_m37817 : doneAt 48000 (-37817) :=
  link 48000 (-37817) 128 (-37561) (by decide) d48128_m37561

set_option maxRecDepth 4096 in
private lemma d47872_m38073 : doneAt 47872 (-38073) :=
  link 47872 (-38073) 128 (-37817) (by decide) d48000_m37817

set_option maxRecDepth 4096 in
private lemma d47744_m38329 : doneAt 47744 (-38329) :=
  link 47744 (-38329) 128 (-38073) (by decide) d47872_m38073

set_option maxRecDepth 4096 in
private lemma d47616_m38585 : doneAt 47616 (-38585) :=
  link 47616 (-38585) 128 (-38329) (by decide) d47744_m38329

set_option maxRecDepth 4096 in
private lemma d47488_m38841 : doneAt 47488 (-38841) :=
  link 47488 (-38841) 128 (-38585) (by decide) d47616_m38585

set_option maxRecDepth 4096 in
private lemma d47360_m39097 : doneAt 47360 (-39097) :=
  link 47360 (-39097) 128 (-38841) (by decide) d47488_m38841

set_option maxRecDepth 4096 in
private lemma d47232_m39353 : doneAt 47232 (-39353) :=
  link 47232 (-39353) 128 (-39097) (by decide) d47360_m39097

set_option maxRecDepth 4096 in
private lemma d47104_m39609 : doneAt 47104 (-39609) :=
  link 47104 (-39609) 128 (-39353) (by decide) d47232_m39353

set_option maxRecDepth 4096 in
private lemma d46976_m39865 : doneAt 46976 (-39865) :=
  link 46976 (-39865) 128 (-39609) (by decide) d47104_m39609

set_option maxRecDepth 4096 in
private lemma d46848_m40121 : doneAt 46848 (-40121) :=
  link 46848 (-40121) 128 (-39865) (by decide) d46976_m39865

set_option maxRecDepth 4096 in
private lemma d46720_m40377 : doneAt 46720 (-40377) :=
  link 46720 (-40377) 128 (-40121) (by decide) d46848_m40121

set_option maxRecDepth 4096 in
private lemma d46592_m40633 : doneAt 46592 (-40633) :=
  link 46592 (-40633) 128 (-40377) (by decide) d46720_m40377

set_option maxRecDepth 4096 in
private lemma d46464_m40889 : doneAt 46464 (-40889) :=
  link 46464 (-40889) 128 (-40633) (by decide) d46592_m40633

set_option maxRecDepth 4096 in
private lemma d46336_m41145 : doneAt 46336 (-41145) :=
  link 46336 (-41145) 128 (-40889) (by decide) d46464_m40889

set_option maxRecDepth 4096 in
private lemma d46208_m41401 : doneAt 46208 (-41401) :=
  link 46208 (-41401) 128 (-41145) (by decide) d46336_m41145

set_option maxRecDepth 4096 in
private lemma d46080_m41657 : doneAt 46080 (-41657) :=
  link 46080 (-41657) 128 (-41401) (by decide) d46208_m41401

set_option maxRecDepth 4096 in
private lemma d45952_m41913 : doneAt 45952 (-41913) :=
  link 45952 (-41913) 128 (-41657) (by decide) d46080_m41657

set_option maxRecDepth 4096 in
private lemma d45824_m42169 : doneAt 45824 (-42169) :=
  link 45824 (-42169) 128 (-41913) (by decide) d45952_m41913

set_option maxRecDepth 4096 in
private lemma d45696_m42425 : doneAt 45696 (-42425) :=
  link 45696 (-42425) 128 (-42169) (by decide) d45824_m42169

set_option maxRecDepth 4096 in
private lemma d45568_m42681 : doneAt 45568 (-42681) :=
  link 45568 (-42681) 128 (-42425) (by decide) d45696_m42425

set_option maxRecDepth 4096 in
private lemma d45440_m42937 : doneAt 45440 (-42937) :=
  link 45440 (-42937) 128 (-42681) (by decide) d45568_m42681

set_option maxRecDepth 4096 in
private lemma d45312_m43193 : doneAt 45312 (-43193) :=
  link 45312 (-43193) 128 (-42937) (by decide) d45440_m42937

set_option maxRecDepth 4096 in
private lemma d45184_m43449 : doneAt 45184 (-43449) :=
  link 45184 (-43449) 128 (-43193) (by decide) d45312_m43193

set_option maxRecDepth 4096 in
private lemma d45056_m43705 : doneAt 45056 (-43705) :=
  link 45056 (-43705) 128 (-43449) (by decide) d45184_m43449

set_option maxRecDepth 4096 in
private lemma d44928_m43961 : doneAt 44928 (-43961) :=
  link 44928 (-43961) 128 (-43705) (by decide) d45056_m43705

set_option maxRecDepth 4096 in
private lemma d44800_m44217 : doneAt 44800 (-44217) :=
  link 44800 (-44217) 128 (-43961) (by decide) d44928_m43961

set_option maxRecDepth 4096 in
private lemma d44672_m44473 : doneAt 44672 (-44473) :=
  link 44672 (-44473) 128 (-44217) (by decide) d44800_m44217

set_option maxRecDepth 4096 in
private lemma d44544_p506 : doneAt 44544 (506) :=
  link 44544 (506) 128 (-44473) (by decide) d44672_m44473

set_option maxRecDepth 4096 in
private lemma d44416_m2606 : doneAt 44416 (-2606) :=
  link 44416 (-2606) 128 (506) (by decide) d44544_p506

set_option maxRecDepth 4096 in
private lemma d44288_m2766 : doneAt 44288 (-2766) :=
  link 44288 (-2766) 128 (-2606) (by decide) d44416_m2606

set_option maxRecDepth 4096 in
private lemma d44160_m2527 : doneAt 44160 (-2527) :=
  link 44160 (-2527) 128 (-2766) (by decide) d44288_m2766

set_option maxRecDepth 4096 in
private lemma d44032_m239 : doneAt 44032 (-239) :=
  link 44032 (-239) 128 (-2527) (by decide) d44160_m2527

set_option maxRecDepth 4096 in
private lemma d43904_p321 : doneAt 43904 (321) :=
  link 43904 (321) 128 (-239) (by decide) d44032_m239

set_option maxRecDepth 4096 in
private lemma d43776_p3309 : doneAt 43776 (3309) :=
  link 43776 (3309) 128 (321) (by decide) d43904_p321

set_option maxRecDepth 4096 in
private lemma d43648_p4646 : doneAt 43648 (4646) :=
  link 43648 (4646) 128 (3309) (by decide) d43776_p3309

set_option maxRecDepth 4096 in
private lemma d43520_p5661 : doneAt 43520 (5661) :=
  link 43520 (5661) 128 (4646) (by decide) d43648_p4646

set_option maxRecDepth 4096 in
private lemma d43392_p21 : doneAt 43392 (21) :=
  link 43392 (21) 128 (5661) (by decide) d43520_p5661

set_option maxRecDepth 4096 in
private lemma d43264_p2919 : doneAt 43264 (2919) :=
  link 43264 (2919) 128 (21) (by decide) d43392_p21

set_option maxRecDepth 4096 in
private lemma d43136_p4369 : doneAt 43136 (4369) :=
  link 43136 (4369) 128 (2919) (by decide) d43264_p2919

set_option maxRecDepth 4096 in
private lemma d43008_p5431 : doneAt 43008 (5431) :=
  link 43008 (5431) 128 (4369) (by decide) d43136_p4369

set_option maxRecDepth 4096 in
private lemma d42880_p6298 : doneAt 42880 (6298) :=
  link 42880 (6298) 128 (5431) (by decide) d43008_p5431

set_option maxRecDepth 4096 in
private lemma d42752_p7066 : doneAt 42752 (7066) :=
  link 42752 (7066) 128 (6298) (by decide) d42880_p6298

set_option maxRecDepth 4096 in
private lemma d42624_p7715 : doneAt 42624 (7715) :=
  link 42624 (7715) 128 (7066) (by decide) d42752_p7066

set_option maxRecDepth 4096 in
private lemma d42496_p8355 : doneAt 42496 (8355) :=
  link 42496 (8355) 128 (7715) (by decide) d42624_p7715

set_option maxRecDepth 4096 in
private lemma d42368_p8894 : doneAt 42368 (8894) :=
  link 42368 (8894) 128 (8355) (by decide) d42496_p8355

set_option maxRecDepth 4096 in
private lemma d42240_p9406 : doneAt 42240 (9406) :=
  link 42240 (9406) 128 (8894) (by decide) d42368_p8894

set_option maxRecDepth 4096 in
private lemma d42112_p9918 : doneAt 42112 (9918) :=
  link 42112 (9918) 128 (9406) (by decide) d42240_p9406

set_option maxRecDepth 4096 in
private lemma d41984_p10430 : doneAt 41984 (10430) :=
  link 41984 (10430) 128 (9918) (by decide) d42112_p9918

set_option maxRecDepth 4096 in
private lemma d41856_p10829 : doneAt 41856 (10829) :=
  link 41856 (10829) 128 (10430) (by decide) d41984_p10430

set_option maxRecDepth 4096 in
private lemma d41728_p11213 : doneAt 41728 (11213) :=
  link 41728 (11213) 128 (10829) (by decide) d41856_p10829

set_option maxRecDepth 4096 in
private lemma d41600_p11597 : doneAt 41600 (11597) :=
  link 41600 (11597) 128 (11213) (by decide) d41728_p11213

set_option maxRecDepth 4096 in
private lemma d41472_p11981 : doneAt 41472 (11981) :=
  link 41472 (11981) 128 (11597) (by decide) d41600_p11597

set_option maxRecDepth 4096 in
private lemma d41344_p12365 : doneAt 41344 (12365) :=
  link 41344 (12365) 128 (11981) (by decide) d41472_p11981

set_option maxRecDepth 4096 in
private lemma d41216_p12749 : doneAt 41216 (12749) :=
  link 41216 (12749) 128 (12365) (by decide) d41344_p12365

set_option maxRecDepth 4096 in
private lemma d41088_p13133 : doneAt 41088 (13133) :=
  link 41088 (13133) 128 (12749) (by decide) d41216_p12749

set_option maxRecDepth 4096 in
private lemma d40960_p13517 : doneAt 40960 (13517) :=
  link 40960 (13517) 128 (13133) (by decide) d41088_p13133

set_option maxRecDepth 4096 in
private lemma d40832_p13814 : doneAt 40832 (13814) :=
  link 40832 (13814) 128 (13517) (by decide) d40960_p13517

set_option maxRecDepth 4096 in
private lemma d40704_p14070 : doneAt 40704 (14070) :=
  link 40704 (14070) 128 (13814) (by decide) d40832_p13814

set_option maxRecDepth 4096 in
private lemma d40576_p14326 : doneAt 40576 (14326) :=
  link 40576 (14326) 128 (14070) (by decide) d40704_p14070

set_option maxRecDepth 4096 in
private lemma d40448_p14582 : doneAt 40448 (14582) :=
  link 40448 (14582) 128 (14326) (by decide) d40576_p14326

set_option maxRecDepth 4096 in
private lemma d40320_p14838 : doneAt 40320 (14838) :=
  link 40320 (14838) 128 (14582) (by decide) d40448_p14582

set_option maxRecDepth 4096 in
private lemma d40192_p15094 : doneAt 40192 (15094) :=
  link 40192 (15094) 128 (14838) (by decide) d40320_p14838

set_option maxRecDepth 4096 in
private lemma d40064_p15350 : doneAt 40064 (15350) :=
  link 40064 (15350) 128 (15094) (by decide) d40192_p15094

set_option maxRecDepth 4096 in
private lemma d39936_p15606 : doneAt 39936 (15606) :=
  link 39936 (15606) 128 (15350) (by decide) d40064_p15350

set_option maxRecDepth 4096 in
private lemma d39808_p15862 : doneAt 39808 (15862) :=
  link 39808 (15862) 128 (15606) (by decide) d39936_p15606

set_option maxRecDepth 4096 in
private lemma d39680_p16118 : doneAt 39680 (16118) :=
  link 39680 (16118) 128 (15862) (by decide) d39808_p15862

set_option maxRecDepth 4096 in
private lemma d39552_p16374 : doneAt 39552 (16374) :=
  link 39552 (16374) 128 (16118) (by decide) d39680_p16118

set_option maxRecDepth 4096 in
private lemma d39424_p16630 : doneAt 39424 (16630) :=
  link 39424 (16630) 128 (16374) (by decide) d39552_p16374

set_option maxRecDepth 4096 in
private lemma d39296_p16886 : doneAt 39296 (16886) :=
  link 39296 (16886) 128 (16630) (by decide) d39424_p16630

set_option maxRecDepth 4096 in
private lemma d39168_p17142 : doneAt 39168 (17142) :=
  link 39168 (17142) 128 (16886) (by decide) d39296_p16886

set_option maxRecDepth 4096 in
private lemma d39040_p17398 : doneAt 39040 (17398) :=
  link 39040 (17398) 128 (17142) (by decide) d39168_p17142

set_option maxRecDepth 4096 in
private lemma d38912_p17654 : doneAt 38912 (17654) :=
  link 38912 (17654) 128 (17398) (by decide) d39040_p17398

set_option maxRecDepth 4096 in
private lemma d38784_p17910 : doneAt 38784 (17910) :=
  link 38784 (17910) 128 (17654) (by decide) d38912_p17654

set_option maxRecDepth 4096 in
private lemma d38656_p18166 : doneAt 38656 (18166) :=
  link 38656 (18166) 128 (17910) (by decide) d38784_p17910

set_option maxRecDepth 4096 in
private lemma d38528_p18422 : doneAt 38528 (18422) :=
  link 38528 (18422) 128 (18166) (by decide) d38656_p18166

set_option maxRecDepth 4096 in
private lemma d38400_p18678 : doneAt 38400 (18678) :=
  link 38400 (18678) 128 (18422) (by decide) d38528_p18422

set_option maxRecDepth 4096 in
private lemma d38272_p18934 : doneAt 38272 (18934) :=
  link 38272 (18934) 128 (18678) (by decide) d38400_p18678

set_option maxRecDepth 4096 in
private lemma d38144_p19143 : doneAt 38144 (19143) :=
  link 38144 (19143) 128 (18934) (by decide) d38272_p18934

set_option maxRecDepth 4096 in
private lemma d38016_p19271 : doneAt 38016 (19271) :=
  link 38016 (19271) 128 (19143) (by decide) d38144_p19143

set_option maxRecDepth 4096 in
private lemma d38016_m2716 : doneAt 38016 (-2716) :=
  link 38016 (-2716) 106 (0) (by decide) (closeAt 38122)

set_option maxRecDepth 4096 in
private lemma d37888_p19399 : doneAt 37888 (19399) :=
  link 37888 (19399) 128 (19271) (by decide) d38016_p19271

set_option maxRecDepth 4096 in
private lemma d37888_m4188 : doneAt 37888 (-4188) :=
  link 37888 (-4188) 128 (-2716) (by decide) d38016_m2716

set_option maxRecDepth 4096 in
private lemma d37760_p19527 : doneAt 37760 (19527) :=
  link 37760 (19527) 128 (19399) (by decide) d37888_p19399

set_option maxRecDepth 4096 in
private lemma d37760_m5273 : doneAt 37760 (-5273) :=
  link 37760 (-5273) 128 (-4188) (by decide) d37888_m4188

set_option maxRecDepth 4096 in
private lemma d37632_p19655 : doneAt 37632 (19655) :=
  link 37632 (19655) 128 (19527) (by decide) d37760_p19527

set_option maxRecDepth 4096 in
private lemma d37632_m2492 : doneAt 37632 (-2492) :=
  link 37632 (-2492) 128 (-5273) (by decide) d37760_m5273

set_option maxRecDepth 4096 in
private lemma d37504_p19783 : doneAt 37504 (19783) :=
  link 37504 (19783) 128 (19655) (by decide) d37632_p19655

set_option maxRecDepth 4096 in
private lemma d37504_m2824 : doneAt 37504 (-2824) :=
  link 37504 (-2824) 128 (-2492) (by decide) d37632_m2492

set_option maxRecDepth 4096 in
private lemma d37376_p19911 : doneAt 37376 (19911) :=
  link 37376 (19911) 128 (19783) (by decide) d37504_p19783

set_option maxRecDepth 4096 in
private lemma d37376_p1531 : doneAt 37376 (1531) :=
  link 37376 (1531) 128 (-2824) (by decide) d37504_m2824

set_option maxRecDepth 4096 in
private lemma d37248_p20039 : doneAt 37248 (20039) :=
  link 37248 (20039) 128 (19911) (by decide) d37376_p19911

set_option maxRecDepth 4096 in
private lemma d37248_p2562 : doneAt 37248 (2562) :=
  link 37248 (2562) 128 (1531) (by decide) d37376_p1531

set_option maxRecDepth 4096 in
private lemma d37120_p20167 : doneAt 37120 (20167) :=
  link 37120 (20167) 128 (20039) (by decide) d37248_p20039

set_option maxRecDepth 4096 in
private lemma d37120_p1451 : doneAt 37120 (1451) :=
  link 37120 (1451) 128 (2562) (by decide) d37248_p2562

set_option maxRecDepth 4096 in
private lemma d36992_p20295 : doneAt 36992 (20295) :=
  link 36992 (20295) 128 (20167) (by decide) d37120_p20167

set_option maxRecDepth 4096 in
private lemma d36992_p3353 : doneAt 36992 (3353) :=
  link 36992 (3353) 128 (1451) (by decide) d37120_p1451

set_option maxRecDepth 4096 in
private lemma d36864_p20423 : doneAt 36864 (20423) :=
  link 36864 (20423) 128 (20295) (by decide) d36992_p20295

set_option maxRecDepth 4096 in
private lemma d36864_p4490 : doneAt 36864 (4490) :=
  link 36864 (4490) 128 (3353) (by decide) d36992_p3353

set_option maxRecDepth 4096 in
private lemma d36736_p20551 : doneAt 36736 (20551) :=
  link 36736 (20551) 128 (20423) (by decide) d36864_p20423

set_option maxRecDepth 4096 in
private lemma d36736_p5378 : doneAt 36736 (5378) :=
  link 36736 (5378) 128 (4490) (by decide) d36864_p4490

set_option maxRecDepth 4096 in
private lemma d36608_p20679 : doneAt 36608 (20679) :=
  link 36608 (20679) 128 (20551) (by decide) d36736_p20551

set_option maxRecDepth 4096 in
private lemma d36608_p6138 : doneAt 36608 (6138) :=
  link 36608 (6138) 128 (5378) (by decide) d36736_p5378

set_option maxRecDepth 4096 in
private lemma d36480_p20807 : doneAt 36480 (20807) :=
  link 36480 (20807) 128 (20679) (by decide) d36608_p20679

set_option maxRecDepth 4096 in
private lemma d36480_p6778 : doneAt 36480 (6778) :=
  link 36480 (6778) 128 (6138) (by decide) d36608_p6138

set_option maxRecDepth 4096 in
private lemma d36352_p20935 : doneAt 36352 (20935) :=
  link 36352 (20935) 128 (20807) (by decide) d36480_p20807

set_option maxRecDepth 4096 in
private lemma d36352_p7389 : doneAt 36352 (7389) :=
  link 36352 (7389) 128 (6778) (by decide) d36480_p6778

set_option maxRecDepth 4096 in
private lemma d36224_p21063 : doneAt 36224 (21063) :=
  link 36224 (21063) 128 (20935) (by decide) d36352_p20935

set_option maxRecDepth 4096 in
private lemma d36224_p7901 : doneAt 36224 (7901) :=
  link 36224 (7901) 128 (7389) (by decide) d36352_p7389

set_option maxRecDepth 4096 in
private lemma d36096_p21191 : doneAt 36096 (21191) :=
  link 36096 (21191) 128 (21063) (by decide) d36224_p21063

set_option maxRecDepth 4096 in
private lemma d36096_p8413 : doneAt 36096 (8413) :=
  link 36096 (8413) 128 (7901) (by decide) d36224_p7901

set_option maxRecDepth 4096 in
private lemma d35968_p21319 : doneAt 35968 (21319) :=
  link 35968 (21319) 128 (21191) (by decide) d36096_p21191

set_option maxRecDepth 4096 in
private lemma d35968_p8925 : doneAt 35968 (8925) :=
  link 35968 (8925) 128 (8413) (by decide) d36096_p8413

set_option maxRecDepth 4096 in
private lemma d35840_p21447 : doneAt 35840 (21447) :=
  link 35840 (21447) 128 (21319) (by decide) d35968_p21319

set_option maxRecDepth 4096 in
private lemma d35840_m2807 : doneAt 35840 (-2807) :=
  link 35840 (-2807) 128 (8925) (by decide) d35968_p8925

set_option maxRecDepth 4096 in
private lemma d35712_p21575 : doneAt 35712 (21575) :=
  link 35712 (21575) 128 (21447) (by decide) d35840_p21447

set_option maxRecDepth 4096 in
private lemma d35712_m1122 : doneAt 35712 (-1122) :=
  link 35712 (-1122) 128 (-2807) (by decide) d35840_m2807

set_option maxRecDepth 4096 in
private lemma d35584_p21703 : doneAt 35584 (21703) :=
  link 35584 (21703) 128 (21575) (by decide) d35712_p21575

set_option maxRecDepth 4096 in
private lemma d35584_p1023 : doneAt 35584 (1023) :=
  link 35584 (1023) 128 (-1122) (by decide) d35712_m1122

set_option maxRecDepth 4096 in
private lemma d35456_p21831 : doneAt 35456 (21831) :=
  link 35456 (21831) 128 (21703) (by decide) d35584_p21703

set_option maxRecDepth 4096 in
private lemma d35456_m1541 : doneAt 35456 (-1541) :=
  link 35456 (-1541) 128 (1023) (by decide) d35584_p1023

set_option maxRecDepth 4096 in
private lemma d35328_p21959 : doneAt 35328 (21959) :=
  link 35328 (21959) 128 (21831) (by decide) d35456_p21831

set_option maxRecDepth 4096 in
private lemma d35328_m3426 : doneAt 35328 (-3426) :=
  link 35328 (-3426) 128 (-1541) (by decide) d35456_m1541

set_option maxRecDepth 4096 in
private lemma d35200_p22087 : doneAt 35200 (22087) :=
  link 35200 (22087) 128 (21959) (by decide) d35328_p21959

set_option maxRecDepth 4096 in
private lemma d35200_m4609 : doneAt 35200 (-4609) :=
  link 35200 (-4609) 128 (-3426) (by decide) d35328_m3426

set_option maxRecDepth 4096 in
private lemma d35072_p22215 : doneAt 35072 (22215) :=
  link 35072 (22215) 128 (22087) (by decide) d35200_p22087

set_option maxRecDepth 4096 in
private lemma d35072_m5556 : doneAt 35072 (-5556) :=
  link 35072 (-5556) 128 (-4609) (by decide) d35200_m4609

set_option maxRecDepth 4096 in
private lemma d34944_p22343 : doneAt 34944 (22343) :=
  link 34944 (22343) 128 (22215) (by decide) d35072_p22215

set_option maxRecDepth 4096 in
private lemma d34944_m6364 : doneAt 34944 (-6364) :=
  link 34944 (-6364) 128 (-5556) (by decide) d35072_m5556

set_option maxRecDepth 4096 in
private lemma d34816_p22471 : doneAt 34816 (22471) :=
  link 34816 (22471) 128 (22343) (by decide) d34944_p22343

set_option maxRecDepth 4096 in
private lemma d34816_m7104 : doneAt 34816 (-7104) :=
  link 34816 (-7104) 128 (-6364) (by decide) d34944_m6364

set_option maxRecDepth 4096 in
private lemma d34688_p22599 : doneAt 34688 (22599) :=
  link 34688 (22599) 128 (22471) (by decide) d34816_p22471

set_option maxRecDepth 4096 in
private lemma d34688_m7744 : doneAt 34688 (-7744) :=
  link 34688 (-7744) 128 (-7104) (by decide) d34816_m7104

set_option maxRecDepth 4096 in
private lemma d34560_p22727 : doneAt 34560 (22727) :=
  link 34560 (22727) 128 (22599) (by decide) d34688_p22599

set_option maxRecDepth 4096 in
private lemma d34560_m8384 : doneAt 34560 (-8384) :=
  link 34560 (-8384) 128 (-7744) (by decide) d34688_m7744

set_option maxRecDepth 4096 in
private lemma d34432_p22855 : doneAt 34432 (22855) :=
  link 34432 (22855) 128 (22727) (by decide) d34560_p22727

set_option maxRecDepth 4096 in
private lemma d34432_m8944 : doneAt 34432 (-8944) :=
  link 34432 (-8944) 128 (-8384) (by decide) d34560_m8384

set_option maxRecDepth 4096 in
private lemma d34304_p22983 : doneAt 34304 (22983) :=
  link 34304 (22983) 128 (22855) (by decide) d34432_p22855

set_option maxRecDepth 4096 in
private lemma d34304_m9456 : doneAt 34304 (-9456) :=
  link 34304 (-9456) 128 (-8944) (by decide) d34432_m8944

set_option maxRecDepth 4096 in
private lemma d34176_p23111 : doneAt 34176 (23111) :=
  link 34176 (23111) 128 (22983) (by decide) d34304_p22983

set_option maxRecDepth 4096 in
private lemma d34176_m9968 : doneAt 34176 (-9968) :=
  link 34176 (-9968) 128 (-9456) (by decide) d34304_m9456

set_option maxRecDepth 4096 in
private lemma d34048_p23239 : doneAt 34048 (23239) :=
  link 34048 (23239) 128 (23111) (by decide) d34176_p23111

set_option maxRecDepth 4096 in
private lemma d34048_m10480 : doneAt 34048 (-10480) :=
  link 34048 (-10480) 128 (-9968) (by decide) d34176_m9968

set_option maxRecDepth 4096 in
private lemma d33920_p23367 : doneAt 33920 (23367) :=
  link 33920 (23367) 128 (23239) (by decide) d34048_p23239

set_option maxRecDepth 4096 in
private lemma d33920_m10992 : doneAt 33920 (-10992) :=
  link 33920 (-10992) 128 (-10480) (by decide) d34048_m10480

set_option maxRecDepth 4096 in
private lemma d33792_p23495 : doneAt 33792 (23495) :=
  link 33792 (23495) 128 (23367) (by decide) d33920_p23367

set_option maxRecDepth 4096 in
private lemma d33792_m11448 : doneAt 33792 (-11448) :=
  link 33792 (-11448) 128 (-10992) (by decide) d33920_m10992

set_option maxRecDepth 4096 in
private lemma d33664_p23623 : doneAt 33664 (23623) :=
  link 33664 (23623) 128 (23495) (by decide) d33792_p23495

set_option maxRecDepth 4096 in
private lemma d33664_m11832 : doneAt 33664 (-11832) :=
  link 33664 (-11832) 128 (-11448) (by decide) d33792_m11448

set_option maxRecDepth 4096 in
private lemma d33536_p23751 : doneAt 33536 (23751) :=
  link 33536 (23751) 128 (23623) (by decide) d33664_p23623

set_option maxRecDepth 4096 in
private lemma d33536_m12216 : doneAt 33536 (-12216) :=
  link 33536 (-12216) 128 (-11832) (by decide) d33664_m11832

set_option maxRecDepth 4096 in
private lemma d33408_p23879 : doneAt 33408 (23879) :=
  link 33408 (23879) 128 (23751) (by decide) d33536_p23751

set_option maxRecDepth 4096 in
private lemma d33408_m12600 : doneAt 33408 (-12600) :=
  link 33408 (-12600) 128 (-12216) (by decide) d33536_m12216

set_option maxRecDepth 4096 in
private lemma d33280_p24007 : doneAt 33280 (24007) :=
  link 33280 (24007) 128 (23879) (by decide) d33408_p23879

set_option maxRecDepth 4096 in
private lemma d33280_m12984 : doneAt 33280 (-12984) :=
  link 33280 (-12984) 128 (-12600) (by decide) d33408_m12600

set_option maxRecDepth 4096 in
private lemma d33152_p24135 : doneAt 33152 (24135) :=
  link 33152 (24135) 128 (24007) (by decide) d33280_p24007

set_option maxRecDepth 4096 in
private lemma d33152_m13368 : doneAt 33152 (-13368) :=
  link 33152 (-13368) 128 (-12984) (by decide) d33280_m12984

set_option maxRecDepth 4096 in
private lemma d33024_p24263 : doneAt 33024 (24263) :=
  link 33024 (24263) 128 (24135) (by decide) d33152_p24135

set_option maxRecDepth 4096 in
private lemma d33024_m13752 : doneAt 33024 (-13752) :=
  link 33024 (-13752) 128 (-13368) (by decide) d33152_m13368

set_option maxRecDepth 4096 in
private lemma d32896_p24391 : doneAt 32896 (24391) :=
  link 32896 (24391) 128 (24263) (by decide) d33024_p24263

set_option maxRecDepth 4096 in
private lemma d32896_m14136 : doneAt 32896 (-14136) :=
  link 32896 (-14136) 128 (-13752) (by decide) d33024_m13752

set_option maxRecDepth 4096 in
private lemma d32768_p24519 : doneAt 32768 (24519) :=
  link 32768 (24519) 128 (24391) (by decide) d32896_p24391

set_option maxRecDepth 4096 in
private lemma d32768_m14520 : doneAt 32768 (-14520) :=
  link 32768 (-14520) 128 (-14136) (by decide) d32896_m14136

set_option maxRecDepth 4096 in
private lemma d32640_p24647 : doneAt 32640 (24647) :=
  link 32640 (24647) 128 (24519) (by decide) d32768_p24519

set_option maxRecDepth 4096 in
private lemma d32640_m14904 : doneAt 32640 (-14904) :=
  link 32640 (-14904) 128 (-14520) (by decide) d32768_m14520

set_option maxRecDepth 4096 in
private lemma d32512_p24775 : doneAt 32512 (24775) :=
  link 32512 (24775) 128 (24647) (by decide) d32640_p24647

set_option maxRecDepth 4096 in
private lemma d32512_m15288 : doneAt 32512 (-15288) :=
  link 32512 (-15288) 128 (-14904) (by decide) d32640_m14904

set_option maxRecDepth 4096 in
private lemma d32384_p24903 : doneAt 32384 (24903) :=
  link 32384 (24903) 128 (24775) (by decide) d32512_p24775

set_option maxRecDepth 4096 in
private lemma d32384_m15672 : doneAt 32384 (-15672) :=
  link 32384 (-15672) 128 (-15288) (by decide) d32512_m15288

set_option maxRecDepth 4096 in
private lemma d32256_p25031 : doneAt 32256 (25031) :=
  link 32256 (25031) 128 (24903) (by decide) d32384_p24903

set_option maxRecDepth 4096 in
private lemma d32256_m16056 : doneAt 32256 (-16056) :=
  link 32256 (-16056) 128 (-15672) (by decide) d32384_m15672

set_option maxRecDepth 4096 in
private lemma d32128_p25159 : doneAt 32128 (25159) :=
  link 32128 (25159) 128 (25031) (by decide) d32256_p25031

set_option maxRecDepth 4096 in
private lemma d32128_p1551 : doneAt 32128 (1551) :=
  link 32128 (1551) 128 (-16056) (by decide) d32256_m16056

set_option maxRecDepth 4096 in
private lemma d32000_p25287 : doneAt 32000 (25287) :=
  link 32000 (25287) 128 (25159) (by decide) d32128_p25159

set_option maxRecDepth 4096 in
private lemma d32000_p3207 : doneAt 32000 (3207) :=
  link 32000 (3207) 128 (1551) (by decide) d32128_p1551

set_option maxRecDepth 4096 in
private lemma d31872_p25415 : doneAt 31872 (25415) :=
  link 31872 (25415) 128 (25287) (by decide) d32000_p25287

set_option maxRecDepth 4096 in
private lemma d31872_p513 : doneAt 31872 (513) :=
  link 31872 (513) 128 (3207) (by decide) d32000_p3207

set_option maxRecDepth 4096 in
private lemma d31744_p25543 : doneAt 31744 (25543) :=
  link 31744 (25543) 128 (25415) (by decide) d31872_p25415

set_option maxRecDepth 4096 in
private lemma d31744_p2846 : doneAt 31744 (2846) :=
  link 31744 (2846) 128 (513) (by decide) d31872_p513

set_option maxRecDepth 4096 in
private lemma d31616_p25671 : doneAt 31616 (25671) :=
  link 31616 (25671) 128 (25543) (by decide) d31744_p25543

set_option maxRecDepth 4096 in
private lemma d31616_p883 : doneAt 31616 (883) :=
  link 31616 (883) 128 (2846) (by decide) d31744_p2846

set_option maxRecDepth 4096 in
private lemma d31488_p25799 : doneAt 31488 (25799) :=
  link 31488 (25799) 128 (25671) (by decide) d31616_p25671

set_option maxRecDepth 4096 in
private lemma d31488_m1014 : doneAt 31488 (-1014) :=
  link 31488 (-1014) 128 (883) (by decide) d31616_p883

set_option maxRecDepth 4096 in
private lemma d31360_p25927 : doneAt 31360 (25927) :=
  link 31360 (25927) 128 (25799) (by decide) d31488_p25799

set_option maxRecDepth 4096 in
private lemma d31360_m3052 : doneAt 31360 (-3052) :=
  link 31360 (-3052) 128 (-1014) (by decide) d31488_m1014

set_option maxRecDepth 4096 in
private lemma d31232_p26055 : doneAt 31232 (26055) :=
  link 31232 (26055) 128 (25927) (by decide) d31360_p25927

set_option maxRecDepth 4096 in
private lemma d31232_m4214 : doneAt 31232 (-4214) :=
  link 31232 (-4214) 128 (-3052) (by decide) d31360_m3052

set_option maxRecDepth 4096 in
private lemma d31104_p26183 : doneAt 31104 (26183) :=
  link 31104 (26183) 128 (26055) (by decide) d31232_p26055

set_option maxRecDepth 4096 in
private lemma d31104_m5140 : doneAt 31104 (-5140) :=
  link 31104 (-5140) 128 (-4214) (by decide) d31232_m4214

set_option maxRecDepth 4096 in
private lemma d30976_p26311 : doneAt 30976 (26311) :=
  link 30976 (26311) 128 (26183) (by decide) d31104_p26183

set_option maxRecDepth 4096 in
private lemma d30976_m5914 : doneAt 30976 (-5914) :=
  link 30976 (-5914) 128 (-5140) (by decide) d31104_m5140

set_option maxRecDepth 4096 in
private lemma d30848_p26439 : doneAt 30848 (26439) :=
  link 30848 (26439) 128 (26311) (by decide) d30976_p26311

set_option maxRecDepth 4096 in
private lemma d30848_m6599 : doneAt 30848 (-6599) :=
  link 30848 (-6599) 128 (-5914) (by decide) d30976_m5914

set_option maxRecDepth 4096 in
private lemma d30720_p26567 : doneAt 30720 (26567) :=
  link 30720 (26567) 128 (26439) (by decide) d30848_p26439

set_option maxRecDepth 4096 in
private lemma d30720_m7239 : doneAt 30720 (-7239) :=
  link 30720 (-7239) 128 (-6599) (by decide) d30848_m6599

set_option maxRecDepth 4096 in
private lemma d30592_p26695 : doneAt 30592 (26695) :=
  link 30592 (26695) 128 (26567) (by decide) d30720_p26567

set_option maxRecDepth 4096 in
private lemma d30592_m7835 : doneAt 30592 (-7835) :=
  link 30592 (-7835) 128 (-7239) (by decide) d30720_m7239

set_option maxRecDepth 4096 in
private lemma d30464_p26823 : doneAt 30464 (26823) :=
  link 30464 (26823) 128 (26695) (by decide) d30592_p26695

set_option maxRecDepth 4096 in
private lemma d30464_m8347 : doneAt 30464 (-8347) :=
  link 30464 (-8347) 128 (-7835) (by decide) d30592_m7835

set_option maxRecDepth 4096 in
private lemma d30336_p26951 : doneAt 30336 (26951) :=
  link 30336 (26951) 128 (26823) (by decide) d30464_p26823

set_option maxRecDepth 4096 in
private lemma d30336_m8859 : doneAt 30336 (-8859) :=
  link 30336 (-8859) 128 (-8347) (by decide) d30464_m8347

set_option maxRecDepth 4096 in
private lemma d30208_p27079 : doneAt 30208 (27079) :=
  link 30208 (27079) 128 (26951) (by decide) d30336_p26951

set_option maxRecDepth 4096 in
private lemma d30208_m9371 : doneAt 30208 (-9371) :=
  link 30208 (-9371) 128 (-8859) (by decide) d30336_m8859

set_option maxRecDepth 4096 in
private lemma d30080_p27207 : doneAt 30080 (27207) :=
  link 30080 (27207) 128 (27079) (by decide) d30208_p27079

set_option maxRecDepth 4096 in
private lemma d30080_m9883 : doneAt 30080 (-9883) :=
  link 30080 (-9883) 128 (-9371) (by decide) d30208_m9371

set_option maxRecDepth 4096 in
private lemma d29952_p27335 : doneAt 29952 (27335) :=
  link 29952 (27335) 128 (27207) (by decide) d30080_p27207

set_option maxRecDepth 4096 in
private lemma d29952_m10300 : doneAt 29952 (-10300) :=
  link 29952 (-10300) 128 (-9883) (by decide) d30080_m9883

set_option maxRecDepth 4096 in
private lemma d29824_p27463 : doneAt 29824 (27463) :=
  link 29824 (27463) 128 (27335) (by decide) d29952_p27335

set_option maxRecDepth 4096 in
private lemma d29824_m10684 : doneAt 29824 (-10684) :=
  link 29824 (-10684) 128 (-10300) (by decide) d29952_m10300

set_option maxRecDepth 4096 in
private lemma d29696_p27591 : doneAt 29696 (27591) :=
  link 29696 (27591) 128 (27463) (by decide) d29824_p27463

set_option maxRecDepth 4096 in
private lemma d29696_m11068 : doneAt 29696 (-11068) :=
  link 29696 (-11068) 128 (-10684) (by decide) d29824_m10684

set_option maxRecDepth 4096 in
private lemma d29568_p27719 : doneAt 29568 (27719) :=
  link 29568 (27719) 128 (27591) (by decide) d29696_p27591

set_option maxRecDepth 4096 in
private lemma d29568_m11452 : doneAt 29568 (-11452) :=
  link 29568 (-11452) 128 (-11068) (by decide) d29696_m11068

set_option maxRecDepth 4096 in
private lemma d29440_p27847 : doneAt 29440 (27847) :=
  link 29440 (27847) 128 (27719) (by decide) d29568_p27719

set_option maxRecDepth 4096 in
private lemma d29440_m11836 : doneAt 29440 (-11836) :=
  link 29440 (-11836) 128 (-11452) (by decide) d29568_m11452

set_option maxRecDepth 4096 in
private lemma d29312_p27975 : doneAt 29312 (27975) :=
  link 29312 (27975) 128 (27847) (by decide) d29440_p27847

set_option maxRecDepth 4096 in
private lemma d29312_m12220 : doneAt 29312 (-12220) :=
  link 29312 (-12220) 128 (-11836) (by decide) d29440_m11836

set_option maxRecDepth 4096 in
private lemma d29184_p28103 : doneAt 29184 (28103) :=
  link 29184 (28103) 128 (27975) (by decide) d29312_p27975

set_option maxRecDepth 4096 in
private lemma d29184_m12604 : doneAt 29184 (-12604) :=
  link 29184 (-12604) 128 (-12220) (by decide) d29312_m12220

set_option maxRecDepth 4096 in
private lemma d29056_p28231 : doneAt 29056 (28231) :=
  link 29056 (28231) 128 (28103) (by decide) d29184_p28103

set_option maxRecDepth 4096 in
private lemma d29056_m12988 : doneAt 29056 (-12988) :=
  link 29056 (-12988) 128 (-12604) (by decide) d29184_m12604

set_option maxRecDepth 4096 in
private lemma d28928_p28359 : doneAt 28928 (28359) :=
  link 28928 (28359) 128 (28231) (by decide) d29056_p28231

set_option maxRecDepth 4096 in
private lemma d28928_m13372 : doneAt 28928 (-13372) :=
  link 28928 (-13372) 128 (-12988) (by decide) d29056_m12988

set_option maxRecDepth 4096 in
private lemma d28800_p28487 : doneAt 28800 (28487) :=
  link 28800 (28487) 128 (28359) (by decide) d28928_p28359

set_option maxRecDepth 4096 in
private lemma d28800_m13756 : doneAt 28800 (-13756) :=
  link 28800 (-13756) 128 (-13372) (by decide) d28928_m13372

set_option maxRecDepth 4096 in
private lemma d28672_p28615 : doneAt 28672 (28615) :=
  link 28672 (28615) 128 (28487) (by decide) d28800_p28487

set_option maxRecDepth 4096 in
private lemma d28672_m14140 : doneAt 28672 (-14140) :=
  link 28672 (-14140) 128 (-13756) (by decide) d28800_m13756

set_option maxRecDepth 4096 in
private lemma d28544_p432 : doneAt 28544 (432) :=
  link 28544 (432) 128 (28615) (by decide) d28672_p28615

set_option maxRecDepth 4096 in
private lemma d28544_m14452 : doneAt 28544 (-14452) :=
  link 28544 (-14452) 128 (-14140) (by decide) d28672_m14140

set_option maxRecDepth 4096 in
private lemma d28416_m2652 : doneAt 28416 (-2652) :=
  link 28416 (-2652) 128 (432) (by decide) d28544_p432

set_option maxRecDepth 4096 in
private lemma d28416_m14708 : doneAt 28416 (-14708) :=
  link 28416 (-14708) 128 (-14452) (by decide) d28544_m14452

set_option maxRecDepth 4096 in
private lemma d28288_m3832 : doneAt 28288 (-3832) :=
  link 28288 (-3832) 128 (-2652) (by decide) d28416_m2652

set_option maxRecDepth 4096 in
private lemma d28288_m14964 : doneAt 28288 (-14964) :=
  link 28288 (-14964) 128 (-14708) (by decide) d28416_m14708

set_option maxRecDepth 4096 in
private lemma d28160_m4744 : doneAt 28160 (-4744) :=
  link 28160 (-4744) 128 (-3832) (by decide) d28288_m3832

set_option maxRecDepth 4096 in
private lemma d28160_m15220 : doneAt 28160 (-15220) :=
  link 28160 (-15220) 128 (-14964) (by decide) d28288_m14964

set_option maxRecDepth 4096 in
private lemma d28032_m5512 : doneAt 28032 (-5512) :=
  link 28032 (-5512) 128 (-4744) (by decide) d28160_m4744

set_option maxRecDepth 4096 in
private lemma d28032_m15476 : doneAt 28032 (-15476) :=
  link 28032 (-15476) 128 (-15220) (by decide) d28160_m15220

set_option maxRecDepth 4096 in
private lemma d27904_m6167 : doneAt 27904 (-6167) :=
  link 27904 (-6167) 128 (-5512) (by decide) d28032_m5512

set_option maxRecDepth 4096 in
private lemma d27904_m15732 : doneAt 27904 (-15732) :=
  link 27904 (-15732) 128 (-15476) (by decide) d28032_m15476

set_option maxRecDepth 4096 in
private lemma d27776_m6807 : doneAt 27776 (-6807) :=
  link 27776 (-6807) 128 (-6167) (by decide) d27904_m6167

set_option maxRecDepth 4096 in
private lemma d27776_m15988 : doneAt 27776 (-15988) :=
  link 27776 (-15988) 128 (-15732) (by decide) d27904_m15732

set_option maxRecDepth 4096 in
private lemma d27648_m7345 : doneAt 27648 (-7345) :=
  link 27648 (-7345) 128 (-6807) (by decide) d27776_m6807

set_option maxRecDepth 4096 in
private lemma d27648_m16244 : doneAt 27648 (-16244) :=
  link 27648 (-16244) 128 (-15988) (by decide) d27776_m15988

set_option maxRecDepth 4096 in
private lemma d27520_m7857 : doneAt 27520 (-7857) :=
  link 27520 (-7857) 128 (-7345) (by decide) d27648_m7345

set_option maxRecDepth 4096 in
private lemma d27520_m16500 : doneAt 27520 (-16500) :=
  link 27520 (-16500) 128 (-16244) (by decide) d27648_m16244

set_option maxRecDepth 4096 in
private lemma d27392_m8369 : doneAt 27392 (-8369) :=
  link 27392 (-8369) 128 (-7857) (by decide) d27520_m7857

set_option maxRecDepth 4096 in
private lemma d27392_m16756 : doneAt 27392 (-16756) :=
  link 27392 (-16756) 128 (-16500) (by decide) d27520_m16500

set_option maxRecDepth 4096 in
private lemma d27264_m8881 : doneAt 27264 (-8881) :=
  link 27264 (-8881) 128 (-8369) (by decide) d27392_m8369

set_option maxRecDepth 4096 in
private lemma d27264_m17012 : doneAt 27264 (-17012) :=
  link 27264 (-17012) 128 (-16756) (by decide) d27392_m16756

set_option maxRecDepth 4096 in
private lemma d27136_p2037 : doneAt 27136 (2037) :=
  link 27136 (2037) 128 (-8881) (by decide) d27264_m8881

set_option maxRecDepth 4096 in
private lemma d27136_m17268 : doneAt 27136 (-17268) :=
  link 27136 (-17268) 128 (-17012) (by decide) d27264_m17012

set_option maxRecDepth 4096 in
private lemma d27008_p3273 : doneAt 27008 (3273) :=
  link 27008 (3273) 128 (2037) (by decide) d27136_p2037

set_option maxRecDepth 4096 in
private lemma d27008_m17524 : doneAt 27008 (-17524) :=
  link 27008 (-17524) 128 (-17268) (by decide) d27136_m17268

set_option maxRecDepth 4096 in
private lemma d26880_p4133 : doneAt 26880 (4133) :=
  link 26880 (4133) 128 (3273) (by decide) d27008_p3273

set_option maxRecDepth 4096 in
private lemma d26880_m17780 : doneAt 26880 (-17780) :=
  link 26880 (-17780) 128 (-17524) (by decide) d27008_m17524

set_option maxRecDepth 4096 in
private lemma d26752_p4829 : doneAt 26752 (4829) :=
  link 26752 (4829) 128 (4133) (by decide) d26880_p4133

set_option maxRecDepth 4096 in
private lemma d26752_m18036 : doneAt 26752 (-18036) :=
  link 26752 (-18036) 128 (-17780) (by decide) d26880_m17780

set_option maxRecDepth 4096 in
private lemma d26624_p5441 : doneAt 26624 (5441) :=
  link 26624 (5441) 128 (4829) (by decide) d26752_p4829

set_option maxRecDepth 4096 in
private lemma d26624_m18292 : doneAt 26624 (-18292) :=
  link 26624 (-18292) 128 (-18036) (by decide) d26752_m18036

set_option maxRecDepth 4096 in
private lemma d26496_p5953 : doneAt 26496 (5953) :=
  link 26496 (5953) 128 (5441) (by decide) d26624_p5441

set_option maxRecDepth 4096 in
private lemma d26496_m18548 : doneAt 26496 (-18548) :=
  link 26496 (-18548) 128 (-18292) (by decide) d26624_m18292

set_option maxRecDepth 4096 in
private lemma d26368_p6465 : doneAt 26368 (6465) :=
  link 26368 (6465) 128 (5953) (by decide) d26496_p5953

set_option maxRecDepth 4096 in
private lemma d26368_m18804 : doneAt 26368 (-18804) :=
  link 26368 (-18804) 128 (-18548) (by decide) d26496_m18548

set_option maxRecDepth 4096 in
private lemma d26240_m374 : doneAt 26240 (-374) :=
  link 26240 (-374) 128 (6465) (by decide) d26368_p6465

set_option maxRecDepth 4096 in
private lemma d26240_m19060 : doneAt 26240 (-19060) :=
  link 26240 (-19060) 128 (-18804) (by decide) d26368_m18804

set_option maxRecDepth 4096 in
private lemma d26112_m2555 : doneAt 26112 (-2555) :=
  link 26112 (-2555) 128 (-374) (by decide) d26240_m374

set_option maxRecDepth 4096 in
private lemma d26112_m19316 : doneAt 26112 (-19316) :=
  link 26112 (-19316) 128 (-19060) (by decide) d26240_m19060

set_option maxRecDepth 4096 in
private lemma d25984_m3690 : doneAt 25984 (-3690) :=
  link 25984 (-3690) 128 (-2555) (by decide) d26112_m2555

set_option maxRecDepth 4096 in
private lemma d25984_m19572 : doneAt 25984 (-19572) :=
  link 25984 (-19572) 128 (-19316) (by decide) d26112_m19316

set_option maxRecDepth 4096 in
private lemma d25856_m4549 : doneAt 25856 (-4549) :=
  link 25856 (-4549) 128 (-3690) (by decide) d25984_m3690

set_option maxRecDepth 4096 in
private lemma d25856_m19828 : doneAt 25856 (-19828) :=
  link 25856 (-19828) 128 (-19572) (by decide) d25984_m19572

set_option maxRecDepth 4096 in
private lemma d25728_m5289 : doneAt 25728 (-5289) :=
  link 25728 (-5289) 128 (-4549) (by decide) d25856_m4549

set_option maxRecDepth 4096 in
private lemma d25728_m20084 : doneAt 25728 (-20084) :=
  link 25728 (-20084) 128 (-19828) (by decide) d25856_m19828

set_option maxRecDepth 4096 in
private lemma d25600_m5929 : doneAt 25600 (-5929) :=
  link 25600 (-5929) 128 (-5289) (by decide) d25728_m5289

set_option maxRecDepth 4096 in
private lemma d25600_m20340 : doneAt 25600 (-20340) :=
  link 25600 (-20340) 128 (-20084) (by decide) d25728_m20084

set_option maxRecDepth 4096 in
private lemma d25472_m6530 : doneAt 25472 (-6530) :=
  link 25472 (-6530) 128 (-5929) (by decide) d25600_m5929

set_option maxRecDepth 4096 in
private lemma d25472_m20596 : doneAt 25472 (-20596) :=
  link 25472 (-20596) 128 (-20340) (by decide) d25600_m20340

set_option maxRecDepth 4096 in
private lemma d25344_m7042 : doneAt 25344 (-7042) :=
  link 25344 (-7042) 128 (-6530) (by decide) d25472_m6530

set_option maxRecDepth 4096 in
private lemma d25344_m20852 : doneAt 25344 (-20852) :=
  link 25344 (-20852) 128 (-20596) (by decide) d25472_m20596

set_option maxRecDepth 4096 in
private lemma d25216_m7554 : doneAt 25216 (-7554) :=
  link 25216 (-7554) 128 (-7042) (by decide) d25344_m7042

set_option maxRecDepth 4096 in
private lemma d25216_m21108 : doneAt 25216 (-21108) :=
  link 25216 (-21108) 128 (-20852) (by decide) d25344_m20852

set_option maxRecDepth 4096 in
private lemma d25088_m8066 : doneAt 25088 (-8066) :=
  link 25088 (-8066) 128 (-7554) (by decide) d25216_m7554

set_option maxRecDepth 4096 in
private lemma d25088_m21364 : doneAt 25088 (-21364) :=
  link 25088 (-21364) 128 (-21108) (by decide) d25216_m21108

set_option maxRecDepth 4096 in
private lemma d24960_m8518 : doneAt 24960 (-8518) :=
  link 24960 (-8518) 128 (-8066) (by decide) d25088_m8066

set_option maxRecDepth 4096 in
private lemma d24960_m21620 : doneAt 24960 (-21620) :=
  link 24960 (-21620) 128 (-21364) (by decide) d25088_m21364

set_option maxRecDepth 4096 in
private lemma d24832_m8902 : doneAt 24832 (-8902) :=
  link 24832 (-8902) 128 (-8518) (by decide) d24960_m8518

set_option maxRecDepth 4096 in
private lemma d24832_m21876 : doneAt 24832 (-21876) :=
  link 24832 (-21876) 128 (-21620) (by decide) d24960_m21620

set_option maxRecDepth 4096 in
private lemma d24704_m9286 : doneAt 24704 (-9286) :=
  link 24704 (-9286) 128 (-8902) (by decide) d24832_m8902

set_option maxRecDepth 4096 in
private lemma d24704_m22132 : doneAt 24704 (-22132) :=
  link 24704 (-22132) 128 (-21876) (by decide) d24832_m21876

set_option maxRecDepth 4096 in
private lemma d24576_m9670 : doneAt 24576 (-9670) :=
  link 24576 (-9670) 128 (-9286) (by decide) d24704_m9286

set_option maxRecDepth 4096 in
private lemma d24576_m22388 : doneAt 24576 (-22388) :=
  link 24576 (-22388) 128 (-22132) (by decide) d24704_m22132

set_option maxRecDepth 4096 in
private lemma d24448_m10054 : doneAt 24448 (-10054) :=
  link 24448 (-10054) 128 (-9670) (by decide) d24576_m9670

set_option maxRecDepth 4096 in
private lemma d24448_m22644 : doneAt 24448 (-22644) :=
  link 24448 (-22644) 128 (-22388) (by decide) d24576_m22388

set_option maxRecDepth 4096 in
private lemma d24320_m10438 : doneAt 24320 (-10438) :=
  link 24320 (-10438) 128 (-10054) (by decide) d24448_m10054

set_option maxRecDepth 4096 in
private lemma d24320_m22900 : doneAt 24320 (-22900) :=
  link 24320 (-22900) 128 (-22644) (by decide) d24448_m22644

set_option maxRecDepth 4096 in
private lemma d24192_m10822 : doneAt 24192 (-10822) :=
  link 24192 (-10822) 128 (-10438) (by decide) d24320_m10438

set_option maxRecDepth 4096 in
private lemma d24192_m23156 : doneAt 24192 (-23156) :=
  link 24192 (-23156) 128 (-22900) (by decide) d24320_m22900

set_option maxRecDepth 4096 in
private lemma d24064_m11206 : doneAt 24064 (-11206) :=
  link 24064 (-11206) 128 (-10822) (by decide) d24192_m10822

set_option maxRecDepth 4096 in
private lemma d24064_m23412 : doneAt 24064 (-23412) :=
  link 24064 (-23412) 128 (-23156) (by decide) d24192_m23156

set_option maxRecDepth 4096 in
private lemma d23936_m11590 : doneAt 23936 (-11590) :=
  link 23936 (-11590) 128 (-11206) (by decide) d24064_m11206

set_option maxRecDepth 4096 in
private lemma d23936_m23668 : doneAt 23936 (-23668) :=
  link 23936 (-23668) 128 (-23412) (by decide) d24064_m23412

set_option maxRecDepth 4096 in
private lemma d23808_m1331 : doneAt 23808 (-1331) :=
  link 23808 (-1331) 128 (-23668) (by decide) d23936_m23668

set_option maxRecDepth 4096 in
private lemma d23808_m11954 : doneAt 23808 (-11954) :=
  link 23808 (-11954) 128 (-11590) (by decide) d23936_m11590

set_option maxRecDepth 4096 in
private lemma d23680_m2847 : doneAt 23680 (-2847) :=
  link 23680 (-2847) 128 (-1331) (by decide) d23808_m1331

set_option maxRecDepth 4096 in
private lemma d23680_m12210 : doneAt 23680 (-12210) :=
  link 23680 (-12210) 128 (-11954) (by decide) d23808_m11954

set_option maxRecDepth 4096 in
private lemma d23552_m3819 : doneAt 23552 (-3819) :=
  link 23552 (-3819) 128 (-2847) (by decide) d23680_m2847

set_option maxRecDepth 4096 in
private lemma d23552_m12466 : doneAt 23552 (-12466) :=
  link 23552 (-12466) 128 (-12210) (by decide) d23680_m12210

set_option maxRecDepth 4096 in
private lemma d23424_m4601 : doneAt 23424 (-4601) :=
  link 23424 (-4601) 128 (-3819) (by decide) d23552_m3819

set_option maxRecDepth 4096 in
private lemma d23424_m12722 : doneAt 23424 (-12722) :=
  link 23424 (-12722) 128 (-12466) (by decide) d23552_m12466

set_option maxRecDepth 4096 in
private lemma d23296_m5254 : doneAt 23296 (-5254) :=
  link 23296 (-5254) 128 (-4601) (by decide) d23424_m4601

set_option maxRecDepth 4096 in
private lemma d23296_m12978 : doneAt 23296 (-12978) :=
  link 23296 (-12978) 128 (-12722) (by decide) d23424_m12722

set_option maxRecDepth 4096 in
private lemma d23168_m5874 : doneAt 23168 (-5874) :=
  link 23168 (-5874) 128 (-5254) (by decide) d23296_m5254

set_option maxRecDepth 4096 in
private lemma d23168_m13234 : doneAt 23168 (-13234) :=
  link 23168 (-13234) 128 (-12978) (by decide) d23296_m12978

set_option maxRecDepth 4096 in
private lemma d23040_m6386 : doneAt 23040 (-6386) :=
  link 23040 (-6386) 128 (-5874) (by decide) d23168_m5874

set_option maxRecDepth 4096 in
private lemma d23040_m13490 : doneAt 23040 (-13490) :=
  link 23040 (-13490) 128 (-13234) (by decide) d23168_m13234

set_option maxRecDepth 4096 in
private lemma d22912_m6898 : doneAt 22912 (-6898) :=
  link 22912 (-6898) 128 (-6386) (by decide) d23040_m6386

set_option maxRecDepth 4096 in
private lemma d22912_m13746 : doneAt 22912 (-13746) :=
  link 22912 (-13746) 128 (-13490) (by decide) d23040_m13490

set_option maxRecDepth 4096 in
private lemma d22784_m7410 : doneAt 22784 (-7410) :=
  link 22784 (-7410) 128 (-6898) (by decide) d22912_m6898

set_option maxRecDepth 4096 in
private lemma d22784_m14002 : doneAt 22784 (-14002) :=
  link 22784 (-14002) 128 (-13746) (by decide) d22912_m13746

set_option maxRecDepth 4096 in
private lemma d22656_m7836 : doneAt 22656 (-7836) :=
  link 22656 (-7836) 128 (-7410) (by decide) d22784_m7410

set_option maxRecDepth 4096 in
private lemma d22656_m14258 : doneAt 22656 (-14258) :=
  link 22656 (-14258) 128 (-14002) (by decide) d22784_m14002

set_option maxRecDepth 4096 in
private lemma d22528_m8220 : doneAt 22528 (-8220) :=
  link 22528 (-8220) 128 (-7836) (by decide) d22656_m7836

set_option maxRecDepth 4096 in
private lemma d22528_m14514 : doneAt 22528 (-14514) :=
  link 22528 (-14514) 128 (-14258) (by decide) d22656_m14258

set_option maxRecDepth 4096 in
private lemma d22400_m8604 : doneAt 22400 (-8604) :=
  link 22400 (-8604) 128 (-8220) (by decide) d22528_m8220

set_option maxRecDepth 4096 in
private lemma d22400_m14770 : doneAt 22400 (-14770) :=
  link 22400 (-14770) 128 (-14514) (by decide) d22528_m14514

set_option maxRecDepth 4096 in
private lemma d22272_m8988 : doneAt 22272 (-8988) :=
  link 22272 (-8988) 128 (-8604) (by decide) d22400_m8604

set_option maxRecDepth 4096 in
private lemma d22272_m15026 : doneAt 22272 (-15026) :=
  link 22272 (-15026) 128 (-14770) (by decide) d22400_m14770

set_option maxRecDepth 4096 in
private lemma d22144_m9372 : doneAt 22144 (-9372) :=
  link 22144 (-9372) 128 (-8988) (by decide) d22272_m8988

set_option maxRecDepth 4096 in
private lemma d22144_m15282 : doneAt 22144 (-15282) :=
  link 22144 (-15282) 128 (-15026) (by decide) d22272_m15026

set_option maxRecDepth 4096 in
private lemma d22016_m9756 : doneAt 22016 (-9756) :=
  link 22016 (-9756) 128 (-9372) (by decide) d22144_m9372

set_option maxRecDepth 4096 in
private lemma d22016_m15538 : doneAt 22016 (-15538) :=
  link 22016 (-15538) 128 (-15282) (by decide) d22144_m15282

set_option maxRecDepth 4096 in
private lemma d21888_m10140 : doneAt 21888 (-10140) :=
  link 21888 (-10140) 128 (-9756) (by decide) d22016_m9756

set_option maxRecDepth 4096 in
private lemma d21888_m15794 : doneAt 21888 (-15794) :=
  link 21888 (-15794) 128 (-15538) (by decide) d22016_m15538

set_option maxRecDepth 4096 in
private lemma d21760_m10524 : doneAt 21760 (-10524) :=
  link 21760 (-10524) 128 (-10140) (by decide) d21888_m10140

set_option maxRecDepth 4096 in
private lemma d21760_m16050 : doneAt 21760 (-16050) :=
  link 21760 (-16050) 128 (-15794) (by decide) d21888_m15794

set_option maxRecDepth 4096 in
private lemma d21632_m247 : doneAt 21632 (-247) :=
  link 21632 (-247) 128 (-10524) (by decide) d21760_m10524

set_option maxRecDepth 4096 in
private lemma d21632_m16306 : doneAt 21632 (-16306) :=
  link 21632 (-16306) 128 (-16050) (by decide) d21760_m16050

set_option maxRecDepth 4096 in
private lemma d21504_p269 : doneAt 21504 (269) :=
  link 21504 (269) 128 (-247) (by decide) d21632_m247

set_option maxRecDepth 4096 in
private lemma d21504_m16562 : doneAt 21504 (-16562) :=
  link 21504 (-16562) 128 (-16306) (by decide) d21632_m16306

set_option maxRecDepth 4096 in
private lemma d21376_p2305 : doneAt 21376 (2305) :=
  link 21376 (2305) 128 (269) (by decide) d21504_p269

set_option maxRecDepth 4096 in
private lemma d21376_m16818 : doneAt 21376 (-16818) :=
  link 21376 (-16818) 128 (-16562) (by decide) d21504_m16562

set_option maxRecDepth 4096 in
private lemma d21248_p3221 : doneAt 21248 (3221) :=
  link 21248 (3221) 128 (2305) (by decide) d21376_p2305

set_option maxRecDepth 4096 in
private lemma d21248_m17074 : doneAt 21248 (-17074) :=
  link 21248 (-17074) 128 (-16818) (by decide) d21376_m16818

set_option maxRecDepth 4096 in
private lemma d21120_p1570 : doneAt 21120 (1570) :=
  link 21120 (1570) 128 (3221) (by decide) d21248_p3221

set_option maxRecDepth 4096 in
private lemma d21120_m17330 : doneAt 21120 (-17330) :=
  link 21120 (-17330) 128 (-17074) (by decide) d21248_m17074

set_option maxRecDepth 4096 in
private lemma d20992_m1777 : doneAt 20992 (-1777) :=
  link 20992 (-1777) 128 (1570) (by decide) d21120_p1570

set_option maxRecDepth 4096 in
private lemma d20992_m17586 : doneAt 20992 (-17586) :=
  link 20992 (-17586) 128 (-17330) (by decide) d21120_m17330

set_option maxRecDepth 4096 in
private lemma d20864_m2973 : doneAt 20864 (-2973) :=
  link 20864 (-2973) 128 (-1777) (by decide) d20992_m1777

set_option maxRecDepth 4096 in
private lemma d20864_m17842 : doneAt 20864 (-17842) :=
  link 20864 (-17842) 128 (-17586) (by decide) d20992_m17586

set_option maxRecDepth 4096 in
private lemma d20736_m1902 : doneAt 20736 (-1902) :=
  link 20736 (-1902) 128 (-2973) (by decide) d20864_m2973

set_option maxRecDepth 4096 in
private lemma d20736_m18098 : doneAt 20736 (-18098) :=
  link 20736 (-18098) 128 (-17842) (by decide) d20864_m17842

set_option maxRecDepth 4096 in
private lemma d20608_m3035 : doneAt 20608 (-3035) :=
  link 20608 (-3035) 128 (-1902) (by decide) d20736_m1902

set_option maxRecDepth 4096 in
private lemma d20608_m18354 : doneAt 20608 (-18354) :=
  link 20608 (-18354) 128 (-18098) (by decide) d20736_m18098

set_option maxRecDepth 4096 in
private lemma d20480_m3858 : doneAt 20480 (-3858) :=
  link 20480 (-3858) 128 (-3035) (by decide) d20608_m3035

set_option maxRecDepth 4096 in
private lemma d20480_m18610 : doneAt 20480 (-18610) :=
  link 20480 (-18610) 128 (-18354) (by decide) d20608_m18354

set_option maxRecDepth 4096 in
private lemma d20352_m4536 : doneAt 20352 (-4536) :=
  link 20352 (-4536) 128 (-3858) (by decide) d20480_m3858

set_option maxRecDepth 4096 in
private lemma d20352_m18866 : doneAt 20352 (-18866) :=
  link 20352 (-18866) 128 (-18610) (by decide) d20480_m18610

set_option maxRecDepth 4096 in
private lemma d20224_m5153 : doneAt 20224 (-5153) :=
  link 20224 (-5153) 128 (-4536) (by decide) d20352_m4536

set_option maxRecDepth 4096 in
private lemma d20224_m19122 : doneAt 20224 (-19122) :=
  link 20224 (-19122) 128 (-18866) (by decide) d20352_m18866

set_option maxRecDepth 4096 in
private lemma d20096_m5665 : doneAt 20096 (-5665) :=
  link 20096 (-5665) 128 (-5153) (by decide) d20224_m5153

set_option maxRecDepth 4096 in
private lemma d20096_m19378 : doneAt 20096 (-19378) :=
  link 20096 (-19378) 128 (-19122) (by decide) d20224_m19122

set_option maxRecDepth 4096 in
private lemma d19968_m6177 : doneAt 19968 (-6177) :=
  link 19968 (-6177) 128 (-5665) (by decide) d20096_m5665

set_option maxRecDepth 4096 in
private lemma d19968_m19634 : doneAt 19968 (-19634) :=
  link 19968 (-19634) 128 (-19378) (by decide) d20096_m19378

set_option maxRecDepth 4096 in
private lemma d19840_p180 : doneAt 19840 (180) :=
  link 19840 (180) 128 (-19634) (by decide) d19968_m19634

set_option maxRecDepth 4096 in
private lemma d19840_m6671 : doneAt 19840 (-6671) :=
  link 19840 (-6671) 128 (-6177) (by decide) d19968_m6177

set_option maxRecDepth 4096 in
private lemma d19712_m1107 : doneAt 19712 (-1107) :=
  link 19712 (-1107) 128 (180) (by decide) d19840_p180

set_option maxRecDepth 4096 in
private lemma d19712_m7055 : doneAt 19712 (-7055) :=
  link 19712 (-7055) 128 (-6671) (by decide) d19840_m6671

set_option maxRecDepth 4096 in
private lemma d19584_p732 : doneAt 19584 (732) :=
  link 19584 (732) 128 (-1107) (by decide) d19712_m1107

set_option maxRecDepth 4096 in
private lemma d19584_m7439 : doneAt 19584 (-7439) :=
  link 19584 (-7439) 128 (-7055) (by decide) d19712_m7055

set_option maxRecDepth 4096 in
private lemma d19456_p1010 : doneAt 19456 (1010) :=
  link 19456 (1010) 128 (732) (by decide) d19584_p732

set_option maxRecDepth 4096 in
private lemma d19456_m7823 : doneAt 19456 (-7823) :=
  link 19456 (-7823) 128 (-7439) (by decide) d19584_m7439

set_option maxRecDepth 4096 in
private lemma d19328_p2397 : doneAt 19328 (2397) :=
  link 19328 (2397) 128 (1010) (by decide) d19456_p1010

set_option maxRecDepth 4096 in
private lemma d19328_m8207 : doneAt 19328 (-8207) :=
  link 19328 (-8207) 128 (-7823) (by decide) d19456_m7823

set_option maxRecDepth 4096 in
private lemma d19200_p3214 : doneAt 19200 (3214) :=
  link 19200 (3214) 128 (2397) (by decide) d19328_p2397

set_option maxRecDepth 4096 in
private lemma d19200_m8591 : doneAt 19200 (-8591) :=
  link 19200 (-8591) 128 (-8207) (by decide) d19328_m8207

set_option maxRecDepth 4096 in
private lemma d19072_p3846 : doneAt 19072 (3846) :=
  link 19072 (3846) 128 (3214) (by decide) d19200_p3214

set_option maxRecDepth 4096 in
private lemma d19072_m8975 : doneAt 19072 (-8975) :=
  link 19072 (-8975) 128 (-8591) (by decide) d19200_m8591

set_option maxRecDepth 4096 in
private lemma d18944_p4358 : doneAt 18944 (4358) :=
  link 18944 (4358) 128 (3846) (by decide) d19072_p3846

set_option maxRecDepth 4096 in
private lemma d18944_m9359 : doneAt 18944 (-9359) :=
  link 18944 (-9359) 128 (-8975) (by decide) d19072_m8975

set_option maxRecDepth 4096 in
private lemma d18816_p597 : doneAt 18816 (597) :=
  link 18816 (597) 128 (4358) (by decide) d18944_p4358

set_option maxRecDepth 4096 in
private lemma d18816_m9647 : doneAt 18816 (-9647) :=
  link 18816 (-9647) 128 (-9359) (by decide) d18944_m9359

set_option maxRecDepth 4096 in
private lemma d18688_p2219 : doneAt 18688 (2219) :=
  link 18688 (2219) 128 (597) (by decide) d18816_p597

set_option maxRecDepth 4096 in
private lemma d18688_m9903 : doneAt 18688 (-9903) :=
  link 18688 (-9903) 128 (-9647) (by decide) d18816_m9647

set_option maxRecDepth 4096 in
private lemma d18560_p3062 : doneAt 18560 (3062) :=
  link 18560 (3062) 128 (2219) (by decide) d18688_p2219

set_option maxRecDepth 4096 in
private lemma d18560_m10159 : doneAt 18560 (-10159) :=
  link 18560 (-10159) 128 (-9903) (by decide) d18688_m9903

set_option maxRecDepth 4096 in
private lemma d18432_p3703 : doneAt 18432 (3703) :=
  link 18432 (3703) 128 (3062) (by decide) d18560_p3062

set_option maxRecDepth 4096 in
private lemma d18432_m10415 : doneAt 18432 (-10415) :=
  link 18432 (-10415) 128 (-10159) (by decide) d18560_m10159

set_option maxRecDepth 4096 in
private lemma d18304_p4215 : doneAt 18304 (4215) :=
  link 18304 (4215) 128 (3703) (by decide) d18432_p3703

set_option maxRecDepth 4096 in
private lemma d18304_m10671 : doneAt 18304 (-10671) :=
  link 18304 (-10671) 128 (-10415) (by decide) d18432_m10415

set_option maxRecDepth 4096 in
private lemma d18176_m1125 : doneAt 18176 (-1125) :=
  link 18176 (-1125) 128 (4215) (by decide) d18304_p4215

set_option maxRecDepth 4096 in
private lemma d18176_m10927 : doneAt 18176 (-10927) :=
  link 18176 (-10927) 128 (-10671) (by decide) d18304_m10671

set_option maxRecDepth 4096 in
private lemma d18048_m2475 : doneAt 18048 (-2475) :=
  link 18048 (-2475) 128 (-1125) (by decide) d18176_m1125

set_option maxRecDepth 4096 in
private lemma d18048_m11183 : doneAt 18048 (-11183) :=
  link 18048 (-11183) 128 (-10927) (by decide) d18176_m10927

set_option maxRecDepth 4096 in
private lemma d17920_m3327 : doneAt 17920 (-3327) :=
  link 17920 (-3327) 128 (-2475) (by decide) d18048_m2475

set_option maxRecDepth 4096 in
private lemma d17920_m11439 : doneAt 17920 (-11439) :=
  link 17920 (-11439) 128 (-11183) (by decide) d18048_m11183

set_option maxRecDepth 4096 in
private lemma d17792_m4008 : doneAt 17792 (-4008) :=
  link 17792 (-4008) 128 (-3327) (by decide) d17920_m3327

set_option maxRecDepth 4096 in
private lemma d17792_m11695 : doneAt 17792 (-11695) :=
  link 17792 (-11695) 128 (-11439) (by decide) d17920_m11439

set_option maxRecDepth 4096 in
private lemma d17664_p1210 : doneAt 17664 (1210) :=
  link 17664 (1210) 128 (-4008) (by decide) d17792_m4008

set_option maxRecDepth 4096 in
private lemma d17664_m11951 : doneAt 17664 (-11951) :=
  link 17664 (-11951) 128 (-11695) (by decide) d17792_m11695

set_option maxRecDepth 4096 in
private lemma d17536_p2390 : doneAt 17536 (2390) :=
  link 17536 (2390) 128 (1210) (by decide) d17664_p1210

set_option maxRecDepth 4096 in
private lemma d17536_m12207 : doneAt 17536 (-12207) :=
  link 17536 (-12207) 128 (-11951) (by decide) d17664_m11951

set_option maxRecDepth 4096 in
private lemma d17408_p3129 : doneAt 17408 (3129) :=
  link 17408 (3129) 128 (2390) (by decide) d17536_p2390

set_option maxRecDepth 4096 in
private lemma d17408_m12463 : doneAt 17408 (-12463) :=
  link 17408 (-12463) 128 (-12207) (by decide) d17536_m12207

set_option maxRecDepth 4096 in
private lemma d17280_m191 : doneAt 17280 (-191) :=
  link 17280 (-191) 128 (3129) (by decide) d17408_p3129

set_option maxRecDepth 4096 in
private lemma d17280_m12719 : doneAt 17280 (-12719) :=
  link 17280 (-12719) 128 (-12463) (by decide) d17408_m12463

set_option maxRecDepth 4096 in
private lemma d17152_p1176 : doneAt 17152 (1176) :=
  link 17152 (1176) 128 (-191) (by decide) d17280_m191

set_option maxRecDepth 4096 in
private lemma d17152_m12975 : doneAt 17152 (-12975) :=
  link 17152 (-12975) 128 (-12719) (by decide) d17280_m12719

set_option maxRecDepth 4096 in
private lemma d17024_p2347 : doneAt 17024 (2347) :=
  link 17024 (2347) 128 (1176) (by decide) d17152_p1176

set_option maxRecDepth 4096 in
private lemma d17024_m13231 : doneAt 17024 (-13231) :=
  link 17024 (-13231) 128 (-12975) (by decide) d17152_m12975

set_option maxRecDepth 4096 in
private lemma d16896_m660 : doneAt 16896 (-660) :=
  link 16896 (-660) 128 (2347) (by decide) d17024_p2347

set_option maxRecDepth 4096 in
private lemma d16896_m13487 : doneAt 16896 (-13487) :=
  link 16896 (-13487) 128 (-13231) (by decide) d17024_m13231

set_option maxRecDepth 4096 in
private lemma d16768_p1184 : doneAt 16768 (1184) :=
  link 16768 (1184) 128 (-660) (by decide) d16896_m660

set_option maxRecDepth 4096 in
private lemma d16768_m13743 : doneAt 16768 (-13743) :=
  link 16768 (-13743) 128 (-13487) (by decide) d16896_m13487

set_option maxRecDepth 4096 in
private lemma d16640_m2089 : doneAt 16640 (-2089) :=
  link 16640 (-2089) 128 (1184) (by decide) d16768_p1184

set_option maxRecDepth 4096 in
private lemma d16640_m13999 : doneAt 16640 (-13999) :=
  link 16640 (-13999) 128 (-13743) (by decide) d16768_m13743

set_option maxRecDepth 4096 in
private lemma d16512_m2982 : doneAt 16512 (-2982) :=
  link 16512 (-2982) 128 (-2089) (by decide) d16640_m2089

set_option maxRecDepth 4096 in
private lemma d16512_m14255 : doneAt 16512 (-14255) :=
  link 16512 (-14255) 128 (-13999) (by decide) d16640_m13999

set_option maxRecDepth 4096 in
private lemma d16384_m3673 : doneAt 16384 (-3673) :=
  link 16384 (-3673) 128 (-2982) (by decide) d16512_m2982

set_option maxRecDepth 4096 in
private lemma d16384_m14511 : doneAt 16384 (-14511) :=
  link 16384 (-14511) 128 (-14255) (by decide) d16512_m14255

set_option maxRecDepth 4096 in
private lemma d16256_m4265 : doneAt 16256 (-4265) :=
  link 16256 (-4265) 128 (-3673) (by decide) d16384_m3673

set_option maxRecDepth 4096 in
private lemma d16256_m14767 : doneAt 16256 (-14767) :=
  link 16256 (-14767) 128 (-14511) (by decide) d16384_m14511

set_option maxRecDepth 4096 in
private lemma d16128_m4777 : doneAt 16128 (-4777) :=
  link 16128 (-4777) 128 (-4265) (by decide) d16256_m4265

set_option maxRecDepth 4096 in
private lemma d16128_m15023 : doneAt 16128 (-15023) :=
  link 16128 (-15023) 128 (-14767) (by decide) d16256_m14767

set_option maxRecDepth 4096 in
private lemma d16000_m5289 : doneAt 16000 (-5289) :=
  link 16000 (-5289) 128 (-4777) (by decide) d16128_m4777

set_option maxRecDepth 4096 in
private lemma d16000_m15279 : doneAt 16000 (-15279) :=
  link 16000 (-15279) 128 (-15023) (by decide) d16128_m15023

set_option maxRecDepth 4096 in
private lemma d15872_m5683 : doneAt 15872 (-5683) :=
  link 15872 (-5683) 128 (-5289) (by decide) d16000_m5289

set_option maxRecDepth 4096 in
private lemma d15872_m15535 : doneAt 15872 (-15535) :=
  link 15872 (-15535) 128 (-15279) (by decide) d16000_m15279

set_option maxRecDepth 4096 in
private lemma d15744_m408 : doneAt 15744 (-408) :=
  link 15744 (-408) 128 (-15535) (by decide) d15872_m15535

set_option maxRecDepth 4096 in
private lemma d15744_m6067 : doneAt 15744 (-6067) :=
  link 15744 (-6067) 128 (-5683) (by decide) d15872_m5683

set_option maxRecDepth 4096 in
private lemma d15616_m771 : doneAt 15616 (-771) :=
  link 15616 (-771) 128 (-408) (by decide) d15744_m408

set_option maxRecDepth 4096 in
private lemma d15616_m6451 : doneAt 15616 (-6451) :=
  link 15616 (-6451) 128 (-6067) (by decide) d15744_m6067

set_option maxRecDepth 4096 in
private lemma d15488_m542 : doneAt 15488 (-542) :=
  link 15488 (-542) 128 (-771) (by decide) d15616_m771

set_option maxRecDepth 4096 in
private lemma d15488_m6835 : doneAt 15488 (-6835) :=
  link 15488 (-6835) 128 (-6451) (by decide) d15616_m6451

set_option maxRecDepth 4096 in
private lemma d15360_p1384 : doneAt 15360 (1384) :=
  link 15360 (1384) 128 (-542) (by decide) d15488_m542

set_option maxRecDepth 4096 in
private lemma d15360_m7219 : doneAt 15360 (-7219) :=
  link 15360 (-7219) 128 (-6835) (by decide) d15488_m6835

set_option maxRecDepth 4096 in
private lemma d15232_p860 : doneAt 15232 (860) :=
  link 15232 (860) 128 (1384) (by decide) d15360_p1384

set_option maxRecDepth 4096 in
private lemma d15232_m754 : doneAt 15232 (-754) :=
  link 15232 (-754) 100 (0) (by decide) (closeAt 15332)

set_option maxRecDepth 4096 in
private lemma d15232_m7603 : doneAt 15232 (-7603) :=
  link 15232 (-7603) 128 (-7219) (by decide) d15360_m7219

set_option maxRecDepth 4096 in
private lemma d15104_p2100 : doneAt 15104 (2100) :=
  link 15104 (2100) 128 (860) (by decide) d15232_p860

set_option maxRecDepth 4096 in
private lemma d15104_p1727 : doneAt 15104 (1727) :=
  link 15104 (1727) 128 (-7603) (by decide) d15232_m7603

set_option maxRecDepth 4096 in
private lemma d15104_p363 : doneAt 15104 (363) :=
  link 15104 (363) 128 (-754) (by decide) d15232_m754

set_option maxRecDepth 4096 in
private lemma d14976_p2814 : doneAt 14976 (2814) :=
  link 14976 (2814) 128 (2100) (by decide) d15104_p2100

set_option maxRecDepth 4096 in
private lemma d14976_p1945 : doneAt 14976 (1945) :=
  link 14976 (1945) 128 (363) (by decide) d15104_p363

set_option maxRecDepth 4096 in
private lemma d14976_m215 : doneAt 14976 (-215) :=
  link 14976 (-215) 128 (1727) (by decide) d15104_p1727

set_option maxRecDepth 4096 in
private lemma d14848_p2697 : doneAt 14848 (2697) :=
  link 14848 (2697) 128 (1945) (by decide) d14976_p1945

set_option maxRecDepth 4096 in
private lemma d14848_p1739 : doneAt 14848 (1739) :=
  link 14848 (1739) 128 (-215) (by decide) d14976_m215

set_option maxRecDepth 4096 in
private lemma d14848_m1678 : doneAt 14848 (-1678) :=
  link 14848 (-1678) 128 (2814) (by decide) d14976_p2814

set_option maxRecDepth 4096 in
private lemma d14720_p3261 : doneAt 14720 (3261) :=
  link 14720 (3261) 128 (2697) (by decide) d14848_p2697

set_option maxRecDepth 4096 in
private lemma d14720_p2552 : doneAt 14720 (2552) :=
  link 14720 (2552) 128 (1739) (by decide) d14848_p1739

set_option maxRecDepth 4096 in
private lemma d14720_m2618 : doneAt 14720 (-2618) :=
  link 14720 (-2618) 128 (-1678) (by decide) d14848_m1678

set_option maxRecDepth 4096 in
private lemma d14592_p3743 : doneAt 14592 (3743) :=
  link 14592 (3743) 128 (3261) (by decide) d14720_p3261

set_option maxRecDepth 4096 in
private lemma d14592_p3139 : doneAt 14592 (3139) :=
  link 14592 (3139) 128 (2552) (by decide) d14720_p2552

set_option maxRecDepth 4096 in
private lemma d14592_m3310 : doneAt 14592 (-3310) :=
  link 14592 (-3310) 128 (-2618) (by decide) d14720_m2618

set_option maxRecDepth 4096 in
private lemma d14464_p4127 : doneAt 14464 (4127) :=
  link 14464 (4127) 128 (3743) (by decide) d14592_p3743

set_option maxRecDepth 4096 in
private lemma d14464_p36 : doneAt 14464 (36) :=
  link 14464 (36) 128 (3139) (by decide) d14592_p3139

set_option maxRecDepth 4096 in
private lemma d14464_m3886 : doneAt 14464 (-3886) :=
  link 14464 (-3886) 128 (-3310) (by decide) d14592_m3310

set_option maxRecDepth 4096 in
private lemma d14336_p4511 : doneAt 14336 (4511) :=
  link 14336 (4511) 128 (4127) (by decide) d14464_p4127

set_option maxRecDepth 4096 in
private lemma d14336_p1854 : doneAt 14336 (1854) :=
  link 14336 (1854) 128 (36) (by decide) d14464_p36

set_option maxRecDepth 4096 in
private lemma d14336_m4398 : doneAt 14336 (-4398) :=
  link 14336 (-4398) 128 (-3886) (by decide) d14464_m3886

set_option maxRecDepth 4096 in
private lemma d14208_p4847 : doneAt 14208 (4847) :=
  link 14208 (4847) 128 (4511) (by decide) d14336_p4511

set_option maxRecDepth 4096 in
private lemma d14208_p2603 : doneAt 14208 (2603) :=
  link 14208 (2603) 128 (1854) (by decide) d14336_p1854

set_option maxRecDepth 4096 in
private lemma d14208_m562 : doneAt 14208 (-562) :=
  link 14208 (-562) 128 (-4398) (by decide) d14336_m4398

set_option maxRecDepth 4096 in
private lemma d14080_p5103 : doneAt 14080 (5103) :=
  link 14080 (5103) 128 (4847) (by decide) d14208_p4847

set_option maxRecDepth 4096 in
private lemma d14080_p998 : doneAt 14080 (998) :=
  link 14080 (998) 128 (2603) (by decide) d14208_p2603

set_option maxRecDepth 4096 in
private lemma d14080_m887 : doneAt 14080 (-887) :=
  link 14080 (-887) 128 (-562) (by decide) d14208_m562

set_option maxRecDepth 4096 in
private lemma d13952_p5359 : doneAt 13952 (5359) :=
  link 13952 (5359) 128 (5103) (by decide) d14080_p5103

set_option maxRecDepth 4096 in
private lemma d13952_p2087 : doneAt 13952 (2087) :=
  link 13952 (2087) 128 (998) (by decide) d14080_p998

set_option maxRecDepth 4096 in
private lemma d13952_p1259 : doneAt 13952 (1259) :=
  link 13952 (1259) 128 (-887) (by decide) d14080_m887

set_option maxRecDepth 4096 in
private lemma d13824_p5615 : doneAt 13824 (5615) :=
  link 13824 (5615) 128 (5359) (by decide) d13952_p5359

set_option maxRecDepth 4096 in
private lemma d13824_p2213 : doneAt 13824 (2213) :=
  link 13824 (2213) 128 (1259) (by decide) d13952_p1259

set_option maxRecDepth 4096 in
private lemma d13824_m5 : doneAt 13824 (-5) :=
  link 13824 (-5) 128 (2087) (by decide) d13952_p2087

set_option maxRecDepth 4096 in
private lemma d13696_p5871 : doneAt 13696 (5871) :=
  link 13696 (5871) 128 (5615) (by decide) d13824_p5615

set_option maxRecDepth 4096 in
private lemma d13696_p2842 : doneAt 13696 (2842) :=
  link 13696 (2842) 128 (2213) (by decide) d13824_p2213

set_option maxRecDepth 4096 in
private lemma d13696_m1237 : doneAt 13696 (-1237) :=
  link 13696 (-1237) 128 (-5) (by decide) d13824_m5

set_option maxRecDepth 4096 in
private lemma d13568_p6127 : doneAt 13568 (6127) :=
  link 13568 (6127) 128 (5871) (by decide) d13696_p5871

set_option maxRecDepth 4096 in
private lemma d13568_p3354 : doneAt 13568 (3354) :=
  link 13568 (3354) 128 (2842) (by decide) d13696_p2842

set_option maxRecDepth 4096 in
private lemma d13568_p337 : doneAt 13568 (337) :=
  link 13568 (337) 128 (-1237) (by decide) d13696_m1237

set_option maxRecDepth 4096 in
private lemma d13440_p6383 : doneAt 13440 (6383) :=
  link 13440 (6383) 128 (6127) (by decide) d13568_p6127

set_option maxRecDepth 4096 in
private lemma d13440_p3747 : doneAt 13440 (3747) :=
  link 13440 (3747) 128 (3354) (by decide) d13568_p3354

set_option maxRecDepth 4096 in
private lemma d13440_p1658 : doneAt 13440 (1658) :=
  link 13440 (1658) 128 (337) (by decide) d13568_p337

set_option maxRecDepth 4096 in
private lemma d13312_p6639 : doneAt 13312 (6639) :=
  link 13312 (6639) 128 (6383) (by decide) d13440_p6383

set_option maxRecDepth 4096 in
private lemma d13312_p4131 : doneAt 13312 (4131) :=
  link 13312 (4131) 128 (3747) (by decide) d13440_p3747

set_option maxRecDepth 4096 in
private lemma d13312_p2424 : doneAt 13312 (2424) :=
  link 13312 (2424) 128 (1658) (by decide) d13440_p1658

set_option maxRecDepth 4096 in
private lemma d13184_p1442 : doneAt 13184 (1442) :=
  link 13184 (1442) 128 (6639) (by decide) d13312_p6639

set_option maxRecDepth 4096 in
private lemma d13184_p943 : doneAt 13184 (943) :=
  link 13184 (943) 128 (4131) (by decide) d13312_p4131

set_option maxRecDepth 4096 in
private lemma d13184_m1014 : doneAt 13184 (-1014) :=
  link 13184 (-1014) 128 (2424) (by decide) d13312_p2424

set_option maxRecDepth 4096 in
private lemma d13056_p2275 : doneAt 13056 (2275) :=
  link 13056 (2275) 128 (1442) (by decide) d13184_p1442

set_option maxRecDepth 4096 in
private lemma d13056_p2007 : doneAt 13056 (2007) :=
  link 13056 (2007) 128 (943) (by decide) d13184_p943

set_option maxRecDepth 4096 in
private lemma d13056_p740 : doneAt 13056 (740) :=
  link 13056 (740) 128 (-1014) (by decide) d13184_m1014

set_option maxRecDepth 4096 in
private lemma d12928_p2851 : doneAt 12928 (2851) :=
  link 12928 (2851) 128 (2275) (by decide) d13056_p2275

set_option maxRecDepth 4096 in
private lemma d12928_p2657 : doneAt 12928 (2657) :=
  link 12928 (2657) 128 (2007) (by decide) d13056_p2007

set_option maxRecDepth 4096 in
private lemma d12928_m235 : doneAt 12928 (-235) :=
  link 12928 (-235) 128 (740) (by decide) d13056_p740

set_option maxRecDepth 4096 in
private lemma d12800_p3324 : doneAt 12800 (3324) :=
  link 12800 (3324) 128 (2851) (by decide) d12928_p2851

set_option maxRecDepth 4096 in
private lemma d12800_p3169 : doneAt 12800 (3169) :=
  link 12800 (3169) 128 (2657) (by decide) d12928_p2657

set_option maxRecDepth 4096 in
private lemma d12800_p1223 : doneAt 12800 (1223) :=
  link 12800 (1223) 128 (-235) (by decide) d12928_m235

set_option maxRecDepth 4096 in
private lemma d12672_p3708 : doneAt 12672 (3708) :=
  link 12672 (3708) 128 (3324) (by decide) d12800_p3324

set_option maxRecDepth 4096 in
private lemma d12672_p3560 : doneAt 12672 (3560) :=
  link 12672 (3560) 128 (3169) (by decide) d12800_p3169

set_option maxRecDepth 4096 in
private lemma d12672_p2131 : doneAt 12672 (2131) :=
  link 12672 (2131) 128 (1223) (by decide) d12800_p1223

set_option maxRecDepth 4096 in
private lemma d12544_p4092 : doneAt 12544 (4092) :=
  link 12544 (4092) 128 (3708) (by decide) d12672_p3708

set_option maxRecDepth 4096 in
private lemma d12544_p3944 : doneAt 12544 (3944) :=
  link 12544 (3944) 128 (3560) (by decide) d12672_p3560

set_option maxRecDepth 4096 in
private lemma d12544_p2720 : doneAt 12544 (2720) :=
  link 12544 (2720) 128 (2131) (by decide) d12672_p2131

set_option maxRecDepth 4096 in
private lemma d12416_p4271 : doneAt 12416 (4271) :=
  link 12416 (4271) 128 (3944) (by decide) d12544_p3944

set_option maxRecDepth 4096 in
private lemma d12416_p1041 : doneAt 12416 (1041) :=
  link 12416 (1041) 128 (4092) (by decide) d12544_p4092

set_option maxRecDepth 4096 in
private lemma d12416_p746 : doneAt 12416 (746) :=
  link 12416 (746) 128 (2720) (by decide) d12544_p2720

set_option maxRecDepth 4096 in
private lemma d12288_p4527 : doneAt 12288 (4527) :=
  link 12288 (4527) 128 (4271) (by decide) d12416_p4271

set_option maxRecDepth 4096 in
private lemma d12288_p1876 : doneAt 12288 (1876) :=
  link 12288 (1876) 128 (746) (by decide) d12416_p746

set_option maxRecDepth 4096 in
private lemma d12288_m1434 : doneAt 12288 (-1434) :=
  link 12288 (-1434) 128 (1041) (by decide) d12416_p1041

set_option maxRecDepth 4096 in
private lemma d12160_p4783 : doneAt 12160 (4783) :=
  link 12160 (4783) 128 (4527) (by decide) d12288_p4527

set_option maxRecDepth 4096 in
private lemma d12160_p1000 : doneAt 12160 (1000) :=
  link 12160 (1000) 128 (-1434) (by decide) d12288_m1434

set_option maxRecDepth 4096 in
private lemma d12160_m1308 : doneAt 12160 (-1308) :=
  link 12160 (-1308) 128 (1876) (by decide) d12288_p1876

set_option maxRecDepth 4096 in
private lemma d12032_p5039 : doneAt 12032 (5039) :=
  link 12032 (5039) 128 (4783) (by decide) d12160_p4783

set_option maxRecDepth 4096 in
private lemma d12032_p1975 : doneAt 12032 (1975) :=
  link 12032 (1975) 128 (1000) (by decide) d12160_p1000

set_option maxRecDepth 4096 in
private lemma d12032_m2240 : doneAt 12032 (-2240) :=
  link 12032 (-2240) 128 (-1308) (by decide) d12160_m1308

set_option maxRecDepth 4096 in
private lemma d11904_p5295 : doneAt 11904 (5295) :=
  link 11904 (5295) 128 (5039) (by decide) d12032_p5039

set_option maxRecDepth 4096 in
private lemma d11904_p1005 : doneAt 11904 (1005) :=
  link 11904 (1005) 128 (-2240) (by decide) d12032_m2240

set_option maxRecDepth 4096 in
private lemma d11904_m346 : doneAt 11904 (-346) :=
  link 11904 (-346) 128 (1975) (by decide) d12032_p1975

set_option maxRecDepth 4096 in
private lemma d11776_p5551 : doneAt 11776 (5551) :=
  link 11776 (5551) 128 (5295) (by decide) d11904_p5295

set_option maxRecDepth 4096 in
private lemma d11776_p830 : doneAt 11776 (830) :=
  link 11776 (830) 128 (1005) (by decide) d11904_p1005

set_option maxRecDepth 4096 in
private lemma d11776_m1157 : doneAt 11776 (-1157) :=
  link 11776 (-1157) 128 (-346) (by decide) d11904_m346

set_option maxRecDepth 4096 in
private lemma d11648_p5807 : doneAt 11648 (5807) :=
  link 11648 (5807) 128 (5551) (by decide) d11776_p5551

set_option maxRecDepth 4096 in
private lemma d11648_p1869 : doneAt 11648 (1869) :=
  link 11648 (1869) 128 (830) (by decide) d11776_p830

set_option maxRecDepth 4096 in
private lemma d11648_m2127 : doneAt 11648 (-2127) :=
  link 11648 (-2127) 128 (-1157) (by decide) d11776_m1157

set_option maxRecDepth 4096 in
private lemma d11520_p2478 : doneAt 11520 (2478) :=
  link 11520 (2478) 128 (1869) (by decide) d11648_p1869

set_option maxRecDepth 4096 in
private lemma d11520_p1513 : doneAt 11520 (1513) :=
  link 11520 (1513) 128 (5807) (by decide) d11648_p5807

set_option maxRecDepth 4096 in
private lemma d11520_m2799 : doneAt 11520 (-2799) :=
  link 11520 (-2799) 128 (-2127) (by decide) d11648_m2127

set_option maxRecDepth 4096 in
private lemma d11392_p2956 : doneAt 11392 (2956) :=
  link 11392 (2956) 128 (2478) (by decide) d11520_p2478

set_option maxRecDepth 4096 in
private lemma d11392_p2234 : doneAt 11392 (2234) :=
  link 11392 (2234) 128 (1513) (by decide) d11520_p1513

set_option maxRecDepth 4096 in
private lemma d11392_m3326 : doneAt 11392 (-3326) :=
  link 11392 (-3326) 128 (-2799) (by decide) d11520_m2799

set_option maxRecDepth 4096 in
private lemma d11264_p3340 : doneAt 11264 (3340) :=
  link 11264 (3340) 128 (2956) (by decide) d11392_p2956

set_option maxRecDepth 4096 in
private lemma d11264_p2754 : doneAt 11264 (2754) :=
  link 11264 (2754) 128 (2234) (by decide) d11392_p2234

set_option maxRecDepth 4096 in
private lemma d11264_m637 : doneAt 11264 (-637) :=
  link 11264 (-637) 128 (-3326) (by decide) d11392_m3326

set_option maxRecDepth 4096 in
private lemma d11136_p3720 : doneAt 11136 (3720) :=
  link 11136 (3720) 128 (3340) (by decide) d11264_p3340

set_option maxRecDepth 4096 in
private lemma d11136_p3152 : doneAt 11136 (3152) :=
  link 11136 (3152) 128 (2754) (by decide) d11264_p2754

set_option maxRecDepth 4096 in
private lemma d11136_p582 : doneAt 11136 (582) :=
  link 11136 (582) 128 (-637) (by decide) d11264_m637

set_option maxRecDepth 4096 in
private lemma d11008_p3976 : doneAt 11008 (3976) :=
  link 11008 (3976) 128 (3720) (by decide) d11136_p3720

set_option maxRecDepth 4096 in
private lemma d11008_p3536 : doneAt 11008 (3536) :=
  link 11008 (3536) 128 (3152) (by decide) d11136_p3152

set_option maxRecDepth 4096 in
private lemma d11008_m987 : doneAt 11008 (-987) :=
  link 11008 (-987) 128 (582) (by decide) d11136_p582

set_option maxRecDepth 4096 in
private lemma d10880_p4232 : doneAt 10880 (4232) :=
  link 10880 (4232) 128 (3976) (by decide) d11008_p3976

set_option maxRecDepth 4096 in
private lemma d10880_p3832 : doneAt 10880 (3832) :=
  link 10880 (3832) 128 (3536) (by decide) d11008_p3536

set_option maxRecDepth 4096 in
private lemma d10880_m1989 : doneAt 10880 (-1989) :=
  link 10880 (-1989) 128 (-987) (by decide) d11008_m987

set_option maxRecDepth 4096 in
private lemma d10752_p4488 : doneAt 10752 (4488) :=
  link 10752 (4488) 128 (4232) (by decide) d10880_p4232

set_option maxRecDepth 4096 in
private lemma d10752_p4088 : doneAt 10752 (4088) :=
  link 10752 (4088) 128 (3832) (by decide) d10880_p3832

set_option maxRecDepth 4096 in
private lemma d10752_m2659 : doneAt 10752 (-2659) :=
  link 10752 (-2659) 128 (-1989) (by decide) d10880_m1989

set_option maxRecDepth 4096 in
private lemma d10624_p4744 : doneAt 10624 (4744) :=
  link 10624 (4744) 128 (4488) (by decide) d10752_p4488

set_option maxRecDepth 4096 in
private lemma d10624_p4344 : doneAt 10624 (4344) :=
  link 10624 (4344) 128 (4088) (by decide) d10752_p4088

set_option maxRecDepth 4096 in
private lemma d10624_m3176 : doneAt 10624 (-3176) :=
  link 10624 (-3176) 128 (-2659) (by decide) d10752_m2659

set_option maxRecDepth 4096 in
private lemma d10496_p5000 : doneAt 10496 (5000) :=
  link 10496 (5000) 128 (4744) (by decide) d10624_p4744

set_option maxRecDepth 4096 in
private lemma d10496_p4600 : doneAt 10496 (4600) :=
  link 10496 (4600) 128 (4344) (by decide) d10624_p4344

set_option maxRecDepth 4096 in
private lemma d10496_m3644 : doneAt 10496 (-3644) :=
  link 10496 (-3644) 128 (-3176) (by decide) d10624_m3176

set_option maxRecDepth 4096 in
private lemma d10368_p5227 : doneAt 10368 (5227) :=
  link 10368 (5227) 128 (5000) (by decide) d10496_p5000

set_option maxRecDepth 4096 in
private lemma d10368_p4856 : doneAt 10368 (4856) :=
  link 10368 (4856) 128 (4600) (by decide) d10496_p4600

set_option maxRecDepth 4096 in
private lemma d10368_m4028 : doneAt 10368 (-4028) :=
  link 10368 (-4028) 128 (-3644) (by decide) d10496_m3644

set_option maxRecDepth 4096 in
private lemma d10240_p5355 : doneAt 10240 (5355) :=
  link 10240 (5355) 128 (5227) (by decide) d10368_p5227

set_option maxRecDepth 4096 in
private lemma d10240_p5112 : doneAt 10240 (5112) :=
  link 10240 (5112) 128 (4856) (by decide) d10368_p4856

set_option maxRecDepth 4096 in
private lemma d10240_m4412 : doneAt 10240 (-4412) :=
  link 10240 (-4412) 128 (-4028) (by decide) d10368_m4028

set_option maxRecDepth 4096 in
private lemma d10112_p5483 : doneAt 10112 (5483) :=
  link 10112 (5483) 128 (5355) (by decide) d10240_p5355

set_option maxRecDepth 4096 in
private lemma d10112_p5243 : doneAt 10112 (5243) :=
  link 10112 (5243) 128 (5112) (by decide) d10240_p5112

set_option maxRecDepth 4096 in
private lemma d10112_m4796 : doneAt 10112 (-4796) :=
  link 10112 (-4796) 128 (-4412) (by decide) d10240_m4412

set_option maxRecDepth 4096 in
private lemma d9984_p5611 : doneAt 9984 (5611) :=
  link 9984 (5611) 128 (5483) (by decide) d10112_p5483

set_option maxRecDepth 4096 in
private lemma d9984_p5371 : doneAt 9984 (5371) :=
  link 9984 (5371) 128 (5243) (by decide) d10112_p5243

set_option maxRecDepth 4096 in
private lemma d9984_m5126 : doneAt 9984 (-5126) :=
  link 9984 (-5126) 128 (-4796) (by decide) d10112_m4796

set_option maxRecDepth 4096 in
private lemma d9856_p5739 : doneAt 9856 (5739) :=
  link 9856 (5739) 128 (5611) (by decide) d9984_p5611

set_option maxRecDepth 4096 in
private lemma d9856_p5499 : doneAt 9856 (5499) :=
  link 9856 (5499) 128 (5371) (by decide) d9984_p5371

set_option maxRecDepth 4096 in
private lemma d9856_m5382 : doneAt 9856 (-5382) :=
  link 9856 (-5382) 128 (-5126) (by decide) d9984_m5126

set_option maxRecDepth 4096 in
private lemma d9728_p5867 : doneAt 9728 (5867) :=
  link 9728 (5867) 128 (5739) (by decide) d9856_p5739

set_option maxRecDepth 4096 in
private lemma d9728_p5627 : doneAt 9728 (5627) :=
  link 9728 (5627) 128 (5499) (by decide) d9856_p5499

set_option maxRecDepth 4096 in
private lemma d9728_m5638 : doneAt 9728 (-5638) :=
  link 9728 (-5638) 128 (-5382) (by decide) d9856_m5382

set_option maxRecDepth 4096 in
private lemma d9600_p5995 : doneAt 9600 (5995) :=
  link 9600 (5995) 128 (5867) (by decide) d9728_p5867

set_option maxRecDepth 4096 in
private lemma d9600_p5755 : doneAt 9600 (5755) :=
  link 9600 (5755) 128 (5627) (by decide) d9728_p5627

set_option maxRecDepth 4096 in
private lemma d9600_m5894 : doneAt 9600 (-5894) :=
  link 9600 (-5894) 128 (-5638) (by decide) d9728_m5638

set_option maxRecDepth 4096 in
private lemma d9472_p6123 : doneAt 9472 (6123) :=
  link 9472 (6123) 128 (5995) (by decide) d9600_p5995

set_option maxRecDepth 4096 in
private lemma d9472_p5883 : doneAt 9472 (5883) :=
  link 9472 (5883) 128 (5755) (by decide) d9600_p5755

set_option maxRecDepth 4096 in
private lemma d9472_m6150 : doneAt 9472 (-6150) :=
  link 9472 (-6150) 128 (-5894) (by decide) d9600_m5894

set_option maxRecDepth 4096 in
private lemma d9344_p6251 : doneAt 9344 (6251) :=
  link 9344 (6251) 128 (6123) (by decide) d9472_p6123

set_option maxRecDepth 4096 in
private lemma d9344_p6011 : doneAt 9344 (6011) :=
  link 9344 (6011) 128 (5883) (by decide) d9472_p5883

set_option maxRecDepth 4096 in
private lemma d9344_m6406 : doneAt 9344 (-6406) :=
  link 9344 (-6406) 128 (-6150) (by decide) d9472_m6150

set_option maxRecDepth 4096 in
private lemma d9216_p6379 : doneAt 9216 (6379) :=
  link 9216 (6379) 128 (6251) (by decide) d9344_p6251

set_option maxRecDepth 4096 in
private lemma d9216_p6139 : doneAt 9216 (6139) :=
  link 9216 (6139) 128 (6011) (by decide) d9344_p6011

set_option maxRecDepth 4096 in
private lemma d9216_m6662 : doneAt 9216 (-6662) :=
  link 9216 (-6662) 128 (-6406) (by decide) d9344_m6406

set_option maxRecDepth 4096 in
private lemma d9088_p6507 : doneAt 9088 (6507) :=
  link 9088 (6507) 128 (6379) (by decide) d9216_p6379

set_option maxRecDepth 4096 in
private lemma d9088_p6267 : doneAt 9088 (6267) :=
  link 9088 (6267) 128 (6139) (by decide) d9216_p6139

set_option maxRecDepth 4096 in
private lemma d9088_m6918 : doneAt 9088 (-6918) :=
  link 9088 (-6918) 128 (-6662) (by decide) d9216_m6662

set_option maxRecDepth 4096 in
private lemma d8960_p6635 : doneAt 8960 (6635) :=
  link 8960 (6635) 128 (6507) (by decide) d9088_p6507

set_option maxRecDepth 4096 in
private lemma d8960_p6395 : doneAt 8960 (6395) :=
  link 8960 (6395) 128 (6267) (by decide) d9088_p6267

set_option maxRecDepth 4096 in
private lemma d8960_m7174 : doneAt 8960 (-7174) :=
  link 8960 (-7174) 128 (-6918) (by decide) d9088_m6918

set_option maxRecDepth 4096 in
private lemma d8832_p6763 : doneAt 8832 (6763) :=
  link 8832 (6763) 128 (6635) (by decide) d8960_p6635

set_option maxRecDepth 4096 in
private lemma d8832_p6523 : doneAt 8832 (6523) :=
  link 8832 (6523) 128 (6395) (by decide) d8960_p6395

set_option maxRecDepth 4096 in
private lemma d8832_m7430 : doneAt 8832 (-7430) :=
  link 8832 (-7430) 128 (-7174) (by decide) d8960_m7174

set_option maxRecDepth 4096 in
private lemma d8704_p6891 : doneAt 8704 (6891) :=
  link 8704 (6891) 128 (6763) (by decide) d8832_p6763

set_option maxRecDepth 4096 in
private lemma d8704_p6651 : doneAt 8704 (6651) :=
  link 8704 (6651) 128 (6523) (by decide) d8832_p6523

set_option maxRecDepth 4096 in
private lemma d8704_m7686 : doneAt 8704 (-7686) :=
  link 8704 (-7686) 128 (-7430) (by decide) d8832_m7430

set_option maxRecDepth 4096 in
private lemma d8576_p7019 : doneAt 8576 (7019) :=
  link 8576 (7019) 128 (6891) (by decide) d8704_p6891

set_option maxRecDepth 4096 in
private lemma d8576_p6779 : doneAt 8576 (6779) :=
  link 8576 (6779) 128 (6651) (by decide) d8704_p6651

set_option maxRecDepth 4096 in
private lemma d8576_m7942 : doneAt 8576 (-7942) :=
  link 8576 (-7942) 128 (-7686) (by decide) d8704_m7686

set_option maxRecDepth 4096 in
private lemma d8448_p7147 : doneAt 8448 (7147) :=
  link 8448 (7147) 128 (7019) (by decide) d8576_p7019

set_option maxRecDepth 4096 in
private lemma d8448_p6907 : doneAt 8448 (6907) :=
  link 8448 (6907) 128 (6779) (by decide) d8576_p6779

set_option maxRecDepth 4096 in
private lemma d8448_m8198 : doneAt 8448 (-8198) :=
  link 8448 (-8198) 128 (-7942) (by decide) d8576_m7942

set_option maxRecDepth 4096 in
private lemma d8320_p7275 : doneAt 8320 (7275) :=
  link 8320 (7275) 128 (7147) (by decide) d8448_p7147

set_option maxRecDepth 4096 in
private lemma d8320_p7035 : doneAt 8320 (7035) :=
  link 8320 (7035) 128 (6907) (by decide) d8448_p6907

set_option maxRecDepth 4096 in
private lemma d8320_m226 : doneAt 8320 (-226) :=
  link 8320 (-226) 128 (-8198) (by decide) d8448_m8198

set_option maxRecDepth 4096 in
private lemma d8192_p7403 : doneAt 8192 (7403) :=
  link 8192 (7403) 128 (7275) (by decide) d8320_p7275

set_option maxRecDepth 4096 in
private lemma d8192_p7163 : doneAt 8192 (7163) :=
  link 8192 (7163) 128 (7035) (by decide) d8320_p7035

set_option maxRecDepth 4096 in
private lemma d8192_m603 : doneAt 8192 (-603) :=
  link 8192 (-603) 128 (-226) (by decide) d8320_m226

set_option maxRecDepth 4096 in
private lemma d8064_p7531 : doneAt 8064 (7531) :=
  link 8064 (7531) 128 (7403) (by decide) d8192_p7403

set_option maxRecDepth 4096 in
private lemma d8064_p7291 : doneAt 8064 (7291) :=
  link 8064 (7291) 128 (7163) (by decide) d8192_p7163

set_option maxRecDepth 4096 in
private lemma d8064_m1146 : doneAt 8064 (-1146) :=
  link 8064 (-1146) 128 (-603) (by decide) d8192_m603

set_option maxRecDepth 4096 in
private lemma d7936_p7659 : doneAt 7936 (7659) :=
  link 7936 (7659) 128 (7531) (by decide) d8064_p7531

set_option maxRecDepth 4096 in
private lemma d7936_p7419 : doneAt 7936 (7419) :=
  link 7936 (7419) 128 (7291) (by decide) d8064_p7291

set_option maxRecDepth 4096 in
private lemma d7936_m958 : doneAt 7936 (-958) :=
  link 7936 (-958) 128 (-1146) (by decide) d8064_m1146

set_option maxRecDepth 4096 in
private lemma d7808_p7787 : doneAt 7808 (7787) :=
  link 7808 (7787) 128 (7659) (by decide) d7936_p7659

set_option maxRecDepth 4096 in
private lemma d7808_p7547 : doneAt 7808 (7547) :=
  link 7808 (7547) 128 (7419) (by decide) d7936_p7419

set_option maxRecDepth 4096 in
private lemma d7808_m1759 : doneAt 7808 (-1759) :=
  link 7808 (-1759) 128 (-958) (by decide) d7936_m958

set_option maxRecDepth 4096 in
private lemma d7680_p7675 : doneAt 7680 (7675) :=
  link 7680 (7675) 128 (7547) (by decide) d7808_p7547

set_option maxRecDepth 4096 in
private lemma d7680_p215 : doneAt 7680 (215) :=
  link 7680 (215) 128 (7787) (by decide) d7808_p7787

set_option maxRecDepth 4096 in
private lemma d7680_m2307 : doneAt 7680 (-2307) :=
  link 7680 (-2307) 128 (-1759) (by decide) d7808_m1759

set_option maxRecDepth 4096 in
private lemma d7552_p1012 : doneAt 7552 (1012) :=
  link 7552 (1012) 128 (7675) (by decide) d7680_p7675

set_option maxRecDepth 4096 in
private lemma d7552_m1195 : doneAt 7552 (-1195) :=
  link 7552 (-1195) 128 (215) (by decide) d7680_p215

set_option maxRecDepth 4096 in
private lemma d7552_m2749 : doneAt 7552 (-2749) :=
  link 7552 (-2749) 128 (-2307) (by decide) d7680_m2307

set_option maxRecDepth 4096 in
private lemma d7424_p195 : doneAt 7424 (195) :=
  link 7424 (195) 128 (-1195) (by decide) d7552_m1195

set_option maxRecDepth 4096 in
private lemma d7424_m570 : doneAt 7424 (-570) :=
  link 7424 (-570) 128 (1012) (by decide) d7552_p1012

set_option maxRecDepth 4096 in
private lemma d7424_m3133 : doneAt 7424 (-3133) :=
  link 7424 (-3133) 128 (-2749) (by decide) d7552_m2749

set_option maxRecDepth 4096 in
private lemma d7296_p694 : doneAt 7296 (694) :=
  link 7296 (694) 128 (195) (by decide) d7424_p195

set_option maxRecDepth 4096 in
private lemma d7296_m1529 : doneAt 7296 (-1529) :=
  link 7296 (-1529) 128 (-570) (by decide) d7424_m570

set_option maxRecDepth 4096 in
private lemma d7296_m3517 : doneAt 7296 (-3517) :=
  link 7296 (-3517) 128 (-3133) (by decide) d7424_m3133

set_option maxRecDepth 4096 in
private lemma d7168_p1477 : doneAt 7168 (1477) :=
  link 7168 (1477) 128 (694) (by decide) d7296_p694

set_option maxRecDepth 4096 in
private lemma d7168_m2097 : doneAt 7168 (-2097) :=
  link 7168 (-2097) 128 (-1529) (by decide) d7296_m1529

set_option maxRecDepth 4096 in
private lemma d7168_m3810 : doneAt 7168 (-3810) :=
  link 7168 (-3810) 128 (-3517) (by decide) d7296_m3517

set_option maxRecDepth 4096 in
private lemma d7040_p1935 : doneAt 7040 (1935) :=
  link 7040 (1935) 128 (1477) (by decide) d7168_p1477

set_option maxRecDepth 4096 in
private lemma d7040_m2548 : doneAt 7040 (-2548) :=
  link 7040 (-2548) 128 (-2097) (by decide) d7168_m2097

set_option maxRecDepth 4096 in
private lemma d7040_m4066 : doneAt 7040 (-4066) :=
  link 7040 (-4066) 128 (-3810) (by decide) d7168_m3810

set_option maxRecDepth 4096 in
private lemma d6912_p2314 : doneAt 6912 (2314) :=
  link 6912 (2314) 128 (1935) (by decide) d7040_p1935

set_option maxRecDepth 4096 in
private lemma d6912_m2932 : doneAt 6912 (-2932) :=
  link 6912 (-2932) 128 (-2548) (by decide) d7040_m2548

set_option maxRecDepth 4096 in
private lemma d6912_m4322 : doneAt 6912 (-4322) :=
  link 6912 (-4322) 128 (-4066) (by decide) d7040_m4066

set_option maxRecDepth 4096 in
private lemma d6784_p2570 : doneAt 6784 (2570) :=
  link 6784 (2570) 128 (2314) (by decide) d6912_p2314

set_option maxRecDepth 4096 in
private lemma d6784_m3316 : doneAt 6784 (-3316) :=
  link 6784 (-3316) 128 (-2932) (by decide) d6912_m2932

set_option maxRecDepth 4096 in
private lemma d6784_m4578 : doneAt 6784 (-4578) :=
  link 6784 (-4578) 128 (-4322) (by decide) d6912_m4322

set_option maxRecDepth 4096 in
private lemma d6656_p2826 : doneAt 6656 (2826) :=
  link 6656 (2826) 128 (2570) (by decide) d6784_p2570

set_option maxRecDepth 4096 in
private lemma d6656_p597 : doneAt 6656 (597) :=
  link 6656 (597) 128 (-3316) (by decide) d6784_m3316

set_option maxRecDepth 4096 in
private lemma d6656_m4834 : doneAt 6656 (-4834) :=
  link 6656 (-4834) 128 (-4578) (by decide) d6784_m4578

set_option maxRecDepth 4096 in
private lemma d6528_p3082 : doneAt 6528 (3082) :=
  link 6528 (3082) 128 (2826) (by decide) d6656_p2826

set_option maxRecDepth 4096 in
private lemma d6528_p1039 : doneAt 6528 (1039) :=
  link 6528 (1039) 92 (0) (by decide) (closeAt 6620)

set_option maxRecDepth 4096 in
private lemma d6528_p879 : doneAt 6528 (879) :=
  link 6528 (879) 128 (597) (by decide) d6656_p597

set_option maxRecDepth 4096 in
private lemma d6528_m5090 : doneAt 6528 (-5090) :=
  link 6528 (-5090) 128 (-4834) (by decide) d6656_m4834

set_option maxRecDepth 4096 in
private lemma d6400_p3283 : doneAt 6400 (3283) :=
  link 6400 (3283) 128 (3082) (by decide) d6528_p3082

set_option maxRecDepth 4096 in
private lemma d6400_p1504 : doneAt 6400 (1504) :=
  link 6400 (1504) 128 (879) (by decide) d6528_p879

set_option maxRecDepth 4096 in
private lemma d6400_m1087 : doneAt 6400 (-1087) :=
  link 6400 (-1087) 128 (1039) (by decide) d6528_p1039

set_option maxRecDepth 4096 in
private lemma d6400_m5346 : doneAt 6400 (-5346) :=
  link 6400 (-5346) 128 (-5090) (by decide) d6528_m5090

set_option maxRecDepth 4096 in
private lemma d6272_p3411 : doneAt 6272 (3411) :=
  link 6272 (3411) 128 (3283) (by decide) d6400_p3283

set_option maxRecDepth 4096 in
private lemma d6272_p1910 : doneAt 6272 (1910) :=
  link 6272 (1910) 128 (1504) (by decide) d6400_p1504

set_option maxRecDepth 4096 in
private lemma d6272_m635 : doneAt 6272 (-635) :=
  link 6272 (-635) 128 (-1087) (by decide) d6400_m1087

set_option maxRecDepth 4096 in
private lemma d6272_m5602 : doneAt 6272 (-5602) :=
  link 6272 (-5602) 128 (-5346) (by decide) d6400_m5346

set_option maxRecDepth 4096 in
private lemma d6144_p3539 : doneAt 6144 (3539) :=
  link 6144 (3539) 128 (3411) (by decide) d6272_p3411

set_option maxRecDepth 4096 in
private lemma d6144_p2220 : doneAt 6144 (2220) :=
  link 6144 (2220) 128 (1910) (by decide) d6272_p1910

set_option maxRecDepth 4096 in
private lemma d6144_m1458 : doneAt 6144 (-1458) :=
  link 6144 (-1458) 128 (-635) (by decide) d6272_m635

set_option maxRecDepth 4096 in
private lemma d6144_m5858 : doneAt 6144 (-5858) :=
  link 6144 (-5858) 128 (-5602) (by decide) d6272_m5602

set_option maxRecDepth 4096 in
private lemma d6016_p3667 : doneAt 6016 (3667) :=
  link 6016 (3667) 128 (3539) (by decide) d6144_p3539

set_option maxRecDepth 4096 in
private lemma d6016_p2476 : doneAt 6016 (2476) :=
  link 6016 (2476) 128 (2220) (by decide) d6144_p2220

set_option maxRecDepth 4096 in
private lemma d6016_p689 : doneAt 6016 (689) :=
  link 6016 (689) 128 (-1458) (by decide) d6144_m1458

set_option maxRecDepth 4096 in
private lemma d6016_m96 : doneAt 6016 (-96) :=
  link 6016 (-96) 128 (-5858) (by decide) d6144_m5858

set_option maxRecDepth 4096 in
private lemma d5888_p3795 : doneAt 5888 (3795) :=
  link 5888 (3795) 128 (3667) (by decide) d6016_p3667

set_option maxRecDepth 4096 in
private lemma d5888_p2732 : doneAt 5888 (2732) :=
  link 5888 (2732) 128 (2476) (by decide) d6016_p2476

set_option maxRecDepth 4096 in
private lemma d5888_m391 : doneAt 5888 (-391) :=
  link 5888 (-391) 128 (-96) (by decide) d6016_m96

set_option maxRecDepth 4096 in
private lemma d5888_m1045 : doneAt 5888 (-1045) :=
  link 5888 (-1045) 128 (689) (by decide) d6016_p689

set_option maxRecDepth 4096 in
private lemma d5760_p3923 : doneAt 5760 (3923) :=
  link 5760 (3923) 128 (3795) (by decide) d5888_p3795

set_option maxRecDepth 4096 in
private lemma d5760_p1164 : doneAt 5760 (1164) :=
  link 5760 (1164) 128 (-391) (by decide) d5888_m391

set_option maxRecDepth 4096 in
private lemma d5760_p623 : doneAt 5760 (623) :=
  link 5760 (623) 128 (2732) (by decide) d5888_p2732

set_option maxRecDepth 4096 in
private lemma d5760_m1655 : doneAt 5760 (-1655) :=
  link 5760 (-1655) 128 (-1045) (by decide) d5888_m1045

set_option maxRecDepth 4096 in
private lemma d5632_p4051 : doneAt 5632 (4051) :=
  link 5632 (4051) 128 (3923) (by decide) d5760_p3923

set_option maxRecDepth 4096 in
private lemma d5632_p1306 : doneAt 5632 (1306) :=
  link 5632 (1306) 128 (623) (by decide) d5760_p623

set_option maxRecDepth 4096 in
private lemma d5632_p245 : doneAt 5632 (245) :=
  link 5632 (245) 128 (1164) (by decide) d5760_p1164

set_option maxRecDepth 4096 in
private lemma d5632_m2100 : doneAt 5632 (-2100) :=
  link 5632 (-2100) 128 (-1655) (by decide) d5760_m1655

set_option maxRecDepth 4096 in
private lemma d5504_p4179 : doneAt 5504 (4179) :=
  link 5504 (4179) 128 (4051) (by decide) d5632_p4051

set_option maxRecDepth 4096 in
private lemma d5504_p1714 : doneAt 5504 (1714) :=
  link 5504 (1714) 128 (1306) (by decide) d5632_p1306

set_option maxRecDepth 4096 in
private lemma d5504_m1171 : doneAt 5504 (-1171) :=
  link 5504 (-1171) 128 (245) (by decide) d5632_p245

set_option maxRecDepth 4096 in
private lemma d5504_m2484 : doneAt 5504 (-2484) :=
  link 5504 (-2484) 128 (-2100) (by decide) d5632_m2100

set_option maxRecDepth 4096 in
private lemma d5376_p4307 : doneAt 5376 (4307) :=
  link 5376 (4307) 128 (4179) (by decide) d5504_p4179

set_option maxRecDepth 4096 in
private lemma d5376_p2006 : doneAt 5376 (2006) :=
  link 5376 (2006) 128 (1714) (by decide) d5504_p1714

set_option maxRecDepth 4096 in
private lemma d5376_m1722 : doneAt 5376 (-1722) :=
  link 5376 (-1722) 128 (-1171) (by decide) d5504_m1171

set_option maxRecDepth 4096 in
private lemma d5376_m2816 : doneAt 5376 (-2816) :=
  link 5376 (-2816) 128 (-2484) (by decide) d5504_m2484

set_option maxRecDepth 4096 in
private lemma d5248_p4435 : doneAt 5248 (4435) :=
  link 5248 (4435) 128 (4307) (by decide) d5376_p4307

set_option maxRecDepth 4096 in
private lemma d5248_p2262 : doneAt 5248 (2262) :=
  link 5248 (2262) 128 (2006) (by decide) d5376_p2006

set_option maxRecDepth 4096 in
private lemma d5248_m2122 : doneAt 5248 (-2122) :=
  link 5248 (-2122) 128 (-1722) (by decide) d5376_m1722

set_option maxRecDepth 4096 in
private lemma d5248_m3072 : doneAt 5248 (-3072) :=
  link 5248 (-3072) 128 (-2816) (by decide) d5376_m2816

set_option maxRecDepth 4096 in
private lemma d5120_p4563 : doneAt 5120 (4563) :=
  link 5120 (4563) 128 (4435) (by decide) d5248_p4435

set_option maxRecDepth 4096 in
private lemma d5120_p2518 : doneAt 5120 (2518) :=
  link 5120 (2518) 128 (2262) (by decide) d5248_p2262

set_option maxRecDepth 4096 in
private lemma d5120_m2506 : doneAt 5120 (-2506) :=
  link 5120 (-2506) 128 (-2122) (by decide) d5248_m2122

set_option maxRecDepth 4096 in
private lemma d5120_m3328 : doneAt 5120 (-3328) :=
  link 5120 (-3328) 128 (-3072) (by decide) d5248_m3072

set_option maxRecDepth 4096 in
private lemma d4992_p4691 : doneAt 4992 (4691) :=
  link 4992 (4691) 128 (4563) (by decide) d5120_p4563

set_option maxRecDepth 4096 in
private lemma d4992_p2663 : doneAt 4992 (2663) :=
  link 4992 (2663) 128 (2518) (by decide) d5120_p2518

set_option maxRecDepth 4096 in
private lemma d4992_m2777 : doneAt 4992 (-2777) :=
  link 4992 (-2777) 128 (-2506) (by decide) d5120_m2506

set_option maxRecDepth 4096 in
private lemma d4992_m3584 : doneAt 4992 (-3584) :=
  link 4992 (-3584) 128 (-3328) (by decide) d5120_m3328

set_option maxRecDepth 4096 in
private lemma d4864_p4819 : doneAt 4864 (4819) :=
  link 4864 (4819) 128 (4691) (by decide) d4992_p4691

set_option maxRecDepth 4096 in
private lemma d4864_p2791 : doneAt 4864 (2791) :=
  link 4864 (2791) 128 (2663) (by decide) d4992_p2663

set_option maxRecDepth 4096 in
private lemma d4864_m3033 : doneAt 4864 (-3033) :=
  link 4864 (-3033) 128 (-2777) (by decide) d4992_m2777

set_option maxRecDepth 4096 in
private lemma d4864_m3840 : doneAt 4864 (-3840) :=
  link 4864 (-3840) 128 (-3584) (by decide) d4992_m3584

set_option maxRecDepth 4096 in
private lemma d4736_p2919 : doneAt 4736 (2919) :=
  link 4736 (2919) 128 (2791) (by decide) d4864_p2791

set_option maxRecDepth 4096 in
private lemma d4736_m414 : doneAt 4736 (-414) :=
  link 4736 (-414) 128 (4819) (by decide) d4864_p4819

set_option maxRecDepth 4096 in
private lemma d4736_m3289 : doneAt 4736 (-3289) :=
  link 4736 (-3289) 128 (-3033) (by decide) d4864_m3033

set_option maxRecDepth 4096 in
private lemma d4736_m4096 : doneAt 4736 (-4096) :=
  link 4736 (-4096) 128 (-3840) (by decide) d4864_m3840

set_option maxRecDepth 4096 in
private lemma d4608_p3047 : doneAt 4608 (3047) :=
  link 4608 (3047) 128 (2919) (by decide) d4736_p2919

set_option maxRecDepth 4096 in
private lemma d4608_m831 : doneAt 4608 (-831) :=
  link 4608 (-831) 128 (-414) (by decide) d4736_m414

set_option maxRecDepth 4096 in
private lemma d4608_m3545 : doneAt 4608 (-3545) :=
  link 4608 (-3545) 128 (-3289) (by decide) d4736_m3289

set_option maxRecDepth 4096 in
private lemma d4608_m4352 : doneAt 4608 (-4352) :=
  link 4608 (-4352) 128 (-4096) (by decide) d4736_m4096

set_option maxRecDepth 4096 in
private lemma d4480_p3175 : doneAt 4480 (3175) :=
  link 4480 (3175) 128 (3047) (by decide) d4608_p3047

set_option maxRecDepth 4096 in
private lemma d4480_m409 : doneAt 4480 (-409) :=
  link 4480 (-409) 128 (-4352) (by decide) d4608_m4352

set_option maxRecDepth 4096 in
private lemma d4480_m1415 : doneAt 4480 (-1415) :=
  link 4480 (-1415) 128 (-831) (by decide) d4608_m831

set_option maxRecDepth 4096 in
private lemma d4480_m3801 : doneAt 4480 (-3801) :=
  link 4480 (-3801) 128 (-3545) (by decide) d4608_m3545

set_option maxRecDepth 4096 in
private lemma d4352_p3303 : doneAt 4352 (3303) :=
  link 4352 (3303) 128 (3175) (by decide) d4480_p3175

set_option maxRecDepth 4096 in
private lemma d4352_m722 : doneAt 4352 (-722) :=
  link 4352 (-722) 128 (-409) (by decide) d4480_m409

set_option maxRecDepth 4096 in
private lemma d4352_m1817 : doneAt 4352 (-1817) :=
  link 4352 (-1817) 128 (-1415) (by decide) d4480_m1415

set_option maxRecDepth 4096 in
private lemma d4352_m4057 : doneAt 4352 (-4057) :=
  link 4352 (-4057) 128 (-3801) (by decide) d4480_m3801

set_option maxRecDepth 4096 in
private lemma d4224_p3431 : doneAt 4224 (3431) :=
  link 4224 (3431) 128 (3303) (by decide) d4352_p3303

set_option maxRecDepth 4096 in
private lemma d4224_p320 : doneAt 4224 (320) :=
  link 4224 (320) 128 (-1817) (by decide) d4352_m1817

set_option maxRecDepth 4096 in
private lemma d4224_p114 : doneAt 4224 (114) :=
  link 4224 (114) 128 (-4057) (by decide) d4352_m4057

set_option maxRecDepth 4096 in
private lemma d4224_m854 : doneAt 4224 (-854) :=
  link 4224 (-854) 128 (-722) (by decide) d4352_m722

set_option maxRecDepth 4096 in
private lemma d4096_p3559 : doneAt 4096 (3559) :=
  link 4096 (3559) 128 (3431) (by decide) d4224_p3431

set_option maxRecDepth 4096 in
private lemma d4096_m316 : doneAt 4096 (-316) :=
  link 4096 (-316) 128 (114) (by decide) d4224_p114

set_option maxRecDepth 4096 in
private lemma d4096_m358 : doneAt 4096 (-358) :=
  link 4096 (-358) 128 (320) (by decide) d4224_p320

set_option maxRecDepth 4096 in
private lemma d4096_m1395 : doneAt 4096 (-1395) :=
  link 4096 (-1395) 128 (-854) (by decide) d4224_m854

set_option maxRecDepth 4096 in
private lemma d3968_p3687 : doneAt 3968 (3687) :=
  link 3968 (3687) 128 (3559) (by decide) d4096_p3559

set_option maxRecDepth 4096 in
private lemma d3968_m17 : doneAt 3968 (-17) :=
  link 3968 (-17) 128 (-316) (by decide) d4096_m316

set_option maxRecDepth 4096 in
private lemma d3968_m204 : doneAt 3968 (-204) :=
  link 3968 (-204) 128 (-358) (by decide) d4096_m358

set_option maxRecDepth 4096 in
private lemma d3968_m1779 : doneAt 3968 (-1779) :=
  link 3968 (-1779) 128 (-1395) (by decide) d4096_m1395

set_option maxRecDepth 4096 in
private lemma d3840_p3815 : doneAt 3840 (3815) :=
  link 3840 (3815) 128 (3687) (by decide) d3968_p3687

set_option maxRecDepth 4096 in
private lemma d3840_m224 : doneAt 3840 (-224) :=
  link 3840 (-224) 128 (-204) (by decide) d3968_m204

set_option maxRecDepth 4096 in
private lemma d3840_m874 : doneAt 3840 (-874) :=
  link 3840 (-874) 128 (-17) (by decide) d3968_m17

set_option maxRecDepth 4096 in
private lemma d3840_m2093 : doneAt 3840 (-2093) :=
  link 3840 (-2093) 128 (-1779) (by decide) d3968_m1779

set_option maxRecDepth 4096 in
private lemma d3712_m542 : doneAt 3712 (-542) :=
  link 3712 (-542) 128 (-224) (by decide) d3840_m224

set_option maxRecDepth 4096 in
private lemma d3712_m947 : doneAt 3712 (-947) :=
  link 3712 (-947) 128 (3815) (by decide) d3840_p3815

set_option maxRecDepth 4096 in
private lemma d3712_m1364 : doneAt 3712 (-1364) :=
  link 3712 (-1364) 128 (-874) (by decide) d3840_m874

set_option maxRecDepth 4096 in
private lemma d3712_m2349 : doneAt 3712 (-2349) :=
  link 3712 (-2349) 128 (-2093) (by decide) d3840_m2093

set_option maxRecDepth 4096 in
private lemma d3584_p482 : doneAt 3584 (482) :=
  link 3584 (482) 128 (-542) (by decide) d3712_m542

set_option maxRecDepth 4096 in
private lemma d3584_m101 : doneAt 3584 (-101) :=
  link 3584 (-101) 53 (0) (by decide) (closeAt 3637)

set_option maxRecDepth 4096 in
private lemma d3584_m1398 : doneAt 3584 (-1398) :=
  link 3584 (-1398) 128 (-947) (by decide) d3712_m947

set_option maxRecDepth 4096 in
private lemma d3584_m1748 : doneAt 3584 (-1748) :=
  link 3584 (-1748) 128 (-1364) (by decide) d3712_m1364

set_option maxRecDepth 4096 in
private lemma d3584_m2605 : doneAt 3584 (-2605) :=
  link 3584 (-2605) 128 (-2349) (by decide) d3712_m2349

set_option maxRecDepth 4096 in
private lemma d3456_p879 : doneAt 3456 (879) :=
  link 3456 (879) 128 (-101) (by decide) d3584_m101

set_option maxRecDepth 4096 in
private lemma d3456_m632 : doneAt 3456 (-632) :=
  link 3456 (-632) 128 (482) (by decide) d3584_p482

set_option maxRecDepth 4096 in
private lemma d3456_m668 : doneAt 3456 (-668) :=
  link 3456 (-668) 128 (-1748) (by decide) d3584_m1748

set_option maxRecDepth 4096 in
private lemma d3456_m1766 : doneAt 3456 (-1766) :=
  link 3456 (-1766) 128 (-1398) (by decide) d3584_m1398

set_option maxRecDepth 4096 in
private lemma d3456_m2861 : doneAt 3456 (-2861) :=
  link 3456 (-2861) 128 (-2605) (by decide) d3584_m2605

set_option maxRecDepth 4096 in
private lemma d3328_p1217 : doneAt 3328 (1217) :=
  link 3328 (1217) 128 (879) (by decide) d3456_p879

set_option maxRecDepth 4096 in
private lemma d3328_p140 : doneAt 3328 (140) :=
  link 3328 (140) 128 (-668) (by decide) d3456_m668

set_option maxRecDepth 4096 in
private lemma d3328_m1175 : doneAt 3328 (-1175) :=
  link 3328 (-1175) 128 (-632) (by decide) d3456_m632

set_option maxRecDepth 4096 in
private lemma d3328_m2022 : doneAt 3328 (-2022) :=
  link 3328 (-2022) 128 (-1766) (by decide) d3456_m1766

set_option maxRecDepth 4096 in
private lemma d3328_m3117 : doneAt 3328 (-3117) :=
  link 3328 (-3117) 128 (-2861) (by decide) d3456_m2861

set_option maxRecDepth 4096 in
private lemma d3200_p1473 : doneAt 3200 (1473) :=
  link 3200 (1473) 128 (1217) (by decide) d3328_p1217

set_option maxRecDepth 4096 in
private lemma d3200_p566 : doneAt 3200 (566) :=
  link 3200 (566) 128 (-3117) (by decide) d3328_m3117

set_option maxRecDepth 4096 in
private lemma d3200_m882 : doneAt 3200 (-882) :=
  link 3200 (-882) 128 (140) (by decide) d3328_p140

set_option maxRecDepth 4096 in
private lemma d3200_m1559 : doneAt 3200 (-1559) :=
  link 3200 (-1559) 128 (-1175) (by decide) d3328_m1175

set_option maxRecDepth 4096 in
private lemma d3200_m2278 : doneAt 3200 (-2278) :=
  link 3200 (-2278) 128 (-2022) (by decide) d3328_m2022

set_option maxRecDepth 4096 in
private lemma d3072_m22 : doneAt 3072 (-22) :=
  link 3072 (-22) 128 (-1559) (by decide) d3200_m1559

set_option maxRecDepth 4096 in
private lemma d3072_m680 : doneAt 3072 (-680) :=
  link 3072 (-680) 128 (566) (by decide) d3200_p566

set_option maxRecDepth 4096 in
private lemma d3072_m686 : doneAt 3072 (-686) :=
  link 3072 (-686) 128 (1473) (by decide) d3200_p1473

set_option maxRecDepth 4096 in
private lemma d3072_m1308 : doneAt 3072 (-1308) :=
  link 3072 (-1308) 128 (-882) (by decide) d3200_m882

set_option maxRecDepth 4096 in
private lemma d3072_m2534 : doneAt 3072 (-2534) :=
  link 3072 (-2534) 128 (-2278) (by decide) d3200_m2278

set_option maxRecDepth 4096 in
private lemma d2944_p269 : doneAt 2944 (269) :=
  link 2944 (269) 128 (-22) (by decide) d3072_m22

set_option maxRecDepth 4096 in
private lemma d2944_m1155 : doneAt 2944 (-1155) :=
  link 2944 (-1155) 128 (-680) (by decide) d3072_m680

set_option maxRecDepth 4096 in
private lemma d2944_m1159 : doneAt 2944 (-1159) :=
  link 2944 (-1159) 128 (-686) (by decide) d3072_m686

set_option maxRecDepth 4096 in
private lemma d2944_m1629 : doneAt 2944 (-1629) :=
  link 2944 (-1629) 128 (-1308) (by decide) d3072_m1308

set_option maxRecDepth 4096 in
private lemma d2944_m2790 : doneAt 2944 (-2790) :=
  link 2944 (-2790) 128 (-2534) (by decide) d3072_m2534

set_option maxRecDepth 4096 in
private lemma d2816_p397 : doneAt 2816 (397) :=
  link 2816 (397) 128 (-2790) (by decide) d2944_m2790

set_option maxRecDepth 4096 in
private lemma d2816_p239 : doneAt 2816 (239) :=
  link 2816 (239) 128 (-1155) (by decide) d2944_m1155

set_option maxRecDepth 4096 in
private lemma d2816_m429 : doneAt 2816 (-429) :=
  link 2816 (-429) 128 (269) (by decide) d2944_p269

set_option maxRecDepth 4096 in
private lemma d2816_m1504 : doneAt 2816 (-1504) :=
  link 2816 (-1504) 128 (-1159) (by decide) d2944_m1159

set_option maxRecDepth 4096 in
private lemma d2816_m1885 : doneAt 2816 (-1885) :=
  link 2816 (-1885) 128 (-1629) (by decide) d2944_m1629

set_option maxRecDepth 4096 in
private lemma d2688_p825 : doneAt 2688 (825) :=
  link 2688 (825) 128 (239) (by decide) d2816_p239

set_option maxRecDepth 4096 in
private lemma d2688_m471 : doneAt 2688 (-471) :=
  link 2688 (-471) 128 (-429) (by decide) d2816_m429

set_option maxRecDepth 4096 in
private lemma d2688_m706 : doneAt 2688 (-706) :=
  link 2688 (-706) 128 (397) (by decide) d2816_p397

set_option maxRecDepth 4096 in
private lemma d2688_m1760 : doneAt 2688 (-1760) :=
  link 2688 (-1760) 128 (-1504) (by decide) d2816_m1504

set_option maxRecDepth 4096 in
private lemma d2688_m2141 : doneAt 2688 (-2141) :=
  link 2688 (-2141) 128 (-1885) (by decide) d2816_m1885

set_option maxRecDepth 4096 in
private lemma d2560_p1102 : doneAt 2560 (1102) :=
  link 2560 (1102) 128 (825) (by decide) d2688_p825

set_option maxRecDepth 4096 in
private lemma d2560_p507 : doneAt 2560 (507) :=
  link 2560 (507) 128 (-706) (by decide) d2688_m706

set_option maxRecDepth 4096 in
private lemma d2560_m988 : doneAt 2560 (-988) :=
  link 2560 (-988) 128 (-471) (by decide) d2688_m471

set_option maxRecDepth 4096 in
private lemma d2560_m2016 : doneAt 2560 (-2016) :=
  link 2560 (-2016) 128 (-1760) (by decide) d2688_m1760

set_option maxRecDepth 4096 in
private lemma d2560_m2397 : doneAt 2560 (-2397) :=
  link 2560 (-2397) 128 (-2141) (by decide) d2688_m2141

set_option maxRecDepth 4096 in
private lemma d2432_p1301 : doneAt 2432 (1301) :=
  link 2432 (1301) 128 (1102) (by decide) d2560_p1102

set_option maxRecDepth 4096 in
private lemma d2432_p741 : doneAt 2432 (741) :=
  link 2432 (741) 128 (507) (by decide) d2560_p507

set_option maxRecDepth 4096 in
private lemma d2432_p516 : doneAt 2432 (516) :=
  link 2432 (516) 113 (0) (by decide) (closeAt 2545)

set_option maxRecDepth 4096 in
private lemma d2432_m15 : doneAt 2432 (-15) :=
  link 2432 (-15) 128 (-2397) (by decide) d2560_m2397

set_option maxRecDepth 4096 in
private lemma d2432_m1327 : doneAt 2432 (-1327) :=
  link 2432 (-1327) 128 (-988) (by decide) d2560_m988

set_option maxRecDepth 4096 in
private lemma d2432_m2272 : doneAt 2432 (-2272) :=
  link 2432 (-2272) 128 (-2016) (by decide) d2560_m2016

set_option maxRecDepth 4096 in
private lemma d2304_p1429 : doneAt 2304 (1429) :=
  link 2304 (1429) 128 (1301) (by decide) d2432_p1301

set_option maxRecDepth 4096 in
private lemma d2304_p875 : doneAt 2304 (875) :=
  link 2304 (875) 128 (516) (by decide) d2432_p516

set_option maxRecDepth 4096 in
private lemma d2304_p609 : doneAt 2304 (609) :=
  link 2304 (609) 128 (741) (by decide) d2432_p741

set_option maxRecDepth 4096 in
private lemma d2304_p560 : doneAt 2304 (560) :=
  link 2304 (560) 128 (-2272) (by decide) d2432_m2272

set_option maxRecDepth 4096 in
private lemma d2304_m669 : doneAt 2304 (-669) :=
  link 2304 (-669) 128 (-15) (by decide) d2432_m15

set_option maxRecDepth 4096 in
private lemma d2304_m1583 : doneAt 2304 (-1583) :=
  link 2304 (-1583) 128 (-1327) (by decide) d2432_m1327

set_option maxRecDepth 4096 in
private lemma d2176_p1557 : doneAt 2176 (1557) :=
  link 2176 (1557) 128 (1429) (by decide) d2304_p1429

set_option maxRecDepth 4096 in
private lemma d2176_p641 : doneAt 2176 (641) :=
  link 2176 (641) 128 (-669) (by decide) d2304_m669

set_option maxRecDepth 4096 in
private lemma d2176_p511 : doneAt 2176 (511) :=
  link 2176 (511) 128 (560) (by decide) d2304_p560

set_option maxRecDepth 4096 in
private lemma d2176_m54 : doneAt 2176 (-54) :=
  link 2176 (-54) 128 (875) (by decide) d2304_p875

set_option maxRecDepth 4096 in
private lemma d2176_m331 : doneAt 2176 (-331) :=
  link 2176 (-331) 128 (609) (by decide) d2304_p609

set_option maxRecDepth 4096 in
private lemma d2176_m1839 : doneAt 2176 (-1839) :=
  link 2176 (-1839) 128 (-1583) (by decide) d2304_m1583

set_option maxRecDepth 4096 in
private lemma d2048_p1685 : doneAt 2048 (1685) :=
  link 2048 (1685) 128 (1557) (by decide) d2176_p1557

set_option maxRecDepth 4096 in
private lemma d2048_p922 : doneAt 2048 (922) :=
  link 2048 (922) 128 (641) (by decide) d2176_p641

set_option maxRecDepth 4096 in
private lemma d2048_p221 : doneAt 2048 (221) :=
  link 2048 (221) 128 (-1839) (by decide) d2176_m1839

set_option maxRecDepth 4096 in
private lemma d2048_p130 : doneAt 2048 (130) :=
  link 2048 (130) 128 (511) (by decide) d2176_p511

set_option maxRecDepth 4096 in
private lemma d2048_m494 : doneAt 2048 (-494) :=
  link 2048 (-494) 128 (-331) (by decide) d2176_m331

set_option maxRecDepth 4096 in
private lemma d2048_m558 : doneAt 2048 (-558) :=
  link 2048 (-558) 128 (-54) (by decide) d2176_m54

set_option maxRecDepth 4096 in
private lemma d1920_p1813 : doneAt 1920 (1813) :=
  link 1920 (1813) 128 (1685) (by decide) d2048_p1685

set_option maxRecDepth 4096 in
private lemma d1920_p1091 : doneAt 1920 (1091) :=
  link 1920 (1091) 128 (922) (by decide) d2048_p922

set_option maxRecDepth 4096 in
private lemma d1920_p695 : doneAt 1920 (695) :=
  link 1920 (695) 128 (221) (by decide) d2048_p221

set_option maxRecDepth 4096 in
private lemma d1920_p586 : doneAt 1920 (586) :=
  link 1920 (586) 128 (-558) (by decide) d2048_m558

set_option maxRecDepth 4096 in
private lemma d1920_m107 : doneAt 1920 (-107) :=
  link 1920 (-107) 20 (0) (by decide) (closeAt 1940)

set_option maxRecDepth 4096 in
private lemma d1920_m273 : doneAt 1920 (-273) :=
  link 1920 (-273) 128 (130) (by decide) d2048_p130

set_option maxRecDepth 4096 in
private lemma d1920_m482 : doneAt 1920 (-482) :=
  link 1920 (-482) 128 (-494) (by decide) d2048_m494

set_option maxRecDepth 4096 in
private lemma d1792_p1219 : doneAt 1792 (1219) :=
  link 1792 (1219) 128 (1091) (by decide) d1920_p1091

set_option maxRecDepth 4096 in
private lemma d1792_p929 : doneAt 1792 (929) :=
  link 1792 (929) 128 (695) (by decide) d1920_p695

set_option maxRecDepth 4096 in
private lemma d1792_p858 : doneAt 1792 (858) :=
  link 1792 (858) 128 (586) (by decide) d1920_p586

set_option maxRecDepth 4096 in
private lemma d1792_p464 : doneAt 1792 (464) :=
  link 1792 (464) 128 (-107) (by decide) d1920_m107

set_option maxRecDepth 4096 in
private lemma d1792_p418 : doneAt 1792 (418) :=
  link 1792 (418) 128 (1813) (by decide) d1920_p1813

set_option maxRecDepth 4096 in
private lemma d1792_p384 : doneAt 1792 (384) :=
  link 1792 (384) 128 (-273) (by decide) d1920_m273

set_option maxRecDepth 4096 in
private lemma d1792_m900 : doneAt 1792 (-900) :=
  link 1792 (-900) 128 (-482) (by decide) d1920_m482

set_option maxRecDepth 4096 in
private lemma d1664_p1347 : doneAt 1664 (1347) :=
  link 1664 (1347) 128 (1219) (by decide) d1792_p1219

set_option maxRecDepth 4096 in
private lemma d1664_p1057 : doneAt 1664 (1057) :=
  link 1664 (1057) 128 (929) (by decide) d1792_p929

set_option maxRecDepth 4096 in
private lemma d1664_p1001 : doneAt 1664 (1001) :=
  link 1664 (1001) 128 (858) (by decide) d1792_p858

set_option maxRecDepth 4096 in
private lemma d1664_p760 : doneAt 1664 (760) :=
  link 1664 (760) 128 (464) (by decide) d1792_p464

set_option maxRecDepth 4096 in
private lemma d1664_p714 : doneAt 1664 (714) :=
  link 1664 (714) 128 (384) (by decide) d1792_p384

set_option maxRecDepth 4096 in
private lemma d1664_p378 : doneAt 1664 (378) :=
  link 1664 (378) 104 (0) (by decide) (closeAt 1768)

set_option maxRecDepth 4096 in
private lemma d1664_p272 : doneAt 1664 (272) :=
  link 1664 (272) 93 (0) (by decide) (closeAt 1757)

set_option maxRecDepth 4096 in
private lemma d1664_m507 : doneAt 1664 (-507) :=
  link 1664 (-507) 128 (418) (by decide) d1792_p418

set_option maxRecDepth 4096 in
private lemma d1664_m1156 : doneAt 1664 (-1156) :=
  link 1664 (-1156) 128 (-900) (by decide) d1792_m900

set_option maxRecDepth 4096 in
private lemma d1536_p1475 : doneAt 1536 (1475) :=
  link 1536 (1475) 128 (1347) (by decide) d1664_p1347

set_option maxRecDepth 4096 in
private lemma d1536_p1185 : doneAt 1536 (1185) :=
  link 1536 (1185) 128 (1057) (by decide) d1664_p1057

set_option maxRecDepth 4096 in
private lemma d1536_p1129 : doneAt 1536 (1129) :=
  link 1536 (1129) 128 (1001) (by decide) d1664_p1001

set_option maxRecDepth 4096 in
private lemma d1536_p917 : doneAt 1536 (917) :=
  link 1536 (917) 128 (760) (by decide) d1664_p760

set_option maxRecDepth 4096 in
private lemma d1536_p889 : doneAt 1536 (889) :=
  link 1536 (889) 128 (714) (by decide) d1664_p714

set_option maxRecDepth 4096 in
private lemma d1536_p563 : doneAt 1536 (563) :=
  link 1536 (563) 128 (378) (by decide) d1664_p378

set_option maxRecDepth 4096 in
private lemma d1536_p193 : doneAt 1536 (193) :=
  link 1536 (193) 128 (272) (by decide) d1664_p272

set_option maxRecDepth 4096 in
private lemma d1536_m277 : doneAt 1536 (-277) :=
  link 1536 (-277) 128 (-507) (by decide) d1664_m507

set_option maxRecDepth 4096 in
private lemma d1536_m1412 : doneAt 1536 (-1412) :=
  link 1536 (-1412) 128 (-1156) (by decide) d1664_m1156

set_option maxRecDepth 4096 in
private lemma d1408_p1313 : doneAt 1408 (1313) :=
  link 1408 (1313) 128 (1185) (by decide) d1536_p1185

set_option maxRecDepth 4096 in
private lemma d1408_p1257 : doneAt 1408 (1257) :=
  link 1408 (1257) 128 (1129) (by decide) d1536_p1129

set_option maxRecDepth 4096 in
private lemma d1408_p1045 : doneAt 1408 (1045) :=
  link 1408 (1045) 128 (917) (by decide) d1536_p917

set_option maxRecDepth 4096 in
private lemma d1408_p1017 : doneAt 1408 (1017) :=
  link 1408 (1017) 128 (889) (by decide) d1536_p889

set_option maxRecDepth 4096 in
private lemma d1408_p773 : doneAt 1408 (773) :=
  link 1408 (773) 128 (563) (by decide) d1536_p563

set_option maxRecDepth 4096 in
private lemma d1408_p592 : doneAt 1408 (592) :=
  link 1408 (592) 128 (193) (by decide) d1536_p193

set_option maxRecDepth 4096 in
private lemma d1408_p295 : doneAt 1408 (295) :=
  link 1408 (295) 128 (-277) (by decide) d1536_m277

set_option maxRecDepth 4096 in
private lemma d1408_p229 : doneAt 1408 (229) :=
  link 1408 (229) 128 (1475) (by decide) d1536_p1475

set_option maxRecDepth 4096 in
private lemma d1408_m460 : doneAt 1408 (-460) :=
  link 1408 (-460) 128 (-1412) (by decide) d1536_m1412

set_option maxRecDepth 4096 in
private lemma d1280_p1173 : doneAt 1280 (1173) :=
  link 1280 (1173) 128 (1045) (by decide) d1408_p1045

set_option maxRecDepth 4096 in
private lemma d1280_p1145 : doneAt 1280 (1145) :=
  link 1280 (1145) 128 (1017) (by decide) d1408_p1017

set_option maxRecDepth 4096 in
private lemma d1280_p901 : doneAt 1280 (901) :=
  link 1280 (901) 128 (773) (by decide) d1408_p773

set_option maxRecDepth 4096 in
private lemma d1280_p765 : doneAt 1280 (765) :=
  link 1280 (765) 128 (592) (by decide) d1408_p592

set_option maxRecDepth 4096 in
private lemma d1280_p612 : doneAt 1280 (612) :=
  link 1280 (612) 128 (295) (by decide) d1408_p295

set_option maxRecDepth 4096 in
private lemma d1280_p110 : doneAt 1280 (110) :=
  link 1280 (110) 128 (229) (by decide) d1408_p229

set_option maxRecDepth 4096 in
private lemma d1280_p72 : doneAt 1280 (72) :=
  link 1280 (72) 128 (1313) (by decide) d1408_p1313

set_option maxRecDepth 4096 in
private lemma d1280_p25 : doneAt 1280 (25) :=
  link 1280 (25) 128 (1257) (by decide) d1408_p1257

set_option maxRecDepth 4096 in
private lemma d1280_m787 : doneAt 1280 (-787) :=
  link 1280 (-787) 128 (-460) (by decide) d1408_m460

set_option maxRecDepth 4096 in
private lemma d1152_p1029 : doneAt 1152 (1029) :=
  link 1152 (1029) 128 (901) (by decide) d1280_p901

set_option maxRecDepth 4096 in
private lemma d1152_p893 : doneAt 1152 (893) :=
  link 1152 (893) 128 (765) (by decide) d1280_p765

set_option maxRecDepth 4096 in
private lemma d1152_p751 : doneAt 1152 (751) :=
  link 1152 (751) 128 (612) (by decide) d1280_p612

set_option maxRecDepth 4096 in
private lemma d1152_p341 : doneAt 1152 (341) :=
  link 1152 (341) 128 (1173) (by decide) d1280_p1173

set_option maxRecDepth 4096 in
private lemma d1152_p323 : doneAt 1152 (323) :=
  link 1152 (323) 128 (25) (by decide) d1280_p25

set_option maxRecDepth 4096 in
private lemma d1152_p217 : doneAt 1152 (217) :=
  link 1152 (217) 92 (0) (by decide) (closeAt 1244)

set_option maxRecDepth 4096 in
private lemma d1152_m129 : doneAt 1152 (-129) :=
  link 1152 (-129) 128 (110) (by decide) d1280_p110

set_option maxRecDepth 4096 in
private lemma d1152_m368 : doneAt 1152 (-368) :=
  link 1152 (-368) 128 (72) (by decide) d1280_p72

set_option maxRecDepth 4096 in
private lemma d1152_m388 : doneAt 1152 (-388) :=
  link 1152 (-388) 128 (1145) (by decide) d1280_p1145

set_option maxRecDepth 4096 in
private lemma d1152_m1043 : doneAt 1152 (-1043) :=
  link 1152 (-1043) 128 (-787) (by decide) d1280_m787

set_option maxRecDepth 4096 in
private lemma d1024_p1021 : doneAt 1024 (1021) :=
  link 1024 (1021) 128 (893) (by decide) d1152_p893

set_option maxRecDepth 4096 in
private lemma d1024_p879 : doneAt 1024 (879) :=
  link 1024 (879) 128 (751) (by decide) d1152_p751

set_option maxRecDepth 4096 in
private lemma d1024_p563 : doneAt 1024 (563) :=
  link 1024 (563) 128 (323) (by decide) d1152_p323

set_option maxRecDepth 4096 in
private lemma d1024_p113 : doneAt 1024 (113) :=
  link 1024 (113) 128 (-129) (by decide) d1152_m129

set_option maxRecDepth 4096 in
private lemma d1024_m140 : doneAt 1024 (-140) :=
  link 1024 (-140) 128 (217) (by decide) d1152_p217

set_option maxRecDepth 4096 in
private lemma d1024_m194 : doneAt 1024 (-194) :=
  link 1024 (-194) 128 (-388) (by decide) d1152_m388

set_option maxRecDepth 4096 in
private lemma d1024_m236 : doneAt 1024 (-236) :=
  link 1024 (-236) 128 (1029) (by decide) d1152_p1029

set_option maxRecDepth 4096 in
private lemma d1024_m266 : doneAt 1024 (-266) :=
  link 1024 (-266) 128 (341) (by decide) d1152_p341

set_option maxRecDepth 4096 in
private lemma d1024_m273 : doneAt 1024 (-273) :=
  link 1024 (-273) 128 (-368) (by decide) d1152_m368

set_option maxRecDepth 4096 in
private lemma d1024_m468 : doneAt 1024 (-468) :=
  link 1024 (-468) 128 (-1043) (by decide) d1152_m1043

set_option maxRecDepth 4096 in
private lemma d896_p691 : doneAt 896 (691) :=
  link 896 (691) 128 (563) (by decide) d1024_p563

set_option maxRecDepth 4096 in
private lemma d896_p465 : doneAt 896 (465) :=
  link 896 (465) 128 (113) (by decide) d1024_p113

set_option maxRecDepth 4096 in
private lemma d896_p446 : doneAt 896 (446) :=
  link 896 (446) 128 (1021) (by decide) d1024_p1021

set_option maxRecDepth 4096 in
private lemma d896_p430 : doneAt 896 (430) :=
  link 896 (430) 128 (-140) (by decide) d1024_m140

set_option maxRecDepth 4096 in
private lemma d896_p376 : doneAt 896 (376) :=
  link 896 (376) 128 (-273) (by decide) d1024_m273

set_option maxRecDepth 4096 in
private lemma d896_p326 : doneAt 896 (326) :=
  link 896 (326) 128 (-236) (by decide) d1024_m236

set_option maxRecDepth 4096 in
private lemma d896_p272 : doneAt 896 (272) :=
  link 896 (272) 128 (879) (by decide) d1024_p879

set_option maxRecDepth 4096 in
private lemma d896_p101 : doneAt 896 (101) :=
  link 896 (101) 7 (0) (by decide) (closeAt 903)

set_option maxRecDepth 4096 in
private lemma d896_m44 : doneAt 896 (-44) :=
  link 896 (-44) 128 (-468) (by decide) d1024_m468

set_option maxRecDepth 4096 in
private lemma d896_m571 : doneAt 896 (-571) :=
  link 896 (-571) 128 (-194) (by decide) d1024_m194

set_option maxRecDepth 4096 in
private lemma d896_m604 : doneAt 896 (-604) :=
  link 896 (-604) 128 (-266) (by decide) d1024_m266

set_option maxRecDepth 4096 in
private lemma d768_p593 : doneAt 768 (593) :=
  link 768 (593) 128 (465) (by decide) d896_p465

set_option maxRecDepth 4096 in
private lemma d768_p575 : doneAt 768 (575) :=
  link 768 (575) 128 (446) (by decide) d896_p446

set_option maxRecDepth 4096 in
private lemma d768_p565 : doneAt 768 (565) :=
  link 768 (565) 128 (430) (by decide) d896_p430

set_option maxRecDepth 4096 in
private lemma d768_p503 : doneAt 768 (503) :=
  link 768 (503) 128 (326) (by decide) d896_p326

set_option maxRecDepth 4096 in
private lemma d768_p475 : doneAt 768 (475) :=
  link 768 (475) 128 (272) (by decide) d896_p272

set_option maxRecDepth 4096 in
private lemma d768_p370 : doneAt 768 (370) :=
  link 768 (370) 128 (376) (by decide) d896_p376

set_option maxRecDepth 4096 in
private lemma d768_p143 : doneAt 768 (143) :=
  link 768 (143) 128 (-571) (by decide) d896_m571

set_option maxRecDepth 4096 in
private lemma d768_p7 : doneAt 768 (7) :=
  link 768 (7) 128 (691) (by decide) d896_p691

set_option maxRecDepth 4096 in
private lemma d768_m43 : doneAt 768 (-43) :=
  link 768 (-43) 128 (-44) (by decide) d896_m44

set_option maxRecDepth 4096 in
private lemma d768_m220 : doneAt 768 (-220) :=
  link 768 (-220) 128 (-604) (by decide) d896_m604

set_option maxRecDepth 4096 in
private lemma d768_m265 : doneAt 768 (-265) :=
  link 768 (-265) 128 (101) (by decide) d896_p101

set_option maxRecDepth 4096 in
private lemma d640_p631 : doneAt 640 (631) :=
  link 640 (631) 128 (503) (by decide) d768_p503

set_option maxRecDepth 4096 in
private lemma d640_p603 : doneAt 640 (603) :=
  link 640 (603) 128 (475) (by decide) d768_p475

set_option maxRecDepth 4096 in
private lemma d640_p393 : doneAt 640 (393) :=
  link 640 (393) 128 (143) (by decide) d768_p143

set_option maxRecDepth 4096 in
private lemma d640_p345 : doneAt 640 (345) :=
  link 640 (345) 128 (370) (by decide) d768_p370

set_option maxRecDepth 4096 in
private lemma d640_p77 : doneAt 640 (77) :=
  link 640 (77) 128 (7) (by decide) d768_p7

set_option maxRecDepth 4096 in
private lemma d640_p76 : doneAt 640 (76) :=
  link 640 (76) 76 (0) (by decide) (closeAt 716)

set_option maxRecDepth 4096 in
private lemma d640_p50 : doneAt 640 (50) :=
  link 640 (50) 128 (565) (by decide) d768_p565

set_option maxRecDepth 4096 in
private lemma d640_p46 : doneAt 640 (46) :=
  link 640 (46) 128 (593) (by decide) d768_p593

set_option maxRecDepth 4096 in
private lemma d640_m80 : doneAt 640 (-80) :=
  link 640 (-80) 128 (575) (by decide) d768_p575

set_option maxRecDepth 4096 in
private lemma d640_m138 : doneAt 640 (-138) :=
  link 640 (-138) 128 (-220) (by decide) d768_m220

set_option maxRecDepth 4096 in
private lemma d640_m465 : doneAt 640 (-465) :=
  link 640 (-465) 128 (-43) (by decide) d768_m43

set_option maxRecDepth 4096 in
private lemma d640_m555 : doneAt 640 (-555) :=
  link 640 (-555) 128 (-265) (by decide) d768_m265

set_option maxRecDepth 4096 in
private lemma d512_p473 : doneAt 512 (473) :=
  link 512 (473) 128 (345) (by decide) d640_p345

set_option maxRecDepth 4096 in
private lemma d512_p321 : doneAt 512 (321) :=
  link 512 (321) 128 (46) (by decide) d640_p46

set_option maxRecDepth 4096 in
private lemma d512_p305 : doneAt 512 (305) :=
  link 512 (305) 114 (0) (by decide) (closeAt 626)

set_option maxRecDepth 4096 in
private lemma d512_p222 : doneAt 512 (222) :=
  link 512 (222) 128 (603) (by decide) d640_p603

set_option maxRecDepth 4096 in
private lemma d512_p61 : doneAt 512 (61) :=
  link 512 (61) 128 (76) (by decide) d640_p76

set_option maxRecDepth 4096 in
private lemma d512_m29 : doneAt 512 (-29) :=
  link 512 (-29) 128 (393) (by decide) d640_p393

set_option maxRecDepth 4096 in
private lemma d512_m60 : doneAt 512 (-60) :=
  link 512 (-60) 128 (-555) (by decide) d640_m555

set_option maxRecDepth 4096 in
private lemma d512_m80 : doneAt 512 (-80) :=
  link 512 (-80) 128 (631) (by decide) d640_p631

set_option maxRecDepth 4096 in
private lemma d512_m103 : doneAt 512 (-103) :=
  link 512 (-103) 128 (77) (by decide) d640_p77

set_option maxRecDepth 4096 in
private lemma d512_m292 : doneAt 512 (-292) :=
  link 512 (-292) 128 (-465) (by decide) d640_m465

set_option maxRecDepth 4096 in
private lemma d512_m415 : doneAt 512 (-415) :=
  link 512 (-415) 128 (50) (by decide) d640_p50

set_option maxRecDepth 4096 in
private lemma d512_m439 : doneAt 512 (-439) :=
  link 512 (-439) 128 (-80) (by decide) d640_m80

set_option maxRecDepth 4096 in
private lemma d512_m460 : doneAt 512 (-460) :=
  link 512 (-460) 128 (-138) (by decide) d640_m138

set_option maxRecDepth 4096 in
private lemma d384_p279 : doneAt 384 (279) :=
  link 384 (279) 128 (-29) (by decide) d512_m29

set_option maxRecDepth 4096 in
private lemma d384_p265 : doneAt 384 (265) :=
  link 384 (265) 128 (-103) (by decide) d512_m103

set_option maxRecDepth 4096 in
private lemma d384_p247 : doneAt 384 (247) :=
  link 384 (247) 128 (222) (by decide) d512_p222

set_option maxRecDepth 4096 in
private lemma d384_p133 : doneAt 384 (133) :=
  link 384 (133) 128 (-292) (by decide) d512_m292

set_option maxRecDepth 4096 in
private lemma d384_p45 : doneAt 384 (45) :=
  link 384 (45) 128 (305) (by decide) d512_p305

set_option maxRecDepth 4096 in
private lemma d384_p22 : doneAt 384 (22) :=
  link 384 (22) 128 (61) (by decide) d512_p61

set_option maxRecDepth 4096 in
private lemma d384_p16 : doneAt 384 (16) :=
  link 384 (16) 128 (-60) (by decide) d512_m60

set_option maxRecDepth 4096 in
private lemma d384_m10 : doneAt 384 (-10) :=
  link 384 (-10) 128 (-80) (by decide) d512_m80

set_option maxRecDepth 4096 in
private lemma d384_m79 : doneAt 384 (-79) :=
  link 384 (-79) 128 (-439) (by decide) d512_m439

set_option maxRecDepth 4096 in
private lemma d384_m113 : doneAt 384 (-113) :=
  link 384 (-113) 16 (0) (by decide) (closeAt 400)

set_option maxRecDepth 4096 in
private lemma d384_m137 : doneAt 384 (-137) :=
  link 384 (-137) 128 (-415) (by decide) d512_m415

set_option maxRecDepth 4096 in
private lemma d384_m166 : doneAt 384 (-166) :=
  link 384 (-166) 128 (321) (by decide) d512_p321

set_option maxRecDepth 4096 in
private lemma d384_m278 : doneAt 384 (-278) :=
  link 384 (-278) 128 (473) (by decide) d512_p473

set_option maxRecDepth 4096 in
private lemma d384_m350 : doneAt 384 (-350) :=
  link 384 (-350) 128 (-460) (by decide) d512_m460

set_option maxRecDepth 4096 in
private lemma d256_p249 : doneAt 256 (249) :=
  link 256 (249) 128 (-10) (by decide) d384_m10

set_option maxRecDepth 4096 in
private lemma d256_p225 : doneAt 256 (225) :=
  link 256 (225) 128 (22) (by decide) d384_p22

set_option maxRecDepth 4096 in
private lemma d256_p181 : doneAt 256 (181) :=
  link 256 (181) 128 (16) (by decide) d384_p16

set_option maxRecDepth 4096 in
private lemma d256_p139 : doneAt 256 (139) :=
  link 256 (139) 100 (0) (by decide) (closeAt 356)

set_option maxRecDepth 4096 in
private lemma d256_p116 : doneAt 256 (116) :=
  link 256 (116) 128 (-79) (by decide) d384_m79

set_option maxRecDepth 4096 in
private lemma d256_p101 : doneAt 256 (101) :=
  link 256 (101) 128 (133) (by decide) d384_p133

set_option maxRecDepth 4096 in
private lemma d256_p96 : doneAt 256 (96) :=
  link 256 (96) 128 (265) (by decide) d384_p265

set_option maxRecDepth 4096 in
private lemma d256_p78 : doneAt 256 (78) :=
  link 256 (78) 128 (247) (by decide) d384_p247

set_option maxRecDepth 4096 in
private lemma d256_p69 : doneAt 256 (69) :=
  link 256 (69) 66 (0) (by decide) (closeAt 322)

set_option maxRecDepth 4096 in
private lemma d256_p8 : doneAt 256 (8) :=
  link 256 (8) 128 (-166) (by decide) d384_m166

set_option maxRecDepth 4096 in
private lemma d256_m18 : doneAt 256 (-18) :=
  link 256 (-18) 29 (0) (by decide) (closeAt 285)

set_option maxRecDepth 4096 in
private lemma d256_m34 : doneAt 256 (-34) :=
  link 256 (-34) 128 (-137) (by decide) d384_m137

set_option maxRecDepth 4096 in
private lemma d256_m40 : doneAt 256 (-40) :=
  link 256 (-40) 128 (45) (by decide) d384_p45

set_option maxRecDepth 4096 in
private lemma d256_m60 : doneAt 256 (-60) :=
  link 256 (-60) 128 (-350) (by decide) d384_m350

set_option maxRecDepth 4096 in
private lemma d256_m105 : doneAt 256 (-105) :=
  link 256 (-105) 128 (-166) (by decide) d384_m166

set_option maxRecDepth 4096 in
private lemma d256_m147 : doneAt 256 (-147) :=
  link 256 (-147) 128 (-113) (by decide) d384_m113

set_option maxRecDepth 4096 in
private lemma d256_m156 : doneAt 256 (-156) :=
  link 256 (-156) 128 (-278) (by decide) d384_m278

set_option maxRecDepth 4096 in
private lemma d256_m213 : doneAt 256 (-213) :=
  link 256 (-213) 128 (279) (by decide) d384_p279

set_option maxRecDepth 4096 in
private lemma d128_p125 : doneAt 128 (125) :=
  link 128 (125) 128 (225) (by decide) d256_p225

set_option maxRecDepth 4096 in
private lemma d128_p95 : doneAt 128 (95) :=
  link 128 (95) 42 (0) (by decide) (closeAt 170)

set_option maxRecDepth 4096 in
private lemma d128_p89 : doneAt 128 (89) :=
  link 128 (89) 128 (96) (by decide) d256_p96

set_option maxRecDepth 4096 in
private lemma d128_p81 : doneAt 128 (81) :=
  link 128 (81) 128 (-34) (by decide) d256_m34

set_option maxRecDepth 4096 in
private lemma d128_p75 : doneAt 128 (75) :=
  link 128 (75) 101 (0) (by decide) (closeAt 229)

set_option maxRecDepth 4096 in
private lemma d128_p71 : doneAt 128 (71) :=
  link 128 (71) 99 (0) (by decide) (closeAt 227)

set_option maxRecDepth 4096 in
private lemma d128_p69 : doneAt 128 (69) :=
  link 128 (69) 128 (69) (by decide) d256_p69

set_option maxRecDepth 4096 in
private lemma d128_p67 : doneAt 128 (67) :=
  link 128 (67) 128 (-40) (by decide) d256_m40

set_option maxRecDepth 4096 in
private lemma d128_p65 : doneAt 128 (65) :=
  link 128 (65) 128 (101) (by decide) d256_p101

set_option maxRecDepth 4096 in
private lemma d128_p62 : doneAt 128 (62) :=
  link 128 (62) 128 (8) (by decide) d256_p8

set_option maxRecDepth 4096 in
private lemma d128_p60 : doneAt 128 (60) :=
  link 128 (60) 128 (-18) (by decide) d256_m18

set_option maxRecDepth 4096 in
private lemma d128_p59 : doneAt 128 (59) :=
  link 128 (59) 32 (0) (by decide) (closeAt 160)

set_option maxRecDepth 4096 in
private lemma d128_p56 : doneAt 128 (56) :=
  link 128 (56) 128 (139) (by decide) d256_p139

set_option maxRecDepth 4096 in
private lemma d128_p52 : doneAt 128 (52) :=
  link 128 (52) 128 (-34) (by decide) d256_m34

set_option maxRecDepth 4096 in
private lemma d128_p49 : doneAt 128 (49) :=
  link 128 (49) 47 (0) (by decide) (closeAt 175)

set_option maxRecDepth 4096 in
private lemma d128_p46 : doneAt 128 (46) :=
  link 128 (46) 17 (0) (by decide) (closeAt 145)

set_option maxRecDepth 4096 in
private lemma d128_p42 : doneAt 128 (42) :=
  link 128 (42) 128 (139) (by decide) d256_p139

set_option maxRecDepth 4096 in
private lemma d128_p40 : doneAt 128 (40) :=
  link 128 (40) 128 (181) (by decide) d256_p181

set_option maxRecDepth 4096 in
private lemma d128_p38 : doneAt 128 (38) :=
  link 128 (38) 128 (-60) (by decide) d256_m60

set_option maxRecDepth 4096 in
private lemma d128_p33 : doneAt 128 (33) :=
  link 128 (33) 7 (0) (by decide) (closeAt 135)

set_option maxRecDepth 4096 in
private lemma d128_p27 : doneAt 128 (27) :=
  link 128 (27) 128 (-213) (by decide) d256_m213

set_option maxRecDepth 4096 in
private lemma d128_p23 : doneAt 128 (23) :=
  link 128 (23) 3 (0) (by decide) (closeAt 131)

set_option maxRecDepth 4096 in
private lemma d128_p21 : doneAt 128 (21) :=
  link 128 (21) 128 (116) (by decide) d256_p116

set_option maxRecDepth 4096 in
private lemma d128_p20 : doneAt 128 (20) :=
  link 128 (20) 128 (-105) (by decide) d256_m105

set_option maxRecDepth 4096 in
private lemma d128_p19 : doneAt 128 (19) :=
  link 128 (19) 128 (249) (by decide) d256_p249

set_option maxRecDepth 4096 in
private lemma d128_p15 : doneAt 128 (15) :=
  link 128 (15) 128 (-147) (by decide) d256_m147

set_option maxRecDepth 4096 in
private lemma d128_p11 : doneAt 128 (11) :=
  link 128 (11) 1 (0) (by decide) (closeAt 129)

set_option maxRecDepth 4096 in
private lemma d128_p5 : doneAt 128 (5) :=
  link 128 (5) 128 (69) (by decide) d256_p69

set_option maxRecDepth 4096 in
private lemma d128_m1 : doneAt 128 (-1) :=
  link 128 (-1) 75 (0) (by decide) (closeAt 203)

set_option maxRecDepth 4096 in
private lemma d128_m3 : doneAt 128 (-3) :=
  link 128 (-3) 86 (0) (by decide) (closeAt 214)

set_option maxRecDepth 4096 in
private lemma d128_m13 : doneAt 128 (-13) :=
  link 128 (-13) 128 (-34) (by decide) d256_m34

set_option maxRecDepth 4096 in
private lemma d128_m28 : doneAt 128 (-28) :=
  link 128 (-28) 128 (139) (by decide) d256_p139

set_option maxRecDepth 4096 in
private lemma d128_m33 : doneAt 128 (-33) :=
  link 128 (-33) 31 (0) (by decide) (closeAt 159)

set_option maxRecDepth 4096 in
private lemma d128_m36 : doneAt 128 (-36) :=
  link 128 (-36) 21 (0) (by decide) (closeAt 149)

set_option maxRecDepth 4096 in
private lemma d128_m44 : doneAt 128 (-44) :=
  link 128 (-44) 128 (-18) (by decide) d256_m18

set_option maxRecDepth 4096 in
private lemma d128_m56 : doneAt 128 (-56) :=
  link 128 (-56) 128 (-18) (by decide) d256_m18

set_option maxRecDepth 4096 in
private lemma d128_m76 : doneAt 128 (-76) :=
  link 128 (-76) 128 (8) (by decide) d256_p8

set_option maxRecDepth 4096 in
private lemma d128_m79 : doneAt 128 (-79) :=
  link 128 (-79) 23 (0) (by decide) (closeAt 151)

set_option maxRecDepth 4096 in
private lemma d128_m82 : doneAt 128 (-82) :=
  link 128 (-82) 128 (78) (by decide) d256_p78

set_option maxRecDepth 4096 in
private lemma d128_m97 : doneAt 128 (-97) :=
  link 128 (-97) 128 (-18) (by decide) d256_m18

set_option maxRecDepth 4096 in
private lemma d128_m121 : doneAt 128 (-121) :=
  link 128 (-121) 128 (-156) (by decide) d256_m156

set_option maxRecDepth 4096 in
private lemma d0_p100 : doneAt 0 (100) :=
  link 0 (100) 128 (71) (by decide) d128_p71

set_option maxRecDepth 4096 in
private lemma d0_p99 : doneAt 0 (99) :=
  link 0 (99) 128 (69) (by decide) d128_p69

set_option maxRecDepth 4096 in
private lemma d0_p98 : doneAt 0 (98) :=
  link 0 (98) 128 (67) (by decide) d128_p67

set_option maxRecDepth 4096 in
private lemma d0_p97 : doneAt 0 (97) :=
  link 0 (97) 128 (65) (by decide) d128_p65

set_option maxRecDepth 4096 in
private lemma d0_p96 : doneAt 0 (96) :=
  link 0 (96) 128 (62) (by decide) d128_p62

set_option maxRecDepth 4096 in
private lemma d0_p95 : doneAt 0 (95) :=
  link 0 (95) 128 (59) (by decide) d128_p59

set_option maxRecDepth 4096 in
private lemma d0_p94 : doneAt 0 (94) :=
  link 0 (94) 128 (56) (by decide) d128_p56

set_option maxRecDepth 4096 in
private lemma d0_p93 : doneAt 0 (93) :=
  link 0 (93) 128 (52) (by decide) d128_p52

set_option maxRecDepth 4096 in
private lemma d0_p92 : doneAt 0 (92) :=
  link 0 (92) 128 (49) (by decide) d128_p49

set_option maxRecDepth 4096 in
private lemma d0_p91 : doneAt 0 (91) :=
  link 0 (91) 128 (46) (by decide) d128_p46

set_option maxRecDepth 4096 in
private lemma d0_p90 : doneAt 0 (90) :=
  link 0 (90) 128 (42) (by decide) d128_p42

set_option maxRecDepth 4096 in
private lemma d0_p89 : doneAt 0 (89) :=
  link 0 (89) 128 (38) (by decide) d128_p38

set_option maxRecDepth 4096 in
private lemma d0_p88 : doneAt 0 (88) :=
  link 0 (88) 128 (33) (by decide) d128_p33

set_option maxRecDepth 4096 in
private lemma d0_p87 : doneAt 0 (87) :=
  link 0 (87) 128 (27) (by decide) d128_p27

set_option maxRecDepth 4096 in
private lemma d0_p86 : doneAt 0 (86) :=
  link 0 (86) 128 (20) (by decide) d128_p20

set_option maxRecDepth 4096 in
private lemma d0_p85 : doneAt 0 (85) :=
  link 0 (85) 128 (11) (by decide) d128_p11

set_option maxRecDepth 4096 in
private lemma d0_p84 : doneAt 0 (84) :=
  link 0 (84) 128 (-28) (by decide) d128_m28

set_option maxRecDepth 4096 in
private lemma d0_p83 : doneAt 0 (83) :=
  link 0 (83) 128 (60) (by decide) d128_p60

set_option maxRecDepth 4096 in
private lemma d0_p82 : doneAt 0 (82) :=
  link 0 (82) 128 (19) (by decide) d128_p19

set_option maxRecDepth 4096 in
private lemma d0_p81 : doneAt 0 (81) :=
  link 0 (81) 128 (0) (by decide) (closeAt 128)

set_option maxRecDepth 4096 in
private lemma d0_p80 : doneAt 0 (80) :=
  link 0 (80) 128 (-13) (by decide) d128_m13

set_option maxRecDepth 4096 in
private lemma d0_p79 : doneAt 0 (79) :=
  link 0 (79) 128 (-36) (by decide) d128_m36

set_option maxRecDepth 4096 in
private lemma d0_p78 : doneAt 0 (78) :=
  link 0 (78) 128 (-3) (by decide) d128_m3

set_option maxRecDepth 4096 in
private lemma d0_p77 : doneAt 0 (77) :=
  link 0 (77) 128 (-97) (by decide) d128_m97

set_option maxRecDepth 4096 in
private lemma d0_p76 : doneAt 0 (76) :=
  link 0 (76) 118 (0) (by decide) (closeAt 118)

set_option maxRecDepth 4096 in
private lemma d0_p75 : doneAt 0 (75) :=
  link 0 (75) 128 (-44) (by decide) d128_m44

set_option maxRecDepth 4096 in
private lemma d0_p74 : doneAt 0 (74) :=
  link 0 (74) 128 (-82) (by decide) d128_m82

set_option maxRecDepth 4096 in
private lemma d0_p73 : doneAt 0 (73) :=
  link 0 (73) 128 (95) (by decide) d128_p95

set_option maxRecDepth 4096 in
private lemma d0_p72 : doneAt 0 (72) :=
  link 0 (72) 109 (0) (by decide) (closeAt 109)

set_option maxRecDepth 4096 in
private lemma d0_p71 : doneAt 0 (71) :=
  link 0 (71) 128 (-79) (by decide) d128_m79

set_option maxRecDepth 4096 in
private lemma d0_p70 : doneAt 0 (70) :=
  link 0 (70) 128 (21) (by decide) d128_p21

set_option maxRecDepth 4096 in
private lemma d0_p69 : doneAt 0 (69) :=
  link 0 (69) 128 (89) (by decide) d128_p89

set_option maxRecDepth 4096 in
private lemma d0_p68 : doneAt 0 (68) :=
  link 0 (68) 128 (15) (by decide) d128_p15

set_option maxRecDepth 4096 in
private lemma d0_p67 : doneAt 0 (67) :=
  link 0 (67) 107 (0) (by decide) (closeAt 107)

set_option maxRecDepth 4096 in
private lemma d0_p66 : doneAt 0 (66) :=
  link 0 (66) 100 (0) (by decide) (closeAt 100)

set_option maxRecDepth 4096 in
private lemma d0_p65 : doneAt 0 (65) :=
  link 0 (65) 100 (0) (by decide) (closeAt 100)

set_option maxRecDepth 4096 in
private lemma d0_p64 : doneAt 0 (64) :=
  link 0 (64) 128 (125) (by decide) d128_p125

set_option maxRecDepth 4096 in
private lemma d0_p63 : doneAt 0 (63) :=
  link 0 (63) 128 (40) (by decide) d128_p40

set_option maxRecDepth 4096 in
private lemma d0_p62 : doneAt 0 (62) :=
  link 0 (62) 128 (40) (by decide) d128_p40

set_option maxRecDepth 4096 in
private lemma d0_p61 : doneAt 0 (61) :=
  link 0 (61) 128 (-76) (by decide) d128_m76

set_option maxRecDepth 4096 in
private lemma d0_p60 : doneAt 0 (60) :=
  link 0 (60) 99 (0) (by decide) (closeAt 99)

set_option maxRecDepth 4096 in
private lemma d0_p59 : doneAt 0 (59) :=
  link 0 (59) 128 (-121) (by decide) d128_m121

set_option maxRecDepth 4096 in
private lemma d0_p58 : doneAt 0 (58) :=
  link 0 (58) 128 (-76) (by decide) d128_m76

set_option maxRecDepth 4096 in
private lemma d0_p57 : doneAt 0 (57) :=
  link 0 (57) 128 (81) (by decide) d128_p81

set_option maxRecDepth 4096 in
private lemma d0_p56 : doneAt 0 (56) :=
  link 0 (56) 95 (0) (by decide) (closeAt 95)

set_option maxRecDepth 4096 in
private lemma d0_p55 : doneAt 0 (55) :=
  link 0 (55) 98 (0) (by decide) (closeAt 98)

set_option maxRecDepth 4096 in
private lemma d0_p54 : doneAt 0 (54) :=
  link 0 (54) 82 (0) (by decide) (closeAt 82)

set_option maxRecDepth 4096 in
private lemma d0_p53 : doneAt 0 (53) :=
  link 0 (53) 128 (49) (by decide) d128_p49

set_option maxRecDepth 4096 in
private lemma d0_p52 : doneAt 0 (52) :=
  link 0 (52) 128 (23) (by decide) d128_p23

set_option maxRecDepth 4096 in
private lemma d0_p51 : doneAt 0 (51) :=
  link 0 (51) 128 (-56) (by decide) d128_m56

set_option maxRecDepth 4096 in
private lemma d0_p50 : doneAt 0 (50) :=
  link 0 (50) 128 (-97) (by decide) d128_m97

set_option maxRecDepth 4096 in
private lemma d0_p49 : doneAt 0 (49) :=
  link 0 (49) 128 (-33) (by decide) d128_m33

set_option maxRecDepth 4096 in
private lemma d0_p48 : doneAt 0 (48) :=
  link 0 (48) 128 (-121) (by decide) d128_m121

set_option maxRecDepth 4096 in
private lemma d0_p47 : doneAt 0 (47) :=
  link 0 (47) 73 (0) (by decide) (closeAt 73)

set_option maxRecDepth 4096 in
private lemma d0_p46 : doneAt 0 (46) :=
  link 0 (46) 128 (75) (by decide) d128_p75

set_option maxRecDepth 4096 in
private lemma d0_p45 : doneAt 0 (45) :=
  link 0 (45) 128 (5) (by decide) d128_p5

set_option maxRecDepth 4096 in
private lemma d0_p44 : doneAt 0 (44) :=
  link 0 (44) 128 (-1) (by decide) d128_m1

set_option maxRecDepth 4096 in
private lemma d0_p43 : doneAt 0 (43) :=
  link 0 (43) 128 (11) (by decide) d128_p11

set_option maxRecDepth 4096 in
private lemma d0_p42 : doneAt 0 (42) :=
  link 0 (42) 128 (-1) (by decide) d128_m1

set_option maxRecDepth 4096 in
private lemma d0_p41 : doneAt 0 (41) :=
  link 0 (41) 107 (0) (by decide) (closeAt 107)

set_option maxRecDepth 4096 in
private lemma d0_p40 : doneAt 0 (40) :=
  link 0 (40) 128 (40) (by decide) d128_p40

set_option maxRecDepth 4096 in
private lemma d0_p39 : doneAt 0 (39) :=
  link 0 (39) 128 (49) (by decide) d128_p49

set_option maxRecDepth 4096 in
private lemma d0_p38 : doneAt 0 (38) :=
  link 0 (38) 128 (40) (by decide) d128_p40

set_option maxRecDepth 4096 in
private lemma d0_p37 : doneAt 0 (37) :=
  link 0 (37) 128 (95) (by decide) d128_p95

set_option maxRecDepth 4096 in
private lemma d0_p36 : doneAt 0 (36) :=
  link 0 (36) 99 (0) (by decide) (closeAt 99)

set_option maxRecDepth 4096 in
private lemma d0_p35 : doneAt 0 (35) :=
  link 0 (35) 128 (95) (by decide) d128_p95

set_option maxRecDepth 4096 in
private lemma d0_p34 : doneAt 0 (34) :=
  link 0 (34) 128 (89) (by decide) d128_p89

set_option maxRecDepth 4096 in
private lemma d0_p33 : doneAt 0 (33) :=
  link 0 (33) 50 (0) (by decide) (closeAt 50)

set_option maxRecDepth 4096 in
private lemma d0_p32 : doneAt 0 (32) :=
  link 0 (32) 128 (-56) (by decide) d128_m56

set_option maxRecDepth 4096 in
private lemma d0_p31 : doneAt 0 (31) :=
  link 0 (31) 100 (0) (by decide) (closeAt 100)

set_option maxRecDepth 4096 in
private lemma d0_p30 : doneAt 0 (30) :=
  link 0 (30) 128 (95) (by decide) d128_p95

set_option maxRecDepth 4096 in
private lemma d0_p29 : doneAt 0 (29) :=
  link 0 (29) 128 (5) (by decide) d128_p5

set_option maxRecDepth 4096 in
private lemma d0_p28 : doneAt 0 (28) :=
  link 0 (28) 48 (0) (by decide) (closeAt 48)

set_option maxRecDepth 4096 in
private lemma d0_p27 : doneAt 0 (27) :=
  link 0 (27) 99 (0) (by decide) (closeAt 99)

set_option maxRecDepth 4096 in
private lemma d0_p26 : doneAt 0 (26) :=
  link 0 (26) 79 (0) (by decide) (closeAt 79)

set_option maxRecDepth 4096 in
private lemma d0_p25 : doneAt 0 (25) :=
  link 0 (25) 99 (0) (by decide) (closeAt 99)

set_option maxRecDepth 4096 in
private lemma d0_p24 : doneAt 0 (24) :=
  link 0 (24) 79 (0) (by decide) (closeAt 79)

set_option maxRecDepth 4096 in
private lemma d0_p23 : doneAt 0 (23) :=
  link 0 (23) 128 (-1) (by decide) d128_m1

set_option maxRecDepth 4096 in
private lemma d0_p22 : doneAt 0 (22) :=
  link 0 (22) 99 (0) (by decide) (closeAt 99)

set_option maxRecDepth 4096 in
private lemma d0_p21 : doneAt 0 (21) :=
  link 0 (21) 45 (0) (by decide) (closeAt 45)

set_option maxRecDepth 4096 in
private lemma d0_p20 : doneAt 0 (20) :=
  link 0 (20) 128 (-97) (by decide) d128_m97

set_option maxRecDepth 4096 in
private lemma d0_p19 : doneAt 0 (19) :=
  link 0 (19) 29 (0) (by decide) (closeAt 29)

set_option maxRecDepth 4096 in
private lemma d0_p18 : doneAt 0 (18) :=
  link 0 (18) 27 (0) (by decide) (closeAt 27)

set_option maxRecDepth 4096 in
private lemma d0_p17 : doneAt 0 (17) :=
  link 0 (17) 128 (-56) (by decide) d128_m56

set_option maxRecDepth 4096 in
private lemma d0_p16 : doneAt 0 (16) :=
  link 0 (16) 79 (0) (by decide) (closeAt 79)

set_option maxRecDepth 4096 in
private lemma d0_p15 : doneAt 0 (15) :=
  link 0 (15) 79 (0) (by decide) (closeAt 79)

set_option maxRecDepth 4096 in
private lemma d0_p14 : doneAt 0 (14) :=
  link 0 (14) 128 (49) (by decide) d128_p49

set_option maxRecDepth 4096 in
private lemma d0_p13 : doneAt 0 (13) :=
  link 0 (13) 128 (-1) (by decide) d128_m1

set_option maxRecDepth 4096 in
private lemma d0_p12 : doneAt 0 (12) :=
  link 0 (12) 18 (0) (by decide) (closeAt 18)

set_option maxRecDepth 4096 in
private lemma d0_p11 : doneAt 0 (11) :=
  link 0 (11) 45 (0) (by decide) (closeAt 45)

set_option maxRecDepth 4096 in
private lemma d0_p10 : doneAt 0 (10) :=
  link 0 (10) 33 (0) (by decide) (closeAt 33)

set_option maxRecDepth 4096 in
private lemma d0_p9 : doneAt 0 (9) :=
  link 0 (9) 128 (95) (by decide) d128_p95

set_option maxRecDepth 4096 in
private lemma d0_p8 : doneAt 0 (8) :=
  link 0 (8) 128 (-1) (by decide) d128_m1

set_option maxRecDepth 4096 in
private lemma d0_p7 : doneAt 0 (7) :=
  link 0 (7) 99 (0) (by decide) (closeAt 99)

set_option maxRecDepth 4096 in
private lemma d0_p6 : doneAt 0 (6) :=
  link 0 (6) 11 (0) (by decide) (closeAt 11)

set_option maxRecDepth 4096 in
private lemma d0_p5 : doneAt 0 (5) :=
  link 0 (5) 16 (0) (by decide) (closeAt 16)

set_option maxRecDepth 4096 in
private lemma d0_p4 : doneAt 0 (4) :=
  link 0 (4) 99 (0) (by decide) (closeAt 99)

set_option maxRecDepth 4096 in
private lemma d0_p3 : doneAt 0 (3) :=
  link 0 (3) 4 (0) (by decide) (closeAt 4)

set_option maxRecDepth 4096 in
private lemma d0_p2 : doneAt 0 (2) :=
  link 0 (2) 4 (0) (by decide) (closeAt 4)

set_option maxRecDepth 4096 in
private lemma d0_p1 : doneAt 0 (1) :=
  link 0 (1) 1 (0) (by decide) (closeAt 1)

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a074636_R2_H2_R1.H1 := by
  intro n lo hi
  interval_cases n
  · exact window 1 d0_p1
  · exact window 2 d0_p2
  · exact window 3 d0_p3
  · exact window 4 d0_p4
  · exact window 5 d0_p5
  · exact window 6 d0_p6
  · exact window 7 d0_p7
  · exact window 8 d0_p8
  · exact window 9 d0_p9
  · exact window 10 d0_p10
  · exact window 11 d0_p11
  · exact window 12 d0_p12
  · exact window 13 d0_p13
  · exact window 14 d0_p14
  · exact window 15 d0_p15
  · exact window 16 d0_p16
  · exact window 17 d0_p17
  · exact window 18 d0_p18
  · exact window 19 d0_p19
  · exact window 20 d0_p20
  · exact window 21 d0_p21
  · exact window 22 d0_p22
  · exact window 23 d0_p23
  · exact window 24 d0_p24
  · exact window 25 d0_p25
  · exact window 26 d0_p26
  · exact window 27 d0_p27
  · exact window 28 d0_p28
  · exact window 29 d0_p29
  · exact window 30 d0_p30
  · exact window 31 d0_p31
  · exact window 32 d0_p32
  · exact window 33 d0_p33
  · exact window 34 d0_p34
  · exact window 35 d0_p35
  · exact window 36 d0_p36
  · exact window 37 d0_p37
  · exact window 38 d0_p38
  · exact window 39 d0_p39
  · exact window 40 d0_p40
  · exact window 41 d0_p41
  · exact window 42 d0_p42
  · exact window 43 d0_p43
  · exact window 44 d0_p44
  · exact window 45 d0_p45
  · exact window 46 d0_p46
  · exact window 47 d0_p47
  · exact window 48 d0_p48
  · exact window 49 d0_p49
  · exact window 50 d0_p50
  · exact window 51 d0_p51
  · exact window 52 d0_p52
  · exact window 53 d0_p53
  · exact window 54 d0_p54
  · exact window 55 d0_p55
  · exact window 56 d0_p56
  · exact window 57 d0_p57
  · exact window 58 d0_p58
  · exact window 59 d0_p59
  · exact window 60 d0_p60
  · exact window 61 d0_p61
  · exact window 62 d0_p62
  · exact window 63 d0_p63
  · exact window 64 d0_p64
  · exact window 65 d0_p65
  · exact window 66 d0_p66
  · exact window 67 d0_p67
  · exact window 68 d0_p68
  · exact window 69 d0_p69
  · exact window 70 d0_p70
  · exact window 71 d0_p71
  · exact window 72 d0_p72
  · exact window 73 d0_p73
  · exact window 74 d0_p74
  · exact window 75 d0_p75
  · exact window 76 d0_p76
  · exact window 77 d0_p77
  · exact window 78 d0_p78
  · exact window 79 d0_p79
  · exact window 80 d0_p80
  · exact window 81 d0_p81
  · exact window 82 d0_p82
  · exact window 83 d0_p83
  · exact window 84 d0_p84
  · exact window 85 d0_p85
  · exact window 86 d0_p86
  · exact window 87 d0_p87
  · exact window 88 d0_p88
  · exact window 89 d0_p89
  · exact window 90 d0_p90
  · exact window 91 d0_p91
  · exact window 92 d0_p92
  · exact window 93 d0_p93
  · exact window 94 d0_p94
  · exact window 95 d0_p95
  · exact window 96 d0_p96
  · exact window 97 d0_p97
  · exact window 98 d0_p98
  · exact window 99 d0_p99
  · exact window 100 d0_p100
