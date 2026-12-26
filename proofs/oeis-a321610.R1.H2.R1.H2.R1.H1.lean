import OMAReductions.R_oeis_a321610_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a321610.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a321610.R1.H2.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ m : ℕ, 10 ≤ m → m ≤ 50 → ∃ f : Fin m ≃ Fin m, ∀ i : Fin m, Nat.Prime ((2*i.val+3)^2 + (2*i.val+3)*(2*(f i).val+2) + (2*(f i).val+2)^2)

namespace PrimeMatchings

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for checkTree and its soundness proof.
private def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, i => checkTree f d i && checkTree f d (i + 2 ^ d)

private theorem checkTree_merge (f : ℕ → Bool) (d i : ℕ)
    (h1 : checkTree f d i = true) (h2 : checkTree f d (i + 2 ^ d) = true) :
    checkTree f (d + 1) i = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

private theorem checkTree_sound (f : ℕ → Bool) (d i : ℕ) (h : checkTree f d i = true) :
    ∀ t, i ≤ t → t < i + 2 ^ d → f t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)

-- Credit: @kent234535
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/218150 (via LTS Wiki)
-- Bounded trial division, with a soundness proof via the least prime factor.
-- The trial division limit is raised to 180 for quadratic values up to 32400.
private def isPrimeTinyAux (n d rem : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    if d * d > n then true
    else !(n % d == 0) && isPrimeTinyAux n (d + 1) rem'

private lemma isPrimeTinyAux_sound (n : ℕ) :
    ∀ d rem, isPrimeTinyAux n d rem = true → ∀ k, d ≤ k → k < d + rem → k * k ≤ n → ¬ (k ∣ n)
  | _, 0, _, _, h1, h2, _, _ => by omega
  | d, rem + 1, h, k, hk1, hk2, hksq, hdvd => by
    dsimp [isPrimeTinyAux] at h
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1; omega
    · rw [if_neg hgt, Bool.and_eq_true] at h
      rcases h with ⟨hnd, hrest⟩
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
      · have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at hnd
      · exact isPrimeTinyAux_sound n (d + 1) rem hrest k hlt (by omega) hksq hdvd

private def isPrimeTiny (n : ℕ) : Bool :=
  decide (2 ≤ n) && isPrimeTinyAux n 2 180

private lemma isPrimeTiny_sound {n : ℕ} (hn : n ≤ 32400) (h : isPrimeTiny n = true) : n.Prime := by
  dsimp [isPrimeTiny] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm_pr := Nat.minFac_prime (n := n) (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm2 : 2 ≤ n.minFac := hm_pr.two_le
  have hm_lt : n.minFac < 2 + 180 := by nlinarith
  exact isPrimeTinyAux_sound n 2 180 h.2 n.minFac hm2 hm_lt hm_sq hm_dvd

-- Row k stores the permutation of size k+10 in the first k+10
-- positions, followed by unused padding up to length 50.
private def forwardBlock (i : ℕ) : ℕ :=
  cond (Nat.blt i 1024)
    (cond (Nat.blt i 512)
      (cond (Nat.blt i 256)
        (cond (Nat.blt i 128)
          (0x2c7103206002245281000000000000000000000000000000000000000000000000000000000007045206004242283000000000000000000000000000000000000000000000000000000000000043206004242147)
          (0x42481430000000000000000000000000000000000000000000000000000002c01470c634a08824c04400000000000000000000000000000000000000000000000000000000608b04320c004245287000000000000000000000000000000000))
        (cond (Nat.blt i 384)
          (0x1018e2c008704534320424c28f00000000000000000000000000000000000000000000000000018e2c10870cf34a00824c14400000000000000000000000000000000000000000000000000000e2c108730634a)
          (0x15300338608810c28700000000000000000000000000000000000000000000000f49005134914b00338608810c2870000000000000000000000000000000000000000000000002d03ce3411470c620c002251284000000000000000000000000)))
      (cond (Nat.blt i 768)
        (cond (Nat.blt i 640)
          (0x48b1cf55034e44319300550c08124828400000000000000000000000000000000000000000000950f4901d13462d300338c08810528100000000000000000000000000000000000000000000034f49004b449)
          (0x2d719544909304f38a0043085830000000000000000000000000000000000000002ca4891d055758e44d19300c20308110550f0000000000000000000000000000000000000000134861c45503ce44330b00550a08124858d000000000000000))
        (cond (Nat.blt i 896)
          (0x112c60c76492925505986815d310e20d00530250f0000000000000000000000000000000000002c75ca48940f54259844621304c399004345503000000000000000000000000000000000000007605494350)
          (0xd34821cf55c5984495cb04e74c00d40520400000000000000000000000000000001c1086493c704b2925506d84435d300e50609a30558d00000000000000000000000000000000061164768e4975101966d52c115310334c00824228f000000))))
    (cond (Nat.blt i 1536)
      (cond (Nat.blt i 1280)
        (cond (Nat.blt i 1152)
          (0x7cf00000000000000000000000000069845411b64c5dd2821d255070e2c015304f59e18d2487c300000000000000000000000000001815411b6460d35892905413ce2cd5dc1d174c01a78221200000000000000000000000000000069429b646)
          (0x6a04db6490a22a174f7961cb44649c04e34c0c44087c000000000000000000000000035d41369431b2d50071a05927883d808185c0d164a3972457c40000000000000000000000000055d968e11b80d60718c7527905952c021c05150a0d3242))
        (cond (Nat.blt i 1408)
          (0x35e0d430214100000000000000000002439761441369f25b2e201d1a02927963e345515c1e13590c430220100000000000000000000039762151e6a211180900764b7505455a37c649330f71b201342283000000000000000000000017605515)
          (0x2115465d96a012696200a48b05b9d671d7c985030550d0d37828d800000000000000001e7613a028969345c7e69470a259b8cf5c19182d548430535919440020300000000000000000069c6d960941391f1088150112867624975a394f84b1ce)))
      (cond (Nat.blt i 1792)
        (cond (Nat.blt i 1664)
          (0x2df08404320a24d6458db00000000000069031e5a121f3d4a586ce2a68150139278e22d735194919c1c57520c1642a0400000000000001078968f3996052d58d41a680c0117e775b4961e495c5d312120a0e2342a010000000000000003ce1e4)
          (0x8109ea16152c29da556961264e502248bacf6d734e7dc3230d165e188242a070000000001596a27aa72148b61da5592b0e68060072828e89d058e50f5d305134c2651087db0000000000247a232a6951a01d4a5339c626a250114a140f9d759d))
        (cond (Nat.blt i 1920)
          (0xad6b1772d44fa5006435b088245a030000286581e4b624aab213ee417a536a032695500e589adb9c87237cd2c405174609478528300000049104d6a29de16a2195575138e0426b0900e90b1e86df5ad10f8650cc74a1a9702ad8000000018064)
          (cond (Nat.blt i 2048)
            (0x3e8495164b63c2ab1c511c49bde69f3262e20871a0adb5d059894d86e00e7590d310828102e3ef412a27b4885e6aa3846145ca8dcc26b1501d64badb8161d194991304588d1a93027c30003946551e76a278bbaa49f61dbca8e012694c0131a1)
            (0xa67)))))

private def forward (i : ℕ) : ℕ :=
  (forwardBlock i >>> (6 * (i % 128))) % 64

private def backwardBlock (i : ℕ) : ℕ :=
  cond (Nat.blt i 1024)
    (cond (Nat.blt i 512)
      (cond (Nat.blt i 256)
        (cond (Nat.blt i 128)
          (0x2c10c72860892040050000000000000000000000000000000000000000000000000000000000010c72862040022450000000000000000000000000000000000000000000000000000000000000c7006044202245)
          (0x4400b3050000000000000000000000000000000000000000000000000000001c23460c42882c024504c0000000000000000000000000000000000000000000000000000000062810c700c08420b245000000000000000000000000000000000))
        (cond (Nat.blt i 384)
          (0x1000e1c23410c528f20418b24c00000000000000000000000000000000000000000000000000020e1c23460c428f04024b30500000000000000000000000000000000000000000000000000000e1c93460c2288)
          (0x3813040062c32053c90000000000000000000000000000000000000000000000113904873422813040062c32053c90000000000000000000000000000000000000000000000000903ce3464410c72882c0244305000000000000000000000000)))
      (cond (Nat.blt i 768)
        (cond (Nat.blt i 640)
          (0x44729535048e3c65010c24cb2003051090000000000000000000000000000000000000000000132913904873462c15043cc0832050090000000000000000000000000000000000000000000002913504874c2)
          (0x3522074c344630260f58400b24500000000000000000000000000000000000000040f44129535200e3085d65074cb0831851090000000000000000000000000000000000000000014475953503ce00b2860c24d4212305109000000000000000))
        (cond (Nat.blt i 896)
          (0xd54e2cf4412926900081836535075981095c230500000000000000000000000000000000000018e5cf4412953534870c865650b60c084010245000000000000000000000000000000000000017401394295)
          (0x2cf45c59534348810629b3014d80805d424500000000000000000000000000000001c3c464e2c14472923505c800351361a58609b3055490000000000000000000000000000000003d765b5103932956920161c63410c46112c9202305000000))))
    (cond (Nat.blt i 1536)
      (cond (Nat.blt i 1280)
        (cond (Nat.blt i 1152)
          (0x24c00000000000000000000000000004658f69f65e5c745c29275020e1183550c24c52db01424c0000000000000000000000000000031ca68465e2d545c5802123ce30635350125875b5c24050000000000000000000000000000001d069d64e)
          (0x4ca69d66189079f6cb3434881c63956023cc8041572400000000000000000000000002d405180a69d1ce11361c79221f3c585b6460d059508024d3170000000000000000000000000190514ca69d7977cf38711221001c6143460cb59581b142))
        (cond (Nat.blt i 1408)
          (0x25405b14201700000000000000000002439821471158a69d1a189032079235f3e31c36536c12552c414201700000000000000000000039c81935e4c719d56188f45f28b6922230c950160558c41b00211700000000000000000000001651c051)
          (0x582dc34338f49d7807d084711588a9e618951632396021b1424d700000000000000001a64f4d69226e695c51f18e45530478b7434a31c936180160520a01740200000000000000000035d3922d97064e48e58a140f60479159f3081c329581a)))
      (cond (Nat.blt i 1792)
        (cond (Nat.blt i 1664)
          (0x12734614786308a20b2570000000000007c151a3554d29198a61ca7690de4256205863a885c3e745b32324b20014211700000000000000151a34e7442195674cc4a58a12d079c2915a89230d87c69873db80914201700000000000000045a664)
          (0x7c19da62a29692934680c45d1ec41c7a365522848e3cb5210c400595b242ad70000000007267d245a11d4e8919067825029aa12cf78d2a321030e1c6895142598ac36d42570000000000267d945a62a06852232939c0250db40f92079559349d))
        (cond (Nat.blt i 1920)
          (0x5a334a32f1d899e0c4ad509b005257000022a654e67ee45a66a3a891c3431cf49db6c8156047a72218d631b2c1510ac608a0052570000003990641129da2957682dc4261c346988080f85f7adb1b316a885066234c594d242ad70000000224e6)
          (cond (Nat.blt i 2048)
            (0x7caa654e6c6ec1a36aa182d471e1e449d18e44fb2312d890bc831b641802595ac315700901bbb0a594e412ba9a34b7479d106659c4a55617d06202ac3adbe318351e3283c52220022570007e53914e42c1a9a64876851c8a780f1a9b61412b2e)
            (0x867)))))

private def backward (i : ℕ) : ℕ :=
  (backwardBlock i >>> (6 * (i % 128))) % 64

private def F (k i : ℕ) := forward (50*k+i)
private def G (k i : ℕ) := backward (50*k+i)
private def Q (i j : ℕ) := (2*i+3)^2 + (2*i+3)*(2*j+2) + (2*j+2)^2

private def test (k i : ℕ) : Bool :=
  let m := 10 + k
  let j := F k i
  let t := G k i
  decide (m ≤ i) ||
    (decide (j < m ∧ t < m ∧ G k j = i ∧ F k t = i ∧ Q i j ≤ 32400) &&
      isPrimeTiny (Q i j))

private def good (k : ℕ) : Bool :=
  decide (41 ≤ k) || checkTree (test k) 6 0

private theorem checked_0_0 : checkTree good 0 0 = true :=
  by decide +kernel
private theorem checked_0_1 : checkTree good 0 1 = true :=
  by decide +kernel
private theorem checked_0_2 : checkTree good 0 2 = true :=
  by decide +kernel
private theorem checked_0_3 : checkTree good 0 3 = true :=
  by decide +kernel
private theorem checked_0_4 : checkTree good 0 4 = true :=
  by decide +kernel
private theorem checked_0_5 : checkTree good 0 5 = true :=
  by decide +kernel
private theorem checked_0_6 : checkTree good 0 6 = true :=
  by decide +kernel
private theorem checked_0_7 : checkTree good 0 7 = true :=
  by decide +kernel
private theorem checked_0_8 : checkTree good 0 8 = true :=
  by decide +kernel
private theorem checked_0_9 : checkTree good 0 9 = true :=
  by decide +kernel
private theorem checked_0_10 : checkTree good 0 10 = true :=
  by decide +kernel
private theorem checked_0_11 : checkTree good 0 11 = true :=
  by decide +kernel
private theorem checked_0_12 : checkTree good 0 12 = true :=
  by decide +kernel
private theorem checked_0_13 : checkTree good 0 13 = true :=
  by decide +kernel
private theorem checked_0_14 : checkTree good 0 14 = true :=
  by decide +kernel
private theorem checked_0_15 : checkTree good 0 15 = true :=
  by decide +kernel
private theorem checked_0_16 : checkTree good 0 16 = true :=
  by decide +kernel
private theorem checked_0_17 : checkTree good 0 17 = true :=
  by decide +kernel
private theorem checked_0_18 : checkTree good 0 18 = true :=
  by decide +kernel
private theorem checked_0_19 : checkTree good 0 19 = true :=
  by decide +kernel
private theorem checked_0_20 : checkTree good 0 20 = true :=
  by decide +kernel
private theorem checked_0_21 : checkTree good 0 21 = true :=
  by decide +kernel
private theorem checked_0_22 : checkTree good 0 22 = true :=
  by decide +kernel
private theorem checked_0_23 : checkTree good 0 23 = true :=
  by decide +kernel
private theorem checked_0_24 : checkTree good 0 24 = true :=
  by decide +kernel
private theorem checked_0_25 : checkTree good 0 25 = true :=
  by decide +kernel
private theorem checked_0_26 : checkTree good 0 26 = true :=
  by decide +kernel
private theorem checked_0_27 : checkTree good 0 27 = true :=
  by decide +kernel
private theorem checked_0_28 : checkTree good 0 28 = true :=
  by decide +kernel
private theorem checked_0_29 : checkTree good 0 29 = true :=
  by decide +kernel
private theorem checked_0_30 : checkTree good 0 30 = true :=
  by decide +kernel
private theorem checked_0_31 : checkTree good 0 31 = true :=
  by decide +kernel
private theorem checked_0_32 : checkTree good 0 32 = true :=
  by decide +kernel
private theorem checked_0_33 : checkTree good 0 33 = true :=
  by decide +kernel
private theorem checked_0_34 : checkTree good 0 34 = true :=
  by decide +kernel
private theorem checked_0_35 : checkTree good 0 35 = true :=
  by decide +kernel
private theorem checked_0_36 : checkTree good 0 36 = true :=
  by decide +kernel
private theorem checked_0_37 : checkTree good 0 37 = true :=
  by decide +kernel
private theorem checked_0_38 : checkTree good 0 38 = true :=
  by decide +kernel
private theorem checked_0_39 : checkTree good 0 39 = true :=
  by decide +kernel
private theorem checked_0_40 : checkTree good 0 40 = true :=
  by decide +kernel
private theorem checked_0_41 : checkTree good 0 41 = true :=
  by decide +kernel
private theorem checked_0_42 : checkTree good 0 42 = true :=
  by decide +kernel
private theorem checked_0_43 : checkTree good 0 43 = true :=
  by decide +kernel
private theorem checked_0_44 : checkTree good 0 44 = true :=
  by decide +kernel
private theorem checked_0_45 : checkTree good 0 45 = true :=
  by decide +kernel
private theorem checked_0_46 : checkTree good 0 46 = true :=
  by decide +kernel
private theorem checked_0_47 : checkTree good 0 47 = true :=
  by decide +kernel
private theorem checked_0_48 : checkTree good 0 48 = true :=
  by decide +kernel
private theorem checked_0_49 : checkTree good 0 49 = true :=
  by decide +kernel
private theorem checked_0_50 : checkTree good 0 50 = true :=
  by decide +kernel
private theorem checked_0_51 : checkTree good 0 51 = true :=
  by decide +kernel
private theorem checked_0_52 : checkTree good 0 52 = true :=
  by decide +kernel
private theorem checked_0_53 : checkTree good 0 53 = true :=
  by decide +kernel
private theorem checked_0_54 : checkTree good 0 54 = true :=
  by decide +kernel
private theorem checked_0_55 : checkTree good 0 55 = true :=
  by decide +kernel
private theorem checked_0_56 : checkTree good 0 56 = true :=
  by decide +kernel
private theorem checked_0_57 : checkTree good 0 57 = true :=
  by decide +kernel
private theorem checked_0_58 : checkTree good 0 58 = true :=
  by decide +kernel
private theorem checked_0_59 : checkTree good 0 59 = true :=
  by decide +kernel
private theorem checked_0_60 : checkTree good 0 60 = true :=
  by decide +kernel
private theorem checked_0_61 : checkTree good 0 61 = true :=
  by decide +kernel
private theorem checked_0_62 : checkTree good 0 62 = true :=
  by decide +kernel
private theorem checked_0_63 : checkTree good 0 63 = true :=
  by decide +kernel
private theorem checked_1_0 : checkTree good 1 0 = true :=
  checkTree_merge good 0 0 checked_0_0 checked_0_1
private theorem checked_1_2 : checkTree good 1 2 = true :=
  checkTree_merge good 0 2 checked_0_2 checked_0_3
private theorem checked_1_4 : checkTree good 1 4 = true :=
  checkTree_merge good 0 4 checked_0_4 checked_0_5
private theorem checked_1_6 : checkTree good 1 6 = true :=
  checkTree_merge good 0 6 checked_0_6 checked_0_7
private theorem checked_1_8 : checkTree good 1 8 = true :=
  checkTree_merge good 0 8 checked_0_8 checked_0_9
private theorem checked_1_10 : checkTree good 1 10 = true :=
  checkTree_merge good 0 10 checked_0_10 checked_0_11
private theorem checked_1_12 : checkTree good 1 12 = true :=
  checkTree_merge good 0 12 checked_0_12 checked_0_13
private theorem checked_1_14 : checkTree good 1 14 = true :=
  checkTree_merge good 0 14 checked_0_14 checked_0_15
private theorem checked_1_16 : checkTree good 1 16 = true :=
  checkTree_merge good 0 16 checked_0_16 checked_0_17
private theorem checked_1_18 : checkTree good 1 18 = true :=
  checkTree_merge good 0 18 checked_0_18 checked_0_19
private theorem checked_1_20 : checkTree good 1 20 = true :=
  checkTree_merge good 0 20 checked_0_20 checked_0_21
private theorem checked_1_22 : checkTree good 1 22 = true :=
  checkTree_merge good 0 22 checked_0_22 checked_0_23
private theorem checked_1_24 : checkTree good 1 24 = true :=
  checkTree_merge good 0 24 checked_0_24 checked_0_25
private theorem checked_1_26 : checkTree good 1 26 = true :=
  checkTree_merge good 0 26 checked_0_26 checked_0_27
private theorem checked_1_28 : checkTree good 1 28 = true :=
  checkTree_merge good 0 28 checked_0_28 checked_0_29
private theorem checked_1_30 : checkTree good 1 30 = true :=
  checkTree_merge good 0 30 checked_0_30 checked_0_31
private theorem checked_1_32 : checkTree good 1 32 = true :=
  checkTree_merge good 0 32 checked_0_32 checked_0_33
private theorem checked_1_34 : checkTree good 1 34 = true :=
  checkTree_merge good 0 34 checked_0_34 checked_0_35
private theorem checked_1_36 : checkTree good 1 36 = true :=
  checkTree_merge good 0 36 checked_0_36 checked_0_37
private theorem checked_1_38 : checkTree good 1 38 = true :=
  checkTree_merge good 0 38 checked_0_38 checked_0_39
private theorem checked_1_40 : checkTree good 1 40 = true :=
  checkTree_merge good 0 40 checked_0_40 checked_0_41
private theorem checked_1_42 : checkTree good 1 42 = true :=
  checkTree_merge good 0 42 checked_0_42 checked_0_43
private theorem checked_1_44 : checkTree good 1 44 = true :=
  checkTree_merge good 0 44 checked_0_44 checked_0_45
private theorem checked_1_46 : checkTree good 1 46 = true :=
  checkTree_merge good 0 46 checked_0_46 checked_0_47
private theorem checked_1_48 : checkTree good 1 48 = true :=
  checkTree_merge good 0 48 checked_0_48 checked_0_49
private theorem checked_1_50 : checkTree good 1 50 = true :=
  checkTree_merge good 0 50 checked_0_50 checked_0_51
private theorem checked_1_52 : checkTree good 1 52 = true :=
  checkTree_merge good 0 52 checked_0_52 checked_0_53
private theorem checked_1_54 : checkTree good 1 54 = true :=
  checkTree_merge good 0 54 checked_0_54 checked_0_55
private theorem checked_1_56 : checkTree good 1 56 = true :=
  checkTree_merge good 0 56 checked_0_56 checked_0_57
private theorem checked_1_58 : checkTree good 1 58 = true :=
  checkTree_merge good 0 58 checked_0_58 checked_0_59
private theorem checked_1_60 : checkTree good 1 60 = true :=
  checkTree_merge good 0 60 checked_0_60 checked_0_61
private theorem checked_1_62 : checkTree good 1 62 = true :=
  checkTree_merge good 0 62 checked_0_62 checked_0_63
private theorem checked_2_0 : checkTree good 2 0 = true :=
  checkTree_merge good 1 0 checked_1_0 checked_1_2
private theorem checked_2_4 : checkTree good 2 4 = true :=
  checkTree_merge good 1 4 checked_1_4 checked_1_6
private theorem checked_2_8 : checkTree good 2 8 = true :=
  checkTree_merge good 1 8 checked_1_8 checked_1_10
private theorem checked_2_12 : checkTree good 2 12 = true :=
  checkTree_merge good 1 12 checked_1_12 checked_1_14
private theorem checked_2_16 : checkTree good 2 16 = true :=
  checkTree_merge good 1 16 checked_1_16 checked_1_18
private theorem checked_2_20 : checkTree good 2 20 = true :=
  checkTree_merge good 1 20 checked_1_20 checked_1_22
private theorem checked_2_24 : checkTree good 2 24 = true :=
  checkTree_merge good 1 24 checked_1_24 checked_1_26
private theorem checked_2_28 : checkTree good 2 28 = true :=
  checkTree_merge good 1 28 checked_1_28 checked_1_30
private theorem checked_2_32 : checkTree good 2 32 = true :=
  checkTree_merge good 1 32 checked_1_32 checked_1_34
private theorem checked_2_36 : checkTree good 2 36 = true :=
  checkTree_merge good 1 36 checked_1_36 checked_1_38
private theorem checked_2_40 : checkTree good 2 40 = true :=
  checkTree_merge good 1 40 checked_1_40 checked_1_42
private theorem checked_2_44 : checkTree good 2 44 = true :=
  checkTree_merge good 1 44 checked_1_44 checked_1_46
private theorem checked_2_48 : checkTree good 2 48 = true :=
  checkTree_merge good 1 48 checked_1_48 checked_1_50
private theorem checked_2_52 : checkTree good 2 52 = true :=
  checkTree_merge good 1 52 checked_1_52 checked_1_54
private theorem checked_2_56 : checkTree good 2 56 = true :=
  checkTree_merge good 1 56 checked_1_56 checked_1_58
private theorem checked_2_60 : checkTree good 2 60 = true :=
  checkTree_merge good 1 60 checked_1_60 checked_1_62
private theorem checked_3_0 : checkTree good 3 0 = true :=
  checkTree_merge good 2 0 checked_2_0 checked_2_4
private theorem checked_3_8 : checkTree good 3 8 = true :=
  checkTree_merge good 2 8 checked_2_8 checked_2_12
private theorem checked_3_16 : checkTree good 3 16 = true :=
  checkTree_merge good 2 16 checked_2_16 checked_2_20
private theorem checked_3_24 : checkTree good 3 24 = true :=
  checkTree_merge good 2 24 checked_2_24 checked_2_28
private theorem checked_3_32 : checkTree good 3 32 = true :=
  checkTree_merge good 2 32 checked_2_32 checked_2_36
private theorem checked_3_40 : checkTree good 3 40 = true :=
  checkTree_merge good 2 40 checked_2_40 checked_2_44
private theorem checked_3_48 : checkTree good 3 48 = true :=
  checkTree_merge good 2 48 checked_2_48 checked_2_52
private theorem checked_3_56 : checkTree good 3 56 = true :=
  checkTree_merge good 2 56 checked_2_56 checked_2_60
private theorem checked_4_0 : checkTree good 4 0 = true :=
  checkTree_merge good 3 0 checked_3_0 checked_3_8
private theorem checked_4_16 : checkTree good 4 16 = true :=
  checkTree_merge good 3 16 checked_3_16 checked_3_24
private theorem checked_4_32 : checkTree good 4 32 = true :=
  checkTree_merge good 3 32 checked_3_32 checked_3_40
private theorem checked_4_48 : checkTree good 4 48 = true :=
  checkTree_merge good 3 48 checked_3_48 checked_3_56
private theorem checked_5_0 : checkTree good 5 0 = true :=
  checkTree_merge good 4 0 checked_4_0 checked_4_16
private theorem checked_5_32 : checkTree good 5 32 = true :=
  checkTree_merge good 4 32 checked_4_32 checked_4_48
private theorem checked_6_0 : checkTree good 6 0 = true :=
  checkTree_merge good 5 0 checked_5_0 checked_5_32

private theorem spec (k i : ℕ) (hk : k < 41) (hi : i < 10 + k) :
    F k i < 10+k ∧ G k i < 10+k ∧ G k (F k i) = i ∧ F k (G k i) = i ∧
    Nat.Prime (Q i (F k i)) := by
  have ht := checkTree_sound good 6 0 checked_6_0 k (Nat.zero_le _) (by omega)
  simp only [good, Bool.or_eq_true, decide_eq_true_eq] at ht
  have hu := checkTree_sound (test k) 6 0 (ht.resolve_left (by omega)) i (Nat.zero_le _) (by omega)
  simp only [test, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨⟨hf, hg, hgf, hfg, hq⟩, hp⟩ := hu.resolve_left (by omega)
  exact ⟨hf, hg, hgf, hfg, isPrimeTiny_sound hq hp⟩

private theorem interval (m : ℕ) (hl : 10 ≤ m) (hu : m ≤ 50) : ∃ f : Fin m ≃ Fin m, ∀ i : Fin m, Nat.Prime ((2*i.val+3)^2 + (2*i.val+3)*(2*(f i).val+2) + (2*(f i).val+2)^2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  have h (i : Fin (10+k)) := spec k i.val (by omega) i.isLt
  let f : Fin (10+k) → Fin (10+k) := fun i => ⟨F k i.val, (h i).1⟩
  let g : Fin (10+k) → Fin (10+k) := fun i => ⟨G k i.val, (h i).2.1⟩
  have hgf : Function.LeftInverse g f := fun i => Fin.ext (h i).2.2.1
  have hfg : Function.RightInverse g f := fun i => Fin.ext (h i).2.2.2.1
  exact ⟨⟨f, g, hgf, hfg⟩, fun i => (h i).2.2.2.2⟩

end PrimeMatchings

theorem OMA.solution : OMA.R_oeis_a321610_R1_H2_R1_H2_R1.H1 := by
  exact PrimeMatchings.interval
