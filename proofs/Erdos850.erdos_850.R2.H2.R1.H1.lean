import OMAReductions.R_Erdos850_erdos_850_R2_H2_R1
import Mathlib

-- Step Erdos850.erdos_850.R2.H2.R1.H1: hypothesis H1 of reduction Erdos850.erdos_850.R2.H2.R1
-- Credit: @mattdax
-- H1 := ∀ y : ℕ, 5 ≤ y → y ≤ 305 → 4 ≤ (y * (y + 1) * (y + 2)).primeFactors.card →     (∏ p ∈ (y * (y + 1) * (y + 2)).primeFactors, p) + 5 ≤ y →     ∃ x : ℕ, 5 ≤ x ∧ x < y ∧       (∏ p ∈ (y * (y + 1) * (y + 2)).primeFactors, p) ∣ y - x ∧       (x * (x + 1) * (x + 2)).primeFactors ⊆ (y * (y + 1) * (y + 2)).primeFactors

namespace TripleRadical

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
  decide (2 ≤ n) && isPrimeTinyAux n 2 50

private lemma isPrimeTiny_sound {n : ℕ} (hn : n ≤ 2503) (h : isPrimeTiny n = true) : n.Prime := by
  dsimp [isPrimeTiny] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm_pr := Nat.minFac_prime (n := n) (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm2 : 2 ≤ n.minFac := hm_pr.two_le
  have hm_lt : n.minFac < 2 + 50 := by nlinarith
  exact isPrimeTinyAux_sound n 2 50 h.2 n.minFac hm2 hm_lt hm_sq hm_dvd

-- Any three distinct prime factors give a lower bound for the radical.
private theorem lower {n a b c : ℕ} (hn : n ≠ 0) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : b < a) (hbc : c < b) (h1 : a ∣ n) (h2 : b ∣ n) (h3 : c ∣ n) :
    a * b * c ≤ ∏ p ∈ n.primeFactors, p := by
  have sub : ({a, b, c} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Nat.mem_primeFactors_of_ne_zero hn]
    rcases hp with rfl | rfl | rfl
    · exact ⟨ha, h1⟩
    · exact ⟨hb, h2⟩
    · exact ⟨hc, h3⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => p) sub
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos (fun _ hp => ((Nat.mem_primeFactors_of_ne_zero hn).mp hp).1.pos)
  have hab' : a ≠ b := by omega
  have hac' : a ≠ c := by omega
  have hbc' : b ≠ c := by omega
  simpa [hab', hac', hbc', mul_assoc] using Nat.le_of_dvd hpos hd

-- Three decreasing prime candidates per y, stored as three 9-bit fields.
private def tripleBlock (i : ℕ) : ℕ :=
  cond (Nat.blt i 128)
    (cond (Nat.blt i 64)
      (0x38442e110b90c16112182c1a430282c1a050383406070f81c3e3d0287c7a051d8f40a1d1d84c3a3b0384c3a070584c0a07058141635018346a0d088d40a0d088140e11018140e03038bc0617178142e2f0282c2e05058ac0e0b1581c522b0281c5205068a40a0d0983426250184c4a05038940a070881c16110182c22030587c06050f8143a1f0281c3a030387406070680c0a0d018141a030285c060b0b81c16170281c16050384c06050980c22130100c2203028440605038140e0d0181c1a030583406050580c0a0b0100c0a020181c04030380c0a07)
      (0x584c860b09a0c160d418345683028345603159fc06073f8140e7f0281c3e050f8a43e291e82c523d0282c7a07058440e111d834223b06874760d0b87426170e84c2e710384ce207129c40e0b1282c4a6d0282cda03359b406353581c6a6b038346a070699c1a1133844ca6702844ca05059940a070581c16610181cc205099840a131784c3e2f0b87c5e0d0b87c0e0d0b81c1a590282cb20b0e964161d158443a2b0384456070894c0e292980c52530181452030293c0a0d2782c1a4f0583426070584c0a13128144a49018949203239240a072381c2e47))
    (cond (Nat.blt i 192)
      (0x382d8a0706b140e0d30834c2c10198582035fb040a135f81c26bf0384c5e0b088bc221f178443e250b87c4a17128f41a171e8347ab5038356a0559ad40a59598ecb2b3058ecb207058ec0e0b0e81c3aad0e8ad5a1315ab4221315834221303834220706a9c0e535382ca6a7058a4a60b14a8c06295181c2ea30281c2e070b8d40a35278d49e9d0693d3a0d0fa74160d0f82c221f05844261109a5c0a134b8152a97028952a0712a540e252481c3a4902874920b06874160d238345e47038bc8e0717a2c0e174585d128b0885d120508a240a112181c2643)
      (cond (Nat.blt i 256)
        (0x6875060d0e8941a25158945701018ae020508c040a113f8442e7f0585cfe0b0bbec0a077d814a6fb0287ca6130f94c261f148342629038a47a05038f4060b1e80c16f10282de20577bc40e11778449eef088ec9e2f1d93c1a2f1d8345ee906875d20b0eba416170e82c2ee50985dca1371b94267171814e2e30281ce20503b7c0e256f8444adf068444a0d0892416493687c926d0387cda070f8ac0a2b358ac8e6b1a91cd63523b4c0e356982c26d305834260d0985c1a173385c5267088a4ce110e8a4221d3287486650290cca0521b1c0a0b6382d8ac7)
        (0x447b330884c7a131e99426654b8acca97038ad2e0d0b8ac1a174a8342e95058952a0b128ec0e251d81c7725039264a4930c943a49308443a61028443a07088a4160d1483426290684c8e1323c6c5e478d8be331b038be32070fc640e1f4587d17150ba2e2a0b0bc5416174482c1a8906845120d08c3c0a11878161b0f0290e1a432cc3426432c84c6a590584c6a0b1ac1c1683838750707)))

private def triple (i : ℕ) : ℕ :=
  (tripleBlock i >>> (27 * (i % 64))) % 134217728

private def valid (y a b c : ℕ) : Bool :=
  let n := y * (y+1) * (y+2)
  isPrimeTiny a && isPrimeTiny b && isPrimeTiny c &&
    decide (a ≤ 307 ∧ b < a ∧ c < b ∧ a ∣ n ∧ b ∣ n ∧ c ∣ n ∧ y < a*b*c + 5)

private theorem valid_bound {y a b c : ℕ} (hy : 5 ≤ y) (h : valid y a b c = true) :
    y < (∏ p ∈ (y * (y+1) * (y+2)).primeFactors, p) + 5 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hu, hab, hbc, h1, h2, h3, he⟩ := h
  have hn : y * (y+1) * (y+2) ≠ 0 := by positivity
  have le := lower hn (isPrimeTiny_sound (by omega) ha) (isPrimeTiny_sound (by omega) hb)
    (isPrimeTiny_sound (by omega) hc) hab hbc h1 h2 h3
  exact lt_of_lt_of_le he (Nat.add_le_add_right le 5)

private def test (i : ℕ) : Bool :=
  let w := triple i
  decide (301 ≤ i) || valid (5+i) (w % 512) ((w >>> 9) % 512) (w >>> 18)

private theorem verify_5_0 : checkTree test 5 0 = true :=
  by decide +kernel
private theorem verify_5_32 : checkTree test 5 32 = true :=
  by decide +kernel
private theorem verify_5_64 : checkTree test 5 64 = true :=
  by decide +kernel
private theorem verify_5_96 : checkTree test 5 96 = true :=
  by decide +kernel
private theorem verify_5_128 : checkTree test 5 128 = true :=
  by decide +kernel
private theorem verify_5_160 : checkTree test 5 160 = true :=
  by decide +kernel
private theorem verify_5_192 : checkTree test 5 192 = true :=
  by decide +kernel
private theorem verify_5_224 : checkTree test 5 224 = true :=
  by decide +kernel
private theorem verify_5_256 : checkTree test 5 256 = true :=
  by decide +kernel
private theorem verify_5_288 : checkTree test 5 288 = true :=
  by decide +kernel
private theorem verify_5_320 : checkTree test 5 320 = true :=
  by decide +kernel
private theorem verify_5_352 : checkTree test 5 352 = true :=
  by decide +kernel
private theorem verify_5_384 : checkTree test 5 384 = true :=
  by decide +kernel
private theorem verify_5_416 : checkTree test 5 416 = true :=
  by decide +kernel
private theorem verify_5_448 : checkTree test 5 448 = true :=
  by decide +kernel
private theorem verify_5_480 : checkTree test 5 480 = true :=
  by decide +kernel
private theorem verify_6_0 : checkTree test 6 0 = true :=
  checkTree_merge test 5 0 verify_5_0 verify_5_32
private theorem verify_6_64 : checkTree test 6 64 = true :=
  checkTree_merge test 5 64 verify_5_64 verify_5_96
private theorem verify_6_128 : checkTree test 6 128 = true :=
  checkTree_merge test 5 128 verify_5_128 verify_5_160
private theorem verify_6_192 : checkTree test 6 192 = true :=
  checkTree_merge test 5 192 verify_5_192 verify_5_224
private theorem verify_6_256 : checkTree test 6 256 = true :=
  checkTree_merge test 5 256 verify_5_256 verify_5_288
private theorem verify_6_320 : checkTree test 6 320 = true :=
  checkTree_merge test 5 320 verify_5_320 verify_5_352
private theorem verify_6_384 : checkTree test 6 384 = true :=
  checkTree_merge test 5 384 verify_5_384 verify_5_416
private theorem verify_6_448 : checkTree test 6 448 = true :=
  checkTree_merge test 5 448 verify_5_448 verify_5_480
private theorem verify_7_0 : checkTree test 7 0 = true :=
  checkTree_merge test 6 0 verify_6_0 verify_6_64
private theorem verify_7_128 : checkTree test 7 128 = true :=
  checkTree_merge test 6 128 verify_6_128 verify_6_192
private theorem verify_7_256 : checkTree test 7 256 = true :=
  checkTree_merge test 6 256 verify_6_256 verify_6_320
private theorem verify_7_384 : checkTree test 7 384 = true :=
  checkTree_merge test 6 384 verify_6_384 verify_6_448
private theorem verify_8_0 : checkTree test 8 0 = true :=
  checkTree_merge test 7 0 verify_7_0 verify_7_128
private theorem verify_8_256 : checkTree test 8 256 = true :=
  checkTree_merge test 7 256 verify_7_256 verify_7_384
private theorem verify_9_0 : checkTree test 9 0 = true :=
  checkTree_merge test 8 0 verify_8_0 verify_8_256

private theorem interval (y : ℕ) (hl : 5 ≤ y) (hu : y ≤ 305) :
    y < (∏ p ∈ (y * (y+1) * (y+2)).primeFactors, p) + 5 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
  have ht := checkTree_sound test 9 0 verify_9_0 i (Nat.zero_le _) (by omega)
  simp only [test, Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with he | h
  · omega
  · exact valid_bound hl h

end TripleRadical

theorem OMA.solution : OMA.R_Erdos850_erdos_850_R2_H2_R1.H1 := by
  intro y hl hu _ hrad
  exact (not_lt_of_ge hrad (TripleRadical.interval y hl hu)).elim
