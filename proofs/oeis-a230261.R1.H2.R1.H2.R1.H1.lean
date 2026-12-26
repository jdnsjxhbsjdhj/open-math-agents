import OMAReductions.R_oeis_a230261_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a230261.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a230261.R1.H2.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ n : ℕ, 3 < n → n ≤ 303 → 80 < n →     ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * n - 1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/208838 (via LTS Wiki)
-- Credit: @thread3d
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/357993
-- Reuse the Pocklington verifier, with new certificates for the large primes here.
namespace PrimeSums

open Finset

private def pm (k b e m : ℕ) : ℕ :=
  match k with
  | 0 => 1 % m
  | d+1 =>
    let r := pm d b (e/128) m
    (r^128 % m * (b^(e%128) % m)) % m

private theorem pm_eq (k : ℕ) (b e m : ℕ) (he : e < 128^k) :
    pm k b e m = b^e % m := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp [pm]
  | succ k ih =>
    have hdiv : e / 128 < 128^k := by rw [pow_succ] at he; omega
    rw [pm,ih _ hdiv,← Nat.pow_mod,Nat.mod_mul_mod,Nat.mul_mod_mod,← pow_mul,← pow_add]
    rw [show e / 128 * 128 + e % 128 = e by omega]

-- Pocklington's criterion

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  set F := fprod fs with hFdef
  by_contra hN
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hsq; simp at hsq; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hFp : F ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfer
  have hFle : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
    omega
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

-- The kernel-checkable form

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 128 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (128 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

private theorem apEmpty : AllPrime [] := by simp [AllPrime]
private theorem apCons {q e : ℕ} {fs : List (ℕ × ℕ)} (hq : q.Prime) (ht : AllPrime fs) :
    AllPrime ((q,e)::fs) := ⟨hq,ht⟩

private theorem pc0 : Nat.Prime 2 := by decide +kernel
private theorem pc1 : Nat.Prime 3 := by decide +kernel
private theorem pc2 : Nat.Prime 5 := by decide +kernel
private theorem pc3 : Nat.Prime 7 := by decide +kernel
private theorem pc4 : Nat.Prime 11 := by decide +kernel
private theorem pc5 : Nat.Prime 17 := by decide +kernel
private theorem pc6 : Nat.Prime 23 := by decide +kernel
private theorem pc7 : Nat.Prime 31 := by decide +kernel
private theorem pc8 : Nat.Prime 37 := by decide +kernel
private theorem pc9 : Nat.Prime 41 := by decide +kernel
private theorem pc10 : Nat.Prime 53 := by decide +kernel
private theorem pc11 : Nat.Prime 59 := by decide +kernel
private theorem pc12 : Nat.Prime 257 := by decide +kernel
private theorem pc13 : Nat.Prime 1297 := by decide +kernel

private theorem pc14 : Nat.Prime 65537 :=
  pock_of _ 1 3 3 [(2, 16)]
    (apCons pc0 apEmpty) (by decide +kernel)

private theorem pc15 : Nat.Prime 160001 :=
  pock_of _ 256 2 3 [(5, 4)]
    (apCons pc2 apEmpty) (by decide +kernel)

private theorem pc16 : Nat.Prime 331777 :=
  pock_of _ 81 5 3 [(2, 12)]
    (apCons pc0 apEmpty) (by decide +kernel)

private theorem pc17 : Nat.Prime 614657 :=
  pock_of _ 256 2 3 [(7, 4)]
    (apCons pc3 apEmpty) (by decide +kernel)

private theorem pc18 : Nat.Prime 1336337 :=
  pock_of _ 16 2 3 [(17, 4)]
    (apCons pc5 apEmpty) (by decide +kernel)

private theorem pc19 : Nat.Prime 4477457 :=
  pock_of _ 16 2 4 [(23, 4)]
    (apCons pc6 apEmpty) (by decide +kernel)

private theorem pc20 : Nat.Prime 5308417 :=
  pock_of _ 81 5 4 [(2, 16)]
    (apCons pc0 apEmpty) (by decide +kernel)

private theorem pc21 : Nat.Prime 8503057 :=
  pock_of _ 16 3 4 [(3, 12)]
    (apCons pc1 apEmpty) (by decide +kernel)

private theorem pc22 : Nat.Prime 9834497 :=
  pock_of _ 2401 3 4 [(2, 12)]
    (apCons pc0 apEmpty) (by decide +kernel)

private theorem pc23 : Nat.Prime 29986577 :=
  pock_of _ 16 2 4 [(37, 4)]
    (apCons pc8 apEmpty) (by decide +kernel)

private theorem pc24 : Nat.Prime 40960001 :=
  pock_of _ 625 3 4 [(2, 16)]
    (apCons pc0 apEmpty) (by decide +kernel)

private theorem pc25 : Nat.Prime 45212177 :=
  pock_of _ 16 2 4 [(41, 4)]
    (apCons pc9 apEmpty) (by decide +kernel)

private theorem pc26 : Nat.Prime 59969537 :=
  pock_of _ 4096 2 4 [(11, 4)]
    (apCons pc4 apEmpty) (by decide +kernel)

private theorem pc27 : Nat.Prime 65610001 :=
  pock_of _ 16 3 4 [(3, 8), (5, 4)]
    (apCons pc1 (apCons pc2 apEmpty)) (by decide +kernel)

private theorem pc28 : Nat.Prime 126247697 :=
  pock_of _ 16 2 4 [(53, 4)]
    (apCons pc10 apEmpty) (by decide +kernel)

private theorem pc29 : Nat.Prime 193877777 :=
  pock_of _ 16 2 4 [(59, 4)]
    (apCons pc11 apEmpty) (by decide +kernel)

private theorem pc30 : Nat.Prime 384160001 :=
  pock_of _ 256 2 5 [(7, 4), (5, 4)]
    (apCons pc3 (apCons pc2 apEmpty)) (by decide +kernel)

private theorem pc31 : Nat.Prime 723394817 :=
  pock_of _ 256 3 5 [(41, 4)]
    (apCons pc9 apEmpty) (by decide +kernel)

private theorem pc32 : Nat.Prime 1049760001 :=
  pock_of _ 256 3 5 [(3, 8), (5, 4)]
    (apCons pc1 (apCons pc2 apEmpty)) (by decide +kernel)

private theorem pc33 : Nat.Prime 1536953617 :=
  pock_of _ 16 3 5 [(11, 4), (3, 8)]
    (apCons pc4 (apCons pc1 apEmpty)) (by decide +kernel)

private theorem pc34 : Nat.Prime 2342560001 :=
  pock_of _ 256 3 5 [(11, 4), (5, 4)]
    (apCons pc4 (apCons pc2 apEmpty)) (by decide +kernel)

private theorem pc35 : Nat.Prime 3782742017 :=
  pock_of _ 4096 2 5 [(31, 4)]
    (apCons pc7 apEmpty) (by decide +kernel)

-- Only these 25 fourth powers need separate prime certificates.
private def qs : List ℕ :=
  [2, 4, 6, 16, 20, 24, 28, 34, 46, 48, 54, 56, 74, 80, 82, 88, 90, 106, 118, 140, 164, 180, 198, 220, 248]

private theorem qs_prime : ∀ q ∈ qs, Nat.Prime (q ^ 4 + 1) := by
  intro q h
  simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pc5
  · exact pc12
  · exact pc13
  · exact pc14
  · exact pc15
  · exact pc16
  · exact pc17
  · exact pc18
  · exact pc19
  · exact pc20
  · exact pc21
  · exact pc22
  · exact pc23
  · exact pc24
  · exact pc25
  · exact pc26
  · exact pc27
  · exact pc28
  · exact pc29
  · exact pc30
  · exact pc31
  · exact pc32
  · exact pc33
  · exact pc34
  · exact pc35

-- Byte i encodes one candidate q for n = 81 + i, least significant byte first.
private def offerBlock (i : ℕ) : ℕ :=
  cond (Nat.blt i 128)
    (0x302e1c38184a141c10181c1418060402101c06040206040214221036060402060402102250221c060402146a10301058300604020402381c2e181c1418101438101c060402060402140604020604020604021810143610300604020604020402381c1c181814141010302e1c060402021810141c101806040206040210220604)
    (0x4028c060402060402101c141810060402c606040206040210f8b4302e0604025052224a5a1cc61852145810383638360604022e763836228c221c3618dc142e10a4101cc606040204021852148c0604025a4a06040250302e367638302e22)

private def offer (i : ℕ) : ℕ :=
  (offerBlock i >>> (8 * (i % 128))) % 256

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
-- Trial division for the two primes smaller than 612 in each row.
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

private def test (i : ℕ) : Bool :=
  let n := 81 + i
  let q := offer i
  let p := 2 * n - 1 - q
  decide (223 ≤ i) ||
    (decide (0 < q) && qs.contains q && isPrimeTiny p && isPrimeTiny (p + 6) &&
      decide (p + q = 2 * n - 1))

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
private theorem verify_6_0 : checkTree test 6 0 = true :=
  checkTree_merge test 5 0 verify_5_0 verify_5_32
private theorem verify_6_64 : checkTree test 6 64 = true :=
  checkTree_merge test 5 64 verify_5_64 verify_5_96
private theorem verify_6_128 : checkTree test 6 128 = true :=
  checkTree_merge test 5 128 verify_5_128 verify_5_160
private theorem verify_6_192 : checkTree test 6 192 = true :=
  checkTree_merge test 5 192 verify_5_192 verify_5_224
private theorem verify_7_0 : checkTree test 7 0 = true :=
  checkTree_merge test 6 0 verify_6_0 verify_6_64
private theorem verify_7_128 : checkTree test 7 128 = true :=
  checkTree_merge test 6 128 verify_6_128 verify_6_192
private theorem verify_8_0 : checkTree test 8 0 = true :=
  checkTree_merge test 7 0 verify_7_0 verify_7_128

private theorem interval (n : ℕ) (hl : 80 < n) (hu : n ≤ 303) :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * n - 1 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 81 ≤ n by omega)
  have hi : i < 223 := by omega
  have h := checkTree_sound test 8 0 verify_8_0 i (Nat.zero_le _) (by omega)
  let q := offer i
  let p := 2 * (81 + i) - 1 - q
  change (decide (223 ≤ i) ||
    (decide (0 < q) && qs.contains q && isPrimeTiny p && isPrimeTiny (p + 6) &&
      decide (p + q = 2 * (81 + i) - 1))) = true at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff] at h
  rcases h with hbad | ⟨⟨⟨⟨hq, hm⟩, hp⟩, hp'⟩, he⟩
  · omega
  · exact ⟨p, q, hq, isPrimeTiny_sound (by omega) hp, isPrimeTiny_sound (by omega) hp',
      qs_prime q hm, he⟩

end PrimeSums

theorem OMA.solution : OMA.R_oeis_a230261_R1_H2_R1_H2_R1.H1 := by
  intro n _ hu hl
  exact PrimeSums.interval n hl hu
