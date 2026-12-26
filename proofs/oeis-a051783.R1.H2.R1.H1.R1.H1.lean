import OMAReductions.R_oeis_a051783_R1_H2_R1_H1_R1
import Mathlib

-- Step oeis-a051783.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a051783.R1.H2.R1.H1.R1
-- Credit: @mattdax
-- H1 := ∀ k : ℕ, k ≤ 300 → k % 6 = 1 → 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] → Nat.Prime (n k)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/208838 (via LTS Wiki)
-- Credit: @thread3d
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/357993
-- Reuse the Pocklington verifier, with new certificates for the large primes here.
namespace BaseThree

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
private theorem pc1 : Nat.Prime 5 := by decide +kernel
private theorem pc2 : Nat.Prime 7 := by decide +kernel
private theorem pc3 : Nat.Prime 29 := by decide +kernel
private theorem pc4 : Nat.Prime 61 := by decide +kernel
private theorem pc5 : Nat.Prime 73 := by decide +kernel
private theorem pc6 : Nat.Prime 211 := by decide +kernel
private theorem pc7 : Nat.Prime 239 := by decide +kernel
private theorem pc8 : Nat.Prime 883 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem pc9 : Nat.Prime 2917 := by decide +kernel

private theorem pc10 : Nat.Prime 10513 :=
  pock_of _ 9 5 2 [(73, 1), (2, 4)]
    (apCons pc5 (apCons pc0 apEmpty)) (by decide +kernel)

private theorem pc11 : Nat.Prime 14153 :=
  pock_of _ 8 2 2 [(61, 1), (29, 1)]
    (apCons pc4 (apCons pc3 apEmpty)) (by decide +kernel)

private theorem pc12 : Nat.Prime 19427 :=
  pock_of _ 22 2 3 [(883, 1)]
    (apCons pc8 apEmpty) (by decide +kernel)

private theorem pc13 : Nat.Prime 245029 :=
  pock_of _ 84 2 3 [(2917, 1)]
    (apCons pc9 apEmpty) (by decide +kernel)

private theorem pc14 : Nat.Prime 374753 :=
  pock_of _ 32 2 3 [(239, 1), (7, 2)]
    (apCons pc7 (apCons pc2 apEmpty)) (by decide +kernel)

private theorem pc15 : Nat.Prime 699373 :=
  pock_of _ 36 2 3 [(19427, 1)]
    (apCons pc12 apEmpty) (by decide +kernel)

private theorem pc16 : Nat.Prime 2450291 :=
  pock_of _ 10 2 4 [(245029, 1)]
    (apCons pc13 apEmpty) (by decide +kernel)

private theorem pc17 : Nat.Prime 10723261 :=
  pock_of _ 1020 2 4 [(10513, 1)]
    (apCons pc10 apEmpty) (by decide +kernel)

private theorem pc18 : Nat.Prime 102912223 :=
  pock_of _ 42 2 4 [(2450291, 1)]
    (apCons pc16 apEmpty) (by decide +kernel)

private theorem pc19 : Nat.Prime 1029122231 :=
  pock_of _ 10 2 5 [(102912223, 1)]
    (apCons pc18 apEmpty) (by decide +kernel)

private theorem pc20 : Nat.Prime 279862498427 :=
  pock_of _ 400162 2 6 [(699373, 1)]
    (apCons pc15 apEmpty) (by decide +kernel)

private theorem pc21 : Nat.Prime 5143849184917 :=
  pock_of _ 65052 2 7 [(374753, 1), (211, 1)]
    (apCons pc14 (apCons pc6 apEmpty)) (by decide +kernel)

private theorem pc22 : Nat.Prime 1069920630462737 :=
  pock_of _ 208 2 8 [(5143849184917, 1)]
    (apCons pc21 apEmpty) (by decide +kernel)

private theorem pc23 : Nat.Prime 7061686540772491 :=
  pock_of _ 46530 2 8 [(10723261, 1), (14153, 1)]
    (apCons pc17 (apCons pc11 apEmpty)) (by decide +kernel)

private theorem pc24 : Nat.Prime 464179380166025347 :=
  pock_of _ 1658598 2 9 [(279862498427, 1)]
    (apCons pc20 apEmpty) (by decide +kernel)

private theorem pc25 : Nat.Prime 802440472847052751 :=
  pock_of _ 750 2 9 [(1069920630462737, 1)]
    (apCons pc22 apEmpty) (by decide +kernel)

private theorem pc26 : Nat.Prime 17735794220172313692220944999595159 :=
  pock_of _ 22102317642635658 2 17 [(802440472847052751, 1)]
    (apCons pc25 apEmpty) (by decide +kernel)

private theorem pc27 : Nat.Prime 984743307245363285977763833773659863079671 :=
  pock_of _ 2061437792213310 2 20 [(464179380166025347, 1), (1029122231, 1)]
    (apCons pc24 (apCons pc19 apEmpty)) (by decide +kernel)

private theorem pc28 : Nat.Prime 2088595827392656793085408064780643444068898148936888424953199350269 :=
  pock_of _ 117761618197911458055460722078052 2 32 [(17735794220172313692220944999595159, 1)]
    (apCons pc26 apEmpty) (by decide +kernel)

private theorem pc29 : Nat.Prime 13289078263368535010350719491824534628404827374597126975388693711018284879396957772210874852435860862184279107709 :=
  pock_of _ 1911011873445472797352141721436288330326429693089126828 2 54 [(984743307245363285977763833773659863079671, 1), (7061686540772491, 1)]
    (apCons pc27 (apCons pc23 apEmpty)) (by decide +kernel)

open OMA.S_oeis_a051783 (n)

-- Bound the exponent before using the modular power recurrence. 68
-- blocks of seven bits suffice, including the upper endpoint k = 300.
private def test (k : ℕ) : Bool :=
  if k % 6 = 1 then
    let x := n k
    let e := (x-1)/2
    decide (e < 128^68) &&
      decide (pm 68 2 e x ≠ (x-1) % x ∨ k = 1 ∨ k = 139 ∨ k = 235)
  else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem tested : (List.range 301).all test = true := by decide +kernel

theorem surviving (k : ℕ) (hu : k ≤ 300) (hr : k % 6 = 1)
    (h : 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k]) : k = 1 ∨ k = 139 ∨ k = 235 := by
  have ht := List.all_eq_true.mp tested k (List.mem_range.mpr (by omega))
  simp only [test, hr, if_true, Bool.and_eq_true, decide_eq_true_eq] at ht
  apply ht.2.resolve_left
  intro hne
  exact hne ((pm_eq _ _ _ _ ht.1).trans h)

theorem result (k : ℕ) (hu : k ≤ 300) (hr : k % 6 = 1)
    (h : 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k]) : Nat.Prime (n k) := by
  rcases surviving k hu hr h with rfl | rfl | rfl
  · exact pc1
  · exact pc28
  · exact pc29

end BaseThree

theorem OMA.solution : OMA.R_oeis_a051783_R1_H2_R1_H1_R1.H1 := by
  exact BaseThree.result

