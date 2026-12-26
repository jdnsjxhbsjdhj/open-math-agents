import OMAReductions.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The finite range `443215 < k ≤ 3589007` by windowed bitmask sieves in the kernel.

The range is cut into chunks of `2 ^ 17` values of `k` (the last chunk overshoots). For a chunk starting at `k0`, put
`L = 6 k0 + 1`.

* `sieveTo L W n` has bit `i` set for each `i ≤ W` such that `L + i` has a divisor `d`,
  `5 ≤ d ≤ n + 1`, `d` prime to `6`.
* A number `L + i` with `i ≤ W`, `(L + i) % 6 = 5` and `L + i < (n + 2) ^ 2` is prime when
  bit `i` of the sieve is clear.
* `mults 6 17` has bit `6 j` set for each `j < 2 ^ 17`: the values `6 (k0 + j) + 1`.
* `uncovered` is this mask and the shifted sieves over the primes `q` of the chunk list.
  It is zero, so each `k` in the chunk has a prime `q` with `2 q + 6 k + 1` prime.
-/

namespace OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- Bits at the multiples `q * j`, `j < 2 ^ t`, by doubling. -/
def mults (q t : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun i d => Nat.lor d (Nat.shiftLeft d (q * 2 ^ i))) t

def width (W q : Nat) : Nat := Nat.log2 (W / q) + 1

/-- Offset of the first multiple of `d` at or above `L`. -/
def off (L d : Nat) : Nat := (d - L % d) % d

def good (d : Nat) : Bool := decide (d % 2 = 1) && decide (d % 3 ≠ 0)

/-- Union, in the window above `L`, of the multiples of the `d ≤ n + 1` prime to `6`. -/
def sieveTo (L W n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i a => cond (good (i + 2))
      (Nat.lor a (Nat.shiftLeft (mults (i + 2) (width W (i + 2))) (off L (i + 2)))) a) n

def uncovered (M S : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) M
    (fun p _ a => Nat.land a (Nat.shiftRight S (2 * p))) l

def isZero (n : Nat) : Bool := Nat.beq n 0

theorem eq_zero_of (n : Nat) (h : isZero n = true) : n = 0 := Nat.eq_of_beq_eq_true h

/-- Trial division by `2, ..., 35`, enough for `p < 1296`. -/
def qPr (p : Nat) : Bool :=
  Nat.beq (p % 6) 5 && Nat.blt 2 p && Nat.blt p 1200 &&
    (List.range 36).all (fun m => Nat.blt m 2 || Nat.ble p m || !(Nat.beq (p % m) 0))

theorem mults_bit (q t : Nat) : ∀ j, j < 2 ^ t → (mults q t).testBit (q * j) = true := by
  induction t with
  | zero =>
    intro j hj
    have : j = 0 := by simpa using hj
    subst this
    simp [mults]
  | succ t ih =>
    intro j hj
    have e : mults q (t + 1) = mults q t ||| (mults q t <<< (q * 2 ^ t)) := rfl
    rw [e, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : j < 2 ^ t
    · simp [ih j h]
    · have h1 : 2 ^ t ≤ j := by omega
      have h2 : q * 2 ^ t ≤ q * j := Nat.mul_le_mul_left q h1
      have h3 : j - 2 ^ t < 2 ^ t := by rw [pow_succ] at hj; omega
      have h4 : q * j - q * 2 ^ t = q * (j - 2 ^ t) := (Nat.mul_sub q j (2 ^ t)).symm
      simp [h2, h4, ih _ h3]

theorem off_spec (L d i : Nat) (hd : 0 < d) (h : d ∣ L + i) : i = off L d + d * (i / d) := by
  have hb : L % d < d := Nat.mod_lt _ hd
  have he : i % d < d := Nat.mod_lt _ hd
  have hdiv := Nat.div_add_mod i d
  have hm : (L % d + i % d) % d = 0 := by
    rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd h
  have hsum : L % d + i % d = 0 ∨ L % d + i % d = d := by
    by_cases hlt : L % d + i % d < d
    · left; rwa [Nat.mod_eq_of_lt hlt] at hm
    · right
      have h2 : L % d + i % d - d < d := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2] at hm
      omega
  have hoff : off L d = i % d := by
    unfold off
    rcases hsum with hs | hs
    · have h0 : L % d = 0 := by omega
      have h0' : i % d = 0 := by omega
      rw [h0, h0', Nat.sub_zero, Nat.mod_self]
    · have hpos : 0 < L % d := by omega
      have : d - L % d = i % d := by omega
      rw [this, Nat.mod_eq_of_lt he]
  rw [hoff]; omega

theorem sieveTo_bit (L W n : Nat) : ∀ q i, 2 ≤ q → q < n + 2 → q % 2 = 1 → q % 3 ≠ 0 →
    q ∣ L + i → i ≤ W → (sieveTo L W n).testBit i = true := by
  induction n with
  | zero => intro q i h1 h2; omega
  | succ n ih =>
    intro q i h1 h2 hq2 hq3 hd hi
    have e : sieveTo L W (n + 1) =
        cond (good (n + 2))
          (sieveTo L W n ||| (mults (n + 2) (width W (n + 2)) <<< off L (n + 2)))
          (sieveTo L W n) := rfl
    rw [e]
    by_cases h : q < n + 2
    · have hb := ih q i h1 h hq2 hq3 hd hi
      cases good (n + 2) with
      | false => exact hb
      | true => simp [Nat.testBit_or, hb]
    · have hq : q = n + 2 := by omega
      subst hq
      have hg : good (n + 2) = true := by simp [good, hq2, hq3]
      rw [hg]
      have hsp := off_spec L (n + 2) i (by omega) hd
      have hj : i / (n + 2) ≤ W / (n + 2) := Nat.div_le_div_right hi
      have hj' : i / (n + 2) < 2 ^ width W (n + 2) := lt_of_le_of_lt hj Nat.lt_log2_self
      have hb := mults_bit (n + 2) _ _ hj'
      have hge : off L (n + 2) ≤ i := by omega
      have hsub : i - off L (n + 2) = (n + 2) * (i / (n + 2)) := by omega
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hge, hsub, hb]

theorem prime_of_clear (L W n i : Nat) (h6 : (L + i) % 6 = 5) (hi : i ≤ W)
    (hsq : L + i < (n + 2) ^ 2) (h : (sieveTo L W n).testBit i = false) :
    (L + i).Prime := by
  by_contra hp
  have hs1 : 2 ≤ L + i := by omega
  have hsq' := Nat.minFac_sq_le_self (by omega : 0 < L + i) hp
  have hm : (Nat.minFac (L + i)).Prime := Nat.minFac_prime (by omega)
  have hdv := Nat.minFac_dvd (L + i)
  have hle : Nat.minFac (L + i) < n + 2 := by
    by_contra hc
    have : (n + 2) ^ 2 ≤ Nat.minFac (L + i) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hm2 : Nat.minFac (L + i) % 2 = 1 := by
    by_contra hc
    have h2 : 2 ∣ L + i := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hdv
    omega
  have hm3 : Nat.minFac (L + i) % 3 ≠ 0 := by
    intro hc
    have h3 : 3 ∣ L + i := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hc) hdv
    omega
  have hb := sieveTo_bit L W n _ i hm.two_le hle hm2 hm3 hdv hi
  rw [h] at hb
  exact Bool.noConfusion hb

theorem uncovered_bit (M S i : Nat) (hi : M.testBit i = true) : ∀ l : List Nat,
    (uncovered M S l).testBit i = false →
      ∃ p ∈ l, S.testBit (2 * p + i) = false := by
  intro l
  induction l with
  | nil =>
    intro h
    have h' : M.testBit i = false := h
    rw [hi] at h'
    exact Bool.noConfusion h'
  | cons p l ih =>
    intro h
    have h' : (uncovered M S l &&& (S >>> (2 * p))).testBit i = false := h
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_false_iff] at h'
    rcases h' with h' | h'
    · obtain ⟨r, hr, hb⟩ := ih h'
      exact ⟨r, List.mem_cons_of_mem _ hr, hb⟩
    · exact ⟨p, List.mem_cons_self, h'⟩

theorem qPr_sound (p : Nat) (h : qPr p = true) : p.Prime ∧ p % 6 = 5 ∧ p < 1200 := by
  simp only [qPr, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, h1, h3⟩
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hp
  have hm : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have hle : Nat.minFac p < 36 := by
    by_contra hc
    have : 36 ^ 2 ≤ Nat.minFac p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hlt : Nat.minFac p < p := (Nat.not_prime_iff_minFac_lt (by omega)).1 hp
  have h2' := hm.two_le
  have hmod : p % Nat.minFac p = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  have h5 := List.all_eq_true.1 h4 _ (List.mem_range.2 hle)
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, hmod] at h5
  rcases h5 with (h5 | h5) | h5
  · omega
  · omega
  · exact absurd h5 (by decide)

theorem cover_chunk (k0 W n : Nat) (pl : List Nat) (hW : 6 * (2 ^ 17 - 1) + 2 * 1199 ≤ W)
    (hsq : 6 * k0 + 1 + W < (n + 2) ^ 2) (hpl : pl.all qPr = true)
    (hz : isZero (uncovered (mults 6 17) (sieveTo (6 * k0 + 1) W n) pl) = true)
    (k : Nat) (h1 : k0 ≤ k) (h2 : k < k0 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime := by
  have h0 := eq_zero_of _ hz
  have hj : k - k0 < 2 ^ 17 := by omega
  have hm := mults_bit 6 17 (k - k0) hj
  obtain ⟨p, hp, hb⟩ := uncovered_bit _ _ _ hm pl (by rw [h0]; exact Nat.zero_testBit _)
  obtain ⟨hpp, h6, hlt⟩ := qPr_sound p (List.all_eq_true.1 hpl p hp)
  have hle : 2 * p + 6 * (k - k0) ≤ W := by omega
  have hc := prime_of_clear (6 * k0 + 1) W n _ (by omega) hle (by omega) hb
  have e : 6 * k0 + 1 + (2 * p + 6 * (k - k0)) = 2 * p + (6 * k + 1) := by omega
  rw [e] at hc
  exact ⟨p, hpp, h6, hc⟩

def plist0 : List Nat := [11, 17, 23, 29, 41, 47, 53, 71, 83, 89, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 383, 389, 401, 419, 431, 449, 461]

theorem plist0_ok : plist0.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc0 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 2659297 788832 1855) plist0) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover0 (k : Nat) (h1 : 443216 ≤ k) (h2 : k < 443216 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 443216 788832 1855 plist0 (by norm_num) (by norm_num) plist0_ok unc0.2 k h1 h2

def plist1 : List Nat := [11, 17, 41, 47, 53, 59, 71, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 263, 269, 281, 293, 311, 317, 353, 359, 383, 389, 401, 419, 431, 443, 449, 467, 503, 509]

theorem plist1_ok : plist1.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc1 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 3445729 788832 2056) plist1) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover1 (k : Nat) (h1 : 574288 ≤ k) (h2 : k < 574288 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 574288 788832 2056 plist1 (by norm_num) (by norm_num) plist1_ok unc1.2 k h1 h2

def plist2 : List Nat := [17, 41, 47, 53, 71, 83, 89, 101, 107, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 503]

theorem plist2_ok : plist2.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc2 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 4232161 788832 2239) plist2) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover2 (k : Nat) (h1 : 705360 ≤ k) (h2 : k < 705360 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 705360 788832 2239 plist2 (by norm_num) (by norm_num) plist2_ok unc2.2 k h1 h2

def plist3 : List Nat := [5, 11, 29, 41, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 443, 449, 617]

theorem plist3_ok : plist3.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc3 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 5018593 788832 2408) plist3) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover3 (k : Nat) (h1 : 836432 ≤ k) (h2 : k < 836432 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 836432 788832 2408 plist3 (by norm_num) (by norm_num) plist3_ok unc3.2 k h1 h2

def plist4 : List Nat := [5, 17, 41, 59, 71, 89, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 461, 467, 479, 491, 521]

theorem plist4_ok : plist4.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc4 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 5805025 788832 2566) plist4) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover4 (k : Nat) (h1 : 967504 ≤ k) (h2 : k < 967504 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 967504 788832 2566 plist4 (by norm_num) (by norm_num) plist4_ok unc4.2 k h1 h2

def plist5 : List Nat := [5, 11, 23, 41, 47, 53, 71, 89, 101, 107, 131, 149, 167, 173, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 467, 491, 503, 557]

theorem plist5_ok : plist5.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc5 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 6591457 788832 2715) plist5) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover5 (k : Nat) (h1 : 1098576 ≤ k) (h2 : k < 1098576 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 1098576 788832 2715 plist5 (by norm_num) (by norm_num) plist5_ok unc5.2 k h1 h2

def plist6 : List Nat := [5, 23, 29, 41, 53, 59, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 233, 239, 251, 257, 269, 281, 293, 311, 317, 347, 353, 359, 383, 419, 431, 443, 449, 461, 491, 503, 521]

theorem plist6_ok : plist6.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc6 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 7377889 788832 2856) plist6) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover6 (k : Nat) (h1 : 1229648 ≤ k) (h2 : k < 1229648 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 1229648 788832 2856 plist6 (by norm_num) (by norm_num) plist6_ok unc6.2 k h1 h2

def plist7 : List Nat := [5, 17, 29, 41, 53, 59, 71, 83, 89, 101, 107, 113, 131, 149, 167, 173, 191, 197, 233, 239, 251, 257, 269, 281, 293, 311, 317, 347, 353, 383, 389, 401, 419, 431, 449, 461, 467, 479, 509, 557, 569, 599]

theorem plist7_ok : plist7.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc7 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 8164321 788832 2991) plist7) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover7 (k : Nat) (h1 : 1360720 ≤ k) (h2 : k < 1360720 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 1360720 788832 2991 plist7 (by norm_num) (by norm_num) plist7_ok unc7.2 k h1 h2

def plist8 : List Nat := [5, 11, 23, 47, 53, 59, 83, 89, 101, 107, 113, 131, 137, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 281, 293, 311, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 491, 503, 521]

theorem plist8_ok : plist8.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc8 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 8950753 788832 3119) plist8) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover8 (k : Nat) (h1 : 1491792 ≤ k) (h2 : k < 1491792 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 1491792 788832 3119 plist8 (by norm_num) (by norm_num) plist8_ok unc8.2 k h1 h2

def plist9 : List Nat := [23, 29, 41, 53, 59, 71, 89, 101, 107, 113, 131, 137, 173, 179, 191, 227, 233, 239, 251, 257, 263, 269, 281, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 467, 503, 509, 557, 563, 587, 647]

theorem plist9_ok : plist9.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc9 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 9737185 788832 3243) plist9) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover9 (k : Nat) (h1 : 1622864 ≤ k) (h2 : k < 1622864 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 1622864 788832 3243 plist9 (by norm_num) (by norm_num) plist9_ok unc9.2 k h1 h2

def plist10 : List Nat := [17, 23, 29, 41, 47, 59, 71, 83, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 257, 263, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 491, 557, 593, 599]

theorem plist10_ok : plist10.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc10 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 10523617 788832 3362) plist10) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover10 (k : Nat) (h1 : 1753936 ≤ k) (h2 : k < 1753936 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 1753936 788832 3362 plist10 (by norm_num) (by norm_num) plist10_ok unc10.2 k h1 h2

def plist11 : List Nat := [11, 17, 23, 29, 41, 71, 83, 89, 107, 131, 137, 149, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 467, 479, 491, 503, 509, 557, 653]

theorem plist11_ok : plist11.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc11 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 11310049 788832 3477) plist11) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover11 (k : Nat) (h1 : 1885008 ≤ k) (h2 : k < 1885008 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 1885008 788832 3477 plist11 (by norm_num) (by norm_num) plist11_ok unc11.2 k h1 h2

def plist12 : List Nat := [5, 11, 17, 29, 41, 53, 59, 71, 89, 101, 107, 113, 137, 149, 167, 173, 191, 197, 227, 233, 239, 251, 257, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 461, 467, 479, 557, 587]

theorem plist12_ok : plist12.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc12 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 12096481 788832 3588) plist12) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover12 (k : Nat) (h1 : 2016080 ≤ k) (h2 : k < 2016080 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 2016080 788832 3588 plist12 (by norm_num) (by norm_num) plist12_ok unc12.2 k h1 h2

def plist13 : List Nat := [5, 17, 23, 29, 41, 59, 71, 83, 89, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 461, 467, 479, 503]

theorem plist13_ok : plist13.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc13 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 12882913 788832 3696) plist13) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover13 (k : Nat) (h1 : 2147152 ≤ k) (h2 : k < 2147152 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 2147152 788832 3696 plist13 (by norm_num) (by norm_num) plist13_ok unc13.2 k h1 h2

def plist14 : List Nat := [17, 59, 71, 83, 89, 107, 131, 137, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 491, 509, 569, 587, 593, 701]

theorem plist14_ok : plist14.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc14 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 13669345 788832 3801) plist14) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover14 (k : Nat) (h1 : 2278224 ≤ k) (h2 : k < 2278224 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 2278224 788832 3801 plist14 (by norm_num) (by norm_num) plist14_ok unc14.2 k h1 h2

def plist15 : List Nat := [5, 11, 17, 29, 41, 71, 83, 101, 107, 113, 131, 167, 173, 179, 191, 197, 227, 233, 239, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 467, 479, 509, 521, 557, 569, 587, 593]

theorem plist15_ok : plist15.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc15 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 14455777 788832 3903) plist15) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover15 (k : Nat) (h1 : 2409296 ≤ k) (h2 : k < 2409296 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 2409296 788832 3903 plist15 (by norm_num) (by norm_num) plist15_ok unc15.2 k h1 h2

def plist16 : List Nat := [5, 11, 23, 47, 53, 59, 71, 83, 101, 113, 131, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 419, 431, 443, 449, 461, 467, 491, 503, 509, 557, 587, 641]

theorem plist16_ok : plist16.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc16 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 15242209 788832 4002) plist16) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover16 (k : Nat) (h1 : 2540368 ≤ k) (h2 : k < 2540368 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 2540368 788832 4002 plist16 (by norm_num) (by norm_num) plist16_ok unc16.2 k h1 h2

def plist17 : List Nat := [5, 11, 29, 53, 59, 89, 101, 107, 113, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 503, 521, 557, 569, 587]

theorem plist17_ok : plist17.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc17 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 16028641 788832 4099) plist17) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover17 (k : Nat) (h1 : 2671440 ≤ k) (h2 : k < 2671440 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 2671440 788832 4099 plist17 (by norm_num) (by norm_num) plist17_ok unc17.2 k h1 h2

def plist18 : List Nat := [23, 29, 41, 47, 53, 59, 71, 83, 107, 113, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 491, 503, 521, 557]

theorem plist18_ok : plist18.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc18 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 16815073 788832 4194) plist18) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover18 (k : Nat) (h1 : 2802512 ≤ k) (h2 : k < 2802512 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 2802512 788832 4194 plist18 (by norm_num) (by norm_num) plist18_ok unc18.2 k h1 h2

def plist19 : List Nat := [5, 29, 47, 59, 71, 83, 89, 107, 113, 167, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 491, 503, 509, 521, 557, 587, 593]

theorem plist19_ok : plist19.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc19 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 17601505 788832 4287) plist19) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover19 (k : Nat) (h1 : 2933584 ≤ k) (h2 : k < 2933584 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 2933584 788832 4287 plist19 (by norm_num) (by norm_num) plist19_ok unc19.2 k h1 h2

def plist20 : List Nat := [5, 17, 47, 59, 71, 89, 101, 107, 113, 137, 149, 167, 173, 179, 191, 197, 233, 239, 251, 257, 263, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 449, 461, 479, 491, 503, 509, 557, 563, 587, 593, 617]

theorem plist20_ok : plist20.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc20 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 18387937 788832 4378) plist20) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover20 (k : Nat) (h1 : 3064656 ≤ k) (h2 : k < 3064656 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 3064656 788832 4378 plist20 (by norm_num) (by norm_num) plist20_ok unc20.2 k h1 h2

def plist21 : List Nat := [17, 29, 41, 71, 83, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 491, 509, 557, 563, 569]

theorem plist21_ok : plist21.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc21 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 19174369 788832 4467) plist21) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover21 (k : Nat) (h1 : 3195728 ≤ k) (h2 : k < 3195728 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 3195728 788832 4467 plist21 (by norm_num) (by norm_num) plist21_ok unc21.2 k h1 h2

def plist22 : List Nat := [5, 17, 29, 47, 59, 83, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 653, 659]

theorem plist22_ok : plist22.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc22 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 19960801 788832 4554) plist22) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover22 (k : Nat) (h1 : 3326800 ≤ k) (h2 : k < 3326800 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 3326800 788832 4554 plist22 (by norm_num) (by norm_num) plist22_ok unc22.2 k h1 h2

def plist23 : List Nat := [5, 11, 17, 29, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 503, 521, 557, 569]

theorem plist23_ok : plist23.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc23 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 20747233 788832 4639) plist23) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover23 (k : Nat) (h1 : 3457872 ≤ k) (h2 : k < 3457872 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 3457872 788832 4639 plist23 (by norm_num) (by norm_num) plist23_ok unc23.2 k h1 h2

def plist24 : List Nat := [5, 11, 23, 29, 41, 47, 53, 59, 71, 89, 101, 113, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 431, 443, 449, 461, 467, 491, 509, 683]

theorem plist24_ok : plist24.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc24 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 21533665 788832 4723) plist24) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover24 (k : Nat) (h1 : 3588944 ≤ k) (h2 : k < 3588944 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 3588944 788832 4723 plist24 (by norm_num) (by norm_num) plist24_ok unc24.2 k h1 h2

theorem cover (k : Nat) (h1 : 443215 < k) (h2 : k ≤ 3589007) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime := by
  by_cases c0 : k < 443216 + 2 ^ 17
  · exact cover0 k (by omega) c0
  by_cases c1 : k < 574288 + 2 ^ 17
  · exact cover1 k (by omega) c1
  by_cases c2 : k < 705360 + 2 ^ 17
  · exact cover2 k (by omega) c2
  by_cases c3 : k < 836432 + 2 ^ 17
  · exact cover3 k (by omega) c3
  by_cases c4 : k < 967504 + 2 ^ 17
  · exact cover4 k (by omega) c4
  by_cases c5 : k < 1098576 + 2 ^ 17
  · exact cover5 k (by omega) c5
  by_cases c6 : k < 1229648 + 2 ^ 17
  · exact cover6 k (by omega) c6
  by_cases c7 : k < 1360720 + 2 ^ 17
  · exact cover7 k (by omega) c7
  by_cases c8 : k < 1491792 + 2 ^ 17
  · exact cover8 k (by omega) c8
  by_cases c9 : k < 1622864 + 2 ^ 17
  · exact cover9 k (by omega) c9
  by_cases c10 : k < 1753936 + 2 ^ 17
  · exact cover10 k (by omega) c10
  by_cases c11 : k < 1885008 + 2 ^ 17
  · exact cover11 k (by omega) c11
  by_cases c12 : k < 2016080 + 2 ^ 17
  · exact cover12 k (by omega) c12
  by_cases c13 : k < 2147152 + 2 ^ 17
  · exact cover13 k (by omega) c13
  by_cases c14 : k < 2278224 + 2 ^ 17
  · exact cover14 k (by omega) c14
  by_cases c15 : k < 2409296 + 2 ^ 17
  · exact cover15 k (by omega) c15
  by_cases c16 : k < 2540368 + 2 ^ 17
  · exact cover16 k (by omega) c16
  by_cases c17 : k < 2671440 + 2 ^ 17
  · exact cover17 k (by omega) c17
  by_cases c18 : k < 2802512 + 2 ^ 17
  · exact cover18 k (by omega) c18
  by_cases c19 : k < 2933584 + 2 ^ 17
  · exact cover19 k (by omega) c19
  by_cases c20 : k < 3064656 + 2 ^ 17
  · exact cover20 k (by omega) c20
  by_cases c21 : k < 3195728 + 2 ^ 17
  · exact cover21 k (by omega) c21
  by_cases c22 : k < 3326800 + 2 ^ 17
  · exact cover22 k (by omega) c22
  by_cases c23 : k < 3457872 + 2 ^ 17
  · exact cover23 k (by omega) c23
  exact cover24 k (by omega) (by omega)

end OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k h1 h2 _ _
  exact OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.cover k h1 h2

