import OMAReductions.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The finite range `312143 < k ≤ 443215` by a bitmask sieve in the kernel.

* `sieve` has bit `s` set for each `s ≤ 2661000` with a divisor `d`, `5 ≤ d ≤ 1631`,
  `d` prime to `6`.
* A number `s ≤ 2661000` with `s % 6 = 5` is prime when bit `s` of `sieve` is clear,
  because `s < 1632 ^ 2` and `2, 3` do not divide `s`.
* `mask` has bit `6 k + 1` set for each `k` in the range.
* `uncovered` is `mask` and the shifted sieves over the primes `q` of `plist`.
  It is zero, so each `k` in the range has a prime `q` with `2 q + 6 k + 1` prime.
-/

namespace OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- Bits at the multiples `q * j`, `j < 2 ^ t`, by doubling. -/
def mults (q t : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun i d => Nat.lor d (Nat.shiftLeft d (q * 2 ^ i))) t

def width (q : Nat) : Nat := Nat.log2 (2661000 / q) + 1

def good (d : Nat) : Bool := decide (d % 2 = 1) && decide (d % 3 ≠ 0)

/-- Union of the multiples of the `d ≤ n + 1` prime to `6`. -/
def sieveTo (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i a => cond (good (i + 2)) (Nat.lor a (mults (i + 2) (width (i + 2)))) a) n

def sieve : Nat := sieveTo 1630

def mask : Nat := Nat.shiftLeft (mults 6 17) 1872865

def plist : List Nat := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 461, 683]

def uncovered (M S : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) M
    (fun p _ a => Nat.land a (Nat.shiftRight S (2 * p))) l

def isZero (n : Nat) : Bool := Nat.beq n 0

theorem eq_zero_of (n : Nat) (h : isZero n = true) : n = 0 := Nat.eq_of_beq_eq_true h

/-- Trial division by `2, ..., 35`, enough for `p < 1296`. -/
def qPr (p : Nat) : Bool :=
  Nat.beq (p % 6) 5 && Nat.blt 2 p && Nat.blt p 684 &&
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

theorem sieveTo_bit (n : Nat) : ∀ q s, 2 ≤ q → q < n + 2 → q % 2 = 1 → q % 3 ≠ 0 →
    q ∣ s → s ≤ 2661000 → (sieveTo n).testBit s = true := by
  induction n with
  | zero => intro q s h1 h2; omega
  | succ n ih =>
    intro q s h1 h2 hq2 hq3 hd hs
    have e : sieveTo (n + 1) =
        cond (good (n + 2)) (sieveTo n ||| mults (n + 2) (width (n + 2))) (sieveTo n) := rfl
    rw [e]
    by_cases h : q < n + 2
    · have hb := ih q s h1 h hq2 hq3 hd hs
      cases good (n + 2) with
      | false => exact hb
      | true => simp [Nat.testBit_or, hb]
    · have hq : q = n + 2 := by omega
      subst hq
      have hg : good (n + 2) = true := by simp [good, hq2, hq3]
      rw [hg]
      obtain ⟨j, rfl⟩ := hd
      have hj : j ≤ 2661000 / (n + 2) := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
        exact hs
      have hj' : j < 2 ^ width (n + 2) := lt_of_le_of_lt hj Nat.lt_log2_self
      simp [Nat.testBit_or, mults_bit (n + 2) _ j hj']

theorem prime_of_clear (s : Nat) (h6 : s % 6 = 5) (hs : s ≤ 2661000)
    (h : sieve.testBit s = false) : s.Prime := by
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < s) hp
  have hm : (Nat.minFac s).Prime := Nat.minFac_prime (by omega)
  have hdv := Nat.minFac_dvd s
  have hle : Nat.minFac s < 1630 + 2 := by
    by_contra hc
    have : 1632 ^ 2 ≤ Nat.minFac s ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hm2 : Nat.minFac s % 2 = 1 := by
    by_contra hc
    have h2 : 2 ∣ s := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hdv
    omega
  have hm3 : Nat.minFac s % 3 ≠ 0 := by
    intro hc
    have h3 : 3 ∣ s := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hc) hdv
    omega
  have hb := sieveTo_bit 1630 _ s hm.two_le hle hm2 hm3 hdv hs
  have h' : (sieveTo 1630).testBit s = false := h
  rw [h'] at hb
  exact Bool.noConfusion hb

theorem mask_bit (k : Nat) (h1 : 312143 < k) (h2 : k ≤ 443215) :
    mask.testBit (6 * k + 1) = true := by
  have hj : k - 312144 < 2 ^ 17 := by norm_num; omega
  have hb := mults_bit 6 17 (k - 312144) hj
  have e : 6 * k + 1 - 1872865 = 6 * (k - 312144) := by omega
  have e2 : mask = mults 6 17 <<< 1872865 := rfl
  rw [e2, Nat.testBit_shiftLeft, e, hb]
  simp
  omega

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

theorem qPr_sound (p : Nat) (h : qPr p = true) : p.Prime ∧ p % 6 = 5 ∧ p < 684 := by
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

theorem plist_ok : plist.all qPr = true := by decide +kernel

theorem uncovered_zero : isZero (uncovered mask sieve plist) = true := by
  decide +kernel

theorem cover (k : Nat) (h1 : 312143 < k) (h2 : k ≤ 443215) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime := by
  have h0 : uncovered mask sieve plist = 0 := eq_zero_of _ uncovered_zero
  obtain ⟨p, hp, hb⟩ := uncovered_bit mask sieve (6 * k + 1) (mask_bit k h1 h2) plist
    (by rw [h0]; exact Nat.zero_testBit _)
  obtain ⟨hpp, h6, hlt⟩ := qPr_sound p (List.all_eq_true.1 plist_ok p hp)
  exact ⟨p, hpp, h6, prime_of_clear _ (by omega) (by omega) hb⟩

end OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k h1 h2 _ _
  exact OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.cover k h1 h2
