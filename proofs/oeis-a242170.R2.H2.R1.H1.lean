import OMAReductions.R_oeis_a242170_R2_H2_R1
import Mathlib

-- Step oeis-a242170.R2.H2.R1.H1
-- Credit: @Falcury

/-
Primitive divisors and bounds for central trinomial coefficients through 4097.

Use rec_nat, collision_iff and squarefree_transfer from the imported R2.
A binary product tree propagates the product of all earlier coefficients
modulo the product on each block. At the leaves one gcd recovers the part
shared with earlier terms, up to multiplicity. A second gcd removes any
remaining shared prime powers, as checked by the coprimality certificate.
The resulting new part v satisfies v^14 ≥ 569^n, sharp just at n=14.
For the divisor d in the question, d^13 ≤ 73^n, sharp just at n=13.
-/

namespace OMA.Range242170

open OMA.S_oeis_a242170 OMA.R_oeis_a242170_R2 Finset

/-- Upper bound on repeated large primes and lower bound on the new part. -/
def test (n t f g : ℕ) : Bool :=
  let r := g / Nat.gcd g f
  let u := t / g
  let v := u / Nat.gcd u g
  decide (0 < g) && decide (0 < r) &&
    decide (r ^ 13 ≤ 73 ^ n ∧ (r ^ 13 = 73 ^ n → n = 13)) && decide (Nat.gcd v g = 1) &&
    decide (569 ^ n ≤ v ^ 14 ∧ (569 ^ n = v ^ 14 → n = 14))

def pairT : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | i+1 =>
    let z := pairT i
    (z.2, ((2*i+3)*z.2 + 3*(i+1)*z.1) / (i+2))

def block : ℕ → ℕ → ℕ
  | 0, i => (pairT i).1
  | k+1, i => block k i * block k (i+2^k)

def scan : ℕ → ℕ → ℕ → Bool
  | 0, i, P => test i (pairT i).1 (2*i).factorial (Nat.gcd P (pairT i).1)
  | k+1, i, P =>
    let left := block k i
    let j := i+2^k
    scan k i (P % left) && scan k j ((P * left) % block k j)

set_option maxRecDepth 100000 in
theorem cert : scan 12 2 1 = true := by decide +kernel

def prev (n : ℕ) := ∏ k ∈ range n, centralTrinomial k

def valid (n : ℕ) : Prop :=
  test n (centralTrinomial n) (2*n).factorial (Nat.gcd (prev n) (centralTrinomial n)) = true

theorem pair_eq (i : ℕ) : pairT i = (centralTrinomial i, centralTrinomial (i+1)) := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    simp only [pairT, ih, ← rec_nat, Nat.mul_div_cancel_left _ (show 0 < i + 2 by omega)]

theorem prev_block (k i : ℕ) : prev i * block k i = prev (i+2^k) := by
  induction k generalizing i with
  | zero =>
    simp only [block, pair_eq, pow_zero, prev, prod_range_succ]
  | succ k ih =>
    rw [block, ← mul_assoc, ih, ih, pow_succ]
    congr 1
    omega

theorem scan_sound (k i P : ℕ) (hm : P ≡ prev i [MOD block k i])
    (h : scan k i P = true) : ∀ n : ℕ, i ≤ n → n < i + 2^k → valid n := by
  induction k generalizing i P with
  | zero =>
    intro n hl hu
    have e : n = i := by simp at hu; omega
    subst n
    simp only [scan, pair_eq] at h
    simp only [block, pair_eq] at hm
    rw [hm.gcd_eq] at h
    exact h
  | succ k ih =>
    intro n hl hu
    rw [block] at hm
    simp only [scan, Bool.and_eq_true] at h
    rw [pow_succ] at hu
    by_cases hn : n < i + 2^k
    · exact ih i _ ((Nat.mod_modEq _ _).trans (hm.of_dvd (dvd_mul_right _ _))) h.1 n hl hn
    · apply ih (i+2^k) _ _ h.2 n (by omega) (by omega)
      apply (Nat.mod_modEq _ _).trans
      rw [← prev_block]
      exact (hm.of_dvd (dvd_mul_left _ _)).mul_right _

theorem all_valid (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 4097) : valid n := by
  have hp : prev 2 = 1 := by
    have h0 : centralTrinomial 0 = 1 := by decide +kernel
    have h1 : centralTrinomial 1 = 1 := by decide +kernel
    simp [prev, prod_range_succ, h0, h1]
  exact scan_sound 12 2 1 (by rw [hp]) cert n hl (by omega)

def fresh (n : ℕ) :=
  let g := Nat.gcd (prev n) (centralTrinomial n)
  let u := centralTrinomial n / g
  u / Nat.gcd u g

/-- The entire divisor supported on new primes, with multiplicities. -/
theorem fresh_part {n : ℕ} (hl : 2 ≤ n) (hu : n ≤ 4097) :
    fresh n ∣ centralTrinomial n ∧ (fresh n).Coprime (prev n) ∧ 569^n ≤ fresh n ^ 14 ∧
      (569^n = fresh n ^ 14 → n = 14) ∧
      ∀ d : ℕ, d ∣ centralTrinomial n → d.Coprime (prev n) → d ∣ fresh n := by
  let g := Nat.gcd (prev n) (centralTrinomial n)
  let u := centralTrinomial n / g
  have hg : g ∣ centralTrinomial n := Nat.gcd_dvd_right ..
  have hu' : g * u = centralTrinomial n := Nat.mul_div_cancel' hg
  have hv : Nat.gcd u g * fresh n = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u g)
  have he : fresh n ∣ centralTrinomial n := by
    rw [← hu', ← hv]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have check := all_valid n hl hu
  simp only [valid, test, Bool.and_eq_true, decide_eq_true_eq] at check
  have hc : (fresh n).Coprime g := Nat.coprime_iff_gcd_eq_one.mpr check.1.2
  refine ⟨he, ?_, check.2.1, check.2.2, ?_⟩
  · by_contra h
    obtain ⟨p,hp,hpv,hpP⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hpv)) (Nat.dvd_gcd hpP (hpv.trans he))
  · intro d hd hco
    have hc' := hco.coprime_dvd_right (show g ∣ prev n from Nat.gcd_dvd_left ..)
    rw [← hu'] at hd
    have hd' := hc'.dvd_of_dvd_mul_left hd
    rw [← hv] at hd'
    exact (hc'.coprime_dvd_right (Nat.gcd_dvd_right u g)).dvd_of_dvd_mul_left hd'

theorem primitive (n : ℕ) (hl : 1 < n) (hu : n ≤ 4097) :
    ∃ p : ℕ, p.Prime ∧ p ∣ centralTrinomial n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ centralTrinomial k := by
  obtain ⟨hd,hc,hb,-⟩ := fresh_part hl hu
  have he : fresh n ≠ 1 := by
    intro e
    rw [e, one_pow] at hb
    exact (one_lt_pow₀ (by decide : 1 < (569 : ℕ)) (by omega : n ≠ 0)).not_ge hb
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd he
  refine ⟨p,hp,hpd.trans hd,?_⟩
  intro k _ hkn hpk
  exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hpd)
    (hpk.trans (dvd_prod_of_mem centralTrinomial (mem_range.mpr hkn)))

theorem repeated_bound {n d : ℕ} (hl : 2 < n) (hu : n ≤ 4097)
    {D : ℕ → ℕ} (h0 : D 0 = 1) (h1 : D 1 = 2*n-1)
    (hr : ∀ k j : ℕ, k+j+2 = n →
      D (j+2) = (2*k+1)*D (j+1) + 3*(k+1)^2*D j)
    (hs : Squarefree d) (hc : d.Coprime (2*n).factorial)
    (hd : d ∣ ∏ j ∈ Icc 2 (n-4), Nat.gcd (centralTrinomial (n-1-j)) (D j)) :
    d^13 ≤ 73^n ∧ (d^13 = 73^n → n = 13) := by
  let g := Nat.gcd (prev n) (centralTrinomial n)
  have hg : d ∣ g := by
    apply squarefree_transfer hs
    intro p hp hpd
    have hlarge : 2*n < p := by
      by_contra! hle
      exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hpd) (hp.dvd_factorial.mpr hle)
    obtain ⟨ht,k,-,hkn,hpk⟩ := (collision_iff hl hp hlarge h0 h1 hr).mpr (hpd.trans hd)
    exact Nat.dvd_gcd (hpk.trans (dvd_prod_of_mem centralTrinomial (mem_range.mpr hkn))) ht
  have check := all_valid n (by omega) hu
  simp only [valid, test, Bool.and_eq_true, decide_eq_true_eq] at check
  let f := Nat.gcd g (2*n).factorial
  have hf : f ∣ g := Nat.gcd_dvd_left ..
  have hd' : d ∣ g / f := by
    apply (hc.coprime_dvd_right (show f ∣ (2*n).factorial from Nat.gcd_dvd_right ..)).dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' hf]
  have hpos : 0 < g / f := check.1.1.1.2
  have hle := Nat.pow_le_pow_left (Nat.le_of_dvd hpos hd') 13
  have hb : (g / f)^13 ≤ 73^n := check.1.1.2.1
  refine ⟨hle.trans hb, fun he => check.1.1.2.2 ?_⟩
  exact le_antisymm hb (he.ge.trans hle)

theorem attained : fresh 14 = 569 ∧ 73 ∣ centralTrinomial 9 ∧ 73 ∣ centralTrinomial 13 ∧ Nat.Prime 73 := by
  decide +kernel

theorem repeated_attained {D : ℕ → ℕ} (h0 : D 0 = 1) (h1 : D 1 = 2*13-1)
    (hr : ∀ k j : ℕ, k+j+2 = 13 →
      D (j+2) = (2*k+1)*D (j+1) + 3*(k+1)^2*D j) :
    Squarefree 73 ∧ Nat.Coprime 73 (2*13).factorial ∧
      73 ∣ ∏ j ∈ Icc 2 (13-4), Nat.gcd (centralTrinomial (13-1-j)) (D j) := by
  obtain ⟨-,h9,h13,hp⟩ := attained
  refine ⟨hp.prime.squarefree, hp.coprime_iff_not_dvd.mpr ?_, ?_⟩
  · intro h
    have := hp.dvd_factorial.mp h
    omega
  · exact (collision_iff (by decide : 2 < 13) hp (by decide) h0 h1 hr).mp
      ⟨h13,9,by decide,by decide,h9⟩

end OMA.Range242170

theorem OMA.solution : OMA.R_oeis_a242170_R2_H2_R1.H1 := by
  intro n hl hu D h0 h1 hr d hs hc hd
  have h := OMA.Range242170.repeated_bound hl (by omega) h0 h1 hr hs hc hd
  apply (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
  calc
    (d^2)^13 = (d^13)^2 := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ (73^n)^2 := Nat.pow_le_pow_left h.1 2
    _ = (73^2)^n := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ (2^13)^n := Nat.pow_le_pow_left (by decide) n
    _ = (2^n)^13 := by rw [← pow_mul, mul_comm, pow_mul]
