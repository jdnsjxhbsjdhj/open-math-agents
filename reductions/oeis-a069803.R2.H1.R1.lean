import OMAReductions.R_oeis_a069803_R2
import Mathlib

-- Reduction oeis-a069803.R2.H1.R1 of step oeis-a069803.R2.H1
-- Credit: @Genbox

/-
The eighteen exponent families come from @i-qedaudit's carry reduction.
For small exponents, certify that one endpoint is composite by either a
factorial gcd or the failure of Fermat's congruence, or give an interior
prime. The modular powers use a binary fold checked in the kernel.

For the tail, a single modulus M collects small primes for which 10 has
order dividing 720720. Only the period identity is needed in the proof.
An admissible pair must avoid all these factors simultaneously.
-/

namespace OMA.R_oeis_a069803_R2_H1_R1



private lemma fermat_check {n : ℕ} (h : n.Prime) (b k : ℕ) (hk : n < 2 ^ k) :
    ((List.range k).reverse.foldl (fun c i => (c * c * b ^ (n / 2 ^ i % 2)) % n) (1 % n)) = b % n := by
  have aux (t : ℕ) :
      ((List.range t).reverse.foldl (fun c i => (c * c * b ^ (n / 2 ^ i % 2)) % n)
        (b ^ (n / 2 ^ t) % n)) = b ^ n % n := by
    induction t with
    | zero => simp
    | succ t ih =>
      have step (m : ℕ) :
          (b ^ (m / 2) % n * (b ^ (m / 2) % n) * b ^ (m % 2)) % n = b ^ m % n := by
        calc
          _ = (b ^ (m / 2) * b ^ (m / 2) * b ^ (m % 2)) % n :=
            ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul_right _
          _ = _ := by
            rw [← pow_add, ← pow_add, show m / 2 + m / 2 + m % 2 = m by omega]
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.foldl_cons, pow_succ, ← Nat.div_div_eq_div_mul, step, ih]
  have result := aux k
  rw [Nat.div_eq_of_lt hk, pow_zero] at result
  have : Fact n.Prime := ⟨h⟩
  rw [result, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, ZMod.pow_card]


private lemma carry_sieve {A B C e L M : ℕ} (hL : 0 < L)
    (period : 10^L % M = 1 % M) (hp : (A*10^e - B).Prime) (hq : (A*10^e + C).Prime)
    (large : M < A*10^e - B) :
    Nat.gcd ((A * (10^(e%L) % M) + M - (B % M)) * (A * (10^(e%L) % M) + C)) M = 1 := by
  have hM : 0 < M := by
    by_contra! h
    rw [show M = 0 by omega, Nat.mod_zero, Nat.mod_zero] at period
    exact (Nat.one_lt_pow hL.ne' (by decide : 1 < 10)).ne period.symm
  have base : A * (10^(e%L) % M) ≡ A * 10^e [MOD M] := by
    apply Nat.ModEq.mul_left
    refine (Nat.mod_modEq _ M).trans ?_
    have h := (show 10^L ≡ 1 [MOD M] from period).pow (e/L)
    have hm := h.mul_left (10^(e%L))
    rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at hm
    exact hm.symm
  have minus : A * (10^(e%L) % M) + M - B % M ≡ A * 10^e - B [MOD M] := by
    apply (Nat.mod_modEq B M).add_right_cancel
    have := Nat.mod_lt B hM
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    exact (Nat.add_modEq_left_iff.mpr (dvd_refl M)).trans base
  rw [(minus.mul (base.add_right C)).gcd_eq, ← Nat.coprime_iff_gcd_eq_one,
    Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, hq.coprime_iff_not_dvd]
  exact ⟨fun h => large.not_ge (Nat.le_of_dvd hM h), fun h => by
    have := Nat.le_of_dvd hM h
    omega⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8fdeed13c18ff8917a8e133814a844100a15e721/proofs/oeis-a047949.R2.H3.R1.H2.R1.H4.R1.H1.lean#L74-L79 (via LTS Wiki)
-- Credit: @YhuiYin
private lemma small_prime {p : ℕ} (hp : 1 < p)
    (h : Nat.gcd p p.sqrt.factorial = 1) : p.Prime := by
  by_contra hn
  have sm := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega : 0 < p) hn)
  have gt := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp
    (show p.Coprime p.sqrt.factorial from h)
  omega

set_option maxRecDepth 20000 in
private lemma interior {p q : ℕ}
    (h : (p = 9199919 ∧ q = 9200029) ∨ (p = 139999931 ∧ q = 140000041)) :
    ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨9199937, small_prime (by decide) (by decide +kernel), by decide, by decide⟩
  · exact ⟨139999957, small_prime (by decide) (by decide +kernel), by decide, by decide⟩


private lemma batch (base len : ℕ)
    (h : (([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)).all fun u => (List.range len).all fun i =>
    let a := u.1
    let e := 6*(base + i) + u.2
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    let k := 4*e + 16
    let test := fun n : ℕ =>
      (List.range k).reverse.foldl (fun c i => (c*c*2^(n/2^i%2))%n) (1%n)
    decide (e < 4 ∨ (p = 9199919 ∧ q = 9200029) ∨ (p = 139999931 ∧ q = 140000041) ∨
      (10000 < p ∧ 10000 < q ∧ Nat.gcd (p*q) (Nat.factorial 10000) ≠ 1) ∨
      (p < 2 ^ k ∧ test p ≠ 2 % p) ∨ (q < 2 ^ k ∧ test q ≠ 2 % q))) = true) :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    base ≤ e/6 → e/6 < base+len →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := by
  intro a e mem ge lo hi reverseThree center p q hp hq
  let k := 4*e + 16
  let test := fun n : ℕ =>
    (List.range k).reverse.foldl (fun c i => (c*c*2^(n/2^i%2))%n) (1%n)
  have row := List.all_eq_true.mp h (a,e%6) mem
  have item := List.all_eq_true.mp row (e/6-base) (List.mem_range.mpr (by omega))
  have outcome := of_decide_eq_true item
  dsimp only at outcome
  rw [show 6*(base+(e/6-base))+e%6 = e by omega] at outcome
  change e < 4 ∨ (p = 9199919 ∧ q = 9200029) ∨ (p = 139999931 ∧ q = 140000041) ∨
      (10000 < p ∧ 10000 < q ∧ Nat.gcd (p*q) (Nat.factorial 10000) ≠ 1) ∨
      (p < 2 ^ k ∧ test p ≠ 2 % p) ∨ (q < 2 ^ k ∧ test q ≠ 2 % q) at outcome
  rcases outcome with tiny | pair | pair | factor | ferm | ferm
  · omega
  · exact interior (Or.inl pair)
  · exact interior (Or.inr pair)
  · obtain ⟨lp,lq,ne⟩ := factor
    exfalso
    apply ne
    change (p*q).Coprime (Nat.factorial 10000)
    rw [Nat.coprime_mul_iff_left, Nat.coprime_factorial_iff hp.ne_one,
      Nat.coprime_factorial_iff hq.ne_one, hp.minFac_eq, hq.minFac_eq]
    exact ⟨lp,lq⟩
  · exact False.elim (ferm.2 (fermat_check hp 2 k ferm.1))
  · exact False.elim (ferm.2 (fermat_check hq 2 k ferm.1))


set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b0 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    0 ≤ e/6 → e/6 < 6 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 0 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b6 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    6 ≤ e/6 → e/6 < 12 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 6 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b12 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    12 ≤ e/6 → e/6 < 18 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 12 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b18 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    18 ≤ e/6 → e/6 < 24 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 18 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b24 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    24 ≤ e/6 → e/6 < 30 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 24 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b30 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    30 ≤ e/6 → e/6 < 36 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 30 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b36 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    36 ≤ e/6 → e/6 < 42 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 36 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b42 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    42 ≤ e/6 → e/6 < 48 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 42 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b48 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    48 ≤ e/6 → e/6 < 54 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 48 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b54 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    54 ≤ e/6 → e/6 < 60 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 54 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b60 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    60 ≤ e/6 → e/6 < 66 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 60 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b66 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    66 ≤ e/6 → e/6 < 72 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 66 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b72 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    72 ≤ e/6 → e/6 < 78 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 72 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b78 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    78 ≤ e/6 → e/6 < 84 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 78 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b84 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    84 ≤ e/6 → e/6 < 90 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 84 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b90 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    90 ≤ e/6 → e/6 < 96 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 90 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b96 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    96 ≤ e/6 → e/6 < 102 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 96 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b102 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    102 ≤ e/6 → e/6 < 108 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 102 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b108 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    108 ≤ e/6 → e/6 < 114 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 108 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b114 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    114 ≤ e/6 → e/6 < 120 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 114 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b120 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    120 ≤ e/6 → e/6 < 126 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 120 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b126 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    126 ≤ e/6 → e/6 < 132 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 126 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b132 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    132 ≤ e/6 → e/6 < 138 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 132 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b138 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    138 ≤ e/6 → e/6 < 144 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 138 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b144 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    144 ≤ e/6 → e/6 < 150 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 144 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b150 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    150 ≤ e/6 → e/6 < 156 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 150 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b156 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    156 ≤ e/6 → e/6 < 162 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 156 6 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem b162 :
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    162 ≤ e/6 → e/6 < 167 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := batch 162 5 (by decide +kernel)

def H1 : Prop :=
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e → e < 1002 →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q

def H2 : Prop :=
    let M : ℕ := 517976071403613748784604908240468361616188334589391721764152362559976075545603259976990447717194035498651168480071414492913976387355974519780266355103730510338684309868637637667475889670296447345670536517330051817987261459704588581919422536484711376761654835556193180934612645523096666631395755845077173387676077971213890663925322952557149438111400101901498530855348301804492955978775955816189491046359332321189910039682296015103046270350991691800491672309863868999203616253062144403361022169597565972238171018162397160997930140644355855971973020981861920180788088401572951277087029880835472783534727046096264808682727783383553892596357727457240437871605612024732652237123549713095443213260802189610744190050252356257
    ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e → 1002 ≤ e →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    let y := (a+1) * (10^(e%720720) % M)
    Nat.gcd ((y + M - ((1000 - reverseThree a) % M)) * (y + reverseThree (a+1))) M = 1 →
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q

set_option maxHeartbeats 4000000 in
theorem H1_holds : H1 := by
  intro a e mem ge lt
  by_cases h0 : e/6 < 6
  · exact b0 a e mem ge (by omega) h0
  by_cases h6 : e/6 < 12
  · exact b6 a e mem ge (by omega) h6
  by_cases h12 : e/6 < 18
  · exact b12 a e mem ge (by omega) h12
  by_cases h18 : e/6 < 24
  · exact b18 a e mem ge (by omega) h18
  by_cases h24 : e/6 < 30
  · exact b24 a e mem ge (by omega) h24
  by_cases h30 : e/6 < 36
  · exact b30 a e mem ge (by omega) h30
  by_cases h36 : e/6 < 42
  · exact b36 a e mem ge (by omega) h36
  by_cases h42 : e/6 < 48
  · exact b42 a e mem ge (by omega) h42
  by_cases h48 : e/6 < 54
  · exact b48 a e mem ge (by omega) h48
  by_cases h54 : e/6 < 60
  · exact b54 a e mem ge (by omega) h54
  by_cases h60 : e/6 < 66
  · exact b60 a e mem ge (by omega) h60
  by_cases h66 : e/6 < 72
  · exact b66 a e mem ge (by omega) h66
  by_cases h72 : e/6 < 78
  · exact b72 a e mem ge (by omega) h72
  by_cases h78 : e/6 < 84
  · exact b78 a e mem ge (by omega) h78
  by_cases h84 : e/6 < 90
  · exact b84 a e mem ge (by omega) h84
  by_cases h90 : e/6 < 96
  · exact b90 a e mem ge (by omega) h90
  by_cases h96 : e/6 < 102
  · exact b96 a e mem ge (by omega) h96
  by_cases h102 : e/6 < 108
  · exact b102 a e mem ge (by omega) h102
  by_cases h108 : e/6 < 114
  · exact b108 a e mem ge (by omega) h108
  by_cases h114 : e/6 < 120
  · exact b114 a e mem ge (by omega) h114
  by_cases h120 : e/6 < 126
  · exact b120 a e mem ge (by omega) h120
  by_cases h126 : e/6 < 132
  · exact b126 a e mem ge (by omega) h126
  by_cases h132 : e/6 < 138
  · exact b132 a e mem ge (by omega) h132
  by_cases h138 : e/6 < 144
  · exact b138 a e mem ge (by omega) h138
  by_cases h144 : e/6 < 150
  · exact b144 a e mem ge (by omega) h144
  by_cases h150 : e/6 < 156
  · exact b150 a e mem ge (by omega) h150
  by_cases h156 : e/6 < 162
  · exact b156 a e mem ge (by omega) h156
  exact b162 a e mem ge (by omega) (by omega)

private lemma grow_bound {u e M : ℕ} (h : u ≤ e) (lo : 1000 + M < 10^u) :
    1000 + M < 10^e := lo.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) h)

set_option maxRecDepth 20000 in
theorem main : H1 → H2 → OMA.R_oeis_a069803_R2.H1 := by
  intro low high a e mem ge rev center p q hp hq
  by_cases small : e < 1002
  · exact low a e mem ge small hp hq
  have large : 1002 ≤ e := by omega
  let M : ℕ := 517976071403613748784604908240468361616188334589391721764152362559976075545603259976990447717194035498651168480071414492913976387355974519780266355103730510338684309868637637667475889670296447345670536517330051817987261459704588581919422536484711376761654835556193180934612645523096666631395755845077173387676077971213890663925322952557149438111400101901498530855348301804492955978775955816189491046359332321189910039682296015103046270350991691800491672309863868999203616253062144403361022169597565972238171018162397160997930140644355855971973020981861920180788088401572951277087029880835472783534727046096264808682727783383553892596357727457240437871605612024732652237123549713095443213260802189610744190050252356257
  have period : 10^720720 % M = 1 % M := by decide +kernel
  have bound : 1000 + M < 10^e := grow_bound large (by decide +kernel)
  have size : 1000 + M < (a+1)*10^e := bound.trans_le (Nat.le_mul_of_pos_left _ (by omega))
  have digits : rev a ≤ 999 := by unfold rev; omega
  have eq : p = (a+1)*10^e - (1000-rev a) := by unfold p center; omega
  apply high a e mem ge large _ hp hq
  rw [eq] at hp
  exact carry_sieve (A := a+1) (B := 1000-rev a) (C := rev (a+1))
    (e := e) (by decide : 0 < 720720) period hp hq (by omega)

end OMA.R_oeis_a069803_R2_H1_R1

