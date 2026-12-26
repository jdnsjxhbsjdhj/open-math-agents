import OMAReductions.R_oeis_a228446_R1
import Mathlib

-- Step oeis-a228446.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A228446
-- Source: https://arxiv.org/abs/0803.3737 (Conjecture 1.4)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/reductions/oeis-a228446.R1.lean

/-!
# A sharp upper bound for the least prime in Sun's decomposition

Represent the odd prime 2b+1 by bit b. Binary doubling marks odd
composites and a union of shifts by the positive triangular numbers
covers the interval [2,1019622] except for one index. All the shifts
use primes strictly below 586939.

At n = 806047 the first usable prime is exactly 586939. The same
argument gives the next record, 617191 at n = 1019623. Each lower
bound checks only the short interval of x that could improve it.
All computations used as proofs are reduced by the kernel.
-/

namespace PronicPeak
open OMA.S_oeis_a228446

/-- The first 2^h multiples of d, including 0. -/
private def stripes (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => let a := stripes d h; a ||| (a <<< (d <<< h))

private def mask (w : ℕ) := (1 <<< w)-1

/-- For d = 2i+3 strike out d*(2j+3), starting at bit (3d-1)/2. -/
private def strike (w i : ℕ) :=
  let d := 2*i+3
  stripes d ((w/d).log2+1) <<< (3*i+4)

private def unionBits (f : ℕ → ℕ) (l : List ℕ) :=
  l.foldr (fun i s => f i ||| s) 0

/-- Bit b corresponds to the odd integer 2b+1. -/
private def sieve (w r : ℕ) :=
  mask w &&& (mask w ^^^ (1 ||| unionBits (strike w) (List.range r)))

private theorem mask_bit (w b : ℕ) : (mask w).testBit b = decide (b < w) := by
  rw [mask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private theorem stripes_bit (d h j : ℕ) (hj : j < 2^h) :
    (stripes d h).testBit (d*j)=true := by
  induction h generalizing j with
  | zero =>
    have e : j = 0 := by simpa using hj
    subst j
    simp [stripes]
  | succ h ih =>
    change (stripes d h ||| (stripes d h <<< (d <<< h))).testBit (d*j)=true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases lt : j < 2^h
    · exact Or.inl (ih j lt)
    right
    have le : d*2^h ≤ d*j := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, decide_eq_true le, Bool.true_and,
      ← Nat.mul_sub]
    apply ih
    rw [pow_succ] at hj
    omega

private theorem union_bit (f : ℕ → ℕ) (l : List ℕ) (u : ℕ) :
    (unionBits f l).testBit u=true ↔ ∃ i∈l, (f i).testBit u=true := by
  induction l with
  | nil => simp [unionBits]
  | cons a l ih =>
    change (f a ||| unionBits f l).testBit u=true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp

private theorem sieve_sound {w r b : ℕ} (hr : 2*w ≤ (2*r+3)^2)
    (hb : (sieve w r).testBit b=true) : b < w ∧ (2*b+1).Prime := by
  rw [sieve,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_xor,Nat.testBit_or] at hb
  obtain ⟨hm,hs⟩ := hb
  rw [hm] at hs
  have logic : ∀ x y : Bool, (true ^^ (x || y))=true → x=false ∧ y=false := by decide
  obtain ⟨hn,clear⟩ := logic _ _ hs
  rw [mask_bit,decide_eq_true_eq] at hm
  have bpos : b ≠ 0 := by intro h; subst b; contradiction
  refine ⟨hm,?_⟩
  let p := 2*b+1
  change p.Prime
  by_contra hup
  have h2 : 2 ≤ p := by unfold p; omega
  let d := p.minFac
  have hd : 2 ≤ d := (Nat.minFac_prime (show p≠1 by omega)).two_le
  have ld : d < p := (Nat.not_prime_iff_minFac_lt h2).mp hup
  have sp : d^2 ≤ p := Nat.minFac_sq_le_self (by omega) hup
  have ds : d < 2*r+3 := by
    by_contra! hn
    have ge := Nat.pow_le_pow_left hn 2
    have : p < 2*w := by unfold p;omega
    omega
  obtain ⟨q,hq⟩ : d ∣ p := Nat.minFac_dvd p
  have q2 : 2 ≤ q := by
    by_contra! hn
    have := Nat.mul_le_mul_left d (show q ≤ 1 by omega)
    rw [mul_one, ← hq] at this
    omega
  have oddP : Odd p := ⟨b,rfl⟩
  rw [hq, Nat.odd_mul, Nat.odd_iff, Nat.odd_iff] at oddP
  let i := (d-3)/2
  let j := (q-3)/2
  have hi : d=2*i+3 := by unfold i;omega
  have hj : q=2*j+3 := by unfold j;omega
  have eq : b=3*i+4+d*j := by
    have mul : 2*b+1 = d*(2*j+3) := by rw [← hj];exact hq
    rw [Nat.mul_add,show d*(2*j)=2*(d*j) by ring] at mul
    omega
  have jr : j ≤ w/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm];omega)
  have hit : (unionBits (strike w) (List.range r)).testBit b=true := by
    apply (union_bit _ _ _).mpr
    refine ⟨i,List.mem_range.mpr (by omega),?_⟩
    change (stripes (2*i+3) ((w/(2*i+3)).log2+1) <<< (3*i+4)).testBit b=true
    rw [← hi,Nat.testBit_shiftLeft,decide_eq_true (show b ≥ 3*i+4 by omega),
      Bool.true_and,show b-(3*i+4)=d*j by omega]
    exact stripes_bit d _ j (lt_of_le_of_lt jr Nat.lt_log2_self)
  rw [clear] at hit
  contradiction

private def tri (x : ℕ) := x*(x+1)/2
private def sums (n w r : ℕ) :=
  unionBits (fun j => sieve w r <<< tri (j+1)) (List.range n)

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 18000 in
private theorem cover :
    (sums 1427 293469 382 ||| (1 <<< 806047)) &&& mask 1019623 =
      (mask 1019623 ^^^ 3) := by decide +kernel

private theorem good_of_bit {n : ℕ} (h : (sums 1427 293469 382).testBit n=true) :
    ∃ p, goodPrime n p ∧ p < 586939 := by
  unfold sums at h
  obtain ⟨i,_,b⟩ := (union_bit _ _ _).mp h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at b
  obtain ⟨lo,hp⟩ := sieve_sound (by decide : 2*293469 ≤ (2*382+3)^2) b.2
  have twice : 2*tri (i+1) = (i+1)*(i+1+1) := by
    unfold tri
    apply Nat.mul_div_cancel'
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one (i+1) with e|e
    · rw [e,zero_mul];rfl
    · rw [e,show (i+1+1)%2=0 by omega]
  have := b.1
  exact ⟨_,⟨hp,i+1,Nat.succ_pos _,by omega⟩,by omega⟩

private theorem bounded {n p : ℕ} (h : goodPrime n p) :
    a228446 n ≠ 0 ∧ a228446 n ≤ p ∧ goodPrime n (a228446 n) := by
  classical
  have e : ∃ q, goodPrime n q := ⟨p,h⟩
  unfold a228446
  rw [dif_pos e]
  exact ⟨(Nat.find_spec e).1.ne_zero, Nat.find_min' e h, Nat.find_spec e⟩

private theorem readCover {v e w n : ℕ}
    (hc : (v ||| (1 <<< e)) &&& mask w = (mask w ^^^ 3))
    (h : 2 ≤ n) (u : n<w) (ne : n≠e) : v.testBit n=true := by
  have good := congrArg (fun t : ℕ => t.testBit n) hc
  change ((v ||| (1 <<< e)) &&& mask w).testBit n = (mask w ^^^ mask 2).testBit n at good
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, mask_bit, mask_bit,
    decide_eq_true u, decide_eq_false (show ¬ n<2 by omega),
    Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow, decide_eq_false (Ne.symm ne),
    Bool.or_false, Bool.and_true] at good
  exact good

theorem off_peak {n : ℕ} (h : 2 ≤ n) (u : n ≤ 1019622) (ne : n≠806047) :
    a228446 n ≠ 0 ∧ a228446 n < 586939 := by
  have good := readCover cover h (by omega) ne
  obtain ⟨p,hp,le⟩ := good_of_bit good
  exact ⟨(bounded hp).1,lt_of_le_of_lt (bounded hp).2.1 le⟩

private def compositeCheck (v : ℕ) : Bool :=
  if v ≤ 800 then decide (¬v.Prime) else v.gcd (Nat.factorial 800) != 1

private theorem checked_ne {v : ℕ} (h : compositeCheck v=true) : ¬v.Prime := by
  unfold compositeCheck at h
  split at h
  · exact of_decide_eq_true h
  intro hp
  have hcop : v.Coprime (Nat.factorial 800) :=
    hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial];omega)
  exact (bne_iff_ne.mp h) hcop

private def checkTail (n a count : ℕ) :=
  (List.range count).all fun j => compositeCheck (2*n+1-(a+1+j)*(a+2+j))

private theorem noSmaller {n a count p : ℕ}
    (hi : 2*n+1 < (a+count+1)*(a+count+2))
    (table : checkTail n a count=true) (hp : goodPrime n p) :
    2*n+1 - a*(a+1) ≤ p := by
  obtain ⟨hp,x,_,e⟩ := hp
  by_cases h : x ≤ a
  · have := Nat.mul_le_mul h (show x+1 ≤ a+1 by omega)
    omega
  have htop : x ≤ a+count := by
    by_contra! hlt
    have le := Nat.mul_le_mul (show a+count+1 ≤ x by omega) (show a+count+2 ≤ x+1 by omega)
    omega
  have ng := checked_ne (List.all_eq_true.mp table (x-(a+1)) (List.mem_range.mpr (by omega)))
  rw [show a+1+(x-(a+1))=x by omega,show a+2+(x-(a+1))=x+1 by omega,e,
    Nat.add_sub_cancel] at ng
  exact (ng hp).elim

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem recordA : checkTail 806047 1012 257=true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem recordB : checkTail 1019623 1192 235=true := by decide +kernel

private theorem prime800 {v : ℕ} (hv : 1<v ∧ v<801^2)
    (h : v.gcd (Nat.factorial 800) = 1) : v.Prime := by
  have lt := (Nat.coprime_factorial_iff (show v≠1 by omega)).mp h
  by_contra hc
  have low := Nat.minFac_sq_le_self (by omega) hc
  have := Nat.pow_le_pow_left (show 801 ≤ v.minFac by omega) 2
  omega

/-- The maximum on 2 ≤ n ≤ 10^6 is already reached here. -/
theorem peak : a228446 806047 = 586939 := by
  have h : goodPrime 806047 586939 := ⟨prime800 (by decide) (by decide +kernel),1012,by decide,by decide⟩
  exact Nat.le_antisymm (bounded h).2.1
    (noSmaller (a:=1012) (count:=257) (n:=806047) (by decide) recordA (bounded h).2.2)

/-- The next strict record occurs immediately after the certified interval. -/
theorem next_peak : a228446 1019623 = 617191 := by
  have h : goodPrime 1019623 617191 := ⟨prime800 (by decide) (by decide +kernel),1192,by decide,by decide⟩
  exact Nat.le_antisymm (bounded h).2.1
    (noSmaller (a:=1192) (count:=235) (n:=1019623) (by decide) recordB (bounded h).2.2)

theorem maximum {n : ℕ} (h : 2 ≤ n) (u : n ≤ 1019622) :
    a228446 n ≠ 0 ∧ a228446 n ≤ 586939 ∧ (a228446 n = 586939 ↔ n = 806047) := by
  by_cases e : n=806047
  · subst n; rw [peak];decide
  obtain ⟨pos,lt⟩ := off_peak h u e
  exact ⟨pos,lt.le,iff_of_false lt.ne e⟩

end PronicPeak

theorem OMA.solution : OMA.R_oeis_a228446_R1.H1 := by
  intro n lo hi
  exact (PronicPeak.maximum (n:=n) (by omega) (by omega)).1
