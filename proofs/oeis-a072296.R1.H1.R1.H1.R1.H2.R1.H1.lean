import OMAReductions.R_oeis_a072296_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! In the mask for d, a geometric series marks multiples starting
at d squared. A bit surviving all divisors through the square root
represents a prime. Shift only the strictly larger primes, ensuring
distinctness of the two summands. -/
namespace GoldBits
open Finset

def bits (d k : ℕ) := (2^(d*k)-1)/(2^d-1)

theorem step (d k : ℕ) (pos : 0<d) :
    bits d (k+1) = 1+2^d * bits d k := by
  have two : 2 ≤ 2^d := Nat.one_lt_pow pos.ne' (by decide)
  unfold bits
  rw [pow_mul,pow_mul,← Nat.geomSum_eq two,← Nat.geomSum_eq two,sum_range_succ']
  simp only [pow_zero,pow_succ',← Finset.mul_sum,add_comm]

theorem bit (d k j : ℕ) (pos : 0<d) (lo : j<k) :
    (bits d k).testBit (j*d) = true := by
  induction j generalizing k with
  | zero =>
    obtain _|k := k
    · omega
    rw [step _ _ pos,zero_mul,Nat.testBit_zero]
    have z := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 pos.ne')
    rw [Nat.add_mod,Nat.mul_mod,z,zero_mul]
    decide
  | succ j ih =>
    obtain _|k := k
    · omega
    rw [step _ _ pos, Nat.succ_mul,Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (by exact Nat.one_lt_pow pos.ne' (by decide)), zero_add]
    exact ih k (by omega)

def strike (N d : ℕ) := (bits d (N/d+1)) <<< (d*d)

def composites (N b : ℕ) :=
  (List.range b).foldr (fun i a => strike N (2*i+3) ||| a) (strike N 2 ||| 3)

def primes (N b : ℕ) := (2^(N+1)-1) ^^^ composites N b

def hits (P : ℕ) (q : ℕ) :=
  if P.testBit q then (P >>> (q+1)) <<< (2*q+1) else 0

def unions (P L : ℕ) := (List.range (L+1)).foldr (fun q v => hits P q ||| v) 0

def covers (N b L d start : ℕ) :=
  let mask := bits d (N/d+1)
  (unions (primes N b) L ||| (2^start-1)) &&& mask = mask

theorem include_bit {F : ℕ → ℕ} {l : List ℕ} {n a : ℕ}
    (h : a.testBit n = true ∨ ∃ i ∈ l, (F i).testBit n = true) :
    (l.foldr (fun i v => F i ||| v) a).testBit n = true := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases h with t|⟨j,hj,t⟩
    · exact .inr (ih (.inl t))
    rcases List.mem_cons.mp hj with rfl|u
    · exact .inl t
    · exact .inr (ih (.inr ⟨j,u,t⟩))

theorem strike_ok {n N d : ℕ} (size : n ≤ N) (p : 0<d) (dv : d∣n) (lo : d ≤ n/d) :
    (strike N d).testBit n = true := by
  have eq := Nat.div_mul_cancel dv
  have high := Nat.mul_le_mul_right d lo
  have bound : n/d ≤ N/d := Nat.div_le_div_right size
  have sub : (n/d-d)*d=n-d*d := by rw [Nat.sub_mul,eq]
  rw [strike,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,← sub]
  exact ⟨by omega,bit _ _ _ p (by omega)⟩

theorem composite {n N b : ℕ} (size : n ≤ N) (cap : N < (2*b+3)^2)
    (np : ¬ n.Prime) : (composites N b).testBit n = true := by
  unfold composites
  apply include_bit
  by_cases lo : n<2
  · left
    rw [Nat.testBit_or,Bool.or_eq_true]
    right
    interval_cases n <;> decide
  have mp := Nat.minFac_prime (by omega : n≠1)
  have le := Nat.minFac_le_div (by omega : 0<n) np
  have used := strike_ok size mp.pos (Nat.minFac_dvd n) le
  rcases mp.eq_two_or_odd with even|odd
  · left
    rw [even] at used
    rw [Nat.testBit_or,Bool.or_eq_true]
    exact .inl used
  · right
    have low := mp.two_le
    have small := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
      (((Nat.minFac_sq_le_self (by omega : 0<n) np).trans size).trans_lt cap)
    refine ⟨n.minFac/2-1,List.mem_range.mpr (by omega),?_⟩
    rwa [show 2*(n.minFac/2-1)+3=n.minFac by omega]

theorem prime {n N b : ℕ} (size : n ≤ N) (cap : N < (2*b+3)^2)
    (h : (primes N b).testBit n=true) : n.Prime := by
  by_contra np
  rw [primes,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    composite size cap np,decide_eq_true (by omega : n<N+1)] at h
  contradiction

theorem obtain_hit {P n : ℕ} {l : List ℕ}
    (h : (l.foldr (fun i v => hits P i ||| v) 0).testBit n=true) :
    ∃ q ∈ l, P.testBit q = true ∧ q < n-q ∧ P.testBit (n-q) = true := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with here|tail
    · unfold hits at here
      split_ifs at here with ok
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight] at here
        exact ⟨q,List.mem_cons_self,ok,by omega,by
          rw [← show q+1+(n- (2*q+1))=n-q by omega]
          exact here.2⟩
      · simp at here
    · obtain ⟨a,h1,h2,h3,h4⟩ := ih tail
      exact ⟨a,List.mem_cons_of_mem _ h1,h2,h3,h4⟩

theorem covered (N b L d start : ℕ) (dp : 0<d) (cap : N < (2*b+3)^2)
    (ok : covers N b L d start) (n : ℕ) (lo : start ≤ n) (hi : n ≤ N)
    (multiple : d∣n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q<r ∧ q≤L ∧ q+r=n := by
  have wanted : (bits d (N/d+1)).testBit n = true := by
    have u := bit d (N/d+1) (n/d) dp (Nat.lt_succ_of_le (Nat.div_le_div_right hi))
    rwa [Nat.div_mul_cancel multiple] at u
  unfold covers at ok
  have h := congrArg (fun z : ℕ => z.testBit n) ok
  simp only [Nat.testBit_and,wanted,Bool.and_true,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    show ¬n<start by omega,decide_false,Bool.or_false] at h
  obtain ⟨q,hq,p,u,v⟩ := obtain_hit (P:=primes N b) (l:=List.range (L+1)) h
  have := List.mem_range.mp hq
  exact ⟨q,n-q,prime (by omega) cap p,prime (by omega) cap v,u,by omega,by omega⟩
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 30000 in
theorem interval (m : ℕ) (lo : 210 < m) (hi : m ≤ 4000000) (rem : m%6=0) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q ≤ 269 ∧ q+r=m := by
  apply covered 4000000 1000 269 6 211 (by decide) (by decide) _ m lo hi (Nat.dvd_of_mod_eq_zero rem)
  unfold covers
  decide +kernel

end GoldBits

theorem OMA.solution : OMA.R_oeis_a072296_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact GoldBits.interval

