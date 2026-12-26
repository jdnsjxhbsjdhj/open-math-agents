import OMAReductions.R_oeis_a036845_R1
import Mathlib

/-!
# Trapping a long inverse run between two explicit cutoffs

Credit: @Zihanbubu. Source: https://oeis.org/A036845.
Statement by @Robertboy18, parent by @chenran818. The desk note by
@PetrouilFan points out why a quadratic inverse bound is not enough.

H1 loses only one factor per bit of the totient. It is motivated by
ordering the distinct primes: the product of p/(p-1) is at most one
plus the number of primes, and all but possibly 2 contribute at least
two to the totient. In H2 every tested run has a finite search box.
Only arbitrarily large clear boxes are needed, and their permitted
run lengths grow. We make no assertion about a uniform bound on all
decreasing runs or about periodicity.
-/

namespace OMA.R_oeis_a036845_R1_H2_R1
open Filter Finset OMA.S_oeis_a036845
open scoped Topology

def H1 : Prop :=
  ∀ t m : ℕ, Nat.totient m ≤ 2^t → m ≤ (t+2) * Nat.totient m

def H2 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B < N ∧
    let D : ℕ := 2^(2*(N+4))
    ¬ ∃ h : ℕ → ℕ, D^N < h 0 ∧
      (∀ j ≤ N, 0 < h j ∧ Even (h j) ∧ h j ≤ D^(2*N+1)) ∧
      ∀ j < N, h j < h (j+1) ∧ Nat.totient (sigma (h (j+1))) = h j

theorem main : H1 → H2 → OMA.R_oeis_a036845_R1.H2 := by
  rintro ha hb ⟨g,hg,hp,he⟩
  obtain ⟨N,hN,empty⟩ := hb (g 0)
  let D : ℕ := 2^(2*(N+4))
  have hd : 1 ≤ D := by unfold D; exact Nat.one_le_pow _ 2 (by decide)
  have small : 2*(N+4)*(2*N+1)+2 ≤ D := by
    have a := Nat.lt_two_pow_self (n := N+3)
    have b : 2*(N+4) ≤ 2^(N+4) := by
      rw [show N+4=N+3+1 by omega, pow_succ]
      omega
    unfold D
    rw [mul_comm 2 (N+4), pow_mul]
    exact le_trans (by nlinarith : (N+4)*2*(2*N+1)+2 ≤ (2*(N+4))^2)
      (Nat.pow_le_pow_left b 2)
  have base : g 0 ≤ D^N := by
    have aux : N < D := lt_of_lt_of_le (by nlinarith) small
    exact (hN.trans aux).le.trans (le_self_pow₀ hd (by omega))
  have cross : ∃ k, g k ≤ D^N ∧ D^N < g (k+1) := by
    by_contra! h
    have all (j : ℕ) : g j ≤ D^N := by
      induction j with
      | zero => exact base
      | succ j ih => exact h j ih
    exact (not_lt_of_ge (all (D^N+1))) (lt_of_lt_of_le (Nat.lt_succ_self _) (hg.id_le _))
  obtain ⟨k,hk,hk'⟩ := cross
  have bd (j : ℕ) (hj : j ≤ N+1) : g (k+j) ≤ D^(N+j) := by
    induction j with
    | zero => exact hk
    | succ j ih =>
      have h := ih (by omega)
      have hh : g (k+j) ≤ 2^(2*(N+4)*(2*N+1)) := by
        rw [pow_mul]
        exact h.trans (Nat.pow_le_pow_right hd (by omega))
      have p := ha (2*(N+4)*(2*N+1)) (sigma (g (k+j+1))) (by rw [he]; exact hh)
      rw [he] at p
      have w : g (k+j+1) ≤ sigma (g (k+j+1)) :=
        single_le_sum (f := fun n : ℕ => n) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ (hp _).1.ne')
      rw [← Nat.add_assoc, ← Nat.add_assoc, pow_succ']
      exact w.trans (p.trans (Nat.mul_le_mul small h))
  apply empty
  refine ⟨fun j => g (k+1+j),hk',?_,?_⟩
  · intro j hj
    refine ⟨(hp _).1,(hp _).2,?_⟩
    change g (k+1+j) ≤ D^(2*N+1)
    rw [show k+1+j=k+(j+1) by omega]
    exact (bd (j+1) (by omega)).trans (Nat.pow_le_pow_right hd (by omega))
  · intro j _
    exact ⟨hg (by omega : k+1+j < k+1+(j+1)), he (k+1+j)⟩

end OMA.R_oeis_a036845_R1_H2_R1
