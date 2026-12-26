import OMAReductions.R_oeis_a031932_R1
import Mathlib

/-! A prime-power correlation criterion on ten classes modulo 30030.
All 13 interior positions are covered by small prime divisors. Both
endpoints avoid squares, cubes and fifth powers. In [X,2X) each base
accounts for at most one bad pair, with no logarithmic factor.
The remaining lower bound H2 is a sufficient condition only. -/
namespace OMA.R_oeis_a031932_R1_H1_R1
open OMA.S_oeis_a031932

open Finset

private theorem cover {p : ℕ} (big : 30030 ≤ p)
    (r : p%30030 ∈ [113,7043,9353,11423,11663,18353,18593,20663,22973,29903]) :
    ∀ q : ℕ, p < q → q < p+14 → ¬ q.Prime := by
  have table : ∀ a ∈ [113,7043,9353,11423,11663,18353,18593,20663,22973,29903], ∀ j ∈ List.range 13,
      1 < Nat.gcd (a+(j+1)) 30030 := by decide +kernel
  intro q l u prime
  let j := q-p-1
  have e : q = p+(j+1) := by unfold j; omega
  have h := table _ r j (List.mem_range.mpr (by unfold j; omega))
  have g : Nat.gcd q 30030 = Nat.gcd (p%30030+(j+1)) 30030 := by
    rw [e,Nat.gcd_comm,Nat.gcd_comm _ 30030,Nat.gcd_rec 30030 (p+(j+1)),
      Nat.gcd_rec 30030 (p%30030+(j+1)),Nat.mod_add_mod]
  rw [← g] at h
  have eq := prime.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left q 30030)
  have le := Nat.le_of_dvd (by decide : 0 < 30030) (Nat.gcd_dvd_right q 30030)
  omega


def H1 : Prop :=
  ∀ (X : ℕ) (T : Finset ℕ),
    (∀ p ∈ T, X ≤ p ∧ p+14 < 2*X ∧ p%30030 ∈ [113,7043,9353,11423,11663,18353,18593,20663,22973,29903] ∧
      IsPrimePow p ∧ IsPrimePow (p+14) ∧ (¬p.Prime ∨ ¬(p+14).Prime)) →
    T.card ≤ ((range (2*X)).filter (fun d => d.Prime ∧ Nat.Coprime d 30030 ∧ d^7 < 2*X)).card

def H2 : Prop :=
  ∀ N : ℕ, ∃ X : ℕ, N < X ∧ ∃ T : Finset ℕ,
    (∀ p ∈ T, X ≤ p ∧ p+14 < 2*X ∧ p%30030 ∈ [113,7043,9353,11423,11663,18353,18593,20663,22973,29903] ∧
      IsPrimePow p ∧ IsPrimePow (p+14)) ∧
    ((range (2*X)).filter (fun d => d.Prime ∧ Nat.Coprime d 30030 ∧ d^7 < 2*X)).card < T.card

theorem main : H1 → H2 → OMA.R_oeis_a031932_R1.H1 := by
  intro err surplus
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨X,l,T,pairs,large⟩ := surplus (N+30030)
  by_contra! h
  apply (not_le_of_gt large)
  apply err
  intro p hp
  obtain ⟨low,high,r,a,b⟩ := pairs p hp
  refine ⟨low,high,r,a,b,?_⟩
  by_contra! both
  have term : IsTerm p := ⟨both.1,both.2,cover (by omega) r⟩
  have := h p term
  omega

end OMA.R_oeis_a031932_R1_H1_R1

