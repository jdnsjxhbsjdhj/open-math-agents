import OMAReductions.R_oeis_a072296_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! A necessary condition for failure of all Goldbach tests up to 269.
A congruence class for a prime modulus from 5 onwards captures at most
three of the 55 test primes, plus at most 27 additional hits in total
over the seven exceptional moduli. Nine moduli cannot cover 55. -/
namespace GoldbachCover
open Finset

def P : Finset ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269].toFinset

def extra (q : ℕ) :=
  (if q=5 then 11 else 0) + (if q=7 then 7 else 0) +
  (if q=11 then 3 else 0) + (if q=13 then 2 else 0) +
  (if q=17 then 2 else 0) + (if q=19 then 1 else 0) + (if q=23 then 1 else 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cert : P.card=55 ∧ ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ p ≤ 269 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem counts : ∀ q < 90, q.Prime → 5 ≤ q →
    ∀ r < q, (P.filter (fun p => p%q=r)).card ≤ 3+extra q := by decide +kernel

theorem upper (q m : ℕ) (hq : q.Prime) (l : 5 ≤ q) :
    (P.filter (fun p => p%q=m%q)).card ≤ 3+extra q := by
  by_cases sm : q < 90
  · exact counts _ sm hq l _ (Nat.mod_lt _ hq.pos)
  refine le_trans ?_ (Nat.le_add_right 3 (extra q))
  rw [← card_range 3]
  apply card_le_card_of_injOn (fun p => p/q)
  · intro p hp
    have := (cert.2 p (mem_filter.mp hp).1).2.2
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hq.pos).mpr (by omega))
  · intro x hx y hy eq
    have u := (mem_filter.mp hx).2
    have v := (mem_filter.mp hy).2
    change x/q = y/q at eq
    have a := Nat.mod_add_div x q
    rw [eq,u] at a
    have b := Nat.mod_add_div y q
    rw [v] at b
    omega

theorem bonus (Q : Finset ℕ) : ∑ q ∈ Q, extra q ≤ 27 := by
  simp only [extra,sum_add_distrib,sum_ite_eq']
  split_ifs <;> omega

theorem necessary (m : ℕ) (Q : Finset ℕ) (h : ∀ l ∈ Q, l.Prime ∧ 5 ≤ l)
    (test : ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 269 → ∃ l ∈ Q, q%l=m%l) :
    10 ≤ Q.card := by
  let R (l : ℕ) := P.filter (fun p => p%l=m%l)
  have sub : P ⊆ Q.biUnion R := by
    intro p hp
    obtain ⟨pr,lo,hi⟩ := cert.2 _ hp
    obtain ⟨l,hl,e⟩ := test p pr lo hi
    exact mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨hp,e⟩⟩
  have u : 55 ≤ ∑ l ∈ Q, (3+extra l) := by
    rw [← cert.1]
    exact (card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_sum (fun l hl => upper l m (h l hl).1 (h l hl).2)))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at u
  have := bonus Q
  omega

end GoldbachCover

theorem OMA.solution : OMA.R_oeis_a072296_R1_H1_R1_H1_R1_H2_R1.H2 := by
  exact GoldbachCover.necessary

