import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1
import Mathlib

/-!
Finite leaf: for every admissible (n, m, k) a small odd prime power p^a (p ≤ 59)
separates the two windows. Checked by kernel evaluation of a Boolean search.
-/

namespace Leaf677

def PP : List (ℕ × ℕ) := [(3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (5,1), (5,2), (5,3), (5,4), (7,1), (7,2), (7,3), (11,1), (11,2), (11,3), (13,1), (13,2), (17,1), (17,2), (19,1), (19,2), (23,1), (23,2), (29,1), (29,2), (31,1), (31,2), (37,1), (37,2), (41,1), (41,2), (43,1), (43,2), (47,1), (53,1), (59,1)]

def good (n m k : ℕ) : Bool :=
  PP.any fun x => decide (n / x.1 ^ x.2 < (n + k) / x.1 ^ x.2) != decide (m / x.1 ^ x.2 < (m + k) / x.1 ^ x.2)

def pre (n m k : ℕ) : Bool :=
  decide (n / 4 < (n + k) / 4) && decide (m / 4 < (m + k) / 4) && decide (n / 8 = (n + k) / 8) &&
    decide (m / 8 = n / 8 + 2) && decide ((m + k) / 8 = n / 8 + 2)

def allOK : Bool :=
  (List.range 2048).all fun n => (List.range 3).all fun j => (List.range 24).all fun d =>
    !(pre n (n + (j + 5) + d) (j + 5)) || good n (n + (j + 5) + d) (j + 5)

theorem allOK_true : allOK = true := by decide +kernel

theorem PP_prime : ∀ x ∈ PP, x.1.Prime ∧ x.1 ≠ 2 := by
  intro x hx
  simp only [PP, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end Leaf677

open Leaf677 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1.H1 := by
  intro n m k hk5 hk7 hn hnm h1 h2 h3 h4 h5
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = n + (j + 5) + d := ⟨m - (n + (j + 5)), by omega⟩
  have hj : j < 3 := by omega
  have hd : d < 24 := by omega
  have hall := allOK_true
  simp only [allOK, List.all_eq_true, List.mem_range] at hall
  have hc := hall n hn j hj d hd
  have hpre : pre n (n + (j + 5) + d) (j + 5) = true := by
    simp only [pre, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  rw [hpre] at hc
  simp only [Bool.not_true, Bool.false_or] at hc
  simp only [good, List.any_eq_true] at hc
  obtain ⟨x, hx, hxp⟩ := hc
  refine ⟨x.1, x.2, (PP_prime x hx).1, (PP_prime x hx).2, ?_⟩
  by_cases hA : n / x.1 ^ x.2 < (n + (j + 5)) / x.1 ^ x.2 <;>
    by_cases hB : (n + (j + 5) + d) / x.1 ^ x.2 < (n + (j + 5) + d + (j + 5)) / x.1 ^ x.2 <;>
    simp_all
