import OMAReductions.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1_H2_R1

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1_H2_R1_H2_R1

open StableMarriage IrvingLeather Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∀ (q : ℕ) (x : Fin (q+1) → Matching (2^k)),
    2*q ≤ 2^k * (2^k-1) →
    (∀ i, x 0 i = i) →
    (∀ t : Fin q, ∃ i, x t.castSucc i ≠ x t.succ i) →
    (∀ t : Fin q, ∀ z : Matching (2^k), (∀ i, z i = x t.castSucc i ∨ z i = x t.succ i) →
      z = x t.castSucc ∨ z = x t.succ) →
    (∀ i a b c, a ≤ b → b ≤ c → x a i = x c i → x b i = x a i) →
    (∀ f : Fin q → Fin (2^k), (∀ t, x t.castSucc (f t) ≠ x t.succ (f t)) →
      irvingLeatherCount k < ∏ i : Fin (2^k), ((univ.filter fun t => f t = i).card + 1)) →
    (∃ i w, ∀ t, x t i ≠ w) →
    (∀ i w, i ≤ w → ∃ t, x t i = w) →
    (irvingLeatherCount k + 1)^2 ≤ ∏ i : Fin (2^k), (univ.image fun t => x t i).card →
    2^k + 2 * 2^(k-3) - 2 <
      (∑ i : Fin (2^k), univ.sup fun t => i.val - (x t i).val) →
    ((univ : Finset (Fin q)).powerset.filter fun A =>
      ∀ t u : Fin q, t < u → u ∈ A →
        (∃ i, x t.castSucc i ≠ x t.succ i ∧ x u.castSucc i ≠ x u.succ i) → t ∈ A).card
      ≤ irvingLeatherCount k

set_option maxHeartbeats 850000 in

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∀ (q : ℕ) (x : Fin (q+1) → Matching (2^k)),
    2*q ≤ 2^k * (2^k-1) →
    (∀ i, x 0 i = i) →
    (∀ t : Fin q, ∃ i, x t.castSucc i ≠ x t.succ i) →
    (∀ t : Fin q, ∀ z : Matching (2^k), (∀ i, z i = x t.castSucc i ∨ z i = x t.succ i) →
      z = x t.castSucc ∨ z = x t.succ) →
    (∀ i a b c, a ≤ b → b ≤ c → x a i = x c i → x b i = x a i) →
    (∀ f : Fin q → Fin (2^k), (∀ t, x t.castSucc (f t) ≠ x t.succ (f t)) →
      irvingLeatherCount k < ∏ i : Fin (2^k), ((univ.filter fun t => f t = i).card + 1)) →
    (∃ i w, ∀ t, x t i ≠ w) →
    (∀ i w, i ≤ w → ∃ t, x t i = w) →
    (irvingLeatherCount k + 1)^2 ≤ ∏ i : Fin (2^k), (univ.image fun t => x t i).card →
    2^k + 2 * 2^(k-3) - 2 <
      (∑ i : Fin (2^k), univ.sup fun t => i.val - (x t i).val) →
    ((univ : Finset (Fin q)).powerset.filter fun A =>
      ∀ t u : Fin q, t < u → u ∈ A →
        (∃ i, x t.castSucc i ≠ x t.succ i ∧ x u.castSucc i ≠ x u.succ i) → t ∈ A).card
      ≤ irvingLeatherCount k

set_option maxHeartbeats 850000 in

theorem main : H1 → H2 → OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1_H2_R1_H2_R1
