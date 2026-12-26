import OMAStatements.S_oeis_a335898

/-!
Credit: @formal-proof-notes. Generated and checked using OpenAI Codex and Lean.
Source: https://oeis.org/A335898 (Altug Alkan, following Andrew R. Booker).
H1 and H2 remain unproved. Surjectivity remains open.

A local sufficient criterion for the Booker–Alkan question.
Based on the statement by @eltociear and the recurrence in PR 163548
by @jh005479-sudo. See also @connoranderson's PR 262882 on rises.
Here the two equal denominators may have ANY height d. There is
no prescribed scaling by 2r or 2r+1, nor an assumption that the
parent occurs in a rise. The constant quotient and crossing
certificates are required only for values already attained.
The two conditions are conjectural. Neither is invoked as an axiom.
-/

namespace OMA.R_oeis_a335898_R2
open OMA.S_oeis_a335898

theorem length_pref (k : ℕ) : (pref k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pref, ih]

theorem stable {k l i : ℕ} (h : k ≤ l) (hi : i < k+3) :
    (pref l).getD i 0 = (pref k).getD i 0 := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l h ih =>
    rw [pref, List.getD_append _ _ _ _ (by rw [length_pref]; omega)]
    exact ih

theorem access {k i : ℕ} (hi : i < k+3) : (pref k).getD i 0 = a i := by
  unfold a
  rcases Nat.le_total i k with h | h
  · exact stable h (by omega)
  · exact (stable h hi).symm

theorem recurrence (k : ℕ) : a (k+3) = a ((k+2)/a (k+2)) + a ((k+1)/a (k+1)) := by
  rw [← access (k := k+1) (by omega : k+3 < k+1+3)]
  rw [pref, List.getD_append_right _ _ _ _ (by rw [length_pref])]
  simp only [length_pref, Nat.sub_self, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    Option.getD_some]
  simp only [← List.getD_eq_getElem?_getD, show k+3-1 = k+2 by omega,
    show k+3-2 = k+1 by omega]
  rw [access (k := k) (i := k+2) (by omega), access (k := k) (i := k+1) (by omega)]
  exact congrArg₂ (· + ·) (access ((Nat.div_le_self (k+2) (a (k+2))).trans_lt (by omega)))
    (access ((Nat.div_le_self (k+1) (a (k+1))).trans_lt (by omega)))

/-- A constant pair of denominators, inside one quotient cell. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → (∃ n : ℕ, 1 ≤ n ∧ a n = r) →
    ∃ j d : ℕ, 1 ≤ j ∧ 2 ≤ d ∧ a j = d ∧ a (j+1) = d ∧
      (j+1)/d = j/d ∧ a (j/d) = r

/-- A constant pair of denominators across a rising quotient boundary. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → (∃ n : ℕ, 1 ≤ n ∧ a n = r) →
    ∃ j d : ℕ, 1 ≤ j ∧ 2 ≤ d ∧ a j = d ∧ a (j+1) = d ∧
      (j+1)/d = j/d+1 ∧ a (j/d) = r ∧ a (j/d+1) = r+1

theorem pair_sum (j d : ℕ) (hj : 1 ≤ j) (h : a j = d) (hh : a (j+1) = d) :
    a (j+2) = a ((j+1)/d) + a (j/d) := by
  have f := recurrence (j-1)
  rw [show j-1+3=j+2 by omega, show j-1+2=j+1 by omega,
    show j-1+1=j by omega, h, hh] at f
  exact f

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335898.main := by
  intro evenStep oddStep m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases sm : m ≤ 3
    · rcases (show m=1 ∨ m=2 ∨ m=3 by omega) with rfl|rfl|rfl
      · exact ⟨1,by decide,by decide⟩
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨7,by decide,by decide⟩
    have parent := ih (m/2) (by omega) (by omega)
    by_cases split : m = 2*(m/2)
    · obtain ⟨j,d,hj,_,h,hh,t,u⟩ := evenStep (m/2) (by omega) parent
      refine ⟨j+2,by omega,?_⟩
      rw [pair_sum j d hj h hh,t,u]
      omega
    · obtain ⟨j,d,hj,_,h,hh,t,u,w⟩ := oddStep (m/2) (by omega) parent
      refine ⟨j+2,by omega,?_⟩
      rw [pair_sum j d hj h hh,t,u,w]
      omega

end OMA.R_oeis_a335898_R2
