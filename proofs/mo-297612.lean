import OMAStatements.S_mo_297612
import Mathlib

namespace OMA_Helpers

theorem padicValRat_prod {ι : Type*} (q : ℕ) [Fact q.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat q (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValRat.mul (hf a (by simp))
      (Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (by simp [hi]))),
      ih (fun i hi => hf i (by simp [hi]))]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_297612.main := by
  intro S hprime l _
  refine ⟨?_, ?_, ?_⟩
  · intro e h
    funext q
    haveI : Fact (Nat.Prime q.1) := ⟨hprime q.1 q.2⟩
    have h2 := congrArg (padicValRat q.1) h
    rw [OMA_Helpers.padicValRat_prod q.1 _ _ (fun i _ => zpow_ne_zero _
      (by exact_mod_cast (hprime i.1 i.2).ne_zero))] at h2
    simp only [padicValRat.zpow, padicValRat.of_nat, padicValRat.one] at h2
    rw [Finset.sum_eq_single q] at h2
    · simpa using h2
    · intro b _ hb
      haveI : Fact (Nat.Prime b.1) := ⟨hprime b.1 b.2⟩
      have hne : q.1 ≠ b.1 := fun h => hb (Subtype.ext h.symm)
      rw [padicValNat_primes (p := q.1) (q := b.1) hne]
      simp
    · simp
  · intro v w h
    funext p
    have := congrFun h p
    simpa using this
  · rw [LinearMap.baseChange_id]
    exact Function.injective_id
