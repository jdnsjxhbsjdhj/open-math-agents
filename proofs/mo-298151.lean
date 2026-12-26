import OMAStatements.S_mo_298151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298151.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨(n.primeFactorsList : Multiset ℕ), ?_, ?_, ?_⟩
    · intro p hp
      exact Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp hp)
    · rw [Multiset.prod_coe]
      exact Nat.prod_primeFactorsList (by omega)
    · intro Q hQ hprod
      induction Q using Quotient.inductionOn with
      | h l =>
        refine Multiset.coe_eq_coe.mpr (Nat.primeFactorsList_unique ?_ ?_)
        · simpa using hprod
        · intro p hp
          exact hQ p (Multiset.mem_coe.mpr hp)
  · intro α P Q h
    exact ⟨h.length_eq, fun f => (h.map f).sum_eq, fun g => (h.map g).prod_eq⟩
  · intro k χ h
    exact Finset.sum_eq_zero (fun i _ => h i)
  · intro b
    simp
