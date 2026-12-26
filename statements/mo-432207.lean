import Mathlib

/-!
Source: https://mathoverflow.net/questions/432207
Credit: @Kay0k1

Fundamental group constraint for capping a circle times sphere boundary by a disk times sphere. Under the van Kampen factorization property the kernel is exactly the normal closure of the boundary generator. In particular a simply connected cap result forces normal generation. No diffeomorphism classification or geometric van Kampen proof.
-/

namespace OMA.S_mo_432207

theorem main :
  ∀ (G P : Type) [Group G] [Group P] (b : G) (q : G →* P), q b = 1 →
    (∀ (K : Type) [Group K] (f : G →* K), f b = 1 →
      ∃ u : P →* K, ∀ x, u (q x) = f x) →
    q.ker = Subgroup.normalClosure ({b} : Set G) ∧
    (Subsingleton P → Subgroup.normalClosure ({b} : Set G) = ⊤) := by
  sorry

end OMA.S_mo_432207
