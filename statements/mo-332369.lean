import Mathlib

/-!
# De Jong and Andre fundamental groups of the p-adic projective line are different

Source: https://mathoverflow.net/questions/332369

For the projective line over C_p the post recalls three facts: de Jong's fundamental group D
surjects continuously onto SL_2(Q_p); Andre's fundamental group A injects into the algebraic
fundamental group E; and E is trivial. It asks to confirm that the two groups are not isomorphic,
and whether the homotopy type determines the algebraic one. The statement proves the group theory
behind this, with the three facts as hypotheses where they are used.

1. SL_2(Q_p) has no proper subgroup of finite index. Every homomorphism to a finite group, and
   every homomorphism to a residually finite group (in particular to a profinite group), is
   trivial. So the surjection onto SL_2(Q_p) is invisible to finite etale coverings, which is
   why it is compatible with E being trivial.
2. SL_2(Z_p), the matrices with entries of norm at most 1, is an open subgroup of infinite
   index (written index = 0, as usual in Mathlib). Its preimage U in D is an open subgroup of
   infinite index, and the only finite index subgroup of D containing U is D itself. In terms of coverings: there is an infinite connected
   covering in the sense of de Jong with no nontrivial finite intermediate covering, so
   the coverings in the sense of de Jong are not recovered from the finite ones.
3. Every homomorphism from D to E, for any E in which every element other than 1 is detected by a
   finite quotient, kills any subgroup of D isomorphic to SL_2(Q_p) or a quotient of it.
4. With E trivial and A injecting in E, there is no surjective homomorphism from A to D, so A
   and D are not isomorphic, even as abstract groups.

Scope: rigid and Berkovich spaces, their coverings, and the three quoted facts are not
formalized. The remaining questions of the post (other definitions, a homotopy type built from
a topos, an Artin comparison theorem, higher homotopy groups) are not addressed.
-/

open Matrix

namespace OMA.S_mo_332369

/-- The group SL_2(Q_p) with its p-adic topology. -/
abbrev G (p : ℕ) [Fact p.Prime] : Type := SpecialLinearGroup (Fin 2) ℚ_[p]

/-- Residually finite: every element other than 1 survives in some finite quotient. -/
def ResFin (E : Type) [Group E] : Prop :=
  ∀ e : E, e ≠ 1 → ∃ N : Subgroup E, N.Normal ∧ N.FiniteIndex ∧ e ∉ N

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    ((∀ H : Subgroup (G p), H.FiniteIndex → H = ⊤) ∧
      (∀ (F : Type) [Group F] [Finite F] (f : G p →* F), f = 1) ∧
      (∀ (E : Type) [Group E], ResFin E → ∀ f : G p →* E, f = 1) ∧
      (∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
        [TotallyDisconnectedSpace E] [T2Space E], ResFin E ∧ ∀ f : G p →* E, f = 1)) ∧
    (∃ K : Subgroup (G p), (∀ g, g ∈ K ↔ ∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1) ∧
      IsOpen (K : Set (G p)) ∧ K.index = 0 ∧
      ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (φ : D →* G p),
        Continuous φ → Function.Surjective φ →
        IsOpen (K.comap φ : Set D) ∧ (K.comap φ).index = 0 ∧
        ∀ H : Subgroup D, K.comap φ ≤ H → H.FiniteIndex → H = ⊤) ∧
    (∀ (D E : Type) [Group D] [Group E], ResFin E → ∀ (f : D →* E) (i : G p →* D),
      ∀ g, f (i g) = 1) ∧
    (∀ (D A E : Type) [Group D] [Group A] [Group E] (φ : D →* G p) (ι : A →* E),
      Function.Surjective φ → Function.Injective ι → Subsingleton E →
      (¬ ∃ f : A →* D, Function.Surjective f) ∧ IsEmpty (A ≃* D)) := by
  sorry

end OMA.S_mo_332369
