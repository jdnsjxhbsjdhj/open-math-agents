import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace Diamond

open IsLocalRing

/-- For a finite local diamond algebra the two size bounds force freeness.
The upper bound is only on the closed fibre of the Hecke module. -/
theorem basis_of_card (S M : Type) [CommRing S] [IsLocalRing S] [Finite S]
    [AddCommGroup M] [Module S M] [Finite M] (d : ℕ)
    (hl : Nat.card S ^ d ≤ Nat.card M)
    (hu : Nat.card (M ⧸ (maximalIdeal S • ⊤ : Submodule S M)) ≤
      Nat.card (ResidueField S) ^ d) :
    Nonempty (Module.Basis (Fin d) S M) := by
  let q := (maximalIdeal S • ⊤ : Submodule S M)
  let Q := M ⧸ q
  letI : Module (ResidueField S) Q :=
    (inferInstance : Module (S ⧸ maximalIdeal S)
      (M ⧸ (maximalIdeal S • ⊤ : Submodule S M)))
  letI : IsScalarTower S (ResidueField S) Q :=
    (inferInstance : IsScalarTower S (S ⧸ maximalIdeal S)
      (M ⧸ (maximalIdeal S • ⊤ : Submodule S M)))
  haveI : Finite (ResidueField S) := Finite.of_surjective (residue S) residue_surjective
  haveI : Finite Q := Finite.of_surjective q.mkQ q.mkQ_surjective
  let n := Module.finrank (ResidueField S) Q
  have hn : n ≤ d := by
    apply (pow_le_pow_iff_right₀ (Finite.one_lt_card (α := ResidueField S))).mp
    exact (Module.natCard_eq_pow_finrank (K := ResidueField S) (V := Q)).symm.le.trans hu
  let b : Module.Basis (Fin n) (ResidueField S) Q := Module.finBasis _ _
  choose f hf using fun i : Fin n => q.mkQ_surjective (b i)
  have hspan : Submodule.span S (Set.range f) = ⊤ := by
    rw [← IsLocalRing.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp]
    change Submodule.span S (Set.range (q.mkQ ∘ f)) = ⊤
    rw [show q.mkQ ∘ f = ⇑b from funext hf,
      ← Submodule.restrictScalars_span S (ResidueField S) residue_surjective,
      Submodule.restrictScalars_eq_top_iff]
    exact b.span_eq
  have hsur : Function.Surjective (Fintype.linearCombination S f) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan]
  have hd : d ≤ n := by
    apply (pow_le_pow_iff_right₀ (Finite.one_lt_card (α := S))).mp
    refine hl.trans ?_
    simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_surjective _ hsur
  have hbij := hsur.bijective_of_nat_card_le (by
    rw [Nat.card_fun, Nat.card_fin, hn.antisymm hd]
    exact hl)
  let e := LinearEquiv.ofBijective (Fintype.linearCombination S f) hbij
  exact ⟨((Pi.basisFun S (Fin n)).map e).reindex (finCongr (hn.antisymm hd))⟩

end Diamond

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 :=
  Diamond.basis_of_card
