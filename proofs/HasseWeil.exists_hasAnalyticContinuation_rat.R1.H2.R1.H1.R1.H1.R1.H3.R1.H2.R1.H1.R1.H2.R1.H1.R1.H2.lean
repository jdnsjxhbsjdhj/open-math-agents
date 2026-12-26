import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Arithmetic Frobenius exists over every rational prime. -/

-- Credit: @bigdegenenergy

open NumberField OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
open scoped Pointwise

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro L _ _ p hp
  classical
  let G := (L ≃ₐ[ℚ] L)
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : Fact p.Prime := ⟨hp⟩
  have : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨P, hP, hPI⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) I
  have : P.IsMaximal := hP
  have hpP : (p : 𝓞 L) ∈ P := by
    have h : (p : ℤ) ∈ P.under ℤ := hPI.over ▸ Ideal.subset_span (Set.mem_singleton (p : ℤ))
    simpa [Ideal.under] using h
  have hPb : P ≠ ⊥ := fun h => by simp [h, hp.ne_zero] at hpP
  have : Finite (𝓞 L ⧸ P) := Submodule.finiteQuotientOfFreeOfRankEq (P.restrictScalars ℤ)
    (Ideal.finrank_eq_finrank (Module.Free.chooseBasis _ _) _ hPb)
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [← hPI.over, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ G P
  have hag (g : G) (x : 𝓞 L) : (↑(g • x) : L) = g (x : L) := rfl
  exact ⟨P, g, hP, hpP, fun x => ⟨g • x, hag g x, hcard ▸ hg x⟩⟩
