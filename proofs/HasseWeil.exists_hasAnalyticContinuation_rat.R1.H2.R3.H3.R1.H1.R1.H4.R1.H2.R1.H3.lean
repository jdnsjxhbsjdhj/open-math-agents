import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Integral charts of the two Tate normal forms

In the finite chart, factor the discriminant and use Bézout identities
with constants 5 and 49 for the factors away from zero and one. If the
parameter is not integral, its inverse belongs to the maximal ideal and
the fourth invariant in the opposite chart reduces to one.
-/

namespace IntegralTate

open WeierstrassCurve IsLocalRing

private def five {R : Type} [CommRing R] (t : R) : WeierstrassCurve R :=
  ⟨1-t,-t,-t,0,0⟩

private def seven {R : Type} [CommRing R] (t : R) : WeierstrassCurve R :=
  ⟨1-(t^2-t),-(t^3-t^2),-(t^3-t^2),0,0⟩

private def fiveInv {R : Type} [CommRing R] (s : R) : WeierstrassCurve R :=
  ⟨s-1,-s,-s^2,0,0⟩

private def sevenInv {R : Type} [CommRing R] (s : R) : WeierstrassCurve R :=
  ⟨s^2-1+s,-(1-s)*s,-(1-s)*s^3,0,0⟩

section Roots
variable {F : Type} [Field F]

private lemma five_no_common_root (h : (5 : F) ≠ 0) (t : F) (hc : (five t).c₄ = 0) :
    (five t).Δ ≠ 0 := by
  have hd : (five t).Δ = t ^ 5 * (t ^ 2 - 11*t - 1) := by
    simp only [five,Δ,b₂,b₄,b₆,b₈]
    ring
  rw [hd]
  apply mul_ne_zero
  · apply pow_ne_zero
    intro ht
    subst t
    simp [five,c₄,b₂,b₄] at hc
  · intro ht
    apply h
    simp only [five,c₄,b₂,b₄] at hc
    linear_combination (122 - 11*t) * hc + (11*t^3 - 133*t^2 + 166*t + 117) * ht

private lemma seven_no_common_root (h : (7 : F) ≠ 0) (t : F) (hc : (seven t).c₄ = 0) :
    (seven t).Δ ≠ 0 := by
  have hd : (seven t).Δ = t ^ 7 * (t-1) ^ 7 * (t^3 - 8*t^2 + 5*t + 1) := by
    simp only [seven,Δ,b₂,b₄,b₆,b₈]
    ring
  rw [hd]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)) ?_
  · intro ht
    subst t
    simp [seven,c₄,b₂,b₄] at hc
  · intro ht
    rw [sub_eq_zero.mp ht] at hc
    simp [seven,c₄,b₂,b₄] at hc
  · intro ht
    apply pow_ne_zero 2 h
    simp only [seven,c₄,b₂,b₄] at hc
    linear_combination (-444*t^2+3005*t+1710)*hc +
      (444*t^7-4781*t^6+12530*t^5-6853*t^4-693*t^3+6776*t^2-1540*t-1661)*ht

end Roots

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private lemma coprime_of_units {a b : R} (h : IsUnit a ∨ IsUnit b) : IsCoprime a b := by
  rcases h with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · exact ⟨↑u⁻¹,0,by simp⟩
  · exact ⟨0,↑u⁻¹,by simp⟩

private lemma coprime_of_reduction (A : WeierstrassCurve R)
    (h : (A.map (residue R)).c₄ = 0 → (A.map (residue R)).Δ ≠ 0) : IsCoprime A.c₄ A.Δ := by
  rw [map_c₄,map_Δ] at h
  apply coprime_of_units
  rw [← residue_ne_zero_iff_isUnit,← residue_ne_zero_iff_isUnit]
  by_cases hc : residue R A.c₄ = 0
  · exact Or.inr (h hc)
  · exact Or.inl hc

private lemma parameters (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (t : K) :
    (∃ r : R, algebraMap R K r = t) ∨
      ∃ s : R, algebraMap R K s = t⁻¹ ∧ residue R s = 0 ∧ t ≠ 0 := by
  by_cases ht : ∃ r : R, algebraMap R K r = t
  · exact Or.inl ht
  right
  have hn : t ≠ 0 := fun h => ht ⟨0, by rw [h,map_zero]⟩
  have h1 : ¬ ValuationRing.valuation R K t ≤ 1 := fun h =>
    ht ((ValuationRing.mem_integer_iff R K t).mp ((Valuation.mem_integer_iff _ _).mpr h))
  have h2 := ((ValuationRing.valuation R K).val_le_one_or_val_inv_le_one t).resolve_left h1
  obtain ⟨s,hs⟩ := (ValuationRing.mem_integer_iff R K t⁻¹).mp
    ((Valuation.mem_integer_iff _ _).mpr h2)
  refine ⟨s,hs,?_,hn⟩
  by_contra hu
  obtain ⟨u,hu'⟩ := (residue_ne_zero_iff_isUnit s).mp hu
  apply ht
  refine ⟨↑u⁻¹,?_⟩
  have he : algebraMap R K (↑u⁻¹ : R) * t⁻¹ = 1 := by
    rw [← hs,← hu',← map_mul,Units.inv_mul,map_one]
  exact mul_right_cancel₀ (inv_ne_zero hn) (he.trans (mul_inv_cancel₀ hn).symm)

private lemma chart_five (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (t : K) (h : (5 : ResidueField R) ≠ 0) :
    ∃ (D : VariableChange K) (A : WeierstrassCurve R),
      D • five t = A.baseChange K ∧ IsCoprime A.c₄ A.Δ := by
  rcases parameters R K t with ⟨r,rfl⟩|⟨s,hs,hs₀,ht⟩
  · refine ⟨1,five r,?_,coprime_of_reduction _ ?_⟩
    · simp [five,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    · have hm : (five r).map (residue R) = five (residue R r) := by
        simp [five,WeierstrassCurve.map]
      rw [hm]
      exact five_no_common_root h _
  · let D : VariableChange K := ⟨Units.mk0 t ht,0,0,0⟩
    refine ⟨D,fiveInv s,?_,coprime_of_reduction _ ?_⟩
    · ext <;> simp [D,variableChange_def,Units.val_inv_eq_inv_val,five,fiveInv,
        WeierstrassCurve.baseChange,hs] <;> field_simp <;> ring
    · simp [fiveInv,c₄,b₂,b₄,hs₀]

private lemma chart_seven (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (t : K) (h : (7 : ResidueField R) ≠ 0) :
    ∃ (D : VariableChange K) (A : WeierstrassCurve R),
      D • seven t = A.baseChange K ∧ IsCoprime A.c₄ A.Δ := by
  rcases parameters R K t with ⟨r,rfl⟩|⟨s,hs,hs₀,ht⟩
  · refine ⟨1,seven r,?_,coprime_of_reduction _ ?_⟩
    · simp [seven,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    · have hm : (seven r).map (residue R) = seven (residue R r) := by
        simp [seven,WeierstrassCurve.map]
      rw [hm]
      exact seven_no_common_root h _
  · let D : VariableChange K := ⟨Units.mk0 (t^2) (pow_ne_zero _ ht),0,0,0⟩
    refine ⟨D,sevenInv s,?_,coprime_of_reduction _ ?_⟩
    · ext <;> simp [D,variableChange_def,Units.val_inv_eq_inv_val,seven,sevenInv,
        WeierstrassCurve.baseChange,hs] <;> field_simp <;> ring
    · simp [sevenInv,c₄,b₂,b₄,hs₀]

end IntegralTate

open IntegralTate

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro R K _ _ _ _ _ _ _ l hl h t
  rcases hl with rfl|rfl
  · exact chart_five R K t (by simpa only [Nat.cast_ofNat] using h)
  · exact chart_seven R K t (by simpa only [Nat.cast_ofNat] using h)
