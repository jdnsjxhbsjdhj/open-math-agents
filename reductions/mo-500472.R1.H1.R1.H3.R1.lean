import OMAReductions.R_mo_500472_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

-- Bertini over an infinite field, split into the generic irreducibility and the
-- generic reducedness of an affine hyperplane section. The dimension drop and the
-- choice of a rational hyperplane are proved here.

namespace OMA.R_mo_500472_R1_H1_R1_H3_R1

open MvPolynomial

-- The affine linear form is `c 0 + c 1 * X 0 + ... + c n * X (n - 1)`.

-- Bertini irreducibility: a generic rational hyperplane section of a geometrically
-- integral affine variety of dimension at least two is geometrically irreducible,
-- and the hyperplane does not contain the variety.
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (n m : ℕ)
    (r : Fin m → MvPolynomial (Fin n) F),
    let I := Ideal.span (Set.range (fun i ↦ (r i).map (algebraMap F (AlgebraicClosure F))))
    I.IsPrime → 1 < ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure F) ⧸ I) →
    ∃ D : MvPolynomial (Fin (n + 1)) F, D ≠ 0 ∧
      ∀ c : Fin (n + 1) → F, eval c D ≠ 0 →
        (C (c 0) + ∑ i : Fin n, C (c i.succ) * X i : MvPolynomial (Fin n) F).map (algebraMap F (AlgebraicClosure F)) ∉ I ∧
        (I ⊔ Ideal.span {(C (c 0) + ∑ i : Fin n, C (c i.succ) * X i : MvPolynomial (Fin n) F).map (algebraMap F (AlgebraicClosure F))}).radical.IsPrime

-- Bertini reducedness: a generic rational hyperplane section of a geometrically
-- integral affine variety is geometrically reduced.
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (n m : ℕ)
    (r : Fin m → MvPolynomial (Fin n) F),
    let I := Ideal.span (Set.range (fun i ↦ (r i).map (algebraMap F (AlgebraicClosure F))))
    I.IsPrime → 1 < ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure F) ⧸ I) →
    ∃ D : MvPolynomial (Fin (n + 1)) F, D ≠ 0 ∧
      ∀ c : Fin (n + 1) → F, eval c D ≠ 0 →
        (I ⊔ Ideal.span {(C (c 0) + ∑ i : Fin n, C (c i.succ) * X i : MvPolynomial (Fin n) F).map (algebraMap F (AlgebraicClosure F))}).IsRadical

private theorem dimDrop {A : Type} [CommRing A] (I J : Ideal A) [I.IsPrime]
    (hIJ : I ≤ J) (x : A) (hx : x ∈ J) (hxI : x ∉ I) :
    ringKrullDim (A ⧸ J) + 1 ≤ ringKrullDim (A ⧸ I) := by
  refine ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hIJ)
    (Ideal.Quotient.factor_surjective hIJ) (r := Ideal.Quotient.mk I x) ?_ ?_
  · apply mem_nonZeroDivisors_of_ne_zero
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hx

private theorem withBotLt (a b : WithBot ℕ∞) (n : ℕ) (h : a + 1 ≤ b) (hb : b ≤ n)
    (hb1 : 1 < b) : a < b := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_lt_iff_ne_bot.mpr (ne_bot_of_gt hb1)
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => exact absurd hb1 (not_lt_bot)
    | coe b =>
      have h' : a + 1 ≤ b := by exact_mod_cast h
      have hb' : b ≤ n := by exact_mod_cast hb
      have hbt : b ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hb'
      lift b to ℕ using hbt
      have hat : a ≠ ⊤ := by
        rintro rfl
        simp at h'
      lift a to ℕ using hat
      have h'' : a + 1 ≤ b := by exact_mod_cast h'
      exact_mod_cast (show a < b by omega)

theorem main : H1 → H2 → OMA.R_mo_500472_R1_H1_R1.H3 := by
  intro h1 h2 F _ _ n m r I dim hI hdim
  obtain ⟨D1, hD1, hc1⟩ := h1 F n m r hI hdim
  obtain ⟨D2, hD2, hc2⟩ := h2 F n m r hI hdim
  have hD : D1 * D2 ≠ 0 := mul_ne_zero hD1 hD2
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1) → F, eval c (D1 * D2) ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hD (MvPolynomial.funext fun x ↦ by simp only [hne x, map_zero])
  rw [map_mul] at hc
  obtain ⟨hNot, hRad⟩ := hc1 c (left_ne_zero_of_mul hc)
  have hRed := hc2 c (right_ne_zero_of_mul hc)
  let φ := MvPolynomial.map (σ := Fin n) (algebraMap F (AlgebraicClosure F))
  let s : Fin (m + 1) → MvPolynomial (Fin n) F := Matrix.vecCons (C (c 0) + ∑ i : Fin n, C (c i.succ) * X i : MvPolynomial (Fin n) F) r
  refine ⟨m + 1, s, ?_⟩
  have hJ : Ideal.span (Set.range (fun i ↦ (s i).map (algebraMap F (AlgebraicClosure F)))) =
      I ⊔ Ideal.span {(C (c 0) + ∑ i : Fin n, C (c i.succ) * X i : MvPolynomial (Fin n) F).map (algebraMap F (AlgebraicClosure F))} := by
    have hcomp : (fun i ↦ (s i).map (algebraMap F (AlgebraicClosure F))) = φ ∘ s := rfl
    rw [hcomp, Set.range_comp, Matrix.range_cons, Set.image_union, Set.image_singleton,
      Ideal.span_union, sup_comm]
    congr 1
    change _ = Ideal.span (Set.range (φ ∘ r))
    rw [Set.range_comp]
  refine ⟨?_, ?_, ?_⟩
  · apply Ideal.span_mono
    change Set.range r ⊆ Set.range (Matrix.vecCons (C (c 0) + ∑ i : Fin n, C (c i.succ) * X i : MvPolynomial (Fin n) F) r)
    rw [Matrix.range_cons]
    exact Set.subset_union_right
  · rw [hJ]
    rw [← hRed.radical]
    exact hRad
  · rw [hJ]
    have hle : I ≤ I ⊔ Ideal.span {(C (c 0) + ∑ i : Fin n, C (c i.succ) * X i : MvPolynomial (Fin n) F).map (algebraMap F (AlgebraicClosure F))} :=
      le_sup_left
    have hdrop := dimDrop I _ hle _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      hNot
    have hfin : dim ≤ n := by
      refine (ringKrullDim_quotient_le I).trans ?_
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
    exact withBotLt _ dim n hdrop hfin hdim

end OMA.R_mo_500472_R1_H1_R1_H3_R1
