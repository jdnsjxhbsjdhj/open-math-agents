import OMAStatements.S_mo_365710
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_365710

namespace OMA.R_mo_365710_R1

/-- Every Weyl algebra over a characteristic zero field admits a right fraction embedding
into an L-division algebra. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (r : ℕ),
    ∃ (W : Type) (_ : DivisionRing W) (_ : Algebra L W) (g : WeylAlgebra L r →ₐ[L] W),
      IsFractionEmbedding g.toRingHom

/-- For every algebraically closed characteristic zero field K and n >= 2, the enveloping
algebra of sp_{2n}(K) admits a right fraction embedding into a K-division algebra. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 2 ≤ n →
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra K D)
      (f : UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K) →ₐ[K] D),
      IsFractionEmbedding f.toRingHom

/-- Rank 2 Gelfand-Kirillov isomorphism: for sp_4(K), the fraction division rings of
U(sp_4(K)) and of the 4-th Weyl algebra over K(t_1, t_2) are isomorphic over K. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (D : Type) [DivisionRing D] [Algebra K D]
    (f : UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin 2) K) →ₐ[K] D),
    IsFractionEmbedding f.toRingHom →
    let L := FractionRing (MvPolynomial (Fin 2) K)
    ∀ (W : Type) [DivisionRing W] [Algebra L W] (g : WeylAlgebra L 4 →ₐ[L] W),
      IsFractionEmbedding g.toRingHom →
      ∃ (e : W ≃+* D), ∀ k : K,
        e (algebraMap L W (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.C k))) =
          algebraMap K D k

/-- Higher rank Gelfand-Kirillov isomorphism: for n >= 3, the fraction division rings of
U(sp_{2n}(K)) and of the n^2-th Weyl algebra over K(t_1, ..., t_n) are isomorphic over K. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
    ∀ (D : Type) [DivisionRing D] [Algebra K D]
      (f : UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K) →ₐ[K] D),
      IsFractionEmbedding f.toRingHom →
      let L := FractionRing (MvPolynomial (Fin n) K)
      ∀ (W : Type) [DivisionRing W] [Algebra L W] (g : WeylAlgebra L (n * n) →ₐ[L] W),
        IsFractionEmbedding g.toRingHom →
        ∃ (e : W ≃+* D), ∀ k : K,
          e (algebraMap L W (algebraMap (MvPolynomial (Fin n) K) L (MvPolynomial.C k))) =
            algebraMap K D k

private lemma isFractionEmbedding_comp_ringEquiv
    {A W D : Type} [Ring A] [DivisionRing W] [DivisionRing D]
    {g : A →+* W} (hg : IsFractionEmbedding g) (e : W ≃+* D) :
    IsFractionEmbedding (e.toRingHom.comp g) := by
  refine ⟨e.injective.comp hg.1, fun x => ?_⟩
  rcases hg.2 (e.symm x) with ⟨a, b, hb, hEq⟩
  refine ⟨a, b, hb, ?_⟩
  have h1 : x = e (g a * (g b)⁻¹) := by
    rw [← hEq, RingEquiv.apply_symm_apply]
  rw [h1, map_mul, map_inv₀]
  rfl

private lemma charZero_fractionRing_mvPolynomial
    (K : Type) [Field K] [CharZero K] (s : ℕ) :
    CharZero (FractionRing (MvPolynomial (Fin s) K)) := by
  have hinj1 : Function.Injective (MvPolynomial.C : K →+* MvPolynomial (Fin s) K) :=
    MvPolynomial.C_injective (Fin s) K
  have hinj2 : Function.Injective
      (algebraMap (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))) :=
    IsFractionRing.injective (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))
  have hinj : Function.Injective
      ((algebraMap (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))).comp
        (MvPolynomial.C : K →+* MvPolynomial (Fin s) K)) :=
    hinj2.comp hinj1
  exact ⟨fun a b h => by
    apply Nat.cast_injective (R := K)
    apply hinj
    simpa only [map_natCast] using h⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_365710.main := by
  intro h1 h2 h3 h4 K _ _ _ n hn
  rcases h2 K n hn with ⟨D, instDivD, instAlgD, f, hf⟩
  let _ : DivisionRing D := instDivD
  let _ : Algebra K D := instAlgD
  let L := FractionRing (MvPolynomial (Fin n) K)
  have _ : CharZero L := charZero_fractionRing_mvPolynomial K n
  rcases h1 L (n * n) with ⟨W, instDivW, instAlgW, g, hg⟩
  let _ : DivisionRing W := instDivW
  let _ : Algebra L W := instAlgW
  have heEx : ∃ (e : W ≃+* D), ∀ k : K,
      e (algebraMap L W (algebraMap (MvPolynomial (Fin n) K) L (MvPolynomial.C k))) =
        algebraMap K D k := by
    by_cases hn2 : n = 2
    · subst hn2
      exact h3 K D f hf W g hg
    · have hn3 : 3 ≤ n := by omega
      exact h4 K n hn3 D f hf W g hg
  rcases heEx with ⟨e, he⟩
  refine ⟨n * n, n, D, instDivD, instAlgD, f, e.toRingHom.comp g.toRingHom, hf,
    isFractionEmbedding_comp_ringEquiv hg e, ?_⟩
  intro k
  change e (g (algebraMap L (WeylAlgebra L (n * n))
    (algebraMap (MvPolynomial (Fin n) K) L (MvPolynomial.C k)))) = algebraMap K D k
  rw [g.commutes]
  exact he k

end OMA.R_mo_365710_R1
