import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2

open scoped BigOperators

/-- The local rationality statements for the distinguished class of the
almost maximal orthogonal Grassmannian. The three clauses correspond to
the division case of Proposition 3.1, isotropic detection from Section 4,
and the candidate coefficients in the descent argument of Theorem 7.2.
The last clause exposes the coefficient equation before the parity step. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → (∀ r : ℕ, 2 ^ r ≠ n + 1) → (∀ r : ℕ, 2 ^ r ≠ n + 2) →
    let C (K : Type) [Field K] (a : Fin (2 * n + 1) → K) :=
      CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)
    ∃ S : ∀ (K : Type) [Field K], (Fin (2 * n + 1) → K) → Prop,
      (∀ (K : Type) [Field K] [CharZero K] (a : Fin (2 * n + 1) → K),
        (∀ j, a j ≠ 0) → NoZeroDivisors (C K a) → ¬ S K a) ∧
      (∀ (K : Type) [Field K] [CharZero K] (a : Fin (2 * n + 1) → K),
        (∀ j, a j ≠ 0) → ¬ NoZeroDivisors (C K a) →
        ∀ x : Fin (2 * n + 1) → K, x ≠ 0 → (∑ j, a j * x j ^ 2) = 0 → S K a) ∧
      (∀ (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L]
        (f : K →+* L) (a : Fin (2 * n + 1) → K),
        (∀ j, a j ≠ 0) →
        (NoZeroDivisors (C K a) ∨
          ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra K D)
            (_ : Module.Finite K D) (_ : NoZeroDivisors D),
            Module.finrank K D = 4 ^ (n - 1) ∧
            Nonempty (C K a ≃ₐ[K] Matrix (Fin 2) (Fin 2) D)) →
        (∃ b : Fin (2 * n + 2) → K, (∀ y : Fin (2 * n + 2) → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) ∧
          let R := MvPolynomial (Fin (2 * n)) K
          let P := FractionRing R
          let δ : P := -(algebraMap K P (b (Fin.castSucc (Fin.last (2 * n)))))⁻¹ *
            (algebraMap K P (b (Fin.last (2 * n + 1))) + ∑ k : Fin (2 * n),
              algebraMap K P (b k.castSucc.castSucc) * (algebraMap R P (MvPolynomial.X k)) ^ 2)
          ∃ e : L ≃+* QuadraticAlgebra P δ 0, ∀ x, e (f x) = algebraMap K _ x) →
        S L (fun j => f (a j)) → ¬ S K a →
        ∃ c : ℕ → ZMod 2,
          (∀ i ∈ Finset.Icc 1 ((n + 1) / 2), c i ≠ 0 → ∃ r : ℕ, 2 ^ r = n - i + 1) ∧
          1 = ∑ i ∈ Finset.Icc 1 ((n + 1) / 2), c i * ((n - i + 1).choose i : ZMod 2))

/-- Parity of each potentially nonzero term in the coefficient equation. -/
def H2 : Prop :=
  ∀ n i : ℕ, (∀ r : ℕ, 2 ^ r ≠ n + 1) → 0 < i → 2 * i ≤ n + 1 →
    (∃ r : ℕ, 2 ^ r = n - i + 1) → ((n - i + 1).choose i : ZMod 2) = 0

/-- The division case has a direct algebraic proof using the even Clifford algebra. -/
def H3 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (K : Type) [Field K] [CharZero K] (a : Fin d → K),
    (∀ j, a j ≠ 0) → NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)) →
    ∀ x : Fin d → K, (∑ j, a j * x j ^ 2) = 0 → x = 0

theorem main : H1 → H2 → H3 →
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1.H3 := by
  classical
  intro hGeom hParity hDivision n hn hn1 hn2 s K hFields hChar f a ha0 hDiv
    haStep hQuad hIndex x hx
  obtain ⟨Rational, hInit, hDetect, hDescend⟩ := hGeom n hn hn1 hn2
  have ha : ∀ (i : Fin (s + 1)) (j : Fin (2 * n + 1)), a i j ≠ 0 := by
    refine Fin.induction ha0 (fun t ih j => ?_)
    rw [haStep t j]
    exact fun h => ih j ((f t).injective (h.trans (map_zero (f t)).symm))
  have hirr : ∀ i : Fin (s + 1), ¬ Rational (K i) (a i) := by
    refine Fin.induction (hInit (K 0) (a 0) ha0 hDiv) (fun t ih hRat => ?_)
    have hRat' : Rational (K t.succ) (fun j => f t (a t.castSucc j)) := by
      rw [← funext (haStep t)]
      exact hRat
    obtain ⟨c, hc, heq⟩ := hDescend (K t.castSucc) (K t.succ) (f t)
      (a t.castSucc) (ha t.castSucc) (hIndex t.castSucc) (hQuad t) hRat' ih
    have hsum : ∑ i ∈ Finset.Icc 1 ((n + 1) / 2),
        c i * ((n - i + 1).choose i : ZMod 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hbounds := Finset.mem_Icc.mp hi
      by_cases hci : c i = 0
      · rw [hci, zero_mul]
      · rw [hParity n i hn1 (by omega) (by omega) (hc i hi hci), mul_zero]
    rw [hsum] at heq
    exact one_ne_zero heq
  let last := Fin.last s
  by_cases hD : NoZeroDivisors
      (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K last) (a last)))
  · exact hDivision (2 * n + 1) (by omega) (K last) (a last) (ha last) hD x hx
  · by_contra hne
    exact hirr last (hDetect (K last) (a last) (ha last) hD x hne hx)

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2
