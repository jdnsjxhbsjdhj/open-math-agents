import OMAReductions.R_mo_395188_R1
import Mathlib

/-!
DNF, inequality, and stride reduction for mo-395188.R1.H1

-- Credit: @bigdegenenergy

We decompose OMA.R_mo_395188_R1.H1 into three pieces:
- H1: Existence of a piecewise (DNF) polynomial system with polynomial
  non-negativity constraints whose strided iterates satisfy the
  super-double-exponential lower bound on non-integers.
- H2: Compression of any DNF polynomial system with non-negativity constraints
  into a single polynomial via Lagrange four-square encoding, sums of squares,
  and branch products, preserving integer coverage and bounding stages.
- H3: Monotone-operator stride bridge upgrading a strided stage bound
  T^[s * m + 1] Set.univ to every stage T^[n + 1] Set.univ.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_395188_R1_H1_R1
open OMA.S_mo_395188

def H1 : Prop :=
  ∃ (k r m p s : ℕ) (M : ℤ)
    (Qs : Fin r → Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (Rs : Fin r → Fin p → MvPolynomial (Option (Fin k)) ℤ),
    0 < k ∧ 0 < s ∧
    (∀ x : ℤ, M ≤ x →
      ∃ (y : Fin k → ℕ) (t : Fin r),
        (∀ i : Fin m, evalAt (Qs t i) (x : ℚ) (fun j => (y j : ℚ)) = 0) ∧
        (∀ l : Fin p, 0 ≤ evalAt (Rs t l) (x : ℚ) (fun j => (y j : ℚ)))) ∧
    ∀ d : ℕ, ∃ N : ℕ, ∀ m' : ℕ, N ≤ m' →
      ∀ x ∈ (fun allowed : Set ℚ =>
        {q | (∃ z : ℤ, 0 ≤ z ∧ z ≤ max 2 M ∧ (z : ℚ) = q) ∨
          ((M : ℚ) < q ∧ ∃ y : Fin k → ℚ, (∀ j, y j ∈ allowed) ∧
            ∃ t : Fin r,
              (∀ i : Fin m, evalAt (Qs t i) q y = 0) ∧
              (∀ l : Fin p, 0 ≤ evalAt (Rs t l) q y))})^[s * m' + 1] Set.univ,
        (∀ z : ℤ, (z : ℚ) ≠ x) → ((2 ^ (d ^ m') : ℕ) : ℚ) ≤ x

def H2 : Prop :=
  ∀ {k r m p : ℕ} (M : ℤ)
    (Qs : Fin r → Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (Rs : Fin r → Fin p → MvPolynomial (Option (Fin k)) ℤ),
    ∃ (k' : ℕ) (P : MvPolynomial (Option (Fin k')) ℤ),
      k ≤ k' ∧
      ((∀ x : ℤ, M ≤ x →
          ∃ (y : Fin k → ℕ) (t : Fin r),
            (∀ i : Fin m, evalAt (Qs t i) (x : ℚ) (fun j => (y j : ℚ)) = 0) ∧
            (∀ l : Fin p, 0 ≤ evalAt (Rs t l) (x : ℚ) (fun j => (y j : ℚ)))) →
        ∀ x : ℤ, M ≤ x →
          ∃ y' : Fin k' → ℕ, evalAt P (x : ℚ) (fun j => (y' j : ℚ)) = 0) ∧
      ∀ n : ℕ,
        (fun allowed : Set ℚ =>
          {q | (∃ z : ℤ, 0 ≤ z ∧ z ≤ max 2 M ∧ (z : ℚ) = q) ∨
            ((M : ℚ) < q ∧ ∃ y : Fin k' → ℚ, (∀ j, y j ∈ allowed) ∧
              evalAt P q y = 0)})^[n + 1] Set.univ ⊆
        (fun allowed : Set ℚ =>
          {q | (∃ z : ℤ, 0 ≤ z ∧ z ≤ max 2 M ∧ (z : ℚ) = q) ∨
            ((M : ℚ) < q ∧ ∃ y : Fin k → ℚ, (∀ j, y j ∈ allowed) ∧
              ∃ t : Fin r,
                (∀ i : Fin m, evalAt (Qs t i) q y = 0) ∧
                (∀ l : Fin p, 0 ≤ evalAt (Rs t l) q y))})^[n + 1] Set.univ

def H3 : Prop :=
  ∀ (T : Set ℚ → Set ℚ), Monotone T → ∀ s : ℕ, 0 < s →
    (∀ d : ℕ, ∃ N : ℕ, ∀ m' : ℕ, N ≤ m' →
      ∀ x ∈ T^[s * m' + 1] Set.univ,
        (∀ z : ℤ, (z : ℚ) ≠ x) → ((2 ^ (d ^ m') : ℕ) : ℚ) ≤ x) →
    (∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ x ∈ T^[n + 1] Set.univ,
        (∀ z : ℤ, (z : ℚ) ≠ x) → ((2 ^ (d ^ n) : ℕ) : ℚ) ≤ x)

private lemma stepDNF_monotone {k r m p : ℕ}
    (Qs : Fin r → Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (Rs : Fin r → Fin p → MvPolynomial (Option (Fin k)) ℤ)
    (M : ℤ) :
    Monotone (fun allowed : Set ℚ =>
      {q | (∃ z : ℤ, 0 ≤ z ∧ z ≤ max 2 M ∧ (z : ℚ) = q) ∨
        ((M : ℚ) < q ∧ ∃ y : Fin k → ℚ, (∀ j, y j ∈ allowed) ∧
          ∃ t : Fin r,
            (∀ i : Fin m, evalAt (Qs t i) q y = 0) ∧
            (∀ l : Fin p, 0 ≤ evalAt (Rs t l) q y))}) := by
  intro A B hAB q hq
  rcases hq with hleft | ⟨hM, y, hy, t, hQ, hR⟩
  · exact Or.inl hleft
  · exact Or.inr ⟨hM, y, fun j => hAB (hy j), t, hQ, hR⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_395188_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨k, r, m, p, s, M, Qs, Rs, hk, hs, hint, hgrow⟩ := h1
  obtain ⟨k', P, hk', hPint, hPsub⟩ := h2 M Qs Rs
  have hfull := h3 _ (stepDNF_monotone Qs Rs M) s hs hgrow
  refine ⟨k', 1, M, fun _ => P, lt_of_lt_of_le hk hk', ?_, ?_⟩
  · intro x hx
    obtain ⟨y', hy'⟩ := hPint hint x hx
    exact ⟨y', fun _ => hy'⟩
  · intro d
    obtain ⟨N, hN⟩ := hfull d
    refine ⟨N, fun n hn x hx hnonint => ?_⟩
    have hstep_eq :
        (fun allowed : Set ℚ =>
          {q | (∃ z : ℤ, 0 ≤ z ∧ z ≤ max 2 M ∧ (z : ℚ) = q) ∨
            ((M : ℚ) < q ∧ ∃ y : Fin k' → ℚ, (∀ j, y j ∈ allowed) ∧
              ∀ _ : Fin 1, evalAt P q y = 0)}) =
        (fun allowed : Set ℚ =>
          {q | (∃ z : ℤ, 0 ≤ z ∧ z ≤ max 2 M ∧ (z : ℚ) = q) ∨
            ((M : ℚ) < q ∧ ∃ y : Fin k' → ℚ, (∀ j, y j ∈ allowed) ∧
              evalAt P q y = 0)}) := by
      funext allowed
      ext q
      simp
    rw [hstep_eq] at hx
    exact hN n hn x (hPsub n hx) hnonint

end OMA.R_mo_395188_R1_H1_R1
