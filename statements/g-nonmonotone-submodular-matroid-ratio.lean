import Mathlib

namespace OMA.S_g_nonmonotone_submodular_matroid_ratio

/-- A finite matroid on `Fin n` given by its family of independent sets. -/
structure FinMatroid (n : ℕ) where
  indep : Finset (Fin n) → Prop
  indep_empty : indep ∅
  indep_subset : ∀ {A B : Finset (Fin n)}, A ⊆ B → indep B → indep A
  indep_aug : ∀ {A B : Finset (Fin n)}, indep A → indep B → A.card < B.card →
    ∃ x ∈ B \ A, indep (insert x A)

/-- A non-negative (not necessarily monotone) submodular set function on `Fin n`. -/
def IsNonnegSubmodular {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  (∀ S : Finset (Fin n), 0 ≤ f S) ∧
  (∀ A B : Finset (Fin n), f (A ∪ B) + f (A ∩ B) ≤ f A + f B)

/-- A local optimum of `f` over the restriction of matroid `M` to ground subset `R`
under single-element deletions, insertions, and exchanges. -/
def IsLocalOpt {n : ℕ} (M : FinMatroid n) (f : Finset (Fin n) → ℝ)
    (R S : Finset (Fin n)) : Prop :=
  S ⊆ R ∧ M.indep S ∧
  (∀ x ∈ S, f (S.erase x) ≤ f S) ∧
  (∀ y ∈ R \ S, M.indep (insert y S) → f (insert y S) ≤ f S) ∧
  (∀ x ∈ S, ∀ y ∈ R \ S, M.indep (insert y (S.erase x)) → f (insert y (S.erase x)) ≤ f S)

/--
Foundational approximation bounds for non-monotone submodular maximization over a matroid:
1. Local-optimality structural bound (Lee–Mirrokni–Nagarajan–Sviridenko): for any local optimum `S`
   on `M|_R` and any independent `OPT ⊆ R`, `f (S ∪ OPT) + f (S ∩ OPT) ≤ 2 * f S`.
2. Two-pass local search 1/4-approximation over any matroid: for any local optimum `S₁` on `M`
   and any local optimum `S₂` on `M|_{U \ S₁}`, `f OPT ≤ 4 * max (f S₁) (f S₂)` (and such local
   optima exist for every matroid and objective).
3. Feige–Mirrokni–Vondrák uniform random sampling inequality: the average of `f` over all subsets
   is at least `(f ∅ + f OPT + f (univ \ OPT) + f univ) / 4` (giving 1/4 in general and 1/2 for
   symmetric submodular objectives).
-/
theorem main :
    (∀ (n : ℕ) (M : FinMatroid n) (f : Finset (Fin n) → ℝ),
      IsNonnegSubmodular f →
      ∀ (R S OPT : Finset (Fin n)),
        IsLocalOpt M f R S → OPT ⊆ R → M.indep OPT →
        f (S ∪ OPT) + f (S ∩ OPT) ≤ 2 * f S) ∧
    (∀ (n : ℕ) (M : FinMatroid n) (f : Finset (Fin n) → ℝ),
      IsNonnegSubmodular f →
      (∃ S₁ S₂ : Finset (Fin n),
        IsLocalOpt M f Finset.univ S₁ ∧
        IsLocalOpt M f (Finset.univ \ S₁) S₂) ∧
      ∀ (S₁ S₂ OPT : Finset (Fin n)),
        IsLocalOpt M f Finset.univ S₁ →
        IsLocalOpt M f (Finset.univ \ S₁) S₂ →
        M.indep OPT →
        f OPT ≤ 4 * max (f S₁) (f S₂)) ∧
    (∀ (n : ℕ) (f : Finset (Fin n) → ℝ),
      IsNonnegSubmodular f →
      ∀ (OPT : Finset (Fin n)),
        (f ∅ + f OPT + f (Finset.univ \ OPT) + f Finset.univ) / 4 ≤
        (∑ R : Finset (Fin n), f R) / (2 ^ n : ℝ)) := by
  sorry

end OMA.S_g_nonmonotone_submodular_matroid_ratio
