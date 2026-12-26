import Mathlib

/-!
# Genus zero descendent invariants are determined by the primary ones

Source: https://mathoverflow.net/questions/382674
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks how the genus zero descendent Gromov-Witten invariants of X are encoded in the
Frobenius manifold on the cohomology of X, which is built from the primary invariants only.
Here a genus zero theory is a family of numbers N β T, where β is a curve class and T is a
multiset of insertions (k, a) standing for tau_k(T_a), with T_a running over a basis of the
cohomology indexed by ι. The three standard relations of the theory are stated below: the
genus zero topological recursion relation, the divisor equation with its descendent correction
term, and the vanishing convention for unstable invariants.
main states the reconstruction principle: two theories that satisfy these relations and have
the same primary invariants with at least three marked points (the data of the Frobenius
manifold) coincide on all descendent invariants, with any number of marked points and in every
curve class. So the descendents enter through the recursion relation and the divisor equation.
-/

namespace OMA.S_mo_382674

/-- Genus zero topological recursion relation. For at least three insertions, one of them
carrying a positive power of the cotangent line class:
the invariant of tau_(k+1)(T_a), tau_l(T_b), tau_n(T_c) and S in class β is the sum, over
splittings β = β1 + β2 and S = S1 + S2 and over basis indices μ, ν, of
N β1 (tau_k(T_a), T_μ, S1) * g μ ν * N β2 (T_ν, tau_l(T_b), tau_n(T_c), S2),
where g is the inverse matrix of the Poincare pairing. -/
def TRR {ι B R : Type} [Fintype ι] [AddCommMonoid B] [Finset.HasAntidiagonal B] [Field R]
    (g : ι → ι → R) (N : B → Multiset (ℕ × ι) → R) : Prop :=
  ∀ (β : B) (k l n : ℕ) (a b c : ι) (S : Multiset (ℕ × ι)),
    N β ((k + 1, a) ::ₘ (l, b) ::ₘ (n, c) ::ₘ S) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal β,
        ((Multiset.antidiagonal S).map (fun q =>
          ∑ μ : ι, ∑ ν : ι, N p.1 ((k, a) ::ₘ (0, μ) ::ₘ q.1) * g μ ν *
            N p.2 ((0, ν) ::ₘ (l, b) ::ₘ (n, c) ::ₘ q.2))).sum

/-- Divisor equation. For a divisor class T_D with D in Dv, a curve class β and insertions T
(with β nonzero or at least three insertions):
N β (T_D, T) = (D paired with β) * N β T plus the sum over the insertions tau_k(T_a) of T
with k positive of the invariants where tau_k(T_a) is replaced by tau_(k-1)(T_D cup T_a).
The cup product is given by structure constants: T_D cup T_a is the sum over c of
m D a c * T_c. -/
def DivisorEq {ι B R : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid B] [Field R]
    (Dv : Set ι) (pair : ι → B → R) (m : ι → ι → ι → R)
    (N : B → Multiset (ℕ × ι) → R) : Prop :=
  ∀ D ∈ Dv, ∀ (β : B) (T : Multiset (ℕ × ι)), (β ≠ 0 ∨ 3 ≤ Multiset.card T) →
    N β ((0, D) ::ₘ T) = pair D β * N β T +
      (T.map (fun x => if x.1 = 0 then (0 : R)
        else ∑ c : ι, m D x.2 c * N β ((x.1 - 1, c) ::ₘ T.erase x))).sum

/-- Unstable invariants (curve class zero and fewer than three marked points) are zero. -/
def UnstableVanish {ι B R : Type} [AddCommMonoid B] [Field R]
    (N : B → Multiset (ℕ × ι) → R) : Prop :=
  ∀ T : Multiset (ℕ × ι), Multiset.card T < 3 → N 0 T = 0

theorem main : ∀ (ι B R : Type) [Fintype ι] [DecidableEq ι] [AddCommMonoid B]
    [Finset.HasAntidiagonal B] [Field R]
    (g : ι → ι → R) (Dv : Set ι) (pair : ι → B → R) (m : ι → ι → ι → R)
    (N N' : B → Multiset (ℕ × ι) → R),
    (∀ β : B, β ≠ 0 → ∃ D ∈ Dv, pair D β ≠ 0) →
    TRR g N → DivisorEq Dv pair m N → UnstableVanish N →
    TRR g N' → DivisorEq Dv pair m N' → UnstableVanish N' →
    (∀ (β : B) (T : Multiset (ℕ × ι)), 3 ≤ Multiset.card T → (∀ x ∈ T, x.1 = 0) →
      N β T = N' β T) →
    ∀ (β : B) (T : Multiset (ℕ × ι)), N β T = N' β T := by
  sorry

end OMA.S_mo_382674
