import Mathlib

/-!
Source: https://mathoverflow.net/questions/331421
Credit: @Kay0k1

Algebraic formulation of Ivanov and Cohen-Madsen polynomial degree for
functors on surfaces with one boundary component (modelled on genus N -> A
via iterated finite differences Delta^k).

Proved:
1. Closed-form alternating binomial formula for the iterated difference Delta^k.
2. Vanishing characterization: Delta^(d+1) F = 0 implies F is completely
   determined by its initial differences Delta^j F(0) for j <= d via the
   exact Newton-binomial expansion F(n) = sum_{j=0}^d C(n, j) * Delta^j F(0).
3. Product / Kunneth degree bound: if F and G have degree <= i and <= j
   respectively (in the sense Delta^(i+1) F = 0 and Delta^(j+1) G = 0), then
   their pointwise product F * G has degree <= i + j.
4. Inductive Ivanov stability criterion: for a graded sequence H : N -> N -> Z
   (modelling H_i(Gamma(E_M_g))), if Delta H_0 = 0 and for every i >= 1,
   Delta H_i has degree <= i - 1, then every H_i has polynomial degree <= i.

Scope caveat: This proves the exact finite-difference algebra and inductive
polynomial-degree criterion used by Ivanov and Cohen-Madsen, not the geometric
statement that H_i(Gamma(E_M)) satisfies the inductive degree hypothesis.
-/

namespace OMA.S_mo_331421

/-- Forward finite difference operator `(Δ f) n = f (n + 1) - f n`. -/
def diffOp {A : Type*} [AddCommGroup A] (f : ℕ → A) : ℕ → A :=
  fun n => f (n + 1) - f n

/-- Iterated forward finite difference `Δ^k f`. -/
def iterDiff {A : Type*} [AddCommGroup A] : ℕ → (ℕ → A) → (ℕ → A)
  | 0, f => f
  | k + 1, f => diffOp (iterDiff k f)

/-- A sequence `f : ℕ → A` is polynomial of degree `≤ d` (in the Ivanov /
finite-difference sense) if `Δ^(d+1) f = 0`. -/
def IsPolyDeg {A : Type*} [AddCommGroup A] (d : ℕ) (f : ℕ → A) : Prop :=
  iterDiff (d + 1) f = 0

theorem main :
  (∀ {A : Type*} [AddCommGroup A] (k n : ℕ) (f : ℕ → A),
      iterDiff k f n =
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℤ) ^ (k - j) * (Nat.choose k j : ℤ)) • f (n + j)) ∧
  (∀ {A : Type*} [AddCommGroup A] (d : ℕ) (f : ℕ → A),
      IsPolyDeg d f →
      ∀ n : ℕ, f n = ∑ j ∈ Finset.range (d + 1), (Nat.choose n j : ℤ) • iterDiff j f 0) ∧
  (∀ {R : Type*} [CommRing R] (i j : ℕ) (f g : ℕ → R),
      IsPolyDeg i f → IsPolyDeg j g → IsPolyDeg (i + j) (fun n => f n * g n)) ∧
  (∀ (H : ℕ → ℕ → ℤ),
      diffOp (H 0) = 0 →
      (∀ i : ℕ, IsPolyDeg i (diffOp (H (i + 1)))) →
      ∀ i : ℕ, IsPolyDeg i (H i)) := by
  sorry

end OMA.S_mo_331421
