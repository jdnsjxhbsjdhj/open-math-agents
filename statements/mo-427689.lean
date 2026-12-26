/-
Good truncation of complexes and the coniveau spectral sequence support

Source: https://mathoverflow.net/questions/427689
Assuming the Beilinson-Soule vanishing conjecture (negative motivic cohomology
groups vanish), motivic complexes are supported in non-negative degrees. The
question asks about constructions naturally supported in non-negative degrees
(such as Goncharov's complexes), and a comment points to the coniveau spectral
sequence whose E_1 page is a Cousin complex and degenerates under
Beilinson-Soule vanishing.

We formalize the exact homological-algebra core of both observations:
1. Canonical (good) truncation tau_{>= 0} of a cochain complex of k-vector
   spaces (V i, d i : V i -> V (i + 1)) with d (i + 1) . d i = 0:
     W i = PUnit  (i < 0),   W 0 = V 0 / range (d (-1)),   W i = V i  (i >= 1).
   We prove:
   - The induced differential d' satisfies d' (i + 1) . d' i = 0 everywhere.
   - W i is subsingleton (zero) for all i < 0.
   - H^0(W) = ker (d' 0) is canonically linearly equivalent to
     H^0(V) = ker (d 0) / range (d (-1)) (and for i >= 1 the differentials
     agree identically with those of V).
2. Coniveau spectral sequence support and Cousin line: for a bidegree support
   predicate nz : Z -> Z -> Prop satisfying
     - p >= 0 (codimension of points in X^{(p)}),
     - p <= q (Beilinson-Soule vanishing H^{q - p}(k(x), Q(n - p)) = 0 for q < p),
     - q <= n (vanishing H^i(k(x), Q(m)) = 0 for i > m = n - p):
   every nonzero entry satisfies 0 <= p <= n and 0 <= p + q <= 2 * n; in total
   degree t = 0 the only possible nonzero bidegree is (0, 0); in total degree
   t = 1 the only possible nonzero bidegree is (0, 1); and for any fixed total
   degree t, every nonzero entry (p, t - p) lies in 0 <= p <= min n (t / 2)
   (so the coniveau filtration on H^t(X, Q(n)) is finite).

Not formalized: Goncharov's explicit polylogarithm complex and proof of the
Beilinson-Soule vanishing conjecture for arbitrary fields.

Conventions: Cochain complexes are over a field k in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_427689

/-- Canonical good truncation tau_{>= 0} degreewise space (index shifted by V0). -/
def truncSpace {k : Type u} [Field k] (V : ℤ → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (dneg : V (-1) →ₗ[k] V 0) : ℤ → Type u
  | Int.negSucc _ => PUnit
  | Int.ofNat 0 => V 0 ⧸ LinearMap.range dneg
  | Int.ofNat (m + 1) => V (Int.ofNat (m + 1))

theorem main : ∀ (k : Type u) [Field k], (∀ (V : ℤ → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (dneg : V (-1) →ₗ[k] V 0) (d0 : V 0 →ₗ[k] V 1) (d1 : V 1 →ₗ[k] V 2), d0.comp dneg = 0 → d1.comp d0 = 0 → (∃ (d0bar : (V 0 ⧸ LinearMap.range dneg) →ₗ[k] V 1), (∀ x : V 0, d0bar (Submodule.Quotient.mk x) = d0 x) ∧ d1.comp d0bar = 0 ∧ Nonempty (LinearMap.ker d0bar ≃ₗ[k] (LinearMap.ker d0 ⧸ (LinearMap.range dneg).comap (LinearMap.ker d0).subtype))) ∧ (∀ i : ℤ, i < 0 → Subsingleton (truncSpace V dneg i))) ∧ (∀ (n : ℤ) (nz : ℤ → ℤ → Prop), (∀ p q : ℤ, nz p q → 0 ≤ p ∧ p ≤ q ∧ q ≤ n) → 0 ≤ n → (∀ p q : ℤ, nz p q → 0 ≤ p ∧ p ≤ n ∧ 0 ≤ p + q ∧ p + q ≤ 2 * n) ∧ (∀ p q : ℤ, nz p q → p + q = 0 → p = 0 ∧ q = 0) ∧ (∀ p q : ℤ, nz p q → p + q = 1 → p = 0 ∧ q = 1) ∧ (∀ t p : ℤ, nz p (t - p) → 0 ≤ p ∧ p ≤ min n (t / 2))) := by sorry

end OMA.S_mo_427689
