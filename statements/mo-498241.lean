/-
Kunneth spectral sequence abutment filtration and Koszul Tor computation

Source: https://mathoverflow.net/questions/498241
For the Kunneth spectral sequence in higher algebraic K-theory
  E^2_{s,t} = Tor^{pi_*(K(S))}_{s,t}(pi_* G(X), pi_* G(Y)) => pi_{s+t} G(X x_S Y),
the question asks about the filtration on the abutment pi_n G(X x_S Y).

We formalize the exact homological-algebra filtration, collapse, and Koszul
Tor computation underlying a first-quadrant Kunneth spectral sequence:
1. Finite ascending filtration rank telescoping: given a field k, a
   finite-dimensional k-vector space A (modeling pi_n G(X x_S Y)), and an
   ascending filtration F : Fin (n + 1) -> Submodule k A with F (Fin.last n) = top,
   define the associated graded pieces
     gr_0 = F 0,   gr_{i+1} = F (i + 1) / F i.
   Then:
     finrank_k A = finrank_k (F 0) + sum_{i : Fin n} finrank_k gr_{i+1}.
   Moreover, if every higher graded piece gr_{i+1} (i : Fin n) is trivial
   (e.g. flat collapse Tor_s = 0 for all s >= 1), then F 0 = top (hence
   A ~=ₗ[k] F 0 = E^infinity_{0, n}).
2. First-quadrant bidegree support: if E^2_{s,t} != 0 implies 0 <= s and 0 <= t,
   then for every total degree n = s + t, we have 0 <= s <= n and 0 <= t <= n
   (and for n < 0 no term is nonzero), so the filtration on abutment degree n
   has finite length at most n + 1.
3. Exact Koszul Tor computation for k = k[t] / (t) over R = k[t]: tensoring
   the free resolution 0 -> R --(· t)--> R -> k -> 0 with k yields the complex
     0 -> k --(0)--> k -> 0
   whose homologies are Tor_0 = k (finrank 1), Tor_1 = k (finrank 1), and
   Tor_s = 0 for all s >= 2.

Not formalized: identification of Joshua's Kunneth abutment filtration with
the dimension-of-support filtration on G_*(X x_S Y) for linear schemes.

Conventions: Fields k and vector spaces A live in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_498241

theorem main : (∀ (k : Type u) [Field k] (A : Type u) [AddCommGroup A] [Module k A] [FiniteDimensional k A] (n : ℕ) (F : Fin (n + 1) → Submodule k A), Monotone F → F (Fin.last n) = ⊤ → Module.finrank k A = Module.finrank k (F 0) + (∑ i : Fin n, Module.finrank k (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)) ∧ ((∀ i : Fin n, Subsingleton (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)) → F 0 = ⊤)) ∧ (∀ (nz : ℤ → ℤ → Prop), (∀ s t : ℤ, nz s t → 0 ≤ s ∧ 0 ≤ t) → ∀ n s : ℤ, nz s (n - s) → 0 ≤ n ∧ 0 ≤ s ∧ s ≤ n) ∧ (∀ (k : Type u) [Field k], let d1 : k →ₗ[k] k := 0; let d2 : (PUnit.{u + 1} : Type u) →ₗ[k] k := 0; Module.finrank k (k ⧸ LinearMap.range d1) = 1 ∧ Module.finrank k (LinearMap.ker d1 ⧸ (LinearMap.range d2).comap (LinearMap.ker d1).subtype) = 1 ∧ Subsingleton (LinearMap.ker d2)) := by sorry

end OMA.S_mo_498241
