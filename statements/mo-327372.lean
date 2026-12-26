import Mathlib

namespace OMA.S_mo_327372

/-!
# Lefschetz fibrations over Sigma_{h,1}: Euler formula, commutators, and abelianization obstruction

Source: https://mathoverflow.net/q/327372 (question body recalls the correspondence between
Lefschetz fibrations over D^2 and positive Dehn-twist factorizations of a mapping class phi, and
asks which phi arise as boundary monodromy of a Lefschetz fibration over Sigma_{h,1}).

Formalized here are the exact topological and group-theoretic identities:
(1) exact Euler characteristic of a Lefschetz fibration X -> Sigma_{h,1} with regular fiber
    Sigma_{g,r} and l Morse critical points:
    chi(X) = (1 - 2*h) * (2 - 2*g - r) + l, reducing to 2 - 2*g - r + l at h = 0 (over D^2!);
(2) exact abelianization obstruction independent of base genus h: for any group G, any
    abelian group A, and any homomorphism alpha : G ->* Multiplicative A (modeling
    G -> H_1(G)), every commutator [x, y] = x * y * x^{-1} * y^{-1} lies in ker(alpha), so if
    phi = (prod_{j=1}^h [a_j, b_j]) * (prod_{i=1}^l t_i), then alpha(phi) = prod_{i=1}^l alpha(t_i)
    (completely independent of h!);
(3) exact positivity obstruction when every right-handed Dehn twist maps to 1 in Z: if
    alpha(t_i) = 1 for all i and phi = (prod [a_j, b_j]) * (prod t_i) over Sigma_{h,1}, then
    alpha(phi) = l >= 0 (so no mapping class with alpha(phi) < 0 admits a Lefschetz fibration
    over Sigma_{h,1} for ANY h : N!).

Not formalized: classification of mapping classes admitting Lefschetz fibrations over Sigma_{h,1}
(open question asked in the post).

Credit: @yhay81
-/

universe u v

def fibChi (h g r l : ℤ) : ℤ := (1 - 2 * h) * (2 - 2 * g - r) + l

def commProd {G : Type u} [Group G] : List (G × G) → G
  | [] => 1
  | (a, b) :: rest => (a * b * a⁻¹ * b⁻¹) * commProd rest

theorem main : (∀ (h g r l : ℤ), fibChi 0 g r l = 2 - 2 * g - r + l ∧ fibChi (h + 1) g r l = fibChi h g r l - 2 * (2 - 2 * g - r)) ∧ (∀ (G : Type u) (A : Type v) [Group G] [CommGroup A] (α : G →* A) (cs : List (G × G)) (ts : List G), α (commProd cs) = 1 ∧ α (commProd cs * ts.prod) = (ts.map α).prod) ∧ (∀ (G : Type u) [Group G] (α : G →* Multiplicative ℤ) (cs : List (G × G)) (ts : List G), (∀ t ∈ ts, α t = Multiplicative.ofAdd 1) → Multiplicative.toAdd (α (commProd cs * ts.prod)) = (ts.length : ℤ) ∧ 0 ≤ Multiplicative.toAdd (α (commProd cs * ts.prod))) := by sorry

end OMA.S_mo_327372
