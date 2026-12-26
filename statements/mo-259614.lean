import Mathlib

namespace OMA.S_mo_259614

/-!
# Fermat curve x^d + y^d = z^d: genus formula, Hodge decomposition triples, and mu_d action

Source: https://mathoverflow.net/q/259614 (question body considers the Fermat curve
C_d : x^d + y^d = z^d in P^2 and the pure Hodge structure on H^1(C_d, Q) with complex
multiplication by Q(mu_d)).

Formalized here are the exact algebraic-geometric, Hodge-combinatorial, and group-action identities:
(1) exact genus-degree formula and Euler characteristic for smooth plane curves of degree d >= 1:
    2 * g(d) = (d - 1) * (d - 2) (with g(d) = (d - 1) * (d - 2) / 2), h^{1,0} = h^{0,1} = g(d),
    and chi(C_d) = 2 - 2 * g(d) = 3 * d - d^2 (checking d = 1, 2, 3, 4);
(2) exact Fermat H^1 character-triple count: the set T_d of triples (a, b, c) in {1, ..., d - 1}^3
    with d | (a + b + c) has cardinality exactly (d - 1) * (d - 2) = 2 * g(d);
(3) exact Hodge-type decomposition T_d = T_d^{1,0} sqcup T_d^{0,1} where
    T_d^{1,0} = {(a, b, c) in T_d | a + b + c = d} and
    T_d^{0,1} = {(a, b, c) in T_d | a + b + c = 2 * d}:
    they are disjoint, cover all of T_d, and the involution (a, b, c) |-> (d - a, d - b, d - c)
    is a bijection between T_d^{1,0} and T_d^{0,1}, proving
    |T_d^{1,0}| = |T_d^{0,1}| = (d - 1) * (d - 2) / 2 = g(d);
(4) exact mu_d x mu_d automorphism action on the Fermat equation in C^3: if u^d = 1, v^d = 1,
    and x^d + y^d = z^d, then (u * x)^d + (v * y)^d = z^d!

Not formalized: computation of the Mumford-Tate group (Serre torus quotient) of Jac(C_d).

Credit: @yhay81
-/

def fermatGenus (d : ℕ) : ℕ := (d - 1) * (d - 2) / 2

def fermatTriples (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Ioo 0 d ×ˢ (Finset.Ioo 0 d ×ˢ Finset.Ioo 0 d)).filter
    fun t => d ∣ (t.1 + t.2.1 + t.2.2)

def fermatH10 (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (fermatTriples d).filter fun t => t.1 + t.2.1 + t.2.2 = d

def fermatH01 (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (fermatTriples d).filter fun t => t.1 + t.2.1 + t.2.2 = 2 * d

theorem main : (∀ d : ℕ, 1 ≤ d → 2 * fermatGenus d = (d - 1) * (d - 2) ∧ (2 : ℤ) - 2 * (fermatGenus d : ℤ) = 3 * (d : ℤ) - (d : ℤ) ^ 2) ∧ (fermatGenus 1 = 0 ∧ fermatGenus 2 = 0 ∧ fermatGenus 3 = 1 ∧ fermatGenus 4 = 3) ∧ (∀ d : ℕ, 1 ≤ d → (fermatTriples d).card = (d - 1) * (d - 2) ∧ Disjoint (fermatH10 d) (fermatH01 d) ∧ fermatH10 d ∪ fermatH01 d = fermatTriples d ∧ (fermatH10 d).card = (fermatH01 d).card ∧ (fermatH10 d).card = fermatGenus d) ∧ (∀ (d : ℕ) (u v x y z : ℂ), u ^ d = 1 → v ^ d = 1 → x ^ d + y ^ d = z ^ d → (u * x) ^ d + (v * y) ^ d = z ^ d) := by sorry

end OMA.S_mo_259614
