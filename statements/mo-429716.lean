import Mathlib

/-!
# Semistability of sheaves by Hilbert polynomials, and its relation with slope stability of vector bundles

Source: https://mathoverflow.net/questions/429716

The post asks what the moduli space of semistable sheaves is, and whether its study is very different from the study of
moduli of vector bundles on curves. The moduli space parametrizes sheaves that are semistable in the sense of Gieseker: the
reduced Hilbert polynomial of a subsheaf is at most the one of the sheaf, for large values of the variable. For vector bundles
on curves one uses the slope, degree divided by rank. This file compares the two notions.

Setting. A torsion free sheaf enters through its rank r, its degree d with respect to the polarization, and its Euler
characteristic χ. By Riemann-Roch, its Hilbert polynomial is `hilbCurve` on a curve of genus g with a polarization of degree k,
and `hilbSurface` on a surface, where h is the self-intersection of the polarization and c depends only on the surface and the
polarization. `S` is the set of invariants of the saturated subsheaves of smaller rank of a sheaf with invariants E.

`main` states:
1. On a curve, Gieseker (semi)stability is the same as slope (semi)stability.
2. On a surface, slope stable implies Gieseker stable, which implies Gieseker semistable, which implies slope semistable.
3. None of these three implications can be reversed for numerical reasons alone.
4. If r and d are coprime the four notions agree on a surface. If r, d, χ have no common factor, Gieseker semistable
   and Gieseker stable agree.
5. (Maximal destabilizing subsheaf, the first step of the Harder-Narasimhan filtration, on a curve.) Let Λ be the lattice of
   subsheaves of a sheaf, with rank and degree additive for sums and intersections, a proper inclusion of the same rank raising
   the degree, and bounded degrees. Then there is a unique largest nonzero element M among those of maximal slope. The
   sheaf itself is semistable if and only if it is equal to M.
-/

namespace OMA.S_mo_429716

/-- Rank, degree and Euler characteristic. -/
structure Inv where
  r : ℕ
  d : ℤ
  χ : ℤ

/-- Hilbert polynomial on a curve of genus `g`, with a polarization of degree `k`. -/
def hilbCurve (k g : ℕ) (F : Inv) (m : ℕ) : ℚ := F.r * (k * m + 1 - g) + F.d

/-- Hilbert polynomial on a surface. -/
def hilbSurface (h c : ℚ) (F : Inv) (m : ℕ) : ℚ := F.r * h * m ^ 2 / 2 + (F.d + F.r * c) * m + F.χ

/-- Slope semistable. -/
def SlopeSS (S : Set Inv) (E : Inv) : Prop := ∀ F ∈ S, (F.d : ℚ) / F.r ≤ E.d / E.r

/-- Slope stable. -/
def SlopeS (S : Set Inv) (E : Inv) : Prop := ∀ F ∈ S, (F.d : ℚ) / F.r < E.d / E.r

/-- Gieseker semistable, for the Hilbert polynomials `P`. -/
def GiesekerSS (P : Inv → ℕ → ℚ) (S : Set Inv) (E : Inv) : Prop :=
  ∀ F ∈ S, ∃ N : ℕ, ∀ m ≥ N, P F m / F.r ≤ P E m / E.r

/-- Gieseker stable, for the Hilbert polynomials `P`. -/
def GiesekerS (P : Inv → ℕ → ℚ) (S : Set Inv) (E : Inv) : Prop :=
  ∀ F ∈ S, ∃ N : ℕ, ∀ m ≥ N, P F m / F.r < P E m / E.r

/-- The members of `S` have positive rank, smaller than the rank of `E`. -/
def Smaller (S : Set Inv) (E : Inv) : Prop := ∀ F ∈ S, 0 < F.r ∧ F.r < E.r

theorem main :
    -- 1. curves
    (∀ (k g : ℕ) (S : Set Inv) (E : Inv), Smaller S E →
      (GiesekerSS (hilbCurve k g) S E ↔ SlopeSS S E) ∧ (GiesekerS (hilbCurve k g) S E ↔ SlopeS S E)) ∧
    -- 2. surfaces
    (∀ (h c : ℚ) (S : Set Inv) (E : Inv), Smaller S E →
      (SlopeS S E → GiesekerS (hilbSurface h c) S E) ∧
      (GiesekerS (hilbSurface h c) S E → GiesekerSS (hilbSurface h c) S E) ∧
      (GiesekerSS (hilbSurface h c) S E → SlopeSS S E)) ∧
    -- 3. the implications are strict
    (∀ h c : ℚ, (∃ S E, Smaller S E ∧ GiesekerS (hilbSurface h c) S E ∧ ¬ SlopeS S E) ∧
      (∃ S E, Smaller S E ∧ GiesekerSS (hilbSurface h c) S E ∧ ¬ GiesekerS (hilbSurface h c) S E) ∧
      (∃ S E, Smaller S E ∧ SlopeSS S E ∧ ¬ GiesekerSS (hilbSurface h c) S E)) ∧
    -- 4. coprime invariants
    (∀ (h c : ℚ) (S : Set Inv) (E : Inv), Smaller S E →
      (Int.gcd E.r E.d = 1 → SlopeSS S E → SlopeS S E) ∧
      (Int.gcd (Int.gcd E.r E.d) E.χ = 1 → GiesekerSS (hilbSurface h c) S E → GiesekerS (hilbSurface h c) S E)) ∧
    -- 5. the maximal destabilizing subsheaf
    (∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] (r : L → ℕ) (d : L → ℤ),
      (∀ a, r a = 0 ↔ a = ⊥) → d ⊥ = 0 → (∀ a b, r (a ⊔ b) + r (a ⊓ b) = r a + r b) →
      (∀ a b, d (a ⊔ b) + d (a ⊓ b) = d a + d b) → (∀ a b, a < b → r a < r b ∨ (r a = r b ∧ d a < d b)) →
      (∃ N, ∀ a, d a ≤ N) →
      ∃! M : L, M ≠ ⊥ ∧
        (∀ a, a ≠ ⊥ → (d a : ℚ) / r a ≤ d M / r M ∧ ((d a : ℚ) / r a = d M / r M → a ≤ M)) ∧
        (M = ⊤ ↔ ∀ a, a ≠ ⊥ → (d a : ℚ) / r a ≤ d ⊤ / r ⊤)) := by
  sorry

end OMA.S_mo_429716
