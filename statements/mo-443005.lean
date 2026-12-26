import Mathlib

/-!
# The stabilizer of an isotropic vector is unimodular, the stabilizer of the line is not

Source: https://mathoverflow.net/questions/443005

In the passage of Weil (Sur la formule de Siegel dans la theorie des groupes classiques, p. 16) the integral is
unfolded over G_A / g(w)_A, where g(w) is the stabilizer of a rational point w. The post asks why a
relatively invariant measure exists there: by the criterion of Bourbaki it exists when the modulus of g(w)_A
extends to a character of G_A, and G_A is unimodular. For the stabilizer H of a point w (not of a line) the
modulus is trivial, so the criterion holds with the trivial character and the measure is even invariant.

This file checks this in the basic case of an isotropic vector of a quadratic space. The space is
V = R e + W + R f with the symmetric bilinear form B, where e and f are isotropic with B(e, f) = 1 and W carries
the nondegenerate symmetric form given by the matrix S. The maps `nmap S u` (u in W) and `mmap g` (g in the
orthogonal group of S) generate the stabilizer of e, which is the semidirect product N M, with N isomorphic to
W. The modulus of H at m is the absolute value of the determinant of the action of m on N (quoted).

`main` states, for every k, every symmetric S with nonzero determinant and every real t nonzero:
1. `nmap S u` preserves B and fixes e, and u to `nmap S u` is a homomorphism from W to the group.
2. For g with g^T S g = S, `mmap g` preserves B and fixes e, and `mmap g` conjugates `nmap S u` into
   `nmap S (g u)`: M acts on N through its standard action on W.
3. Every such g has determinant 1 or -1. So the action of M on N has determinant of absolute value 1, at every
   place, and H = N M is unimodular.
4. The map `amap t` preserves B and multiplies e by t (it stabilizes the line R e, not e), and conjugates
   `nmap S u` into `nmap S (t u)`; its determinant on N is t^k. So the stabilizer of the line R e, a parabolic
   subgroup, is not unimodular when k is positive: for such stabilizers the criterion is a real condition.
-/

namespace OMA.S_mo_443005

open Matrix

variable {k : ℕ}

/-- The form on W. -/
def β (S : Matrix (Fin k) (Fin k) ℝ) (u w : Fin k → ℝ) : ℝ := u ⬝ᵥ (S *ᵥ w)

/-- The form on V = R e + W + R f, a point being (x, w, y) for x e + w + y f. -/
def B (S : Matrix (Fin k) (Fin k) ℝ) (v v' : ℝ × (Fin k → ℝ) × ℝ) : ℝ :=
  v.1 * v'.2.2 + v.2.2 * v'.1 + β S v.2.1 v'.2.1

/-- The vector e. -/
def e : ℝ × (Fin k → ℝ) × ℝ := (1, 0, 0)

/-- The unipotent element n(u) of the stabilizer of e. -/
noncomputable def nmap (S : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) (v : ℝ × (Fin k → ℝ) × ℝ) :
    ℝ × (Fin k → ℝ) × ℝ :=
  (v.1 - β S u v.2.1 - β S u u / 2 * v.2.2, v.2.1 + v.2.2 • u, v.2.2)

/-- The element m(g) of the stabilizer of e, for g orthogonal for S. -/
def mmap (g : Matrix (Fin k) (Fin k) ℝ) (v : ℝ × (Fin k → ℝ) × ℝ) : ℝ × (Fin k → ℝ) × ℝ :=
  (v.1, g *ᵥ v.2.1, v.2.2)

/-- The element a(t), which stabilizes the line through e. -/
noncomputable def amap (t : ℝ) (v : ℝ × (Fin k → ℝ) × ℝ) : ℝ × (Fin k → ℝ) × ℝ :=
  (t * v.1, v.2.1, t⁻¹ * v.2.2)

theorem main : ∀ (k : ℕ) (S : Matrix (Fin k) (Fin k) ℝ), Sᵀ = S → S.det ≠ 0 →
    (∀ (u : Fin k → ℝ) (v v' : ℝ × (Fin k → ℝ) × ℝ), B S (nmap S u v) (nmap S u v') = B S v v') ∧
    (∀ u : Fin k → ℝ, nmap S u e = e) ∧
    (∀ (u u' : Fin k → ℝ) (v : ℝ × (Fin k → ℝ) × ℝ), nmap S u (nmap S u' v) = nmap S (u + u') v) ∧
    (∀ g : Matrix (Fin k) (Fin k) ℝ, gᵀ * S * g = S →
      (∀ v v' : ℝ × (Fin k → ℝ) × ℝ, B S (mmap g v) (mmap g v') = B S v v') ∧
      mmap g e = e ∧
      (∀ (u : Fin k → ℝ) (v : ℝ × (Fin k → ℝ) × ℝ),
        mmap g (nmap S u v) = nmap S (g *ᵥ u) (mmap g v)) ∧
      (g.det = 1 ∨ g.det = -1)) ∧
    (∀ t : ℝ, t ≠ 0 →
      (∀ v v' : ℝ × (Fin k → ℝ) × ℝ, B S (amap t v) (amap t v') = B S v v') ∧
      amap (k := k) t e = t • e ∧
      (∀ (u : Fin k → ℝ) (v : ℝ × (Fin k → ℝ) × ℝ),
        amap t (nmap S u v) = nmap S (t • u) (amap t v)) ∧
      (t • (1 : Matrix (Fin k) (Fin k) ℝ)).det = t ^ k) := by
  sorry

end OMA.S_mo_443005
