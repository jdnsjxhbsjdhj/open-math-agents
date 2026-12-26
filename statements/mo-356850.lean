import Mathlib

/-!
# Restriction of semistable sheaves to hyperplane sections of a double cover

Source: https://mathoverflow.net/questions/356850

X is the double cover w^2 = F(x_0, ..., x_n) of projective n-space, F homogeneous of degree 2b, with the
line bundle O_X(1) pulled back from projective space; n = 3 and b = 2 is the quartic double solid. The
theorem of Maruyama concerns bundles of rank smaller than dim X. The main theorem shows that on every such
double cover this bound cannot be relaxed: the kernel bundle K of the evaluation map from O_X^(n+1) to
O_X(1), that is, the pullback of Omega(1), has rank n = dim X and is stable, but its restriction to every
member H of the linear system pulled back from projective space is not semistable.

Conventions. Sections of O(m) on X or on H are the functions on the punctured affine cone given by polynomials in
x_0, ..., x_n (weight 1) and w (weight b) which are weighted homogeneous of degree m. A section of
the s-th exterior power of K twisted by O(m) is an alternating family of sections of O(m) killed by
contraction with (x_0, ..., x_n). A subsheaf of rank s of determinant O(-m) gives a nonzero section
of this kind, so stability is stated in the form of the criterion of Hoppe: when the line bundles are the O(m), as
for a smooth double cover of dimension at least 3, the strict inequality for all sections implies stability, and
the weak one is equivalent to semistability. On H the violation comes from a section of K itself (r = 0), that is
from a subsheaf O of slope 0, which is destabilizing without any assumption on line bundles. The degrees are 2 for O(1) and -2 for K, on X and
on H.
-/

namespace OMA.S_mo_356850

open MvPolynomial

/-- Coordinates x_0, ..., x_n and w of a point of the ambient weighted affine space. -/
abbrev Pt (n : ℕ) : Type := (Fin (n + 1) → ℂ) × ℂ

/-- The punctured affine cone over the double cover w^2 = F. -/
def cover {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ) : Set (Pt n) :=
  {p | p ≠ 0 ∧ p.2 ^ 2 = eval p.1 F}

/-- The punctured affine cone over the preimage of the hyperplane with coefficients a. -/
def hyperplane {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ) (a : Fin (n + 1) → ℂ) : Set (Pt n) :=
  {p | p ∈ cover F ∧ ∑ i, a i * p.1 i = 0}

/-- Sections of O(m): the variable none is w, of weight b, and the variable some i is x_i. -/
def IsSection {n : ℕ} (b : ℕ) (Z : Set (Pt n)) (m : ℤ) (s : Pt n → ℂ) : Prop :=
  ∃ G : MvPolynomial (Option (Fin (n + 1))) ℂ,
    (∀ d ∈ G.support, (b : ℤ) * d none + ∑ i, (d (some i) : ℤ) = m) ∧
    ∀ p ∈ Z, s p = eval (fun o => o.elim p.2 p.1) G

/-- Sections over Z of the exterior power of order r + 1 of K, twisted by O(m). -/
structure IsWedgeSection {n : ℕ} (b : ℕ) (Z : Set (Pt n)) (r : ℕ) (m : ℤ)
    (c : (Fin (r + 1) → Fin (n + 1)) → Pt n → ℂ) : Prop where
  isSection : ∀ I, IsSection b Z m (c I)
  alternating : ∀ I (e : Equiv.Perm (Fin (r + 1))), ∀ p ∈ Z,
    c (I ∘ e) p = ((Equiv.Perm.sign e : ℤ) : ℂ) * c I p
  contraction : ∀ J : Fin r → Fin (n + 1), ∀ p ∈ Z, ∑ j, p.1 j * c (Fin.cons j J) p = 0

/-- The section is not identically zero on Z. -/
def NonzeroOn {n r : ℕ} (Z : Set (Pt n)) (c : (Fin (r + 1) → Fin (n + 1)) → Pt n → ℂ) : Prop :=
  ∃ I, ∃ p ∈ Z, c I p ≠ 0

/-- Stability of K on Z: subsheaves of rank r + 1 < n have slope smaller than -2/n. -/
def KStable (n b : ℕ) (Z : Set (Pt n)) : Prop :=
  ∀ (r : ℕ) (m : ℤ) (c : (Fin (r + 1) → Fin (n + 1)) → Pt n → ℂ), r + 1 < n →
    IsWedgeSection b Z r m c → NonzeroOn Z c → (-(2 * m) : ℚ) / (r + 1) < -2 / n

/-- Semistability of K on Z. -/
def KSemistable (n b : ℕ) (Z : Set (Pt n)) : Prop :=
  ∀ (r : ℕ) (m : ℤ) (c : (Fin (r + 1) → Fin (n + 1)) → Pt n → ℂ), r + 1 < n →
    IsWedgeSection b Z r m c → NonzeroOn Z c → (-(2 * m) : ℚ) / (r + 1) ≤ -2 / n

theorem main :
    ∀ (n b : ℕ), 2 ≤ n → 1 ≤ b → ∀ F : MvPolynomial (Fin (n + 1)) ℂ, F.IsHomogeneous (2 * b) →
      KStable n b (cover F) ∧
      ∀ a : Fin (n + 1) → ℂ, a ≠ 0 →
        (hyperplane F a).Nonempty ∧ ¬ KSemistable n b (hyperplane F a) := by
  sorry

end OMA.S_mo_356850
