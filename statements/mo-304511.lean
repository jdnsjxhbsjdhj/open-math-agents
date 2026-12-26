import Mathlib

/-
MathOverflow 304511: Atiyah and Segal say that twisted K-theory K_P(X) is computed by a spectral
sequence with E_2 = H^p(X; K^q(pt)), the coefficients twisted by xi_P in H^1(X; Z/2).  Why does
this work although K_P is not a cohomology theory, and why does only xi_P enter E_2?

(1) The algebraic reason for the shape of E_2.  Local trivialisations of a twisting are glued by
    multiplication by units s l of the untwisted K-ring, s = 1 or -1 (the class xi_P) and l the
    class of a line bundle, so that l - 1 lies in the augmentation ideal I.  On each quotient
    I^k / I^(k+1) of the filtration such a unit acts as multiplication by s.  So the coefficient
    system on E_2 remembers xi_P only, and the class in H^3 enters through higher differentials.
The rest computes complete examples by gluing, with K^0(S^2) = Z[e]/e^2 (dual numbers), K^1(S^2)=0
and L = 1 + e the class of the Hopf bundle.
(2) L^n = 1 + n e.
(3) X = S^3 with twist n in H^3.  The Mayer-Vietoris sequence of the two hemispheres gives K^0_P
    and K^1_P as kernel and cokernel of (a, b) -> a - L^n b.  They are isomorphic to the kernel
    and cokernel of multiplication by n on Z, that is, of d_3 : H^0 -> H^3.  For n nonzero
    K^0_P = 0 and K^1_P = Z/n.
(4) X = S^1 x S^2, twist n in H^3 and sign s in H^1.  The sequence of the circle direction gives
    K^0_P and K^1_P as kernel and cokernel of 1 - s L^n on Z[e]/e^2.
    For s = 1 and n nonzero K^0_P = Z and K^1_P = Z x Z/n, again E_2 with d_3 = n.
    For s = -1 the twisted groups H^p(X; Z_xi) are Z/2 for p = 1, 3 and 0 otherwise, K^0_P = 0,
    and K^1_P is Z/2 x Z/2 for n even and Z/4 for n odd: the twist decides the extension.

Caveats: the spectral sequence for general X is not constructed.  Twisted K-theory is not defined
here; its description by gluing in (3) and (4), the value of K(S^2) and the assertion that xi acts
by the sign -1 are standard inputs quoted in this comment.
-/

namespace OMA.S_mo_304511

/-- K^0 of the 2-sphere, Z[e]/e^2. -/
abbrev K : Type := DualNumber ℤ

/-- The class L = 1 + e of the Hopf line bundle, with inverse 1 - e. -/
def L : Kˣ where
  val := 1 + DualNumber.eps
  inv := 1 - DualNumber.eps
  val_inv := by ring_nf; simp [pow_two]
  inv_val := by ring_nf; simp [pow_two]

/-- Gluing map for S^3 with twist n: (a, b) to a - L^n b. -/
def glue3 (n : ℤ) : ℤ × ℤ →+ K where
  toFun := fun p => (p.1 : K) - ((L ^ n : Kˣ) : K) * (p.2 : K)
  map_zero' := by simp
  map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

/-- Gluing map for S^1 x S^2 with sign s and twist n: x to x - s L^n x. -/
def glue12 (s : ℤˣ) (n : ℤ) : K →+ K where
  toFun := fun x => x - ((s : ℤ) : K) * ((L ^ n : Kˣ) : K) * x
  map_zero' := by simp
  map_add' := fun x y => by ring

/-- Multiplication by n on Z, the differential d_3 from H^0 to H^3. -/
def d3 (n : ℤ) : ℤ →+ ℤ := AddMonoidHom.mulLeft n

/-- The difference 1 - s on Z, computing cohomology of the circle with coefficients Z_s. -/
def circ (s : ℤˣ) : ℤ →+ ℤ := AddMonoidHom.mulLeft (1 - (s : ℤ))

theorem main : (∀ (A : Type) [CommRing A] (I : Ideal A) (l s : A) (k : ℕ), l - 1 ∈ I →
      ∀ x ∈ I ^ k, s * l * x - s * x ∈ I ^ (k + 1)) ∧
    (∀ n : ℤ, ((L ^ n : Kˣ) : K) = 1 + (n : K) * DualNumber.eps) ∧
    (∀ n : ℤ, Nonempty ((glue3 n).ker ≃+ (d3 n).ker) ∧
      Nonempty (K ⧸ (glue3 n).range ≃+ ℤ ⧸ (d3 n).range) ∧
      (n ≠ 0 → (glue3 n).ker = ⊥) ∧ Nonempty (K ⧸ (glue3 n).range ≃+ ZMod n.natAbs)) ∧
    (∀ n : ℤ, n ≠ 0 → Nonempty ((glue12 1 n).ker ≃+ ℤ) ∧
      Nonempty (K ⧸ (glue12 1 n).range ≃+ ℤ × ZMod n.natAbs)) ∧
    ((circ (-1)).ker = ⊥ ∧ Nonempty (ℤ ⧸ (circ (-1)).range ≃+ ZMod 2)) ∧
    (∀ n : ℤ, (glue12 (-1) n).ker = ⊥ ∧
      (Even n → Nonempty (K ⧸ (glue12 (-1) n).range ≃+ ZMod 2 × ZMod 2)) ∧
      (Odd n → Nonempty (K ⧸ (glue12 (-1) n).range ≃+ ZMod 4))) := by
  sorry

end OMA.S_mo_304511
