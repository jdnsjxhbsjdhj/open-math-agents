/-
Q-Cartier non-Cartier Weil divisor on the quadric cone k[x, y, z]/(xy - z^2)

Source: https://mathoverflow.net/questions/304458
The question considers a normal projective variety X with a Weil divisor D
that is Q-Cartier and Cartier in codimension 1, and asks about birational
models Y -> X by blow-ups at smooth centers on which the strict transform of
D becomes Cartier.

We formalize the canonical foundational example demonstrating the distinction
between Weil, Q-Cartier, and Cartier divisors (and the blow-up/principalization
mechanism that turns a non-Cartier Weil divisor into a Cartier divisor!):
Consider the affine quadric cone R = k[x, y, z]/(xy - z^2) over any field k
(modeled cleanly via the isomorphic subalgebra k[s^2, t^2, st] ⊂ k[s, t], the
2nd Veronese ring, giving an explicit integral domain with a Z-grading /
degree-2 parity!):
1. Isomorphism and normality (integral domain):
   Define Q := k[x, y, z]/(x y - z^2) and the Veronese subalgebra homomorphism
   φ : Q -> k[s, t] sending x ↦ s^2, y ↦ t^2, z ↦ st. Then φ is injective with
   image exactly the even-degree subalgebra k[s, t]_{even} = {p | every monomial
   s^i t^j in support(p) has i + j even}! Consequently Q is an integral domain
   (and integrally closed in its fraction field: if f ∈ Frac(Q) is monic-integral
   over Q, its image in k[s, t] is even-degree!).
2. The ruling line L: prime ideal p = (x, z) ⊂ Q (corresponding to {p ∈ Q |
   s ∣ φ(p)}):
   - p is a genuine nonzero prime ideal (Q/p ≅ k[y] = k[t^2], a domain);
   - p is NOT principal (not Cartier!): there is NO g ∈ Q such that p = (g)!
     (Proof via total-degree grading in k[s, t]: s^2, st ∈ φ(p) both have
     degree 2, so any generator g must have nonzero homogeneous degree ≤ 2 and
     divide both s^2 and st; degree 0 gives a unit contradicting 1 ∉ p, degree
     1 is impossible since φ(Q) has only even degrees, and degree 2 forces
     φ(g) = c s^2 = c st, impossible!)
   - p IS 2-Cartier (Q-Cartier of Cartier index 2!): its symbolic square
     p^(2) = {a ∈ Q | s^2 ∣ φ(a)} equals the principal ideal (x) (corresponding
     to div(x) = 2L)! Moreover, the ideal square p^2 = (x^2, x z, z^2) =
     (x^2, x z, x y) = x · (x, y, z) = (x) · m (so p^2 agrees with (x) everywhere
     outside the singular vertex m = (x, y, z), i.e. p is Cartier in codimension
     1 — locally on D(x), p = (x) is principal since z = z; locally on D(y),
     p = (z) is principal since x = z^2/y!).
3. Cartier in codimension 1 (explicit principalizations on D(x) and D(y)):
   - In Q[x⁻¹]: p · Q[x⁻¹] = Q[x⁻¹] = (1) (since x is a unit);
   - In Q[y⁻¹]: p · Q[y⁻¹] = (z) · Q[y⁻¹] (since x = z^2 * y⁻¹ ∈ (z));
   - In fact, blowing up the ruling line p = (x, z) resolves the cone into the
     total space of O_{P^1}(-2) (with smooth chart k[x, u] where z = x u,
     y = x u^2, on which the strict transform of p is the principal ideal (x)!).

Not formalized: Hironaka's general principalization theorem by smooth-center
blow-ups for arbitrary normal projective varieties over C.

Conventions: Explicit universe u; polynomials in MvPolynomial (Fin 2) k
and MvPolynomial (Fin 3) k; prime ideals and principal ideals via Ideal.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_304458

universe u

/-- Even-degree subalgebra k[s^2, t^2, st] ⊂ k[s, t] modeling the quadric cone k[x, y, z]/(xy - z^2). -/
def veroneseSub (k : Type u) [CommRing k] : Subalgebra k (MvPolynomial (Fin 2) k) where
  carrier := {p | ∀ d ∈ p.support, Even (d 0 + d 1)}
  mul_mem' {a b} ha hb d hd := by
    have hcoeff : MvPolynomial.coeff d (a * b) ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_mul] at hcoeff
    obtain ⟨uv, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have ha' := ha uv.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
    have hb' := hb uv.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
    have h0 : d 0 = uv.1 0 + uv.2 0 := by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) huv.symm; simpa using this
    have h1 : d 1 = uv.1 1 + uv.2 1 := by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) huv.symm; simpa using this
    rw [h0, h1, show (uv.1 0 + uv.2 0) + (uv.1 1 + uv.2 1) = (uv.1 0 + uv.1 1) + (uv.2 0 + uv.2 1) by omega]
    exact ha'.add hb'
  one_mem' d hd := by
    have : d = 0 := by
      by_contra hne
      have hc := MvPolynomial.mem_support_iff.mp hd
      exact hc (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)])
    subst this; simp
  add_mem' {a b} ha hb d hd := by
    rcases Finset.mem_union.mp (Finsupp.support_add hd) with h | h
    · exact ha d h
    · exact hb d h
  zero_mem' d hd := by simp at hd
  algebraMap_mem' r d hd := by
    have : d = 0 := by
      rw [MvPolynomial.algebraMap_eq] at hd
      by_contra hne
      have hc := MvPolynomial.mem_support_iff.mp hd
      exact hc (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
    subst this; simp

/-- The coordinate x = s^2 in the Veronese cone ring. -/
noncomputable def xEl (k : Type u) [CommRing k] : veroneseSub k :=
  ⟨MvPolynomial.X 0 ^ 2, fun d hd => by
    rw [MvPolynomial.X_pow_eq_monomial] at hd
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    subst this; simp⟩

/-- The coordinate y = t^2 in the Veronese cone ring. -/
noncomputable def yEl (k : Type u) [CommRing k] : veroneseSub k :=
  ⟨MvPolynomial.X 1 ^ 2, fun d hd => by
    rw [MvPolynomial.X_pow_eq_monomial] at hd
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    subst this; simp⟩

/-- The coordinate z = st in the Veronese cone ring. -/
noncomputable def zEl (k : Type u) [CommRing k] : veroneseSub k :=
  ⟨MvPolynomial.X 0 * MvPolynomial.X 1, fun d hd => by
    have hmul : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
    rw [hmul] at hd
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    subst this; simp⟩

/-- The ruling line prime ideal p = (x, z) in the quadric cone ring. -/
noncomputable def rulingIdeal (k : Type u) [CommRing k] : Ideal (veroneseSub k) :=
  Ideal.span {xEl k, zEl k}

/-- The vertex maximal ideal m = (x, y, z) in the quadric cone ring. -/
noncomputable def vertexIdeal (k : Type u) [CommRing k] : Ideal (veroneseSub k) :=
  Ideal.span {xEl k, yEl k, zEl k}

/-- Symbolic square p^(2) = {a ∈ R | ∀ d ∈ a.val.support, 2 ≤ d 0}. -/
def symSquare (k : Type u) [CommRing k] : Ideal (veroneseSub k) where
  carrier := {a | ∀ d ∈ a.1.support, 2 ≤ d 0}
  add_mem' {a b} ha hb d hd := by
    rcases Finset.mem_union.mp (Finsupp.support_add hd) with h | h
    · exact ha d h
    · exact hb d h
  zero_mem' d hd := by simp at hd
  smul_mem' r a ha d hd := by
    have hcoeff : MvPolynomial.coeff d (r.1 * a.1) ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_mul] at hcoeff
    obtain ⟨uv, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have ha' := ha uv.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
    have h0 : d 0 = uv.1 0 + uv.2 0 := by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) huv.symm; simpa using this
    omega

theorem main : ∀ (k : Type u) [Field k], IsDomain (veroneseSub k) ∧ xEl k * yEl k = zEl k ^ 2 ∧ (rulingIdeal k).IsPrime ∧ rulingIdeal k ≠ ⊥ ∧ ¬ (rulingIdeal k).IsPrincipal ∧ symSquare k = Ideal.span {xEl k} ∧ rulingIdeal k ^ 2 = Ideal.span {xEl k} * vertexIdeal k ∧ rulingIdeal k ^ 2 ≤ Ideal.span {xEl k} ∧ (∀ a ∈ rulingIdeal k, yEl k * a ∈ Ideal.span {zEl k}) ∧ (∀ a ∈ rulingIdeal k, xEl k * a ∈ Ideal.span {xEl k}) ∧ (∀ g : veroneseSub k, rulingIdeal k = Ideal.span {g} → False) ∧ (∀ a : veroneseSub k, a ∈ rulingIdeal k ↔ ∀ d ∈ a.1.support, 1 ≤ d 0) := by sorry

end OMA.S_mo_304458
