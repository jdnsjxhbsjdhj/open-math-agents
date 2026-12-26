import FormalConjectures.Wikipedia.JacobianConjecture
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.MvPolynomial.Basic

/-
# A pointwise determinant test for the plane Jacobian conjecture

For a pair P,Q with Jacobian one, let D be the Hamiltonian derivation of P.
The n-th derivative vector has entries D^n x and D^n y. Ask only that at some
positive order two successive vectors be linearly dependent at the given
point. H1 asks this over number fields. H2 bounds the first such order in
terms of the degrees when a dependence occurs. Neither is assumed known.

* Specialize a failed finite list to a number field, preserving the product
  of its nonzero values. Over an infinite field a vanishing product of
  polynomial functions has an identically vanishing factor.
* Use the same test in the frames (x,y), (x+y²,y), (x+y³,y). Constant
  slopes in the fraction field give quadratic and cubic relations for y
  modulo elements killed by iterating D. A least-order multiplier argument
  removes the denominator. Rotate the frames to treat x.
* Integrate by parts in two commuting slices. The common constants are
  scalars, and substitution is injective by differentiation. This gives
  both polynomial inverse identities over the original field.
* Conversely, an inverse parametrizes each fiber P = c by t = Q. Each
  coordinate has degree at most deg P in t by a quotient dimension
  argument. Hence the tests are necessary too, with bound B = d.
* The bound must grow with d. The composition of two shears in
  delayed_zero has degrees at most 2m and first zero at order m+1.

For background on derivations with a slice and the plane Jacobian problem
see van den Essen, Wright and Zhao, arXiv:1004.0521. Both H1 and H2 remain
open. The example and the implication in each direction are unconditional.
-/

-- Reduction JacobianConjecture.jacobian_conjecture_two_variables.R3
-- Credit: @jangsa

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R3

section Sufficiency

open MvPolynomial

/-- A local zero of a consecutive jet determinant, over number fields only.
There is no bound on the order. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (P Q : MvPolynomial (Fin 2) K) (z : Fin 2 → K),
    let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0
    D Q = 1 →
    ∃ n : ℕ, eval z (D^[n+1] (X 0) * D^[n+2] (X 1) -
      D^[n+1] (X 1) * D^[n+2] (X 0)) = 0

/-- Uniformity of the first zero when a zero occurs. Only the degrees of
the input polynomials may affect the bound. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ B : ℕ, ∀ (K : Type) [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (P Q : MvPolynomial (Fin 2) K) (z : Fin 2 → K),
    let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0
    let w := fun n : ℕ => eval z (D^[n+1] (X 0) * D^[n+2] (X 1) -
      D^[n+1] (X 1) * D^[n+2] (X 0))
    D Q = 1 → P.totalDegree ≤ d → Q.totalDegree ≤ d →
    (∃ n, w n = 0) → ∃ n < B, w n = 0

section Specialization

/-- Lift a polynomial to any subalgebra containing its coefficients. -/
lemma liftPoly {k : Type} [Field k] [Algebra ℚ k]
    (A : Subalgebra ℚ k) (p : MvPolynomial (Fin 2) k)
    (hp : ∀ e ∈ p.support, coeff e p ∈ A) :
    ∃ q : MvPolynomial (Fin 2) A, MvPolynomial.map A.val.toRingHom q = p := by
  classical
  let c : (Fin 2 →₀ ℕ) → A := fun e => if h : e ∈ p.support then ⟨_, hp e h⟩ else 0
  refine ⟨∑ e ∈ p.support, monomial e (c e), ?_⟩
  rw [map_sum]
  refine (Finset.sum_congr rfl ?_).trans (support_sum_monomial_coeff p)
  intro e he
  rw [map_monomial]
  rw [show c e = _ from dif_pos he]
  rfl

/-- Descend the coefficients, the test point and one extra scalar
to a finitely generated rational algebra. -/
lemma finiteModel {k : Type} [Field k] [CharZero k] (P Q : MvPolynomial (Fin 2) k)
    (z : Fin 2 → k) (c : k) :
    ∃ A : Subalgebra ℚ k, Algebra.FiniteType ℚ A ∧ c ∈ A ∧
      ∃ (p q : MvPolynomial (Fin 2) A) (w : Fin 2 → A),
      MvPolynomial.map A.val.toRingHom p = P ∧ MvPolynomial.map A.val.toRingHom q = Q ∧
      A.val.toRingHom ∘ w = z := by
  classical
  let t := insert c (Finset.univ.image z ∪
    (P.support.image (fun e => coeff e P) ∪ Q.support.image (fun e => coeff e Q)))
  let A := Algebra.adjoin ℚ (↑t : Set k)
  have sub (a : k) (ha : a ∈ t) : a ∈ A := Algebra.subset_adjoin ha
  have hP (e) (he : e ∈ P.support) : coeff e P ∈ A :=
    sub _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ he))))
  have hQ (e) (he : e ∈ Q.support) : coeff e Q ∈ A :=
    sub _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ he))))
  have hz (i) : z i ∈ A :=
    sub _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  obtain ⟨p,hp⟩ := liftPoly A P hP
  obtain ⟨q,hq⟩ := liftPoly A Q hQ
  exact ⟨A, A.fg_iff_finiteType.mp ⟨t,rfl⟩, sub _ (Finset.mem_insert_self _ _),
    p,q,(fun i => ⟨z i, hz i⟩),hp,hq,rfl⟩

lemma direction_map {R S : Type} [CommRing R] [CommRing S]
    (i : R →+* S) (P : MvPolynomial (Fin 2) R) :
    let D : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) :=
      pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0
    let Q := MvPolynomial.map i P
    let E : Derivation S (MvPolynomial (Fin 2) S) (MvPolynomial (Fin 2) S) :=
      pderiv 0 Q • pderiv 1 - pderiv 1 Q • pderiv 0
    Function.Semiconj (MvPolynomial.map i) D E := by
  intro D Q E f
  simp only [D, E, Q, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul,
    map_sub, map_mul, pderiv_map]

lemma jet_map {R S : Type} [CommRing R] [CommRing S] (i : R →+* S)
    (D : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R))
    (E : Derivation S (MvPolynomial (Fin 2) S) (MvPolynomial (Fin 2) S))
    (h : Function.Semiconj (MvPolynomial.map i) D E) (z : Fin 2 → R) (B : ℕ) :
    i (∏ n ∈ Finset.range B, eval z (D^[n+1] (X 0) * D^[n+2] (X 1) -
      D^[n+1] (X 1) * D^[n+2] (X 0))) =
      ∏ n ∈ Finset.range B, eval (i ∘ z) (E^[n+1] (X 0) * E^[n+2] (X 1) -
        E^[n+1] (X 1) * E^[n+2] (X 0)) := by
  have step (n : ℕ) (j : Fin 2) :
      MvPolynomial.map i (D^[n] (X j)) = E^[n] (X j) :=
    (h.iterate_right n (X j)).trans (by rw [map_X])
  simp only [map_prod, MvPolynomial.map_eval, map_sub, map_mul, step]

lemma degree_specializes {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (i : R →+* S) (j : R →+* T) (hi : Function.Injective i)
    (p : MvPolynomial (Fin 2) R) :
    (MvPolynomial.map j p).totalDegree ≤ (MvPolynomial.map i p).totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p hi]
  exact Finset.sup_mono (support_map_subset j p)

end Specialization

/-- Specialization from a finite type algebra, using a maximal ideal. -/
lemma residue_test {k A : Type} [Field k] [CommRing A] [Nontrivial A]
    [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    (i : A →+* k) (hi : Function.Injective i)
    (P Q : MvPolynomial (Fin 2) k) (z : Fin 2 → k) (B : ℕ)
    (p q : MvPolynomial (Fin 2) A) (w : Fin 2 → A)
    (hp : MvPolynomial.map i p = P) (hq : MvPolynomial.map i q = Q) (hw : i ∘ w = z)
    (a : A) :
    let D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
      pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0
    D Q = 1 →
    (∏ n ∈ Finset.range B, eval z (D^[n+1] (X 0) * D^[n+2] (X 1) -
      D^[n+1] (X 1) * D^[n+2] (X 0))) * i a = 1 →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : Module.Finite ℚ K)
      (U V : MvPolynomial (Fin 2) K) (t : Fin 2 → K),
      let E : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
        pderiv 0 U • pderiv 1 - pderiv 1 U • pderiv 0
      E V = 1 ∧ U.totalDegree ≤ P.totalDegree ∧ V.totalDegree ≤ Q.totalDegree ∧
        (∏ n ∈ Finset.range B, eval t (E^[n+1] (X 0) * E^[n+2] (X 1) -
          E^[n+1] (X 1) * E^[n+2] (X 0))) ≠ 0 := by
  intro D hD hunit
  let δ : Derivation A (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) A) :=
    pderiv 0 p • pderiv 1 - pderiv 1 p • pderiv 0
  have e : Function.Semiconj (MvPolynomial.map i) δ D := by
    have a := direction_map i p
    simp only [hp] at a
    exact a
  have hq' : δ q = 1 := by
    apply MvPolynomial.map_injective i hi
    rw [e q, show MvPolynomial.map i q = Q from hq, hD, map_one]
  let b := ∏ n ∈ Finset.range B, eval w (δ^[n+1] (X 0) * δ^[n+2] (X 1) -
    δ^[n+1] (X 1) * δ^[n+2] (X 0))
  have hu : b * a = 1 := by
    apply hi
    unfold b
    rw [map_mul, jet_map i δ D e, hw, map_one]
    exact hunit
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have hf := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ m)
  let j := Ideal.Quotient.mk m
  refine ⟨A ⧸ m, inferInstance, inferInstance, hf, MvPolynomial.map j p, MvPolynomial.map j q,
    j ∘ w, ?_⟩
  intro E
  have e' : Function.Semiconj (MvPolynomial.map j) δ E := direction_map j p
  refine ⟨by rw [← e' q, hq', map_one], ?_, ?_, ?_⟩
  · rw [← hp]
    exact degree_specializes i j hi p
  · rw [← hq]
    exact degree_specializes i j hi q
  · rw [← jet_map j δ E e']
    have ht := congrArg j hu
    rw [map_mul, map_one] at ht
    exact left_ne_zero_of_mul_eq_one ht

/-- A counterexample to any fixed finite list of jet tests survives
specialization to a number field. Invert the product before specializing.
This keeps every one of the finitely many nonzero values nonzero. -/
lemma specialize {k : Type} [Field k] [CharZero k] (P Q : MvPolynomial (Fin 2) k)
    (z : Fin 2 → k) (B : ℕ) :
    let D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
      pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0
    D Q = 1 →
    (∏ n ∈ Finset.range B, eval z (D^[n+1] (X 0) * D^[n+2] (X 1) -
      D^[n+1] (X 1) * D^[n+2] (X 0))) ≠ 0 →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : Module.Finite ℚ K)
      (U V : MvPolynomial (Fin 2) K) (t : Fin 2 → K),
      let E : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
        pderiv 0 U • pderiv 1 - pderiv 1 U • pderiv 0
      E V = 1 ∧ U.totalDegree ≤ P.totalDegree ∧ V.totalDegree ≤ Q.totalDegree ∧
        (∏ n ∈ Finset.range B, eval t (E^[n+1] (X 0) * E^[n+2] (X 1) -
          E^[n+1] (X 1) * E^[n+2] (X 0))) ≠ 0 := by
  intro D hD hnon
  let v := ∏ n ∈ Finset.range B, eval z (D^[n+1] (X 0) * D^[n+2] (X 1) -
    D^[n+1] (X 1) * D^[n+2] (X 0))
  obtain ⟨A, hA, hv, p,q,w,hp,hq,hw⟩ := finiteModel P Q z v⁻¹
  exact residue_test A.val.toRingHom Subtype.val_injective P Q z B p q w hp hq hw
    ⟨v⁻¹, hv⟩ hD (mul_inv_cancel₀ hnon)

/-- Pointwise zeros give a polynomial identity. The uniform bound is used
before the product is formed, and the order can depend on the pair. -/
lemma rank_drop (h1 : H1) (h2 : H2) {k : Type} [Field k] [CharZero k]
    (P Q : MvPolynomial (Fin 2) k) :
    let D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
      pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0
    D Q = 1 → ∃ n : ℕ, D^[n] (X 0) * D^[n+1] (X 1) =
      D^[n] (X 1) * D^[n+1] (X 0) := by
  intro D hs
  obtain ⟨B, hB⟩ := h2 (max P.totalDegree Q.totalDegree)
  by_contra! hn
  let W := fun n : ℕ => D^[n+1] (X 0) * D^[n+2] (X 1) - D^[n+1] (X 1) * D^[n+2] (X 0)
  have hp : ∏ n ∈ Finset.range B, W n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun n _ => sub_ne_zero.mpr (hn (n+1))
  apply hp
  apply MvPolynomial.funext
  intro z
  rw [map_zero, map_prod]
  by_contra h
  obtain ⟨K, f, alg, fin, p,q,w,he,hu,hv,hne⟩ := specialize P Q z B hs h
  obtain ⟨n,hnB,hw⟩ := hB K p q w he (hu.trans (le_max_left _ _))
    (hv.trans (le_max_right _ _)) (h1 K p q w he)
  exact Finset.prod_ne_zero_iff.mp hne n (Finset.mem_range.mpr hnB) hw

section Algebra

variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
variable (D : Derivation K R R)

lemma iter_zero (n : ℕ) : D^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma iter_sub (n : ℕ) (x y : R) : D^[n] (x - y) = D^[n] x - D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_sub,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

lemma iter_const_mul {c : R} (hc : D c = 0) (n : ℕ) (u : R) :
    D^[n] (c * u) = c * D^[n] u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hc, smul_zero, add_zero,
      smul_eq_mul, Function.iterate_succ_apply']

lemma iter_vanish {u : R} {m n : ℕ} (hu : D^[m] u = 0) (h : m ≤ n) : D^[n] u = 0 := by
  rw [← Nat.sub_add_cancel h, Function.iterate_add_apply, hu, iter_zero]

lemma stops_sub {x y : R} (hx : ∃ n, D^[n] x = 0) (hy : ∃ n, D^[n] y = 0) :
    ∃ n, D^[n] (x - y) = 0 := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  exact ⟨max m n, by rw [iter_sub, iter_vanish D hm (le_max_left m n),
    iter_vanish D hn (le_max_right m n), sub_self]⟩

lemma stops_add {x y : R} (hx : ∃ n, D^[n] x = 0) (hy : ∃ n, D^[n] y = 0) :
    ∃ n, D^[n] (x + y) = 0 := by
  simpa only [zero_sub, sub_neg_eq_add] using
    stops_sub D hx (stops_sub D (x := 0) ⟨0, rfl⟩ hy)

lemma stops_mul {x y : R} (hx : ∃ n, D^[n] x = 0) (hy : ∃ n, D^[n] y = 0) :
    ∃ n, D^[n] (x * y) = 0 := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  induction m generalizing x y n with
  | zero =>
    change x = 0 at hm
    exact ⟨0, by simp [hm]⟩
  | succ m ih =>
    induction n generalizing y with
    | zero =>
      change y = 0 at hn
      exact ⟨0, by simp [hn]⟩
    | succ n jh =>
      obtain ⟨k, hk⟩ := stops_add D (jh (y := D y) hn) (ih (x := D x) (y := y) hm (n+1) hn)
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, mul_comm y, hk]⟩

lemma iter_slice_mul (s : R) (hs : D s = 1) (u : R) (n : ℕ) :
    D^[n+1] (s * u) = s * D^[n+1] u + (n + 1 : R) * D^[n] u := by
  induction n with
  | zero => simp [Derivation.leibniz, hs]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Derivation.leibniz, Derivation.leibniz,
      map_add, D.map_one_eq_zero, D.map_natCast, hs, Function.iterate_succ_apply' D (n+1) u,
      ← Function.iterate_succ_apply' D n u]
    simp only [smul_eq_mul, Nat.cast_succ]
    ring

end Algebra

section DifferentialField
variable {K L : Type} [CommRing K] [Field L] [Algebra K L] [CharZero L]
variable (D : Derivation K L L)

lemma raiseOrder (s : L) (hs : D s = 1) (f : L) {d : ℕ}
    (hf : D^[d] f ≠ 0) (hf' : D^[d+1] f = 0) {m : ℕ} (hd : d ≤ m) :
    ∃ q : L, (∃ n, D^[n] q = 0) ∧ D^[m] (q*f) ≠ 0 ∧ D^[m+1] (q*f) = 0 := by
  induction m, hd using Nat.le_induction with
  | base => exact ⟨1, ⟨1, D.map_one_eq_zero⟩, by simpa, by simpa⟩
  | succ m _ ih =>
    obtain ⟨q, hq, hv, hv'⟩ := ih
    refine ⟨s*q, stops_mul D ⟨2, by simp [Function.iterate_succ_apply, hs]⟩ hq, ?_, ?_⟩
    · rw [mul_assoc, iter_slice_mul D s hs, hv', mul_zero, zero_add]
      exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) hv
    · rw [mul_assoc, iter_slice_mul D s hs, hv',
        iter_vanish D hv' (Nat.le_succ _), mul_zero, mul_zero, add_zero]

/-- Divide by a nonzero multiplier of least order. The constants of D need not be K. -/
lemma minimalMultiplier (s : L) (hs : D s = 1) (y f : L) {d : ℕ}
    (hf : D^[d] f ≠ 0) (hf' : D^[d+1] f = 0) (hfy : ∃ n, D^[n] (f*y) = 0)
    (hmin : ∀ g : L, D^[d] g = 0 → (∃ n, D^[n] (g*y) = 0) → g = 0)
    (u : L) (hu : ∃ n, D^[n] u = 0) (huy : ∃ n, D^[n] (u*y) = 0) :
    ∃ q : L, (∃ n, D^[n] q = 0) ∧ u = q * f := by
  obtain ⟨m, hm⟩ := hu
  induction m generalizing u with
  | zero =>
    exact ⟨0, ⟨0, rfl⟩, by rw [zero_mul]; exact hm⟩
  | succ m ih =>
    by_cases hdm : d ≤ m
    · obtain ⟨q, hq, hv, hv'⟩ := raiseOrder D s hs f hf hf' hdm
      let c := D^[m] u / D^[m] (q*f)
      have hc : D c = 0 := by
        rw [Function.iterate_succ_apply'] at hm hv'
        simp [c, Derivation.leibniz_div, hm, hv']
      have hlow : D^[m] (u - c * (q*f)) = 0 := by
        rw [iter_sub, iter_const_mul D hc, div_mul_cancel₀ _ hv, sub_self]
      have ht := stops_mul D (x := c) ⟨1, hc⟩ hq
      have hy' : ∃ n, D^[n] ((u - c * (q*f))*y) = 0 := by
        rw [sub_mul, ← mul_assoc c, mul_assoc (c*q)]
        exact stops_sub D huy (stops_mul D ht hfy)
      obtain ⟨r, hr, he⟩ := ih _ hy' hlow
      exact ⟨r + c*q, stops_add D hr ht, by linear_combination he⟩
    · exact ⟨0, ⟨0, rfl⟩, by rw [zero_mul]; exact hmin u (iter_vanish D hm (by omega)) huy⟩

/-- A quadratic relation makes the multiplier ideal stable under multiplication by y. -/
lemma quadraticSaturation (s : L) (hs : D s = 1) (y a b : L)
    (ha : D a = 0) (hb : ∃ n, D^[n] b = 0) (hy : y^2 = a*y + b)
    (v : L) (hv : v ≠ 0) (hnt : ∃ n, D^[n] v = 0) (hvy : ∃ n, D^[n] (v*y) = 0) :
    ∃ n, D^[n] y = 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ f : L, f ≠ 0 ∧ D^[n] f = 0 ∧ ∃ m, D^[m] (f*y) = 0 :=
    ⟨hnt.choose, v, hv, hnt.choose_spec, hvy⟩
  obtain ⟨f, hf, hf', hfy⟩ := Nat.find_spec hex
  generalize he : Nat.find hex = k at hf'
  cases k with
  | zero => exact (hf hf').elim
  | succ d =>
    have hmin (g : L) (hg : D^[d] g = 0) (hgy : ∃ n, D^[n] (g*y) = 0) : g = 0 := by
      by_contra h
      have hle := Nat.find_min' hex (m := d) ⟨g, h, hg, hgy⟩
      omega
    have hfy' : ∃ n, D^[n] (f*y*y) = 0 := by
      rw [mul_assoc, ← sq, hy, mul_add, mul_left_comm f a]
      exact stops_add D (stops_mul D ⟨1, ha⟩ hfy) (stops_mul D ⟨d+1, hf'⟩ hb)
    obtain ⟨q, hq, eq⟩ := minimalMultiplier D s hs y f
      (fun h => hf (hmin f h hfy)) hf' hfy hmin _ hfy hfy'
    rw [mul_comm q f] at eq
    rwa [mul_left_cancel₀ hf eq]

/-- The two low powers of y cannot both reduce to an affine function of y
modulo elements killed by iteration, unless y itself is killed. -/
lemma squareCube (s : L) (hs : D s = 1) (y a c : L)
    (ha : D a = 0) (hc : D c = 0)
    (h2 : ∃ n, D^[n] (y^2 - a*y) = 0) (h3 : ∃ n, D^[n] (y^3 - c*y) = 0) :
    ∃ n, D^[n] y = 0 := by
  let b := y^2 - a*y
  have hy : y^2 = a*y + b := by unfold b; ring
  by_cases h : D b = 0
  · change D (y^2 - a*y) = 0 at h
    rw [map_sub, sq, Derivation.leibniz, Derivation.leibniz, ha] at h
    simp only [smul_eq_mul] at h
    have hp : (y + y - a) * D y = 0 := by linear_combination h
    rcases mul_eq_zero.mp hp with h0 | h0
    · have hz := congrArg D h0
      rw [map_sub, map_add, ha, sub_zero, map_zero, ← two_mul] at hz
      exact ⟨1, (mul_eq_zero.mp hz).resolve_left two_ne_zero⟩
    · exact ⟨1, h0⟩
  · let v := a*a + b - c
    have hv : v ≠ 0 := by
      intro hz
      have eq := congrArg D hz
      simp [v, Derivation.leibniz, ha, hc] at eq
      exact h eq
    have ht : ∃ n, D^[n] v = 0 :=
      stops_sub D (stops_add D (stops_mul D ⟨1, ha⟩ ⟨1, ha⟩) h2) ⟨1, hc⟩
    apply quadraticSaturation D s hs y a b ha h2 hy v hv ht
    rw [show v*y = (y^3 - c*y) - a*b by unfold v b; ring]
    exact stops_sub D h3 (stops_mul D ⟨1, ha⟩ h2)

/-- In the field of fractions the Wronskian gives a constant slope.
The integration constants can include nonconstant rational functions of a first integral. -/
lemma slope {K L : Type} [CommRing K] [Field L] [Algebra K L] (D : Derivation K L L)
    (u y : L) (hy : ¬ ∃ n, D^[n] y = 0)
    (hw : ∃ n : ℕ, D^[n] u * D^[n+1] y = D^[n] y * D^[n+1] u) :
    ∃ a : L, D a = 0 ∧ ∃ n, D^[n] (u - a*y) = 0 := by
  obtain ⟨n, hn⟩ := hw
  let a := D^[n] u / D^[n] y
  have ha : D a = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hn
    unfold a
    simp only [Derivation.leibniz_div, smul_eq_mul, hn, sub_self, mul_zero]
  refine ⟨a, ha, n, ?_⟩
  rw [iter_sub, iter_const_mul D ha, div_mul_cancel₀ _ (fun h => hy ⟨n,h⟩), sub_self]

/-- Three input frames suffice. Only the first coordinate changes. -/
lemma threeFrames (s : L) (hs : D s = 1) (x y : L)
    (h : ∀ u : L, u = x ∨ u = x + y^2 ∨ u = x + y^3 →
      ∃ n : ℕ, D^[n] u * D^[n+1] y = D^[n] y * D^[n+1] u) :
    ∃ n, D^[n] y = 0 := by
  by_contra hy
  obtain ⟨a, ha, ha'⟩ := slope D x y hy (h x (.inl rfl))
  obtain ⟨b, hb, hb'⟩ := slope D _ y hy (h (x+y^2) (.inr (.inl rfl)))
  obtain ⟨c, hc, hc'⟩ := slope D _ y hy (h (x+y^3) (.inr (.inr rfl)))
  apply hy
  apply squareCube D s hs y (b-a) (c-a) (by rw [map_sub, hb, ha, sub_self])
    (by rw [map_sub, hc, ha, sub_self])
  · rw [show y^2 - (b-a)*y = x+y^2-b*y-(x-a*y) by ring]
    exact stops_sub D hb' ha'
  · rw [show y^3 - (c-a)*y = x+y^3-c*y-(x-a*y) by ring]
    exact stops_sub D hc' ha'

end DifferentialField

section Fractions
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R] [IsDomain R]

/-- The quotient rule extends a derivation to the fraction field. Only its
additive and Leibniz laws are needed after this step. -/
lemma extendDerivation (D : Derivation K R R) (L : Type) [Field L]
    [Algebra R L] [IsFractionRing R L] :
    ∃ δ : Derivation ℤ L L, Function.Semiconj (algebraMap R L) D δ := by
  let i := algebraMap R L
  have inj : Function.Injective i := IsFractionRing.injective R L
  have rep (t : L) : ∃ a b : R, i b ≠ 0 ∧ i a = t * i b := by
    obtain ⟨a,b,hb,ht⟩ := IsFractionRing.div_surjective R t
    have hn := map_ne_zero_of_mem_nonZeroDivisors i inj hb
    exact ⟨a,b,hn,(div_eq_iff hn).mp ht⟩
  have ex (t : L) : ∃ u : L, ∀ a b : R, i b ≠ 0 → i a = t * i b →
      i b * u = i (D a) - t * i (D b) := by
    obtain ⟨x,y,hy,hx⟩ := rep t
    refine ⟨(i (D x) - t * i (D y)) / i y, ?_⟩
    intro a b _ ha
    have h : x*b = a*y := inj (by rw [map_mul, map_mul, hx, ha]; ring)
    have e := congrArg (fun z => i (D z)) h
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, ha] at e
    rw [← mul_div_assoc, div_eq_iff hy]
    linear_combination e
  choose δ hd using ex
  have add (t u : L) : δ (t+u) = δ t + δ u := by
    obtain ⟨x,y,hy,hx⟩ := rep t
    obtain ⟨a,b,hb,ha⟩ := rep u
    have e := hd (t+u) (x*b+a*y) (y*b) (by rw [map_mul]; exact mul_ne_zero hy hb)
      (by rw [map_add, map_mul, map_mul, map_mul, hx, ha]; ring)
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, ha] at e
    apply mul_left_cancel₀ (mul_ne_zero hy hb)
    linear_combination e - i b * hd t x y hy hx - i y * hd u a b hb ha
  have mul (t u : L) : δ (t*u) = t * δ u + u * δ t := by
    obtain ⟨x,y,hy,hx⟩ := rep t
    obtain ⟨a,b,hb,ha⟩ := rep u
    have e := hd (t*u) (x*a) (y*b) (by rw [map_mul]; exact mul_ne_zero hy hb)
      (by rw [map_mul, map_mul, hx, ha]; ring)
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, ha] at e
    apply mul_left_cancel₀ (mul_ne_zero hy hb)
    linear_combination e - u * i b * hd t x y hy hx - t * i y * hd u a b hb ha
  refine ⟨Derivation.mk' (AddMonoidHom.mk' δ add).toIntLinearMap mul, ?_⟩
  intro a
  change i (D a) = δ (i a)
  simpa [D.map_one_eq_zero] using (hd (i a) a 1 (by simp) (by simp)).symm

lemma polynomialFrames [CharZero R] (D : Derivation K R R) (s : R) (hs : D s = 1)
    (x y : R) (h : ∀ u : R, u = x ∨ u = x + y^2 ∨ u = x + y^3 →
      ∃ n : ℕ, D^[n] u * D^[n+1] y = D^[n] y * D^[n+1] u) :
    ∃ n, D^[n] y = 0 := by
  let L := FractionRing R
  let i := algebraMap R L
  have inj : Function.Injective i := IsFractionRing.injective R L
  have : CharZero L := ⟨fun m n e => Nat.cast_injective (R := R)
    (inj (by rw [map_natCast, map_natCast]; exact e))⟩
  obtain ⟨δ, hd⟩ := extendDerivation D L
  have mapIt (n : ℕ) (t : R) : i (D^[n] t) = δ^[n] (i t) := hd.iterate_right n t
  have hs' : δ (i s) = 1 := by rw [← show i (D s) = _ from hd s, hs, map_one]
  have hw (v : L) (hv : v = i x ∨ v = i x + i y^2 ∨ v = i x + i y^3) :
      ∃ n : ℕ, δ^[n] v * δ^[n+1] (i y) = δ^[n] (i y) * δ^[n+1] v := by
    obtain ⟨u, h0, rfl⟩ : ∃ u, (u = x ∨ u = x+y^2 ∨ u = x+y^3) ∧ i u = v := by
      rcases hv with rfl | rfl | rfl
      · exact ⟨x, .inl rfl, rfl⟩
      · exact ⟨x+y^2, .inr (.inl rfl), by rw [map_add, map_pow]⟩
      · exact ⟨x+y^3, .inr (.inr rfl), by rw [map_add, map_pow]⟩
    obtain ⟨n, hn⟩ := h u h0
    exact ⟨n, by simpa only [map_mul, mapIt] using congrArg i hn⟩
  obtain ⟨n, hn⟩ := @threeFrames ℤ L _ _ (Ring.toIntAlgebra L) _ δ (i s) hs' (i x) (i y) hw
  exact ⟨n, inj (by rw [mapIt, hn, map_zero])⟩

end Fractions

section Slice

variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R]

/-- Integrate by parts in the slice s. The extra derivation keeps the
primitives in a prescribed kernel, so we can use the result twice. -/
lemma slice (D E : Derivation K R R) (s : R) (hs : D s = 1) (he : E s = 0)
    (hc : Function.Commute E D) (A : Subalgebra K R) (ha : s ∈ A)
    (hk : ∀ f, E f = 0 → D f = 0 → f ∈ A)
    (u : R) (hu : E u = 0) (ht : ∃ n, D^[n] u = 0) : u ∈ A := by
  obtain ⟨n,hn⟩ := ht
  suffices u ∈ A ∧ ∀ m : ℕ, ∃ v ∈ A, E v = 0 ∧ D v = u * s^m from this.1
  induction n generalizing u with
  | zero =>
    change u = 0 at hn
    subst u
    exact ⟨A.zero_mem, fun m => ⟨0, A.zero_mem, map_zero E, by simp⟩⟩
  | succ n ih =>
    obtain ⟨_, hprim⟩ := ih (D u) (by rw [hc u, hu, map_zero]) hn
    obtain ⟨v,hv,hve,hvd⟩ := hprim 0
    rw [pow_zero, mul_one] at hvd
    have huA : u ∈ A := by
      have hz := hk (u-v) (by rw [map_sub, hu, hve, sub_zero])
        (by rw [map_sub, hvd, sub_self])
      simpa only [sub_add_cancel] using A.add_mem hz hv
    refine ⟨huA, fun m => ?_⟩
    obtain ⟨w,hw,hwe,hwd⟩ := hprim (m+1)
    let c : K := ↑(m+1)
    have hnz : c ≠ 0 := by unfold c; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    refine ⟨c⁻¹ • (u*s^(m+1) - w),
      A.smul_mem (A.sub_mem (A.mul_mem huA (A.pow_mem ha _)) hw) _, ?_, ?_⟩
    · simp only [E.map_smul, map_sub, E.leibniz, E.leibniz_pow, hu, he, hwe,
        smul_zero, add_zero, sub_zero]
    · rw [D.map_smul, map_sub, D.leibniz, D.leibniz_pow, hs, hwd, Nat.add_one_sub_one]
      have eq : u • ((m+1) • s^m • (1 : R)) + s^(m+1) • D u - D u * s^(m+1) =
          c • (u * s^m) := by
        unfold c
        rw [Nat.cast_smul_eq_nsmul]
        simp only [smul_eq_mul, nsmul_eq_mul]
        ring
      rw [eq, inv_smul_smul₀ hnz]

/-- Commuting derivations with complementary slices generate the ring if
their common constants lie in the proposed subalgebra. -/
lemma twoSlices (D E : Derivation K R R) (s t : R)
    (hs : D s = 1) (he : E s = 0) (ht : E t = 1)
    (hc : Function.Commute E D)
    (A : Subalgebra K R) (ha : s ∈ A) (hb : t ∈ A)
    (hk : ∀ f, E f = 0 → D f = 0 → f ∈ A)
    (hD : ∀ f, ∃ n, D^[n] f = 0) (hE : ∀ f, ∃ n, E^[n] f = 0)
    (u : R) : u ∈ A := by
  apply slice E 0 t ht rfl (fun f => (map_zero E).symm) A hb _ u rfl (hE u)
  exact fun v _ hv => slice D E s hs he hc A ha hk v hv (hD v)

end Slice

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/mo-296279.R1.lean#L206-L223 (via LTS Wiki)
theorem eq_constant_of_pderiv_zero {k : Type} [Field k] [CharZero k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) (h : ∀ i, pderiv i p = 0) :
    p = C (coeff 0 p) := by
  classical
  ext a
  by_cases ha : a = 0
  · subst a
    simp
  · rw [coeff_C, if_neg (Ne.symm ha)]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hn
      exact ha (Finsupp.ext hn)
    let b := a - Finsupp.single i 1
    have hba : b + Finsupp.single i 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
    have he := congrArg (coeff b) (h i)
    rw [coeff_pderiv, coeff_zero, hba] at he
    exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero (b i))

section Plane

variable {k : Type} [Field k]
variable (D E : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))

lemma all_stops (hx : ∃ n, D^[n] (X 0) = 0) (hy : ∃ n, D^[n] (X 1) = 0)
    (p : MvPolynomial (Fin 2) k) : ∃ n, D^[n] p = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨1, derivation_C D a⟩
  | add _ _ ih jh => exact stops_add D ih jh
  | mul_X _ i ih =>
    apply stops_mul D ih
    fin_cases i
    · exact hx
    · exact hy

lemma determined (p : MvPolynomial (Fin 2) k) :
    D p = D (X 0) * pderiv 0 p + D (X 1) * pderiv 1 p := by
  have e : D = D (X 0) • pderiv 0 + D (X 1) • pderiv 1 := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [Derivation.add_apply, Derivation.smul_apply, pderiv_X]
  exact congrArg (fun d : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) =>
    d p) e

lemma kills_pair (F : RegularFunction k (Fin 2) (Fin 2)) (hJ : IsUnit F.Jacobian.det)
    (h0 : D (F 0) = 0) (h1 : D (F 1) = 0) : D = 0 := by
  rw [determined] at h0 h1
  rw [RegularFunction.Jacobian, Matrix.det_fin_two] at hJ
  simp only [Matrix.of_apply] at hJ
  apply MvPolynomial.derivation_ext
  intro i
  rw [Derivation.zero_apply]
  apply mul_left_cancel₀ hJ.ne_zero
  fin_cases i
  · change _ * D (X 0) = _
    linear_combination pderiv 1 (F 1) * h0 - pderiv 1 (F 0) * h1
  · change _ * D (X 1) = _
    linear_combination pderiv 0 (F 0) * h1 - pderiv 0 (F 1) * h0

lemma commute_pair (F : RegularFunction k (Fin 2) (Fin 2)) (hJ : IsUnit F.Jacobian.det)
    (hd0 : D (F 0) = 1) (hd1 : D (F 1) = 0)
    (he0 : E (F 0) = 0) (he1 : E (F 1) = 1) : Function.Commute E D := by
  have h : ⁅E, D⁆ = 0 := kills_pair _ F hJ
    (by simp [Derivation.commutator_apply, hd0, he0])
    (by simp [Derivation.commutator_apply, hd1, he1])
  intro p
  exact sub_eq_zero.mp (show ⁅E, D⁆ p = 0 by rw [h]; rfl)

lemma common_constant [CharZero k]
    (F : RegularFunction k (Fin 2) (Fin 2)) (hJ : IsUnit F.Jacobian.det)
    (hd0 : D (F 0) = 1) (hd1 : D (F 1) = 0)
    (he0 : E (F 0) = 0) (he1 : E (F 1) = 1)
    (p : MvPolynomial (Fin 2) k) (he : E p = 0) (hd : D p = 0) :
    p = C (coeff 0 p) := by
  apply eq_constant_of_pderiv_zero
  intro i
  have h := kills_pair (pderiv i - (pderiv i (F 0) • D + pderiv i (F 1) • E)) F hJ
    (by simp [Derivation.sub_apply, Derivation.add_apply, Derivation.smul_apply, hd0, he0])
    (by simp [Derivation.sub_apply, Derivation.add_apply, Derivation.smul_apply, hd1, he1])
  rw [sub_eq_zero.mp h]
  simp [Derivation.add_apply, Derivation.smul_apply, hd, he]

lemma transfer (F : RegularFunction k (Fin 2) (Fin 2)) (i : Fin 2)
    (h : ∀ j : Fin 2, D (F j) = pderiv i (X j))
    (p : MvPolynomial (Fin 2) k) :
    D (bind₁ F p) = bind₁ F (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [derivation_C]
  | add _ _ ih jh => rw [map_add, map_add, map_add, map_add, ih, jh]
  | mul_X p j ih =>
    have hv : D (F j) = bind₁ F (pderiv i (X j)) := by
      rw [h]
      by_cases e : j = i
      · simp [e]
      · simp [pderiv_X_of_ne e]
    rw [map_mul, bind₁_X_right, D.leibniz, hv, ih, smul_eq_mul, smul_eq_mul,
      pderiv_mul, map_add, map_mul, map_mul, bind₁_X_right]
    ring

lemma partial_stops (i : Fin 2) (p : MvPolynomial (Fin 2) k) :
    ∃ n, (pderiv i)^[n] p = 0 := by
  apply all_stops
  all_goals
    refine ⟨2, ?_⟩
    fin_cases i <;> simp [Function.iterate_succ_apply, pderiv_X]

lemma partial_commutes (p : MvPolynomial (Fin 2) k) :
    pderiv 1 (pderiv 0 p) = pderiv 0 (pderiv 1 p) := by
  have h : ⁅(pderiv 1 : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)), (pderiv 0 : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [Derivation.commutator_apply, pderiv_X]
  have h0 := DFunLike.congr_fun h p
  exact sub_eq_zero.mp h0

lemma bind_injective [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2))
    (hd0 : D (F 0) = 1) (hd1 : D (F 1) = 0)
    (he0 : E (F 0) = 0) (he1 : E (F 1) = 1) :
    Function.Injective (bind₁ F) := by
  have step (i : Fin 2) (p : MvPolynomial (Fin 2) k) (hp : bind₁ F p = 0) :
      bind₁ F (pderiv i p) = 0 := by
    fin_cases i
    · change bind₁ F (pderiv 0 p) = 0
      rw [← transfer D F 0 (by intro j; fin_cases j <;> simp [hd0, hd1, pderiv_X]), hp, map_zero]
    · change bind₁ F (pderiv 1 p) = 0
      rw [← transfer E F 1 (by intro j; fin_cases j <;> simp [he0, he1, pderiv_X]), hp, map_zero]
  have vanish (p : MvPolynomial (Fin 2) k) (hp : bind₁ F p = 0) (h1 : pderiv 1 p = 0) :
      p = 0 := by
    obtain ⟨n,hn⟩ := partial_stops 0 p
    induction n generalizing p with
    | zero => exact hn
    | succ n ih =>
      have h0 := ih (pderiv 0 p) (step 0 p hp) (by rw [partial_commutes, h1, map_zero]) hn
      have e := eq_constant_of_pderiv_zero p (by intro i; fin_cases i; exact h0; exact h1)
      rw [e, bind₁_C_right] at hp
      exact e.trans hp
  intro a b hab
  apply sub_eq_zero.mp
  have hp : bind₁ F (a-b) = 0 := by rw [map_sub, hab, sub_self]
  generalize a-b = p at hp ⊢
  obtain ⟨n,hn⟩ := partial_stops 1 p
  clear hab
  induction n generalizing p with
  | zero => exact hn
  | succ n ih => exact vanish p hp (ih _ (step 1 p hp) hn)

/-- Both substitution identities, using the differential test also for injectivity. -/
lemma inverse_of_stops [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2))
    (hJ : IsUnit F.Jacobian.det) (hd0 : D (F 0) = 1) (hd1 : D (F 1) = 0)
    (he0 : E (F 0) = 0) (he1 : E (F 1) = 1)
    (hD : ∀ f, ∃ n, D^[n] f = 0) (hE : ∀ f, ∃ n, E^[n] f = 0) :
    ∃ G : RegularFunction k (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id k (Fin 2) ∧ F.comp G = RegularFunction.id k (Fin 2) := by
  let A := (bind₁ F).range
  have hF (i : Fin 2) : F i ∈ A := ⟨X i, bind₁_X_right F i⟩
  have hk (p : MvPolynomial (Fin 2) k) (he : E p = 0) (hd : D p = 0) : p ∈ A := by
    rw [common_constant D E F hJ hd0 hd1 he0 he1 p he hd]
    exact A.algebraMap_mem _
  have h (i : Fin 2) : ∃ p, bind₁ F p = X i :=
    twoSlices D E _ _ hd0 he0 he1 (commute_pair D E F hJ hd0 hd1 he0 he1)
      A (hF 0) (hF 1) hk hD hE (X i)
  choose G hG using h
  refine ⟨G, ?_, funext hG⟩
  funext i
  apply bind_injective D E F hd0 hd1 he0 he1
  change bind₁ F (bind₁ G (F i)) = bind₁ F (X i)
  rw [bind₁_bind₁, show (fun j => bind₁ F (G j)) = X from funext hG,
      bind₁_X_left, bind₁_X_right]
  rfl

end Plane

section Frames
variable {k : Type} [Field k]

lemma chain (u v : MvPolynomial (Fin 2) k) (i : Fin 2) (p : MvPolynomial (Fin 2) k) :
    pderiv i (bind₁ ![u,v] p) =
      pderiv i u * bind₁ ![u,v] (pderiv 0 p) + pderiv i v * bind₁ ![u,v] (pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ ih jh => simp only [map_add, ih, jh]; ring
  | mul_X p j ih =>
    rw [map_mul, bind₁_X_right, pderiv_mul, ih, pderiv_mul, pderiv_mul]
    fin_cases j <;> simp [pderiv_X] <;> ring

/-- Change of variables with determinant one preserves the Hamiltonian bracket. -/
lemma preserve (B : MvPolynomial (Fin 2) k →
  Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
  (hb : ∀ p, B p = pderiv 0 p • pderiv 1 - pderiv 1 p • pderiv 0)
    (u v : MvPolynomial (Fin 2) k) (hu : B u v = 1)
    (p : MvPolynomial (Fin 2) k) :
    Function.Semiconj (bind₁ ![u,v]) (B p) (B (bind₁ ![u,v] p)) := by
  intro f
  simp only [hb, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul,
    map_sub, map_mul, chain] at hu ⊢
  linear_combination -(bind₁ ![u,v] (pderiv 0 p) * bind₁ ![u,v] (pderiv 1 f) -
    bind₁ ![u,v] (pderiv 1 p) * bind₁ ![u,v] (pderiv 0 f)) * hu

/-- Transport one rank drop through a change of variables. -/
lemma changeFrame (B : MvPolynomial (Fin 2) k →
  Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
  (hb : ∀ p, B p = pderiv 0 p • pderiv 1 - pderiv 1 p • pderiv 0)
    [CharZero k] (h1 : H1) (h2 : H2)
    (p q u v r s : MvPolynomial (Fin 2) k)
    (hp : B p q = 1) (hu : B u v = 1) (hr : B r s = 1)
    (hru : bind₁ ![u,v] r = X 0) (hsv : bind₁ ![u,v] s = X 1) :
    ∃ n : ℕ, (B p)^[n] u * (B p)^[n+1] v = (B p)^[n] v * (B p)^[n+1] u := by
  let P := bind₁ ![r,s] p
  let Q := bind₁ ![r,s] q
  have hs : B P Q = 1 := by
    unfold P Q
    rw [← preserve B hb r s hr p q, hp, map_one]
  have e : bind₁ ![u,v] P = p := by
    unfold P
    rw [bind₁_bind₁]
    have he : (fun j => bind₁ ![u,v] (![r,s] j)) = X := by
      funext j
      fin_cases j
      · exact hru
      · exact hsv
    rw [he, bind₁_X_left]
    rfl
  have h := preserve B hb u v hu P
  rw [e] at h
  have wit : ∃ n : ℕ, (B P)^[n] (X 0) * (B P)^[n+1] (X 1) =
      (B P)^[n] (X 1) * (B P)^[n+1] (X 0) := by
    rw [hb] at hs ⊢
    exact rank_drop h1 h2 P Q hs
  obtain ⟨n,hn⟩ := wit
  have step (m : ℕ) (j : Fin 2) : bind₁ ![u,v] ((B P)^[m] (X j)) =
      (B p)^[m] (![u,v] j) := (h.iterate_right m (X j)).trans (by rw [bind₁_X_right])
  have hm := congrArg (bind₁ ![u,v]) hn
  simp only [map_mul, step] at hm
  exact ⟨n, hm⟩

lemma stops_second (B : MvPolynomial (Fin 2) k →
  Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
  (hb : ∀ p, B p = pderiv 0 p • pderiv 1 - pderiv 1 p • pderiv 0)
    [CharZero k] (h1 : H1) (h2 : H2) (p q : MvPolynomial (Fin 2) k)
    (hp : B p q = 1) : ∃ n, (B p)^[n] (X 1) = 0 := by
  apply polynomialFrames (B p) q hp (X 0) (X 1)
  intro u hu
  have shear (m : ℕ) :
      ∃ n, (B p)^[n] (X 0 + X 1 ^ m) * (B p)^[n+1] (X 1) =
        (B p)^[n] (X 1) * (B p)^[n+1] (X 0 + X 1 ^ m) :=
    changeFrame B hb h1 h2 p q _ _ (X 0 - X 1 ^ m) (X 1) hp
      (by simp [hb, Derivation.sub_apply, Derivation.smul_apply, pderiv_X])
      (by simp [hb, Derivation.sub_apply, Derivation.smul_apply, pderiv_X])
      (by simp) (by simp)
  rcases hu with rfl | rfl | rfl
  · exact changeFrame B hb h1 h2 p q _ _ (X 0) (X 1) hp
      (by simp [hb, pderiv_X])
      (by simp [hb, pderiv_X])
      (by simp) (by simp)
  · exact shear 2
  · exact shear 3

lemma stops_first (B : MvPolynomial (Fin 2) k →
  Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
  (hb : ∀ p, B p = pderiv 0 p • pderiv 1 - pderiv 1 p • pderiv 0)
    [CharZero k] (h1 : H1) (h2 : H2) (p q : MvPolynomial (Fin 2) k)
    (hp : B p q = 1) : ∃ n, (B p)^[n] (X 0) = 0 := by
  apply polynomialFrames (B p) q hp (-X 1) (X 0)
  intro u hu
  have shear (m : ℕ) :
      ∃ n, (B p)^[n] (-X 1 + X 0 ^ m) * (B p)^[n+1] (X 0) =
        (B p)^[n] (X 0) * (B p)^[n+1] (-X 1 + X 0 ^ m) :=
    changeFrame B hb h1 h2 p q _ _ (X 1) (-X 0 + X 1 ^ m) hp
      (by simp [hb, Derivation.sub_apply, Derivation.smul_apply, pderiv_X])
      (by simp [hb, pderiv_X])
      (by simp) (by simp)
  rcases hu with rfl | rfl | rfl
  · exact changeFrame B hb h1 h2 p q _ _ (X 1) (-X 0) hp
      (by simp [hb, pderiv_X])
      (by simp [hb, pderiv_X])
      (by simp) (by simp)
  · exact shear 2
  · exact shear 3

lemma stops_for_slice (B : MvPolynomial (Fin 2) k →
  Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
  (hb : ∀ p, B p = pderiv 0 p • pderiv 1 - pderiv 1 p • pderiv 0)
    [CharZero k] (h1 : H1) (h2 : H2) (p q : MvPolynomial (Fin 2) k)
    (hp : B p q = 1) (f : MvPolynomial (Fin 2) k) : ∃ n, (B p)^[n] f = 0 :=
  all_stops (B p) (stops_first B hb h1 h2 p q hp) (stops_second B hb h1 h2 p q hp) f

end Frames

end Sufficiency

section Bound

open Polynomial

variable {k : Type} [Field k]

/-- The class of T in k[T]/(u) is a polynomial g in t. Any nonzero
annihilating polynomial of t bounds the dimension of this quotient. -/
lemma quotient_bound (u f : k[X]) (hf : f ≠ 0) (t : AdjoinRoot u)
    (hft : aeval t f = 0) (g : k[X]) (hg : aeval t g = AdjoinRoot.root u) :
    u.natDegree ≤ f.natDegree := by
  let φ := AdjoinRoot.liftAlgHom f (Algebra.ofId k (AdjoinRoot u)) t hft
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨aeval (aeval (AdjoinRoot.root f) g) p, ?_⟩
    rw [← aeval_algHom_apply, ← aeval_algHom_apply, show φ (AdjoinRoot.root f) = t from
      AdjoinRoot.liftAlgHom_root _ _ _ _, hg, AdjoinRoot.aeval_eq]
  let := (AdjoinRoot.powerBasis hf).finite
  have hs : Module.finrank k (AdjoinRoot u) ≤ Module.finrank k (AdjoinRoot f) :=
    LinearMap.finrank_le_finrank_of_surjective (f := φ.toLinearMap) hφ
  rw [← finrank_quotient_span_eq_natDegree, ← finrank_quotient_span_eq_natDegree (f := f)]
  exact hs

lemma line_degree (P : MvPolynomial (Fin 2) k) (w : Fin 2 → k[X])
    (hw : ∀ i, (w i).natDegree ≤ 1) :
    (MvPolynomial.aeval w P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro e he
  rw [MvPolynomial.aeval_monomial]
  apply natDegree_mul_le.trans
  rw [Polynomial.algebraMap_apply, natDegree_C, zero_add]
  apply (natDegree_prod_le _ _).trans
  refine le_trans (b := e.sum fun _ n => n) ?_ (MvPolynomial.le_totalDegree he)
  apply Finset.sum_le_sum
  intro i _
  exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (e i) (hw i))

lemma on_line {A : Type} [CommRing A] [Algebra k A] (t : A) (w : Fin 2 → k[X])
    (P : MvPolynomial (Fin 2) k) :
    aeval t (MvPolynomial.aeval w P) = MvPolynomial.aeval (fun j => aeval t (w j)) P := by
  have h : (aeval t).comp (MvPolynomial.aeval w) =
      MvPolynomial.aeval (R := k) (fun j => aeval t (w j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  exact DFunLike.congr_fun h P

/-- A polynomial parametrization with a polynomial left inverse has both
degrees bounded by the degree of any nontrivial plane relation. -/
lemma param_degree (P Q : MvPolynomial (Fin 2) k) (w : Fin 2 → k[X]) (c : k)
    (hP : MvPolynomial.aeval w P = C c) (hQ : MvPolynomial.aeval w Q = X)
    (z : Fin 2 → k) (hz : MvPolynomial.aeval z P ≠ c) (i : Fin 2) :
    (w i).natDegree ≤ P.totalDegree := by
  let j : Fin 2 := if i = 0 then 1 else 0
  have hother (m : Fin 2) (h : m ≠ i) : m = j := by
    fin_cases i <;> fin_cases m <;> simp_all [j]
  let u := w i - C (z i)
  let l : Fin 2 → k[X] := fun m => if m = i then C (z i) else X
  let f := MvPolynomial.aeval l P - C c
  let g := MvPolynomial.aeval l Q
  have hf : f ≠ 0 := by
    intro h
    apply hz
    have e : (fun m => aeval (z j) (l m)) = z := by
      ext m
      by_cases hm : m = i
      · simp [l, hm]
      · dsimp [l]
        rw [if_neg hm, eval_X, hother m hm]
    have b := congrArg (aeval (z j)) (sub_eq_zero.mp h)
    rw [on_line, e, aeval_C, Algebra.algebraMap_self_apply] at b
    exact b
  let r := AdjoinRoot.root u
  let t := aeval r (w j)
  have eqn : (fun m => aeval t (l m)) = (fun m => aeval r (w m)) := by
    ext m
    by_cases hm : m = i
    · subst m
      have hv : aeval r u = 0 := (AdjoinRoot.aeval_eq u).trans AdjoinRoot.mk_self
      unfold u at hv
      rw [map_sub, aeval_C] at hv
      simpa [l] using (sub_eq_zero.mp hv).symm
    · dsimp [l]
      rw [if_neg hm, aeval_X, hother m hm]
  have hft : aeval t f = 0 := by
    unfold f
    rw [map_sub, on_line, eqn, ← on_line, hP, aeval_C, aeval_C, sub_self]
  have hgt : aeval t g = r := by
    unfold g
    rw [on_line, eqn, ← on_line, hQ, aeval_X]
  have h := quotient_bound u f hf t hft g hgt
  unfold u f at h
  rw [natDegree_sub_C, natDegree_sub_C] at h
  apply h.trans (line_degree P l _)
  intro m
  unfold l
  split <;> simp

end Bound

open MvPolynomial

section Necessity
variable {k : Type} [Field k]

/-- Restrict to a vertical line in the target plane. -/
lemma line_derivative (c : k) :
    Function.Semiconj (aeval (R := k) ![Polynomial.C c, Polynomial.X])
      (pderiv 1) Polynomial.derivative := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ ih jh => simp only [map_add, ih, jh]
  | mul_X p j ih =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, ih, Polynomial.derivative_mul]
    fin_cases j <;> simp [pderiv_X]

/-- A left inverse on a fiber bounds the degree in the second variable.
This direction makes no pointwise determinant assumption. -/
lemma inverse_partial [CharZero k] (F G : RegularFunction k (Fin 2) (Fin 2))
    (h : G.comp F = RegularFunction.id k (Fin 2)) (i : Fin 2) (d : ℕ)
    (hd : (F 0).totalDegree ≤ d) : (pderiv 1)^[d+1] (G i) = 0 := by
  apply MvPolynomial.funext
  intro z
  let c := z 0
  let L : Fin 2 → Polynomial k := ![Polynomial.C c, Polynomial.X]
  let w := fun j => aeval L (G j)
  have e {A : Type} [CommRing A] [Algebra k A] (u : Fin 2 → A) (j : Fin 2) :
      aeval (fun m => aeval u (G m)) (F j) = u j := by
    have h' : bind₁ G (F j) = X j := congrFun h j
    rw [← aeval_bind₁, h', aeval_X]
  let u : Fin 2 → k := ![c+1,0]
  have hne : aeval (fun m => aeval u (G m)) (F 0) ≠ c := by
    rw [e]
    change c+1 ≠ c
    simp
  have hb : (w i).natDegree ≤ d :=
    (param_degree (F 0) (F 1) w c (e L 0) (e L 1) _ hne i).trans hd
  have hdif : aeval L ((pderiv 1)^[d+1] (G i)) = 0 := by
    exact ((line_derivative c).iterate_right (d+1) (G i)).trans
      (Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hb))
  have ha := congrArg (Polynomial.aeval (z 1)) hdif
  have hw : (fun j => Polynomial.aeval (z 1) (L j)) = z := by
    funext j
    fin_cases j <;> simp [L, c]
  rw [on_line, hw, aeval_eq_eval, map_zero] at ha
  rw [map_zero]
  exact ha

lemma inverse_order [CharZero k] (F G : RegularFunction k (Fin 2) (Fin 2))
    (h : G.comp F = RegularFunction.id k (Fin 2))
    (h' : F.comp G = RegularFunction.id k (Fin 2))
    (D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
    (h0 : D (F 0) = 0) (h1 : D (F 1) = 1) (d : ℕ)
    (hd : (F 0).totalDegree ≤ d) (i : Fin 2) : D^[d+1] (X i) = 0 := by
  have hi : bind₁ F (G i) = X i := congrFun h' i
  have e : Function.Semiconj (bind₁ F) (pderiv 1) D :=
    fun p => (transfer D F 1 (by intro j; fin_cases j <;> simp [h0, h1, pderiv_X]) p).symm
  rw [← hi, ← e.iterate_right (d+1) (G i), inverse_partial F G h i d hd, map_zero]

end Necessity

/-- The two tests are necessary as well. A polynomial inverse over each number
field forces the bound B = d, even without using the degree of Q or the
premise that some zero exists. -/
lemma converse (h : ∀ (K : Type) [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (F : RegularFunction K (Fin 2) (Fin 2)), IsUnit F.Jacobian.det →
    ∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2)) :
    H1 ∧ H2 := by
  have test (K : Type) [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
      (P Q : MvPolynomial (Fin 2) K) (z : Fin 2 → K) (d : ℕ) :
      let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
        pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0
      D Q = 1 → P.totalDegree ≤ d →
      ∃ n < d, eval z (D^[n+1] (X 0) * D^[n+2] (X 1) -
        D^[n+1] (X 1) * D^[n+2] (X 0)) = 0 := by
    intro D hD hd
    let : CharZero K := Algebra.charZero_of_charZero ℚ K
    have hpos : d ≠ 0 := by
      intro e
      have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (e ▸ hd))
      have hz (i : Fin 2) : pderiv i P = 0 := by rw [he, pderiv_C]
      simp only [D, hz, zero_smul, sub_zero, Derivation.zero_apply] at hD
      exact zero_ne_one hD
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    let F : RegularFunction K (Fin 2) (Fin 2) := ![P,Q]
    have hdet : F.Jacobian.det = 1 := by
      rw [RegularFunction.Jacobian, Matrix.det_fin_two]
      change pderiv 0 P * pderiv 1 Q - pderiv 0 Q * pderiv 1 P = 1
      rw [mul_comm (pderiv 0 Q)]
      exact hD
    obtain ⟨G, hG, hG'⟩ := h K F (hdet.symm ▸ isUnit_one)
    have h0 : D P = 0 := by
      simp only [D, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      ring
    have hi := inverse_order F G hG hG' D h0 hD (n+1) hd
    exact ⟨n, Nat.lt_succ_self n, by rw [hi 1, hi 0, mul_zero, mul_zero, sub_self, map_zero]⟩
  constructor
  · intro K _ _ _ P Q z D hD
    obtain ⟨n,_,hn⟩ := test K P Q z P.totalDegree hD le_rfl
    exact ⟨n,hn⟩
  · intro d
    refine ⟨d, ?_⟩
    intro K _ _ _ P Q z D w hD hd _ _
    exact test K P Q z d hD hd

section Examples

/-- Evaluation of derivatives on the fiber P = 0 at Q = 1. -/
lemma jet_on_line (P Q : MvPolynomial (Fin 2) ℚ) (z : Fin 2 → ℚ)
    (D : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
    (hP : D P = 0) (hQ : D Q = 1) (hz : eval z P = 0) (ht : eval z Q = 1)
    (f : MvPolynomial (Fin 2) ℚ) (n : ℕ) :
    eval z (D^[n] (bind₁ ![P,Q] f)) =
    Polynomial.aeval (1 : ℚ) (Polynomial.derivative^[n]
      (aeval ![Polynomial.C (0 : ℚ), Polynomial.X] f)) := by
  have e : Function.Semiconj (bind₁ ![P,Q]) (pderiv 1) D :=
    fun p => (transfer D ![P,Q] 1 (by intro j; fin_cases j <;> simp [hP,hQ,pderiv_X]) p).symm
  have eq : (fun j : Fin 2 =>
      Polynomial.aeval (1 : ℚ) (![Polynomial.C (0 : ℚ), Polynomial.X] j)) =
      (fun j => aeval z (![P,Q] j)) := by
    funext j
    fin_cases j <;> simp [aeval_eq_eval, hz, ht]
  rw [← e.iterate_right n f, ← (line_derivative (0 : ℚ)).iterate_right n f, on_line,
    eq, ← aeval_bind₁, aeval_eq_eval]

lemma jet_power (m r : ℕ) :
    Polynomial.aeval (1 : ℚ) (Polynomial.derivative^[r] (Polynomial.X ^ m : Polynomial ℚ)) =
      (m.descFactorial r : ℚ) := by
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, map_mul, map_pow,
    Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self_apply, one_pow, mul_one]

lemma first_zero (m r : ℕ) (hr : 0 < r) :
    (m.descFactorial r : ℚ) *
        ((Nat.descFactorial 1 (r+1) : ℚ) - ((2*m).descFactorial (r+1) : ℚ)) -
      ((Nat.descFactorial 1 r : ℚ) - ((2*m).descFactorial r : ℚ)) *
        (m.descFactorial (r+1) : ℚ) = 0 ↔ m < r := by
  by_cases h : m < r
  · simp [h, Nat.descFactorial_of_lt h]
  have h₁ := Nat.descFactorial_pos.mpr (show r ≤ m by omega)
  have h₂ := Nat.descFactorial_pos.mpr (show r ≤ 2*m by omega)
  have e : 2*m-r = m+(m-r) := by omega
  rw [Nat.descFactorial_of_lt (show 1 < r+1 by omega),
    Nat.descFactorial_succ (2*m) r, Nat.descFactorial_succ m r, e]
  push_cast
  have he : 0 < (m.descFactorial r : ℚ) *
      ((m : ℚ) * ((2*m).descFactorial r : ℚ) +
        (↑(m-r) : ℚ) * (Nat.descFactorial 1 r : ℚ)) := by
    have hm : 0 < m := by omega
    positivity
  constructor
  · intro hz
    exfalso
    apply ne_of_gt he
    linear_combination -hz
  · exact fun h' => (h h').elim

end Examples

/-- For inputs of degree at most 2m the first zero can occur as late as
order m+1. The example is the composition of two elementary shears
Q = y + x² and P = x - Q^m, evaluated at the point (1,0). -/
lemma delayed_zero (m : ℕ) (hm : 0 < m) :
    ∃ (P Q : MvPolynomial (Fin 2) ℚ) (z : Fin 2 → ℚ),
      let D : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
        pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0
      D Q = 1 ∧ P.totalDegree ≤ 2*m ∧ Q.totalDegree ≤ 2*m ∧
      ∀ n : ℕ, eval z (D^[n+1] (X 0) * D^[n+2] (X 1) -
        D^[n+1] (X 1) * D^[n+2] (X 0)) = 0 ↔ m ≤ n := by
  let Q : MvPolynomial (Fin 2) ℚ := X 1 + X 0 ^ 2
  let P := X 0 - Q ^ m
  let z : Fin 2 → ℚ := ![1,0]
  refine ⟨P,Q,z,?_⟩
  intro D
  have hQ : D Q = 1 := by
    simp only [D, P, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, map_sub,
      pderiv_pow]
    simp [Q, pderiv_X]
  have hP : D P = 0 := by
    simp only [D, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    ring
  have ht : eval z Q = 1 := by simp [Q,z]
  have hz : eval z P = 0 := by simp [P,ht,z,Q]
  have deg : Q.totalDegree ≤ 2 := by
    apply (totalDegree_add _ _).trans
    apply max_le
    · simp
    · exact (totalDegree_pow _ _).trans (by simp)
  refine ⟨hQ, ?_, by omega, ?_⟩
  · apply (totalDegree_sub _ _).trans
    apply max_le
    · rw [totalDegree_X]
      omega
    · exact (totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left m deg).trans (le_of_eq (Nat.mul_comm m 2)))
  let u : MvPolynomial (Fin 2) ℚ := X 0 + X 1 ^ m
  let v := X 1 - u ^ 2
  have hu : bind₁ ![P,Q] u = X 0 := by simp [u,P]
  have hv : bind₁ ![P,Q] v = X 1 := by simp [v,hu,Q]
  let l : Fin 2 → Polynomial ℚ := ![Polynomial.C (0 : ℚ), Polynomial.X]
  have hu' : aeval l u = Polynomial.X ^ m := by simp [l,u]
  have hv' : aeval l v = Polynomial.X ^ 1 - Polynomial.X ^ (2*m) := by
    rw [show v = X 1 - u ^ 2 from rfl, map_sub, map_pow, hu', aeval_X, pow_one,
      Nat.mul_comm 2 m, pow_mul]
    rfl
  have hx (n : ℕ) : eval z (D^[n] (X 0)) = (m.descFactorial n : ℚ) := by
    have b := jet_on_line P Q z D hP hQ hz ht u n
    rw [hu, hu', jet_power] at b
    exact b
  have hy (n : ℕ) : eval z (D^[n] (X 1)) =
      (Nat.descFactorial 1 n : ℚ) - ((2*m).descFactorial n : ℚ) := by
    have b := jet_on_line P Q z D hP hQ hz ht v n
    rw [hv, hv', Polynomial.iterate_derivative_sub, map_sub, jet_power, jet_power] at b
    exact b
  intro n
  rw [map_sub, map_mul, map_mul, hx, hx, hy, hy]
  exact (first_zero m (n+1) (Nat.succ_pos n)).trans Nat.lt_succ_iff

theorem main : H1 → H2 → type_of% @JacobianConjecture.jacobian_conjecture_two_variables := by
  intro h1 h2 k _ _ F hJ
  obtain ⟨c,hc,heq⟩ := (JacobianConjecture.sanity_check_condition_1 F).mp hJ
  rw [RegularFunction.Jacobian, Matrix.det_fin_two] at heq
  simp only [Matrix.of_apply] at heq
  let B := fun p : MvPolynomial (Fin 2) k =>
    (pderiv 0 p • pderiv 1 - pderiv 1 p • pderiv 0 :
      Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
  let r := C (-c⁻¹) * F 1
  let s := C c⁻¹ * F 0
  have hunit : C c⁻¹ * C c = (1 : MvPolynomial (Fin 2) k) := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have hr : B r (F 0) = 1 := by
    simp only [B, r, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, pderiv_C_mul]
    rw [map_neg]
    linear_combination C c⁻¹ * heq + hunit
  have hs : B s (F 1) = 1 := by
    simp only [B, s, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, pderiv_C_mul]
    linear_combination C c⁻¹ * heq + hunit
  apply inverse_of_stops (B r) (B s) F hJ hr _ _ hs
  · exact stops_for_slice B (fun _ => rfl) h1 h2 r (F 0) hr
  · exact stops_for_slice B (fun _ => rfl) h1 h2 s (F 1) hs
  · simp only [B, r, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, pderiv_C_mul]
    ring
  · simp only [B, s, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, pderiv_C_mul]
    ring

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R3
