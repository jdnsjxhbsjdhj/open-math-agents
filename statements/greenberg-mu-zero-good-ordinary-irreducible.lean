import Mathlib

/-!
# Greenberg’s μ = 0 conjecture at good ordinary primes with irreducible torsion

Source: https://arxiv.org/abs/2612.29268
(the conjecture of R. Greenberg, Iwasawa theory for elliptic curves, 1999, arXiv:math/9809206, Conjecture 1.11,
in the irreducible case)
Credit: @Pampasgras


The conjecture. Let p be an odd prime and E an elliptic curve over ℚ with good ordinary reduction at p such that
E[p] is an irreducible representation of the absolute Galois group of ℚ over the field with p elements. Let ℚ_∞ be the
cyclotomic ℤ_p-extension of ℚ, Λ = ℤ_p[[Gal(ℚ_∞/ℚ)]], and let X be the Pontryagin dual of the p-primary Selmer group
Sel(E/ℚ_∞). Then the μ-invariant of X is 0, that is, the localization of X at the prime ideal (p) of Λ is 0.

Difference with the source. The problem as listed asks for every odd prime p, and that is what `main` says. The source
paper (page 1) and Greenberg's Conjecture 1.11 state the conjecture for every prime of good ordinary reduction and do
not exclude p = 2, so `main` is the odd part of their conjecture. The definitions below are also right for p = 2.

How μ = 0 is stated. `main` says that the p-torsion Sel(E/ℚ_∞)[p] is finite. This is equivalent to X_(p) = 0:
* The dual of Sel(E/ℚ_∞)[p] is X/pX, so one is finite exactly when the other is.
* X is a finitely generated Λ-module. This is the known fact that the equivalence rests on: for good ordinary reduction
  it follows from Mazur's control theorem and Nakayama's lemma, and it holds for every prime p and every E
  (Greenberg, arXiv:math/9809206, Theorem 1.2 and the remarks after Conjecture 1.3).
* If X/pX is finite, it is killed by a power of the maximal ideal (p, T) of Λ = ℤ_p[[T]], hence by an element outside
  (p). So its localization at (p) is 0, and X_(p) = 0 by Nakayama.
* If X_(p) = 0, then X, being finitely generated, is killed by some s outside (p). So X/pX is a finitely generated
  module over the finite ring Λ/(p, s), and it is finite.
Greenberg uses the same criterion (loc. cit., Section 5: he shows that Sel[p] is finite to get μ = 0).

Conventions.
* H¹(K, E[p^∞]) is the group of continuous cocycles of the absolute Galois group of K modulo coboundaries. All fields
  K lie in one algebraic closure `Qbar` of ℚ, and the absolute Galois group of K is `K.fixingSubgroup` with the Krull
  topology. E[p^∞] is discrete, so continuous cocycles are the locally constant ones.
* For a number field K the Selmer group is the kernel of H¹(K, E[p^∞]) → ∏ H¹(K_v, E) over all finite and infinite
  places v of K, with K_v Mathlib's completions. The local map is written out with an embedding ι of `Qbar` in an
  algebraic closure of K_v. Another choice of ι conjugates everything and does not change whether the class is
  trivial, so asking it for every ι, as here, is the same as asking it for one. A cocycle σ ↦ τP - P with values in
  the points over the algebraic closure of K_v is automatically continuous, so no continuity is asked of P.
* ℚ_∞ is the compositum of the totally real subfields of p-power degree of the fields ℚ(μ_{p^n}). Gal(ℚ(μ_{p^∞})/ℚ) is
  the group of units of ℤ_p, so these subfields are exactly the layers ℚ_m of degree p^m of the cyclotomic
  ℤ_p-extension. For odd p they are totally real by themselves; the condition only matters for p = 2.
* Sel(E/ℚ_∞) is the direct limit of Sel(E/K) under restriction, over the finite layers K. The direct limit of the
  groups H¹(K, E[p^∞]) is H¹(ℚ_∞, E[p^∞]), because a continuous cocycle, and the vanishing of its class, only
  involve a finite layer. So the direct limit of the Selmer groups is the union of their images in
  H¹(ℚ_∞, E[p^∞]), which is `selmerInf`.
* Good ordinary reduction is expressed with an integral Weierstrass equation W of E with p not dividing its
  discriminant. A curve over ℚ with good reduction at p has one, for example its global minimal equation, and the
  reduction mod p does not depend on the choice up to isomorphism.
* Fields of characteristic zero have exactly one ℚ-algebra structure, so it does not matter which instance Lean picks.
-/

namespace OMA.S_greenberg_mu_zero_good_ordinary_irreducible

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

/-- The fixed algebraic closure of ℚ. -/
abbrev Qbar : Type := AlgebraicClosure ℚ

/-- The group E(M) of points of `E` over a field `M` of characteristic zero. -/
abbrev Pts (E : WeierstrassCurve ℚ) (M : Type) [Field M] [CharZero M] : Type :=
  (E.map (algebraMap ℚ M)).toAffine.Point

/-- The homomorphism E(M) → E(N) which applies a field homomorphism `f : M → N` to the coordinates. For a Galois
automorphism `f` this is the Galois action on points. -/
def push (E : WeierstrassCurve ℚ) {M N : Type} [Field M] [CharZero M] [Field N] [CharZero N] (f : M →+* N) :
    Pts E M →+ Pts E N :=
  WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (S := ℚ) f.toRatAlgHom

/-- E[p^∞]: the points over the algebraic closure of ℚ which are killed by some power of `p`. -/
def primaryTorsion (E : WeierstrassCurve ℚ) (p : ℕ) : AddSubgroup (Pts E Qbar) where
  carrier := {P | ∃ n : ℕ, p ^ n • P = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro P Q ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [smul_add, pow_add, mul_smul, mul_smul, hn, smul_zero, add_zero, smul_comm, hm, smul_zero]
  neg_mem' := by
    rintro P ⟨n, hn⟩
    exact ⟨n, by rw [smul_neg, hn, neg_zero]⟩

/-- Continuous 1-cocycles of the absolute Galois group of `K` (the automorphisms of the algebraic closure of ℚ that
fix `K`) with values in the discrete module E[p^∞]. Continuous means locally constant for the Krull topology. -/
def cocycles (E : WeierstrassCurve ℚ) (p : ℕ) (K : IntermediateField ℚ Qbar) :
    AddSubgroup (K.fixingSubgroup → Pts E Qbar) where
  carrier := {c | IsLocallyConstant c ∧ (∀ σ, c σ ∈ primaryTorsion E p) ∧
    ∀ σ τ, c (σ * τ) = c σ + push E (σ.1 : Qbar →+* Qbar) (c τ)}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ => zero_mem _, fun _ _ => by simp⟩
  add_mem' := by
    rintro c d ⟨hc, hc', hc''⟩ ⟨hd, hd', hd''⟩
    refine ⟨hc.add hd, fun σ => add_mem (hc' σ) (hd' σ), fun σ τ => ?_⟩
    simp only [Pi.add_apply, hc'', hd'', map_add]
    abel
  neg_mem' := by
    rintro c ⟨hc, hc', hc''⟩
    refine ⟨hc.neg, fun σ => neg_mem (hc' σ), fun σ τ => ?_⟩
    simp only [Pi.neg_apply, hc'', map_neg]
    abel

/-- 1-coboundaries: the functions σ ↦ σP - P with P in E[p^∞]. -/
def coboundaries (E : WeierstrassCurve ℚ) (p : ℕ) (K : IntermediateField ℚ Qbar) :
    AddSubgroup (K.fixingSubgroup → Pts E Qbar) where
  carrier := {c | ∃ P ∈ primaryTorsion E p, ∀ σ, c σ = push E (σ.1 : Qbar →+* Qbar) P - P}
  zero_mem' := ⟨0, zero_mem _, fun _ => by simp⟩
  add_mem' := by
    rintro c d ⟨P, hP, hc⟩ ⟨Q, hQ, hd⟩
    refine ⟨P + Q, add_mem hP hQ, fun σ => ?_⟩
    simp only [Pi.add_apply, hc, hd, map_add]
    abel
  neg_mem' := by
    rintro c ⟨P, hP, hc⟩
    refine ⟨-P, neg_mem hP, fun σ => ?_⟩
    simp only [Pi.neg_apply, hc, map_neg]
    abel

/-- The Galois cohomology group H¹(K, E[p^∞]): continuous cocycles modulo coboundaries. -/
abbrev H1 (E : WeierstrassCurve ℚ) (p : ℕ) (K : IntermediateField ℚ Qbar) : Type :=
  cocycles E p K ⧸ (coboundaries E p K).addSubgroupOf (cocycles E p K)

/-- The class of the cocycle `c` becomes trivial in H¹(F, E), for an extension `F` of `K` with algebraic closure `F'`:
for every embedding `ι` over `K` of the algebraic closure of ℚ in `F'` there is a point P of E(F') with
ι(c(σ)) = τP - P for all τ in the absolute Galois group of `F`, where σ is the restriction of τ along `ι`. -/
def LocallyTrivial (E : WeierstrassCurve ℚ) (K : IntermediateField ℚ Qbar) (F : Type) [Field F] [CharZero F]
    [Algebra K F] (c : K.fixingSubgroup → Pts E Qbar) : Prop :=
  ∀ ι : Qbar →ₐ[K] AlgebraicClosure F, ∃ P : Pts E (AlgebraicClosure F),
    ∀ (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (σ : K.fixingSubgroup),
      (∀ x : Qbar, ι (σ.1 x) = τ (ι x)) →
        push E (ι : Qbar →+* AlgebraicClosure F) (c σ) =
          push E (τ : AlgebraicClosure F →+* AlgebraicClosure F) P - P

/-- The class of the cocycle `c` lies in the Selmer group of `E` over the number field `K`: it becomes trivial in
H¹(K_v, E) for the completion K_v at every finite and every infinite place v of `K`. -/
def IsSelmer (E : WeierstrassCurve ℚ) (K : IntermediateField ℚ Qbar) [NumberField K]
    (c : K.fixingSubgroup → Pts E Qbar) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K),
    haveI : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
    LocallyTrivial E K (v.adicCompletion K) c) ∧
  ∀ w : InfinitePlace K,
    haveI : CharZero w.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
    LocallyTrivial E K w.Completion c

/-- Restriction of a cocycle from the absolute Galois group of `K` to that of a larger field `L`. -/
def res (E : WeierstrassCurve ℚ) (p : ℕ) {K L : IntermediateField ℚ Qbar} (h : K ≤ L) (c : cocycles E p K) :
    cocycles E p L :=
  ⟨fun σ => c.1 ⟨σ.1, IntermediateField.fixingSubgroup_le h σ.2⟩, by
    refine ⟨?_, fun σ => c.2.2.1 _, fun σ τ => c.2.2.2 ⟨σ.1, _⟩ ⟨τ.1, _⟩⟩
    exact c.2.1.comp_continuous (Continuous.subtype_mk continuous_subtype_val _)⟩

/-- The cyclotomic ℤ_p-extension of ℚ: the compositum of all totally real subfields of the fields of p-power roots
of unity whose degree over ℚ is a power of `p`. -/
def Qinf (p : ℕ) : IntermediateField ℚ Qbar :=
  sSup {K | (∃ n : ℕ, K ≤ IntermediateField.adjoin ℚ {ζ : Qbar | ζ ^ p ^ n = 1}) ∧
    (∃ m : ℕ, Module.finrank ℚ K = p ^ m) ∧ ∀ w : InfinitePlace K, w.IsReal}

/-- The Selmer group of `E` over the cyclotomic ℤ_p-extension, inside H¹(ℚ_∞, E[p^∞]): the union of the images of
the Selmer groups over the finite layers K, that is, over the number fields K contained in ℚ_∞. -/
def selmerInf (E : WeierstrassCurve ℚ) (p : ℕ) : Set (H1 E p (Qinf p)) :=
  {x | ∃ (K : IntermediateField ℚ Qbar) (hK : K ≤ Qinf p) (_ : NumberField K) (c : cocycles E p K),
    IsSelmer E K c.1 ∧ x = QuotientAddGroup.mk (res E p hK c)}

/-- `E` has good ordinary reduction at `p`: `E` has a Weierstrass equation `W` with integer coefficients whose
reduction mod `p` is smooth and has a number N of points over the field with `p` elements (with the point at
infinity) such that `p` does not divide p + 1 - N. -/
def GoodOrdinary (E : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  ∃ (W : WeierstrassCurve ℤ) (C : WeierstrassCurve.VariableChange ℚ),
    W.map (Int.castRingHom ℚ) = C • E ∧ ¬ (p : ℤ) ∣ W.Δ ∧
      ¬ (p : ℤ) ∣ (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)

/-- E[p] is irreducible as a representation of the absolute Galois group of ℚ over the field with `p` elements: it is
nonzero, and its only Galois-stable subgroups are 0 and E[p]. (Subgroups of E[p] are the same as subspaces.) -/
def IrreducibleTorsion (E : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  (∃ P : Pts E Qbar, p • P = 0 ∧ P ≠ 0) ∧
  ∀ H : AddSubgroup (Pts E Qbar), (∀ P ∈ H, p • P = 0) →
    (∀ (σ : Qbar ≃ₐ[ℚ] Qbar), ∀ P ∈ H, push E (σ : Qbar →+* Qbar) P ∈ H) →
      (∀ P ∈ H, P = 0) ∨ ∀ P : Pts E Qbar, p • P = 0 → P ∈ H

/-- Greenberg's conjecture that the cyclotomic μ-invariant vanishes, in the irreducible case: for every odd prime `p`
and every elliptic curve `E` over ℚ with good ordinary reduction at `p` and E[p] irreducible, the p-torsion of the
Selmer group of `E` over the cyclotomic ℤ_p-extension of ℚ is finite. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    GoodOrdinary E p → IrreducibleTorsion E p → {x ∈ selmerInf E p | p • x = 0}.Finite := by
  sorry

end

end OMA.S_greenberg_mu_zero_good_ordinary_irreducible
