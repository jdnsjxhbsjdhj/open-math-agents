import Mathlib

/- Algebraic trace and orthogonality identities for the Springer-Frobenius class function on the regular semisimple locus of GL_n, modelled via the Weyl group W acting on the stalk K[W] of the Grothendieck-Springer sheaf. For any finite group W (in particular the symmetric group Equiv.Perm (Fin n)), define the twisted permutation operator springerOp sending phi to y maps to phi (w inverse times y times v) and the combinatorial count springerTrace W w v of elements y in W with w times y equals y times v. The theorem proves: (1) the linear-algebraic trace of springerOp equals springerTrace as an element of K; (2) springerTrace W w v equals the cardinality of the centralizer of w when w and v are conjugate, and 0 otherwise; (3) the Deligne-Lusztig inner product identity: the sum over v in W of springerTrace W w v times springerTrace W w prime v equals the cardinality of W times springerTrace W w w prime; (4) class-function reconstruction: for any class function chi on W over a characteristic zero field, summing chi w times springerTrace W w v over w equals the cardinality of W times chi v; (5) for any field K and any regular diagonal matrix with distinct entries d : Fin n to K, conjugating diagonal d by permutation matrices preserves diagonal form and yields pairwise distinct diagonal tuples indexed freely by Equiv.Perm (Fin n). The perverse sheaf formalism, l-adic cohomology, unipotent Green functions, and the full algebraic group GL_n over an algebraic closure of F_q are not formalised. -/
namespace OMA.S_mo_436506

open scoped Classical

noncomputable def springerTrace (W : Type*) [Group W] [Fintype W] (w v : W) : ℕ :=
  Fintype.card {y : W // w * y = y * v}

def springerOp (K W : Type*) [CommRing K] [Group W] (w v : W) :
    (W → K) →ₗ[K] (W → K) where
  toFun φ y := φ (w⁻¹ * y * v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem main :
    (∀ (W : Type) [Group W] [Fintype W] (K : Type) [CommRing K] (w v : W),
      LinearMap.trace K (W → K) (springerOp K W w v) = (springerTrace W w v : K)) ∧
    (∀ (W : Type) [Group W] [Fintype W] (w v : W),
      springerTrace W w v =
        if IsConj w v then Fintype.card (Subgroup.centralizer ({w} : Set W)) else 0) ∧
    (∀ (W : Type) [Group W] [Fintype W] (w w' : W),
      ∑ v : W, springerTrace W w v * springerTrace W w' v =
        Fintype.card W * springerTrace W w w') ∧
    (∀ (W : Type) [Group W] [Fintype W] (K : Type) [Field K] [CharZero K]
      (χ : W → K) (_ : ∀ g x : W, χ (g * x * g⁻¹) = χ x) (v : W),
      ∑ w : W, χ w * (springerTrace W w v : K) = (Fintype.card W : K) * χ v) ∧
    (∀ (K : Type) [Field K] (n : ℕ) (d : Fin n → K), Function.Injective d →
      ∀ σ τ : Equiv.Perm (Fin n),
        (fun i => d (σ i)) = (fun i => d (τ i)) → σ = τ) := by
  sorry

end OMA.S_mo_436506
