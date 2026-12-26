import Mathlib

/-!
# Descent for derived mapping spaces and for the relative spectrum

Source: https://mathoverflow.net/questions/295637

For a complex L of quasi-coherent sheaves on S, the linear stack of L sends Spec A over S to the mapping space Map_A(L, A), and for a cdga F the
relative spectrum sends it to Map_cdga(F, A). The post asks why these presheaves satisfy descent, first of all for linear stacks, and points out
that connectivity of F is a problem.

The theorem proves descent for the linear stack along an arbitrary faithfully flat map A -> B of rings, with no bound on the cohomology of L.
The Cech nerve of A -> B with coefficients in an A-module N is the Amitsur complex N (x) B -> N (x) B (x) B -> ..., and Aug below is this complex augmented
by N in degree 0.

1. The augmented complex is exact (the map after dT n is dT (n+1), which is next applied to dT n by definition).
2. If L is a K-projective complex of A-modules (every unbounded complex has a K-projective resolution, and Map_A(L, -) is computed by such a resolution),
then every map from L to any shift of Aug is homotopic to zero. As Aug is up to a shift the cone of the map from N to its Cech complex, this
says that Map_A(L, N) -> Tot Map_A(L, N (x) B^(x)(p+1)) is an equivalence, in all degrees; for N = A the terms on the right are the mapping spaces
Map(L (x) B^(p+1), B^(p+1)) over the terms B^(p+1) of the Cech nerve, by adjunction. For F = Sym(L) this is descent for Spec F, with no connectivity assumption;
a general cofibrant F is a colimit of such algebras, and Map(-, A) turns colimits into limits, which preserve descent.
3. The underived statement for an arbitrary commutative algebra F: an algebra map from F to B whose two pullbacks to B (x) B agree comes from a unique
algebra map from F to A.
-/

open CategoryTheory TensorProduct

namespace OMA.S_mo_295637

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B] (N : ModuleCat.{0} A)

/-- T 0 = N and T (n+1) = T n (x) B, so T n is the tensor product of N with n copies of B. -/
noncomputable def T : ℕ → ModuleCat.{0} A
  | 0 => N
  | n + 1 => ModuleCat.of A (T n ⊗[A] B)

/-- One step of the alternating sum: given d on M, the map x (x) b -> d x (x) b + e x (x) b (x) 1 on M (x) B. -/
noncomputable def next {M : Type} [AddCommGroup M] [Module A M] (e : A) (d : M →ₗ[A] M ⊗[A] B) : M ⊗[A] B →ₗ[A] (M ⊗[A] B) ⊗[A] B :=
  d.rTensor B + e • (TensorProduct.mk A (M ⊗[A] B) B).flip 1

/-- The alternating sum of the maps T n -> T (n+1) = T n (x) B inserting 1 in one of the n + 1 possible places:
d x = x (x) 1 for n = 0, and d (x (x) b) = d x (x) b + (-1)^(n+1) x (x) b (x) 1. -/
noncomputable def dT : ∀ n, T B N n →ₗ[A] (T B N n) ⊗[A] B
  | 0 => (TensorProduct.mk A N B).flip 1
  | n + 1 => next B ((-1 : A) ^ (n + 1)) (dT n)

/-- The augmented Amitsur complex N -> N (x) B -> N (x) B (x) B -> ... with N in degree 0, as a complex indexed by the integers. -/
noncomputable def Aug : CochainComplex (ModuleCat.{0} A) ℤ :=
  (CochainComplex.of (T B N) (fun n => (ModuleCat.ofHom (dT B N n) : T B N n ⟶ ModuleCat.of A (T B N n ⊗[A] B))) (by
    have base : ∀ (M : Type) [AddCommGroup M] [Module A M],
        next B ((-1 : A) ^ (0 + 1)) ((TensorProduct.mk A M B).flip 1) ∘ₗ (TensorProduct.mk A M B).flip 1 = 0 := by
      intro M _ _
      refine LinearMap.ext fun x => ?_
      show (x ⊗ₜ[A] (1 : B)) ⊗ₜ[A] (1 : B) + (-1 : A) ^ (0 + 1) • ((x ⊗ₜ[A] (1 : B)) ⊗ₜ[A] (1 : B)) = 0
      module
    have step : ∀ (M : Type) [AddCommGroup M] [Module A M] (e : A) (d : M →ₗ[A] M ⊗[A] B), next B e d ∘ₗ d = 0 →
        next B (e * -1) (next B e d) ∘ₗ next B e d = 0 := by
      intro M _ _ e d h
      refine TensorProduct.ext' fun x b => ?_
      have h' : next B e d (d x) = 0 := LinearMap.congr_fun h x
      show next B (e * -1) (next B e d) ((d x) ⊗ₜ[A] b + e • ((x ⊗ₜ[A] b) ⊗ₜ[A] (1 : B))) = 0
      rw [map_add, map_smul]
      show (next B e d (d x)) ⊗ₜ[A] b + (e * -1) • (((d x) ⊗ₜ[A] b) ⊗ₜ[A] (1 : B)) +
        e • (((d x) ⊗ₜ[A] b + e • ((x ⊗ₜ[A] b) ⊗ₜ[A] (1 : B))) ⊗ₜ[A] (1 : B) +
          (e * -1) • (((x ⊗ₜ[A] b) ⊗ₜ[A] (1 : B)) ⊗ₜ[A] (1 : B))) = 0
      rw [h', TensorProduct.zero_tmul, TensorProduct.add_tmul, ← TensorProduct.smul_tmul']
      module
    have key : ∀ n, next B ((-1 : A) ^ (n + 1)) (dT B N n) ∘ₗ dT B N n = 0 := by
      intro n
      induction n with
      | zero => exact base N
      | succ n ih =>
        have h := step (T B N n) _ (dT B N n) ih
        rw [← pow_succ] at h
        exact h
    intro n
    exact congrArg ModuleCat.ofHom (key n))).extend ComplexShape.embeddingUpNat

theorem main :
    ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B],
      (∀ N : ModuleCat.{0} A, Function.Injective (dT B N 0) ∧ ∀ n, Function.Exact (dT B N n) (next B ((-1 : A) ^ (n + 1)) (dT B N n))) ∧
      (∀ (N : ModuleCat.{0} A) (L : CochainComplex (ModuleCat.{0} A) ℤ) [L.IsKProjective] (n : ℤ) (f : L ⟶ (Aug B N)⟦n⟧),
        Nonempty (Homotopy f 0)) ∧
      ∀ (F : Type) [CommRing F] [Algebra A F] (φ : F →ₐ[A] B), (∀ x, φ x ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] φ x) →
        ∃! ψ : F →ₐ[A] A, ∀ x, algebraMap A B (ψ x) = φ x := by
  sorry

end OMA.S_mo_295637
