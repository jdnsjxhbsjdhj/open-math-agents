import Mathlib

/-!
# A dimension condition on the cohomology of a homogeneous space

Source: https://mathoverflow.net/questions/231379

Let `G` be a compact connected Lie group and `K ≤ G` a closed connected subgroup, with maximal
tori `T_K ≤ T_G` and image `A = im(H^*(BK; ℚ) → H^*(G/K; ℚ))` of the homomorphism induced by the
classifying map `G/K → BK` of the principal `K`-bundle `G → G/K`. Realizing `G` and `K` faithfully
as compact connected subgroups of `U(N)` (via the Peter-Weyl theorem and Cartan's closed-subgroup
theorem), identifying `H^*(BG; ℚ)` and `H^*(BK; ℚ)` with Weyl-invariant polynomial algebras via
Borel's theorem, and computing `H^*(G/K; ℚ)` and `A` via the Cartan model, the problem asks
whether the dimension identity
`dim_ℚ H^*(G/K; ℚ) = (dim_ℚ A) · 2^(rk G - rk K)`
holds in general.
-/

namespace OMA.S_mo_231379

/-- A subgroup of the unitary group `U(N)` is compact and connected, hence (by Cartan's
closed-subgroup theorem and the Peter-Weyl theorem) realizes a compact connected Lie group. -/
def IsCompactConnectedSubgroup {N : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)) : Prop :=
  IsCompact (H : Set (Matrix.unitaryGroup (Fin N) ℂ)) ∧
    IsConnected (H : Set (Matrix.unitaryGroup (Fin N) ℂ))

/-- A subgroup is commutative when all pairs of its elements commute. -/
def IsCommutativeSubgroup {α : Type*} [Group α] (H : Subgroup α) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x * y = y * x

/-- A maximal torus `T` of a compact connected Lie group `G ≤ U(N)`: a maximal compact
connected commutative subgroup of `G`. -/
def IsMaximalTorus {N : ℕ}
    (G T : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)) : Prop :=
  T ≤ G ∧ IsCompactConnectedSubgroup T ∧ IsCommutativeSubgroup T ∧
    ∀ T' : Subgroup (Matrix.unitaryGroup (Fin N) ℂ),
      T ≤ T' → T' ≤ G → IsCompactConnectedSubgroup T' →
        IsCommutativeSubgroup T' → T' = T

/-- The additive lattice `X^*(T) = Hom_cts(T, S¹)` of continuous circle characters of a
torus `T ≤ U(N)`, canonically identified with `H²(BT; ℤ)`. -/
abbrev CharLattice {N : ℕ} (T : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)) : Type :=
  Additive (↥T →ₜ* Circle)

/-- Pullback of additive continuous circle character lattices along a continuous group
homomorphism. -/
noncomputable def precompCharLattice {A B : Type*} [TopologicalSpace A] [Group A]
    [TopologicalSpace B] [Group B] (φ : A →ₜ* B) :
    Additive (B →ₜ* Circle) →+ Additive (A →ₜ* Circle) where
  toFun χ := Additive.ofMul ((Additive.toMul χ).comp φ)
  map_zero' := ContinuousMonoidHom.ext fun _ => rfl
  map_add' _ _ := ContinuousMonoidHom.ext fun _ => rfl

/-- The rational character space `ℚ ⊗_ℤ X^*(T) ≅ H²(BT; ℚ)` of a torus `T ≤ U(N)`. -/
abbrev charSpace {N : ℕ} (T : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)) : Type :=
  TensorProduct ℤ ℚ (CharLattice T)

/-- The rank `dim_ℚ (ℚ ⊗_ℤ X^*(T))` of a torus `T ≤ U(N)`, equal to `rk G` when `T` is a
maximal torus of `G`. -/
noncomputable def torusRank {N : ℕ}
    (T : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)) : ℕ :=
  Module.finrank ℚ (charSpace T)

/-- Functorial `ℚ`-algebra map on `SymmetricAlgebra ℚ` induced by a `ℚ`-linear map. -/
noncomputable def symMap {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (φ : V →ₗ[ℚ] W) :
    SymmetricAlgebra ℚ V →ₐ[ℚ] SymmetricAlgebra ℚ W :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι ℚ W ∘ₗ φ)

/-- Restriction homomorphism `H^*(BT_G; ℚ) → H^*(BT_K; ℚ)` on symmetric algebras induced by
an inclusion of tori `T_K ≤ T_G`. -/
noncomputable def restrictTorusCohomology {N : ℕ}
    {T_K T_G : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)} (hTK : T_K ≤ T_G) :
    SymmetricAlgebra ℚ (charSpace T_G) →ₐ[ℚ] SymmetricAlgebra ℚ (charSpace T_K) :=
  symMap ((precompCharLattice
    ⟨Subgroup.inclusion hTK, continuous_inclusion hTK⟩).toIntLinearMap.baseChange ℚ)

/-- Conjugation automorphism of `T` induced by an element `g ∈ U(N)` normalizing `T`. -/
noncomputable def conjTorus {N : ℕ} (T : Subgroup (Matrix.unitaryGroup (Fin N) ℂ))
    (g : Matrix.unitaryGroup (Fin N) ℂ)
    (hg : ∀ t : Matrix.unitaryGroup (Fin N) ℂ, t ∈ T → g * t * g⁻¹ ∈ T) :
    ↥T →ₜ* ↥T where
  toMonoidHom :=
    (((MulAut.conj g).toMonoidHom.comp T.subtype).codRestrict T) fun t => hg t.1 t.2
  continuous_toFun := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    fun t => hg t.1 t.2

/-- Induced `ℚ`-algebra endomorphism of `H^*(BT; ℚ) = Sym_ℚ(ℚ ⊗_ℤ X^*(T))` from an element
`g` normalizing `T`. -/
noncomputable def conjTorusCohomology {N : ℕ}
    (T : Subgroup (Matrix.unitaryGroup (Fin N) ℂ))
    (g : Matrix.unitaryGroup (Fin N) ℂ)
    (hg : ∀ t : Matrix.unitaryGroup (Fin N) ℂ, t ∈ T → g * t * g⁻¹ ∈ T) :
    SymmetricAlgebra ℚ (charSpace T) →ₐ[ℚ] SymmetricAlgebra ℚ (charSpace T) :=
  symMap ((precompCharLattice (conjTorus T g hg)).toIntLinearMap.baseChange ℚ)

/-- The Weyl-invariant subalgebra `H^*(BT; ℚ)^{W(G, T)}`, canonically isomorphic to the
rational classifying-space cohomology `H^*(BG; ℚ)` by Borel's theorem (with `Sym^d` in
cohomological degree `2d`). -/
noncomputable def classifyingCohomology {N : ℕ}
    (G T : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)) :
    Subalgebra ℚ (SymmetricAlgebra ℚ (charSpace T)) where
  carrier := {a | ∀ g ∈ G,
    ∀ hg : ∀ t : Matrix.unitaryGroup (Fin N) ℂ, t ∈ T → g * t * g⁻¹ ∈ T,
      conjTorusCohomology T g hg a = a}
  mul_mem' ha hb g hgG hg :=
    ((conjTorusCohomology T g hg).map_mul _ _).trans
      (congrArg₂ (· * ·) (ha g hgG hg) (hb g hgG hg))
  add_mem' ha hb g hgG hg :=
    ((conjTorusCohomology T g hg).map_add _ _).trans
      (congrArg₂ (· + ·) (ha g hgG hg) (hb g hgG hg))
  algebraMap_mem' r g _ hg := (conjTorusCohomology T g hg).commutes r

/-- The degree-`d` homogeneous subspace `Sym^d_ℚ(V)` of `SymmetricAlgebra ℚ V`
(cohomological degree `2d`). -/
def symHomogeneous (V : Type*) [AddCommGroup V] [Module ℚ V] (d : ℕ) :
    Submodule ℚ (SymmetricAlgebra ℚ V) :=
  (Submodule.map (SymmetricAlgebra.ι ℚ V) ⊤) ^ d

/-- A tuple `x : Fin m → H^*(BG; ℚ)` of positive-degree homogeneous polynomial generators
of `H^*(BG; ℚ)`. -/
def IsHomogeneousPolynomialBasis {N m : ℕ}
    (G T : Subgroup (Matrix.unitaryGroup (Fin N) ℂ))
    (x : Fin m → classifyingCohomology G T) : Prop :=
  (∀ i : Fin m, ∃ d : ℕ, 0 < d ∧
    (x i : SymmetricAlgebra ℚ (charSpace T)) ∈ symHomogeneous (charSpace T) d) ∧
    Function.Bijective (MvPolynomial.aeval (R := ℚ) x)

/-- Underlying space `R ⊗_ℚ Λ(e_0, …, e_{m-1})` of the Cartan model, indexed by subsets
`S ⊆ Fin m` representing exterior monomials `e_S`. -/
abbrev CartanModel (R : Type*) (m : ℕ) : Type _ :=
  Finset (Fin m) → R

/-- Koszul sign `(-1)^|{j ∈ S | j < i}|` for contracting `e_i` from an exterior monomial. -/
def koszulSign {m : ℕ} (S : Finset (Fin m)) (i : Fin m) : ℤ :=
  (-1 : ℤ) ^ (S.filter (· < i)).card

/-- The Cartan differential `δ` on `R ⊗_ℚ Λ(e_0, …, e_{m-1})` determined by `δ|_R = 0` and
`δ(e_i) = f i`, where `f i ∈ R = H^*(BK; ℚ)` is the restriction of `x i ∈ H^*(BG; ℚ)`. -/
def cartanDiff (R : Type*) [CommRing R] [Algebra ℚ R] {m : ℕ} (f : Fin m → R) :
    CartanModel R m →ₗ[ℚ] CartanModel R m where
  toFun c T := ∑ i ∈ Finset.univ.filter (· ∉ T),
    (koszulSign T i : R) * f i * c (insert i T)
  map_add' c₁ c₂ := funext fun T =>
    (Finset.sum_congr rfl fun i _ =>
      mul_add ((koszulSign T i : R) * f i) (c₁ (insert i T)) (c₂ (insert i T))).trans
      Finset.sum_add_distrib
  map_smul' q c := funext fun T =>
    (Finset.sum_congr rfl fun i _ =>
      mul_smul_comm q ((koszulSign T i : R) * f i) (c (insert i T))).trans
      Finset.smul_sum.symm

/-- Rational cohomology `H^*(R ⊗_ℚ Λ(e_0, …, e_{m-1}), δ) = ker δ / im δ` of the Cartan
model, isomorphic to `H^*(G/K; ℚ)` by Cartan's theorem. -/
abbrev CartanCohomology (R : Type*) [CommRing R] [Algebra ℚ R] {m : ℕ}
    (f : Fin m → R) : Type _ :=
  ↥(LinearMap.ker (cartanDiff R f)) ⧸
    (LinearMap.range (cartanDiff R f)).submoduleOf (LinearMap.ker (cartanDiff R f))

/-- Inclusion `r ↦ r ⊗ 1` of `R = H^*(BK; ℚ)` into exterior degree `0` of `CartanModel R m`. -/
noncomputable def baseInclusion (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    R →ₗ[ℚ] CartanModel R m :=
  LinearMap.single ℚ (fun _ : Finset (Fin m) => R) ∅

/-- The image `A = im(H^*(BK; ℚ) → H^*(G/K; ℚ))` of the classifying map in
`CartanCohomology R f`. -/
noncomputable def classifyingImage (R : Type*) [CommRing R] [Algebra ℚ R] {m : ℕ}
    (f : Fin m → R) : Submodule ℚ (CartanCohomology R f) :=
  Submodule.map
    (Submodule.mkQ
      ((LinearMap.range (cartanDiff R f)).submoduleOf (LinearMap.ker (cartanDiff R f))))
    ((LinearMap.range (baseInclusion R m)).submoduleOf (LinearMap.ker (cartanDiff R f)))

/-- Does the rational cohomology dimension identity
`dim_ℚ H^*(G/K; ℚ) = (dim_ℚ A) · 2^(rk G - rk K)` hold for every compact connected Lie group
`G` and closed connected subgroup `K ≤ G`? -/
theorem main :
    ∀ (N : ℕ) (G K T_G T_K : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)),
      IsCompactConnectedSubgroup G →
      IsCompactConnectedSubgroup K →
      K ≤ G →
      IsMaximalTorus G T_G →
      IsMaximalTorus K T_K →
      ∀ (hTK : T_K ≤ T_G) (m : ℕ)
        (x : Fin m → classifyingCohomology G T_G),
        IsHomogeneousPolynomialBasis G T_G x →
        ∀ (f : Fin m → classifyingCohomology K T_K),
          (∀ i : Fin m,
            (f i : SymmetricAlgebra ℚ (charSpace T_K)) =
              restrictTorusCohomology hTK
                (x i : SymmetricAlgebra ℚ (charSpace T_G))) →
          Module.finrank ℚ (CartanCohomology (classifyingCohomology K T_K) f) =
            Module.finrank ℚ (classifyingImage (classifyingCohomology K T_K) f) *
              2 ^ (torusRank T_G - torusRank T_K) := by
  sorry

end OMA.S_mo_231379
