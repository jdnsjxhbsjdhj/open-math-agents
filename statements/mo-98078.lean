import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# K-Theory Mapping Cone in a Pullback Diagram

Source: https://mathoverflow.net/questions/98078

Let `X` and `Y` be connected compact Hausdorff spaces, `H₁` and `H₂` complex Hilbert spaces,
and `A ⊆ L(H₁)`, `B ⊆ L(H₂)` norm-closed `⋆`-subalgebras containing the compact-operator ideals
`K₁ = K(H₁)`, `K₂ = K(H₂)` with canonical quotient `⋆`-isomorphisms `A / K₁ ≅ C(X)` and
`B / K₂ ≅ C(Y)`, represented by continuous surjective `⋆`-homomorphisms `pX : A → C(X, ℂ)` and
`pY : B → C(Y, ℂ)` with kernels `K₁` and `K₂`. Let `qY : C(X, B) → C(X × Y, ℂ)` and
`qX : C(Y, A) → C(X × Y, ℂ)` be the pointwise quotient maps, `Σ` their `C⋆`-algebra pullback,
`CC(X × Y)` the cone on `C(X × Y, ℂ)` vanishing at `1`, `CqY` and `CqX` the mapping cones of
`qY` and `qX`, and `C_Σ = {((F, G), f) ∈ Σ × CC(X × Y) : f(0) = qY(F) = qX(G)}` with the
canonical injective `⋆`-homomorphism `κ : C_Σ → CqX × CqY`, `((F, G), f) ↦ ((G, f), (F, f))`.
Does `κ` always induce group isomorphisms `K_i(C_Σ) ≅ K_i(CqX) ⊕ K_i(CqY)` for `i = 0, 1`
(so that no counterexample exists)?
-/

namespace OMA.S_mo_98078

universe u v

/-- Bounded linear operators on a complex Hilbert space form a complex `C⋆`-algebra. -/
noncomputable instance instCStarAlgebraCLM (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    CStarAlgebra (H →L[ℂ] H) := {}

/-- Scalar augmentation `Unitization ℂ D →⋆ₐ[ℂ] ℂ`. -/
noncomputable def unitizationAug (D : Type u) [NonUnitalCStarAlgebra D] :
    Unitization ℂ D →⋆ₐ[ℂ] ℂ :=
  { Unitization.fstHom ℂ D with map_star' := Unitization.fst_star }

/-- Unital extension `Unitization ℂ D₁ →⋆ₐ[ℂ] Unitization ℂ D₂` of a non-unital `⋆`-homomorphism. -/
noncomputable def unitizationMap {D₁ D₂ : Type u}
    [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂]
    (φ : D₁ →⋆ₙₐ[ℂ] D₂) : Unitization ℂ D₁ →⋆ₐ[ℂ] Unitization ℂ D₂ :=
  Unitization.starLift ((Unitization.inrNonUnitalStarAlgHom ℂ D₂).comp φ)

/-- Block-diagonal direct sum `diag(a, b)` of two square matrices. -/
def blockDiag {R : Type u} [Zero R] {m n : ℕ}
    (a : Matrix (Fin m) (Fin m) R) (b : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  fun i j =>
    if hi : i.1 < m then
      if hj : j.1 < m then a ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if hj : j.1 < m then 0
      else b ⟨i.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
        ⟨j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩

/-- Stabilization embedding `M_m(R) → M_n(R)` given by `u ↦ diag(u, 1_{n - m})`. -/
def stabilizeMat {R : Type u} [Zero R] [One R] {m n : ℕ}
    (u : Matrix (Fin m) (Fin m) R) : Matrix (Fin n) (Fin n) R :=
  fun i j =>
    if hi : i.1 < m then
      if hj : j.1 < m then u ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = j then 1 else 0

/-- Self-adjoint projections `⊔_n {p ∈ M_n(R) : p² = p = p⋆}` over a unital `⋆`-ring `R`. -/
def ProjSigma (R : Type u) [Semiring R] [StarRing R] : Type u :=
  Σ n : ℕ, {p : Matrix (Fin n) (Fin n) R // IsStarProjection p}

/-- Entrywise action of a unital `⋆`-homomorphism on `ProjSigma`. -/
def projSigmaMap {R : Type u} {S : Type v} [Semiring R] [StarRing R] [Semiring S] [StarRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →⋆ₐ[ℂ] S) (x : ProjSigma R) : ProjSigma S :=
  ⟨x.1, ⟨x.2.1.map φ,
    ⟨(Matrix.ext fun i j => (RingHom.map_matrix_mul x.2.1 x.2.1 i j φ.toRingHom).symm).trans
        (congrArg (fun M => M.map φ) x.2.2.isIdempotentElem.eq),
     (Matrix.ext fun i j => (map_star φ (x.2.1 j i)).symm).trans
        (congrArg (fun M => M.map φ) x.2.2.isSelfAdjoint.star_eq)⟩⟩⟩

/-- Murray-von Neumann equivalence of projections: `vᴴ v = p` and `v vᴴ = q`. -/
def MvNEquiv {R : Type u} [Semiring R] [StarRing R] (x y : ProjSigma R) : Prop :=
  ∃ v : Matrix (Fin y.1) (Fin x.1) R, v.conjTranspose * v = x.2.1 ∧ v * v.conjTranspose = y.2.1

/-- Defining relations of `K₀(R)`: Murray-von Neumann equivalence and block-diagonal addition. -/
def k0Rel (R : Type u) [Semiring R] [StarRing R] : Set (FreeAbelianGroup (ProjSigma R)) :=
  {g | ∃ x y : ProjSigma R, MvNEquiv x y ∧
      g = FreeAbelianGroup.of x - FreeAbelianGroup.of y} ∪
  {g | ∃ (x y : ProjSigma R)
      (z : {p : Matrix (Fin (x.1 + y.1)) (Fin (x.1 + y.1)) R // IsStarProjection p}),
      z.1 = blockDiag x.2.1 y.2.1 ∧
      g = FreeAbelianGroup.of ⟨x.1 + y.1, z⟩ - FreeAbelianGroup.of x - FreeAbelianGroup.of y}

/-- Unital `K₀`-group `K₀(R)`, the Grothendieck group of `ProjSigma R` under `MvNEquiv` and
`blockDiag`. -/
def K0Unital (R : Type u) [Semiring R] [StarRing R] : Type u :=
  FreeAbelianGroup (ProjSigma R) ⧸ AddSubgroup.closure (k0Rel R)

noncomputable instance instAddCommGroupK0Unital (R : Type u) [Semiring R] [StarRing R] :
    AddCommGroup (K0Unital R) :=
  QuotientAddGroup.Quotient.addCommGroup (AddSubgroup.closure (k0Rel R))

/-- Induced homomorphism `K₀(R) →+ K₀(S)` of a unital `⋆`-algebra homomorphism. -/
noncomputable def k0UnitalMap {R : Type u} {S : Type v}
    [Semiring R] [StarRing R] [Semiring S] [StarRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →⋆ₐ[ℂ] S) : K0Unital R →+ K0Unital S :=
  let F : FreeAbelianGroup (ProjSigma R) →+ FreeAbelianGroup (ProjSigma S) :=
    FreeAbelianGroup.lift (fun x => FreeAbelianGroup.of (projSigmaMap φ x))
  have hBD : ∀ {m n : ℕ} (a : Matrix (Fin m) (Fin m) R) (b : Matrix (Fin n) (Fin n) R),
      (blockDiag a b).map φ = blockDiag (a.map φ) (b.map φ) :=
    fun {m _} a b => Matrix.ext fun i j =>
      dite (i.1 < m)
        (fun hi => dite (j.1 < m)
          (fun hj => (congrArg φ ((dif_pos hi).trans (dif_pos hj))).trans
            ((dif_pos hi).trans (dif_pos hj) : blockDiag (a.map φ) (b.map φ) i j = _).symm)
          (fun hj => ((congrArg φ ((dif_pos hi).trans (dif_neg hj))).trans (map_zero φ)).trans
            ((dif_pos hi).trans (dif_neg hj) : blockDiag (a.map φ) (b.map φ) i j = 0).symm))
        (fun hi => dite (j.1 < m)
          (fun hj => ((congrArg φ ((dif_neg hi).trans (dif_pos hj))).trans (map_zero φ)).trans
            ((dif_neg hi).trans (dif_pos hj) : blockDiag (a.map φ) (b.map φ) i j = 0).symm)
          (fun hj => (congrArg φ ((dif_neg hi).trans (dif_neg hj))).trans
            ((dif_neg hi).trans (dif_neg hj) : blockDiag (a.map φ) (b.map φ) i j = _).symm))
  QuotientAddGroup.map (AddSubgroup.closure (k0Rel R)) (AddSubgroup.closure (k0Rel S)) F
    ((AddSubgroup.closure_le (AddSubgroup.comap F (AddSubgroup.closure (k0Rel S)))).mpr
      fun _ hg => hg.elim
        (fun ⟨x, y, ⟨v, hv1, hv2⟩, hgEq⟩ =>
          AddSubgroup.subset_closure (Or.inl ⟨projSigmaMap φ x, projSigmaMap φ y,
            ⟨v.map φ,
              ((congrArg (· * v.map φ) (Matrix.ext fun i j => (map_star φ (v j i)).symm)).trans
                (Matrix.ext fun i j =>
                  (RingHom.map_matrix_mul v.conjTranspose v i j φ.toRingHom).symm)).trans
                (congrArg (fun M => M.map φ) hv1),
              ((congrArg (v.map φ * ·) (Matrix.ext fun i j => (map_star φ (v j i)).symm)).trans
                (Matrix.ext fun i j =>
                  (RingHom.map_matrix_mul v v.conjTranspose i j φ.toRingHom).symm)).trans
                (congrArg (fun M => M.map φ) hv2)⟩,
            (congrArg F hgEq).trans
              ((map_sub F _ _).trans
                (congrArg₂ (· - ·) (FreeAbelianGroup.lift_apply_of _ x)
                  (FreeAbelianGroup.lift_apply_of _ y)))⟩))
        (fun ⟨x, y, z, hz, hgEq⟩ =>
          AddSubgroup.subset_closure (Or.inr ⟨projSigmaMap φ x, projSigmaMap φ y,
            (projSigmaMap φ ⟨x.1 + y.1, z⟩).2,
            (congrArg (fun M => M.map φ) hz).trans (hBD x.2.1 y.2.1),
            (congrArg F hgEq).trans
              ((map_sub F _ _).trans
                (congrArg₂ (· - ·)
                  ((map_sub F _ _).trans
                    (congrArg₂ (· - ·) (rfl)
                      (FreeAbelianGroup.lift_apply_of _ x)))
                  (FreeAbelianGroup.lift_apply_of _ y)))⟩)))

/-- Standard operator `K₀`-group `K₀(D) = ker(K₀(Unitization ℂ D) → K₀(ℂ))` of a complex
`C⋆`-algebra `D`. -/
def K0 (D : Type u) [NonUnitalCStarAlgebra D] : Type u :=
  (k0UnitalMap (unitizationAug D)).ker

noncomputable instance instAddCommGroupK0 (D : Type u) [NonUnitalCStarAlgebra D] :
    AddCommGroup (K0 D) :=
  AddSubgroup.toAddCommGroup (k0UnitalMap (unitizationAug D)).ker

/-- Induced homomorphism `K₀(D₁) →+ K₀(D₂)` of a non-unital `⋆`-homomorphism `φ : D₁ →⋆ₙₐ[ℂ] D₂`. -/
noncomputable def k0Map {D₁ D₂ : Type u} [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂]
    (φ : D₁ →⋆ₙₐ[ℂ] D₂) : K0 D₁ →+ K0 D₂ :=
  have hcomp : ∀ y : Unitization ℂ D₁,
      unitizationAug D₂ (unitizationMap φ y) = unitizationAug D₁ y :=
    fun y => (Unitization.fst_add (algebraMap ℂ (Unitization ℂ D₂) y.fst)
      (φ y.snd : Unitization ℂ D₂)).trans
      ((congrArg₂ (· + ·) (Unitization.fst_inl D₂ y.fst) (Unitization.fst_inr ℂ (φ y.snd))).trans
        (add_zero y.fst))
  let mkC := QuotientAddGroup.mk' (AddSubgroup.closure (k0Rel ℂ))
  let lhs : FreeAbelianGroup (ProjSigma (Unitization ℂ D₁)) →+ K0Unital ℂ :=
    ((k0UnitalMap (unitizationAug D₂)).comp (k0UnitalMap (unitizationMap φ))).comp
      (QuotientAddGroup.mk' (AddSubgroup.closure (k0Rel (Unitization ℂ D₁))))
  let rhs : FreeAbelianGroup (ProjSigma (Unitization ℂ D₁)) →+ K0Unital ℂ :=
    (k0UnitalMap (unitizationAug D₁)).comp
      (QuotientAddGroup.mk' (AddSubgroup.closure (k0Rel (Unitization ℂ D₁))))
  have hlhs_eq : lhs = rhs :=
    FreeAbelianGroup.lift.symm.injective (funext fun p =>
      show k0UnitalMap (unitizationAug D₂)
          (k0UnitalMap (unitizationMap φ) (QuotientAddGroup.mk (FreeAbelianGroup.of p))) =
        k0UnitalMap (unitizationAug D₁) (QuotientAddGroup.mk (FreeAbelianGroup.of p)) from
      ((congrArg (k0UnitalMap (unitizationAug D₂))
        (congrArg QuotientAddGroup.mk (FreeAbelianGroup.lift_apply_of _ p))).trans
        (congrArg mkC (FreeAbelianGroup.lift_apply_of _ (projSigmaMap (unitizationMap φ) p)))).trans
        ((congrArg mkC (congrArg FreeAbelianGroup.of
          (show projSigmaMap (unitizationAug D₂) (projSigmaMap (unitizationMap φ) p) =
              projSigmaMap (unitizationAug D₁) p from
            Sigma.ext rfl (heq_of_eq (Subtype.ext (Matrix.ext fun i j =>
              hcomp (p.2.1 i j))))))).trans
          (congrArg mkC (FreeAbelianGroup.lift_apply_of
            (fun w => FreeAbelianGroup.of (projSigmaMap (unitizationAug D₁) w)) p)).symm))
  AddMonoidHom.codRestrict
    ((k0UnitalMap (unitizationMap φ)).comp (k0UnitalMap (unitizationAug D₁)).ker.subtype)
    (k0UnitalMap (unitizationAug D₂)).ker
    (fun x => (@QuotientAddGroup.induction_on _ _ _
      (fun q => k0UnitalMap (unitizationAug D₂) (k0UnitalMap (unitizationMap φ) q) =
        k0UnitalMap (unitizationAug D₁) q) x.1
      (fun a => DFunLike.congr_fun hlhs_eq a)).trans x.2)

/-- Unitary matrices `U_n(R) = {u ∈ M_n(R) : u⋆ u = 1 ∧ u u⋆ = 1}` with the matrix topology. -/
abbrev UnitaryMat (R : Type u) [Semiring R] [StarRing R] (n : ℕ) : Type u :=
  {u : Matrix (Fin n) (Fin n) R // star u * u = 1 ∧ u * star u = 1}

/-- Unitary matrices `⊔_n U_n(R)` over a unital `⋆`-ring `R`. -/
def UnitarySigma (R : Type u) [Semiring R] [StarRing R] : Type u :=
  Σ n : ℕ, UnitaryMat R n

/-- Entrywise action of a unital `⋆`-homomorphism on `UnitarySigma`. -/
def unitarySigmaMap {R : Type u} {S : Type v} [Semiring R] [StarRing R] [Semiring S] [StarRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →⋆ₐ[ℂ] S) (x : UnitarySigma R) : UnitarySigma S :=
  ⟨x.1, ⟨x.2.1.map φ,
    ⟨((congrArg (· * x.2.1.map φ) (Matrix.ext fun i j => (map_star φ (x.2.1 j i)).symm)).trans
          (Matrix.ext fun i j =>
            (RingHom.map_matrix_mul (star x.2.1) x.2.1 i j φ.toRingHom).symm)).trans
          ((congrArg (fun M => M.map φ) x.2.2.1).trans
            (Matrix.map_one φ (map_zero φ) (map_one φ))),
       ((congrArg (x.2.1.map φ * ·) (Matrix.ext fun i j => (map_star φ (x.2.1 j i)).symm)).trans
          (Matrix.ext fun i j =>
            (RingHom.map_matrix_mul x.2.1 (star x.2.1) i j φ.toRingHom).symm)).trans
          ((congrArg (fun M => M.map φ) x.2.2.2).trans
            (Matrix.map_one φ (map_zero φ) (map_one φ)))⟩⟩⟩

/-- Standard stabilization-homotopy relation on `⊔_n U_n(R)`: `u ∼₁ v` iff `diag(u, 1)` and
`diag(v, 1)` are path-connected in `U_N(R)` for some `N ≥ max(m, n)`. -/
def K1Equiv {R : Type u} [TopologicalSpace R] [Semiring R] [StarRing R]
    (x y : UnitarySigma R) : Prop :=
  ∃ N : ℕ, x.1 ≤ N ∧ y.1 ≤ N ∧
    ∃ ux uy : UnitaryMat R N,
      ux.1 = stabilizeMat x.2.1 ∧ uy.1 = stabilizeMat y.2.1 ∧ Joined ux uy

/-- Defining relations of the abelian group `K₁(R) = U_∞(R) / ∼₁` with group operation
`[u] + [v] = [diag(u, v)]`. -/
def k1Rel (R : Type u) [TopologicalSpace R] [Semiring R] [StarRing R] :
    Set (FreeAbelianGroup (UnitarySigma R)) :=
  {g | ∃ x y : UnitarySigma R, K1Equiv x y ∧
      g = FreeAbelianGroup.of x - FreeAbelianGroup.of y} ∪
  {g | ∃ (x y : UnitarySigma R)
      (z : UnitaryMat R (x.1 + y.1)),
      z.1 = blockDiag x.2.1 y.2.1 ∧
      g = FreeAbelianGroup.of ⟨x.1 + y.1, z⟩ - FreeAbelianGroup.of x - FreeAbelianGroup.of y}

/-- Standard operator `K₁`-group `K₁(D) = U_∞(Unitization ℂ D) / ∼₁` of a complex
`C⋆`-algebra `D`, with group law `[u] + [v] = [diag(u, v)]`. -/
def K1 (D : Type u) [NonUnitalCStarAlgebra D] : Type u :=
  FreeAbelianGroup (UnitarySigma (Unitization ℂ D)) ⧸
    AddSubgroup.closure (k1Rel (Unitization ℂ D))

noncomputable instance instAddCommGroupK1 (D : Type u) [NonUnitalCStarAlgebra D] :
    AddCommGroup (K1 D) :=
  QuotientAddGroup.Quotient.addCommGroup (AddSubgroup.closure (k1Rel (Unitization ℂ D)))

/-- Induced homomorphism `K₁(D₁) →+ K₁(D₂)` of a continuous non-unital `⋆`-homomorphism. -/
noncomputable def k1Map {D₁ D₂ : Type u} [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂]
    (φ : D₁ →⋆ₙₐ[ℂ] D₂) (hφ : Continuous φ) : K1 D₁ →+ K1 D₂ :=
  let ψ := unitizationMap φ
  let F : FreeAbelianGroup (UnitarySigma (Unitization ℂ D₁)) →+
      FreeAbelianGroup (UnitarySigma (Unitization ℂ D₂)) :=
    FreeAbelianGroup.lift (fun x => FreeAbelianGroup.of (unitarySigmaMap ψ x))
  have hψ : Continuous ψ :=
    Continuous.add
      ((continuous_algebraMap ℂ (Unitization ℂ D₂)).comp Unitization.continuous_fst)
      (Unitization.continuous_inr.comp (hφ.comp Unitization.continuous_snd))
  have hBD : ∀ {m n : ℕ} (a : Matrix (Fin m) (Fin m) (Unitization ℂ D₁))
      (b : Matrix (Fin n) (Fin n) (Unitization ℂ D₁)),
      (blockDiag a b).map ψ = blockDiag (a.map ψ) (b.map ψ) :=
    fun {m _} a b => Matrix.ext fun i j =>
      dite (i.1 < m)
        (fun hi => dite (j.1 < m)
          (fun hj => (congrArg ψ ((dif_pos hi).trans (dif_pos hj))).trans
            ((dif_pos hi).trans (dif_pos hj) : blockDiag (a.map ψ) (b.map ψ) i j = _).symm)
          (fun hj => ((congrArg ψ ((dif_pos hi).trans (dif_neg hj))).trans (map_zero ψ)).trans
            ((dif_pos hi).trans (dif_neg hj) : blockDiag (a.map ψ) (b.map ψ) i j = 0).symm))
        (fun hi => dite (j.1 < m)
          (fun hj => ((congrArg ψ ((dif_neg hi).trans (dif_pos hj))).trans (map_zero ψ)).trans
            ((dif_neg hi).trans (dif_pos hj) : blockDiag (a.map ψ) (b.map ψ) i j = 0).symm)
          (fun hj => (congrArg ψ ((dif_neg hi).trans (dif_neg hj))).trans
            ((dif_neg hi).trans (dif_neg hj) : blockDiag (a.map ψ) (b.map ψ) i j = _).symm))
  QuotientAddGroup.map
    (AddSubgroup.closure (k1Rel (Unitization ℂ D₁)))
    (AddSubgroup.closure (k1Rel (Unitization ℂ D₂))) F
    ((AddSubgroup.closure_le
        (AddSubgroup.comap F (AddSubgroup.closure (k1Rel (Unitization ℂ D₂))))).mpr
      fun _ hg => hg.elim
        (fun ⟨x, y, ⟨N, hxN, hyN, ux, uy, hux, huy, hj⟩, hgEq⟩ =>
          let mU : UnitaryMat (Unitization ℂ D₁) N →
              UnitaryMat (Unitization ℂ D₂) N :=
            fun w => (unitarySigmaMap ψ ⟨N, w⟩).2
          have hmU : Continuous mU :=
            continuous_induced_rng.mpr
              (continuous_pi fun i => continuous_pi fun j =>
                hψ.comp ((continuous_apply j).comp ((continuous_apply i).comp
                  (continuous_subtype_val : Continuous
                    (Subtype.val : UnitaryMat (Unitization ℂ D₁) N →
                      Matrix (Fin N) (Fin N) (Unitization ℂ D₁))))))
          have hStab : ∀ {m : ℕ} (u : Matrix (Fin m) (Fin m) (Unitization ℂ D₁)),
              (stabilizeMat u : Matrix (Fin N) (Fin N) _).map ψ = stabilizeMat (u.map ψ) :=
            fun {m} u => Matrix.ext fun i j =>
              dite (i.1 < m)
                (fun hi => dite (j.1 < m)
                  (fun hj => (congrArg ψ ((dif_pos hi).trans (dif_pos hj))).trans
                    ((dif_pos hi).trans (dif_pos hj) : stabilizeMat (u.map ψ) i j = _).symm)
                  (fun hj => ((congrArg ψ ((dif_pos hi).trans (dif_neg hj))).trans
                    (map_zero ψ)).trans
                    ((dif_pos hi).trans (dif_neg hj) : stabilizeMat (u.map ψ) i j = 0).symm))
                (fun hi => dite (i = j)
                  (fun hij => ((congrArg ψ ((dif_neg hi).trans (if_pos hij))).trans
                    (map_one ψ)).trans
                    ((dif_neg hi).trans (if_pos hij) : stabilizeMat (u.map ψ) i j = 1).symm)
                  (fun hij => ((congrArg ψ ((dif_neg hi).trans (if_neg hij))).trans
                    (map_zero ψ)).trans
                    ((dif_neg hi).trans (if_neg hij) : stabilizeMat (u.map ψ) i j = 0).symm))
          AddSubgroup.subset_closure (Or.inl ⟨unitarySigmaMap ψ x, unitarySigmaMap ψ y,
            ⟨N, hxN, hyN, mU ux, mU uy,
              (congrArg (fun M => M.map ψ) hux).trans (hStab x.2.1),
              (congrArg (fun M => M.map ψ) huy).trans (hStab y.2.1),
              hj.map hmU⟩,
            (congrArg F hgEq).trans
              ((map_sub F _ _).trans
                (congrArg₂ (· - ·) (FreeAbelianGroup.lift_apply_of _ x)
                  (FreeAbelianGroup.lift_apply_of _ y)))⟩))
        (fun ⟨x, y, z, hz, hgEq⟩ =>
          AddSubgroup.subset_closure (Or.inr ⟨unitarySigmaMap ψ x, unitarySigmaMap ψ y,
            (unitarySigmaMap ψ ⟨x.1 + y.1, z⟩).2,
            (congrArg (fun M => M.map ψ) hz).trans (hBD x.2.1 y.2.1),
            (congrArg F hgEq).trans
              ((map_sub F _ _).trans
                (congrArg₂ (· - ·)
                  ((map_sub F _ _).trans
                    (congrArg₂ (· - ·) (rfl)
                      (FreeAbelianGroup.lift_apply_of _ x)))
                  (FreeAbelianGroup.lift_apply_of _ y)))⟩)))

section PullbackMappingCones

variable (X Y : Type u) {H₁ H₂ : Type u}
variable [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
variable {A : NonUnitalStarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
variable {B : NonUnitalStarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
variable [IsClosed (A : Set (H₁ →L[ℂ] H₁))] [IsClosed (B : Set (H₂ →L[ℂ] H₂))]

/-- Pointwise quotient `⋆`-homomorphism `qY : C(X, B) →⋆ₙₐ[ℂ] C(X × Y, ℂ)`. -/
noncomputable def pointwiseQuotY {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)} (hpY : Continuous pY) :
    C(X, B) →⋆ₙₐ[ℂ] C(X × Y, ℂ) where
  toFun F := ⟨fun xy => pY (F xy.1) xy.2,
    continuous_eval.comp ((hpY.comp (F.continuous.comp continuous_fst)).prodMk continuous_snd)⟩
  map_smul' c F := ContinuousMap.ext fun xy =>
    congrArg (fun g : C(Y, ℂ) => g xy.2) (map_smul pY c (F xy.1))
  map_zero' := ContinuousMap.ext fun xy =>
    congrArg (fun g : C(Y, ℂ) => g xy.2) (map_zero pY)
  map_add' F₁ F₂ := ContinuousMap.ext fun xy =>
    congrArg (fun g : C(Y, ℂ) => g xy.2) (map_add pY (F₁ xy.1) (F₂ xy.1))
  map_mul' F₁ F₂ := ContinuousMap.ext fun xy =>
    congrArg (fun g : C(Y, ℂ) => g xy.2) (map_mul pY (F₁ xy.1) (F₂ xy.1))
  map_star' F := ContinuousMap.ext fun xy =>
    congrArg (fun g : C(Y, ℂ) => g xy.2) (map_star pY (F xy.1))

/-- Pointwise quotient `⋆`-homomorphism `qX : C(Y, A) →⋆ₙₐ[ℂ] C(X × Y, ℂ)`. -/
noncomputable def pointwiseQuotX {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} (hpX : Continuous pX) :
    C(Y, A) →⋆ₙₐ[ℂ] C(X × Y, ℂ) where
  toFun G := ⟨fun xy => pX (G xy.2) xy.1,
    continuous_eval.comp ((hpX.comp (G.continuous.comp continuous_snd)).prodMk continuous_fst)⟩
  map_smul' c G := ContinuousMap.ext fun xy =>
    congrArg (fun g : C(X, ℂ) => g xy.1) (map_smul pX c (G xy.2))
  map_zero' := ContinuousMap.ext fun xy =>
    congrArg (fun g : C(X, ℂ) => g xy.1) (map_zero pX)
  map_add' G₁ G₂ := ContinuousMap.ext fun xy =>
    congrArg (fun g : C(X, ℂ) => g xy.1) (map_add pX (G₁ xy.2) (G₂ xy.2))
  map_mul' G₁ G₂ := ContinuousMap.ext fun xy =>
    congrArg (fun g : C(X, ℂ) => g xy.1) (map_mul pX (G₁ xy.2) (G₂ xy.2))
  map_star' G := ContinuousMap.ext fun xy =>
    congrArg (fun g : C(X, ℂ) => g xy.1) (map_star pX (G xy.2))

/-- Pullback `C⋆`-algebra `Σ = {(F, G) ∈ C(X, B) × C(Y, A) : qY(F) = qX(G)}`. -/
noncomputable def PullbackAlg {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)}
    (hpX : Continuous pX) (hpY : Continuous pY) :
    NonUnitalStarSubalgebra ℂ (C(X, B) × C(Y, A)) where
  carrier := {FG | pointwiseQuotY X Y hpY FG.1 = pointwiseQuotX X Y hpX FG.2}
  mul_mem' {u v} hu hv :=
    (map_mul (pointwiseQuotY X Y hpY) u.1 v.1).trans
      ((congrArg₂ (· * ·) hu hv).trans (map_mul (pointwiseQuotX X Y hpX) u.2 v.2).symm)
  add_mem' {u v} hu hv :=
    (map_add (pointwiseQuotY X Y hpY) u.1 v.1).trans
      ((congrArg₂ (· + ·) hu hv).trans (map_add (pointwiseQuotX X Y hpX) u.2 v.2).symm)
  zero_mem' :=
    (map_zero (pointwiseQuotY X Y hpY)).trans (map_zero (pointwiseQuotX X Y hpX)).symm
  smul_mem' c {u} hu :=
    (map_smul (pointwiseQuotY X Y hpY) c u.1).trans
      ((congrArg (c • ·) hu).trans (map_smul (pointwiseQuotX X Y hpX) c u.2).symm)
  star_mem' {u} hu :=
    (map_star (pointwiseQuotY X Y hpY) u.1).trans
      ((congrArg star hu).trans (map_star (pointwiseQuotX X Y hpX) u.2).symm)

/-- Cone `CC(X × Y) = {f ∈ C([0, 1], C(X × Y, ℂ)) : f(1) = 0}` on `C(X × Y, ℂ)`. -/
noncomputable def ConeAlg :
    NonUnitalStarSubalgebra ℂ C(unitInterval, C(X × Y, ℂ)) where
  carrier := {f | f 1 = 0}
  mul_mem' hf hg := (congrArg₂ (· * ·) hf hg).trans (zero_mul 0)
  add_mem' hf hg := (congrArg₂ (· + ·) hf hg).trans (add_zero 0)
  zero_mem' := rfl
  smul_mem' c {_} hf := (congrArg (c • ·) hf).trans (smul_zero c)
  star_mem' hf := (congrArg star hf).trans (star_zero C(X × Y, ℂ))

/-- Mapping cone `CqY = {(F, f) ∈ C(X, B) × CC(X × Y) : f(0) = qY(F)}`. -/
noncomputable def MappingConeY {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)} (hpY : Continuous pY) :
    NonUnitalStarSubalgebra ℂ (C(X, B) × C(unitInterval, C(X × Y, ℂ))) where
  carrier := {Ff | Ff.2 ∈ ConeAlg X Y ∧ Ff.2 0 = pointwiseQuotY X Y hpY Ff.1}
  mul_mem' {u v} hu hv :=
    ⟨(ConeAlg X Y).mul_mem hu.1 hv.1,
     (congrArg₂ (· * ·) hu.2 hv.2).trans (map_mul (pointwiseQuotY X Y hpY) u.1 v.1).symm⟩
  add_mem' {u v} hu hv :=
    ⟨(ConeAlg X Y).add_mem hu.1 hv.1,
     (congrArg₂ (· + ·) hu.2 hv.2).trans (map_add (pointwiseQuotY X Y hpY) u.1 v.1).symm⟩
  zero_mem' := ⟨(ConeAlg X Y).zero_mem, (map_zero (pointwiseQuotY X Y hpY)).symm⟩
  smul_mem' c {u} hu :=
    ⟨(ConeAlg X Y).smul_mem c hu.1,
     (congrArg (c • ·) hu.2).trans (map_smul (pointwiseQuotY X Y hpY) c u.1).symm⟩
  star_mem' {u} hu :=
    ⟨(ConeAlg X Y).star_mem' hu.1,
     (congrArg star hu.2).trans (map_star (pointwiseQuotY X Y hpY) u.1).symm⟩

instance instIsClosedMappingConeY {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)} (hpY : Continuous pY) :
    IsClosed (MappingConeY X Y hpY : Set (C(X, B) × C(unitInterval, C(X × Y, ℂ)))) :=
  have hqY : Continuous (pointwiseQuotY X Y hpY) :=
    ContinuousMap.continuous_of_continuous_uncurry (fun F => pointwiseQuotY X Y hpY F)
      (continuous_eval.comp
        ((hpY.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
          (continuous_snd.comp continuous_snd)))
  IsClosed.inter
    (isClosed_eq ((continuous_eval_const (1 : unitInterval)).comp continuous_snd)
      (continuous_const : Continuous fun _ => (0 : C(X × Y, ℂ))))
    (isClosed_eq ((continuous_eval_const (0 : unitInterval)).comp continuous_snd)
      (hqY.comp continuous_fst))

/-- Mapping cone `CqX = {(G, g) ∈ C(Y, A) × CC(X × Y) : g(0) = qX(G)}`. -/
noncomputable def MappingConeX {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} (hpX : Continuous pX) :
    NonUnitalStarSubalgebra ℂ (C(Y, A) × C(unitInterval, C(X × Y, ℂ))) where
  carrier := {Gg | Gg.2 ∈ ConeAlg X Y ∧ Gg.2 0 = pointwiseQuotX X Y hpX Gg.1}
  mul_mem' {u v} hu hv :=
    ⟨(ConeAlg X Y).mul_mem hu.1 hv.1,
     (congrArg₂ (· * ·) hu.2 hv.2).trans (map_mul (pointwiseQuotX X Y hpX) u.1 v.1).symm⟩
  add_mem' {u v} hu hv :=
    ⟨(ConeAlg X Y).add_mem hu.1 hv.1,
     (congrArg₂ (· + ·) hu.2 hv.2).trans (map_add (pointwiseQuotX X Y hpX) u.1 v.1).symm⟩
  zero_mem' := ⟨(ConeAlg X Y).zero_mem, (map_zero (pointwiseQuotX X Y hpX)).symm⟩
  smul_mem' c {u} hu :=
    ⟨(ConeAlg X Y).smul_mem c hu.1,
     (congrArg (c • ·) hu.2).trans (map_smul (pointwiseQuotX X Y hpX) c u.1).symm⟩
  star_mem' {u} hu :=
    ⟨(ConeAlg X Y).star_mem' hu.1,
     (congrArg star hu.2).trans (map_star (pointwiseQuotX X Y hpX) u.1).symm⟩

instance instIsClosedMappingConeX {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} (hpX : Continuous pX) :
    IsClosed (MappingConeX X Y hpX : Set (C(Y, A) × C(unitInterval, C(X × Y, ℂ)))) :=
  have hqX : Continuous (pointwiseQuotX X Y hpX) :=
    ContinuousMap.continuous_of_continuous_uncurry (fun G => pointwiseQuotX X Y hpX G)
      (continuous_eval.comp
        ((hpX.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).prodMk
          (continuous_fst.comp continuous_snd)))
  IsClosed.inter
    (isClosed_eq ((continuous_eval_const (1 : unitInterval)).comp continuous_snd)
      (continuous_const : Continuous fun _ => (0 : C(X × Y, ℂ))))
    (isClosed_eq ((continuous_eval_const (0 : unitInterval)).comp continuous_snd)
      (hqX.comp continuous_fst))

/-- Special cone `C_Σ = {((F, G), f) ∈ Σ × CC(X × Y) : f(0) = qY(F) ∧ f(0) = qX(G)}`. -/
noncomputable def SpecialCone {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)}
    (hpX : Continuous pX) (hpY : Continuous pY) :
    NonUnitalStarSubalgebra ℂ ((C(X, B) × C(Y, A)) × C(unitInterval, C(X × Y, ℂ))) where
  carrier := {sf | sf.1 ∈ PullbackAlg X Y hpX hpY ∧ sf.2 ∈ ConeAlg X Y ∧
    sf.2 0 = pointwiseQuotY X Y hpY sf.1.1 ∧ sf.2 0 = pointwiseQuotX X Y hpX sf.1.2}
  mul_mem' {u v} hu hv :=
    ⟨(PullbackAlg X Y hpX hpY).mul_mem hu.1 hv.1,
     (ConeAlg X Y).mul_mem hu.2.1 hv.2.1,
     (congrArg₂ (· * ·) hu.2.2.1 hv.2.2.1).trans
       (map_mul (pointwiseQuotY X Y hpY) u.1.1 v.1.1).symm,
     (congrArg₂ (· * ·) hu.2.2.2 hv.2.2.2).trans
       (map_mul (pointwiseQuotX X Y hpX) u.1.2 v.1.2).symm⟩
  add_mem' {u v} hu hv :=
    ⟨(PullbackAlg X Y hpX hpY).add_mem hu.1 hv.1,
     (ConeAlg X Y).add_mem hu.2.1 hv.2.1,
     (congrArg₂ (· + ·) hu.2.2.1 hv.2.2.1).trans
       (map_add (pointwiseQuotY X Y hpY) u.1.1 v.1.1).symm,
     (congrArg₂ (· + ·) hu.2.2.2 hv.2.2.2).trans
       (map_add (pointwiseQuotX X Y hpX) u.1.2 v.1.2).symm⟩
  zero_mem' :=
    ⟨(PullbackAlg X Y hpX hpY).zero_mem, (ConeAlg X Y).zero_mem,
     (map_zero (pointwiseQuotY X Y hpY)).symm, (map_zero (pointwiseQuotX X Y hpX)).symm⟩
  smul_mem' c {u} hu :=
    ⟨(PullbackAlg X Y hpX hpY).smul_mem c hu.1,
     (ConeAlg X Y).smul_mem c hu.2.1,
     (congrArg (c • ·) hu.2.2.1).trans (map_smul (pointwiseQuotY X Y hpY) c u.1.1).symm,
     (congrArg (c • ·) hu.2.2.2).trans (map_smul (pointwiseQuotX X Y hpX) c u.1.2).symm⟩
  star_mem' {u} hu :=
    ⟨(PullbackAlg X Y hpX hpY).star_mem' hu.1,
     (ConeAlg X Y).star_mem' hu.2.1,
     (congrArg star hu.2.2.1).trans (map_star (pointwiseQuotY X Y hpY) u.1.1).symm,
     (congrArg star hu.2.2.2).trans (map_star (pointwiseQuotX X Y hpX) u.1.2).symm⟩

instance instIsClosedSpecialCone {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)}
    (hpX : Continuous pX) (hpY : Continuous pY) :
    IsClosed (SpecialCone X Y hpX hpY :
      Set ((C(X, B) × C(Y, A)) × C(unitInterval, C(X × Y, ℂ)))) :=
  have hqY : Continuous (pointwiseQuotY X Y hpY) :=
    ContinuousMap.continuous_of_continuous_uncurry (fun F => pointwiseQuotY X Y hpY F)
      (continuous_eval.comp
        ((hpY.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
          (continuous_snd.comp continuous_snd)))
  have hqX : Continuous (pointwiseQuotX X Y hpX) :=
    ContinuousMap.continuous_of_continuous_uncurry (fun G => pointwiseQuotX X Y hpX G)
      (continuous_eval.comp
        ((hpX.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).prodMk
          (continuous_fst.comp continuous_snd)))
  IsClosed.inter
    (isClosed_eq (hqY.comp (continuous_fst.comp continuous_fst))
      (hqX.comp (continuous_snd.comp continuous_fst)))
    (IsClosed.inter
      (isClosed_eq ((continuous_eval_const (1 : unitInterval)).comp continuous_snd)
        (continuous_const : Continuous fun _ => (0 : C(X × Y, ℂ))))
      (IsClosed.inter
        (isClosed_eq ((continuous_eval_const (0 : unitInterval)).comp continuous_snd)
          (hqY.comp (continuous_fst.comp continuous_fst)))
        (isClosed_eq ((continuous_eval_const (0 : unitInterval)).comp continuous_snd)
          (hqX.comp (continuous_snd.comp continuous_fst)))))

noncomputable instance instNonUnitalCStarAlgebraSpecialCone
    {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)}
    (hpX : Continuous pX) (hpY : Continuous pY) :
    NonUnitalCStarAlgebra (SpecialCone X Y hpX hpY) :=
  letI : NonUnitalCStarAlgebra ((C(X, B) × C(Y, A)) × C(unitInterval, C(X × Y, ℂ))) :=
    instNonUnitalCStarAlgebraProd
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (SpecialCone X Y hpX hpY)

/-- First component `κ_X : C_Σ →⋆ₙₐ[ℂ] CqX`, `((F, G), f) ↦ (G, f)`, of `κ : C_Σ → CqX × CqY`. -/
noncomputable def kappaX {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)}
    (hpX : Continuous pX) (hpY : Continuous pY) :
    SpecialCone X Y hpX hpY →⋆ₙₐ[ℂ] MappingConeX X Y hpX where
  toFun z := ⟨(z.1.1.2, z.1.2), z.2.2.1, z.2.2.2.2⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- Second component `κ_Y : C_Σ →⋆ₙₐ[ℂ] CqY`, `((F, G), f) ↦ (F, f)`, of `κ : C_Σ → CqX × CqY`. -/
noncomputable def kappaY {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)}
    (hpX : Continuous pX) (hpY : Continuous pY) :
    SpecialCone X Y hpX hpY →⋆ₙₐ[ℂ] MappingConeY X Y hpY where
  toFun z := ⟨(z.1.1.1, z.1.2), z.2.2.1, z.2.2.2.1⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- Canonical homomorphism `K₀(C_Σ) →+ K₀(CqX) × K₀(CqY)` induced by `κ = (κ_X, κ_Y)`. -/
noncomputable def kappaK0 {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)}
    (hpX : Continuous pX) (hpY : Continuous pY) :
    K0 (SpecialCone X Y hpX hpY) →+ K0 (MappingConeX X Y hpX) × K0 (MappingConeY X Y hpY) :=
  AddMonoidHom.prod (k0Map (kappaX X Y hpX hpY)) (k0Map (kappaY X Y hpX hpY))

/-- Canonical homomorphism `K₁(C_Σ) →+ K₁(CqX) × K₁(CqY)` induced by `κ = (κ_X, κ_Y)`. -/
noncomputable def kappaK1 {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)}
    (hpX : Continuous pX) (hpY : Continuous pY) :
    K1 (SpecialCone X Y hpX hpY) →+ K1 (MappingConeX X Y hpX) × K1 (MappingConeY X Y hpY) :=
  AddMonoidHom.prod
    (k1Map (kappaX X Y hpX hpY)
      (Continuous.subtype_mk
        ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _))
    (k1Map (kappaY X Y hpX hpY)
      (Continuous.subtype_mk
        ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _))

end PullbackMappingCones

/-- For all connected compact Hausdorff spaces `X`, `Y`, complex Hilbert spaces `H₁`, `H₂`, and
norm-closed `⋆`-subalgebras `A ⊆ L(H₁)`, `B ⊆ L(H₂)` containing the compact operators `K₁`, `K₂`
with canonical quotient `⋆`-isomorphisms `A / K₁ ≅ C(X)`, `B / K₂ ≅ C(Y)`, the canonical
embedding `κ : C_Σ → CqX × CqY` induces group isomorphisms `K₀(C_Σ) ≅ K₀(CqX) × K₀(CqY)` and
`K₁(C_Σ) ≅ K₁(CqX) × K₁(CqY)` (in particular, no counterexample exists). -/
theorem main :
    ∀ (X Y H₁ H₂ : Type u)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A : NonUnitalStarSubalgebra ℂ (H₁ →L[ℂ] H₁))
    (B : NonUnitalStarSubalgebra ℂ (H₂ →L[ℂ] H₂))
    [IsClosed (A : Set (H₁ →L[ℂ] H₁))] [IsClosed (B : Set (H₂ →L[ℂ] H₂))]
    (_ : ∀ T : H₁ →L[ℂ] H₁, IsCompactOperator T → T ∈ A)
    (_ : ∀ T : H₂ →L[ℂ] H₂, IsCompactOperator T → T ∈ B)
    (pX : A →⋆ₙₐ[ℂ] C(X, ℂ)) (hpX_cont : Continuous pX) (_ : Function.Surjective pX)
    (_ : ∀ a : A, pX a = 0 ↔ IsCompactOperator (a : H₁ →L[ℂ] H₁))
    (pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)) (hpY_cont : Continuous pY) (_ : Function.Surjective pY)
    (_ : ∀ b : B, pY b = 0 ↔ IsCompactOperator (b : H₂ →L[ℂ] H₂)),
    Function.Bijective (kappaK0 X Y hpX_cont hpY_cont) ∧
      Function.Bijective (kappaK1 X Y hpX_cont hpY_cont) := by
  sorry

end OMA.S_mo_98078
