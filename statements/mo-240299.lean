import Mathlib

/-!
# Quotients embed into a Grassmannian: the step of the construction of Quot schemes

The base is `S = Spec A`, the test scheme is `T = Spec R` with `R` noetherian. The scheme `X_T` is
covered by affine charts `Spec (B i)`, and all sheaves are already twisted by `r`: the pulled back
coherent sheaf `E_T(r)` has sections `E i` on the charts and `Eo i j` on the overlaps, and
`M = π_* E(r)` is the module on the base `S`. A `T`-valued point of the Quot functor is a quotient
`q : E_T → F`, flat over `T`.

The two difficulties in the argument are the following. First, the vanishing of `R¹ π_{T,*} G(r)`.
Second, that a map to the Grassmannian of `π_* E(r)` needs quotients of the pull-back
`(π_* E(r))_T = R ⊗ M`, not of `π_{T,*} (E_T(r))`, and that the two modules may differ.

The theorem says that conditions on the fibres over the points `t` of `T`, which hold for one `r`
that does not depend on `T`, are enough. No comparison of `(π_* E(r))_T` with `π_{T,*}(E_T(r))` and
no statement on `R¹ π_{T,*}` over `T` is assumed.
-/

namespace OMA.S_mo_240299

open TensorProduct

universe u

/-- A coherent sheaf `E_T(r)` on `X_T`, given on affine charts, with the module `M = π_* E(r)` over
the base ring `A` and the evaluation maps `R ⊗ M → E i`. -/
structure SheafData (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] (ι : Type u) where
  /-- coordinate rings of the charts of `X_T` -/
  B : ι → Type u
  [ringB : ∀ i, CommRing (B i)]
  [algB : ∀ i, Algebra R (B i)]
  [ftB : ∀ i, Algebra.FiniteType R (B i)]
  /-- sections over the charts -/
  E : ι → Type u
  [grpE : ∀ i, AddCommGroup (E i)]
  [modE : ∀ i, Module R (E i)]
  [modBE : ∀ i, Module (B i) (E i)]
  [towE : ∀ i, IsScalarTower R (B i) (E i)]
  [finE : ∀ i, Module.Finite (B i) (E i)]
  /-- sections over the overlaps -/
  Eo : ι → ι → Type u
  [grpEo : ∀ i j, AddCommGroup (Eo i j)]
  [modEo : ∀ i j, Module R (Eo i j)]
  /-- restriction from the first chart to the overlap -/
  resl : ∀ i j, E i →ₗ[R] Eo i j
  /-- restriction from the second chart to the overlap -/
  resr : ∀ i j, E j →ₗ[R] Eo i j
  /-- the module `π_* E(r)` on the base -/
  M : Type u
  [grpM : AddCommGroup M]
  [modM : Module A M]
  /-- the evaluation `(π_* E(r))_T → E_T(r)` on the charts -/
  e : ∀ i, (R ⊗[A] M) →ₗ[R] E i
  e_compat : ∀ i j m, resl i j (e i m) = resr i j (e j m)

section
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] {ι : Type u} (X : SheafData A R ι)

instance (i : ι) : CommRing (X.B i) := X.ringB i
instance (i : ι) : Algebra R (X.B i) := X.algB i
instance (i : ι) : Algebra.FiniteType R (X.B i) := X.ftB i
instance (i : ι) : AddCommGroup (X.E i) := X.grpE i
instance (i : ι) : Module R (X.E i) := X.modE i
instance (i : ι) : Module (X.B i) (X.E i) := X.modBE i
instance (i : ι) : IsScalarTower R (X.B i) (X.E i) := X.towE i
instance (i : ι) : Module.Finite (X.B i) (X.E i) := X.finE i
instance (i j : ι) : AddCommGroup (X.Eo i j) := X.grpEo i j
instance (i j : ι) : Module R (X.Eo i j) := X.modEo i j
instance : AddCommGroup X.M := X.grpM
instance : Module A X.M := X.modM

end
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] {ι : Type u}

/-- A quotient `E_T(r) → F(r)`, flat over `T`, with the finite projective module
`N = π_{T,*} F(r)` and the induced map `φ : (π_* E(r))_T → N` on sections. -/
structure FlatQuotient (X : SheafData A R ι) where
  F : ι → Type u
  [grpF : ∀ i, AddCommGroup (F i)]
  [modF : ∀ i, Module R (F i)]
  [modBF : ∀ i, Module (X.B i) (F i)]
  [towF : ∀ i, IsScalarTower R (X.B i) (F i)]
  [flatF : ∀ i, Module.Flat R (F i)]
  Fo : ι → ι → Type u
  [grpFo : ∀ i j, AddCommGroup (Fo i j)]
  [modFo : ∀ i j, Module R (Fo i j)]
  resl : ∀ i j, F i →ₗ[R] Fo i j
  resr : ∀ i j, F j →ₗ[R] Fo i j
  /-- the quotient map on the charts -/
  q : ∀ i, X.E i →ₗ[X.B i] F i
  q_surj : ∀ i, Function.Surjective (q i)
  /-- the quotient map on the overlaps -/
  qo : ∀ i j, X.Eo i j →ₗ[R] Fo i j
  q_resl : ∀ i j x, qo i j (X.resl i j x) = resl i j (q i x)
  q_resr : ∀ i j x, qo i j (X.resr i j x) = resr i j (q j x)
  /-- the module `π_{T,*} F(r)` -/
  N : Type u
  [grpN : AddCommGroup N]
  [modN : Module R N]
  [finN : Module.Finite R N]
  [projN : Module.Projective R N]
  /-- evaluation of sections of `F(r)` on the charts -/
  ev : ∀ i, N →ₗ[R] F i
  ev_compat : ∀ i j n, resl i j (ev i n) = resr i j (ev j n)
  /-- the map on global sections -/
  φ : (R ⊗[A] X.M) →ₗ[R] N
  ev_φ : ∀ i m, ev i (φ m) = q i (X.e i m)

section
variable {X : SheafData A R ι} (Q : FlatQuotient X)

instance (i : ι) : AddCommGroup (Q.F i) := Q.grpF i
instance (i : ι) : Module R (Q.F i) := Q.modF i
instance (i : ι) : Module (X.B i) (Q.F i) := Q.modBF i
instance (i : ι) : IsScalarTower R (X.B i) (Q.F i) := Q.towF i
instance (i : ι) : Module.Flat R (Q.F i) := Q.flatF i
instance (i j : ι) : AddCommGroup (Q.Fo i j) := Q.grpFo i j
instance (i j : ι) : Module R (Q.Fo i j) := Q.modFo i j
instance : AddCommGroup Q.N := Q.grpN
instance : Module R Q.N := Q.modN
instance : Module.Finite R Q.N := Q.finN
instance : Module.Projective R Q.N := Q.projN

end
/-- The base change of a linear map to the residue field of the point `t` of `T`. -/
noncomputable abbrev fib (t : PrimeSpectrum R) {V W : Type u} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) :
    (t.asIdeal.ResidueField ⊗[R] V) →ₗ[R] (t.asIdeal.ResidueField ⊗[R] W) :=
  f.lTensor t.asIdeal.ResidueField

/-- Families of sections of `E_t(r)` on the charts of the fibre `X_t`. -/
abbrev FibreCochain (X : SheafData A R ι) (t : PrimeSpectrum R) : Type u :=
  ∀ i, t.asIdeal.ResidueField ⊗[R] X.E i

/-- The family `x` is a global section of `E_t(r)`, an element of `H⁰(X_t, E_t(r))`. -/
def IsGlobal (X : SheafData A R ι) (t : PrimeSpectrum R) (x : FibreCochain X t) : Prop :=
  ∀ i j, fib t (X.resl i j) (x i) = fib t (X.resr i j) (x j)

/-- The family `x` has values in the kernel `G_t(r)` of `E_t(r) → F_t(r)`. -/
def InKernel {X : SheafData A R ι} (Q : FlatQuotient X) (t : PrimeSpectrum R)
    (x : FibreCochain X t) : Prop :=
  ∀ i, fib t ((Q.q i).restrictScalars R) (x i) = 0

/-- The conditions on the fibre over the point `t`; they concern sheaves on the projective scheme
`X_t` over the field `κ(t)` only. -/
structure RegularAt {X : SheafData A R ι} (Q : FlatQuotient X) (t : PrimeSpectrum R) : Prop where
  /-- sections of `π_* E(r)` give all global sections of `E_t(r)` -/
  sections : ∀ x, IsGlobal X t x → ∃ m, ∀ i, fib t (X.e i) m = x i
  /-- `H¹(X_t, G_t(r)) = 0`, for the Čech cocycles of `G_t(r)` that are coboundaries in `E_t(r)` -/
  h1 : ∀ x : FibreCochain X t,
    (∀ i j, fib t (Q.qo i j) (fib t (X.resl i j) (x i) - fib t (X.resr i j) (x j)) = 0) →
    ∃ g : FibreCochain X t, InKernel Q t g ∧
      ∀ i j, fib t (X.resl i j) (x i) - fib t (X.resr i j) (x j) =
        fib t (X.resl i j) (g i) - fib t (X.resr i j) (g j)
  /-- `G_t(r)` is generated by its global sections -/
  generated : ∀ i (y : t.asIdeal.ResidueField ⊗[R] X.E i),
    fib t ((Q.q i).restrictScalars R) y = 0 →
    y ∈ Submodule.span R {z | ∃ (b : X.B i) (x : FibreCochain X t),
      IsGlobal X t x ∧ InKernel Q t x ∧
        z = fib t ((LinearMap.lsmul (X.B i) (X.E i) b).restrictScalars R) (x i)}
  /-- `N ⊗ κ(t) → H⁰(X_t, F_t(r))` is injective -/
  sectionsF : ∀ n, (∀ i, fib t (Q.ev i) n = 0) → n = 0

/-- Let `R` be noetherian.

(1) If the fibre conditions hold at all points of `T`, then `(π_* E(r))_T → π_{T,*} F(r)` is
surjective, so it is a point of the Grassmannian functor of `π_* E(r)`, and the kernel of
`E_T(r) → F(r)` is generated on every chart by the image of the kernel of this map.

(2) So the map from quotients to points of the Grassmannian is injective: two quotients which give
the same quotient of `(π_* E(r))_T` have the same kernel in `E_T(r)`. -/
theorem main :
    ∀ (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing R] (ι : Type u)
      (X : SheafData A R ι),
      (∀ Q : FlatQuotient X, (∀ t, RegularAt Q t) →
        Function.Surjective Q.φ ∧
        ∀ i, LinearMap.ker (Q.q i) =
          Submodule.span (X.B i) (X.e i '' (LinearMap.ker Q.φ : Set (R ⊗[A] X.M)))) ∧
      (∀ Q Q' : FlatQuotient X, (∀ t, RegularAt Q t) → (∀ t, RegularAt Q' t) →
        LinearMap.ker Q.φ = LinearMap.ker Q'.φ →
        ∀ i, LinearMap.ker (Q.q i) = LinearMap.ker (Q'.q i)) := by
  sorry

end OMA.S_mo_240299
