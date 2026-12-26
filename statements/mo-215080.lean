import Mathlib

/-!
# Simplicity of a rank 2 vector bundle over a principally polarized abelian surface

Source: https://mathoverflow.net/questions/215080

Let `A := Jac(C)` be the Jacobian of a smooth projective complex curve `C` of genus `2`, with
principal polarization `Theta`. Let `E` be a rank `2` holomorphic vector bundle on `A` defined
as a non-trivial extension

`0 -> O_A -> E -> O_A(2 Theta) tensor I_Z -> 0`,

where `Z` is a `0`-dimensional closed subscheme of `A` of length `2`. Is `E` necessarily a
simple vector bundle, i.e., `Hom(E, E) = C`?
-/

namespace OMA.S_mo_215080

/-- A `2 x 2` complex matrix lies in the Siegel upper half-space `H_2` if it is symmetric and
its entrywise imaginary part is positive definite. -/
def IsSiegelUpperHalfTwo (Ω : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Ω.IsSymm ∧ (Ω.map Complex.im).PosDef

/-- The standard `4 x 4` symplectic form over `Z` in `2 x 2` block form. -/
def symplecticForm : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Four `2 x 2` integer matrices form an element of `Sp_4(Z)`. -/
def IsSymplecticBlock (A B C D : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (Matrix.fromBlocks A B C D).transpose * symplecticForm * Matrix.fromBlocks A B C D =
    symplecticForm

/-- A period matrix `Omega` in `H_2` is `Sp_4(Z)`-equivalent to a diagonal product period matrix
`diag(tau_1, tau_2)` with `Im(tau_1) > 0` and `Im(tau_2) > 0`. -/
def IsSp4EquivalentToProduct (Ω : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ τ₁ τ₂ : ℂ, 0 < τ₁.im ∧ 0 < τ₂.im ∧
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℤ,
      IsSymplecticBlock A B C D ∧
      Ω * (C.map Int.cast * Matrix.diagonal ![τ₁, τ₂] + D.map Int.cast) =
        A.map Int.cast * Matrix.diagonal ![τ₁, τ₂] + B.map Int.cast

/-- By Weil's characterization of principally polarized abelian surfaces, `(C^2 / (Z^2 + Omega
Z^2), Theta)` is isomorphic as a principally polarized complex abelian surface to `(Jac(C),
Theta_C)` for a smooth projective complex curve `C` of genus `2` if and only if `Omega in
H_2` is not `Sp_4(Z)`-equivalent to a diagonal product period matrix. -/
def IsGenusTwoJacobianPeriod (Ω : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsSiegelUpperHalfTwo Ω ∧ ¬ IsSp4EquivalentToProduct Ω

/-- Lattice vector `m + Omega n` in `C^2` associated to `m, n in Z^2`. -/
def periodVec (Ω : Matrix (Fin 2) (Fin 2) ℂ) (m n : Fin 2 → ℤ) : Fin 2 → ℂ :=
  (fun i => (m i : ℂ)) + Ω.mulVec (fun i => (n i : ℂ))

/-- The period lattice `Lambda_Omega = Z^2 + Omega Z^2` in `C^2`. -/
def periodLattice (Ω : Matrix (Fin 2) (Fin 2) ℂ) : AddSubgroup (Fin 2 → ℂ) where
  carrier := {v | ∃ m n : Fin 2 → ℤ, v = periodVec Ω m n}
  zero_mem' := ⟨0, 0, funext fun i =>
    Eq.symm ((congr_arg₂ (· + ·) Int.cast_zero
      (congr_fun ((congr_arg Ω.mulVec (funext fun _ => Int.cast_zero)).trans
        (Matrix.mulVec_zero Ω)) i)).trans (add_zero 0))⟩
  add_mem' := fun ⟨m₁, n₁, h₁⟩ ⟨m₂, n₂, h₂⟩ => ⟨m₁ + m₂, n₁ + n₂,
    (congr_arg₂ (· + ·) h₁ h₂).trans (funext fun i =>
      (add_add_add_comm _ _ _ _).trans (congr_arg₂ (· + ·)
        (Int.cast_add (m₁ i) (m₂ i)).symm
        ((congr_fun (Matrix.mulVec_add Ω (fun j => (n₁ j : ℂ))
          (fun j => (n₂ j : ℂ))) i).symm.trans
          (congr_fun (congr_arg Ω.mulVec (funext fun j =>
            (Int.cast_add (n₁ j) (n₂ j)).symm)) i))))⟩
  neg_mem' := fun ⟨m, n, h⟩ => ⟨-m, -n,
    (congr_arg Neg.neg h).trans (funext fun i =>
      (neg_add _ _).trans (congr_arg₂ (· + ·)
        (Int.cast_neg (m i)).symm
        ((congr_fun (Matrix.mulVec_neg (A := Ω) (fun j => (n j : ℂ))) i).symm.trans
          (congr_fun (congr_arg Ω.mulVec (funext fun j =>
            (Int.cast_neg (n j)).symm)) i))))⟩

/-- The complex abelian surface `A_Omega = C^2 / Lambda_Omega`. -/
abbrev AbelianSurface (Ω : Matrix (Fin 2) (Fin 2) ℂ) : Type :=
  (Fin 2 → ℂ) ⧸ periodLattice Ω

/-- The universal covering quotient projection `C^2 -> A_Omega`. -/
def quotMap (Ω : Matrix (Fin 2) (Fin 2) ℂ) : (Fin 2 → ℂ) → AbelianSurface Ω :=
  QuotientAddGroup.mk

/-- The preimage in `C^2` of an open subset `U` of `A_Omega`. -/
def preimageSet (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (U : TopologicalSpace.Opens (AbelianSurface Ω)) : Set (Fin 2 → ℂ) :=
  quotMap Ω ⁻¹' (U : Set (AbelianSurface Ω))

/-- Canonical factor of automorphy `exp(-pi i n^T Omega n - 2 pi i n^T z)` for the symmetric
principal polarization line bundle `O_{A_Omega}(Theta_Omega)`. -/
noncomputable def thetaFactor (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (n : Fin 2 → ℤ) (z : Fin 2 → ℂ) : ℂ :=
  Complex.exp
    (-(Real.pi : ℂ) * Complex.I *
        dotProduct (fun i => (n i : ℂ)) (Ω.mulVec (fun i => (n i : ℂ))) -
      2 * (Real.pi : ℂ) * Complex.I * dotProduct (fun i => (n i : ℂ)) z)

/-- Predicate that a function on `preimageSet Omega U` is holomorphic on `preimageSet Omega U`. -/
def IsHolomorphicOnPreimage (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (U : TopologicalSpace.Opens (AbelianSurface Ω))
    (f : preimageSet Ω U → ℂ) : Prop :=
  ∃ g : (Fin 2 → ℂ) → ℂ,
    DifferentiableOn ℂ g (preimageSet Ω U) ∧ ∀ z : preimageSet Ω U, f z = g z.1

/-- Translation of a point of `preimageSet Omega U` by the lattice vector `m + Omega n`. -/
abbrev shiftPreimage (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (U : TopologicalSpace.Opens (AbelianSurface Ω))
    (m n : Fin 2 → ℤ) (z : preimageSet Ω U) : preimageSet Ω U :=
  ⟨z.1 + periodVec Ω m n,
    let heq : quotMap Ω z.1 = quotMap Ω (z.1 + periodVec Ω m n) :=
      QuotientAddGroup.eq.mpr ⟨m, n, neg_add_cancel_left z.1 (periodVec Ω m n)⟩
    show quotMap Ω (z.1 + periodVec Ω m n) ∈ (U : Set (AbelianSurface Ω)) from heq ▸ z.2⟩

/-- The `C`-algebra `O_{A_Omega}(U)` of holomorphic functions on an open set `U <= A_Omega`. -/
noncomputable def structureRing (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (U : TopologicalSpace.Opens (AbelianSurface Ω)) :
    Subalgebra ℂ (preimageSet Ω U → ℂ) where
  carrier := {f | IsHolomorphicOnPreimage Ω U f ∧
    ∀ (m n : Fin 2 → ℤ) (z : preimageSet Ω U),
      f (shiftPreimage Ω U m n z) = f z}
  mul_mem' := fun hf₁ hf₂ =>
    ⟨Exists.elim hf₁.1 fun g₁ hg₁ => Exists.elim hf₂.1 fun g₂ hg₂ =>
      ⟨g₁ * g₂, hg₁.1.mul hg₂.1, fun z => congr_arg₂ (· * ·) (hg₁.2 z) (hg₂.2 z)⟩,
     fun m n z => congr_arg₂ (· * ·) (hf₁.2 m n z) (hf₂.2 m n z)⟩
  add_mem' := fun hf₁ hf₂ =>
    ⟨Exists.elim hf₁.1 fun g₁ hg₁ => Exists.elim hf₂.1 fun g₂ hg₂ =>
      ⟨g₁ + g₂, hg₁.1.add hg₂.1, fun z => congr_arg₂ (· + ·) (hg₁.2 z) (hg₂.2 z)⟩,
     fun m n z => congr_arg₂ (· + ·) (hf₁.2 m n z) (hf₂.2 m n z)⟩
  algebraMap_mem' c :=
    ⟨⟨fun _ => c, differentiableOn_const c, fun _ => rfl⟩, fun _ _ _ => rfl⟩

/-- Restriction `O_{A_Omega}(U) -> O_{A_Omega}(V)` for open sets `V <= U`. -/
noncomputable def resRing (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    {U V : TopologicalSpace.Opens (AbelianSurface Ω)} (h : V ≤ U) :
    structureRing Ω U →ₐ[ℂ] structureRing Ω V where
  toFun f := ⟨fun z => f.1 ⟨z.1, h z.2⟩,
    ⟨Exists.elim f.2.1 fun g hg =>
      ⟨g, hg.1.mono (Set.preimage_mono h), fun z => hg.2 ⟨z.1, h z.2⟩⟩,
     fun m n z => f.2.2 m n ⟨z.1, h z.2⟩⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Underlying function on `A_Omega` (extended by `0` outside `U`) of a section `f in
O_{A_Omega}(U)`. -/
noncomputable def extendSection (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (U : TopologicalSpace.Opens (AbelianSurface Ω))
    (f : structureRing Ω U) : AbelianSurface Ω → ℂ :=
  Quotient.lift (fun z : Fin 2 → ℂ =>
    @dite ℂ (z ∈ preimageSet Ω U) (Classical.propDecidable _) (fun hz => f.1 ⟨z, hz⟩) (fun _ => 0))
    (fun a b hab =>
      let heq : quotMap Ω a = quotMap Ω b := Quotient.sound hab
      let hmem : -a + b ∈ periodLattice Ω := QuotientAddGroup.leftRel_apply.mp hab
      let hex : ∃ m n : Fin 2 → ℤ, -a + b = periodVec Ω m n := hmem
      Exists.elim hex fun m hex' => Exists.elim hex' fun n hmn =>
      let hba : b = a + periodVec Ω m n :=
        eq_add_of_sub_eq' ((sub_eq_neg_add b a).trans hmn)
      (@dite_eq_iff' ℂ (a ∈ preimageSet Ω U) (Classical.propDecidable _) _ _ _).mpr
        ⟨fun ha =>
          let hb : b ∈ preimageSet Ω U :=
            show quotMap Ω b ∈ (U : Set (AbelianSurface Ω)) from heq ▸ ha
          Eq.symm ((@dif_pos (b ∈ preimageSet Ω U) (Classical.propDecidable _) hb ℂ _ _).trans
            ((congr_arg (fun w : preimageSet Ω U => f.1 w)
              (Subtype.ext hba)).trans (f.2.2 m n ⟨a, ha⟩))),
         fun ha => Eq.symm (@dif_neg (b ∈ preimageSet Ω U) (Classical.propDecidable _)
           (fun hb => ha (show quotMap Ω a ∈ (U : Set (AbelianSurface Ω)) from heq.symm ▸ hb))
           ℂ _ _)⟩)

/-- Canonical ring homomorphism from `O_{A_Omega}(U)` to germs at `x in U`. -/
noncomputable def toGerm (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (U : TopologicalSpace.Opens (AbelianSurface Ω))
    (x : AbelianSurface Ω) (hx : x ∈ U) :
    structureRing Ω U →+* Filter.Germ (nhds x) ℂ :=
  let extEq : ∀ (f : structureRing Ω U) (z : Fin 2 → ℂ) (hz : z ∈ preimageSet Ω U),
      extendSection Ω U f (quotMap Ω z) = f.1 ⟨z, hz⟩ :=
    fun f z hz => @dif_pos (z ∈ preimageSet Ω U) (Classical.propDecidable _) hz ℂ
      (fun h => f.1 ⟨z, h⟩) (fun _ => 0)
  {
  toFun f := (extendSection Ω U f : Filter.Germ (nhds x) ℂ)
  map_one' := Filter.Germ.coe_eq.mpr
    (Filter.eventually_of_mem (U.isOpen.mem_nhds hx) fun y =>
      Quotient.inductionOn y fun z hz => extEq 1 z hz)
  map_mul' f₁ f₂ := Filter.Germ.coe_eq.mpr
    (Filter.eventually_of_mem (U.isOpen.mem_nhds hx) fun y =>
      Quotient.inductionOn y fun z hz =>
        (extEq (f₁ * f₂) z hz).trans
          (congr_arg₂ (· * ·) (extEq f₁ z hz).symm
            (extEq f₂ z hz).symm))
  map_zero' := Filter.Germ.coe_eq.mpr
    (Filter.eventually_of_mem (U.isOpen.mem_nhds hx) fun y =>
      Quotient.inductionOn y fun z hz => extEq 0 z hz)
  map_add' f₁ f₂ := Filter.Germ.coe_eq.mpr
    (Filter.eventually_of_mem (U.isOpen.mem_nhds hx) fun y =>
      Quotient.inductionOn y fun z hz =>
        (extEq (f₁ + f₂) z hz).trans
          (congr_arg₂ (· + ·) (extEq f₁ z hz).symm
            (extEq f₂ z hz).symm))
 }

/-- The stalk `O_{A_Omega, x}` of holomorphic germs at `x in A_Omega`. -/
noncomputable def stalkRing (Ω : Matrix (Fin 2) (Fin 2) ℂ) (x : AbelianSurface Ω) :
    Subring (Filter.Germ (nhds x) ℂ) :=
  let germRes : ∀ {U V : TopologicalSpace.Opens (AbelianSurface Ω)} (h : V ≤ U)
      (hx : x ∈ V) (f : structureRing Ω U),
      toGerm Ω V x hx (resRing Ω h f) = toGerm Ω U x (h hx) f :=
    fun {U V} h hx f =>
      show (extendSection Ω V (resRing Ω h f) : Filter.Germ (nhds x) ℂ) =
          (extendSection Ω U f : Filter.Germ (nhds x) ℂ) from
      Filter.Germ.coe_eq.mpr
        (Filter.eventually_of_mem (V.isOpen.mem_nhds hx) fun y =>
          Quotient.inductionOn y fun z hz =>
            (@dif_pos (z ∈ preimageSet Ω V) (Classical.propDecidable _) hz ℂ
              (fun h' => (resRing Ω h f).1 ⟨z, h'⟩) (fun _ => 0)).trans
              (@dif_pos (z ∈ preimageSet Ω U) (Classical.propDecidable _) (h hz) ℂ
                (fun h' => f.1 ⟨z, h'⟩) (fun _ => 0)).symm)
  {
  carrier := {γ | ∃ (U : TopologicalSpace.Opens (AbelianSurface Ω)) (hx : x ∈ U)
    (f : structureRing Ω U), toGerm Ω U x hx f = γ}
  mul_mem' := fun ⟨U₁, hx₁, f₁, hf₁⟩ ⟨U₂, hx₂, f₂, hf₂⟩ =>
    ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, resRing Ω inf_le_left f₁ * resRing Ω inf_le_right f₂,
      ((toGerm Ω (U₁ ⊓ U₂) x ⟨hx₁, hx₂⟩).map_mul _ _).trans
        (congr_arg₂ (· * ·)
          ((germRes inf_le_left ⟨hx₁, hx₂⟩ f₁).trans hf₁)
          ((germRes inf_le_right ⟨hx₁, hx₂⟩ f₂).trans hf₂))⟩
  one_mem' := ⟨⊤, trivial, 1, (toGerm Ω ⊤ x trivial).map_one⟩
  add_mem' := fun ⟨U₁, hx₁, f₁, hf₁⟩ ⟨U₂, hx₂, f₂, hf₂⟩ =>
    ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, resRing Ω inf_le_left f₁ + resRing Ω inf_le_right f₂,
      ((toGerm Ω (U₁ ⊓ U₂) x ⟨hx₁, hx₂⟩).map_add _ _).trans
        (congr_arg₂ (· + ·)
          ((germRes inf_le_left ⟨hx₁, hx₂⟩ f₁).trans hf₁)
          ((germRes inf_le_right ⟨hx₁, hx₂⟩ f₂).trans hf₂))⟩
  zero_mem' := ⟨⊤, trivial, 0, (toGerm Ω ⊤ x trivial).map_zero⟩
  neg_mem' := fun ⟨U, hx, f, hf⟩ =>
    ⟨U, hx, -f, ((toGerm Ω U x hx).map_neg f).trans (congr_arg Neg.neg hf)⟩ }

/-- Canonical ring map `O_{A_Omega}(U) -> O_{A_Omega, x}` for `x in U`. -/
noncomputable def toStalk (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (U : TopologicalSpace.Opens (AbelianSurface Ω))
    (x : AbelianSurface Ω) (hx : x ∈ U) :
    structureRing Ω U →+* stalkRing Ω x where
  toFun f := ⟨toGerm Ω U x hx f, U, hx, f, rfl⟩
  map_one' := Subtype.ext (toGerm Ω U x hx).map_one
  map_mul' f₁ f₂ := Subtype.ext ((toGerm Ω U x hx).map_mul f₁ f₂)
  map_zero' := Subtype.ext (toGerm Ω U x hx).map_zero
  map_add' f₁ f₂ := Subtype.ext ((toGerm Ω U x hx).map_add f₁ f₂)

/-- Canonical `C`-algebra structure on the stalk `O_{A_Omega, x}` via constant germs. -/
noncomputable abbrev stalkAlgebra (Ω : Matrix (Fin 2) (Fin 2) ℂ) (x : AbelianSurface Ω) :
    Algebra ℂ (stalkRing Ω x) :=
  ((toStalk Ω ⊤ x trivial).comp (algebraMap ℂ (structureRing Ω ⊤))).toAlgebra

/-- The stalk ideal in `O_{A_Omega, x}` generated by a family of ideals `I(U) <=
O_{A_Omega}(U)`. -/
noncomputable def stalkIdealOf (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (I : ∀ U : TopologicalSpace.Opens (AbelianSurface Ω), Ideal (structureRing Ω U))
    (x : AbelianSurface Ω) : Ideal (stalkRing Ω x) :=
  ⨆ (U : TopologicalSpace.Opens (AbelianSurface Ω)), ⨆ (hx : x ∈ U),
    Ideal.map (toStalk Ω U x hx) (I U)

/-- A coherent sheaf of ideals `I_Z <= O_{A_Omega}`, defining a closed complex analytic
subscheme `Z` of `A_Omega` (locally finitely generated on stalks, hence coherent by Oka's
theorem). -/
structure IdealSheaf (Ω : Matrix (Fin 2) (Fin 2) ℂ) where
  ideal : ∀ U : TopologicalSpace.Opens (AbelianSurface Ω), Ideal (structureRing Ω U)
  res_mem : ∀ {U V : TopologicalSpace.Opens (AbelianSurface Ω)} (h : V ≤ U)
    {f : structureRing Ω U}, f ∈ ideal U → resRing Ω h f ∈ ideal V
  local_mem : ∀ {U : TopologicalSpace.Opens (AbelianSurface Ω)} (f : structureRing Ω U),
    (∀ x ∈ U, ∃ (V : TopologicalSpace.Opens (AbelianSurface Ω)) (hVU : V ≤ U),
      x ∈ V ∧ resRing Ω hVU f ∈ ideal V) → f ∈ ideal U
  coherent : ∀ x : AbelianSurface Ω,
    ∃ (U : TopologicalSpace.Opens (AbelianSurface Ω)) (gens : Finset (structureRing Ω U)),
      x ∈ U ∧ (gens : Set (structureRing Ω U)) ⊆ ideal U ∧
      ∀ (y : AbelianSurface Ω) (hy : y ∈ U),
        stalkIdealOf Ω ideal y =
          Ideal.span (toStalk Ω U y hy '' (gens : Set (structureRing Ω U)))

/-- A closed subscheme `Z` defined by `I_Z` is `0`-dimensional of length `2`: its support `{x in
A_Omega | I_{Z, x} != O_{A_Omega, x}}` is finite, each quotient `O_{A_Omega, x} / I_{Z, x}`
is finite-dimensional over `C`, and the sum of `dim_C (O_{A_Omega, x} / I_{Z, x})` over the
support equals `2`. -/
def IsZeroDimLengthTwo (Ω : Matrix (Fin 2) (Fin 2) ℂ) (Z : IdealSheaf Ω) : Prop :=
  ∃ S : Finset (AbelianSurface Ω),
    (∀ x : AbelianSurface Ω, x ∈ S ↔ stalkIdealOf Ω Z.ideal x ≠ ⊤) ∧
    (∀ x ∈ S,
      letI : Algebra ℂ (stalkRing Ω x) := stalkAlgebra Ω x
      Module.Finite ℂ (stalkRing Ω x ⧸ stalkIdealOf Ω Z.ideal x)) ∧
    ∑ x ∈ S,
      (letI : Algebra ℂ (stalkRing Ω x) := stalkAlgebra Ω x
       Module.finrank ℂ (stalkRing Ω x ⧸ stalkIdealOf Ω Z.ideal x)) = 2

/-- A sheaf of `O_{A_Omega}`-modules on `A_Omega`. -/
structure OModuleSheaf (Ω : Matrix (Fin 2) (Fin 2) ℂ) where
  sec : TopologicalSpace.Opens (AbelianSurface Ω) → Type
  instAdd : ∀ U, AddCommGroup (sec U)
  instMod : ∀ U, @Module (structureRing Ω U) (sec U) _ (instAdd U).toAddCommMonoid
  res : ∀ {U V : TopologicalSpace.Opens (AbelianSurface Ω)}, V ≤ U → sec U → sec V
  res_id : ∀ (U : TopologicalSpace.Opens (AbelianSurface Ω)) (s : sec U), res (le_refl U) s = s
  res_comp : ∀ {U V W : TopologicalSpace.Opens (AbelianSurface Ω)} (hWV : W ≤ V) (hVU : V ≤ U)
    (s : sec U), res hWV (res hVU s) = res (le_trans hWV hVU) s
  res_add : ∀ {U V : TopologicalSpace.Opens (AbelianSurface Ω)} (h : V ≤ U) (s t : sec U),
    @HAdd.hAdd _ _ _ (@instHAdd _ (instAdd V).toAdd) (res h s) (res h t) =
      res h (@HAdd.hAdd _ _ _ (@instHAdd _ (instAdd U).toAdd) s t)
  res_smul : ∀ {U V : TopologicalSpace.Opens (AbelianSurface Ω)} (h : V ≤ U)
    (f : structureRing Ω U) (s : sec U),
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (instMod V).toSMul) (resRing Ω h f) (res h s) =
      res h (@HSMul.hSMul _ _ _ (@instHSMul _ _ (instMod U).toSMul) f s)
  locality : ∀ {U : TopologicalSpace.Opens (AbelianSurface Ω)} {ι : Type}
    (cover : ι → TopologicalSpace.Opens (AbelianSurface Ω)) (hle : ∀ i, cover i ≤ U)
    (_hcov : (U : Set (AbelianSurface Ω)) ⊆ ⋃ i, (cover i : Set (AbelianSurface Ω)))
    (s t : sec U), (∀ i, res (hle i) s = res (hle i) t) → s = t
  gluing : ∀ {U : TopologicalSpace.Opens (AbelianSurface Ω)} {ι : Type}
    (cover : ι → TopologicalSpace.Opens (AbelianSurface Ω)) (hle : ∀ i, cover i ≤ U)
    (_hcov : (U : Set (AbelianSurface Ω)) ⊆ ⋃ i, (cover i : Set (AbelianSurface Ω)))
    (sf : ∀ i, sec (cover i)),
    (∀ i j, res (@inf_le_left _ _ (cover i) (cover j)) (sf i) =
      res (@inf_le_right _ _ (cover i) (cover j)) (sf j)) →
    ∃ s : sec U, ∀ i, res (hle i) s = sf i

/-- Helper gluing function for holomorphic sections over an open cover of `U`. -/
noncomputable def gluedPreimageFun (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    {U : TopologicalSpace.Opens (AbelianSurface Ω)} {ι : Type}
    (cover : ι → TopologicalSpace.Opens (AbelianSurface Ω))
    (hcov : (U : Set (AbelianSurface Ω)) ⊆ ⋃ i, (cover i : Set (AbelianSurface Ω)))
    (sf : ∀ i, preimageSet Ω (cover i) → ℂ) : preimageSet Ω U → ℂ :=
  fun z =>
    let hex : ∃ i, quotMap Ω z.1 ∈ (cover i : Set (AbelianSurface Ω)) :=
      Set.mem_iUnion.mp (hcov z.2)
    sf (Classical.choose hex) ⟨z.1, Classical.choose_spec hex⟩

/-- Compatible holomorphic functions on an open cover glue to a holomorphic function on `U`. -/
noncomputable def gluedHolomorphicFun (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    {U : TopologicalSpace.Opens (AbelianSurface Ω)} {ι : Type}
    (cover : ι → TopologicalSpace.Opens (AbelianSurface Ω))
    (hle : ∀ i, cover i ≤ U)
    (hcov : (U : Set (AbelianSurface Ω)) ⊆ ⋃ i, (cover i : Set (AbelianSurface Ω)))
    (sf : ∀ i, preimageSet Ω (cover i) → ℂ)
    (hholo : ∀ i, IsHolomorphicOnPreimage Ω (cover i) (sf i))
    (hcompat : ∀ i j (z : preimageSet Ω (cover i ⊓ cover j)),
      sf i ⟨z.1, z.2.1⟩ = sf j ⟨z.1, z.2.2⟩) :
    {g : preimageSet Ω U → ℂ // IsHolomorphicOnPreimage Ω U g ∧
      ∀ i (z : preimageSet Ω (cover i)), g ⟨z.1, hle i z.2⟩ = sf i z} :=
  let heq : ∀ i (z : preimageSet Ω (cover i)),
      gluedPreimageFun Ω cover hcov sf ⟨z.1, hle i z.2⟩ = sf i z :=
    fun i z =>
      let hex : ∃ j, quotMap Ω z.1 ∈ (cover j : Set (AbelianSurface Ω)) :=
        Set.mem_iUnion.mp (hcov (hle i z.2))
      hcompat (Classical.choose hex) i ⟨z.1, ⟨Classical.choose_spec hex, z.2⟩⟩
  ⟨gluedPreimageFun Ω cover hcov sf,
   ⟨⟨fun w => @dite ℂ (w ∈ preimageSet Ω U) (Classical.propDecidable _)
        (fun hw => gluedPreimageFun Ω cover hcov sf ⟨w, hw⟩) (fun _ => 0),
     fun _ hw =>
       Exists.elim (Set.mem_iUnion.mp (hcov hw)) fun i hi =>
       Exists.elim (hholo i) fun _ hgi =>
       let hopen : IsOpen (preimageSet Ω (cover i)) :=
         (cover i).isOpen.preimage continuous_quot_mk
       ((hgi.1.differentiableAt (hopen.mem_nhds hi)).congr_of_eventuallyEq
         (Filter.eventually_of_mem (hopen.mem_nhds hi) fun y hy =>
           (@dif_pos (y ∈ preimageSet Ω U) (Classical.propDecidable _) (hle i hy) ℂ _ _).trans
             ((heq i ⟨y, hy⟩).trans (hgi.2 ⟨y, hy⟩)))).differentiableWithinAt,
     fun z => (@dif_pos (z.1 ∈ preimageSet Ω U) (Classical.propDecidable _) z.2 ℂ
       (fun hw => gluedPreimageFun Ω cover hcov sf ⟨z.1, hw⟩) (fun _ => 0)).symm⟩,
    heq⟩⟩

/-- The structure sheaf `O_{A_Omega}` as an `O_{A_Omega}`-module. -/
noncomputable def structureSheaf (Ω : Matrix (Fin 2) (Fin 2) ℂ) : OModuleSheaf Ω where
  sec U := structureRing Ω U
  instAdd _ := inferInstance
  instMod _ := inferInstance
  res h f := resRing Ω h f
  res_id _ _ := rfl
  res_comp _ _ _ := rfl
  res_add _ _ _ := rfl
  res_smul _ _ _ := rfl
  locality _ _ hcov _ _ hst := Subtype.ext (funext fun z =>
    Exists.elim (Set.mem_iUnion.mp (hcov z.2)) fun i hi =>
    congr_fun (congr_arg Subtype.val (hst i)) ⟨z.1, hi⟩)
  gluing cover hle hcov sf hcompat :=
    let hcomp : ∀ i j (z : preimageSet Ω (cover i ⊓ cover j)),
        (sf i).1 ⟨z.1, z.2.1⟩ = (sf j).1 ⟨z.1, z.2.2⟩ :=
      fun i j z => congr_fun (congr_arg Subtype.val (hcompat i j)) z
    ⟨⟨gluedPreimageFun Ω cover hcov (fun i => (sf i).1),
      (gluedHolomorphicFun Ω cover hle hcov (fun i => (sf i).1)
        (fun i => (sf i).2.1) hcomp).2.1,
      fun m n z =>
        let ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov z.2)
        (((gluedHolomorphicFun Ω cover hle hcov (fun j => (sf j).1)
        (fun j => (sf j).2.1) hcomp).2.2 i
          (shiftPreimage Ω (cover i) m n ⟨z.1, hi⟩)).trans
          ((sf i).2.2 m n ⟨z.1, hi⟩)).trans
          ((gluedHolomorphicFun Ω cover hle hcov (fun j => (sf j).1)
        (fun j => (sf j).2.1) hcomp).2.2 i ⟨z.1, hi⟩).symm⟩,
     fun i => Subtype.ext (funext fun z =>
       (gluedHolomorphicFun Ω cover hle hcov (fun j => (sf j).1)
        (fun j => (sf j).2.1) hcomp).2.2 i z)⟩

/-- Holomorphic sections of `O_{A_Omega}(k Theta_Omega)` over `U`. -/
def IsThetaSection (Ω : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ)
    (U : TopologicalSpace.Opens (AbelianSurface Ω))
    (s : preimageSet Ω U → ℂ) : Prop :=
  IsHolomorphicOnPreimage Ω U s ∧
    ∀ (m n : Fin 2 → ℤ) (z : preimageSet Ω U),
      s (shiftPreimage Ω U m n z) =
        thetaFactor Ω n z.1 ^ k * s z

/-- Local sections of the subsheaf `O_{A_Omega}(k Theta_Omega) (x)_{O_{A_Omega}} I_Z <=
O_{A_Omega}(k Theta_Omega)` on `U` (canonically isomorphic to the tensor product since
`O_{A_Omega}(k Theta_Omega)` is locally free of rank `1`, hence flat over `O_{A_Omega}`). -/
def IsTwistedIdealSection (Ω : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (Z : IdealSheaf Ω)
    (U : TopologicalSpace.Opens (AbelianSurface Ω))
    (s : preimageSet Ω U → ℂ) : Prop :=
  IsThetaSection Ω k U s ∧
    ∀ x ∈ U, ∃ (V : TopologicalSpace.Opens (AbelianSurface Ω)) (hVU : V ≤ U),
      x ∈ V ∧ (fun z : preimageSet Ω V => s ⟨z.1, hVU z.2⟩) ∈
        Submodule.span ℂ {w : preimageSet Ω V → ℂ |
          ∃ (f : structureRing Ω V) (t : preimageSet Ω V → ℂ),
            f ∈ Z.ideal V ∧ IsThetaSection Ω k V t ∧ w = f.1 * t}

/-- Sections of `O_{A_Omega}(k Theta_Omega) (x) I_Z` over `U` as an `O_{A_Omega}(U)`-submodule
of functions. -/
noncomputable def twistedIdealSubmodule (Ω : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ)
    (Z : IdealSheaf Ω) (U : TopologicalSpace.Opens (AbelianSurface Ω)) :
    Submodule (structureRing Ω U) (preimageSet Ω U → ℂ) where
  carrier := {s | IsTwistedIdealSection Ω k Z U s}
  zero_mem' :=
    ⟨⟨⟨fun _ => 0, differentiableOn_const 0, fun _ => rfl⟩,
      fun _ _ _ => (mul_zero _).symm⟩,
     fun _ hx => ⟨U, le_refl U, hx, Submodule.zero_mem _⟩⟩
  add_mem' := fun hs₁ hs₂ =>
    ⟨⟨Exists.elim hs₁.1.1 fun g₁ hg₁ => Exists.elim hs₂.1.1 fun g₂ hg₂ =>
        ⟨g₁ + g₂, hg₁.1.add hg₂.1, fun z => congr_arg₂ (· + ·) (hg₁.2 z) (hg₂.2 z)⟩,
      fun m n z => (congr_arg₂ (· + ·) (hs₁.1.2 m n z) (hs₂.1.2 m n z)).trans
        (mul_add _ _ _).symm⟩,
     fun x hx =>
       Exists.elim (hs₁.2 x hx) fun V₁ h1 => Exists.elim h1 fun hV₁ h1' =>
       Exists.elim (hs₂.2 x hx) fun V₂ h2 => Exists.elim h2 fun _ h2' =>
       let genSet := {w : preimageSet Ω (V₁ ⊓ V₂) → ℂ |
         ∃ (f : structureRing Ω (V₁ ⊓ V₂)) (t : preimageSet Ω (V₁ ⊓ V₂) → ℂ),
           f ∈ Z.ideal (V₁ ⊓ V₂) ∧ IsThetaSection Ω k (V₁ ⊓ V₂) t ∧ w = f.1 * t}
       let r₁ : (preimageSet Ω V₁ → ℂ) →ₗ[ℂ] (preimageSet Ω (V₁ ⊓ V₂) → ℂ) :=
         { toFun := fun u z => u ⟨z.1, z.2.1⟩, map_add' := fun _ _ => rfl,
           map_smul' := fun _ _ => rfl }
       let r₂ : (preimageSet Ω V₂ → ℂ) →ₗ[ℂ] (preimageSet Ω (V₁ ⊓ V₂) → ℂ) :=
         { toFun := fun u z => u ⟨z.1, z.2.2⟩, map_add' := fun _ _ => rfl,
           map_smul' := fun _ _ => rfl }
       ⟨V₁ ⊓ V₂, le_trans inf_le_left hV₁, ⟨h1'.1, h2'.1⟩,
         Submodule.add_mem _
           (Submodule.span_induction (p := fun u _ => r₁ u ∈ Submodule.span ℂ genSet)
             (fun _ hex => Exists.elim hex fun f hex => Exists.elim hex fun t hft =>
               let hf := hft.1; let ht := hft.2.1; let hw := hft.2.2
               Submodule.subset_span (s := genSet)
                 ⟨resRing Ω inf_le_left f, fun z => t ⟨z.1, z.2.1⟩,
                  Z.res_mem inf_le_left hf,
                  ⟨Exists.elim ht.1 fun g hg =>
                    ⟨g, hg.1.mono (Set.preimage_mono inf_le_left), fun z => hg.2 ⟨z.1, z.2.1⟩⟩,
                   fun m n z => ht.2 m n ⟨z.1, z.2.1⟩⟩,
                  congr_arg r₁ hw⟩)
             (r₁.map_zero.symm ▸ Submodule.zero_mem _)
             (fun x₁ x₂ _ _ ha hb => (r₁.map_add x₁ x₂).symm ▸ Submodule.add_mem _ ha hb)
             (fun c x₁ _ ha => (r₁.map_smul c x₁).symm ▸ Submodule.smul_mem _ c ha) h1'.2)
           (Submodule.span_induction (p := fun u _ => r₂ u ∈ Submodule.span ℂ genSet)
             (fun _ hex => Exists.elim hex fun f hex => Exists.elim hex fun t hft =>
               let hf := hft.1; let ht := hft.2.1; let hw := hft.2.2
               Submodule.subset_span (s := genSet)
                 ⟨resRing Ω inf_le_right f, fun z => t ⟨z.1, z.2.2⟩,
                  Z.res_mem inf_le_right hf,
                  ⟨Exists.elim ht.1 fun g hg =>
                    ⟨g, hg.1.mono (Set.preimage_mono inf_le_right), fun z => hg.2 ⟨z.1, z.2.2⟩⟩,
                   fun m n z => ht.2 m n ⟨z.1, z.2.2⟩⟩,
                  congr_arg r₂ hw⟩)
             (r₂.map_zero.symm ▸ Submodule.zero_mem _)
             (fun x₁ x₂ _ _ ha hb => (r₂.map_add x₁ x₂).symm ▸ Submodule.add_mem _ ha hb)
             (fun c x₁ _ ha => (r₂.map_smul c x₁).symm ▸ Submodule.smul_mem _ c ha) h2'.2)⟩⟩
  smul_mem' := fun a {_} hs =>
    ⟨⟨Exists.elim a.2.1 fun ga hga => Exists.elim hs.1.1 fun gs hgs =>
        ⟨ga * gs, hga.1.mul hgs.1, fun z => congr_arg₂ (· * ·) (hga.2 z) (hgs.2 z)⟩,
      fun m n z => (congr_arg₂ (· * ·) (a.2.2 m n z) (hs.1.2 m n z)).trans
        (mul_left_comm _ _ _)⟩,
     fun x hx =>
       Exists.elim (hs.2 x hx) fun V hV => Exists.elim hV fun hVU hV' =>
       let genSet := {w : preimageSet Ω V → ℂ |
         ∃ (f : structureRing Ω V) (t : preimageSet Ω V → ℂ),
           f ∈ Z.ideal V ∧ IsThetaSection Ω k V t ∧ w = f.1 * t}
       let mulMap : (preimageSet Ω V → ℂ) →ₗ[ℂ] (preimageSet Ω V → ℂ) :=
         { toFun := fun u => (resRing Ω hVU a).1 * u
           map_add' := fun u₁ u₂ => mul_add _ u₁ u₂
           map_smul' := fun c u => mul_smul_comm c (resRing Ω hVU a).1 u }
       ⟨V, hVU, hV'.1,
         Submodule.span_induction (p := fun u _ => mulMap u ∈ Submodule.span ℂ genSet)
           (fun _ hex => Exists.elim hex fun f hex => Exists.elim hex fun t hft =>
             let hf := hft.1; let ht := hft.2.1; let hw := hft.2.2
             Submodule.subset_span (s := genSet)
               ⟨resRing Ω hVU a * f, t, (Z.ideal V).mul_mem_left _ hf, ht,
                (congr_arg mulMap hw).trans (mul_assoc _ _ _).symm⟩)
           (mulMap.map_zero.symm ▸ Submodule.zero_mem _)
           (fun x₁ x₂ _ _ ha hb => (mulMap.map_add x₁ x₂).symm ▸ Submodule.add_mem _ ha hb)
           (fun c x₁ _ ha => (mulMap.map_smul c x₁).symm ▸ Submodule.smul_mem _ c ha) hV'.2⟩⟩

/-- The `O_{A_Omega}`-module sheaf `O_{A_Omega}(k Theta_Omega) (x)_{O_{A_Omega}} I_Z`. -/
noncomputable def twistedIdealSheaf (Ω : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ)
    (Z : IdealSheaf Ω) : OModuleSheaf Ω where
  sec U := twistedIdealSubmodule Ω k Z U
  instAdd _ := inferInstance
  instMod _ := inferInstance
  res {_ V} h s := ⟨fun z => s.1 ⟨z.1, h z.2⟩,
    ⟨⟨Exists.elim s.2.1.1 fun g hg =>
        ⟨g, hg.1.mono (Set.preimage_mono h), fun z => hg.2 ⟨z.1, h z.2⟩⟩,
      fun m n z => s.2.1.2 m n ⟨z.1, h z.2⟩⟩,
     fun x hx =>
       Exists.elim (s.2.2 x (h hx)) fun W hW =>
       Exists.elim hW fun _ hW' =>
       let genSet := {w : preimageSet Ω (V ⊓ W) → ℂ |
         ∃ (f : structureRing Ω (V ⊓ W)) (t : preimageSet Ω (V ⊓ W) → ℂ),
           f ∈ Z.ideal (V ⊓ W) ∧ IsThetaSection Ω k (V ⊓ W) t ∧ w = f.1 * t}
       let rMap : (preimageSet Ω W → ℂ) →ₗ[ℂ] (preimageSet Ω (V ⊓ W) → ℂ) :=
         { toFun := fun u z => u ⟨z.1, z.2.2⟩
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl }
       ⟨V ⊓ W, inf_le_left, ⟨hx, hW'.1⟩,
         Submodule.span_induction (p := fun u _ => rMap u ∈ Submodule.span ℂ genSet)
           (fun _ hex => Exists.elim hex fun f hex => Exists.elim hex fun t hft =>
             Submodule.subset_span (s := genSet)
               ⟨resRing Ω inf_le_right f, fun z => t ⟨z.1, z.2.2⟩,
                Z.res_mem inf_le_right hft.1,
                ⟨Exists.elim hft.2.1.1 fun g hg =>
                  ⟨g, hg.1.mono (Set.preimage_mono inf_le_right),
                    fun z => hg.2 ⟨z.1, z.2.2⟩⟩,
                 fun m n z => hft.2.1.2 m n ⟨z.1, z.2.2⟩⟩,
                congr_arg rMap hft.2.2⟩)
           (rMap.map_zero.symm ▸ Submodule.zero_mem _)
           (fun x₁ x₂ _ _ ha hb => (rMap.map_add x₁ x₂).symm ▸ Submodule.add_mem _ ha hb)
           (fun c x₁ _ ha => (rMap.map_smul c x₁).symm ▸ Submodule.smul_mem _ c ha)
           hW'.2⟩⟩⟩
  res_id _ _ := rfl
  res_comp _ _ _ := rfl
  res_add _ _ _ := rfl
  res_smul _ _ _ := rfl
  locality _ _ hcov _ _ hst := Subtype.ext (funext fun z =>
    Exists.elim (Set.mem_iUnion.mp (hcov z.2)) fun i hi =>
    congr_fun (congr_arg Subtype.val (hst i)) ⟨z.1, hi⟩)
  gluing cover hle hcov sf hcompat :=
    let hcomp : ∀ i j (z : preimageSet Ω (cover i ⊓ cover j)),
        (sf i).1 ⟨z.1, z.2.1⟩ = (sf j).1 ⟨z.1, z.2.2⟩ :=
      fun i j z => congr_fun (congr_arg Subtype.val (hcompat i j)) z
    let sFun := gluedPreimageFun Ω cover hcov (fun i => (sf i).1)
    let heq : ∀ i (z : preimageSet Ω (cover i)), sFun ⟨z.1, hle i z.2⟩ = (sf i).1 z :=
      (gluedHolomorphicFun Ω cover hle hcov (fun j => (sf j).1)
        (fun j => (sf j).2.1.1) hcomp).2.2
    ⟨⟨sFun,
      show IsTwistedIdealSection Ω k Z _ sFun from
      ⟨⟨(gluedHolomorphicFun Ω cover hle hcov (fun i => (sf i).1)
        (fun i => (sf i).2.1.1) hcomp).2.1,
        fun m n z =>
          Exists.elim (Set.mem_iUnion.mp (hcov z.2)) fun i hi =>
          ((heq i (shiftPreimage Ω (cover i) m n ⟨z.1, hi⟩)).trans
            ((sf i).2.1.2 m n ⟨z.1, hi⟩)).trans
            (congr_arg (thetaFactor Ω n z.1 ^ k * ·) (heq i ⟨z.1, hi⟩).symm)⟩,
       fun x hx =>
         Exists.elim (Set.mem_iUnion.mp (hcov hx)) fun i hi =>
         Exists.elim ((sf i).2.2 x hi) fun V hV =>
         Exists.elim hV fun hVi hV' =>
         let hfun : (fun z : preimageSet Ω V => (sf i).1 ⟨z.1, hVi z.2⟩) =
             (fun z : preimageSet Ω V => sFun ⟨z.1, hle i (hVi z.2)⟩) :=
           funext fun z => (heq i ⟨z.1, hVi z.2⟩).symm
         ⟨V, le_trans hVi (hle i), hV'.1, hfun ▸ hV'.2⟩⟩⟩,
     fun i => Subtype.ext (funext fun z => heq i z)⟩

/-- Morphism of sheaves of `O_{A_Omega}`-modules. -/
structure OModuleHom (Ω : Matrix (Fin 2) (Fin 2) ℂ) (F G : OModuleSheaf Ω) where
  app : ∀ U : TopologicalSpace.Opens (AbelianSurface Ω), F.sec U → G.sec U
  map_add : ∀ (U : TopologicalSpace.Opens (AbelianSurface Ω)) (s t : F.sec U),
    app U (@HAdd.hAdd _ _ _ (@instHAdd _ (F.instAdd U).toAdd) s t) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (G.instAdd U).toAdd) (app U s) (app U t)
  map_smul : ∀ (U : TopologicalSpace.Opens (AbelianSurface Ω))
    (f : structureRing Ω U) (s : F.sec U),
    app U (@HSMul.hSMul _ _ _ (@instHSMul _ _ (F.instMod U).toSMul) f s) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (G.instMod U).toSMul) f (app U s)
  naturality : ∀ {U V : TopologicalSpace.Opens (AbelianSurface Ω)} (h : V ≤ U) (s : F.sec U),
    app V (F.res h s) = G.res h (app U s)

/-- An `O_{A_Omega}`-module `E` is locally free of rank `2` (a rank `2` holomorphic vector
bundle on `A_Omega`): every point has an open neighborhood `U` over which `E|_U ~=
O_{A_Omega}|_U (+) O_{A_Omega}|_U`. -/
def IsLocallyFreeRankTwo (Ω : Matrix (Fin 2) (Fin 2) ℂ) (E : OModuleSheaf Ω) : Prop :=
  ∀ x : AbelianSurface Ω,
    ∃ (U : TopologicalSpace.Opens (AbelianSurface Ω))
      (triv : ∀ (V : TopologicalSpace.Opens (AbelianSurface Ω)), V ≤ U →
        E.sec V ≃ structureRing Ω V × structureRing Ω V),
      x ∈ U ∧
      (∀ (V : TopologicalSpace.Opens (AbelianSurface Ω)) (hV : V ≤ U) (s t : E.sec V),
        triv V hV (@HAdd.hAdd _ _ _ (@instHAdd _ (E.instAdd V).toAdd) s t) =
          triv V hV s + triv V hV t) ∧
      (∀ (V : TopologicalSpace.Opens (AbelianSurface Ω)) (hV : V ≤ U)
        (f : structureRing Ω V) (s : E.sec V),
        triv V hV (@HSMul.hSMul _ _ _ (@instHSMul _ _ (E.instMod V).toSMul) f s) =
          f • triv V hV s) ∧
      (∀ (V W : TopologicalSpace.Opens (AbelianSurface Ω)) (hWV : W ≤ V) (hVU : V ≤ U)
        (s : E.sec V),
        triv W (le_trans hWV hVU) (E.res hWV s) =
          (resRing Ω hWV (triv V hVU s).1, resRing Ω hWV (triv V hVU s).2))

/-- Exactness of a short sequence `0 -> F -> E -> G -> 0` of `O_{A_Omega}`-modules. -/
def IsShortExact (Ω : Matrix (Fin 2) (Fin 2) ℂ) (F E G : OModuleSheaf Ω)
    (ι : OModuleHom Ω F E) (π : OModuleHom Ω E G) : Prop :=
  (∀ U, Function.Injective (ι.app U)) ∧
  (∀ U (s : F.sec U), π.app U (ι.app U s) = (G.instAdd U).zero) ∧
  (∀ U (e : E.sec U), π.app U e = (G.instAdd U).zero →
    ∀ x ∈ U, ∃ (V : TopologicalSpace.Opens (AbelianSurface Ω)) (hVU : V ≤ U) (s : F.sec V),
      x ∈ V ∧ ι.app V s = E.res hVU e) ∧
  (∀ U (g : G.sec U),
    ∀ x ∈ U, ∃ (V : TopologicalSpace.Opens (AbelianSurface Ω)) (hVU : V ≤ U) (e : E.sec V),
      x ∈ V ∧ π.app V e = G.res hVU g)

/-- Splitting of an extension `0 -> F -> E -> G -> 0` of `O_{A_Omega}`-modules (equivalent to
triviality of its Yoneda class in `Ext^1_{O_{A_Omega}}(G, F)`). -/
def IsSplitExtension (Ω : Matrix (Fin 2) (Fin 2) ℂ) (E G : OModuleSheaf Ω)
    (π : OModuleHom Ω E G) : Prop :=
  ∃ σ : OModuleHom Ω G E, ∀ U (g : G.sec U), π.app U (σ.app U g) = g

/-- Simplicity of `E`: every global `O_{A_Omega}`-module endomorphism of `E` is multiplication
by a unique complex scalar, i.e., `Hom_{O_{A_Omega}}(E, E) = C`. -/
def IsSimpleOModule (Ω : Matrix (Fin 2) (Fin 2) ℂ) (E : OModuleSheaf Ω) : Prop :=
  ∀ φ : OModuleHom Ω E E, ∃! c : ℂ,
    ∀ (U : TopologicalSpace.Opens (AbelianSurface Ω)) (s : E.sec U),
      φ.app U s = @HSMul.hSMul _ _ _ (@instHSMul _ _ (E.instMod U).toSMul)
        (algebraMap ℂ (structureRing Ω U) c) s

theorem main :
    ∀ (Ω : Matrix (Fin 2) (Fin 2) ℂ),
      IsGenusTwoJacobianPeriod Ω →
      ∀ (E : OModuleSheaf Ω),
        IsLocallyFreeRankTwo Ω E →
        ∀ (Z : IdealSheaf Ω),
          IsZeroDimLengthTwo Ω Z →
          ∀ (ι : OModuleHom Ω (structureSheaf Ω) E)
            (π : OModuleHom Ω E (twistedIdealSheaf Ω 2 Z)),
            IsShortExact Ω (structureSheaf Ω) E (twistedIdealSheaf Ω 2 Z) ι π →
            ¬ IsSplitExtension Ω E (twistedIdealSheaf Ω 2 Z) π →
            IsSimpleOModule Ω E := by
  sorry

end OMA.S_mo_215080
