import Mathlib

/- The resolution property on the rigid analytic affine line (mo-473825).

K is a complete nonarchimedean field. The closed disc of radius r has the affinoid algebra of
power series a_0 + a_1 T + ... with |a_k| r^k tending to zero. The rigid affine line is the
increasing union of closed discs D_n whose radii tend to infinity, and this covering is
admissible. By Kiehl a coherent sheaf on it is the same as a sequence of finite modules M_n over
the algebras of D_n together with restriction maps M_(n+1) to M_n that exhibit M_n as the base
change of M_(n+1). It is locally free of finite rank when every M_n is projective, and a morphism
is surjective when it is surjective on every D_n.

The theorem gives a coherent sheaf on the affine line which is not a quotient of any locally free
sheaf of finite rank. In particular it has no global resolution by such sheaves. -/
namespace OMA.S_mo_473825

open Filter Topology

/-- Radii of an exhausting increasing sequence of closed discs centred at the origin. -/
structure Exhaustion where
  r : ℕ → ℝ
  pos : ∀ n, 0 < r n
  mono : ∀ n, r n ≤ r (n + 1)
  unbounded : Tendsto r atTop atTop

/-- The affinoid algebra of the closed disc of radius U.r n: power series converging there. -/
abbrev Sec (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (U : Exhaustion)
    (n : ℕ) : Type :=
  PowerSeries.IsRestricted.subring (R := K) (U.r n)

/-- Restriction of functions from the disc number n + 1 to the disc number n. -/
noncomputable def restr (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (U : Exhaustion)
    (n : ℕ) : Sec K U (n + 1) →+* Sec K U n :=
  Subring.inclusion (by
    intro f hf
    have h1 : Tendsto (fun t : ℕ => ‖PowerSeries.coeff t f‖ * U.r (n + 1) ^ t) atTop (𝓝 0) :=
      (PowerSeries.isRestricted_iff' _ _).1 hf
    exact (PowerSeries.isRestricted_iff' _ _).2 (squeeze_zero
      (fun t => mul_nonneg (norm_nonneg _) (pow_nonneg (U.pos n).le t))
      (fun t => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (U.pos n).le (U.mono n) t)
        (norm_nonneg _)) h1))

/-- M (over the smaller disc) is the base change of M1 (over the larger disc) along res. -/
def IsRestrictionOf {A B : Type} [CommRing A] [CommRing B] (q : A →+* B) {M1 M : Type}
    [AddCommGroup M1] [AddCommGroup M] [Module A M1] [Module B M] (res : M1 →ₛₗ[q] M) : Prop :=
  letI : Algebra A B := q.toAlgebra
  letI : Module A M := Module.compHom M q
  haveI : IsScalarTower A B M := ⟨fun a b m => mul_smul (q a) b m⟩
  IsBaseChange B
    ({ toFun := res, map_add' := map_add res, map_smul' := fun a m => map_smulₛₗ res a m } :
      M1 →ₗ[A] M)

/-- Coherent sheaves on the rigid analytic affine line over K. -/
structure CoherentSheaf (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    (U : Exhaustion) where
  M : ℕ → Type
  [grp : ∀ n, AddCommGroup (M n)]
  [mod : ∀ n, Module (Sec K U n) (M n)]
  [fin : ∀ n, Module.Finite (Sec K U n) (M n)]
  res : ∀ n, M (n + 1) →ₛₗ[restr K U n] M n
  glue : ∀ n, IsRestrictionOf (restr K U n) (res n)

instance {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {U : Exhaustion}
    (E : CoherentSheaf K U) (n : ℕ) : AddCommGroup (E.M n) := E.grp n

instance {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {U : Exhaustion}
    (E : CoherentSheaf K U) (n : ℕ) : Module (Sec K U n) (E.M n) := E.mod n

/-- Morphisms of coherent sheaves: linear maps on every disc, compatible with restriction. -/
structure Mor {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {U : Exhaustion}
    (E F : CoherentSheaf K U) where
  app : ∀ n, E.M n →ₗ[Sec K U n] F.M n
  comm : ∀ n (m : E.M (n + 1)), app n (E.res n m) = F.res n (app (n + 1) m)

/-- Locally free of finite rank. -/
def LocallyFree {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {U : Exhaustion}
    (E : CoherentSheaf K U) : Prop :=
  ∀ n, Module.Projective (Sec K U n) (E.M n)

/-- Surjectivity of a morphism of coherent sheaves. -/
def Mor.Surj {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {U : Exhaustion}
    {E F : CoherentSheaf K U} (p : Mor E F) : Prop :=
  ∀ n, Function.Surjective (p.app n)

theorem main : ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (U : Exhaustion), ∃ F : CoherentSheaf K U,
      ∀ (E : CoherentSheaf K U) (p : Mor E F), LocallyFree E → ¬ p.Surj := by
  sorry

end OMA.S_mo_473825
