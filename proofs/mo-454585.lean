import OMAStatements.S_mo_454585
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Disproof of MathOverflow 454585

We construct an explicit finite locally free (of constant rank `2`) groupoid of affine schemes
`rootGroupoid` that is not Morita equivalent in the fppf topology to any action groupoid
`[Y ×_S H ⇉ Y]` for any base scheme `S` (not necessarily affine or separated), any affine (or
arbitrary) `S`-scheme `Y`, and any finite locally free group scheme `H` over `S`.

Geometrically, over `ℂ` (lifted to `Type u`), consider the smooth affine quadric surface
`M = (ℙ¹_ℂ × ℙ¹_ℂ) \ Δ = Spec (ℂ[x, y, z] / (x y - z (1 - z)))` and its smooth ruling line
`C = V(x, z) ≅ 𝔸¹_ℂ`. The `2`-root stack `𝒳 = √[2]{(M, C)}` is a teardrop-type smooth
Deligne-Mumford stack whose stabilizer is `μ₂` along `C` and trivial on `M \ C ≅ 𝔸²_ℂ`; extracting
`w² = x` yields the smooth simply connected affine double cover
`X = Spec (ℂ[w, y, z] / (w² y - z (1 - z)))` and a finite locally free presentation `π : X → 𝒳` of
constant rank `2` whose fiber product `R = X ×_𝒳 X = Spec B` is affine, cut out over `A = Γ(X, 𝒪_X)`
by `u₁, u₂` with `w u₁ = (1 - z) u₂`, `z u₁ = w y u₂`, `u₁² + 2 (1 - z) u₁ = 0`,
`u₂² + 2 w u₂ = 0`, and `u₁ u₂ + 2 w u₁ = 0` (free of rank `2` over both `D(1 - z)` and `D(z)`),
with composition `(u₁, u₂) * (v₁, v₂) = (u₁ + v₁ + u₁ v₁ - y u₂ v₂, u₂ + v₂)`. Moreover `R` admits
the global section `σ : (u₁, u₂) = (-2 (1 - z), -2 w)` covering `(w, y, z) ↦ (-w, y, z)`, which
equals the identity section at `c₁ = (0, 1, 1)` and is nontrivial at `c₀ = (0, 1, 0)`.

Suppose `B` is an fppf principal bibundle between `rootGroupoid` and an action groupoid
`[Y ×_S H ⇉ Y]` with `H → S` finite locally free. For any `ℂ`-point of `B.carrier` lying over an
affine open `U_S ⊆ S` where `H` is free of rank `N`, the fiber of `H` over `ℂ` is a commutative
finite-dimensional `ℂ`-Hopf algebra of dimension `N`, so by Cartier's theorem in characteristic `0`
it has zero tangent space at the identity and exactly `N` `ℂ`-points. Via `B.isIso_right`, the
projection `π₁ : B.carrier(ℂ) → X(ℂ)` is surjective, has fiber cardinality `N` over points mapping
into `U_S`, has Hausdorff-separated fibers, and is flat and finitely presented with vanishing
relative derivations — hence a local homeomorphism by flat Nakayama cutting and the holomorphic
inverse function theorem, and therefore a finite-sheeted topological covering map. Lifting the
square homotopy `Γ(s, t) = (√(t (1 - t)) exp(i π s), exp(-2 i π s), t)` (whose top and bottom loops
contract in `{w = 0, z = 1}` and `{w = 0, z = 0}`) compares the induced involution `τ` of
`B.carrier(ℂ)` at `c₁` (where `τ(p₁) = p₁`) and `c₀` (where `τ(p₀) ≠ p₀`), yielding `τ(p₀) = p₀`,
contradiction.
-/

namespace MO454585

open AlgebraicGeometry CategoryTheory Limits OMA.S_mo_454585

universe u

/-! ### Section 1. Universe-lifted complex field `KC`, dual numbers, and rank-2 quadratic rings -/

private abbrev KC : Type u := ULift.{u} ℂ

private def kcEquiv : KC ≃+* ℂ where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private noncomputable instance instFieldKC : Field KC where
  __ := (inferInstance : CommRing KC)
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congrArg ULift.down h)⟩
  inv x := ⟨x.down⁻¹⟩
  mul_inv_cancel x hx := ULift.ext _ _ (mul_inv_cancel₀ (fun h => hx (ULift.ext _ _ h)))
  inv_zero := ULift.ext _ _ inv_zero
  nnqsmul q x := ⟨q • x.down⟩
  nnqsmul_def q x := ULift.ext _ _ (NNRat.smul_def q x.down)
  qsmul q x := ⟨q • x.down⟩
  qsmul_def q x := ULift.ext _ _ (Rat.smul_def q x.down)
  nnratCast q := ⟨q⟩
  nnratCast_def q := ULift.ext _ _ (NNRat.cast_def q)
  ratCast q := ⟨q⟩
  ratCast_def q := ULift.ext _ _ (Rat.cast_def q)

private instance instCharZeroKC : CharZero KC.{u} :=
  ⟨fun m n h => Nat.cast_injective (R := ℂ) (by
    have hm : kcEquiv.{u} (m : KC.{u}) = (m : ℂ) := map_natCast kcEquiv.{u} m
    have hn : kcEquiv.{u} (n : KC.{u}) = (n : ℂ) := map_natCast kcEquiv.{u} n
    exact hm.symm.trans ((congrArg kcEquiv.{u} h).trans hn))⟩

private lemma kc_isAlgClosed : IsAlgClosed KC.{u} := by
  refine IsAlgClosed.of_exists_root KC.{u} fun p _ hirr => ?_
  let q : Polynomial ℂ := p.map kcEquiv.{u}.toRingHom
  have hdeg : q.degree = p.degree := p.degree_map_eq_of_injective kcEquiv.{u}.injective
  have hne : q.degree ≠ 0 := by
    rw [hdeg]
    exact fun h0 => hirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr h0)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q hne
  refine ⟨kcEquiv.{u}.symm z, ?_⟩
  apply kcEquiv.{u}.injective
  rw [map_zero]
  have h1 : kcEquiv.{u} (p.eval (kcEquiv.{u}.symm z)) =
      p.eval₂ kcEquiv.{u}.toRingHom (kcEquiv.{u} (kcEquiv.{u}.symm z)) :=
    Polynomial.hom_eval₂ p (RingHom.id KC.{u}) kcEquiv.{u}.toRingHom (kcEquiv.{u}.symm z)
  have h2 : q.eval z = p.eval₂ kcEquiv.{u}.toRingHom z :=
    Polynomial.eval_map kcEquiv.{u}.toRingHom z
  rw [h1, kcEquiv.{u}.apply_symm_apply, ← h2]
  exact hz

private instance instIsAlgClosedKC : IsAlgClosed KC.{u} := kc_isAlgClosed.{u}

private lemma kc_two_ne_zero : (2 : KC.{u}) ≠ 0 := two_ne_zero

/-- Dual numbers `R[ε] / (ε²)` in `Type u`. -/
private structure DualR (R : Type u) where
  fst : R
  snd : R

namespace DualR

variable {R : Type u} [CommRing R]

omit [CommRing R] in
private lemma ext {x y : DualR R} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h₁; cases h₂; rfl

private instance instCommRing (R : Type u) [CommRing R] : CommRing (DualR R) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)
  mul_assoc a b c := ext (mul_assoc _ _ _)
    (by
      change a.fst * b.fst * c.snd + (a.fst * b.snd + a.snd * b.fst) * c.fst =
        a.fst * (b.fst * c.snd + b.snd * c.fst) + a.snd * (b.fst * c.fst)
      ring)
  one_mul a := ext (one_mul _) (by change 1 * a.snd + 0 * a.fst = a.snd; ring)
  mul_one a := ext (mul_one _) (by change a.fst * 0 + a.snd * 1 = a.snd; ring)
  zero_mul a := ext (zero_mul _) (by change 0 * a.snd + 0 * a.fst = 0; ring)
  mul_zero a := ext (mul_zero _) (by change a.fst * 0 + a.snd * 0 = 0; ring)
  left_distrib a b c := ext (mul_add _ _ _)
    (by
      change a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) =
        (a.fst * b.snd + a.snd * b.fst) + (a.fst * c.snd + a.snd * c.fst)
      ring)
  right_distrib a b c := ext (add_mul _ _ _)
    (by
      change (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst =
        (a.fst * c.snd + a.snd * c.fst) + (b.fst * c.snd + b.snd * c.fst)
      ring)
  mul_comm a b := ext (mul_comm _ _)
    (by change a.fst * b.snd + a.snd * b.fst = b.fst * a.snd + b.snd * a.fst; ring)

private def inl : R →+* DualR R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := ext rfl (add_zero 0).symm
  map_mul' a b := ext rfl (by change (0 : R) = a * 0 + 0 * b; ring)

private def eps : DualR R →+* R where
  toFun x := x.fst
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private lemma eps_comp_inl : (eps (R := R)).comp inl = RingHom.id R := rfl

private def mapHom {S : Type u} [CommRing S] (φ : R →+* S) : DualR R →+* DualR S where
  toFun x := ⟨φ x.fst, φ x.snd⟩
  map_one' := ext φ.map_one φ.map_zero
  map_zero' := ext φ.map_zero φ.map_zero
  map_add' _ _ := ext (φ.map_add _ _) (φ.map_add _ _)
  map_mul' x y := ext (φ.map_mul _ _)
    (by change φ (x.fst * y.snd + x.snd * y.fst) = φ x.fst * φ y.snd + φ x.snd * φ y.fst
        simp only [map_add, map_mul])

private instance instAlgebra {K : Type u} [CommRing K] [Algebra K R] : Algebra K (DualR R) :=
  RingHom.toAlgebra (inl.comp (algebraMap K R))

private lemma algebraMap_eq {K : Type u} [CommRing K] [Algebra K R] (c : K) :
    algebraMap K (DualR R) c = ⟨algebraMap K R c, 0⟩ := rfl

private def inlAlg {K : Type u} [CommRing K] [Algebra K R] : R →ₐ[K] DualR R where
  __ := inl
  commutes' _ := rfl

private def epsAlg {K : Type u} [CommRing K] [Algebra K R] : DualR R →ₐ[K] R where
  __ := eps
  commutes' _ := rfl

private def mapAlg {K R S : Type u} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) : DualR R →ₐ[K] DualR S where
  __ := mapHom φ.toRingHom
  commutes' c := ext (φ.commutes c) φ.map_zero

end DualR

/-- Rank-2 free `R`-algebra `R[e] / (e² - c e)` used for local trivializations of `rootGroupoid`. -/
private structure QuadTwo (R : Type u) (c : R) where
  fst : R
  snd : R

namespace QuadTwo

variable {R : Type u} [CommRing R] {c : R}

omit [CommRing R] in
private lemma ext {x y : QuadTwo R c} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h₁; cases h₂; rfl

private instance instCommRing (R : Type u) [CommRing R] (c : R) : CommRing (QuadTwo R c) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst + c * x.snd * y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)
  mul_assoc a b d := ext (mul_assoc _ _ _)
    (by
      change a.fst * b.fst * d.snd +
          (a.fst * b.snd + a.snd * b.fst + c * a.snd * b.snd) * d.fst +
          c * (a.fst * b.snd + a.snd * b.fst + c * a.snd * b.snd) * d.snd =
        a.fst * (b.fst * d.snd + b.snd * d.fst + c * b.snd * d.snd) +
          a.snd * (b.fst * d.fst) +
          c * a.snd * (b.fst * d.snd + b.snd * d.fst + c * b.snd * d.snd)
      ring)
  one_mul a := ext (one_mul _) (by change 1 * a.snd + 0 * a.fst + c * 0 * a.snd = a.snd; ring)
  mul_one a := ext (mul_one _) (by change a.fst * 0 + a.snd * 1 + c * a.snd * 0 = a.snd; ring)
  zero_mul a := ext (zero_mul _) (by change 0 * a.snd + 0 * a.fst + c * 0 * a.snd = 0; ring)
  mul_zero a := ext (mul_zero _) (by change a.fst * 0 + a.snd * 0 + c * a.snd * 0 = 0; ring)
  left_distrib a b d := ext (mul_add _ _ _)
    (by
      change a.fst * (b.snd + d.snd) + a.snd * (b.fst + d.fst) + c * a.snd * (b.snd + d.snd) =
        (a.fst * b.snd + a.snd * b.fst + c * a.snd * b.snd) +
          (a.fst * d.snd + a.snd * d.fst + c * a.snd * d.snd)
      ring)
  right_distrib a b d := ext (add_mul _ _ _)
    (by
      change (a.fst + b.fst) * d.snd + (a.snd + b.snd) * d.fst + c * (a.snd + b.snd) * d.snd =
        (a.fst * d.snd + a.snd * d.fst + c * a.snd * d.snd) +
          (b.fst * d.snd + b.snd * d.fst + c * b.snd * d.snd)
      ring)
  mul_comm a b := ext (mul_comm _ _)
    (by
      change a.fst * b.snd + a.snd * b.fst + c * a.snd * b.snd =
        b.fst * a.snd + b.snd * a.fst + c * b.snd * a.snd
      ring)

private def inl (c : R) : R →+* QuadTwo R c where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := ext rfl (add_zero 0).symm
  map_mul' a b := ext rfl (by change (0 : R) = a * 0 + 0 * b + c * 0 * 0; ring)

private def gen (c : R) : QuadTwo R c := ⟨0, 1⟩

private lemma gen_sq (c : R) : (gen c) ^ 2 = inl c c * gen c := by
  rw [sq]
  exact ext (by change (0 : R) * 0 = c * 0; ring)
    (by change (0 : R) * 1 + 1 * 0 + c * 1 * 1 = c * 1 + 0 * 0 + c * 0 * 1; ring)

private lemma decomp (x : QuadTwo R c) : x = inl c x.fst + inl c x.snd * gen c :=
  ext (by change x.fst = x.fst + x.snd * 0; ring)
    (by change x.snd = 0 + (x.snd * 1 + 0 * 0 + c * 0 * 1); ring)

private def lift {S : Type u} [CommRing S] (φ : R →+* S) (ω : S) (hω : ω ^ 2 = φ c * ω) :
    QuadTwo R c →+* S where
  toFun x := φ x.fst + φ x.snd * ω
  map_one' := by change φ 1 + φ 0 * ω = 1; simp
  map_zero' := by change φ 0 + φ 0 * ω = 0; simp
  map_add' x y := by
    change φ (x.fst + y.fst) + φ (x.snd + y.snd) * ω = _
    simp only [map_add]; ring
  map_mul' x y := by
    change φ (x.fst * y.fst) + φ (x.fst * y.snd + x.snd * y.fst + c * x.snd * y.snd) * ω =
      (φ x.fst + φ x.snd * ω) * (φ y.fst + φ y.snd * ω)
    simp only [map_add, map_mul]
    linear_combination φ x.snd * φ y.snd * hω.symm

private lemma lift_comp_inl {S : Type u} [CommRing S] (φ : R →+* S) (ω : S)
    (hω : ω ^ 2 = φ c * ω) : (lift (c := c) φ ω hω).comp (inl c) = φ := by
  ext r; change φ r + φ 0 * ω = φ r; simp

private lemma lift_gen {S : Type u} [CommRing S] (φ : R →+* S) (ω : S)
    (hω : ω ^ 2 = φ c * ω) : lift (c := c) φ ω hω (gen c) = ω := by
  change φ 0 + φ 1 * ω = ω; simp

private lemma hom_ext {S : Type u} [CommRing S] {ψ₁ ψ₂ : QuadTwo R c →+* S}
    (h₁ : ψ₁.comp (inl c) = ψ₂.comp (inl c)) (h₂ : ψ₁ (gen c) = ψ₂ (gen c)) : ψ₁ = ψ₂ := by
  ext x
  have ha : ψ₁ (inl c x.fst) = ψ₂ (inl c x.fst) := RingHom.congr_fun h₁ x.fst
  have hb : ψ₁ (inl c x.snd) = ψ₂ (inl c x.snd) := RingHom.congr_fun h₁ x.snd
  rw [decomp x, map_add, map_add, map_mul, map_mul, ha, hb, h₂]

private lemma isFiniteFree_inl (c : R) : IsFiniteFreeRingHom (inl c) := by
  refine ⟨2, ![⟨1, 0⟩, ⟨0, 1⟩], ?_, ?_⟩
  · intro a₁ a₂ h
    dsimp only at h
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
    have h₁ : a₁ 0 = a₂ 0 := by
      have := congrArg QuadTwo.fst h
      change a₁ 0 * 1 + a₁ 1 * 0 = a₂ 0 * 1 + a₂ 1 * 0 at this
      linear_combination this
    have h₂ : a₁ 1 = a₂ 1 := by
      have := congrArg QuadTwo.snd h
      change (a₁ 0 * 0 + 0 * 1 + c * 0 * 0) + (a₁ 1 * 1 + 0 * 0 + c * 0 * 1) =
        (a₂ 0 * 0 + 0 * 1 + c * 0 * 0) + (a₂ 1 * 1 + 0 * 0 + c * 0 * 1) at this
      linear_combination this
    ext i; fin_cases i
    · exact h₁
    · exact h₂
  · intro x
    refine ⟨![x.fst, x.snd], ?_⟩
    dsimp only
    rw [Fin.sum_univ_two]
    exact ext (by change x.fst * 1 + x.snd * 0 = x.fst; ring)
      (by change (x.fst * 0 + 0 * 1 + c * 0 * 0) + (x.snd * 1 + 0 * 0 + c * 0 * 1) = x.snd; ring)

end QuadTwo

/-! ### Section 2. Affine scheme adjunction and finite-free transfer -/

private lemma isFiniteFreeRingHom_of_equiv {A B A' B' : Type u}
    [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    {φ : A →+* B} {φ' : A' →+* B'} (eA : A ≃+* A') (eB : B ≃+* B')
    (hcomm : ∀ a : A, φ' (eA a) = eB (φ a)) (h : IsFiniteFreeRingHom φ) :
    IsFiniteFreeRingHom φ' := by
  rcases h with ⟨n, b, hinj, hsurj⟩
  refine ⟨n, fun i => eB (b i), ?_, ?_⟩
  · intro c₁ c₂ heq
    have h' : Finset.univ.sum (fun i => φ (eA.symm (c₁ i)) * b i) =
        Finset.univ.sum (fun i => φ (eA.symm (c₂ i)) * b i) :=
      eB.injective (by simp only [map_sum, map_mul, ← hcomm, RingEquiv.apply_symm_apply]; exact heq)
    ext i
    exact eA.symm.injective (congrFun (hinj h') i)
  · intro y
    obtain ⟨c, hc⟩ := hsurj (eB.symm y)
    refine ⟨fun i => eA (c i), ?_⟩
    simp only [hcomm, ← map_mul, ← map_sum, hc, RingEquiv.apply_symm_apply]

private noncomputable def toSpecHom {T : Scheme.{u}} {A : Type u} [CommRing A]
    (f : T ⟶ Spec (.of A)) : A →+* Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom

private noncomputable def ofSpecHom {T : Scheme.{u}} {A : Type u} [CommRing A]
    (φ : A →+* Γ(T, ⊤)) : T ⟶ Spec (.of A) :=
  T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)

private lemma spec_map_appTop_inv {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    (Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of B)).inv :=
  (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm

private lemma toSpecHom_comp_left {T' T : Scheme.{u}} {A : Type u} [CommRing A]
    (g : T' ⟶ T) (f : T ⟶ Spec (.of A)) :
    toSpecHom (g ≫ f) = g.appTop.hom.comp (toSpecHom f) := by
  simp only [toSpecHom, Scheme.Hom.comp_appTop, ← Category.assoc, CommRingCat.hom_comp]

private lemma toSpecHom_comp_specMap {T : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    (f : T ⟶ Spec (.of B)) (ψ : A →+* B) :
    toSpecHom (f ≫ Spec.map (CommRingCat.ofHom ψ)) = (toSpecHom f).comp ψ := by
  dsimp only [toSpecHom]
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, spec_map_appTop_inv, Category.assoc,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom]

private lemma toSpecHom_specMap {A B : Type u} [CommRing A] [CommRing B] (ψ : A →+* B) :
    toSpecHom (Spec.map (CommRingCat.ofHom ψ)) =
      (Scheme.ΓSpecIso (.of B)).inv.hom.comp ψ := by
  simp only [toSpecHom, spec_map_appTop_inv, CommRingCat.hom_comp, CommRingCat.hom_ofHom]

private lemma toSpecHom_ofSpecHom {T : Scheme.{u}} {A : Type u} [CommRing A]
    (φ : A →+* Γ(T, ⊤)) : toSpecHom (ofSpecHom φ) = φ := by
  dsimp only [ofSpecHom]
  rw [toSpecHom_comp_specMap]
  have hid : toSpecHom T.toSpecΓ = RingHom.id Γ(T, ⊤) := by
    change ((Scheme.ΓSpecIso Γ(T, ⊤)).inv ≫ T.toSpecΓ.appTop).hom = RingHom.id Γ(T, ⊤)
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id, CommRingCat.hom_id]
  rw [hid, RingHom.id_comp]

private lemma ofSpecHom_toSpecHom {T : Scheme.{u}} {A : Type u} [CommRing A]
    (f : T ⟶ Spec (.of A)) : ofSpecHom (toSpecHom f) = f := by
  dsimp only [ofSpecHom, toSpecHom]
  have h1 : CommRingCat.ofHom ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom =
      (Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop := CommRingCat.ofHom_hom _
  rw [h1, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality f, Category.assoc]
  have h2 : (Spec (.of A)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of A)).inv = 𝟙 _ := by
    let k := (Spec (.of A)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of A)).inv
    have hk : k = Spec.map (Spec.preimage k) := (Spec.map_preimage k).symm
    have hnat : (Scheme.ΓSpecIso (.of A)).inv ≫ k.appTop =
        Spec.preimage k ≫ (Scheme.ΓSpecIso (.of A)).inv :=
      (congrArg ((Scheme.ΓSpecIso (.of A)).inv ≫ Scheme.Hom.appTop ·) hk).trans
        (Scheme.ΓSpecIso_inv_naturality (Spec.preimage k)).symm
    have happ : (Scheme.ΓSpecIso (.of A)).inv ≫ k.appTop = (Scheme.ΓSpecIso (.of A)).inv := by
      dsimp only [k]
      rw [Scheme.Hom.comp_appTop, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality (Scheme.ΓSpecIso (.of A)).inv,
        Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
    have hpre : Spec.preimage k = 𝟙 (CommRingCat.of A) := by
      rw [← cancel_mono (Scheme.ΓSpecIso (.of A)).inv, Category.id_comp]
      exact hnat.symm.trans happ
    exact hk.trans ((congrArg Spec.map hpre).trans (Spec.map_id _))
  rw [h2, Category.comp_id]

private lemma toSpecHom_injective {T : Scheme.{u}} {A : Type u} [CommRing A] :
    Function.Injective (toSpecHom (T := T) (A := A)) := fun f₁ f₂ h => by
  rw [← ofSpecHom_toSpecHom f₁, ← ofSpecHom_toSpecHom f₂, h]

private noncomputable def specRingHom {A B : Type u} [CommRing A] [CommRing B]
    (f : Spec (.of B) ⟶ Spec (.of A)) : A →+* B :=
  (Scheme.ΓSpecIso (.of B)).hom.hom.comp (toSpecHom f)

private lemma spec_map_specRingHom {A B : Type u} [CommRing A] [CommRing B]
    (f : Spec (.of B) ⟶ Spec (.of A)) :
    Spec.map (CommRingCat.ofHom (specRingHom f)) = f := by
  apply toSpecHom_injective
  rw [toSpecHom_specMap]
  ext a
  dsimp only [specRingHom, RingHom.comp_apply]
  exact congrArg (fun k : Γ(Spec (.of B), ⊤) ⟶ Γ(Spec (.of B), ⊤) => k.hom (toSpecHom f a))
    (Scheme.ΓSpecIso (.of B)).hom_inv_id

private lemma specRingHom_specMap {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    specRingHom (Spec.map (CommRingCat.ofHom φ)) = φ := by
  ext a
  dsimp only [specRingHom]
  rw [toSpecHom_specMap, RingHom.comp_apply, RingHom.comp_apply]
  exact congrArg (fun k : CommRingCat.of B ⟶ CommRingCat.of B => k.hom (φ a))
    (Scheme.ΓSpecIso (.of B)).inv_hom_id

private lemma specRingHom_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (g : Spec (.of C) ⟶ Spec (.of B)) (f : Spec (.of B) ⟶ Spec (.of A)) :
    specRingHom (g ≫ f) = (specRingHom g).comp (specRingHom f) := by
  have hg := spec_map_specRingHom g
  have hf := spec_map_specRingHom f
  conv_lhs => rw [← hg, ← hf, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact specRingHom_specMap _

private lemma specRingHom_injective {A B : Type u} [CommRing A] [CommRing B] :
    Function.Injective (specRingHom (A := A) (B := B)) := fun f₁ f₂ h => by
  rw [← spec_map_specRingHom f₁, ← spec_map_specRingHom f₂, h]

private lemma openImm_factor {Z : Scheme.{u}} {U : Z.Opens} (hU : IsAffineOpen U)
    {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ Z)
    (hf : ∀ q : Spec (.of R), f.base q ∈ U) :
    ∃! φ : Γ(Z, U) →+* R,
      Spec.map (CommRingCat.ofHom φ) ≫ hU.isoSpec.inv ≫ U.ι = f := by
  let u : Spec (.of Γ(Z, U)) ⟶ Z := hU.isoSpec.inv ≫ U.ι
  have : IsOpenImmersion u := IsOpenImmersion.comp hU.isoSpec.inv U.ι
  have hrange : Set.range f.base ⊆ Set.range u.base := by
    rintro _ ⟨q, rfl⟩
    refine ⟨hU.isoSpec.hom.base ⟨f.base q, hf q⟩, ?_⟩
    change U.ι.base ((hU.isoSpec.hom ≫ hU.isoSpec.inv).base ⟨f.base q, hf q⟩) = f.base q
    rw [Iso.hom_inv_id]; rfl
  let g : Spec (.of R) ⟶ Spec (.of Γ(Z, U)) := IsOpenImmersion.lift u f hrange
  have hgu : g ≫ u = f := IsOpenImmersion.lift_fac u f hrange
  refine ⟨specRingHom g, ?_, ?_⟩
  · change Spec.map (CommRingCat.ofHom (specRingHom g)) ≫ u = f
    rw [spec_map_specRingHom, hgu]
  · intro φ hφ
    have hge : Spec.map (CommRingCat.ofHom φ) = g := by
      rw [← cancel_mono u]; exact hφ.trans hgu.symm
    rw [← hge, specRingHom_specMap]

/-! ### Section 3. The 2-root-stack finite locally free affine groupoid `rootGroupoid` -/

private noncomputable def aRelPoly : MvPolynomial (Fin 3) KC :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 - MvPolynomial.X 2 * (1 - MvPolynomial.X 2)

private noncomputable def aIdeal : Ideal (MvPolynomial (Fin 3) KC) :=
  Ideal.span {aRelPoly}

private def ARing : Type u := MvPolynomial (Fin 3) KC.{u} ⧸ aIdeal.{u}

private noncomputable instance instCommRingARing : CommRing ARing :=
  Ideal.Quotient.commRing aIdeal

private noncomputable instance instAlgebraKCARing : Algebra KC ARing :=
  Ideal.Quotient.algebra KC

private instance instNoetherianARing : IsNoetherianRing ARing :=
  Ideal.Quotient.isNoetherianRing aIdeal

private noncomputable def aW : ARing := Ideal.Quotient.mk aIdeal (MvPolynomial.X 0)
private noncomputable def aY : ARing := Ideal.Quotient.mk aIdeal (MvPolynomial.X 1)
private noncomputable def aZ : ARing := Ideal.Quotient.mk aIdeal (MvPolynomial.X 2)
private noncomputable def aOmz : ARing := 1 - aZ

private lemma aRing_rel : aW ^ 2 * aY - aZ * (1 - aZ) = 0 := by
  change Ideal.Quotient.mk aIdeal aRelPoly = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private noncomputable def aLift {Q : Type u} [CommRing Q] (φ : KC →+* Q) (w y z : Q)
    (h : w ^ 2 * y - z * (1 - z) = 0) : ARing →+* Q :=
  Ideal.Quotient.lift aIdeal (MvPolynomial.eval₂Hom φ ![w, y, z]) fun p hp => by
    change p ∈ RingHom.ker (MvPolynomial.eval₂Hom φ ![w, y, z])
    refine Ideal.span_le.mpr ?_ hp
    rintro _ rfl
    change MvPolynomial.eval₂Hom φ ![w, y, z] aRelPoly = 0
    simp only [aRelPoly, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval₂Hom_X']
    exact h

private lemma aLift_C {Q : Type u} [CommRing Q] (φ : KC →+* Q) (w y z : Q)
    (h : w ^ 2 * y - z * (1 - z) = 0) (c : KC) :
    aLift φ w y z h (algebraMap KC ARing c) = φ c := by
  change MvPolynomial.eval₂Hom φ ![w, y, z] (MvPolynomial.C c) = φ c
  exact MvPolynomial.eval₂_C φ ![w, y, z] c

private lemma aLift_W {Q : Type u} [CommRing Q] (φ : KC →+* Q) (w y z : Q)
    (h : w ^ 2 * y - z * (1 - z) = 0) : aLift φ w y z h aW = w :=
  MvPolynomial.eval₂_X φ ![w, y, z] 0

private lemma aLift_Y {Q : Type u} [CommRing Q] (φ : KC →+* Q) (w y z : Q)
    (h : w ^ 2 * y - z * (1 - z) = 0) : aLift φ w y z h aY = y :=
  MvPolynomial.eval₂_X φ ![w, y, z] 1

private lemma aLift_Z {Q : Type u} [CommRing Q] (φ : KC →+* Q) (w y z : Q)
    (h : w ^ 2 * y - z * (1 - z) = 0) : aLift φ w y z h aZ = z :=
  MvPolynomial.eval₂_X φ ![w, y, z] 2

private lemma aHom_ext {Q : Type u} [CommRing Q] {ψ₁ ψ₂ : ARing →+* Q}
    (hC : ψ₁.comp (algebraMap KC ARing) = ψ₂.comp (algebraMap KC ARing))
    (hW : ψ₁ aW = ψ₂ aW) (hY : ψ₁ aY = ψ₂ aY) (hZ : ψ₁ aZ = ψ₂ aZ) : ψ₁ = ψ₂ := by
  apply Ideal.Quotient.ringHom_ext
  refine MvPolynomial.ringHom_ext (fun c => RingHom.congr_fun hC c) fun i => ?_
  fin_cases i
  · exact hW
  · exact hY
  · exact hZ

/-- The five defining relations of `BRing` over `(w, y, z)`. -/
private structure IsBRel {Q : Type u} [CommRing Q] (w y z u₁ u₂ : Q) : Prop where
  g₁ : w * u₁ - (1 - z) * u₂ = 0
  g₂ : z * u₁ - w * y * u₂ = 0
  g₃ : u₁ ^ 2 + 2 * (1 - z) * u₁ = 0
  g₄ : u₂ ^ 2 + 2 * w * u₂ = 0
  g₅ : u₁ * u₂ + 2 * w * u₁ = 0

private lemma isBRel_zero {Q : Type u} [CommRing Q] (w y z : Q) :
    IsBRel w y z (0 : Q) 0 :=
  ⟨by ring, by ring, by ring, by ring, by ring⟩

private lemma isBRel_inv {Q : Type u} [CommRing Q] {w y z u₁ u₂ : Q}
    (h : IsBRel w y z u₁ u₂) : IsBRel (w + u₂) y z u₁ (-u₂) where
  g₁ := by linear_combination h.g₅ - h.g₁
  g₂ := by linear_combination h.g₂ + y * h.g₄
  g₃ := h.g₃
  g₄ := by linear_combination -h.g₄
  g₅ := by linear_combination h.g₅

private lemma tgt_rel_of_isBRel {Q : Type u} [CommRing Q] {w y z u₁ u₂ : Q}
    (hF : w ^ 2 * y - z * (1 - z) = 0) (h : IsBRel w y z u₁ u₂) :
    (w + u₂) ^ 2 * y - z * (1 - z) = 0 := by
  linear_combination hF + y * h.g₄

private lemma isBRel_comp {Q : Type u} [CommRing Q] {w y z u₁ u₂ v₁ v₂ : Q}
    (hF : w ^ 2 * y - z * (1 - z) = 0)
    (hu : IsBRel w y z u₁ u₂) (hv : IsBRel (w + u₂) y z v₁ v₂) :
    IsBRel w y z (u₁ + v₁ + u₁ * v₁ - y * u₂ * v₂) (u₂ + v₂) := by
  let omz : Q := 1 - z
  let c₁ : Q := u₁ + v₁ + u₁ * v₁ - y * u₂ * v₂
  let c₂ : Q := u₂ + v₂
  have hcert : omz * c₁ - (omz * (u₁ + v₁) + u₁ * v₁) = 0 := by
    dsimp only [omz, c₁]
    linear_combination -v₁ * hu.g₂ + y * u₂ * hv.g₁ - y * v₁ * hu.g₄
  have hcg₂ : z * c₁ - w * y * c₂ = 0 := by
    dsimp only [c₁, c₂]
    linear_combination (1 + v₁) * hu.g₂ + hv.g₂ - y * u₂ * hv.g₁ + y * v₁ * hu.g₄
  have hcg₄ : c₂ ^ 2 + 2 * w * c₂ = 0 := by
    dsimp only [c₂]
    linear_combination hu.g₄ + hv.g₄
  have hcg₁ : w * c₁ - omz * c₂ = 0 := by
    have h₁ : omz * (w * c₁ - omz * c₂) = 0 := by
      dsimp only [omz, c₂]
      linear_combination w * hcert + (1 - z) * (hu.g₁ + hv.g₁) + v₁ * hu.g₁
    have h₂ : z * (w * c₁ - omz * c₂) = 0 := by
      dsimp only [omz]
      linear_combination w * hcg₂ + c₂ * hF
    linear_combination h₁ + h₂
  have hcg₃ : c₁ ^ 2 + 2 * omz * c₁ = 0 := by
    let A : Q := omz * (u₁ + v₁) + u₁ * v₁
    have hcertA : omz * c₁ = A := sub_eq_zero.mp hcert
    have h₁ : omz ^ 2 * (c₁ ^ 2 + 2 * omz * c₁) = 0 := by
      calc omz ^ 2 * (c₁ ^ 2 + 2 * omz * c₁)
          = (omz * c₁) ^ 2 + 2 * omz ^ 2 * (omz * c₁) := by ring
        _ = A ^ 2 + 2 * omz ^ 2 * A := by rw [hcertA]
        _ = 0 := by
          dsimp only [A, omz]
          have hprod : (u₁ ^ 2 + 2 * (1 - z) * u₁) * (v₁ ^ 2 + 2 * (1 - z) * v₁) = 0 := by
            rw [hu.g₃, zero_mul]
          linear_combination (1 - z) ^ 2 * (hu.g₃ + hv.g₃) + hprod
    have hcertB : z * c₁ = w * y * c₂ := sub_eq_zero.mp hcg₂
    have h₂ : z ^ 2 * (c₁ ^ 2 + 2 * omz * c₁) = 0 := by
      calc z ^ 2 * (c₁ ^ 2 + 2 * omz * c₁)
          = (z * c₁) ^ 2 + 2 * omz * z * (z * c₁) := by ring
        _ = (w * y * c₂) ^ 2 + 2 * omz * z * (w * y * c₂) := by rw [hcertB]
        _ = 0 := by
          dsimp only [omz]
          linear_combination w ^ 2 * y ^ 2 * hcg₄ - 2 * w * y * c₂ * hF
    dsimp only [omz] at h₁ h₂ ⊢
    linear_combination (1 + 2 * z) * h₁ + (3 - 2 * z) * h₂
  have hcg₅ : c₁ * c₂ + 2 * w * c₁ = 0 := by
    have h₁ : omz * (c₁ * c₂ + 2 * w * c₁) = 0 := by
      dsimp only [omz, c₂]
      linear_combination (c₂ + 2 * w) * hcert + (1 - z) * hu.g₅ +
        (1 - z + u₁) * hv.g₅ - u₁ * hv.g₁ + v₁ * hu.g₁
    have h₂ : z * (c₁ * c₂ + 2 * w * c₁) = 0 := by
      linear_combination (c₂ + 2 * w) * hcg₂ + w * y * hcg₄
    dsimp only [omz] at h₁
    linear_combination h₁ + h₂
  exact ⟨hcg₁, hcg₂, hcg₃, hcg₄, hcg₅⟩

private lemma isBRel_comp_assoc {Q : Type u} [CommRing Q]
    {w y z u₁ u₂ v₁ v₂ r₁ r₂ : Q}
    (hF : w ^ 2 * y - z * (1 - z) = 0)
    (hu : IsBRel w y z u₁ u₂) (hv : IsBRel (w + u₂) y z v₁ v₂)
    (hr : IsBRel (w + u₂ + v₂) y z r₁ r₂) :
    let c₁ := u₁ + v₁ + u₁ * v₁ - y * u₂ * v₂
    let d₁ := v₁ + r₁ + v₁ * r₁ - y * v₂ * r₂
    c₁ + r₁ + c₁ * r₁ - y * (u₂ + v₂) * r₂ = u₁ + d₁ + u₁ * d₁ - y * u₂ * (v₂ + r₂) := by
  intro c₁ d₁
  let omz : Q := 1 - z
  let l₁ : Q := c₁ + r₁ + c₁ * r₁ - y * (u₂ + v₂) * r₂
  let m₁ : Q := u₁ + d₁ + u₁ * d₁ - y * u₂ * (v₂ + r₂)
  have huc : IsBRel w y z c₁ (u₂ + v₂) := isBRel_comp hF hu hv
  have hF₂ : (w + u₂) ^ 2 * y - z * (1 - z) = 0 := tgt_rel_of_isBRel hF hu
  have hvd : IsBRel (w + u₂) y z d₁ (v₂ + r₂) := isBRel_comp hF₂ hv hr
  have hr' : IsBRel (w + (u₂ + v₂)) y z r₁ r₂ := by rwa [← add_assoc]
  have hl : IsBRel w y z l₁ ((u₂ + v₂) + r₂) := isBRel_comp hF huc hr'
  have hm : IsBRel w y z m₁ (u₂ + (v₂ + r₂)) := isBRel_comp hF hu hvd
  have hz : z * (l₁ - m₁) = 0 := by linear_combination hl.g₂ - hm.g₂
  have hcert_uv : omz * c₁ - (omz * (u₁ + v₁) + u₁ * v₁) = 0 := by
    dsimp only [omz, c₁]; linear_combination -v₁ * hu.g₂ + y * u₂ * hv.g₁ - y * v₁ * hu.g₄
  have hcert_cr : omz * l₁ - (omz * (c₁ + r₁) + c₁ * r₁) = 0 := by
    dsimp only [omz, l₁]
    linear_combination -r₁ * huc.g₂ + y * (u₂ + v₂) * hr.g₁ - y * r₁ * huc.g₄
  have hcert_vr : omz * d₁ - (omz * (v₁ + r₁) + v₁ * r₁) = 0 := by
    dsimp only [omz, d₁]; linear_combination -r₁ * hv.g₂ + y * v₂ * hr.g₁ - y * r₁ * hv.g₄
  have hcert_ud : omz * m₁ - (omz * (u₁ + d₁) + u₁ * d₁) = 0 := by
    dsimp only [omz, m₁]; linear_combination -d₁ * hu.g₂ + y * u₂ * hvd.g₁ - y * d₁ * hu.g₄
  have homz : omz ^ 2 * (l₁ - m₁) = 0 := by
    linear_combination omz * (hcert_cr - hcert_ud) + (omz + r₁) * hcert_uv -
      (omz + u₁) * hcert_vr
  have hdiff : l₁ - m₁ = 0 := by
    dsimp only [omz] at homz
    linear_combination homz + (2 * (1 - z) + z) * hz
  exact sub_eq_zero.mp hdiff

private lemma isBRel_comp_inv {Q : Type u} [CommRing Q] {w y z u₁ u₂ : Q}
    (h : IsBRel w y z u₁ u₂) : u₁ + u₁ + u₁ * u₁ - y * u₂ * (-u₂) = 0 := by
  linear_combination h.g₃ + y * h.g₄ + 2 * h.g₂

private lemma isBRel_sigma {Q : Type u} [CommRing Q] {w y z : Q}
    (hF : w ^ 2 * y - z * (1 - z) = 0) : IsBRel w y z (-2 * (1 - z)) (-2 * w) where
  g₁ := by ring
  g₂ := by linear_combination 2 * hF
  g₃ := by ring
  g₄ := by ring
  g₅ := by ring

private noncomputable def bIdeal : Ideal (MvPolynomial (Fin 2) ARing) :=
  Ideal.span
    { MvPolynomial.C aW * MvPolynomial.X 0 - MvPolynomial.C aOmz * MvPolynomial.X 1,
      MvPolynomial.C aZ * MvPolynomial.X 0 - MvPolynomial.C (aW * aY) * MvPolynomial.X 1,
      MvPolynomial.X 0 ^ 2 + MvPolynomial.C (2 * aOmz) * MvPolynomial.X 0,
      MvPolynomial.X 1 ^ 2 + MvPolynomial.C (2 * aW) * MvPolynomial.X 1,
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C (2 * aW) * MvPolynomial.X 0 }

private def BRing : Type u := MvPolynomial (Fin 2) ARing.{u} ⧸ bIdeal.{u}

private noncomputable instance instCommRingBRing : CommRing BRing :=
  Ideal.Quotient.commRing bIdeal

private noncomputable def bInl : ARing →+* BRing :=
  (Ideal.Quotient.mk bIdeal).comp MvPolynomial.C

private noncomputable def bU₁ : BRing := Ideal.Quotient.mk bIdeal (MvPolynomial.X 0)
private noncomputable def bU₂ : BRing := Ideal.Quotient.mk bIdeal (MvPolynomial.X 1)

private lemma bRing_isBRel : IsBRel (bInl aW) (bInl aY) (bInl aZ) bU₁ bU₂ := by
  let mkB : MvPolynomial (Fin 2) ARing →+* BRing := Ideal.Quotient.mk bIdeal
  have hmem : ∀ p ∈ ({
      MvPolynomial.C aW * MvPolynomial.X 0 - MvPolynomial.C aOmz * MvPolynomial.X 1,
      MvPolynomial.C aZ * MvPolynomial.X 0 - MvPolynomial.C (aW * aY) * MvPolynomial.X 1,
      MvPolynomial.X 0 ^ 2 + MvPolynomial.C (2 * aOmz) * MvPolynomial.X 0,
      MvPolynomial.X 1 ^ 2 + MvPolynomial.C (2 * aW) * MvPolynomial.X 1,
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C (2 * aW) * MvPolynomial.X 0 } :
      Set (MvPolynomial (Fin 2) ARing)), mkB p = 0 :=
    fun p hp => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
  have h₁ := hmem _ (Or.inl rfl)
  have h₂ := hmem _ (Or.inr (Or.inl rfl))
  have h₃ := hmem _ (Or.inr (Or.inr (Or.inl rfl)))
  have h₄ := hmem _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h₅ := hmem _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  simp only [aOmz, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

private noncomputable def bLift {Q : Type u} [CommRing Q] (α : ARing →+* Q) (u₁ u₂ : Q)
    (h : IsBRel (α aW) (α aY) (α aZ) u₁ u₂) : BRing →+* Q :=
  Ideal.Quotient.lift bIdeal (MvPolynomial.eval₂Hom α ![u₁, u₂]) fun p hp => by
    change p ∈ RingHom.ker (MvPolynomial.eval₂Hom α ![u₁, u₂])
    refine Ideal.span_le.mpr ?_ hp
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    · change MvPolynomial.eval₂Hom α ![u₁, u₂] _ = 0
      simpa only [aOmz, map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one] using h.g₁
    · change MvPolynomial.eval₂Hom α ![u₁, u₂] _ = 0
      simpa only [map_sub, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one] using h.g₂
    · change MvPolynomial.eval₂Hom α ![u₁, u₂] _ = 0
      simpa only [aOmz, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
        MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero] using h.g₃
    · change MvPolynomial.eval₂Hom α ![u₁, u₂] _ = 0
      simpa only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero] using h.g₄
    · change MvPolynomial.eval₂Hom α ![u₁, u₂] _ = 0
      simpa only [map_add, map_mul, map_ofNat, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one] using h.g₅

private lemma bLift_comp_inl {Q : Type u} [CommRing Q] (α : ARing →+* Q) (u₁ u₂ : Q)
    (h : IsBRel (α aW) (α aY) (α aZ) u₁ u₂) : (bLift α u₁ u₂ h).comp bInl = α := by
  ext a; exact MvPolynomial.eval₂_C α ![u₁, u₂] a

private lemma bLift_U₁ {Q : Type u} [CommRing Q] (α : ARing →+* Q) (u₁ u₂ : Q)
    (h : IsBRel (α aW) (α aY) (α aZ) u₁ u₂) : bLift α u₁ u₂ h bU₁ = u₁ :=
  MvPolynomial.eval₂_X α ![u₁, u₂] 0

private lemma bLift_U₂ {Q : Type u} [CommRing Q] (α : ARing →+* Q) (u₁ u₂ : Q)
    (h : IsBRel (α aW) (α aY) (α aZ) u₁ u₂) : bLift α u₁ u₂ h bU₂ = u₂ :=
  MvPolynomial.eval₂_X α ![u₁, u₂] 1

private lemma bHom_ext {Q : Type u} [CommRing Q] {ψ₁ ψ₂ : BRing →+* Q}
    (hA : ψ₁.comp bInl = ψ₂.comp bInl) (h₁ : ψ₁ bU₁ = ψ₂ bU₁) (h₂ : ψ₁ bU₂ = ψ₂ bU₂) :
    ψ₁ = ψ₂ := by
  apply Ideal.Quotient.ringHom_ext
  refine MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun hA a) fun i => ?_
  fin_cases i
  · exact h₁
  · exact h₂

private lemma bInl_aRing_rel :
    (bInl aW) ^ 2 * bInl aY - bInl aZ * (1 - bInl aZ) = 0 := by
  have h := congrArg bInl aRing_rel
  simpa only [map_sub, map_mul, map_pow, map_one, map_zero] using h

private noncomputable def bTgtHom : ARing →+* BRing :=
  aLift (bInl.comp (algebraMap KC ARing)) (bInl aW + bU₂) (bInl aY) (bInl aZ)
    (tgt_rel_of_isBRel bInl_aRing_rel bRing_isBRel)

private noncomputable def bIdHom : BRing →+* ARing :=
  bLift (RingHom.id ARing) 0 0 (isBRel_zero aW aY aZ)

private noncomputable def bInvHom : BRing →+* BRing :=
  bLift bTgtHom bU₁ (-bU₂) (by
    simp only [bTgtHom, aLift_W, aLift_Y, aLift_Z]
    exact isBRel_inv bRing_isBRel)

private noncomputable def bSigmaHom : BRing →+* ARing :=
  bLift (RingHom.id ARing) (-2 * (1 - aZ)) (-2 * aW) (isBRel_sigma aRing_rel)

private lemma bIdHom_comp_bInl : bIdHom.comp bInl = RingHom.id ARing :=
  bLift_comp_inl _ _ _ _

private lemma bIdHom_comp_bTgt : bIdHom.comp bTgtHom = RingHom.id ARing := by
  refine aHom_ext ?_ ?_ ?_ ?_
  · ext c; simp only [RingHom.comp_apply, bTgtHom, aLift_C, RingHom.id_apply]
    exact RingHom.congr_fun bIdHom_comp_bInl _
  · simp only [RingHom.comp_apply, bTgtHom, aLift_W, map_add, bIdHom, bLift_U₂, add_zero,
      RingHom.id_apply]
    exact RingHom.congr_fun bIdHom_comp_bInl aW
  · simp only [RingHom.comp_apply, bTgtHom, aLift_Y, RingHom.id_apply]
    exact RingHom.congr_fun bIdHom_comp_bInl aY
  · simp only [RingHom.comp_apply, bTgtHom, aLift_Z, RingHom.id_apply]
    exact RingHom.congr_fun bIdHom_comp_bInl aZ

private lemma bInvHom_comp_bInl : bInvHom.comp bInl = bTgtHom :=
  bLift_comp_inl _ _ _ _

private lemma bInvHom_comp_bTgt : bInvHom.comp bTgtHom = bInl := by
  refine aHom_ext ?_ ?_ ?_ ?_
  · ext c
    simp only [RingHom.comp_apply, bTgtHom, aLift_C]
    exact (RingHom.congr_fun bInvHom_comp_bInl (algebraMap KC ARing c)).trans
      (by simp only [bTgtHom, aLift_C, RingHom.comp_apply])
  · have hW : bInvHom (bInl aW) = bTgtHom aW := RingHom.congr_fun bInvHom_comp_bInl aW
    simp only [RingHom.comp_apply, bTgtHom, aLift_W, map_add]
    rw [hW, bTgtHom, aLift_W, bInvHom, bLift_U₂]; ring
  · have hY : bInvHom (bInl aY) = bTgtHom aY := RingHom.congr_fun bInvHom_comp_bInl aY
    rw [RingHom.comp_apply, bTgtHom, aLift_Y, hY, bTgtHom, aLift_Y]
  · have hZ : bInvHom (bInl aZ) = bTgtHom aZ := RingHom.congr_fun bInvHom_comp_bInl aZ
    rw [RingHom.comp_apply, bTgtHom, aLift_Z, hZ, bTgtHom, aLift_Z]

private lemma bInvHom_comp_self : bInvHom.comp bInvHom = RingHom.id BRing := by
  refine bHom_ext ?_ ?_ ?_
  · rw [RingHom.comp_assoc, bInvHom_comp_bInl, bInvHom_comp_bTgt, RingHom.id_comp]
  · simp only [RingHom.comp_apply, bInvHom, bLift_U₁, RingHom.id_apply]
  · simp only [RingHom.comp_apply, bInvHom, bLift_U₂, map_neg, neg_neg, RingHom.id_apply]

private lemma bSigmaHom_comp_bInl : bSigmaHom.comp bInl = RingHom.id ARing :=
  bLift_comp_inl _ _ _ _

private noncomputable abbrev XObj : Scheme.{u} := Spec (.of ARing)
private noncomputable abbrev RMor : Scheme.{u} := Spec (.of BRing)

private noncomputable def srcMor : RMor ⟶ XObj := Spec.map (CommRingCat.ofHom bInl)
private noncomputable def tgtMor : RMor ⟶ XObj := Spec.map (CommRingCat.ofHom bTgtHom)
private noncomputable def idRoot : XObj ⟶ RMor := Spec.map (CommRingCat.ofHom bIdHom)
private noncomputable def invRoot : RMor ⟶ RMor := Spec.map (CommRingCat.ofHom bInvHom)
private noncomputable def σSec : XObj ⟶ RMor := Spec.map (CommRingCat.ofHom bSigmaHom)

private lemma toSpecHom_isBRel {T : Scheme.{u}} (g : T ⟶ RMor) :
    IsBRel (toSpecHom (g ≫ srcMor) aW) (toSpecHom (g ≫ srcMor) aY)
      (toSpecHom (g ≫ srcMor) aZ) (toSpecHom g bU₁) (toSpecHom g bU₂) := by
  have h := bRing_isBRel
  have happ : ∀ a : ARing, toSpecHom (g ≫ srcMor) a = toSpecHom g (bInl a) := fun a => by
    rw [srcMor, toSpecHom_comp_specMap, RingHom.comp_apply]
  simp only [happ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [map_sub, map_mul, map_one, map_zero] using congrArg (toSpecHom g) h.g₁
  · simpa only [map_sub, map_mul, map_zero] using congrArg (toSpecHom g) h.g₂
  · simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] using
      congrArg (toSpecHom g) h.g₃
  · simpa only [map_add, map_mul, map_pow, map_ofNat, map_zero] using congrArg (toSpecHom g) h.g₄
  · simpa only [map_add, map_mul, map_ofNat, map_zero] using congrArg (toSpecHom g) h.g₅

private lemma toSpecHom_aRel {T : Scheme.{u}} (x : T ⟶ XObj) :
    (toSpecHom x aW) ^ 2 * toSpecHom x aY - toSpecHom x aZ * (1 - toSpecHom x aZ) = 0 := by
  simpa only [map_sub, map_mul, map_pow, map_one, map_zero] using congrArg (toSpecHom x) aRing_rel

private lemma toSpecHom_tgtMor_W {T : Scheme.{u}} (g : T ⟶ RMor) :
    toSpecHom (g ≫ tgtMor) aW = toSpecHom (g ≫ srcMor) aW + toSpecHom g bU₂ := by
  simp only [tgtMor, srcMor, toSpecHom_comp_specMap, RingHom.comp_apply, bTgtHom, aLift_W, map_add]

private lemma toSpecHom_tgtMor_Y {T : Scheme.{u}} (g : T ⟶ RMor) :
    toSpecHom (g ≫ tgtMor) aY = toSpecHom (g ≫ srcMor) aY := by
  simp only [tgtMor, srcMor, toSpecHom_comp_specMap, RingHom.comp_apply, bTgtHom, aLift_Y]

private lemma toSpecHom_tgtMor_Z {T : Scheme.{u}} (g : T ⟶ RMor) :
    toSpecHom (g ≫ tgtMor) aZ = toSpecHom (g ≫ srcMor) aZ := by
  simp only [tgtMor, srcMor, toSpecHom_comp_specMap, RingHom.comp_apply, bTgtHom, aLift_Z]

private lemma toSpecHom_tgtMor_C {T : Scheme.{u}} (g : T ⟶ RMor) (c : KC) :
    toSpecHom (g ≫ tgtMor) (algebraMap KC ARing c) =
      toSpecHom (g ≫ srcMor) (algebraMap KC ARing c) := by
  simp only [tgtMor, srcMor, toSpecHom_comp_specMap, RingHom.comp_apply, bTgtHom, aLift_C]

private lemma xObj_hom_ext {T : Scheme.{u}} {x₁ x₂ : T ⟶ XObj}
    (hC : (toSpecHom x₁).comp (algebraMap KC ARing) = (toSpecHom x₂).comp (algebraMap KC ARing))
    (hW : toSpecHom x₁ aW = toSpecHom x₂ aW) (hY : toSpecHom x₁ aY = toSpecHom x₂ aY)
    (hZ : toSpecHom x₁ aZ = toSpecHom x₂ aZ) : x₁ = x₂ :=
  toSpecHom_injective (aHom_ext hC hW hY hZ)

private lemma rMor_hom_ext {T : Scheme.{u}} {g₁ g₂ : T ⟶ RMor}
    (hsrc : g₁ ≫ srcMor = g₂ ≫ srcMor)
    (h₁ : toSpecHom g₁ bU₁ = toSpecHom g₂ bU₁)
    (h₂ : toSpecHom g₁ bU₂ = toSpecHom g₂ bU₂) : g₁ = g₂ := by
  apply toSpecHom_injective
  refine bHom_ext ?_ h₁ h₂
  rw [← toSpecHom_comp_specMap, ← toSpecHom_comp_specMap]
  exact congrArg toSpecHom hsrc

/-- Notice: for `p = (f, g) : T ⟶ pullback srcMor tgtMor` we have `f ≫ srcMor = g ≫ tgtMor`, so
`g` starts at `g ≫ srcMor` with `(v₁, v₂)` and ends at `g ≫ tgtMor = f ≫ srcMor` (adding `v₂` to
`w`), and `f` then goes from `f ≫ srcMor` to `f ≫ tgtMor` with `(u₁, u₂)`! Thus `comp (f, g)`
starts at `g ≫ srcMor` with composite `(v₁, v₂) * (u₁, u₂)`. -/
private lemma compRoot_isBRel :
    let p₁ := pullback.fst srcMor tgtMor
    let p₂ := pullback.snd srcMor tgtMor
    let α := toSpecHom (p₂ ≫ srcMor)
    let v₁ := toSpecHom p₂ bU₁
    let v₂ := toSpecHom p₂ bU₂
    let u₁ := toSpecHom p₁ bU₁
    let u₂ := toSpecHom p₁ bU₂
    IsBRel (α aW) (α aY) (α aZ) (v₁ + u₁ + v₁ * u₁ - α aY * v₂ * u₂) (v₂ + u₂) := by
  intro p₁ p₂ α v₁ v₂ u₁ u₂
  have hv : IsBRel (α aW) (α aY) (α aZ) v₁ v₂ := toSpecHom_isBRel p₂
  have hu0 := toSpecHom_isBRel p₁
  have hcond : p₁ ≫ srcMor = p₂ ≫ tgtMor := pullback.condition
  rw [hcond, toSpecHom_tgtMor_W, toSpecHom_tgtMor_Y, toSpecHom_tgtMor_Z] at hu0
  exact isBRel_comp (toSpecHom_aRel (p₂ ≫ srcMor)) hv hu0

private noncomputable def compRoot : pullback srcMor tgtMor ⟶ RMor :=
  let p₁ := pullback.fst srcMor tgtMor
  let p₂ := pullback.snd srcMor tgtMor
  let α := toSpecHom (p₂ ≫ srcMor)
  ofSpecHom (bLift α
    (toSpecHom p₂ bU₁ + toSpecHom p₁ bU₁ + toSpecHom p₂ bU₁ * toSpecHom p₁ bU₁ -
      α aY * toSpecHom p₂ bU₂ * toSpecHom p₁ bU₂)
    (toSpecHom p₂ bU₂ + toSpecHom p₁ bU₂)
    compRoot_isBRel)

private lemma compRoot_src : compRoot ≫ srcMor = pullback.snd srcMor tgtMor ≫ srcMor := by
  apply toSpecHom_injective
  calc toSpecHom (compRoot ≫ srcMor) = (toSpecHom compRoot).comp bInl :=
        toSpecHom_comp_specMap compRoot bInl
    _ = toSpecHom (pullback.snd srcMor tgtMor ≫ srcMor) := by
        rw [compRoot, toSpecHom_ofSpecHom, bLift_comp_inl]

private lemma toSpecHom_compRoot_U₁ {T : Scheme.{u}} (p : T ⟶ pullback srcMor tgtMor) :
    toSpecHom (p ≫ compRoot) bU₁ =
      toSpecHom (p ≫ pullback.snd srcMor tgtMor) bU₁ +
      toSpecHom (p ≫ pullback.fst srcMor tgtMor) bU₁ +
      toSpecHom (p ≫ pullback.snd srcMor tgtMor) bU₁ *
        toSpecHom (p ≫ pullback.fst srcMor tgtMor) bU₁ -
      toSpecHom (p ≫ pullback.snd srcMor tgtMor ≫ srcMor) aY *
        toSpecHom (p ≫ pullback.snd srcMor tgtMor) bU₂ *
        toSpecHom (p ≫ pullback.fst srcMor tgtMor) bU₂ := by
  rw [toSpecHom_comp_left, RingHom.comp_apply, compRoot, toSpecHom_ofSpecHom, bLift_U₁]
  simp only [map_sub, map_add, map_mul, toSpecHom_comp_left, RingHom.comp_apply]

private lemma toSpecHom_compRoot_U₂ {T : Scheme.{u}} (p : T ⟶ pullback srcMor tgtMor) :
    toSpecHom (p ≫ compRoot) bU₂ =
      toSpecHom (p ≫ pullback.snd srcMor tgtMor) bU₂ +
      toSpecHom (p ≫ pullback.fst srcMor tgtMor) bU₂ := by
  rw [toSpecHom_comp_left, RingHom.comp_apply, compRoot, toSpecHom_ofSpecHom, bLift_U₂, map_add]
  simp only [toSpecHom_comp_left, RingHom.comp_apply]

private lemma compRoot_tgt : compRoot ≫ tgtMor = pullback.fst srcMor tgtMor ≫ tgtMor := by
  have hcond : pullback.fst srcMor tgtMor ≫ srcMor = pullback.snd srcMor tgtMor ≫ tgtMor :=
    pullback.condition
  refine xObj_hom_ext ?_ ?_ ?_ ?_
  · ext c
    rw [RingHom.comp_apply, RingHom.comp_apply, toSpecHom_tgtMor_C, compRoot_src,
      toSpecHom_tgtMor_C, hcond, toSpecHom_tgtMor_C]
  · rw [toSpecHom_tgtMor_W, compRoot_src, toSpecHom_tgtMor_W, hcond, toSpecHom_tgtMor_W]
    have hu₂ := toSpecHom_compRoot_U₂ (𝟙 (pullback srcMor tgtMor))
    simp only [Category.id_comp] at hu₂
    rw [hu₂, add_assoc]
  · rw [toSpecHom_tgtMor_Y, compRoot_src, toSpecHom_tgtMor_Y, hcond, toSpecHom_tgtMor_Y]
  · rw [toSpecHom_tgtMor_Z, compRoot_src, toSpecHom_tgtMor_Z, hcond, toSpecHom_tgtMor_Z]

private lemma idRoot_src : idRoot ≫ srcMor = 𝟙 XObj := by
  rw [idRoot, srcMor, ← Spec.map_comp, ← CommRingCat.ofHom_comp, bIdHom_comp_bInl,
    CommRingCat.ofHom_id, Spec.map_id]

private lemma idRoot_tgt : idRoot ≫ tgtMor = 𝟙 XObj := by
  rw [idRoot, tgtMor, ← Spec.map_comp, ← CommRingCat.ofHom_comp, bIdHom_comp_bTgt,
    CommRingCat.ofHom_id, Spec.map_id]

private lemma invRoot_src : invRoot ≫ srcMor = tgtMor := by
  rw [invRoot, srcMor, tgtMor, ← Spec.map_comp, ← CommRingCat.ofHom_comp, bInvHom_comp_bInl]

private lemma invRoot_tgt : invRoot ≫ tgtMor = srcMor := by
  rw [invRoot, tgtMor, srcMor, ← Spec.map_comp, ← CommRingCat.ofHom_comp, bInvHom_comp_bTgt]

private lemma invRoot_inv : invRoot ≫ invRoot = 𝟙 RMor := by
  rw [invRoot, ← Spec.map_comp, ← CommRingCat.ofHom_comp, bInvHom_comp_self,
    CommRingCat.ofHom_id, Spec.map_id]

private lemma σSec_src : σSec ≫ srcMor = 𝟙 XObj := by
  rw [σSec, srcMor, ← Spec.map_comp, ← CommRingCat.ofHom_comp, bSigmaHom_comp_bInl,
    CommRingCat.ofHom_id, Spec.map_id]

private noncomputable def rootGroupoid : SchemeGroupoid.{u} where
  obj := XObj
  mor := RMor
  src := srcMor
  tgt := tgtMor
  idMor := idRoot
  inv := invRoot
  comp := compRoot
  idMor_src := idRoot_src
  idMor_tgt := idRoot_tgt
  inv_src := invRoot_src
  inv_tgt := invRoot_tgt
  comp_src := compRoot_src
  comp_tgt := compRoot_tgt
  comp_assoc := fun {T} fg gh f_gh fg_h hmid hf1 hf2 hg1 hg2 => by
    let f := fg ≫ pullback.fst srcMor tgtMor
    let g := fg ≫ pullback.snd srcMor tgtMor
    let h := gh ≫ pullback.snd srcMor tgtMor
    have hgh1 : gh ≫ pullback.fst srcMor tgtMor = g := hmid.symm
    have hfg_cond : f ≫ srcMor = g ≫ tgtMor := by
      simp only [f, g, Category.assoc, pullback.condition]
    have hgh_cond : g ≫ srcMor = h ≫ tgtMor := by
      rw [← hgh1]; simp only [h, Category.assoc, pullback.condition]
    have hsrc_gh : (gh ≫ compRoot) ≫ srcMor = h ≫ srcMor := by
      simp only [h, Category.assoc, compRoot_src]
    have hsrc_fg : (fg ≫ compRoot) ≫ srcMor = g ≫ srcMor := by
      simp only [g, Category.assoc, compRoot_src]
    refine rMor_hom_ext ?_ ?_ ?_
    · simp only [Category.assoc, compRoot_src]
      rw [← Category.assoc fg_h, hg2, ← Category.assoc f_gh, hf2]
      simp only [Category.assoc, compRoot_src]
    · rw [toSpecHom_compRoot_U₁, toSpecHom_compRoot_U₁, hg1, hg2, hf1, hf2,
        toSpecHom_compRoot_U₁, toSpecHom_compRoot_U₁]
      have hYg : toSpecHom (fg ≫ pullback.snd srcMor tgtMor ≫ srcMor) aY =
          toSpecHom (h ≫ srcMor) aY := by
        rw [← Category.assoc fg]; change toSpecHom (g ≫ srcMor) aY = _
        rw [hgh_cond, toSpecHom_tgtMor_Y]
      have hYgh : toSpecHom (f_gh ≫ pullback.snd srcMor tgtMor ≫ srcMor) aY =
          toSpecHom (h ≫ srcMor) aY := by
        rw [← Category.assoc f_gh, hf2, hsrc_gh]
      have hYfg : toSpecHom (gh ≫ pullback.snd srcMor tgtMor ≫ srcMor) aY =
          toSpecHom (h ≫ srcMor) aY := by rw [← Category.assoc gh]
      rw [hYg, hYgh, hYfg, hgh1]
      have hhR := toSpecHom_isBRel h
      have hgR := toSpecHom_isBRel g
      rw [hgh_cond, toSpecHom_tgtMor_W, toSpecHom_tgtMor_Y, toSpecHom_tgtMor_Z] at hgR
      have hfR := toSpecHom_isBRel f
      rw [hfg_cond, toSpecHom_tgtMor_W, toSpecHom_tgtMor_Y, toSpecHom_tgtMor_Z,
        hgh_cond, toSpecHom_tgtMor_W, toSpecHom_tgtMor_Y, toSpecHom_tgtMor_Z] at hfR
      have hYfgh : toSpecHom (fg_h ≫ pullback.snd srcMor tgtMor ≫ srcMor) aY =
          toSpecHom (h ≫ srcMor) aY := by rw [← Category.assoc, hg2]
      rw [hYfgh, toSpecHom_compRoot_U₂, toSpecHom_compRoot_U₂, hgh1]
      exact (isBRel_comp_assoc (toSpecHom_aRel (h ≫ srcMor)) hhR hgR hfR).symm
    · rw [toSpecHom_compRoot_U₂, toSpecHom_compRoot_U₂, hg1, hg2, hf1, hf2,
        toSpecHom_compRoot_U₂, toSpecHom_compRoot_U₂, hgh1, add_assoc]
  id_comp := fun {T} p hp => by
    have hu₁ : toSpecHom (p ≫ pullback.fst srcMor tgtMor) bU₁ = 0 := by
      simp only [hp, ← Category.assoc, idRoot, toSpecHom_comp_specMap, RingHom.comp_apply,
        bIdHom, bLift_U₁, map_zero]
    have hu₂ : toSpecHom (p ≫ pullback.fst srcMor tgtMor) bU₂ = 0 := by
      simp only [hp, ← Category.assoc, idRoot, toSpecHom_comp_specMap, RingHom.comp_apply,
        bIdHom, bLift_U₂, map_zero]
    refine rMor_hom_ext (by rw [Category.assoc, compRoot_src, Category.assoc])
      (by rw [toSpecHom_compRoot_U₁, hu₁, hu₂]; ring)
      (by rw [toSpecHom_compRoot_U₂, hu₂, add_zero])
  comp_id := fun {T} p hp => by
    have hv₁ : toSpecHom (p ≫ pullback.snd srcMor tgtMor) bU₁ = 0 := by
      simp only [hp, ← Category.assoc, idRoot, toSpecHom_comp_specMap, RingHom.comp_apply,
        bIdHom, bLift_U₁, map_zero]
    have hv₂ : toSpecHom (p ≫ pullback.snd srcMor tgtMor) bU₂ = 0 := by
      simp only [hp, ← Category.assoc, idRoot, toSpecHom_comp_specMap, RingHom.comp_apply,
        bIdHom, bLift_U₂, map_zero]
    refine rMor_hom_ext
      (by rw [Category.assoc, compRoot_src, ← Category.assoc p, hp]
          simp only [Category.assoc, idRoot_src, Category.comp_id])
      (by rw [toSpecHom_compRoot_U₁, hv₁, hv₂]; ring)
      (by rw [toSpecHom_compRoot_U₂, hv₂, zero_add])
  inv_comp := fun {T} p hp => by
    have hu₁ : toSpecHom (p ≫ pullback.fst srcMor tgtMor) bU₁ =
        toSpecHom (p ≫ pullback.snd srcMor tgtMor) bU₁ := by
      simp only [hp, ← Category.assoc, invRoot, toSpecHom_comp_specMap, RingHom.comp_apply,
        bInvHom, bLift_U₁]
    have hu₂ : toSpecHom (p ≫ pullback.fst srcMor tgtMor) bU₂ =
        -toSpecHom (p ≫ pullback.snd srcMor tgtMor) bU₂ := by
      simp only [hp, ← Category.assoc, invRoot, toSpecHom_comp_specMap, RingHom.comp_apply,
        bInvHom, bLift_U₂, map_neg]
    have hid₁ : toSpecHom (p ≫ pullback.snd srcMor tgtMor ≫ srcMor ≫ idRoot) bU₁ = 0 := by
      simp only [← Category.assoc, idRoot, toSpecHom_comp_specMap, RingHom.comp_apply,
        bIdHom, bLift_U₁, map_zero]
    have hid₂ : toSpecHom (p ≫ pullback.snd srcMor tgtMor ≫ srcMor ≫ idRoot) bU₂ = 0 := by
      simp only [← Category.assoc, idRoot, toSpecHom_comp_specMap, RingHom.comp_apply,
        bIdHom, bLift_U₂, map_zero]
    refine rMor_hom_ext
      (by simp only [Category.assoc, compRoot_src, idRoot_src, Category.comp_id])
      (by rw [toSpecHom_compRoot_U₁, hu₁, hu₂, hid₁, ← Category.assoc p]
          exact isBRel_comp_inv (toSpecHom_isBRel (p ≫ pullback.snd srcMor tgtMor)))
      (by rw [toSpecHom_compRoot_U₂, hu₂, hid₂, add_neg_cancel])
  comp_inv := fun {T} p hp => by
    let g := p ≫ pullback.snd srcMor tgtMor
    have hf : p ≫ pullback.fst srcMor tgtMor = g ≫ invRoot := by
      dsimp only [g]; rw [hp]; simp only [Category.assoc, invRoot_inv, Category.comp_id]
    have hu₁ : toSpecHom (p ≫ pullback.fst srcMor tgtMor) bU₁ = toSpecHom g bU₁ := by
      rw [hf, invRoot, toSpecHom_comp_specMap, RingHom.comp_apply, bInvHom, bLift_U₁]
    have hu₂ : toSpecHom (p ≫ pullback.fst srcMor tgtMor) bU₂ = -toSpecHom g bU₂ := by
      rw [hf, invRoot, toSpecHom_comp_specMap, RingHom.comp_apply, bInvHom, bLift_U₂, map_neg]
    have hid₁ : toSpecHom (p ≫ pullback.fst srcMor tgtMor ≫ tgtMor ≫ idRoot) bU₁ = 0 := by
      simp only [← Category.assoc, idRoot, toSpecHom_comp_specMap, RingHom.comp_apply,
        bIdHom, bLift_U₁, map_zero]
    have hid₂ : toSpecHom (p ≫ pullback.fst srcMor tgtMor ≫ tgtMor ≫ idRoot) bU₂ = 0 := by
      simp only [← Category.assoc, idRoot, toSpecHom_comp_specMap, RingHom.comp_apply,
        bIdHom, bLift_U₂, map_zero]
    refine rMor_hom_ext
      (by rw [Category.assoc, compRoot_src, ← Category.assoc p, hp]
          simp only [Category.assoc, invRoot_src, idRoot_src, Category.comp_id])
      (by rw [toSpecHom_compRoot_U₁, hu₁, hu₂, hid₁]
          exact isBRel_comp_inv (toSpecHom_isBRel g))
      (by rw [toSpecHom_compRoot_U₂, hu₂, hid₂, add_neg_cancel])

/-! ### Section 4. `srcMor` and `tgtMor` are finite locally free of rank 2 -/

private lemma isFiniteFree_away_omz {R' S' : Type u} [CommRing R'] [CommRing S']
    [Algebra ARing R'] [Algebra BRing S']
    [IsLocalization.Away aOmz R'] [IsLocalization.Away (bInl aOmz) S']
    (ψ : R' →+* S') (hψ : ∀ a : ARing, ψ (algebraMap ARing R' a) = algebraMap BRing S' (bInl a)) :
    IsFiniteFreeRingHom ψ := by
  let ιR := algebraMap ARing R'
  let ιS := algebraMap BRing S'
  have hF : (ιR aW) ^ 2 * ιR aY - ιR aZ * (1 - ιR aZ) = 0 := by
    simpa only [ιR, map_sub, map_mul, map_pow, map_one, map_zero] using congrArg ιR aRing_rel
  let Q := QuadTwo R' (-2 : R')
  let j : R' →+* Q := QuadTwo.inl (-2 : R')
  let e : Q := QuadTwo.gen (-2 : R')
  have he : e ^ 2 + 2 * e = 0 := by
    have hsq := QuadTwo.gen_sq (-2 : R')
    change e ^ 2 = j (-2) * e at hsq
    rw [hsq, map_neg, map_ofNat]; ring
  have hrelQ : IsBRel (j (ιR aW)) (j (ιR aY)) (j (ιR aZ))
      (j (ιR aOmz) * e) (j (ιR aW) * e) := by
    have hFQ : (j (ιR aW)) ^ 2 * j (ιR aY) - j (ιR aZ) * (1 - j (ιR aZ)) = 0 := by
      simpa only [map_sub, map_mul, map_pow, map_one, map_zero] using congrArg j hF
    have homz : j (ιR aOmz) = 1 - j (ιR aZ) := by
      simp only [ιR, aOmz, map_sub, map_one]
    rw [homz]
    refine ⟨by ring, by linear_combination -e * hFQ,
      by linear_combination (1 - j (ιR aZ)) ^ 2 * he,
      by linear_combination (j (ιR aW)) ^ 2 * he,
      by linear_combination (1 - j (ιR aZ)) * j (ιR aW) * he⟩
  let toQ₀ : BRing →+* Q := bLift (j.comp ιR) (j (ιR aOmz) * e) (j (ιR aW) * e) hrelQ
  have hunitQ : IsUnit (toQ₀ (bInl aOmz)) := by
    have heq : toQ₀ (bInl aOmz) = j (ιR aOmz) := RingHom.congr_fun (bLift_comp_inl _ _ _ hrelQ) aOmz
    rw [heq]
    exact (IsLocalization.Away.algebraMap_isUnit (S := R') aOmz).map j
  let algBQ : Algebra BRing Q := toQ₀.toAlgebra
  let toQ : S' →+* Q := IsLocalization.Away.lift (bInl aOmz) hunitQ
  have htoQ_ι : ∀ b : BRing, toQ (ιS b) = toQ₀ b :=
    IsLocalization.Away.lift_eq (bInl aOmz) hunitQ
  obtain ⟨uOmz, huOmz⟩ := (IsLocalization.Away.algebraMap_isUnit (S := R') aOmz).exists_right_inv
  have huS : ιS (bInl aOmz) * ψ uOmz = 1 := by
    rw [← hψ, ← map_mul, huOmz, map_one]
  let ω : S' := ιS bU₁ * ψ uOmz
  have hω : ω ^ 2 = ψ (-2) * ω := by
    have hg₃ : (ιS bU₁) ^ 2 + 2 * ιS (bInl aOmz) * ιS bU₁ = 0 := by
      simpa only [ιS, aOmz, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
        map_zero] using congrArg ιS bRing_isBRel.g₃
    rw [map_neg, map_ofNat]
    dsimp only [ω]
    linear_combination (ψ uOmz) ^ 2 * hg₃ - 2 * ιS bU₁ * ψ uOmz * huS
  let fromQ : Q →+* S' := QuadTwo.lift ψ ω hω
  have hto_from : ∀ q : Q, toQ (fromQ q) = q := by
    suffices h : toQ.comp fromQ = RingHom.id Q from RingHom.congr_fun h
    refine QuadTwo.hom_ext ?_ ?_
    · have hfr : ∀ r : R', fromQ (j r) = ψ r := RingHom.congr_fun (QuadTwo.lift_comp_inl ψ ω hω)
      have hto : ∀ a : ARing, toQ₀ (bInl a) = j (ιR a) :=
        RingHom.congr_fun (bLift_comp_inl _ _ _ hrelQ)
      apply IsLocalization.ringHom_ext (Submonoid.powers aOmz)
      ext a
      change toQ (fromQ (j (ιR a))) = j (ιR a)
      rw [hfr, hψ, htoQ_ι, hto]
    · have hto : toQ₀ (bInl aOmz) = j (ιR aOmz) :=
        RingHom.congr_fun (bLift_comp_inl _ _ _ hrelQ) aOmz
      have hpu : toQ (ψ uOmz) = j uOmz := by
        have h1 : j (ιR aOmz) * toQ (ψ uOmz) = 1 := by
          rw [← hto, ← htoQ_ι, ← map_mul, huS, map_one]
        have h2 : j uOmz * j (ιR aOmz) = 1 := by rw [← map_mul, mul_comm, huOmz, map_one]
        calc toQ (ψ uOmz) = (j uOmz * j (ιR aOmz)) * toQ (ψ uOmz) := by rw [h2, one_mul]
          _ = j uOmz * (j (ιR aOmz) * toQ (ψ uOmz)) := by ring
          _ = j uOmz := by rw [h1, mul_one]
      change toQ (fromQ e) = e
      have hfg : fromQ e = ω := QuadTwo.lift_gen ψ ω hω
      have htu : toQ₀ bU₁ = j (ιR aOmz) * e := bLift_U₁ _ _ _ hrelQ
      rw [hfg, show ω = ιS bU₁ * ψ uOmz from rfl, map_mul, htoQ_ι, htu, hpu]
      calc j (ιR aOmz) * e * j uOmz = j (ιR aOmz * uOmz) * e := by rw [map_mul]; ring
        _ = e := by rw [huOmz, map_one, one_mul]
  have hfr : ∀ r : R', fromQ (j r) = ψ r := RingHom.congr_fun (QuadTwo.lift_comp_inl ψ ω hω)
  have hfrom_to : ∀ s : S', fromQ (toQ s) = s := by
    suffices h : fromQ.comp toQ = RingHom.id S' from RingHom.congr_fun h
    apply IsLocalization.ringHom_ext (Submonoid.powers (bInl aOmz))
    refine bHom_ext ?_ ?_ ?_
    · ext a
      change fromQ (toQ (ιS (bInl a))) = ιS (bInl a)
      have hto : toQ₀ (bInl a) = j (ιR a) := RingHom.congr_fun (bLift_comp_inl _ _ _ hrelQ) a
      rw [htoQ_ι, hto, hfr, hψ]
    · change fromQ (toQ (ιS bU₁)) = ιS bU₁
      have htu : toQ₀ bU₁ = j (ιR aOmz) * e := bLift_U₁ _ _ _ hrelQ
      have hfg : fromQ e = ω := QuadTwo.lift_gen ψ ω hω
      rw [htoQ_ι, htu, map_mul, hfr, hfg, hψ]
      dsimp only [ω]; linear_combination ιS bU₁ * huS
    · change fromQ (toQ (ιS bU₂)) = ιS bU₂
      have htu : toQ₀ bU₂ = j (ιR aW) * e := bLift_U₂ _ _ _ hrelQ
      have hfg : fromQ e = ω := QuadTwo.lift_gen ψ ω hω
      rw [htoQ_ι, htu, map_mul, hfr, hfg, hψ]
      have hg₁ : ιS (bInl aW) * ιS bU₁ - ιS (bInl aOmz) * ιS bU₂ = 0 := by
        simpa only [ιS, aOmz, map_sub, map_mul, map_one, map_zero] using
          congrArg ιS bRing_isBRel.g₁
      dsimp only [ω]; linear_combination ψ uOmz * hg₁ + ιS bU₂ * huS
  let eB : Q ≃+* S' :=
    { fromQ with
      invFun := toQ
      left_inv := hto_from
      right_inv := hfrom_to }
  exact isFiniteFreeRingHom_of_equiv (RingEquiv.refl R') eB
    (fun r => (RingHom.congr_fun (QuadTwo.lift_comp_inl ψ ω hω) r).symm)
    (QuadTwo.isFiniteFree_inl (-2 : R'))

private lemma isFiniteFree_away_z {R' S' : Type u} [CommRing R'] [CommRing S']
    [Algebra ARing R'] [Algebra BRing S']
    [IsLocalization.Away aZ R'] [IsLocalization.Away (bInl aZ) S']
    (ψ : R' →+* S') (hψ : ∀ a : ARing, ψ (algebraMap ARing R' a) = algebraMap BRing S' (bInl a)) :
    IsFiniteFreeRingHom ψ := by
  let ιR := algebraMap ARing R'
  let ιS := algebraMap BRing S'
  have hF : (ιR aW) ^ 2 * ιR aY - ιR aZ * (1 - ιR aZ) = 0 := by
    simpa only [ιR, map_sub, map_mul, map_pow, map_one, map_zero] using congrArg ιR aRing_rel
  obtain ⟨uZ, huZ⟩ := (IsLocalization.Away.algebraMap_isUnit (S := R') aZ).exists_right_inv
  have huS : ιS (bInl aZ) * ψ uZ = 1 := by rw [← hψ, ← map_mul, huZ, map_one]
  let c : R' := -2 * ιR aW
  let Q := QuadTwo R' c
  let j : R' →+* Q := QuadTwo.inl c
  let e : Q := QuadTwo.gen c
  have he : e ^ 2 + 2 * j (ιR aW) * e = 0 := by
    have hsq := QuadTwo.gen_sq c
    change e ^ 2 = j (-2 * ιR aW) * e at hsq
    rw [hsq, map_mul, map_neg, map_ofNat]; ring
  have hjZ : j (ιR aZ) * j uZ - 1 = 0 := by rw [← map_mul, huZ, map_one, sub_self]
  have hFQ : (j (ιR aW)) ^ 2 * j (ιR aY) - j (ιR aZ) * (1 - j (ιR aZ)) = 0 := by
    simpa only [map_sub, map_mul, map_pow, map_one, map_zero] using congrArg j hF
  have hrelQ : IsBRel (j (ιR aW)) (j (ιR aY)) (j (ιR aZ))
      (j (ιR aW) * j (ιR aY) * j uZ * e) e :=
    ⟨by linear_combination j uZ * e * hFQ + (1 - j (ιR aZ)) * e * hjZ,
      by linear_combination j (ιR aW) * j (ιR aY) * e * hjZ,
      by
        linear_combination (j (ιR aW)) ^ 2 * (j (ιR aY)) ^ 2 * (j uZ) ^ 2 * he -
          2 * j (ιR aW) * j (ιR aY) * (j uZ) ^ 2 * e * hFQ -
          2 * (1 - j (ιR aZ)) * j (ιR aW) * j (ιR aY) * j uZ * e * hjZ,
      he,
      by linear_combination j (ιR aW) * j (ιR aY) * j uZ * he⟩
  let toQ₀ : BRing →+* Q := bLift (j.comp ιR) (j (ιR aW) * j (ιR aY) * j uZ * e) e hrelQ
  have hunitQ : IsUnit (toQ₀ (bInl aZ)) := by
    have heq : toQ₀ (bInl aZ) = j (ιR aZ) := RingHom.congr_fun (bLift_comp_inl _ _ _ hrelQ) aZ
    rw [heq]; exact (IsLocalization.Away.algebraMap_isUnit (S := R') aZ).map j
  let algBQ : Algebra BRing Q := toQ₀.toAlgebra
  let toQ : S' →+* Q := IsLocalization.Away.lift (bInl aZ) hunitQ
  have htoQ_ι : ∀ b : BRing, toQ (ιS b) = toQ₀ b :=
    IsLocalization.Away.lift_eq (bInl aZ) hunitQ
  have hω : (ιS bU₂) ^ 2 = ψ c * ιS bU₂ := by
    have hg₄ : (ιS bU₂) ^ 2 + 2 * ιS (bInl aW) * ιS bU₂ = 0 := by
      simpa only [ιS, map_add, map_mul, map_pow, map_ofNat, map_zero] using
        congrArg ιS bRing_isBRel.g₄
    dsimp only [c]; rw [map_mul, map_neg, map_ofNat, hψ]
    linear_combination hg₄
  let fromQ : Q →+* S' := QuadTwo.lift ψ (ιS bU₂) hω
  have hfr : ∀ r : R', fromQ (j r) = ψ r := RingHom.congr_fun (QuadTwo.lift_comp_inl ψ _ hω)
  have hfg : fromQ e = ιS bU₂ := QuadTwo.lift_gen ψ (ιS bU₂) hω
  have hto_from : ∀ q : Q, toQ (fromQ q) = q := by
    suffices h : toQ.comp fromQ = RingHom.id Q from RingHom.congr_fun h
    refine QuadTwo.hom_ext ?_ ?_
    · apply IsLocalization.ringHom_ext (Submonoid.powers aZ)
      ext a
      change toQ (fromQ (j (ιR a))) = j (ιR a)
      have hto : toQ₀ (bInl a) = j (ιR a) := RingHom.congr_fun (bLift_comp_inl _ _ _ hrelQ) a
      rw [hfr, hψ, htoQ_ι, hto]
    · change toQ (fromQ e) = e
      rw [hfg, htoQ_ι]; exact bLift_U₂ _ _ _ hrelQ
  have hfrom_to : ∀ s : S', fromQ (toQ s) = s := by
    suffices h : fromQ.comp toQ = RingHom.id S' from RingHom.congr_fun h
    apply IsLocalization.ringHom_ext (Submonoid.powers (bInl aZ))
    refine bHom_ext ?_ ?_ ?_
    · ext a
      change fromQ (toQ (ιS (bInl a))) = ιS (bInl a)
      have hto : toQ₀ (bInl a) = j (ιR a) := RingHom.congr_fun (bLift_comp_inl _ _ _ hrelQ) a
      rw [htoQ_ι, hto, hfr, hψ]
    · change fromQ (toQ (ιS bU₁)) = ιS bU₁
      have htu : toQ₀ bU₁ = j (ιR aW) * j (ιR aY) * j uZ * e := bLift_U₁ _ _ _ hrelQ
      rw [htoQ_ι, htu, map_mul, map_mul, map_mul, hfr, hfr, hfr, hfg, hψ, hψ]
      have hg₂ : ιS (bInl aZ) * ιS bU₁ - ιS (bInl aW) * ιS (bInl aY) * ιS bU₂ = 0 := by
        simpa only [ιS, map_sub, map_mul, map_zero] using congrArg ιS bRing_isBRel.g₂
      linear_combination -ψ uZ * hg₂ + ιS bU₁ * huS
    · change fromQ (toQ (ιS bU₂)) = ιS bU₂
      have htu : toQ₀ bU₂ = e := bLift_U₂ _ _ _ hrelQ
      rw [htoQ_ι, htu, hfg]
  let eB : Q ≃+* S' :=
    { fromQ with invFun := toQ, left_inv := hto_from, right_inv := hfrom_to }
  exact isFiniteFreeRingHom_of_equiv (RingEquiv.refl R') eB
    (fun r => (RingHom.congr_fun (QuadTwo.lift_comp_inl ψ _ hω) r).symm)
    (QuadTwo.isFiniteFree_inl c)

private lemma spec_basicOpen_eq {R : Type u} [CommRing R] (r : R) :
    (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv.hom r) =
      (⟨(PrimeSpectrum.basicOpen r).1, (PrimeSpectrum.basicOpen r).2⟩ : (Spec (.of R)).Opens) := by
  ext x; exact SetLike.ext_iff.mp (AlgebraicGeometry.basicOpen_eq_of_affine r) x

private lemma isAffineOpen_spec_basicOpen {R : Type u} [CommRing R] (r : R) :
    IsAffineOpen (⟨(PrimeSpectrum.basicOpen r).1, (PrimeSpectrum.basicOpen r).2⟩ :
      (Spec (.of R)).Opens) :=
  spec_basicOpen_eq r ▸ (isAffineOpen_top (Spec (.of R))).basicOpen _

private lemma spec_basicOpen_away {R : Type u} [CommRing R] (r : R) :
    let U : (Spec (.of R)).Opens := ⟨(PrimeSpectrum.basicOpen r).1, (PrimeSpectrum.basicOpen r).2⟩
    let ι : R →+* Γ(Spec (.of R), U) :=
      ((Spec (.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom
    @IsLocalization.Away R _ r Γ(Spec (.of R), U) _ ι.toAlgebra := by
  intro U ι
  let rTop : Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv.hom r
  let U₀ : (Spec (.of R)).Opens := (Spec (.of R)).basicOpen rTop
  have hloc₀ : IsLocalization.Away rTop Γ(Spec (.of R), U₀) :=
    (isAffineOpen_top (Spec (.of R))).isLocalization_basicOpen rTop
  have hUU : U₀ = U := spec_basicOpen_eq r
  let eU : Γ(Spec (.of R), U₀) ≃+* Γ(Spec (.of R), U) :=
    ((Spec (.of R)).presheaf.mapIso
      (eqToIso (congrArg Opposite.op hUU))).commRingCatIsoToRingEquiv
  let eR : Γ(Spec (.of R), ⊤) ≃+* R := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  have hres : ∀ t : Γ(Spec (.of R), ⊤),
      eU (algebraMap Γ(Spec (.of R), ⊤) Γ(Spec (.of R), U₀) t) =
        ((Spec (.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom t := fun t => by
    change ((Spec (.of R)).presheaf.map (homOfLE (le_top : U₀ ≤ ⊤)).op ≫
        (Spec (.of R)).presheaf.map (eqToHom (congrArg Opposite.op hUU))).hom t = _
    rw [← Functor.map_comp]; rfl
  let _ : Algebra R Γ(Spec (.of R), U) := ι.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    have hu₀ : IsUnit (algebraMap Γ(Spec (.of R), ⊤) Γ(Spec (.of R), U₀) (rTop ^ k)) :=
      IsLocalization.map_units Γ(Spec (.of R), U₀) (⟨rTop ^ k, k, rfl⟩ : Submonoid.powers rTop)
    have hmap : eU (algebraMap Γ(Spec (.of R), ⊤) Γ(Spec (.of R), U₀) (rTop ^ k)) =
        algebraMap R Γ(Spec (.of R), U) (r ^ k) := by
      rw [hres, map_pow]
      change (((Spec (.of R)).presheaf.map _).hom rTop) ^ k =
        ((Spec (.of R)).presheaf.map _).hom ((Scheme.ΓSpecIso (.of R)).inv.hom (r ^ k))
      rw [map_pow, map_pow]
    exact hmap ▸ hu₀.map eU.toRingHom
  · intro z
    obtain ⟨⟨xTop, ⟨_, k, rfl⟩⟩, hx⟩ :=
      @IsLocalization.surj _ _ (Submonoid.powers rTop) Γ(Spec (.of R), U₀) _ _ hloc₀ (eU.symm z)
    refine ⟨⟨eR xTop, ⟨r ^ k, k, rfl⟩⟩, ?_⟩
    have hx' := congrArg eU hx
    rw [map_mul, eU.apply_symm_apply, hres, hres] at hx'
    have h1 : algebraMap R Γ(Spec (.of R), U) (r ^ k) =
        ((Spec (.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom (rTop ^ k) := by
      change ((Spec (.of R)).presheaf.map _).hom ((Scheme.ΓSpecIso (.of R)).inv.hom (r ^ k)) = _
      rw [map_pow]
    have h2 : algebraMap R Γ(Spec (.of R), U) (eR xTop) =
        ((Spec (.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom xTop := by
      change ((Spec (.of R)).presheaf.map _).hom
        (((Scheme.ΓSpecIso (.of R)).hom ≫ (Scheme.ΓSpecIso (.of R)).inv).hom xTop) = _
      rw [(Scheme.ΓSpecIso (.of R)).hom_inv_id]; rfl
    rw [h1, h2, hx']
  · intro x y hxy
    have h0 : eU (algebraMap Γ(Spec (.of R), ⊤) Γ(Spec (.of R), U₀) (eR.symm x)) =
        eU (algebraMap Γ(Spec (.of R), ⊤) Γ(Spec (.of R), U₀) (eR.symm y)) := by
      rw [hres, hres]; exact hxy
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (@IsLocalization.eq_iff_exists _ _ (Submonoid.powers rTop) Γ(Spec (.of R), U₀) _ _ hloc₀).mp
        (eU.injective h0)
    refine ⟨⟨r ^ k, k, rfl⟩, ?_⟩
    have hk' := congrArg eR hk
    have hrr : eR rTop = r :=
      congrArg (fun m : CommRingCat.of R ⟶ CommRingCat.of R => m.hom r)
        (Scheme.ΓSpecIso (.of R)).inv_hom_id
    simpa only [map_mul, map_pow, hrr, eR.apply_symm_apply] using hk'

private lemma srcMor_app_basicOpen_data (r : ARing) :
    let U : XObj.Opens := ⟨(PrimeSpectrum.basicOpen r).1, (PrimeSpectrum.basicOpen r).2⟩
    let V : RMor.Opens :=
      ⟨(PrimeSpectrum.basicOpen (bInl r)).1, (PrimeSpectrum.basicOpen (bInl r)).2⟩
    ∃ (algA : Algebra ARing Γ(XObj, U)) (algB : Algebra BRing Γ(RMor, V))
      (_ : @IsLocalization.Away ARing _ r Γ(XObj, U) _ algA)
      (_ : @IsLocalization.Away BRing _ (bInl r) Γ(RMor, V) _ algB)
      (eB : Γ(RMor, V) ≃+* Γ(RMor, srcMor ⁻¹ᵁ U)),
      ∀ a : ARing,
        (srcMor.app U).hom (@algebraMap ARing Γ(XObj, U) _ _ algA a) =
          eB (@algebraMap BRing Γ(RMor, V) _ _ algB (bInl a)) := by
  intro U V
  let algA : Algebra ARing Γ(XObj, U) :=
    (((XObj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
      (Scheme.ΓSpecIso (.of ARing)).inv.hom)).toAlgebra
  let algB : Algebra BRing Γ(RMor, V) :=
    (((RMor.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.comp
      (Scheme.ΓSpecIso (.of BRing)).inv.hom)).toAlgebra
  have hVU : V = srcMor ⁻¹ᵁ U := by ext q; exact Iff.rfl
  let eB : Γ(RMor, V) ≃+* Γ(RMor, srcMor ⁻¹ᵁ U) :=
    (RMor.presheaf.mapIso (eqToIso (congrArg Opposite.op hVU))).commRingCatIsoToRingEquiv
  refine ⟨algA, algB, spec_basicOpen_away r, spec_basicOpen_away (bInl r), eB, fun a => ?_⟩
  have hnat1 := congrArg (fun k : Γ(XObj, ⊤) ⟶ Γ(RMor, srcMor ⁻¹ᵁ U) =>
      k.hom ((Scheme.ΓSpecIso (.of ARing)).inv.hom a))
    (srcMor.naturality (homOfLE (le_top : U ≤ ⊤)).op)
  have hnat2 := congrArg (fun k : CommRingCat.of ARing ⟶ Γ(RMor, ⊤) =>
      (RMor.presheaf.map (homOfLE (le_top : srcMor ⁻¹ᵁ U ≤ ⊤)).op).hom (k.hom a))
    (spec_map_appTop_inv bInl)
  have hres : eB (@algebraMap BRing Γ(RMor, V) _ _ algB (bInl a)) =
      (RMor.presheaf.map (homOfLE (le_top : srcMor ⁻¹ᵁ U ≤ ⊤)).op).hom
        ((Scheme.ΓSpecIso (.of BRing)).inv.hom (bInl a)) := by
    change (RMor.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫
        RMor.presheaf.map (eqToHom (congrArg Opposite.op hVU))).hom _ = _
    rw [← Functor.map_comp]; rfl
  exact hnat1.symm.trans (hnat2.trans hres.symm)

private lemma isFiniteLocallyFree_src : IsFiniteLocallyFree srcMor := by
  refine ⟨isAffineHom_of_isAffine srcMor, fun x => ?_⟩
  by_cases hz : aZ ∈ x.asIdeal
  · have homz : aOmz ∉ x.asIdeal := fun h => by
      have h1 : (1 : ARing) ∈ x.asIdeal := (sub_add_cancel 1 aZ) ▸ x.asIdeal.add_mem h hz
      exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    obtain ⟨algA, algB, hlocA, hlocB, eB, hcomm⟩ := srcMor_app_basicOpen_data aOmz
    let U : XObj.Opens := ⟨(PrimeSpectrum.basicOpen aOmz).1, (PrimeSpectrum.basicOpen aOmz).2⟩
    let V : RMor.Opens :=
      ⟨(PrimeSpectrum.basicOpen (bInl aOmz)).1, (PrimeSpectrum.basicOpen (bInl aOmz)).2⟩
    let ψ : Γ(XObj, U) →+* Γ(RMor, V) := eB.symm.toRingHom.comp (srcMor.app U).hom
    have hψ : ∀ a : ARing, ψ (@algebraMap ARing Γ(XObj, U) _ _ algA a) =
        @algebraMap BRing Γ(RMor, V) _ _ algB (bInl a) := fun a => by
      change eB.symm ((srcMor.app U).hom _) = _; rw [hcomm, eB.symm_apply_apply]
    refine ⟨U, homz, isAffineOpen_spec_basicOpen aOmz, ?_⟩
    exact isFiniteFreeRingHom_of_equiv (RingEquiv.refl _) eB
      (fun s => by change (srcMor.app U).hom s = eB (eB.symm ((srcMor.app U).hom s))
                   exact (eB.apply_symm_apply _).symm)
      (@isFiniteFree_away_omz _ _ _ _ algA algB hlocA hlocB ψ hψ)
  · obtain ⟨algA, algB, hlocA, hlocB, eB, hcomm⟩ := srcMor_app_basicOpen_data aZ
    let U : XObj.Opens := ⟨(PrimeSpectrum.basicOpen aZ).1, (PrimeSpectrum.basicOpen aZ).2⟩
    let V : RMor.Opens :=
      ⟨(PrimeSpectrum.basicOpen (bInl aZ)).1, (PrimeSpectrum.basicOpen (bInl aZ)).2⟩
    let ψ : Γ(XObj, U) →+* Γ(RMor, V) := eB.symm.toRingHom.comp (srcMor.app U).hom
    have hψ : ∀ a : ARing, ψ (@algebraMap ARing Γ(XObj, U) _ _ algA a) =
        @algebraMap BRing Γ(RMor, V) _ _ algB (bInl a) := fun a => by
      change eB.symm ((srcMor.app U).hom _) = _; rw [hcomm, eB.symm_apply_apply]
    refine ⟨U, hz, isAffineOpen_spec_basicOpen aZ, ?_⟩
    exact isFiniteFreeRingHom_of_equiv (RingEquiv.refl _) eB
      (fun s => by change (srcMor.app U).hom s = eB (eB.symm ((srcMor.app U).hom s))
                   exact (eB.apply_symm_apply _).symm)
      (@isFiniteFree_away_z _ _ _ _ algA algB hlocA hlocB ψ hψ)

private lemma isFiniteLocallyFree_tgt : IsFiniteLocallyFree tgtMor := by
  refine ⟨isAffineHom_of_isAffine tgtMor, fun x => ?_⟩
  obtain ⟨U, hxU, hUaff, hfree⟩ := isFiniteLocallyFree_src.2 x
  refine ⟨U, hxU, hUaff, ?_⟩
  let invIso : RMor ≅ RMor := ⟨invRoot, invRoot, invRoot_inv, invRoot_inv⟩
  have : IsIso invRoot := invIso.isIso_hom
  have happ : IsIso (invRoot.app (srcMor ⁻¹ᵁ U)) := inferInstance
  let e₁ : Γ(RMor, srcMor ⁻¹ᵁ U) ≃+* Γ(RMor, invRoot ⁻¹ᵁ (srcMor ⁻¹ᵁ U)) :=
    (asIso (invRoot.app (srcMor ⁻¹ᵁ U))).commRingCatIsoToRingEquiv
  have hopen : invRoot ⁻¹ᵁ (srcMor ⁻¹ᵁ U) = tgtMor ⁻¹ᵁ U := by
    rw [← invRoot_src]; rfl
  let e₂ : Γ(RMor, invRoot ⁻¹ᵁ (srcMor ⁻¹ᵁ U)) ≃+* Γ(RMor, tgtMor ⁻¹ᵁ U) :=
    (RMor.presheaf.mapIso (eqToIso (congrArg Opposite.op hopen))).commRingCatIsoToRingEquiv
  refine isFiniteFreeRingHom_of_equiv (RingEquiv.refl _) (e₁.trans e₂) (fun s => ?_) hfree
  rw [Scheme.Hom.congr_app invRoot_src.symm U]; rfl

/-! ### Section 5. Cartier's theorem for finite-dimensional commutative `KC`-Hopf algebras -/

/-- A functor-of-points group structure on `KC`-algebra homomorphisms out of `E`. -/
private structure HopfGroupOn (E : Type u) [CommRing E] [Algebra KC.{u} E] where
  eps : E →ₐ[KC] KC
  mul : ∀ {R : Type u} [CommRing R] [Algebra KC R], (E →ₐ[KC] R) → (E →ₐ[KC] R) → (E →ₐ[KC] R)
  inv : ∀ {R : Type u} [CommRing R] [Algebra KC R], (E →ₐ[KC] R) → (E →ₐ[KC] R)
  mul_nat : ∀ {R S : Type u} [CommRing R] [Algebra KC R] [CommRing S] [Algebra KC S]
    (φ : R →ₐ[KC] S) (f g : E →ₐ[KC] R), φ.comp (mul f g) = mul (φ.comp f) (φ.comp g)
  one_mul : ∀ {R : Type u} [CommRing R] [Algebra KC R] (f : E →ₐ[KC] R),
    mul ((Algebra.ofId KC R).comp eps) f = f
  mul_one : ∀ {R : Type u} [CommRing R] [Algebra KC R] (f : E →ₐ[KC] R),
    mul f ((Algebra.ofId KC R).comp eps) = f
  mul_inv : ∀ {R : Type u} [CommRing R] [Algebra KC R] (f : E →ₐ[KC] R),
    mul f (inv f) = (Algebra.ofId KC R).comp eps
  mul_assoc : ∀ {R : Type u} [CommRing R] [Algebra KC R] (f g h : E →ₐ[KC] R),
    mul (mul f g) h = mul f (mul g h)

private lemma exists_idem_nilpotent_ker {E : Type u} [CommRing E]
    [Algebra KC E] [FiniteDimensional KC E] (η : E →ₐ[KC] KC) {z : E} (hz : η z = 0) :
    ∃ f : E, f * f = f ∧ η f = 1 ∧ ∃ r : ℕ, (z * f) ^ r = 0 := by
  let V : ℕ → Submodule KC E := fun k => LinearMap.range (LinearMap.mulLeft KC (z ^ k))
  have hanti : ∀ k : ℕ, V (k + 1) ≤ V k := by
    rintro k _ ⟨y, rfl⟩
    exact ⟨z * y, by change z ^ k * (z * y) = z ^ (k + 1) * y; rw [pow_succ]; ring⟩
  have hex : ∃ r : ℕ, 1 ≤ r ∧ Module.finrank KC (V (r + 1)) = Module.finrank KC (V r) := by
    by_contra hno
    have hlt : ∀ r : ℕ, 1 ≤ r → Module.finrank KC (V (r + 1)) < Module.finrank KC (V r) :=
      fun r hr => lt_of_le_of_ne (Submodule.finrank_mono (hanti r)) fun heq => hno ⟨r, hr, heq⟩
    have hdec : ∀ m : ℕ, Module.finrank KC (V (m + 1)) + m ≤ Module.finrank KC (V 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => have := hlt (m + 1) (by omega); omega
    have := hdec (Module.finrank KC (V 1) + 1); omega
  obtain ⟨r, hr1, hfreq⟩ := hex
  have hVeq : V (r + 1) = V r := Submodule.eq_of_le_of_finrank_eq (hanti r) hfreq
  have hViter : ∀ j : ℕ, V r ≤ V (r + j) := by
    intro j; induction j with
    | zero => exact le_rfl
    | succ j ih =>
      intro x hx
      obtain ⟨w, rfl⟩ := ih hx
      obtain ⟨w', hw'⟩ : z ^ r * w ∈ V (r + 1) := hVeq.symm ▸ ⟨w, rfl⟩
      refine ⟨w', ?_⟩
      change z ^ (r + (j + 1)) * w' = z ^ (r + j) * w
      have hw'' : z ^ (r + 1) * w' = z ^ r * w := hw'
      calc z ^ (r + (j + 1)) * w' = z ^ j * (z ^ (r + 1) * w') := by
            rw [show r + (j + 1) = j + (r + 1) by omega, pow_add, mul_assoc]
        _ = z ^ j * (z ^ r * w) := by rw [hw'']
        _ = z ^ (r + j) * w := by rw [show r + j = j + r by omega, pow_add, mul_assoc]
  obtain ⟨u, hu⟩ : z ^ r ∈ V (r + r) := hViter r ⟨1, mul_one (z ^ r)⟩
  have hu' : z ^ (r + r) * u = z ^ r := hu
  let q : E := z ^ r * u
  have hzrq : z ^ r * q = z ^ r := by dsimp only [q]; rw [← mul_assoc, ← pow_add]; exact hu'
  have hqq : q * q = q := by calc q * q = (z ^ r * q) * u := by dsimp only [q]; ring
    _ = q := by rw [hzrq]
  let f : E := 1 - q
  have hff : f * f = f := by
    dsimp only [f]; linear_combination hqq
  have hηf : η f = 1 := by
    dsimp only [f, q]
    rw [map_sub, map_one, map_mul, map_pow, hz, zero_pow (by omega), zero_mul, sub_zero]
  have hfpow : ∀ m : ℕ, 1 ≤ m → f ^ m = f := by
    intro m hm; induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · exact pow_one f
      · rw [pow_succ, ih (by omega), hff]
  refine ⟨f, hff, hηf, r, ?_⟩
  rw [mul_pow, hfpow r hr1]; dsimp only [f]; rw [mul_sub, mul_one, hzrq, sub_self]

private lemma exists_char_idempotent {E : Type u} [CommRing E]
    [Algebra KC E] [FiniteDimensional KC E] (η : E →ₐ[KC] KC) :
    ∃ e : E, e * e = e ∧ η e = 1 ∧
      ∀ x : E, IsNilpotent ((x - algebraMap KC E (η x)) * e) := by
  let b := Module.finBasis KC E
  have hex : ∀ i, ∃ f : E, f * f = f ∧ η f = 1 ∧
      IsNilpotent ((b i - algebraMap KC E (η (b i))) * f) := fun i => by
    obtain ⟨f, hff, hηf, r, hr⟩ := exists_idem_nilpotent_ker η
      (z := b i - algebraMap KC E (η (b i)))
      (by rw [map_sub, η.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self])
    exact ⟨f, hff, hηf, r, hr⟩
  choose f hff hηf hnil using hex
  let e : E := Finset.univ.prod f
  have he_idem : e * e = e := by
    dsimp only [e]; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hff i
  have he_η : η e = 1 := by
    dsimp only [e]; rw [map_prod]; exact Finset.prod_eq_one fun i _ => hηf i
  have hnil_i : ∀ i, IsNilpotent ((b i - algebraMap KC E (η (b i))) * e) := fun i => by
    rcases hnil i with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hfac : e = f i * (Finset.univ.erase i).prod f :=
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
    rw [hfac, ← mul_assoc, mul_pow, hr, zero_mul]
  refine ⟨e, he_idem, he_η, fun x => ?_⟩
  have hx := (b.sum_repr x).symm
  have hdiff : (x - algebraMap KC E (η x)) * e =
      Finset.univ.sum fun i => (b.repr x i) • ((b i - algebraMap KC E (η (b i))) * e) := by
    conv_lhs => rw [hx]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def, map_mul]
    ring
  rw [hdiff]
  refine Finset.induction_on Finset.univ (by simp) fun i s his ih => ?_
  rw [Finset.sum_insert his]
  rcases hnil_i i with ⟨r, hr⟩
  have hni : IsNilpotent ((b.repr x i) • ((b i - algebraMap KC E (η (b i))) * e)) :=
    ⟨r, by rw [Algebra.smul_def, mul_pow, hr, mul_zero]⟩
  exact (Commute.all _ _).isNilpotent_add hni ih

private lemma hopf_dual_eq_of_eps {E : Type u} [CommRing E] [Algebra KC.{u} E]
    [FiniteDimensional KC E] (H : HopfGroupOn E)
    (v : E →ₐ[KC] DualR KC) (hv : DualR.epsAlg.comp v = H.eps) :
    v = DualR.inlAlg.comp H.eps := by
  let δ : E → KC := fun x => (v x).snd
  have hv_fst : ∀ x : E, (v x).fst = H.eps x := fun x => AlgHom.congr_fun hv x
  have hδ_add : ∀ x y : E, δ (x + y) = δ x + δ y := fun x y => congrArg DualR.snd (v.map_add x y)
  have hδ_mul : ∀ x y : E, δ (x * y) = H.eps x * δ y + δ x * H.eps y := fun x y => by
    have := congrArg DualR.snd (v.map_mul x y)
    change δ (x * y) = (v x).fst * δ y + δ x * (v y).fst at this
    rwa [hv_fst, hv_fst] at this
  have hδ_C : ∀ c : KC, δ (algebraMap KC E c) = 0 := fun c => congrArg DualR.snd (v.commutes c)
  let inlE : E →ₐ[KC] DualR E := DualR.inlAlg (K := KC) (R := E)
  let liftV : E →ₐ[KC] DualR E := (DualR.mapAlg (Algebra.ofId KC E)).comp v
  let w : E →ₐ[KC] DualR E := H.mul inlE liftV
  have hw_fst_hom : (DualR.epsAlg (K := KC) (R := E)).comp w = AlgHom.id KC E := by
    dsimp only [w]
    rw [H.mul_nat]
    have h1 : (DualR.epsAlg (K := KC) (R := E)).comp inlE = AlgHom.id KC E := by ext; rfl
    have h2 : (DualR.epsAlg (K := KC) (R := E)).comp liftV =
        (Algebra.ofId KC E).comp H.eps := by
      ext x; exact congrArg (algebraMap KC E) (hv_fst x)
    rw [h1, h2, H.mul_one]
  let D : E → E := fun x => (w x).snd
  have hw_fst : ∀ x : E, (w x).fst = x := fun x => AlgHom.congr_fun hw_fst_hom x
  have hD_mul : ∀ x y : E, D (x * y) = x * D y + D x * y := fun x y => by
    have := congrArg DualR.snd (w.map_mul x y)
    change D (x * y) = (w x).fst * D y + D x * (w y).fst at this
    rwa [hw_fst, hw_fst] at this
  have hD_eps : ∀ x : E, H.eps (D x) = δ x := fun x => by
    have hnat := H.mul_nat (DualR.mapAlg H.eps) inlE liftV
    have h1 : (DualR.mapAlg H.eps).comp inlE = (Algebra.ofId KC (DualR KC)).comp H.eps :=
      AlgHom.ext fun _ => DualR.ext rfl H.eps.map_zero
    have h2 : (DualR.mapAlg H.eps).comp liftV = v := by
      ext y; exact DualR.ext (by change H.eps (algebraMap KC E (v y).fst) = (v y).fst; simp)
        (by change H.eps (algebraMap KC E (v y).snd) = (v y).snd; simp)
    rw [h1, h2, H.one_mul] at hnat
    exact congrArg DualR.snd (AlgHom.congr_fun hnat x)
  obtain ⟨e₁, he₁_idem, he₁_eps, he₁_nil⟩ := exists_char_idempotent H.eps
  have hDe₁ : D e₁ = 0 := by
    have h2 : D e₁ = 2 * e₁ * D e₁ := by
      have := hD_mul e₁ e₁; rw [he₁_idem] at this; linear_combination this
    have heD : e₁ * D e₁ = 0 := by
      have : e₁ * D e₁ = 2 * (e₁ * e₁) * D e₁ := by
        calc e₁ * D e₁ = e₁ * (2 * e₁ * D e₁) := by rw [← h2]
          _ = 2 * (e₁ * e₁) * D e₁ := by ring
      rw [he₁_idem] at this; linear_combination -this
    rw [h2]; linear_combination 2 * heD
  have hδe₁ : δ e₁ = 0 := by rw [← hD_eps, hDe₁, map_zero]
  by_contra hne
  have hex : ∃ x₀ : E, δ x₀ ≠ 0 := by
    by_contra hall
    apply hne; ext x
    refine DualR.ext (hv_fst x) ?_
    change δ x = 0; by_contra hx; exact hall ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ := hex
  let x : E := algebraMap KC E (δ x₀)⁻¹ * (x₀ - algebraMap KC E (H.eps x₀)) * e₁
  have hεx : H.eps x = 0 := by
    dsimp only [x]
    rw [map_mul, map_mul, map_sub, H.eps.commutes (H.eps x₀), Algebra.algebraMap_self,
      RingHom.id_apply, sub_self, mul_zero, zero_mul]
  have hδx : δ x = 1 := by
    dsimp only [x]
    rw [hδ_mul, hδe₁, mul_zero, zero_add, he₁_eps, mul_one, hδ_mul, hδ_C, zero_mul, add_zero,
      H.eps.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have hsub : δ (x₀ - algebraMap KC E (H.eps x₀)) = δ x₀ := by
      have := hδ_add (x₀ - algebraMap KC E (H.eps x₀)) (algebraMap KC E (H.eps x₀))
      rw [sub_add_cancel, hδ_C, add_zero] at this; exact this.symm
    rw [hsub, inv_mul_cancel₀ hx₀]
  have hxe : x * e₁ = x := by
    dsimp only [x]; rw [mul_assoc, he₁_idem]
  have hnil_x : ∃ m : ℕ, x ^ m = 0 := by
    have hn := he₁_nil x
    rwa [hεx, map_zero, sub_zero, hxe] at hn
  classical
  let m : ℕ := Nat.find hnil_x
  have hxm : x ^ m = 0 := Nat.find_spec hnil_x
  have hm0 : m ≠ 0 := fun h0 => by
    rw [h0, pow_zero] at hxm
    exact one_ne_zero (by rw [← map_one H.eps, hxm, map_zero])
  have hm1 : m ≠ 1 := fun h1 => by
    rw [h1, pow_one] at hxm
    have : δ 0 = 0 := congrArg DualR.snd v.map_zero
    exact one_ne_zero (hδx.symm.trans (hxm ▸ this))
  have hm2 : 2 ≤ m := by omega
  have hxprev : x ^ (m - 1) ≠ 0 := Nat.find_min hnil_x (by omega)
  have hDpow : ∀ k : ℕ, 1 ≤ k → D (x ^ k) = (k : E) * x ^ (k - 1) * D x := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · rw [pow_succ, hD_mul, ih (by omega)]
        push_cast
        have hpk : x ^ k * x = x ^ (k + 1) := by rw [← pow_succ]
        calc x ^ (k + 1) * D x + ((k : E) + 1) * x ^ k * D x * x
            = x ^ (k + 1) * D x + ((k : E) + 1) * (x ^ k * x) * D x := by ring
          _ = ((k : E) + 1 + 1) * x ^ (k + 1) * D x := by rw [hpk]; ring
  have hDxm : (m : E) * x ^ (m - 1) * D x = 0 := by
    have h0 : D 0 = 0 := congrArg DualR.snd w.map_zero
    rw [← hDpow m (by omega), hxm, h0]
  have hm_unit : (m : KC) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hxDx : x ^ (m - 1) * D x = 0 := by
    have hcast : (m : E) = algebraMap KC E (m : KC) := (map_natCast (algebraMap KC E) m).symm
    rw [hcast] at hDxm
    calc x ^ (m - 1) * D x
        = algebraMap KC E (m : KC)⁻¹ * (algebraMap KC E (m : KC) * x ^ (m - 1) * D x) := by
          rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hm_unit, map_one, one_mul]
      _ = 0 := by rw [hDxm, mul_zero]
  have hxpe : x ^ (m - 1) * e₁ = x ^ (m - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, m - 1 = k + 1 := ⟨m - 2, by omega⟩
    rw [hk, pow_succ, mul_assoc, hxe]
  let y : E := D x - 1
  have hεy : H.eps y = 0 := by
    dsimp only [y]; rw [map_sub, map_one, hD_eps, hδx, sub_self]
  obtain ⟨r, hr⟩ : IsNilpotent (y * e₁) := by
    have hn := he₁_nil y; rwa [hεy, map_zero, sub_zero] at hn
  have hxy : x ^ (m - 1) * (y * e₁) = -x ^ (m - 1) := by
    calc x ^ (m - 1) * (y * e₁) = (x ^ (m - 1) * e₁) * (D x - 1) := by dsimp only [y]; ring
      _ = x ^ (m - 1) * D x - x ^ (m - 1) := by rw [hxpe]; ring
      _ = -x ^ (m - 1) := by rw [hxDx, zero_sub]
  have hiter : ∀ k : ℕ, x ^ (m - 1) * (y * e₁) ^ k = (-1 : E) ^ k * x ^ (m - 1) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hxy, pow_succ]; ring
  have hzero : (-1 : E) ^ r * x ^ (m - 1) = 0 := by rw [← hiter r, hr, mul_zero]
  apply hxprev
  calc x ^ (m - 1) = (-1 : E) ^ r * ((-1 : E) ^ r * x ^ (m - 1)) := by
        rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = 0 := by rw [hzero, mul_zero]

private lemma hopf_dual_eq {E : Type u} [CommRing E] [Algebra KC.{u} E]
    [FiniteDimensional KC E] (H : HopfGroupOn E)
    (η : E →ₐ[KC] KC) (v : E →ₐ[KC] DualR KC) (hv : DualR.epsAlg.comp v = η) :
    v = DualR.inlAlg.comp η := by
  let u : E →ₐ[KC] DualR KC := DualR.inlAlg.comp η
  let v' : E →ₐ[KC] DualR KC := H.mul v (H.inv u)
  have hinv_eps : DualR.epsAlg.comp (H.inv u) = H.inv η := by
    have h1 := H.mul_nat (DualR.epsAlg (K := KC) (R := KC)) u (H.inv u)
    rw [H.mul_inv] at h1
    have hu : DualR.epsAlg.comp u = η := rfl
    have he : DualR.epsAlg.comp ((Algebra.ofId KC (DualR KC)).comp H.eps) = H.eps := rfl
    rw [hu, he] at h1
    have hlinv : ∀ {R : Type u} [CommRing R] [Algebra KC.{u} R] (g : E →ₐ[KC] R),
        H.mul (H.inv g) g = (Algebra.ofId KC R).comp H.eps := fun g => by
      have hstep : H.mul (H.inv g) (H.mul g (H.inv g)) = H.inv g := by
        rw [H.mul_inv g, H.mul_one (H.inv g)]
      calc H.mul (H.inv g) g
          = H.mul (H.mul (H.inv g) g) ((Algebra.ofId KC _).comp H.eps) := (H.mul_one _).symm
        _ = H.mul (H.mul (H.inv g) g) (H.mul (H.inv g) (H.inv (H.inv g))) := by
            rw [H.mul_inv (H.inv g)]
        _ = H.mul (H.mul (H.mul (H.inv g) g) (H.inv g)) (H.inv (H.inv g)) :=
            (H.mul_assoc _ _ _).symm
        _ = H.mul (H.inv g) (H.inv (H.inv g)) := by rw [H.mul_assoc (H.inv g) g, hstep]
        _ = (Algebra.ofId KC _).comp H.eps := H.mul_inv (H.inv g)
    calc DualR.epsAlg.comp (H.inv u)
        = H.mul ((Algebra.ofId KC KC).comp H.eps) (DualR.epsAlg.comp (H.inv u)) :=
            (H.one_mul _).symm
      _ = H.mul (H.mul (H.inv η) η) (DualR.epsAlg.comp (H.inv u)) := by rw [hlinv η]
      _ = H.inv η := by rw [H.mul_assoc, ← h1]; exact H.mul_one (H.inv η)
  have hv' : DualR.epsAlg.comp v' = H.eps := by
    dsimp only [v']; rw [H.mul_nat, hv, hinv_eps]
    exact (H.mul_inv η).trans (AlgHom.ext fun _ => rfl)
  have hveq : v' = (Algebra.ofId KC (DualR KC)).comp H.eps :=
    (hopf_dual_eq_of_eps H v' hv').trans (AlgHom.ext fun _ => rfl)
  have hlinv_u : H.mul (H.inv u) u = (Algebra.ofId KC (DualR KC)).comp H.eps := by
    have hstep : H.mul (H.inv u) (H.mul u (H.inv u)) = H.inv u := by
      rw [H.mul_inv u, H.mul_one (H.inv u)]
    calc H.mul (H.inv u) u
        = H.mul (H.mul (H.inv u) u) ((Algebra.ofId KC _).comp H.eps) := (H.mul_one _).symm
      _ = H.mul (H.mul (H.inv u) u) (H.mul (H.inv u) (H.inv (H.inv u))) := by
            rw [H.mul_inv (H.inv u)]
      _ = H.mul (H.mul (H.mul (H.inv u) u) (H.inv u)) (H.inv (H.inv u)) :=
            (H.mul_assoc _ _ _).symm
      _ = (Algebra.ofId KC _).comp H.eps := by
            rw [H.mul_assoc (H.inv u) u, hstep, H.mul_inv (H.inv u)]
  calc v = H.mul v (H.mul (H.inv u) u) := by rw [hlinv_u, H.mul_one]
    _ = H.mul v' u := (H.mul_assoc v (H.inv u) u).symm
    _ = u := by rw [hveq, H.one_mul]

private lemma exists_nonzero_dual {V : Type u} [AddCommGroup V] [Module KC.{u} V]
    {v : V} (hv : v ≠ 0) : ∃ lam : V →ₗ[KC] KC, lam v ≠ 0 := by
  let b := Module.Basis.ofVectorSpace KC V
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra hall
    apply hv
    apply b.repr.injective
    ext i
    have h0 : b.repr v i = 0 := by by_contra h; exact hall ⟨i, h⟩
    simp only [h0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact ⟨(Finsupp.lapply (R := KC) i).comp b.repr.toLinearMap, hi⟩

private lemma hopf_char_idempotent_eq {E : Type u} [CommRing E] [Algebra KC.{u} E]
    [FiniteDimensional KC E] (H : HopfGroupOn E) (η : E →ₐ[KC] KC) :
    ∃ e : E, e * e = e ∧ η e = 1 ∧ ∀ x : E, x * e = algebraMap KC E (η x) * e := by
  obtain ⟨e, he_idem, he_η, he_nil⟩ := exists_char_idempotent η
  refine ⟨e, he_idem, he_η, ?_⟩
  let I : Ideal E := RingHom.ker η.toRingHom
  let J : Ideal E :=
    { carrier := {z : E | ∃ x ∈ I, z = x * e}
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, I.add_mem hx hy, (add_mul x y e).symm⟩
      zero_mem' := ⟨0, I.zero_mem, (zero_mul e).symm⟩
      smul_mem' := by
        rintro r _ ⟨x, hx, rfl⟩
        exact ⟨r * x, I.mul_mem_left r hx, (mul_assoc r x e).symm⟩ }
  have hJ_le_sq : J ≤ J ^ 2 := by
    intro z hz
    by_contra hnot
    let Jsq : Submodule KC E := (J ^ 2).restrictScalars KC
    have hz' : Submodule.Quotient.mk (p := Jsq) z ≠ 0 :=
      fun h0 => hnot ((Submodule.Quotient.mk_eq_zero Jsq).mp h0)
    obtain ⟨lam, hlam⟩ := exists_nonzero_dual hz'
    let δ : E → KC := fun x =>
      lam (Submodule.Quotient.mk ((x - algebraMap KC E (η x)) * e))
    have hδ_mul : ∀ x y : E, δ (x * y) = η x * δ y + δ x * η y := fun x y => by
      let x' := x - algebraMap KC E (η x)
      let y' := y - algebraMap KC E (η y)
      have hx' : x' * e ∈ J := ⟨x', by change η x' = 0; simp [x'], rfl⟩
      have hy' : y' * e ∈ J := ⟨y', by change η y' = 0; simp [y'], rfl⟩
      have hprod : x' * y' * e ∈ Jsq := by
        have heq : x' * y' * e = (x' * e) * (y' * e) := by
          calc x' * y' * e = x' * y' * (e * e) := by rw [he_idem]
            _ = (x' * e) * (y' * e) := by ring
        change x' * y' * e ∈ J ^ 2
        rw [heq, sq]; exact Ideal.mul_mem_mul hx' hy'
      have hdec : (x * y - algebraMap KC E (η (x * y))) * e =
          η x • (y' * e) + η y • (x' * e) + x' * y' * e := by
        dsimp only [x', y']; simp only [Algebra.smul_def, map_mul]; ring
      dsimp only [δ]
      rw [hdec, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add,
        (Submodule.Quotient.mk_eq_zero Jsq).mpr hprod, add_zero,
        Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    let v : E →ₐ[KC] DualR KC :=
      { toFun := fun x => ⟨η x, δ x⟩
        map_one' := DualR.ext η.map_one (by
          change δ 1 = 0; dsimp only [δ]
          rw [map_one, map_one, sub_self, zero_mul, Submodule.Quotient.mk_zero, map_zero])
        map_zero' := DualR.ext η.map_zero (by
          change δ 0 = 0; dsimp only [δ]
          rw [map_zero, map_zero, sub_self, zero_mul, Submodule.Quotient.mk_zero, map_zero])
        map_add' := fun x y => DualR.ext (η.map_add x y) (by
          dsimp only [δ]
          have h1 : (x + y - algebraMap KC E (η (x + y))) * e =
              (x - algebraMap KC E (η x)) * e + (y - algebraMap KC E (η y)) * e := by
            simp only [map_add]; ring
          change δ (x + y) = δ x + δ y; dsimp only [δ]
          rw [h1, Submodule.Quotient.mk_add, map_add])
        map_mul' := fun x y => DualR.ext (η.map_mul x y) (hδ_mul x y)
        commutes' := fun c => DualR.ext (η.commutes c) (by
          change δ (algebraMap KC E c) = 0; dsimp only [δ]
          rw [η.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self, zero_mul,
            Submodule.Quotient.mk_zero, map_zero]) }
    have hv := hopf_dual_eq H η v rfl
    rcases hz with ⟨x, hx, rfl⟩
    have hηx : η x = 0 := hx
    have hδz : δ (x * e) = 0 := congrArg DualR.snd (AlgHom.congr_fun hv (x * e))
    dsimp only [δ] at hδz
    rw [map_mul, hηx, zero_mul, map_zero, sub_zero, mul_assoc, he_idem] at hδz
    exact hlam hδz
  have hJ_nil : ∃ M : ℕ, J ^ M = ⊥ := by
    have : IsNoetherian KC E := inferInstance
    obtain ⟨s, hs⟩ : (J.restrictScalars KC).FG := IsNoetherian.noetherian _
    have hsJ : Ideal.span (s : Set E) = J := le_antisymm
      (Ideal.span_le.mpr fun z hzs => by
        have : z ∈ J.restrictScalars KC := hs ▸ Submodule.subset_span hzs
        exact this)
      (fun z hz => by
        have : z ∈ Submodule.span KC (s : Set E) := hs.symm ▸ hz
        exact Submodule.span_induction (fun x hx => Ideal.subset_span hx)
          (Ideal.zero_mem _) (fun _ _ _ _ => Ideal.add_mem _)
          (fun c x _ hx => Algebra.smul_def c x ▸ Ideal.mul_mem_left _ _ hx) this)
    have hspan_nil : ∀ t : Finset E,
        (∀ z ∈ t, z ∈ J) → ∃ M : ℕ, 1 ≤ M ∧ (Ideal.span (t : Set E)) ^ M = ⊥ := by
      classical
      intro t; refine Finset.induction_on t ?_ ?_
      · intro _; exact ⟨1, le_rfl, by simp⟩
      · intro z t _ ih ht
        obtain ⟨M₁, hM₁, h₁⟩ := ih (fun y hy => ht y (Finset.mem_insert_of_mem hy))
        rcases ht z (Finset.mem_insert_self z t) with ⟨x, hx, rfl⟩
        have hηx : η x = 0 := hx
        obtain ⟨r, hr⟩ : IsNilpotent (x * e) := by
          have hn := he_nil x; rwa [hηx, map_zero, sub_zero] at hn
        refine ⟨r + M₁, by omega, le_bot_iff.mp ?_⟩
        rw [Finset.coe_insert, Ideal.span_insert, ← Ideal.add_eq_sup, add_pow]
        refine le_of_eq (Finset.sum_eq_zero fun k _ => le_bot_iff.mp ?_)
        by_cases hkr : r ≤ k
        · have hzk : (Ideal.span ({x * e} : Set E)) ^ k = ⊥ := by
            rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkr
            rw [pow_add, hr, zero_mul]
          rw [hzk]; exact Ideal.mul_le_left.trans (Ideal.mul_le_left)
        · have hMk : M₁ ≤ r + M₁ - k := by omega
          have htk : (Ideal.span (t : Set E)) ^ (r + M₁ - k) = ⊥ := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hMk
            rw [hd, pow_add, h₁, Ideal.bot_mul]
          rw [htk]; exact Ideal.mul_le_left.trans (Ideal.mul_le_right)
    obtain ⟨M, _, hM⟩ := hspan_nil s fun z hzs => hsJ ▸ Ideal.subset_span hzs
    exact ⟨M, hsJ ▸ hM⟩
  have hJ_pow : ∀ k : ℕ, 1 ≤ k → J ≤ J ^ k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · calc J ≤ J ^ 2 := hJ_le_sq
          _ = J * J := sq J
          _ ≤ J ^ (k + 1) * J := Ideal.mul_mono_left (ih (by omega))
          _ = J ^ (k + 2) := (pow_succ J (k + 1)).symm
  obtain ⟨M, hM⟩ := hJ_nil
  have hJ_bot : J = ⊥ := le_bot_iff.mp (calc
    J ≤ J ^ (M + 1) := hJ_pow (M + 1) (by omega)
    _ = J ^ M * J := pow_succ J M
    _ = ⊥ := by rw [hM, Ideal.bot_mul])
  intro x
  have hmem : (x - algebraMap KC E (η x)) * e ∈ J :=
    ⟨x - algebraMap KC E (η x), by change η _ = 0; simp, rfl⟩
  rw [hJ_bot, Ideal.mem_bot] at hmem
  rwa [sub_mul, sub_eq_zero] at hmem

private lemma hopf_algHom_card {E : Type u} [CommRing E] [Algebra KC.{u} E]
    [FiniteDimensional KC E] (H : HopfGroupOn E) :
    Finite (E →ₐ[KC] KC) ∧ Nat.card (E →ₐ[KC] KC) = Module.finrank KC E ∧
      1 ≤ Module.finrank KC E := by
  classical
  choose e he_idem he_self he_mul using hopf_char_idempotent_eq H
  have he_eval : ∀ η₁ η₂ : E →ₐ[KC] KC, η₁ (e η₂) = if η₁ = η₂ then 1 else 0 := by
    intro η₁ η₂
    split_ifs with heq
    · subst heq; exact he_self η₁
    · have hex : ∃ x : E, η₁ x ≠ η₂ x := by
        by_contra hall; apply heq; apply AlgHom.ext; intro x; by_contra h; exact hall ⟨x, h⟩
      obtain ⟨x, hx⟩ := hex
      have h := congrArg η₁ (he_mul η₂ x)
      rw [map_mul, map_mul, η₁.commutes] at h
      have h0 : (η₁ x - η₂ x) * η₁ (e η₂) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hx)
  have he_orth : ∀ η₁ η₂ : E →ₐ[KC] KC, η₁ ≠ η₂ → e η₁ * e η₂ = 0 := fun η₁ η₂ hne => by
    have := he_mul η₂ (e η₁)
    rwa [he_eval η₂ η₁, if_neg hne.symm, map_zero, zero_mul] at this
  have hlin_fin : ∀ s : Finset (E →ₐ[KC] KC), s.card ≤ Module.finrank KC E := fun s => by
    have hli : LinearIndependent KC (fun η : s => e η.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc ⟨η, hη⟩
      have h := congrArg η hc
      rw [map_zero, map_sum] at h
      have hsum : (Finset.univ.sum fun i : s => η (c i • e i.1)) = c ⟨η, hη⟩ := by
        simp only [map_smul, smul_eq_mul, he_eval η]
        rw [Finset.sum_eq_single ⟨η, hη⟩]
        · simp
        · intro b _ hb
          have hne : η ≠ b.1 := fun heq => hb (Subtype.ext heq.symm)
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      exact hsum.symm.trans h
    simpa only [Fintype.card_coe] using hli.fintype_card_le_finrank
  have hfin : Finite (E →ₐ[KC] KC) := by
    by_contra hinf
    have : Infinite (E →ₐ[KC] KC) := not_finite_iff_infinite.mp hinf
    obtain ⟨s, _, hsc⟩ := Infinite.exists_superset_card_eq (∅ : Finset (E →ₐ[KC] KC))
      (Module.finrank KC E + 1) (by simp)
    have := hlin_fin s; omega
  let ft : Fintype (E →ₐ[KC] KC) := Fintype.ofFinite _
  let eSum : E := Finset.univ.sum e
  have heSum_idem : eSum * eSum = eSum := by
    dsimp only [eSum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single η]
    · exact he_idem η
    · intro η' _ hne; exact he_orth η η' hne.symm
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have heSum_one : eSum = 1 := by
    by_contra hne
    have hnot_top : Ideal.span ({eSum} : Set E) ≠ ⊤ := fun htop => by
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
      rcases htop with ⟨r, hr⟩
      apply hne
      have h1 : (1 - eSum) * (eSum * r) = 0 := by linear_combination -r * heSum_idem
      rw [← hr, mul_one] at h1; exact (sub_eq_zero.mp h1).symm
    obtain ⟨M, hMmax, heM⟩ := Ideal.exists_le_maximal _ hnot_top
    let F : Type u := E ⧸ M
    have : M.IsMaximal := hMmax
    let fField : Field F := Ideal.Quotient.field M
    have : FiniteDimensional KC F := Module.Finite.of_surjective
      (Submodule.mkQ (M.restrictScalars KC)) (Submodule.mkQ_surjective _)
    have : Algebra.IsIntegral KC F := Algebra.IsIntegral.of_finite KC F
    have hbij : Function.Bijective (algebraMap KC F) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let φF : F ≃ₐ[KC] KC := (AlgEquiv.ofBijective (Algebra.ofId KC F) hbij).symm
    let η₀ : E →ₐ[KC] KC := φF.toAlgHom.comp (Ideal.Quotient.mkₐ KC M)
    have h0 : η₀ eSum = 0 := by
      have hmem : eSum ∈ M := heM (Ideal.subset_span (Set.mem_singleton _))
      change φF (Ideal.Quotient.mk M eSum) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    have h1 : η₀ eSum = 1 := by
      dsimp only [eSum]; rw [map_sum, Finset.sum_eq_single η₀]
      · exact he_self η₀
      · intro η' _ hne'; rw [he_eval η₀ η', if_neg hne'.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    exact one_ne_zero (h1.symm.trans h0)
  let Φ : ((E →ₐ[KC] KC) → KC) →ₗ[KC] E :=
    { toFun := fun c => Finset.univ.sum fun η => c η • e η
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply] }
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨fun c₁ c₂ hc => ?_, fun x => ⟨fun η => η x, ?_⟩⟩
    · ext η
      have h := congrArg η hc
      have hev : ∀ (c : (E →ₐ[KC] KC) → KC), η (Φ c) = c η := fun c => by
        change η (Finset.univ.sum fun i => c i • e i) = c η
        rw [map_sum, Finset.sum_eq_single η]
        · rw [map_smul, smul_eq_mul, he_self η, mul_one]
        · intro i _ hne; rw [map_smul, smul_eq_mul, he_eval η i, if_neg hne.symm, mul_zero]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hev c₁, hev c₂] at h; exact congrArg ULift.down h
    · dsimp only [Φ]
      calc (Finset.univ.sum fun η : E →ₐ[KC] KC => η x • e η)
          = Finset.univ.sum fun η : E →ₐ[KC] KC => x * e η :=
            Finset.sum_congr rfl fun η _ => by rw [Algebra.smul_def, ← he_mul η x]
        _ = x * eSum := (Finset.mul_sum _ _ _).symm
        _ = x := by rw [heSum_one, mul_one]
  have hcard : Nat.card (E →ₐ[KC] KC) = Module.finrank KC E := by
    rw [Nat.card_eq_fintype_card, ← (LinearEquiv.ofBijective Φ hΦ_bij).finrank_eq,
      Module.finrank_fintype_fun_eq_card]
  have hpos : 1 ≤ Module.finrank KC E := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨H.eps⟩
  exact ⟨hfin, hcard, hpos⟩

/-! ### Section 6. Base change of `H` over `KC` and principal bibundle consequences -/

private noncomputable abbrev CPts (Z : Scheme.{u}) : Type u := Spec (.of KC) ⟶ Z

private noncomputable def pt₀ : Spec (.of KC) := ⟨⊥, Ideal.isPrime_bot⟩

private lemma specKC_eq_pt₀ (q : Spec (.of KC)) : q = pt₀ := by
  apply PrimeSpectrum.ext
  exact (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top

private lemma fiber_groupScheme_card_and_tangent {S : Scheme.{u}} (H : GroupScheme S)
    (hH : IsFiniteLocallyFree H.π) {U_S : S.Opens} (hUS : IsAffineOpen U_S)
    {N : ℕ} (hfree : ∃ b : Fin N → Γ(H.carrier, H.π ⁻¹ᵁ U_S),
      Function.Bijective (fun c : Fin N → Γ(S, U_S) =>
        Finset.univ.sum fun i => (H.π.app U_S).hom (c i) * b i))
    (s : CPts S) (hs : s.base pt₀ ∈ U_S) :
    (Finite {g : CPts H.carrier // g ≫ H.π = s} ∧
      Nat.card {g : CPts H.carrier // g ≫ H.π = s} = N ∧ 1 ≤ N) ∧
    (∀ d : Spec (.of (DualR KC)) ⟶ H.carrier,
      d ≫ H.π = Spec.map (CommRingCat.ofHom DualR.inl) ≫ s →
      Spec.map (CommRingCat.ofHom DualR.eps) ≫ d = s ≫ H.one →
      d = Spec.map (CommRingCat.ofHom DualR.inl) ≫ s ≫ H.one) := by
  let R_S : Type u := Γ(S, U_S)
  let V_H : H.carrier.Opens := H.π ⁻¹ᵁ U_S
  have : IsAffineHom H.π := hH.1
  have hVH : IsAffineOpen V_H := hUS.preimage H.π
  let E_S : Type u := Γ(H.carrier, V_H)
  let φ_S : R_S →+* E_S := (H.π.app U_S).hom
  let uS : Spec (.of R_S) ⟶ S := hUS.isoSpec.inv ≫ U_S.ι
  let uH : Spec (.of E_S) ⟶ H.carrier := hVH.isoSpec.inv ≫ V_H.ι
  have huH_π : uH ≫ H.π = Spec.map (CommRingCat.ofHom φ_S) ≫ uS := by
    dsimp only [uH, uS, φ_S]
    rw [CommRingCat.ofHom_hom, H.π.app_eq_appLE]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec H.π hUS hVH le_rfl).symm
  obtain ⟨ρ, hρ, _⟩ := openImm_factor hUS s (fun q => specKC_eq_pt₀ q ▸ hs)
  let algRE : Algebra R_S E_S := φ_S.toAlgebra
  let algRK : Algebra R_S KC := ρ.toAlgebra
  let E : Type u := TensorProduct R_S KC E_S
  let iE : E_S →+* E := Algebra.TensorProduct.includeRight.toRingHom
  have hiE_comp : iE.comp φ_S = (algebraMap KC E).comp ρ := by
    ext r
    change (1 : KC) ⊗ₜ[R_S] (φ_S r) = (ρ r) ⊗ₜ[R_S] (1 : E_S)
    have h1 : φ_S r = r • (1 : E_S) := by change φ_S r = φ_S r * 1; rw [mul_one]
    have h2 : ρ r = r • (1 : KC) := by change ρ r = ρ r * 1; rw [mul_one]
    rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  -- Correspondence between (E →ₐ[KC] R) and {g : Spec R ⟶ H.carrier // g ≫ H.π = sR R}.
  let sR : ∀ (R : Type u) [CommRing R] [Algebra KC R], Spec (.of R) ⟶ S :=
    fun R _ _ => Spec.map (CommRingCat.ofHom (algebraMap KC R)) ≫ s
  have htoG : ∀ {R : Type u} [CommRing R] [Algebra KC R] (f : E →ₐ[KC] R),
      (Spec.map (CommRingCat.ofHom (f.toRingHom.comp iE)) ≫ uH) ≫ H.π = sR R := by
    intro R _ _ f
    rw [Category.assoc, huH_π, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      RingHom.comp_assoc, hiE_comp, ← RingHom.comp_assoc]
    have hcomm : f.toRingHom.comp (algebraMap KC E) = algebraMap KC R := f.comp_algebraMap
    rw [hcomm, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hρ]
  let toG : ∀ {R : Type u} [CommRing R] [Algebra KC R],
      (E →ₐ[KC] R) → {g : Spec (.of R) ⟶ H.carrier // g ≫ H.π = sR R} :=
    fun f => ⟨Spec.map (CommRingCat.ofHom (f.toRingHom.comp iE)) ≫ uH, htoG f⟩
  have hbijG : ∀ (R : Type u) [CommRing R] [Algebra KC R],
      Function.Bijective (toG (R := R)) := by
    intro R _ _
    have : IsOpenImmersion uH := IsOpenImmersion.comp hVH.isoSpec.inv V_H.ι
    have : IsOpenImmersion uS := IsOpenImmersion.comp hUS.isoSpec.inv U_S.ι
    refine ⟨fun f₁ f₂ h => ?_, fun ⟨g, hg⟩ => ?_⟩
    · have h1 := congrArg Subtype.val h
      dsimp only [toG] at h1
      rw [cancel_mono uH] at h1
      have h2 : f₁.toRingHom.comp iE = f₂.toRingHom.comp iE := by
        simpa only [specRingHom_specMap] using congrArg specRingHom h1
      ext z
      refine TensorProduct.induction_on z (by simp) (fun k x => ?_)
        (fun z₁ z₂ hz₁ hz₂ => by simp only [map_add, hz₁, hz₂])
      have hkx : k ⊗ₜ[R_S] x = algebraMap KC E k * iE x := by
        change k ⊗ₜ[R_S] x = (k ⊗ₜ[R_S] (1 : E_S)) * ((1 : KC) ⊗ₜ[R_S] x)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hx2 : f₁ (iE x) = f₂ (iE x) := RingHom.congr_fun h2 x
      rw [hkx, map_mul, map_mul, f₁.commutes, f₂.commutes, hx2]
    · have hgV : ∀ q : Spec (.of R), g.base q ∈ V_H := fun q => by
        change (g ≫ H.π).base q ∈ U_S
        rw [hg]
        let qK : Spec (.of KC) := (Spec.map (CommRingCat.ofHom (algebraMap KC R))).base q
        change s.base qK ∈ U_S
        rw [specKC_eq_pt₀ qK]; exact hs
      obtain ⟨ψ, hψ, _⟩ := openImm_factor hVH g hgV
      have hψ_comp : ψ.comp φ_S = (algebraMap KC R).comp ρ := by
        have hc : Spec.map (CommRingCat.ofHom (ψ.comp φ_S)) ≫ uS =
            Spec.map (CommRingCat.ofHom ((algebraMap KC R).comp ρ)) ≫ uS := by
          rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← huH_π, ← Category.assoc,
            hψ, hg, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hρ]
        rw [cancel_mono uS] at hc
        simpa only [specRingHom_specMap] using congrArg specRingHom hc
      let algRR : Algebra R_S R := ((algebraMap KC R).comp ρ).toAlgebra
      have : IsScalarTower R_S KC R := IsScalarTower.of_algebraMap_eq' rfl
      let ψAlg : E_S →ₐ[R_S] R := { ψ with commutes' := RingHom.congr_fun hψ_comp }
      let f : E →ₐ[KC] R := Algebra.TensorProduct.lift (Algebra.ofId KC R) ψAlg
        (fun _ _ => Commute.all _ _)
      refine ⟨f, Subtype.ext ?_⟩
      dsimp only [toG]
      have hfe : f.toRingHom.comp iE = ψ := by
        ext x
        have : f ((1 : KC) ⊗ₜ[R_S] x) = (Algebra.ofId KC R 1) * ψAlg x :=
          Algebra.TensorProduct.lift_tmul _ _ _ 1 x
        exact this.trans (by rw [map_one, one_mul]; rfl)
      rw [hfe]; exact hψ
  let eG : ∀ (R : Type u) [CommRing R] [Algebra KC R],
      (E →ₐ[KC] R) ≃ {g : Spec (.of R) ⟶ H.carrier // g ≫ H.π = sR R} :=
    fun R _ _ => Equiv.ofBijective (toG (R := R)) (hbijG R)
  have heG_nat : ∀ {R R' : Type u} [CommRing R] [Algebra KC R] [CommRing R'] [Algebra KC R']
      (α : R →ₐ[KC] R') (f : E →ₐ[KC] R),
      ((eG R') (α.comp f)).1 = Spec.map (CommRingCat.ofHom α.toRingHom) ≫ ((eG R) f).1 := by
    intro R R' _ _ _ _ α f
    change Spec.map (CommRingCat.ofHom ((α.toRingHom.comp f.toRingHom).comp iE)) ≫ uH =
      Spec.map (CommRingCat.ofHom α.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (f.toRingHom.comp iE)) ≫ uH
    rw [RingHom.comp_assoc, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have hsR_id : sR KC = s := by
    dsimp only [sR]
    have : algebraMap KC KC = RingHom.id KC := rfl
    rw [this, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  let hopf : HopfGroupOn E :=
    { eps := (eG KC).symm ⟨s ≫ H.one, by rw [Category.assoc, H.one_π, Category.comp_id, hsR_id]⟩
      mul := fun {R} _ _ f₁ f₂ => (eG R).symm
        ⟨pullback.lift ((eG R f₁).1) ((eG R f₂).1) ((eG R f₁).2.trans (eG R f₂).2.symm) ≫ H.mul,
          by rw [Category.assoc, H.mul_π, pullback.lift_fst_assoc, (eG R f₁).2]⟩
      inv := fun {R} _ _ f => (eG R).symm
        ⟨(eG R f).1 ≫ H.inv, by rw [Category.assoc, H.inv_π, (eG R f).2]⟩
      mul_nat := fun {R R'} _ _ _ _ α f₁ f₂ => by
        apply (eG R').injective; apply Subtype.ext
        rw [heG_nat, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc]
        congr 1; apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, heG_nat]
        · simp only [Category.assoc, pullback.lift_snd, heG_nat]
      one_mul := fun {R} _ _ f => by
        apply (eG R).injective; apply Subtype.ext
        rw [Equiv.apply_symm_apply]
        refine (H.one_mul _ ?_).trans (pullback.lift_snd _ _ _)
        rw [pullback.lift_fst, pullback.lift_snd_assoc, heG_nat, Equiv.apply_symm_apply]
        have hf2 : (eG R f).1 ≫ H.π = sR R := (eG R f).2
        rw [← Category.assoc ((eG R f).1), hf2]
        exact (Category.assoc _ s H.one).symm
      mul_one := fun {R} _ _ f => by
        apply (eG R).injective; apply Subtype.ext
        rw [Equiv.apply_symm_apply]
        refine (H.mul_one _ ?_).trans (pullback.lift_fst _ _ _)
        rw [pullback.lift_snd, pullback.lift_fst_assoc, heG_nat, Equiv.apply_symm_apply]
        have hf2 : (eG R f).1 ≫ H.π = sR R := (eG R f).2
        rw [← Category.assoc ((eG R f).1), hf2]
        exact (Category.assoc _ s H.one).symm
      mul_inv := fun {R} _ _ f => by
        apply (eG R).injective; apply Subtype.ext
        rw [Equiv.apply_symm_apply, heG_nat, Equiv.apply_symm_apply]
        let pInv : Spec (.of R) ⟶ pullback H.π H.π :=
          pullback.lift (eG R f).1 ((eG R f).1 ≫ H.inv)
            (by rw [Category.assoc, H.inv_π])
        refine (H.mul_inv pInv
          (by dsimp only [pInv]; rw [pullback.lift_snd, pullback.lift_fst_assoc])).trans ?_
        rw [pullback.lift_fst_assoc]
        have hf2 : (eG R f).1 ≫ H.π = sR R := (eG R f).2
        have heps : ((eG KC) ((eG KC).symm ⟨s ≫ H.one,
            by rw [Category.assoc, H.one_π, Category.comp_id, hsR_id]⟩)).1 = s ≫ H.one :=
          congrArg Subtype.val ((eG KC).apply_symm_apply _)
        rw [← Category.assoc ((eG R f).1), hf2, heps, Category.assoc]; rfl
      mul_assoc := fun {R} _ _ f₁ f₂ f₃ => by
        apply (eG R).injective; apply Subtype.ext
        have h12 := (eG R f₁).2.trans (eG R f₂).2.symm
        have h23 := (eG R f₂).2.trans (eG R f₃).2.symm
        let ab := pullback.lift (eG R f₁).1 (eG R f₂).1 h12
        let bc := pullback.lift (eG R f₂).1 (eG R f₃).1 h23
        have h_abc : (eG R f₁).1 ≫ H.π = (bc ≫ H.mul) ≫ H.π := by
          rw [Category.assoc, H.mul_π, pullback.lift_fst_assoc, h12]
        have h_abc' : (ab ≫ H.mul) ≫ H.π = (eG R f₃).1 ≫ H.π := by
          rw [Category.assoc, H.mul_π, pullback.lift_fst_assoc, h12, h23]
        simp only [Equiv.apply_symm_apply]
        exact H.mul_assoc ab bc
          (pullback.lift (eG R f₁).1 (bc ≫ H.mul) h_abc)
          (pullback.lift (ab ≫ H.mul) (eG R f₃).1 h_abc')
          (by rw [pullback.lift_snd, pullback.lift_fst])
          (by rw [pullback.lift_fst, pullback.lift_fst])
          (by rw [pullback.lift_snd])
          (by rw [pullback.lift_fst])
          (by rw [pullback.lift_snd, pullback.lift_snd]) }
  -- Compute finrank KC E = N from the finite free R_S-basis of E_S.
  rcases hfree with ⟨b, hbijB⟩
  let bLin : (Fin N → R_S) →ₗ[R_S] E_S :=
    { toFun := fun c => Finset.univ.sum fun i => c i • b i
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let bEquiv : (Fin N → R_S) ≃ₗ[R_S] E_S := LinearEquiv.ofBijective bLin hbijB
  let eLin : (Fin N → KC) →ₗ[KC] E :=
    { toFun := fun c => Finset.univ.sum fun i => c i ⊗ₜ[R_S] b i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => rfl }
  let eInv : E →ₗ[KC] (Fin N → KC) :=
    let eBil : KC →ₗ[R_S] (E_S →ₗ[R_S] (Fin N → KC)) :=
      { toFun := fun k =>
          { toFun := fun x i => k * ρ (bEquiv.symm x i)
            map_add' := fun x y => by ext i; simp only [map_add, Pi.add_apply, mul_add]
            map_smul' := fun r x => by
              ext i
              have hsm : bEquiv.symm (r • x) i = r * bEquiv.symm x i := by
                rw [map_smul]; rfl
              change (k * ρ (bEquiv.symm (r • x) i)).down =
                (ρ r * (k * ρ (bEquiv.symm x i))).down
              rw [hsm, map_mul]; exact congrArg ULift.down (by ring) }
        map_add' := fun k₁ k₂ => by
          ext x i
          exact congrArg ULift.down (add_mul k₁ k₂ (ρ (bEquiv.symm x i)))
        map_smul' := fun r k => by
          ext x i
          have hrk : ∀ c : KC, r • c = ρ r * c := fun _ => rfl
          change (r • k * ρ (bEquiv.symm x i)).down = (r • (k * ρ (bEquiv.symm x i))).down
          rw [hrk, hrk]; exact congrArg ULift.down (mul_assoc _ _ _) }
    { toFun := TensorProduct.lift eBil
      map_add' := map_add _
      map_smul' := fun k z => by
        refine TensorProduct.induction_on z (by simp) (fun k' x => ?_)
          (fun z₁ z₂ h₁ h₂ => by simp only [smul_add, map_add, h₁, h₂])
        ext i
        exact congrArg ULift.down (mul_assoc k k' (ρ (bEquiv.symm x i))) }
  have heL : ∀ c : Fin N → KC, eInv (eLin c) = c := fun c => by
    ext i
    simp only [eLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply]
    have hbi : ∀ j : Fin N, bEquiv.symm (b j) = Pi.single j (1 : R_S) := fun j =>
      bEquiv.injective (by
        rw [bEquiv.apply_symm_apply]; symm
        change (Finset.univ.sum fun l : Fin N =>
          (Pi.single j (1 : R_S) : Fin N → R_S) l • b l) = b j
        simp [Pi.single_apply])
    have hterm : ∀ j : Fin N, eInv (c j ⊗ₜ[R_S] b j) i = if j = i then c j else 0 := fun j => by
      change c j * ρ (bEquiv.symm (b j) i) = _
      rw [hbi j]; by_cases hji : j = i
      · subst hji; simp
      · rw [Pi.single_eq_of_ne (Ne.symm hji), map_zero, mul_zero, if_neg hji]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heR : ∀ z : E, eLin (eInv z) = z := fun z => by
    refine TensorProduct.induction_on z (by simp) (fun k x => ?_)
      (fun z₁ z₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
    have hx : x = Finset.univ.sum fun i => (bEquiv.symm x i) • b i :=
      (bEquiv.apply_symm_apply x).symm
    conv_rhs => rw [hx]
    rw [TensorProduct.tmul_sum]
    change (Finset.univ.sum fun i : Fin N => (k * ρ (bEquiv.symm x i)) ⊗ₜ[R_S] b i) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    change (k * ρ (bEquiv.symm x i)) ⊗ₜ[R_S] b i = k ⊗ₜ[R_S] ((bEquiv.symm x i) • b i)
    rw [← TensorProduct.smul_tmul]
    have hsm : (bEquiv.symm x i) • k = k * ρ (bEquiv.symm x i) := mul_comm _ _
    rw [hsm]
  let eFin : (Fin N → KC) ≃ₗ[KC] E :=
    { eLin with invFun := eInv, left_inv := heL, right_inv := heR }
  have : FiniteDimensional KC.{u} E := Module.Finite.equiv eFin
  have hfinrank : Module.finrank KC E = N := by
    rw [← eFin.finrank_eq, Module.finrank_fin_fun]
  obtain ⟨hfinE, hcardE, hposE⟩ := @hopf_algHom_card E _ _ this hopf
  have hcardN : Nat.card (E →ₐ[KC] KC) = N := hcardE.trans hfinrank
  have hposN : 1 ≤ N := hfinrank ▸ hposE
  refine ⟨?_, ?_⟩
  · let eKC : (E →ₐ[KC] KC) ≃ {g : CPts H.carrier // g ≫ H.π = s} :=
      (eG KC).trans (Equiv.subtypeEquivRight fun g => by rw [hsR_id])
    exact ⟨Finite.of_equiv _ eKC, (Nat.card_congr eKC.symm).trans hcardN, hposN⟩
  · intro d hd hd_eps
    let v : E →ₐ[KC] DualR KC := (eG (DualR KC)).symm ⟨d, hd⟩
    have hv : DualR.epsAlg.comp v = hopf.eps := by
      apply (eG KC).injective; apply Subtype.ext
      rw [heG_nat, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hd_eps
    have hveq : v = DualR.inlAlg.comp hopf.eps := @hopf_dual_eq_of_eps E _ _ this hopf v hv
    have hd_eq : ((eG (DualR KC)) v).1 = ((eG (DualR KC)) (DualR.inlAlg.comp hopf.eps)).1 :=
      congrArg (fun f => ((eG (DualR KC)) f).1) hveq
    rw [Equiv.apply_symm_apply, heG_nat, Equiv.apply_symm_apply] at hd_eq
    exact hd_eq

/-- Extract the right-torsor division morphism `ηH : pullback B.p₁ B.p₁ ⟶ H.carrier` and its key
properties from an action groupoid and a principal bibundle. -/
private lemma bibundle_right_division {S Y : Scheme.{u}} {πY : Y ⟶ S} {H : GroupScheme S}
    {a : GroupSchemeAction H πY} {G' : SchemeGroupoid.{u}}
    (hact : IsActionGroupoid H πY a G') (B : GroupoidBibundle rootGroupoid G') :
    ∃ (qS : B.carrier ⟶ S) (ηH : pullback B.p₁ B.p₁ ⟶ H.carrier)
      (hη : ηH ≫ H.π = pullback.fst B.p₁ B.p₁ ≫ qS),
      qS = B.p₂ ≫ eqToHom hact.choose ≫ πY ∧
      (∀ {T : Scheme.{u}} (p : T ⟶ B.carrier),
        pullback.lift p p rfl ≫ ηH = p ≫ qS ≫ H.one) ∧
      (∀ {T : Scheme.{u}} (p : T ⟶ B.carrier),
        Function.Bijective
          (fun p' : {p' : T ⟶ B.carrier // p' ≫ B.p₁ = p ≫ B.p₁} =>
            (⟨pullback.lift p p'.1 p'.2.symm ≫ ηH,
              by rw [Category.assoc, hη, pullback.lift_fst_assoc]⟩ :
              {g : T ⟶ H.carrier // g ≫ H.π = p ≫ qS}))) := by
  rcases hact with ⟨hObj, hMor, _, hTgt, hIdSnd, _, _⟩
  let qS : B.carrier ⟶ S := B.p₂ ≫ eqToHom hObj ≫ πY
  let rightMap : pullback B.p₂ G'.tgt ⟶ pullback B.p₁ B.p₁ :=
    pullback.lift (pullback.fst B.p₂ G'.tgt) B.actRight B.actRight_p₁.symm
  have : IsIso rightMap := B.isIso_right
  let ηH : pullback B.p₁ B.p₁ ⟶ H.carrier :=
    inv rightMap ≫ pullback.snd B.p₂ G'.tgt ≫ eqToHom hMor ≫ pullback.snd πY H.π
  have hG'tgt : eqToHom hMor ≫ pullback.fst πY H.π = G'.tgt ≫ eqToHom hObj := by
    have h1 := congrArg (eqToHom hMor ≫ ·) hTgt
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h1
    have h2 := congrArg (· ≫ eqToHom hObj) h1
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h2.symm
  have hinv_fst : inv rightMap ≫ pullback.fst B.p₂ G'.tgt = pullback.fst B.p₁ B.p₁ := by
    have := congrArg (· ≫ pullback.fst B.p₁ B.p₁) (IsIso.inv_hom_id rightMap)
    simpa only [rightMap, Category.assoc, pullback.lift_fst, Category.id_comp] using this
  have hinv_act : inv rightMap ≫ B.actRight = pullback.snd B.p₁ B.p₁ := by
    have := congrArg (· ≫ pullback.snd B.p₁ B.p₁) (IsIso.inv_hom_id rightMap)
    simpa only [rightMap, Category.assoc, pullback.lift_snd, Category.id_comp] using this
  have hη_π : ηH ≫ H.π = pullback.fst B.p₁ B.p₁ ≫ qS := by
    dsimp only [ηH, qS]
    have h1 : eqToHom hMor ≫ pullback.snd πY H.π ≫ H.π = G'.tgt ≫ eqToHom hObj ≫ πY := by
      rw [← pullback.condition, ← Category.assoc, hG'tgt, Category.assoc]
    rw [Category.assoc, Category.assoc, Category.assoc, h1,
      ← Category.assoc (pullback.snd B.p₂ G'.tgt), ← pullback.condition,
      Category.assoc (pullback.fst B.p₂ G'.tgt), ← Category.assoc (inv rightMap), hinv_fst]
  have hη_diag : ∀ {T : Scheme.{u}} (p : T ⟶ B.carrier),
      pullback.lift p p rfl ≫ ηH = p ≫ qS ≫ H.one := fun {T} p => by
    have hr : p ≫ B.p₂ = (p ≫ B.p₂ ≫ G'.idMor) ≫ G'.tgt := by
      simp only [Category.assoc, G'.idMor_tgt, Category.comp_id]
    let r₀ : T ⟶ pullback B.p₂ G'.tgt := pullback.lift p (p ≫ B.p₂ ≫ G'.idMor) hr
    have hr₀_act : r₀ ≫ B.actRight = p :=
      (B.actRight_id r₀ (by simp only [r₀, pullback.lift_snd, pullback.lift_fst_assoc])).trans
        (pullback.lift_fst _ _ _)
    have hr₀_eq : pullback.lift p p rfl ≫ inv rightMap = r₀ := by
      rw [← cancel_mono rightMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      apply pullback.hom_ext
      · simp only [rightMap, r₀, Category.assoc, pullback.lift_fst]
      · simp only [rightMap, Category.assoc, pullback.lift_snd, hr₀_act]
    dsimp only [ηH, qS]
    rw [← Category.assoc _ (inv rightMap), hr₀_eq]
    simp only [r₀, pullback.lift_snd_assoc]
    have hId' : G'.idMor ≫ eqToHom hMor ≫ pullback.snd πY H.π =
        eqToHom hObj ≫ πY ≫ H.one := by
      have h0 := congrArg (eqToHom hObj ≫ ·) hIdSnd
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h0
      simpa only [Category.assoc] using h0
    simp only [Category.assoc, hId']
  refine ⟨qS, ηH, hη_π, rfl, hη_diag, fun {T} p => ⟨?_, ?_⟩⟩
  · rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    have hval : pullback.lift p p₁ hp₁.symm ≫ ηH = pullback.lift p p₂ hp₂.symm ≫ ηH :=
      congrArg Subtype.val heq
    apply Subtype.ext
    have hinv_eq : pullback.lift p p₁ hp₁.symm ≫ inv rightMap =
        pullback.lift p p₂ hp₂.symm ≫ inv rightMap := by
      apply pullback.hom_ext
      · simp only [Category.assoc, hinv_fst, pullback.lift_fst]
      · rw [← cancel_mono (eqToHom hMor)]
        apply pullback.hom_ext
        · simp only [Category.assoc, hG'tgt]
          simp only [← Category.assoc (pullback.snd B.p₂ G'.tgt), ← pullback.condition]
          simp only [Category.assoc, ← Category.assoc (inv rightMap), hinv_fst]
          simp only [← Category.assoc, pullback.lift_fst]
        · exact hval
    have := congrArg (· ≫ B.actRight) hinv_eq
    simpa only [Category.assoc, hinv_act, pullback.lift_snd] using this
  · rintro ⟨g, hg⟩
    let m : T ⟶ G'.mor :=
      pullback.lift (p ≫ B.p₂ ≫ eqToHom hObj) g (by dsimp only [qS] at hg; simpa using hg.symm) ≫
        eqToHom hMor.symm
    have hm_tgt : p ≫ B.p₂ = m ≫ G'.tgt := by
      dsimp only [m]
      rw [Category.assoc, hTgt, pullback.lift_fst_assoc]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    let r : T ⟶ pullback B.p₂ G'.tgt := pullback.lift p m hm_tgt
    let p' : T ⟶ B.carrier := r ≫ B.actRight
    have hp' : p' ≫ B.p₁ = p ≫ B.p₁ := by
      dsimp only [p', r]; rw [Category.assoc, B.actRight_p₁, pullback.lift_fst_assoc]
    have hrinv : pullback.lift p p' hp'.symm ≫ inv rightMap = r := by
      rw [← cancel_mono rightMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      apply pullback.hom_ext
      · simp only [rightMap, r, Category.assoc, pullback.lift_fst]
      · simp only [rightMap, p', Category.assoc, pullback.lift_snd]
    refine ⟨⟨p', hp'⟩, Subtype.ext ?_⟩
    dsimp only [ηH]
    rw [← Category.assoc _ (inv rightMap), hrinv]
    simp only [r, m, pullback.lift_snd_assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, pullback.lift_snd]

private lemma bibundle_fiber_and_tangent {S Y : Scheme.{u}} {πY : Y ⟶ S} {H : GroupScheme S}
    {a : GroupSchemeAction H πY} {G' : SchemeGroupoid.{u}}
    (hH : IsFiniteLocallyFree H.π) (hact : IsActionGroupoid H πY a G')
    (B : GroupoidBibundle rootGroupoid G') :
    (∀ p : CPts B.carrier, ∀ {U_S : S.Opens}, IsAffineOpen U_S → ∀ {N : ℕ},
      (∃ b : Fin N → Γ(H.carrier, H.π ⁻¹ᵁ U_S),
        Function.Bijective (fun c : Fin N → Γ(S, U_S) =>
          Finset.univ.sum fun i => (H.π.app U_S).hom (c i) * b i)) →
      (p ≫ B.p₂ ≫ eqToHom hact.choose ≫ πY).base pt₀ ∈ U_S →
      Finite {e : CPts B.carrier // e ≫ B.p₁ = p ≫ B.p₁} ∧
        Nat.card {e : CPts B.carrier // e ≫ B.p₁ = p ≫ B.p₁} = N ∧ 1 ≤ N) ∧
    (∀ (d₁ d₂ : Spec (.of (DualR KC)) ⟶ B.carrier),
      d₁ ≫ B.p₁ = d₂ ≫ B.p₁ →
      Spec.map (CommRingCat.ofHom DualR.eps) ≫ d₁ =
        Spec.map (CommRingCat.ofHom DualR.eps) ≫ d₂ →
      d₁ = d₂) := by
  obtain ⟨qS, ηH, hη_π, hqS, hη_diag, hη_bij⟩ := bibundle_right_division hact B
  refine ⟨?_, ?_⟩
  · intro p U_S hUS N hfree hs
    obtain ⟨⟨hfin, hcard, hpos⟩, _⟩ :=
      fiber_groupScheme_card_and_tangent H hH hUS hfree (p ≫ qS) (hqS ▸ hs)
    let eqv := Equiv.ofBijective _ (hη_bij p)
    exact ⟨Finite.of_equiv _ eqv.symm, (Nat.card_congr eqv).trans hcard, hpos⟩
  · intro d₁ d₂ hp₁ heps
    let p : CPts B.carrier := Spec.map (CommRingCat.ofHom DualR.eps) ≫ d₁
    let iEps : Spec (.of KC) ⟶ Spec (.of (DualR KC)) := Spec.map (CommRingCat.ofHom DualR.eps)
    let iInl : Spec (.of (DualR KC)) ⟶ Spec (.of KC) := Spec.map (CommRingCat.ofHom DualR.inl)
    have hcomp_id : iEps ≫ iInl = 𝟙 _ := by
      dsimp only [iEps, iInl]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, DualR.eps_comp_inl,
        CommRingCat.ofHom_id, Spec.map_id]
    -- Compare d₁ and d₂ over d₁ ≫ qS in the affine open V_H = H.π ⁻¹ᵁ U_S via the relative
    -- difference homomorphism ψDiff lying over iInl ≫ (p ≫ qS).
    -- Even better: form d : Spec (DualR KC) ⟶ H.carrier over d₁ ≫ qS, or push H|_{U_S} directly!
    let s₀ : S := (p ≫ qS).base pt₀
    obtain ⟨U_S, hs₀, hUS, N, b, hbij⟩ := hH.2 s₀
    have hd₁_U : ∀ q : Spec (.of (DualR KC)), (d₁ ≫ qS).base q ∈ U_S := fun q => by
      have hq : q = iEps.base pt₀ := by
        apply PrimeSpectrum.ext
        ext ⟨r₁, r₂⟩
        change (⟨r₁, r₂⟩ : DualR KC) ∈ q.asIdeal ↔ r₁ = 0
        refine ⟨fun hm => ?_, fun hr₁ => ?_⟩
        · by_contra hne
          have hunit : IsUnit (⟨r₁, r₂⟩ : DualR KC) :=
            ⟨⟨⟨r₁, r₂⟩, ⟨r₁⁻¹, -(r₁⁻¹ * r₁⁻¹ * r₂)⟩,
              DualR.ext (mul_inv_cancel₀ hne) (by
                change r₁ * -(r₁⁻¹ * r₁⁻¹ * r₂) + r₂ * r₁⁻¹ = 0
                have h1 : r₁ * r₁⁻¹ = 1 := mul_inv_cancel₀ hne
                calc r₁ * -(r₁⁻¹ * r₁⁻¹ * r₂) + r₂ * r₁⁻¹
                    = -((r₁ * r₁⁻¹) * r₁⁻¹ * r₂) + r₂ * r₁⁻¹ := by ring
                  _ = 0 := by rw [h1]; ring),
              DualR.ext (inv_mul_cancel₀ hne) (by
                change r₁⁻¹ * r₂ + -(r₁⁻¹ * r₁⁻¹ * r₂) * r₁ = 0
                have h1 : r₁ * r₁⁻¹ = 1 := mul_inv_cancel₀ hne
                calc r₁⁻¹ * r₂ + -(r₁⁻¹ * r₁⁻¹ * r₂) * r₁
                    = r₁⁻¹ * r₂ - (r₁ * r₁⁻¹) * r₁⁻¹ * r₂ := by ring
                  _ = 0 := by rw [h1]; ring)⟩, rfl⟩
          exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hunit)
        · subst hr₁
          have hsq : (⟨0, r₂⟩ : DualR KC) ^ 2 = 0 := by
            rw [sq]
            exact DualR.ext (by change (0 : KC) * 0 = 0; ring)
              (by change (0 : KC) * r₂ + r₂ * 0 = 0; ring)
          exact q.isPrime.mem_of_pow_mem 2 (hsq ▸ q.asIdeal.zero_mem)
      rw [hq]; exact hs₀
    -- Note: if d₁ ≫ qS ≠ iInl ≫ p ≫ qS, use H.inv? No! Pull back to a relative DualR ring:
    -- given any ρD : R_S →+* DualR KC with eps ∘ ρD = ρ, E_S →+* DualR KC extending ρD:
    -- write e = ∑ c_i b_i; only the snd part of g - g₀ matters, and since fst(g) = fst(g₀) = ε,
    -- g x - g₀ x = ⟨0, δ x⟩ where δ is a KC-derivation at ε (since ρD(r) - ρD(r) = 0!!),
    -- so x ↦ ⟨ε x, δ x⟩ is an E_S →+* DualR KC extending inl ∘ ρ!!
    let g₁ : Spec (.of (DualR KC)) ⟶ H.carrier := pullback.lift d₁ d₁ rfl ≫ ηH
    let g₂ : Spec (.of (DualR KC)) ⟶ H.carrier := pullback.lift d₁ d₂ hp₁ ≫ ηH
    have hg₁_π : g₁ ≫ H.π = d₁ ≫ qS := by rw [Category.assoc, hη_π, pullback.lift_fst_assoc]
    have hg₂_π : g₂ ≫ H.π = d₁ ≫ qS := by rw [Category.assoc, hη_π, pullback.lift_fst_assoc]
    have hg_eps : iEps ≫ g₂ = p ≫ qS ≫ H.one := by
      dsimp only [g₂]
      rw [← Category.assoc]
      have hl : iEps ≫ pullback.lift d₁ d₂ hp₁ = pullback.lift p p rfl := by
        apply pullback.hom_ext
        · simp only [p, iEps, Category.assoc, pullback.lift_fst]
        · simp only [Category.assoc, pullback.lift_snd]; exact heps.symm
      rw [hl, hη_diag]
    have hg₁_eq : g₁ = d₁ ≫ qS ≫ H.one := hη_diag d₁
    have hg₁_eps : iEps ≫ g₁ = p ≫ qS ≫ H.one := by rw [hg₁_eq]; rfl
    have : IsAffineHom H.π := hH.1
    let V_H : H.carrier.Opens := H.π ⁻¹ᵁ U_S
    have hVH : IsAffineOpen V_H := hUS.preimage H.π
    obtain ⟨ρD, hρD, _⟩ := openImm_factor hUS (d₁ ≫ qS) hd₁_U
    obtain ⟨ψ₁, hψ₁, _⟩ := openImm_factor hVH g₁ (fun q => by
      change (g₁ ≫ H.π).base q ∈ U_S; rw [hg₁_π]; exact hd₁_U q)
    obtain ⟨ψ₂, hψ₂, _⟩ := openImm_factor hVH g₂ (fun q => by
      change (g₂ ≫ H.π).base q ∈ U_S; rw [hg₂_π]; exact hd₁_U q)
    have hψ_fst : DualR.eps.comp ψ₁ = DualR.eps.comp ψ₂ := by
      have h1 : Spec.map (CommRingCat.ofHom (DualR.eps.comp ψ₁)) ≫ hVH.isoSpec.inv ≫ V_H.ι =
          Spec.map (CommRingCat.ofHom (DualR.eps.comp ψ₂)) ≫ hVH.isoSpec.inv ≫ V_H.ι := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hψ₁,
          CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hψ₂, hg₁_eps, hg_eps]
      have : IsOpenImmersion (hVH.isoSpec.inv ≫ V_H.ι) :=
        IsOpenImmersion.comp hVH.isoSpec.inv V_H.ι
      rw [cancel_mono (hVH.isoSpec.inv ≫ V_H.ι)] at h1
      simpa only [specRingHom_specMap] using congrArg specRingHom h1
    have huH_π : (hVH.isoSpec.inv ≫ V_H.ι) ≫ H.π =
        Spec.map (CommRingCat.ofHom (H.π.app U_S).hom) ≫ hUS.isoSpec.inv ≫ U_S.ι := by
      rw [CommRingCat.ofHom_hom, H.π.app_eq_appLE]
      exact (IsAffineOpen.SpecMap_appLE_fromSpec H.π hUS hVH le_rfl).symm
    have hψ_base : ∀ (ψ : Γ(H.carrier, V_H) →+* DualR KC)
        (hψ : (Spec.map (CommRingCat.ofHom ψ) ≫ hVH.isoSpec.inv ≫ V_H.ι) ≫ H.π = d₁ ≫ qS),
        ψ.comp (H.π.app U_S).hom = ρD := fun ψ hψ => by
      have : IsOpenImmersion (hUS.isoSpec.inv ≫ U_S.ι) :=
        IsOpenImmersion.comp hUS.isoSpec.inv U_S.ι
      have hc : Spec.map (CommRingCat.ofHom (ψ.comp (H.π.app U_S).hom)) ≫
          hUS.isoSpec.inv ≫ U_S.ι =
          Spec.map (CommRingCat.ofHom ρD) ≫ hUS.isoSpec.inv ≫ U_S.ι := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← huH_π, ← Category.assoc,
          hψ, hρD]
      rw [cancel_mono (hUS.isoSpec.inv ≫ U_S.ι)] at hc
      simpa only [specRingHom_specMap] using congrArg specRingHom hc
    have hψ₁_b : ψ₁.comp (H.π.app U_S).hom = ρD := hψ_base ψ₁ (by rw [hψ₁]; exact hg₁_π)
    have hψ₂_b : ψ₂.comp (H.π.app U_S).hom = ρD := hψ_base ψ₂ (by rw [hψ₂]; exact hg₂_π)
    let ε₀ : Γ(H.carrier, V_H) →+* KC := DualR.eps.comp ψ₁
    let ψDiff : Γ(H.carrier, V_H) →+* DualR KC :=
      { toFun := fun x => ⟨ε₀ x, (ψ₂ x).snd - (ψ₁ x).snd⟩
        map_one' := DualR.ext ε₀.map_one (by
          have h21 : (ψ₂ 1).snd = 0 := congrArg DualR.snd ψ₂.map_one
          have h11 : (ψ₁ 1).snd = 0 := congrArg DualR.snd ψ₁.map_one
          exact (congrArg₂ (· - ·) h21 h11).trans (sub_self (0 : KC)))
        map_zero' := DualR.ext ε₀.map_zero (by
          have h20 : (ψ₂ 0).snd = 0 := congrArg DualR.snd ψ₂.map_zero
          have h10 : (ψ₁ 0).snd = 0 := congrArg DualR.snd ψ₁.map_zero
          exact (congrArg₂ (· - ·) h20 h10).trans (sub_self (0 : KC)))
        map_add' := fun x y => DualR.ext (ε₀.map_add x y) (by
          have h2a : (ψ₂ (x + y)).snd = (ψ₂ x).snd + (ψ₂ y).snd :=
            congrArg DualR.snd (ψ₂.map_add x y)
          have h1a : (ψ₁ (x + y)).snd = (ψ₁ x).snd + (ψ₁ y).snd :=
            congrArg DualR.snd (ψ₁.map_add x y)
          change (ψ₂ (x + y)).snd - (ψ₁ (x + y)).snd =
            ((ψ₂ x).snd - (ψ₁ x).snd) + ((ψ₂ y).snd - (ψ₁ y).snd)
          rw [h2a, h1a]; ring)
        map_mul' := fun x y => DualR.ext (ε₀.map_mul x y) (by
          have hfx : (ψ₂ x).fst = ε₀ x := (RingHom.congr_fun hψ_fst x).symm
          have hfy : (ψ₂ y).fst = ε₀ y := (RingHom.congr_fun hψ_fst y).symm
          change (ψ₂ (x * y)).snd - (ψ₁ (x * y)).snd =
            ε₀ x * ((ψ₂ y).snd - (ψ₁ y).snd) + ((ψ₂ x).snd - (ψ₁ x).snd) * ε₀ y
          rw [map_mul, map_mul]
          change ((ψ₂ x).fst * (ψ₂ y).snd + (ψ₂ x).snd * (ψ₂ y).fst) -
            ((ψ₁ x).fst * (ψ₁ y).snd + (ψ₁ x).snd * (ψ₁ y).fst) = _
          rw [hfx, hfy]; change (ε₀ x * _ + _ * ε₀ y) - (ε₀ x * _ + _ * ε₀ y) = _; ring) }
    let dDiff : Spec (.of (DualR KC)) ⟶ H.carrier :=
      Spec.map (CommRingCat.ofHom ψDiff) ≫ hVH.isoSpec.inv ≫ V_H.ι
    have hdDiff_π : dDiff ≫ H.π = iInl ≫ (p ≫ qS) := by
      dsimp only [dDiff]
      rw [Category.assoc, huH_π, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hcb : ψDiff.comp (H.π.app U_S).hom = DualR.inl.comp (DualR.eps.comp ρD) := by
        ext r
        have h1 : ψ₁ ((H.π.app U_S).hom r) = ρD r := RingHom.congr_fun hψ₁_b r
        have h2 : ψ₂ ((H.π.app U_S).hom r) = ρD r := RingHom.congr_fun hψ₂_b r
        refine DualR.ext (by change (ψ₁ ((H.π.app U_S).hom r)).fst = (ρD r).fst; rw [h1]) ?_
        change (ψ₂ ((H.π.app U_S).hom r)).snd - (ψ₁ ((H.π.app U_S).hom r)).snd = 0
        rw [h1, h2]; exact sub_self _
      rw [hcb, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
        CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hρD]
      dsimp only [iInl, iEps, p]; simp only [Category.assoc]
    have hdDiff_eps : iEps ≫ dDiff = (p ≫ qS) ≫ H.one := by
      dsimp only [dDiff]
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hce : DualR.eps.comp ψDiff = DualR.eps.comp ψ₁ := rfl
      rw [hce, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hψ₁]
      exact hg₁_eps.trans (Category.assoc _ _ _).symm
    obtain ⟨_, htan⟩ := fiber_groupScheme_card_and_tangent H hH hUS ⟨b, hbij⟩ (p ≫ qS) hs₀
    have hdDiff_eq : dDiff = iInl ≫ (p ≫ qS) ≫ H.one := htan dDiff hdDiff_π hdDiff_eps
    have hψDiff_eq : ψDiff = DualR.inl.comp ε₀ := by
      have : IsOpenImmersion (hVH.isoSpec.inv ≫ V_H.ι) :=
        IsOpenImmersion.comp hVH.isoSpec.inv V_H.ι
      have hc : Spec.map (CommRingCat.ofHom ψDiff) ≫ hVH.isoSpec.inv ≫ V_H.ι =
          Spec.map (CommRingCat.ofHom (DualR.inl.comp ε₀)) ≫ hVH.isoSpec.inv ≫ V_H.ι := by
        change dDiff = _
        rw [hdDiff_eq, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
        dsimp only [ε₀]
        rw [CommRingCat.ofHom_comp, Spec.map_comp]
        have hε : (Spec.map (CommRingCat.ofHom DualR.eps) ≫ Spec.map (CommRingCat.ofHom ψ₁)) ≫
            hVH.isoSpec.inv ≫ V_H.ι = p ≫ qS ≫ H.one := by
          rw [Category.assoc, hψ₁]; exact hg₁_eps
        calc iInl ≫ (p ≫ qS) ≫ H.one
            = Spec.map (CommRingCat.ofHom DualR.inl) ≫ (p ≫ qS ≫ H.one) := by
                dsimp only [iInl]; simp only [Category.assoc]
          _ = Spec.map (CommRingCat.ofHom DualR.inl) ≫
                ((Spec.map (CommRingCat.ofHom DualR.eps) ≫ Spec.map (CommRingCat.ofHom ψ₁)) ≫
                  hVH.isoSpec.inv ≫ V_H.ι) := by rw [← hε]
          _ = (Spec.map (CommRingCat.ofHom DualR.inl) ≫ Spec.map (CommRingCat.ofHom DualR.eps) ≫
                Spec.map (CommRingCat.ofHom ψ₁)) ≫ hVH.isoSpec.inv ≫ V_H.ι := by
                simp only [Category.assoc]
      rw [cancel_mono (hVH.isoSpec.inv ≫ V_H.ι)] at hc
      simpa only [specRingHom_specMap] using congrArg specRingHom hc
    have hψ_eq : ψ₁ = ψ₂ := by
      ext x
      refine DualR.ext (RingHom.congr_fun hψ_fst x) ?_
      have := congrArg DualR.snd (RingHom.congr_fun hψDiff_eq x)
      change (ψ₂ x).snd - (ψ₁ x).snd = 0 at this
      exact (sub_eq_zero.mp this).symm
    have hg_eq : g₁ = g₂ := by rw [← hψ₁, ← hψ₂, hψ_eq]
    have hinj := (hη_bij d₁).1 (a₁ := ⟨d₁, rfl⟩) (a₂ := ⟨d₂, hp₁.symm⟩) (Subtype.ext hg_eq)
    exact congrArg Subtype.val hinj

/-- `KC`-fixing points of `XObj` and the corresponding fibered points of `B.carrier`. -/
private def XCPts : Type u :=
  {x : CPts XObj // (specRingHom x).comp (algebraMap KC ARing) = RingHom.id KC}

private def BCPts {G' : SchemeGroupoid.{u}} (B : GroupoidBibundle rootGroupoid G') : Type u :=
  {p : CPts B.carrier // (specRingHom (p ≫ B.p₁)).comp (algebraMap KC ARing) = RingHom.id KC}

private noncomputable def bProj {G' : SchemeGroupoid.{u}}
    (B : GroupoidBibundle rootGroupoid G') (p : BCPts B) : XCPts :=
  ⟨p.1 ≫ B.p₁, p.2⟩

/-- Surjectivity of `bProj : BCPts B → XCPts` via Hilbert's Nullstellensatz over `KC`. -/
private lemma bibundle_p₁_cpts_surj {G' : SchemeGroupoid.{u}}
    (B : GroupoidBibundle rootGroupoid G') (x : XCPts) :
    ∃ p : BCPts B, bProj B p = x := by
  let φ : ARing →+* KC := specRingHom x.1
  have hφ_id : φ.comp (algebraMap KC ARing) = RingHom.id KC := x.2
  have hφ_surj : Function.Surjective φ := fun c =>
    ⟨algebraMap KC ARing c, RingHom.congr_fun hφ_id c⟩
  have hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφ_surj
  let x₀ : XObj := x.1.base pt₀
  have hx₀_ideal : x₀.asIdeal = RingHom.ker φ := by
    have hx_eq : x.1 = Spec.map (CommRingCat.ofHom φ) := (spec_map_specRingHom x.1).symm
    change (x.1.base pt₀).asIdeal = RingHom.ker φ
    rw [hx_eq]
    ext a; exact Iff.rfl
  obtain ⟨z₀, hz₀⟩ := B.surj_p₁ x₀
  obtain ⟨_, ⟨U, hUaff, rfl⟩, hz₀U, -⟩ :=
    B.carrier.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z₀) isOpen_univ
  let Q : Type u := Γ(B.carrier, U)
  let u : Spec (.of Q) ⟶ B.carrier := hUaff.isoSpec.inv ≫ Scheme.Opens.ι U
  have : IsOpenImmersion u := IsOpenImmersion.comp hUaff.isoSpec.inv (Scheme.Opens.ι U)
  let pPt : Spec (.of Q) := hUaff.isoSpec.hom.base ⟨z₀, hz₀U⟩
  have hup : u.base pPt = z₀ := by
    change (Scheme.Opens.ι U).base ((hUaff.isoSpec.hom ≫ hUaff.isoSpec.inv).base ⟨z₀, hz₀U⟩) = z₀
    rw [Iso.hom_inv_id]; rfl
  let α : ARing →+* Q := specRingHom (u ≫ B.p₁)
  have hα_lfp : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom α)) := by
    rw [spec_map_specRingHom]
    exact MorphismProperty.comp_mem @LocallyOfFinitePresentation u B.p₁ inferInstance B.lfp_p₁
  have hα_fp : α.FinitePresentation :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp hα_lfp
  let algAQ : Algebra ARing Q := α.toAlgebra
  have : Algebra.FinitePresentation ARing Q := hα_fp
  obtain ⟨n, πA, hπA_surj, _⟩ := Algebra.FinitePresentation.out (R := ARing) (A := Q)
  have hcomap : Ideal.comap α pPt.asIdeal = RingHom.ker φ := by
    have h1 : (Spec.map (CommRingCat.ofHom α)).base pPt = x₀ := by
      rw [spec_map_specRingHom]; change B.p₁.base (u.base pPt) = x₀; rw [hup, hz₀]
    exact (congrArg PrimeSpectrum.asIdeal h1).trans hx₀_ideal
  -- Push the presentation `MvPolynomial (Fin n) ARing → Q → Q ⧸ pPt.asIdeal` over `KC` via `φ`.
  let R' : Type u := Q ⧸ pPt.asIdeal
  have : pPt.asIdeal.IsPrime := pPt.isPrime
  let mkR : Q →+* R' := Ideal.Quotient.mk pPt.asIdeal
  have hker_le : RingHom.ker φ ≤ RingHom.ker (mkR.comp α) := fun a ha => by
    have ha' : a ∈ Ideal.comap α pPt.asIdeal := hcomap.symm ▸ ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha'
  let κ : KC →+* R' := mkR.comp (α.comp (algebraMap KC ARing))
  have hmk_α : ∀ a : ARing, mkR (α a) = κ (φ a) := fun a => by
    have hmem : a - algebraMap KC ARing (φ a) ∈ RingHom.ker φ := by
      change φ (a - algebraMap KC ARing (φ a)) = 0
      have hc : φ (algebraMap KC ARing (φ a)) = φ a := RingHom.congr_fun hφ_id (φ a)
      rw [map_sub, hc, sub_self]
    have h0 : mkR (α (a - algebraMap KC ARing (φ a))) = 0 := hker_le hmem
    rw [map_sub, map_sub, sub_eq_zero] at h0
    exact h0
  let algKR : Algebra KC R' := κ.toAlgebra
  let πK : MvPolynomial (Fin n) KC →ₐ[KC] R' :=
    MvPolynomial.aeval (fun j => mkR (πA (MvPolynomial.X j)))
  have hπK_surj : Function.Surjective πK := fun r => by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨P, rfl⟩ := hπA_surj q
    refine ⟨MvPolynomial.map φ P, ?_⟩
    change MvPolynomial.eval₂ κ (fun j => mkR (πA (MvPolynomial.X j))) (MvPolynomial.map φ P) =
      mkR (πA P)
    rw [MvPolynomial.eval₂_map]
    induction P using MvPolynomial.induction_on with
    | C a =>
      have hc : πA (MvPolynomial.C a) = α a := πA.commutes a
      rw [MvPolynomial.eval₂_C, hc]; exact (hmk_α a).symm
    | add p₁ p₂ h₁ h₂ => rw [MvPolynomial.eval₂_add, map_add, map_add, h₁, h₂]
    | mul_X p j hp => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_mul, hp]
  have : Nontrivial R' := Ideal.Quotient.nontrivial_iff.mpr pPt.isPrime.ne_top
  obtain ⟨M, hMmax⟩ := Ideal.exists_maximal R'
  have hkerM_max : (Ideal.comap πK.toRingHom M).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective πK.toRingHom hπK_surj (H := hMmax)
  obtain ⟨ζ, hζ⟩ :=
    MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal KC hkerM_max
  let evK : MvPolynomial (Fin n) KC →ₐ[KC] KC := MvPolynomial.aeval ζ
  have hker_ev : Ideal.comap πK.toRingHom M ≤ RingHom.ker evK.toRingHom := by
    rw [hζ]
    intro P hP
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff ζ P).mp hP
  -- Descend `evK` through `πK` and compose with `mkR` to get `ψ : Q →+* KC`.
  have hπK_ker : ∀ P : MvPolynomial (Fin n) KC, πK P = 0 → evK P = 0 := fun P hP =>
    hker_ev (show πK P ∈ M by rw [hP]; exact M.zero_mem)
  let ψR : R' →+* KC :=
    { toFun := fun r => evK (Classical.choose (hπK_surj r))
      map_one' := by
        have h := Classical.choose_spec (hπK_surj 1)
        have h0 : evK (Classical.choose (hπK_surj 1) - 1) = 0 :=
          hπK_ker _ (by rw [map_sub, h, map_one, sub_self])
        rwa [map_sub, map_one, sub_eq_zero] at h0
      map_zero' := hπK_ker _ (Classical.choose_spec (hπK_surj 0))
      map_add' := fun r₁ r₂ => by
        have h0 : evK (Classical.choose (hπK_surj (r₁ + r₂)) -
            (Classical.choose (hπK_surj r₁) + Classical.choose (hπK_surj r₂))) = 0 :=
          hπK_ker _ (by
            simp only [map_sub, map_add, Classical.choose_spec (hπK_surj _), sub_self])
        rwa [map_sub, map_add, sub_eq_zero] at h0
      map_mul' := fun r₁ r₂ => by
        have h0 : evK (Classical.choose (hπK_surj (r₁ * r₂)) -
            Classical.choose (hπK_surj r₁) * Classical.choose (hπK_surj r₂)) = 0 :=
          hπK_ker _ (by
            simp only [map_sub, map_mul, Classical.choose_spec (hπK_surj _), sub_self])
        rwa [map_sub, map_mul, sub_eq_zero] at h0 }
  have hψR_κ : ∀ c : KC, ψR (κ c) = c := fun c => by
    have h0 : evK (Classical.choose (hπK_surj (κ c)) - MvPolynomial.C c) = 0 :=
      hπK_ker _ (by
        rw [map_sub, Classical.choose_spec (hπK_surj (κ c))]
        change κ c - πK (algebraMap KC _ c) = 0
        rw [AlgHom.commutes]; exact sub_self _)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.trans (evK.commutes c)
  let ψ : Q →+* KC := ψR.comp mkR
  have hψ_α : ψ.comp α = φ := RingHom.ext fun a => by
    change ψR (mkR (α a)) = φ a; rw [hmk_α, hψR_κ]
  let p : CPts B.carrier := Spec.map (CommRingCat.ofHom ψ) ≫ u
  let p₁' : B.carrier ⟶ XObj := B.p₁
  have hp_x : p ≫ p₁' = x.1 := by
    change (Spec.map (CommRingCat.ofHom ψ) ≫ u) ≫ p₁' = x.1
    rw [Category.assoc, ← spec_map_specRingHom (u ≫ p₁'), ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hψ_α, spec_map_specRingHom]
  have hp_id : (specRingHom (p ≫ p₁')).comp (algebraMap KC ARing) = RingHom.id KC := by
    rw [hp_x]; exact x.2
  exact ⟨⟨p, hp_id⟩, Subtype.ext hp_x⟩

/-- The induced global involution `τMor : B.carrier ⟶ B.carrier` from the section `σSec`, its
action on `(w, y, z)`, its fixed point over `c₁ = (0, 1, 1)`, and its freeness over
`c₀ = (0, 1, 0)`. -/
private noncomputable def mkXPt (w y z : ℂ) (h : w ^ 2 * y = z * (1 - z)) : XCPts :=
  have hrel : (kcEquiv.symm w) ^ 2 * kcEquiv.symm y -
      kcEquiv.symm z * (1 - kcEquiv.symm z) = 0 := by
    apply kcEquiv.injective
    simp only [map_sub, map_mul, map_pow, map_one, map_zero, RingEquiv.apply_symm_apply]
    exact sub_eq_zero.mpr h
  let φ : ARing →+* KC := aLift (RingHom.id KC) (kcEquiv.symm w) (kcEquiv.symm y)
    (kcEquiv.symm z) hrel
  ⟨Spec.map (CommRingCat.ofHom φ), by
    rw [specRingHom_specMap]; exact RingHom.ext fun c => aLift_C (RingHom.id KC) _ _ _ hrel c⟩

private noncomputable def xCoord (x : XCPts) : ℂ × ℂ × ℂ :=
  (kcEquiv (specRingHom x.1 aW), kcEquiv (specRingHom x.1 aY), kcEquiv (specRingHom x.1 aZ))

private lemma xCoord_mkXPt (w y z : ℂ) (h : w ^ 2 * y = z * (1 - z)) :
    xCoord (mkXPt w y z h) = (w, y, z) := by
  dsimp only [xCoord, mkXPt]
  simp only [specRingHom_specMap, aLift_W, aLift_Y, aLift_Z, RingEquiv.apply_symm_apply]

private lemma xCoord_rel (x : XCPts) :
    (xCoord x).1 ^ 2 * (xCoord x).2.1 = (xCoord x).2.2 * (1 - (xCoord x).2.2) := by
  dsimp only [xCoord]
  have h := congrArg (kcEquiv.toRingHom.comp (specRingHom x.1)) aRing_rel
  simp only [RingHom.comp_apply, map_sub, map_mul, map_pow, map_one, map_zero] at h
  exact sub_eq_zero.mp h

private lemma xCoord_injective : Function.Injective xCoord := fun x₁ x₂ h => by
  apply Subtype.ext; apply specRingHom_injective
  refine aHom_ext (x₁.2.trans x₂.2.symm) ?_ ?_ ?_
  · exact kcEquiv.injective (congrArg Prod.fst h)
  · exact kcEquiv.injective (congrArg (fun t => t.2.1) h)
  · exact kcEquiv.injective (congrArg (fun t => t.2.2) h)

private noncomputable def τMor {G' : SchemeGroupoid.{u}}
    (B : GroupoidBibundle rootGroupoid G') : B.carrier ⟶ B.carrier :=
  pullback.lift (B.p₁ ≫ σSec) (𝟙 B.carrier)
    (by let p₁' : B.carrier ⟶ XObj := B.p₁
        change (p₁' ≫ σSec) ≫ srcMor = 𝟙 B.carrier ≫ p₁'
        rw [Category.assoc, σSec_src, Category.comp_id, Category.id_comp]) ≫ B.actLeft

private lemma bSigmaTgt_C (c : KC) :
    bSigmaHom (bTgtHom (algebraMap KC ARing c)) = algebraMap KC ARing c := by
  rw [bTgtHom, aLift_C, RingHom.comp_apply]
  exact RingHom.congr_fun bSigmaHom_comp_bInl _

private lemma τMor_p₁ {G' : SchemeGroupoid.{u}} (B : GroupoidBibundle rootGroupoid G') :
    τMor B ≫ B.p₁ = B.p₁ ≫ Spec.map (CommRingCat.ofHom (bSigmaHom.comp bTgtHom)) := by
  let p₁' : B.carrier ⟶ XObj := B.p₁
  have hl : (B.p₁ ≫ σSec) ≫ rootGroupoid.src = 𝟙 B.carrier ≫ B.p₁ := by
    change (p₁' ≫ σSec) ≫ srcMor = 𝟙 B.carrier ≫ p₁'
    rw [Category.assoc, σSec_src, Category.comp_id, Category.id_comp]
  have h1 : τMor B ≫ B.p₁ =
      pullback.lift (B.p₁ ≫ σSec) (𝟙 B.carrier) hl ≫ (B.actLeft ≫ B.p₁) := Category.assoc _ _ _
  have h2 : pullback.lift (B.p₁ ≫ σSec) (𝟙 B.carrier) hl ≫ (B.actLeft ≫ B.p₁) =
      (B.p₁ ≫ σSec) ≫ rootGroupoid.tgt :=
    (congrArg (pullback.lift (B.p₁ ≫ σSec) (𝟙 B.carrier) hl ≫ ·) B.actLeft_p₁).trans
      (pullback.lift_fst_assoc _ _ _ _)
  refine h1.trans (h2.trans ?_)
  change (p₁' ≫ σSec) ≫ tgtMor = p₁' ≫ _
  rw [Category.assoc, σSec, tgtMor, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

private lemma τMor_specRingHom {G' : SchemeGroupoid.{u}}
    (B : GroupoidBibundle rootGroupoid G') (q : CPts B.carrier) :
    specRingHom ((q ≫ τMor B) ≫ B.p₁) =
      (specRingHom (q ≫ B.p₁)).comp (bSigmaHom.comp bTgtHom) := by
  let p₁' : B.carrier ⟶ XObj := B.p₁
  have hτ : τMor B ≫ p₁' = p₁' ≫ Spec.map (CommRingCat.ofHom (bSigmaHom.comp bTgtHom)) :=
    τMor_p₁ B
  have heq : (q ≫ τMor B) ≫ p₁' =
      (q ≫ p₁') ≫ Spec.map (CommRingCat.ofHom (bSigmaHom.comp bTgtHom)) := by
    rw [Category.assoc, hτ, ← Category.assoc]
  change specRingHom ((q ≫ τMor B) ≫ p₁') =
    (specRingHom (q ≫ p₁')).comp (bSigmaHom.comp bTgtHom)
  rw [heq, specRingHom_comp, specRingHom_specMap]

private noncomputable def τMap {G' : SchemeGroupoid.{u}}
    (B : GroupoidBibundle rootGroupoid G') (p : BCPts B) : BCPts B :=
  ⟨p.1 ≫ τMor B, RingHom.ext fun c => by
    rw [RingHom.comp_apply, τMor_specRingHom, RingHom.comp_apply, RingHom.comp_apply,
      bSigmaTgt_C]
    exact RingHom.congr_fun p.2 c⟩

private lemma xCoord_bProj_τMap {G' : SchemeGroupoid.{u}}
    (B : GroupoidBibundle rootGroupoid G') (p : BCPts B) :
    xCoord (bProj B (τMap B p)) =
      (-(xCoord (bProj B p)).1, (xCoord (bProj B p)).2.1, (xCoord (bProj B p)).2.2) := by
  have hhom := τMor_specRingHom B p.1
  have hsinl : ∀ a : ARing, bSigmaHom (bInl a) = a := RingHom.congr_fun bSigmaHom_comp_bInl
  have hW : bSigmaHom (bTgtHom aW) = -aW := by
    rw [bTgtHom, aLift_W, map_add, hsinl, bSigmaHom, bLift_U₂]; ring
  have hY : bSigmaHom (bTgtHom aY) = aY := by rw [bTgtHom, aLift_Y, hsinl]
  have hZ : bSigmaHom (bTgtHom aZ) = aZ := by rw [bTgtHom, aLift_Z, hsinl]
  have h1 : specRingHom ((p.1 ≫ τMor B) ≫ B.p₁) aW = -specRingHom (p.1 ≫ B.p₁) aW := by
    rw [hhom, RingHom.comp_apply, RingHom.comp_apply, hW, map_neg]
  have h2 : specRingHom ((p.1 ≫ τMor B) ≫ B.p₁) aY = specRingHom (p.1 ≫ B.p₁) aY := by
    rw [hhom, RingHom.comp_apply, RingHom.comp_apply, hY]
  have h3 : specRingHom ((p.1 ≫ τMor B) ≫ B.p₁) aZ = specRingHom (p.1 ≫ B.p₁) aZ := by
    rw [hhom, RingHom.comp_apply, RingHom.comp_apply, hZ]
  dsimp only [xCoord, bProj, τMap]
  rw [h1, h2, h3, map_neg]

private lemma τMap_fixed_c₁ {G' : SchemeGroupoid.{u}} (B : GroupoidBibundle rootGroupoid G')
    (p : BCPts B) (hp : xCoord (bProj B p) = (0, 1, 1)) : τMap B p = p := by
  apply Subtype.ext
  have hc₁ : (p.1 ≫ B.p₁ : CPts XObj) ≫ σSec = (p.1 ≫ B.p₁ : CPts XObj) ≫ idRoot := by
    apply specRingHom_injective
    rw [σSec, idRoot, specRingHom_comp, specRingHom_comp, specRingHom_specMap,
      specRingHom_specMap]
    refine bHom_ext ?_ ?_ ?_
    · rw [RingHom.comp_assoc, RingHom.comp_assoc, bSigmaHom_comp_bInl, bIdHom_comp_bInl]
    · simp only [RingHom.comp_apply, bSigmaHom, bIdHom, bLift_U₁, map_zero, map_mul,
        map_neg, map_ofNat, map_sub, map_one]
      have hz : specRingHom (p.1 ≫ B.p₁) aZ = 1 :=
        kcEquiv.injective ((congrArg (fun t => t.2.2) hp).trans (kcEquiv.{u}.map_one).symm)
      rw [hz, sub_self, mul_zero]
    · simp only [RingHom.comp_apply, bSigmaHom, bIdHom, bLift_U₂, map_zero, map_mul,
        map_neg, map_ofNat]
      have hw : specRingHom (p.1 ≫ B.p₁) aW = 0 :=
        kcEquiv.injective ((congrArg Prod.fst hp).trans (kcEquiv.{u}.map_zero).symm)
      rw [hw, mul_zero]
  have hlτ : (B.p₁ ≫ σSec) ≫ rootGroupoid.src = 𝟙 B.carrier ≫ B.p₁ := by
    let p₁' : B.carrier ⟶ XObj := B.p₁
    change (p₁' ≫ σSec) ≫ srcMor = 𝟙 B.carrier ≫ p₁'
    rw [Category.assoc, σSec_src, Category.comp_id, Category.id_comp]
  let liftτ : B.carrier ⟶ pullback rootGroupoid.src B.p₁ :=
    pullback.lift (B.p₁ ≫ σSec) (𝟙 B.carrier) hlτ
  change p.1 ≫ (liftτ ≫ B.actLeft) = p.1
  rw [← Category.assoc]
  have hlf : (p.1 ≫ liftτ) ≫ pullback.fst rootGroupoid.src B.p₁ = p.1 ≫ (B.p₁ ≫ σSec) :=
    (Category.assoc _ _ _).trans (congrArg (p.1 ≫ ·) (pullback.lift_fst _ _ _))
  have hls : (p.1 ≫ liftτ) ≫ pullback.snd rootGroupoid.src B.p₁ = p.1 :=
    (Category.assoc _ _ _).trans
      ((congrArg (p.1 ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.comp_id p.1))
  have hid : (p.1 ≫ liftτ) ≫ B.actLeft = (p.1 ≫ liftτ) ≫ pullback.snd rootGroupoid.src B.p₁ := by
    refine B.id_actLeft (p.1 ≫ liftτ) ?_
    rw [hlf, ← Category.assoc (p.1 ≫ liftτ), hls]
    exact (Category.assoc p.1 B.p₁ σSec).symm.trans (hc₁.trans (Category.assoc p.1 B.p₁ idRoot))
  rw [hid, hls]

private lemma τMap_ne_c₀ {G' : SchemeGroupoid.{u}} (B : GroupoidBibundle rootGroupoid G')
    (p : BCPts B) (hp : xCoord (bProj B p) = (0, 1, 0)) : τMap B p ≠ p := by
  intro heq
  have hp_eq : p.1 ≫ τMor B = p.1 := congrArg Subtype.val heq
  let leftMap : pullback rootGroupoid.src B.p₁ ⟶ pullback B.p₂ B.p₂ :=
    pullback.lift B.actLeft (pullback.snd rootGroupoid.src B.p₁) B.actLeft_p₂
  have : IsIso leftMap := B.isIso_left
  have hl₁ : (B.p₁ ≫ σSec) ≫ rootGroupoid.src = 𝟙 B.carrier ≫ B.p₁ := by
    let p₁' : B.carrier ⟶ XObj := B.p₁
    change (p₁' ≫ σSec) ≫ srcMor = 𝟙 B.carrier ≫ p₁'
    rw [Category.assoc, σSec_src, Category.comp_id, Category.id_comp]
  let q₁ : Spec (.of KC) ⟶ pullback rootGroupoid.src B.p₁ :=
    p.1 ≫ pullback.lift (B.p₁ ≫ σSec) (𝟙 B.carrier) hl₁
  have hl₂ : (p.1 ≫ B.p₁ ≫ rootGroupoid.idMor) ≫ rootGroupoid.src = p.1 ≫ B.p₁ := by
    simp only [Category.assoc, rootGroupoid.idMor_src, Category.comp_id]
  let q₂ : Spec (.of KC) ⟶ pullback rootGroupoid.src B.p₁ :=
    pullback.lift (p.1 ≫ B.p₁ ≫ rootGroupoid.idMor) p.1 hl₂
  have hq₂_act : q₂ ≫ B.actLeft = p.1 :=
    (B.id_actLeft q₂ (by simp only [q₂, pullback.lift_fst, pullback.lift_snd_assoc])).trans
      (pullback.lift_snd _ _ _)
  have hq_eq : q₁ = q₂ := by
    rw [← cancel_mono leftMap]
    apply pullback.hom_ext
    · simp only [leftMap, Category.assoc, pullback.lift_fst]
      exact hp_eq.trans hq₂_act.symm
    · have hs₁ : (q₁ ≫ leftMap) ≫ pullback.snd B.p₂ B.p₂ = p.1 := by
        have h1 : (q₁ ≫ leftMap) ≫ pullback.snd B.p₂ B.p₂ =
            q₁ ≫ pullback.snd rootGroupoid.src B.p₁ := by
          rw [Category.assoc]; exact congrArg (q₁ ≫ ·) (pullback.lift_snd _ _ _)
        rw [h1]; exact (Category.assoc _ _ _).trans
          ((congrArg (p.1 ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.comp_id p.1))
      have hs₂ : (q₂ ≫ leftMap) ≫ pullback.snd B.p₂ B.p₂ = p.1 := by
        dsimp only [q₂, leftMap]
        rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact hs₁.trans hs₂.symm
  have hσ_eq : (p.1 ≫ B.p₁ : CPts XObj) ≫ σSec = (p.1 ≫ B.p₁ : CPts XObj) ≫ idRoot := by
    have hf₁ : q₁ ≫ pullback.fst rootGroupoid.src B.p₁ = (p.1 ≫ B.p₁ : CPts XObj) ≫ σSec := by
      have h1 : q₁ ≫ pullback.fst rootGroupoid.src B.p₁ = p.1 ≫ (B.p₁ ≫ σSec) :=
        (Category.assoc _ _ _).trans (congrArg (p.1 ≫ ·) (pullback.lift_fst _ _ _))
      exact h1.trans (Category.assoc _ _ _).symm
    have hf₂ : q₂ ≫ pullback.fst rootGroupoid.src B.p₁ = (p.1 ≫ B.p₁ : CPts XObj) ≫ idRoot := by
      dsimp only [q₂]; rw [pullback.lift_fst]; exact (Category.assoc _ _ _).symm
    exact hf₁.symm.trans ((congrArg (· ≫ pullback.fst rootGroupoid.src B.p₁) hq_eq).trans hf₂)
  have hhom := congrArg (fun f => specRingHom f bU₁) hσ_eq
  rw [σSec, idRoot, specRingHom_comp, specRingHom_comp, specRingHom_specMap,
    specRingHom_specMap, RingHom.comp_apply, RingHom.comp_apply,
    bSigmaHom, bIdHom, bLift_U₁, bLift_U₁, map_zero, map_mul, map_neg, map_ofNat,
    map_sub, map_one] at hhom
  have hz : specRingHom (p.1 ≫ B.p₁) aZ = 0 :=
    kcEquiv.injective ((congrArg (fun t => t.2.2) hp).trans (kcEquiv.{u}.map_zero).symm)
  rw [hz, sub_zero, mul_one, neg_eq_zero] at hhom
  exact kc_two_ne_zero hhom

/-! ### Section 7. Flat Nakayama local cutting for unramified flat `ARing`-algebras -/

private lemma dual_eval₂_snd {n : ℕ} (φ : ARing →+* KC) (ξ v : Fin n → KC)
    (P : MvPolynomial (Fin n) ARing) :
    let ev := MvPolynomial.eval₂Hom φ ξ
    let evD := MvPolynomial.eval₂Hom (DualR.inl.comp φ) (fun j => (⟨ξ j, v j⟩ : DualR KC))
    (evD P).fst = ev P ∧
      (evD P).snd = Finset.univ.sum fun j => ev (MvPolynomial.pderiv j P) * v j := by
  intro ev evD
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [evD, ev, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.pderiv_C,
      map_zero, zero_mul, Finset.sum_const_zero]
    exact ⟨rfl, rfl⟩
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, map_add]
    refine ⟨(show (evD p₁).fst + (evD p₂).fst = ev p₁ + ev p₂ by rw [h₁.1, h₂.1]), ?_⟩
    change (evD p₁).snd + (evD p₂).snd = _
    simp only [h₁.2, h₂.2, map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p j₀ hp =>
    rw [map_mul, map_mul]
    have hxD : evD (MvPolynomial.X j₀) = ⟨ξ j₀, v j₀⟩ := MvPolynomial.eval₂Hom_X' _ _ j₀
    have hxE : ev (MvPolynomial.X j₀) = ξ j₀ := MvPolynomial.eval₂Hom_X' _ _ j₀
    rw [hxD, hxE]
    refine ⟨(show (evD p).fst * ξ j₀ = ev p * ξ j₀ by rw [hp.1]), ?_⟩
    change (evD p).fst * v j₀ + (evD p).snd * ξ j₀ = _
    rw [hp.1, hp.2]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul,
      map_add, map_mul, add_mul, Finset.sum_add_distrib]
    have h1 : (Finset.univ.sum fun j : Fin n =>
        ev p * ev (if j₀ = j then 1 else 0) * v j) = ev p * v j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; rw [if_neg (Ne.symm hj), map_zero, mul_zero, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h2 : (Finset.univ.sum fun j : Fin n =>
        ξ j₀ * ev (MvPolynomial.pderiv j p) * v j) =
        (Finset.univ.sum fun j : Fin n => ev (MvPolynomial.pderiv j p) * v j) * ξ j₀ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, ← h2]
    congr 1; exact Finset.sum_congr rfl fun j _ => by
      rw [show ev (MvPolynomial.X j₀) = ξ j₀ from MvPolynomial.eval₂Hom_X' _ _ j₀]

private lemma exists_invertible_row_submatrix {K n : ℕ} (J : Matrix (Fin K) (Fin n) KC.{u})
    (hinj : ∀ v : Fin n → KC, J.mulVec v = 0 → v = 0) :
    ∃ r : Fin n → Fin K, (Matrix.of fun i j => J (r i) j).det ≠ 0 := by
  let W : Submodule KC (Fin n → KC) := Submodule.span KC (Set.range fun k => J k)
  have hW : W = ⊤ := by
    by_contra hne
    have hex : ∃ w : Fin n → KC, w ∉ W := by
      by_contra hall; apply hne; rw [eq_top_iff]
      intro w _; by_contra hw; exact hall ⟨w, hw⟩
    obtain ⟨w, hw⟩ := hex
    have hnz : Submodule.Quotient.mk (p := W) w ≠ 0 :=
      fun h0 => hw ((Submodule.Quotient.mk_eq_zero W).mp h0)
    obtain ⟨lam, hlam⟩ := exists_nonzero_dual hnz
    let lamV : (Fin n → KC) →ₗ[KC] KC := lam.comp W.mkQ
    let v : Fin n → KC := fun j => lamV (Pi.single j 1)
    have hexpand : ∀ u : Fin n → KC, lamV u = Finset.univ.sum fun j => u j * v j := fun u => by
      have hu : u = Finset.univ.sum fun j => u j • Pi.single j (1 : KC) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hu]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    have hJv : J.mulVec v = 0 := funext fun k => by
      change (Finset.univ.sum fun j => J k j * v j) = 0
      rw [← hexpand (J k)]
      change lam (Submodule.Quotient.mk (p := W) (J k)) = 0
      rw [(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨k, rfl⟩), map_zero]
    have hv0 := hinj v hJv
    apply hlam
    change lamV w = 0
    rw [hexpand w]
    exact Finset.sum_eq_zero fun j _ => by rw [congrFun hv0 j, Pi.zero_apply, mul_zero]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent KC (Set.range fun k : Fin K => J k)
  have htop : Submodule.span KC s = ⊤ := hs_span.trans hW
  have : Finite s := Set.Finite.to_subtype ((Set.finite_range _).subset hs_sub)
  let ftS : Fintype s := Fintype.ofFinite s
  let bS : Module.Basis s KC (Fin n → KC) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe]; exact htop.ge)
  have hcard : Fintype.card s = n := by
    have := bS.mk_eq_rank''
    have hfr : Module.finrank KC (Fin n → KC) = Fintype.card s :=
      Module.finrank_eq_card_basis bS
    rw [Module.finrank_fin_fun] at hfr
    exact hfr.symm
  let eS : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hr_ex : ∀ i : Fin n, ∃ k : Fin K, J k = (eS i).1 := fun i => hs_sub (eS i).2
  choose r hr using hr_ex
  refine ⟨r, ?_⟩
  let M : Matrix (Fin n) (Fin n) KC := Matrix.of fun i j => J (r i) j
  intro hdet
  have hnot : ¬ IsUnit M.det := fun hu => hu.ne_zero hdet
  have hli_r : LinearIndependent KC (fun i : Fin n => M i) := by
    have hfn : (fun i : Fin n => M i) = (fun x : s => x.1) ∘ eS := funext fun i => hr i
    rw [hfn]
    exact hs_li.comp eS eS.injective
  have hMT_inj : Function.Injective M.transpose.mulVecLin := by
    intro c₁ c₂ hc
    have hsub : M.transpose.mulVec (c₁ - c₂) = 0 := by
      change M.transpose.mulVecLin (c₁ - c₂) = 0; rw [map_sub, hc, sub_self]
    have hsum : Finset.univ.sum (fun i : Fin n => (c₁ - c₂) i • M i) = 0 := funext fun j => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have := congrFun hsub j
      change (Finset.univ.sum fun i => M i j * (c₁ - c₂) i) = 0 at this
      simpa only [mul_comm] using this
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hli_r (c₁ - c₂) hsum))
  have hdetT : IsUnit M.transpose.det :=
    (Matrix.isUnit_iff_isUnit_det M.transpose).mp
      (Matrix.mulVec_injective_iff_isUnit.mp hMT_inj)
  rw [Matrix.det_transpose] at hdetT
  exact hnot hdetT

private lemma taylor_first_order {n : ℕ} {R₀ : Type u} [CommRing R₀]
    (mk₀ : MvPolynomial (Fin n) ARing →+* R₀) (φ : ARing →+* KC) (ξ : Fin n → KC)
    (hφ : φ.comp (algebraMap KC ARing) = RingHom.id KC) :
    let ι : ARing →+* R₀ := mk₀.comp MvPolynomial.C
    let ev : MvPolynomial (Fin n) ARing →+* KC := MvPolynomial.eval₂Hom φ ξ
    let evA : MvPolynomial (Fin n) ARing →+* ARing :=
      MvPolynomial.eval₂Hom (RingHom.id ARing) (fun j => algebraMap KC ARing (ξ j))
    let dx : Fin n → R₀ := fun j => mk₀ (MvPolynomial.X j) - ι (algebraMap KC ARing (ξ j))
    let mI : Ideal ARing := RingHom.ker φ
    let qI : Ideal R₀ := Ideal.map ι mI ⊔ Ideal.span (Set.range dx)
    let L : Ideal R₀ := Ideal.map ι mI ⊔ qI ^ 2
    ∀ P : MvPolynomial (Fin n) ARing,
      mk₀ P - ι (evA P) ∈ Ideal.span (Set.range dx) ∧
      mk₀ P - ι (evA P) -
        (Finset.univ.sum fun j => ι (algebraMap KC ARing (ev (MvPolynomial.pderiv j P))) * dx j)
        ∈ L := by
  intro ι ev evA dx mI qI L P
  have hev_evA : ∀ S : MvPolynomial (Fin n) ARing, φ (evA S) = ev S := fun S => by
    induction S using MvPolynomial.induction_on with
    | C a => simp only [evA, ev, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
    | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X s j hs =>
      have hξ : φ (algebraMap KC ARing (ξ j)) = ξ j := RingHom.congr_fun hφ (ξ j)
      simp only [map_mul, hs, evA, ev, MvPolynomial.eval₂Hom_X', hξ]
  have hdx_q : ∀ j : Fin n, dx j ∈ qI := fun j =>
    Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hc1 : mk₀ (MvPolynomial.C a) = ι a := rfl
    have hc2 : evA (MvPolynomial.C a) = a := MvPolynomial.eval₂Hom_C _ _ a
    simp only [hc1, hc2, sub_self, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  | add p₁ p₂ h₁ h₂ =>
    refine ⟨?_, ?_⟩
    · have : mk₀ (p₁ + p₂) - ι (evA (p₁ + p₂)) =
          (mk₀ p₁ - ι (evA p₁)) + (mk₀ p₂ - ι (evA p₂)) := by simp only [map_add]; ring
      rw [this]; exact Ideal.add_mem _ h₁.1 h₂.1
    · have : mk₀ (p₁ + p₂) - ι (evA (p₁ + p₂)) -
          (Finset.univ.sum fun j =>
            ι (algebraMap KC ARing (ev (MvPolynomial.pderiv j (p₁ + p₂)))) * dx j) =
          (mk₀ p₁ - ι (evA p₁) -
            Finset.univ.sum fun j =>
              ι (algebraMap KC ARing (ev (MvPolynomial.pderiv j p₁))) * dx j) +
          (mk₀ p₂ - ι (evA p₂) -
            Finset.univ.sum fun j =>
              ι (algebraMap KC ARing (ev (MvPolynomial.pderiv j p₂))) * dx j) := by
        simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
      rw [this]; exact L.add_mem h₁.2 h₂.2
  | mul_X p j₀ hp =>
    let c₀ : R₀ := ι (algebraMap KC ARing (ξ j₀))
    have hx : mk₀ (MvPolynomial.X j₀) = c₀ + dx j₀ := by dsimp only [dx, c₀]; ring
    have hevA_mul : ι (evA (p * MvPolynomial.X j₀)) = ι (evA p) * c₀ := by
      simp only [map_mul, evA, MvPolynomial.eval₂Hom_X', c₀]
    refine ⟨?_, ?_⟩
    · have hdec : mk₀ (p * MvPolynomial.X j₀) - ι (evA (p * MvPolynomial.X j₀)) =
          c₀ * (mk₀ p - ι (evA p)) + mk₀ p * dx j₀ := by
        rw [map_mul, hx, hevA_mul]; ring
      rw [hdec]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ c₀ hp.1)
        (Ideal.mul_mem_left _ (mk₀ p) (Ideal.subset_span ⟨j₀, rfl⟩))
    · have hsum_eq : (Finset.univ.sum fun j =>
          ι (algebraMap KC ARing (ev (MvPolynomial.pderiv j (p * MvPolynomial.X j₀)))) * dx j) =
          c₀ * (Finset.univ.sum fun j =>
            ι (algebraMap KC ARing (ev (MvPolynomial.pderiv j p))) * dx j) +
          ι (algebraMap KC ARing (ev p)) * dx j₀ := by
        have hterm : ∀ j : Fin n,
            ι (algebraMap KC ARing (ev (MvPolynomial.pderiv j (p * MvPolynomial.X j₀)))) * dx j =
              c₀ * (ι (algebraMap KC ARing (ev (MvPolynomial.pderiv j p))) * dx j) +
              (if j₀ = j then ι (algebraMap KC ARing (ev p)) * dx j else 0) := fun j => by
          rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul,
            map_add, map_mul, map_mul, show ev (MvPolynomial.X j₀) = ξ j₀ from
              MvPolynomial.eval₂Hom_X' _ _ j₀]
          by_cases hjj : j₀ = j
          · subst hjj; simp only [↓reduceIte, map_one, mul_one, map_add, map_mul, c₀]; ring
          · simp only [hjj, ↓reduceIte, map_zero, mul_zero, zero_add, add_zero, c₀]
            rw [map_mul, map_mul]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_eq_single j₀]
        · simp only [↓reduceIte]
        · intro j _ hj; exact if_neg (Ne.symm hj)
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hdec : mk₀ (p * MvPolynomial.X j₀) - ι (evA (p * MvPolynomial.X j₀)) -
          (Finset.univ.sum fun j =>
            ι (algebraMap KC ARing (ev (MvPolynomial.pderiv j (p * MvPolynomial.X j₀)))) * dx j) =
          c₀ * (mk₀ p - ι (evA p) - Finset.univ.sum fun j =>
            ι (algebraMap KC ARing (ev (MvPolynomial.pderiv j p))) * dx j) +
          dx j₀ * ι (evA p - algebraMap KC ARing (ev p)) +
          (mk₀ p - ι (evA p)) * dx j₀ := by
        rw [map_mul, hx, hevA_mul, hsum_eq, map_sub]; ring
      rw [hdec]
      have ht₁ : c₀ * _ ∈ L := L.mul_mem_left c₀ hp.2
      have hm_mem : evA p - algebraMap KC ARing (ev p) ∈ mI := by
        change φ (evA p - algebraMap KC ARing (ev p)) = 0
        have h1 : φ (algebraMap KC ARing (ev p)) = ev p := RingHom.congr_fun hφ (ev p)
        rw [map_sub, hev_evA, h1, sub_self]
      have ht₂ : dx j₀ * ι (evA p - algebraMap KC ARing (ev p)) ∈ L :=
        L.mul_mem_left (dx j₀) (Ideal.mem_sup_left (Ideal.mem_map_of_mem ι hm_mem))
      have ht₃ : (mk₀ p - ι (evA p)) * dx j₀ ∈ L :=
        Ideal.mem_sup_right (by
          rw [sq]; exact Ideal.mul_mem_mul (Ideal.mem_sup_right hp.1) (hdx_q j₀))
      exact L.add_mem (L.add_mem ht₁ ht₂) ht₃

private lemma flat_quot_ideal_le_smul {A B : Type u} [CommRing A] [CommRing B]
    [IsNoetherianRing A] (f : A →+* B) (mI : Ideal A) (mB J : Ideal B)
    (hmB : mB = Ideal.map f mI) (hJ : J ≤ mB)
    [Module A (B ⧸ J)] [Module.Flat A (B ⧸ J)]
    (hsmul : ∀ (a : A) (x : B), a • Ideal.Quotient.mk J x = Ideal.Quotient.mk J (f a * x)) :
    J ≤ mB • J := by
  rcases IsNoetherian.noetherian mI with ⟨sM, hsM⟩
  let eM : Fin sM.card ≃ sM := sM.equivFin.symm
  let mf : Fin sM.card → A := fun l => (eM l).1
  have hmf_mem : ∀ l : Fin sM.card, mf l ∈ mI := fun l => hsM ▸ Ideal.subset_span (eM l).2
  have hmB_sum : ∀ y ∈ mB, ∃ b : Fin sM.card → B,
      y = Finset.univ.sum fun l => f (mf l) * b l := fun y hy => by
    rw [hmB, ← hsM, Ideal.map_span] at hy
    have hset : f '' (sM : Set A) = Set.range (fun l => f (mf l)) := by
      ext z; refine ⟨?_, ?_⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨eM.symm ⟨a, ha⟩, by simp [mf]⟩
      · rintro ⟨l, rfl⟩; exact ⟨mf l, (eM l).2, rfl⟩
    rw [hset] at hy
    refine Submodule.span_induction (p := fun y _ =>
      ∃ b : Fin sM.card → B, y = Finset.univ.sum fun l => f (mf l) * b l) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l₀, rfl⟩; classical exact ⟨fun l => if l = l₀ then 1 else 0, by simp⟩
    · exact ⟨0, by simp⟩
    · rintro _ _ _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
      exact ⟨b₁ + b₂, by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]⟩
    · rintro c _ _ ⟨b, rfl⟩
      refine ⟨fun l => c * b l, ?_⟩
      change c * Finset.univ.sum (fun l => f (mf l) * b l) =
        Finset.univ.sum fun l => f (mf l) * (c * b l)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  intro y hy
  obtain ⟨b, rfl⟩ := hmB_sum y (hJ hy)
  have hrel : (Finset.univ.sum fun l : Fin sM.card =>
      mf l • Ideal.Quotient.mk J (b l)) = 0 := by
    have : (Finset.univ.sum fun l : Fin sM.card => mf l • Ideal.Quotient.mk J (b l)) =
        Ideal.Quotient.mk J (Finset.univ.sum fun l => f (mf l) * b l) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun l _ => hsmul (mf l) (b l)
    rw [this]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  obtain ⟨k, a, c, hbc, hma⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  choose c' hc' using fun t : Fin k => Ideal.Quotient.mk_surjective (c t)
  let d : Fin sM.card → B := fun l => b l - Finset.univ.sum fun t => f (a l t) * c' t
  have hd_mem : ∀ l : Fin sM.card, d l ∈ J := fun l => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; dsimp only [d]; rw [map_sub, map_sum, sub_eq_zero]
    exact (hbc l).trans (Finset.sum_congr rfl fun t _ => by rw [← hc' t, hsmul])
  have hsum_eq : (Finset.univ.sum fun l => f (mf l) * b l) =
      Finset.univ.sum fun l => f (mf l) * d l := by
    have hdiff : (Finset.univ.sum fun l => f (mf l) * b l) -
        (Finset.univ.sum fun l => f (mf l) * d l) =
        Finset.univ.sum fun t => f (Finset.univ.sum fun l => mf l * a l t) * c' t := by
      simp only [d, mul_sub, Finset.sum_sub_distrib, sub_sub_cancel, Finset.mul_sum,
        map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    have h0 : (Finset.univ.sum fun t : Fin k =>
        f (Finset.univ.sum fun l => mf l * a l t) * c' t) = 0 := by
      simp only [hma, map_zero, zero_mul, Finset.sum_const_zero]
    exact sub_eq_zero.mp (hdiff.trans h0)
  rw [hsum_eq, smul_eq_mul]
  refine Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul ?_ (hd_mem l)
  rw [hmB]; exact Ideal.mem_map_of_mem f (hmf_mem l)

private lemma flat_local_ker_eq_bot {A R₀ Q : Type u} [CommRing A] [CommRing R₀] [CommRing Q]
    [IsNoetherianRing A] [IsNoetherianRing R₀]
    (α : A →+* Q) (hflat : α.Flat)
    (ι₀ : A →+* R₀) (π₀ : R₀ →+* Q) (hπ₀_surj : Function.Surjective π₀)
    (hcomm : π₀.comp ι₀ = α) (ψ : Q →+* KC.{u}) (hψ_surj : Function.Surjective ψ)
    (hq₀_le : RingHom.ker (ψ.comp π₀) ≤
      Ideal.map ι₀ (RingHom.ker (ψ.comp α)) ⊔ RingHom.ker (ψ.comp π₀) ^ 2) :
    ∀ x ∈ RingHom.ker π₀, ∃ s : R₀, ψ (π₀ s) ≠ 0 ∧ s * x = 0 := by
  let _ : Algebra A Q := α.toAlgebra
  have _ : Module.Flat A Q := hflat
  let mI : Ideal A := RingHom.ker (ψ.comp α)
  let qQ : Ideal Q := RingHom.ker ψ
  let q₀ : Ideal R₀ := RingHom.ker (ψ.comp π₀)
  have _ : qQ.IsPrime := (RingHom.ker_isMaximal_of_surjective ψ hψ_surj).isPrime
  have _ : q₀.IsPrime :=
    (RingHom.ker_isMaximal_of_surjective (ψ.comp π₀) (hψ_surj.comp hπ₀_surj)).isPrime
  let Bloc : Type u := Localization.AtPrime q₀
  let jB : R₀ →+* Bloc := algebraMap R₀ Bloc
  let mB : Ideal Bloc := IsLocalRing.maximalIdeal Bloc
  have _ : IsNoetherianRing Bloc := IsLocalization.isNoetherianRing q₀.primeCompl Bloc inferInstance
  have hmB_eq : mB = Ideal.map jB q₀ := by
    refine le_antisymm (fun b hb => ?_) ?_
    · obtain ⟨⟨r, s⟩, hbs⟩ := IsLocalization.surj q₀.primeCompl b
      have hr : r ∈ q₀ := by
        by_contra hnr
        have hur : IsUnit (jB r) := IsLocalization.map_units Bloc (⟨r, hnr⟩ : q₀.primeCompl)
        have hub : IsUnit b := isUnit_of_mul_isUnit_left (hbs.symm ▸ hur)
        exact (IsLocalRing.maximalIdeal.isMaximal Bloc).ne_top
          (Ideal.eq_top_of_isUnit_mem mB hb hub)
      have hus : IsUnit (jB s) := IsLocalization.map_units Bloc s
      have hfac : b = ↑hus.unit⁻¹ * jB r := by
        apply hus.mul_left_cancel
        have hsu : jB s * (↑hus.unit⁻¹ : Bloc) = 1 := hus.mul_val_inv
        rw [← mul_assoc, hsu, one_mul, mul_comm, hbs]
      rw [hfac]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem jB hr)
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      by_contra hnu
      have hu : IsUnit (jB r) := IsLocalRing.notMem_maximalIdeal.mp hnu
      obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj q₀.primeCompl (↑hu.unit⁻¹ : Bloc)
      have hmul : jB (r * x) = jB s := by
        have hru : (↑hu.unit⁻¹ : Bloc) * jB r = 1 := hu.val_inv_mul
        calc jB (r * x) = jB x * jB r := by rw [map_mul, mul_comm]
          _ = ((↑hu.unit⁻¹ : Bloc) * jB s) * jB r := by rw [hxs]
          _ = (jB s * (↑hu.unit⁻¹ : Bloc)) * jB r := by ring
          _ = jB s := by rw [mul_assoc, hru, mul_one]
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists q₀.primeCompl Bloc).mp hmul
      have hmem : (t : R₀) * (s : R₀) ∈ q₀ := ht ▸ q₀.mul_mem_left _ (q₀.mul_mem_right x hr)
      exact (q₀.primeCompl.mul_mem t.2 s.2) hmem
  have hmB_sup : mB ≤ Ideal.map (jB.comp ι₀) mI ⊔ mB • mB := by
    rw [smul_eq_mul, ← sq, hmB_eq, Ideal.map_le_iff_le_comap]
    refine hq₀_le.trans fun r hr => ?_
    have hmap : jB r ∈ Ideal.map jB (Ideal.map ι₀ mI ⊔ q₀ ^ 2) := Ideal.mem_map_of_mem jB hr
    rw [Ideal.map_sup, Ideal.map_map, Ideal.map_pow] at hmap
    exact hmap
  have hmB_jac := IsLocalRing.maximalIdeal_le_jacobson (R := Bloc) ⊥
  have hmB_gen : mB = Ideal.map (jB.comp ι₀) mI := by
    have hsup := Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson
      (IsNoetherian.noetherian mB) hmB_jac hmB_sup
    rw [Submodule.bot_smul, sup_bot_eq] at hsup
    refine le_antisymm (le_sup_right.trans hsup.le) (Ideal.map_le_iff_le_comap.mpr fun a ha => ?_)
    have ha' : ι₀ a ∈ q₀ := by
      change ψ (π₀ (ι₀ a)) = 0
      have hc : π₀ (ι₀ a) = α a := RingHom.congr_fun hcomm a
      rw [hc]; exact ha
    rw [hmB_eq]; exact Ideal.mem_map_of_mem jB ha'
  let J₀ : Ideal R₀ := RingHom.ker π₀
  let Jloc : Ideal Bloc := Ideal.map jB J₀
  have hJ₀_le : J₀ ≤ q₀ := fun r hr => by
    change ψ (π₀ r) = 0; have hr' : π₀ r = 0 := hr; rw [hr', map_zero]
  have hJloc_le_mB : Jloc ≤ mB := by rw [hmB_eq]; exact Ideal.map_mono hJ₀_le
  let Qloc : Type u := Localization.AtPrime qQ
  have hto_units : ∀ s : q₀.primeCompl, IsUnit (((algebraMap Q Qloc).comp π₀) s.1) :=
    fun s => IsLocalization.map_units Qloc (⟨π₀ s.1, fun h => s.2 h⟩ : qQ.primeCompl)
  let toQloc₀ : Bloc →+* Qloc := IsLocalization.lift (M := q₀.primeCompl) hto_units
  have hto_eq : ∀ r : R₀, toQloc₀ (jB r) = algebraMap Q Qloc (π₀ r) :=
    fun r => IsLocalization.lift_eq hto_units r
  have hJloc_ker : Jloc ≤ RingHom.ker toQloc₀ := by
    rw [Ideal.map_le_iff_le_comap]; intro r hr
    change toQloc₀ (jB r) = 0; rw [hto_eq]
    have hr' : π₀ r = 0 := hr; rw [hr', map_zero]
  let toQloc : (Bloc ⧸ Jloc) →+* Qloc := Ideal.Quotient.lift Jloc toQloc₀ hJloc_ker
  let fromQloc₀ : Q →+* (Bloc ⧸ Jloc) :=
    { toFun := fun q => Ideal.Quotient.mk Jloc (jB (Classical.choose (hπ₀_surj q)))
      map_one' := by
        have hmem : Classical.choose (hπ₀_surj 1) - 1 ∈ J₀ := by
          change π₀ _ = 0; rw [map_sub, Classical.choose_spec (hπ₀_surj 1), map_one, sub_self]
        have h0 : Ideal.Quotient.mk Jloc (jB (Classical.choose (hπ₀_surj 1) - 1)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem jB hmem)
        rwa [map_sub, map_one, map_sub, map_one, sub_eq_zero] at h0
      map_zero' := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_map_of_mem jB (Classical.choose_spec (hπ₀_surj 0)))
      map_add' := fun q₁ q₂ => by
        have hmem : Classical.choose (hπ₀_surj (q₁ + q₂)) -
            (Classical.choose (hπ₀_surj q₁) + Classical.choose (hπ₀_surj q₂)) ∈ J₀ := by
          change π₀ _ = 0; simp [Classical.choose_spec (hπ₀_surj _)]
        have h0 : Ideal.Quotient.mk Jloc (jB _) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem jB hmem)
        simp only [map_sub, map_add] at h0; exact sub_eq_zero.mp h0
      map_mul' := fun q₁ q₂ => by
        have hmem : Classical.choose (hπ₀_surj (q₁ * q₂)) -
            Classical.choose (hπ₀_surj q₁) * Classical.choose (hπ₀_surj q₂) ∈ J₀ := by
          change π₀ _ = 0; simp [Classical.choose_spec (hπ₀_surj _)]
        have h0 : Ideal.Quotient.mk Jloc (jB _) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem jB hmem)
        simp only [map_sub, map_mul] at h0; exact sub_eq_zero.mp h0 }
  have hfrom_π₀ : ∀ r : R₀, fromQloc₀ (π₀ r) = Ideal.Quotient.mk Jloc (jB r) := fun r => by
    have hmem : Classical.choose (hπ₀_surj (π₀ r)) - r ∈ J₀ := by
      change π₀ _ = 0; rw [map_sub, Classical.choose_spec (hπ₀_surj (π₀ r)), sub_self]
    have h0 : Ideal.Quotient.mk Jloc (jB (Classical.choose (hπ₀_surj (π₀ r)) - r)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem jB hmem)
    simp only [map_sub] at h0; exact sub_eq_zero.mp h0
  have hfrom_units : ∀ s : qQ.primeCompl, IsUnit (fromQloc₀ s.1) := fun s => by
    obtain ⟨r, hr⟩ := hπ₀_surj s.1
    rw [← hr, hfrom_π₀]
    have hnr : r ∈ q₀.primeCompl := fun h => s.2 (by change ψ (π₀ r) = 0 at h; rwa [hr] at h)
    exact (IsLocalization.map_units Bloc ⟨r, hnr⟩).map (Ideal.Quotient.mk Jloc)
  let fromQloc : Qloc →+* (Bloc ⧸ Jloc) := IsLocalization.lift hfrom_units
  have hfrom_to : fromQloc.comp toQloc = RingHom.id (Bloc ⧸ Jloc) := by
    apply Ideal.Quotient.ringHom_ext; apply IsLocalization.ringHom_ext q₀.primeCompl
    ext r; simp only [RingHom.comp_apply, RingHom.id_apply]
    change fromQloc (toQloc₀ (jB r)) = Ideal.Quotient.mk Jloc (jB r)
    rw [hto_eq, IsLocalization.lift_eq, hfrom_π₀]
  have hto_from : toQloc.comp fromQloc = RingHom.id Qloc := by
    apply IsLocalization.ringHom_ext qQ.primeCompl
    ext q; obtain ⟨r, rfl⟩ := hπ₀_surj q
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [IsLocalization.lift_eq, hfrom_π₀]
    change toQloc₀ (jB r) = algebraMap Q Qloc (π₀ r)
    exact hto_eq r
  let _ : Algebra A (Bloc ⧸ Jloc) := ((Ideal.Quotient.mk Jloc).comp (jB.comp ι₀)).toAlgebra
  let eFlat : Qloc ≃ₗ[A] (Bloc ⧸ Jloc) :=
    { fromQloc with
      invFun := toQloc
      left_inv := RingHom.congr_fun hto_from
      right_inv := RingHom.congr_fun hfrom_to
      map_smul' := fun a z => by
        change fromQloc (a • z) = a • fromQloc z
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        have h1 : algebraMap A Qloc a = algebraMap Q Qloc (π₀ (ι₀ a)) :=
          congr_arg (algebraMap Q Qloc) (RingHom.congr_fun hcomm a).symm
        rw [h1, IsLocalization.lift_eq, hfrom_π₀]; rfl }
  have _ : Module.Flat A Qloc := Module.Flat.trans A Q Qloc
  have hflBq : Module.Flat A (Bloc ⧸ Jloc) := Module.Flat.of_linearEquiv eFlat.symm
  have hJloc_smul : Jloc ≤ mB • Jloc :=
    flat_quot_ideal_le_smul (jB.comp ι₀) mI mB Jloc hmB_gen hJloc_le_mB fun _ _ => rfl
  have hJloc_bot : Jloc = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot mB Jloc
      (IsNoetherian.noetherian Jloc) hJloc_smul hmB_jac
  intro x hx
  have h0 : jB x = 0 := by
    have : jB x ∈ Jloc := Ideal.mem_map_of_mem jB hx
    rwa [hJloc_bot, Ideal.mem_bot] at this
  obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff q₀.primeCompl Bloc x).mp h0
  exact ⟨s, hs, hsx⟩

private lemma flat_nakayama_cut {Q : Type u} [CommRing Q] (α : ARing.{u} →+* Q)
    (hflat : α.Flat) (hfp : α.FinitePresentation) (ψ : Q →+* KC)
    (hψ_id : (ψ.comp α).comp (algebraMap KC ARing) = RingHom.id KC)
    (htan : ∀ ψD : Q →+* DualR KC,
      ψD.comp α = DualR.inl.comp (ψ.comp α) → DualR.eps.comp ψD = ψ →
      ψD = DualR.inl.comp ψ) :
    let _ : Algebra ARing.{u} Q := α.toAlgebra
    ∃ (n : ℕ) (π : MvPolynomial (Fin n) ARing →ₐ[ARing] Q)
      (f : Fin n → MvPolynomial (Fin n) ARing) (h : MvPolynomial (Fin n) ARing),
      Function.Surjective π ∧
      (∀ i, π (f i) = 0) ∧
      ψ (π h) ≠ 0 ∧
      (∀ P ∈ RingHom.ker π.toRingHom, h * P ∈ Ideal.span (Set.range f)) ∧
      (Matrix.of fun i j => ψ (π (MvPolynomial.pderiv j (f i)))).det ≠ 0 := by
  let algAQ : Algebra ARing Q := α.toAlgebra
  have hflAQ : Module.Flat ARing Q := hflat
  have hfpAQ : Algebra.FinitePresentation ARing Q := hfp
  obtain ⟨n, π, hπ_surj, hker_fg⟩ := Algebra.FinitePresentation.out (R := ARing) (A := Q)
  rcases hker_fg with ⟨sKer, hsKer⟩
  let K : ℕ := sKer.card
  let eKer : Fin K ≃ sKer := (sKer.equivFinOfCardEq rfl).symm
  let g : Fin K → MvPolynomial (Fin n) ARing := fun k => (eKer k).1
  have hspan_g : Ideal.span (Set.range g) = RingHom.ker π.toRingHom := by
    have hrange : Set.range g = (sKer : Set (MvPolynomial (Fin n) ARing)) := by
      ext P; refine ⟨fun ⟨k, hk⟩ => hk ▸ (eKer k).2, fun hP => ⟨eKer.symm ⟨P, hP⟩, by simp [g]⟩⟩
    rw [hrange, hsKer]
  let φ : ARing →+* KC := ψ.comp α
  let ξ : Fin n → KC := fun j => ψ (π (MvPolynomial.X j))
  let ev : MvPolynomial (Fin n) ARing →+* KC := MvPolynomial.eval₂Hom φ ξ
  have hev_eq : ev = ψ.comp π.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => by simp [ev, ξ])
    simp only [ev, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    change φ a = ψ (π (algebraMap ARing _ a))
    rw [AlgHom.commutes]; rfl
  have hev_g : ∀ k : Fin K, ev (g k) = 0 := fun k => by
    have hgk : g k ∈ RingHom.ker π.toRingHom := hspan_g ▸ Ideal.subset_span ⟨k, rfl⟩
    replace hgk : π.toRingHom (g k) = 0 := hgk
    rw [hev_eq, RingHom.comp_apply, hgk, map_zero]
  let J : Matrix (Fin K) (Fin n) KC := Matrix.of fun k j => ev (MvPolynomial.pderiv j (g k))
  have hJ_inj : ∀ v : Fin n → KC, J.mulVec v = 0 → v = 0 := fun v hv => by
    let evD : MvPolynomial (Fin n) ARing →+* DualR KC :=
      MvPolynomial.eval₂Hom (DualR.inl.comp φ) (fun j => ⟨ξ j, v j⟩)
    have hker_le : RingHom.ker π.toRingHom ≤ RingHom.ker evD := by
      rw [← hspan_g, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      obtain ⟨hfst, hsnd⟩ := dual_eval₂_snd φ ξ v (g k)
      change evD (g k) = 0
      refine DualR.ext (hfst.trans (hev_g k)) (hsnd.trans (congrFun hv k))
    let ψD : Q →+* DualR KC :=
      { toFun := fun q => evD (Classical.choose (hπ_surj q))
        map_one' := by
          have h0 : evD (Classical.choose (hπ_surj 1) - 1) = 0 :=
            hker_le (by
              change π _ = 0; rw [map_sub, Classical.choose_spec (hπ_surj 1), map_one, sub_self])
          rwa [map_sub, map_one, sub_eq_zero] at h0
        map_zero' := hker_le (Classical.choose_spec (hπ_surj 0))
        map_add' := fun q₁ q₂ => by
          have h0 : evD (Classical.choose (hπ_surj (q₁ + q₂)) -
              (Classical.choose (hπ_surj q₁) + Classical.choose (hπ_surj q₂))) = 0 :=
            hker_le (by change π _ = 0; simp [Classical.choose_spec (hπ_surj _)])
          rwa [map_sub, map_add, sub_eq_zero] at h0
        map_mul' := fun q₁ q₂ => by
          have h0 : evD (Classical.choose (hπ_surj (q₁ * q₂)) -
              Classical.choose (hπ_surj q₁) * Classical.choose (hπ_surj q₂)) = 0 :=
            hker_le (by change π _ = 0; simp [Classical.choose_spec (hπ_surj _)])
          rwa [map_sub, map_mul, sub_eq_zero] at h0 }
    have hψD_π : ∀ P, ψD (π P) = evD P := fun P => by
      have h0 : evD (Classical.choose (hπ_surj (π P)) - P) = 0 :=
        hker_le (by change π _ = 0; rw [map_sub, Classical.choose_spec (hπ_surj (π P)), sub_self])
      rwa [map_sub, sub_eq_zero] at h0
    have hψD_α : ψD.comp α = DualR.inl.comp φ := by
      ext a
      have : α a = π (MvPolynomial.C a) := (π.commutes a).symm
      rw [RingHom.comp_apply, this, hψD_π]; exact MvPolynomial.eval₂Hom_C _ _ a
    have hψD_eps : DualR.eps.comp ψD = ψ := by
      ext q; obtain ⟨P, rfl⟩ := hπ_surj q
      exact congrArg ULift.down (show (ψD (π P)).fst = ψ (π P) from by
        rw [hψD_π]; exact (dual_eval₂_snd φ ξ v P).1.trans (RingHom.congr_fun hev_eq P))
    have heq := htan ψD hψD_α hψD_eps
    ext j
    have := congrArg DualR.snd (RingHom.congr_fun heq (π (MvPolynomial.X j)))
    rw [hψD_π] at this
    have hxD : evD (MvPolynomial.X j) = ⟨ξ j, v j⟩ := MvPolynomial.eval₂Hom_X' _ _ j
    rw [hxD] at this; exact congrArg ULift.down this
  obtain ⟨r, hdet⟩ := exists_invertible_row_submatrix J hJ_inj
  let f : Fin n → MvPolynomial (Fin n) ARing := fun i => g (r i)
  let M : Matrix (Fin n) (Fin n) KC := Matrix.of fun i j => ev (MvPolynomial.pderiv j (f i))
  have hM_det : M.det ≠ 0 := hdet
  have hM_unit : IsUnit M.det := Ne.isUnit hM_det
  let I₀ : Ideal (MvPolynomial (Fin n) ARing) := Ideal.span (Set.range f)
  have hI₀_le : I₀ ≤ RingHom.ker π.toRingHom := by
    rw [← hspan_g]; exact Ideal.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨r i, rfl⟩)
  let R₀ : Type u := MvPolynomial (Fin n) ARing ⧸ I₀
  have : IsNoetherianRing (MvPolynomial (Fin n) ARing) := MvPolynomial.isNoetherianRing
  have : IsNoetherianRing R₀ := Ideal.Quotient.isNoetherianRing I₀
  let mk₀ : MvPolynomial (Fin n) ARing →+* R₀ := Ideal.Quotient.mk I₀
  let π₀ : R₀ →+* Q := Ideal.Quotient.lift I₀ π.toRingHom hI₀_le
  have hπ₀_surj : Function.Surjective π₀ := fun q => by
    obtain ⟨P, rfl⟩ := hπ_surj q; exact ⟨mk₀ P, rfl⟩
  let ι₀ : ARing →+* R₀ := mk₀.comp MvPolynomial.C
  let ev₀ : R₀ →+* KC := ψ.comp π₀
  let q₀ : Ideal R₀ := RingHom.ker ev₀
  have hev₀_id : ∀ c : KC, ev₀ (ι₀ (algebraMap KC ARing c)) = c := fun c => by
    have hc : π₀ (ι₀ (algebraMap KC ARing c)) = α (algebraMap KC ARing c) :=
      π.commutes (algebraMap KC ARing c)
    change ψ (π₀ (ι₀ (algebraMap KC ARing c))) = c
    rw [hc]; exact RingHom.congr_fun hψ_id c
  have hev₀_surj : Function.Surjective ev₀ := fun c => ⟨ι₀ (algebraMap KC ARing c), hev₀_id c⟩
  have hq₀_max : q₀.IsMaximal := RingHom.ker_isMaximal_of_surjective ev₀ hev₀_surj
  have : q₀.IsPrime := hq₀_max.isPrime
  let mI : Ideal ARing := RingHom.ker φ
  -- Show `q₀ ≤ Ideal.map ι₀ mI ⊔ q₀ ^ 2` via `taylor_first_order` and `M⁻¹`.
  let dx : Fin n → R₀ := fun j => mk₀ (MvPolynomial.X j) - ι₀ (algebraMap KC ARing (ξ j))
  let evA : MvPolynomial (Fin n) ARing →+* ARing :=
    MvPolynomial.eval₂Hom (RingHom.id ARing) (fun j => algebraMap KC ARing (ξ j))
  have hev_evA : ∀ S : MvPolynomial (Fin n) ARing, φ (evA S) = ev S := fun S => by
    induction S using MvPolynomial.induction_on with
    | C a => simp only [evA, ev, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
    | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X s j hs =>
      have hξ : φ (algebraMap KC ARing (ξ j)) = ξ j := RingHom.congr_fun hψ_id (ξ j)
      simp only [map_mul, hs, evA, ev, MvPolynomial.eval₂Hom_X', hξ]
  have hq₀_eq : q₀ = Ideal.map ι₀ mI ⊔ Ideal.span (Set.range dx) := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro x hx
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hevP : ev P = 0 := by rw [hev_eq]; exact hx
      have hmP : evA P ∈ mI := by change φ (evA P) = 0; rw [hev_evA, hevP]
      have hsub := (taylor_first_order mk₀ φ ξ hψ_id P).1
      have : mk₀ P = ι₀ (evA P) + (mk₀ P - ι₀ (evA P)) := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem ι₀ hmP))
        (Ideal.mem_sup_right hsub)
    · rw [Ideal.map_le_iff_le_comap]; intro a ha
      change ψ (π (MvPolynomial.C a)) = 0
      have hc : π (MvPolynomial.C a) = α a := π.commutes a
      rw [hc]; exact ha
    · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
      change ev₀ (mk₀ (MvPolynomial.X j) - ι₀ (algebraMap KC ARing (ξ j))) = 0
      rw [map_sub]
      have h1 : ev₀ (mk₀ (MvPolynomial.X j)) = ξ j := rfl
      have h2 : ev₀ (ι₀ (algebraMap KC ARing (ξ j))) = ξ j := hev₀_id (ξ j)
      rw [h1, h2, sub_self]
  have hq₀_le : q₀ ≤ Ideal.map ι₀ mI ⊔ q₀ ^ 2 := by
    let L : Ideal R₀ := Ideal.map ι₀ mI ⊔ q₀ ^ 2
    have hMdx : ∀ i : Fin n,
        (Finset.univ.sum fun j => ι₀ (algebraMap KC ARing (M i j)) * dx j) ∈ L := fun i => by
      have htay := (taylor_first_order mk₀ φ ξ hψ_id (f i)).2
      rw [← hq₀_eq] at htay
      have hfi0 : mk₀ (f i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
      have hmfi : ι₀ (evA (f i)) ∈ L := Ideal.mem_sup_left (Ideal.mem_map_of_mem ι₀
        (show φ (evA (f i)) = 0 by rw [hev_evA]; exact hev_g (r i)))
      rw [hfi0, zero_sub] at htay
      have hneg := L.add_mem htay hmfi
      have hsimp : -ι₀ (evA (f i)) -
          (Finset.univ.sum fun j => ι₀ (algebraMap KC ARing (M i j)) * dx j) + ι₀ (evA (f i)) =
          -(Finset.univ.sum fun j => ι₀ (algebraMap KC ARing (M i j)) * dx j) := by ring
      change -ι₀ (evA (f i)) -
          (Finset.univ.sum fun j => ι₀ (algebraMap KC ARing (M i j)) * dx j) +
          ι₀ (evA (f i)) ∈ L at hneg
      rw [hsimp] at hneg
      exact L.neg_mem_iff.mp hneg
    have hinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_unit
    have hdx_L : ∀ j₀ : Fin n, dx j₀ ∈ L := fun j₀ => by
      have hcomb : (Finset.univ.sum fun i =>
          ι₀ (algebraMap KC ARing (M⁻¹ j₀ i)) *
            (Finset.univ.sum fun j => ι₀ (algebraMap KC ARing (M i j)) * dx j)) ∈ L :=
        L.sum_mem fun i _ => L.mul_mem_left _ (hMdx i)
      have heq : (Finset.univ.sum fun i =>
          ι₀ (algebraMap KC ARing (M⁻¹ j₀ i)) *
            (Finset.univ.sum fun j => ι₀ (algebraMap KC ARing (M i j)) * dx j)) = dx j₀ := by
        simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
        rw [Finset.sum_comm]
        have hsum_j : ∀ j : Fin n,
            (Finset.univ.sum fun i =>
              ι₀ (algebraMap KC ARing (M⁻¹ j₀ i * M i j)) * dx j) =
              ι₀ (algebraMap KC ARing ((M⁻¹ * M) j₀ j)) * dx j := fun j => by
          rw [← Finset.sum_mul, ← map_sum, ← map_sum]; rfl
        simp_rw [hsum_j, hinvM, Matrix.one_apply]
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; rw [if_neg (Ne.symm hj), map_zero, map_zero, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rwa [heq] at hcomb
    change q₀ ≤ L
    rw [hq₀_eq]
    refine sup_le le_sup_left (Ideal.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩; exact hdx_L j
  have hkill : ∀ k : Fin K, ∃ hk : MvPolynomial (Fin n) ARing,
      ev hk ≠ 0 ∧ hk * g k ∈ I₀ := fun k => by
    have hgk : mk₀ (g k) ∈ RingHom.ker π₀ :=
      show g k ∈ RingHom.ker π.toRingHom from hspan_g ▸ Ideal.subset_span ⟨k, rfl⟩
    obtain ⟨s, hs, hsg⟩ := flat_local_ker_eq_bot α hflat ι₀ π₀ hπ₀_surj
      (RingHom.ext fun a => π.commutes a) ψ
      (fun c => ⟨α (algebraMap KC ARing c), RingHom.congr_fun hψ_id c⟩) hq₀_le (mk₀ (g k)) hgk
    obtain ⟨hk, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine ⟨hk, ?_, ?_⟩
    · rw [hev_eq]; exact hs
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact hsg
  choose hk hhk_ne hhk_mem using hkill
  let h : MvPolynomial (Fin n) ARing := Finset.univ.prod hk
  refine ⟨n, π, f, h, hπ_surj, fun i => hI₀_le (Ideal.subset_span ⟨i, rfl⟩), ?_, ?_, ?_⟩
  · change (ψ.comp π.toRingHom) h ≠ 0
    rw [← hev_eq]; dsimp only [h]; rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => hhk_ne k
  · intro P hP
    rw [← hspan_g] at hP
    refine Submodule.span_induction (p := fun P _ => h * P ∈ I₀) ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨k, rfl⟩
      have hfac : h = (Finset.univ.erase k).prod hk * hk k := by
        rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ hk (Finset.mem_univ k)).symm
      rw [hfac, mul_assoc]
      exact I₀.mul_mem_left _ (hhk_mem k)
    · rw [mul_zero]; exact I₀.zero_mem
    · intro p₁ p₂ _ _ h₁ h₂; rw [mul_add]; exact I₀.add_mem h₁ h₂
    · intro c p _ hp
      change h * (c * p) ∈ I₀; rw [mul_left_comm]; exact I₀.mul_mem_left c hp
  · have heq : (Matrix.of fun i j => ψ (π (MvPolynomial.pderiv j (f i)))) = M :=
      Matrix.ext fun i j => (RingHom.congr_fun hev_eq (MvPolynomial.pderiv j (f i))).symm
    rw [heq]; exact hM_det

/-! ### Section 8. Euclidean topology on `KC`-points and finite-sheeted covering property -/

private noncomputable def evalOnAffine {Z : Scheme.{u}} {U : Z.Opens} (hU : IsAffineOpen U)
    (p : CPts Z) (hp : p.base pt₀ ∈ U) : Γ(Z, U) →+* KC :=
  Classical.choose (openImm_factor hU p (fun q => specKC_eq_pt₀ q ▸ hp))

private lemma evalOnAffine_spec {Z : Scheme.{u}} {U : Z.Opens} (hU : IsAffineOpen U)
    (p : CPts Z) (hp : p.base pt₀ ∈ U) :
    Spec.map (CommRingCat.ofHom (evalOnAffine hU p hp)) ≫ hU.isoSpec.inv ≫ U.ι = p :=
  (Classical.choose_spec (openImm_factor hU p (fun q => specKC_eq_pt₀ q ▸ hp))).1

private lemma evalOnAffine_eq {Z : Scheme.{u}} {U : Z.Opens} (hU : IsAffineOpen U)
    (p : CPts Z) (hp : p.base pt₀ ∈ U) (φ : Γ(Z, U) →+* KC)
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫ hU.isoSpec.inv ≫ U.ι = p) :
    evalOnAffine hU p hp = φ :=
  ((Classical.choose_spec (openImm_factor hU p (fun q => specKC_eq_pt₀ q ▸ hp))).2 φ hφ).symm

private lemma evalOnAffine_appLE {Z₁ Z₂ : Scheme.{u}} (g : Z₁ ⟶ Z₂)
    {U₂ : Z₂.Opens} (hU₂ : IsAffineOpen U₂) {U₁ : Z₁.Opens} (hU₁ : IsAffineOpen U₁)
    (hsub : U₁ ≤ g ⁻¹ᵁ U₂) (p : CPts Z₁) (hp₁ : p.base pt₀ ∈ U₁) (q : Γ(Z₂, U₂)) :
    evalOnAffine hU₁ p hp₁ (g.appLE U₂ U₁ hsub q) =
      evalOnAffine hU₂ (p ≫ g) (hsub hp₁) q := by
  have hcomm : (hU₁.isoSpec.inv ≫ U₁.ι) ≫ g =
      Spec.map (CommRingCat.ofHom (g.appLE U₂ U₁ hsub).hom) ≫ hU₂.isoSpec.inv ≫ U₂.ι := by
    rw [CommRingCat.ofHom_hom]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec g hU₂ hU₁ hsub).symm
  have hfac : Spec.map (CommRingCat.ofHom
      ((evalOnAffine hU₁ p hp₁).comp (g.appLE U₂ U₁ hsub).hom)) ≫ hU₂.isoSpec.inv ≫ U₂.ι =
      p ≫ g := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← hcomm, ← Category.assoc,
      evalOnAffine_spec]
  exact (RingHom.congr_fun (evalOnAffine_eq hU₂ (p ≫ g) (hsub hp₁) _ hfac) q).symm

private def subBasicCPts (Z : Scheme.{u}) : Set (Set (CPts Z)) :=
  {S | ∃ (U : Z.Opens) (hU : IsAffineOpen U) (q : Γ(Z, U)) (O : Set ℂ),
    IsOpen O ∧ S = {p : CPts Z | ∃ hp : p.base pt₀ ∈ U, kcEquiv (evalOnAffine hU p hp q) ∈ O}}

private noncomputable instance instTopCPts (Z : Scheme.{u}) : TopologicalSpace (CPts Z) :=
  TopologicalSpace.generateFrom (subBasicCPts Z)

private noncomputable instance instTopXCPts : TopologicalSpace XCPts :=
  TopologicalSpace.induced Subtype.val (instTopCPts XObj)

private noncomputable instance instTopBCPts {G' : SchemeGroupoid.{u}}
    (B : GroupoidBibundle rootGroupoid G') : TopologicalSpace (BCPts B) :=
  TopologicalSpace.induced Subtype.val (instTopCPts B.carrier)

private lemma isOpen_affineCPts {Z : Scheme.{u}} {U : Z.Opens} (hU : IsAffineOpen U)
    (q : Γ(Z, U)) {O : Set ℂ} (hO : IsOpen O) :
    IsOpen {p : CPts Z | ∃ hp : p.base pt₀ ∈ U, kcEquiv (evalOnAffine hU p hp q) ∈ O} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, hU, q, O, hO, rfl⟩

private lemma isOpen_memAffineCPts {Z : Scheme.{u}} {U : Z.Opens} (hU : IsAffineOpen U) :
    IsOpen {p : CPts Z | p.base pt₀ ∈ U} := by
  have heq : {p : CPts Z | p.base pt₀ ∈ U} =
      {p : CPts Z | ∃ hp : p.base pt₀ ∈ U,
        kcEquiv (evalOnAffine hU p hp 0) ∈ (Set.univ : Set ℂ)} := by
    ext p; simp
  rw [heq]; exact isOpen_affineCPts hU 0 isOpen_univ

private lemma continuous_cpts_map {Z₁ Z₂ : Scheme.{u}} (g : Z₁ ⟶ Z₂) :
    Continuous (fun p : CPts Z₁ => p ≫ g) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨U₂, hU₂, q₂, O, hO, rfl⟩
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨hp₂, hval⟩
  have hmem : p.base pt₀ ∈ g ⁻¹ᵁ U₂ := hp₂
  obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hp₁, hsub⟩ :=
    Z₁.isBasis_affineOpens.exists_subset_of_mem_open hmem (g ⁻¹ᵁ U₂).2
  have hsub' : U₁ ≤ g ⁻¹ᵁ U₂ := hsub
  refine ⟨{p' | ∃ hp' : p'.base pt₀ ∈ U₁,
      kcEquiv (evalOnAffine hU₁ p' hp' (g.appLE U₂ U₁ hsub' q₂)) ∈ O},
    ?_, isOpen_affineCPts hU₁ _ hO, ⟨hp₁, ?_⟩⟩
  · rintro p' ⟨hp', hv'⟩
    refine ⟨hsub' hp', ?_⟩
    rwa [← evalOnAffine_appLE g hU₂ hU₁ hsub' p' hp' q₂]
  · rwa [evalOnAffine_appLE g hU₂ hU₁ hsub' p hp₁ q₂]

private lemma continuous_bProj {G' : SchemeGroupoid.{u}}
    (B : GroupoidBibundle rootGroupoid G') : Continuous (bProj B) :=
  continuous_induced_rng.mpr ((continuous_cpts_map B.p₁).comp continuous_subtype_val)

private lemma continuous_τMap {G' : SchemeGroupoid.{u}}
    (B : GroupoidBibundle rootGroupoid G') : Continuous (τMap B) :=
  continuous_induced_rng.mpr ((continuous_cpts_map (τMor B)).comp continuous_subtype_val)

private lemma evalOnAffine_spec_top {Q : Type u} [CommRing Q] (p : CPts (Spec (.of Q)))
    (q : Q) :
    evalOnAffine (isAffineOpen_top (Spec (.of Q))) p trivial
      ((Scheme.ΓSpecIso (.of Q)).inv.hom q) = specRingHom p q := by
  let hT := isAffineOpen_top (Spec (.of Q))
  let ψ := specRingHom p
  let φ : Γ(Spec (.of Q), ⊤) →+* KC := ψ.comp (Scheme.ΓSpecIso (.of Q)).hom.hom
  have hfac : Spec.map (CommRingCat.ofHom φ) ≫ hT.isoSpec.inv ≫
      (⊤ : (Spec (.of Q)).Opens).ι = p := by
    have hfrom : hT.isoSpec.inv ≫ (⊤ : (Spec (.of Q)).Opens).ι =
        (Spec (.of Q)).isoSpec.inv := IsAffineOpen.fromSpec_top
    have hiso : (Spec (.of Q)).isoSpec.inv ≫ (Spec (.of Q)).toSpecΓ = 𝟙 _ :=
      (Spec (.of Q)).isoSpec.inv_hom_id
    rw [hfrom, ← cancel_mono (Spec (.of Q)).toSpecΓ]
    have hlhs : (Spec.map (CommRingCat.ofHom φ) ≫ (Spec (.of Q)).isoSpec.inv) ≫
        (Spec (.of Q)).toSpecΓ = Spec.map (CommRingCat.ofHom φ) := by
      rw [Category.assoc, hiso]; exact Category.comp_id _
    rw [hlhs]
    have hφ_eq : CommRingCat.ofHom φ =
        (Scheme.ΓSpecIso (.of Q)).hom ≫ CommRingCat.ofHom ψ := rfl
    have h3 : (Spec (.of Q)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of Q)).inv = 𝟙 _ := by
      simpa only [ofSpecHom, toSpecHom, Scheme.Hom.id_appTop, Category.comp_id,
        CommRingCat.ofHom_hom] using ofSpecHom_toSpecHom (𝟙 (Spec (.of Q)))
    rw [← cancel_mono (Spec.map (Scheme.ΓSpecIso (.of Q)).inv), hφ_eq, Spec.map_comp,
      Category.assoc, ← Spec.map_comp, (Scheme.ΓSpecIso (.of Q)).inv_hom_id, Spec.map_id,
      Category.comp_id, Category.assoc, h3, Category.comp_id]
    exact spec_map_specRingHom p
  rw [evalOnAffine_eq hT p trivial φ hfac]
  dsimp only [φ, RingHom.comp_apply]
  exact congrArg ψ (congrArg (fun k : CommRingCat.of Q ⟶ CommRingCat.of Q => k.hom q)
    (Scheme.ΓSpecIso (.of Q)).inv_hom_id)

private lemma continuous_spec_eval {Q : Type u} [CommRing Q] (q : Q) :
    Continuous (fun p : CPts (Spec (.of Q)) => kcEquiv (specRingHom p q)) := by
  refine continuous_def.mpr fun O hO => ?_
  have heq : (fun p : CPts (Spec (.of Q)) => kcEquiv (specRingHom p q)) ⁻¹' O =
      {p | ∃ hp : p.base pt₀ ∈ (⊤ : (Spec (.of Q)).Opens),
        kcEquiv (evalOnAffine (isAffineOpen_top _) p hp
          ((Scheme.ΓSpecIso (.of Q)).inv.hom q)) ∈ O} := by
    ext p
    change kcEquiv (specRingHom p q) ∈ O ↔ ∃ hp, kcEquiv (evalOnAffine _ p hp _) ∈ O
    exact ⟨fun h => ⟨trivial, (evalOnAffine_spec_top p q).symm ▸ h⟩,
      fun ⟨_, h⟩ => (evalOnAffine_spec_top p q) ▸ h⟩
  rw [heq]; exact isOpen_affineCPts (isAffineOpen_top _) _ hO

/-- Opens in `CPts (Spec Q)` are generated by the evaluations `p ↦ kcEquiv (specRingHom p q)`. -/
private lemma spec_cpts_nhds {Q : Type u} [CommRing Q] {S : Set (CPts (Spec (.of Q)))}
    (hS : IsOpen S) {p : CPts (Spec (.of Q))} (hp : p ∈ S) :
    ∃ (m : ℕ) (q : Fin m → Q) (O : Fin m → Set ℂ),
      (∀ i, IsOpen (O i)) ∧
      (∀ i, kcEquiv (specRingHom p (q i)) ∈ O i) ∧
      {p' : CPts (Spec (.of Q)) | ∀ i, kcEquiv (specRingHom p' (q i)) ∈ O i} ⊆ S := by
  -- Suffices to show each subbasic open containing `p` contains a finite evaluation open!
  have hsub : ∀ T ∈ subBasicCPts (Spec (.of Q)), p ∈ T →
      ∃ T' : Set (CPts (Spec (.of Q))),
        (∃ (m : ℕ) (q : Fin m → Q) (O : Fin m → Set ℂ),
          (∀ i, IsOpen (O i)) ∧
          T' = {p' | ∀ i, kcEquiv (specRingHom p' (q i)) ∈ O i}) ∧
        p ∈ T' ∧ T' ⊆ T := by
    rintro _ ⟨V, hV, s, O, hO, rfl⟩ ⟨hpV, hval⟩
    obtain ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, hpt, htV⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hpV V.2
    let W : (Spec (.of Q)).Opens := ⟨(PrimeSpectrum.basicOpen t).1, (PrimeSpectrum.basicOpen t).2⟩
    have hW : IsAffineOpen W := isAffineOpen_spec_basicOpen t
    have htV' : W ≤ V := htV
    let sW : Γ(Spec (.of Q), W) := (Spec (.of Q)).presheaf.map (homOfLE htV').op s
    let _ : Algebra Q Γ(Spec (.of Q), W) :=
      (((Spec (.of Q)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom.comp
        (Scheme.ΓSpecIso (.of Q)).inv.hom).toAlgebra
    have : IsLocalization.Away t Γ(Spec (.of Q), W) := spec_basicOpen_away t
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hak⟩ := IsLocalization.surj (Submonoid.powers t) sW
    have heval_W : ∀ (p' : CPts (Spec (.of Q))) (ht' : specRingHom p' t ≠ 0),
        ∃ hpW : p'.base pt₀ ∈ W,
          evalOnAffine hV p' (htV' hpW) s = specRingHom p' a * (specRingHom p' t ^ k)⁻¹ := by
      intro p' ht'
      have hpW : p'.base pt₀ ∈ W := by
        have hp_eq := (spec_map_specRingHom p').symm
        rw [hp_eq]; exact ht'
      refine ⟨hpW, ?_⟩
      have hres : evalOnAffine hV p' (htV' hpW) s = evalOnAffine hW p' hpW sW :=
        (evalOnAffine_appLE (𝟙 (Spec (.of Q))) hV hW htV' p' hpW s).symm
      have halg : ∀ r : Q, evalOnAffine hW p' hpW (algebraMap Q Γ(Spec (.of Q), W) r) =
          specRingHom p' r := fun r => by
        have hr : algebraMap Q Γ(Spec (.of Q), W) r =
            (𝟙 (Spec (.of Q)) : Spec (.of Q) ⟶ Spec (.of Q)).appLE ⊤ W le_top
              ((Scheme.ΓSpecIso (.of Q)).inv.hom r) := rfl
        rw [hr, evalOnAffine_appLE (𝟙 _) (isAffineOpen_top _) hW le_top p' hpW,
          Category.comp_id, evalOnAffine_spec_top]
      have hmul := congrArg (evalOnAffine hW p' hpW) hak
      have hmt : (algebraMap Q Γ(Spec (.of Q), W)) (t ^ k) =
          (algebraMap Q Γ(Spec (.of Q), W) t) ^ k := map_pow _ t k
      have hmul' : evalOnAffine hW p' hpW sW *
          evalOnAffine hW p' hpW (algebraMap Q Γ(Spec (.of Q), W) (t ^ k)) =
          evalOnAffine hW p' hpW (algebraMap Q Γ(Spec (.of Q), W) a) := by
        rw [← map_mul]; exact hmul
      rw [hmt, map_pow, halg t, halg a] at hmul'
      rw [hres]
      have hne : specRingHom p' t ^ k ≠ 0 := pow_ne_zero k ht'
      calc evalOnAffine hW p' hpW sW
          = (evalOnAffine hW p' hpW sW * specRingHom p' t ^ k) * (specRingHom p' t ^ k)⁻¹ :=
              (mul_inv_cancel_right₀ hne _).symm
        _ = specRingHom p' a * (specRingHom p' t ^ k)⁻¹ := by rw [hmul']
    have hpt_ne : specRingHom p t ≠ 0 := by
      have hp_eq := (spec_map_specRingHom p).symm
      rw [hp_eq] at hpt; exact hpt
    have hdiv_cont : ContinuousAt (fun z : ℂ × ℂ => z.1 * (z.2 ^ k)⁻¹)
        (kcEquiv (specRingHom p a), kcEquiv (specRingHom p t)) := by
      refine continuousAt_fst.mul (ContinuousAt.inv₀ (continuousAt_snd.pow k) ?_)
      refine pow_ne_zero k fun h0 =>
        hpt_ne (kcEquiv.injective (h0.trans (kcEquiv.{u}.map_zero).symm))
    have hmem_p : kcEquiv (specRingHom p a) * (kcEquiv (specRingHom p t) ^ k)⁻¹ ∈ O := by
      obtain ⟨_, heq⟩ := heval_W p hpt_ne
      rwa [heq, map_mul, map_inv₀, map_pow] at hval
    have hexO : ∃ (O₁ O₂ : Set ℂ), IsOpen O₁ ∧ IsOpen O₂ ∧
        kcEquiv (specRingHom p a) ∈ O₁ ∧ kcEquiv (specRingHom p t) ∈ O₂ ∧
        O₁ ×ˢ O₂ ⊆ (fun z : ℂ × ℂ => z.1 * (z.2 ^ k)⁻¹) ⁻¹' O := by
      have hnhds : (fun z : ℂ × ℂ => z.1 * (z.2 ^ k)⁻¹) ⁻¹' O ∈
          nhds (kcEquiv (specRingHom p a), kcEquiv (specRingHom p t)) :=
        hdiv_cont.preimage_mem_nhds (hO.mem_nhds hmem_p)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
      obtain ⟨A₁, hA₁, A₂, hA₂, hsubA⟩ := hnhds
      obtain ⟨O₁, hO₁A, hO₁, hp₁⟩ := mem_nhds_iff.mp hA₁
      obtain ⟨O₂, hO₂A, hO₂, hp₂⟩ := mem_nhds_iff.mp hA₂
      exact ⟨O₁, O₂, hO₁, hO₂, hp₁, hp₂, (Set.prod_mono hO₁A hO₂A).trans hsubA⟩
    obtain ⟨O₁, O₂, hO₁, hO₂, hp₁, hp₂, hprod⟩ := hexO
    let O₂' : Set ℂ := O₂ ∩ {(0 : ℂ)}ᶜ
    have hO₂' : IsOpen O₂' := hO₂.inter isClosed_singleton.isOpen_compl
    have hp₂' : kcEquiv (specRingHom p t) ∈ O₂' :=
      ⟨hp₂, fun h0 => hpt_ne (kcEquiv.injective (h0.trans (kcEquiv.{u}.map_zero).symm))⟩
    refine ⟨{p' | ∀ i : Fin 2, kcEquiv (specRingHom p' (![a, t] i)) ∈ (![O₁, O₂'] i)},
      ⟨2, ![a, t], ![O₁, O₂'],
        fun i => by fin_cases i <;> [exact hO₁; exact hO₂'], rfl⟩,
      fun i => by fin_cases i <;> [exact hp₁; exact hp₂'], ?_⟩
    intro p' hp'
    have h₁ : kcEquiv (specRingHom p' a) ∈ O₁ := hp' 0
    have h₂ : kcEquiv (specRingHom p' t) ∈ O₂' := hp' 1
    have ht' : specRingHom p' t ≠ 0 :=
      fun h0 => h₂.2 (Set.mem_singleton_iff.mpr (by rw [h0, map_zero]))
    obtain ⟨hpW, heq⟩ := heval_W p' ht'
    refine ⟨htV' hpW, ?_⟩
    rw [heq, map_mul, map_inv₀, map_pow]
    exact hprod (Set.mk_mem_prod h₁ h₂.1)
  -- Extend from subbasic opens to all opens in `generateFrom`.
  let P : Set (CPts (Spec (.of Q))) → Prop := fun U =>
    p ∈ U → ∃ (m : ℕ) (q : Fin m → Q) (O : Fin m → Set ℂ),
      (∀ i, IsOpen (O i)) ∧ (∀ i, kcEquiv (specRingHom p (q i)) ∈ O i) ∧
      {p' | ∀ i, kcEquiv (specRingHom p' (q i)) ∈ O i} ⊆ U
  have hgen : P S := by
    refine TopologicalSpace.GenerateOpen.rec (motive := fun U _ => P U) ?_ ?_ ?_ ?_ hS
    · intro U hU hpU
      obtain ⟨_, ⟨m, q, O, hO, rfl⟩, hpT, hTU⟩ := hsub U hU hpU
      exact ⟨m, q, O, hO, hpT, hTU⟩
    · intro _
      exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, Set.subset_univ _⟩
    · intro U₁ U₂ _ _ h₁ h₂ ⟨hp₁, hp₂⟩
      obtain ⟨m₁, q₁, O₁, hO₁, hpO₁, hs₁⟩ := h₁ hp₁
      obtain ⟨m₂, q₂, O₂, hO₂, hpO₂, hs₂⟩ := h₂ hp₂
      refine ⟨m₁ + m₂, Fin.append q₁ q₂, Fin.append O₁ O₂,
        fun i => Fin.addCases (motive := fun i => IsOpen (Fin.append O₁ O₂ i))
          (fun j => by simpa using hO₁ j) (fun j => by simpa using hO₂ j) i,
        fun i => Fin.addCases (motive := fun i =>
          kcEquiv (specRingHom p (Fin.append q₁ q₂ i)) ∈ Fin.append O₁ O₂ i)
          (fun j => by simp [hpO₁ j]) (fun j => by simp [hpO₂ j]) i,
        fun p' hp' => ⟨hs₁ fun j => by simpa using hp' (Fin.castAdd m₂ j),
          hs₂ fun j => by simpa using hp' (Fin.natAdd m₁ j)⟩⟩
    · intro Us _ ih hpU
      obtain ⟨U, hUUs, hpU'⟩ := Set.mem_sUnion.mp hpU
      obtain ⟨m, q, O, hO, hpO, hs⟩ := ih U hUUs hpU'
      exact ⟨m, q, O, hO, hpO, hs.trans (Set.subset_sUnion_of_mem hUUs)⟩
  exact hgen hp

private lemma isOpenMap_affine_cpts {Z : Scheme.{u}} {U : Z.Opens} (hU : IsAffineOpen U) :
    IsOpenMap (fun p : CPts (Spec (.of Γ(Z, U))) => p ≫ hU.isoSpec.inv ≫ U.ι) := by
  let u : Spec (.of Γ(Z, U)) ⟶ Z := hU.isoSpec.inv ≫ U.ι
  have : IsOpenImmersion u := IsOpenImmersion.comp hU.isoSpec.inv U.ι
  intro S hS
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨p, hpS, rfl⟩
  obtain ⟨m, q, O, hO, hpO, hsub⟩ := spec_cpts_nhds hS hpS
  let T : Set (CPts Z) :=
    {z | z.base pt₀ ∈ U} ∩
      ⋂ i : Fin m, {z | ∃ hz : z.base pt₀ ∈ U, kcEquiv (evalOnAffine hU z hz (q i)) ∈ O i}
  have hT_open : IsOpen T :=
    (isOpen_memAffineCPts hU).inter
      (isOpen_iInter_of_finite fun i => isOpen_affineCPts hU (q i) (hO i))
  have hev_p : ∀ (p' : CPts (Spec (.of Γ(Z, U)))),
      ∃ hz : (p' ≫ u).base pt₀ ∈ U, evalOnAffine hU (p' ≫ u) hz = specRingHom p' := fun p' => by
    have hz : (p' ≫ u).base pt₀ ∈ U := (hU.isoSpec.inv.base (p'.base pt₀)).2
    refine ⟨hz, evalOnAffine_eq hU (p' ≫ u) hz (specRingHom p') ?_⟩
    change Spec.map (CommRingCat.ofHom (specRingHom p')) ≫ u = p' ≫ u
    rw [spec_map_specRingHom]
  refine ⟨T, ?_, hT_open, ?_⟩
  · rintro z ⟨hzU, hzi⟩
    let p' : CPts (Spec (.of Γ(Z, U))) := Spec.map (CommRingCat.ofHom (evalOnAffine hU z hzU))
    have hp'u : p' ≫ u = z := evalOnAffine_spec hU z hzU
    refine ⟨p', hsub fun i => ?_, hp'u⟩
    rw [specRingHom_specMap]
    obtain ⟨_, hmem⟩ := Set.mem_iInter.mp hzi i
    exact hmem
  · obtain ⟨hz, heq⟩ := hev_p p
    exact ⟨hz, Set.mem_iInter.mpr fun i => ⟨hz, by rw [heq]; exact hpO i⟩⟩

private lemma continuous_xCoord : Continuous xCoord := by
  refine Continuous.prodMk ((continuous_spec_eval aW).comp continuous_subtype_val)
    (Continuous.prodMk ((continuous_spec_eval aY).comp continuous_subtype_val)
      ((continuous_spec_eval aZ).comp continuous_subtype_val))

private lemma continuous_mkXPt_of {T : Type*} [TopologicalSpace T]
    (fw fy fz : T → ℂ) (hfw : Continuous fw) (hfy : Continuous fy) (hfz : Continuous fz)
    (hrel : ∀ t, (fw t) ^ 2 * fy t = fz t * (1 - fz t)) :
    Continuous (fun t => mkXPt (fw t) (fy t) (fz t) (hrel t)) := by
  refine continuous_induced_rng.mpr ?_
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, Filter.tendsto_def]
  intro S hS
  obtain ⟨S₀, hS₀_sub, hS₀_open, ht₀S₀⟩ := mem_nhds_iff.mp hS
  obtain ⟨m, q, O, hO, hpO, hq_sub⟩ := spec_cpts_nhds hS₀_open ht₀S₀
  have hcont_q : ∀ a : ARing, Continuous (fun t =>
      kcEquiv (specRingHom (mkXPt (fw t) (fy t) (fz t) (hrel t)).1 a)) := fun a => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction P using MvPolynomial.induction_on with
    | C c =>
      have hfn : (fun t : T => kcEquiv (specRingHom (mkXPt (fw t) (fy t) (fz t) (hrel t)).1
          (Ideal.Quotient.mk aIdeal (MvPolynomial.C c)))) = fun _ => kcEquiv c := by
        ext t
        have hc : Ideal.Quotient.mk aIdeal (MvPolynomial.C c) = algebraMap KC ARing c := rfl
        rw [hc]
        exact congrArg kcEquiv (RingHom.congr_fun (mkXPt (fw t) (fy t) (fz t) (hrel t)).2 c)
      rw [hfn]; exact continuous_const
    | add p₁ p₂ h₁ h₂ =>
      have hfn : (fun t : T => kcEquiv (specRingHom (mkXPt (fw t) (fy t) (fz t) (hrel t)).1
          (Ideal.Quotient.mk aIdeal (p₁ + p₂)))) = fun t =>
          kcEquiv (specRingHom (mkXPt (fw t) (fy t) (fz t) (hrel t)).1
            (Ideal.Quotient.mk aIdeal p₁)) +
          kcEquiv (specRingHom (mkXPt (fw t) (fy t) (fz t) (hrel t)).1
            (Ideal.Quotient.mk aIdeal p₂)) := by
        ext t; exact map_add (kcEquiv.toRingHom.comp
          ((specRingHom (mkXPt (fw t) (fy t) (fz t) (hrel t)).1).comp
            (Ideal.Quotient.mk aIdeal))) p₁ p₂
      rw [hfn]; exact h₁.add h₂
    | mul_X p j hp =>
      have hfn : (fun t : T => kcEquiv (specRingHom (mkXPt (fw t) (fy t) (fz t) (hrel t)).1
          (Ideal.Quotient.mk aIdeal (p * MvPolynomial.X j)))) = fun t =>
          kcEquiv (specRingHom (mkXPt (fw t) (fy t) (fz t) (hrel t)).1
            (Ideal.Quotient.mk aIdeal p)) *
          kcEquiv (specRingHom (mkXPt (fw t) (fy t) (fz t) (hrel t)).1
            (Ideal.Quotient.mk aIdeal (MvPolynomial.X j))) := by
        ext t; exact map_mul (kcEquiv.toRingHom.comp
          ((specRingHom (mkXPt (fw t) (fy t) (fz t) (hrel t)).1).comp
            (Ideal.Quotient.mk aIdeal))) p (MvPolynomial.X j)
      rw [hfn]; refine hp.mul ?_
      fin_cases j
      · exact (funext fun t => congrArg Prod.fst
          (xCoord_mkXPt (fw t) (fy t) (fz t) (hrel t))).symm ▸ hfw
      · exact (funext fun t => congrArg (fun r => r.2.1)
          (xCoord_mkXPt (fw t) (fy t) (fz t) (hrel t))).symm ▸ hfy
      · exact (funext fun t => congrArg (fun r => r.2.2)
          (xCoord_mkXPt (fw t) (fy t) (fz t) (hrel t))).symm ▸ hfz
  have hopen : IsOpen (⋂ i : Fin m,
      (fun t => kcEquiv (specRingHom (mkXPt (fw t) (fy t) (fz t) (hrel t)).1 (q i))) ⁻¹' O i) :=
    isOpen_iInter_of_finite fun i => (hO i).preimage (hcont_q (q i))
  refine Filter.mem_of_superset (hopen.mem_nhds (Set.mem_iInter.mpr hpO)) fun t ht => ?_
  exact hS₀_sub (hq_sub fun i => Set.mem_iInter.mp ht i)

private lemma isOpen_xCoord_preimage {O : Set (ℂ × ℂ × ℂ)} (hO : IsOpen O) :
    IsOpen (xCoord ⁻¹' O) := hO.preimage continuous_xCoord

/-- Hausdorff separation of distinct points in the same `bProj`-fiber (no separatedness on `S`). -/
private lemma bibundle_fiber_separated {S Y : Scheme.{u}} {πY : Y ⟶ S} {H : GroupScheme S}
    {a : GroupSchemeAction H πY} {G' : SchemeGroupoid.{u}}
    (hH : IsFiniteLocallyFree H.π) (hact : IsActionGroupoid H πY a G')
    (B : GroupoidBibundle rootGroupoid G') {p₁ p₂ : BCPts B}
    (hfib : bProj B p₁ = bProj B p₂) (hne : p₁ ≠ p₂) :
    ∃ O₁ O₂ : Set (BCPts B), IsOpen O₁ ∧ IsOpen O₂ ∧ p₁ ∈ O₁ ∧ p₂ ∈ O₂ ∧ Disjoint O₁ O₂ := by
  obtain ⟨qS, ηH, hη_π, _, hη_diag, hη_bij⟩ := bibundle_right_division hact B
  have hp₁₂ : p₁.1 ≫ B.p₁ = p₂.1 ≫ B.p₁ := congrArg Subtype.val hfib
  have hne₁ : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
  let s₀ : S := (p₁.1 ≫ qS).base pt₀
  obtain ⟨U_S, hs₀, hUS, _⟩ := hH.2 s₀
  have : IsAffineHom H.π := hH.1
  let V_H : H.carrier.Opens := H.π ⁻¹ᵁ U_S
  have hVH : IsAffineOpen V_H := hUS.preimage H.π
  let g₁₂ : CPts H.carrier := pullback.lift p₁.1 p₂.1 hp₁₂ ≫ ηH
  let g₁₁ : CPts H.carrier := p₁.1 ≫ qS ≫ H.one
  have hg_ne : g₁₂ ≠ g₁₁ := fun heq => by
    have heq' : pullback.lift p₁.1 p₂.1 hp₁₂ ≫ ηH = pullback.lift p₁.1 p₁.1 rfl ≫ ηH :=
      heq.trans (hη_diag p₁.1).symm
    have := (hη_bij p₁.1).1 (a₁ := ⟨p₂.1, hp₁₂.symm⟩) (a₂ := ⟨p₁.1, rfl⟩) (Subtype.ext heq')
    exact hne₁ (congrArg Subtype.val this).symm
  have hg₁₂_V : g₁₂.base pt₀ ∈ V_H := by
    change (g₁₂ ≫ H.π).base pt₀ ∈ U_S
    dsimp only [g₁₂]; rw [Category.assoc, hη_π, pullback.lift_fst_assoc]; exact hs₀
  have hg₁₁_V : g₁₁.base pt₀ ∈ V_H := by
    change (g₁₁ ≫ H.π).base pt₀ ∈ U_S
    dsimp only [g₁₁]; rw [Category.assoc, Category.assoc, H.one_π, Category.comp_id]; exact hs₀
  have hex_e : ∃ e : Γ(H.carrier, V_H),
      evalOnAffine hVH g₁₂ hg₁₂_V e ≠ evalOnAffine hVH g₁₁ hg₁₁_V e := by
    by_contra hall
    have heq : evalOnAffine hVH g₁₂ hg₁₂_V = evalOnAffine hVH g₁₁ hg₁₁_V := by
      apply RingHom.ext; intro e; by_contra h; exact hall ⟨e, h⟩
    apply hg_ne
    rw [← evalOnAffine_spec hVH g₁₂ hg₁₂_V, ← evalOnAffine_spec hVH g₁₁ hg₁₁_V, heq]
  obtain ⟨e, he_ne⟩ := hex_e
  let z₁₂ : ℂ := kcEquiv (evalOnAffine hVH g₁₂ hg₁₂_V e)
  let z₁₁ : ℂ := kcEquiv (evalOnAffine hVH g₁₁ hg₁₁_V e)
  have hz_ne : z₁₂ ≠ z₁₁ := fun h => he_ne (kcEquiv.injective h)
  -- Pick affine opens U₁ around p₁ and U₂ around p₂ in B.carrier, and form Spec (Q₁ ⊗[ARing] Q₂).
  obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hp₁U, -⟩ :=
    B.carrier.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (p₁.1.base pt₀)) isOpen_univ
  obtain ⟨_, ⟨U₂, hU₂, rfl⟩, hp₂U, -⟩ :=
    B.carrier.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (p₂.1.base pt₀)) isOpen_univ
  let Q₁ : Type u := Γ(B.carrier, U₁)
  let Q₂ : Type u := Γ(B.carrier, U₂)
  let u₁ : Spec (.of Q₁) ⟶ B.carrier := hU₁.isoSpec.inv ≫ Scheme.Opens.ι U₁
  let u₂ : Spec (.of Q₂) ⟶ B.carrier := hU₂.isoSpec.inv ≫ Scheme.Opens.ι U₂
  let α₁ : ARing →+* Q₁ := specRingHom (u₁ ≫ B.p₁)
  let α₂ : ARing →+* Q₂ := specRingHom (u₂ ≫ B.p₁)
  let alg₁ : Algebra ARing Q₁ := α₁.toAlgebra
  let alg₂ : Algebra ARing Q₂ := α₂.toAlgebra
  let T₁₂ : Type u := TensorProduct ARing Q₁ Q₂
  let p₁' : B.carrier ⟶ XObj := B.p₁
  have hcp₁ : ∀ {R₀ : Type u} [CommRing R₀] (φ₀ : Q₁ →+* R₀),
      (Spec.map (CommRingCat.ofHom φ₀) ≫ u₁) ≫ p₁' =
        Spec.map (CommRingCat.ofHom (φ₀.comp α₁)) := fun φ₀ => by
    rw [Category.assoc, ← spec_map_specRingHom (u₁ ≫ p₁'), ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
  have hcp₂ : ∀ {R₀ : Type u} [CommRing R₀] (φ₀ : Q₂ →+* R₀),
      (Spec.map (CommRingCat.ofHom φ₀) ≫ u₂) ≫ p₁' =
        Spec.map (CommRingCat.ofHom (φ₀.comp α₂)) := fun φ₀ => by
    rw [Category.assoc, ← spec_map_specRingHom (u₂ ≫ p₁'), ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
  have hpair_cond : ∀ {R₀ : Type u} [CommRing R₀] (φ₁ : Q₁ →+* R₀) (φ₂ : Q₂ →+* R₀),
      φ₁.comp α₁ = φ₂.comp α₂ →
      (Spec.map (CommRingCat.ofHom φ₁) ≫ u₁) ≫ B.p₁ =
        (Spec.map (CommRingCat.ofHom φ₂) ≫ u₂) ≫ B.p₁ := fun φ₁ φ₂ hc => by
    change _ ≫ p₁' = _ ≫ p₁'
    rw [hcp₁, hcp₂, hc]
  let i₁ : Q₁ →+* T₁₂ := Algebra.TensorProduct.includeLeftRingHom
  let i₂ : Q₂ →+* T₁₂ :=
    (Algebra.TensorProduct.includeRight (R := ARing) (A := Q₁) (B := Q₂)).toRingHom
  have hi_comm : i₁.comp α₁ = i₂.comp α₂ := by
    ext r
    have h1 : i₁ (α₁ r) = (r • (1 : Q₁)) ⊗ₜ[ARing] (1 : Q₂) := by
      change (α₁ r) ⊗ₜ[ARing] (1 : Q₂) = (α₁ r * 1) ⊗ₜ[ARing] (1 : Q₂); rw [mul_one]
    have h2 : i₂ (α₂ r) = (1 : Q₁) ⊗ₜ[ARing] (r • (1 : Q₂)) := by
      change (1 : Q₁) ⊗ₜ[ARing] (α₂ r) = (1 : Q₁) ⊗ₜ[ARing] (α₂ r * 1); rw [mul_one]
    rw [RingHom.comp_apply, RingHom.comp_apply, h1, h2, TensorProduct.smul_tmul]
  let ι₁₂ : Spec (.of T₁₂) ⟶ pullback B.p₁ B.p₁ :=
    pullback.lift (Spec.map (CommRingCat.ofHom i₁) ≫ u₁) (Spec.map (CommRingCat.ofHom i₂) ≫ u₂)
      (hpair_cond i₁ i₂ hi_comm)
  let pairHom : ∀ (ψ₁ : Q₁ →+* KC) (ψ₂ : Q₂ →+* KC), ψ₁.comp α₁ = ψ₂.comp α₂ → (T₁₂ →+* KC) :=
    fun ψ₁ ψ₂ h => by
      let algK : Algebra ARing KC := (ψ₁.comp α₁).toAlgebra
      let a₁ : Q₁ →ₐ[ARing] KC := { ψ₁ with commutes' := fun _ => rfl }
      let a₂ : Q₂ →ₐ[ARing] KC := { ψ₂ with commutes' := fun r => (RingHom.congr_fun h r).symm }
      exact (Algebra.TensorProduct.lift a₁ a₂ fun _ _ => Commute.all _ _).toRingHom
  have hpair_lift : ∀ (ψ₁ : Q₁ →+* KC) (ψ₂ : Q₂ →+* KC) (hc : ψ₁.comp α₁ = ψ₂.comp α₂),
      Spec.map (CommRingCat.ofHom (pairHom ψ₁ ψ₂ hc)) ≫ ι₁₂ =
        pullback.lift (Spec.map (CommRingCat.ofHom ψ₁) ≫ u₁)
          (Spec.map (CommRingCat.ofHom ψ₂) ≫ u₂)
          (hpair_cond ψ₁ ψ₂ hc) := fun ψ₁ ψ₂ hc => by
    apply pullback.hom_ext
    · dsimp only [ι₁₂]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      have : (pairHom ψ₁ ψ₂ hc).comp i₁ = ψ₁ := by
        apply RingHom.ext; intro q; change ψ₁ q * ψ₂ 1 = ψ₁ q; rw [map_one, mul_one]
      rw [this]
    · dsimp only [ι₁₂]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      have : (pairHom ψ₁ ψ₂ hc).comp i₂ = ψ₂ := by
        apply RingHom.ext; intro q; change ψ₁ 1 * ψ₂ q = ψ₂ q; rw [map_one, one_mul]
      rw [this]
  -- Also define the bilinear evaluation on ALL pairs `(c₁, c₂) : CPts (Spec Q₁) × CPts (Spec Q₂)`.
  -- Even cleaner: build a `ℂ`-valued continuous function directly for any `ξ : T₁₂` by choosing
  -- a finite sum representation `ξ = ∑_l q1_l ⊗ₜ q2_l`!
  have hex_cont_T : ∀ ξ : T₁₂, ∃ F : CPts (Spec (.of Q₁)) × CPts (Spec (.of Q₂)) → ℂ,
      Continuous F ∧ ∀ (c₁ : CPts (Spec (.of Q₁))) (c₂ : CPts (Spec (.of Q₂)))
        (hc : (specRingHom c₁).comp α₁ = (specRingHom c₂).comp α₂),
        F (c₁, c₂) = kcEquiv (pairHom (specRingHom c₁) (specRingHom c₂) hc ξ) := fun ξ => by
    refine TensorProduct.induction_on ξ ⟨fun _ => 0, continuous_const, fun _ _ _ => by simp⟩
      (fun q₁ q₂ => ⟨fun pr => kcEquiv (specRingHom pr.1 q₁) * kcEquiv (specRingHom pr.2 q₂),
        ((continuous_spec_eval q₁).comp continuous_fst).mul
          ((continuous_spec_eval q₂).comp continuous_snd),
        fun c₁ c₂ hc => by
          have : pairHom (specRingHom c₁) (specRingHom c₂) hc (q₁ ⊗ₜ[ARing] q₂) =
              specRingHom c₁ q₁ * specRingHom c₂ q₂ := rfl
          rw [this, map_mul]⟩)
      (fun ξ₁ ξ₂ ⟨F₁, hF₁, he₁⟩ ⟨F₂, hF₂, he₂⟩ =>
        ⟨fun pr => F₁ pr + F₂ pr, hF₁.add hF₂, fun c₁ c₂ hc => by
          change F₁ (c₁, c₂) + F₂ (c₁, c₂) = _; rw [map_add, map_add, he₁ c₁ c₂ hc, he₂ c₁ c₂ hc]⟩)
  let ψ₁₀ : Q₁ →+* KC := evalOnAffine hU₁ p₁.1 hp₁U
  let ψ₂₀ : Q₂ →+* KC := evalOnAffine hU₂ p₂.1 hp₂U
  have hc₀ : ψ₁₀.comp α₁ = ψ₂₀.comp α₂ := by
    have : Spec.map (CommRingCat.ofHom (ψ₁₀.comp α₁)) =
        Spec.map (CommRingCat.ofHom (ψ₂₀.comp α₂)) := by
      rw [← hcp₁ ψ₁₀, ← hcp₂ ψ₂₀, evalOnAffine_spec hU₁ p₁.1 hp₁U,
        evalOnAffine_spec hU₂ p₂.1 hp₂U]
      exact hp₁₂
    simpa only [specRingHom_specMap] using congrArg specRingHom this
  let p₁₂ : CPts (Spec (.of T₁₂)) := Spec.map (CommRingCat.ofHom (pairHom ψ₁₀ ψ₂₀ hc₀))
  have hp₁₂_η : p₁₂ ≫ ι₁₂ ≫ ηH = g₁₂ := by
    rw [← Category.assoc, hpair_lift ψ₁₀ ψ₂₀ hc₀]
    dsimp only [g₁₂]; congr 1
    apply pullback.hom_ext
    · simp only [pullback.lift_fst]; exact evalOnAffine_spec hU₁ p₁.1 hp₁U
    · simp only [pullback.lift_snd]; exact evalOnAffine_spec hU₂ p₂.1 hp₂U
  have hp₁₂_mem : p₁₂.base pt₀ ∈ (ι₁₂ ≫ ηH) ⁻¹ᵁ V_H := by
    change (p₁₂ ≫ ι₁₂ ≫ ηH).base pt₀ ∈ V_H; rw [hp₁₂_η]; exact hg₁₂_V
  obtain ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, hpt, ht_sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp₁₂_mem ((ι₁₂ ≫ ηH) ⁻¹ᵁ V_H).2
  let W : (Spec (.of T₁₂)).Opens := ⟨(PrimeSpectrum.basicOpen t).1, (PrimeSpectrum.basicOpen t).2⟩
  have hW : IsAffineOpen W := isAffineOpen_spec_basicOpen t
  have ht_sub' : W ≤ (ι₁₂ ≫ ηH) ⁻¹ᵁ V_H := ht_sub
  let eW : Γ(Spec (.of T₁₂), W) := (ι₁₂ ≫ ηH).appLE V_H W ht_sub' e
  let _ : Algebra T₁₂ Γ(Spec (.of T₁₂), W) :=
    (((Spec (.of T₁₂)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom.comp
      (Scheme.ΓSpecIso (.of T₁₂)).inv.hom).toAlgebra
  have : IsLocalization.Away t Γ(Spec (.of T₁₂), W) := spec_basicOpen_away t
  obtain ⟨⟨aT, ⟨_, k, rfl⟩⟩, hak⟩ := IsLocalization.surj (Submonoid.powers t) eW
  obtain ⟨Fa, hFa_cont, hFa_eq⟩ := hex_cont_T aT
  obtain ⟨Ft, hFt_cont, hFt_eq⟩ := hex_cont_T t
  have heval_pair : ∀ (c₁ : CPts (Spec (.of Q₁))) (c₂ : CPts (Spec (.of Q₂)))
      (hc : (specRingHom c₁).comp α₁ = (specRingHom c₂).comp α₂),
      Ft (c₁, c₂) ≠ 0 →
      ∃ hgV : (pullback.lift (c₁ ≫ u₁) (c₂ ≫ u₂) (by
          have h0 := hpair_cond (specRingHom c₁) (specRingHom c₂) hc
          rwa [spec_map_specRingHom, spec_map_specRingHom] at h0) ≫ ηH).base pt₀ ∈ V_H,
        kcEquiv (evalOnAffine hVH _ hgV e) = Fa (c₁, c₂) * (Ft (c₁, c₂) ^ k)⁻¹ := by
    intro c₁ c₂ hc hFt_ne
    let pT : CPts (Spec (.of T₁₂)) :=
      Spec.map (CommRingCat.ofHom (pairHom (specRingHom c₁) (specRingHom c₂) hc))
    have ht_ne : pairHom (specRingHom c₁) (specRingHom c₂) hc t ≠ 0 :=
      fun h0 => hFt_ne (by rw [hFt_eq c₁ c₂ hc, h0, map_zero])
    have hpTW : pT.base pt₀ ∈ W := ht_ne
    have hcond_c : (c₁ ≫ u₁) ≫ B.p₁ = (c₂ ≫ u₂) ≫ B.p₁ := by
      have h0 := hpair_cond (specRingHom c₁) (specRingHom c₂) hc
      rwa [spec_map_specRingHom, spec_map_specRingHom] at h0
    have hpT_g : pT ≫ ι₁₂ ≫ ηH = pullback.lift (c₁ ≫ u₁) (c₂ ≫ u₂) hcond_c ≫ ηH := by
      rw [← Category.assoc, hpair_lift (specRingHom c₁) (specRingHom c₂) hc]; congr 1
      apply pullback.hom_ext
      · simp only [pullback.lift_fst, spec_map_specRingHom]
      · simp only [pullback.lift_snd, spec_map_specRingHom]
    have hgV : (pullback.lift (c₁ ≫ u₁) (c₂ ≫ u₂) hcond_c ≫ ηH).base pt₀ ∈ V_H := by
      rw [← hpT_g]; exact ht_sub' hpTW
    refine ⟨hgV, ?_⟩
    have hev1 : evalOnAffine hVH (pT ≫ ι₁₂ ≫ ηH) (ht_sub' hpTW) e =
        evalOnAffine hW pT hpTW eW :=
      (evalOnAffine_appLE (ι₁₂ ≫ ηH) hVH hW ht_sub' pT hpTW e).symm
    have halg : ∀ ξ : T₁₂, evalOnAffine hW pT hpTW (algebraMap T₁₂ Γ(Spec (.of T₁₂), W) ξ) =
        pairHom (specRingHom c₁) (specRingHom c₂) hc ξ := fun ξ => by
      have hξ : algebraMap T₁₂ Γ(Spec (.of T₁₂), W) ξ =
          (𝟙 (Spec (.of T₁₂)) : Spec (.of T₁₂) ⟶ Spec (.of T₁₂)).appLE ⊤ W le_top
            ((Scheme.ΓSpecIso (.of T₁₂)).inv.hom ξ) := rfl
      rw [hξ, evalOnAffine_appLE (𝟙 _) (isAffineOpen_top _) hW le_top pT hpTW,
        Category.comp_id, evalOnAffine_spec_top, specRingHom_specMap]
    have hmul := congrArg (evalOnAffine hW pT hpTW) hak
    have hmt : (algebraMap T₁₂ Γ(Spec (.of T₁₂), W)) (t ^ k) =
        (algebraMap T₁₂ Γ(Spec (.of T₁₂), W) t) ^ k := map_pow _ t k
    have hmul' : evalOnAffine hW pT hpTW eW *
        evalOnAffine hW pT hpTW (algebraMap T₁₂ Γ(Spec (.of T₁₂), W) (t ^ k)) =
        evalOnAffine hW pT hpTW (algebraMap T₁₂ Γ(Spec (.of T₁₂), W) aT) := by
      rw [← map_mul]; exact hmul
    rw [hmt, map_pow, halg t, halg aT] at hmul'
    have heW_eq : evalOnAffine hW pT hpTW eW =
        pairHom (specRingHom c₁) (specRingHom c₂) hc aT *
          (pairHom (specRingHom c₁) (specRingHom c₂) hc t ^ k)⁻¹ := by
      have hne : pairHom (specRingHom c₁) (specRingHom c₂) hc t ^ k ≠ 0 := pow_ne_zero k ht_ne
      calc evalOnAffine hW pT hpTW eW
          = (evalOnAffine hW pT hpTW eW *
              pairHom (specRingHom c₁) (specRingHom c₂) hc t ^ k) *
              (pairHom (specRingHom c₁) (specRingHom c₂) hc t ^ k)⁻¹ :=
            (mul_inv_cancel_right₀ hne _).symm
        _ = _ := by rw [hmul']
    have hcongr : evalOnAffine hVH (pullback.lift (c₁ ≫ u₁) (c₂ ≫ u₂) hcond_c ≫ ηH) hgV e =
        evalOnAffine hVH (pT ≫ ι₁₂ ≫ ηH) (ht_sub' hpTW) e :=
      congrArg (fun r => r e) (evalOnAffine_eq hVH
        (pullback.lift (c₁ ≫ u₁) (c₂ ≫ u₂) hcond_c ≫ ηH) hgV
        (evalOnAffine hVH (pT ≫ ι₁₂ ≫ ηH) (ht_sub' hpTW))
        (by rw [← hpT_g]; exact evalOnAffine_spec hVH (pT ≫ ι₁₂ ≫ ηH) (ht_sub' hpTW)))
    rw [hcongr, hev1, heW_eq, map_mul, map_inv₀, map_pow, hFa_eq c₁ c₂ hc, hFt_eq c₁ c₂ hc]
  let c₁₀ : CPts (Spec (.of Q₁)) := Spec.map (CommRingCat.ofHom ψ₁₀)
  let c₂₀ : CPts (Spec (.of Q₂)) := Spec.map (CommRingCat.ofHom ψ₂₀)
  have hc₁₂₀ : (specRingHom c₁₀).comp α₁ = (specRingHom c₂₀).comp α₂ := by
    simpa only [c₁₀, c₂₀, specRingHom_specMap] using hc₀
  have hFt₀ : Ft (c₁₀, c₂₀) ≠ 0 := by
    rw [hFt_eq c₁₀ c₂₀ hc₁₂₀]
    have ht0 : pairHom ψ₁₀ ψ₂₀ hc₀ t ≠ 0 := hpt
    intro h0
    apply ht0
    have hpe : pairHom ψ₁₀ ψ₂₀ hc₀ t = pairHom (specRingHom c₁₀) (specRingHom c₂₀) hc₁₂₀ t := by
      congr 2 <;> simp [c₁₀, c₂₀, specRingHom_specMap]
    exact hpe.trans (kcEquiv.injective (h0.trans (kcEquiv.{u}.map_zero).symm))
  have hval₀ : Fa (c₁₀, c₂₀) * (Ft (c₁₀, c₂₀) ^ k)⁻¹ = z₁₂ := by
    have hcond₀ : (c₁₀ ≫ u₁) ≫ B.p₁ = (c₂₀ ≫ u₂) ≫ B.p₁ := by
      have h0 := hpair_cond (specRingHom c₁₀) (specRingHom c₂₀) hc₁₂₀
      rwa [spec_map_specRingHom, spec_map_specRingHom] at h0
    obtain ⟨hgV, heq⟩ := heval_pair c₁₀ c₂₀ hc₁₂₀ hFt₀
    rw [← heq]; dsimp only [z₁₂]
    have hge : pullback.lift (c₁₀ ≫ u₁) (c₂₀ ≫ u₂) hcond₀ ≫ ηH = g₁₂ := by
      dsimp only [g₁₂]; congr 1
      apply pullback.hom_ext
      · simp only [pullback.lift_fst]; exact evalOnAffine_spec hU₁ p₁.1 hp₁U
      · simp only [pullback.lift_snd]; exact evalOnAffine_spec hU₂ p₂.1 hp₂U
    have hre := evalOnAffine_eq hVH (pullback.lift (c₁₀ ≫ u₁) (c₂₀ ≫ u₂) hcond₀ ≫ ηH) hgV
      (evalOnAffine hVH g₁₂ hg₁₂_V) (by rw [hge]; exact evalOnAffine_spec hVH g₁₂ hg₁₂_V)
    rw [hre]
  let δ : ℝ := dist z₁₂ z₁₁ / 2
  have hδ : 0 < δ := half_pos (dist_pos.mpr hz_ne)
  let G : CPts (Spec (.of Q₁)) × CPts (Spec (.of Q₂)) → ℂ :=
    fun pr => Fa pr * (Ft pr ^ k)⁻¹
  have hG_cont : ContinuousAt G (c₁₀, c₂₀) :=
    hFa_cont.continuousAt.mul (ContinuousAt.inv₀ (hFt_cont.continuousAt.pow k) (pow_ne_zero k hFt₀))
  have hnhds : G ⁻¹' Metric.ball z₁₂ δ ∩ Ft ⁻¹' {(0 : ℂ)}ᶜ ∈ nhds (c₁₀, c₂₀) :=
    Filter.inter_mem (hG_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by
      change dist (Fa (c₁₀, c₂₀) * (Ft (c₁₀, c₂₀) ^ k)⁻¹) z₁₂ < δ
      rw [hval₀, dist_self]; exact hδ)))
      (hFt_cont.continuousAt.preimage_mem_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds hFt₀))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  rcases hnhds with ⟨A₁, hA₁, A₂, hA₂, hsubA⟩
  obtain ⟨W₁, hW₁A, hW₁_open, hc₁W⟩ := mem_nhds_iff.mp hA₁
  obtain ⟨W₂, hW₂A, hW₂_open, hc₂W⟩ := mem_nhds_iff.mp hA₂
  let D₁ : Set (CPts B.carrier) :=
    (fun c : CPts (Spec (.of Q₁)) => c ≫ u₁) '' W₁ ∩
    ((fun z : CPts B.carrier => z ≫ qS ≫ H.one) ⁻¹'
      {g : CPts H.carrier | ∃ hg : g.base pt₀ ∈ V_H,
        kcEquiv (evalOnAffine hVH g hg e) ∈ Metric.ball z₁₁ δ})
  let D₂ : Set (CPts B.carrier) := (fun c : CPts (Spec (.of Q₂)) => c ≫ u₂) '' W₂
  have hD₁_open : IsOpen D₁ :=
    (isOpenMap_affine_cpts hU₁ W₁ hW₁_open).inter
      ((isOpen_affineCPts hVH e Metric.isOpen_ball).preimage (continuous_cpts_map (qS ≫ H.one)))
  have hD₂_open : IsOpen D₂ := isOpenMap_affine_cpts hU₂ W₂ hW₂_open
  have hp₁D : p₁.1 ∈ D₁ :=
    ⟨⟨c₁₀, hc₁W, evalOnAffine_spec hU₁ p₁.1 hp₁U⟩,
      ⟨hg₁₁_V, by change dist z₁₁ z₁₁ < δ; rw [dist_self]; exact hδ⟩⟩
  have hp₂D : p₂.1 ∈ D₂ := ⟨c₂₀, hc₂W, evalOnAffine_spec hU₂ p₂.1 hp₂U⟩
  refine ⟨Subtype.val ⁻¹' D₁, Subtype.val ⁻¹' D₂, hD₁_open.preimage continuous_subtype_val,
    hD₂_open.preimage continuous_subtype_val, hp₁D, hp₂D, Set.disjoint_left.mpr ?_⟩
  intro p' hp'D₁ hp'D₂
  obtain ⟨⟨c₁, hc₁, hc₁_eq⟩, hp'1⟩ : p'.1 ∈ D₁ := hp'D₁
  obtain ⟨c₂, hc₂, hc₂_eq⟩ : p'.1 ∈ D₂ := hp'D₂
  obtain ⟨hg'V, hball₁⟩ := hp'1
  have hc' : (specRingHom c₁).comp α₁ = (specRingHom c₂).comp α₂ := by
    have : Spec.map (CommRingCat.ofHom ((specRingHom c₁).comp α₁)) =
        Spec.map (CommRingCat.ofHom ((specRingHom c₂).comp α₂)) := by
      have he1 : c₁ ≫ u₁ = p'.1 := hc₁_eq
      have he2 : c₂ ≫ u₂ = p'.1 := hc₂_eq
      rw [← hcp₁ (specRingHom c₁), ← hcp₂ (specRingHom c₂),
        spec_map_specRingHom, spec_map_specRingHom, he1, he2]
    simpa only [specRingHom_specMap] using congrArg specRingHom this
  have hmemA := hsubA (Set.mk_mem_prod (hW₁A hc₁) (hW₂A hc₂))
  obtain ⟨hgV₂, heq₂⟩ := heval_pair c₁ c₂ hc' hmemA.2
  have hball₂ : dist (kcEquiv (evalOnAffine hVH _ hgV₂ e)) z₁₂ < δ := by
    rw [heq₂]; exact hmemA.1
  have hcond' : (c₁ ≫ u₁) ≫ B.p₁ = (c₂ ≫ u₂) ≫ B.p₁ := by
    have h0 := hpair_cond (specRingHom c₁) (specRingHom c₂) hc'
    rwa [spec_map_specRingHom, spec_map_specRingHom] at h0
  have hdiag_eq : pullback.lift (c₁ ≫ u₁) (c₂ ≫ u₂) hcond' ≫ ηH = p'.1 ≫ qS ≫ H.one := by
    rw [← hη_diag p'.1]; congr 1
    have he1 : c₁ ≫ u₁ = p'.1 := hc₁_eq
    have he2 : c₂ ≫ u₂ = p'.1 := hc₂_eq
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, he1]
    · simp only [pullback.lift_snd, he2]
  have hz_eq : kcEquiv (evalOnAffine hVH _ hgV₂ e) =
      kcEquiv (evalOnAffine hVH (p'.1 ≫ qS ≫ H.one) hg'V e) := by
    have hre := evalOnAffine_eq hVH (pullback.lift (c₁ ≫ u₁) (c₂ ≫ u₂) hcond' ≫ ηH) hgV₂
      (evalOnAffine hVH (p'.1 ≫ qS ≫ H.one) hg'V)
      (by rw [hdiag_eq]; exact evalOnAffine_spec hVH (p'.1 ≫ qS ≫ H.one) hg'V)
    rw [hre]
  let z' : ℂ := kcEquiv (evalOnAffine hVH (p'.1 ≫ qS ≫ H.one) hg'V e)
  have hd₁ : dist z' z₁₁ < δ := hball₁
  have hd₂ : dist z₁₂ z' < δ := by
    rw [dist_comm]
    change dist (kcEquiv (evalOnAffine hVH (p'.1 ≫ qS ≫ H.one) hg'V e)) z₁₂ < δ
    rw [← hz_eq]; exact hball₂
  have htri : dist z₁₂ z₁₁ ≤ dist z₁₂ z' + dist z' z₁₁ := dist_triangle z₁₂ z' z₁₁
  have hsum : dist z₁₂ z' + dist z' z₁₁ < dist z₁₂ z₁₁ := by
    have : δ + δ = dist z₁₂ z₁₁ := add_halves _
    linarith
  linarith

/-- Strict Fréchet differentiability of any multivariate polynomial over `ℂ`. -/
private lemma mvPoly_hasStrictFDerivAt {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (a : Fin m → ℂ) :
    let projC : Fin m → (Fin m → ℂ) →L[ℂ] ℂ :=
      fun j => ContinuousLinearMap.proj (R := ℂ) j
    HasStrictFDerivAt (fun x : Fin m → ℂ => MvPolynomial.eval x P)
      (Finset.univ.sum fun j : Fin m =>
        MvPolynomial.eval a (MvPolynomial.pderiv j P) • projC j) a := by
  intro projC
  have hproj : ∀ j : Fin m, HasStrictFDerivAt (fun x : Fin m → ℂ => x j) (projC j) a :=
    fun j => hasStrictFDerivAt_apply j a
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfn : (fun x : Fin m → ℂ => MvPolynomial.eval x (MvPolynomial.C c)) = fun _ => c := by
      ext x; exact MvPolynomial.eval_C c
    have hd : (Finset.univ.sum fun j : Fin m =>
        MvPolynomial.eval a (MvPolynomial.pderiv j (MvPolynomial.C c)) • projC j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : MvPolynomial.eval a (MvPolynomial.pderiv j (MvPolynomial.C c)) = 0 := by
        rw [MvPolynomial.pderiv_C, map_zero]
      rw [h0]; exact zero_smul ℂ (projC j)
    rw [hfn, hd]; exact hasStrictFDerivAt_const c a
  | add p₁ p₂ h₁ h₂ =>
    have hfn : (fun x : Fin m → ℂ => MvPolynomial.eval x (p₁ + p₂)) =
        fun x => MvPolynomial.eval x p₁ + MvPolynomial.eval x p₂ := by ext x; exact map_add _ _ _
    have hd : (Finset.univ.sum fun j : Fin m =>
        MvPolynomial.eval a (MvPolynomial.pderiv j (p₁ + p₂)) • projC j) =
        (Finset.univ.sum fun j => MvPolynomial.eval a (MvPolynomial.pderiv j p₁) • projC j) +
        (Finset.univ.sum fun j => MvPolynomial.eval a (MvPolynomial.pderiv j p₂) • projC j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, map_add]; ext v; simp only [add_apply, smul_apply, smul_eq_mul, add_mul]
    rw [hfn, hd]; exact h₁.add h₂
  | mul_X p j₀ hp =>
    have hfn : (fun x : Fin m → ℂ => MvPolynomial.eval x (p * MvPolynomial.X j₀)) =
        fun x => MvPolynomial.eval x p * x j₀ := by ext x; simp
    have hmul := hp.mul (hproj j₀)
    rw [hfn]
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, sum_apply, projC, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    rw [mul_comm (a j₀)]
    have hterm : ∀ j : Fin m,
        MvPolynomial.eval a (MvPolynomial.pderiv j (p * MvPolynomial.X j₀)) * v j =
          MvPolynomial.eval a (MvPolynomial.pderiv j p) * v j * a j₀ +
          (if j₀ = j then MvPolynomial.eval a p * v j else 0) := fun j => by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul,
        map_add, map_mul, map_mul, MvPolynomial.eval_X]
      by_cases hjj : j₀ = j
      · simp only [hjj, ↓reduceIte, map_one, mul_one]; ring
      · simp only [hjj, ↓reduceIte, map_zero, mul_zero, add_zero]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm]; congr 1
    rw [Finset.sum_eq_single j₀]
    · simp only [↓reduceIte]
    · intro j _ hj; exact if_neg (Ne.symm hj)
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Lift `P : MvPolynomial (Fin n) ARing` to a polynomial `MvPolynomial (Fin (3 + n)) ℂ`. -/
private noncomputable def liftAC (n : ℕ) (a : ARing) : MvPolynomial (Fin (3 + n)) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C (fun k : Fin 3 => MvPolynomial.X (Fin.castAdd n k))
    (MvPolynomial.map kcEquiv.toRingHom (Classical.choose (Ideal.Quotient.mk_surjective a)))

private lemma liftAC_eval {n : ℕ} (a : ARing) (φ : ARing →+* KC)
    (hφ : φ.comp (algebraMap KC ARing) = RingHom.id KC) (z : Fin n → ℂ) :
    MvPolynomial.eval (Fin.append ![kcEquiv (φ aW), kcEquiv (φ aY), kcEquiv (φ aZ)] z)
      (liftAC n a) = kcEquiv (φ a) := by
  let pt : Fin (3 + n) → ℂ := Fin.append ![kcEquiv (φ aW), kcEquiv (φ aY), kcEquiv (φ aZ)] z
  let Qa := Classical.choose (Ideal.Quotient.mk_surjective a)
  have hQa : Ideal.Quotient.mk aIdeal Qa = a :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective a)
  change MvPolynomial.eval pt (MvPolynomial.eval₂ MvPolynomial.C
    (fun k : Fin 3 => MvPolynomial.X (Fin.castAdd n k))
    (MvPolynomial.map kcEquiv.toRingHom Qa)) = kcEquiv (φ a)
  rw [← hQa]
  induction Qa using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.map_C, RingEquiv.toRingHom_eq_coe, MvPolynomial.eval₂_C,
      MvPolynomial.eval_C]
    exact congrArg kcEquiv (RingHom.congr_fun hφ c).symm
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add (MvPolynomial.map kcEquiv.toRingHom), MvPolynomial.eval₂_add, map_add, h₁, h₂]
    exact (map_add (kcEquiv.toRingHom.comp (φ.comp (Ideal.Quotient.mk aIdeal))) q₁ q₂).symm
  | mul_X q k hq =>
    rw [map_mul (MvPolynomial.map kcEquiv.toRingHom), MvPolynomial.eval₂_mul, map_mul, hq,
      MvPolynomial.map_X, MvPolynomial.eval₂_X, MvPolynomial.eval_X]
    have hmulA : kcEquiv (φ (Ideal.Quotient.mk aIdeal (q * MvPolynomial.X k))) =
        kcEquiv (φ (Ideal.Quotient.mk aIdeal q)) *
          kcEquiv (φ (Ideal.Quotient.mk aIdeal (MvPolynomial.X k))) :=
      map_mul (kcEquiv.toRingHom.comp (φ.comp (Ideal.Quotient.mk aIdeal))) q (MvPolynomial.X k)
    rw [hmulA]
    congr 1; fin_cases k <;> rfl

private lemma liftAC_pderiv_natAdd {n : ℕ} (a : ARing) (j : Fin n) :
    MvPolynomial.pderiv (Fin.natAdd 3 j) (liftAC n a) = 0 := by
  let Qc : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.map kcEquiv.toRingHom (Classical.choose (Ideal.Quotient.mk_surjective a))
  change MvPolynomial.pderiv (Fin.natAdd 3 j)
    (MvPolynomial.eval₂ MvPolynomial.C (fun k : Fin 3 => MvPolynomial.X (Fin.castAdd n k)) Qc) = 0
  induction Qc using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂_C, MvPolynomial.pderiv_C]
  | add q₁ q₂ h₁ h₂ => simp only [MvPolynomial.eval₂_add, map_add, h₁, h₂, add_zero]
  | mul_X q k hq =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Derivation.leibniz, hq, smul_zero, add_zero,
      MvPolynomial.pderiv_X, Pi.single_apply,
      if_neg (by intro he; have := congrArg Fin.val he;
                 simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega),
      smul_zero]

private noncomputable def liftPolyC {n : ℕ} (P : MvPolynomial (Fin n) ARing) :
    MvPolynomial (Fin (3 + n)) ℂ :=
  P.support.sum fun d =>
    liftAC n (MvPolynomial.coeff d P) *
      MvPolynomial.monomial (Finsupp.mapDomain (Fin.natAdd 3) d) (1 : ℂ)

private lemma liftPolyC_eval {n : ℕ} (P : MvPolynomial (Fin n) ARing)
    (φ : ARing →+* KC) (hφ : φ.comp (algebraMap KC ARing) = RingHom.id KC)
    (ζ : Fin n → KC) :
    MvPolynomial.eval
      (Fin.append ![kcEquiv (φ aW), kcEquiv (φ aY), kcEquiv (φ aZ)] (fun j => kcEquiv (ζ j)))
      (liftPolyC P) = kcEquiv (MvPolynomial.eval₂ φ ζ P) := by
  let pt : Fin (3 + n) → ℂ :=
    Fin.append ![kcEquiv (φ aW), kcEquiv (φ aY), kcEquiv (φ aZ)] (fun j => kcEquiv (ζ j))
  rw [liftPolyC, MvPolynomial.eval₂, map_sum]
  change _ = kcEquiv (P.support.sum _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_mul, liftAC_eval _ φ hφ, MvPolynomial.eval_monomial, one_mul]
  congr 1
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_congr rfl fun j _ => by simp only [Fin.append_right]

private lemma liftPolyC_pderiv_natAdd_eval {n : ℕ} (P : MvPolynomial (Fin n) ARing) (j : Fin n)
    (φ : ARing →+* KC) (hφ : φ.comp (algebraMap KC ARing) = RingHom.id KC)
    (ζ : Fin n → KC) :
    MvPolynomial.eval
      (Fin.append ![kcEquiv (φ aW), kcEquiv (φ aY), kcEquiv (φ aZ)] (fun i => kcEquiv (ζ i)))
      (MvPolynomial.pderiv (Fin.natAdd 3 j) (liftPolyC P)) =
    kcEquiv (MvPolynomial.eval₂ φ ζ (MvPolynomial.pderiv j P)) := by
  let pt : Fin (3 + n) → ℂ :=
    Fin.append ![kcEquiv (φ aW), kcEquiv (φ aY), kcEquiv (φ aZ)] (fun i => kcEquiv (ζ i))
  have hL : MvPolynomial.pderiv (Fin.natAdd 3 j) (liftPolyC P) =
      P.support.sum fun d => liftAC n (MvPolynomial.coeff d P) *
        MvPolynomial.pderiv (Fin.natAdd 3 j)
          (MvPolynomial.monomial (Finsupp.mapDomain (Fin.natAdd 3) d) (1 : ℂ)) := by
    dsimp only [liftPolyC]; rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Derivation.leibniz, liftAC_pderiv_natAdd, smul_zero, add_zero, smul_eq_mul]
  have hR : MvPolynomial.pderiv j P =
      P.support.sum fun d =>
        MvPolynomial.monomial (d - Finsupp.single j 1)
          (MvPolynomial.coeff d P * (d j : ARing)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => MvPolynomial.pderiv_monomial
  rw [hL, hR]
  have hev_sum : kcEquiv (MvPolynomial.eval₂Hom φ ζ
      (P.support.sum fun d => MvPolynomial.monomial (d - Finsupp.single j 1)
        (MvPolynomial.coeff d P * (d j : ARing)))) =
      P.support.sum fun d => kcEquiv (φ (MvPolynomial.coeff d P)) * (d j : ℂ) *
        (d - Finsupp.single j 1).prod (fun i e => kcEquiv (ζ i) ^ e) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [MvPolynomial.eval₂Hom_monomial, map_mul, map_natCast, Finsupp.prod, map_prod,
      map_pow]
  change _ = kcEquiv (MvPolynomial.eval₂Hom φ ζ _)
  rw [map_sum]
  refine (Finset.sum_congr rfl fun d _ => ?_).trans hev_sum.symm
  rw [map_mul, liftAC_eval _ φ hφ, MvPolynomial.pderiv_monomial, one_mul,
    MvPolynomial.eval_monomial, mul_assoc]
  have hdj : (Finsupp.mapDomain (Fin.natAdd 3) d) (Fin.natAdd 3 j) = d j :=
    Finsupp.mapDomain_apply (Fin.natAdd_injective n 3) d j
  have hsub : Finsupp.mapDomain (Fin.natAdd 3) d - Finsupp.single (Fin.natAdd 3 j) 1 =
      Finsupp.mapDomain (Fin.natAdd 3) (d - Finsupp.single j 1) := by
    ext k
    by_cases hk : ∃ i : Fin n, Fin.natAdd 3 i = k
    · obtain ⟨i, rfl⟩ := hk
      simp only [Finsupp.tsub_apply, Finsupp.mapDomain_apply (Fin.natAdd_injective n 3),
        Finsupp.single_apply, Fin.natAdd_inj]
    · have h0 : ∀ f : Fin n →₀ ℕ, Finsupp.mapDomain (Fin.natAdd 3) f k = 0 := fun f =>
        Finsupp.mapDomain_of_notMem_range f k (fun ⟨i, hi⟩ => hk ⟨i, hi⟩)
      have hne : Fin.natAdd 3 j ≠ k := fun h => hk ⟨j, h⟩
      simp only [Finsupp.tsub_apply, h0, Finsupp.single_apply, if_neg hne, tsub_self]
  rw [hdj, hsub, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by simp only [Fin.append_right]

/-- Local homeomorphism of `bProj B` at every `p : BCPts B` (inside any open `Ω ∋ p`). -/
private lemma bibundle_local_section {S Y : Scheme.{u}} {πY : Y ⟶ S} {H : GroupScheme S}
    {a : GroupSchemeAction H πY} {G' : SchemeGroupoid.{u}}
    (hH : IsFiniteLocallyFree H.π) (hact : IsActionGroupoid H πY a G')
    (B : GroupoidBibundle rootGroupoid G') (p : BCPts B) {Ω : Set (BCPts B)}
    (hΩ_open : IsOpen Ω) (hpΩ : p ∈ Ω) :
    ∃ (W : Set (BCPts B)) (V : Set XCPts) (σ : XCPts → BCPts B),
      IsOpen W ∧ W ⊆ Ω ∧ p ∈ W ∧
      IsOpen V ∧ bProj B p ∈ V ∧
      ContinuousOn σ V ∧
      (∀ x ∈ V, σ x ∈ W ∧ bProj B (σ x) = x) ∧
      (∀ e ∈ W, bProj B e ∈ V → σ (bProj B e) = e) := by
  obtain ⟨_, htan_B⟩ := bibundle_fiber_and_tangent hH hact B
  obtain ⟨_, ⟨U, hU, rfl⟩, hpU, -⟩ :=
    B.carrier.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (p.1.base pt₀)) isOpen_univ
  let Q : Type u := Γ(B.carrier, U)
  let u : Spec (.of Q) ⟶ B.carrier := hU.isoSpec.inv ≫ Scheme.Opens.ι U
  have : IsOpenImmersion u := IsOpenImmersion.comp hU.isoSpec.inv (Scheme.Opens.ι U)
  let α : ARing →+* Q := specRingHom (u ≫ B.p₁)
  have hα_flat : α.Flat := by
    have : Flat (Spec.map (CommRingCat.ofHom α)) := by
      rw [spec_map_specRingHom]
      exact MorphismProperty.comp_mem @Flat u B.p₁ inferInstance B.flat_p₁
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mp this
  have hα_fp : α.FinitePresentation := by
    have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom α)) := by
      rw [spec_map_specRingHom]
      exact MorphismProperty.comp_mem @LocallyOfFinitePresentation u B.p₁ inferInstance B.lfp_p₁
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp this
  let ψ : Q →+* KC := evalOnAffine hU p.1 hpU
  have hψu : Spec.map (CommRingCat.ofHom ψ) ≫ u = p.1 := evalOnAffine_spec hU p.1 hpU
  let p₁' : B.carrier ⟶ XObj := B.p₁
  have hu_p₁ : u ≫ p₁' = Spec.map (CommRingCat.ofHom α) := (spec_map_specRingHom _).symm
  have hcomp_p₁ : ∀ {R₀ : Type u} [CommRing R₀] (φ₀ : Q →+* R₀),
      (Spec.map (CommRingCat.ofHom φ₀) ≫ u) ≫ p₁' =
        Spec.map (CommRingCat.ofHom (φ₀.comp α)) := fun φ₀ => by
    rw [Category.assoc, hu_p₁, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hψ_α : ψ.comp α = specRingHom (p.1 ≫ B.p₁) := by
    have hc : p.1 ≫ p₁' = Spec.map (CommRingCat.ofHom (ψ.comp α)) := by
      rw [← hψu]; exact hcomp_p₁ ψ
    change ψ.comp α = specRingHom (p.1 ≫ p₁')
    rw [hc, specRingHom_specMap]
  have hψ_id : (ψ.comp α).comp (algebraMap KC ARing) = RingHom.id KC := hψ_α.symm ▸ p.2
  have htan_Q : ∀ ψD : Q →+* DualR KC,
      ψD.comp α = DualR.inl.comp (ψ.comp α) → DualR.eps.comp ψD = ψ →
      ψD = DualR.inl.comp ψ := fun ψD hαD hepsD => by
    let d₁ : Spec (.of (DualR KC)) ⟶ B.carrier := Spec.map (CommRingCat.ofHom ψD) ≫ u
    let d₂ : Spec (.of (DualR KC)) ⟶ B.carrier :=
      Spec.map (CommRingCat.ofHom (DualR.inl.comp ψ)) ≫ u
    have hd_p₁ : d₁ ≫ B.p₁ = d₂ ≫ B.p₁ := by
      change d₁ ≫ p₁' = d₂ ≫ p₁'
      refine (hcomp_p₁ ψD).trans ((?_ : _ = _).trans (hcomp_p₁ (DualR.inl.comp ψ)).symm)
      rw [hαD, RingHom.comp_assoc]
    have hd_eps : Spec.map (CommRingCat.ofHom DualR.eps) ≫ d₁ =
        Spec.map (CommRingCat.ofHom DualR.eps) ≫ d₂ := by
      have he : DualR.eps.comp ψD = DualR.eps.comp (DualR.inl.comp ψ) := by
        rw [hepsD, ← RingHom.comp_assoc, DualR.eps_comp_inl, RingHom.id_comp]
      calc Spec.map (CommRingCat.ofHom DualR.eps) ≫ (Spec.map (CommRingCat.ofHom ψD) ≫ u)
          = (Spec.map (CommRingCat.ofHom DualR.eps) ≫ Spec.map (CommRingCat.ofHom ψD)) ≫ u :=
              (Category.assoc _ _ _).symm
        _ = Spec.map (CommRingCat.ofHom (DualR.eps.comp ψD)) ≫ u := by
              rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        _ = Spec.map (CommRingCat.ofHom (DualR.eps.comp (DualR.inl.comp ψ))) ≫ u := by rw [he]
        _ = (Spec.map (CommRingCat.ofHom DualR.eps) ≫
              Spec.map (CommRingCat.ofHom (DualR.inl.comp ψ))) ≫ u := by
              rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        _ = Spec.map (CommRingCat.ofHom DualR.eps) ≫
              (Spec.map (CommRingCat.ofHom (DualR.inl.comp ψ)) ≫ u) := Category.assoc _ _ _
    have hdeq : d₁ = d₂ := htan_B d₁ d₂ hd_p₁ hd_eps
    rw [cancel_mono u] at hdeq
    simpa only [specRingHom_specMap] using congrArg specRingHom hdeq
  let _ : Algebra ARing Q := α.toAlgebra
  obtain ⟨n, π, f, h, hπ_surj, hf_zero, hψh_ne, hcut, hdet⟩ :=
    flat_nakayama_cut α hα_flat hα_fp ψ hψ_id htan_Q
  -- Map between valid points in `ℂ^(3 + n)` and `BCPts B`.
  let fC : Fin n → MvPolynomial (Fin (3 + n)) ℂ := fun i => liftPolyC (f i)
  let hC : MvPolynomial (Fin (3 + n)) ℂ := liftPolyC h
  let relC : Fin (3 + n) → ℂ → ℂ := fun _ _ => 0
  let _ := relC
  let eqF : (Fin (3 + n) → ℂ) → ℂ := fun v =>
    (v (Fin.castAdd n 0)) ^ 2 * v (Fin.castAdd n 1) -
      v (Fin.castAdd n 2) * (1 - v (Fin.castAdd n 2))
  let Valid : Set (Fin (3 + n) → ℂ) :=
    {v | eqF v = 0 ∧ (∀ i : Fin n, MvPolynomial.eval v (fC i) = 0) ∧ MvPolynomial.eval v hC ≠ 0}
  -- Build the inverse map from `Valid` to `BCPts B` and coordinates `CPts (Spec Q) → ℂ^(3 + n)`.
  have hmk_ψ : ∀ (v : Fin (3 + n) → ℂ), v ∈ Valid →
      ∃! ψ' : Q →+* KC,
        (ψ'.comp α).comp (algebraMap KC ARing) = RingHom.id KC ∧
        kcEquiv (ψ' (α aW)) = v (Fin.castAdd n 0) ∧
        kcEquiv (ψ' (α aY)) = v (Fin.castAdd n 1) ∧
        kcEquiv (ψ' (α aZ)) = v (Fin.castAdd n 2) ∧
        ∀ j : Fin n, kcEquiv (ψ' (π (MvPolynomial.X j))) = v (Fin.natAdd 3 j) := by
    rintro v ⟨hF0, hf0, hh0⟩
    let φ' : ARing →+* KC := aLift (RingHom.id KC)
      (kcEquiv.symm (v (Fin.castAdd n 0))) (kcEquiv.symm (v (Fin.castAdd n 1)))
      (kcEquiv.symm (v (Fin.castAdd n 2))) (by
        apply kcEquiv.injective
        simp only [map_sub, map_mul, map_pow, map_one, map_zero, RingEquiv.apply_symm_apply]
        exact hF0)
    have hφ'_id : φ'.comp (algebraMap KC ARing) = RingHom.id KC :=
      RingHom.ext fun c => aLift_C (RingHom.id KC) (kcEquiv.symm (v (Fin.castAdd n 0)))
        (kcEquiv.symm (v (Fin.castAdd n 1))) (kcEquiv.symm (v (Fin.castAdd n 2)))
        (by apply kcEquiv.injective
            simp only [map_sub, map_mul, map_pow, map_one, map_zero, RingEquiv.apply_symm_apply]
            exact hF0) c
    let ζ : Fin n → KC := fun j => kcEquiv.symm (v (Fin.natAdd 3 j))
    have hpt_eq : Fin.append ![kcEquiv (φ' aW), kcEquiv (φ' aY), kcEquiv (φ' aZ)]
        (fun j => kcEquiv (ζ j)) = v := by
      ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · fin_cases i <;> simp [φ', aLift_W, aLift_Y, aLift_Z]
      · simp [ζ]
    let ev' : MvPolynomial (Fin n) ARing →+* KC := MvPolynomial.eval₂Hom φ' ζ
    have hev'_lift : ∀ P, kcEquiv (ev' P) = MvPolynomial.eval v (liftPolyC P) := fun P => by
      change kcEquiv (MvPolynomial.eval₂ φ' ζ P) = _
      rw [← liftPolyC_eval P φ' hφ'_id ζ, hpt_eq]
    have hev'_f : ∀ i : Fin n, ev' (f i) = 0 := fun i =>
      kcEquiv.injective ((hev'_lift (f i)).trans ((hf0 i).trans (kcEquiv.{u}.map_zero).symm))
    have hev'_h : ev' h ≠ 0 := fun h0 =>
      hh0 ((hev'_lift h).symm.trans (by rw [h0, map_zero]))
    have hI₀_ker : Ideal.span (Set.range f) ≤ RingHom.ker ev' :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hev'_f i)
    have hker_ev' : ∀ P ∈ RingHom.ker π.toRingHom, ev' P = 0 := fun P hP => by
      have hm : ev' h * ev' P = 0 := by rw [← map_mul]; exact hI₀_ker (hcut P hP)
      exact (mul_eq_zero.mp hm).resolve_left hev'_h
    let ψ' : Q →+* KC :=
      { toFun := fun q => ev' (Classical.choose (hπ_surj q))
        map_one' := by
          have h0 : ev' (Classical.choose (hπ_surj 1) - 1) = 0 :=
            hker_ev' _ (by
              change π _ = 0; rw [map_sub, Classical.choose_spec (hπ_surj 1), map_one, sub_self])
          rwa [map_sub, map_one, sub_eq_zero] at h0
        map_zero' := hker_ev' _ (Classical.choose_spec (hπ_surj 0))
        map_add' := fun q₁ q₂ => by
          have h0 : ev' (Classical.choose (hπ_surj (q₁ + q₂)) -
              (Classical.choose (hπ_surj q₁) + Classical.choose (hπ_surj q₂))) = 0 :=
            hker_ev' _ (by change π _ = 0; simp [Classical.choose_spec (hπ_surj _)])
          rwa [map_sub, map_add, sub_eq_zero] at h0
        map_mul' := fun q₁ q₂ => by
          have h0 : ev' (Classical.choose (hπ_surj (q₁ * q₂)) -
              Classical.choose (hπ_surj q₁) * Classical.choose (hπ_surj q₂)) = 0 :=
            hker_ev' _ (by change π _ = 0; simp [Classical.choose_spec (hπ_surj _)])
          rwa [map_sub, map_mul, sub_eq_zero] at h0 }
    have hψ'_π : ∀ P, ψ' (π P) = ev' P := fun P => by
      have h0 : ev' (Classical.choose (hπ_surj (π P)) - P) = 0 :=
        hker_ev' _ (by
          change π _ = 0; rw [map_sub, Classical.choose_spec (hπ_surj (π P)), sub_self])
      rwa [map_sub, sub_eq_zero] at h0
    have hψ'_α : ψ'.comp α = φ' := by
      apply RingHom.ext; intro a
      have : α a = π (MvPolynomial.C a) := (π.commutes a).symm
      rw [RingHom.comp_apply, this, hψ'_π]; exact MvPolynomial.eval₂Hom_C φ' ζ a
    refine ⟨ψ', ⟨by rw [hψ'_α]; exact hφ'_id,
      by rw [← RingHom.comp_apply ψ' α, hψ'_α]; simp [φ', aLift_W],
      by rw [← RingHom.comp_apply ψ' α, hψ'_α]; simp [φ', aLift_Y],
      by rw [← RingHom.comp_apply ψ' α, hψ'_α]; simp [φ', aLift_Z],
      fun j => by rw [hψ'_π]; simp [ev', ζ]⟩, ?_⟩
    rintro ψ'' ⟨hid'', hw'', hy'', hz'', hj''⟩
    have hα'' : ψ''.comp α = φ' := aHom_ext (hid''.trans hφ'_id.symm)
      (kcEquiv.injective (hw''.trans (by simp [φ', aLift_W])))
      (kcEquiv.injective (hy''.trans (by simp [φ', aLift_Y])))
      (kcEquiv.injective (hz''.trans (by simp [φ', aLift_Z])))
    apply RingHom.ext; intro q; obtain ⟨P, rfl⟩ := hπ_surj q
    rw [hψ'_π]
    have hcomp : ψ''.comp π.toRingHom = ev' := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
      · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
        have hc : π.toRingHom (MvPolynomial.C a) = α a := π.commutes a
        rw [hc]; exact RingHom.congr_fun hα'' a
      · exact kcEquiv.injective ((hj'' j).trans (by simp [ev', ζ]))
    exact RingHom.congr_fun hcomp P
  let mkBPt : ∀ (v : Fin (3 + n) → ℂ), v ∈ Valid → BCPts B := fun v hv =>
    let ψ' := Classical.choose (hmk_ψ v hv)
    have hspec := (Classical.choose_spec (hmk_ψ v hv)).1
    ⟨Spec.map (CommRingCat.ofHom ψ') ≫ u, by
      change (specRingHom ((Spec.map (CommRingCat.ofHom ψ') ≫ u) ≫ p₁')).comp _ = _
      rw [hcomp_p₁ ψ', specRingHom_specMap]; exact hspec.1⟩
  let vecOf : CPts (Spec (.of Q)) → (Fin (3 + n) → ℂ) := fun c =>
    Fin.append
      ![kcEquiv (specRingHom c (α aW)), kcEquiv (specRingHom c (α aY)),
        kcEquiv (specRingHom c (α aZ))]
      (fun j => kcEquiv (specRingHom c (π (MvPolynomial.X j))))
  have hvecOf_cont : Continuous vecOf := by
    refine continuous_pi fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
    · fin_cases i <;> simpa [vecOf] using continuous_spec_eval _
    · simpa [vecOf] using continuous_spec_eval (π (MvPolynomial.X j))
  let v₀ : Fin (3 + n) → ℂ := vecOf (Spec.map (CommRingCat.ofHom ψ))
  have hv₀_coord : (v₀ (Fin.castAdd n 0), v₀ (Fin.castAdd n 1), v₀ (Fin.castAdd n 2)) =
      xCoord (bProj B p) := by
    simp only [v₀, vecOf, specRingHom_specMap, Fin.append_left]
    dsimp only [xCoord, bProj]
    rw [← RingHom.comp_apply ψ α, ← RingHom.comp_apply ψ α, ← RingHom.comp_apply ψ α, hψ_α]
    rfl
  -- Pull `Ω` back to an open neighborhood `O_Ω` of `v₀` in `Fin (3 + n) → ℂ`.
  rcases hΩ_open with ⟨Ω₀, hΩ₀_open, rfl⟩
  have hc₀_mem : Spec.map (CommRingCat.ofHom ψ) ∈
      (fun c : CPts (Spec (.of Q)) => c ≫ u) ⁻¹' Ω₀ := by
    change Spec.map (CommRingCat.ofHom ψ) ≫ u ∈ Ω₀; rw [hψu]; exact hpΩ
  obtain ⟨mΩ, qΩ, OΩ, hOΩ, hpOΩ, hsubΩ⟩ :=
    spec_cpts_nhds (hΩ₀_open.preimage (continuous_cpts_map u)) hc₀_mem
  have hqΩ_lift : ∀ l : Fin mΩ, ∃ P : MvPolynomial (Fin n) ARing, π P = qΩ l :=
    fun l => hπ_surj (qΩ l)
  choose PΩ hPΩ using hqΩ_lift
  let evalPoly : ∀ (c : CPts (Spec (.of Q))),
      ((specRingHom c).comp α).comp (algebraMap KC ARing) = RingHom.id KC →
      ∀ P : MvPolynomial (Fin n) ARing,
        MvPolynomial.eval (vecOf c) (liftPolyC P) = kcEquiv (specRingHom c (π P)) := by
    intro c hcid P
    have hev := liftPolyC_eval P ((specRingHom c).comp α) hcid
      (fun j => specRingHom c (π (MvPolynomial.X j)))
    refine hev.trans (congrArg kcEquiv ?_)
    have hcomp : MvPolynomial.eval₂Hom ((specRingHom c).comp α)
        (fun j => specRingHom c (π (MvPolynomial.X j))) = (specRingHom c).comp π.toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => by simp)
      simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      change specRingHom c (α a) = specRingHom c (π (algebraMap ARing _ a))
      rw [AlgHom.commutes]; rfl
    exact RingHom.congr_fun hcomp P
  let S_pre : Set (Fin (3 + n) → ℂ) :=
    {v | MvPolynomial.eval v hC ≠ 0} ∩
      ⋂ l : Fin mΩ, {v | MvPolynomial.eval v (liftPolyC (PΩ l)) ∈ OΩ l}
  have hpoly_cont : ∀ R : MvPolynomial (Fin (3 + n)) ℂ,
      Continuous (fun v : Fin (3 + n) → ℂ => MvPolynomial.eval v R) :=
    fun R => continuous_iff_continuousAt.mpr fun v => (mvPoly_hasStrictFDerivAt R v).continuousAt
  have hSpre_open : IsOpen S_pre :=
    (isClosed_singleton.isOpen_compl.preimage (hpoly_cont hC)).inter
      (isOpen_iInter_of_finite fun l => (hOΩ l).preimage (hpoly_cont _))
  have hv₀_Spre : v₀ ∈ S_pre := by
    have hcid : ((specRingHom (Spec.map (CommRingCat.ofHom ψ))).comp α).comp
        (algebraMap KC ARing) = RingHom.id KC := by rw [specRingHom_specMap]; exact hψ_id
    refine ⟨?_, Set.mem_iInter.mpr fun l => ?_⟩
    · change MvPolynomial.eval v₀ (liftPolyC h) ≠ 0
      rw [evalPoly _ hcid h, specRingHom_specMap]
      exact fun h0 => hψh_ne (kcEquiv.injective (h0.trans (kcEquiv.{u}.map_zero).symm))
    · change MvPolynomial.eval v₀ (liftPolyC (PΩ l)) ∈ OΩ l
      rw [evalPoly _ hcid (PΩ l), hPΩ l]; exact hpOΩ l
  -- Apply holomorphic Inverse Function Theorem on `Fin (3 + n) → ℂ`.
  let w₀ : ℂ := v₀ (Fin.castAdd n 0)
  let y₀ : ℂ := v₀ (Fin.castAdd n 1)
  let z₀ : ℂ := v₀ (Fin.castAdd n 2)
  have hwz_rel : w₀ ^ 2 * y₀ = z₀ * (1 - z₀) := by
    have := xCoord_rel (bProj B p)
    rw [← hv₀_coord] at this; exact this
  have hsmooth : w₀ ≠ 0 ∨ 2 * z₀ - 1 ≠ 0 := by
    by_contra hboth
    have hw0 : w₀ = 0 := not_not.mp (not_or.mp hboth).1
    have hz0 : 2 * z₀ - 1 = 0 := not_not.mp (not_or.mp hboth).2
    have hz_half : z₀ = 1 / 2 := by linear_combination (1 / 2 : ℂ) * hz0
    rw [hw0, hz_half] at hwz_rel
    norm_num at hwz_rel
  classical
  let useW : Bool := if w₀ ≠ 0 then true else false
  let idx₁ : Fin 3 := if useW then 2 else 1
  let top3 : (Fin (3 + n) → ℂ) → (Fin 3 → ℂ) := fun v =>
    ![v (Fin.castAdd n 0), v (Fin.castAdd n idx₁), eqF v]
  let Φ : (Fin (3 + n) → ℂ) → (Fin (3 + n) → ℂ) := fun v =>
    Fin.append (top3 v) (fun i => MvPolynomial.eval v (fC i))
  let DF_row : Fin (3 + n) → ((Fin (3 + n) → ℂ) →L[ℂ] ℂ) := fun k => Fin.addCases
    (fun r : Fin 3 =>
      match r with
      | ⟨0, _⟩ => ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd n 0)
      | ⟨1, _⟩ => ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd n idx₁)
      | ⟨2, _⟩ =>
          (2 * w₀ * y₀) • ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd n 0) +
          (w₀ ^ 2) • ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd n 1) +
          (2 * z₀ - 1) • ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd n 2))
    (fun i : Fin n => Finset.univ.sum fun m : Fin (3 + n) =>
      MvPolynomial.eval v₀ (MvPolynomial.pderiv m (fC i)) •
        ContinuousLinearMap.proj (R := ℂ) m) k
  let DF : (Fin (3 + n) → ℂ) →L[ℂ] (Fin (3 + n) → ℂ) := ContinuousLinearMap.pi DF_row
  have hΦ_deriv : HasStrictFDerivAt Φ DF v₀ := by
    refine hasStrictFDerivAt_pi'.mpr fun k =>
      Fin.addCases (motive := fun k => HasStrictFDerivAt (fun v => Φ v k) (DF_row k) v₀)
        (fun r => ?_) (fun i => ?_) k
    · fin_cases r
      · exact hasStrictFDerivAt_apply (Fin.castAdd n 0) v₀
      · exact hasStrictFDerivAt_apply (Fin.castAdd n idx₁) v₀
      · have hp0 := hasStrictFDerivAt_apply (𝕜 := ℂ) (Fin.castAdd n 0) v₀
        have hp1 := hasStrictFDerivAt_apply (𝕜 := ℂ) (Fin.castAdd n 1) v₀
        have hp2 := hasStrictFDerivAt_apply (𝕜 := ℂ) (Fin.castAdd n 2) v₀
        have h1 := ((hp0.pow 2).mul hp1).sub
          (hp2.mul ((hasStrictFDerivAt_const (1 : ℂ) v₀).sub hp2))
        refine h1.congr_fderiv ?_
        ext dv
        simp only [DF_row, Fin.addCases_left, add_apply, sub_apply, smul_apply, zero_apply,
          ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul, nsmul_eq_mul,
          Nat.cast_ofNat, w₀, y₀, z₀]
        ring
    · simpa only [Φ, Fin.append_right, DF_row, Fin.addCases_right] using
        mvPoly_hasStrictFDerivAt (fC i) v₀
  -- Show `DF` is a linear isomorphism using upper-left/lower-right block triangularity.
  have hDF_inj : Function.Injective DF := by
    intro dv₁ dv₂ hdv
    have h0 : DF (dv₁ - dv₂) = 0 := by rw [map_sub, hdv, sub_self]
    let d := dv₁ - dv₂
    have hd0 : d (Fin.castAdd n 0) = 0 := by
      simpa [DF, DF_row, d] using congrFun h0 (Fin.castAdd n 0)
    have hd_idx : d (Fin.castAdd n idx₁) = 0 := by
      simpa [DF, DF_row, d] using congrFun h0 (Fin.castAdd n 1)
    have hd_eq : (2 * w₀ * y₀) * d (Fin.castAdd n 0) + w₀ ^ 2 * d (Fin.castAdd n 1) +
        (2 * z₀ - 1) * d (Fin.castAdd n 2) = 0 := by
      simpa [DF, DF_row, d] using congrFun h0 (Fin.castAdd n 2)
    have hd_top : ∀ r : Fin 3, d (Fin.castAdd n r) = 0 := by
      by_cases huse : useW = true
      · have hw_ne : w₀ ≠ 0 := by
          by_contra h0; simp [useW, h0] at huse
        have hd2 : d (Fin.castAdd n 2) = 0 := by simpa [idx₁, huse] using hd_idx
        rw [hd0, hd2, mul_zero, mul_zero, zero_add, add_zero] at hd_eq
        have hd1 : d (Fin.castAdd n 1) = 0 :=
          (mul_eq_zero.mp hd_eq).resolve_left (pow_ne_zero 2 hw_ne)
        intro r; fin_cases r
        · exact hd0
        · exact hd1
        · exact hd2
      · have huseF : useW = false := Bool.eq_false_iff.mpr huse
        have hw_eq : w₀ = 0 := by
          by_contra hne; simp [useW, hne] at huseF
        have hz_ne : 2 * z₀ - 1 ≠ 0 := hsmooth.resolve_left (not_not.mpr hw_eq)
        have hd1 : d (Fin.castAdd n 1) = 0 := by simpa [idx₁, huseF] using hd_idx
        rw [hd0, hd1, mul_zero, mul_zero, zero_add, zero_add] at hd_eq
        have hd2 : d (Fin.castAdd n 2) = 0 := (mul_eq_zero.mp hd_eq).resolve_left hz_ne
        intro r; fin_cases r
        · exact hd0
        · exact hd1
        · exact hd2
    let MC : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => kcEquiv (ψ (π (MvPolynomial.pderiv j (f i))))
    have hMC_det : MC.det ≠ 0 := by
      have : MC.det = kcEquiv (Matrix.of fun i j => ψ (π (MvPolynomial.pderiv j (f i)))).det :=
        (RingHom.map_det kcEquiv.toRingHom _).symm
      rw [this]; exact fun h0 => hdet (kcEquiv.injective (h0.trans (kcEquiv.{u}.map_zero).symm))
    have hcid : ((specRingHom (Spec.map (CommRingCat.ofHom ψ))).comp α).comp
        (algebraMap KC ARing) = RingHom.id KC := by rw [specRingHom_specMap]; exact hψ_id
    have hMC_mul : MC.mulVec (fun j => d (Fin.natAdd 3 j)) = 0 := by
      ext i
      have hi := congrFun h0 (Fin.natAdd 3 i)
      simp only [DF, DF_row, ContinuousLinearMap.pi_apply, Fin.addCases_right,
        sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.zero_apply] at hi
      rw [Fin.sum_univ_add] at hi
      have hleft : (Finset.univ.sum fun r : Fin 3 =>
          MvPolynomial.eval v₀ (MvPolynomial.pderiv (Fin.castAdd n r) (fC i)) *
            d (Fin.castAdd n r)) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hd_top r, mul_zero]
      rw [hleft, zero_add] at hi
      change (Finset.univ.sum fun j : Fin n =>
        kcEquiv (ψ (π (MvPolynomial.pderiv j (f i)))) * d (Fin.natAdd 3 j)) = 0
      convert hi using 2 with j
      have hpd := liftPolyC_pderiv_natAdd_eval (f i) j (ψ.comp α) hψ_id
        (fun i' => ψ (π (MvPolynomial.X i')))
      have hpeq : ∀ P : MvPolynomial (Fin n) ARing,
          MvPolynomial.eval₂ (ψ.comp α) (fun i' => ψ (π (MvPolynomial.X i'))) P = ψ (π P) := by
        intro P; induction P using MvPolynomial.induction_on with
        | C a =>
          have hc : π (MvPolynomial.C a) = α a := π.commutes a
          rw [MvPolynomial.eval₂_C, RingHom.comp_apply, hc]
        | add p₁ p₂ h₁ h₂ => simp only [MvPolynomial.eval₂_add, map_add, h₁, h₂]
        | mul_X p i' hp => simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, hp]
      have hv₀_eq : Fin.append ![kcEquiv ((ψ.comp α) aW), kcEquiv ((ψ.comp α) aY),
          kcEquiv ((ψ.comp α) aZ)] (fun i' => kcEquiv (ψ (π (MvPolynomial.X i')))) = v₀ := by
        ext k
        refine Fin.addCases
          (fun r => by fin_cases r <;> simp [v₀, vecOf, specRingHom_specMap])
          (fun i' => by simp [v₀, vecOf, specRingHom_specMap]) k
      rw [hv₀_eq, hpeq] at hpd
      rw [hpd]
    have hd_bot : (fun j => d (Fin.natAdd 3 j)) = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero hMC_det hMC_mul
    apply sub_eq_zero.mp
    ext k; refine Fin.addCases hd_top (fun j => congrFun hd_bot j) k
  let DF_lin : (Fin (3 + n) → ℂ) ≃ₗ[ℂ] (Fin (3 + n) → ℂ) :=
    LinearEquiv.ofBijective DF.toLinearMap
      ⟨hDF_inj, LinearMap.injective_iff_surjective.mp hDF_inj⟩
  let DF_equiv : (Fin (3 + n) → ℂ) ≃L[ℂ] (Fin (3 + n) → ℂ) :=
    DF_lin.toContinuousLinearEquiv
  have hΦ_strict : HasStrictFDerivAt Φ (DF_equiv : (Fin (3 + n) → ℂ) →L[ℂ] (Fin (3 + n) → ℂ)) v₀ :=
    hΦ_deriv
  let E := hΦ_strict.toOpenPartialHomeomorph Φ
  have hv₀_E : v₀ ∈ E.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
  have hE_coe : ∀ v, E v = Φ v := fun _ => rfl
  -- Extra constraint on `w` (if `useW`) or `z` (if `¬ useW`) so `(w, idx₁)` fixes `(w, y, z)`.
  let S_chart : Set (Fin (3 + n) → ℂ) :=
    if useW then {v | v (Fin.castAdd n 0) ≠ 0}
    else {v | dist (v (Fin.castAdd n 2)) z₀ < dist z₀ (1 / 2)}
  have hSchart_open : IsOpen S_chart := by
    dsimp only [S_chart]
    split_ifs
    · exact isClosed_singleton.isOpen_compl.preimage (continuous_apply (Fin.castAdd n 0))
    · exact isOpen_lt (Continuous.dist (continuous_apply (Fin.castAdd n 2)) continuous_const)
        continuous_const
  have hv₀_Schart : v₀ ∈ S_chart := by
    dsimp only [S_chart]
    split_ifs with huse
    · change w₀ ≠ 0; by_contra h0; simp [useW, h0] at huse
    · have hw_eq : w₀ = 0 := by by_contra hne; simp [useW, hne] at huse
      have hz_ne : 2 * z₀ - 1 ≠ 0 := hsmooth.resolve_left (not_not.mpr hw_eq)
      have hne_half : z₀ ≠ 1 / 2 := fun hh => hz_ne (by rw [hh]; norm_num)
      change dist z₀ z₀ < dist z₀ (1 / 2)
      rw [dist_self]; exact dist_pos.mpr hne_half
  let S' : Set (Fin (3 + n) → ℂ) := E.source ∩ S_pre ∩ S_chart
  have hS'_open : IsOpen S' := (E.open_source.inter hSpre_open).inter hSchart_open
  have hv₀_S' : v₀ ∈ S' := ⟨⟨hv₀_E, hv₀_Spre⟩, hv₀_Schart⟩
  let T' : Set (Fin (3 + n) → ℂ) := E.target ∩ E.symm ⁻¹' S'
  have hT'_open : IsOpen T' :=
    E.isOpen_inter_preimage_symm hS'_open
  let embX : XCPts → (Fin (3 + n) → ℂ) := fun x =>
    let t := xCoord x
    Fin.append ![t.1, if useW then t.2.2 else t.2.1, 0] (0 : Fin n → ℂ)
  have hembX_cont : Continuous embX := by
    refine continuous_pi fun k => Fin.addCases (motive := fun k => Continuous fun x => embX x k)
      (fun r => ?_) (fun _ => by simpa only [embX, Fin.append_right] using continuous_const) k
    fin_cases r
    · exact continuous_fst.comp continuous_xCoord
    · change Continuous fun x => if useW = true then (xCoord x).2.2 else (xCoord x).2.1
      split_ifs
      · exact continuous_snd.comp (continuous_snd.comp continuous_xCoord)
      · exact continuous_fst.comp (continuous_snd.comp continuous_xCoord)
    · simpa [embX] using (continuous_const : Continuous fun _ : XCPts => (0 : ℂ))
  let V_chart : Set XCPts :=
    if useW then {x | (xCoord x).1 ≠ 0}
    else {x | dist (xCoord x).2.2 z₀ < dist z₀ (1 / 2)}
  have hVchart_open : IsOpen V_chart := by
    dsimp only [V_chart]; split_ifs
    · exact isClosed_singleton.isOpen_compl.preimage (continuous_fst.comp continuous_xCoord)
    · exact Metric.isOpen_ball.preimage
        (continuous_snd.comp (continuous_snd.comp continuous_xCoord))
  let V : Set XCPts := embX ⁻¹' T' ∩ V_chart
  have hV_open : IsOpen V := (hT'_open.preimage hembX_cont).inter hVchart_open
  have hΦ_v₀ : Φ v₀ = embX (bProj B p) := by
    have hcid : ((specRingHom (Spec.map (CommRingCat.ofHom ψ))).comp α).comp
        (algebraMap KC ARing) = RingHom.id KC := by rw [specRingHom_specMap]; exact hψ_id
    ext k; refine Fin.addCases (fun r => ?_) (fun i => ?_) k
    · fin_cases r
      · simp [Φ, top3, embX, ← hv₀_coord]
      · change v₀ (Fin.castAdd n idx₁) =
          if useW = true then (xCoord (bProj B p)).2.2 else (xCoord (bProj B p)).2.1
        rw [← hv₀_coord]; dsimp only [idx₁]; split_ifs <;> rfl
      · change eqF v₀ = 0; exact sub_eq_zero.mpr hwz_rel
    · simp only [Φ, embX, Fin.append_right, Pi.zero_apply]
      change MvPolynomial.eval v₀ (liftPolyC (f i)) = 0
      rw [evalPoly _ hcid (f i), hf_zero i, map_zero, map_zero]
  have hxp_V : bProj B p ∈ V := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hΦ_v₀, ← hE_coe]; exact E.map_source hv₀_E
    · change E.symm (embX (bProj B p)) ∈ S'
      rw [← hΦ_v₀, ← hE_coe, E.left_inv hv₀_E]; exact hv₀_S'
    · dsimp only [V_chart, S_chart] at hv₀_Schart ⊢
      have h0c : (xCoord (bProj B p)).1 = v₀ (Fin.castAdd n 0) :=
        (congrArg Prod.fst hv₀_coord).symm
      have h2c : (xCoord (bProj B p)).2.2 = v₀ (Fin.castAdd n 2) :=
        (congrArg (fun t => t.2.2) hv₀_coord).symm
      split_ifs with hu <;> simp only [hu, ↓reduceIte] at hv₀_Schart
      · change (xCoord (bProj B p)).1 ≠ 0; rwa [h0c]
      · change dist (xCoord (bProj B p)).2.2 z₀ < _; rwa [h2c]
  let W₀ : Set (CPts B.carrier) :=
    (fun c : CPts (Spec (.of Q)) => c ≫ u) '' (vecOf ⁻¹' S')
  have hW₀_open : IsOpen W₀ :=
    isOpenMap_affine_cpts hU _ (hS'_open.preimage hvecOf_cont)
  let W : Set (BCPts B) := Subtype.val ⁻¹' W₀
  have hW_open : IsOpen W := hW₀_open.preimage continuous_subtype_val
  have hW_sub : W ⊆ Subtype.val ⁻¹' Ω₀ := by
    rintro e ⟨c, ⟨⟨_, _, hc_int⟩, _⟩, hcu⟩
    change e.1 ∈ Ω₀
    have hcid : ((specRingHom c).comp α).comp (algebraMap KC ARing) = RingHom.id KC := by
      have : (specRingHom c).comp α = specRingHom (e.1 ≫ B.p₁) := by
        change _ = specRingHom (e.1 ≫ p₁')
        have hcu' : Spec.map (CommRingCat.ofHom (specRingHom c)) ≫ u = e.1 := by
          rw [spec_map_specRingHom]; exact hcu
        rw [← hcu', hcomp_p₁, specRingHom_specMap]
      rw [this]; exact e.2
    rw [← hcu]
    refine hsubΩ fun l => ?_
    have hl := Set.mem_iInter.mp hc_int l
    change MvPolynomial.eval (vecOf c) (liftPolyC (PΩ l)) ∈ OΩ l at hl
    rwa [evalPoly c hcid (PΩ l), hPΩ l] at hl
  have hp_W : p ∈ W := ⟨Spec.map (CommRingCat.ofHom ψ), hv₀_S', hψu⟩
  -- For every `x ∈ V`, `E.symm (embX x)` lies in `Valid ∩ S'` and projects to `x`!
  have hsymm_valid : ∀ x ∈ V, E.symm (embX x) ∈ Valid ∧ E.symm (embX x) ∈ S' ∧
      (E.symm (embX x) (Fin.castAdd n 0), E.symm (embX x) (Fin.castAdd n 1),
        E.symm (embX x) (Fin.castAdd n 2)) = xCoord x := by
    rintro x ⟨⟨hxT, hxS'⟩, hxC⟩
    let v := E.symm (embX x)
    have hΦv : Φ v = embX x := E.right_inv hxT
    have hF0 : eqF v = 0 := by
      simpa [Φ, top3, embX] using congrFun hΦv (Fin.castAdd n 2)
    have hf0 : ∀ i : Fin n, MvPolynomial.eval v (fC i) = 0 := fun i => by
      simpa [Φ, embX] using congrFun hΦv (Fin.natAdd 3 i)
    have hh0 : MvPolynomial.eval v hC ≠ 0 := hxS'.1.2.1
    have hv0 : v (Fin.castAdd n 0) = (xCoord x).1 := by
      simpa [Φ, top3, embX] using congrFun hΦv (Fin.castAdd n 0)
    have hv_idx : v (Fin.castAdd n idx₁) =
        if useW then (xCoord x).2.2 else (xCoord x).2.1 := by
      simpa [Φ, top3, embX] using congrFun hΦv (Fin.castAdd n 1)
    have hrel_x := xCoord_rel x
    have hrel_v : (v (Fin.castAdd n 0)) ^ 2 * v (Fin.castAdd n 1) =
        v (Fin.castAdd n 2) * (1 - v (Fin.castAdd n 2)) := sub_eq_zero.mp hF0
    have hcoords : (v (Fin.castAdd n 0), v (Fin.castAdd n 1), v (Fin.castAdd n 2)) = xCoord x := by
      by_cases huse : useW = true
      · have hv2 : v (Fin.castAdd n 2) = (xCoord x).2.2 := by simpa [idx₁, huse] using hv_idx
        have hw_ne : (xCoord x).1 ≠ 0 := by simpa [V_chart, huse] using hxC
        rw [hv0, hv2, ← hrel_x] at hrel_v
        have hv1 : v (Fin.castAdd n 1) = (xCoord x).2.1 :=
          mul_left_cancel₀ (pow_ne_zero 2 hw_ne) hrel_v
        exact Prod.ext hv0 (Prod.ext hv1 hv2)
      · have huseF : useW = false := Bool.eq_false_iff.mpr huse
        have hv1 : v (Fin.castAdd n 1) = (xCoord x).2.1 := by simpa [idx₁, huseF] using hv_idx
        rw [hv0, hv1, hrel_x] at hrel_v
        have hfac : (v (Fin.castAdd n 2) - (xCoord x).2.2) *
            (1 - v (Fin.castAdd n 2) - (xCoord x).2.2) = 0 := by
          linear_combination -hrel_v
        have hdv : dist (v (Fin.castAdd n 2)) z₀ < dist z₀ (1 / 2) := by
          simpa [S_chart, huseF] using hxS'.2
        have hdx : dist (xCoord x).2.2 z₀ < dist z₀ (1 / 2) := by
          simpa [V_chart, huseF] using hxC
        have hsum_ne : 1 - v (Fin.castAdd n 2) - (xCoord x).2.2 ≠ 0 := fun hsum => by
          have h1 : z₀ - (1 / 2 : ℂ) =
              ((z₀ - v (Fin.castAdd n 2)) + (z₀ - (xCoord x).2.2)) / 2 := by
            linear_combination -(1 / 2 : ℂ) * hsum
          have hn : ‖z₀ - (1 / 2 : ℂ)‖ ≤
              (‖z₀ - v (Fin.castAdd n 2)‖ + ‖z₀ - (xCoord x).2.2‖) / 2 := by
            rw [h1, norm_div, Complex.norm_ofNat]
            exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
          rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
            dist_comm z₀ (v _), dist_comm z₀ (xCoord x).2.2] at hn
          linarith
        have hv2 : v (Fin.castAdd n 2) = (xCoord x).2.2 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_ne)
        exact Prod.ext hv0 (Prod.ext hv1 hv2)
    exact ⟨⟨hF0, hf0, hh0⟩, hxS', hcoords⟩
  classical
  let σ : XCPts → BCPts B := fun x =>
    if hx : x ∈ V then mkBPt (E.symm (embX x)) (hsymm_valid x hx).1 else p
  have hvec_mk : ∀ (v : Fin (3 + n) → ℂ) (hv : v ∈ Valid),
      vecOf (Spec.map (CommRingCat.ofHom (Classical.choose (hmk_ψ v hv)))) = v := fun v hv => by
    obtain ⟨_, hw', hy', hz', hj'⟩ := (Classical.choose_spec (hmk_ψ v hv)).1
    ext k; refine Fin.addCases (fun r => ?_) (fun j => ?_) k
    · fin_cases r
      · simpa [vecOf, specRingHom_specMap] using hw'
      · simpa [vecOf, specRingHom_specMap] using hy'
      · simpa [vecOf, specRingHom_specMap] using hz'
    · simpa [vecOf, specRingHom_specMap] using hj' j
  have hσ_mem : ∀ x ∈ V, σ x ∈ W ∧ bProj B (σ x) = x := fun x hx => by
    have hσ_eq : σ x = mkBPt (E.symm (embX x)) (hsymm_valid x hx).1 := dif_pos hx
    rw [hσ_eq]
    let hv_val := (hsymm_valid x hx).1
    have hv_S' := (hsymm_valid x hx).2.1
    have hv_coord := (hsymm_valid x hx).2.2
    have hmemS : vecOf (Spec.map (CommRingCat.ofHom
        (Classical.choose (hmk_ψ (E.symm (embX x)) hv_val)))) ∈ S' := by
      rw [hvec_mk (E.symm (embX x)) hv_val]; exact hv_S'
    have hmemW : mkBPt (E.symm (embX x)) hv_val ∈ W :=
      ⟨Spec.map (CommRingCat.ofHom (Classical.choose (hmk_ψ (E.symm (embX x)) hv_val))),
        hmemS, rfl⟩
    refine ⟨hmemW, ?_⟩
    apply xCoord_injective
    obtain ⟨_, hw', hy', hz', _⟩ := (Classical.choose_spec (hmk_ψ _ hv_val)).1
    have hhom : specRingHom ((mkBPt (E.symm (embX x)) hv_val).1 ≫ B.p₁) =
        (Classical.choose (hmk_ψ _ hv_val)).comp α := by
      change specRingHom ((Spec.map _ ≫ u) ≫ p₁') = _
      rw [hcomp_p₁, specRingHom_specMap]
    dsimp only [xCoord, bProj]
    rw [hhom]; simp only [RingHom.comp_apply, hw', hy', hz']; exact hv_coord
  have hσ_inv : ∀ e ∈ W, bProj B e ∈ V → σ (bProj B e) = e := by
    rintro e ⟨c, hcS', hcu⟩ heV
    have hσ_eq : σ (bProj B e) = mkBPt (E.symm (embX (bProj B e)))
        (hsymm_valid (bProj B e) heV).1 := dif_pos heV
    rw [hσ_eq]
    have hαc : (specRingHom c).comp α = specRingHom (e.1 ≫ B.p₁) := by
      change _ = specRingHom (e.1 ≫ p₁')
      have hcu' : Spec.map (CommRingCat.ofHom (specRingHom c)) ≫ u = e.1 := by
        rw [spec_map_specRingHom]; exact hcu
      rw [← hcu', hcomp_p₁, specRingHom_specMap]
    have hcid : ((specRingHom c).comp α).comp (algebraMap KC ARing) = RingHom.id KC :=
      hαc.symm ▸ e.2
    have hΦ_vc : Φ (vecOf c) = embX (bProj B e) := by
      ext k; refine Fin.addCases (fun r => ?_) (fun i => ?_) k
      · fin_cases r
        · simp [Φ, top3, embX, vecOf, xCoord, bProj, ← hαc]
        · change vecOf c (Fin.castAdd n idx₁) =
            if useW = true then (xCoord (bProj B e)).2.2 else (xCoord (bProj B e)).2.1
          dsimp only [idx₁, xCoord, bProj]
          simp only [← hαc, RingHom.comp_apply, vecOf]
          split_ifs <;> rfl
        · simp only [Φ, top3, embX, Fin.append_left, Matrix.cons_val_two, Matrix.cons_val_zero,
            eqF, vecOf, Matrix.cons_val_one]
          have hrel := xCoord_rel (bProj B e)
          dsimp only [xCoord, bProj] at hrel
          simp only [← hαc, RingHom.comp_apply] at hrel
          exact sub_eq_zero.mpr hrel
      · simp only [Φ, embX, Fin.append_right, Pi.zero_apply]
        change MvPolynomial.eval (vecOf c) (liftPolyC (f i)) = 0
        rw [evalPoly c hcid (f i), hf_zero i, map_zero, map_zero]
    have hsymm_eq : E.symm (embX (bProj B e)) = vecOf c := by
      rw [← hΦ_vc, ← hE_coe]; exact E.left_inv hcS'.1.1
    have hψ_uniq : Classical.choose (hmk_ψ _ (hsymm_valid (bProj B e) heV).1) =
        specRingHom c := by
      symm
      refine (Classical.choose_spec (hmk_ψ _ (hsymm_valid (bProj B e) heV).1)).2 (specRingHom c) ?_
      rw [hsymm_eq]
      exact ⟨hcid, by simp [vecOf], by simp [vecOf], by simp [vecOf], fun _ => by simp [vecOf]⟩
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (Classical.choose _)) ≫ u = e.1
    rw [hψ_uniq, spec_map_specRingHom]; exact hcu
  have hσ_cont : ContinuousOn σ V := by
    intro x₀ hx₀
    rw [ContinuousWithinAt, Filter.tendsto_def]
    intro N_set hN
    obtain ⟨N₁, hN₁_sub, hN₁_open, hσx₀⟩ := mem_nhds_iff.mp hN
    rcases hN₁_open with ⟨N₀, hN₀_open, rfl⟩
    have hσx₀_eq : σ x₀ = mkBPt (E.symm (embX x₀)) (hsymm_valid x₀ hx₀).1 := dif_pos hx₀
    let c₀' : CPts (Spec (.of Q)) :=
      Spec.map (CommRingCat.ofHom (Classical.choose (hmk_ψ _ (hsymm_valid x₀ hx₀).1)))
    have hc₀'_mem : c₀' ∈ (fun c : CPts (Spec (.of Q)) => c ≫ u) ⁻¹' N₀ := by
      change (mkBPt (E.symm (embX x₀)) (hsymm_valid x₀ hx₀).1).1 ∈ N₀
      rw [← hσx₀_eq]; exact hσx₀
    obtain ⟨mN, qN, ON, hON, hcON, hsubN⟩ :=
      spec_cpts_nhds (hN₀_open.preimage (continuous_cpts_map u)) hc₀'_mem
    have hqN_lift : ∀ l : Fin mN, ∃ P : MvPolynomial (Fin n) ARing, π P = qN l :=
      fun l => hπ_surj (qN l)
    choose PN hPN using hqN_lift
    let g_map : XCPts → (Fin (3 + n) → ℂ) := fun x => E.symm (embX x)
    have hg_cont : ContinuousAt g_map x₀ := by
      have hcont_symm : ContinuousAt E.symm (embX x₀) :=
        E.continuousOn_invFun.continuousAt (E.open_target.mem_nhds hx₀.1.1)
      exact hcont_symm.comp hembX_cont.continuousAt
    let O_vec : Set (Fin (3 + n) → ℂ) :=
      ⋂ l : Fin mN, {v | MvPolynomial.eval v (liftPolyC (PN l)) ∈ ON l}
    have hOvec_open : IsOpen O_vec :=
      isOpen_iInter_of_finite fun l => (hON l).preimage (hpoly_cont _)
    have hg_mem : g_map x₀ ∈ O_vec := Set.mem_iInter.mpr fun l => by
      change MvPolynomial.eval (E.symm (embX x₀)) (liftPolyC (PN l)) ∈ ON l
      have hv_eq := hvec_mk (E.symm (embX x₀)) (hsymm_valid x₀ hx₀).1
      rw [← hv_eq, evalPoly c₀' (by
        rw [specRingHom_specMap]
        exact (Classical.choose_spec (hmk_ψ _ (hsymm_valid x₀ hx₀).1)).1.1) (PN l), hPN l]
      exact hcON l
    have hV_nhds : V ∩ g_map ⁻¹' O_vec ∈ nhdsWithin x₀ V :=
      nhdsWithin_le_nhds (Filter.inter_mem (hV_open.mem_nhds hx₀)
        (hg_cont.preimage_mem_nhds (hOvec_open.mem_nhds hg_mem)))
    refine Filter.mem_of_superset hV_nhds ?_
    rintro x ⟨hxV, hxg⟩
    apply hN₁_sub
    change (σ x).1 ∈ N₀
    rw [show σ x = mkBPt (E.symm (embX x)) (hsymm_valid x hxV).1 from dif_pos hxV]
    refine hsubN fun l => ?_
    have hl := Set.mem_iInter.mp hxg l
    change MvPolynomial.eval (E.symm (embX x)) (liftPolyC (PN l)) ∈ ON l at hl
    let cx := Spec.map (CommRingCat.ofHom (Classical.choose (hmk_ψ _ (hsymm_valid x hxV).1)))
    have hcx_id : ((specRingHom cx).comp α).comp (algebraMap KC ARing) = RingHom.id KC := by
      rw [specRingHom_specMap]
      exact (Classical.choose_spec (hmk_ψ _ (hsymm_valid x hxV).1)).1.1
    rw [← hvec_mk _ (hsymm_valid x hxV).1, evalPoly cx hcx_id (PN l), hPN l] at hl
    exact hl
  exact ⟨W, V, σ, hW_open, hW_sub, hp_W, hV_open, hxp_V, hσ_cont, hσ_mem, hσ_inv⟩

/-- Finite-sheeted evenly covered map predicate. -/
private def IsSimpleCover {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (π : E → X) : Prop :=
  Continuous π ∧
  ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
    ∃ (N : ℕ) (W : Fin N → Set E) (σ : Fin N → X → E),
      (∀ i, IsOpen (W i)) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
      (π ⁻¹' V ⊆ ⋃ i, W i) ∧
      (∀ i, ContinuousOn (σ i) V) ∧
      (∀ i y, y ∈ V → σ i y ∈ W i ∧ π (σ i y) = y) ∧
      (∀ i e, e ∈ W i → π e ∈ V → σ i (π e) = e)

private lemma bibundle_isSimpleCover {S Y : Scheme.{u}} {πY : Y ⟶ S} {H : GroupScheme S}
    {a : GroupSchemeAction H πY} {G' : SchemeGroupoid.{u}}
    (hH : IsFiniteLocallyFree H.π) (hact : IsActionGroupoid H πY a G')
    (B : GroupoidBibundle rootGroupoid G') :
    IsSimpleCover (bProj B) := by
  classical
  obtain ⟨hfib_card, _⟩ := bibundle_fiber_and_tangent hH hact B
  refine ⟨continuous_bProj B, fun x => ?_⟩
  obtain ⟨p₀, hp₀⟩ := bibundle_p₁_cpts_surj B x
  let qS : B.carrier ⟶ S := B.p₂ ≫ eqToHom hact.choose ≫ πY
  obtain ⟨U_S, hs₀, hUS, N, b, hbij⟩ := hH.2 ((p₀.1 ≫ qS).base pt₀)
  obtain ⟨hfin₀, hcard₀, _⟩ := hfib_card p₀.1 hUS ⟨b, hbij⟩ hs₀
  let fibEquiv : ∀ (q : BCPts B) (y : XCPts) (hq : bProj B q = y),
      {e : BCPts B // bProj B e = y} ≃ {e : CPts B.carrier // e ≫ B.p₁ = q.1 ≫ B.p₁} :=
    fun q y hq =>
      { toFun := fun ⟨e, he⟩ => ⟨e.1, congrArg Subtype.val (he.trans hq.symm)⟩
        invFun := fun ⟨e, he⟩ =>
          ⟨⟨e, he.symm ▸ q.2⟩, Subtype.ext (he.trans (congrArg Subtype.val hq))⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hfin_x : Finite {e : BCPts B // bProj B e = x} :=
    Finite.of_equiv _ (fibEquiv p₀ x hp₀).symm
  let ftX : Fintype {e : BCPts B // bProj B e = x} := Fintype.ofFinite _
  have hcard_x : Fintype.card {e : BCPts B // bProj B e = x} = N := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (fibEquiv p₀ x hp₀), hcard₀]
  let pts : Fin N ≃ {e : BCPts B // bProj B e = x} :=
    (Fintype.equivFinOfCardEq hcard_x).symm
  let i₀ : Fin N := pts.symm ⟨p₀, hp₀⟩
  have hpts_i₀ : (pts i₀).1 = p₀ := congrArg Subtype.val (pts.apply_symm_apply ⟨p₀, hp₀⟩)
  have hsep : ∀ i j : Fin N, ∃ A B_set : Set (BCPts B),
      IsOpen A ∧ IsOpen B_set ∧ (i ≠ j → (pts i).1 ∈ A ∧ (pts j).1 ∈ B_set ∧ Disjoint A B_set) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, fun h => False.elim (h hij)⟩
    · have hne : (pts i).1 ≠ (pts j).1 :=
        fun h => hij (pts.injective (Subtype.ext h))
      obtain ⟨A, B_set, hA, hB, hiA, hjB, hdisj⟩ :=
        bibundle_fiber_separated hH hact B ((pts i).2.trans (pts j).2.symm) hne
      exact ⟨A, B_set, hA, hB, fun _ => ⟨hiA, hjB, hdisj⟩⟩
  choose Aset Bset hA_open hB_open hAB using hsep
  let O_S : Set (BCPts B) :=
    Subtype.val ⁻¹' ((fun z : CPts B.carrier => z ≫ qS) ⁻¹' {s : CPts S | s.base pt₀ ∈ U_S})
  have hOS_open : IsOpen O_S :=
    ((isOpen_memAffineCPts hUS).preimage (continuous_cpts_map qS)).preimage continuous_subtype_val
  let Ω : Fin N → Set (BCPts B) := fun i =>
    (⋂ j : Fin N, if i = j then Set.univ else Aset i j) ∩
    (⋂ j : Fin N, if j = i then Set.univ else Bset j i) ∩
    (if i = i₀ then O_S else Set.univ)
  have hΩ_open : ∀ i : Fin N, IsOpen (Ω i) := fun i => by
    refine ((isOpen_iInter_of_finite fun j => ?_).inter
      (isOpen_iInter_of_finite fun j => ?_)).inter ?_
    · by_cases h : i = j <;> simp only [h, ↓reduceIte]
      · exact isOpen_univ
      · exact hA_open i j
    · by_cases h : j = i <;> simp only [h, ↓reduceIte]
      · exact isOpen_univ
      · exact hB_open j i
    · by_cases h : i = i₀ <;> simp only [h, ↓reduceIte]
      · exact hOS_open
      · exact isOpen_univ
  have hΩ_mem : ∀ i : Fin N, (pts i).1 ∈ Ω i := fun i => by
    refine ⟨⟨Set.mem_iInter.mpr fun j => ?_, Set.mem_iInter.mpr fun j => ?_⟩, ?_⟩
    · by_cases h : i = j <;> simp only [h, ↓reduceIte]
      · trivial
      · exact (hAB i j h).1
    · by_cases h : j = i <;> simp only [h, ↓reduceIte]
      · trivial
      · exact (hAB j i h).2.1
    · split_ifs with h
      · subst h; change ((pts i₀).1.1 ≫ qS).base pt₀ ∈ U_S; rw [hpts_i₀]; exact hs₀
      · trivial
  have hΩ_disj : ∀ i j : Fin N, i ≠ j → Disjoint (Ω i) (Ω j) := fun i j hij => by
    refine Set.disjoint_left.mpr fun e hei hej => ?_
    have h₁ : e ∈ Aset i j := by simpa [hij] using Set.mem_iInter.mp hei.1.1 j
    have h₂ : e ∈ Bset i j := by simpa [hij] using Set.mem_iInter.mp hej.1.2 i
    exact Set.disjoint_left.mp (hAB i j hij).2.2 h₁ h₂
  have hloc : ∀ i : Fin N, ∃ (W : Set (BCPts B)) (V : Set XCPts) (σ : XCPts → BCPts B),
      IsOpen W ∧ W ⊆ Ω i ∧ (pts i).1 ∈ W ∧ IsOpen V ∧ x ∈ V ∧ ContinuousOn σ V ∧
      (∀ y ∈ V, σ y ∈ W ∧ bProj B (σ y) = y) ∧
      (∀ e ∈ W, bProj B e ∈ V → σ (bProj B e) = e) := fun i => by
    simpa only [(pts i).2] using
      bibundle_local_section hH hact B (pts i).1 (hΩ_open i) (hΩ_mem i)
  choose W Vloc σ hW_open hW_sub _ hV_open hxV hσ_cont hσ_mem hσ_inv using hloc
  let V : Set XCPts := ⋂ i : Fin N, Vloc i
  have hV_all : IsOpen V := isOpen_iInter_of_finite hV_open
  have hx_all : x ∈ V := Set.mem_iInter.mpr hxV
  have hW_disj : ∀ i j : Fin N, i ≠ j → Disjoint (W i) (W j) :=
    fun i j hij => (hΩ_disj i j hij).mono (hW_sub i) (hW_sub j)
  refine ⟨V, hV_all, hx_all, N, W, σ, hW_open, hW_disj, ?_,
    fun i => (hσ_cont i).mono (Set.iInter_subset Vloc i),
    fun i y hy => hσ_mem i y (Set.mem_iInter.mp hy i),
    fun i e he hy => hσ_inv i e he (Set.mem_iInter.mp hy i)⟩
  intro e hy
  let y : XCPts := bProj B e
  have hy_i : ∀ i : Fin N, y ∈ Vloc i := fun i => Set.mem_iInter.mp hy i
  let q₀ : BCPts B := σ i₀ y
  have hq₀_W : q₀ ∈ W i₀ := (hσ_mem i₀ y (hy_i i₀)).1
  have hq₀_y : bProj B q₀ = y := (hσ_mem i₀ y (hy_i i₀)).2
  have hq₀_U : (q₀.1 ≫ qS).base pt₀ ∈ U_S := by
    have hmem : q₀ ∈ if i₀ = i₀ then O_S else Set.univ := (hW_sub i₀ hq₀_W).2
    rw [if_pos rfl] at hmem; exact hmem
  obtain ⟨hfin_y', hcard_y', _⟩ := hfib_card q₀.1 hUS ⟨b, hbij⟩ hq₀_U
  have hfin_y : Finite {e' : BCPts B // bProj B e' = y} :=
    Finite.of_equiv _ (fibEquiv q₀ y hq₀_y).symm
  let ftY : Fintype {e' : BCPts B // bProj B e' = y} := Fintype.ofFinite _
  have hcard_y : Fintype.card {e' : BCPts B // bProj B e' = y} = N := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (fibEquiv q₀ y hq₀_y), hcard_y']
  let ins : Fin N → {e' : BCPts B // bProj B e' = y} :=
    fun i => ⟨σ i y, (hσ_mem i y (hy_i i)).2⟩
  have hins_inj : Function.Injective ins := fun i j hij => by
    by_contra hne
    have heij : σ i y = σ j y := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hW_disj i j hne) (hσ_mem i y (hy_i i)).1
      (heij.symm ▸ (hσ_mem j y (hy_i j)).1)
  have hins_surj : Function.Surjective ins :=
    ((Fintype.bijective_iff_injective_and_card ins).mpr
      ⟨hins_inj, (Fintype.card_fin N).trans hcard_y.symm⟩).2
  obtain ⟨i, hi⟩ := hins_surj ⟨e, rfl⟩
  have hei : σ i y = e := congrArg Subtype.val hi
  exact Set.mem_iUnion.mpr ⟨i, hei ▸ (hσ_mem i y (hy_i i)).1⟩

/-! ### Section 9. Path and square-homotopy lifting and the monodromy contradiction -/

private lemma IsSimpleCover.unique_lift {E X Z : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Z] [PreconnectedSpace Z]
    {π : E → X} (hπ : IsSimpleCover π) {g₁ g₂ : Z → E}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hcomp : ∀ z, π (g₁ z) = π (g₂ z))
    (z₀ : Z) (hz₀ : g₁ z₀ = g₂ z₀) : g₁ = g₂ := by
  let S : Set Z := {z | g₁ z = g₂ z}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨V, hV, hzV, N, W, σ, hW, _, hcov, _, _, hinv⟩ := hπ.2 (π (g₁ z))
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hzV)
    have hi₂ : g₂ z ∈ W i := (show g₁ z = g₂ z from hz) ▸ hi
    refine ⟨g₁ ⁻¹' W i ∩ g₂ ⁻¹' W i ∩ (π ∘ g₁) ⁻¹' V, ?_,
      (((hW i).preimage hg₁).inter ((hW i).preimage hg₂)).inter (hV.preimage (hπ.1.comp hg₁)),
      ⟨⟨hi, hi₂⟩, hzV⟩⟩
    rintro z' ⟨⟨h₁, h₂⟩, hv⟩
    have hv₂ : π (g₂ z') ∈ V := hcomp z' ▸ hv
    change g₁ z' = g₂ z'
    rw [← hinv i (g₁ z') h₁ hv, ← hinv i (g₂ z') h₂ hv₂, hcomp z']
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨V, hV, hzV, N, W, σ, hW, hdisj, hcov, _, _, hinv⟩ := hπ.2 (π (g₁ z))
    have hzV₂ : π (g₂ z) ∈ V := hcomp z ▸ hzV
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hzV)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hzV₂)
    have hij : i ≠ j := fun heq => hz (by
      subst heq
      change g₁ z = g₂ z
      rw [← hinv i (g₁ z) hi hzV, ← hinv i (g₂ z) hj hzV₂, hcomp z])
    refine ⟨g₁ ⁻¹' W i ∩ g₂ ⁻¹' W j, ?_,
      ((hW i).preimage hg₁).inter ((hW j).preimage hg₂), ⟨hi, hj⟩⟩
    rintro z' ⟨h₁, h₂⟩ heq
    exact Set.disjoint_left.mp (hdisj i j hij) h₁ ((show g₁ z' = g₂ z' from heq) ▸ h₂)
  have hne : (Set.univ ∩ S).Nonempty := ⟨z₀, trivial, hz₀⟩
  have hsub : Set.univ ⊆ S := by
    rcases isPreconnected_univ.subset_or_subset hS_open hSc_open disjoint_compl_right
      (fun x _ => Classical.em (x ∈ S)) with h | h
    · exact h
    · exact False.elim (Set.disjoint_left.mp disjoint_compl_right hz₀ (h (Set.mem_univ z₀)))
  ext z; exact hsub trivial

private lemma IsSimpleCover.lift_elem {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {π : E → X} {V : Set X} {N : ℕ} {W : Fin N → Set E} {σ : Fin N → X → E}
    (hcov : π ⁻¹' V ⊆ ⋃ i, W i) (hσ_cont : ∀ i, ContinuousOn (σ i) V)
    (hσ_mem : ∀ i y, y ∈ V → σ i y ∈ W i ∧ π (σ i y) = y)
    (hσ_inv : ∀ i e, e ∈ W i → π e ∈ V → σ i (π e) = e)
    {Z : Type*} [TopologicalSpace Z] {K : Set Z} {f : Z → X}
    (hf : ContinuousOn f K) (hfV : ∀ z ∈ K, f z ∈ V)
    {z₀ : Z} (hz₀ : z₀ ∈ K) {e₀ : E} (he₀ : π e₀ = f z₀) :
    ∃ g : Z → E, ContinuousOn g K ∧ g z₀ = e₀ ∧ ∀ z ∈ K, π (g z) = f z := by
  have heV : e₀ ∈ π ⁻¹' V := by change π e₀ ∈ V; rw [he₀]; exact hfV z₀ hz₀
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov heV)
  refine ⟨fun z => σ i (f z), (hσ_cont i).comp hf hfV, ?_,
    fun z hz => (hσ_mem i (f z) (hfV z hz)).2⟩
  change σ i (f z₀) = e₀; rw [← he₀]; exact hσ_inv i e₀ hi heV

private lemma paste_closed_continuousOn {Z E : Type*} [TopologicalSpace Z] [TopologicalSpace E]
    {A B : Set Z} (hA : IsClosed A) (hB : IsClosed B)
    {f g : Z → E} (hf : ContinuousOn f A) (hg : ContinuousOn g B)
    (hagree : ∀ z, z ∈ A → z ∈ B → f z = g z) (p : Z → Prop) [DecidablePred p]
    (hpA : ∀ z ∈ A, p z) (hpB : ∀ z ∈ B, ¬ p z → True)
    (hval : ∀ z, (z ∈ A → (if p z then f z else g z) = f z) ∧
      (z ∈ B → (if p z then f z else g z) = g z)) :
    ContinuousOn (fun z => if p z then f z else g z) (A ∪ B) := by
  let _ := hpA; let _ := hpB; let _ := hagree
  let h : Z → E := fun z => if p z then f z else g z
  rw [continuousOn_iff_isClosed]
  intro C hC
  obtain ⟨CA, hCA, hCA_eq⟩ := continuousOn_iff_isClosed.mp hf C hC
  obtain ⟨CB, hCB, hCB_eq⟩ := continuousOn_iff_isClosed.mp hg C hC
  refine ⟨(A ∩ CA) ∪ (B ∩ CB), (hA.inter hCA).union (hB.inter hCB), ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_preimage]
  constructor
  · rintro ⟨hzC, hzA | hzB⟩
    · refine ⟨Or.inl ⟨hzA, ?_⟩, Or.inl hzA⟩
      have : z ∈ f ⁻¹' C ∩ A := ⟨by change f z ∈ C; rwa [← (hval z).1 hzA], hzA⟩
      rw [hCA_eq] at this; exact this.1
    · refine ⟨Or.inr ⟨hzB, ?_⟩, Or.inr hzB⟩
      have : z ∈ g ⁻¹' C ∩ B := ⟨by change g z ∈ C; rwa [← (hval z).2 hzB], hzB⟩
      rw [hCB_eq] at this; exact this.1
  · rintro ⟨⟨hzA, hzCA⟩ | ⟨hzB, hzCB⟩, _⟩
    · have : z ∈ f ⁻¹' C ∩ A := by rw [hCA_eq]; exact ⟨hzCA, hzA⟩
      exact ⟨by rw [(hval z).1 hzA]; exact this.1, Or.inl hzA⟩
    · have : z ∈ g ⁻¹' C ∩ B := by rw [hCB_eq]; exact ⟨hzCB, hzB⟩
      exact ⟨by rw [(hval z).2 hzB]; exact this.1, Or.inr hzB⟩

private lemma compact_lebesgue_number {M ι : Type*} [MetricSpace M] [Nonempty ι] {K : Set M}
    (hK : IsCompact K) {s : ι → Set M} (hs : ∀ i, IsOpen (s i)) (hcov : K ⊆ ⋃ i, s i) :
    ∃ δ > (0 : ℝ), ∀ x ∈ K, ∃ i : ι, Metric.ball x δ ⊆ s i := by
  classical
  have hpt : ∀ x : M, ∃ (i : ι) (r : ℝ), 0 < r ∧ (x ∈ K → Metric.ball x (2 * r) ⊆ s i) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hs i) x hi
      exact ⟨i, ε / 2, half_pos hε, fun _ => by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
    · exact ⟨Classical.arbitrary ι, 1, zero_lt_one, fun h => False.elim (hx h)⟩
  choose idx rad hrad hsub using hpt
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (rad x.1))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad x)⟩)
  by_cases hne : t.Nonempty
  · refine ⟨t.inf' hne (fun x => rad x.1),
      (Finset.lt_inf'_iff hne).mpr fun x _ => hrad x.1, fun y hy => ?_⟩
    have hyU := ht hy
    simp only [Set.mem_iUnion] at hyU
    obtain ⟨x, hxt, hyx⟩ := hyU
    refine ⟨idx x.1, fun z hz => hsub x.1 x.2 ?_⟩
    rw [Metric.mem_ball] at hyx hz ⊢
    have hle : t.inf' hne (fun w => rad w.1) ≤ rad x.1 := Finset.inf'_le (fun w => rad w.1) hxt
    have htr : dist z x.1 ≤ dist z y + dist y x.1 := dist_triangle z y x.1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun y hy => False.elim ?_⟩
    have := ht hy; simp [hne] at this

private lemma IsSimpleCover.lift_path {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {π : E → X} (hπ : IsSimpleCover π) (γ : ℝ → X) (hγ : Continuous γ)
    (e₀ : E) (he₀ : π e₀ = γ 0) :
    ∃ g : ℝ → E, ContinuousOn g (Set.Icc 0 1) ∧ g 0 = e₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, π (g t) = γ t := by
  classical
  choose V hV_open hxV hV_data using hπ.2
  obtain ⟨δ, hδ, hleb⟩ := compact_lebesgue_number isCompact_Icc
    (ι := ℝ) (s := fun t => γ ⁻¹' V (γ t))
    (fun t => (hV_open (γ t)).preimage hγ)
    (fun t _ => Set.mem_iUnion.mpr ⟨t, hxV (γ t)⟩)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (one_div_pos.mpr hδ) hm
  have hstep : ∀ k : ℕ, k < m → ∃ x : X, ∀ t ∈ Set.Icc ((k : ℝ) / m) (((k + 1 : ℕ) : ℝ) / m),
      γ t ∈ V x := fun k hk => by
    have hk0 : (k : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hm_pos).mpr (by exact_mod_cast hk.le)⟩
    obtain ⟨t₀, ht₀⟩ := hleb ((k : ℝ) / m) hk0
    refine ⟨γ t₀, fun t ht => ht₀ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have hdiff : |t - (k : ℝ) / m| ≤ 1 / (m : ℝ) := by
      have h1m : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
      have hstep1 : ((k : ℝ) + 1) / (m : ℝ) - (k : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by ring
      have ht1 : (k : ℝ) / (m : ℝ) ≤ t := ht.1
      have ht2 : t ≤ ((k : ℝ) + 1) / (m : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using ht.2
      rw [abs_le]; constructor <;> linarith
    have hlt : 1 / (m : ℝ) < δ := (one_div_lt hm_pos hδ).mpr hm
    linarith
  have hind : ∀ k : ℕ, k ≤ m →
      ∃ g : ℝ → E, ContinuousOn g (Set.Icc 0 ((k : ℝ) / m)) ∧ g 0 = e₀ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ((k : ℝ) / m), π (g t) = γ t := by
    intro k hk; induction k with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_div, Set.Icc_self]
      exact ⟨fun _ => e₀, continuousOn_const, rfl,
        fun t ht => by rw [Set.mem_singleton_iff.mp ht, he₀]⟩
    | succ k ih =>
      obtain ⟨g₁, hg₁_cont, hg₁_0, hg₁_π⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := hstep k (by omega)
      rcases hV_data x with ⟨N, W, σ, _, _, hcov, hσ_cont, hσ_mem, hσ_inv⟩
      let a : ℝ := (k : ℝ) / m
      let b : ℝ := ((k + 1 : ℕ) : ℝ) / m
      have ha0 : 0 ≤ a := by positivity
      have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hm_pos.le
      obtain ⟨g₂, hg₂_cont, hg₂_a, hg₂_π⟩ := IsSimpleCover.lift_elem
        hcov hσ_cont hσ_mem hσ_inv hγ.continuousOn hx
        (Set.left_mem_Icc.mpr hab) (hg₁_π a ⟨ha0, le_rfl⟩)
      let g : ℝ → E := fun t => if t ≤ a then g₁ t else g₂ t
      have hval : ∀ t, (t ∈ Set.Icc 0 a → g t = g₁ t) ∧ (t ∈ Set.Icc a b → g t = g₂ t) := by
        intro t; refine ⟨fun ht => if_pos ht.2, fun ht => ?_⟩
        dsimp only [g]; split_ifs with h
        · have : t = a := le_antisymm h ht.1; rw [this, hg₂_a]
        · rfl
      have hunion : Set.Icc 0 a ∪ Set.Icc a b = Set.Icc 0 b := Set.Icc_union_Icc_eq_Icc ha0 hab
      have hg_cont : ContinuousOn g (Set.Icc 0 b) := by
        rw [← hunion]
        exact paste_closed_continuousOn isClosed_Icc isClosed_Icc hg₁_cont hg₂_cont
          (fun t h1 h2 => by rw [le_antisymm h1.2 h2.1, hg₂_a]) (· ≤ a)
          (fun _ ht => ht.2) (fun _ _ _ => trivial) hval
      refine ⟨g, hg_cont, by change (if 0 ≤ a then g₁ 0 else g₂ 0) = e₀; rw [if_pos ha0, hg₁_0],
        fun t ht => ?_⟩
      rw [← hunion] at ht
      rcases ht with ht₁ | ht₂
      · rw [(hval t).1 ht₁]; exact hg₁_π t ht₁
      · rw [(hval t).2 ht₂]; exact hg₂_π t ht₂
  obtain ⟨g, hg_cont, hg_0, hg_π⟩ := hind m le_rfl
  rw [div_self hm_pos.ne'] at hg_cont hg_π
  exact ⟨g, hg_cont, hg_0, hg_π⟩

private lemma IsSimpleCover.lift_square {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {π : E → X} (hπ : IsSimpleCover π) (F : ℝ × ℝ → X) (hF : Continuous F)
    (α : ℝ → E) (hα : ContinuousOn α (Set.Icc 0 1))
    (hα_π : ∀ t ∈ Set.Icc (0 : ℝ) 1, π (α t) = F (0, t)) :
    ∃ G : ℝ × ℝ → E, ContinuousOn G (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, G (0, t) = α t) ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, π (G p) = F p := by
  classical
  choose V hV_open hxV hV_data using hπ.2
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hleb⟩ := compact_lebesgue_number hK
    (ι := ℝ × ℝ) (s := fun q => F ⁻¹' V (F q))
    (fun q => (hV_open (F q)).preimage hF)
    (fun q _ => Set.mem_iUnion.mpr ⟨q, hxV (F q)⟩)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (one_div_pos.mpr hδ) hm
  have hlt_δ : 1 / (m : ℝ) < δ := (one_div_lt hm_pos hδ).mpr hm
  have hbox : ∀ j k : ℕ, j < m → k < m → ∃ x : X,
      ∀ p ∈ Set.Icc ((j : ℝ) / m) (((j + 1 : ℕ) : ℝ) / m) ×ˢ
        Set.Icc ((k : ℝ) / m) (((k + 1 : ℕ) : ℝ) / m), F p ∈ V x := fun j k hj hk => by
    let p₀ : ℝ × ℝ := ((j : ℝ) / m, (k : ℝ) / m)
    have hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨by positivity, (div_le_one hm_pos).mpr (by exact_mod_cast hj.le)⟩,
       ⟨by positivity, (div_le_one hm_pos).mpr (by exact_mod_cast hk.le)⟩⟩
    obtain ⟨q₀, hq₀⟩ := hleb p₀ hp₀
    refine ⟨F q₀, fun p ⟨hs, ht⟩ => hq₀ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    push_cast at hs ht
    constructor
    · rw [Real.dist_eq, abs_lt]
      have : ((j : ℝ) + 1) / m - (j : ℝ) / m = 1 / m := by ring
      constructor <;> linarith [hs.1, hs.2]
    · rw [Real.dist_eq, abs_lt]
      have : ((k : ℝ) + 1) / m - (k : ℝ) / m = 1 / m := by ring
      constructor <;> linarith [ht.1, ht.2]
  -- Lift a single vertical strip `[s₁, s₂] × [0, 1]` given its left edge `β` on `[0, 1]`.
  have hstrip : ∀ j : ℕ, j < m → ∀ (β : ℝ → E),
      ContinuousOn β (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, π (β t) = F ((j : ℝ) / m, t)) →
      ∃ H : ℝ × ℝ → E,
        ContinuousOn H (Set.Icc ((j : ℝ) / m) (((j + 1 : ℕ) : ℝ) / m) ×ˢ Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, H ((j : ℝ) / m, t) = β t) ∧
        ∀ p ∈ Set.Icc ((j : ℝ) / m) (((j + 1 : ℕ) : ℝ) / m) ×ˢ Set.Icc (0 : ℝ) 1,
          π (H p) = F p := by
    intro j hj β hβ hβ_π
    let s₁ : ℝ := (j : ℝ) / m
    let s₂ : ℝ := ((j + 1 : ℕ) : ℝ) / m
    have hs₁₂ : s₁ ≤ s₂ := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hm_pos.le
    have hsub : ∀ k : ℕ, k ≤ m →
        ∃ H : ℝ × ℝ → E,
          ContinuousOn H (Set.Icc s₁ s₂ ×ˢ Set.Icc 0 ((k : ℝ) / m)) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) ((k : ℝ) / m), H (s₁, t) = β t) ∧
          ∀ p ∈ Set.Icc s₁ s₂ ×ˢ Set.Icc (0 : ℝ) ((k : ℝ) / m), π (H p) = F p := by
      intro k hk; induction k with
      | zero =>
        simp only [CharP.cast_eq_zero, zero_div, Set.Icc_self]
        obtain ⟨g₀, hg₀_c, hg₀_0, hg₀_π⟩ :=
          hπ.lift_path (fun u => F (s₁ + u * (s₂ - s₁), 0)) (by fun_prop) (β 0)
            (by simpa using hβ_π 0 ⟨le_rfl, zero_le_one⟩)
        have hpos_s : 0 < s₂ - s₁ := by
          dsimp only [s₁, s₂]; push_cast
          have : ((j : ℝ) + 1) / m - (j : ℝ) / m = 1 / m := by ring
          rw [this]; positivity
        let H : ℝ × ℝ → E := fun p => g₀ ((p.1 - s₁) / (s₂ - s₁))
        have hmap : ∀ p : ℝ × ℝ, p ∈ Set.Icc s₁ s₂ ×ˢ ({(0 : ℝ)} : Set ℝ) →
            (p.1 - s₁) / (s₂ - s₁) ∈ Set.Icc (0 : ℝ) 1 := fun p ⟨hs, _⟩ =>
          ⟨div_nonneg (sub_nonneg.mpr hs.1) hpos_s.le,
            (div_le_one hpos_s).mpr (sub_le_sub_right hs.2 s₁)⟩
        refine ⟨H, hg₀_c.comp (by fun_prop) hmap,
          fun t ht => by
            rw [Set.mem_singleton_iff.mp ht]; dsimp only [H]
            rw [sub_self, zero_div, hg₀_0],
          fun p hp => by
            have hp2 : p.2 = 0 := Set.mem_singleton_iff.mp hp.2
            dsimp only [H]; rw [hg₀_π _ (hmap p hp), div_mul_cancel₀ _ hpos_s.ne',
              add_sub_cancel, ← hp2]⟩
      | succ k ih =>
        obtain ⟨H₁, hH₁_c, hH₁_l, hH₁_π⟩ := ih (by omega)
        obtain ⟨x, hx⟩ := hbox j k hj (by omega)
        rcases hV_data x with ⟨N, W, σ, _, _, hcov, hσ_c, hσ_m, hσ_i⟩
        let t₁ : ℝ := (k : ℝ) / m
        let t₂ : ℝ := ((k + 1 : ℕ) : ℝ) / m
        have ht₁₀ : 0 ≤ t₁ := by positivity
        have ht₁₂ : t₁ ≤ t₂ :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hm_pos.le
        have ht₂₁ : t₂ ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hk)
        obtain ⟨H₂, hH₂_c, hH₂_pt, hH₂_π⟩ := IsSimpleCover.lift_elem
          hcov hσ_c hσ_m hσ_i hF.continuousOn hx
          ⟨⟨le_rfl, hs₁₂⟩, ⟨le_rfl, ht₁₂⟩⟩ (hH₁_π (s₁, t₁) ⟨⟨le_rfl, hs₁₂⟩, ⟨ht₁₀, le_rfl⟩⟩)
        -- Match along bottom edge `[s₁, s₂] × {t₁}` and left edge `{s₁} × [t₁, t₂]` by uniqueness!
        have hbot : ∀ s ∈ Set.Icc s₁ s₂, H₂ (s, t₁) = H₁ (s, t₁) := fun s hs => by
          have : PreconnectedSpace (Set.Icc s₁ s₂) := Subtype.preconnectedSpace isPreconnected_Icc
          have heq := hπ.unique_lift (Z := Set.Icc s₁ s₂)
            (g₁ := fun u => H₂ (u.1, t₁)) (g₂ := fun u => H₁ (u.1, t₁))
            (hH₂_c.comp_continuous (continuous_subtype_val.prodMk continuous_const)
              fun u => ⟨u.2, ⟨le_rfl, ht₁₂⟩⟩)
            (hH₁_c.comp_continuous (continuous_subtype_val.prodMk continuous_const)
              fun u => ⟨u.2, ⟨ht₁₀, le_rfl⟩⟩)
            (fun u => (hH₂_π _ ⟨u.2, ⟨le_rfl, ht₁₂⟩⟩).trans (hH₁_π _ ⟨u.2, ⟨ht₁₀, le_rfl⟩⟩).symm)
            ⟨s₁, ⟨le_rfl, hs₁₂⟩⟩ hH₂_pt
          exact congrFun heq ⟨s, hs⟩
        have hleft : ∀ t ∈ Set.Icc t₁ t₂, H₂ (s₁, t) = β t := fun t ht => by
          have : PreconnectedSpace (Set.Icc t₁ t₂) := Subtype.preconnectedSpace isPreconnected_Icc
          have heq := hπ.unique_lift (Z := Set.Icc t₁ t₂)
            (g₁ := fun u => H₂ (s₁, u.1)) (g₂ := fun u => β u.1)
            (hH₂_c.comp_continuous (continuous_const.prodMk continuous_subtype_val)
              fun u => ⟨⟨le_rfl, hs₁₂⟩, u.2⟩)
            (hβ.comp_continuous continuous_subtype_val
              fun u => ⟨ht₁₀.trans u.2.1, u.2.2.trans ht₂₁⟩)
            (fun u => (hH₂_π _ ⟨⟨le_rfl, hs₁₂⟩, u.2⟩).trans
              (hβ_π u.1 ⟨ht₁₀.trans u.2.1, u.2.2.trans ht₂₁⟩).symm)
            ⟨t₁, ⟨le_rfl, ht₁₂⟩⟩ (hH₂_pt.trans (hH₁_l t₁ ⟨ht₁₀, le_rfl⟩))
          exact congrFun heq ⟨t, ht⟩
        let H : ℝ × ℝ → E := fun p => if p.2 ≤ t₁ then H₁ p else H₂ p
        let A := Set.Icc s₁ s₂ ×ˢ Set.Icc 0 t₁
        let B := Set.Icc s₁ s₂ ×ˢ Set.Icc t₁ t₂
        have hunion : A ∪ B = Set.Icc s₁ s₂ ×ˢ Set.Icc 0 t₂ := by
          ext p; simp only [A, B, Set.mem_union, Set.mem_prod, ← and_or_left]
          rw [← Set.mem_union, Set.Icc_union_Icc_eq_Icc ht₁₀ ht₁₂]
        have hval : ∀ p, (p ∈ A → H p = H₁ p) ∧ (p ∈ B → H p = H₂ p) := fun p =>
          ⟨fun hp => if_pos hp.2.2, fun hp => by
            dsimp only [H]; split_ifs with h
            · have hp2 : p.2 = t₁ := le_antisymm h hp.2.1
              rcases p with ⟨ps, pt⟩; dsimp only at hp2; subst hp2
              exact (hbot ps hp.1).symm
            · rfl⟩
        refine ⟨H, ?_, ?_, ?_⟩
        · rw [← hunion]
          exact paste_closed_continuousOn (isClosed_Icc.prod isClosed_Icc)
            (isClosed_Icc.prod isClosed_Icc) hH₁_c hH₂_c
            (fun p h1 h2 => by
              rcases p with ⟨ps, pt⟩
              have : pt = t₁ := le_antisymm h1.2.2 h2.2.1; subst this
              exact (hbot ps h1.1).symm)
            (fun p => p.2 ≤ t₁) (fun _ hp => hp.2.2) (fun _ _ _ => trivial) hval
        · intro t ht
          dsimp only [H]; split_ifs with h
          · exact hH₁_l t ⟨ht.1, h⟩
          · exact hleft t ⟨le_of_not_ge h, ht.2⟩
        · intro p hp
          rw [← hunion] at hp
          rcases hp with hpA | hpB
          · rw [(hval p).1 hpA]; exact hH₁_π p hpA
          · rw [(hval p).2 hpB]; exact hH₂_π p hpB
    obtain ⟨H, hH_c, hH_l, hH_π⟩ := hsub m le_rfl
    rw [div_self hm_pos.ne'] at hH_c hH_l hH_π
    exact ⟨H, hH_c, hH_l, hH_π⟩
  -- Induct horizontally over `j = 0..m` to cover `[0, 1] × [0, 1]`.
  have hhoriz : ∀ j : ℕ, j ≤ m →
      ∃ G : ℝ × ℝ → E, ContinuousOn G (Set.Icc 0 ((j : ℝ) / m) ×ˢ Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, G (0, t) = α t) ∧
        ∀ p ∈ Set.Icc (0 : ℝ) ((j : ℝ) / m) ×ˢ Set.Icc (0 : ℝ) 1, π (G p) = F p := by
    intro j hj; induction j with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_div, Set.Icc_self]
      exact ⟨fun p => α p.2, hα.comp continuous_snd.continuousOn (fun _ hp => hp.2),
        fun _ _ => rfl, fun p hp => by
          rw [hα_π p.2 hp.2]; congr 1; exact Prod.ext (Set.mem_singleton_iff.mp hp.1).symm rfl⟩
    | succ j ih =>
      obtain ⟨G₁, hG₁_c, hG₁_l, hG₁_π⟩ := ih (by omega)
      let s₁ : ℝ := (j : ℝ) / m
      let s₂ : ℝ := ((j + 1 : ℕ) : ℝ) / m
      have hs₁₀ : 0 ≤ s₁ := by positivity
      have hs₁₂ : s₁ ≤ s₂ := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hm_pos.le
      obtain ⟨G₂, hG₂_c, hG₂_l, hG₂_π⟩ := hstrip j (by omega) (fun t => G₁ (s₁, t))
        (hG₁_c.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht => ⟨⟨hs₁₀, le_rfl⟩, ht⟩)
        (fun t ht => hG₁_π (s₁, t) ⟨⟨hs₁₀, le_rfl⟩, ht⟩)
      let G : ℝ × ℝ → E := fun p => if p.1 ≤ s₁ then G₁ p else G₂ p
      let A := Set.Icc 0 s₁ ×ˢ Set.Icc (0 : ℝ) 1
      let B := Set.Icc s₁ s₂ ×ˢ Set.Icc (0 : ℝ) 1
      have hunion : A ∪ B = Set.Icc 0 s₂ ×ˢ Set.Icc (0 : ℝ) 1 := by
        ext p; simp only [A, B, Set.mem_union, Set.mem_prod, ← or_and_right]
        rw [← Set.mem_union, Set.Icc_union_Icc_eq_Icc hs₁₀ hs₁₂]
      have hval : ∀ p, (p ∈ A → G p = G₁ p) ∧ (p ∈ B → G p = G₂ p) := fun p =>
        ⟨fun hp => if_pos hp.1.2, fun hp => by
          dsimp only [G]; split_ifs with h
          · rcases p with ⟨ps, pt⟩
            have : ps = s₁ := le_antisymm h hp.1.1; subst this
            exact (hG₂_l pt hp.2).symm
          · rfl⟩
      refine ⟨G, ?_, fun t ht => by dsimp only [G]; rw [if_pos hs₁₀]; exact hG₁_l t ht, ?_⟩
      · rw [← hunion]
        exact paste_closed_continuousOn (isClosed_Icc.prod isClosed_Icc)
          (isClosed_Icc.prod isClosed_Icc) hG₁_c hG₂_c
          (fun p h1 h2 => by
            rcases p with ⟨ps, pt⟩
            have : ps = s₁ := le_antisymm h1.1.2 h2.1.1; subst this
            exact (hG₂_l pt h1.2).symm)
          (fun p => p.1 ≤ s₁) (fun _ hp => hp.1.2) (fun _ _ _ => trivial) hval
      · intro p hp
        rw [← hunion] at hp
        rcases hp with hpA | hpB
        · rw [(hval p).1 hpA]; exact hG₁_π p hpA
        · rw [(hval p).2 hpB]; exact hG₂_π p hpB
  obtain ⟨G, hG_c, hG_l, hG_π⟩ := hhoriz m le_rfl
  rw [div_self hm_pos.ne'] at hG_c hG_π
  exact ⟨G, hG_c, hG_l, hG_π⟩

private lemma IsSimpleCover.loop_endpoints_eq {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] {π : E → X} (hπ : IsSimpleCover π)
    (H : ℝ × ℝ → X) (hH : Continuous H)
    (hloop : ∀ u ∈ Set.Icc (0 : ℝ) 1, H (u, 0) = H (u, 1))
    (hconst : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (1, s) = H (1, 0))
    (β : ℝ → E) (hβ : ContinuousOn β (Set.Icc 0 1))
    (hβ_π : ∀ s ∈ Set.Icc (0 : ℝ) 1, π (β s) = H (0, s)) :
    β 0 = β 1 := by
  have hI : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨α, hα_c, hα_0, hα_π⟩ :=
    hπ.lift_path (fun u => H (u, 0)) (hH.comp (continuous_id.prodMk continuous_const))
      (β 0) (hβ_π 0 h0)
  obtain ⟨G, hG_c, hG_l, hG_π⟩ :=
    hπ.lift_square (fun p => H (p.2, p.1)) (hH.comp continuous_swap) α hα_c hα_π
  -- `s ↦ G (s, 0)` agrees with `β`.
  have hbot : G (1, 0) = β 1 := by
    have heq := hπ.unique_lift (Z := Set.Icc (0 : ℝ) 1)
      (g₁ := fun s => G (s.1, 0)) (g₂ := fun s => β s.1)
      (hG_c.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun s => ⟨s.2, h0⟩)
      (hβ.comp_continuous continuous_subtype_val fun s => s.2)
      (fun s => (hG_π (s.1, 0) ⟨s.2, h0⟩).trans (hβ_π s.1 s.2).symm)
      ⟨0, h0⟩ ((hG_l 0 h0).trans hα_0)
    exact congrFun heq ⟨1, h1⟩
  -- `s ↦ G (s, 1)` is constant `G (0, 1)`.
  have htop : G (1, 1) = G (0, 1) := by
    have heq := hπ.unique_lift (Z := Set.Icc (0 : ℝ) 1)
      (g₁ := fun s => G (s.1, 1)) (g₂ := fun _ => G (0, 1))
      (hG_c.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun s => ⟨s.2, h1⟩)
      continuous_const
      (fun s => (hG_π (s.1, 1) ⟨s.2, h1⟩).trans
        ((hconst s.1 s.2).trans (hG_π (0, 1) ⟨h0, h1⟩).symm))
      ⟨0, h0⟩ rfl
    exact congrFun heq ⟨1, h1⟩
  -- `u ↦ G (1, u)` agrees with `u ↦ G (0, u)` since they agree at `u = 1`.
  have hright : G (1, 0) = G (0, 0) := by
    have heq := hπ.unique_lift (Z := Set.Icc (0 : ℝ) 1)
      (g₁ := fun u => G (1, u.1)) (g₂ := fun u => G (0, u.1))
      (hG_c.comp_continuous (continuous_const.prodMk continuous_subtype_val) fun u => ⟨h1, u.2⟩)
      (hG_c.comp_continuous (continuous_const.prodMk continuous_subtype_val) fun u => ⟨h0, u.2⟩)
      (fun u => (hG_π (1, u.1) ⟨h1, u.2⟩).trans
        ((hloop u.1 u.2).symm.trans (hG_π (0, u.1) ⟨h0, u.2⟩).symm))
      ⟨1, h1⟩ htop
    exact congrFun heq ⟨0, h0⟩
  exact hα_0.symm.trans ((hG_l 0 h0).symm.trans (hright.symm.trans hbot))

private lemma exp_neg_two_pi_I : Complex.exp ((-2 * Real.pi : ℝ) * Complex.I) = 1 := by
  have h : ((-2 * Real.pi : ℝ) * Complex.I) = -(2 * (Real.pi * Complex.I)) := by
    push_cast; ring
  rw [h, Complex.exp_neg, two_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  norm_num

private noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma clamp01_continuous : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp01_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  dsimp only [clamp01]; rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma clamp01_mem (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma square_rel (s t : ℝ) :
    let tc := clamp01 t
    (((Real.sqrt (tc * (1 - tc)) : ℝ) : ℂ) *
      Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I)) ^ 2 *
      Complex.exp (((-2 * Real.pi * s : ℝ) : ℂ) * Complex.I) =
      (tc : ℂ) * (1 - (tc : ℂ)) := by
  intro tc
  have htc := clamp01_mem t
  have hnn : 0 ≤ tc * (1 - tc) := mul_nonneg htc.1 (sub_nonneg.mpr htc.2)
  rw [mul_pow, mul_assoc]
  have hexp : Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I) ^ 2 *
      Complex.exp (((-2 * Real.pi * s : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : ((Real.pi * s : ℝ) : ℂ) * Complex.I + ((Real.pi * s : ℝ) : ℂ) * Complex.I +
        ((-2 * Real.pi * s : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  rw [hexp, mul_one, ← Complex.ofReal_pow, Real.sq_sqrt hnn]
  push_cast; rfl

private lemma not_equiv_actionGroupoid {S Y : Scheme.{u}} {πY : Y ⟶ S} {H : GroupScheme S}
    {a : GroupSchemeAction H πY} {G' : SchemeGroupoid.{u}}
    (hH : IsFiniteLocallyFree H.π) (hact : IsActionGroupoid H πY a G') :
    ¬ IsEquivalentGroupoid rootGroupoid G' := by
  rintro ⟨B⟩
  have hcov : IsSimpleCover (bProj B) := bibundle_isSimpleCover hH hact B
  let F : ℝ × ℝ → XCPts := fun p =>
    let tc := clamp01 p.2
    mkXPt (((Real.sqrt (tc * (1 - tc)) : ℝ) : ℂ) *
        Complex.exp (((Real.pi * p.1 : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((-2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I))
      (tc : ℂ) (square_rel p.1 p.2)
  have hF_cont : Continuous F := by
    refine continuous_mkXPt_of _ _ _ ?_ ?_ ?_ (fun p => square_rel p.1 p.2)
    · have htc : Continuous (fun p : ℝ × ℝ => clamp01 p.2) :=
        clamp01_continuous.comp continuous_snd
      refine (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (htc.mul (continuous_const.sub htc)))).mul ?_
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)).mul
          continuous_const)
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)).mul
          continuous_const)
    · exact Complex.continuous_ofReal.comp (clamp01_continuous.comp continuous_snd)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hF_01 : xCoord (F (0, 1)) = (0, 1, 1) := by
    dsimp only [F]; rw [xCoord_mkXPt, clamp01_eq h1]; simp
  have hF_00 : xCoord (F (0, 0)) = (0, 1, 0) := by
    dsimp only [F]; rw [xCoord_mkXPt, clamp01_eq h0]; simp
  obtain ⟨p₁, hp₁⟩ := bibundle_p₁_cpts_surj B (F (0, 1))
  have hτ_p₁ : τMap B p₁ = p₁ := τMap_fixed_c₁ B p₁ (by rw [hp₁, hF_01])
  -- Lift `u ↦ F (0, 1 - u)` starting at `p₁`, and reverse to obtain `α` lifting `t ↦ F (0, t)`.
  obtain ⟨γ_rev, hγ_c, hγ_0, hγ_π⟩ := hcov.lift_path (fun u => F (0, 1 - u))
    (hF_cont.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))
    p₁ (by simpa using hp₁)
  let α : ℝ → BCPts B := fun t => γ_rev (1 - t)
  have hrev_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hα_c : ContinuousOn α (Set.Icc 0 1) :=
    hγ_c.comp (continuous_const.sub continuous_id).continuousOn hrev_mem
  have hα_1 : α 1 = p₁ := by dsimp only [α]; rw [sub_self, hγ_0]
  have hα_π : ∀ t ∈ Set.Icc (0 : ℝ) 1, bProj B (α t) = F (0, t) := fun t ht => by
    dsimp only [α]; rw [hγ_π (1 - t) (hrev_mem t ht), sub_sub_cancel]
  let p₀ : BCPts B := α 0
  have hτ_p₀ : τMap B p₀ ≠ p₀ := τMap_ne_c₀ B p₀ (by rw [hα_π 0 h0, hF_00])
  -- Lift the square homotopy `F` with left edge `α`.
  obtain ⟨G, hG_c, hG_l, hG_π⟩ := hcov.lift_square F hF_cont α hα_c hα_π
  -- Top edge `s ↦ G (s, 1)` has `G (0, 1) = G (1, 1)` via contraction in `{w = 0, z = 1}`.
  let H₁ : ℝ × ℝ → XCPts := fun q =>
    mkXPt 0 (((1 - q.1 : ℝ) : ℂ) * Complex.exp (((-2 * Real.pi * q.2 : ℝ) : ℂ) * Complex.I))
      1 (by norm_num)
  have hH₁_c : Continuous H₁ := continuous_mkXPt_of _ _ _ continuous_const
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)).mul
          continuous_const)))
    continuous_const (fun _ => by norm_num)
  have htop_eq : G (0, 1) = G (1, 1) := hcov.loop_endpoints_eq H₁ hH₁_c
    (fun u _ => xCoord_injective (by
      simp only [H₁, xCoord_mkXPt, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        mul_one, exp_neg_two_pi_I]))
    (fun s _ => xCoord_injective (by simp [H₁, xCoord_mkXPt]))
    (fun s => G (s, 1))
    (hG_c.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, h1⟩)
    (fun s hs => (hG_π (s, 1) ⟨hs, h1⟩).trans (xCoord_injective (by
      simp [F, H₁, xCoord_mkXPt, clamp01_eq h1])))
  -- Bottom edge `s ↦ G (s, 0)` has `G (0, 0) = G (1, 0)` via contraction in `{w = 0, z = 0}`.
  let H₀ : ℝ × ℝ → XCPts := fun q =>
    mkXPt 0 (((1 - q.1 : ℝ) : ℂ) * Complex.exp (((-2 * Real.pi * q.2 : ℝ) : ℂ) * Complex.I))
      0 (by norm_num)
  have hH₀_c : Continuous H₀ := continuous_mkXPt_of _ _ _ continuous_const
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)).mul
          continuous_const)))
    continuous_const (fun _ => by norm_num)
  have hbot_eq : G (0, 0) = G (1, 0) := hcov.loop_endpoints_eq H₀ hH₀_c
    (fun u _ => xCoord_injective (by
      simp only [H₀, xCoord_mkXPt, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        mul_one, exp_neg_two_pi_I]))
    (fun s _ => xCoord_injective (by simp [H₀, xCoord_mkXPt]))
    (fun s => G (s, 0))
    (hG_c.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, h0⟩)
    (fun s hs => (hG_π (s, 0) ⟨hs, h0⟩).trans (xCoord_injective (by
      simp [F, H₀, xCoord_mkXPt, clamp01_eq h0])))
  -- Compare `t ↦ G (1, t)` and `t ↦ τMap B (α t)` along `[0, 1]`.
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hright_proj : ∀ t : Set.Icc (0 : ℝ) 1, bProj B (G (1, t.1)) = bProj B (τMap B (α t.1)) :=
    fun t => xCoord_injective (by
      rw [hG_π (1, t.1) ⟨h1, t.2⟩, xCoord_bProj_τMap, hα_π t.1 t.2]
      dsimp only [F]
      simp only [xCoord_mkXPt, mul_one, mul_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, exp_neg_two_pi_I]
      have hpi : Complex.exp (((Real.pi : ℝ) : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
      rw [hpi, mul_neg_one])
  have hright_1 : G (1, 1) = τMap B (α 1) := by
    rw [← htop_eq, hG_l 1 h1, hα_1, hτ_p₁]
  have hright_eq := hcov.unique_lift (Z := Set.Icc (0 : ℝ) 1)
    (g₁ := fun t => G (1, t.1)) (g₂ := fun t => τMap B (α t.1))
    (hG_c.comp_continuous (continuous_const.prodMk continuous_subtype_val) fun t => ⟨h1, t.2⟩)
    ((continuous_τMap B).comp (hα_c.comp_continuous continuous_subtype_val fun t => t.2))
    hright_proj ⟨1, h1⟩ hright_1
  have h0_eq : G (1, 0) = τMap B p₀ := congrFun hright_eq ⟨0, h0⟩
  have hp₀_eq : p₀ = τMap B p₀ := by
    calc p₀ = G (0, 0) := (hG_l 0 h0).symm
      _ = G (1, 0) := hbot_eq
      _ = τMap B p₀ := h0_eq
  exact hτ_p₀ hp₀_eq.symm

end MO454585

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454585.main) := fun h => by
  obtain ⟨S, Y, πY, H, a, G', _, hH, hact, heq⟩ :=
    h MO454585.rootGroupoid
      (inferInstance : AlgebraicGeometry.IsAffine MO454585.XObj)
      (inferInstance : AlgebraicGeometry.IsAffine MO454585.RMor)
      MO454585.isFiniteLocallyFree_src
      MO454585.isFiniteLocallyFree_tgt
  exact MO454585.not_equiv_actionGroupoid hH hact heq
