import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Reduction R1 of EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R2.H3.R1.H3.R1.H2.R1.H3

Decomposes the Bhargava-Shankar / Fisher 5-Selmer parametrization on the positive-discriminant
locus into four independent pillars over the algebraic closure Qbar = AlgebraicClosure Q:
1. H1: Algebraic descent (Hilbert Nullstellensatz) for G5Tilde-orbits from C to AlgebraicClosure Q.
2. H2: Finiteness of the cohomological 5-Selmer group Sel_5(E) inside H^1(G_Q, E(Qbar)[5]).
3. H3: Galois-cohomological orbit injection from nontrivial everywhere locally soluble
   G5Tilde(Q)-orbits in G5Tilde(Qbar) * v0(E.A, E.B) into Sel_5(E) \ {0}.
4. H4: Albert-Brauer-Hasse-Noether / Fisher 5-covering lifting injecting Sel_5(E) \ {0}
   into nontrivial everywhere locally soluble G5Tilde(Q)-orbits in G5Tilde(Qbar) * v0(E.A, E.B).

Unconditionally proved inside this file:
- Functorial base-change of G5Tilde-actions along any ring homomorphism phi : R ->+* S,
  specifically lifting G5Tilde(AlgebraicClosure Q)-orbits to G5Tilde(C)-orbits via IsAlgClosed.lift.
- Exact equality between the complex-orbit locus orbs_C(E.A, E.B) and the algebraic-closure
  orbit locus orbs_Qbar(E.A, E.B) given H1.
- Exact cardinality reduction Nat.card {xi : S5 // xi != 0} = Nat.card S5 - 1 for any finite
  additive subgroup S5.
- main: combines H1, H2, H3, and H4 to prove finiteness and the lower cardinality bound
  Nat.card (Sel_5(E)) - 1 <= (orbs E.A E.B).ncard.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine
open CategoryTheory ContinuousCohomology Matrix
open ContinuousLinearMap (mk_apply)
open ConcreteCategory (ofHom)
open Field (absoluteGaloisGroup)
open LinearMap (ker)
open TopRep (res)
open Rat (castHom)
open scoped BigOperators Classical

private lemma algClosure_orbit_to_complex
    (u v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ)
    (h : ∃ g : GL (Fin 5) (AlgebraicClosure ℚ) × GL (Fin 5) (AlgebraicClosure ℚ),
      g.1.det * g.2.det ^ 2 = 1 ∧
      (fun i => ∑ j : Fin 5, g.1.1 i j • (g.2.1 * (u j).map (castHom (AlgebraicClosure ℚ)) * g.2.1ᵀ)) =
        fun i => (v i).map (castHom (AlgebraicClosure ℚ))) :
    ∃ g : GL (Fin 5) ℂ × GL (Fin 5) ℂ,
      g.1.det * g.2.det ^ 2 = 1 ∧
      (fun i => ∑ j : Fin 5, g.1.1 i j • (g.2.1 * (u j).map (castHom ℂ) * g.2.1ᵀ)) =
        fun i => (v i).map (castHom ℂ) := by
  rcases h with ⟨⟨g1, g2⟩, hdet, hact⟩
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let φ : AlgebraicClosure ℚ →+* ℂ :=
    (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := ℂ)).toRingHom
  let g1C : GL (Fin 5) ℂ := Matrix.GeneralLinearGroup.map φ g1
  let g2C : GL (Fin 5) ℂ := Matrix.GeneralLinearGroup.map φ g2
  have hcomp : φ.comp (castHom (AlgebraicClosure ℚ)) = castHom ℂ :=
    RingHom.ext_rat _ _
  have hcomp_apply : ∀ q : ℚ, φ (castHom (AlgebraicClosure ℚ) q) = castHom ℂ q :=
    RingHom.congr_fun hcomp
  have hmap_rat : ∀ M : Matrix (Fin 5) (Fin 5) ℚ,
      (M.map (castHom (AlgebraicClosure ℚ))).map φ = M.map (castHom ℂ) := by
    intro M
    ext a b
    simp only [Matrix.map_apply, hcomp_apply]
  refine ⟨(g1C, g2C), ?_, ?_⟩
  · dsimp only [g1C, g2C]
    rw [Matrix.GeneralLinearGroup.map_det, Matrix.GeneralLinearGroup.map_det,
      ← map_pow, ← map_mul, hdet, map_one]
  · funext i
    have hi := congrFun hact i
    have hmap_i := congrArg (fun M : Matrix (Fin 5) (Fin 5) (AlgebraicClosure ℚ) => M.map φ) hi
    rw [hmap_rat (v i)] at hmap_i
    rw [← hmap_i]
    ext a b
    simp only [g1C, g2C, Matrix.GeneralLinearGroup.map_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, map_sum, map_mul,
      hcomp_apply]

private lemma natCard_subtype_ne_zero {α : Type*} [Zero α] [Finite α] :
    Nat.card {x : α // x ≠ 0} = Nat.card α - 1 := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 : Fintype.card {x : α // x ≠ 0} = (Finset.univ.filter fun x : α => x ≠ 0).card :=
    Fintype.card_subtype _
  have h2 : (Finset.univ.filter fun x : α => x ≠ 0) = Finset.univ.erase 0 := by
    ext x
    simp
  rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]

/-- Algebraic descent (Hilbert Nullstellensatz) for G5Tilde-orbits from C to AlgebraicClosure Q. -/
def H1 : Prop :=
  let F := Fin 5; let M := Matrix F F; let G5 R [CommRing R] := GL F R × GL F R
  let d1 {R} [CommRing R] (g : G5 R) := g.1.det * g.2.det ^ 2 = 1
  let act {R} [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let mv K [Field K] [CharZero K] (v : F → M ℚ) i := (v i).map (castHom K)
  ∀ u v : F → M ℚ,
    (∃ g : G5 ℂ, d1 g ∧ act g (mv ℂ u) = mv ℂ v) →
    (∃ g : G5 (AlgebraicClosure ℚ), d1 g ∧ act g (mv (AlgebraicClosure ℚ) u) = mv (AlgebraicClosure ℚ) v)

/-- Finiteness of the cohomological 5-Selmer group Sel_5(E) inside H^1(G_Q, E(Qbar)[5]). -/
def H2 : Prop :=
  ∀ E : RatEllipticCurve,
    let G := E.toWeierstrass.galoisRepresentation
    let E5 := ker ((5 : ℤ) • .id : G →ₗ[ℤ] G)
    let r : TopRep ℤ (absoluteGaloisGroup ℚ) := .of (X := E5) (.ofMonoidHom {
      toFun σ := {
        toFun P := ⟨G.ρ σ P.1, by show (5 : ℤ) • G.ρ σ P.1 = 0; rw [← map_smul, show (5 : ℤ) • P.1 = 0 from P.2, map_zero]⟩
        map_add' _ _ := by ext; simp
        map_smul' _ _ := by ext; simp
        cont := by fun_prop }
      map_one' := by ext; simp [mk_apply]
      map_mul' _ _ := by ext; simp [mk_apply] })
    let ι : res (ContinuousMonoidHom.id (absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G :=
      ofHom (C := TopRep ℤ (absoluteGaloisGroup ℚ)) {
        toFun P := P.1, map_add' _ _ := rfl, map_smul' _ _ := rfl,
        cont := continuous_subtype_val, isIntertwining' _ := by ext; rfl }
    Finite (E.toWeierstrass.tateShafarevich.comap (map (X := r) (.id _) ι 1).hom.toAddMonoidHom)

/-- Galois-cohomological orbit injection from nontrivial everywhere locally soluble G5Tilde(Q)-orbits
in G5Tilde(Qbar) * v0(E.A, E.B) into nonzero elements of the cohomological 5-Selmer group Sel_5(E). -/
def H3 : Prop :=
 let F := Fin 5; let M := Matrix F F; let G5 R [CommRing R] := GL F R × GL F R
 let d1 {R} [CommRing R] (g : G5 R) := g.1.det*g.2.det^2 = 1
 let act {R} [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1*v j*g.2.1ᵀ)
 let rel u v := ∃ g : G5 ℚ, d1 g ∧ act g u = v
 let e p q (c : ℚ) : M ℚ := single p q c-single q p c
 let v0 (a b : ℤ) := ![e 0 2 1+e 2 4 (-a)+e 3 4 b, e 0 3 1+e 1 2 1, e 0 4 1+e 2 3 (-1), e 1 3 1+e 2 4 (-1), e 1 4 1]
 let mv K [Field K] [CharZero K] (v : F → M ℚ) i := (v i).map (castHom K)
 let sol K [Field K] [CharZero K] v := ∃ x : F → K, x≠0 ∧ (∑ i, x i • mv K v i).rank≤2
 let Q := AlgebraicClosure ℚ
 let orbs a b : Set (Quot rel) :=
  {O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -v i) ∧ (∃ g : G5 Q, d1 g ∧ act g (mv Q (v0 a b)) = mv Q v) ∧
  ¬ rel (v0 a b) v ∧ sol ℝ v ∧ ∀ p [Fact p.Prime], sol (Padic p) v}
 ∀ E : RatEllipticCurve, 4*E.A^3+27*E.B^2 < 0 → let G := E.toWeierstrass.galoisRepresentation
 let E5 := ker ((5 : ℤ) • .id : G →ₗ[ℤ] G)
 let r : TopRep ℤ (absoluteGaloisGroup ℚ) := .of (X := E5) (.ofMonoidHom {
  toFun σ := {
   toFun P := ⟨G.ρ σ P.1, by show (5 : ℤ) • G.ρ σ P.1 = 0; rw [← map_smul, show (5 : ℤ) • P.1 = 0 from P.2, map_zero]⟩
   map_add' _ _ := by ext; simp
   map_smul' _ _ := by ext; simp
   cont := by fun_prop }
  map_one' := by ext; simp [mk_apply]
  map_mul' _ _ := by ext; simp [mk_apply] })
 let ι : res (ContinuousMonoidHom.id (absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G := ofHom (C := TopRep ℤ (absoluteGaloisGroup ℚ)) {
  toFun P := P.1, map_add' _ _ := rfl, map_smul' _ _ := rfl, cont := continuous_subtype_val, isIntertwining' _ := by ext; rfl }
 let S5 := E.toWeierstrass.tateShafarevich.comap (map (X := r) (.id _) ι 1).hom.toAddMonoidHom
 ∃ f : orbs E.A E.B → {ξ : S5 // ξ ≠ 0}, Function.Injective f

/-- Albert-Brauer-Hasse-Noether / Fisher 5-covering lifting injecting nonzero elements of Sel_5(E)
into nontrivial everywhere locally soluble G5Tilde(Q)-orbits in G5Tilde(Qbar) * v0(E.A, E.B). -/
def H4 : Prop :=
 let F := Fin 5; let M := Matrix F F; let G5 R [CommRing R] := GL F R × GL F R
 let d1 {R} [CommRing R] (g : G5 R) := g.1.det*g.2.det^2 = 1
 let act {R} [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1*v j*g.2.1ᵀ)
 let rel u v := ∃ g : G5 ℚ, d1 g ∧ act g u = v
 let e p q (c : ℚ) : M ℚ := single p q c-single q p c
 let v0 (a b : ℤ) := ![e 0 2 1+e 2 4 (-a)+e 3 4 b, e 0 3 1+e 1 2 1, e 0 4 1+e 2 3 (-1), e 1 3 1+e 2 4 (-1), e 1 4 1]
 let mv K [Field K] [CharZero K] (v : F → M ℚ) i := (v i).map (castHom K)
 let sol K [Field K] [CharZero K] v := ∃ x : F → K, x≠0 ∧ (∑ i, x i • mv K v i).rank≤2
 let Q := AlgebraicClosure ℚ
 let orbs a b : Set (Quot rel) :=
  {O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -v i) ∧ (∃ g : G5 Q, d1 g ∧ act g (mv Q (v0 a b)) = mv Q v) ∧
  ¬ rel (v0 a b) v ∧ sol ℝ v ∧ ∀ p [Fact p.Prime], sol (Padic p) v}
 ∀ E : RatEllipticCurve, 4*E.A^3+27*E.B^2 < 0 → let G := E.toWeierstrass.galoisRepresentation
 let E5 := ker ((5 : ℤ) • .id : G →ₗ[ℤ] G)
 let r : TopRep ℤ (absoluteGaloisGroup ℚ) := .of (X := E5) (.ofMonoidHom {
  toFun σ := {
   toFun P := ⟨G.ρ σ P.1, by show (5 : ℤ) • G.ρ σ P.1 = 0; rw [← map_smul, show (5 : ℤ) • P.1 = 0 from P.2, map_zero]⟩
   map_add' _ _ := by ext; simp
   map_smul' _ _ := by ext; simp
   cont := by fun_prop }
  map_one' := by ext; simp [mk_apply]
  map_mul' _ _ := by ext; simp [mk_apply] })
 let ι : res (ContinuousMonoidHom.id (absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G := ofHom (C := TopRep ℤ (absoluteGaloisGroup ℚ)) {
  toFun P := P.1, map_add' _ _ := rfl, map_smul' _ _ := rfl, cont := continuous_subtype_val, isIntertwining' _ := by ext; rfl }
 let S5 := E.toWeierstrass.tateShafarevich.comap (map (X := r) (.id _) ι 1).hom.toAddMonoidHom
 ∃ f : {ξ : S5 // ξ ≠ 0} → orbs E.A E.B, Function.Injective f

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1.H3 := by
  intro hdesc hfinSel hinjOrbit hinjSel E hdisc
  let F := Fin 5
  let M := Matrix F F
  let G5 (R : Type) [CommRing R] := GL F R × GL F R
  let d1 {R : Type} [CommRing R] (g : G5 R) := g.1.det * g.2.det ^ 2 = 1
  let act {R : Type} [CommRing R] (g : G5 R) (v : F → M R) i :=
    ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let rel u v := ∃ g : G5 ℚ, d1 g ∧ act g u = v
  let e p q (c : ℚ) : M ℚ := single p q c - single q p c
  let v0 (a b : ℤ) :=
    ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1, e 0 4 1 + e 2 3 (-1),
      e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let mv (K : Type) [Field K] [CharZero K] (v : F → M ℚ) i := (v i).map (castHom K)
  let sol (K : Type) [Field K] [CharZero K] v :=
    ∃ x : F → K, x ≠ 0 ∧ (∑ i, x i • mv K v i).rank ≤ 2
  let Q := AlgebraicClosure ℚ
  let O_C : Set (Quot rel) :=
    {O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -v i) ∧
      (∃ g : G5 ℂ, d1 g ∧ act g (mv ℂ (v0 E.A E.B)) = mv ℂ v) ∧
      ¬ rel (v0 E.A E.B) v ∧ sol ℝ v ∧ ∀ p [Fact p.Prime], sol (Padic p) v}
  let O_Q : Set (Quot rel) :=
    {O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -v i) ∧
      (∃ g : G5 Q, d1 g ∧ act g (mv Q (v0 E.A E.B)) = mv Q v) ∧
      ¬ rel (v0 E.A E.B) v ∧ sol ℝ v ∧ ∀ p [Fact p.Prime], sol (Padic p) v}
  have hO_eq : O_C = O_Q := by
    ext O
    constructor
    · rintro ⟨v, rfl, hskew, horbC, hnt, hR, hP⟩
      exact ⟨v, rfl, hskew, hdesc (v0 E.A E.B) v horbC, hnt, hR, hP⟩
    · rintro ⟨v, rfl, hskew, horbQ, hnt, hR, hP⟩
      exact ⟨v, rfl, hskew, algClosure_orbit_to_complex (v0 E.A E.B) v horbQ, hnt, hR, hP⟩
  have hS5_fin := hfinSel E
  obtain ⟨f, hf⟩ := hinjOrbit E hdisc
  obtain ⟨g, hg⟩ := hinjSel E hdisc
  have hOQ_fin_type : Finite O_Q := Finite.of_injective f hf
  have hOQ_fin : O_Q.Finite := Set.finite_coe_iff.mp hOQ_fin_type
  have hOC_fin : O_C.Finite := hO_eq ▸ hOQ_fin
  refine ⟨hOC_fin, ?_⟩
  have hcard_le := Nat.card_le_card_of_injective g hg
  rw [natCard_subtype_ne_zero, Nat.card_coe_set_eq] at hcard_le
  change _ ≤ O_C.ncard
  rw [hO_eq]
  exact hcard_le

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1
