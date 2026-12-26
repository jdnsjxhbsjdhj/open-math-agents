import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2_H3_R1_H2_R1
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-!
Reduction R1 of
EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R2.H3.R1.H2.R1.H2

Decomposes the Bhargava-Shankar / Fisher 5-Selmer orbit parametrization for positive-discriminant
rational elliptic curves (4*A^3 + 27*B^2 < 0) into four canonical arithmetic-geometry pillars:
1. H1: Finiteness of the cohomological 5-Selmer group (Weak Mordell-Weil, Silverman Ch. X Thm 4.2).
2. H2: Stabilizer / Heisenberg isomorphism evalInf : Stab_{G5Bar(Qbar)}(v0(E.A, E.B)) ~= E(Qbar)[5]
   given explicitly by evaluating the action of g.1^(-1) at the point at infinity O_E = [0:0:0:0:1].
3. H3: Local solubility at R and all Q_p implies the 5-covering cocycle is locally a coboundary
   in E(Qbar) at every infinite and finite place of Q (local point + Greenberg approximation).
4. H4: Surjectivity of the orbit parametrization onto Sel_5(E) (O'Neil / Fisher / ABHN Brauer
   obstruction vanishing).

Unconditionally proved inside this file:
- Nullstellensatz descent between G5Tilde(C)-orbits and G5Tilde(Qbar)-orbits on rational vectors.
- 3x3 minor Weierstrass verification proving that row 4 of g.1^(-1) for any stabilizer element
  g of v0(E.A, E.B) defines a unique nonsingular point of E(Qbar) via ptOf, equivariantly for G_Q.
- Hilbert's Theorem 90 over Qbar/Q and Galois descent of fixed matrices to G5Tilde(Q), proving
  unconditionally that cohomologous 5-covering cocycles yield the same G5Tilde(Q)-orbit.
- Explicit continuous 1-cocycle characterization of continuousCohomology 1 for discrete G_Q-modules
  with open point stabilizers, identifying Sel_5(E) inside H^1_cont(G_Q, E(Qbar)[5]) with locally
  constant 5-torsion 1-cocycles that are locally coboundaries in E(Qbar) at all places of Q.
- main: assembles H1, H2, H3, and H4 to prove both O.Finite and |Sel_5(E)| - 1 <= O.ncard.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2_H3_R1_H2_R1_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine
open CategoryTheory ContinuousCohomology Filter Finset Matrix Field NumberField IsDedekindDomain
open ContinuousLinearMap (mk_apply)
open ConcreteCategory (ofHom)
open LinearMap (ker)
open TopRep (res)
open Rat (castHom)
open scoped BigOperators Topology Classical

/- Part 1: Basic G5Tilde action, Galois action, and Kostant model helpers -/

private abbrev Qbar := AlgebraicClosure ℚ
private abbrev GQ := Field.absoluteGaloisGroup ℚ
private abbrev G5 (R : Type*) [CommRing R] := GL (Fin 5) R × GL (Fin 5) R

private def d1 {R : Type*} [CommRing R] (g : G5 R) : Prop :=
  g.1.det * g.2.det ^ 2 = 1

private def act {R : Type*} [CommRing R] (g : G5 R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) : Fin 5 → Matrix (Fin 5) (Fin 5) R :=
  fun i => ∑ j : Fin 5, (g.1 : Matrix (Fin 5) (Fin 5) R) i j •
    ((g.2 : Matrix (Fin 5) (Fin 5) R) * v j * (g.2 : Matrix (Fin 5) (Fin 5) R)ᵀ)

private def mv (K : Type*) [Field K] [CharZero K] (v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) :
    Fin 5 → Matrix (Fin 5) (Fin 5) K :=
  fun i => (v i).map (Rat.castHom K)

private def elemSkew (p q : Fin 5) (c : ℚ) : Matrix (Fin 5) (Fin 5) ℚ :=
  single p q c - single q p c

private def v0 (a b : ℤ) : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ :=
  ![elemSkew 0 2 1 + elemSkew 2 4 (-a) + elemSkew 3 4 b,
    elemSkew 0 3 1 + elemSkew 1 2 1,
    elemSkew 0 4 1 + elemSkew 2 3 (-1),
    elemSkew 1 3 1 + elemSkew 2 4 (-1),
    elemSkew 1 4 1]

private noncomputable def mG (σ : GQ) : GL (Fin 5) Qbar →* GL (Fin 5) Qbar :=
  Units.map σ.toAlgHom.toRingHom.mapMatrix.toMonoidHom

private noncomputable def galG5 (σ : GQ) (g : G5 Qbar) : G5 Qbar :=
  (mG σ g.1, mG σ g.2)

private lemma act_one {R : Type*} [CommRing R] (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) :
    act (1, 1) v = v := by
  funext i
  simp [act, Matrix.one_apply]

private lemma act_mul {R : Type*} [CommRing R] (g h : G5 R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) :
    act (g.1 * h.1, g.2 * h.2) v = act g (act h v) := by
  funext i
  dsimp only [act]
  simp only [Units.val_mul, Matrix.mul_apply, Matrix.transpose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.sum_smul, Matrix.mul_assoc]
  rw [Finset.sum_comm]

private lemma act_mul_pair {R : Type*} [CommRing R] (g₁ g₂ h₁ h₂ : GL (Fin 5) R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) :
    act (g₁ * h₁, g₂ * h₂) v = act (g₁, g₂) (act (h₁, h₂) v) :=
  act_mul (g₁, g₂) (h₁, h₂) v

private lemma d1_one {R : Type*} [CommRing R] : d1 (R := R) (1, 1) := by
  simp [d1]

private lemma d1_mul {R : Type*} [CommRing R] {g h : G5 R} (hg : d1 g) (hh : d1 h) :
    d1 (g.1 * h.1, g.2 * h.2) := by
  dsimp only [d1] at hg hh ⊢
  simp only [map_mul, mul_pow]
  rw [mul_mul_mul_comm, hg, hh, one_mul]

private lemma d1_mul_pair {R : Type*} [CommRing R] {g₁ g₂ h₁ h₂ : GL (Fin 5) R}
    (hg : d1 (g₁, g₂)) (hh : d1 (h₁, h₂)) :
    d1 (g₁ * h₁, g₂ * h₂) :=
  d1_mul (g := (g₁, g₂)) (h := (h₁, h₂)) hg hh

private lemma d1_inv {R : Type*} [CommRing R] {g : G5 R} (hg : d1 g) :
    d1 (g.1⁻¹, g.2⁻¹) := by
  dsimp only [d1] at hg ⊢
  simp only [map_inv, inv_pow]
  rw [← _root_.mul_inv_rev, mul_comm, hg, inv_one]

private lemma d1_inv_pair {R : Type*} [CommRing R] {g₁ g₂ : GL (Fin 5) R}
    (hg : d1 (g₁, g₂)) : d1 (g₁⁻¹, g₂⁻¹) :=
  d1_inv (g := (g₁, g₂)) hg

private lemma act_preserves_skew {R : Type*} [CommRing R] (g : G5 R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) (hv : ∀ i : Fin 5, (v i)ᵀ = -(v i)) :
    ∀ i : Fin 5, (act g v i)ᵀ = -(act g v i) := by
  intro i
  dsimp only [act]
  rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hv j]
  simp [Matrix.mul_assoc]

private lemma v0_skew (a b : ℤ) (i : Fin 5) : (v0 a b i)ᵀ = -(v0 a b i) := by
  have he : ∀ p q : Fin 5, ∀ c : ℚ, (elemSkew p q c)ᵀ = -(elemSkew p q c) := by
    intro p q c
    ext r s
    simp only [elemSkew, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.single_apply, and_comm (a := p = s), and_comm (a := q = s)]
    ring
  have hadd : ∀ M N : Matrix (Fin 5) (Fin 5) ℚ, Mᵀ = -M → Nᵀ = -N → (M + N)ᵀ = -(M + N) := by
    intro M N hM hN; rw [Matrix.transpose_add, hM, hN, neg_add]
  fin_cases i
  · exact hadd _ _ (hadd _ _ (he _ _ _) (he _ _ _)) (he _ _ _)
  · exact hadd _ _ (he _ _ _) (he _ _ _)
  · exact hadd _ _ (he _ _ _) (he _ _ _)
  · exact hadd _ _ (he _ _ _) (he _ _ _)
  · exact he _ _ _

private lemma mG_apply_entry (σ : GQ) (g : GL (Fin 5) Qbar) (r c : Fin 5) :
    (mG σ g : Matrix (Fin 5) (Fin 5) Qbar) r c =
      σ.toAlgHom ((g : Matrix (Fin 5) (Fin 5) Qbar) r c) := rfl

private lemma mG_one (g : GL (Fin 5) Qbar) : mG 1 g = g := by
  ext r c; rfl

private lemma mG_mul (σ τ : GQ) (g : GL (Fin 5) Qbar) : mG (σ * τ) g = mG σ (mG τ g) := by
  ext r c; rfl

private lemma galG5_d1 (σ : GQ) {g : G5 Qbar} (hg : d1 g) : d1 (galG5 σ g) := by
  ext
  have h1 : (g.1 : Matrix (Fin 5) (Fin 5) Qbar).det *
      (g.2 : Matrix (Fin 5) (Fin 5) Qbar).det ^ 2 = 1 := by
    have := congrArg Units.val hg
    simpa [GeneralLinearGroup.val_det_apply] using this
  have h2 := congrArg σ.toAlgHom.toRingHom h1
  rw [map_mul, map_pow, map_one, RingHom.map_det, RingHom.map_det] at h2
  simpa [galG5, mG, GeneralLinearGroup.val_det_apply] using h2

private lemma galG5_act_mv (σ : GQ) (g : G5 Qbar) (u : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) :
    act (galG5 σ g) (mv Qbar u) = fun i => (act g (mv Qbar u) i).map σ.toAlgHom.toRingHom := by
  funext i; ext r c
  change (∑ j : Fin 5, σ.toAlgHom ((g.1 : Matrix (Fin 5) (Fin 5) Qbar) i j) •
      (((g.2 : Matrix (Fin 5) (Fin 5) Qbar).map σ.toAlgHom.toRingHom) *
        ((u j).map (Rat.castHom Qbar)) *
        ((g.2 : Matrix (Fin 5) (Fin 5) Qbar).map σ.toAlgHom.toRingHom)ᵀ)) r c =
    σ.toAlgHom ((∑ j : Fin 5, (g.1 : Matrix (Fin 5) (Fin 5) Qbar) i j •
      ((g.2 : Matrix (Fin 5) (Fin 5) Qbar) * ((u j).map (Rat.castHom Qbar)) *
        (g.2 : Matrix (Fin 5) (Fin 5) Qbar)ᵀ)) r c)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply, map_sum, map_mul, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  change (Rat.castHom Qbar) (u j l k) = σ.toAlgHom ((Rat.castHom Qbar) (u j l k))
  simp [map_ratCast]

private lemma act_mv_gal_fix (σ : GQ) (g : G5 Qbar) (u v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ)
    (hact : act g (mv Qbar u) = mv Qbar v) :
    act (galG5 σ g) (mv Qbar u) = mv Qbar v := by
  rw [galG5_act_mv, hact]
  funext i; ext r c
  change σ.toAlgHom ((v i r c : ℚ) : Qbar) = ((v i r c : ℚ) : Qbar)
  exact map_ratCast σ.toAlgHom (v i r c)

private lemma stab_of_orbit_cocycle (σ : GQ) (g : G5 Qbar) (u v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ)
    (hact : act g (mv Qbar u) = mv Qbar v) :
    act (g.1⁻¹ * mG σ g.1, g.2⁻¹ * mG σ g.2) (mv Qbar u) = mv Qbar u := by
  rw [act_mul_pair g.1⁻¹ g.2⁻¹ (mG σ g.1) (mG σ g.2) (mv Qbar u),
    show (mG σ g.1, mG σ g.2) = galG5 σ g from rfl,
    act_mv_gal_fix σ g u v hact, ← hact,
    ← act_mul_pair g.1⁻¹ g.2⁻¹ g.1 g.2 (mv Qbar u),
    inv_mul_cancel, inv_mul_cancel, act_one]

/- Part 2: Nullstellensatz descent between G5(C) and G5(Qbar) -/

private lemma aeval_det {V K : Type*} [Field K] [Algebra ℚ K]
    (x : V → K) (M : Matrix (Fin 5) (Fin 5) (MvPolynomial V ℚ)) :
    MvPolynomial.aeval x M.det = (M.map (MvPolynomial.aeval x)).det :=
  RingHom.map_det (MvPolynomial.aeval x).toRingHom M

private lemma orbit_C_iff_Qbar (u v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) :
    (∃ g : G5 ℂ, d1 g ∧ act g (mv ℂ u) = mv ℂ v) ↔
    (∃ g : G5 Qbar, d1 g ∧ act g (mv Qbar u) = mv Qbar v) := by
  constructor
  · rintro ⟨g, hdet, hact⟩
    let V := Fin 2 × Fin 5 × Fin 5
    let X1 : Matrix (Fin 5) (Fin 5) (MvPolynomial V ℚ) :=
      Matrix.of fun r c => MvPolynomial.X (0, r, c)
    let X2 : Matrix (Fin 5) (Fin 5) (MvPolynomial V ℚ) :=
      Matrix.of fun r c => MvPolynomial.X (1, r, c)
    let pDet : MvPolynomial V ℚ := X1.det * X2.det ^ 2 - 1
    let pActMat (i : Fin 5) : Matrix (Fin 5) (Fin 5) (MvPolynomial V ℚ) :=
      ∑ j : Fin 5, X1 i j • (X2 * (u j).map MvPolynomial.C * X2ᵀ)
    let pAct (i r c : Fin 5) : MvPolynomial V ℚ :=
      pActMat i r c - MvPolynomial.C (v i r c)
    let S : Set (MvPolynomial V ℚ) :=
      {pDet} ∪ {p | ∃ i r c, p = pAct i r c}
    let I : Ideal (MvPolynomial V ℚ) := Ideal.span S
    let solC : V → ℂ := fun ⟨k, r, c⟩ =>
      if k = 0 then (g.1 : Matrix (Fin 5) (Fin 5) ℂ) r c
      else (g.2 : Matrix (Fin 5) (Fin 5) ℂ) r c
    have haeval_X1 : X1.map (MvPolynomial.aeval solC) = (g.1 : Matrix (Fin 5) (Fin 5) ℂ) := by
      ext r c; simp [X1, solC]
    have haeval_X2 : X2.map (MvPolynomial.aeval solC) = (g.2 : Matrix (Fin 5) (Fin 5) ℂ) := by
      ext r c; simp [X2, solC]
    have haeval_pActMat : ∀ {K : Type} [Field K] [CharZero K] (x : V → K) (i r c : Fin 5),
        MvPolynomial.aeval x (pActMat i r c) =
          (∑ j : Fin 5, x (0, i, j) •
            ((Matrix.of fun a b => x (1, a, b)) * ((u j).map (Rat.castHom K)) *
              (Matrix.of fun a b => x (1, a, b))ᵀ)) r c := by
      intro K _ _ x i r c
      dsimp only [pActMat]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.map_apply, map_sum, map_mul, X1, X2, Matrix.of_apply,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, eq_ratCast]
    have hsolC : solC ∈ MvPolynomial.zeroLocus ℂ I := by
      rw [MvPolynomial.zeroLocus_span]
      rintro p (rfl | ⟨i, r, c, rfl⟩)
      · dsimp only [pDet]
        rw [map_sub, map_mul, map_pow, map_one, aeval_det, aeval_det, haeval_X1, haeval_X2]
        have h1 : (g.1 : Matrix (Fin 5) (Fin 5) ℂ).det *
            (g.2 : Matrix (Fin 5) (Fin 5) ℂ).det ^ 2 = 1 := by
          have := congrArg Units.val hdet
          simpa [GeneralLinearGroup.val_det_apply] using this
        exact sub_eq_zero.mpr h1
      · dsimp only [pAct]
        rw [map_sub, haeval_pActMat solC i r c, MvPolynomial.aeval_C, eq_ratCast]
        have hact_irc := congrFun (congrFun (congrFun hact i) r) c
        apply sub_eq_zero.mpr
        have hsol2 : (Matrix.of fun a b => solC (1, a, b)) = (g.2 : Matrix (Fin 5) (Fin 5) ℂ) := by
          ext a b; simp [solC]
        have hsol1 : ∀ j, solC (0, i, j) = (g.1 : Matrix (Fin 5) (Fin 5) ℂ) i j := fun _ => rfl
        rw [hsol2]
        simpa [act, mv, hsol1] using hact_irc
    have hne : (MvPolynomial.zeroLocus Qbar I).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h1rad : (1 : MvPolynomial V ℚ) ∈ I.radical := by
        rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Qbar), hempty,
          MvPolynomial.vanishingIdeal_empty]
        trivial
      obtain ⟨n, hn⟩ := h1rad
      rw [one_pow] at hn
      have h0 := hsolC 1 hn
      simp at h0
    obtain ⟨solQ, hsolQ⟩ := hne
    rw [MvPolynomial.zeroLocus_span] at hsolQ
    let M1 : Matrix (Fin 5) (Fin 5) Qbar := Matrix.of fun r c => solQ (0, r, c)
    let M2 : Matrix (Fin 5) (Fin 5) Qbar := Matrix.of fun r c => solQ (1, r, c)
    have hM1 : X1.map (MvPolynomial.aeval solQ) = M1 := by ext r c; simp [X1, M1]
    have hM2 : X2.map (MvPolynomial.aeval solQ) = M2 := by ext r c; simp [X2, M2]
    have hdetM : M1.det * M2.det ^ 2 = 1 := by
      have hp := hsolQ pDet (Or.inl rfl)
      dsimp only [pDet] at hp
      rw [map_sub, map_mul, map_pow, map_one, aeval_det, aeval_det, hM1, hM2] at hp
      exact sub_eq_zero.mp hp
    have hu1 : IsUnit M1.det := IsUnit.of_mul_eq_one _ hdetM
    have hu2 : IsUnit M2.det := IsUnit.of_mul_eq_one (M2.det * M1.det) (by linear_combination hdetM)
    let g1 : GL (Fin 5) Qbar := Matrix.GeneralLinearGroup.mk'' M1 hu1
    let g2 : GL (Fin 5) Qbar := Matrix.GeneralLinearGroup.mk'' M2 hu2
    have hg1_val : (g1 : Matrix (Fin 5) (Fin 5) Qbar) = M1 := rfl
    have hg2_val : (g2 : Matrix (Fin 5) (Fin 5) Qbar) = M2 := rfl
    refine ⟨(g1, g2), ?_, ?_⟩
    · ext
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one,
        GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, hg1_val, hg2_val]
      exact hdetM
    · funext i; ext r c
      have hp := hsolQ (pAct i r c) (Or.inr ⟨i, r, c, rfl⟩)
      dsimp only [pAct] at hp
      rw [map_sub, haeval_pActMat solQ i r c, MvPolynomial.aeval_C, eq_ratCast] at hp
      dsimp only [act, mv]
      rw [hg1_val, hg2_val]
      exact sub_eq_zero.mp hp
  · rintro ⟨g, hdet, hact⟩
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
    let φ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
    let mapGL : GL (Fin 5) Qbar →* GL (Fin 5) ℂ := Units.map (φ.toRingHom.mapMatrix.toMonoidHom)
    refine ⟨(mapGL g.1, mapGL g.2), ?_, ?_⟩
    · ext
      have h1 : (g.1 : Matrix (Fin 5) (Fin 5) Qbar).det *
          (g.2 : Matrix (Fin 5) (Fin 5) Qbar).det ^ 2 = 1 := by
        have := congrArg Units.val hdet
        simpa [GeneralLinearGroup.val_det_apply] using this
      have h2 := congrArg φ.toRingHom h1
      rw [map_mul, map_pow, map_one, RingHom.map_det, RingHom.map_det] at h2
      simpa [mapGL, GeneralLinearGroup.val_det_apply] using h2
    · funext i; ext r c
      have h1 := congrArg φ (congrFun (congrFun (congrFun hact i) r) c)
      change (∑ j : Fin 5, φ ((g.1 : Matrix (Fin 5) (Fin 5) Qbar) i j) •
          (((g.2 : Matrix (Fin 5) (Fin 5) Qbar).map φ.toRingHom) * ((u j).map (Rat.castHom ℂ)) *
            ((g.2 : Matrix (Fin 5) (Fin 5) Qbar).map φ.toRingHom)ᵀ)) r c =
        ((v i r c : ℚ) : ℂ)
      have h2 : φ ((mv Qbar v i) r c) = ((v i r c : ℚ) : ℂ) := map_ratCast φ (v i r c)
      rw [← h2, ← h1]
      simp only [act, mv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.map_apply, map_sum, map_mul, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      exact (map_ratCast φ (u j l k)).symm

/- Part 3: 3x3 minor Weierstrass verification and canonical ptOf map -/

private lemma det_submatrix_eq_zero_of_rank_le_two {K : Type*} [Field K]
    (M : Matrix (Fin 5) (Fin 5) K) (hr : M.rank ≤ 2) (row col : Fin 3 → Fin 5) :
    (M.submatrix row col).det = 0 := by
  by_contra hdet
  have hu : IsUnit (M.submatrix row col).det := isUnit_iff_ne_zero.mpr hdet
  have hrank3 : (M.submatrix row col).rank = 3 := by
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hu), Fintype.card_fin]
  have hle : (M.submatrix row col).rank ≤ M.rank := by
    have h1 : (M.submatrix row col).rank ≤ (M.submatrix row id).rank := by
      let P : Matrix (Fin 5) (Fin 3) K := Matrix.of fun i j => if i = col j then 1 else 0
      have hmul : M.submatrix row col = (M.submatrix row id) * P := by
        ext i j; simp [Matrix.mul_apply, P]
      rw [hmul]; exact Matrix.rank_mul_le_left _ _
    have h2 : (M.submatrix row id).rank ≤ M.rank := by
      let Q : Matrix (Fin 3) (Fin 5) K := Matrix.of fun i j => if j = row i then 1 else 0
      have hmul : M.submatrix row id = Q * M := by
        ext i j; simp [Matrix.mul_apply, Q]
      rw [hmul]; exact Matrix.rank_mul_le_right _ _
    exact h1.trans h2
  omega

private lemma v0_lincomb_apply {K : Type*} [Field K] [CharZero K] (a b : ℤ) (r : Fin 5 → K) :
    let M : Matrix (Fin 5) (Fin 5) K := ∑ i : Fin 5, r i • (v0 a b i).map (Rat.castHom K)
    (M 0 0 = 0 ∧ M 0 2 = r 0 ∧ M 0 3 = r 1 ∧ M 0 4 = r 2 ∧
     M 1 0 = 0 ∧ M 1 2 = r 1 ∧ M 1 3 = r 3 ∧
     M 2 0 = -r 0 ∧ M 2 2 = 0 ∧ M 2 3 = -r 2 ∧ M 2 4 = -(a : K) * r 0 - r 3 ∧
     M 3 0 = -r 1 ∧ M 3 2 = r 2 ∧ M 3 3 = 0 ∧ M 3 4 = (b : K) * r 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.sum_apply, Fin.sum_univ_five, Matrix.smul_apply, Matrix.map_apply,
      v0, elemSkew, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul,
      Fin.isValue, Fin.reduceEq, and_false, and_true, ↓reduceIte,
      map_zero, map_neg, map_one, map_intCast, mul_zero, add_zero, zero_add,
      sub_zero, zero_sub, mul_one]
    try ring

private lemma v0_rank_le_two_weierstrass {K : Type*} [Field K] [CharZero K] (a b : ℤ)
    (r : Fin 5 → K)
    (hr : (∑ i : Fin 5, r i • (v0 a b i).map (Rat.castHom K)).rank ≤ 2) (hr0 : r 0 ≠ 0) :
    (r 2 / r 0) ^ 2 = (r 1 / r 0) ^ 3 + (a : K) * (r 1 / r 0) + (b : K) := by
  let M : Matrix (Fin 5) (Fin 5) K := ∑ i : Fin 5, r i • (v0 a b i).map (Rat.castHom K)
  have ⟨h00, h02, h03, h04, h10, h12, h13, h20, h22, h23, h24, h30, h32, h33, h34⟩ :=
    v0_lincomb_apply a b r
  have hd1 := det_submatrix_eq_zero_of_rank_le_two M hr ![0, 1, 2] ![0, 2, 3]
  have hd2 := det_submatrix_eq_zero_of_rank_le_two M hr ![0, 2, 3] ![2, 3, 4]
  have hd3 := det_submatrix_eq_zero_of_rank_le_two M hr ![0, 2, 3] ![0, 3, 4]
  have hd4 := det_submatrix_eq_zero_of_rank_le_two M hr ![0, 2, 3] ![0, 2, 4]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hd1 hd2 hd3 hd4
  dsimp only [M] at hd1 hd2 hd3 hd4
  rw [h00, h02, h03, h10, h12, h13, h20, h22, h23] at hd1
  rw [h02, h03, h04, h22, h23, h24, h32, h33, h34] at hd2
  rw [h00, h03, h04, h20, h23, h24, h30, h33, h34] at hd3
  rw [h00, h02, h04, h20, h22, h24, h30, h32, h34] at hd4
  have heq1 : r 0 * r 3 = r 1 ^ 2 := by
    have : r 0 * (r 0 * r 3 - r 1 ^ 2) = 0 := by linear_combination -hd1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hr0
    · linear_combination h
  have heq2 : (b : K) * r 0 ^ 2 + (a : K) * r 0 * r 1 + r 1 * r 3 - r 2 ^ 2 = 0 := by
    by_cases hr2 : r 2 = 0
    · by_cases hr1 : r 1 = 0
      · have hr3 : r 3 = 0 := by
          have : r 0 * r 3 = 0 := by rw [heq1, hr1]; ring
          exact (mul_eq_zero.mp this).resolve_left hr0
        have hb0 : (b : K) = 0 := by
          have : r 0 ^ 3 * (b : K) = 0 := by
            rw [hr1, hr2, hr3] at hd4
            linear_combination hd4
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hr0)
        rw [hr1, hr2, hr3, hb0]; ring
      · have : r 1 * ((b : K) * r 0 ^ 2 + (a : K) * r 0 * r 1 + r 1 * r 3 - r 2 ^ 2) = 0 := by
          linear_combination hd3
        exact (mul_eq_zero.mp this).resolve_left hr1
    · have : r 2 * ((b : K) * r 0 ^ 2 + (a : K) * r 0 * r 1 + r 1 * r 3 - r 2 ^ 2) = 0 := by
        linear_combination -hd2
      exact (mul_eq_zero.mp this).resolve_left hr2
  field_simp [hr0]
  linear_combination -r 0 * heq2 + r 1 * heq1

private lemma v0_inf_rank_le_two {K : Type*} [Field K] [CharZero K] (a b : ℤ) :
    ((v0 a b 4).map (Rat.castHom K)).rank ≤ 2 := by
  let U : Matrix (Fin 5) (Fin 2) K :=
    fun i j => if j = 0 then (if i = 1 then 1 else 0) else (if i = 4 then -1 else 0)
  let V : Matrix (Fin 2) (Fin 5) K :=
    fun j k => if j = 0 then (if k = 4 then 1 else 0) else (if k = 1 then 1 else 0)
  have hM : (v0 a b 4).map (Rat.castHom K) = U * V := by
    ext i k
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;> simp [U, V, v0, elemSkew]
  rw [hM]
  calc (U * V).rank
      ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_width U
    _ = 2 := by simp

private lemma stab_row4_rank_le_two (a b : ℤ) (g : G5 Qbar)
    (hstab : act g (mv Qbar (v0 a b)) = mv Qbar (v0 a b)) :
    (∑ i : Fin 5, (g.1⁻¹.1 4 i) • mv Qbar (v0 a b) i).rank ≤ 2 := by
  let G1 : Matrix (Fin 5) (Fin 5) Qbar := (g.1 : Matrix (Fin 5) (Fin 5) Qbar)
  let G1inv : Matrix (Fin 5) (Fin 5) Qbar := g.1⁻¹.1
  let G2 : Matrix (Fin 5) (Fin 5) Qbar := (g.2 : Matrix (Fin 5) (Fin 5) Qbar)
  have hmul1 : G1inv * G1 = 1 := by simp [G1inv, G1]
  have hsum : ∑ i : Fin 5, G1inv 4 i • mv Qbar (v0 a b) i =
      G2 * mv Qbar (v0 a b) 4 * G2ᵀ := by
    calc ∑ i : Fin 5, G1inv 4 i • mv Qbar (v0 a b) i
        = ∑ i : Fin 5, G1inv 4 i • act g (mv Qbar (v0 a b)) i := by rw [hstab]
      _ = ∑ i : Fin 5, G1inv 4 i • ∑ j : Fin 5, G1 i j • (G2 * mv Qbar (v0 a b) j * G2ᵀ) := rfl
      _ = ∑ j : Fin 5, (∑ i : Fin 5, G1inv 4 i * G1 i j) • (G2 * mv Qbar (v0 a b) j * G2ᵀ) := by
          simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
      _ = ∑ j : Fin 5, (G1inv * G1) 4 j • (G2 * mv Qbar (v0 a b) j * G2ᵀ) := by
          refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_apply]
      _ = G2 * mv Qbar (v0 a b) 4 * G2ᵀ := by
          rw [hmul1]
          simp [Matrix.one_apply]
  rw [show (∑ i : Fin 5, (g.1⁻¹.1 4 i) • mv Qbar (v0 a b) i) =
    ∑ i : Fin 5, G1inv 4 i • mv Qbar (v0 a b) i from rfl, hsum]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
    (v0_inf_rank_le_two a b)

private def ptOf (E : RatEllipticCurve) (g : G5 Qbar)
    (P : (E.toWeierstrass.baseChange Qbar).Point) : Prop :=
  (P = 0 ∧ g.1⁻¹.1 4 0 = 0) ∨
  ∃ x y h, P = .some x y h ∧ g.1⁻¹.1 4 0 ≠ 0 ∧
    g.1⁻¹.1 4 1 = x * g.1⁻¹.1 4 0 ∧ g.1⁻¹.1 4 2 = y * g.1⁻¹.1 4 0

private lemma isElliptic_baseChange_Qbar (E : RatEllipticCurve) :
    (E.toWeierstrass.baseChange Qbar).IsElliptic :=
  ⟨by
    change IsUnit (WeierstrassCurve.map E.toWeierstrass (algebraMap ℚ Qbar)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.toWeierstrass.isUnit_Δ.map (algebraMap ℚ Qbar)⟩

private lemma ptOf_exists_unique (E : RatEllipticCurve) (g : G5 Qbar)
    (hstab : act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) :
    ∃! P : (E.toWeierstrass.baseChange Qbar).Point, ptOf E g P := by
  have : (E.toWeierstrass.baseChange Qbar).IsElliptic := isElliptic_baseChange_Qbar E
  let r : Fin 5 → Qbar := g.1⁻¹.1 4
  by_cases hr0 : r 0 = 0
  · refine ⟨0, Or.inl ⟨rfl, hr0⟩, ?_⟩
    rintro P (⟨rfl, _⟩ | ⟨x, y, h, _, hne, _, _⟩)
    · rfl
    · exact absurd hr0 hne
  · have hrank := stab_row4_rank_le_two E.A E.B g hstab
    have hweier := v0_rank_le_two_weierstrass E.A E.B r hrank hr0
    have heq : (E.toWeierstrass.baseChange Qbar).Equation (r 1 / r 0) (r 2 / r 0) := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [RatEllipticCurve.toWeierstrass, WeierstrassCurve.Affine.baseChange]
      linear_combination hweier
    have hns : (E.toWeierstrass.baseChange Qbar).Nonsingular (r 1 / r 0) (r 2 / r 0) :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
    refine ⟨.some (r 1 / r 0) (r 2 / r 0) hns,
      Or.inr ⟨r 1 / r 0, r 2 / r 0, hns, rfl, hr0,
        by dsimp only [r] at hr0 ⊢; exact (div_mul_cancel₀ _ hr0).symm,
        by dsimp only [r] at hr0 ⊢; exact (div_mul_cancel₀ _ hr0).symm⟩, ?_⟩
    rintro P (⟨_, h0⟩ | ⟨x, y, h, rfl, _, hx1, hy1⟩)
    · exact absurd h0 hr0
    · have hx : x = r 1 / r 0 := by dsimp only [r] at hr0 ⊢; exact (eq_div_iff hr0).mpr hx1.symm
      have hy : y = r 2 / r 0 := by dsimp only [r] at hr0 ⊢; exact (eq_div_iff hr0).mpr hy1.symm
      subst hx hy
      rfl

private lemma ptOf_map_galois (E : RatEllipticCurve) (g : G5 Qbar)
    (P : (E.toWeierstrass.baseChange Qbar).Point) (σ : GQ) (hp : ptOf E g P) :
    ptOf E (galG5 σ g) (Point.map (W' := E.toWeierstrass) σ.toAlgHom P) := by
  have : (E.toWeierstrass.baseChange Qbar).IsElliptic := isElliptic_baseChange_Qbar E
  have hinv : (mG σ g.1)⁻¹.1 = g.1⁻¹.1.map σ.toAlgHom.toRingHom := by
    rw [← map_inv]; rfl
  rcases hp with ⟨rfl, h0⟩ | ⟨x, y, h, rfl, hne, hx1, hy1⟩
  · refine Or.inl ⟨map_zero _, ?_⟩
    change (mG σ g.1)⁻¹.1 4 0 = 0
    rw [hinv]
    simpa using congrArg σ.toAlgHom h0
  · refine Or.inr ⟨σ.toAlgHom x, σ.toAlgHom y, ?_, rfl, ?_, ?_, ?_⟩
    · exact (WeierstrassCurve.Affine.equation_iff_nonsingular).mp <| by
        have heq := (WeierstrassCurve.Affine.equation_iff_nonsingular).mpr h
        rw [WeierstrassCurve.Affine.equation_iff] at heq ⊢
        have hmap := congrArg σ.toAlgHom heq
        simpa [RatEllipticCurve.toWeierstrass, WeierstrassCurve.Affine.baseChange] using hmap
    · change (mG σ g.1)⁻¹.1 4 0 ≠ 0
      rw [hinv]
      intro h0
      exact hne (σ.toAlgHom.injective (by simpa using h0))
    · change (mG σ g.1)⁻¹.1 4 1 = σ.toAlgHom x * (mG σ g.1)⁻¹.1 4 0
      rw [hinv]
      simpa [map_mul] using congrArg σ.toAlgHom hx1
    · change (mG σ g.1)⁻¹.1 4 2 = σ.toAlgHom y * (mG σ g.1)⁻¹.1 4 0
      rw [hinv]
      simpa [map_mul] using congrArg σ.toAlgHom hy1

private lemma ptOf_one (E : RatEllipticCurve) : ptOf E (1, 1) 0 :=
  Or.inl ⟨rfl, by change (1 : GL (Fin 5) Qbar)⁻¹.1 4 0 = 0; simp⟩

/- Part 4: Hilbert's Theorem 90 over Qbar/Q and Galois orbit descent -/

private lemma hilbert90_of_field (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (tL : (L ≃ₐ[ℚ] L) → Lˣ)
    (hcocL : ∀ γ₁ γ₂ : L ≃ₐ[ℚ] L, (tL (γ₁ * γ₂) : L) = γ₁ (tL γ₂ : L) * (tL γ₁ : L)) :
    ∃ β : Lˣ, ∀ γ : L ≃ₐ[ℚ] L, γ (β : L) * (β : L)⁻¹ = (tL γ : L) := by
  have hcoc : groupCohomology.IsMulCocycle₁ tL := by
    intro γ₁ γ₂; ext; exact hcocL γ₁ γ₂
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units tL hcoc
  refine ⟨β, fun γ => ?_⟩
  have h1 := congrArg Units.val (hβ γ)
  simpa [div_eq_mul_inv] using h1

private lemma hilbert90_Qbar (S : Finset Qbar) (t : GQ → Qbarˣ)
    (hcoc : ∀ σ τ : GQ, t (σ * τ) = t σ * Units.map σ.toAlgHom.toRingHom.toMonoidHom (t τ))
    (hmem : ∀ σ : GQ, (t σ : Qbar) ∈ IntermediateField.normalClosure ℚ
      (IntermediateField.adjoin ℚ (S : Set Qbar)) Qbar)
    (hfix : ∀ σ : GQ, (∀ x ∈ S, σ.toAlgHom x = x) → t σ = 1) :
    ∃ u : Qbarˣ, ∀ σ : GQ, t σ = u⁻¹ * Units.map σ.toAlgHom.toRingHom.toMonoidHom u := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  have hNormQbar : Normal ℚ Qbar := IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
  let L : IntermediateField ℚ Qbar :=
    IntermediateField.normalClosure ℚ (IntermediateField.adjoin ℚ (S : Set Qbar)) Qbar
  have hfin_adj : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set Qbar)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hfinL : FiniteDimensional ℚ L := inferInstance
  have hnormL : Normal ℚ L := normalClosure.normal ℚ _ Qbar
  let toE (σ : GQ) : Qbar ≃ₐ[ℚ] Qbar := σ
  let resL : GQ →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictNormalHom L
  let liftG (γ : L ≃ₐ[ℚ] L) : GQ := γ.liftNormal Qbar
  have hlift_res (γ : L ≃ₐ[ℚ] L) : resL (liftG γ) = γ := by
    ext x
    have h1 := AlgEquiv.restrictNormal_commutes (toE (liftG γ)) L x
    have h2 := AlgEquiv.liftNormal_commutes γ Qbar x
    exact h1.trans h2
  have hdep : ∀ σ₁ σ₂ : GQ, resL σ₁ = resL σ₂ → t σ₁ = t σ₂ := by
    intro σ₁ σ₂ hres
    have hmul : resL (σ₁⁻¹ * σ₂) = 1 := by
      rw [map_mul, map_inv, hres, inv_mul_cancel]
    have hfix12 : ∀ x ∈ S, (σ₁⁻¹ * σ₂).toAlgHom x = x := by
      intro x hx
      have hxL : x ∈ L :=
        IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin ℚ _ hx)
      have h1 := AlgEquiv.restrictNormal_commutes (toE (σ₁⁻¹ * σ₂)) L ⟨x, hxL⟩
      have h2 : resL (σ₁⁻¹ * σ₂) ⟨x, hxL⟩ = ⟨x, hxL⟩ := by rw [hmul]; rfl
      exact (congrArg Subtype.val h2).symm.trans h1 |> Eq.symm
    have ht12 : t (σ₁⁻¹ * σ₂) = 1 := hfix _ hfix12
    have hc := hcoc σ₁ (σ₁⁻¹ * σ₂)
    rw [mul_inv_cancel_left, ht12, map_one, mul_one] at hc
    exact hc.symm
  let tL : (L ≃ₐ[ℚ] L) → Lˣ := fun γ =>
    Units.mk0 ⟨(t (liftG γ) : Qbar), hmem (liftG γ)⟩ (by
      intro h0
      exact (t (liftG γ)).ne_zero (congrArg Subtype.val h0))
  have htL_val (σ : GQ) : ((tL (resL σ) : L) : Qbar) = (t σ : Qbar) := by
    change (t (liftG (resL σ)) : Qbar) = (t σ : Qbar)
    congr 1
    exact hdep _ _ (hlift_res (resL σ))
  have hcocL : ∀ γ₁ γ₂ : L ≃ₐ[ℚ] L, (tL (γ₁ * γ₂) : L) = γ₁ (tL γ₂ : L) * (tL γ₁ : L) := by
    intro γ₁ γ₂
    apply Subtype.ext
    have hres_mul : resL (liftG γ₁ * liftG γ₂) = γ₁ * γ₂ := by
      rw [map_mul, hlift_res, hlift_res]
    have h1 := htL_val (liftG γ₁ * liftG γ₂)
    rw [hres_mul] at h1
    rw [h1, hcoc (liftG γ₁) (liftG γ₂)]
    change (t (liftG γ₁) : Qbar) * (liftG γ₁).toAlgHom (t (liftG γ₂) : Qbar) =
      ((γ₁ ⟨(t (liftG γ₂) : Qbar), hmem (liftG γ₂)⟩ : L) : Qbar) * (t (liftG γ₁) : Qbar)
    rw [mul_comm]
    congr 1
    exact AlgEquiv.liftNormal_commutes γ₁ Qbar ⟨(t (liftG γ₂) : Qbar), hmem (liftG γ₂)⟩
  obtain ⟨β, hβ⟩ := hilbert90_of_field L tL hcocL
  let u : Qbarˣ := Units.mk0 (β : Qbar) (by
    intro h0; exact β.ne_zero (Subtype.ext h0))
  refine ⟨u, fun σ => ?_⟩
  ext
  have h1 := congrArg (algebraMap L Qbar) (hβ (resL σ))
  simp only [map_mul, map_inv₀] at h1
  change ((resL σ (β : L) : L) : Qbar) * ((β : L) : Qbar)⁻¹ = ((tL (resL σ) : L) : Qbar) at h1
  rw [htL_val σ] at h1
  have hcomm : ((resL σ (β : L) : L) : Qbar) = σ.toAlgHom ((β : L) : Qbar) :=
    AlgEquiv.restrictNormal_commutes (toE σ) L (β : L)
  change (t σ : Qbar) = ((β : L) : Qbar)⁻¹ * σ.toAlgHom ((β : L) : Qbar)
  rw [← h1, hcomm, mul_comm]

private lemma fixed_by_GQ_mem_rat (x : Qbar) (hx : ∀ σ : GQ, σ.toAlgHom x = x) :
    ∃ q : ℚ, (q : Qbar) = x := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  have hNormQbar : Normal ℚ Qbar := IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
  let L : IntermediateField ℚ Qbar :=
    IntermediateField.normalClosure ℚ (IntermediateField.adjoin ℚ ({x} : Set Qbar)) Qbar
  have hfin_adj : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({x} : Set Qbar)) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have hfinL : FiniteDimensional ℚ L := inferInstance
  have hnormL : Normal ℚ L := normalClosure.normal ℚ _ Qbar
  have hgalL : IsGalois ℚ L := {}
  have hxL : x ∈ L :=
    IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton x))
  have hfixL : ∀ γ : L ≃ₐ[ℚ] L, γ ⟨x, hxL⟩ = ⟨x, hxL⟩ := by
    intro γ
    ext
    have h1 := AlgEquiv.liftNormal_commutes γ Qbar ⟨x, hxL⟩
    have h2 := hx (γ.liftNormal Qbar)
    exact h1.symm.trans h2
  have hmem : (⟨x, hxL⟩ : L) ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) := by
    intro ⟨γ, _⟩
    exact hfixL γ
  rw [IsGalois.fixedField_top] at hmem
  obtain ⟨q, hq⟩ := hmem
  exact ⟨q, congrArg Subtype.val hq⟩

open scoped Pointwise in
private lemma isLocallyConstant_of_finset_fixed {X : Type*} (S : Finset Qbar) (f : GQ → X)
    (hf : ∀ σ τ : GQ, (∀ x ∈ S, σ.toAlgHom x = τ.toAlgHom x) → f σ = f τ) :
    IsLocallyConstant f := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let L : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ (S : Set Qbar)
  have hfinL : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  let σE : Qbar ≃ₐ[ℚ] Qbar := σ
  let U : Set (Qbar ≃ₐ[ℚ] Qbar) := σE • (L.fixingSubgroup : Set (Qbar ≃ₐ[ℚ] Qbar))
  have hopen : IsOpen U := (IntermediateField.fixingSubgroup_isOpen L).smul σE
  have hmem : σE ∈ U := Set.mem_smul_set.mpr ⟨1, L.fixingSubgroup.one_mem, mul_one σE⟩
  filter_upwards [hopen.mem_nhds hmem] with τ hτ
  let τE : Qbar ≃ₐ[ℚ] Qbar := τ
  have hτ' : τE ∈ σE • (L.fixingSubgroup : Set (Qbar ≃ₐ[ℚ] Qbar)) := hτ
  rcases Set.mem_smul_set.mp hτ' with ⟨γ, hγ, hστ⟩
  apply hf
  intro x hx
  have hxL : x ∈ L := IntermediateField.subset_adjoin ℚ _ hx
  have hγx : γ x = x := (IntermediateField.mem_fixingSubgroup_iff L γ).mp hγ x hxL
  have hτ_eq : τE = σE * γ := hστ.symm
  change τE x = σE x
  rw [hτ_eq, AlgEquiv.mul_apply, hγx]

private lemma point_orbit_isLocallyConstant (E : RatEllipticCurve)
    (P : (E.toWeierstrass.baseChange Qbar).Point) :
    IsLocallyConstant (fun σ : GQ => Point.map (W' := E.toWeierstrass) σ.toAlgHom P) := by
  cases P with
  | zero =>
    have : (fun σ : GQ => Point.map (W' := E.toWeierstrass) σ.toAlgHom .zero) = fun _ => .zero :=
      funext fun _ => rfl
    rw [this]
    exact IsLocallyConstant.const _
  | some x y h =>
    refine isLocallyConstant_of_finset_fixed {x, y} _ fun σ τ hst => ?_
    have hx : σ.toAlgHom x = τ.toAlgHom x := hst x (by simp)
    have hy : σ.toAlgHom y = τ.toAlgHom y := hst y (by simp)
    change Point.some (σ.toAlgHom x) (σ.toAlgHom y) _ = Point.some (τ.toAlgHom x) (τ.toAlgHom y) _
    simp [hx, hy]

/- Part 5: Explicit 1-cocycle description of continuousCohomology 1 -/

private noncomputable def topModLeftHomologyData (S : ShortComplex (TopModuleCat.{0} ℤ)) :
    S.LeftHomologyData :=
  ⟨_, _, _, _, _, TopModuleCat.isLimitKer S.g, by simp, TopModuleCat.isColimitCoker _⟩

private lemma topModIso_inv_injective {A B : TopModuleCat.{0} ℤ} (e : A ≅ B) :
    Function.Injective e.inv := by
  intro x y h
  have h1 := congrArg e.hom h
  have h2 : ∀ z : B, e.hom (e.inv z) = z := fun z => by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]; rfl
  rwa [h2, h2] at h1

private lemma topModIso_hom_injective {A B : TopModuleCat.{0} ℤ} (e : A ≅ B) :
    Function.Injective e.hom := by
  intro x y h
  have h1 := congrArg e.inv h
  have h2 : ∀ z : A, e.inv (e.hom z) = z := fun z => by
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]; rfl
  rwa [h2, h2] at h1

private lemma topModuleCat_cokerπ_eq_zero {A B : TopModuleCat.{0} ℤ} (f : A ⟶ B) (b : B) :
    (TopModuleCat.cokerπ f) b = 0 ↔ b ∈ f.hom.toLinearMap.range :=
  Submodule.Quotient.mk_eq_zero _

private lemma topRep_rho_mul_apply {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (A : TopRep.{0, 0} ℤ H) (g h : H) (a : A) :
    A.ρ g (A.ρ h a) = A.ρ (g * h) a := by
  rw [map_mul]; rfl

private lemma homCocycle_cont {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (A : TopRep.{0, 0} ℤ H) [DiscreteTopology A]
    (hact : ∀ a : A, IsLocallyConstant (fun h : H => A.ρ h a))
    (c : H → A) (hc_lc : IsLocallyConstant c) :
    Continuous (fun p : H × H => A.ρ p.1 (c (p.1⁻¹ * p.2))) := by
  rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_eventually_eq]
  rintro ⟨x₀, y₀⟩
  have hc_ev : ∀ᶠ z in 𝓝 (x₀⁻¹ * y₀), c z = c (x₀⁻¹ * y₀) :=
    (IsLocallyConstant.iff_eventually_eq c).mp hc_lc (x₀⁻¹ * y₀)
  have ha_ev : ∀ᶠ x in 𝓝 x₀, A.ρ x (c (x₀⁻¹ * y₀)) = A.ρ x₀ (c (x₀⁻¹ * y₀)) :=
    (IsLocallyConstant.iff_eventually_eq _).mp (hact (c (x₀⁻¹ * y₀))) x₀
  have hmul_cont : ContinuousAt (fun p : H × H => p.1⁻¹ * p.2) (x₀, y₀) :=
    ((continuous_inv.comp continuous_fst).mul continuous_snd).continuousAt
  have h1 := hmul_cont.eventually hc_ev
  have h2 : ∀ᶠ p : H × H in 𝓝 (x₀, y₀),
      A.ρ p.1 (c (x₀⁻¹ * y₀)) = A.ρ x₀ (c (x₀⁻¹ * y₀)) :=
    (continuous_fst.continuousAt (x := (x₀, y₀))).eventually ha_ev
  filter_upwards [h1, h2] with p hp1 hp2
  rw [hp1, hp2]

private noncomputable def homCocycleOf {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (A : TopRep.{0, 0} ℤ H) [DiscreteTopology A]
    (hact : ∀ a : A, IsLocallyConstant (fun h : H => A.ρ h a))
    (c : H → A) (hc_lc : IsLocallyConstant c)
    (hc_coc : ∀ g h : H, c (g * h) = c g + A.ρ g (c h)) :
    (topModLeftHomologyData ((TopRep.homogeneousCochains A).sc' 0 1 2)).K :=
  let F : C(H, C(H, A)) :=
    ContinuousMap.curry ⟨fun p : H × H => A.ρ p.1 (c (p.1⁻¹ * p.2)),
      homCocycle_cont A hact c hc_lc⟩
  let hinv : ∀ g : H, (TopRep.resolution'X A 1).ρ g F = F := by
    intro g
    ext x y
    change A.ρ g (A.ρ (g⁻¹ * x) (c ((g⁻¹ * x)⁻¹ * (g⁻¹ * y)))) = A.ρ x (c (x⁻¹ * y))
    rw [topRep_rho_mul_apply, mul_inv_cancel_left]
    simp [mul_assoc]
  ⟨⟨F, hinv⟩, by
    change (((TopRep.homogeneousCochains A).d 1 2).hom ⟨F, hinv⟩) = 0
    apply Subtype.ext
    ext x y z
    change A.ρ y (c (y⁻¹ * z)) - (A.ρ x (c (x⁻¹ * z)) - A.ρ x (c (x⁻¹ * y))) = 0
    have hmul : c (x⁻¹ * z) = c (x⁻¹ * y) + A.ρ (x⁻¹ * y) (c (y⁻¹ * z)) := by
      have := hc_coc (x⁻¹ * y) (y⁻¹ * z)
      simpa [mul_assoc] using this
    rw [hmul, map_add, topRep_rho_mul_apply, mul_inv_cancel_left]
    abel⟩

private lemma homCocycleOf_apply {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (A : TopRep.{0, 0} ℤ H) [DiscreteTopology A]
    (hact : ∀ a : A, IsLocallyConstant (fun h : H => A.ρ h a))
    (c : H → A) (hc_lc : IsLocallyConstant c)
    (hc_coc : ∀ g h : H, c (g * h) = c g + A.ρ g (c h)) (x y : H) :
    (homCocycleOf A hact c hc_lc hc_coc).1.1 x y = A.ρ x (c (x⁻¹ * y)) := rfl

private noncomputable def cohomClassOf {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (A : TopRep.{0, 0} ℤ H) [DiscreteTopology A]
    (hact : ∀ a : A, IsLocallyConstant (fun h : H => A.ρ h a))
    (c : H → A) (hc_lc : IsLocallyConstant c)
    (hc_coc : ∀ g h : H, c (g * h) = c g + A.ρ g (c h)) :
    continuousCohomology 1 A :=
  let K := TopRep.homogeneousCochains A
  let S := K.sc' 0 1 2
  let D := topModLeftHomologyData S
  (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv
    (D.homologyIso.inv (D.π (homCocycleOf A hact c hc_lc hc_coc)))

private lemma cohomClassOf_eq_zero_iff {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (A : TopRep.{0, 0} ℤ H) [DiscreteTopology A]
    (hact : ∀ a : A, IsLocallyConstant (fun h : H => A.ρ h a))
    (c : H → A) (hc_lc : IsLocallyConstant c)
    (hc_coc : ∀ g h : H, c (g * h) = c g + A.ρ g (c h)) :
    cohomClassOf A hact c hc_lc hc_coc = 0 ↔ ∃ a : A, ∀ h : H, c h = A.ρ h a - a := by
  let K := TopRep.homogeneousCochains A
  let S := K.sc' 0 1 2
  let D := topModLeftHomologyData S
  let z := homCocycleOf A hact c hc_lc hc_coc
  have hzero : cohomClassOf A hact c hc_lc hc_coc = 0 ↔ ∃ f : S.X₁, S.f f = z.1 := by
    have hinj1 := topModIso_inv_injective (K.homologyIsoSc' 0 1 2 (by simp) (by simp))
    have hinj2 := topModIso_inv_injective D.homologyIso
    let f' := (TopModuleCat.isLimitKer S.g).lift (Limits.KernelFork.ofι S.f S.zero)
    have hπ_zero : D.π z = 0 ↔ z ∈ f'.hom.toLinearMap.range :=
      topModuleCat_cokerπ_eq_zero f' z
    constructor
    · intro h
      have h1 : D.homologyIso.inv (D.π z) = 0 := hinj1 (by simpa [cohomClassOf, K, S, D, z] using h)
      have h2 : D.π z = 0 := hinj2 (by simpa using h1)
      rcases hπ_zero.mp h2 with ⟨f, hf⟩
      exact ⟨f, congrArg Subtype.val hf⟩
    · rintro ⟨f, hf⟩
      have h2 : D.π z = 0 := hπ_zero.mpr ⟨f, Subtype.ext hf⟩
      simp [cohomClassOf, K, S, D, z, h2]
  rw [hzero]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.1 1, fun h => ?_⟩
    have hev := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp (congrArg Subtype.val hf) 1) h
    have hf_inv : ∀ g : H, f.1 g = A.ρ g (f.1 1) := by
      intro g
      have h1 := DFunLike.ext_iff.mp (f.2 g) g
      simpa using h1.symm
    rw [homCocycleOf_apply] at hev
    change f.1 h - f.1 1 = A.ρ 1 (c (1⁻¹ * h)) at hev
    have h1 : A.ρ 1 (c (1⁻¹ * h)) = c (1⁻¹ * h) := by rw [map_one]; rfl
    rw [hf_inv h, h1, inv_one, one_mul] at hev
    exact hev.symm
  · rintro ⟨a, ha⟩
    have hf_cont : Continuous (fun g : H => A.ρ g a) :=
      (IsLocallyConstant.iff_continuous _).mp (hact a)
    let f0 : C(H, A) := ⟨fun g : H => A.ρ g a, hf_cont⟩
    have hf_inv : ∀ g : H, (TopRep.resolution'X A 0).ρ g f0 = f0 := by
      intro g
      ext x
      change A.ρ g (A.ρ (g⁻¹ * x) a) = A.ρ x a
      rw [topRep_rho_mul_apply, mul_inv_cancel_left]
    refine ⟨⟨f0, hf_inv⟩, ?_⟩
    apply Subtype.ext
    ext x y
    rw [homCocycleOf_apply]
    change A.ρ y a - A.ρ x a = A.ρ x (c (x⁻¹ * y))
    rw [ha (x⁻¹ * y), map_sub, topRep_rho_mul_apply, mul_inv_cancel_left]

private lemma cohomClassOf_sub {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (A : TopRep.{0, 0} ℤ H) [DiscreteTopology A]
    (hact : ∀ a : A, IsLocallyConstant (fun h : H => A.ρ h a))
    (c₁ c₂ : H → A)
    (hc₁_lc : IsLocallyConstant c₁) (hc₁_coc : ∀ g h : H, c₁ (g * h) = c₁ g + A.ρ g (c₁ h))
    (hc₂_lc : IsLocallyConstant c₂) (hc₂_coc : ∀ g h : H, c₂ (g * h) = c₂ g + A.ρ g (c₂ h)) :
    cohomClassOf A hact (fun h => c₁ h - c₂ h)
        (hc₁_lc.sub hc₂_lc)
        (fun g h => by rw [hc₁_coc, hc₂_coc, map_sub]; abel) =
      cohomClassOf A hact c₁ hc₁_lc hc₁_coc - cohomClassOf A hact c₂ hc₂_lc hc₂_coc := by
  let K := TopRep.homogeneousCochains A
  let S := K.sc' 0 1 2
  let D := topModLeftHomologyData S
  have hz : homCocycleOf A hact (fun h => c₁ h - c₂ h) (hc₁_lc.sub hc₂_lc)
      (fun g h => by rw [hc₁_coc, hc₂_coc, map_sub]; abel) =
      homCocycleOf A hact c₁ hc₁_lc hc₁_coc - homCocycleOf A hact c₂ hc₂_lc hc₂_coc := by
    apply Subtype.ext; apply Subtype.ext; ext x y
    change (homCocycleOf A hact (fun h => c₁ h - c₂ h) _ _).1.1 x y =
      (homCocycleOf A hact c₁ hc₁_lc hc₁_coc).1.1 x y -
        (homCocycleOf A hact c₂ hc₂_lc hc₂_coc).1.1 x y
    rw [homCocycleOf_apply, homCocycleOf_apply, homCocycleOf_apply, map_sub]
  change (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv.hom
      (D.homologyIso.inv.hom (D.π.hom (homCocycleOf A hact (fun h => c₁ h - c₂ h) _ _))) =
    (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv.hom
      (D.homologyIso.inv.hom (D.π.hom (homCocycleOf A hact c₁ hc₁_lc hc₁_coc))) -
    (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv.hom
      (D.homologyIso.inv.hom (D.π.hom (homCocycleOf A hact c₂ hc₂_lc hc₂_coc)))
  rw [hz, map_sub, map_sub, map_sub]

private lemma cohomClassOf_surjective {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (A : TopRep.{0, 0} ℤ H) [DiscreteTopology A]
    (hact : ∀ a : A, IsLocallyConstant (fun h : H => A.ρ h a))
    (ξ : continuousCohomology 1 A) :
    ∃ (c : H → A) (hc_lc : IsLocallyConstant c)
      (hc_coc : ∀ g h : H, c (g * h) = c g + A.ρ g (c h)),
      cohomClassOf A hact c hc_lc hc_coc = ξ := by
  let K := TopRep.homogeneousCochains A
  let S := K.sc' 0 1 2
  let D := topModLeftHomologyData S
  let hξ : D.H := D.homologyIso.hom ((K.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom ξ)
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective _ hξ
  let c : H → A := fun h => z.1.1 1 h
  have hc_lc : IsLocallyConstant c :=
    (IsLocallyConstant.iff_continuous _).mpr (z.1.1 1).continuous
  have hz_inv : ∀ x y : H, z.1.1 x y = A.ρ x (c (x⁻¹ * y)) := by
    intro x y
    have h1 := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp (z.1.2 x) x) y
    simpa [c] using h1.symm
  have hc_coc : ∀ g h : H, c (g * h) = c g + A.ρ g (c h) := by
    intro g h
    have hd : ((K.d 1 2).hom z.1).1 = 0 := congrArg Subtype.val z.2
    have hev := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp (DFunLike.ext_iff.mp hd 1) g) (g * h)
    change z.1.1 g (g * h) - (z.1.1 1 (g * h) - z.1.1 1 g) = 0 at hev
    rw [hz_inv g (g * h)] at hev
    simp only [inv_mul_cancel_left] at hev
    change A.ρ g (c h) - (c (g * h) - c g) = 0 at hev
    have hsub : ∀ {G : Type} [AddCommGroup G] (a b d : G), a - (b - d) = 0 → b = d + a :=
      fun a b d h => by rw [sub_eq_zero.mp h]; abel
    exact hsub (A.ρ g (c h)) (c (g * h)) (c g) hev
  refine ⟨c, hc_lc, hc_coc, ?_⟩
  have hzeq : homCocycleOf A hact c hc_lc hc_coc = z := by
    apply Subtype.ext; apply Subtype.ext; ext x y
    rw [homCocycleOf_apply]
    exact (hz_inv x y).symm
  dsimp only [cohomClassOf]
  rw [hzeq]
  change (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv (D.homologyIso.inv (D.π z)) = ξ
  rw [show D.π z = hξ from hz]
  dsimp only [hξ]
  have h1 : D.homologyIso.inv (D.homologyIso.hom
      ((K.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom ξ)) =
      (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom ξ := by
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]; rfl
  rw [h1, ← ConcreteCategory.comp_apply, Iso.hom_inv_id]; rfl

private lemma map_cohomClassOf {H₁ H₂ : Type} [Group H₁] [TopologicalSpace H₁]
    [IsTopologicalGroup H₁] [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
    {A : TopRep.{0, 0} ℤ H₂} {B : TopRep.{0, 0} ℤ H₁} [DiscreteTopology A] [DiscreteTopology B]
    (hactA : ∀ a : A, IsLocallyConstant (fun h : H₂ => A.ρ h a))
    (hactB : ∀ b : B, IsLocallyConstant (fun h : H₁ => B.ρ h b))
    (φ : H₁ →ₜ* H₂) (f : TopRep.res φ A ⟶ B)
    (c : H₂ → A) (hc_lc : IsLocallyConstant c)
    (hc_coc : ∀ g h : H₂, c (g * h) = c g + A.ρ g (c h))
    (hc'_lc : IsLocallyConstant (fun h => f (c (φ h))))
    (hc'_coc : ∀ g h : H₁, f (c (φ (g * h))) = f (c (φ g)) + B.ρ g (f (c (φ h)))) :
    (ContinuousCohomology.map φ f 1).hom (cohomClassOf A hactA c hc_lc hc_coc) =
      cohomClassOf B hactB (fun h => f (c (φ h))) hc'_lc hc'_coc := by
  let KA := TopRep.homogeneousCochains A
  let KB := TopRep.homogeneousCochains B
  let SA := KA.sc' 0 1 2
  let SB := KB.sc' 0 1 2
  let DA := topModLeftHomologyData SA
  let DB := topModLeftHomologyData SB
  let ψ : SA ⟶ SB :=
    (HomologicalComplex.shortComplexFunctor' (TopModuleCat.{0} ℤ) (ComplexShape.up ℕ) 0 1 2).map
      (ContinuousCohomology.cochainsMap φ f)
  let zA := homCocycleOf A hactA c hc_lc hc_coc
  let zB := homCocycleOf B hactB (fun h => f (c (φ h))) hc'_lc hc'_coc
  let γ : ShortComplex.LeftHomologyMapData ψ DA DB := ShortComplex.leftHomologyMapData ψ DA DB
  have hnat_sc : CategoryStruct.comp
      (ContinuousCohomology.map φ f 1 : KA.homology 1 ⟶ KB.homology 1)
      (KB.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom =
      CategoryStruct.comp
      (KA.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
      (ShortComplex.homologyMap ψ) := by
    change CategoryStruct.comp (ShortComplex.homologyMap _) (ShortComplex.homologyMap _) =
      CategoryStruct.comp (ShortComplex.homologyMap _) (ShortComplex.homologyMap _)
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    exact (HomologicalComplex.natIsoSc' (TopModuleCat.{0} ℤ) (ComplexShape.up ℕ) 0 1 2
      (by simp) (by simp)).hom.naturality (ContinuousCohomology.cochainsMap φ f)
  have hnat_H : CategoryStruct.comp (ShortComplex.homologyMap ψ) DB.homologyIso.hom =
      CategoryStruct.comp DA.homologyIso.hom γ.φH := γ.homologyMap_comm
  have hφK_eq : γ.φK zA = zB := by
    apply Subtype.ext
    have hi := ConcreteCategory.congr_hom γ.commi zA
    change (γ.φK zA).1 = ψ.τ₂ zA.1 at hi
    rw [hi]
    apply Subtype.ext; ext x y
    change f (zA.1.1 (φ x) (φ y)) = zB.1.1 x y
    rw [homCocycleOf_apply, homCocycleOf_apply, map_mul, map_inv]
    exact TopRep.hom_comm_apply f x (c ((φ x)⁻¹ * φ y))
  have hinj := topModIso_hom_injective (KB.homologyIsoSc' 0 1 2 (by simp) (by simp))
  have hinj2 := topModIso_hom_injective DB.homologyIso
  apply hinj
  apply hinj2
  change DB.homologyIso.hom ((KB.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
    ((ContinuousCohomology.map φ f 1 : KA.homology 1 ⟶ KB.homology 1)
      ((KA.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv (DA.homologyIso.inv (DA.π zA))))) =
    DB.homologyIso.hom ((KB.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
      ((KB.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv (DB.homologyIso.inv (DB.π zB))))
  rw [← ConcreteCategory.comp_apply (ContinuousCohomology.map φ f 1 : KA.homology 1 ⟶ KB.homology 1) _,
    hnat_sc, ConcreteCategory.comp_apply]
  have hcancelA : (KA.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
      ((KA.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv (DA.homologyIso.inv (DA.π zA))) =
      DA.homologyIso.inv (DA.π zA) := by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]; rfl
  have hcancelB1 : (KB.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
      ((KB.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv (DB.homologyIso.inv (DB.π zB))) =
      DB.homologyIso.inv (DB.π zB) := by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]; rfl
  have hcancelB2 : DB.homologyIso.hom (DB.homologyIso.inv (DB.π zB)) = DB.π zB := by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]; rfl
  rw [hcancelA, hcancelB1, hcancelB2]
  rw [← ConcreteCategory.comp_apply (ShortComplex.homologyMap ψ) _, hnat_H,
    ConcreteCategory.comp_apply]
  have hcancelDA : DA.homologyIso.hom (DA.homologyIso.inv (DA.π zA)) = DA.π zA := by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]; rfl
  rw [hcancelDA]
  have hcommπ := ConcreteCategory.congr_hom γ.commπ zA
  rw [← hφK_eq]
  exact hcommπ

/- Part 6: Galois Orbit Injectivity via Hilbert 90 and Selmer Group Helpers -/

private lemma ptOf_inv (E : RatEllipticCurve)
    (h_mul : ∀ g h P Q, (d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) →
      (d1 h ∧ act h (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) →
      ptOf E g P → ptOf E h Q → ptOf E (g.1 * h.1, g.2 * h.2) (P + Q))
    (g : G5 Qbar) (hd : d1 g) (hstab : act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B))
    (P : (E.toWeierstrass.baseChange Qbar).Point) (hp : ptOf E g P) :
    ptOf E (g.1⁻¹, g.2⁻¹) (-P) := by
  have hstab_inv : act (g.1⁻¹, g.2⁻¹) (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B) := by
    calc act (g.1⁻¹, g.2⁻¹) (mv Qbar (v0 E.A E.B))
        = act (g.1⁻¹, g.2⁻¹) (act g (mv Qbar (v0 E.A E.B))) := by rw [hstab]
      _ = act (g.1⁻¹ * g.1, g.2⁻¹ * g.2) (mv Qbar (v0 E.A E.B)) := (act_mul _ _ _).symm
      _ = mv Qbar (v0 E.A E.B) := by simp [act_one]
  obtain ⟨Q, hQ, _⟩ := ptOf_exists_unique E (g.1⁻¹, g.2⁻¹) hstab_inv
  have hmul_pt := h_mul g (g.1⁻¹, g.2⁻¹) P Q ⟨hd, hstab⟩ ⟨d1_inv hd, hstab_inv⟩ hp hQ
  simp only [mul_inv_cancel] at hmul_pt
  obtain ⟨_, _, huniq⟩ := ptOf_exists_unique E (1, 1) (act_one _)
  have hPQ : P + Q = 0 := (huniq (P + Q) hmul_pt).trans (huniq 0 (ptOf_one E)).symm
  have hQeq : Q = -P := eq_neg_of_add_eq_zero_right hPQ
  rwa [← hQeq]

private lemma ptOf_inv_pair (E : RatEllipticCurve)
    (h_mul : ∀ g h P Q, (d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) →
      (d1 h ∧ act h (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) →
      ptOf E g P → ptOf E h Q → ptOf E (g.1 * h.1, g.2 * h.2) (P + Q))
    (g₁ g₂ : GL (Fin 5) Qbar) (hd : d1 (g₁, g₂))
    (hstab : act (g₁, g₂) (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B))
    (P : (E.toWeierstrass.baseChange Qbar).Point) (hp : ptOf E (g₁, g₂) P) :
    ptOf E (g₁⁻¹, g₂⁻¹) (-P) :=
  ptOf_inv E h_mul (g₁, g₂) hd hstab P hp

private lemma descent_of_scalar_galois_cocycle
    (v₁ v₂ : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) (h : G5 Qbar) (hdh : d1 h)
    (hacth : act h (mv Qbar v₁) = mv Qbar v₂)
    (hscalar : ∀ σ : GQ, ∃ t : Qbarˣ,
      (mG σ h.1 : Matrix (Fin 5) (Fin 5) Qbar) = ((t : Qbar)⁻¹ ^ 2) • (h.1 : Matrix (Fin 5) (Fin 5) Qbar) ∧
      (mG σ h.2 : Matrix (Fin 5) (Fin 5) Qbar) = (t : Qbar) • (h.2 : Matrix (Fin 5) (Fin 5) Qbar)) :
    ∃ q : G5 ℚ, d1 q ∧ act q v₁ = v₂ := by
  choose t ht1 ht2 using hscalar
  have h2nz : ∃ r0 c0 : Fin 5, (h.2 : Matrix (Fin 5) (Fin 5) Qbar) r0 c0 ≠ 0 := by
    by_contra hall
    have h0 : (h.2 : Matrix (Fin 5) (Fin 5) Qbar) = 0 := by
      ext r c; by_contra hne; exact hall ⟨r, c, hne⟩
    have h1 : (h.2 : Matrix (Fin 5) (Fin 5) Qbar) *
        ((h.2⁻¹ : GL (Fin 5) Qbar) : Matrix (Fin 5) (Fin 5) Qbar) = 1 := by simp
    rw [h0, Matrix.zero_mul] at h1
    exact zero_ne_one (congrFun (congrFun h1 0) 0)
  obtain ⟨r0, c0, hr0c0⟩ := h2nz
  let S : Finset Qbar :=
    Finset.univ.image (fun p : Fin 5 × Fin 5 => (h.1 : Matrix (Fin 5) (Fin 5) Qbar) p.1 p.2) ∪
    Finset.univ.image (fun p : Fin 5 × Fin 5 => (h.2 : Matrix (Fin 5) (Fin 5) Qbar) p.1 p.2)
  have hrc_mem : (h.2 : Matrix (Fin 5) (Fin 5) Qbar) r0 c0 ∈ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨(r0, c0), rfl⟩
  have ht_entry : ∀ σ : GQ, σ.toAlgHom ((h.2 : Matrix (Fin 5) (Fin 5) Qbar) r0 c0) =
      (t σ : Qbar) * (h.2 : Matrix (Fin 5) (Fin 5) Qbar) r0 c0 := by
    intro σ
    have := congrFun (congrFun (ht2 σ) r0) c0
    simpa [mG_apply_entry] using this
  have hcoc_t : ∀ σ τ : GQ, t (σ * τ) = t σ * Units.map σ.toAlgHom.toRingHom.toMonoidHom (t τ) := by
    intro σ τ
    ext
    have h1 := ht_entry (σ * τ)
    have h2 : (σ * τ).toAlgHom ((h.2 : Matrix (Fin 5) (Fin 5) Qbar) r0 c0) =
        σ.toAlgHom ((t τ : Qbar) * (h.2 : Matrix (Fin 5) (Fin 5) Qbar) r0 c0) := by
      rw [← ht_entry τ]; rfl
    rw [map_mul, ht_entry σ] at h2
    have heq : (t (σ * τ) : Qbar) * (h.2 : Matrix (Fin 5) (Fin 5) Qbar) r0 c0 =
        ((t σ : Qbar) * σ.toAlgHom (t τ : Qbar)) * (h.2 : Matrix (Fin 5) (Fin 5) Qbar) r0 c0 := by
      linear_combination h2 - h1
    exact mul_right_cancel₀ hr0c0 heq
  have hmem_t : ∀ σ : GQ, (t σ : Qbar) ∈ IntermediateField.normalClosure ℚ
      (IntermediateField.adjoin ℚ (S : Set Qbar)) Qbar := by
    intro σ
    have hNormQbar : Normal ℚ Qbar :=
      @IsAlgClosure.normal ℚ (AlgebraicClosure ℚ) _ _ _ (AlgebraicClosure.instIsAlgClosure ℚ)
    let L := IntermediateField.normalClosure ℚ (IntermediateField.adjoin ℚ (S : Set Qbar)) Qbar
    have hnormL : Normal ℚ L := normalClosure.normal ℚ _ Qbar
    have hbase : (h.2 : Matrix (Fin 5) (Fin 5) Qbar) r0 c0 ∈ L :=
      IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin ℚ _ hrc_mem)
    have himg : σ.toAlgHom ((h.2 : Matrix (Fin 5) (Fin 5) Qbar) r0 c0) ∈ L := by
      let σE : Qbar ≃ₐ[ℚ] Qbar := σ
      have hcomm := AlgEquiv.restrictNormal_commutes σE L ⟨_, hbase⟩
      rw [show σ.toAlgHom ((h.2 : Matrix (Fin 5) (Fin 5) Qbar) r0 c0) =
        ((σE.restrictNormal L ⟨_, hbase⟩ : L) : Qbar) from hcomm.symm]
      exact (σE.restrictNormal L ⟨_, hbase⟩).2
    have hdiv : (t σ : Qbar) =
        σ.toAlgHom ((h.2 : Matrix (Fin 5) (Fin 5) Qbar) r0 c0) /
          (h.2 : Matrix (Fin 5) (Fin 5) Qbar) r0 c0 := by
      rw [ht_entry σ, mul_div_cancel_right₀ _ hr0c0]
    rw [hdiv]
    exact L.div_mem himg hbase
  have hfix_t : ∀ σ : GQ, (∀ x ∈ S, σ.toAlgHom x = x) → t σ = 1 := by
    intro σ hfix
    ext
    have h1 := ht_entry σ
    rw [hfix _ hrc_mem] at h1
    exact mul_right_cancel₀ hr0c0 (by rw [Units.val_one, one_mul, ← h1])
  obtain ⟨u, hu⟩ := hilbert90_Qbar S t hcoc_t hmem_t hfix_t
  let su1 : GL (Fin 5) Qbar :=
    ⟨((u : Qbar) ^ 2) • (1 : Matrix (Fin 5) (Fin 5) Qbar),
     ((u : Qbar)⁻¹ ^ 2) • (1 : Matrix (Fin 5) (Fin 5) Qbar),
     by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; simp [u.ne_zero],
     by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; simp [u.ne_zero]⟩
  let su2 : GL (Fin 5) Qbar :=
    ⟨((u : Qbar)⁻¹) • (1 : Matrix (Fin 5) (Fin 5) Qbar),
     (u : Qbar) • (1 : Matrix (Fin 5) (Fin 5) Qbar),
     by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; simp [u.ne_zero],
     by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; simp [u.ne_zero]⟩
  let qbar : G5 Qbar := (su1 * h.1, su2 * h.2)
  have hdsu : d1 (su1, su2) := by
    ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one,
      GeneralLinearGroup.val_det_apply, su1, su2,
      Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hu0 : (u : Qbar) ≠ 0 := u.ne_zero
    field_simp [hu0]
  have hdqbar : d1 qbar := d1_mul_pair hdsu hdh
  have hact_qbar : act qbar (mv Qbar v₁) = mv Qbar v₂ := by
    rw [show qbar = (su1 * h.1, su2 * h.2) from rfl, act_mul_pair su1 su2 h.1 h.2 _, hacth]
    funext i; ext r c
    have hsu1 : (su1 : Matrix (Fin 5) (Fin 5) Qbar) = ((u : Qbar) ^ 2) • 1 := rfl
    have hsu2 : (su2 : Matrix (Fin 5) (Fin 5) Qbar) = ((u : Qbar)⁻¹) • 1 := rfl
    dsimp only [act]
    rw [hsu1, hsu2]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have hu0 : (u : Qbar) ≠ 0 := u.ne_zero
    field_simp [hu0]
  have hfix_qbar1 : ∀ σ : GQ, ∀ r c : Fin 5,
      σ.toAlgHom ((qbar.1 : Matrix (Fin 5) (Fin 5) Qbar) r c) =
        (qbar.1 : Matrix (Fin 5) (Fin 5) Qbar) r c := by
    intro σ r c
    have hq1 : (qbar.1 : Matrix (Fin 5) (Fin 5) Qbar) r c =
        (u : Qbar) ^ 2 * (h.1 : Matrix (Fin 5) (Fin 5) Qbar) r c := by
      have hsu1 : (su1 : Matrix (Fin 5) (Fin 5) Qbar) = ((u : Qbar) ^ 2) • 1 := rfl
      change ((su1 : Matrix (Fin 5) (Fin 5) Qbar) * (h.1 : Matrix (Fin 5) (Fin 5) Qbar)) r c = _
      rw [hsu1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    rw [hq1, map_mul, map_pow]
    have ht1_rc := congrFun (congrFun (ht1 σ) r) c
    simp only [mG_apply_entry, Matrix.smul_apply, smul_eq_mul] at ht1_rc
    rw [ht1_rc]
    have huσ := congrArg Units.val (hu σ)
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map] at huσ
    change (t σ : Qbar) = (u : Qbar)⁻¹ * σ.toAlgHom (u : Qbar) at huσ
    rw [huσ]
    have hu0 : (u : Qbar) ≠ 0 := u.ne_zero
    have hσu0 : σ.toAlgHom (u : Qbar) ≠ 0 := fun h0 => hu0 (σ.toAlgHom.injective (h0.trans (map_zero _).symm))
    field_simp [hu0, hσu0]
  have hfix_qbar2 : ∀ σ : GQ, ∀ r c : Fin 5,
      σ.toAlgHom ((qbar.2 : Matrix (Fin 5) (Fin 5) Qbar) r c) =
        (qbar.2 : Matrix (Fin 5) (Fin 5) Qbar) r c := by
    intro σ r c
    have hq2 : (qbar.2 : Matrix (Fin 5) (Fin 5) Qbar) r c =
        (u : Qbar)⁻¹ * (h.2 : Matrix (Fin 5) (Fin 5) Qbar) r c := by
      have hsu2 : (su2 : Matrix (Fin 5) (Fin 5) Qbar) = ((u : Qbar)⁻¹) • 1 := rfl
      change ((su2 : Matrix (Fin 5) (Fin 5) Qbar) * (h.2 : Matrix (Fin 5) (Fin 5) Qbar)) r c = _
      rw [hsu2, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    rw [hq2, map_mul, map_inv₀]
    have ht2_rc := congrFun (congrFun (ht2 σ) r) c
    simp only [mG_apply_entry, Matrix.smul_apply, smul_eq_mul] at ht2_rc
    rw [ht2_rc]
    have huσ := congrArg Units.val (hu σ)
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map] at huσ
    change (t σ : Qbar) = (u : Qbar)⁻¹ * σ.toAlgHom (u : Qbar) at huσ
    rw [huσ]
    have hu0 : (u : Qbar) ≠ 0 := u.ne_zero
    have hσu0 : σ.toAlgHom (u : Qbar) ≠ 0 := fun h0 => hu0 (σ.toAlgHom.injective (h0.trans (map_zero _).symm))
    field_simp [hu0, hσu0]
  choose M1 hM1 using fun p : Fin 5 × Fin 5 => fixed_by_GQ_mem_rat _ (fun σ => hfix_qbar1 σ p.1 p.2)
  choose M2 hM2 using fun p : Fin 5 × Fin 5 => fixed_by_GQ_mem_rat _ (fun σ => hfix_qbar2 σ p.1 p.2)
  let Q1 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun r c => M1 (r, c)
  let Q2 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun r c => M2 (r, c)
  have hQ1map : Q1.map (Rat.castHom Qbar) = (qbar.1 : Matrix (Fin 5) (Fin 5) Qbar) := by
    ext r c; simpa [Q1] using hM1 (r, c)
  have hQ2map : Q2.map (Rat.castHom Qbar) = (qbar.2 : Matrix (Fin 5) (Fin 5) Qbar) := by
    ext r c; simpa [Q2] using hM2 (r, c)
  have hdetQ : Q1.det * Q2.det ^ 2 = 1 := by
    apply (Rat.castHom Qbar).injective
    rw [map_mul, map_pow, map_one, RingHom.map_det, RingHom.map_det]
    change (Q1.map (Rat.castHom Qbar)).det * (Q2.map (Rat.castHom Qbar)).det ^ 2 = 1
    rw [hQ1map, hQ2map]
    have := congrArg Units.val hdqbar
    simpa [GeneralLinearGroup.val_det_apply] using this
  have huQ1 : IsUnit Q1.det := IsUnit.of_mul_eq_one _ hdetQ
  have huQ2 : IsUnit Q2.det := IsUnit.of_mul_eq_one (Q2.det * Q1.det) (by linear_combination hdetQ)
  let q : G5 ℚ := (Matrix.GeneralLinearGroup.mk'' Q1 huQ1, Matrix.GeneralLinearGroup.mk'' Q2 huQ2)
  have hq1_val : (q.1 : Matrix (Fin 5) (Fin 5) ℚ) = Q1 := rfl
  have hq2_val : (q.2 : Matrix (Fin 5) (Fin 5) ℚ) = Q2 := rfl
  refine ⟨q, ?_, ?_⟩
  · ext; rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one,
      GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, hq1_val, hq2_val]
    exact hdetQ
  · funext i; ext r c
    apply (Rat.castHom Qbar).injective
    have hact_rc := congrFun (congrFun (congrFun hact_qbar i) r) c
    dsimp only [act] at hact_rc ⊢
    rw [hq1_val, hq2_val]
    rw [← hQ1map, ← hQ2map] at hact_rc
    simpa [mv, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul] using hact_rc

private lemma add_comm_group_sum0 {G : Type*} [AddCommGroup G] (p c1 c2 q : G)
    (h : c2 - c1 = q - p) : p + c2 + -q + -c1 = 0 := by
  have h1 : c2 - c1 - (q - p) = 0 := sub_eq_zero.mpr h
  rw [← h1]; abel

private lemma add_comm_group_cancel_sub {G : Type*} [AddCommGroup G] (a b c d : G)
    (h : a = b + c - d) : a - b = c - d := by
  rw [h]; abel

private lemma group_conj_cocycle {G : Type*} [Group G] (g1 g2 s mg1 mg2 ms : G) :
    (g2 * s⁻¹ * g1⁻¹)⁻¹ * (mg2 * ms⁻¹ * mg1⁻¹) =
      g1 * (s * (g2⁻¹ * mg2) * ms⁻¹ * (g1⁻¹ * mg1)⁻¹) * g1⁻¹ := by
  group

private lemma group_rel_cocycle {G : Type*} [Group G] (g1 g2 q mg1 mg2 : G) :
    g1⁻¹ * mg1 = (g1⁻¹ * q⁻¹ * g2) * (g2⁻¹ * mg2) * (mg1⁻¹ * q⁻¹ * mg2)⁻¹ := by
  group

private lemma add_comm_group_rel_sub {G : Type*} [AddCommGroup G] (x1 x2 p mp : G)
    (h : x1 = p + x2 + -mp) : x1 - x2 = -mp - -p := by
  rw [h]; abel

private lemma gl_mul_eq_smul_of_conj {R : Type*} [CommRing R] {h g a mh : GL (Fin 5) R} {c : R}
    (hconj : h⁻¹ * mh = g * a * g⁻¹) (ha : a.1 = c • (1 : Matrix (Fin 5) (Fin 5) R)) :
    mh.1 = c • h.1 := by
  have h1 : (h⁻¹ * mh).1 = c • (1 : Matrix (Fin 5) (Fin 5) R) := by
    rw [hconj, Units.val_mul, Units.val_mul, ha, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hg : g.1 * g⁻¹.1 = 1 := by simp
    rw [hg]
  have hh : h.1 * h⁻¹.1 = 1 := by simp
  have h2 := congrArg (fun M => h.1 * M) h1
  rw [Units.val_mul, ← Matrix.mul_assoc, hh, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h2
  exact h2

private lemma act_inv_fix {R : Type*} [CommRing R] {g : G5 R}
    {v : Fin 5 → Matrix (Fin 5) (Fin 5) R} (h : act g v = v) :
    act (g.1⁻¹, g.2⁻¹) v = v := by
  calc act (g.1⁻¹, g.2⁻¹) v
      = act (g.1⁻¹, g.2⁻¹) (act g v) := by rw [h]
    _ = act (g.1⁻¹ * g.1, g.2⁻¹ * g.2) v := (act_mul_pair g.1⁻¹ g.2⁻¹ g.1 g.2 v).symm
    _ = act (1, 1) v := by rw [inv_mul_cancel, inv_mul_cancel]
    _ = v := act_one v

private lemma act_inv_fix_pair {R : Type*} [CommRing R] {g₁ g₂ : GL (Fin 5) R}
    {v : Fin 5 → Matrix (Fin 5) (Fin 5) R} (h : act (g₁, g₂) v = v) :
    act (g₁⁻¹, g₂⁻¹) v = v :=
  act_inv_fix (g := (g₁, g₂)) h

private lemma orbit_eq_of_cocycle_cohomologous
    (v₀ : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ)
    {Pt : Type*} [AddCommGroup Pt] (galPt : GQ → Pt → Pt)
    (pt : G5 Qbar → Pt → Prop)
    (h_mul : ∀ g h P Q, (d1 g ∧ act g (mv Qbar v₀) = mv Qbar v₀) →
      (d1 h ∧ act h (mv Qbar v₀) = mv Qbar v₀) →
      pt g P → pt h Q → pt (g.1 * h.1, g.2 * h.2) (P + Q))
    (h_ker : ∀ g, (d1 g ∧ act g (mv Qbar v₀) = mv Qbar v₀) → pt g 0 →
      ∃ t : Qbarˣ, (g.1 : Matrix (Fin 5) (Fin 5) Qbar) = ((t : Qbar)⁻¹ ^ 2) • 1 ∧
        (g.2 : Matrix (Fin 5) (Fin 5) Qbar) = (t : Qbar) • 1)
    (h_surj : ∀ P : Pt, (5 : ℕ) • P = 0 →
      ∃ g, (d1 g ∧ act g (mv Qbar v₀) = mv Qbar v₀) ∧ pt g P)
    (h_inv : ∀ g₁ g₂ : GL (Fin 5) Qbar, d1 (g₁, g₂) → act (g₁, g₂) (mv Qbar v₀) = mv Qbar v₀ →
      ∀ P, pt (g₁, g₂) P → pt (g₁⁻¹, g₂⁻¹) (-P))
    (h_gal : ∀ g P σ, pt g P → pt (galG5 σ g) (galPt σ P))
    (v₁ v₂ : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ)
    (g₁ g₂ : G5 Qbar) (hd₁ : d1 g₁) (hd₂ : d1 g₂)
    (hact₁ : act g₁ (mv Qbar v₀) = mv Qbar v₁)
    (hact₂ : act g₂ (mv Qbar v₀) = mv Qbar v₂)
    (c₁ c₂ : GQ → Pt)
    (hc₁ : ∀ σ, pt (g₁.1⁻¹ * mG σ g₁.1, g₁.2⁻¹ * mG σ g₁.2) (c₁ σ))
    (hc₂ : ∀ σ, pt (g₂.1⁻¹ * mG σ g₂.1, g₂.2⁻¹ * mG σ g₂.2) (c₂ σ))
    (P : Pt) (hP5 : (5 : ℕ) • P = 0)
    (hcoh : ∀ σ : GQ, c₂ σ - c₁ σ = galPt σ P - P) :
    ∃ q : G5 ℚ, d1 q ∧ act q v₁ = v₂ := by
  obtain ⟨s, ⟨hds, hstabs⟩, hpts⟩ := h_surj P hP5
  obtain ⟨h, hh1_def, hh2_def⟩ : ∃ h : G5 Qbar,
      h.1 = g₂.1 * s.1⁻¹ * g₁.1⁻¹ ∧ h.2 = g₂.2 * s.2⁻¹ * g₁.2⁻¹ :=
    ⟨(g₂.1 * s.1⁻¹ * g₁.1⁻¹, g₂.2 * s.2⁻¹ * g₁.2⁻¹), rfl, rfl⟩
  have hdh : d1 h := by
    have h1 : d1 (g₂.1 * s.1⁻¹, g₂.2 * s.2⁻¹) := d1_mul_pair hd₂ (d1_inv hds)
    have h2 : d1 (g₂.1 * s.1⁻¹ * g₁.1⁻¹, g₂.2 * s.2⁻¹ * g₁.2⁻¹) := d1_mul_pair h1 (d1_inv hd₁)
    have hh_eq : h = (g₂.1 * s.1⁻¹ * g₁.1⁻¹, g₂.2 * s.2⁻¹ * g₁.2⁻¹) := Prod.ext hh1_def hh2_def
    rw [hh_eq]; exact h2
  have hacth : act h (mv Qbar v₁) = mv Qbar v₂ := by
    have hstabs_inv := act_inv_fix hstabs
    have hh1 : h.1 * g₁.1 = g₂.1 * s.1⁻¹ := by rw [hh1_def, mul_assoc, inv_mul_cancel, mul_one]
    have hh2 : h.2 * g₁.2 = g₂.2 * s.2⁻¹ := by rw [hh2_def, mul_assoc, inv_mul_cancel, mul_one]
    calc act h (mv Qbar v₁)
        = act h (act g₁ (mv Qbar v₀)) := by rw [hact₁]
      _ = act (h.1 * g₁.1, h.2 * g₁.2) (mv Qbar v₀) := (act_mul h g₁ _).symm
      _ = act (g₂.1 * s.1⁻¹, g₂.2 * s.2⁻¹) (mv Qbar v₀) := by rw [hh1, hh2]
      _ = act g₂ (act (s.1⁻¹, s.2⁻¹) (mv Qbar v₀)) := act_mul_pair g₂.1 g₂.2 s.1⁻¹ s.2⁻¹ (mv Qbar v₀)
      _ = mv Qbar v₂ := by rw [hstabs_inv, hact₂]
  refine descent_of_scalar_galois_cocycle v₁ v₂ h hdh hacth fun σ => ?_
  obtain ⟨a1, ha1_eq⟩ : ∃ a1 : G5 Qbar, a1 = (g₂.1⁻¹ * mG σ g₂.1, g₂.2⁻¹ * mG σ g₂.2) := ⟨_, rfl⟩
  obtain ⟨a2, ha2_eq⟩ : ∃ a2 : G5 Qbar, a2 = ((mG σ s.1)⁻¹, (mG σ s.2)⁻¹) := ⟨_, rfl⟩
  obtain ⟨a3, ha3_eq⟩ : ∃ a3 : G5 Qbar, a3 = ((g₁.1⁻¹ * mG σ g₁.1)⁻¹, (g₁.2⁻¹ * mG σ g₁.2)⁻¹) := ⟨_, rfl⟩
  have hda1 : d1 a1 := by rw [ha1_eq]; exact d1_mul_pair (d1_inv hd₂) (galG5_d1 σ hd₂)
  have hstaba1 : act a1 (mv Qbar v₀) = mv Qbar v₀ := by rw [ha1_eq]; exact stab_of_orbit_cocycle σ g₂ v₀ v₂ hact₂
  have hdsσ : d1 (mG σ s.1, mG σ s.2) := galG5_d1 σ hds
  have hstabsσ : act (mG σ s.1, mG σ s.2) (mv Qbar v₀) = mv Qbar v₀ := act_mv_gal_fix σ s v₀ v₀ hstabs
  have hda2 : d1 a2 := by rw [ha2_eq]; exact d1_inv_pair hdsσ
  have hstaba2 : act a2 (mv Qbar v₀) = mv Qbar v₀ := by rw [ha2_eq]; exact act_inv_fix_pair hstabsσ
  have hdg1σ : d1 (g₁.1⁻¹ * mG σ g₁.1, g₁.2⁻¹ * mG σ g₁.2) := d1_mul_pair (d1_inv hd₁) (galG5_d1 σ hd₁)
  have hstabg1σ : act (g₁.1⁻¹ * mG σ g₁.1, g₁.2⁻¹ * mG σ g₁.2) (mv Qbar v₀) = mv Qbar v₀ :=
    stab_of_orbit_cocycle σ g₁ v₀ v₁ hact₁
  have hda3 : d1 a3 := by rw [ha3_eq]; exact d1_inv_pair hdg1σ
  have hstaba3 : act a3 (mv Qbar v₀) = mv Qbar v₀ := by rw [ha3_eq]; exact act_inv_fix_pair hstabg1σ
  have hpta1 : pt a1 (c₂ σ) := by rw [ha1_eq]; exact hc₂ σ
  have hpta2 : pt a2 (-(galPt σ P)) := by rw [ha2_eq]; exact h_inv (mG σ s.1) (mG σ s.2) hdsσ hstabsσ _ (h_gal s P σ hpts)
  have hpta3 : pt a3 (-(c₁ σ)) := by rw [ha3_eq]; exact h_inv _ _ hdg1σ hstabg1σ _ (hc₁ σ)
  obtain ⟨a12, ha12_eq⟩ : ∃ a12 : G5 Qbar, a12 = (s.1 * a1.1, s.2 * a1.2) := ⟨_, rfl⟩
  obtain ⟨a123, ha123_eq⟩ : ∃ a123 : G5 Qbar, a123 = (a12.1 * a2.1, a12.2 * a2.2) := ⟨_, rfl⟩
  obtain ⟨a, ha_eq⟩ : ∃ a : G5 Qbar, a = (a123.1 * a3.1, a123.2 * a3.2) := ⟨_, rfl⟩
  have hda12 : d1 a12 := by rw [ha12_eq]; exact d1_mul hds hda1
  have hstaba12 : act a12 (mv Qbar v₀) = mv Qbar v₀ := by rw [ha12_eq, act_mul, hstaba1, hstabs]
  have hda123 : d1 a123 := by rw [ha123_eq]; exact d1_mul hda12 hda2
  have hstaba123 : act a123 (mv Qbar v₀) = mv Qbar v₀ := by rw [ha123_eq, act_mul, hstaba2, hstaba12]
  have hda : d1 a := by rw [ha_eq]; exact d1_mul hda123 hda3
  have hstaba : act a (mv Qbar v₀) = mv Qbar v₀ := by rw [ha_eq, act_mul, hstaba3, hstaba123]
  have hpt12 : pt a12 (P + c₂ σ) := by rw [ha12_eq]; exact h_mul s a1 P (c₂ σ) ⟨hds, hstabs⟩ ⟨hda1, hstaba1⟩ hpts hpta1
  have hpt123 : pt a123 (P + c₂ σ + -(galPt σ P)) := by
    rw [ha123_eq]; exact h_mul a12 a2 (P + c₂ σ) (-(galPt σ P)) ⟨hda12, hstaba12⟩ ⟨hda2, hstaba2⟩ hpt12 hpta2
  have hptall : pt a (P + c₂ σ + -(galPt σ P) + -(c₁ σ)) := by
    rw [ha_eq]; exact h_mul a123 a3 (P + c₂ σ + -(galPt σ P)) (-(c₁ σ)) ⟨hda123, hstaba123⟩ ⟨hda3, hstaba3⟩ hpt123 hpta3
  rw [add_comm_group_sum0 P (c₁ σ) (c₂ σ) (galPt σ P) (hcoh σ)] at hptall
  obtain ⟨t, ht1, ht2⟩ := h_ker a ⟨hda, hstaba⟩ hptall
  have hconj1 : h.1⁻¹ * mG σ h.1 = g₁.1 * a.1 * g₁.1⁻¹ := by
    rw [hh1_def, ha_eq, ha123_eq, ha12_eq, ha1_eq, ha2_eq, ha3_eq]
    dsimp only
    rw [map_mul, map_mul, map_inv, map_inv]
    exact group_conj_cocycle g₁.1 g₂.1 s.1 (mG σ g₁.1) (mG σ g₂.1) (mG σ s.1)
  have hconj2 : h.2⁻¹ * mG σ h.2 = g₁.2 * a.2 * g₁.2⁻¹ := by
    rw [hh2_def, ha_eq, ha123_eq, ha12_eq, ha1_eq, ha2_eq, ha3_eq]
    dsimp only
    rw [map_mul, map_mul, map_inv, map_inv]
    exact group_conj_cocycle g₁.2 g₂.2 s.2 (mG σ g₁.2) (mG σ g₂.2) (mG σ s.2)
  exact ⟨t, gl_mul_eq_smul_of_conj hconj1 ht1, gl_mul_eq_smul_of_conj hconj2 ht2⟩

private noncomputable def sel5Rep (E : RatEllipticCurve) : TopRep ℤ GQ :=
  let Grep : TopRep ℤ GQ := E.toWeierstrass.galoisRepresentation
  let E5 : Submodule ℤ Grep := ker ((5 : ℤ) • LinearMap.id : Grep →ₗ[ℤ] Grep)
  .of (X := E5) (.ofMonoidHom {
    toFun σ := {
      toFun P := ⟨Grep.ρ σ P.1, by
        show (5 : ℤ) • Grep.ρ σ P.1 = 0
        rw [← map_smul, show (5 : ℤ) • P.1 = 0 from P.2, map_zero]⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp
      cont := by fun_prop }
    map_one' := by ext; simp [mk_apply]
    map_mul' _ _ := by ext; simp [mk_apply] })

private noncomputable def sel5Incl (E : RatEllipticCurve) :
    res (ContinuousMonoidHom.id GQ : _ →* _) (sel5Rep E) ⟶ E.toWeierstrass.galoisRepresentation :=
  ofHom (C := TopRep ℤ GQ) {
    toFun P := P.1, map_add' _ _ := rfl, map_smul' _ _ := rfl,
    cont := continuous_subtype_val, isIntertwining' _ := by ext; rfl }

private noncomputable def sel5Subgroup (E : RatEllipticCurve) :
    AddSubgroup (continuousCohomology 1 (sel5Rep E)) :=
  E.toWeierstrass.tateShafarevich.comap
    (ContinuousCohomology.map (X := sel5Rep E) (.id _) (sel5Incl E) 1).hom.toAddMonoidHom

private lemma sel5Rep_discrete (E : RatEllipticCurve) : DiscreteTopology (sel5Rep E) := by
  have : DiscreteTopology E.toWeierstrass.galoisRepresentation := ⟨rfl⟩
  show DiscreteTopology ↥(ker ((5 : ℤ) • LinearMap.id :
    E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))
  exact inferInstance

private lemma sel5Rep_act_lc (E : RatEllipticCurve) (P : sel5Rep E) :
    IsLocallyConstant (fun σ : GQ => (sel5Rep E).ρ σ P) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  have hpre : (fun σ : GQ => (sel5Rep E).ρ σ P) ⁻¹' {y} =
      (fun σ : GQ => Point.map (W' := E.toWeierstrass) σ.toAlgHom P.1) ⁻¹'
        {(y.1 : (E.toWeierstrass.baseChange Qbar).Point)} := by
    ext σ; exact Subtype.ext_iff
  rw [hpre]
  exact IsLocallyConstant.iff_isOpen_fiber.mp (point_orbit_isLocallyConstant E P.1)
    (y.1 : (E.toWeierstrass.baseChange Qbar).Point)

private lemma mem_sel5Subgroup_iff (E : RatEllipticCurve)
    (c : GQ → sel5Rep E) (hc_lc : IsLocallyConstant c)
    (hc_coc : ∀ σ τ : GQ, c (σ * τ) = c σ + (sel5Rep E).ρ σ (c τ)) :
    @cohomClassOf _ _ _ _ (sel5Rep E) (sel5Rep_discrete E) (sel5Rep_act_lc E) c hc_lc hc_coc ∈
        sel5Subgroup E ↔
      (∀ w : InfinitePlace ℚ, ∃ Q : (E.toWeierstrass.baseChange Qbar).Point, ∀ σ,
        let φ := absoluteGaloisGroup.map (algebraMap ℚ w.Completion) σ
        (c φ).1 = Point.map (W' := E.toWeierstrass) φ.toAlgHom Q - Q) ∧
      (∀ w : HeightOneSpectrum (𝓞 ℚ), ∃ Q : (E.toWeierstrass.baseChange Qbar).Point, ∀ σ,
        let φ := absoluteGaloisGroup.map (algebraMap ℚ (w.adicCompletion ℚ)) σ
        (c φ).1 = Point.map (W' := E.toWeierstrass) φ.toAlgHom Q - Q) := by
  let W := E.toWeierstrass
  let Grep : TopRep ℤ GQ := W.galoisRepresentation
  have hdiscG : DiscreteTopology Grep := ⟨rfl⟩
  have hdiscr : DiscreteTopology (sel5Rep E) := sel5Rep_discrete E
  have hactG : ∀ P : Grep, IsLocallyConstant (fun σ : GQ => Grep.ρ σ P) :=
    fun P => point_orbit_isLocallyConstant E P
  have hc1_lc : IsLocallyConstant (fun σ : GQ => (sel5Incl E) (c ((ContinuousMonoidHom.id GQ) σ))) :=
    hc_lc.comp (sel5Incl E)
  have hc1_coc : ∀ σ τ : GQ, (sel5Incl E) (c ((ContinuousMonoidHom.id GQ) (σ * τ))) =
      (sel5Incl E) (c ((ContinuousMonoidHom.id GQ) σ)) +
        Grep.ρ σ ((sel5Incl E) (c ((ContinuousMonoidHom.id GQ) τ))) :=
    fun σ τ => congrArg Subtype.val (hc_coc σ τ)
  change (ContinuousCohomology.map (X := sel5Rep E) (.id _) (sel5Incl E) 1).hom
    (cohomClassOf (sel5Rep E) (sel5Rep_act_lc E) c hc_lc hc_coc) ∈ W.tateShafarevich ↔ _
  have hmap1 := @map_cohomClassOf GQ GQ _ _ _ _ _ _ (sel5Rep E) Grep hdiscr hdiscG
    (sel5Rep_act_lc E) hactG (.id _) (sel5Incl E) c hc_lc hc_coc hc1_lc hc1_coc
  rw [hmap1]
  rw [WeierstrassCurve.Affine.tateShafarevich, AddSubgroup.mem_inf,
    ContinuousCohomology.mem_tateShafarevich, ContinuousCohomology.mem_tateShafarevich]
  have hplace : ∀ (L : Type) [Field L] [Algebra ℚ L],
      (ContinuousCohomology.map (absoluteGaloisGroup.map (algebraMap ℚ L)) (𝟙 _) 1).hom
        (cohomClassOf Grep hactG (fun σ => (sel5Incl E) (c ((ContinuousMonoidHom.id GQ) σ))) hc1_lc hc1_coc) = 0 ↔
      ∃ Q : (W.baseChange Qbar).Point, ∀ σ : absoluteGaloisGroup L,
        let φ := absoluteGaloisGroup.map (algebraMap ℚ L) σ
        (c φ).1 = Point.map (W' := W) φ.toAlgHom Q - Q := by
    intro L _ _
    let φ := absoluteGaloisGroup.map (algebraMap ℚ L)
    let GLrep : TopRep ℤ (absoluteGaloisGroup L) := TopRep.res φ Grep
    have : DiscreteTopology GLrep := hdiscG
    have hactL : ∀ P : GLrep, IsLocallyConstant (fun σ => GLrep.ρ σ P) :=
      fun P => (hactG P).comp_continuous φ.continuous
    have hcL_lc : IsLocallyConstant (fun σ : absoluteGaloisGroup L =>
        (𝟙 GLrep) ((sel5Incl E) (c ((ContinuousMonoidHom.id GQ) (φ σ))))) :=
      hc1_lc.comp_continuous φ.continuous
    have hcL_coc : ∀ g h : absoluteGaloisGroup L,
        (𝟙 GLrep) ((sel5Incl E) (c ((ContinuousMonoidHom.id GQ) (φ (g * h))))) =
          (𝟙 GLrep) ((sel5Incl E) (c ((ContinuousMonoidHom.id GQ) (φ g)))) +
            GLrep.ρ g ((𝟙 GLrep) ((sel5Incl E) (c ((ContinuousMonoidHom.id GQ) (φ h))))) := by
      intro g h
      have h1 := hc1_coc (φ g) (φ h)
      rw [map_mul]
      exact h1
    have hmap2 := @map_cohomClassOf (absoluteGaloisGroup L) GQ _ _ _ _ _ _ Grep GLrep hdiscG hdiscG
      hactG hactL φ (𝟙 GLrep) (fun σ => (sel5Incl E) (c ((ContinuousMonoidHom.id GQ) σ)))
      hc1_lc hc1_coc hcL_lc hcL_coc
    rw [hmap2]
    exact cohomClassOf_eq_zero_iff GLrep hactL _ hcL_lc hcL_coc
  exact ⟨fun ⟨hi, hf⟩ => ⟨fun w => (hplace w.Completion).mp (hi w), fun w => (hplace (w.adicCompletion ℚ)).mp (hf w)⟩,
         fun ⟨hi, hf⟩ => ⟨fun w => (hplace w.Completion).mpr (hi w), fun w => (hplace (w.adicCompletion ℚ)).mpr (hf w)⟩⟩

private lemma build_cocycle_of_orbit (E : RatEllipticCurve)
    (h_tors : ∀ g P, (d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) →
      ptOf E g P → (5 : ℕ) • P = 0)
    (h_mul : ∀ g h P Q, (d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) →
      (d1 h ∧ act h (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) →
      ptOf E g P → ptOf E h Q → ptOf E (g.1 * h.1, g.2 * h.2) (P + Q))
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) (g : G5 Qbar)
    (hdg : d1 g) (hactg : act g (mv Qbar (v0 E.A E.B)) = mv Qbar v) :
    ∃ (c : GQ → sel5Rep E) (_ : IsLocallyConstant c)
      (_ : ∀ σ τ : GQ, c (σ * τ) = c σ + (sel5Rep E).ρ σ (c τ)),
      ∀ σ : GQ, ptOf E (g.1⁻¹ * mG σ g.1, g.2⁻¹ * mG σ g.2) (c σ).1 := by
  have hstab_σ : ∀ σ : GQ, act (g.1⁻¹ * mG σ g.1, g.2⁻¹ * mG σ g.2) (mv Qbar (v0 E.A E.B)) =
      mv Qbar (v0 E.A E.B) := fun σ => stab_of_orbit_cocycle σ g _ _ hactg
  have hd_σ : ∀ σ : GQ, d1 (g.1⁻¹ * mG σ g.1, g.2⁻¹ * mG σ g.2) :=
    fun σ => d1_mul_pair (d1_inv hdg) (galG5_d1 σ hdg)
  choose c0 hc0 hc0_uniq using fun σ : GQ => ptOf_exists_unique E _ (hstab_σ σ)
  have hc5 : ∀ σ : GQ, (5 : ℤ) • c0 σ = 0 := fun σ => by
    exact_mod_cast h_tors _ _ ⟨hd_σ σ, hstab_σ σ⟩ (hc0 σ)
  let c : GQ → sel5Rep E := fun σ => ⟨c0 σ, hc5 σ⟩
  let S : Finset Qbar :=
    Finset.univ.image (fun p : Fin 5 × Fin 5 => (g.1 : Matrix (Fin 5) (Fin 5) Qbar) p.1 p.2) ∪
    Finset.univ.image (fun p : Fin 5 × Fin 5 => (g.2 : Matrix (Fin 5) (Fin 5) Qbar) p.1 p.2)
  have hc_lc : IsLocallyConstant c := by
    refine isLocallyConstant_of_finset_fixed S c fun σ τ hst => ?_
    have hg1 : mG σ g.1 = mG τ g.1 := by
      ext a b
      exact hst _ (by
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl ⟨(a, b), rfl⟩)
    have hg2 : mG σ g.2 = mG τ g.2 := by
      ext a b
      exact hst _ (by
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨(a, b), rfl⟩)
    apply Subtype.ext
    have hptτ : ptOf E (g.1⁻¹ * mG σ g.1, g.2⁻¹ * mG σ g.2) (c0 τ) := by
      rw [hg1, hg2]; exact hc0 τ
    exact (hc0_uniq σ (c0 τ) hptτ).symm
  have hc_coc : ∀ σ τ : GQ, c (σ * τ) = c σ + (sel5Rep E).ρ σ (c τ) := by
    intro σ τ
    apply Subtype.ext
    have hmul_eq : (g.1⁻¹ * mG (σ * τ) g.1, g.2⁻¹ * mG (σ * τ) g.2) =
        ((g.1⁻¹ * mG σ g.1) * mG σ (g.1⁻¹ * mG τ g.1),
         (g.2⁻¹ * mG σ g.2) * mG σ (g.2⁻¹ * mG τ g.2)) := by
      simp only [mG_mul, map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
    have hpt_gal := ptOf_map_galois E _ (c0 τ) σ (hc0 τ)
    have hpt_sum := h_mul _ (galG5 σ _) (c0 σ) _
      ⟨hd_σ σ, hstab_σ σ⟩
      ⟨galG5_d1 σ (hd_σ τ), act_mv_gal_fix σ _ _ _ (hstab_σ τ)⟩
      (hc0 σ) hpt_gal
    dsimp only [galG5] at hpt_sum
    rw [← hmul_eq] at hpt_sum
    exact (hc0_uniq (σ * τ) _ hpt_sum).symm
  exact ⟨c, hc_lc, hc_coc, hc0⟩

private lemma class_eq_of_rel (E : RatEllipticCurve)
    (h_tors : ∀ g P, (d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) →
      ptOf E g P → (5 : ℕ) • P = 0)
    (h_mul : ∀ g h P Q, (d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) →
      (d1 h ∧ act h (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) →
      ptOf E g P → ptOf E h Q → ptOf E (g.1 * h.1, g.2 * h.2) (P + Q))
    (v₁ v₂ : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) (g₁ g₂ : G5 Qbar)
    (hd₁ : d1 g₁) (hd₂ : d1 g₂)
    (hact₁ : act g₁ (mv Qbar (v0 E.A E.B)) = mv Qbar v₁)
    (hact₂ : act g₂ (mv Qbar (v0 E.A E.B)) = mv Qbar v₂)
    (c₁ c₂ : GQ → sel5Rep E) (hc₁_lc : IsLocallyConstant c₁) (hc₂_lc : IsLocallyConstant c₂)
    (hc₁_coc : ∀ σ τ, c₁ (σ * τ) = c₁ σ + (sel5Rep E).ρ σ (c₁ τ))
    (hc₂_coc : ∀ σ τ, c₂ (σ * τ) = c₂ σ + (sel5Rep E).ρ σ (c₂ τ))
    (hpt₁ : ∀ σ, ptOf E (g₁.1⁻¹ * mG σ g₁.1, g₁.2⁻¹ * mG σ g₁.2) (c₁ σ).1)
    (hpt₂ : ∀ σ, ptOf E (g₂.1⁻¹ * mG σ g₂.1, g₂.2⁻¹ * mG σ g₂.2) (c₂ σ).1)
    (hrel : ∃ q : G5 ℚ, d1 q ∧ act q v₁ = v₂) :
    @cohomClassOf _ _ _ _ (sel5Rep E) (sel5Rep_discrete E) (sel5Rep_act_lc E) c₁ hc₁_lc hc₁_coc =
      @cohomClassOf _ _ _ _ (sel5Rep E) (sel5Rep_discrete E) (sel5Rep_act_lc E) c₂ hc₂_lc hc₂_coc := by
  have : DiscreteTopology E.toWeierstrass.galoisRepresentation := ⟨rfl⟩
  have : DiscreteTopology (sel5Rep E) := sel5Rep_discrete E
  rcases hrel with ⟨q, hdq, hactq⟩
  let mapQ : GL (Fin 5) ℚ →* GL (Fin 5) Qbar :=
    Units.map (Rat.castHom Qbar).mapMatrix.toMonoidHom
  let qQ : G5 Qbar := (mapQ q.1, mapQ q.2)
  have hdqQ : d1 qQ := by
    ext
    have h1 : (q.1 : Matrix (Fin 5) (Fin 5) ℚ).det * (q.2 : Matrix (Fin 5) (Fin 5) ℚ).det ^ 2 = 1 := by
      have := congrArg Units.val hdq
      simpa [GeneralLinearGroup.val_det_apply] using this
    have h2 := congrArg (Rat.castHom Qbar) h1
    rw [map_mul, map_pow, map_one, RingHom.map_det, RingHom.map_det] at h2
    simpa [qQ, mapQ, GeneralLinearGroup.val_det_apply] using h2
  have hactqQ : act qQ (mv Qbar v₁) = mv Qbar v₂ := by
    funext i; ext a b
    have h1 := congrArg (Rat.castHom Qbar) (congrFun (congrFun (congrFun hactq i) a) b)
    simpa [qQ, mapQ, act, mv, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      map_sum, map_mul] using h1
  have hq_fix : ∀ σ : GQ, mG σ qQ.1 = qQ.1 ∧ mG σ qQ.2 = qQ.2 := by
    intro σ
    constructor <;> (ext a b; exact map_ratCast σ.toAlgHom _)
  obtain ⟨s, hs1_def, hs2_def⟩ : ∃ s : G5 Qbar,
      s.1 = g₁.1⁻¹ * qQ.1⁻¹ * g₂.1 ∧ s.2 = g₁.2⁻¹ * qQ.2⁻¹ * g₂.2 :=
    ⟨(g₁.1⁻¹ * qQ.1⁻¹ * g₂.1, g₁.2⁻¹ * qQ.2⁻¹ * g₂.2), rfl, rfl⟩
  have hs_eq : s = (g₁.1⁻¹ * qQ.1⁻¹ * g₂.1, g₁.2⁻¹ * qQ.2⁻¹ * g₂.2) := Prod.ext hs1_def hs2_def
  have hds : d1 s := by
    rw [hs_eq]
    exact d1_mul_pair (d1_mul_pair (d1_inv hd₁) (d1_inv hdqQ)) hd₂
  have hstabs : act s (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B) := by
    have hqinv : act (qQ.1⁻¹, qQ.2⁻¹) (mv Qbar v₂) = mv Qbar v₁ := by
      rw [← hactqQ, ← act_mul_pair qQ.1⁻¹ qQ.2⁻¹ qQ.1 qQ.2 _, inv_mul_cancel, inv_mul_cancel, act_one]
    have hg1inv : act (g₁.1⁻¹, g₁.2⁻¹) (mv Qbar v₁) = mv Qbar (v0 E.A E.B) := by
      rw [← hact₁, ← act_mul_pair g₁.1⁻¹ g₁.2⁻¹ g₁.1 g₁.2 _, inv_mul_cancel, inv_mul_cancel, act_one]
    rw [hs_eq, act_mul_pair (g₁.1⁻¹ * qQ.1⁻¹) (g₁.2⁻¹ * qQ.2⁻¹) g₂.1 g₂.2 _, hact₂,
      act_mul_pair g₁.1⁻¹ g₁.2⁻¹ qQ.1⁻¹ qQ.2⁻¹ _, hqinv, hg1inv]
  obtain ⟨P, hptP, _⟩ := ptOf_exists_unique E s hstabs
  have hP5 : (5 : ℤ) • P = 0 := by exact_mod_cast h_tors s P ⟨hds, hstabs⟩ hptP
  have hnegP5 : (5 : ℤ) • (-P) = 0 := by
    have h : ∀ {G : Type} [AddCommGroup G] (x : G), (5 : ℤ) • x = 0 → (5 : ℤ) • (-x) = 0 :=
      fun x hx => by rw [smul_neg, hx, neg_zero]
    exact h P hP5
  rw [← sub_eq_zero, ← cohomClassOf_sub, cohomClassOf_eq_zero_iff]
  refine ⟨⟨-P, hnegP5⟩, fun σ => ?_⟩
  apply Subtype.ext
  obtain ⟨b1, hb1_eq⟩ : ∃ b1 : G5 Qbar, b1 = (g₂.1⁻¹ * mG σ g₂.1, g₂.2⁻¹ * mG σ g₂.2) := ⟨_, rfl⟩
  obtain ⟨b2, hb2_eq⟩ : ∃ b2 : G5 Qbar, b2 = ((mG σ s.1)⁻¹, (mG σ s.2)⁻¹) := ⟨_, rfl⟩
  obtain ⟨sb1, hsb1_eq⟩ : ∃ sb1 : G5 Qbar, sb1 = (s.1 * b1.1, s.2 * b1.2) := ⟨_, rfl⟩
  have hdb1 : d1 b1 := by rw [hb1_eq]; exact d1_mul_pair (d1_inv hd₂) (galG5_d1 σ hd₂)
  have hstabb1 : act b1 (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B) := by
    rw [hb1_eq]; exact stab_of_orbit_cocycle σ g₂ _ _ hact₂
  have hdsσ : d1 (mG σ s.1, mG σ s.2) := galG5_d1 σ hds
  have hstabsσ : act (mG σ s.1, mG σ s.2) (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B) :=
    act_mv_gal_fix σ s _ _ hstabs
  have hdb2 : d1 b2 := by rw [hb2_eq]; exact d1_inv_pair hdsσ
  have hstabb2 : act b2 (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B) := by
    rw [hb2_eq]; exact act_inv_fix_pair hstabsσ
  have hdsb1 : d1 sb1 := by rw [hsb1_eq]; exact d1_mul hds hdb1
  have hstabsb1 : act sb1 (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B) := by
    rw [hsb1_eq, act_mul, hstabb1, hstabs]
  let x1 : (E.toWeierstrass.baseChange Qbar).Point := (c₁ σ).1
  let x2 : (E.toWeierstrass.baseChange Qbar).Point := (c₂ σ).1
  have hptb1 : ptOf E b1 x2 := by rw [hb1_eq]; exact hpt₂ σ
  have hptb2 : ptOf E b2 (-(Point.map (W' := E.toWeierstrass) σ.toAlgHom P)) := by
    rw [hb2_eq]
    exact ptOf_inv_pair E h_mul (mG σ s.1) (mG σ s.2) hdsσ hstabsσ _ (ptOf_map_galois E s P σ hptP)
  have hpt_sb1 : ptOf E sb1 (P + x2) := by
    rw [hsb1_eq]; exact h_mul s b1 P x2 ⟨hds, hstabs⟩ ⟨hdb1, hstabb1⟩ hptP hptb1
  have hpt_prod2 : ptOf E (sb1.1 * b2.1, sb1.2 * b2.2)
      (P + x2 + -(Point.map (W' := E.toWeierstrass) σ.toAlgHom P)) :=
    h_mul sb1 b2 (P + x2) _ ⟨hdsb1, hstabsb1⟩ ⟨hdb2, hstabb2⟩ hpt_sb1 hptb2
  have hrel_g : (g₁.1⁻¹ * mG σ g₁.1, g₁.2⁻¹ * mG σ g₁.2) = (sb1.1 * b2.1, sb1.2 * b2.2) := by
    rw [hsb1_eq, hb1_eq, hb2_eq]
    dsimp only
    rw [hs1_def, hs2_def]
    apply Prod.ext
    · dsimp only
      rw [map_mul, map_mul, map_inv, map_inv, (hq_fix σ).1]
      exact group_rel_cocycle g₁.1 g₂.1 qQ.1 (mG σ g₁.1) (mG σ g₂.1)
    · dsimp only
      rw [map_mul, map_mul, map_inv, map_inv, (hq_fix σ).2]
      exact group_rel_cocycle g₁.2 g₂.2 qQ.2 (mG σ g₁.2) (mG σ g₂.2)
  rw [← hrel_g] at hpt_prod2
  obtain ⟨_, _, huniq⟩ := ptOf_exists_unique E _ (stab_of_orbit_cocycle σ g₁ _ _ hact₁)
  have heq : x1 = P + x2 + -(Point.map (W' := E.toWeierstrass) σ.toAlgHom P) :=
    (huniq _ (hpt₁ σ)).trans (huniq _ hpt_prod2).symm
  change x1 - x2 = Point.map (W' := E.toWeierstrass) σ.toAlgHom (-P) - (-P)
  rw [map_neg]
  exact add_comm_group_rel_sub x1 x2 P (Point.map (W' := E.toWeierstrass) σ.toAlgHom P) heq

private lemma sel5_finite_of_finset (E : RatEllipticCurve)
    (hS_ex : ∃ S : Finset (GQ → (E.toWeierstrass.baseChange Qbar).Point),
      ∀ c : GQ → (E.toWeierstrass.baseChange Qbar).Point,
        IsLocallyConstant c → (∀ σ, (5 : ℕ) • c σ = 0) →
        (∀ σ τ, c (σ * τ) = c σ + Point.map (W' := E.toWeierstrass) σ.toAlgHom (c τ)) →
        (∀ v : InfinitePlace ℚ, ∃ Q, ∀ σ,
          let φ := absoluteGaloisGroup.map (algebraMap ℚ v.Completion) σ
          c φ = Point.map (W' := E.toWeierstrass) φ.toAlgHom Q - Q) →
        (∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ Q, ∀ σ,
          let φ := absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) σ
          c φ = Point.map (W' := E.toWeierstrass) φ.toAlgHom Q - Q) →
        ∃ f ∈ S, ∃ Q, (5 : ℕ) • Q = 0 ∧
          ∀ σ, c σ = f σ + Point.map (W' := E.toWeierstrass) σ.toAlgHom Q - Q) :
    Finite (sel5Subgroup E) := by
  have : DiscreteTopology E.toWeierstrass.galoisRepresentation := ⟨rfl⟩
  have : DiscreteTopology (sel5Rep E) := sel5Rep_discrete E
  let W := E.toWeierstrass
  obtain ⟨S, hS⟩ := hS_ex
  let toSel : (GQ → (W.baseChange Qbar).Point) → Option (sel5Subgroup E) := fun f =>
    if hf : IsLocallyConstant f ∧ (∀ σ, (5 : ℤ) • f σ = 0) ∧
        (∀ σ τ, f (σ * τ) = f σ + Point.map (W' := W) σ.toAlgHom (f τ)) then
      let c : GQ → sel5Rep E := fun σ => ⟨f σ, hf.2.1 σ⟩
      have hc_lc : IsLocallyConstant c := by
        rw [IsLocallyConstant.iff_isOpen_fiber]
        intro y
        have hpre : c ⁻¹' {y} = f ⁻¹' {(y.1 : (W.baseChange Qbar).Point)} := by
          ext σ; exact Subtype.ext_iff
        rw [hpre]
        exact IsLocallyConstant.iff_isOpen_fiber.mp hf.1 (y.1 : (W.baseChange Qbar).Point)
      have hc_coc : ∀ σ τ, c (σ * τ) = c σ + (sel5Rep E).ρ σ (c τ) :=
        fun σ τ => Subtype.ext (hf.2.2 σ τ)
      if hmem : cohomClassOf (sel5Rep E) (sel5Rep_act_lc E) c hc_lc hc_coc ∈ sel5Subgroup E then
        some ⟨cohomClassOf (sel5Rep E) (sel5Rep_act_lc E) c hc_lc hc_coc, hmem⟩
      else none
    else none
  have hsub : Set.univ ⊆ {x : sel5Subgroup E | ∃ f ∈ S, toSel f = some x} := by
    intro x _
    obtain ⟨c, hc_lc, hc_coc, hcx⟩ := cohomClassOf_surjective (sel5Rep E) (sel5Rep_act_lc E) x.1
    have hxmem : cohomClassOf (sel5Rep E) (sel5Rep_act_lc E) c hc_lc hc_coc ∈ sel5Subgroup E := by
      rw [hcx]; exact x.2
    obtain ⟨hinf, hfin⟩ := (mem_sel5Subgroup_iff E c hc_lc hc_coc).mp hxmem
    let c0 : GQ → (W.baseChange Qbar).Point := fun σ => (c σ).1
    have hc0_lc : IsLocallyConstant c0 := hc_lc.comp (fun u => (u.1 : (W.baseChange Qbar).Point))
    have hc0_5 : ∀ σ, (5 : ℕ) • c0 σ = 0 := fun σ => by exact_mod_cast (c σ).2
    have hc0_coc : ∀ σ τ, c0 (σ * τ) = c0 σ + Point.map (W' := W) σ.toAlgHom (c0 τ) :=
      fun σ τ => congrArg (fun u : sel5Rep E => (u.1 : (W.baseChange Qbar).Point)) (hc_coc σ τ)
    obtain ⟨f, hfS, Q, hQ5, hfc⟩ := hS c0 hc0_lc hc0_5 hc0_coc hinf hfin
    have hf_eq : ∀ σ, f σ = c0 σ - (Point.map (W' := W) σ.toAlgHom Q - Q) := by
      intro σ
      have h1 : ∀ {G : Type} [AddCommGroup G] (a b c d : G), a = b + c - d → b = a - (c - d) :=
        fun a b c d h => by rw [h]; abel
      exact h1 (c0 σ) (f σ) (Point.map (W' := W) σ.toAlgHom Q) Q (hfc σ)
    have hf_lc : IsLocallyConstant f := by
      have hQ_lc : IsLocallyConstant (fun σ : GQ => Point.map (W' := W) σ.toAlgHom Q - Q) :=
        (point_orbit_isLocallyConstant E Q).sub (IsLocallyConstant.const Q)
      have : f = fun σ => c0 σ - (Point.map (W' := W) σ.toAlgHom Q - Q) := funext hf_eq
      rw [this]
      exact hc0_lc.sub hQ_lc
    have hf_5 : ∀ σ, (5 : ℤ) • f σ = 0 := by
      intro σ
      rw [hf_eq σ]
      have hQ5z : (5 : ℤ) • Q = 0 := by exact_mod_cast hQ5
      have hc05z : (5 : ℤ) • c0 σ = 0 := by exact_mod_cast hc0_5 σ
      have h5 : ∀ {G : Type} [AddCommGroup G] (a b q : G),
          (5 : ℤ) • a = 0 → (5 : ℤ) • b = 0 → (5 : ℤ) • q = 0 → (5 : ℤ) • (a - (b - q)) = 0 :=
        fun a b q ha hb hq => by rw [smul_sub, smul_sub, ha, hb, hq, sub_self, sub_self]
      have hmapQ5 : (5 : ℤ) • Point.map (W' := W) σ.toAlgHom Q = 0 := by
        rw [← map_zsmul, hQ5z, map_zero]
      exact h5 (c0 σ) (Point.map (W' := W) σ.toAlgHom Q) Q hc05z hmapQ5 hQ5z
    have hf_coc : ∀ σ τ, f (σ * τ) = f σ + Point.map (W' := W) σ.toAlgHom (f τ) := by
      intro σ τ
      rw [hf_eq (σ * τ), hf_eq σ, hf_eq τ, hc0_coc σ τ, map_sub, map_sub]
      have hcomp : Point.map (W' := W) (σ * τ).toAlgHom Q =
          Point.map (W' := W) σ.toAlgHom (Point.map (W' := W) τ.toAlgHom Q) := by
        simp [Point.map_map]
      rw [hcomp]
      have h2 : ∀ {G : Type} [AddCommGroup G] (a b c e q : G),
          a + b - (e - q) = a - (c - q) + (b - (e - c)) := fun _ _ _ _ _ => by abel
      exact h2 (c0 σ) (Point.map (W' := W) σ.toAlgHom (c0 τ))
        (Point.map (W' := W) σ.toAlgHom Q)
        (Point.map (W' := W) σ.toAlgHom (Point.map (W' := W) τ.toAlgHom Q)) Q
    let cf : GQ → sel5Rep E := fun σ => ⟨f σ, hf_5 σ⟩
    have hcf_lc : IsLocallyConstant cf := by
      rw [IsLocallyConstant.iff_isOpen_fiber]
      intro y
      have hpre : cf ⁻¹' {y} = f ⁻¹' {(y.1 : (W.baseChange Qbar).Point)} := by
        ext σ; exact Subtype.ext_iff
      rw [hpre]
      exact IsLocallyConstant.iff_isOpen_fiber.mp hf_lc (y.1 : (W.baseChange Qbar).Point)
    have hcf_coc : ∀ σ τ, cf (σ * τ) = cf σ + (sel5Rep E).ρ σ (cf τ) :=
      fun σ τ => Subtype.ext (hf_coc σ τ)
    have hcls_eq : cohomClassOf (sel5Rep E) (sel5Rep_act_lc E) cf hcf_lc hcf_coc = x.1 := by
      rw [← hcx, ← sub_eq_zero, ← cohomClassOf_sub, cohomClassOf_eq_zero_iff]
      have hnegQ5 : (5 : ℤ) • (-Q) = 0 := by
        rw [smul_neg, show (5 : ℤ) • Q = 0 by exact_mod_cast hQ5, neg_zero]
      refine ⟨⟨-Q, hnegQ5⟩, fun σ => ?_⟩
      apply Subtype.ext
      change f σ - c0 σ = Point.map (W' := W) σ.toAlgHom (-Q) - (-Q)
      rw [hf_eq σ, map_neg]
      have h3 : ∀ {G : Type} [AddCommGroup G] (a b q : G),
          a - (b - q) - a = -b - -q := fun _ _ _ => by abel
      exact h3 (c0 σ) (Point.map (W' := W) σ.toAlgHom Q) Q
    have hcf_mem : cohomClassOf (sel5Rep E) (sel5Rep_act_lc E) cf hcf_lc hcf_coc ∈ sel5Subgroup E := by
      rw [hcls_eq]; exact x.2
    refine ⟨f, hfS, ?_⟩
    dsimp only [toSel]
    rw [dif_pos ⟨hf_lc, hf_5, hf_coc⟩, dif_pos hcf_mem]
    congr 1
    exact Subtype.ext hcls_eq
  have hfin_set : {x : sel5Subgroup E | ∃ f ∈ S, toSel f = some x}.Finite := by
    let T : Finset (sel5Subgroup E) := S.biUnion fun f => (toSel f).toFinset
    refine T.finite_toSet.subset ?_
    rintro x ⟨f, hfS, hfx⟩
    simp only [T, Finset.mem_coe, Finset.mem_biUnion, Option.mem_toFinset]
    exact ⟨f, hfS, hfx⟩
  exact Set.finite_univ_iff.mp (hfin_set.subset hsub)

/- Part 7: The Four Canonical Hypotheses and Main Assembly -/

/-- H1 (Weak Mordell-Weil): Finiteness of the cohomological 5-Selmer group Sel_5(E) for every
positive-discriminant rational elliptic curve E (4*E.A^3 + 27*E.B^2 < 0). -/
def H1 : Prop :=
  let K := AlgebraicClosure ℚ
  let G := absoluteGaloisGroup ℚ
  ∀ E : RatEllipticCurve, 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 →
    let W := E.toWeierstrass
    let P := (W.baseChange K).Point
    let actG (σ : G) (x : P) := Point.map (W' := W) σ.toAlgHom x
    ∃ S : Finset (G → P), ∀ c : G → P,
      IsLocallyConstant c → (∀ σ, (5 : ℕ) • c σ = 0) →
      (∀ σ τ, c (σ * τ) = c σ + actG σ (c τ)) →
      (∀ v : InfinitePlace ℚ, ∃ Q : P, ∀ σ,
        let φ := absoluteGaloisGroup.map (algebraMap ℚ v.Completion) σ
        c φ = actG φ Q - Q) →
      (∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ Q : P, ∀ σ,
        let φ := absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) σ
        c φ = actG φ Q - Q) →
      ∃ f ∈ S, ∃ Q : P, (5 : ℕ) • Q = 0 ∧ ∀ σ, c σ = f σ + actG σ Q - Q

/-- H2 (Fisher / Bhargava-Shankar Stabilizer-Heisenberg Theorem): For every positive-discriminant
rational elliptic curve E, the canonical evaluation at O_E = [0:0:0:0:1] induces a group isomorphism
Stab_{G5Tilde(Qbar)}(v0(E.A, E.B)) / Qbar^* ~= E(Qbar)[5]. -/
def H2 : Prop :=
  let K := AlgebraicClosure ℚ; let F := Fin 5; let M := Matrix F F
  let G5K := GL F K × GL F K
  let d1K (g : G5K) := g.1.det * g.2.det ^ 2 = 1
  let actK (g : G5K) (v : F → M K) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let e p q (c : ℚ) : M ℚ := single p q c - single q p c
  let v0K (a b : ℤ) := ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1,
    e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let mvK (v : F → M ℚ) i := (v i).map (castHom K)
  ∀ E : RatEllipticCurve, 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 →
    let W := E.toWeierstrass.baseChange K
    let stab (g : G5K) := d1K g ∧ actK g (mvK (v0K E.A E.B)) = mvK (v0K E.A E.B)
    let pt (g : G5K) (P : W.Point) : Prop :=
      (P = 0 ∧ g.1⁻¹.1 4 0 = 0) ∨
      ∃ x y h, P = .some x y h ∧ g.1⁻¹.1 4 0 ≠ 0 ∧
        g.1⁻¹.1 4 1 = x * g.1⁻¹.1 4 0 ∧ g.1⁻¹.1 4 2 = y * g.1⁻¹.1 4 0
    (∀ g P, stab g → pt g P → (5 : ℕ) • P = 0) ∧
    (∀ g h P Q, stab g → stab h → pt g P → pt h Q → pt (g.1 * h.1, g.2 * h.2) (P + Q)) ∧
    (∀ g, stab g → pt g 0 →
      ∃ t : Kˣ, (g.1 : M K) = ((t : K)⁻¹ ^ 2) • 1 ∧ (g.2 : M K) = (t : K) • 1) ∧
    (∀ P : W.Point, (5 : ℕ) • P = 0 → ∃ g, stab g ∧ pt g P)

/-- H3 (Local solubility implies local coboundary / Greenberg approximation): If v in V_5(Q) lies
in the G5Tilde(Qbar)-orbit of v0(E.A, E.B) and has rank-<=2 points over R and every Q_p, then its
5-covering cocycle is locally a coboundary in E(Qbar) at every infinite and finite place of Q. -/
def H3 : Prop :=
  let K := AlgebraicClosure ℚ; let G := absoluteGaloisGroup ℚ
  let F := Fin 5; let M R := Matrix F F R; let G5K := GL F K × GL F K
  let d1K (g : G5K) := g.1.det * g.2.det ^ 2 = 1
  let actK (g : G5K) (v : F → M K) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let e p q (c : ℚ) : M ℚ := single p q c - single q p c
  let v0K (a b : ℤ) := ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1,
    e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let mvL (L : Type) [Field L] [CharZero L] (v : F → M ℚ) i := (v i).map (castHom L)
  let solL (L : Type) [Field L] [CharZero L] v :=
    ∃ x : F → L, x ≠ 0 ∧ (∑ i, x i • mvL L v i).rank ≤ 2
  let mGK (σ : G) : GL F K →* GL F K := Units.map σ.toAlgHom.toRingHom.mapMatrix.toMonoidHom
  ∀ E : RatEllipticCurve, 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 →
    let W := E.toWeierstrass.baseChange K
    let pt (g : G5K) (P : W.Point) : Prop :=
      (P = 0 ∧ g.1⁻¹.1 4 0 = 0) ∨
      ∃ x y h, P = .some x y h ∧ g.1⁻¹.1 4 0 ≠ 0 ∧
        g.1⁻¹.1 4 1 = x * g.1⁻¹.1 4 0 ∧ g.1⁻¹.1 4 2 = y * g.1⁻¹.1 4 0
    ∀ (v : F → M ℚ) (g : G5K) (c : G → W.Point),
      d1K g → actK g (mvL K (v0K E.A E.B)) = mvL K v →
      solL ℝ v → (∀ p [Fact p.Prime], solL (Padic p) v) →
      (∀ σ : G, pt (g.1⁻¹ * mGK σ g.1, g.2⁻¹ * mGK σ g.2) (c σ)) →
      (∀ w : InfinitePlace ℚ, ∃ Q : W.Point, ∀ σ,
        let φ := absoluteGaloisGroup.map (algebraMap ℚ w.Completion) σ
        c φ = Point.map (W' := E.toWeierstrass) φ.toAlgHom Q - Q) ∧
      (∀ w : HeightOneSpectrum (𝓞 ℚ), ∃ Q : W.Point, ∀ σ,
        let φ := absoluteGaloisGroup.map (algebraMap ℚ (w.adicCompletion ℚ)) σ
        c φ = Point.map (W' := E.toWeierstrass) φ.toAlgHom Q - Q)

/-- H4 (O'Neil / Fisher / ABHN Selmer-to-orbit parametrization): Every 5-Selmer cocycle of a
positive-discriminant rational elliptic curve E is realized (up to E[5]-coboundary) by an
everywhere locally soluble rational vector v in the G5Tilde(Qbar)-orbit of v0(E.A, E.B). -/
def H4 : Prop :=
  let K := AlgebraicClosure ℚ; let G := absoluteGaloisGroup ℚ
  let F := Fin 5; let M R := Matrix F F R; let G5K := GL F K × GL F K
  let d1K (g : G5K) := g.1.det * g.2.det ^ 2 = 1
  let actK (g : G5K) (v : F → M K) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let e p q (c : ℚ) : M ℚ := single p q c - single q p c
  let v0K (a b : ℤ) := ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1,
    e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let mvL (L : Type) [Field L] [CharZero L] (v : F → M ℚ) i := (v i).map (castHom L)
  let solL (L : Type) [Field L] [CharZero L] v :=
    ∃ x : F → L, x ≠ 0 ∧ (∑ i, x i • mvL L v i).rank ≤ 2
  let mGK (σ : G) : GL F K →* GL F K := Units.map σ.toAlgHom.toRingHom.mapMatrix.toMonoidHom
  ∀ E : RatEllipticCurve, 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 →
    let W := E.toWeierstrass.baseChange K
    let pt (g : G5K) (P : W.Point) : Prop :=
      (P = 0 ∧ g.1⁻¹.1 4 0 = 0) ∨
      ∃ x y h, P = .some x y h ∧ g.1⁻¹.1 4 0 ≠ 0 ∧
        g.1⁻¹.1 4 1 = x * g.1⁻¹.1 4 0 ∧ g.1⁻¹.1 4 2 = y * g.1⁻¹.1 4 0
    ∀ c : G → W.Point,
      IsLocallyConstant c → (∀ σ, (5 : ℕ) • c σ = 0) →
      (∀ σ τ, c (σ * τ) = c σ + Point.map (W' := E.toWeierstrass) σ.toAlgHom (c τ)) →
      (∀ w : InfinitePlace ℚ, ∃ Q : W.Point, ∀ σ,
        let φ := absoluteGaloisGroup.map (algebraMap ℚ w.Completion) σ
        c φ = Point.map (W' := E.toWeierstrass) φ.toAlgHom Q - Q) →
      (∀ w : HeightOneSpectrum (𝓞 ℚ), ∃ Q : W.Point, ∀ σ,
        let φ := absoluteGaloisGroup.map (algebraMap ℚ (w.adicCompletion ℚ)) σ
        c φ = Point.map (W' := E.toWeierstrass) φ.toAlgHom Q - Q) →
      ∃ (v : F → M ℚ) (g : G5K) (Q : W.Point),
        d1K g ∧ actK g (mvL K (v0K E.A E.B)) = mvL K v ∧
        solL ℝ v ∧ (∀ p [Fact p.Prime], solL (Padic p) v) ∧
        (5 : ℕ) • Q = 0 ∧
        ∀ σ : G, pt (g.1⁻¹ * mGK σ g.1, g.2⁻¹ * mGK σ g.2)
          (c σ + Point.map (W' := E.toWeierstrass) σ.toAlgHom Q - Q)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 E hΔ
  have : DiscreteTopology E.toWeierstrass.galoisRepresentation := ⟨rfl⟩
  have : DiscreteTopology (sel5Rep E) := sel5Rep_discrete E
  let W := E.toWeierstrass
  let r := sel5Rep E
  let Sel5 := sel5Subgroup E
  let F := Fin 5
  let rel (u v : F → Matrix F F ℚ) : Prop := ∃ g : G5 ℚ, d1 g ∧ act g u = v
  let sol (L : Type) [Field L] [CharZero L] (v : F → Matrix F F ℚ) : Prop :=
    ∃ x : F → L, x ≠ 0 ∧ (∑ i, x i • mv L v i).rank ≤ 2
  let O : Set (Quot rel) :=
    {x | ∃ v, Quot.mk rel v = x ∧ (∀ i, (v i)ᵀ = -v i) ∧
      (∃ g : G5 ℂ, d1 g ∧ act g (mv ℂ (v0 E.A E.B)) = mv ℂ v) ∧
      ¬ rel (v0 E.A E.B) v ∧ sol ℝ v ∧ ∀ p [Fact p.Prime], sol (Padic p) v}
  have h2E := h2 E hΔ
  have h2_tors : ∀ g P, (d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) →
      ptOf E g P → (5 : ℕ) • P = 0 := h2E.1
  have h2_mul : ∀ g h P Q, (d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) →
      (d1 h ∧ act h (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) →
      ptOf E g P → ptOf E h Q → ptOf E (g.1 * h.1, g.2 * h.2) (P + Q) := h2E.2.1
  have h2_ker : ∀ g, (d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) → ptOf E g 0 →
      ∃ t : Qbarˣ, (g.1 : Matrix (Fin 5) (Fin 5) Qbar) = ((t : Qbar)⁻¹ ^ 2) • 1 ∧
        (g.2 : Matrix (Fin 5) (Fin 5) Qbar) = (t : Qbar) • 1 := h2E.2.2.1
  have h2_surj : ∀ P : (W.baseChange Qbar).Point, (5 : ℕ) • P = 0 →
      ∃ g, (d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)) ∧ ptOf E g P := h2E.2.2.2
  have hSel5_fin : Finite Sel5 := sel5_finite_of_finset E (h1 E hΔ)
  have horb_data : ∀ x : O, ∃ (v : F → Matrix F F ℚ) (g : G5 Qbar),
      Quot.mk rel v = x.1 ∧ d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar v ∧
      ¬ rel (v0 E.A E.B) v ∧ sol ℝ v ∧ ∀ p [Fact p.Prime], sol (Padic p) v := by
    rintro ⟨x, v, hvx, _, hC, hnt, hR, hP⟩
    obtain ⟨g, hdg, hactg⟩ := (orbit_C_iff_Qbar (v0 E.A E.B) v).mp hC
    exact ⟨v, g, hvx, hdg, hactg, hnt, hR, hP⟩
  choose vO gO hvO_mk hdgO hactgO hntO hRO hPO using horb_data
  choose cO hcO_lc hcO_coc hptO using fun x : O =>
    build_cocycle_of_orbit E h2_tors h2_mul (vO x) (gO x) (hdgO x) (hactgO x)
  have hmemO : ∀ x : O, cohomClassOf r (sel5Rep_act_lc E) (cO x) (hcO_lc x) (hcO_coc x) ∈ Sel5 := by
    intro x
    rw [mem_sel5Subgroup_iff]
    exact h3 E hΔ (vO x) (gO x) (fun σ => (cO x σ).1) (hdgO x) (hactgO x) (hRO x) (hPO x) (hptO x)
  let Φ : O → Sel5 := fun x => ⟨cohomClassOf r (sel5Rep_act_lc E) (cO x) (hcO_lc x) (hcO_coc x), hmemO x⟩
  have hΦ_inj : Function.Injective Φ := by
    intro x₁ x₂ heq
    have hcls : cohomClassOf r (sel5Rep_act_lc E) (cO x₂) (hcO_lc x₂) (hcO_coc x₂) -
        cohomClassOf r (sel5Rep_act_lc E) (cO x₁) (hcO_lc x₁) (hcO_coc x₁) = 0 := by
      have := congrArg Subtype.val heq
      dsimp only [Φ] at this
      rw [this, sub_self]
    rw [← cohomClassOf_sub, cohomClassOf_eq_zero_iff] at hcls
    obtain ⟨P, hP⟩ := hcls
    have hP5 : (5 : ℕ) • P.1 = 0 := by exact_mod_cast P.2
    have hrel : rel (vO x₁) (vO x₂) :=
      orbit_eq_of_cocycle_cohomologous (v0 E.A E.B) (fun σ P => Point.map (W' := W) σ.toAlgHom P)
        (ptOf E) h2_mul h2_ker h2_surj
        (ptOf_inv_pair E h2_mul)
        (fun g P σ hp => ptOf_map_galois E g P σ hp)
        (vO x₁) (vO x₂) (gO x₁) (gO x₂)
        (hdgO x₁) (hdgO x₂) (hactgO x₁) (hactgO x₂)
        (fun σ => (cO x₁ σ).1) (fun σ => (cO x₂ σ).1) (hptO x₁) (hptO x₂) P.1 hP5
        (fun σ => congrArg Subtype.val (hP σ))
    apply Subtype.ext
    rw [← hvO_mk x₁, ← hvO_mk x₂]
    exact Quot.sound hrel
  have hO_fin : O.Finite := Set.finite_coe_iff.mp (Finite.of_injective Φ hΦ_inj)
  have hΦ_surj : ∀ ξ : Sel5, ξ ≠ 0 → ∃ x : O, Φ x = ξ := by
    intro ξ hξne
    obtain ⟨c, hc_lc, hc_coc, hcx⟩ := cohomClassOf_surjective r (sel5Rep_act_lc E) ξ.1
    have hcmem : cohomClassOf r (sel5Rep_act_lc E) c hc_lc hc_coc ∈ Sel5 := by rw [hcx]; exact ξ.2
    obtain ⟨hinf, hfin⟩ := (mem_sel5Subgroup_iff E c hc_lc hc_coc).mp hcmem
    let c0 : GQ → (W.baseChange Qbar).Point := fun σ => (c σ).1
    have hc0_lc : IsLocallyConstant c0 := hc_lc.comp (fun u => (u.1 : (W.baseChange Qbar).Point))
    have hc0_5 : ∀ σ, (5 : ℕ) • c0 σ = 0 := fun σ => by exact_mod_cast (c σ).2
    have hc0_coc : ∀ σ τ, c0 (σ * τ) = c0 σ + Point.map (W' := W) σ.toAlgHom (c0 τ) :=
      fun σ τ => congrArg (fun u : r => (u.1 : (W.baseChange Qbar).Point)) (hc_coc σ τ)
    obtain ⟨v, g, Q, hdg0, hactg0, hR0, hP0, hQ5, hptg0⟩ :=
      h4 E hΔ c0 hc0_lc hc0_5 hc0_coc hinf hfin
    have hdg : d1 g := hdg0
    have hactg : act g (mv Qbar (v0 E.A E.B)) = mv Qbar v := hactg0
    have hR : sol ℝ v := hR0
    have hP : ∀ p [Fact p.Prime], sol (Padic p) v := hP0
    have hptg : ∀ σ : GQ, ptOf E (g.1⁻¹ * mG σ g.1, g.2⁻¹ * mG σ g.2)
        (c0 σ + Point.map (W' := W) σ.toAlgHom Q - Q) := hptg0
    have hv_skew : ∀ i : Fin 5, (v i)ᵀ = -v i := by
      intro i; ext a b
      apply (Rat.castHom Qbar).injective
      have hsk := act_preserves_skew g (mv Qbar (v0 E.A E.B)) (fun j => by
        ext p q; simpa [mv] using congrArg (Rat.castHom Qbar) (congrFun (congrFun (v0_skew E.A E.B j) p) q)) i
      rw [hactg] at hsk
      simpa [mv] using congrFun (congrFun hsk a) b
    have hC : ∃ gC : G5 ℂ, d1 gC ∧ act gC (mv ℂ (v0 E.A E.B)) = mv ℂ v :=
      (orbit_C_iff_Qbar (v0 E.A E.B) v).mpr ⟨g, hdg, hactg⟩
    obtain ⟨cg, hcg_lc, hcg_coc, hptcg⟩ := build_cocycle_of_orbit E h2_tors h2_mul v g hdg hactg
    have hcg_eq : cohomClassOf r (sel5Rep_act_lc E) cg hcg_lc hcg_coc = ξ.1 := by
      rw [← hcx, ← sub_eq_zero, ← cohomClassOf_sub, cohomClassOf_eq_zero_iff]
      refine ⟨⟨Q, by exact_mod_cast hQ5⟩, fun σ => ?_⟩
      apply Subtype.ext
      obtain ⟨_, _, huniq⟩ := ptOf_exists_unique E _ (stab_of_orbit_cocycle σ g _ _ hactg)
      let cg0 : (W.baseChange Qbar).Point := (cg σ).1
      have heq : cg0 = c0 σ + Point.map (W' := W) σ.toAlgHom Q - Q :=
        (huniq _ (hptcg σ)).trans (huniq _ (hptg σ)).symm
      change cg0 - c0 σ = Point.map (W' := W) σ.toAlgHom Q - Q
      exact add_comm_group_cancel_sub cg0 (c0 σ) (Point.map (W' := W) σ.toAlgHom Q) Q heq
    have hnt : ¬ rel (v0 E.A E.B) v := by
      intro hrel0
      have h0eq := class_eq_of_rel E h2_tors h2_mul (v0 E.A E.B) v (1, 1) g d1_one hdg (act_one _) hactg
        (fun _ => 0) cg (IsLocallyConstant.const 0) hcg_lc
        (fun _ _ => by simp) hcg_coc
        (fun σ => by change ptOf E _ 0; simpa [mG] using ptOf_one E) hptcg hrel0
      have h0zero : cohomClassOf r (sel5Rep_act_lc E) (fun _ => 0) (IsLocallyConstant.const 0)
          (fun _ _ => by simp) = 0 :=
        (cohomClassOf_eq_zero_iff r (sel5Rep_act_lc E) _ _ _).mpr ⟨0, fun _ => by simp⟩
      apply hξne
      apply Subtype.ext
      rw [← hcg_eq, ← h0eq, h0zero]
      rfl
    let x : O := ⟨Quot.mk rel v, v, rfl, hv_skew, hC, hnt, hR, hP⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change cohomClassOf r (sel5Rep_act_lc E) (cO x) (hcO_lc x) (hcO_coc x) = ξ.1
    have hrel_equiv : Equivalence rel :=
      ⟨fun u => ⟨(1, 1), d1_one, act_one u⟩,
       fun ⟨q, hdq, hactq⟩ => ⟨(q.1⁻¹, q.2⁻¹), d1_inv hdq, by rw [← hactq, ← act_mul]; simp [act_one]⟩,
       fun ⟨q₁, hdq₁, hactq₁⟩ ⟨q₂, hdq₂, hactq₂⟩ =>
         ⟨(q₂.1 * q₁.1, q₂.2 * q₁.2), d1_mul hdq₂ hdq₁, by rw [act_mul, hactq₁, hactq₂]⟩⟩
    have hrel_vx : rel (vO x) v :=
      (Equivalence.eqvGen_iff hrel_equiv).mp (Quot.eq.mp (hvO_mk x))
    have hcls_x := class_eq_of_rel E h2_tors h2_mul (vO x) v (gO x) g (hdgO x) hdg (hactgO x) hactg
      (cO x) cg (hcO_lc x) hcg_lc (hcO_coc x) hcg_coc (hptO x) hptcg hrel_vx
    rw [hcls_x, hcg_eq]
  refine ⟨hO_fin, ?_⟩
  have hsub_le : Nat.card {ξ : Sel5 // ξ ≠ 0} ≤ O.ncard := by
    have hsurj_sub : Function.Surjective (fun x : O =>
        if hx : Φ x ≠ 0 then (⟨Φ x, hx⟩ : {ξ : Sel5 // ξ ≠ 0}) else
          ⟨Φ x, by
            exfalso
            apply hntO x
            have h0eq : Φ x = 0 := not_not.mp hx
            have hcls0 : cohomClassOf r (sel5Rep_act_lc E) (cO x) (hcO_lc x) (hcO_coc x) = 0 :=
              congrArg Subtype.val h0eq
            obtain ⟨P, hP⟩ := (cohomClassOf_eq_zero_iff r (sel5Rep_act_lc E) _ _ _).mp hcls0
            have hP5 : (5 : ℕ) • P.1 = 0 := by exact_mod_cast P.2
            exact orbit_eq_of_cocycle_cohomologous (v0 E.A E.B)
              (fun σ P => Point.map (W' := W) σ.toAlgHom P)
              (ptOf E) h2_mul h2_ker h2_surj
              (ptOf_inv_pair E h2_mul)
              (fun g P σ hp => ptOf_map_galois E g P σ hp)
              (v0 E.A E.B) (vO x)
              (1, 1) (gO x) d1_one (hdgO x) (act_one _) (hactgO x)
              (fun _ => 0) (fun σ => (cO x σ).1)
              (fun σ => by simpa [mG] using ptOf_one E) (hptO x) P.1 hP5
              (fun σ => by
                let p0 : (W.baseChange Qbar).Point := P.1
                let y0 : (W.baseChange Qbar).Point := (cO x σ).1
                have h : y0 = Point.map (W' := W) σ.toAlgHom p0 - p0 :=
                  congrArg (fun u : r => (u.1 : (W.baseChange Qbar).Point)) (hP σ)
                exact (sub_zero y0).trans h)⟩) := by
      rintro ⟨ξ, hξne⟩
      obtain ⟨x, hx⟩ := hΦ_surj ξ hξne
      refine ⟨x, ?_⟩
      simp [hx, hξne]
    have _ : Finite O := Set.finite_coe_iff.mpr hO_fin
    have hle := Nat.card_le_card_of_surjective _ hsurj_sub
    rwa [Nat.card_coe_set_eq] at hle
  have hcard_ne0 : Nat.card Sel5 - 1 = Nat.card {ξ : Sel5 // ξ ≠ 0} := by
    have _ : Fintype Sel5 := Fintype.ofFinite Sel5
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have : Fintype.card {ξ : Sel5 // ξ ≠ 0} = (Finset.univ.erase (0 : Sel5)).card := by
      rw [Fintype.card_subtype]
      congr 1; ext ξ; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hfinal : Nat.card Sel5 - 1 ≤ O.ncard := by
    rw [hcard_ne0]
    exact hsub_le
  exact hfinal

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2_H3_R1_H2_R1_H2_R1
