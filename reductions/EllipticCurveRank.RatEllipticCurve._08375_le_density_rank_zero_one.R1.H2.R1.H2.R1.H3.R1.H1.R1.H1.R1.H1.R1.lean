import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

/-!
Reduction R1 of
`EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1`.

Decomposes Bhargava-Shankar Theorem 1 (finiteness and average size <= 6 of the canonical 5-Selmer
group `Sel_5(E)` over `heightLE H`) via the Bhargava-Shankar representation
`V_5 = 5 \otimes \Lambda^2(5)` of `G5Tilde = {(g1, g2) in GL_5 x GL_5 : det(g1) * det(g2)^2 = 1}`
into four independent pillars:
1. `H1`: PPVW Formula (5.1.1) asymptotic count of reduced elliptic curves of naive height <= H.
2. `H2`: Bhargava-Shankar / Fisher 5-Selmer orbit parametrization: `orbs(E.A, E.B)` is finite and
   `Sel_5(E)` injects into `Option (orbs(E.A, E.B))` (sending `0` to `none` and nontrivial Selmer
   elements to nontrivial everywhere locally soluble `G5Tilde(Q)`-orbits in the geometric orbit
   of the Kostant 5-covering `v0(E.A, E.B)`).
3. `H3`: Bhargava-Shankar geometry-of-numbers finite-prime-sieve orbit count on positive-discriminant
   congruence boxes (`4*A^3 + 27*B^2 < 0`, real volume fraction `1/5`).
4. `H4`: Bhargava-Shankar geometry-of-numbers finite-prime-sieve orbit count on negative-discriminant
   congruence boxes (`0 < 4*A^3 + 27*B^2`, real volume fraction `4/5`).

Unconditionally proved inside this reduction:
- Exact finite-field cardinality formula for `SL_5(ZMod p) x SL_5(ZMod p)` via `Matrix.card_GL_field`
  and the determinant homomorphism, yielding
  `|SL_5(ZMod p) x SL_5(ZMod p)| / p^48 = ((1-p^-2)(1-p^-3)(1-p^-4)(1-p^-5))^2`.
- Exact Tamagawa Euler product convergence for `SL_5 x SL_5`:
  `(zeta(2)*zeta(3)*zeta(4)*zeta(5))^2 * prod_{p < N} (|SL_5(ZMod p) x SL_5(ZMod p)| / p^48) -> 1`.
- Exact Euler product convergence `prod_{p < Y} (1 - p^-10) -> (riemannZeta 10).re ^ -1` and
  CRT valid-residue density `|R(S)| / (QA S * QB S) = prod_{p in S} (1 - p^-10)`.
- Exact group-action axioms for `G5Tilde(Q)` on `V_5(Q)` (identity, associativity, equivalence
  relation, skew-symmetry and rank <= 2 local solubility preservation) and verification of the
  Kostant trivial 5-covering `v0(A, B)` (Pfaffians recovering `y^2 = x^3 + A*x + B` and
  solubility at `O_E = [0 : 0 : 0 : 0 : 1]` over every characteristic-0 field).
- Discriminant-sign stratification, CRT fiberwise decomposition, finiteness of `Sel_5(E)` from `H2`,
  and `main` assembling `H1`-`H4` to prove Bhargava-Shankar Theorem 1.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine
open Filter Finset Matrix
open scoped BigOperators Topology Classical

/- Part 1: Finite-field cardinality of `SL_5(ZMod p)` and Euler products -/

private lemma card_SL5_zmod (p : ℕ) (hp : p.Prime) :
    Nat.card (Matrix.SpecialLinearGroup (Fin 5) (ZMod p)) * (p - 1) =
      ∏ i : Fin 5, (p ^ 5 - p ^ (i : ℕ)) := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : GL (Fin 5) (ZMod p) →* (ZMod p)ˣ := Matrix.GeneralLinearGroup.det
  have hsurj : Function.Surjective φ := Matrix.GeneralLinearGroup.det_surjective
  have hker : Nonempty (Matrix.SpecialLinearGroup (Fin 5) (ZMod p) ≃ φ.ker) := by
    refine ⟨{
      toFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, Matrix.SpecialLinearGroup.coeToGL_det A⟩
      invFun := fun g => ⟨(g.1 : Matrix (Fin 5) (Fin 5) (ZMod p)), by
        rw [← Matrix.GeneralLinearGroup.val_det_apply, show Matrix.GeneralLinearGroup.det g.1 = 1 from g.2]
        rfl⟩
      left_inv := fun A => by ext i j; rfl
      right_inv := fun g => by
        apply Subtype.ext
        apply Units.ext
        rfl
    }⟩
  have hcard_ker : Nat.card (Matrix.SpecialLinearGroup (Fin 5) (ZMod p)) = Nat.card φ.ker :=
    Nat.card_congr hker.some
  have hlag := Subgroup.card_mul_index φ.ker
  have hidx : φ.ker.index = Nat.card (ZMod p)ˣ := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  have hunits : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
  have hgl : Nat.card (GL (Fin 5) (ZMod p)) = ∏ i : Fin 5, (p ^ 5 - p ^ (i : ℕ)) := by
    simpa [ZMod.card] using Matrix.card_GL_field (𝔽 := ZMod p) 5
  rw [hcard_ker, ← hunits, ← hidx, hlag, hgl]

private lemma card_SL5_sq_div (p : ℕ) (hp : p.Prime) :
    (Nat.card (Matrix.SpecialLinearGroup (Fin 5) (ZMod p) ×
      Matrix.SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (48 : ℕ) =
    ((1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
     (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹)) ^ 2 := by
  have hp2 : (2 : ℕ) ≤ p := hp.two_le
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpm1R : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hnat := card_SL5_zmod p hp
  rw [Fin.prod_univ_five] at hnat
  change Nat.card (Matrix.SpecialLinearGroup (Fin 5) (ZMod p)) * (p - 1) =
    (p ^ 5 - p ^ 0) * (p ^ 5 - p ^ 1) * (p ^ 5 - p ^ 2) * (p ^ 5 - p ^ 3) * (p ^ 5 - p ^ 4) at hnat
  simp only [pow_zero, pow_one] at hnat
  have hcast : ((Nat.card (Matrix.SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ)) * ((p : ℝ) - 1) =
      ((p : ℝ) ^ 5 - 1) * ((p : ℝ) ^ 5 - (p : ℝ)) * ((p : ℝ) ^ 5 - (p : ℝ) ^ 2) *
      ((p : ℝ) ^ 5 - (p : ℝ) ^ 3) * ((p : ℝ) ^ 5 - (p : ℝ) ^ 4) := by
    have h1 : 1 ≤ p := by omega
    have hle0 : 1 ≤ p ^ 5 := one_le_pow₀ hp.pos
    have hle1 : p ≤ p ^ 5 := Nat.le_self_pow (by decide) p
    have hle2 : p ^ 2 ≤ p ^ 5 := Nat.pow_le_pow_right hp.pos (by decide)
    have hle3 : p ^ 3 ≤ p ^ 5 := Nat.pow_le_pow_right hp.pos (by decide)
    have hle4 : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hp.pos (by decide)
    have hr := congrArg (fun n : ℕ => (n : ℝ)) hnat
    simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub hle0, Nat.cast_sub hle1,
      Nat.cast_sub hle2, Nat.cast_sub hle3, Nat.cast_sub hle4, Nat.cast_pow, Nat.cast_one] at hr
    exact hr
  have hsl : (Nat.card (Matrix.SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (24 : ℕ) =
      (1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
      (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹) := by
    have hmul : (Nat.card (Matrix.SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) * ((p : ℝ) - 1) =
        ((p : ℝ) ^ (24 : ℕ) *
          ((1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
           (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹))) * ((p : ℝ) - 1) := by
      rw [hcast]
      field_simp [hpR.ne']
    have heq : (Nat.card (Matrix.SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) =
        (p : ℝ) ^ (24 : ℕ) *
          ((1 - ((p : ℝ) ^ (2 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹) *
           (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹) * (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹)) :=
      mul_right_cancel₀ hpm1R.ne' hmul
    rw [heq, mul_div_cancel_left₀ _ (pow_ne_zero 24 hpR.ne')]
  rw [Nat.card_prod, Nat.cast_mul, show (p : ℝ) ^ (48 : ℕ) = (p : ℝ) ^ (24 : ℕ) * (p : ℝ) ^ (24 : ℕ) by ring,
    mul_div_mul_comm, hsl]
  ring

private lemma euler_factor_pos {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    0 < 1 - ((p : ℝ) ^ k)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpow : (2 : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ k := by
    calc (2 : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ (2 : ℕ) := by gcongr
      _ ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hlt : ((p : ℝ) ^ k)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    linarith [show (1 : ℝ) < (2 : ℝ) ^ (2 : ℕ) by norm_num]
  linarith

private lemma euler_prod_inv_ge_one (M k : ℕ) (hk : 2 ≤ k) :
    1 ≤ (∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹))⁻¹ := by
  have hpos : 0 < ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹) :=
    Finset.prod_pos fun p hp => euler_factor_pos (Nat.prime_of_mem_primesBelow hp) hk
  have hle : ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹) ≤ 1 := by
    refine Finset.prod_le_one
      (fun p hp => (euler_factor_pos (Nat.prime_of_mem_primesBelow hp) hk).le)
      (fun p _ => ?_)
    have hnn : 0 ≤ ((p : ℝ) ^ k)⁻¹ := by positivity
    linarith
  exact one_le_inv_iff₀.mpr ⟨hpos, hle⟩

private lemma tendsto_prod_primesBelow_inv_to_zeta (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun M : ℕ => (∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹))⁻¹)
      atTop (𝓝 (riemannZeta (k : ℂ)).re) := by
  have hs : 1 < ((k : ℂ)).re := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simpa using (show (1 : ℝ) < (k : ℝ) by linarith)
  have hc := riemannZeta_eulerProduct hs
  have hre : Tendsto (fun M : ℕ => (∏ p ∈ Nat.primesBelow M, (1 - (p : ℂ) ^ (-(k : ℂ)))⁻¹).re)
      atTop (𝓝 (riemannZeta (k : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp hc
  refine hre.congr fun M => ?_
  have hterm : ∀ p ∈ Nat.primesBelow M,
      (1 - (p : ℂ) ^ (-(k : ℂ)))⁻¹ = (((1 - ((p : ℝ) ^ k)⁻¹)⁻¹ : ℝ) : ℂ) := by
    intro p _
    have hcpow : (p : ℂ) ^ (-(k : ℂ)) = ((((p : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, Complex.cpow_natCast]
      push_cast
      rfl
    rw [hcpow]
    push_cast
    rfl
  rw [Finset.prod_congr rfl hterm, ← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_inv_distrib]

private lemma riemannZeta_nat_re_ge_one (k : ℕ) (hk : 2 ≤ k) :
    1 ≤ (riemannZeta (k : ℂ)).re :=
  ge_of_tendsto (tendsto_prod_primesBelow_inv_to_zeta k hk)
    (Eventually.of_forall fun M => euler_prod_inv_ge_one M k hk)

private lemma tendsto_prod_primesBelow_to_inv_zeta (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹))
      atTop (𝓝 ((riemannZeta (k : ℂ)).re)⁻¹) := by
  have hz_ne : (riemannZeta (k : ℂ)).re ≠ 0 := by
    linarith [riemannZeta_nat_re_ge_one k hk]
  have hinv := (tendsto_prod_primesBelow_inv_to_zeta k hk).inv₀ hz_ne
  exact hinv.congr fun M => inv_inv _

private lemma tendsto_sl5_tamagawa_eulerProduct :
    Tendsto (fun N : ℕ =>
      ((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
      ∏ p ∈ Nat.primesBelow N,
        ((Nat.card (Matrix.SpecialLinearGroup (Fin 5) (ZMod p) ×
          Matrix.SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (48 : ℕ)))
      atTop (𝓝 1) := by
  have h2 := tendsto_prod_primesBelow_to_inv_zeta 2 (by decide)
  have h3 := tendsto_prod_primesBelow_to_inv_zeta 3 (by decide)
  have h4 := tendsto_prod_primesBelow_to_inv_zeta 4 (by decide)
  have h5 := tendsto_prod_primesBelow_to_inv_zeta 5 (by decide)
  have hprod4 := ((h2.mul h3).mul h4).mul h5
  have hsq : Tendsto (fun N : ℕ =>
      ((∏ p ∈ Nat.primesBelow N, (1 - ((p : ℝ) ^ (2 : ℕ))⁻¹)) *
       (∏ p ∈ Nat.primesBelow N, (1 - ((p : ℝ) ^ (3 : ℕ))⁻¹)) *
       (∏ p ∈ Nat.primesBelow N, (1 - ((p : ℝ) ^ (4 : ℕ))⁻¹)) *
       (∏ p ∈ Nat.primesBelow N, (1 - ((p : ℝ) ^ (5 : ℕ))⁻¹))) ^ 2)
      atTop
      (𝓝 ((((riemannZeta 2).re)⁻¹ * ((riemannZeta 3).re)⁻¹ *
           ((riemannZeta 4).re)⁻¹ * ((riemannZeta 5).re)⁻¹) ^ 2)) :=
    hprod4.pow 2
  have hmul := (tendsto_const_nhds
    (x := ((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2)).mul hsq
  have hlim :
      ((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
      ((((riemannZeta 2).re)⁻¹ * ((riemannZeta 3).re)⁻¹ *
        ((riemannZeta 4).re)⁻¹ * ((riemannZeta 5).re)⁻¹) ^ 2) = 1 := by
    have hz2 : (riemannZeta (2 : ℂ)).re ≠ 0 := by
      have h : 1 ≤ (riemannZeta 2).re := by simpa using riemannZeta_nat_re_ge_one 2 (by decide)
      linarith
    have hz3 : (riemannZeta (3 : ℂ)).re ≠ 0 := by
      have h : 1 ≤ (riemannZeta 3).re := by simpa using riemannZeta_nat_re_ge_one 3 (by decide)
      linarith
    have hz4 : (riemannZeta (4 : ℂ)).re ≠ 0 := by
      have h : 1 ≤ (riemannZeta 4).re := by simpa using riemannZeta_nat_re_ge_one 4 (by decide)
      linarith
    have hz5 : (riemannZeta (5 : ℂ)).re ≠ 0 := by
      have h : 1 ≤ (riemannZeta 5).re := by simpa using riemannZeta_nat_re_ge_one 5 (by decide)
      linarith
    field_simp [hz2, hz3, hz4, hz5]
  rw [hlim] at hmul
  refine hmul.congr fun N => ?_
  congr 1
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact (card_SL5_sq_div p (Nat.prime_of_mem_primesBelow hp)).symm

/- Part 2: `G5Tilde` action on `V_5 = 5 \otimes \Lambda^2(5)` and Kostant 5-covering `v0(A, B)` -/

private def actV5 (R : Type) [CommRing R]
    (g : GL (Fin 5) R × GL (Fin 5) R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) : Fin 5 → Matrix (Fin 5) (Fin 5) R :=
  fun i => ∑ j : Fin 5, (g.1 : Matrix (Fin 5) (Fin 5) R) i j •
    ((g.2 : Matrix (Fin 5) (Fin 5) R) * v j * (g.2 : Matrix (Fin 5) (Fin 5) R)ᵀ)

private lemma actV5_one (R : Type) [CommRing R] (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) :
    actV5 R (1, 1) v = v := by
  funext i
  simp [actV5, Matrix.one_apply]

private lemma actV5_mul (R : Type) [CommRing R]
    (g h : GL (Fin 5) R × GL (Fin 5) R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) :
    actV5 R (g.1 * h.1, g.2 * h.2) v = actV5 R g (actV5 R h v) := by
  funext i
  dsimp only [actV5]
  simp only [Units.val_mul, Matrix.mul_apply, Matrix.transpose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.sum_smul, Matrix.mul_assoc]
  rw [Finset.sum_comm]

private lemma actV5_preserves_skew (R : Type) [CommRing R]
    (g : GL (Fin 5) R × GL (Fin 5) R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) (hv : ∀ i : Fin 5, (v i)ᵀ = -(v i)) :
    ∀ i : Fin 5, (actV5 R g v i)ᵀ = -(actV5 R g v i) := by
  intro i
  dsimp only [actV5]
  rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hv j]
  simp [Matrix.mul_assoc]

private lemma g5_orbRel_equiv :
    Equivalence (fun v₁ v₂ : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ =>
      ∃ g : GL (Fin 5) ℚ × GL (Fin 5) ℚ,
        GeneralLinearGroup.det g.1 * GeneralLinearGroup.det g.2 ^ 2 = 1 ∧
        actV5 ℚ g v₁ = v₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact ⟨(1, 1), by simp, actV5_one ℚ v⟩
  · rintro v₁ v₂ ⟨g, hdet, rfl⟩
    refine ⟨(g.1⁻¹, g.2⁻¹), ?_, ?_⟩
    · simp only [map_inv, inv_pow]
      have h1 : (GeneralLinearGroup.det g.1)⁻¹ * (GeneralLinearGroup.det g.2 ^ 2)⁻¹ =
          (GeneralLinearGroup.det g.1 * GeneralLinearGroup.det g.2 ^ 2)⁻¹ := by
        rw [_root_.mul_inv_rev, mul_comm]
      rw [h1, hdet, inv_one]
    · rw [← actV5_mul]
      simp [actV5_one]
  · rintro v₁ v₂ v₃ ⟨g, hdetg, rfl⟩ ⟨h, hdeth, rfl⟩
    refine ⟨(h.1 * g.1, h.2 * g.2), ?_, ?_⟩
    · simp only [map_mul, mul_pow]
      rw [mul_mul_mul_comm, hdeth, hdetg, one_mul]
    · exact actV5_mul ℚ h g v₁

private lemma actV5_preserves_sol (K : Type*) [Field K] [CharZero K]
    (g : GL (Fin 5) ℚ × GL (Fin 5) ℚ)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ)
    (hsol : ∃ x : Fin 5 → K, x ≠ 0 ∧
      (∑ i : Fin 5, x i • (v i).map (Rat.castHom K)).rank ≤ 2) :
    ∃ y : Fin 5 → K, y ≠ 0 ∧
      (∑ i : Fin 5, y i • (actV5 ℚ g v i).map (Rat.castHom K)).rank ≤ 2 := by
  rcases hsol with ⟨x, hxne, hrank⟩
  let f := Rat.castHom K
  let G1 : Matrix (Fin 5) (Fin 5) K := (g.1 : Matrix (Fin 5) (Fin 5) ℚ).map f
  let G1inv : Matrix (Fin 5) (Fin 5) K := ((g.1⁻¹ : GL (Fin 5) ℚ) : Matrix (Fin 5) (Fin 5) ℚ).map f
  let G2 : Matrix (Fin 5) (Fin 5) K := (g.2 : Matrix (Fin 5) (Fin 5) ℚ).map f
  have hG1_mul : G1inv * G1 = 1 := by
    have h1 : ((g.1⁻¹ : GL (Fin 5) ℚ) : Matrix (Fin 5) (Fin 5) ℚ) *
        (g.1 : Matrix (Fin 5) (Fin 5) ℚ) = 1 := by
      simp
    rw [← Matrix.map_mul, h1, Matrix.map_one f (map_zero f) (map_one f)]
  let y : Fin 5 → K := fun i => ∑ k : Fin 5, x k * G1inv k i
  have hre : ∀ j : Fin 5, ∑ i : Fin 5, y i * G1 i j = x j := fun j => by
    calc ∑ i : Fin 5, y i * G1 i j
        = ∑ i : Fin 5, ∑ k : Fin 5, x k * (G1inv k i * G1 i j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [y]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin 5, x k * ∑ i : Fin 5, G1inv k i * G1 i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ = ∑ k : Fin 5, x k * (G1inv * G1) k j := by
          refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_apply]
      _ = x j := by
          rw [hG1_mul]
          simp [Matrix.one_apply]
  have hyne : y ≠ 0 := by
    intro hy0
    apply hxne
    funext j
    have hsum : ∑ i : Fin 5, y i * G1 i j = 0 := by simp [hy0]
    rw [hre j] at hsum
    exact hsum
  have hsum_eq :
      (∑ i : Fin 5, y i • (actV5 ℚ g v i).map f) =
        G2 * (∑ j : Fin 5, x j • (v j).map f) * G2ᵀ := by
    have hact_map : ∀ i : Fin 5,
        (actV5 ℚ g v i).map f = ∑ j : Fin 5, G1 i j • (G2 * (v j).map f * G2ᵀ) := by
      intro i
      dsimp only [actV5]
      ext a b
      simp [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, G1, G2, f]
    calc ∑ i : Fin 5, y i • (actV5 ℚ g v i).map f
        = ∑ i : Fin 5, y i • ∑ j : Fin 5, G1 i j • (G2 * (v j).map f * G2ᵀ) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hact_map i]
      _ = ∑ j : Fin 5, (∑ i : Fin 5, y i * G1 i j) • (G2 * (v j).map f * G2ᵀ) := by
          simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
      _ = ∑ j : Fin 5, x j • (G2 * (v j).map f * G2ᵀ) := by
          refine Finset.sum_congr rfl fun j _ => by rw [hre j]
      _ = G2 * (∑ j : Fin 5, x j • (v j).map f) * G2ᵀ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine ⟨y, hyne, ?_⟩
  rw [hsum_eq]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hrank

private def elemSkew (p q : Fin 5) (c : ℚ) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun a b => if a = p ∧ b = q then c else if a = q ∧ b = p then -c else 0

private def vStd (A B : ℤ) : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ :=
  ![elemSkew 0 2 1 + elemSkew 2 4 (-A) + elemSkew 3 4 B,
    elemSkew 0 3 1 + elemSkew 1 2 1,
    elemSkew 0 4 1 + elemSkew 2 3 (-1),
    elemSkew 1 3 1 + elemSkew 2 4 (-1),
    elemSkew 1 4 1]

private lemma elemSkew_skew {p q : Fin 5} (hpq : p ≠ q) (c : ℚ) :
    (elemSkew p q c)ᵀ = -(elemSkew p q c) := by
  ext a b
  dsimp only [elemSkew, Matrix.transpose_apply, Matrix.neg_apply]
  split_ifs <;> simp_all

private lemma vStd_skew (A B : ℤ) (i : Fin 5) : (vStd A B i)ᵀ = -(vStd A B i) := by
  fin_cases i
  · change (elemSkew 0 2 1 + elemSkew 2 4 (-A) + elemSkew 3 4 B)ᵀ =
      -(elemSkew 0 2 1 + elemSkew 2 4 (-A) + elemSkew 3 4 B)
    rw [Matrix.transpose_add, Matrix.transpose_add, elemSkew_skew (by decide),
      elemSkew_skew (by decide), elemSkew_skew (by decide), ← neg_add, ← neg_add]
  · change (elemSkew 0 3 1 + elemSkew 1 2 1)ᵀ = -(elemSkew 0 3 1 + elemSkew 1 2 1)
    rw [Matrix.transpose_add, elemSkew_skew (by decide), elemSkew_skew (by decide), ← neg_add]
  · change (elemSkew 0 4 1 + elemSkew 2 3 (-1))ᵀ = -(elemSkew 0 4 1 + elemSkew 2 3 (-1))
    rw [Matrix.transpose_add, elemSkew_skew (by decide), elemSkew_skew (by decide), ← neg_add]
  · change (elemSkew 1 3 1 + elemSkew 2 4 (-1))ᵀ = -(elemSkew 1 3 1 + elemSkew 2 4 (-1))
    rw [Matrix.transpose_add, elemSkew_skew (by decide), elemSkew_skew (by decide), ← neg_add]
  · change (elemSkew 1 4 1)ᵀ = -(elemSkew 1 4 1)
    exact elemSkew_skew (by decide) _

private lemma vStd_pfaffians_weierstrass (A B : ℤ) (x y : ℚ) :
    let pt : Fin 5 → ℚ := ![1, x, y, x ^ 2, x * y]
    let M : Matrix (Fin 5) (Fin 5) ℚ := ∑ i : Fin 5, pt i • vStd A B i
    (M 1 2 * M 3 4 - M 1 3 * M 2 4 + M 1 4 * M 2 3 = x * (x ^ 3 + (A : ℚ) * x + (B : ℚ) - y ^ 2)) ∧
    (M 0 2 * M 3 4 - M 0 3 * M 2 4 + M 0 4 * M 2 3 = x ^ 3 + (A : ℚ) * x + (B : ℚ) - y ^ 2) ∧
    (M 0 1 * M 3 4 - M 0 3 * M 1 4 + M 0 4 * M 1 3 = 0) ∧
    (M 0 1 * M 2 4 - M 0 2 * M 1 4 + M 0 4 * M 1 2 = 0) ∧
    (M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 = 0) := by
  dsimp only
  simp [vStd, elemSkew, Fin.sum_univ_five]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

private lemma vStd_sol_at_inf (K : Type*) [Field K] [CharZero K] (A B : ℤ) :
    ∃ x : Fin 5 → K, x ≠ 0 ∧
      (∑ i : Fin 5, x i • (vStd A B i).map (Rat.castHom K)).rank ≤ 2 := by
  let x : Fin 5 → K := ![0, 0, 0, 0, 1]
  have hxne : x ≠ 0 := by
    intro h
    have h4 : x 4 = 0 := congrFun h 4
    simp [x] at h4
  refine ⟨x, hxne, ?_⟩
  let M : Matrix (Fin 5) (Fin 5) K := ∑ i : Fin 5, x i • (vStd A B i).map (Rat.castHom K)
  let U : Matrix (Fin 5) (Fin 2) K :=
    fun i j => if j = 0 then (if i = 1 then 1 else 0) else (if i = 4 then -1 else 0)
  let V : Matrix (Fin 2) (Fin 5) K :=
    fun j k => if j = 0 then (if k = 4 then 1 else 0) else (if k = 1 then 1 else 0)
  have hM : M = U * V := by
    ext i k
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;>
      simp [M, U, V, x, vStd, elemSkew, Fin.sum_univ_five]
  rw [show (∑ i : Fin 5, x i • (vStd A B i).map (Rat.castHom K)) = M from rfl, hM]
  calc (U * V).rank
      ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_width U
    _ = 2 := by simp

/- Part 3: CRT valid-residue counting and discriminant-sign stratification on `heightLE H` -/

private def QA (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ 4

private def QB (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ 6

private lemma QA_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : 0 < QA S :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos 4

private lemma QB_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : 0 < QB S :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos 6

private lemma castHom_eq_zero_iff_dvd {k d : ℕ} [NeZero k] (hd : d ∣ k) (x : ZMod k) :
    ZMod.castHom hd (ZMod d) x = 0 ↔ d ∣ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

private lemma dvd_int_iff_dvd_zmod_val {k d : ℕ} [NeZero k] (hd : d ∣ k) (A : ℤ) :
    (d : ℤ) ∣ A ↔ d ∣ (A : ZMod k).val := by
  rw [← castHom_eq_zero_iff_dvd hd (A : ZMod k), map_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma chineseRemainder_fst_val_dvd {m n : ℕ} [NeZero (m * n)] (h : m.Coprime n)
    (x : ZMod (m * n)) :
    (ZMod.chineseRemainder h x).1 = 0 ↔ m ∣ x.val := by
  have h1 : (ZMod.chineseRemainder h x).1 = (x.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    rfl
  rw [h1, ZMod.natCast_eq_zero_iff]

private lemma chineseRemainder_snd_val_dvd {m n d : ℕ} [NeZero (m * n)] [NeZero n]
    (h : m.Coprime n) (hd : d ∣ n) (x : ZMod (m * n)) :
    d ∣ (ZMod.chineseRemainder h x).2.val ↔ d ∣ x.val := by
  have h2 : (ZMod.chineseRemainder h x).2 = (x.val : ZMod n) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    rfl
  rw [← castHom_eq_zero_iff_dvd hd (ZMod.chineseRemainder h x).2, h2, map_natCast,
    ZMod.natCast_eq_zero_iff]

private lemma card_filter_zmod_congr {a₁ a₂ b₁ b₂ : ℕ}
    [NeZero a₁] [NeZero a₂] [NeZero b₁] [NeZero b₂]
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)] :
    (Finset.univ.filter fun x : ZMod a₁ × ZMod b₁ => P x.1.val x.2.val).card =
    (Finset.univ.filter fun x : ZMod a₂ × ZMod b₂ => P x.1.val x.2.val).card := by
  subst ha hb
  refine congrArg Finset.card ?_
  ext x
  simp

private lemma card_crt_step {m₁ n₁ m₂ n₂ : ℕ}
    [NeZero m₁] [NeZero n₁] [NeZero m₂] [NeZero n₂]
    (hcop₁ : m₁.Coprime n₁) (hcop₂ : m₂.Coprime n₂)
    (S' : Finset ℕ) (hS'A : ∀ q ∈ S', q ^ 4 ∣ n₁) (hS'B : ∀ q ∈ S', q ^ 6 ∣ n₂) :
    (Finset.univ.filter fun x : ZMod (m₁ * n₁) × ZMod (m₂ * n₂) =>
      ¬ (m₁ ∣ x.1.val ∧ m₂ ∣ x.2.val) ∧
      ∀ q ∈ S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card =
    (m₁ * m₂ - 1) *
      (Finset.univ.filter fun y : ZMod n₁ × ZMod n₂ =>
        ∀ q ∈ S', ¬ (q ^ 4 ∣ y.1.val ∧ q ^ 6 ∣ y.2.val)).card := by
  classical
  let e₁ := ZMod.chineseRemainder hcop₁
  let e₂ := ZMod.chineseRemainder hcop₂
  let L : Finset (ZMod (m₁ * n₁) × ZMod (m₂ * n₂)) :=
    Finset.univ.filter fun x =>
      ¬ (m₁ ∣ x.1.val ∧ m₂ ∣ x.2.val) ∧
      ∀ q ∈ S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)
  let R₁ : Finset (ZMod m₁ × ZMod m₂) := Finset.univ.erase (0, 0)
  let R₂ : Finset (ZMod n₁ × ZMod n₂) :=
    Finset.univ.filter fun y => ∀ q ∈ S', ¬ (q ^ 4 ∣ y.1.val ∧ q ^ 6 ∣ y.2.val)
  have hbij : L.card = (R₁ ×ˢ R₂).card := by
    refine Finset.card_bij
      (fun x _ => (((e₁ x.1).1, (e₂ x.2).1), ((e₁ x.1).2, (e₂ x.2).2))) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨_, hnotm, hnotS'⟩
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro h0
        have h1 : (e₁ x.1).1 = 0 := congrArg Prod.fst h0
        have h2 : (e₂ x.2).1 = 0 := congrArg Prod.snd h0
        exact hnotm ⟨(chineseRemainder_fst_val_dvd hcop₁ x.1).mp h1,
          (chineseRemainder_fst_val_dvd hcop₂ x.2).mp h2⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun q hq hdiv => hnotS' q hq ?_⟩
        exact ⟨(chineseRemainder_snd_val_dvd hcop₁ (hS'A q hq) x.1).mp hdiv.1,
          (chineseRemainder_snd_val_dvd hcop₂ (hS'B q hq) x.2).mp hdiv.2⟩
    · intro x₁ _ x₂ _ hEq
      have hf : ((e₁ x₁.1).1, (e₂ x₁.2).1) = ((e₁ x₂.1).1, (e₂ x₂.2).1) := congrArg Prod.fst hEq
      have hs : ((e₁ x₁.1).2, (e₂ x₁.2).2) = ((e₁ x₂.1).2, (e₂ x₂.2).2) := congrArg Prod.snd hEq
      rcases Prod.mk.inj hf with ⟨hf1, hf2⟩
      rcases Prod.mk.inj hs with ⟨hs1, hs2⟩
      exact Prod.ext (e₁.injective (Prod.ext hf1 hs1)) (e₂.injective (Prod.ext hf2 hs2))
    · intro z hz
      rw [Finset.mem_product] at hz
      rcases hz with ⟨hz1, hz2⟩
      rw [Finset.mem_erase] at hz1
      rw [Finset.mem_filter] at hz2
      let x : ZMod (m₁ * n₁) × ZMod (m₂ * n₂) :=
        (e₁.symm (z.1.1, z.2.1), e₂.symm (z.1.2, z.2.2))
      have hx1 : e₁ x.1 = (z.1.1, z.2.1) := e₁.apply_symm_apply _
      have hx2 : e₂ x.2 = (z.1.2, z.2.2) := e₂.apply_symm_apply _
      refine ⟨x, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro hdiv
          have h1 : (e₁ x.1).1 = 0 := (chineseRemainder_fst_val_dvd hcop₁ x.1).mpr hdiv.1
          have h2 : (e₂ x.2).1 = 0 := (chineseRemainder_fst_val_dvd hcop₂ x.2).mpr hdiv.2
          rw [hx1] at h1
          rw [hx2] at h2
          exact hz1.1 (Prod.ext h1 h2)
        · intro q hq hdiv
          have h1 : q ^ 4 ∣ (e₁ x.1).2.val :=
            (chineseRemainder_snd_val_dvd hcop₁ (hS'A q hq) x.1).mpr hdiv.1
          have h2 : q ^ 6 ∣ (e₂ x.2).2.val :=
            (chineseRemainder_snd_val_dvd hcop₂ (hS'B q hq) x.2).mpr hdiv.2
          rw [hx1] at h1
          rw [hx2] at h2
          exact hz2.2 q hq ⟨h1, h2⟩
      · rw [hx1, hx2]
  have hR1 : R₁.card = m₁ * m₂ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ZMod.card, ZMod.card]
  simpa only [L, R₂, Finset.card_product, hR1] using hbij

private lemma card_validResidues_aux (S : Finset ℕ) :
    ∀ (_ : ∀ p ∈ S, p.Prime) [NeZero (QA S)] [NeZero (QB S)],
      (Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
        ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card =
      ∏ p ∈ S, (p ^ 10 - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _
    have hQA : QA ∅ = 1 := by simp [QA]
    have hQB : QB ∅ = 1 := by simp [QB]
    have hcongr := card_filter_zmod_congr hQA hQB (fun _ _ => True)
    have hfilt : (Finset.univ.filter fun x : ZMod (QA ∅) × ZMod (QB ∅) =>
        ∀ p ∈ (∅ : Finset ℕ), ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card =
      (Finset.univ.filter fun _ : ZMod (QA ∅) × ZMod (QB ∅) => True).card := by
      refine congrArg Finset.card ?_
      ext x
      simp
    rw [hfilt, hcongr]
    simp
  | @insert p S' hp ih =>
    intro hS _ _
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p S')
    have hS'_prime : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hQA_eq : QA (insert p S') = p ^ 4 * QA S' := Finset.prod_insert hp
    have hQB_eq : QB (insert p S') = p ^ 6 * QB S' := Finset.prod_insert hp
    have : NeZero (p ^ 4) := ⟨(pow_pos hp_prime.pos 4).ne'⟩
    have : NeZero (p ^ 6) := ⟨(pow_pos hp_prime.pos 6).ne'⟩
    have : NeZero (QA S') := ⟨(QA_pos S' hS'_prime).ne'⟩
    have : NeZero (QB S') := ⟨(QB_pos S' hS'_prime).ne'⟩
    have hcopA : (p ^ 4).Coprime (QA S') := by
      unfold QA
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact ((hp_prime.coprime_iff_not_dvd.mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp_prime (hS'_prime q hq)).mp hd)).pow_left 4).pow_right 4
    have hcopB : (p ^ 6).Coprime (QB S') := by
      unfold QB
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact ((hp_prime.coprime_iff_not_dvd.mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp_prime (hS'_prime q hq)).mp hd)).pow_left 6).pow_right 6
    have hS'A : ∀ q ∈ S', q ^ 4 ∣ QA S' := fun q hq => Finset.dvd_prod_of_mem _ hq
    have hS'B : ∀ q ∈ S', q ^ 6 ∣ QB S' := fun q hq => Finset.dvd_prod_of_mem _ hq
    have hcongr := card_filter_zmod_congr hQA_eq hQB_eq
      (fun a b => ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ a ∧ q ^ 6 ∣ b))
    have hfilt_eq :
        (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
          ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card =
        (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
          ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val) ∧
          ∀ q ∈ S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card := by
      refine congrArg Finset.card ?_
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        forall_eq_or_imp]
    have hstep := card_crt_step hcopA hcopB S' hS'A hS'B
    have hih := ih hS'_prime
    calc (Finset.univ.filter fun x : ZMod (QA (insert p S')) × ZMod (QB (insert p S')) =>
            ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card
        = (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
            ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card := by
          convert hcongr
      _ = (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
            ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val) ∧
            ∀ q ∈ S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card := hfilt_eq
      _ = (p ^ 4 * p ^ 6 - 1) *
            (Finset.univ.filter fun y : ZMod (QA S') × ZMod (QB S') =>
              ∀ q ∈ S', ¬ (q ^ 4 ∣ y.1.val ∧ q ^ 6 ∣ y.2.val)).card := by
          convert hstep
      _ = (p ^ 4 * p ^ 6 - 1) * ∏ q ∈ S', (q ^ 10 - 1) := by
          rw [hih]
      _ = ∏ q ∈ insert p S', (q ^ 10 - 1) := by
          rw [Finset.prod_insert hp, show p ^ 4 * p ^ 6 = p ^ 10 by ring]

private lemma validResidues_density (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    [NeZero (QA S)] [NeZero (QB S)] :
    (((Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
        ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card : ℝ) /
      ((QA S : ℝ) * (QB S : ℝ))) =
    ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := by
  rw [card_validResidues_aux S hS]
  have hden : ((QA S : ℝ) * (QB S : ℝ)) = ∏ p ∈ S, (p : ℝ) ^ (10 : ℕ) := by
    unfold QA QB
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by ring
  rw [hden]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_prime : p.Prime := hS p hp
  have hp_pos_base : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (10 : ℕ) := by positivity
  have h1le : 1 ≤ p ^ 10 := one_le_pow₀ hp_prime.one_lt.le
  rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one, sub_div, div_self hp_pos.ne', one_div]

private lemma card_validResidues_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    [NeZero (QA S)] [NeZero (QB S)] :
    0 < (Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
      ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card := by
  rw [card_validResidues_aux S hS]
  refine Finset.prod_pos fun p hp => ?_
  have hp2 : 2 ≤ p := (hS p hp).two_le
  have hpow : 2 ^ 10 ≤ p ^ 10 := Nat.pow_le_pow_left hp2 10
  omega

private lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  let Bfin : Finset (ℤ × ℤ) := Finset.Icc (-(H : ℤ)) (H : ℤ) ×ˢ Finset.Icc (-(H : ℤ)) (H : ℤ)
  have hB : (Bfin : Set (ℤ × ℤ)).Finite := Bfin.finite_toSet
  refine hB.preimage (f := fun E : RatEllipticCurve => (E.A, E.B)) ?_ |>.subset ?_
  · intro E₁ _ E₂ _ h
    cases E₁; cases E₂
    rcases Prod.mk.inj h with ⟨hA, hB'⟩
    simp only at hA hB'
    subst hA; subst hB'; rfl
  · intro E hE
    have hA3 : 4 * E.A.natAbs ^ 3 ≤ H := le_trans (le_max_left _ _) hE
    have hB2 : 27 * E.B.natAbs ^ 2 ≤ H := le_trans (le_max_right _ _) hE
    have hA_le : E.A.natAbs ≤ H := by
      have h1 : E.A.natAbs ≤ E.A.natAbs ^ 3 := by
        rcases eq_or_ne E.A.natAbs 0 with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide) _
      omega
    have hB_le : E.B.natAbs ≤ H := by
      have h1 : E.B.natAbs ≤ E.B.natAbs ^ 2 := by
        rcases eq_or_ne E.B.natAbs 0 with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide) _
      omega
    show (E.A, E.B) ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ) ×ˢ Finset.Icc (-(H : ℤ)) (H : ℤ))
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    constructor <;> omega

private lemma finsum_partition_disc_sign (H : ℕ) (g : RatEllipticCurve → ℝ) :
    (∑ᶠ E : heightLE H, g E.1) =
      (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, g E.1) +
      (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, g E.1) := by
  have hfin : (heightLE H).Finite := heightLE_finite H
  let T : Finset RatEllipticCurve := hfin.toFinset
  let T₁ : Finset RatEllipticCurve := T.filter fun E => 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0
  let T₂ : Finset RatEllipticCurve := T.filter fun E => 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2
  have hdisj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro E h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    omega
  have hunion : T₁ ∪ T₂ = T := by
    ext E
    simp only [Finset.mem_union, Finset.mem_filter, T₁, T₂]
    constructor
    · rintro (⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
    · intro hT
      rcases lt_or_gt_of_ne E.Δ_ne_zero with hlt | hgt
      · exact Or.inl ⟨hT, hlt⟩
      · exact Or.inr ⟨hT, hgt⟩
  have h1 : (∑ᶠ E : heightLE H, g E.1) = ∑ E ∈ T, g E := by
    rw [finsum_set_coe_eq_finsum_mem (f := g), finsum_mem_eq_finite_toFinset_sum g hfin]
  have h2 : (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, g E.1) = ∑ E ∈ T₁, g E := by
    have hfin1 : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}.Finite :=
      hfin.subset fun _ h => h.1
    rw [finsum_set_coe_eq_finsum_mem (f := g), finsum_mem_eq_finite_toFinset_sum g hfin1]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext E
    simp [T₁, T, Set.Finite.mem_toFinset]
  have h3 : (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, g E.1) = ∑ E ∈ T₂, g E := by
    have hfin2 : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}.Finite :=
      hfin.subset fun _ h => h.1
    rw [finsum_set_coe_eq_finsum_mem (f := g), finsum_mem_eq_finite_toFinset_sum g hfin2]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext E
    simp [T₂, T, Set.Finite.mem_toFinset]
  rw [h1, h2, h3, ← Finset.sum_union hdisj, hunion]

private lemma finsum_fiberwise_validResidues (H : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    [NeZero (QA S)] [NeZero (QB S)]
    (P : RatEllipticCurve → Prop) (g : RatEllipticCurve → ℝ) :
    (∑ᶠ E : {E ∈ heightLE H | P E}, g E.1) =
      ∑ x ∈ (Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
          ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)),
        ∑ᶠ E : {E ∈ heightLE H | P E ∧ (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2},
          g E.1 := by
  let R : Finset (ZMod (QA S) × ZMod (QB S)) :=
    Finset.univ.filter fun x => ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)
  have hfinP : {E ∈ heightLE H | P E}.Finite := (heightLE_finite H).subset fun _ h => h.1
  let TP : Finset RatEllipticCurve := hfinP.toFinset
  have hmemR : ∀ E ∈ TP, ((E.A : ZMod (QA S)), (E.B : ZMod (QB S))) ∈ R := by
    intro E _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun p hp hdiv => E.reduced p (hS p hp) ?_⟩
    have hdivA : p ^ 4 ∣ QA S := Finset.dvd_prod_of_mem _ hp
    have hdivB : p ^ 6 ∣ QB S := Finset.dvd_prod_of_mem _ hp
    have hA : ((p ^ 4 : ℕ) : ℤ) ∣ E.A := (dvd_int_iff_dvd_zmod_val hdivA E.A).mpr hdiv.1
    have hB : ((p ^ 6 : ℕ) : ℤ) ∣ E.B := (dvd_int_iff_dvd_zmod_val hdivB E.B).mpr hdiv.2
    exact ⟨by simpa using hA, by simpa using hB⟩
  have hL : (∑ᶠ E : {E ∈ heightLE H | P E}, g E.1) = ∑ E ∈ TP, g E := by
    rw [finsum_set_coe_eq_finsum_mem (f := g), finsum_mem_eq_finite_toFinset_sum g hfinP]
  rw [hL, ← Finset.sum_fiberwise_of_maps_to (g := fun E : RatEllipticCurve =>
      ((E.A : ZMod (QA S)), (E.B : ZMod (QB S)))) hmemR]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hfinx : {E ∈ heightLE H | P E ∧ (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2}.Finite :=
    (heightLE_finite H).subset fun _ h => h.1
  rw [finsum_set_coe_eq_finsum_mem (f := g), finsum_mem_eq_finite_toFinset_sum g hfinx]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext E
  simp only [TP, Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_ofPred_eq, Prod.ext_iff]
  tauto

private lemma average_bound_of_orbs
    (f g : RatEllipticCurve → ℕ)
    (hfg : ∀ E : RatEllipticCurve, f E ≤ 1 + g E)
    (hppvw : atTop.Tendsto (fun H : ℕ => ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ))
      (𝓝 ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re)))
    (hpos : ∀ (Q_A Q_B : ℕ), 0 < Q_A → 0 < Q_B → ∀ (a : ZMod Q_A) (b : ZMod Q_B) (N : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ H : ℕ in atTop,
        (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧ (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b},
          (g E.1 : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ) ≤
        ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)) / ((Q_A : ℝ) * (Q_B : ℝ)) *
          (((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
          ∏ p ∈ Nat.primesBelow N,
            ((Nat.card (Matrix.SpecialLinearGroup (Fin 5) (ZMod p) ×
              Matrix.SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (48 : ℕ))) + ε)
    (hneg : ∀ (Q_A Q_B : ℕ), 0 < Q_A → 0 < Q_B → ∀ (a : ZMod Q_A) (b : ZMod Q_B) (N : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ H : ℕ in atTop,
        (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2 ∧ (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b},
          (g E.1 : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ) ≤
        4 * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)) / ((Q_A : ℝ) * (Q_B : ℝ)) *
          (((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
          ∏ p ∈ Nat.primesBelow N,
            ((Nat.card (Matrix.SpecialLinearGroup (Fin 5) (ZMod p) ×
              Matrix.SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (48 : ℕ))) + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ T : Finset RatEllipticCurve, (T : Set RatEllipticCurve) = heightLE H →
        (∑ E ∈ T, (f E : ℝ)) ≤ (6 + ε) * (T.card : ℝ) := by
  classical
  intro ε hε
  set V : ℝ := (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)
  set z : ℝ := (riemannZeta 10).re
  set c₀ : ℝ := V / z
  have hV : 0 < V := by positivity
  have hz1 : 1 ≤ z := by simpa [z] using riemannZeta_nat_re_ge_one 10 (by decide)
  have hz : 0 < z := by linarith
  have hc₀ : 0 < c₀ := div_pos hV hz
  let δ : ℝ := ε / (7 + ε)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hδ_lt1 : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_one (by linarith)]
    linarith
  have hδ_key : 5 + δ ≤ (5 + ε) * (1 - δ) := by
    have h1 : (6 + ε) * δ ≤ ε := by
      dsimp only [δ]
      rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < 7 + ε)]
      nlinarith
    nlinarith
  have hYev : ∀ᶠ Y : ℕ in atTop,
      (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) < (1 + δ / 20) * z⁻¹ := by
    have ht : Tendsto (fun Y : ℕ => ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))
        atTop (𝓝 z⁻¹) := by
      simpa [z] using tendsto_prod_primesBelow_to_inv_zeta 10 (by decide)
    exact ht.eventually (Iio_mem_nhds (by nlinarith [inv_pos.mpr hz]))
  obtain ⟨Y, hY⟩ := hYev.exists
  let S : Finset ℕ := Nat.primesBelow Y
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesBelow hp
  have hQA_pos : 0 < QA S := QA_pos S hS
  have hQB_pos : 0 < QB S := QB_pos S hS
  have : NeZero (QA S) := ⟨hQA_pos.ne'⟩
  have : NeZero (QB S) := ⟨hQB_pos.ne'⟩
  let R : Finset (ZMod (QA S) × ZMod (QB S)) :=
    Finset.univ.filter fun x => ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)
  have hR_pos_nat : 0 < R.card := card_validResidues_pos S hS
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR_pos_nat
  have hdens : (R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ)) =
      ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := validResidues_density S hS
  have hNev : ∀ᶠ N : ℕ in atTop,
      ((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
      ∏ p ∈ Nat.primesBelow N,
        ((Nat.card (Matrix.SpecialLinearGroup (Fin 5) (ZMod p) ×
          Matrix.SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (48 : ℕ)) < 1 + δ / 20 :=
    tendsto_sl5_tamagawa_eulerProduct.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := hNev.exists
  set ZN : ℝ :=
    ((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
    ∏ p ∈ Nat.primesBelow N,
      ((Nat.card (Matrix.SpecialLinearGroup (Fin 5) (ZMod p) ×
        Matrix.SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (48 : ℕ))
  have hZN_nonneg : 0 ≤ ZN := by
    dsimp only [ZN]
    apply mul_nonneg (sq_nonneg _)
    exact Finset.prod_nonneg fun p _ => by positivity
  let η : ℝ := (δ * c₀) / (8 * (R.card : ℝ))
  have hη : 0 < η := div_pos (mul_pos hδ_pos hc₀) (by positivity)
  have hpos_all : ∀ᶠ H : ℕ in atTop, ∀ x ∈ R,
      (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
          (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2},
        (g E.1 : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ) ≤
        V / ((QA S : ℝ) * (QB S : ℝ)) * ZN + η :=
    (R.finite_toSet.eventually_all).mpr fun x _ =>
      hpos (QA S) (QB S) hQA_pos hQB_pos x.1 x.2 N η hη
  have hneg_all : ∀ᶠ H : ℕ in atTop, ∀ x ∈ R,
      (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2 ∧
          (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2},
        (g E.1 : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ) ≤
        4 * V / ((QA S : ℝ) * (QB S : ℝ)) * ZN + η :=
    (R.finite_toSet.eventually_all).mpr fun x _ =>
      hneg (QA S) (QB S) hQA_pos hQB_pos x.1 x.2 N η hη
  have hppvw_lo : ∀ᶠ H : ℕ in atTop,
      (1 - δ) * c₀ < ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) := by
    have hlt : (1 - δ) * c₀ < c₀ := by nlinarith
    exact hppvw.eventually (Ioi_mem_nhds (show (1 - δ) * c₀ <
      (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re from hlt))
  filter_upwards [hppvw_lo, hpos_all, hneg_all, eventually_ge_atTop 1] with H hHlo hHpos hHneg hH1 T hT
  have hHposR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (H : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hHposR _
  set D : ℝ := (H : ℝ) ^ (5 / 6 : ℝ)
  have hTcard : (heightLE H).ncard = T.card := by
    rw [← hT]
    exact Set.ncard_coe_finset T
  have hT_lo : (1 - δ) * c₀ * D ≤ (T.card : ℝ) := by
    rw [← hTcard]
    exact ((lt_div_iff₀ hD_pos).mp hHlo).le
  have hsum_sel_le : (∑ E ∈ T, (f E : ℝ)) ≤ (T.card : ℝ) + ∑ E ∈ T, (g E : ℝ) := by
    have hpt : ∀ E ∈ T, (f E : ℝ) ≤ 1 + (g E : ℝ) := fun E _ => by exact_mod_cast hfg E
    calc ∑ E ∈ T, (f E : ℝ)
        ≤ ∑ E ∈ T, (1 + (g E : ℝ)) := Finset.sum_le_sum hpt
      _ = (T.card : ℝ) + ∑ E ∈ T, (g E : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  let gOrb : RatEllipticCurve → ℝ := fun E => (g E : ℝ)
  have hsum_eq_finsum : (∑ E ∈ T, gOrb E) = ∑ᶠ E : heightLE H, gOrb E.1 := by
    have hfin : (heightLE H).Finite := heightLE_finite H
    rw [finsum_set_coe_eq_finsum_mem (f := gOrb), finsum_mem_eq_finite_toFinset_sum gOrb hfin]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext E
    rw [Set.Finite.mem_toFinset, ← hT, Finset.mem_coe]
  have hpart := finsum_partition_disc_sign H gOrb
  have hpos_fib :
      (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, gOrb E.1) / D ≤
        (R.card : ℝ) * (V / ((QA S : ℝ) * (QB S : ℝ)) * ZN + η) := by
    have hfib := finsum_fiberwise_validResidues H S hS
      (fun E => 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0) gOrb
    rw [hfib, Finset.sum_div]
    calc ∑ x ∈ R,
          (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
            (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2}, gOrb E.1) / D
        ≤ ∑ _x ∈ R, (V / ((QA S : ℝ) * (QB S : ℝ)) * ZN + η) :=
          Finset.sum_le_sum fun x hx => hHpos x hx
      _ = (R.card : ℝ) * (V / ((QA S : ℝ) * (QB S : ℝ)) * ZN + η) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hneg_fib :
      (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, gOrb E.1) / D ≤
        (R.card : ℝ) * (4 * V / ((QA S : ℝ) * (QB S : ℝ)) * ZN + η) := by
    have hfib := finsum_fiberwise_validResidues H S hS
      (fun E => 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2) gOrb
    rw [hfib, Finset.sum_div]
    calc ∑ x ∈ R,
          (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2 ∧
            (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2}, gOrb E.1) / D
        ≤ ∑ _x ∈ R, (4 * V / ((QA S : ℝ) * (QB S : ℝ)) * ZN + η) :=
          Finset.sum_le_sum fun x hx => hHneg x hx
      _ = (R.card : ℝ) * (4 * V / ((QA S : ℝ) * (QB S : ℝ)) * ZN + η) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hRη : (R.card : ℝ) * η = (δ / 8) * c₀ := by
    dsimp only [η]
    field_simp [hR_pos.ne']
  have h5VPZ :
      5 * (V * ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ))) * ZN) ≤
        5 * (1 + δ / 20) * (1 + δ / 20) * c₀ := by
    rw [hdens]
    have hP_nonneg : 0 ≤ ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) :=
      Finset.prod_nonneg fun p hp => (euler_factor_pos (hS p hp) (by decide)).le
    have hstep1 :
        V * (∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) * ZN ≤
          V * ((1 + δ / 20) * z⁻¹) * (1 + δ / 20) := by
      have ha : V * (∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) ≤ V * ((1 + δ / 20) * z⁻¹) :=
        mul_le_mul_of_nonneg_left hY.le hV.le
      have hb : 0 ≤ V * (∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) := mul_nonneg hV.le hP_nonneg
      exact mul_le_mul ha hN.le hZN_nonneg (by positivity)
    have hstep2 : 5 * (V * ((1 + δ / 20) * z⁻¹) * (1 + δ / 20)) =
        5 * (1 + δ / 20) * (1 + δ / 20) * c₀ := by
      dsimp only [c₀]
      rw [div_eq_mul_inv]
      ring
    linarith [mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0 : ℝ) ≤ 5)]
  have horb_div : (∑ E ∈ T, gOrb E) / D ≤ (5 + δ) * c₀ := by
    have hsum_div :
        (∑ E ∈ T, gOrb E) / D =
          (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, gOrb E.1) / D +
          (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, gOrb E.1) / D := by
      rw [hsum_eq_finsum, hpart, add_div]
    have halg :
        (R.card : ℝ) * (V / ((QA S : ℝ) * (QB S : ℝ)) * ZN + η) +
          (R.card : ℝ) * (4 * V / ((QA S : ℝ) * (QB S : ℝ)) * ZN + η) =
        5 * (V * ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ))) * ZN) + 2 * ((R.card : ℝ) * η) := by
      ring
    have hquad : 5 * (1 + δ / 20) * (1 + δ / 20) + δ / 4 ≤ 5 + δ := by nlinarith
    have hquadc : (5 * (1 + δ / 20) * (1 + δ / 20) + δ / 4) * c₀ ≤ (5 + δ) * c₀ :=
      mul_le_mul_of_nonneg_right hquad hc₀.le
    linarith [hsum_div, hpos_fib, hneg_fib, halg, hRη, h5VPZ, hquadc]
  have horb_mul : (∑ E ∈ T, gOrb E) ≤ (5 + δ) * c₀ * D := (div_le_iff₀ hD_pos).mp horb_div
  have horb_T : (∑ E ∈ T, gOrb E) ≤ (5 + ε) * (T.card : ℝ) := by
    calc (∑ E ∈ T, gOrb E)
        ≤ (5 + δ) * c₀ * D := horb_mul
      _ ≤ (5 + ε) * (1 - δ) * c₀ * D := by nlinarith [mul_pos hc₀ hD_pos]
      _ = (5 + ε) * ((1 - δ) * c₀ * D) := by ring
      _ ≤ (5 + ε) * (T.card : ℝ) := mul_le_mul_of_nonneg_left hT_lo (by linarith)
  linarith [hsum_sel_le, horb_T]

/- Part 4: Four independent hypotheses of Bhargava-Shankar Theorem 1 -/

/-- Formula (5.1.1) of [PPVW2016]: asymptotic cardinality of `heightLE H`. -/
def H1 : Prop :=
  atTop.Tendsto (fun H : ℕ => ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ))
    (𝓝 ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re))

/-- Bhargava-Shankar / Fisher 5-Selmer parametrization into `G5Tilde(Q)`-orbits. -/
def H2 : Prop :=
 let Q := AlgebraicClosure ℚ; let G := Q ≃ₐ[ℚ] Q
 let Sel (E : RatEllipticCurve) : Type :=
  let W := E.toWeierstrass
  let loc (K : Type) [Field K] [CharZero K] (ξ : G → (W.baseChange Q).Point) :=
   ∀ ι : Q →ₐ[ℚ] AlgebraicClosure K, ∃ P : (W.baseChange (AlgebraicClosure K)).Point,
    ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (τ : G), (∀ x, σ (ι x) = ι (τ x)) →
     Point.map (W' := W) ι (ξ τ) = Point.map (W' := W) (σ.toAlgHom.restrictScalars ℚ) P - P
  Quot (fun ξ η : { ξ : G → (W.baseChange Q).Point //
   (∀ σ, (5 : ℕ) • ξ σ = 0) ∧ (∀ σ τ, ξ (σ * τ) = ξ σ + Point.map (W' := W) σ.toAlgHom (ξ τ)) ∧
   (∃ S : Finset Q, ∀ σ τ : G, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ) ∧
   loc ℝ ξ ∧ ∀ (p : ℕ) [Fact p.Prime], loc (Padic p) ξ } =>
   ∃ T : (W.baseChange Q).Point, (5 : ℕ) • T = 0 ∧
    ∀ σ : G, ξ.1 σ - η.1 σ = Point.map (W' := W) σ.toAlgHom T - T)
 let F := Fin 5; let M R := Matrix F F R; let G5 R [CommRing R] := GL F R × GL F R
 let d1 {R} [CommRing R] (g : G5 R) := g.1.det * g.2.det ^ 2 = 1
 let act R [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
 let rel u v := ∃ g : G5 ℚ, d1 g ∧ act ℚ g u = v
 let e p q (c : ℚ) : M ℚ := fun a b => if a = p ∧ b = q then c else if a = q ∧ b = p then -c else 0
 let v0 (a b : ℤ) := ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1,
  e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
 let mv K [Field K] [CharZero K] (v : F → M ℚ) i := (v i).map (Rat.castHom K)
 let sol K [Field K] [CharZero K] v := ∃ x : F → K, x ≠ 0 ∧ (∑ i, x i • mv K v i).rank ≤ 2
 let orbs a b : Set (Quot rel) :=
  { O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -v i) ∧
   (∃ g : G5 ℂ, d1 g ∧ act ℂ g (mv ℂ (v0 a b)) = mv ℂ v) ∧
   ¬ rel (v0 a b) v ∧ sol ℝ v ∧ ∀ p [Fact p.Prime], sol (Padic p) v }
 ∀ E : RatEllipticCurve, (orbs E.A E.B).Finite ∧ ∃ f : Sel E → Option (orbs E.A E.B), Function.Injective f

/-- Bhargava-Shankar finite-prime-sieve orbit count on `4*A^3 + 27*B^2 < 0` congruence boxes. -/
def H3 : Prop :=
 let F := Fin 5; let M R := Matrix F F R; let G5 R [CommRing R] := GL F R × GL F R
 let d1 {R} [CommRing R] (g : G5 R) := g.1.det * g.2.det ^ 2 = 1
 let act R [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
 let rel u v := ∃ g : G5 ℚ, d1 g ∧ act ℚ g u = v
 let e p q (c : ℚ) : M ℚ := fun a b => if a = p ∧ b = q then c else if a = q ∧ b = p then -c else 0
 let v0 (a b : ℤ) := ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1,
  e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
 let mv K [Field K] [CharZero K] (v : F → M ℚ) i := (v i).map (Rat.castHom K)
 let sol K [Field K] [CharZero K] v := ∃ x : F → K, x ≠ 0 ∧ (∑ i, x i • mv K v i).rank ≤ 2
 let orbs a b : Set (Quot rel) :=
  { O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -v i) ∧
   (∃ g : G5 ℂ, d1 g ∧ act ℂ g (mv ℂ (v0 a b)) = mv ℂ v) ∧
   ¬ rel (v0 a b) v ∧ sol ℝ v ∧ ∀ p [Fact p.Prime], sol (Padic p) v }
 ∀ (Q_A Q_B : ℕ), 0 < Q_A → 0 < Q_B → ∀ (a : ZMod Q_A) (b : ZMod Q_B) (N : ℕ) (ε : ℝ), 0 < ε →
  ∀ᶠ H : ℕ in atTop,
   (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧ (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b},
     ((orbs E.1.A E.1.B).ncard : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ) ≤
   ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)) / ((Q_A : ℝ) * (Q_B : ℝ)) *
     (((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
     ∏ p ∈ Nat.primesBelow N,
       ((Nat.card (Matrix.SpecialLinearGroup F (ZMod p) × Matrix.SpecialLinearGroup F (ZMod p)) : ℝ) /
         (p : ℝ) ^ (48 : ℕ))) + ε

/-- Bhargava-Shankar finite-prime-sieve orbit count on `0 < 4*A^3 + 27*B^2` congruence boxes. -/
def H4 : Prop :=
 let F := Fin 5; let M R := Matrix F F R; let G5 R [CommRing R] := GL F R × GL F R
 let d1 {R} [CommRing R] (g : G5 R) := g.1.det * g.2.det ^ 2 = 1
 let act R [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
 let rel u v := ∃ g : G5 ℚ, d1 g ∧ act ℚ g u = v
 let e p q (c : ℚ) : M ℚ := fun a b => if a = p ∧ b = q then c else if a = q ∧ b = p then -c else 0
 let v0 (a b : ℤ) := ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1,
  e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
 let mv K [Field K] [CharZero K] (v : F → M ℚ) i := (v i).map (Rat.castHom K)
 let sol K [Field K] [CharZero K] v := ∃ x : F → K, x ≠ 0 ∧ (∑ i, x i • mv K v i).rank ≤ 2
 let orbs a b : Set (Quot rel) :=
  { O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -v i) ∧
   (∃ g : G5 ℂ, d1 g ∧ act ℂ g (mv ℂ (v0 a b)) = mv ℂ v) ∧
   ¬ rel (v0 a b) v ∧ sol ℝ v ∧ ∀ p [Fact p.Prime], sol (Padic p) v }
 ∀ (Q_A Q_B : ℕ), 0 < Q_A → 0 < Q_B → ∀ (a : ZMod Q_A) (b : ZMod Q_B) (N : ℕ) (ε : ℝ), 0 < ε →
  ∀ᶠ H : ℕ in atTop,
   (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2 ∧ (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b},
     ((orbs E.1.A E.1.B).ncard : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ) ≤
   4 * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)) / ((Q_A : ℝ) * (Q_B : ℝ)) *
     (((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
     ∏ p ∈ Nat.primesBelow N,
       ((Nat.card (Matrix.SpecialLinearGroup F (ZMod p) × Matrix.SpecialLinearGroup F (ZMod p)) : ℝ) /
         (p : ℝ) ^ (48 : ℕ))) + ε

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro hppvw hparam hpos hneg
  let Q := AlgebraicClosure ℚ; let G := Q ≃ₐ[ℚ] Q
  let Sel (E : RatEllipticCurve) : Type :=
    let W := E.toWeierstrass
    let loc (K : Type) [Field K] [CharZero K] (ξ : G → (W.baseChange Q).Point) :=
      ∀ ι : Q →ₐ[ℚ] AlgebraicClosure K, ∃ P : (W.baseChange (AlgebraicClosure K)).Point,
        ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (τ : G), (∀ x, σ (ι x) = ι (τ x)) →
          Point.map (W' := W) ι (ξ τ) = Point.map (W' := W) (σ.toAlgHom.restrictScalars ℚ) P - P
    Quot (fun ξ η : { ξ : G → (W.baseChange Q).Point //
      (∀ σ, (5 : ℕ) • ξ σ = 0) ∧ (∀ σ τ, ξ (σ * τ) = ξ σ + Point.map (W' := W) σ.toAlgHom (ξ τ)) ∧
      (∃ S : Finset Q, ∀ σ τ : G, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ) ∧
      loc ℝ ξ ∧ ∀ (p : ℕ) [Fact p.Prime], loc (Padic p) ξ } =>
      ∃ T : (W.baseChange Q).Point, (5 : ℕ) • T = 0 ∧
        ∀ σ : G, ξ.1 σ - η.1 σ = Point.map (W' := W) σ.toAlgHom T - T)
  let F := Fin 5; let M R := Matrix F F R; let G5 R [CommRing R] := GL F R × GL F R
  let d1 {R} [CommRing R] (g : G5 R) := g.1.det * g.2.det ^ 2 = 1
  let act R [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let rel u v := ∃ g : G5 ℚ, d1 g ∧ act ℚ g u = v
  let e p q (c : ℚ) : M ℚ := fun a b => if a = p ∧ b = q then c else if a = q ∧ b = p then -c else 0
  let v0 (a b : ℤ) := ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1,
    e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let mv K [Field K] [CharZero K] (v : F → M ℚ) i := (v i).map (Rat.castHom K)
  let sol K [Field K] [CharZero K] v := ∃ x : F → K, x ≠ 0 ∧ (∑ i, x i • mv K v i).rank ≤ 2
  let orbs a b : Set (Quot rel) :=
    { O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -v i) ∧
      (∃ g : G5 ℂ, d1 g ∧ act ℂ g (mv ℂ (v0 a b)) = mv ℂ v) ∧
      ¬ rel (v0 a b) v ∧ sol ℝ v ∧ ∀ p [Fact p.Prime], sol (Padic p) v }
  refine ⟨fun E => ?_, average_bound_of_orbs (fun E => Nat.card (Sel E)) (fun E => (orbs E.A E.B).ncard)
    (fun E => ?_) hppvw hpos hneg⟩
  · obtain ⟨hfinO, f, hf⟩ := hparam E
    have : Finite (orbs E.A E.B) := hfinO.to_subtype
    exact Finite.of_injective f hf
  · obtain ⟨hfinO, f, hf⟩ := hparam E
    have : Finite (orbs E.A E.B) := hfinO.to_subtype
    have h1 : Nat.card (Sel E) ≤ Nat.card (Option (orbs E.A E.B)) :=
      Nat.card_le_card_of_injective f hf
    have h2 : Nat.card (Option (orbs E.A E.B)) = Nat.card (orbs E.A E.B) + 1 := by
      let _ : Fintype (orbs E.A E.B) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
    change Nat.card (Sel E) ≤ 1 + Nat.card (orbs E.A E.B)
    omega

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
