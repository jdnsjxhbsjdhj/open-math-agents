import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R2
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Data.ZMod.Basic

-- Credit: @bigdegenenergy

/-!
Birch / Eichler-Selberg / Deligne Weierstrass Chebyshev reduction of the prime-power growth bound
for `ModularForm.discriminant`.

For every prime `p >= 5`, `m : ℕ`, and finite field `K` of cardinality `q = p ^ (m + 1)`, consider
the 10th homogeneous Chebyshev sum over Weierstrass cubics `y^2 = x^3 + A*x + B`:
  `U_10(a(A, B), q)` where `a(A, B) = q - card{(x, y) in K^2 : y^2 = x^3 + A*x + B}`.

We split `OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2.H2` into three hypotheses:
1. `H1`: exact evaluation of the singular Weierstrass cubic contribution (`4*A^3 + 27*B^2 = 0`).
2. `H2`: Birch / Eichler-Selberg trace formula equating the smooth Weierstrass sum
   (`4*A^3 + 27*B^2 != 0`) to `-(q - 1) * (c(q) - 1_{m>=1} * p^11 * c(q/p^2) + 1)`.
3. `H3`: Deligne Weil-conjecture square-root cancellation bound `O((p * r)^(m + 1))` for the full
   affine Weierstrass sum over all `(A, B) in K^2`.

Inside `main`, we discharge `p = 2` and `p = 3` unconditionally by proving the Hecke prime-power
recurrence and computing `c(2) = -24`, `c(3) = 252`, and deduce the `p >= 5` prime-power growth
bound from `H1`, `H2`, `H3` via `GaloisField p (m + 1)` and a geometric-series induction.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1

open UpperHalfPlane hiding I
open ModularForm Complex Filter Function Matrix.SpecialLinearGroup
open scoped ModularForm MatrixGroups Real Topology

/-- Exact contribution of singular Weierstrass cubics (`4*A^3 + 27*B^2 = 0`) to the 10th Chebyshev
sum over any finite field of cardinality `p ^ (m + 1)` for prime `p >= 5`. -/
def H1 : Prop :=
  ∀ p : ℕ, Prime p → 5 ≤ p → ∀ m : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    Fintype.card K = p ^ (m + 1) →
    letI := Classical.decEq K
    let q : ℤ := (p ^ (m + 1) : ℤ)
    let Wsing : ℤ :=
      ∑ AB ∈ (Finset.univ : Finset (K × K)).filter
          (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 = 0),
        let a : ℤ := q -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + AB.1 * xy.1 + AB.2)).card : ℤ)
        a ^ 10 - 9 * q * a ^ 8 + 28 * q ^ 2 * a ^ 6 - 35 * q ^ 3 * a ^ 4 +
          15 * q ^ 4 * a ^ 2 - q ^ 5
    Wsing = -q ^ 5 + (q - 1) * (1 - 9 * q + 28 * q ^ 2 - 35 * q ^ 3 + 15 * q ^ 4 - q ^ 5)

/-- Birch / Eichler-Selberg trace formula relating the smooth Weierstrass 10th Chebyshev sum over
finite fields of cardinality `p ^ (m + 1)` (`p >= 5`) to the prime-power q-expansion coefficients
of `ModularForm.discriminant`. -/
def H2 : Prop :=
  ∀ p : ℕ, Prime p → 5 ≤ p → ∀ m : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    Fintype.card K = p ^ (m + 1) →
    letI := Classical.decEq K
    let q : ℤ := (p ^ (m + 1) : ℤ)
    let Wsmooth : ℤ :=
      ∑ AB ∈ (Finset.univ : Finset (K × K)).filter
          (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 ≠ 0),
        let a : ℤ := q -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + AB.1 * xy.1 + AB.2)).card : ℤ)
        a ^ 10 - 9 * q * a ^ 8 + 28 * q ^ 2 * a ^ 6 - 35 * q ^ 3 * a ^ 4 +
          15 * q ^ 4 * a ^ 2 - q ^ 5
    (Wsmooth : ℂ) = -(((p ^ (m + 1) : ℂ) - 1) *
      ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff (p ^ (m + 1)) -
        (if m = 0 then 0 else (p : ℂ) ^ 11 *
          (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff (p ^ (m - 1))) + 1))

/-- Deligne Weil-conjecture square-root cancellation bound for the full affine Weierstrass 10th
Chebyshev sum over finite fields of cardinality `p ^ (m + 1)` (`p >= 5`). -/
def H3 : Prop :=
  ∀ p : ℕ, Prime p → 5 ≤ p → ∀ r : ℝ, (p : ℝ) ^ ((11 : ℝ) / 2) < r →
    ∃ C : ℝ, ∀ m : ℕ, ∀ (K : Type) [Field K] [Fintype K],
      Fintype.card K = p ^ (m + 1) →
      letI := Classical.decEq K
      let q : ℤ := (p ^ (m + 1) : ℤ)
      let Wall : ℤ :=
        ∑ AB : K × K,
          let a : ℤ := q -
            (((Finset.univ : Finset (K × K)).filter
              (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + AB.1 * xy.1 + AB.2)).card : ℤ)
          a ^ 10 - 9 * q * a ^ 8 + 28 * q ^ 2 * a ^ 6 - 35 * q ^ 3 * a ^ 4 +
            15 * q ^ 4 * a ^ 2 - q ^ 5
      |(Wall : ℝ)| ≤ C * ((p : ℝ) * r) ^ (m + 1)

section HeckeSmallPrimes

private lemma sl_slash_discriminant (γ : SL(2, ℤ)) :
    ModularForm.discriminant ∣[(12 : ℤ)] (γ : GL (Fin 2) ℝ) = ModularForm.discriminant := by
  have h := CuspForm.discriminant.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩
  simpa using h

private noncomputable def MInf (p : ℕ) (hp : 0 < p) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1] (by
    simp [Nat.cast_ne_zero.mpr hp.ne'])

private noncomputable def MFin (p : ℕ) (hp : 0 < p) (j : Fin p) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (j : ℝ); 0, (p : ℝ)] (by
    simp [Nat.cast_ne_zero.mpr hp.ne'])

private lemma MInf_val (p : ℕ) (hp : 0 < p) :
    (MInf p hp : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := rfl

private lemma MFin_val (p : ℕ) (hp : 0 < p) (j : Fin p) :
    (MFin p hp j : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (j : ℝ); 0, (p : ℝ)] := rfl

private lemma MInf_det_pos (p : ℕ) (hp : 0 < p) : 0 < (MInf p hp).det.val := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  simpa [MInf, Matrix.GeneralLinearGroup.mkOfDetNeZero] using hp_pos

private lemma MFin_det_pos (p : ℕ) (hp : 0 < p) (j : Fin p) : 0 < (MFin p hp j).det.val := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  simpa [MFin, Matrix.GeneralLinearGroup.mkOfDetNeZero] using hp_pos

private lemma MInf_one_zero (p : ℕ) (hp : 0 < p) : (MInf p hp) 1 0 = 0 := rfl

private lemma MFin_one_zero (p : ℕ) (hp : 0 < p) (j : Fin p) : (MFin p hp j) 1 0 = 0 := rfl

private noncomputable def heckeFun (p : ℕ) (hp : 0 < p) : ℍ → ℂ :=
  ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp +
    ∑ j : Fin p, ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j

private lemma sl_val_eq (γ : SL(2, ℤ)) :
    ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = γ.1.map (Int.castRingHom ℝ) := rfl

private lemma heckeFun_T_invariant (p : ℕ) (hp : 0 < p) :
    heckeFun p hp ∣[(12 : ℤ)] ModularGroup.T = heckeFun p hp := by
  change (heckeFun p hp) ∣[(12 : ℤ)] (ModularGroup.T : GL (Fin 2) ℝ) = heckeFun p hp
  unfold heckeFun
  rw [SlashAction.add_slash, SlashAction.sum_slash]
  congr 1
  · let Tp : SL(2, ℤ) := ⟨!![1, (p : ℤ); 0, 1], by simp⟩
    have hmat : MInf p hp * (ModularGroup.T : GL (Fin 2) ℝ) = (Tp : GL (Fin 2) ℝ) * MInf p hp := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, MInf_val, sl_val_eq, sl_val_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Tp, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul, sl_slash_discriminant Tp]
  · let eT : Fin p ≃ Fin p :=
      { toFun := fun j => if h : j.val + 1 < p then ⟨j.val + 1, h⟩ else ⟨0, hp⟩
        invFun := fun j => if h : j.val = 0 then ⟨p - 1, Nat.sub_lt hp one_pos⟩
          else ⟨j.val - 1, by omega⟩
        left_inv := fun j => by
          by_cases h : j.val + 1 < p
          · simp [h]
          · have hj : j.val = p - 1 := by omega
            have hlt : ¬ (p - 1 + 1 < p) := by omega
            simp [Fin.ext_iff, hj, hlt]
        right_inv := fun j => by
          by_cases h : j.val = 0
          · have hlt : ¬ (p - 1 + 1 < p) := by omega
            simp [h, hlt, Fin.ext_iff]
          · have hlt : j.val - 1 + 1 < p := by omega
            simp [h, hlt, Fin.ext_iff]
            omega }
    rw [← Equiv.sum_comp eT (fun j => ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← SlashAction.slash_mul]
    by_cases h : j.val + 1 < p
    · have hmat : MFin p hp j * (ModularGroup.T : GL (Fin 2) ℝ) = MFin p hp (eT j) := by
        apply Units.ext
        rw [Units.val_mul, MFin_val, MFin_val, sl_val_eq]
        ext i j'
        fin_cases i <;> fin_cases j' <;>
          simp [eT, h, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [hmat]
    · have hj : (j.val : ℝ) + 1 = (p : ℝ) := by
        have : j.val + 1 = p := by omega
        exact_mod_cast this
      have hmat : MFin p hp j * (ModularGroup.T : GL (Fin 2) ℝ) =
          (ModularGroup.T : GL (Fin 2) ℝ) * MFin p hp (eT j) := by
        apply Units.ext
        rw [Units.val_mul, Units.val_mul, MFin_val, MFin_val, sl_val_eq]
        ext i j'
        fin_cases i <;> fin_cases j' <;>
          simp [eT, h, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
        linarith
      rw [hmat, SlashAction.slash_mul, sl_slash_discriminant ModularGroup.T]

private lemma heckeFun_S_invariant (p : ℕ) (hp : Nat.Prime p) :
    heckeFun p hp.pos ∣[(12 : ℤ)] ModularGroup.S = heckeFun p hp.pos := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  change (heckeFun p hp.pos) ∣[(12 : ℤ)] (ModularGroup.S : GL (Fin 2) ℝ) = heckeFun p hp.pos
  unfold heckeFun
  rw [SlashAction.add_slash, SlashAction.sum_slash]
  let z0 : Fin p := ⟨0, hp.pos⟩
  have hsplit1 :
      ∑ j : Fin p, (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j) ∣[(12 : ℤ)]
          (ModularGroup.S : GL (Fin 2) ℝ) =
        (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos z0) ∣[(12 : ℤ)]
          (ModularGroup.S : GL (Fin 2) ℝ) +
        ∑ j ∈ Finset.univ.erase z0,
          (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j) ∣[(12 : ℤ)]
            (ModularGroup.S : GL (Fin 2) ℝ) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ z0)).symm
  have hsplit2 :
      ∑ j : Fin p, ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j =
        ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos z0 +
        ∑ j ∈ Finset.univ.erase z0, ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ z0)).symm
  rw [hsplit1, hsplit2]
  have hInfS : (ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp.pos) ∣[(12 : ℤ)]
      (ModularGroup.S : GL (Fin 2) ℝ) = ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos z0 := by
    have hmat : MInf p hp.pos * (ModularGroup.S : GL (Fin 2) ℝ) =
        (ModularGroup.S : GL (Fin 2) ℝ) * MFin p hp.pos z0 := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, MInf_val, MFin_val, sl_val_eq]
      ext i j'
      fin_cases i <;> fin_cases j' <;>
        simp [z0, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul, sl_slash_discriminant ModularGroup.S]
  have hZeroS : (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos z0) ∣[(12 : ℤ)]
      (ModularGroup.S : GL (Fin 2) ℝ) = ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp.pos := by
    have hmat : MFin p hp.pos z0 * (ModularGroup.S : GL (Fin 2) ℝ) =
        (ModularGroup.S : GL (Fin 2) ℝ) * MInf p hp.pos := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, MInf_val, MFin_val, sl_val_eq]
      ext i j'
      fin_cases i <;> fin_cases j' <;>
        simp [z0, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul, sl_slash_discriminant ModularGroup.S]
  have hNonzeroS :
      ∑ j ∈ Finset.univ.erase z0,
          (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j) ∣[(12 : ℤ)]
            (ModularGroup.S : GL (Fin 2) ℝ) =
        ∑ j ∈ Finset.univ.erase z0, ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j := by
    let invNeg : Fin p → Fin p := fun j =>
      ⟨(-((j.val : ZMod p)⁻¹)).val, ZMod.val_lt _⟩
    have hcast_ne : ∀ j ∈ Finset.univ.erase z0, (j.val : ZMod p) ≠ 0 := by
      intro j hj
      have hj0 : j ≠ z0 := (Finset.mem_erase.mp hj).1
      intro h0
      have hdvd : p ∣ j.val := (ZMod.natCast_eq_zero_iff j.val p).mp h0
      have hval0 : j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd j.isLt
      exact hj0 (Fin.ext hval0)
    have hmem : ∀ j ∈ Finset.univ.erase z0, invNeg j ∈ Finset.univ.erase z0 := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hv : (-((j.val : ZMod p)⁻¹)).val = 0 := congrArg Fin.val heq
      have h0 : -((j.val : ZMod p)⁻¹) = 0 := by
        rw [← ZMod.natCast_zmod_val (-((j.val : ZMod p)⁻¹)), hv]
        simp
      have h1 : (j.val : ZMod p)⁻¹ = 0 := neg_eq_zero.mp h0
      exact inv_ne_zero (hcast_ne j hj) h1
    have hinv : ∀ j ∈ Finset.univ.erase z0, invNeg (invNeg j) = j := by
      intro j hj
      apply Fin.ext
      dsimp [invNeg]
      rw [ZMod.natCast_zmod_val, inv_neg, inv_inv, neg_neg, ZMod.val_natCast,
        Nat.mod_eq_of_lt j.isLt]
    refine Finset.sum_nbij' invNeg invNeg hmem hmem hinv hinv ?_
    intro j hj
    set k : Fin p := invNeg j
    have hj_ne : (j.val : ZMod p) ≠ 0 := hcast_ne j hj
    have hjk_zmod : ((j.val * k.val + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      have hk_cast : (k.val : ZMod p) = -((j.val : ZMod p)⁻¹) := by
        dsimp [k, invNeg]
        exact ZMod.natCast_zmod_val _
      rw [hk_cast, mul_neg, mul_inv_cancel₀ hj_ne, neg_add_cancel]
    have hdvd : p ∣ j.val * k.val + 1 := (ZMod.natCast_eq_zero_iff _ p).mp hjk_zmod
    let u : ℤ := -(((j.val * k.val + 1) / p : ℕ) : ℤ)
    have hu_eq : (j.val : ℤ) * (k.val : ℤ) + (p : ℤ) * u = -1 := by
      have hdiv : p * ((j.val * k.val + 1) / p) = j.val * k.val + 1 := Nat.mul_div_cancel' hdvd
      have hdivZ : (p : ℤ) * (((j.val * k.val + 1) / p : ℕ) : ℤ) =
          (j.val : ℤ) * (k.val : ℤ) + 1 := by exact_mod_cast hdiv
      dsimp [u]
      linarith
    have hdet : Matrix.det !![(j.val : ℤ), u; (p : ℤ), -(k.val : ℤ)] = 1 := by
      simp [Matrix.det_fin_two]
      linarith
    let γ : SL(2, ℤ) := ⟨!![(j.val : ℤ), u; (p : ℤ), -(k.val : ℤ)], hdet⟩
    have hu_eqR : (j.val : ℝ) * (k.val : ℝ) + (u : ℝ) * (p : ℝ) = -1 := by
      have : (j.val : ℝ) * (k.val : ℝ) + (p : ℝ) * (u : ℝ) = -1 := by exact_mod_cast hu_eq
      linarith
    have hmat : MFin p hp.pos j * (ModularGroup.S : GL (Fin 2) ℝ) =
        (γ : GL (Fin 2) ℝ) * MFin p hp.pos k := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, MFin_val, MFin_val, sl_val_eq, sl_val_eq]
      ext i j'
      fin_cases i <;> fin_cases j' <;>
        simp [γ, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
      · linarith
      · ring
    rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul, sl_slash_discriminant γ]
  rw [hInfS, hZeroS, hNonzeroS]
  abel

private lemma heckeFun_isZeroAtImInfty (p : ℕ) (hp : 0 < p) :
    IsZeroAtImInfty (heckeFun p hp) := by
  unfold heckeFun
  have h1 : IsZeroAtImInfty (ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp) :=
    ModularForm.discriminant_isZeroAtImInfty.slash 12 (MInf_one_zero p hp)
  have h2 : IsZeroAtImInfty (∑ j : Fin p, ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j) := by
    rw [IsZeroAtImInfty, Filter.ZeroAtFilter, Finset.sum_fn]
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun j _ =>
        ModularForm.discriminant_isZeroAtImInfty.slash 12 (MFin_one_zero p hp j)
  exact Filter.ZeroAtFilter.add h1 h2

private noncomputable def heckeCuspForm (p : ℕ) (hp : Nat.Prime p) : CuspForm 𝒮ℒ 12 where
  toFun := heckeFun p hp.pos
  slash_action_eq' A hA := by
    obtain ⟨γ, rfl⟩ := hA
    exact SlashInvariantForm.slash_action_generators_SL2Z
      (heckeFun_S_invariant p hp) (heckeFun_T_invariant p hp.pos) γ
  holo' := by
    unfold heckeFun
    refine MDifferentiable.add (CuspForm.discriminant.holo'.slash 12 (MInf p hp.pos)) ?_
    exact MDifferentiable.sum fun j _ => CuspForm.discriminant.holo'.slash 12 (MFin p hp.pos j)
  zero_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z
      (heckeFun_S_invariant p hp) (heckeFun_T_invariant p hp.pos) γ]
    exact heckeFun_isZeroAtImInfty p hp.pos

private lemma coe_MInf_smul (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    ((MInf p hp • τ : ℍ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (MInf_det_pos p hp)]
  simp [MInf, Matrix.GeneralLinearGroup.mkOfDetNeZero, UpperHalfPlane.num, UpperHalfPlane.denom]

private lemma coe_MFin_smul (p : ℕ) (hp : 0 < p) (j : Fin p) (τ : ℍ) :
    ((MFin p hp j • τ : ℍ) : ℂ) = ((τ : ℂ) + (j : ℂ)) / (p : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (MFin_det_pos p hp j)]
  simp [MFin, Matrix.GeneralLinearGroup.mkOfDetNeZero, UpperHalfPlane.num, UpperHalfPlane.denom]

private lemma slash_MInf_apply (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp) τ =
      (p : ℂ) ^ 11 * ModularForm.discriminant (MInf p hp • τ) := by
  have hdet : (MInf p hp).det.val = (p : ℝ) := by
    simp [MInf, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [ModularForm.slash_apply]
  have hσ : UpperHalfPlane.σ (MInf p hp) = ContinuousAlgEquiv.refl ℝ ℂ :=
    if_pos (MInf_det_pos p hp)
  have hden : UpperHalfPlane.denom (MInf p hp) τ = 1 := by
    simp [UpperHalfPlane.denom, MInf, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  rw [hσ, ContinuousAlgEquiv.refl_apply, hdet, abs_of_pos hp_pos, hden]
  norm_num
  ring

private lemma slash_MFin_apply (p : ℕ) (hp : 0 < p) (j : Fin p) (τ : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j) τ =
      (p : ℂ)⁻¹ * ModularForm.discriminant (MFin p hp j • τ) := by
  have hdet : (MFin p hp j).det.val = (p : ℝ) := by
    simp [MFin, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [ModularForm.slash_apply]
  have hσ : UpperHalfPlane.σ (MFin p hp j) = ContinuousAlgEquiv.refl ℝ ℂ :=
    if_pos (MFin_det_pos p hp j)
  have hden : UpperHalfPlane.denom (MFin p hp j) τ = (p : ℂ) := by
    simp [UpperHalfPlane.denom, MFin, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  rw [hσ, ContinuousAlgEquiv.refl_apply, hdet, abs_of_pos hp_pos, hden]
  norm_num
  field_simp [hp_ne]

private lemma sum_roots_of_unity (p : ℕ) (hp : 0 < p) (m : ℕ) :
    (p : ℂ)⁻¹ * ∑ j : Fin p, (Complex.exp (2 * π * I / (p : ℂ)) ^ m) ^ (j : ℕ) =
      if p ∣ m then 1 else 0 := by
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set ζ : ℂ := Complex.exp (2 * π * I / (p : ℂ))
  have hζp : ζ ^ p = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hmul : (p : ℂ) * (2 * π * I / (p : ℂ)) = 2 * π * I := by
      field_simp [hp_ne]
    rw [hmul, Complex.exp_two_pi_mul_I]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have h1 : ζ ^ (p * k) = 1 := by rw [pow_mul, hζp, one_pow]
    show (p : ℂ)⁻¹ * ∑ j : Fin p, (ζ ^ (p * k)) ^ (j : ℕ) = 1
    simp [h1, hp_ne]
  · have hne1 : ζ ^ m ≠ 1 := by
      intro h1
      dsimp [ζ] at h1
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hmul : (m : ℂ) / (p : ℂ) * (2 * π * I) = (k : ℂ) * (2 * π * I) := by
        linear_combination hk
      have hdiv : (m : ℂ) / (p : ℂ) = (k : ℂ) := mul_right_cancel₀ h2pi hmul
      have hEqC : (m : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hdiv
      have hEqZ : (m : ℤ) = k * (p : ℤ) := by exact_mod_cast hEqC
      have hdvdZ : (p : ℤ) ∣ (m : ℤ) := ⟨k, by linarith⟩
      exact hdvd (Int.ofNat_dvd.mp hdvdZ)
    have hgeom : (∑ j : Fin p, (ζ ^ m) ^ (j : ℕ)) * (ζ ^ m - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ m) ^ j), geom_sum_mul,
        ← pow_mul, mul_comm m p, pow_mul, hζp, one_pow, sub_self]
    have hsum0 : ∑ j : Fin p, (ζ ^ m) ^ (j : ℕ) = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
    rw [hsum0, mul_zero]

private lemma hasSum_hecke_inf (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    HasSum
      (fun n : ℕ =>
        (if p ∣ n then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (n / p) else 0)
          * Periodic.qParam 1 τ ^ n)
      ((ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp) τ) := by
  have hΔ := ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
    one_mem_strictPeriods_SL (MInf p hp • τ)
  simp only [CuspForm.coe_discriminant] at hΔ
  have hq : Periodic.qParam 1 ((MInf p hp • τ : ℍ) : ℂ) = Periodic.qParam 1 τ ^ p := by
    simp only [Periodic.qParam, ofReal_one, div_one, coe_MInf_smul]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hq] at hΔ
  have hmul := hΔ.mul_left ((p : ℂ) ^ 11)
  rw [← slash_MInf_apply p hp τ] at hmul
  have hinj : Function.Injective (fun m : ℕ => p * m) := mul_right_injective₀ hp.ne'
  rw [← hinj.hasSum_iff (f := fun n : ℕ =>
      (if p ∣ n then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (n / p) else 0)
        * Periodic.qParam 1 τ ^ n)]
  · refine hmul.congr_fun fun m => ?_
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, Nat.mul_div_right m hp, pow_mul]
    ring
  · intro n hn
    have hndvd : ¬ p ∣ n := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
    simp [hndvd]

private lemma hasSum_hecke_fin (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    HasSum
      (fun n : ℕ =>
        (qExpansion 1 ModularForm.discriminant).coeff (p * n) * Periodic.qParam 1 τ ^ n)
      (∑ j : Fin p, (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j) τ) := by
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set ζ : ℂ := Complex.exp (2 * π * I / (p : ℂ))
  set w : ℂ := Complex.exp (2 * π * I * (τ : ℂ) / (p : ℂ))
  have hwp : w ^ p = Periodic.qParam 1 τ := by
    dsimp [w]
    rw [← Complex.exp_nat_mul, Periodic.qParam]
    simp only [ofReal_one, div_one]
    congr 1
    field_simp [hp_ne]
  have hterm : ∀ j : Fin p,
      HasSum
        (fun m : ℕ =>
          (p : ℂ)⁻¹ * ((qExpansion 1 ModularForm.discriminant).coeff m *
            (ζ ^ m) ^ (j : ℕ) * w ^ m))
        ((ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j) τ) := by
    intro j
    have hΔ := ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
      one_mem_strictPeriods_SL (MFin p hp j • τ)
    simp only [CuspForm.coe_discriminant] at hΔ
    have hqj : Periodic.qParam 1 ((MFin p hp j • τ : ℍ) : ℂ) = ζ ^ (j : ℕ) * w := by
      dsimp [ζ, w]
      simp only [Periodic.qParam, ofReal_one, div_one, coe_MFin_smul]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    rw [hqj] at hΔ
    have hmul := hΔ.mul_left ((p : ℂ)⁻¹)
    rw [← slash_MFin_apply p hp j τ] at hmul
    refine hmul.congr_fun fun m => ?_
    simp only [mul_pow, ← pow_mul, mul_comm (j : ℕ) m]
    ring
  have hsum_all := hasSum_sum (s := (Finset.univ : Finset (Fin p))) (fun j _ => hterm j)
  have hsum_simp :
      HasSum
        (fun m : ℕ =>
          if p ∣ m then (qExpansion 1 ModularForm.discriminant).coeff m * w ^ m else 0)
        (∑ j : Fin p, (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp j) τ) := by
    refine hsum_all.congr_fun fun m => ?_
    have hfactor :
        ∑ j : Fin p,
            (p : ℂ)⁻¹ * ((qExpansion 1 ModularForm.discriminant).coeff m *
              (ζ ^ m) ^ (j : ℕ) * w ^ m) =
          (qExpansion 1 ModularForm.discriminant).coeff m * w ^ m *
            ((p : ℂ)⁻¹ * ∑ j : Fin p, (ζ ^ m) ^ (j : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hfactor, sum_roots_of_unity p hp m]
    split_ifs <;> ring
  have hinj : Function.Injective (fun n : ℕ => p * n) := mul_right_injective₀ hp.ne'
  have hpull := (hinj.hasSum_iff (f := fun m : ℕ =>
      if p ∣ m then (qExpansion 1 ModularForm.discriminant).coeff m * w ^ m else 0)
    (by
      intro m hm
      have hndvd : ¬ p ∣ m := by
        rintro ⟨n, rfl⟩
        exact hm ⟨n, rfl⟩
      simp [hndvd])).mpr hsum_simp
  refine hpull.congr_fun fun n => ?_
  simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, pow_mul, hwp]

private lemma hecke_qExpansion_coeff (p : ℕ) (hp : Nat.Prime p) (n : ℕ) :
    (qExpansion 1 (heckeCuspForm p hp)).coeff n =
      (qExpansion 1 ModularForm.discriminant).coeff (p * n) +
        if p ∣ n then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (n / p)
        else 0 := by
  let c : ℕ → ℂ := fun m =>
    (qExpansion 1 ModularForm.discriminant).coeff (p * m) +
      if p ∣ m then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (m / p)
      else 0
  have hhas : ∀ τ : ℍ, HasSum (fun m => c m • Periodic.qParam 1 τ ^ m) (heckeCuspForm p hp τ) := by
    intro τ
    have hsum := (hasSum_hecke_fin p hp.pos τ).add (hasSum_hecke_inf p hp.pos τ)
    have hval :
        (∑ j : Fin p, (ModularForm.discriminant ∣[(12 : ℤ)] MFin p hp.pos j) τ) +
          (ModularForm.discriminant ∣[(12 : ℤ)] MInf p hp.pos) τ =
        heckeCuspForm p hp τ := by
      change _ = heckeFun p hp.pos τ
      unfold heckeFun
      simp [Pi.add_apply, Finset.sum_apply, add_comm]
    rw [hval] at hsum
    refine hsum.congr_fun fun m => ?_
    simp only [c, smul_eq_mul]
    ring
  exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL hhas n).symm

private lemma discriminant_hecke_rec (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    (qExpansion 1 ModularForm.discriminant).coeff (p ^ (k + 2)) =
      (qExpansion 1 ModularForm.discriminant).coeff p *
        (qExpansion 1 ModularForm.discriminant).coeff (p ^ (k + 1)) -
      (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (p ^ k) := by
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (heckeCuspForm p hp)
  have hq_eq : UpperHalfPlane.qExpansion 1 (heckeCuspForm p hp) =
      c • UpperHalfPlane.qExpansion 1 ModularForm.discriminant := by
    rw [← hc]
    simpa [CuspForm.coe_discriminant] using
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c CuspForm.discriminant
  have hcoeff : ∀ n : ℕ,
      c * (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n =
        (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff (p * n) +
          if p ∣ n then
            (p : ℂ) ^ 11 * (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff (n / p)
          else 0 := by
    intro n
    have h1 := hecke_qExpansion_coeff p hp n
    have h2 := congrArg (fun f => PowerSeries.coeff n f) hq_eq
    simpa [PowerSeries.coeff_smul, smul_eq_mul, h1] using h2.symm
  have hc_eq : c = (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p := by
    have h1 := hcoeff 1
    simp [ModularForm.discriminant_qExpansion_coeff_one, hp.not_dvd_one] at h1
    exact h1
  have hk := hcoeff (p ^ (k + 1))
  have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
  have hdiv : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ', Nat.mul_div_right _ hp.pos]
  have hmul : p * p ^ (k + 1) = p ^ (k + 2) := by ring
  rw [hc_eq, if_pos hdvd, hdiv, hmul] at hk
  linear_combination -hk

private noncomputable def truncPoly (N : ℕ) : Polynomial ℂ :=
  Polynomial.X * (∏ i ∈ Finset.range N, (1 - Polynomial.X ^ (i + 1))) ^ 24

private lemma iter_eval_poly (P : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun x => P.eval x) = fun x => (Polynomial.derivative^[k] P).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    rw [Polynomial.deriv, Function.iterate_succ_apply']

private lemma iter_eval_zero_poly (P : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun x => P.eval x) 0 = (k.factorial : ℂ) * P.coeff k := by
  rw [iter_eval_poly]
  show Polynomial.eval 0 _ = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]

private lemma const_tluo {f : ℂ → ℂ} {s : Set ℂ} :
    TendstoLocallyUniformlyOn (fun (_ : ℕ) => f) f Filter.atTop s := by
  intro u hu x _
  exact ⟨Set.univ, Filter.univ_mem, Filter.Eventually.of_forall fun _ y _ => refl_mem_uniformity hu⟩

private lemma iter_eventually_eq {f g : ℂ → ℂ} (h : f =ᶠ[nhds 0] g) (k : ℕ) :
    iteratedDeriv k f =ᶠ[nhds 0] iteratedDeriv k g := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv

private lemma dvd_prod_sub_one_poly {ι : Type*} (a : Polynomial ℂ) (s : Finset ι)
    (f : ι → Polynomial ℂ) (h : ∀ i ∈ s, a ∣ f i - 1) :
    a ∣ (∏ i ∈ s, f i) - 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    have h1 := h i (Finset.mem_cons_self i s)
    have h2 := ih (fun j hj => h j (Finset.mem_cons_of_mem hj))
    have hsplit : f i * ∏ j ∈ s, f j - 1 = f i * ((∏ j ∈ s, f j) - 1) + (f i - 1) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) h1

private lemma truncPoly_coeff_stable (k N : ℕ) (h : k ≤ N) :
    (truncPoly N).coeff k = (truncPoly k).coeff k := by
  have hprod : ∏ i ∈ Finset.range N, (1 - (Polynomial.X : Polynomial ℂ) ^ (i + 1)) =
      (∏ i ∈ Finset.range k, (1 - (Polynomial.X : Polynomial ℂ) ^ (i + 1))) *
      (∏ i ∈ Finset.Ico k N, (1 - (Polynomial.X : Polynomial ℂ) ^ (i + 1))) := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
    congr 1
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdvd1 : (Polynomial.X : Polynomial ℂ) ^ (k + 1) ∣
      (∏ i ∈ Finset.Ico k N, (1 - (Polynomial.X : Polynomial ℂ) ^ (i + 1))) - 1 := by
    apply dvd_prod_sub_one_poly
    intro i hi
    have hik : k + 1 ≤ i + 1 := by
      simp only [Finset.mem_Ico] at hi
      omega
    rw [show (1 - (Polynomial.X : Polynomial ℂ) ^ (i + 1)) - 1 =
      -(Polynomial.X : Polynomial ℂ) ^ (i + 1) by ring, dvd_neg]
    exact pow_dvd_pow _ hik
  have hdvd24 : (Polynomial.X : Polynomial ℂ) ^ (k + 1) ∣
      (∏ i ∈ Finset.Ico k N, (1 - (Polynomial.X : Polynomial ℂ) ^ (i + 1))) ^ 24 - 1 := by
    refine dvd_trans hdvd1 ?_
    simpa [one_pow] using sub_dvd_pow_sub_pow
      (∏ i ∈ Finset.Ico k N, (1 - (Polynomial.X : Polynomial ℂ) ^ (i + 1))) 1 24
  obtain ⟨R, hR⟩ := hdvd24
  have hEq : (∏ i ∈ Finset.Ico k N, (1 - (Polynomial.X : Polynomial ℂ) ^ (i + 1))) ^ 24 =
      1 + (Polynomial.X : Polynomial ℂ) ^ (k + 1) * R := by
    linear_combination hR
  have htrunc : truncPoly N = truncPoly k +
      (Polynomial.X : Polynomial ℂ) ^ (k + 1) * (truncPoly k * R) := by
    unfold truncPoly
    rw [hprod, mul_pow, hEq]
    ring
  rw [htrunc, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
  simp

private lemma discriminant_qExpansion_coeff_eq_truncPoly (k : ℕ) :
    (qExpansion 1 ModularForm.discriminant).coeff k = (truncPoly k).coeff k := by
  let G : ℂ → ℂ := fun q => ∏' i, (1 - q ^ (i + 1))
  let F' : ℂ → ℂ := fun q => q * G q ^ 24
  have hG : ContinuousOn G (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have hP : TendstoLocallyUniformlyOn (fun N q => ∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) G
      Filter.atTop (Metric.ball (0 : ℂ) 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  have hpow : ∀ m : ℕ, TendstoLocallyUniformlyOn
      (fun N q => (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ m) (fun q => G q ^ m)
      Filter.atTop (Metric.ball (0 : ℂ) 1) := by
    intro m
    induction m with
    | zero => simpa using (const_tluo (f := fun _ => (1 : ℂ)))
    | succ m ih =>
      have := ih.mul₀ hP (hG.pow m) hG
      convert this using 1
      · ext N q; simp [pow_succ]
      · ext q; simp [pow_succ]
  have hF : TendstoLocallyUniformlyOn (fun N q => (truncPoly N).eval q) F' Filter.atTop
      (Metric.ball (0 : ℂ) 1) := by
    have := (const_tluo (f := fun q : ℂ => q)).mul₀ (hpow 24) continuousOn_id (hG.pow 24)
    convert this using 1
    · ext N q; simp [truncPoly, Polynomial.eval_prod]
    · ext q; simp [F']
  have hiter : ∀ j : ℕ, TendstoLocallyUniformlyOn
      (fun N => iteratedDeriv j (fun q => (truncPoly N).eval q)) (iteratedDeriv j F')
      Filter.atTop (Metric.ball (0 : ℂ) 1) := by
    intro j
    induction j with
    | zero => simpa using hF
    | succ j ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (Filter.Eventually.of_forall fun N => by
        rw [iter_eval_poly]; exact (Polynomial.differentiable _).differentiableOn) Metric.isOpen_ball
  have hzero : iteratedDeriv k F' 0 = (k.factorial : ℂ) * (truncPoly k).coeff k := by
    have h1 := (hiter k).tendsto_at (Metric.mem_ball_self (one_pos : (0 : ℝ) < 1))
    have h2 : ∀ᶠ N in Filter.atTop, iteratedDeriv k (fun q => (truncPoly N).eval q) 0 =
        (k.factorial : ℂ) * (truncPoly k).coeff k := by
      filter_upwards [Filter.eventually_ge_atTop k] with N hN
      rw [iter_eval_zero_poly, truncPoly_coeff_stable k N hN]
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun N h => h.symm))
  have hcusp : UpperHalfPlane.cuspFunction 1 ModularForm.discriminant =ᶠ[nhds 0] F' := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (one_pos : (0 : ℝ) < 1))]
      with q hq
    rw [ModularForm.discriminant_cuspFunction_eqOn hq]
    simp only [F', G]
    rw [(ModularForm.multipliable_one_sub_pow (by simpa using hq)).tprod_pow]
  rw [UpperHalfPlane.qExpansion_coeff, (iter_eventually_eq hcusp k).eq_of_nhds, hzero, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

private lemma coeff_pow_mod_X_pow {n k : ℕ} (P Q : Polynomial ℂ) (hk : k < n)
    (h : (Polynomial.X : Polynomial ℂ) ^ n ∣ P - Q) (m : ℕ) :
    (P ^ m).coeff k = (Q ^ m).coeff k := by
  have hdvd : (Polynomial.X : Polynomial ℂ) ^ n ∣ P ^ m - Q ^ m :=
    dvd_trans h (sub_dvd_pow_sub_pow P Q m)
  obtain ⟨R, hR⟩ := hdvd
  have hEq : P ^ m = Q ^ m + (Polynomial.X : Polynomial ℂ) ^ n * R := by linear_combination hR
  rw [hEq, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_neg (by omega), add_zero]

private lemma coeff_two_discriminant :
    (qExpansion 1 ModularForm.discriminant).coeff 2 = (-24 : ℂ) := by
  rw [discriminant_qExpansion_coeff_eq_truncPoly 2]
  have h1 : truncPoly 2 = Polynomial.X * ((1 - Polynomial.X) * (1 - Polynomial.X ^ 2)) ^ 24 := by
    simp [truncPoly, Finset.prod_range_succ]
  rw [h1, Polynomial.coeff_X_mul]
  have hmod : (((1 - (Polynomial.X : Polynomial ℂ)) * (1 - Polynomial.X ^ 2)) ^ 24).coeff 1 =
      ((1 - (Polynomial.X : Polynomial ℂ)) ^ 24).coeff 1 := by
    apply coeff_pow_mod_X_pow (n := 2) _ _ (by omega)
    refine ⟨-(1 - (Polynomial.X : Polynomial ℂ)), ?_⟩
    ring
  rw [hmod, show (1 - (Polynomial.X : Polynomial ℂ)) = (-Polynomial.X + 1) by ring, add_pow]
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
  · simp [Polynomial.coeff_X]
  · intro b _ hb
    have hterm : (-Polynomial.X : Polynomial ℂ) ^ b * 1 ^ (24 - b) * (Nat.choose 24 b : Polynomial ℂ) =
        Polynomial.C ((-1 : ℂ) ^ b * (Nat.choose 24 b : ℂ)) * Polynomial.X ^ b := by
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Polynomial.C_mul, Polynomial.C_pow,
        Polynomial.C_neg, Polynomial.C_1, Polynomial.C_eq_natCast]
      ring
    rw [hterm, Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hb)]
  · intro hmem; simp at hmem

private lemma coeff_three_discriminant :
    (qExpansion 1 ModularForm.discriminant).coeff 3 = (252 : ℂ) := by
  rw [discriminant_qExpansion_coeff_eq_truncPoly 3]
  have h1 : truncPoly 3 =
      Polynomial.X * ((1 - Polynomial.X) * (1 - Polynomial.X ^ 2) * (1 - Polynomial.X ^ 3)) ^ 24 := by
    simp [truncPoly, Finset.prod_range_succ]
  rw [h1, Polynomial.coeff_X_mul]
  have hmod : (((1 - (Polynomial.X : Polynomial ℂ)) * (1 - Polynomial.X ^ 2) *
      (1 - Polynomial.X ^ 3)) ^ 24).coeff 2 =
      ((1 - (Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2) ^ 24).coeff 2 := by
    apply coeff_pow_mod_X_pow (n := 3) _ _ (by omega)
    refine ⟨Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3, ?_⟩
    ring
  rw [hmod]
  have hbin : (1 - (Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2) ^ 24 =
      ∑ k ∈ Finset.range 25, (-(Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2) ^ k *
        (Nat.choose 24 k : Polynomial ℂ) := by
    rw [show (1 - (Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2) =
      (-(Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one]
  rw [hbin, Polynomial.finsetSum_coeff]
  have hge3 : ∀ k ∈ Finset.range 25, 3 ≤ k →
      ((-(Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2) ^ k *
        (Nat.choose 24 k : Polynomial ℂ)).coeff 2 = 0 := by
    intro k _ hk
    have hdvd : (Polynomial.X : Polynomial ℂ) ^ 3 ∣
        (-(Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2) ^ k *
          (Nat.choose 24 k : Polynomial ℂ) := by
      have hX : (Polynomial.X : Polynomial ℂ) ∣ -(Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2 :=
        ⟨-1 - Polynomial.X, by ring⟩
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ hk) (pow_dvd_pow_of_dvd hX k)) _
    obtain ⟨R, hR⟩ := hdvd
    rw [hR, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  have hsplit : Finset.range 25 = Finset.range 3 ∪ Finset.Ico 3 25 := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
  have hzero : ∑ k ∈ Finset.Ico 3 25,
      ((-(Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2) ^ k *
        (Nat.choose 24 k : Polynomial ℂ)).coeff 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk => hge3 k (by
      simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega) (by
      simp only [Finset.mem_Ico] at hk; omega)
  rw [hzero, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : (((-(Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2) ^ 0 *
      (Nat.choose 24 0 : Polynomial ℂ)).coeff 2) = 0 := by
    simp [Polynomial.coeff_one]
  have hc1 : (((-(Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2) ^ 1 *
      (Nat.choose 24 1 : Polynomial ℂ)).coeff 2) = -24 := by
    have hEq : (-(Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2) ^ 1 *
        (Nat.choose 24 1 : Polynomial ℂ) =
        Polynomial.C (-24 : ℂ) * Polynomial.X + Polynomial.C (-24 : ℂ) * Polynomial.X ^ 2 := by
      simp [Nat.choose, Polynomial.C_ofNat]; ring
    rw [hEq, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    norm_num
  have hc2 : (((-(Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2) ^ 2 *
      (Nat.choose 24 2 : Polynomial ℂ)).coeff 2) = 276 := by
    have hEq : (-(Polynomial.X : Polynomial ℂ) - Polynomial.X ^ 2) ^ 2 *
        (Nat.choose 24 2 : Polynomial ℂ) =
        Polynomial.C (276 : ℂ) * Polynomial.X ^ 2 + Polynomial.C (552 : ℂ) * Polynomial.X ^ 3 +
        Polynomial.C (276 : ℂ) * Polynomial.X ^ 4 := by
      have hch : Nat.choose 24 2 = 276 := by decide
      rw [hch]
      simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
      ring
    rw [hEq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    norm_num
  rw [hc0, hc1, hc2]
  norm_num

private lemma growth_of_real_bound {p : ℕ} (hp : Nat.Prime p) {t : ℝ}
    (ht : (qExpansion 1 ModularForm.discriminant).coeff p = (t : ℂ))
    (hdisc : t ^ 2 ≤ 4 * (p : ℝ) ^ 11)
    {r : ℝ} (hr : (p : ℝ) ^ ((11 : ℝ) / 2) < r) :
    ∃ C : ℝ, ∀ k : ℕ, ‖(qExpansion 1 ModularForm.discriminant).coeff (p ^ k)‖ ≤ C * r ^ k := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set R0 : ℝ := (p : ℝ) ^ ((11 : ℝ) / 2)
  have hR0_pos : 0 < R0 := Real.rpow_pos_of_pos hp_pos _
  have hR0_sq : R0 ^ 2 = (p : ℝ) ^ 11 := by
    dsimp [R0]
    rw [← Real.rpow_mul_natCast hp_pos.le]
    norm_num
  set y : ℝ := Real.sqrt (4 * (p : ℝ) ^ 11 - t ^ 2) / 2
  have hy_sq : (t / 2) ^ 2 + y ^ 2 = (p : ℝ) ^ 11 := by
    dsimp [y]
    rw [div_pow, div_pow, Real.sq_sqrt (by linarith)]
    ring
  set α : ℂ := ⟨t / 2, y⟩
  set β : ℂ := ⟨t / 2, -y⟩
  have hsum : α + β = (qExpansion 1 ModularForm.discriminant).coeff p := by
    rw [ht]
    apply Complex.ext <;> simp [α, β]
  have hprod : α * β = (p : ℂ) ^ 11 := by
    apply Complex.ext
    · simp only [α, β, Complex.mul_re, mul_neg, sub_neg_eq_add]
      have hre : ((p : ℂ) ^ 11).re = (p : ℝ) ^ 11 := by
        rw [show (p : ℂ) ^ 11 = (((p : ℝ) ^ 11 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      rw [hre]
      linarith [sq (t / 2), sq y, hy_sq]
    · simp only [α, β, Complex.mul_im]
      have him : ((p : ℂ) ^ 11).im = 0 := by
        rw [show (p : ℂ) ^ 11 = (((p : ℝ) ^ 11 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
      rw [him]
      ring
  have hnorm_α : ‖α‖ = R0 := by
    have hsq : ‖α‖ ^ 2 = R0 ^ 2 := by
      rw [hR0_sq, Complex.sq_norm]
      simpa [α, Complex.normSq_apply, sq] using hy_sq
    nlinarith [norm_nonneg α, hR0_pos]
  have hnorm_β : ‖β‖ = R0 := by
    have hsq : ‖β‖ ^ 2 = R0 ^ 2 := by
      rw [hR0_sq, Complex.sq_norm]
      simpa [β, Complex.normSq_apply, sq] using hy_sq
    nlinarith [norm_nonneg β, hR0_pos]
  have hexp : ∀ k : ℕ,
      (qExpansion 1 ModularForm.discriminant).coeff (p ^ k) =
        ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [ModularForm.discriminant_qExpansion_coeff_one]
      | 1 =>
        rw [pow_one, ← hsum, Finset.sum_range_succ, Finset.sum_range_one]
        simp [add_comm]
      | m + 2 =>
        rw [discriminant_hecke_rec p hp m, ← hsum, ← hprod, ih (m + 1) (by omega), ih m (by omega)]
        have h1 : α * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
            ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        have h2 : β * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
            β ^ (m + 2) + α * β * ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) := by
          rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum]
          simp only [pow_zero, one_mul, Nat.sub_zero]
          rw [add_comm]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hexp_sub : m + 1 - (j + 1) = m - j := by omega
            rw [hexp_sub]
            ring
        have h3 : ∑ j ∈ Finset.range (m + 3), α ^ j * β ^ (m + 2 - j) =
            β ^ (m + 2) + ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 1 - j) := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, one_mul, Nat.sub_zero, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hexp_sub : m + 2 - (j + 1) = m + 1 - j := by omega
          rw [hexp_sub]
        rw [add_mul, h1, h2, h3]
        ring
  set δ : ℝ := (r - R0) / R0
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hr) hR0_pos
  have hratio : r / R0 = 1 + δ := by
    dsimp [δ]
    field_simp [hR0_pos.ne']
    ring
  refine ⟨1 + 1 / δ, fun k => ?_⟩
  have hnorm_sum : ‖(qExpansion 1 ModularForm.discriminant).coeff (p ^ k)‖ ≤
      ((k : ℝ) + 1) * R0 ^ k := by
    rw [hexp k]
    calc ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖
        ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (k + 1), R0 ^ k := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow, hnorm_α, hnorm_β, ← pow_add, Nat.add_sub_of_le hjk]
      _ = ((k : ℝ) + 1) * R0 ^ k := by simp
  have hbern : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) k
  have hk_le : (k : ℝ) + 1 ≤ (1 + 1 / δ) * (1 + δ) ^ k := by
    have h1 : (k : ℝ) + 1 ≤ (1 + 1 / δ) * (1 + (k : ℝ) * δ) := by
      have hmul : (1 / δ) * ((k : ℝ) * δ) = (k : ℝ) := by field_simp [hδ_pos.ne']
      nlinarith [div_pos one_pos hδ_pos, Nat.cast_nonneg (α := ℝ) k]
    exact h1.trans (mul_le_mul_of_nonneg_left hbern (by positivity))
  have hrpow : (1 + δ) ^ k * R0 ^ k = r ^ k := by
    rw [← hratio, div_pow, div_mul_cancel₀ _ (pow_ne_zero k hR0_pos.ne')]
  calc ‖(qExpansion 1 ModularForm.discriminant).coeff (p ^ k)‖
      ≤ ((k : ℝ) + 1) * R0 ^ k := hnorm_sum
    _ ≤ ((1 + 1 / δ) * (1 + δ) ^ k) * R0 ^ k :=
        mul_le_mul_of_nonneg_right hk_le (pow_nonneg hR0_pos.le k)
    _ = (1 + 1 / δ) * r ^ k := by rw [mul_assoc, hrpow]

end HeckeSmallPrimes

theorem main : H1 → H2 → H3 → OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2.H2 := by
  intro hSing hTrace hWeil p hp r hr
  have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
  by_cases hp2 : p = 2
  · subst hp2
    exact growth_of_real_bound hp' (t := -24) (by simpa using coeff_two_discriminant)
      (by norm_num) hr
  · by_cases hp3 : p = 3
    · subst hp3
      exact growth_of_real_bound hp' (t := 252) (by simpa using coeff_three_discriminant)
        (by norm_num) hr
    · have hp5 : 5 ≤ p := by
        have h2le : 2 ≤ p := hp'.two_le
        have hp4 : p ≠ 4 := by
          rintro rfl
          exact absurd hp' (by decide)
        omega
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.pos
      have hp5_R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      have hR0_pos : 0 < (p : ℝ) ^ ((11 : ℝ) / 2) := Real.rpow_pos_of_pos hp_pos _
      have hr_pos : 0 < r := lt_trans hR0_pos hr
      have hp5_lt_r : (p : ℝ) ^ 5 < r := by
        have h1 : (p : ℝ) ^ 5 ≤ (p : ℝ) ^ ((11 : ℝ) / 2) := by
          rw [show (p : ℝ) ^ 5 = (p : ℝ) ^ ((5 : ℝ)) by norm_cast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact lt_of_le_of_lt h1 hr
      have hpr_ge : (p : ℝ) ^ 6 ≤ (p : ℝ) * r := by
        have : (p : ℝ) ^ 6 = (p : ℝ) * (p : ℝ) ^ 5 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hp5_lt_r.le hp_pos.le
      have hr_ge_one : (1 : ℝ) ≤ r := by
        have : (1 : ℝ) ≤ (p : ℝ) ^ 5 := one_le_pow₀ (by linarith)
        linarith
      obtain ⟨C0, hC0⟩ := hWeil p hp hp5 r hr
      set C1 : ℝ := max C0 0
      have hC1_nonneg : 0 ≤ C1 := le_max_right C0 0
      set B : ℝ := 2 * (C1 + 90) + 1
      have hB_pos : 0 < B := by dsimp [B]; linarith
      have hd_bound : ∀ m : ℕ,
          ‖(qExpansion 1 ModularForm.discriminant).coeff (p ^ (m + 1)) -
            (if m = 0 then 0 else (p : ℂ) ^ 11 *
              (qExpansion 1 ModularForm.discriminant).coeff (p ^ (m - 1)))‖ ≤
            B * r ^ (m + 1) := by
        intro m
        have : Fact p.Prime := ⟨hp'⟩
        let K : Type := GaloisField p (m + 1)
        let : Fintype K := Fintype.ofFinite K
        have hcard : Fintype.card K = p ^ (m + 1) := by
          rw [← Nat.card_eq_fintype_card]
          exact GaloisField.card p (m + 1) (Nat.succ_ne_zero m)
        let := Classical.decEq K
        set q : ℤ := (p ^ (m + 1) : ℤ)
        set f : K × K → ℤ := fun AB =>
          let a : ℤ := q -
            (((Finset.univ : Finset (K × K)).filter
              (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + AB.1 * xy.1 + AB.2)).card : ℤ)
          a ^ 10 - 9 * q * a ^ 8 + 28 * q ^ 2 * a ^ 6 - 35 * q ^ 3 * a ^ 4 +
            15 * q ^ 4 * a ^ 2 - q ^ 5
        set Ssing : ℤ := ∑ AB ∈ (Finset.univ : Finset (K × K)).filter
            (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 = 0), f AB
        set Wsmooth : ℤ := ∑ AB ∈ (Finset.univ : Finset (K × K)).filter
            (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 ≠ 0), f AB
        set Wall : ℤ := ∑ AB : K × K, f AB
        have hsplit : Ssing + Wsmooth = Wall := by
          simpa [Ssing, Wsmooth, Wall] using
            Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (K × K))
              (fun AB : K × K => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 = 0) f
        have hSsing_eq : Ssing = -q ^ 5 +
            (q - 1) * (1 - 9 * q + 28 * q ^ 2 - 35 * q ^ 3 + 15 * q ^ 4 - q ^ 5) :=
          hSing p hp hp5 m K hcard
        have hWsmooth_eq : (Wsmooth : ℂ) = -(((p ^ (m + 1) : ℂ) - 1) *
            ((qExpansion 1 ModularForm.discriminant).coeff (p ^ (m + 1)) -
              (if m = 0 then 0 else (p : ℂ) ^ 11 *
                (qExpansion 1 ModularForm.discriminant).coeff (p ^ (m - 1))) + 1)) :=
          hTrace p hp hp5 m K hcard
        have hWall_le : |(Wall : ℝ)| ≤ C1 * ((p : ℝ) * r) ^ (m + 1) := by
          have h0 : |(Wall : ℝ)| ≤ C0 * ((p : ℝ) * r) ^ (m + 1) := hC0 m K hcard
          exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left C0 0)
            (pow_nonneg (mul_nonneg hp_pos.le hr_pos.le) _))
        set qR : ℝ := (p : ℝ) ^ (m + 1)
        have hqR_cast : (q : ℝ) = qR := by dsimp [q, qR]; push_cast; rfl
        have hqR_ge5 : (5 : ℝ) ≤ qR := by
          dsimp [qR]
          calc (5 : ℝ) ≤ (p : ℝ) := hp5_R
            _ = (p : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ (Nat.zero_le m))
        have hqR_pos : 0 < qR := by linarith
        have hSsing_le : |(Ssing : ℝ)| ≤ 90 * qR ^ 6 := by
          have hcast : (Ssing : ℝ) = -qR ^ 5 +
              (qR - 1) * (1 - 9 * qR + 28 * qR ^ 2 - 35 * qR ^ 3 + 15 * qR ^ 4 - qR ^ 5) := by
            rw [hSsing_eq]
            push_cast [hqR_cast]
            ring
          rw [hcast]
          have hq1 : (1 : ℝ) ≤ qR := by linarith
          have hq2 : qR ≤ qR ^ 2 := by nlinarith
          have hq3 : qR ^ 2 ≤ qR ^ 3 := by nlinarith
          have hq4 : qR ^ 3 ≤ qR ^ 4 := by nlinarith
          have hq5 : qR ^ 4 ≤ qR ^ 5 := by nlinarith
          have hq6 : qR ^ 5 ≤ qR ^ 6 := by nlinarith
          have hpoly : |1 - 9 * qR + 28 * qR ^ 2 - 35 * qR ^ 3 + 15 * qR ^ 4 - qR ^ 5| ≤
              89 * qR ^ 5 := by
            rw [abs_le]
            constructor <;> nlinarith
          have hprod_le : |(qR - 1) * (1 - 9 * qR + 28 * qR ^ 2 - 35 * qR ^ 3 + 15 * qR ^ 4 - qR ^ 5)| ≤
              89 * qR ^ 6 := by
            rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ qR - 1)]
            calc (qR - 1) * |1 - 9 * qR + 28 * qR ^ 2 - 35 * qR ^ 3 + 15 * qR ^ 4 - qR ^ 5|
                ≤ qR * (89 * qR ^ 5) := by nlinarith [abs_nonneg (1 - 9 * qR + 28 * qR ^ 2 - 35 * qR ^ 3 + 15 * qR ^ 4 - qR ^ 5)]
              _ = 89 * qR ^ 6 := by ring
          calc |-qR ^ 5 + (qR - 1) * (1 - 9 * qR + 28 * qR ^ 2 - 35 * qR ^ 3 + 15 * qR ^ 4 - qR ^ 5)|
              ≤ |-qR ^ 5| + |(qR - 1) * (1 - 9 * qR + 28 * qR ^ 2 - 35 * qR ^ 3 + 15 * qR ^ 4 - qR ^ 5)| :=
                abs_add_le _ _
            _ ≤ qR ^ 5 + 89 * qR ^ 6 := by
                rw [abs_neg, abs_of_nonneg (pow_nonneg hqR_pos.le 5)]
                linarith
            _ ≤ 90 * qR ^ 6 := by linarith
        have hq6_le : qR ^ 6 ≤ ((p : ℝ) * r) ^ (m + 1) := by
          dsimp [qR]
          rw [← pow_mul, mul_comm (m + 1) 6, pow_mul]
          exact pow_le_pow_left₀ (by positivity) hpr_ge (m + 1)
        have hWsmooth_le : |(Wsmooth : ℝ)| ≤ (C1 + 90) * ((p : ℝ) * r) ^ (m + 1) := by
          have hsub : (Wsmooth : ℝ) = (Wall : ℝ) - (Ssing : ℝ) := by
            have : Wsmooth = Wall - Ssing := by omega
            exact_mod_cast this
          rw [hsub]
          calc |(Wall : ℝ) - (Ssing : ℝ)|
              ≤ |(Wall : ℝ)| + |(Ssing : ℝ)| := abs_sub _ _
            _ ≤ C1 * ((p : ℝ) * r) ^ (m + 1) + 90 * qR ^ 6 := add_le_add hWall_le hSsing_le
            _ ≤ C1 * ((p : ℝ) * r) ^ (m + 1) + 90 * ((p : ℝ) * r) ^ (m + 1) := by linarith
            _ = (C1 + 90) * ((p : ℝ) * r) ^ (m + 1) := by ring
        set d : ℂ := (qExpansion 1 ModularForm.discriminant).coeff (p ^ (m + 1)) -
            (if m = 0 then 0 else (p : ℂ) ^ 11 *
              (qExpansion 1 ModularForm.discriminant).coeff (p ^ (m - 1)))
        have hnorm_W : ‖(Wsmooth : ℂ)‖ = (qR - 1) * ‖d + 1‖ := by
          rw [hWsmooth_eq, norm_neg, norm_mul]
          congr 1
          have hcast : ((p ^ (m + 1) : ℂ) - 1) = ((qR - 1 : ℝ) : ℂ) := by
            dsimp [qR]; push_cast; rfl
          rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        have hnorm_W_eq : ‖(Wsmooth : ℂ)‖ = |(Wsmooth : ℝ)| := by
          rw [Complex.norm_intCast]
        have hq_half : qR / 2 ≤ qR - 1 := by linarith
        have hmul_le : (qR / 2) * ‖d + 1‖ ≤ (C1 + 90) * (qR * r ^ (m + 1)) := by
          have h1 : (qR / 2) * ‖d + 1‖ ≤ (qR - 1) * ‖d + 1‖ :=
            mul_le_mul_of_nonneg_right hq_half (norm_nonneg _)
          have h2 : ((p : ℝ) * r) ^ (m + 1) = qR * r ^ (m + 1) := by
            dsimp [qR]; rw [mul_pow]
          rw [h2] at hWsmooth_le
          linarith [h1, hnorm_W, hnorm_W_eq, hWsmooth_le]
        have hd1_le : ‖d + 1‖ ≤ 2 * (C1 + 90) * r ^ (m + 1) := by
          have hq_pos2 : 0 < qR / 2 := by linarith
          nlinarith
        have htri : ‖d‖ ≤ ‖d + 1‖ + 1 := by
          have hsub := norm_sub_le (d + 1) (1 : ℂ)
          simpa [add_sub_cancel_right] using hsub
        have hone_le : (1 : ℝ) ≤ r ^ (m + 1) := one_le_pow₀ hr_ge_one
        dsimp [B]
        linarith
      have hR0_sq : ((p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 = (p : ℝ) ^ 11 := by
        rw [← Real.rpow_mul_natCast hp_pos.le]
        norm_num
      have hp11_lt_r2 : (p : ℝ) ^ 11 < r ^ 2 := by
        nlinarith [hR0_sq, hR0_pos, hr]
      set ρ : ℝ := (p : ℝ) ^ 11 / r ^ 2
      have hρ_lt : ρ < 1 := (div_lt_one (pow_pos hr_pos 2)).mpr hp11_lt_r2
      have hρ_nonneg : 0 ≤ ρ := div_nonneg (pow_nonneg hp_pos.le 11) (pow_nonneg hr_pos.le 2)
      set M : ℝ := max 1 (B / (1 - ρ))
      have hM_ge_one : 1 ≤ M := le_max_left _ _
      have hM_ge_B : B / (1 - ρ) ≤ M := le_max_right _ _
      have hM_rec : M * ρ + B ≤ M := by
        have h1 : B ≤ M * (1 - ρ) := (div_le_iff₀ (sub_pos.mpr hρ_lt)).mp hM_ge_B
        linarith
      refine ⟨M, fun k => ?_⟩
      induction k using Nat.strong_induction_on with
      | h k ih =>
        match k with
        | 0 =>
          simp [ModularForm.discriminant_qExpansion_coeff_one, hM_ge_one]
        | 1 =>
          have h0 : ‖(qExpansion 1 ModularForm.discriminant).coeff p‖ ≤ B * r := by
            simpa using hd_bound 0
          have hB_le_M : B ≤ M := by
            have : B ≤ B / (1 - ρ) := by
              rw [le_div_iff₀ (sub_pos.mpr hρ_lt)]
              nlinarith
            exact this.trans hM_ge_B
          rw [pow_one, pow_one]
          exact h0.trans (mul_le_mul_of_nonneg_right hB_le_M hr_pos.le)
        | j + 2 =>
          have hstep : ‖(qExpansion 1 ModularForm.discriminant).coeff (p ^ (j + 2)) -
              (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (p ^ j)‖ ≤
              B * r ^ (j + 2) := by
            simpa using hd_bound (j + 1)
          have hrec_le : ‖(qExpansion 1 ModularForm.discriminant).coeff (p ^ (j + 2))‖ ≤
              (p : ℝ) ^ 11 * ‖(qExpansion 1 ModularForm.discriminant).coeff (p ^ j)‖ +
                B * r ^ (j + 2) := by
            set a2 := (qExpansion 1 ModularForm.discriminant).coeff (p ^ (j + 2))
            set a0 := (qExpansion 1 ModularForm.discriminant).coeff (p ^ j)
            have htri := norm_add_le (a2 - (p : ℂ) ^ 11 * a0) ((p : ℂ) ^ 11 * a0)
            rw [sub_add_cancel] at htri
            have hnorm_p : ‖(p : ℂ) ^ 11 * a0‖ = (p : ℝ) ^ 11 * ‖a0‖ := by
              rw [norm_mul, norm_pow, Complex.norm_natCast]
            rw [hnorm_p] at htri
            linarith [htri, hstep]
          have hih := ih j (by omega)
          have hr_split : (p : ℝ) ^ 11 * (M * r ^ j) = (M * ρ) * r ^ (j + 2) := by
            dsimp [ρ]
            have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
            have : r ^ (j + 2) = r ^ j * r ^ 2 := by ring
            rw [this]
            field_simp [hr2]
          calc ‖(qExpansion 1 ModularForm.discriminant).coeff (p ^ (j + 2))‖
              ≤ (p : ℝ) ^ 11 * ‖(qExpansion 1 ModularForm.discriminant).coeff (p ^ j)‖ +
                  B * r ^ (j + 2) := hrec_le
            _ ≤ (p : ℝ) ^ 11 * (M * r ^ j) + B * r ^ (j + 2) := by
                gcongr
            _ = (M * ρ + B) * r ^ (j + 2) := by rw [hr_split]; ring
            _ ≤ M * r ^ (j + 2) := mul_le_mul_of_nonneg_right hM_rec (pow_nonneg hr_pos.le _)

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1
