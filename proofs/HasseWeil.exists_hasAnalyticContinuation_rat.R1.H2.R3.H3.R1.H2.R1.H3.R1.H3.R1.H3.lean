import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30380e0dd86a6c936e84e3e18d49b35bc87eed35/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H2.R1.H1.lean

/-!
# Comparing one sign at a prime dividing the level exactly once

Remove coefficients divisible by the other primes of the level. The
resulting difference is supported on multiples of p, so applying U gives
a form at a level prime to p. Its Hecke identity either recovers a
dilation at this lower level or gives an eigenvalue of absolute value
p + 1. The first possibility contradicts the dilation identity obtained
from Bézout. The second propagates a positive maximum of the invariant
norm towards the cusp, contradicting decay.
-/

namespace GeneralLevel

section PartUp

/-
# The U operator on weight-two cusp forms

When p divides N, the matrices with rows (1,i), (0,p) are permuted
modulo left multiplication by Γ₀(N) under its right action.
The sum of their weight-two translates has coefficients a(pn).
-/
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup
noncomputable section
namespace HasseWeilUp

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
variable {p N : ℕ} [NeZero p]

def Dq (i : Fin p) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (i.val : ℚ); 0, (p : ℚ)]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

def D (i : Fin p) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Dq i)

lemma matrixD (i : Fin p) : (D i).val = !![1, (i.val : ℝ); 0, (p : ℝ)] := by
  ext a b
  rw [D, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![1, (i.val : ℚ); 0, (p : ℚ)] a b) = _
  fin_cases a <;> fin_cases b <;> simp

lemma detD (i : Fin p) : ((D i).det.val : ℝ) = (p : ℝ) := by
  change (D i).val.det = _
  rw [matrixD]
  simp [Matrix.det_fin_two]

lemma actD (i : Fin p) (z : ℍ) : ((D i • z : ℍ) : ℂ) = ((z : ℂ) + i.val) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, matrixD]

lemma slashD (f : ℍ → ℂ) (i : Fin p) (z : ℍ) :
    (f ∣[(2 : ℤ)] D i) z = f (D i • z) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixD, Nat.cast_pos, NeZero.pos p]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

def U (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ := ∑ i : Fin p, f ∣[(2 : ℤ)] D i

lemma zero [NeZero N] (f : CuspForm (G N) 2) {c : OnePoint ℝ} (hc : IsCusp c (G N)) :
    c.IsZeroAt (U p f) 2 := by
  have aux (i : Fin p) : c.IsZeroAt ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) 2 := by
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    exact ⟨Dq i • x, OnePoint.map_smul (Rat.castHom ℝ) (Dq i) x⟩
  unfold U
  induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact CuspFormClass.zero_at_cusps (0 : CuspForm (G N) 2) hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (aux i).add ih

lemma permute (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hpN : p ∣ N) :
    ∃ e : Fin p → Fin p, Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G N, D i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * D (e i) := by
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hA
  have hc' : (c : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr <|
      dvd_trans (by exact_mod_cast hpN : (p : ℤ) ∣ (N : ℤ))
        ((ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc)
  have had : (a : ZMod p) * d = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod p)) hd
    simpa [hc'] using h
  let e : Fin p → Fin p := fun i =>
    ⟨(((b : ZMod p) + i.val * d) * d).val, ZMod.val_lt _⟩
  have he (i : Fin p) : ((e i).val : ZMod p) = ((b : ZMod p) + i.val * d) * d :=
    ZMod.natCast_zmod_val _
  have hrel (i : Fin p) : (a : ZMod p) * (e i).val = b + (i.val : ZMod p) * d := by
    rw [he, mul_left_comm, had, mul_one]
  refine ⟨e, Finite.injective_iff_bijective.mp ?_, ?_⟩
  · intro i j hij
    have h := hrel i
    rw [hij, hrel j] at h
    have h' := congrArg (fun x : ZMod p => (a : ZMod p) * x) (add_left_cancel h)
    have heq : (j.val : ZMod p) = i.val := by
      rwa [mul_left_comm, had, mul_one, mul_left_comm, had, mul_one] at h'
    exact Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq.symm) i.isLt j.isLt)
  · intro i
    let x : ℤ := i.val
    let y : ℤ := (e i).val
    have divis : (p : ℤ) ∣ b + x*d - (a+x*c)*y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [x, y, hc', hrel]
    obtain ⟨t, ht⟩ := divis
    let B : SL(2, ℤ) := ⟨!![a+x*c, t; (p : ℤ)*c, d-c*y], by
      simp [Matrix.det_fin_two]
      linear_combination hd + c * ht⟩
    have hB : B ∈ Gamma0 N := by
      rw [Gamma0_mem]
      change (((p : ℤ) * c : ℤ) : ZMod N) = 0
      simp [hc]
    refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
    have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
    dsimp [x, y, a, b, c, d] at ht'
    push_cast at ht'
    apply GeneralLinearGroup.ext
    intro r s
    simp only [GeneralLinearGroup.coe_mul, matrixD, Matrix.mul_apply, Fin.sum_univ_two]
    have cast (C : SL(2, ℤ)) (u v : Fin 2) :
        (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
    simp only [cast]
    fin_cases r <;> fin_cases s <;> simp [B, a,c,d,x,y] <;>
      first | ring1 | linear_combination ht'

lemma invariant (f : CuspForm (G N) 2) (hpN : p ∣ N) (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (U p f) ∣[(2 : ℤ)] γ = U p f := by
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨e, he, h⟩ := permute A hA hpN
  unfold U
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hAB⟩ := h i
  rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

def up [NeZero N] (f : CuspForm (G N) 2) (hpN : p ∣ N) : CuspForm (G N) 2 where
  toFun := U p f
  slash_action_eq' := invariant f hpN
  holo' := MDifferentiable.sum (t := (Finset.univ : Finset (Fin p))) (fun i _ => (CuspFormClass.holo f).slash 2 (D i))
  zero_at_cusps' hc := zero f hc


open Function.Periodic

lemma q_act (i : Fin p) (z : ℍ) :
    qParam 1 ((D i • z : ℍ) : ℂ) = qParam 1 ((z : ℂ) / p) *
      Complex.exp (2 * Real.pi * Complex.I / p) ^ i.val := by
  rw [← Complex.exp_nat_mul]
  simp only [qParam, actD, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  ring

lemma q_pow (z : ℍ) : qParam 1 ((z : ℂ) / p) ^ p = qParam 1 z := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  field_simp

lemma sum_q (z : ℍ) (m : ℕ) (a : ℂ) :
    (∑ i : Fin p, a * qParam 1 ((D i • z : ℍ) : ℂ) ^ m / p) =
      if p ∣ m then a * qParam 1 ((z : ℂ) / p) ^ m else 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have pow (i : Fin p) : qParam 1 ((D i • z : ℍ) : ℂ) ^ m =
      qParam 1 ((z : ℂ) / p) ^ m * (ζ ^ m) ^ i.val := by
    rw [q_act, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [pow, ← mul_assoc]
  rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (ζ ^ m)^i)]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).mpr h]
    simp
  · rw [geom_sum_eq (mt (hζ.pow_eq_one_iff_dvd m).mp h), ← pow_mul, Nat.mul_comm, pow_mul,
      hζ.pow_eq_one]
    simp

lemma coeff [NeZero N] (f : CuspForm (G N) 2) (hpN : p ∣ N) (n : ℕ) :
    (qExpansion 1 (up f hpN)).coeff n = (qExpansion 1 f).coeff (p*n) := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique (c := fun n => (qExpansion 1 f).coeff (p*n))
    (f := up f hpN) (by norm_num : (0 : ℝ) < 1) period _ n
  intro z
  have S := hasSum_sum (s := Finset.univ) (fun (i : Fin p) _ =>
    (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (D i • z)).div_const (p : ℂ))
  simp_rw [sum_q] at S
  have hi : Function.Injective (fun m : ℕ => p*m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  have S' := (hi.hasSum_iff (f := fun m : ℕ => if p ∣ m then
    (qExpansion 1 f).coeff m * qParam 1 ((z : ℂ) / p) ^ m else 0)
    (by intro m hm; exact if_neg (fun h => hm (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩)))).mpr S
  change HasSum _ ((U p f) z)
  simp only [U, Finset.sum_apply, slashD]
  simpa only [Function.comp_def, dvd_mul_right, if_true, pow_mul, q_pow, smul_eq_mul] using S'

theorem stability :
  ∀ N : ℕ, 0 < N → Squarefree N → ∀ p : ℕ, p.Prime → p ∣ N →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 g).coeff n =
        (UpperHalfPlane.qExpansion 1 f).coeff (p * n) := by
  intro N hN _ p hp hpN f
  let : NeZero N := ⟨hN.ne'⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨up f hpN, coeff f hpN⟩

end HasseWeilUp
end
end PartUp

section LiftPrime

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup Function.Periodic
open HasseWeilUp
noncomputable section
namespace WeakModularity
open scoped Classical
variable {N p : ℕ} [NeZero N] [NeZero p]

def Vq (p : ℕ) [NeZero p] : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

def V (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Vq p)

lemma matrixV (p : ℕ) [NeZero p] : (V p).val = !![(p : ℝ), 0; 0, 1] := by
  ext a b
  rw [V, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![(p : ℚ), 0; 0, 1] a b) = _
  fin_cases a <;> fin_cases b <;> simp

lemma detV (p : ℕ) [NeZero p] : ((V p).det.val : ℝ) = (p : ℝ) := by
  change (V p).val.det = _
  rw [matrixV]
  simp [Matrix.det_fin_two]

lemma actV (p : ℕ) [NeZero p] (z : ℍ) : ((V p • z : ℍ) : ℂ) = p * (z : ℂ) := by
  have hd : 0 < (V p).det.val := by rw [detV]; exact_mod_cast NeZero.pos p
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, matrixV]

lemma slashV (p : ℕ) [NeZero p] (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] V p) z = f (V p • z) * p := by
  have hd : 0 < (V p).det.val := by rw [detV]; exact_mod_cast NeZero.pos p
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixV, Nat.cast_pos, NeZero.pos p]

omit [NeZero N] in
lemma conjV (A : SL(2, ℤ)) (hA : A ∈ Gamma0 (p*N)) :
    ∃ B ∈ G N, V p * Matrix.SpecialLinearGroup.mapGL ℝ A = B * V p := by
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod (p*N)) = 0 := Gamma0_mem.mp hA
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c (p*N)).mp hc
  push_cast at ht
  let B : SL(2, ℤ) := ⟨!![a, p * b; N * t, d], by
    simp [Matrix.det_fin_two]
    rw [ht] at hd
    linear_combination hd⟩
  have hB : B ∈ Gamma0 N := by
    rw [Gamma0_mem]
    change (((N : ℤ) * t : ℤ) : ZMod N) = 0
    simp
  refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
  have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
  dsimp [c] at ht'
  push_cast at ht'
  apply GeneralLinearGroup.ext
  intro r s
  simp only [GeneralLinearGroup.coe_mul, matrixV, Matrix.mul_apply, Fin.sum_univ_two]
  have cast (C : SL(2, ℤ)) (u v : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
  simp only [cast]
  fin_cases r <;> fin_cases s <;> simp [B,a,b,d,ht'] <;> ring

def old (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p*N)) 2 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨A,hA,rfl⟩
    apply SlashInvariantFormClass.slash_action_eq f
    refine ⟨A, Gamma0_mem.mpr ?_, rfl⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr
      ((show (N : ℤ) ∣ ((p*N : ℕ) : ℤ) by simp).trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (p*N)).mp (Gamma0_mem.mp hA)))
  holo' := CuspFormClass.holo f
  zero_at_cusps' := by
    intro c hc
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

def shifted (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p*N)) 2 where
  toFun := (f : ℍ → ℂ) ∣[(2 : ℤ)] V p
  slash_action_eq' := by
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨B,hB,e⟩ := conjV A hA
    rw [← SlashAction.slash_mul, e, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f B hB]
  holo' := (CuspFormClass.holo f).slash 2 (V p)
  zero_at_cusps' := by
    intro c hc
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    exact ⟨Vq p • x, OnePoint.map_smul (Rat.castHom ℝ) (Vq p) x⟩

lemma shifted_coeff (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) (m : ℕ) :
    (qExpansion 1 (shifted p f)).coeff m =
    if p ∣ m then (qExpansion 1 f).coeff (m/p) * p else 0 := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have period' : (1 : ℝ) ∈ (G (p*N)).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique
    (c := fun n => if p ∣ n then (qExpansion 1 f).coeff (n/p) * p else 0)
    (f := shifted p f) (by norm_num : (0 : ℝ) < 1) period' _ m
  intro z
  have hi : Function.Injective (fun n : ℕ => p*n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  apply (hi.hasSum_iff (by
    intro n hn
    have h : ¬ p ∣ n := fun h => hn (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩)
    simp [h])).mp
  have hq : qParam 1 ((V p • z : ℍ) : ℂ) = qParam 1 z ^ p := by
    simp only [qParam, actV, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    ring
  change HasSum _ (((f : ℍ → ℂ) ∣[(2 : ℤ)] V p) z)
  rw [slashV]
  simpa only [Function.comp_def, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (NeZero.pos p),
    pow_mul, hq, smul_eq_mul, mul_right_comm _ (p : ℂ)] using
      (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (V p • z)).mul_right (p : ℂ)

end WeakModularity
end
end LiftPrime

section Block2
/- The good-prime Hecke representatives are permuted under the right action of Γ₀(N). -/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
noncomputable section
namespace GoodCosets

variable {p N : ℕ} [NeZero p]

def E (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

lemma matrixE (p : ℕ) [NeZero p] : (E p).val = !![(p : ℝ), 0; 0, 1] := rfl

def Dext : Option (Fin p) → GL (Fin 2) ℝ
  | some i => D i
  | none => E p

section Slopes
variable [Fact p.Prime]

private def slope (x y : ZMod p) : Option (Fin p) :=
  if x = 0 then none else some ⟨(y / x).val, ZMod.val_lt _⟩

private lemma slope_none {x y : ZMod p} (h : slope x y = none) : x = 0 := by
  by_contra hn
  simp [slope, hn] at h

private lemma slope_some {x y : ZMod p} {j : Fin p} (h : slope x y = some j) :
    y = x * j.val := by
  by_cases hn : x = 0
  · simp [slope, hn] at h
  · simp only [slope, if_neg hn, Option.some.injEq] at h
    subst j
    rw [ZMod.natCast_zmod_val]
    field_simp

private lemma cross {x y z w : ZMod p} (h : slope x y = slope z w) :
    x * w - y * z = 0 := by
  cases hj : slope z w with
  | none => rw [slope_none (h.trans hj), slope_none hj]; ring
  | some j => rw [slope_some (h.trans hj), slope_some hj]; ring

private lemma inj (a b c d : ZMod p) (hd : a*d-b*c=1) :
    Function.Injective (fun i : Option (Fin p) => match i with
      | none => slope c d
      | some k => slope (a + (k.val : ZMod p)*c) (b + (k.val : ZMod p)*d)) := by
  have neq (i : Fin p) : slope (a + (i.val : ZMod p)*c) (b + (i.val : ZMod p)*d) ≠ slope c d := by
    intro h
    have h' := cross h
    have : (1 : ZMod p) = 0 := by linear_combination h' - hd
    exact one_ne_zero this
  intro i j
  cases i <;> cases j
  · simp
  · intro h; exact (neq _ h.symm).elim
  · intro h; exact (neq _ h).elim
  · rename_i i j
    change slope (a + (i.val : ZMod p)*c) (b + (i.val : ZMod p)*d) = slope (a + (j.val : ZMod p)*c) (b + (j.val : ZMod p)*d) → _
    intro h
    have h' := cross h
    have eq : (i.val : ZMod p) = j.val := by
      linear_combination ((j.val : ZMod p) - i.val) * hd - h'
    exact congrArg some (Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) i.isLt j.isLt))

end Slopes

theorem permute_good (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∃ e : Option (Fin p) → Option (Fin p), Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G N, Dext i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * Dext (e i) := by
  let : Fact p.Prime := ⟨hp⟩
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hA
  let e : Option (Fin p) → Option (Fin p) := fun i => match i with
    | none => slope (c : ZMod p) d
    | some k => slope ((a : ZMod p) + (k.val : ZMod p)*c) (b + (k.val : ZMod p)*d)
  have detp : (a : ZMod p) * d - b * c = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hd
  have cast (C : SL(2, ℤ)) (u v : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
  refine ⟨e, Finite.injective_iff_bijective.mp (inj (p := p) a b c d detp), ?_⟩
  intro i
  cases hi : e i with
  | none =>
    cases i with
    | none =>
      change slope (c : ZMod p) d = none at hi
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp (slope_none hi)
      have tn : (N : ℤ) ∣ t := by
        have hcop : IsCoprime (N : ℤ) (p : ℤ) := by
          exact (hp.coprime_iff_not_dvd.mpr hpN).symm.isCoprime
        apply hcop.dvd_of_dvd_mul_left
        rw [← ht]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc
      let B : SL(2, ℤ) := ⟨!![a, p*b; t, d], by
        simp [Matrix.det_fin_two]
        linear_combination hd + b * ht⟩
      have hB : B ∈ Gamma0 N := by
        apply Gamma0_mem.mpr
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd t N).mpr tn
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,a,b,d] <;> first | ring1 | linear_combination ht'
    | some i =>
      let x : ℤ := i.val
      change slope ((a : ZMod p) + (i.val : ZMod p)*(c : ZMod p)) ((b : ZMod p) + (i.val : ZMod p)*(d : ZMod p)) = none at hi
      have divis : (p : ℤ) ∣ a + x*c := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [x] using slope_none hi
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![t, b+x*d; c, p*d], by
        simp [Matrix.det_fin_two]
        linear_combination hd - d * ht⟩
      have hB : B ∈ Gamma0 N := Gamma0_mem.mpr hc
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [x,a,c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,b,c,d,x] <;> first | ring1 | linear_combination ht'
  | some j =>
    let y : ℤ := j.val
    cases i with
    | none =>
      change slope (c : ZMod p) d = some j at hi
      have divis : (p : ℤ) ∣ d-c*y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [y] using sub_eq_zero.mpr (slope_some hi)
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![p*a, b-a*y; c, t], by
        simp [Matrix.det_fin_two]
        linear_combination hd - a * ht⟩
      have hB : B ∈ Gamma0 N := Gamma0_mem.mpr hc
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [y,d,c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,a,b,c,y] <;> first | ring1 | linear_combination ht'
    | some i =>
      let x : ℤ := i.val
      change slope ((a : ZMod p) + (i.val : ZMod p)*(c : ZMod p)) ((b : ZMod p) + (i.val : ZMod p)*(d : ZMod p)) = some j at hi
      have divis : (p : ℤ) ∣ b+x*d - (a+x*c)*y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [x,y] using sub_eq_zero.mpr (slope_some hi)
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![a+x*c, t; (p : ℤ)*c, d-c*y], by
        simp [Matrix.det_fin_two]
        linear_combination hd + c * ht⟩
      have hB : B ∈ Gamma0 N := by
        rw [Gamma0_mem]
        change (((p : ℤ) * c : ℤ) : ZMod N) = 0
        simp [hc]
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [x,y,a,b,c,d] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,a,c,d,x,y] <;> first | ring1 | linear_combination ht'

end GoodCosets
end
end Block2

section Block3
/-
# The good-prime Hecke operator on weight-two cusp forms

At a prime p not dividing N, the p translations and the diagonal matrix
(p,1) together permute modulo the left action of Γ₀(N). The sum of their
slashes is therefore invariant at N. We compute its expansion at the
auxiliary level pN, where the two summands are separately modular.
The level raising maps below are adapted from WeakModularity.
-/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup Function.Periodic
open HasseWeilUp GoodCosets
noncomputable section
namespace HasseHecke
open scoped Classical
variable {N p : ℕ} [NeZero N] [NeZero p]


open WeakModularity
lemma E_eq_V (p : ℕ) [NeZero p] : E p = V p := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [matrixE, matrixV]

def slashSum (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i : Option (Fin p), f ∣[(2 : ℤ)] Dext i

omit [NeZero N] in
lemma invariant (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N)
    (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (slashSum p f) ∣[(2 : ℤ)] γ = slashSum p f := by
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨e, he, h⟩ := permute_good A hA hp hpN
  unfold slashSum
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hAB⟩ := h i
  rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

def raised (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p*N)) 2 :=
  shifted p f + up (old p f) (dvd_mul_right p N)

lemma action (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) :
    (raised p f : ℍ → ℂ) = slashSum p f := by
  unfold slashSum
  rw [Fintype.sum_option]
  simp only [Dext, E_eq_V]
  rfl

def hecke (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N) : CuspForm (G N) 2 where
  toFun := raised p f
  slash_action_eq' := by
    intro γ hγ
    rw [action]
    exact invariant f hp hpN γ hγ
  holo' := CuspFormClass.holo (raised p f)
  zero_at_cusps' := by
    intro c hc
    apply CuspFormClass.zero_at_cusps (raised p f)
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

lemma coeff (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N) (n : ℕ) :
    (qExpansion 1 (hecke f hp hpN)).coeff n = (qExpansion 1 f).coeff (p*n) +
      if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0 := by
  have period : (1 : ℝ) ∈ (G (p*N)).strictPeriods := by simp [G]
  change (qExpansion 1 (raised p f)).coeff n = _
  rw [raised, FunLike.coe_add, ModularForm.qExpansion_add one_pos period, map_add,
    shifted_coeff, HasseWeilUp.coeff]
  rw [add_comm, mul_comm _ (p : ℂ)]
  rfl

theorem stability :
    ∀ N : ℕ, 0 < N → ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∀ f : CuspForm (G N) 2, ∃ g : CuspForm (G N) 2,
    ∀ n : ℕ, (qExpansion 1 g).coeff n = (qExpansion 1 f).coeff (p*n) +
      if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0 := by
  intro N hN p hp hpN f
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero N := ⟨hN.ne'⟩
  exact ⟨hecke f hp hpN, coeff f hp hpN⟩

end HasseHecke
end
end Block3

open scoped MatrixGroups UpperHalfPlane ModularForm Classical
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp WeakModularity
noncomputable section

private lemma scalar_act (p : ℕ) (hp : 0 < p) (f : ℍ → ℂ)
    (S : GL (Fin 2) ℝ) (hS : S.val = !![(p : ℝ), 0; 0, (p : ℝ)]) :
    f ∣[(2 : ℤ)] S = f := by
  have detS : S.det.val = (p : ℝ) * p := by
    change S.val.det = _
    rw [hS]
    simp [Matrix.det_fin_two]
  have pos : 0 < S.det.val := by rw [detS]; positivity
  have pn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  funext z
  have h : S • z = z := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos pos]
    simp [num, denom, hS, pn]
  rw [ModularForm.slash_apply, h]
  simp [σ, hS, denom, detS, abs_of_pos, Nat.cast_pos, hp]
  field_simp


section LevelDescent

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp WeakModularity

private lemma sd_T_mem (M : ℕ) (x : ℤ) : ModularGroup.T ^ x ∈ Gamma0 M := by
  simp [Gamma0_mem, ModularGroup.coe_T_zpow]

private lemma sd_entry (A : SL(2, ℤ)) (x y : ℤ) :
    (ModularGroup.T ^ x * A * ModularGroup.T ^ y) 0 1 =
      (A 0 0 + x*A 1 0)*y + (A 0 1 + x*A 1 1) := by
  simp [SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

private lemma sd_translate {p : ℕ} [NeZero p] (hp : p.Prime) (A : SL(2, ℤ)) :
    ∃ x y : ℤ, ((ModularGroup.T ^ x * A * ModularGroup.T ^ y) 0 1 : ZMod p) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := A 0 0
  let b : ZMod p := A 0 1
  let c : ZMod p := A 1 0
  let d : ZMod p := A 1 1
  have had : a*d - b*c = 1 := by
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using A.det_coe
    have hh := congrArg (fun t : ℤ => (t : ZMod p)) hdet
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one] using hh
  obtain ⟨x, hx⟩ : ∃ x : ZMod p, a + x*c ≠ 0 := by
    by_cases ha : a = 0
    · have hc : c ≠ 0 := by
        intro hc
        rw [ha, hc, zero_mul, mul_zero, sub_zero] at had
        exact zero_ne_one had
      exact ⟨1, by simpa only [ha, one_mul, zero_add] using hc⟩
    · exact ⟨0, by simpa only [zero_mul, add_zero] using ha⟩
  let y := -(b + x*d) / (a + x*c)
  have hy : (a + x*c)*y + (b + x*d) = 0 := by
    rw [show (a + x*c)*y = -(b + x*d) from mul_div_cancel₀ _ hx, neg_add_cancel]
  refine ⟨x.val, y.val, ?_⟩
  rw [sd_entry]
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact hy

private lemma sd_conjugate {p N : ℕ} [NeZero p] (hd : p ∣ N)
    (A : SL(2, ℤ)) (hA : A ∈ Gamma0 (N / p)) (hb : (A 0 1 : ZMod p) = 0) :
    ∃ B ∈ G N, SpecialLinearGroup.mapGL ℝ A * V p = V p * B := by
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hdet : a*d - b*c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  let B : SL(2, ℤ) := ⟨!![a, t; (p : ℤ)*c, d], by
    simp [Matrix.det_fin_two]
    rw [ht] at hdet
    linear_combination hdet⟩
  have hB : B ∈ Gamma0 N := by
    have hc : ((N / p : ℕ) : ℤ) ∣ c :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd c (N / p)).mp (Gamma0_mem.mp hA)
    have hpc := mul_dvd_mul_left (p : ℤ) hc
    have hmul : (p : ℤ) * ((N / p : ℕ) : ℤ) = (N : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hd
    rw [hmul] at hpc
    rw [Gamma0_mem]
    change (((p : ℤ)*c : ℤ) : ZMod N) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hpc
  refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
  have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
  dsimp [b] at ht'
  push_cast at ht'
  apply GeneralLinearGroup.ext
  intro i j
  simp only [GeneralLinearGroup.coe_mul, matrixV, Matrix.mul_apply, Fin.sum_univ_two]
  have cast (C : SL(2, ℤ)) (u v : Fin 2) :
      (SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
  simp only [cast]
  fin_cases i <;> fin_cases j <;> simp [B, a, c, d, ht'] <;> ring

private lemma sd_cancel (B : GL (Fin 2) ℝ) {f g : ℍ → ℂ}
    (he : f ∣[(2 : ℤ)] B = g ∣[(2 : ℤ)] B) : f = g := by
  have ht := congrArg (fun u : ℍ → ℂ => u ∣[(2 : ℤ)] B⁻¹) he
  simpa only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] using ht

private lemma sd_invariant {p N : ℕ} [NeZero p] (hp : p.Prime) (hd : p ∣ N)
    (f h : CuspForm (G N) 2)
    (he : (h : ℍ → ℂ) = ((f : ℍ → ℂ) ∣[(2 : ℤ)] (V p)))
    (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G (N / p)) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := by
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨x, y, hxy⟩ := sd_translate hp A
  have hmem : ModularGroup.T ^ x * A * ModularGroup.T ^ y ∈ Gamma0 (N / p) :=
    (Gamma0 _).mul_mem ((Gamma0 _).mul_mem (sd_T_mem _ x) hA) (sd_T_mem _ y)
  obtain ⟨B, hB, hAB⟩ := sd_conjugate hd _ hmem hxy
  have hf : (f : ℍ → ℂ) ∣[(2 : ℤ)]
      SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ x * A * ModularGroup.T ^ y) = f := by
    apply sd_cancel (V p)
    rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul, ← he,
      SlashInvariantFormClass.slash_action_eq h B hB]
  have hT (z : ℤ) : (f : ℍ → ℂ) ∣[(2 : ℤ)]
      SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ z) = f :=
    SlashInvariantFormClass.slash_action_eq f _ ⟨_, sd_T_mem N z, rfl⟩
  rw [map_mul, map_mul, SlashAction.slash_mul, SlashAction.slash_mul, hT x] at hf
  apply sd_cancel (SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ y))
  rw [hf, hT y]

lemma sd_desc {p N : ℕ} [NeZero p] [NeZero N] (hp : p.Prime) (hd : p ∣ N)
    (f : CuspForm (G N) 2) (h : CuspForm (G N) 2)
    (he : (h : ℍ → ℂ) = ((f : ℍ → ℂ) ∣[(2 : ℤ)] (V p))) :
    ∃ g : CuspForm (G (N / p)) 2, (g : ℍ → ℂ) = (f : ℍ → ℂ) := by
  letI : NeZero (N / p) := ⟨by
    intro hz
    have hm := Nat.mul_div_cancel' hd
    rw [hz, mul_zero] at hm
    exact (NeZero.ne N) hm.symm⟩
  let g : CuspForm (G (N / p)) 2 := {
    toFun := f
    slash_action_eq' := sd_invariant hp hd f h he
    holo' := CuspFormClass.holo f
    zero_at_cusps' := by
      intro z hz
      apply CuspFormClass.zero_at_cusps f
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hz ⊢
      exact hz }
  exact ⟨g, rfl⟩

end LevelDescent

private lemma sd_vv {p N : ℕ} [NeZero p] [NeZero N] (hp : p.Prime)
    (hd : ¬ p ∣ N) (f h : CuspForm (G N) 2)
    (he : (h : ℍ → ℂ) = ((f : ℍ → ℂ) ∣[(2 : ℤ)] V p)) :
    ((h : ℍ → ℂ) ∣[(2 : ℤ)] V p) = (f : ℍ → ℂ) := by
  let x := p.gcdA N
  let y := -p.gcdB N
  have eq : (p : ℤ)*x - N*y = 1 := by
    have cop := hp.coprime_iff_not_dvd.mpr hd
    dsimp [x,y]
    rw [mul_neg, sub_neg_eq_add, ← Nat.gcd_eq_gcd_ab, cop.gcd_eq_one]
    norm_num
  let A : SL(2, ℤ) := ⟨!![(p : ℤ),y; N,x], by
    simp [Matrix.det_fin_two]
    linear_combination eq⟩
  let B : SL(2, ℤ) := ⟨!![(1 : ℤ),y; N,p*x], by
    simp [Matrix.det_fin_two]
    linear_combination eq⟩
  have memA : SpecialLinearGroup.mapGL ℝ A ∈ G N :=
    ⟨A, Gamma0_mem.mpr (by simp [A]), rfl⟩
  have memB : SpecialLinearGroup.mapGL ℝ B ∈ G N :=
    ⟨B, Gamma0_mem.mpr (by simp [B]), rfl⟩
  let S : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, (p : ℝ)]
    (by simp [Matrix.det_fin_two, hp.ne_zero])
  have hS : S.val = !![(p : ℝ), 0; 0, (p : ℝ)] := rfl
  have prod : V p * SpecialLinearGroup.mapGL ℝ B * V p =
      SpecialLinearGroup.mapGL ℝ A * S := by
    apply GeneralLinearGroup.ext
    intro i j
    have cast (C : SL(2, ℤ)) (u v : Fin 2) :
        (SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
    simp only [GeneralLinearGroup.coe_mul, matrixV, hS, Matrix.mul_apply, Fin.sum_univ_two, cast]
    fin_cases i <;> fin_cases j <;> simp [A,B] <;> ring
  calc
    _ = ((h : ℍ → ℂ) ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ B) ∣[(2 : ℤ)] V p := by
      rw [SlashInvariantFormClass.slash_action_eq h _ memB]
    _ = _ := by
      rw [he, ← SlashAction.slash_mul, ← SlashAction.slash_mul, ← mul_assoc, prod, SlashAction.slash_mul,
        SlashInvariantFormClass.slash_action_eq f _ memA, scalar_act p hp.pos _ S hS]

lemma sd_nonzero {p N : ℕ} [NeZero p] [NeZero N] (hp : p.Prime)
    (hd : ¬ p ∣ N) (f h : CuspForm (G N) 2)
    (he : (h : ℍ → ℂ) = ((f : ℍ → ℂ) ∣[(2 : ℤ)] V p)) :
    (qExpansion 1 f).coeff 1 = 0 := by
  have e : (shifted p h : ℍ → ℂ) = (f : ℍ → ℂ) := sd_vv hp hd f h he
  rw [← e, shifted_coeff, if_neg (mt Nat.eq_one_of_dvd_one hp.ne_one)]


section CuspMaximum

open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
open scoped MatrixGroups ModularForm UpperHalfPlane

/-- For each translate, truncate where the tail drops below the value at x.
Adjoining x ensures the compact set is nonempty, even for a low cutoff. -/
private lemma sup_on_translates (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (P : ℍ → ℂ) (hP : Continuous P)
    (hinv : ∀ g ∈ Γ, ∀ z : ℍ, ‖P (g • z)‖ = ‖P z‖)
    (hdecay : ∀ g : SL(2, ℤ), IsZeroAtImInfty (fun z : ℍ => P (g • z)))
    (x : ℍ) (hx : 0 < ‖P x‖) :
    ∃ w : ℍ, ∀ z : ℍ, ‖P z‖ ≤ ‖P w‖ := by
  classical
  letI : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  have hlocal (q : SL(2, ℤ) ⧸ Γ) :
      ∃ y : ℍ, ∀ z ∈ ModularGroup.fd, ‖P (q.out⁻¹ • z)‖ ≤ ‖P y‖ := by
    obtain ⟨Y, hY⟩ := isZeroAtImInfty_iff.mp (hdecay q.out⁻¹) ‖P x‖ hx
    have hc : Continuous (fun z : ℍ => q.out⁻¹ • z) := by
      simp only [ModularGroup.sl_moeb]
      exact continuous_const_smul _
    have hcompact :=
      ((ModularGroup.isCompact_truncatedFundamentalDomain Y).image hc).insert x
    obtain ⟨y, _, hy⟩ := hcompact.exists_isMaxOn (Set.insert_nonempty _ _) hP.norm.continuousOn
    refine ⟨y, fun z hz => ?_⟩
    rcases le_total z.im Y with hl | hl
    · exact isMaxOn_iff.mp hy _ (Or.inr ⟨z, ⟨hz, hl⟩, rfl⟩)
    · exact (hY z hl).trans (isMaxOn_iff.mp hy x (Set.mem_insert _ _))
  choose y hy using hlocal
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image Finset.univ
    (fun r => ‖P (y r)‖) Finset.univ_nonempty
  refine ⟨y q, fun z => ?_⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  have he := (hy (QuotientGroup.mk g) (g • z) hg).trans (hq _ (Finset.mem_univ _))
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Γ g
  rw [hh, _root_.mul_inv_rev, SemigroupAction.mul_smul, inv_smul_smul, hinv _ (Γ.inv_mem h.property)] at he
  exact he

open ConjAct Pointwise Matrix.SpecialLinearGroup in
private lemma sup_decay {N : ℕ} [NeZero N] (f : CuspForm (G N) 2) (g : SL(2, ℤ)) :
    IsZeroAtImInfty (fun z : ℍ => petersson 2 f f (g • z)) := by
  have hΓ : (toConjAct (g : GL (Fin 2) ℝ)⁻¹ • G N).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
      using! Subgroup.IsArithmetic.conj (G N) (mapGL ℚ g)⁻¹
  simp_rw [← UpperHalfPlane.petersson_slash_SL]
  exact (CuspFormClass.zero_at_infty (CuspForm.translate f g)).petersson_isZeroAtImInfty_left
    2 _ (CuspForm.translate f g)

/-- The invariant norm of a nonzero weight-two cusp form attains a positive maximum. -/
lemma sup_max {N : ℕ} [NeZero N] (f : CuspForm (G N) 2) (hf : ∃ z : ℍ, f z ≠ 0) :
    ∃ w : ℍ, 0 < w.im * ‖f w‖ ∧ ∀ z : ℍ, z.im * ‖f z‖ ≤ w.im * ‖f w‖ := by
  obtain ⟨x, hx⟩ := hf
  have hsq (z : ℍ) : ‖petersson 2 f f z‖ = (z.im * ‖f z‖)^2 := by
    rw [petersson, norm_mul, norm_mul, Complex.norm_conj, norm_zpow,
      Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]
    norm_num <;> ring
  have hx' : 0 < x.im * ‖f x‖ := mul_pos x.im_pos (norm_pos_iff.mpr hx)
  have hxP : 0 < ‖petersson 2 f f x‖ := by rw [hsq]; exact sq_pos_of_pos hx'
  have hcont : Continuous (petersson 2 f f) :=
    petersson_continuous 2 (ModularFormClass.continuous f) (ModularFormClass.continuous f)
  have hinv (g : SL(2, ℤ)) (hg : g ∈ Gamma0 N) (z : ℍ) :
      ‖petersson 2 f f (g • z)‖ = ‖petersson 2 f f z‖ := by
    have hmem : SpecialLinearGroup.mapGL ℝ g ∈ G N := ⟨g, hg, rfl⟩
    exact SlashInvariantFormClass.norm_petersson_smul (f := f) (f' := f) (τ := z) hmem
  obtain ⟨w, hw⟩ := sup_on_translates (Gamma0 N) (petersson 2 f f) hcont hinv (sup_decay f) x hxP
  have hmax (z : ℍ) : z.im * ‖f z‖ ≤ w.im * ‖f w‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg w.im_pos.le (norm_nonneg _))
    simpa only [hsq] using hw z
  exact ⟨w, hx'.trans_le (hmax x), hmax⟩

end CuspMaximum

-- On indices coprime to M it suffices to compare the two recurrences at primes
-- outside M, including the condition that switches off the second term.
private lemma sup_coprime_induction (N D M : ℕ) (a b : ℕ → ℂ)
    (ha : a 1 = 1) (hb : b 1 = 1)
    (ra : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      a (q*n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ)*a (n/q) else 0) = a q * a n)
    (rb : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      b (q*n) + (if q ∣ D then 0 else if q ∣ n then (q : ℂ)*b (n/q) else 0) = b q * b n)
    (he : ∀ q : ℕ, q.Prime → ¬ q ∣ M → a q = b q ∧ (q ∣ N ↔ q ∣ D)) :
    ∀ n : ℕ, 0 < n → n.Coprime M → a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hcop
    by_cases h1 : n = 1
    · subst n
      exact ha.trans hb.symm
    obtain ⟨q, hq, k, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hk : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
    have hlt : k < q*k := lt_mul_of_one_lt_left hk hq.one_lt
    obtain ⟨hqM, hkM⟩ := Nat.coprime_mul_iff_left.mp hcop
    obtain ⟨heq, hdvd⟩ := he q hq (hq.coprime_iff_not_dvd.mp hqM)
    have hA := ra q hq k hk
    have hB := rb q hq k hk
    simp only [heq, ih k hlt hk hkM, hdvd] at hA
    by_cases hqk : q ∣ k
    · have he' := ih (k/q) ((Nat.div_le_self k q).trans_lt hlt)
        (Nat.div_pos (Nat.le_of_dvd hk hqk) hq.pos)
        (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hqk) hkM)
      simp only [if_pos hqk, he'] at hA hB
      exact add_right_cancel (hA.trans hB.symm)
    · simp only [if_neg hqk] at hA hB
      exact add_right_cancel (hA.trans hB.symm)

lemma sup_seq (N : ℕ) (a b : ℕ → ℂ) (ha : a 1 = 1) (hb : b 1 = 1)
    (ra : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      a (q*n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ)*a (n/q) else 0) = a q * a n)
    (rb : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      b (q*n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ)*b (n/q) else 0) = b q * b n)
    (he : ∀ q : ℕ, q.Prime → a q = b q) :
    ∀ n : ℕ, 0 < n → a n = b n := by
  intro n hn
  exact sup_coprime_induction N N 1 a b ha hb ra rb
    (fun q hq _ => ⟨he q hq, Iff.rfl⟩) n hn (Nat.coprime_one_right n)

lemma sup_off (N D : ℕ) (hd : D ∣ N) (a b : ℕ → ℂ) (ha : a 1 = 1) (hb : b 1 = 1)
    (ra : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      a (q*n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ)*a (n/q) else 0) = a q * a n)
    (rb : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      b (q*n) + (if q ∣ D then 0 else if q ∣ n then (q : ℂ)*b (n/q) else 0) = b q * b n)
    (he : ∀ q : ℕ, q.Prime → ¬ q ∣ N → a q = b q) :
    ∀ n : ℕ, 0 < n → n.Coprime N → a n = b n := by
  apply sup_coprime_induction N D N a b ha hb ra rb
  intro q hq hqN
  exact ⟨he q hq hqN, fun h => (hqN h).elim, fun h => h.trans hd⟩

abbrev Frm (N : ℕ) := CuspForm (G N) 2

abbrev af {N : ℕ} (f : Frm N) (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

lemma af_smul {N : ℕ} [NeZero N] (c : ℂ) (f : Frm N) (n : ℕ) :
    af (c • f) n = c * af f n := by
  have h : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  unfold af
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h, PowerSeries.coeff_smul, smul_eq_mul]

lemma af_sub {N : ℕ} [NeZero N] (f g : Frm N) (n : ℕ) :
    af (f - g) n = af f n - af g n := by
  have h : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  unfold af
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos h, map_sub]

lemma af_eq {N M : ℕ} [NeZero N] [NeZero M] (f : Frm N) (g : Frm M)
    (he : ∀ n, 0 < n → af f n = af g n) : (f : ℍ → ℂ) = (g : ℍ → ℂ) := by
  have hf : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have hg : (1 : ℝ) ∈ (G M).strictPeriods := by simp [G]
  have eq : qExpansion 1 f = qExpansion 1 g := by
    ext n
    rcases n with _ | n
    · rw [CuspFormClass.qExpansion_coeff_zero f one_pos hf,
        CuspFormClass.qExpansion_coeff_zero g one_pos hg]
    · exact he _ (Nat.succ_pos _)
  funext z
  have s := ModularForm.hasSum_qExpansion f one_pos hf z
  rw [eq] at s
  exact s.unique (ModularForm.hasSum_qExpansion g one_pos hg z)

lemma af_V {N p : ℕ} [NeZero p] [NeZero N] (f g : Frm N)
    (e : ∀ n, 0 < n → af g n = if p ∣ n then (p : ℂ) * af f (n/p) else 0) :
    (g : ℍ → ℂ) = ((f : ℍ → ℂ) ∣[(2 : ℤ)] V p) := by
  change (g : ℍ → ℂ) = (shifted p f : ℍ → ℂ)
  refine af_eq g (shifted p f) fun n hn => ?_
  rw [e n hn]
  unfold af
  rw [shifted_coeff, mul_comm _ (p : ℂ)]

lemma af_up {N p : ℕ} [NeZero p] [NeZero N] (f : Frm N) (hd : p ∣ N) (n : ℕ) :
    af (up f hd) n = af f (p*n) := HasseWeilUp.coeff _ hd n

lemma af_T {N p : ℕ} [NeZero p] [NeZero N] (f : Frm N) (hp : p.Prime)
    (hd : ¬ p ∣ N) (n : ℕ) :
    af (HasseHecke.hecke f hp hd) n =
      af f (p*n) + (if p ∣ n then (p : ℂ) * af f (n/p) else 0) :=
  HasseHecke.coeff f hp hd n

private lemma sd_max_next {p N : ℕ} [NeZero p] [NeZero N] (hp : p.Prime)
    (hd : ¬ p ∣ N) (f : Frm N) (c : ℂ) (hc : ‖c‖ = (p : ℝ)+1)
    (he : (HasseHecke.hecke f hp hd : ℍ → ℂ) = c • (f : ℍ → ℂ))
    (w : ℍ) (hw : ∀ z : ℍ, z.im * ‖f z‖ ≤ w.im * ‖f w‖) :
    (V p • w : ℍ).im * ‖f (V p • w)‖ = w.im * ‖f w‖ := by
  have hv : (V p • w : ℍ).im = (p : ℝ) * w.im := by
    simpa using congrArg Complex.im (actV p w)
  have hd' (i : Fin p) : (D i • w : ℍ).im = w.im / p := by
    have e := congrArg Complex.im (actD i w)
    simpa [Complex.div_natCast_im] using e
  have bound (i : Fin p) : w.im * ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) w‖ ≤ w.im * ‖f w‖ := by
    rw [slashD, norm_div, Complex.norm_natCast, ← mul_div_assoc, mul_div_right_comm,
      ← hd']
    exact hw _
  have hU : w.im * ‖U p f w‖ ≤ p * (w.im * ‖f w‖) := by
    rw [U, Finset.sum_apply]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) w.im_pos.le).trans ?_
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  have h1 := congrFun he w
  change ((f : ℍ → ℂ) ∣[(2 : ℤ)] V p) w + U p f w = c * f w at h1
  have he' := mul_le_mul_of_nonneg_left (norm_add_le
    (((f : ℍ → ℂ) ∣[(2 : ℤ)] V p) w) (U p f w)) w.im_pos.le
  rw [h1, norm_mul, hc, slashV, norm_mul, Complex.norm_natCast] at he'
  refine le_antisymm (hw _) ?_
  rw [hv]
  linarith only [he', hU]

lemma sd_no_extreme {p N : ℕ} [NeZero p] [NeZero N] (hp : p.Prime)
    (hd : ¬ p ∣ N) (f : Frm N) (c : ℂ) (hc : c^2 = ((p : ℂ)+1)^2)
    (hf : af f 1 ≠ 0) (he : ∀ n, 0 < n → af (HasseHecke.hecke f hp hd) n = c * af f n) : False := by
  have hnorm : ‖c‖ = (p : ℝ)+1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with h | h
    · rw [h, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    · rw [h, norm_neg, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  have hfunc : (HasseHecke.hecke f hp hd : ℍ → ℂ) = c • (f : ℍ → ℂ) := by
    change _ = ((c • f : Frm N) : ℍ → ℂ)
    apply af_eq
    intro n hn
    rw [af_smul, he n hn]
  have hn : ∃ z : ℍ, f z ≠ 0 := by
    by_contra! h
    have h0 : (f : ℍ → ℂ) = 0 := funext h
    apply hf
    unfold af
    rw [h0, UpperHalfPlane.qExpansion_zero, map_zero]
  obtain ⟨w,hw,hm⟩ := sup_max f hn
  let A := w.im * ‖f w‖
  have hstep (n : ℕ) : ∃ z : ℍ, z.im = (p : ℝ)^n * w.im ∧ z.im * ‖f z‖ = A := by
    induction n with
    | zero => exact ⟨w,by simp,rfl⟩
    | succ n ih =>
      obtain ⟨z,hz,hz'⟩ := ih
      have hmax : ∀ v : ℍ, v.im * ‖f v‖ ≤ z.im * ‖f z‖ := fun v => (hm v).trans_eq hz'.symm
      refine ⟨V p • z, ?_, (sd_max_next hp hd f c hnorm hfunc z hmax).trans hz'⟩
      have hv : (V p • z : ℍ).im = (p : ℝ) * z.im := by
        simpa using congrArg Complex.im (actV p z)
      rw [hv, hz, pow_succ', mul_assoc]
  have hdecay : IsZeroAtImInfty (petersson 2 f f) := by
    simpa only [one_smul] using sup_decay f 1
  obtain ⟨Y,hY⟩ := isZeroAtImInfty_iff.mp hdecay (A^2/2) (by exact div_pos (sq_pos_of_pos hw) (by norm_num))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Y/w.im) (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt)
  obtain ⟨z,hz,hz'⟩ := hstep n
  have hy := hY z (by rw [hz]; exact ((div_lt_iff₀ w.im_pos).mp hn).le)
  have hsq : ‖petersson 2 f f z‖ = (z.im * ‖f z‖)^2 := by
    rw [petersson, norm_mul, norm_mul, Complex.norm_conj, norm_zpow,
      Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]
    norm_num <;> ring
  rw [hsq,hz'] at hy
  linarith only [hy, show 0 < A^2 from sq_pos_of_pos hw]

def sd_lift {N D : ℕ} [NeZero N] [NeZero D] (hd : D ∣ N)
    (f : Frm D) : Frm N where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨A,hA,rfl⟩
    apply SlashInvariantFormClass.slash_action_eq f
    refine ⟨A, Gamma0_mem.mpr ?_, rfl⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mpr
      ((Int.natCast_dvd_natCast.mpr hd).trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (Gamma0_mem.mp hA)))
  holo' := CuspFormClass.holo f
  zero_at_cusps' := by
    intro c hc
    apply CuspFormClass.zero_at_cusps f
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

private lemma sd_prime_cut {N q : ℕ} [NeZero N] [NeZero q] (hd : q ∣ N)
    (f : Frm N) : ∃ g : Frm (q*N), ∀ n : ℕ, af g n = if q ∣ n then 0 else af f n := by
  refine ⟨old q f - (q : ℂ)⁻¹ • shifted q (up f hd), fun n => ?_⟩
  rw [af_sub, af_smul]
  have ho : af (old q f) n = af f n := rfl
  rw [ho]
  have sh : af (shifted q (up f hd)) n =
      if q ∣ n then af (up f hd) (n/q) * (q : ℂ) else 0 := shifted_coeff _ _ _
  rw [sh, af_up]
  split_ifs with h
  · rw [Nat.mul_div_cancel' h, mul_comm _ (q : ℂ), inv_mul_cancel_left₀
        (show (q : ℂ) ≠ 0 by exact_mod_cast NeZero.ne q), sub_self]
  · simp

lemma sd_cut {N : ℕ} [NeZero N] (f : Frm N) (B : ℕ) (hd : B ∣ N) :
    ∃ g : Frm (B*N), ∀ n : ℕ, af g n = if n.Coprime B then af f n else 0 := by
  induction B using Nat.strong_induction_on with
  | h B ih =>
    by_cases h1 : B = 1
    · subst B
      rw [one_mul]
      exact ⟨f,fun n => by rw [if_pos (Nat.coprime_one_right n)]⟩
    obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨b,rfl⟩ := hdiv
    have hb : 0 < b := Nat.pos_of_dvd_of_pos ((dvd_mul_left b q).trans hd) (NeZero.pos N)
    obtain ⟨u,hu⟩ := ih b (lt_mul_of_one_lt_left hb hq.one_lt) ((dvd_mul_left b q).trans hd)
    letI : NeZero b := ⟨hb.ne'⟩
    letI : NeZero q := ⟨hq.ne_zero⟩
    obtain ⟨g,hg⟩ := sd_prime_cut (dvd_mul_of_dvd_right ((dvd_mul_right q b).trans hd) b) u
    rw [mul_assoc]
    refine ⟨g, fun n => ?_⟩
    rw [hg,hu]
    have he : n.Coprime (q*b) ↔ ¬ q ∣ n ∧ n.Coprime b := by
      rw [Nat.coprime_mul_iff_right, show n.Coprime q ↔ q.Coprime n from Nat.coprime_comm,
        hq.coprime_iff_not_dvd]
    by_cases e : q ∣ n <;> simp [he,e]

lemma sd_cut_rec (a : ℕ → ℂ) (B p D : ℕ) (hp : p.Coprime B)
    (c : ℂ) (hr : ∀ n : ℕ, 0 < n →
      a (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ)*a (n/p) else 0) = c * a n)
    (b : ℕ → ℂ) (hb : ∀ n : ℕ, b n = if n.Coprime B then a n else 0)
    (n : ℕ) (hn : 0 < n) :
    b (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ)*b (n/p) else 0) = c * b n := by
  have hpn : (p*n).Coprime B ↔ n.Coprime B := by
    rw [Nat.coprime_mul_iff_left, and_iff_right hp]
  have hdiv (hd : p ∣ n) : (n/p).Coprime B ↔ n.Coprime B := by
    conv_rhs => rw [← Nat.mul_div_cancel' hd]
    rw [Nat.coprime_mul_iff_left, and_iff_right hp]
  rw [hb,hb (n/p),hb n]
  by_cases h : n.Coprime B
  · have e := hr n hn
    by_cases d : p ∣ n
    · simpa only [if_pos (hpn.mpr h),if_pos ((hdiv d).mpr h),if_pos h,if_pos d] using e
    · simpa only [if_pos (hpn.mpr h),if_pos h,if_neg d] using e
  · by_cases d : p ∣ n
    · simp [hpn, hdiv d,h]
    · simp [hpn,h,d]

/-- If only multiples of p occur, the U-series descends one level. -/
lemma sd_diff {p N : ℕ} [NeZero p] [NeZero N] (hp : p.Prime) (hd : p ∣ N)
    (f g : Frm N) (hoff : ∀ n, 0 < n → ¬ p ∣ n → af f n = af g n) :
    ∃ h : Frm (N/p), ∀ n, af h n = af f (p*n) - af g (p*n) := by
  let u := up (f-g) hd
  have hu (n : ℕ) : af u n = af f (p*n) - af g (p*n) := by
    dsimp only [u]
    rw [af_up, af_sub]
  have he : (((p : ℂ) • (f-g) : Frm N) : ℍ → ℂ) = ((u : ℍ → ℂ) ∣[(2 : ℤ)] V p) := by
    apply af_V
    intro n hn
    rw [af_smul, af_sub]
    by_cases h : p ∣ n
    · rw [if_pos h,hu,Nat.mul_div_cancel' h]
    · rw [if_neg h,hoff n hn h,sub_self,mul_zero]
  obtain ⟨h,hh⟩ := sd_desc hp hd u _ he
  refine ⟨h,fun n => ?_⟩
  rw [← hu n]
  unfold af
  rw [hh]

private lemma sd_no_unshifted {p N : ℕ} [NeZero p] [NeZero N] (hp : p.Prime)
    (hd : ¬ p ∣ N) (f : Frm N) (α : ℂ) (hone : af f 1 = 1)
    (he : ∀ n, 0 < n → af f (p*n) = α * af f n) : False := by
  let g := HasseHecke.hecke f hp hd - α • f
  have e : (g : ℍ → ℂ) = ((f : ℍ → ℂ) ∣[(2 : ℤ)] V p) := by
    apply af_V
    intro n hn
    dsimp only [g]
    rw [af_sub, af_T, af_smul, he n hn, add_sub_cancel_left]
  exact one_ne_zero (hone.symm.trans (sd_nonzero hp hd f g e))

private lemma sd_case_bad {p N M : ℕ} [NeZero p] [NeZero N] [NeZero M]
    (hp : p.Prime) (hd : ¬ p ∣ M) (f g : Frm N) (h : Frm M) (α β : ℂ)
    (hα : α^2 = 1) (hf : ∀ n, 0 < n → af f (p*n) = α * af f n)
    (hg : ∀ n, 0 < n → af g (p*n) = β * af g n)
    (hh : ∀ n, af h n = af f (p*n) - af g (p*n))
    (h1 : af h 1 = α - β)
    (corr : ∀ n, 0 < n → (if p ∣ n then (p : ℂ)*af h (n/p) else 0) =
      (p : ℂ)*(af f n - af g n)) : α = β := by
  by_contra ne
  have hn : af h 1 ≠ 0 := by rw [h1]; exact sub_ne_zero.mpr ne
  let T := HasseHecke.hecke h hp hd
  let c := (p : ℂ) - α * β
  have hT (n : ℕ) (hpos : 0 < n) :
      af T n = (α + β)*af h n + c*(af f n - af g n) := by
    dsimp only [T,c]
    rw [af_T, corr n hpos, hh, hh, hf _ (Nat.mul_pos hp.pos hpos), hg _ (Nat.mul_pos hp.pos hpos),
      hf _ hpos, hg _ hpos]
    ring
  by_cases hc : c = 0
  · have he : α * β = (p : ℂ) := (sub_eq_zero.mp hc).symm
    have hb : β = α * p := by
      rw [← he, ← mul_assoc, ← pow_two, hα, one_mul]
    have heig : (α + β)^2 = ((p : ℂ)+1)^2 := by
      rw [hb]
      linear_combination ((p : ℂ)+1)^2 * hα
    apply sd_no_extreme hp hd h (α + β) heig hn
    intro n hh'
    simpa only [hc, zero_mul, add_zero] using hT n hh'
  · let k := ((p : ℂ) / c) • (T - (α + β) • h)
    have he : (k : ℍ → ℂ) = ((h : ℍ → ℂ) ∣[(2 : ℤ)] V p) := by
      apply af_V
      intro n hn'
      dsimp only [k]
      rw [af_smul, af_sub, af_smul, hT n hn', add_sub_cancel_left, corr n hn',
        ← mul_assoc, div_mul_cancel₀ _ hc]
    exact hn (sd_nonzero hp hd h k he)

private lemma sd_case_good {p N M : ℕ} [NeZero p] [NeZero N] [NeZero M]
    (hp : p.Prime) (hd : ¬ p ∣ M) (f g : Frm N) (h : Frm M) (α β : ℂ)
    (hα : α^2 = 1) (hf1 : af f 1 = 1)
    (hf : ∀ n, 0 < n → af f (p*n) = α * af f n)
    (hg : ∀ n, 0 < n →
      af g (p*n) + (if p ∣ n then (p : ℂ)*af g (n/p) else 0) = β * af g n)
    (hh : ∀ n, af h n = af f (p*n) - af g (p*n))
    (h1 : af h 1 = α - β)
    (corr : ∀ n, 0 < n → (if p ∣ n then (p : ℂ)*af h (n/p) else 0) =
      (p : ℂ)*(af f n - af g n)) : False := by
  let T := HasseHecke.hecke h hp hd
  let c := α^2 + p - α*β
  have hT (n : ℕ) (hpos : 0 < n) :
      af T n = β * af h n + c * af f n := by
    dsimp only [T,c]
    have rg := hg (p*n) (Nat.mul_pos hp.pos hpos)
    rw [if_pos (dvd_mul_right p n),Nat.mul_div_cancel_left _ hp.pos] at rg
    rw [af_T, corr n hpos, hh, hh, hf _ (Nat.mul_pos hp.pos hpos),hf _ hpos]
    linear_combination -rg
  by_cases hc : c = 0
  · have he : α * β = (p : ℂ) + 1 := by
      rw [← sub_eq_zero.mp hc, hα, add_comm]
    have hb : β^2 = ((p : ℂ)+1)^2 := by rw [← he,mul_pow,hα,one_mul]
    have hn : af h 1 ≠ 0 := by
      rw [h1]
      apply sub_ne_zero.mpr
      intro hz
      rw [← hz, ← pow_two, hα] at he
      have hpos : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      apply hpos
      linear_combination -he
    apply sd_no_extreme hp hd h β hb hn
    intro n hh'
    simpa only [hc, zero_mul, add_zero] using hT n hh'
  · let u := c⁻¹ • (T - β • h)
    have hu (n : ℕ) (hn : 0 < n) : af u n = af f n := by
      dsimp only [u]
      rw [af_smul, af_sub, af_smul, hT n hn, add_sub_cancel_left, inv_mul_cancel_left₀ hc]
    refine sd_no_unshifted hp hd u α ((hu 1 one_pos).trans hf1) ?_
    intro n hn
    rw [hu _ (Nat.mul_pos hp.pos hn), hu _ hn, hf _ hn]

private lemma sd_compare {p N D : ℕ} [NeZero p] [NeZero N]
    (hp : p.Prime) (hd : p ∣ N) (hex : ¬ p^2 ∣ N) (f g : Frm N) (α β : ℂ)
    (hα : α^2 = 1) (hf1 : af f 1 = 1) (hfp : af f p = α) (hgp : af g p = β)
    (hf : ∀ n, 0 < n → af f (p*n) = α * af f n)
    (hg : ∀ n, 0 < n →
      af g (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ)*af g (n/p) else 0) =
        β * af g n)
    (hoff : ∀ n, 0 < n → ¬ p ∣ n → af f n = af g n) :
    p ∣ D ∧ α = β := by
  let M := N/p
  letI : NeZero M := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hd) hp.pos).ne'⟩
  have hfree : ¬ p ∣ M := by
    intro h
    have hd' := Nat.mul_dvd_mul_left p h
    rw [show p*M = N from Nat.mul_div_cancel' hd, ← pow_two] at hd'
    exact hex hd'
  obtain ⟨h,hh⟩ := sd_diff hp hd f g hoff
  have h1 : af h 1 = α - β := by rw [hh, mul_one, hfp,hgp]
  have corr (n : ℕ) (hn : 0 < n) :
      (if p ∣ n then (p : ℂ)*af h (n/p) else 0) = (p : ℂ)*(af f n - af g n) := by
    by_cases d : p ∣ n
    · rw [if_pos d, hh, Nat.mul_div_cancel' d]
    · rw [if_neg d,hoff n hn d,sub_self,mul_zero]
  by_cases d : p ∣ D
  · have rec' (n : ℕ) (hn : 0 < n) : af g (p*n) = β * af g n := by
      simpa only [if_pos d,add_zero] using hg n hn
    exact ⟨d,sd_case_bad hp hfree f g h α β hα hf rec' hh h1 corr⟩
  · exfalso
    apply sd_case_good hp hfree f g h α β hα hf1 hf _ hh h1 corr
    intro n hn
    simpa only [if_neg d] using hg n hn

theorem rigidity : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro N D hN hD hd f g a b ha hb ra rb he p hp hpN hsq hα
  letI : NeZero N := ⟨hN.ne'⟩
  letI : NeZero D := ⟨hD.ne'⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let B := N/p
  have hdB : B ∣ N := Nat.div_dvd_of_dvd hpN
  letI : NeZero B := ⟨(Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos).ne'⟩
  have hBN : p*B = N := Nat.mul_div_cancel' hpN
  have hc : p.Coprime B := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hd' := Nat.mul_dvd_mul_left p h
    rw [hBN,← pow_two] at hd'
    exact hsq hd'
  have hex : ¬ p^2 ∣ B*N := fun h => hsq ((hc.pow_left 2).dvd_of_dvd_mul_left h)
  have hoff := sup_off N D hd a b ha hb ra rb he
  obtain ⟨F,hF⟩ := sd_cut f B hdB
  obtain ⟨G,hG⟩ := sd_cut (sd_lift hd g) B hdB
  have hF' (n : ℕ) : af F n = if n.Coprime B then a n else 0 := hF n
  have hG' (n : ℕ) : af G n = if n.Coprime B then b n else 0 := hG n
  refine sd_compare hp (dvd_mul_of_dvd_right hpN B) hex F G (a p) (b p) hα ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hF',if_pos (Nat.coprime_one_left _),ha]
  · rw [hF',if_pos hc]
  · rw [hG',if_pos hc]
  · intro n hn
    simpa only [if_pos hpN,add_zero] using sd_cut_rec a B p N hc (a p) (ra p hp) (af F) hF' n hn
  · exact sd_cut_rec b B p D hc (b p) (rb p hp) (af G) hG'
  · intro n hn hn'
    rw [hF',hG']
    by_cases h : n.Coprime B
    · rw [if_pos h,if_pos h]
      apply hoff n hn
      rw [← hBN, Nat.coprime_mul_iff_right]
      exact ⟨(hp.coprime_iff_not_dvd.mpr hn').symm,h⟩
    · rw [if_neg h,if_neg h]

end

end GeneralLevel

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1.H3 := GeneralLevel.rigidity
