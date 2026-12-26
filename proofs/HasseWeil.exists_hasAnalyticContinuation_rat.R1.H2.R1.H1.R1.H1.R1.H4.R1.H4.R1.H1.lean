import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H2.R1.H1.lean

/-!
Proof of OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1:
Atkin–Lehner U_p eigenvalue ε ∈ {1, -1} for any nonzero good-prime weight-2 cusp eigenform
at squarefree level N with no lower-level counterpart at any proper divisor D ∣ N.
-/

namespace LocalCuspDim
open UpperHalfPlane
open scoped ModularForm MatrixGroups
noncomputable section

theorem detects (k : ℤ) : ∃ S : Finset ℍ, ∀ f : ModularForm 𝒮ℒ k, (∀ z ∈ S, f z = 0) → f = 0 := by
  classical
  let K (S : Finset ℍ) : Submodule ℂ (ModularForm 𝒮ℒ k) := {
    carrier := { f | ∀ z ∈ S, f z = 0 }
    zero_mem' := by simp
    add_mem' := by
      intro f g hf hg z hz
      change f z + g z = 0
      rw [hf z hz, hg z hz, add_zero]
    smul_mem' := by
      intro c f hf z hz
      change c • f z = 0
      rw [hf z hz, smul_zero] }
  obtain ⟨_, ⟨S, rfl⟩, hmin⟩ :=
    wellFounded_lt.has_min (Set.range K) ⟨_, ∅, rfl⟩
  refine ⟨S, fun f hf => ?_⟩
  ext z
  have le : K (insert z S) ≤ K S := fun _ h x hx => h x (Finset.mem_insert_of_mem hx)
  have eq : K (insert z S) = K S :=
    le.eq_or_lt.resolve_right (hmin _ ⟨_, rfl⟩)
  have hf' : f ∈ K (insert z S) := eq.symm ▸ (show f ∈ K S from hf)
  exact hf' z (Finset.mem_insert_self _ _)

theorem cuspFinite (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne] (k : ℤ) :
    FiniteDimensional ℂ (CuspForm Γ k) := by
  classical
  obtain ⟨S, hs⟩ := detects (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  let ev : CuspForm Γ k →ₗ[ℂ] (↥S → ℂ) := {
    toFun := fun f z => f z.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective ev
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  suffices h : ModularForm.norm 𝒮ℒ f = 0 by simpa [ModularForm.norm_eq_zero_iff] using h
  apply hs
  intro z hz
  have h : f z = 0 := congrFun hf ⟨z, hz⟩
  simpa [Finset.prod_eq_zero_iff, QuotientGroup.exists_mk] using ⟨1, by simpa using h⟩

end
end LocalCuspDim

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
namespace Primitive


abbrev Form (N : ℕ) :=
  CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2

noncomputable def coeff {N : ℕ} (f : Form N) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 f).coeff n

def Eigen {N : ℕ} (f : Form N) : Prop :=
  coeff f 1 = 1 ∧
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      coeff f (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * coeff f (n/p) else 0) =
        coeff f p * coeff f n

def New {N : ℕ} (f : Form N) : Prop :=
  ∀ D : ℕ, 0 < D → D ∣ N → D < N → ∀ g : Form D, Eigen g →
    ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ N → coeff g p = coeff f p)


end Primitive


/-
# Vanishing at lower levels

The good Hecke construction and simultaneous eigenvector extraction adapt
the local multiplicity-one work (Combined.lean), generalised here to all
positive levels. No diagonalisation assumption is needed at bad primes.
-/

namespace HasseDimension
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup
noncomputable section
def ArbitraryDimension : Prop :=
  ∀ N : ℕ, 0 < N → 
    ∃ V : Submodule ℂ (ℕ → ℂ), FiniteDimensional ℂ V ∧
      (∀ a ∈ V, a 0 = 0) ∧
      ∀ a : ℕ → ℂ, a ∈ V ↔ ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        a = fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n

/-- The q-expansion image has finite dimension, and its constant terms vanish. -/

theorem arbitraryFinite : ArbitraryDimension := by
  intro N hN
  let : NeZero N := ⟨hN.ne'⟩
  let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have : Γ.IsArithmetic := by unfold Γ; infer_instance
  have : Γ.HasDetOne := by unfold Γ; infer_instance
  have := LocalCuspDim.cuspFinite Γ 2
  have hp : (1 : ℝ) ∈ Γ.strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    simp
  let c : CuspForm Γ 2 →ₗ[ℂ] (ℕ → ℂ) := {
    toFun := fun f n => (qExpansion 1 f).coeff n
    map_add' := by
      intro f g
      ext n
      change (qExpansion 1 (⇑f + ⇑g)).coeff n = _
      rw [ModularForm.qExpansion_add one_pos hp f g]
      simp
    map_smul' := by
      intro a f
      ext n
      change (qExpansion 1 (a • ⇑f)).coeff n = _
      rw [ModularForm.qExpansion_smul one_pos hp a f]
      simp }
  refine ⟨LinearMap.range c, inferInstance, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact CuspFormClass.qExpansion_coeff_zero f one_pos hp
  · intro a
    simp only [LinearMap.mem_range]
    exact exists_congr fun _ => eq_comm


end
end HasseDimension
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
section Block7
/-
# Extension of a partial eigensystem

A nonzero lower-level form with the prescribed Hecke eigenvalues outside
a finite exceptional set gives a normalised simultaneous eigenform.
The argument uses a minimal nonzero invariant subspace and does not
assume diagonalisation, including at the bad primes.
-/
namespace HasseExtraction
open HasseWeilUp UpperHalfPlane
open scoped Classical
noncomputable section

def TStable : Prop :=
  ∀ N : ℕ, 0 < N → ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ f : CuspForm (G N) 2,
    ∃ g : CuspForm (G N) 2, ∀ n : ℕ,
      (qExpansion 1 g).coeff n = (qExpansion 1 f).coeff (p*n) +
        if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0

def Extract : Prop :=
  ∀ B D : ℕ, 0 < B → 0 < D → D ∣ B →
    ∀ a : ℕ → ℂ, ∀ h : CuspForm (G D) 2, h ≠ 0 →
      (∀ q : ℕ, q.Prime → ¬ q ∣ B → ∀ n : ℕ, 0 < n →
        (qExpansion 1 h).coeff (q*n) +
          (if q ∣ n then (q:ℂ) * (qExpansion 1 h).coeff (n/q) else 0) =
          a q * (qExpansion 1 h).coeff n) →
      ∃ f : CuspForm (G D) 2,
        let c := fun n : ℕ => (qExpansion 1 f).coeff n
        (c 1 = 1 ∧ ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
          c (q*n) + (if q ∣ D then 0 else if q ∣ n then (q:ℂ) * c (n/q) else 0) =
          c q * c n) ∧ ∀ q : ℕ, q.Prime → ¬ q ∣ B → c q = a q

private abbrev Seq := ℕ → ℂ

private def down (p : ℕ) : Module.End ℂ Seq where
  toFun a n := a (p*n)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private def upshift (p : ℕ) : Module.End ℂ Seq where
  toFun a n := if p ∣ n then a (n/p) else 0
  map_add' := by intro a b; ext n; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intro r a; ext n; simp only [Pi.smul_apply, smul_eq_mul]; split <;> simp

private def T (D p : ℕ) : Module.End ℂ Seq :=
  down p + (if p ∣ D then (0 : ℂ) else p) • upshift p

private lemma T_apply (D p : ℕ) (a : Seq) (n : ℕ) :
    T D p a n = a (p*n) + (if p ∣ D then 0 else if p ∣ n then (p:ℂ) * a (n/p) else 0) := by
  simp only [T, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change a (p*n) + (if p ∣ D then (0:ℂ) else p) * (if p ∣ n then a (n/p) else 0) = _
  split_ifs <;> simp

private lemma cross (p q : ℕ) (hp : p.Prime) (hn : ¬ p ∣ q) (a : Seq) :
    down q (upshift p a) = upshift p (down q a) := by
  funext n
  change (if p ∣ q*n then a (q*n/p) else 0) = if p ∣ n then a (q*(n/p)) else 0
  by_cases h : p ∣ n
  · rw [if_pos (dvd_mul_of_dvd_right h q), if_pos h, Nat.mul_div_assoc q h]
  · rw [if_neg (mt hp.dvd_mul.mp (not_or.mpr ⟨hn,h⟩)), if_neg h]

private lemma shift_twice (p q : ℕ) (a : Seq) :
    upshift p (upshift q a) = upshift (p*q) a := by
  funext n
  change (if p ∣ n then (if q ∣ n / p then a (n/p/q) else 0) else 0) =
    if p*q ∣ n then a (n/(p*q)) else 0
  by_cases h : p ∣ n
  · rw [if_pos h, Nat.div_div_eq_div_mul]
    simp only [Nat.dvd_div_iff_mul_dvd h]
  · rw [if_neg h, if_neg (fun h' => h ((dvd_mul_right p q).trans h'))]

private lemma commute (D p q : ℕ) (hp : p.Prime) (hq : q.Prime) (a : Seq) :
    T D p (T D q a) = T D q (T D p a) := by
  by_cases h : p = q
  · rw [h]
  have deq : down p (down q a) = down q (down p a) := by
    funext n
    exact congrArg a (mul_left_comm q p n)
  have ueq : upshift p (upshift q a) = upshift q (upshift p a) := by
    rw [shift_twice, shift_twice q p, Nat.mul_comm q p]
  simp only [T, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, deq, ueq,
    cross p q hp (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp h),
    cross q p hq (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp (Ne.symm h))]
  simp only [smul_add]
  rw [smul_comm (if p ∣ D then (0 : ℂ) else p) (if q ∣ D then (0 : ℂ) else q)]
  abel

private lemma simultaneous (U : Submodule ℂ Seq) [FiniteDimensional ℂ U]
    (hne : U ≠ ⊥) (D : ℕ)
    (stable : ∀ p : ℕ, p.Prime → ∀ a ∈ U, T D p a ∈ U) :
    ∃ a ∈ U, a ≠ 0 ∧ ∀ p : ℕ, p.Prime → ∃ c : ℂ, T D p a = c • a := by
  let P := fun V : Submodule ℂ Seq =>
    V ≤ U ∧ V ≠ ⊥ ∧ ∀ p : ℕ, p.Prime → ∀ a ∈ V, T D p a ∈ V
  have ex : ∃ d, ∃ V : Submodule ℂ Seq, P V ∧ Module.finrank ℂ V = d :=
    ⟨_, U, ⟨le_rfl, hne, stable⟩, rfl⟩
  obtain ⟨V, ⟨hVU, hV, hst⟩, hd⟩ := Nat.find_spec ex
  have := Submodule.finiteDimensional_of_le hVU
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  obtain ⟨a, ha, hne'⟩ := V.ne_bot_iff.mp hV
  refine ⟨a, hVU ha, hne', ?_⟩
  intro p hp
  let S : Module.End ℂ V := (T D p).restrict (fun {x} hx => hst p hp x hx)
  obtain ⟨c, hc⟩ := S.exists_eigenvalue
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let E : Submodule ℂ Seq := {
    carrier := {b | b ∈ V ∧ T D p b = c • b}
    zero_mem' := ⟨V.zero_mem, by simp⟩
    add_mem' := by
      rintro b d ⟨hb, eb⟩ ⟨hd', ed⟩
      exact ⟨V.add_mem hb hd', by rw [map_add, eb, ed, smul_add]⟩
    smul_mem' := by
      rintro r b ⟨hb, eb⟩
      exact ⟨V.smul_mem r hb, by rw [map_smul, eb, smul_comm]⟩ }
  have hEV : E ≤ V := fun _ h => h.1
  have hE : P E := by
    refine ⟨hEV.trans hVU, E.ne_bot_iff.mpr ⟨v.val, ⟨v.property, ?_⟩, ?_⟩, ?_⟩
    · exact congrArg (fun x : V => x.val) hv.apply_eq_smul
    · exact fun h => hv.2 (Subtype.ext h)
    · intro q hq b hb
      refine ⟨hst q hq b hb.1, ?_⟩
      rw [commute D p q hp hq, hb.2, map_smul]
  have hmin : Nat.find ex ≤ Module.finrank ℂ E := Nat.find_min' ex ⟨E, hE, rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_eq hEV
    (le_antisymm (Submodule.finrank_mono hEV) (hd.trans_le hmin))
  have haE : a ∈ E := eq.symm ▸ ha
  exact ⟨c, haE.2⟩

private lemma first (D : ℕ) (a : Seq) (hz : a 0 = 0) (hne : a ≠ 0)
    (eig : ∀ p : ℕ, p.Prime → ∃ c : ℂ, T D p a = c • a) :
    a 1 ≠ 0 := by
  intro h1
  apply hne
  funext n
  change a n = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact hn.symm ▸ hz
    by_cases h : n = 1
    · exact h.symm ▸ h1
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
    obtain ⟨c, hc⟩ := eig p hp
    have e := congrFun hc (n/p)
    rw [T_apply, Nat.mul_div_cancel' hd, Pi.smul_apply, ih _ hlt,
      ih _ (lt_of_le_of_lt (Nat.div_le_self _ p) hlt)] at e
    simpa using e

theorem extract (stable : TStable) : Extract := by
  intro B D _ hD hdb t h hne he
  let : NeZero D := ⟨hD.ne'⟩
  obtain ⟨V, hfin, zero, image⟩ := HasseDimension.arbitraryFinite D hD
  have st : ∀ p : ℕ, p.Prime → ∀ a ∈ V, T D p a ∈ V := by
    intro p hp a ha
    obtain ⟨f, rfl⟩ := (image _).mp ha
    apply (image _).mpr
    by_cases hd : p ∣ D
    · let : NeZero p := ⟨hp.ne_zero⟩
      let g := HasseWeilUp.up f hd
      have hg := HasseWeilUp.coeff f hd
      refine ⟨g, ?_⟩
      funext n
      simp only [T_apply, if_pos hd, add_zero, g, hg n]
    · obtain ⟨g, hg⟩ := stable D hD p hp hd f
      refine ⟨g, ?_⟩
      funext n
      simp only [T_apply, if_neg hd, hg n]
  let U : Submodule ℂ Seq := {
    carrier := {a | a ∈ V ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ B → T D p a = t p • a}
    zero_mem' := ⟨V.zero_mem, by intros; simp⟩
    add_mem' := by
      rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
      refine ⟨V.add_mem ha hb, ?_⟩
      intro p hp hpb
      rw [map_add, ea p hp hpb, eb p hp hpb, smul_add]
    smul_mem' := by
      rintro c a ⟨ha, ea⟩
      refine ⟨V.smul_mem c ha, ?_⟩
      intro p hp hpb
      rw [map_smul, ea p hp hpb, smul_comm] }
  have sub : U ≤ V := fun _ h => h.1
  have hU : U ≠ ⊥ := by
    let a : Seq := fun n => (qExpansion 1 h).coeff n
    have ha := (image a).mpr ⟨h, rfl⟩
    refine U.ne_bot_iff.mpr ⟨a, ⟨ha, ?_⟩, ?_⟩
    · intro p hp hpb
      have hpd : ¬ p ∣ D := fun d => hpb (d.trans hdb)
      funext n
      rw [T_apply, if_neg hpd, Pi.smul_apply, smul_eq_mul]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [zero _ ha]
      · exact he p hp hpb n hn
    · intro e
      apply hne
      have per : (1:ℝ) ∈ (G D).strictPeriods := by simp [G]
      have z : (h : ModularForm (G D) 2) = 0 := by
        apply (ModularForm.qExpansion_eq_zero_iff one_pos per _).mp
        ext n
        rw [map_zero]
        exact congrFun e n
      exact CuspForm.ext (fun x => DFunLike.congr_fun z x)
  have := Submodule.finiteDimensional_of_le sub
  obtain ⟨a, ha, hne', eig⟩ := simultaneous U hU D (by
    intro p hp b hb
    refine ⟨st p hp b hb.1, ?_⟩
    intro q hq hqb
    rw [commute D q p hq hp, hb.2 q hq hqb, map_smul])
  have h1 := first D a (zero a (sub ha)) hne' eig
  let x := (a 1)⁻¹ • a
  have hx : x ∈ U := U.smul_mem _ ha
  have x1 : x 1 = 1 := by simp [x, h1]
  have xp : ∀ p : ℕ, p.Prime → ∀ c : ℂ, T D p x = c • x → x p = c := by
    intro p hp c hc
    have e := congrFun hc 1
    rw [T_apply, Pi.smul_apply, smul_eq_mul, x1] at e
    simpa [hp.not_dvd_one] using e
  obtain ⟨f, hf⟩ := (image x).mp (sub hx)
  refine ⟨f, ?_⟩
  rw [← hf]
  refine ⟨⟨x1, ?_⟩, fun p hp hpb => xp p hp _ (hx.2 p hp hpb)⟩
  intro p hp n _
  obtain ⟨c, hc⟩ := eig p hp
  have eq : T D p x = c • x := by unfold x; rw [map_smul, hc, smul_comm]
  rw [← T_apply, eq, xp p hp c eq]
  rfl


end
end HasseExtraction
end Block7

namespace Primitive

/-- A new system has no nonzero lower-level vector with the same
unramified eigenvalues, even if that vector is neither normalised nor
an eigenvector at any of the excluded primes. -/
theorem lower_vanish (N D : ℕ) (hD : 0 < D) (dvd : D ∣ N) (lt : D < N)
    (f : Form N) (hn : New f) (g : Form D)
    (eig : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ, 0 < n →
      coeff g (p*n) + (if p ∣ n then (p : ℂ) * coeff g (n/p) else 0) =
        coeff f p * coeff g n) : g = 0 := by
  by_contra h
  obtain ⟨k, hk, matchp⟩ := HasseExtraction.extract HasseHecke.stability
    N D (hD.trans lt) hD dvd (coeff f) g h eig
  exact hn D hD dvd lt k hk matchp


end Primitive


/-
# Atkin–Lehner signs at exactly dividing primes

The double-coset and trace calculations adapt Combined.lean. Here only
the prime at hand needs to divide the level exactly. The other factors
of the level may have arbitrary multiplicities.
-/
section Block4
/-
# Commutation of a good Hecke operator with a prime Atkin–Lehner matrix

For each representative Dᵢ, pick j using the row of Dᵢ W which is nonzero
modulo q. Then Dᵢ W = C Dⱼ, where C has determinant p, both diagonal entries
divisible by p, and lower left divisible by pN. Thus C W⁻¹ belongs to Γ₀(pN).
The projective lines j are distinct because det W is a unit modulo q.
-/
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp GoodCosets HasseHecke
noncomputable section
namespace HasseWeilCommute

variable {p q N : ℕ} [NeZero q]

section Slopes
variable [Fact q.Prime]

private def slope (x y : ZMod q) : Option (Fin q) :=
  if x = 0 then none else some ⟨(y / x).val, ZMod.val_lt _⟩

private lemma slope_none {x y : ZMod q} (h : slope x y = none) : x = 0 := by
  by_contra hn
  simp [slope, hn] at h

private lemma slope_some {x y : ZMod q} {j : Fin q} (h : slope x y = some j) :
    y = x * j.val := by
  by_cases hn : x = 0
  · simp [slope, hn] at h
  · simp only [slope, if_neg hn, Option.some.injEq] at h
    subst j
    rw [ZMod.natCast_zmod_val]
    field_simp

private lemma cross {x y z w : ZMod q} (h : slope x y = slope z w) :
    x * w - y * z = 0 := by
  cases hj : slope z w with
  | none => rw [slope_none (h.trans hj), slope_none hj]; ring
  | some j => rw [slope_some (h.trans hj), slope_some hj]; ring

private lemma inj (a b c d : ZMod q) (hd : a*d-b*c ≠ 0) :
    Function.Injective (fun i : Option (Fin q) => match i with
      | none => slope c d
      | some k => slope (a + (k.val : ZMod q)*c) (b + (k.val : ZMod q)*d)) := by
  have neq (i : Fin q) : slope (a + (i.val : ZMod q)*c) (b + (i.val : ZMod q)*d) ≠ slope c d := by
    intro h
    apply hd
    linear_combination cross h
  intro i j
  cases i <;> cases j
  · simp
  · intro h; exact (neq _ h.symm).elim
  · intro h; exact (neq _ h).elim
  · rename_i i j
    change slope (a + (i.val : ZMod q)*c) (b + (i.val : ZMod q)*d) =
      slope (a + (j.val : ZMod q)*c) (b + (j.val : ZMod q)*d) → _
    intro h
    have eq : (i.val : ZMod q) = j.val := by
      apply mul_left_cancel₀ hd
      linear_combination -cross h
    exact congrArg some (Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) i.isLt j.isLt))

end Slopes

private lemma leftFactor (a b : ℤ) (hab : (p:ℤ)*a - (N:ℤ)*b = 1)
    (W : GL (Fin 2) ℝ) (hW : W.val = !![(p:ℝ)*a,b; ((p*N:ℕ):ℝ), (p:ℝ)])
    (u v w t : ℤ) (hdet : (p:ℤ)*u*t - N*v*w = 1) :
    ∃ B ∈ G (p*N), (B * W).val = !![(p:ℝ)*u,v; ((p*N:ℕ):ℝ)*w,(p:ℝ)*t] := by
  let C : SL(2, ℤ) := ⟨!![(p:ℤ)*u - v*N, -u*b + v*a; p*N*(w-t), -(N:ℤ)*w*b+p*t*a], by
    simp [Matrix.det_fin_two]
    linear_combination ((p:ℤ)*u*t-N*v*w) * hab + hdet⟩
  have hC : C ∈ Gamma0 (p*N) := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    change ((↑(p*N:ℕ) : ℤ) ∣ (p:ℤ)*N*(w-t))
    rw [Nat.cast_mul]
    exact dvd_mul_right _ _
  refine ⟨_, ⟨C, hC, rfl⟩, ?_⟩
  have cast (B : SL(2, ℤ)) (i j : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ B).val i j = (B i j : ℝ) := rfl
  have h := congrArg (fun z : ℤ => (z : ℝ)) hab
  push_cast at h
  ext i j
  simp only [GeneralLinearGroup.coe_mul, hW, Matrix.mul_apply, Fin.sum_univ_two, cast]
  fin_cases i <;> fin_cases j <;> simp [C]
  · linear_combination (p:ℝ)*u*h
  · linear_combination (v:ℝ)*h
  · linear_combination (p:ℝ)*N*w*h
  · linear_combination (p:ℝ)*t*h

theorem permute (hq : q.Prime) (hqn : ¬ q ∣ p*N) (a b : ℤ) (hab : (p:ℤ)*a - (N:ℤ)*b = 1)
    (W : GL (Fin 2) ℝ) (hW : W.val = !![(p:ℝ)*a,b; ((p*N:ℕ):ℝ), (p:ℝ)]) :
    ∃ e : Option (Fin q) → Option (Fin q), Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G (p*N), Dext i * W = B * W * Dext (e i) := by
  let : Fact q.Prime := ⟨hq⟩
  have hpn : (p:ZMod q)*N ≠ 0 := by
    rw [← Nat.cast_mul, Ne, ZMod.natCast_eq_zero_iff]
    exact hqn
  have hp : (p : ZMod q) ≠ 0 := left_ne_zero_of_mul hpn
  have det : (p:ZMod q)*a*p - b*((p:ZMod q)*N) ≠ 0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod q)) hab
    push_cast at h
    intro he
    apply hp
    linear_combination he - (p:ZMod q)*h
  let e : Option (Fin q) → Option (Fin q) := fun i => match i with
    | none => slope ((p:ZMod q)*N) p
    | some k => slope ((p:ZMod q)*a + (k.val:ZMod q)*(p*N)) (b + (k.val:ZMod q)*p)
  refine ⟨e, Finite.injective_iff_bijective.mp (inj _ _ _ _ det), ?_⟩
  intro i
  cases hi : e i with
  | none =>
    cases i with
    | none => exact (hpn (slope_none hi)).elim
    | some i =>
      change slope ((p:ZMod q)*(a:ZMod q) + (i.val:ZMod q)*((p:ZMod q)*(N:ZMod q))) ((b:ZMod q) + (i.val:ZMod q)*(p:ZMod q)) = none at hi
      have divis : (q:ℤ) ∣ a + i.val*(N:ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        apply mul_left_cancel₀ hp
        linear_combination slope_none hi
      obtain ⟨u, hu⟩ := divis
      obtain ⟨B, hB, eq⟩ := leftFactor a b hab W hW u (b+i.val*(p:ℤ)) 1 q (by
        linear_combination hab - (p:ℤ)*hu)
      refine ⟨B, hB, ?_⟩
      have h := congrArg (fun z : ℤ => (z : ℝ)) hu
      push_cast at h
      apply GeneralLinearGroup.ext
      intro r s
      rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, eq, hW]
      simp only [Dext, matrixD, matrixE, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> simp <;> first | ring1 | linear_combination (p:ℝ)*h
  | some j =>
    cases i with
    | none =>
      change slope ((p:ZMod q)*(N:ZMod q)) (p:ZMod q) = some j at hi
      have divis : (q:ℤ) ∣ 1 - (N:ℤ)*j.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        apply mul_left_cancel₀ hp
        linear_combination slope_some hi
      obtain ⟨t, ht⟩ := divis
      obtain ⟨B, hB, eq⟩ := leftFactor a b hab W hW (q*a) (b-(p:ℤ)*a*j.val) 1 t (by
        linear_combination hab - (p:ℤ)*a*ht)
      refine ⟨B, hB, ?_⟩
      have h := congrArg (fun z : ℤ => (z : ℝ)) ht
      push_cast at h
      apply GeneralLinearGroup.ext
      intro r s
      rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, eq, hW]
      simp only [Dext, matrixD, matrixE, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> simp <;> first | ring1 | linear_combination (p:ℝ)*h
    | some i =>
      change slope ((p:ZMod q)*(a:ZMod q) + (i.val:ZMod q)*((p:ZMod q)*(N:ZMod q))) ((b:ZMod q) + (i.val:ZMod q)*(p:ZMod q)) = some j at hi
      have divis : (q:ℤ) ∣ b+i.val*(p:ℤ)-((p:ℤ)*a+i.val*((p:ℤ)*N))*j.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr (slope_some hi)
      obtain ⟨v, hv⟩ := divis
      obtain ⟨B, hB, eq⟩ := leftFactor a b hab W hW (a+i.val*(N:ℤ)) v q (1-(N:ℤ)*j.val) (by
        linear_combination hab + (N:ℤ)*hv)
      refine ⟨B, hB, ?_⟩
      have h := congrArg (fun z : ℤ => (z : ℝ)) hv
      push_cast at h
      apply GeneralLinearGroup.ext
      intro r s
      rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, eq, hW]
      simp only [Dext, matrixD, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> simp <;> first | ring1 | linear_combination h

theorem commute (_hp : 0 < p) (hq : q.Prime) (hqn : ¬ q ∣ p*N)
    (a b : ℤ) (hab : (p:ℤ)*a - (N:ℤ)*b = 1)
    (W : GL (Fin 2) ℝ) (hW : W.val = !![(p:ℝ)*a,b; ((p*N:ℕ):ℝ), (p:ℝ)])
    (f : CuspForm (G (p*N)) 2) :
    slashSum q ((f : ℍ → ℂ) ∣[(2 : ℤ)] W) = (slashSum q f) ∣[(2 : ℤ)] W := by
  obtain ⟨e, he, h⟩ := permute hq hqn a b hab W hW
  symm
  unfold slashSum
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hBW⟩ := h i
  rw [← SlashAction.slash_mul, hBW, SlashAction.slash_mul, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

end HasseWeilCommute
end
end Block4

section Block5
/-
# Trace to a level with one prime removed
Writing pA−NB=1, the p+1 representatives are the p translations used by U
and W with rows (pA,B), (pN,p). Right multiplication by Γ₀(N)
permutes this family modulo left multiplication by Γ₀(pN).
-/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
noncomputable section
namespace PrimeTrace

variable {p N : ℕ} [NeZero p]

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

variable {A B : ℤ}

def Wq (h : (p:ℤ)*A - N*B = 1) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p:ℚ)*A, B; (p:ℚ)*N, p] (by
    have h' : (p:ℚ)*A - N*B = 1 := by exact_mod_cast h
    have hp : (p:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
    rw [show Matrix.det !![(p:ℚ)*A, B; (p:ℚ)*N, p] = (p:ℚ) by
      simp [Matrix.det_fin_two]
      linear_combination (p:ℚ)*h']
    exact hp)

def W (h : (p:ℤ)*A - N*B = 1) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Wq h)

lemma matW (h : (p:ℤ)*A - N*B = 1) :
    (W h).val = !![(p:ℝ)*A, B; (p:ℝ)*N, p] := by
  ext a b
  rw [W, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![(p:ℚ)*A, B; (p:ℚ)*N, p] a b) = _
  fin_cases a <;> fin_cases b <;> simp

def rep (h : (p:ℤ)*A - N*B = 1) : Option (Fin p) → GL (Fin 2) ℝ
  | none => W h
  | some j => D j

private lemma cast (C : SL(2, ℤ)) (u v : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl

private lemma factor [Fact p.Prime] (h : (p:ℤ)*A - N*B = 1)
    (x y z w : ℤ) (hz : (z : ZMod N) = 0) (hd : x*w - y*z = 1)
    (X : GL (Fin 2) ℝ)
    (hX : X.val = !![(x:ℝ), y; (p:ℝ)*z, (p:ℝ)*w])
    (j : Option (Fin p)) (hj : slope (x:ZMod p) y = j) :
    ∃ C ∈ G (p*N), X = C * rep h j := by
  cases j with
  | none =>
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp (slope_none hj)
    subst x
    let C : SL(2, ℤ) := ⟨!![(p:ℤ)*t-N*y, A*y-B*t; (p:ℤ)*(z-N*w), (p:ℤ)*A*w-B*z], by
      simp [Matrix.det_fin_two]
      linear_combination hd + ((p:ℤ)*t*w-y*z)*h⟩
    have hC : C ∈ Gamma0 (p*N) := by
      apply Gamma0_mem.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      change ((↑(p*N):ℤ) ∣ (p:ℤ)*(z-N*w))
      rw [Nat.cast_mul]
      exact mul_dvd_mul_left _ (dvd_sub ((ZMod.intCast_zmod_eq_zero_iff_dvd z N).mp hz)
        (dvd_mul_right _ _))
    refine ⟨_, ⟨C, hC, rfl⟩, ?_⟩
    have h' : (p:ℝ)*A - N*B = 1 := by exact_mod_cast h
    apply GeneralLinearGroup.ext
    intro r s
    simp only [GeneralLinearGroup.coe_mul, hX, rep, matW, Matrix.mul_apply, Fin.sum_univ_two, cast]
    fin_cases r <;> fin_cases s <;> simp [C]
    · linear_combination -(p:ℝ)*t*h'
    · linear_combination -(y:ℝ)*h'
    · linear_combination -(p:ℝ)*z*h'
    · linear_combination -(p:ℝ)*w*h'
  | some j =>
    have divis : (p:ℤ) ∣ y - x*j.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using sub_eq_zero.mpr (slope_some hj)
    obtain ⟨t, ht⟩ := divis
    let C : SL(2, ℤ) := ⟨!![x,t; (p:ℤ)*z,w-z*j.val], by
      simp [Matrix.det_fin_two]
      linear_combination hd + z*ht⟩
    have hC : C ∈ Gamma0 (p*N) := by
      apply Gamma0_mem.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      change ((↑(p*N):ℤ) ∣ (p:ℤ)*z)
      rw [Nat.cast_mul]
      exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd z N).mp hz)
    refine ⟨_, ⟨C, hC, rfl⟩, ?_⟩
    have ht' : (y:ℝ) - x*j.val = (p:ℝ)*t := by exact_mod_cast ht
    apply GeneralLinearGroup.ext
    intro r s
    simp only [GeneralLinearGroup.coe_mul, hX, rep, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
    fin_cases r <;> fin_cases s <;> simp [C] <;> first | ring1 | linear_combination ht'


private lemma slope_mul [Fact p.Prime] {k : ZMod p} (hk : k ≠ 0) (x y : ZMod p) :
    slope (k*x) (k*y) = slope x y := by
  simp only [slope, mul_eq_zero, hk, false_or, mul_div_mul_left _ _ hk]

private lemma perm (hp : p.Prime) (h : (p:ℤ)*A - N*B = 1)
    (T : SL(2, ℤ)) (hT : T ∈ Gamma0 N) :
    ∃ e : Option (Fin p) → Option (Fin p), Function.Bijective e ∧ ∀ i,
      ∃ C ∈ G (p*N), rep h i * Matrix.SpecialLinearGroup.mapGL ℝ T = C * rep h (e i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let a : ℤ := T 0 0
  let b : ℤ := T 0 1
  let c : ℤ := T 1 0
  let d : ℤ := T 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using T.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hT
  let e : Option (Fin p) → Option (Fin p) := fun i => match i with
    | none => slope (c : ZMod p) d
    | some k => slope ((a : ZMod p) + (k.val : ZMod p)*c) (b + (k.val : ZMod p)*d)
  have detp : (a : ZMod p) * d - b * c = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hd
  refine ⟨e, Finite.injective_iff_bijective.mp (inj (p := p) (a:ZMod p) (b:ZMod p) (c:ZMod p) (d:ZMod p) detp), ?_⟩
  intro i
  cases i with
  | none =>
    apply factor h ((p:ℤ)*A*a+B*c) ((p:ℤ)*A*b+B*d) (N*a+c) (N*b+d)
    · simp [hc]
    · linear_combination hd + (a*d-b*c)*h
    · ext r s
      simp only [GeneralLinearGroup.coe_mul, rep, matW, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [a,b,c,d] <;> ring
    · have hB : (B:ZMod p) ≠ 0 := by
        intro hB
        have eq := congrArg (fun z : ℤ => (z : ZMod p)) h
        simp [hB] at eq
      simp [e,slope_mul hB]
  | some i =>
    apply factor h (a+i.val*c) (b+i.val*d) c d hc
    · linear_combination hd
    · ext r s
      simp only [GeneralLinearGroup.coe_mul, rep, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [a,b,c,d]
    · simp [e]

private lemma invariant (hp : p.Prime) (h : (p:ℤ)*A - N*B = 1)
    (f : CuspForm (G (p*N)) 2) (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f) ∣[(2:ℤ)] γ =
      ((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f := by
  have total : ((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f =
      ∑ i : Option (Fin p), (f : ℍ → ℂ) ∣[(2:ℤ)] rep h i := by
    rw [Fintype.sum_option]
    rfl
  obtain ⟨T,hT,rfl⟩ := hγ
  obtain ⟨e,he,hc⟩ := perm hp h T hT
  rw [total,SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨C,hC,eq⟩ := hc i
  rw [← SlashAction.slash_mul, eq, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f C hC]

theorem trace (hp : p.Prime) (h : (p:ℤ)*A - N*B = 1) [NeZero N]
    (f : CuspForm (G (p*N)) 2) :
    ∃ g : CuspForm (G N) 2, (g : ℍ → ℂ) = ((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f := by
  let g : CuspForm (G N) 2 := {
    toFun := ((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f
    slash_action_eq' := invariant hp h f
    holo' := ((CuspFormClass.holo f).slash 2 (W h)).add
      (CuspFormClass.holo (up f (dvd_mul_right p N)))
    zero_at_cusps' := by
      intro c hc
      have hc' : IsCusp c (G (p*N)) := by
        rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
      refine OnePoint.IsZeroAt.add ?_ (HasseWeilUp.zero f hc')
      apply OnePoint.IsZeroAt.smul_iff.mp
      apply CuspFormClass.zero_at_cusps
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
      obtain ⟨x,rfl⟩ := hc
      exact ⟨Wq h • x, OnePoint.map_smul (Rat.castHom ℝ) (Wq h) x⟩ }
  exact ⟨g,rfl⟩

end PrimeTrace
end
end Block5

section Block6
/-
# Eigenvalues at unramified primes survive the prime trace

In weight two, the trace from pN to N is W + U. It is enough to use
the scalar U action on the given form and the slash commutation of
W and T. The W-translate need not be bundled separately.
-/
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane HasseWeilUp HasseHecke GoodCosets
noncomputable section
namespace TraceHecke

variable {p q N M : ℕ} [NeZero p] [NeZero N] [NeZero M] [NeZero q]

abbrev a (f : CuspForm (G M) 2) (n : ℕ) := (qExpansion 1 f).coeff n

def eig (g : CuspForm (G M) 2) : Prop :=
  ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
    a g (q*n) + (if q ∣ M then 0 else if q ∣ n then (q : ℂ) * a g (n/q) else 0) = a g q * a g n

lemma func_eq (f g : CuspForm (G M) 2) (c : ℂ)
    (h : ∀ n, 0 < n → a f n = c * a g n) :
    (f : ℍ → ℂ) = c • (g : ℍ → ℂ) := by
  have per : (1 : ℝ) ∈ (G M).strictPeriods := by simp [G]
  have eq : qExpansion 1 f = qExpansion 1 (c • (g : ℍ → ℂ)) := by
    rw [ModularForm.qExpansion_smul one_pos per c g]
    ext n
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    rcases n with _ | n
    · rw [CuspFormClass.qExpansion_coeff_zero f one_pos per,
        CuspFormClass.qExpansion_coeff_zero g one_pos per, mul_zero]
    · exact h _ (Nat.succ_pos _)
  funext z
  have s := ModularForm.hasSum_qExpansion f one_pos per z
  rw [eq] at s
  exact s.unique (ModularForm.hasSum_qExpansion (c • g) one_pos per z)

lemma eigenU (hp : p.Prime) (g : CuspForm (G (p*N)) 2) (hg : eig g) :
    U p g = a g p • (g : ℍ → ℂ) := by
  change (up g (dvd_mul_right p N) : ℍ → ℂ) = _
  apply func_eq
  intro n hn
  unfold a
  rw [HasseWeilUp.coeff]
  simpa [a] using hg p hp n hn

lemma eigenT (hq : q.Prime) (hqM : ¬ q ∣ M) (g : CuspForm (G M) 2) (hg : eig g) :
    slashSum q g = a g q • (g : ℍ → ℂ) := by
  rw [← action]
  change (hecke g hq hqM : ℍ → ℂ) = _
  apply func_eq
  intro n hn
  unfold a
  rw [HasseHecke.coeff]
  simpa only [a, if_neg hqM] using hg q hq n hn

lemma coeffT (hq : q.Prime) (hqM : ¬ q ∣ M) (g : CuspForm (G M) 2) (c : ℂ)
    (hg : slashSum q g = c • (g : ℍ → ℂ)) (n : ℕ) :
    a g (q*n) + (if q ∣ n then (q:ℂ)*a g (n/q) else 0) = c * a g n := by
  have per : (1 : ℝ) ∈ (G M).strictPeriods := by simp [G]
  have eq : (hecke g hq hqM : ℍ → ℂ) = c • (g : ℍ → ℂ) := (action q g).trans hg
  unfold a
  rw [← HasseHecke.coeff g hq hqM, eq, ModularForm.qExpansion_smul one_pos per c g,
    PowerSeries.coeff_smul, smul_eq_mul]

private lemma linear (q : ℕ) [NeZero q] (f g : ℍ → ℂ) (c : ℂ) :
    slashSum q (f + c • g) = slashSum q f + c • slashSum q g := by
  have pos (i : Option (Fin q)) : 0 < (Dext i).det.val := by
    cases i with
    | some j => rw [Dext, detD]; exact_mod_cast NeZero.pos q
    | none =>
      change 0 < (E q).val.det
      simp [matrixE, Matrix.det_fin_two, NeZero.pos q]
  unfold slashSum
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [SlashAction.add_slash, ModularForm.smul_slash]
  have hi : 0 < (Dext i).val.det := pos i
  simp [σ, hi]

theorem traceEigen (hp : p.Prime) (A B : ℤ) (hab : (p:ℤ)*A - N*B = 1)
    (W : GL (Fin 2) ℝ) (hW : W.val = !![(p:ℝ)*A,B; (p:ℝ)*N, (p:ℝ)])
    (g : CuspForm (G (p*N)) 2) (hg : eig g) (h : CuspForm (G N) 2)
    (hh : (h : ℍ → ℂ) = ((g : ℍ → ℂ) ∣[(2:ℤ)] W) + U p g) :
    ∀ q : ℕ, q.Prime → ¬ q ∣ (p*N) → ∀ n : ℕ, 0 < n →
      a h (q*n) + (if q ∣ n then (q:ℂ)*a h (n/q) else 0) = a g q * a h n := by
  intro q hq hqn n _
  let : NeZero q := ⟨hq.ne_zero⟩
  have hqn' : ¬ q ∣ N := fun d => hqn (dvd_mul_of_dvd_right d p)
  have hw : 0 < W.val.det := by
    have e : (p:ℝ)*A - N*B = 1 := by exact_mod_cast hab
    have d : W.val.det = (p:ℝ) := by
      rw [hW]
      simp [Matrix.det_fin_two]
      linear_combination (p:ℝ)*e
    rw [d]
    exact_mod_cast hp.pos
  apply coeffT hq hqn' h
  rw [hh, eigenU hp g hg, linear, HasseWeilCommute.commute hp.pos hq hqn A B hab W
    (by simpa using hW) g, eigenT hq hqn g hg, ModularForm.smul_slash, smul_add,
    smul_comm (a g p) (a g q)]
  simp [σ, hw]

end TraceHecke
end
end Block6
section Block9
/- # Atkin–Lehner signs and global Fricke relation -/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup
noncomputable section
namespace HasseAtkin

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

def Exact (M D : ℕ) (W : GL (Fin 2) ℝ) : Prop :=
  W.det.val = D ∧ ∃ a b c d : ℤ,
    W.val = !![(D : ℝ) * a, b; (M : ℝ) * c, (D : ℝ) * d]

lemma exactOne (M : ℕ) : Exact M 1 1 := by
  refine ⟨by simp,1,0,0,1,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma exactMul {M D E : ℕ} {A B : GL (Fin 2) ℝ}
    (ha : Exact M D A) (hb : Exact M E B) (hd : D * E ∣ M) :
    Exact M (D * E) (A * B) := by
  obtain ⟨n, rfl⟩ := hd
  obtain ⟨hA,a,b,c,d,h⟩ := ha
  obtain ⟨hB,x,y,z,t,k⟩ := hb
  refine ⟨by simp [hA,hB], a*x + n*b*z, D*a*y + E*b*t, E*c*x + D*d*z, n*c*y + d*t, ?_⟩
  rw [GeneralLinearGroup.coe_mul, h, k]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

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

lemma invSq {p N : ℕ} (hp : 0 < p) (g : CuspForm (G (p*N)) 2)
    (W : GL (Fin 2) ℝ) (a b : ℤ) (hab : (p : ℤ)*a - N*b = 1)
    (hw : W.val = !![(p : ℝ) * a,b; ((p*N : ℕ) : ℝ), (p : ℝ)]) :
    (g : ℍ → ℂ) ∣[(2 : ℤ)] (W * W) = g := by
  let A : SL(2, ℤ) :=
    ⟨!![(p : ℤ)*a^2 + N*b, b*(a+1); (p : ℤ)*N*(a+1), (N : ℤ)*b + p],
      by
        simp [Matrix.det_fin_two]
        have e := congrArg (fun x : ℤ => x^2) hab
        simp only [one_pow] at e
        linear_combination e⟩
  have ha : A ∈ Gamma0 (p*N) := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨a+1,by simp [A]⟩
  let S : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, (p : ℝ)]
    (by simp [Matrix.det_fin_two, hp.ne'])
  have hS : S.val = !![(p : ℝ), 0; 0, (p : ℝ)] := rfl
  have he : W * W = SpecialLinearGroup.mapGL ℝ A * S := by
    apply GeneralLinearGroup.ext
    rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, hw, hS]
    have cast (i j : Fin 2) : (SpecialLinearGroup.mapGL ℝ A).val i j = (A i j : ℝ) := rfl
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, cast]
    fin_cases i <;> fin_cases j <;> simp [A] <;> ring
  have mem : SpecialLinearGroup.mapGL ℝ A ∈ G (p*N) := ⟨A, ha, rfl⟩
  rw [he, SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq g _ mem]
  exact scalar_act p hp _ S hS

lemma fricke {M : ℕ} (hM : 0 < M) (g : CuspForm (G M) 2)
    (W : GL (Fin 2) ℝ) (hw : Exact M M W) (c : ℂ)
    (hc : (g : ℍ → ℂ) ∣[(2 : ℤ)] W = c • (g : ℍ → ℂ)) :
    ∀ z : ℍ, g (ofComplex (-1 / ((M : ℂ) * (z : ℂ)))) = ((M : ℂ) * c) * (z : ℂ)^2 * g z := by
  obtain ⟨hdet,a,b,x,d,hw⟩ := hw
  have hn : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hn' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have idet : (M : ℤ)*a*d - b*x = 1 := by
    change W.val.det = _ at hdet
    rw [hw] at hdet
    simp [Matrix.det_fin_two] at hdet
    suffices (M : ℝ)*a*d - (b : ℝ)*x = 1 by exact_mod_cast this
    apply mul_left_cancel₀ hn
    linear_combination hdet
  let A : SL(2, ℤ) := ⟨!![-b, a; -((M : ℤ)*d), x], by
    simp [Matrix.det_fin_two]
    linear_combination idet⟩
  have ha : A ∈ Gamma0 M := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨-d,by simp [A]⟩
  let F : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![(0 : ℝ), -1; (M : ℝ), 0]
    (by simp [Matrix.det_fin_two, hn])
  have hF : F.val = !![(0 : ℝ), -1; (M : ℝ), 0] := rfl
  have hd : F.det.val = (M : ℝ) := by
    change F.val.det = _
    rw [hF]
    simp [Matrix.det_fin_two]
  have eq : W = SpecialLinearGroup.mapGL ℝ A * F := by
    apply GeneralLinearGroup.ext
    rw [GeneralLinearGroup.coe_mul, hw, hF]
    have cast (i j : Fin 2) : (SpecialLinearGroup.mapGL ℝ A).val i j = (A i j : ℝ) := rfl
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, cast]
    fin_cases i <;> fin_cases j <;> simp [A, mul_comm]
  have mem : SpecialLinearGroup.mapGL ℝ A ∈ G M := ⟨A, ha, rfl⟩
  rw [eq, SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq g _ mem] at hc
  intro z
  have pos : 0 < F.det.val := by rw [hd]; positivity
  have h : ((F • z : ℍ) : ℂ) = -1 / ((M : ℂ) * (z : ℂ)) := by
    rw [coe_smul_of_det_pos pos]
    simp [num, denom, hF]
  rw [← h]
  have e := congrFun hc z
  rw [ModularForm.slash_apply] at e
  simp [σ, hF, denom, hd, hM, abs_of_pos] at e
  have hne := z.ne_zero
  field_simp at e
  simpa [mul_assoc,mul_comm,mul_left_comm] using e



lemma involution {p N : ℕ} (hp : 0 < p) (g : CuspForm (G (p*N)) 2)
    (hg : (qExpansion 1 g).coeff 1 = 1)
    (W : GL (Fin 2) ℝ) (a b : ℤ) (hab : (p : ℤ)*a - N*b = 1)
    (hw : W.val = !![(p : ℝ) * a,b; (p : ℝ)*N, (p : ℝ)])
    (ev : (g : ℍ → ℂ) ∣[(2 : ℤ)] W =
      (-(qExpansion 1 g).coeff p) • (g : ℍ → ℂ)) :
    Exact (p*N) p W ∧ (qExpansion 1 g).coeff p ^ 2 = 1 := by
  have det : W.det.val = p := by
    have e : (p : ℝ) * a - N*b = 1 := by exact_mod_cast hab
    change W.val.det = _
    rw [hw]
    simp [Matrix.det_fin_two]
    linear_combination (p : ℝ) * e
  have hs := invSq hp g W a b hab (by simpa using hw)
  have pos : 0 < W.det.val := by rw [det]; positivity
  refine ⟨⟨det,a,b,1,1,by simpa using hw⟩, ?_⟩
  rw [SlashAction.slash_mul, ev, ModularForm.smul_slash, ev, smul_smul] at hs
  change 0 < W.val.det at pos
  have sig (x : ℂ) : σ W x = x := by simp [σ, pos]
  rw [sig, neg_mul_neg, ← sq] at hs
  have hn : (g : ℍ → ℂ) ≠ 0 := by
    intro hz
    rw [hz] at hg
    have z : (qExpansion 1 (0 : ℍ → ℂ)).coeff 1 = 0 := by
      have h := ModularFormClass.qExpansion_coeff_unique (c := fun _ => (0 : ℂ))
        (f := (0 : CuspForm 𝒮ℒ 2)) (by norm_num : (0 : ℝ) < 1) (by simp)
        (by intro z; simp) 1
      simpa using h.symm
    exact zero_ne_one (z.symm.trans hg)
  exact smul_left_injective ℂ hn (hs.trans (one_smul ℂ (g : ℍ → ℂ)).symm)

end HasseAtkin
end
end Block9

namespace Primitive
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseAtkin

/-- At an exactly dividing prime, the W eigenvalue is the negative
of the U eigenvalue. In particular, the U eigenvalue is a sign. -/
theorem atkin (p N : ℕ) [NeZero p] [NeZero N] (hp : p.Prime)
    (A B : ℤ) (eq : (p:ℤ)*A - N*B = 1)
    (g : Form (p*N)) (hg : Eigen g) (minimal : New g) :
    (coeff g p)^2 = 1 ∧ (g : ℍ → ℂ) ∣[(2:ℤ)] PrimeTrace.W eq =
      (-coeff g p) • (g : ℍ → ℂ) := by
  let W := PrimeTrace.W eq
  obtain ⟨h, hh⟩ := PrimeTrace.trace hp eq g
  have hz : h = 0 := by
    apply lower_vanish (p*N) N (NeZero.pos N) (dvd_mul_left N p)
      (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos N)) g minimal
    exact TraceHecke.traceEigen hp _ _ eq W (PrimeTrace.matW eq) g hg.2 h hh
  rw [hz, TraceHecke.eigenU hp g hg.2] at hh
  have ev : (g : ℍ → ℂ) ∣[(2:ℤ)] W = (-coeff g p) • (g : ℍ → ℂ) := by
    rw [_root_.neg_smul]
    exact eq_neg_of_add_eq_zero_left (show _ + _ = 0 from hh.symm)
  exact ⟨(involution hp.pos g hg.1 W _ _ eq (PrimeTrace.matW eq) ev).2, ev⟩

/-- Exact bad-prime sign at arbitrary level. -/
theorem exact_sign {M : ℕ} (hM : 0 < M) (g : Form M) (hg : Eigen g) (minimal : New g)
    (p : ℕ) (hp : p.Prime) (hpm : p ∣ M) (hpp : ¬ p^2 ∣ M) :
    (coeff g p)^2 = 1 := by
  obtain ⟨N,rfl⟩ := hpm
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero N := ⟨fun h => by simp [h] at hM⟩
  have cop := hp.coprime_iff_not_dvd.mpr
    (show ¬ p ∣ N by
      intro h
      apply hpp
      rw [pow_two]
      exact Nat.mul_dvd_mul_left p h)
  have eq : (p : ℤ) * p.gcdA N - N * (-p.gcdB N) = 1 := by
    rw [mul_neg, sub_neg_eq_add, ← Nat.gcd_eq_gcd_ab, cop.gcd_eq_one]
    norm_num
  exact (atkin p N hp _ _ eq g hg minimal).1

end Primitive

/-
# Vanishing at primes whose square divides the level

For p ∣ N the operator Uₚ from level pN lands in level N. The coset
calculation adapts HasseWeilUp.permute from Uniform.lean. Its lower left
entry p c is divisible by pN even though c need only be divisible by N.
-/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
noncomputable section
namespace ESAtPrimes

variable {p N : ℕ} [NeZero p]

lemma permuteLower (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hpN : p ∣ N) :
    ∃ e : Fin p → Fin p, Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G (p * N), D i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * D (e i) := by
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
    have hB : B ∈ Gamma0 (p * N) := by
      rw [Gamma0_mem]
      change (((p : ℤ) * c : ℤ) : ZMod (p * N)) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
      exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc)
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

lemma invariantLower (f : CuspForm (G (p * N)) 2) (hpN : p ∣ N) (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (U p f) ∣[(2 : ℤ)] γ = U p f := by
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨e, he, h⟩ := permuteLower A hA hpN
  unfold U
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hAB⟩ := h i
  rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

/-- Uₚ lowers level when p divides the lower level. -/
def lower [NeZero N] (f : CuspForm (G (p * N)) 2) (hpN : p ∣ N) :
    CuspForm (G N) 2 where
  toFun := U p f
  slash_action_eq' := invariantLower f hpN
  holo' := (up f (dvd_mul_right p N)).holo'
  zero_at_cusps' := by
    intro c hc
    apply HasseWeilUp.zero f
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

lemma lower_coeff [NeZero N] (f : CuspForm (G (p * N)) 2) (hpN : p ∣ N) (n : ℕ) :
    (qExpansion 1 (lower f hpN)).coeff n = (qExpansion 1 f).coeff (p*n) :=
  HasseWeilUp.coeff f (dvd_mul_right p N) n

open Primitive

/-- A nonzero Uₚ eigenvalue at p² ∣ level would realise the same
normalised sequence at the proper divisor level/p. -/
theorem vanish_mul (N : ℕ) [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    (f : CuspForm (G (p*N)) 2) (h : Eigen f)
    (hnew : New f) : Primitive.coeff f p = 0 := by
  by_contra hz
  let g : CuspForm (G N) 2 := (Primitive.coeff f p)⁻¹ • lower f hpN
  have eq (n : ℕ) (hn : 0 < n) : Primitive.coeff g n = Primitive.coeff f n := by
    have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
    change (qExpansion 1 ((Primitive.coeff f p)⁻¹ • lower f hpN : CuspForm (G N) 2)).coeff n = _
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos period, PowerSeries.coeff_smul,
      lower_coeff, smul_eq_mul]
    have e := h.2 p hp n hn
    rw [if_pos (dvd_mul_right p N), add_zero] at e
    change (Primitive.coeff f p)⁻¹ * Primitive.coeff f (p * n) = _
    rw [e, inv_mul_cancel_left₀ hz]
  apply hnew N (NeZero.pos N) (dvd_mul_left N p)
    (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos N)) g
  · refine ⟨(eq 1 one_pos).trans h.1, ?_⟩
    intro q hq n hn
    have iff : q ∣ p*N ↔ q ∣ N := by
      constructor
      · intro hd
        exact (hq.dvd_mul.mp hd).elim (fun hqp => dvd_trans hqp hpN) id
      · exact fun hd => dvd_mul_of_dvd_right hd p
    have e := h.2 q hq n hn
    simp only [iff] at e
    rw [eq _ (Nat.mul_pos hq.pos hn), eq _ hq.pos, eq _ hn]
    by_cases hd : q ∣ n
    · rw [eq _ (Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos)]
      exact e
    · simpa only [if_neg hd] using e
  · exact fun q hq _ => eq q hq.pos

theorem vanish (N : ℕ) (hN : 0 < N) (f : CuspForm (G N) 2)
    (h : Eigen f) (hnew : New f)
    (q : ℕ) (hq : q.Prime) (hsq : q^2 ∣ N) : Primitive.coeff f q = 0 := by
  obtain ⟨M, hM⟩ := hsq
  rw [pow_two, mul_assoc] at hM
  subst N
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (q * M) := ⟨fun z => by simp [z] at hN⟩
  exact vanish_mul (q * M) hq (dvd_mul_right q M) f h hnew

end ESAtPrimes
end

/- A level drop for a vector which need only be an eigenvector away from N. -/

namespace ESAtPrimes
open Primitive UpperHalfPlane

theorem weak_vanish {N : ℕ} (hN : 0 < N) (f : Form N) (hn : New f)
    (g : Form N)
    (eig : ∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ n : ℕ, 0 < n →
      coeff g (q*n) + (if q ∣ n then (q : ℂ) * coeff g (n/q) else 0) =
        coeff f q * coeff g n)
    (p : ℕ) (hp : p.Prime) (hpp : p^2 ∣ N) (n : ℕ) :
    coeff g (p*n) = 0 := by
  obtain ⟨M, hM⟩ := hpp
  rw [pow_two, mul_assoc] at hM
  subst N
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p * M) := ⟨fun z => by simp [z] at hN⟩
  let u := lower g (dvd_mul_right p M)
  have hu (i : ℕ) : coeff u i = coeff g (p * i) := lower_coeff g (dvd_mul_right p M) i
  have drop : u = 0 := by
    apply lower_vanish _ _ (NeZero.pos (p*M)) (dvd_mul_left (p*M) p)
      (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos (p*M))) f hn u
    intro q hq good i hi
    have hqp : ¬ q ∣ p := fun a => good (dvd_mul_of_dvd_left a _)
    have e := eig q hq good (p*i) (Nat.mul_pos hp.pos hi)
    rw [hu, hu, hu, mul_left_comm p q i]
    by_cases hd : q ∣ i
    · rw [if_pos (dvd_mul_of_dvd_right hd p), Nat.mul_div_assoc p hd] at e
      rwa [if_pos hd]
    · rw [if_neg (fun h => hd ((hq.dvd_mul.mp h).resolve_left hqp))] at e
      rwa [if_neg hd]
  rw [← hu, drop]
  change (UpperHalfPlane.qExpansion 1 (0 : Form (p*M))).coeff n = 0
  simp [UpperHalfPlane.qExpansion_zero]

end ESAtPrimes


/-
# Fricke symmetry at all positive levels

At the primes exactly dividing the level use the prime Atkin–Lehner
involution and a vanishing trace. At repeated primes use the fact that
the U image already has lower level. Neither argument assumes the full
level is squarefree.
-/

namespace Primitive
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup
open HasseWeilUp HasseHecke
noncomputable section

variable {M p N : ℕ} [NeZero M]

def fq (M : ℕ) [NeZero M] : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(0 : ℚ), -1; M, 0]
    (by simp [Matrix.det_fin_two, NeZero.ne M])

def fm (M : ℕ) [NeZero M] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (fq M)

lemma matF (M : ℕ) [NeZero M] : (fm M).val = !![(0:ℝ), -1; M, 0] := by
  ext a b
  rw [fm, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![(0 : ℚ), -1; M, 0] a b) = _
  fin_cases a <;> fin_cases b <;> simp

lemma detF (M : ℕ) [NeZero M] : (fm M).val.det = M := by
  rw [matF]
  simp [Matrix.det_fin_two]

private lemma mapCast (A : SL(2, ℤ)) (i j : Fin 2) :
    (SpecialLinearGroup.mapGL ℝ A).val i j = (A i j : ℝ) := rfl

def flip (f : Form M) : Form M where
  toFun := (f : ℍ → ℂ) ∣[(2:ℤ)] fm M
  slash_action_eq' := by
    rintro _ ⟨A,hA,rfl⟩
    let a := A 0 0
    let b := A 0 1
    let c := A 1 0
    let d := A 1 1
    have hdet : a*d-b*c = 1 := by simpa only [Matrix.det_fin_two] using A.det_coe
    obtain ⟨k,hk⟩ : (M:ℤ) ∣ c :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd c M).mp (Gamma0_mem.mp hA)
    let B : SL(2,ℤ) := ⟨!![d,-k; -(M:ℤ)*b,a], by
      simp [Matrix.det_fin_two]
      rw [hk] at hdet
      linear_combination hdet⟩
    have hB : SpecialLinearGroup.mapGL ℝ B ∈ G M := by
      refine ⟨B,Gamma0_mem.mpr ?_,rfl⟩
      simp [B]
    have eq : fm M * SpecialLinearGroup.mapGL ℝ A = SpecialLinearGroup.mapGL ℝ B * fm M := by
      have h := congrArg (fun z : ℤ => (z:ℝ)) hk
      unfold c at h
      push_cast at h
      apply GeneralLinearGroup.ext
      intro i j
      simp only [GeneralLinearGroup.coe_mul, matF, Matrix.mul_apply, Fin.sum_univ_two, mapCast]
      fin_cases i <;> fin_cases j <;> simp [B,a,b,d,h] <;> ring
    rw [← SlashAction.slash_mul, eq, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f _ hB]
  holo' := (CuspFormClass.holo f).slash 2 (fm M)
  zero_at_cusps' := by
    intro c hc
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x,rfl⟩ := hc
    exact ⟨fq M • x, OnePoint.map_smul (Rat.castHom ℝ) (fq M) x⟩

private lemma sameW (f : Form M) (W : GL (Fin 2) ℝ)
    (hW : W.val = !![(0:ℝ),-1;M,M]) :
    (f : ℍ → ℂ) ∣[(2:ℤ)] W = flip f := by
  let A : SL(2,ℤ) := ⟨!![1,0; -(M:ℤ),1], by simp [Matrix.det_fin_two]⟩
  have mem : SpecialLinearGroup.mapGL ℝ A ∈ G M := by
    refine ⟨A,Gamma0_mem.mpr ?_,rfl⟩
    simp [A]
  have eq : W = SpecialLinearGroup.mapGL ℝ A * fm M := by
    apply GeneralLinearGroup.ext
    intro i j
    simp only [hW, GeneralLinearGroup.coe_mul, matF, Matrix.mul_apply, Fin.sum_univ_two, mapCast]
    fin_cases i <;> fin_cases j <;> simp [A]
  rw [eq, SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq f _ mem]
  rfl

lemma flip_good (f : Form M) (he : Eigen f)
    (q : ℕ) (hq : q.Prime) (hn : ¬ q ∣ M) (n : ℕ) (_ : 0 < n) :
    coeff (flip f) (q*n) + (if q ∣ n then (q:ℂ)*coeff (flip f) (n/q) else 0) =
      coeff f q * coeff (flip f) n := by
  let : NeZero q := ⟨hq.ne_zero⟩
  have hab : (M:ℤ)*0 - (↑(1:ℕ):ℤ)*(-1) = 1 := by simp
  let W := PrimeTrace.W hab
  have hw : W.val = !![(0:ℝ),-1;M,M] := by simpa using PrimeTrace.matW hab
  have e := HasseWeilCommute.commute (p := M) (N := 1) (NeZero.pos M) hq
    (by simpa using hn) 0 (-1) hab W (by simpa using hw)
  rw [Nat.mul_one] at e
  have ew := e f
  have hdet : 0 < W.val.det := by rw [hw]; simp [Matrix.det_fin_two, NeZero.pos M]
  rw [sameW f W hw, TraceHecke.eigenT hq hn f he.2, ModularForm.smul_slash,
    sameW f W hw] at ew
  apply TraceHecke.coeffT hq hn (flip f)
  simpa [σ,hdet,TraceHecke.a,coeff] using ew


/-- Commutation with the prime involution. The explicit left factor has
determinant equal to the square of the Bézout identity. -/
private lemma swap [NeZero p] [NeZero N] (A B : ℤ)
    (eq : (p:ℤ)*A - N*B = 1) (f : Form (p*N)) :
    ((flip f : ℍ → ℂ) ∣[(2:ℤ)] PrimeTrace.W eq) =
      ((f : ℍ → ℂ) ∣[(2:ℤ)] PrimeTrace.W eq) ∣[(2:ℤ)] fm (p*N) := by
  let C : SL(2,ℤ) := ⟨!![(N:ℤ)+p,-A-B; -(p:ℤ)*N*(A+B),(p:ℤ)*A^2 + N*B^2], by
    simp [Matrix.det_fin_two]
    have he := congrArg (fun x : ℤ => x^2) eq
    simp only [one_pow] at he
    linear_combination he⟩
  have mem : SpecialLinearGroup.mapGL ℝ C ∈ G (p*N) := by
    refine ⟨C,Gamma0_mem.mpr ?_,rfl⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨-(A+B),by simp [C]; ring⟩
  have e : fm (p*N) * PrimeTrace.W eq =
      SpecialLinearGroup.mapGL ℝ C * (PrimeTrace.W eq * fm (p*N)) := by
    have h := congrArg (fun x : ℤ => (x:ℝ)) eq
    push_cast at h
    apply GeneralLinearGroup.ext
    intro i j
    simp only [GeneralLinearGroup.coe_mul, PrimeTrace.matW, matF, Matrix.mul_apply,
      Fin.sum_univ_two, mapCast]
    fin_cases i <;> fin_cases j <;> simp [C]
    · linear_combination (p:ℝ)*N*h
    · linear_combination (p:ℝ)*h
    · linear_combination -(p:ℝ)^2*N*A*h
    · linear_combination -(p:ℝ)*N*B*h
  change ((f : ℍ → ℂ) ∣[(2:ℤ)] fm (p*N)) ∣[(2:ℤ)] _ = _
  rw [← SlashAction.slash_mul, e, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ mem, SlashAction.slash_mul]

private lemma trace_coeff [NeZero p] [NeZero N] (u : Form (p*N)) (h : Form N) (c : ℂ)
    (HH : (h : ℍ → ℂ) = (-c) • (u : ℍ → ℂ) + U p u) (n : ℕ) :
    coeff h n = -c * coeff u n + coeff u (p*n) := by
  have per : (1 : ℝ) ∈ (G (p*N)).strictPeriods := by simp [G]
  unfold coeff
  rw [HH]
  change (qExpansion 1 (⇑((-c) • u : Form (p*N)) +
    ⇑(up u (dvd_mul_right p N)))).coeff n = _
  rw [ModularForm.qExpansion_add one_pos per ((-c) • u : Form (p*N))
    (up u (dvd_mul_right p N)), map_add, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos per, PowerSeries.coeff_smul, smul_eq_mul,
    HasseWeilUp.coeff]

lemma flip_exact [NeZero p] [NeZero N] (hp : p.Prime) (hpn : ¬ p ∣ N)
    (f : Form (p*N)) (he : Eigen f) (hn : New f) (n : ℕ) :
    coeff (flip f) (p*n) = coeff f p * coeff (flip f) n := by
  have cop := hp.coprime_iff_not_dvd.mpr hpn
  have eq : (p : ℤ) * p.gcdA N - N * (-p.gcdB N) = 1 := by
    rw [mul_neg, sub_neg_eq_add, ← Nat.gcd_eq_gcd_ab, cop.gcd_eq_one]
    norm_num
  obtain ⟨h,hh⟩ := PrimeTrace.trace hp eq (flip f)
  have pos : 0 < (fm (p*N)).val.det := by rw [detF]; exact_mod_cast NeZero.pos (p*N)
  have hs (x : ℂ) : σ (fm (p*N)) x = x := by simp [σ,pos]
  rw [swap _ _ eq, (atkin p N hp _ _ eq f he hn).2, ModularForm.smul_slash, hs] at hh
  have cc := trace_coeff (flip f) h (coeff f p) hh
  have hz : h = 0 := by
    apply lower_vanish _ _ (NeZero.pos N) (dvd_mul_left N p)
      (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos N)) f hn
    intro q hq good i hi
    have hqp : ¬ q ∣ p := fun a => good (dvd_mul_of_dvd_left a _)
    have e := flip_good f he q hq good i hi
    have ep := flip_good f he q hq good (p*i) (Nat.mul_pos hp.pos hi)
    rw [cc, cc, cc, mul_left_comm p q i]
    by_cases hd : q ∣ i
    · rw [if_pos (dvd_mul_of_dvd_right hd p), Nat.mul_div_assoc p hd] at ep
      rw [if_pos hd] at e ⊢
      linear_combination -(coeff f p)*e + ep
    · rw [if_neg (fun h => hd ((hq.dvd_mul.mp h).resolve_left hqp))] at ep
      rw [if_neg hd] at e ⊢
      linear_combination -(coeff f p)*e + ep
  have h0 : coeff h n = 0 := by simp [hz, coeff, UpperHalfPlane.qExpansion_zero]
  linear_combination h0 - cc n


lemma flip_eig (f : Form M) (he : Eigen f) (hn : New f)
    (p : ℕ) (hp : p.Prime) (n : ℕ) (h : 0 < n) :
    coeff (flip f) (p*n) +
      (if p ∣ M then 0 else if p ∣ n then (p : ℂ) * coeff (flip f) (n/p) else 0) =
      coeff f p * coeff (flip f) n := by
  by_cases hd : p ∣ M
  · rw [if_pos hd,add_zero]
    by_cases hs : p^2 ∣ M
    · rw [ESAtPrimes.vanish M (NeZero.pos M) f he hn p hp hs, zero_mul]
      exact ESAtPrimes.weak_vanish (NeZero.pos M) f hn (flip f) (flip_good f he) p hp hs n
    obtain ⟨N,rfl⟩ := hd
    let : NeZero p := ⟨hp.ne_zero⟩
    have hM := NeZero.pos (p*N)
    let : NeZero N := ⟨fun e => by simp [e] at hM⟩
    have hpn : ¬ p ∣ N := fun e => hs (by rw [pow_two]; exact Nat.mul_dvd_mul_left p e)
    exact flip_exact hp hpn f he hn n
  · rw [if_neg hd]
    exact flip_good f he p hp hd n h

private lemma flip_coeff (f : Form M) (he : Eigen f) (hn : New f)
    (n : ℕ) (h : 0 < n) :
    coeff (flip f) n = coeff (flip f) 1 * coeff f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · rw [h1, he.1, mul_one]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    let m := n / p
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd h hd) hp.pos
    have lt : m < n := Nat.div_lt_self h hp.one_lt
    have e := flip_eig f he hn p hp m hm
    have b := he.2 p hp m hm
    have eq : p*m = n := Nat.mul_div_cancel' hd
    rw [eq, ih m lt hm] at e
    rw [eq] at b
    by_cases d : p ∣ M
    · rw [if_pos d] at e b
      linear_combination e - coeff (flip f) 1 * b
    rw [if_neg d] at e b
    by_cases k : p ∣ m
    · rw [if_pos k, ih (m / p) (lt_trans (Nat.div_lt_self hm hp.one_lt) lt)
        (Nat.div_pos (Nat.le_of_dvd hm k) hp.pos)] at e
      rw [if_pos k] at b
      linear_combination e - coeff (flip f) 1 * b
    · rw [if_neg k] at e b
      linear_combination e - coeff (flip f) 1 * b

theorem fricke_eigen (f : Form M) (he : Eigen f) (hn : New f) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℍ, f (ofComplex (-1 / ((M : ℂ) * (z : ℂ)))) =
      c * (z : ℂ)^2 * f z := by
  let c := coeff (flip f) 1
  have eig : (f : ℍ → ℂ) ∣[(2:ℤ)] fm M = c • (f : ℍ → ℂ) :=
    TraceHecke.func_eq (flip f) f c (flip_coeff f he hn)
  have hc : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at eig
    have hf : (f : ℍ → ℂ) = 0 := by
      have eq := congrArg (fun g : ℍ → ℂ => g ∣[(2:ℤ)] (fm M)⁻¹) eig
      simpa [← SlashAction.slash_mul] using eq
    have h1 := he.1
    unfold coeff at h1
    rw [hf, UpperHalfPlane.qExpansion_zero, map_zero] at h1
    exact zero_ne_one h1
  have exactF : HasseAtkin.Exact M M (fm M) := by
    refine ⟨detF M, 0, -1, 1, 0, ?_⟩
    simp [matF]
  exact ⟨M*c, mul_ne_zero (by exact_mod_cast NeZero.ne M) hc,
    HasseAtkin.fricke (NeZero.pos M) f (fm M) exactF c eig⟩

end
end Primitive


/-
# Strong multiplicity one at general level for primitive forms

Omit the square-dividing primes from the exceptional set before applying
the reflection argument. The eigenvalues at these primes already vanish.
This adapts the finite depletion proof in Combined.lean.
-/
namespace Primitive
open scoped ModularForm MatrixGroups
open UpperHalfPlane Function.Periodic
open scoped Classical
noncomputable section

private def Rep (a : ℕ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n => a n * qParam 1 z ^ n) (f z)

private def shift (d : ℕ) (a : ℕ → ℂ) : ℕ → ℂ :=
  fun n => if d ∣ n then a (n/d) else 0

private lemma repShift {a : ℕ → ℂ} {f : ℂ → ℂ} (h : Rep a f)
    (d : ℕ) (hd : 0 < d) : Rep (shift d a) (fun z => f (d*z)) := by
  intro z
  have hi : Function.Injective (fun m : ℕ => d*m) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hd e
  apply (hi.hasSum_iff (by
    intro m hm
    have hv : ¬ d ∣ m := fun ⟨k, hk⟩ => hm ⟨k,hk.symm⟩
    simp [shift, hv])).mp
  let w : ℍ := ⟨d * (z : ℂ), by simp [Complex.mul_im]; exact mul_pos (by positivity) z.im_pos⟩
  have hw : qParam 1 w = qParam 1 z ^ d := by
    change qParam 1 ((d : ℂ) * z) = _
    simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    ring
  have e := h w
  rw [hw] at e
  simpa only [Function.comp_def, shift, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hd,
    pow_mul] using e

private lemma repSub {a b : ℕ → ℂ} {f g : ℂ → ℂ} (h : Rep a f) (k : Rep b g) :
    Rep (fun n => a n - b n) (fun z => f z - g z) := by
  intro z
  simpa only [sub_mul] using (h z).sub (k z)

private lemma repAdd {a b : ℕ → ℂ} {f g : ℂ → ℂ} (h : Rep a f) (k : Rep b g) :
    Rep (fun n => a n + b n) (fun z => f z + g z) := by
  intro z
  simpa only [add_mul] using (h z).add (k z)

private lemma repScale (c : ℂ) {a : ℕ → ℂ} {f : ℂ → ℂ} (h : Rep a f) :
    Rep (fun n => c * a n) (fun z => c * f z) := by
  intro z
  simpa only [mul_assoc] using (h z).mul_left c

private lemma repUnique {a b : ℕ → ℂ} {f g : ℂ → ℂ} (h : Rep a f) (k : Rep b g)
    (eq : ∀ z : ℍ, f z = g z) : a = b := by
  funext n
  apply sub_eq_zero.mp
  have j : ∀ z : ℍ, HasSum (fun m => (a m - b m) • qParam 1 z ^ m)
      ((0 : CuspForm 𝒮ℒ 2) z) := by
    intro z
    simpa [eq z, smul_eq_mul] using repSub h k z
  have e := ModularFormClass.qExpansion_coeff_unique (c := fun m => a m - b m)
    (f := (0 : CuspForm 𝒮ℒ 2)) (by norm_num : (0 : ℝ) < 1) (by simp) j n
  have d := ModularFormClass.qExpansion_coeff_unique (c := fun _ => (0 : ℂ))
    (f := (0 : CuspForm 𝒮ℒ 2)) (by norm_num : (0 : ℝ) < 1) (by simp)
    (by intro z; simp) n
  exact e.trans d.symm

private def cut (S : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) :=
  if ∀ q ∈ S, ¬ q ∣ n then a n else 0

@[simp] private lemma cut_empty (a : ℕ → ℂ) : cut ∅ a = a := by
  funext n
  simp [cut]

private lemma cutmul (S : Finset ℕ) (pr : ∀ q ∈ S, Nat.Prime q)
    (p : ℕ) (hp : Nat.Prime p) (hnot : p ∉ S) (n : ℕ) :
    (∀ q ∈ S, ¬ q ∣ p*n) ↔ (∀ q ∈ S, ¬ q ∣ n) := by
  constructor
  · exact fun h q hq hd => h q hq (dvd_mul_of_dvd_right hd _)
  · intro h q hq hd
    rcases (pr q hq).dvd_mul.mp hd with hd | hd
    · exact hnot ((Nat.prime_dvd_prime_iff_eq (pr q hq) hp).mp hd ▸ hq)
    · exact h q hq hd

private def eig (M : ℕ) (a : ℕ → ℂ) :=
  ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
    a (p * n) + (if p ∣ M then 0 else if p ∣ n then (p : ℂ) * a (n / p) else 0) =
      a p * a n

private lemma cutInsert {M : ℕ} {a : ℕ → ℂ} (ha : eig M a) (h0 : a 0 = 0)
    (S : Finset ℕ) (pr : ∀ q ∈ S, Nat.Prime q)
    (p : ℕ) (hp : Nat.Prime p) (hnot : p ∉ S) :
    cut (insert p S) a = fun n =>
      cut S a n - a p * shift p (cut S a) n +
      (if p ∣ M then 0 else (p : ℂ) * shift (p*p) (cut S a) n) := by
  funext n
  by_cases hd : p ∣ n
  · obtain ⟨k, rfl⟩ := hd
    have e := cutmul S pr p hp hnot
    have he : p*p ∣ p*k ↔ p ∣ k := Nat.mul_dvd_mul_iff_left hp.pos
    simp only [cut, Finset.forall_mem_insert, dvd_mul_right, not_true, false_and, if_false,
      shift, if_true, Nat.mul_div_cancel_left _ hp.pos, he, e k]
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [h0]
    have r := ha p hp k hk
    by_cases h : p ∣ k
    · obtain ⟨l,rfl⟩ := h
      simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hp.pos,
        ← Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hp.pos), e l] at r ⊢
      split_ifs at r ⊢ <;> first | ring1 | linear_combination -r
    · simp only [h, if_false] at r ⊢
      split_ifs at r ⊢ <;> first | ring1 | linear_combination -r
  · have hh : ¬ p * p ∣ n := fun h => hd (dvd_of_mul_right_dvd h)
    simp [cut, shift, hd, hh]

private lemma awayEq {M : ℕ} {a b : ℕ → ℂ} (ha : eig M a) (hb : eig M b)
    (zero : a 0 = b 0) (one : a 1 = b 1) (S : Finset ℕ)
    (eq : ∀ q : ℕ, q.Prime → q ∉ S → a q = b q) :
    cut S a = cut S b := by
  have same : ∀ n : ℕ, (∀ q ∈ S, ¬ q ∣ n) → a n = b n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h0 : n = 0
      · exact h0.symm ▸ zero
      by_cases h1 : n = 1
      · exact h1.symm ▸ one
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
      have hm := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) hp.pos
      have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero h0) hp.one_lt
      have sub (m : ℕ) (h : m ∣ n) (hlt : m < n) := ih m hlt
        (fun q hq H => hn q hq (dvd_trans H h))
      have u := ha p hp _ hm
      have v := hb p hp _ hm
      rw [Nat.mul_div_cancel' hd, eq _ hp (fun h => hn p h hd),
        sub _ (Nat.div_dvd_of_dvd hd) hlt] at u
      rw [Nat.mul_div_cancel' hd] at v
      by_cases hk : p ∣ n / p
      · rw [sub _ (dvd_trans (Nat.div_dvd_of_dvd hk) (Nat.div_dvd_of_dvd hd))
          (lt_of_le_of_lt (Nat.div_le_self _ p) hlt)] at u
        exact add_right_cancel (u.trans v.symm)
      · simp [hk] at u v
        exact u.trans v.symm
  funext n
  unfold cut
  split
  · exact same _ ‹_›
  · rfl

private def len (M : ℕ) (S : Finset ℕ) := ∏ p ∈ S, if p ∣ M then p else p*p
private def rev (M d : ℕ) (z : ℂ) : ℂ := -1 / ((M : ℂ) * d * z)

private def code (M : ℕ) (S : Finset ℕ) (q : ℕ) : ℂ :=
  if q ∈ S then (if q ∣ M then 1 - (q : ℂ)^2 else 1 - q) else 1

private def good (M : ℕ) (S : Finset ℕ) (a r : ℕ → ℂ) :=
  r 1 ≠ 0 ∧ ∀ q : ℕ, q.Prime → r q = code M S q * a q * r 1

private lemma badStep {M : ℕ} {S : Finset ℕ} {a r : ℕ → ℂ} (g : good M S a r)
    (p : ℕ) (hp : p.Prime) (hM : p ∣ M) (hs : p ∉ S) (sign : a p ^ 2 = 1) :
    good M (insert p S) a (fun n => (p : ℂ)^2 * shift p r n - a p * r n) := by
  have hn : ¬ p ∣ 1 := hp.not_dvd_one
  have hne : a p ≠ 0 := fun hz => by simp [hz] at sign
  refine ⟨by simpa [shift, hn] using mul_ne_zero hne g.1, ?_⟩
  intro q hq
  by_cases e : q = p
  · subst q
    simp only [shift, dvd_refl, if_true, Nat.div_self hp.pos, hn, if_false, g.2 p hp, code,
      Finset.mem_insert_self, hs, hM]
    linear_combination -(p : ℂ)^2 * r 1 * sign
  · have h : ¬ p ∣ q := mt (Nat.prime_dvd_prime_iff_eq hp hq).mp (Ne.symm e)
    simp only [shift, hn, h, if_false, g.2 q hq, code, Finset.mem_insert, e, false_or]
    ring

private lemma goodStep {M : ℕ} {S : Finset ℕ} {a r : ℕ → ℂ} (g : good M S a r)
    (p : ℕ) (hp : p.Prime) (hM : ¬ p ∣ M) (hs : p ∉ S) :
    good M (insert p S) a (fun n =>
      ((p : ℂ)*p)^2 * shift (p*p) r n - (a p * (p : ℂ)^2) * shift p r n + p * r n) := by
  have hn : ¬ p ∣ 1 := hp.not_dvd_one
  have hn' : ¬ p*p ∣ 1 := fun h => hn (dvd_of_mul_right_dvd h)
  have hne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨by simpa [shift, hn, hn'] using mul_ne_zero hne g.1, ?_⟩
  intro q hq
  have hd : ¬ p*p ∣ q := by
    intro h
    have h' := (Nat.prime_dvd_prime_iff_eq hp hq).mp (dvd_of_mul_right_dvd h)
    subst q
    exact hn ((Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa using h : p*p ∣ p*1))
  by_cases e : q = p
  · subst q
    simp only [shift, hd, dvd_refl, if_true, Nat.div_self hp.pos, hn, hn', if_false,
      g.2 p hp, code, Finset.mem_insert_self, hs, hM]
    ring
  · have h : ¬ p ∣ q := mt (Nat.prime_dvd_prime_iff_eq hp hq).mp (Ne.symm e)
    simp only [shift, hn, hn', hd, h, if_false, g.2 q hq, code, Finset.mem_insert, e, false_or]
    ring


private def stretch (d : ℕ) (hd : 0 < d) (z : ℍ) : ℍ :=
  ⟨d * (z : ℂ), by simp [Complex.mul_im]; exact mul_pos (by positivity) z.im_pos⟩

private lemma rev_eq (M d p : ℕ) (z : ℂ) :
    rev M (p*d) z = rev M d (p*z) := by
  simp only [rev, Nat.cast_mul]
  congr 1
  ring

private lemma rev_cancel (M d p : ℕ) (hp : 0 < p) (z : ℂ) :
    (p : ℂ) * rev M (p*d) z = rev M d z := by
  have hne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold rev
  rw [Nat.cast_mul, show (M : ℂ) * (p*d) * z = p * ((M : ℂ) * d * z) by ring,
    div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hne]

private lemma deplete {M : ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : Rep a f) (h0 : a 0 = 0) (h1 : a 1 = 1) (ha : eig M a)
    (c : ℂ) (hc : c ≠ 0) (fe : ∀ z : ℍ, f (rev M 1 z) = c * (z : ℂ)^2 * f z)
    (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p)
    (sign : ∀ p ∈ S, Nat.Prime p → p ∣ M → a p ^ 2 = 1) :
    ∃ (F G : ℂ → ℂ) (r : ℕ → ℂ), Rep (cut S a) F ∧ Rep r G ∧ good M S a r ∧
      ∀ z : ℍ, F (rev M (len M S) z) = (z : ℂ)^2 * G z := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨f, fun z => c * f z, fun n => c * a n, by simpa using hf, repScale c hf,
      ⟨by simpa [h1] using hc, ?_⟩, ?_⟩
    · intro q _
      simp [code, h1, mul_comm]
    · intro z
      simp only [len, Finset.prod_empty, fe]
      ring
  | @insert p S hs ih =>
    have hp := pr p (Finset.mem_insert_self p S)
    have t : ∀ q ∈ S, Nat.Prime q := fun q h => pr q (Finset.mem_insert_of_mem h)
    obtain ⟨F,G,r,hF,hG,gr,e⟩ := ih t (fun q h => sign q (Finset.mem_insert_of_mem h))
    rw [cutInsert ha h0 S t p hp hs]
    have e1 := fun (z : ℍ) => e (stretch p hp.pos z)
    by_cases hM : p ∣ M
    · simp only [hM, if_true, add_zero]
      refine ⟨_,_,_, repSub hF (repScale (a p) (repShift hF p hp.pos)),
        repSub (repScale ((p : ℂ)^2) (repShift hG p hp.pos)) (repScale (a p) hG),
        badStep gr p hp hM hs (sign p (Finset.mem_insert_self p S) hp hM), ?_⟩
      intro z
      have w := e1 z
      change F (rev M (len M S) (p*(z : ℂ))) = (p*(z : ℂ))^2 * G (p*(z : ℂ)) at w
      rw [← rev_eq] at w
      simp only [len, Finset.prod_insert hs, hM, if_true] at w ⊢
      rw [w, rev_cancel M _ p hp.pos, show F (rev M (∏ q ∈ S, if q ∣ M then q else q*q) z)
        = _ from e z]
      ring
    · simp only [hM, if_false]
      have hpp := Nat.mul_pos hp.pos hp.pos
      refine ⟨_,_,_, repAdd (repSub hF (repScale (a p) (repShift hF p hp.pos)))
          (repScale (p : ℂ) (repShift hF (p*p) hpp)),
        repAdd (repSub (repScale (((p : ℂ)*p)^2) (repShift hG (p*p) hpp))
          (repScale (a p * (p : ℂ)^2) (repShift hG p hp.pos))) (repScale (p : ℂ) hG),
        goodStep gr p hp hM hs, ?_⟩
      intro z
      have w := e1 z
      have v := e (stretch (p*p) hpp z)
      simp only [stretch, ← rev_eq] at w v
      rw [show len M (insert p S) = p*p * len M S from by simp [len, hs, hM]]
      have cancel : (p : ℂ) * rev M (p*p*len M S) z = rev M (p*len M S) z := by
        rw [Nat.mul_assoc, rev_cancel _ _ _ hp.pos]
      rw [v, cancel, w, rev_cancel _ _ _ hpp, e]
      push_cast
      ring

private lemma code_ne (M : ℕ) (S : Finset ℕ) (p : ℕ) (hp : p.Prime) : code M S p ≠ 0 := by
  unfold code
  split
  · split
    · apply sub_ne_zero.mpr
      exact_mod_cast (show (1 : ℕ) ≠ p ^ 2 by have := hp.one_lt; nlinarith)
    · apply sub_ne_zero.mpr
      exact_mod_cast hp.ne_one.symm
  · exact one_ne_zero

private lemma posLen (M : ℕ) (S : Finset ℕ) (pr : ∀ q ∈ S, Nat.Prime q) :
    0 < len M S := by
  apply Finset.prod_pos
  intro q hq
  have := (pr q hq).pos
  split <;> positivity

private lemma rev_mem (M d : ℕ) (hM : 0 < M) (hd : 0 < d) (z : ℍ) :
    0 < (rev M d z).im := by
  simp only [rev, Complex.div_im, Complex.neg_im, Complex.one_im, Complex.neg_re, Complex.one_re,
    Complex.mul_re, Complex.mul_im, Complex.natCast_im, Complex.natCast_re]
  have hz := z.im_pos
  have hm' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hd'' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd' : 0 < Complex.normSq ((M : ℂ) * d * z) :=
    Complex.normSq_pos.mpr (mul_ne_zero (mul_ne_zero hm' hd'') z.ne_zero)
  simp only [neg_zero, zero_mul, mul_zero, sub_zero, add_zero, neg_one_mul,
    zero_sub, neg_div, neg_neg, zero_div]
  exact div_pos (mul_pos (mul_pos (show (0 : ℝ) < M by exact_mod_cast hM)
    (show (0 : ℝ) < d by exact_mod_cast hd)) hz) hd'

private lemma compare {M : ℕ} (hM : 0 < M) {a b : ℕ → ℂ} {f g : ℂ → ℂ}
    (hf : Rep a f) (hg : Rep b g) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1) (ha : eig M a) (hb : eig M b)
    (fa : ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℍ, f (rev M 1 z) = c * (z : ℂ)^2 * f z)
    (fb : ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℍ, g (rev M 1 z) = c * (z : ℂ)^2 * g z)
    (S : Finset ℕ) (pr : ∀ q ∈ S, Nat.Prime q) (eq : ∀ q : ℕ, q.Prime → q ∉ S → a q = b q)
    (sa : ∀ p ∈ S, Nat.Prime p → p ∣ M → a p ^ 2 = 1)
    (sb : ∀ p ∈ S, Nat.Prime p → p ∣ M → b p ^ 2 = 1) :
    ∀ z : ℍ, f z = g z := by
  obtain ⟨c,hc,fc⟩ := fa
  obtain ⟨d,hd,fd⟩ := fb
  obtain ⟨F,G,r,hF,hG,gr,e⟩ := deplete hf ha0 ha1 ha c hc fc S pr sa
  obtain ⟨U,V,s,hU,hV,gs,t⟩ := deplete hg hb0 hb1 hb d hd fd S pr sb
  rw [awayEq ha hb (ha0.trans hb0.symm) (ha1.trans hb1.symm) S eq] at hF
  have same : r = s := by
    apply repUnique hG hV
    intro z
    let y : ℍ := ⟨rev M (len M S) z, rev_mem _ _ hM (posLen _ _ pr) z⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 z.ne_zero)
    rw [← e, ← t]
    exact (hF y).unique (hU y)
  subst s
  have atp (q : ℕ) (hq : q.Prime) : a q = b q := by
    apply mul_left_cancel₀ (code_ne M S q hq)
    apply mul_right_cancel₀ gr.1
    exact (gr.2 q hq).symm.trans (gs.2 q hq)
  have all := awayEq ha hb (ha0.trans hb0.symm) (ha1.trans hb1.symm) ∅ (fun q hq _ => atp q hq)
  have ab : a = b := by simpa using all
  subst b
  exact fun z => (hf z).unique (hg z)

theorem multiplicity (M : ℕ) (hM : 0 < M) (f g : Form M)
    (hf : Eigen f) (nf : New f) (hg : Eigen g) (ng : New g)
    (B : ℕ) (hB : 0 < B) (eq : ∀ p : ℕ, p.Prime → ¬ p ∣ B → coeff f p = coeff g p) :
    f = g := by
  let : NeZero M := ⟨hM.ne'⟩
  let Γ := (CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have per : (1 : ℝ) ∈ Γ.strictPeriods := by simp [Γ]
  have rep (h : Form M) : Rep (coeff h) (fun z => h (ofComplex z)) := by
    intro z
    simpa [coeff] using ModularForm.hasSum_qExpansion h one_pos per z
  let S := B.primeFactors.filter (fun q : ℕ => ¬ q^2 ∣ M)
  have prime : ∀ q ∈ S, Nat.Prime q :=
    fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have same (q : ℕ) (hq : q.Prime) (hn : q ∉ S) : coeff f q = coeff g q := by
    by_cases sq : q^2 ∣ M
    · rw [ESAtPrimes.vanish M hM f hf nf q hq sq, ESAtPrimes.vanish M hM g hg ng q hq sq]
    exact eq q hq (fun d => hn (Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq,d,hB.ne'⟩,sq⟩))
  have e := compare hM (rep f) (rep g)
    (CuspFormClass.qExpansion_coeff_zero f one_pos per)
    (CuspFormClass.qExpansion_coeff_zero g one_pos per)
    hf.1 hg.1 hf.2 hg.2
    (by simpa [rev] using fricke_eigen f hf nf)
    (by simpa [rev] using fricke_eigen g hg ng) S prime same
    (fun p h hp hd => exact_sign hM f hf nf p hp hd (Finset.mem_filter.mp h).2)
    (fun p h hp hd => exact_sign hM g hg ng p hp hd (Finset.mem_filter.mp h).2)
  ext z
  simpa using e z

end
end Primitive
end GeneralLevel

namespace ProposalCH1Bridge

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open GeneralLevel GeneralLevel.HasseWeilUp GeneralLevel.WeakModularity GeneralLevel.HasseHecke GeneralLevel.Primitive
open scoped Classical MatrixGroups UpperHalfPlane ModularForm

noncomputable section

private lemma up_apply {N p : ℕ} [NeZero N] [NeZero p] (f : Form N) (hp : p.Prime)
    (hpN : p ∣ N) (τ : ℍ) :
    up f hpN τ =
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) := by
  change (U p f) τ = _
  unfold U
  rw [Finset.sum_apply]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hD_eq : ∀ i : Fin p, D i • τ = ofComplex (((τ : ℂ) + (i.val : ℂ)) / (p : ℂ)) := by
    intro i
    apply UpperHalfPlane.ext
    have him : 0 < (((τ : ℂ) + (i.val : ℂ)) / (p : ℂ)).im := by
      rw [div_eq_mul_inv, Complex.mul_im]
      have hinv_im : ((p : ℂ)⁻¹).im = 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
      have hinv_re : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [hinv_im, hinv_re, mul_zero, zero_add, Complex.add_im, Complex.natCast_im, add_zero]
      exact mul_pos τ.im_pos (inv_pos.mpr hp_pos)
    rw [actD, ofComplex_apply_of_im_pos him]
  simp_rw [slashD, hD_eq]
  rw [← Finset.sum_div, div_eq_inv_mul]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j => f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) p

private lemma hecke_apply_eq {N p : ℕ} [NeZero N] [NeZero p] (f : Form N) (hp : p.Prime)
    (hpN : ¬ p ∣ N) (τ : ℍ) :
    hecke f hp hpN τ =
      (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) := by
  have h1 : (hecke f hp hpN : ℍ → ℂ) τ = ((f : ℍ → ℂ) ∣[(2 : ℤ)] V p) τ +
      ∑ i : Fin p, ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) τ := by
    change (raised p f : ℍ → ℂ) τ = _
    rw [action, slashSum, Finset.sum_apply, Fintype.sum_option]
    simp [GoodCosets.Dext, E_eq_V]
  rw [h1, slashV]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hV_eq : V p • τ = ofComplex ((p : ℂ) * (τ : ℂ)) := by
    apply UpperHalfPlane.ext
    have him : 0 < ((p : ℂ) * (τ : ℂ)).im := by
      rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos hp_pos τ.im_pos
    rw [actV, ofComplex_apply_of_im_pos him]
  have hD_eq : ∀ i : Fin p, D i • τ = ofComplex (((τ : ℂ) + (i.val : ℂ)) / (p : ℂ)) := by
    intro i
    apply UpperHalfPlane.ext
    have him : 0 < (((τ : ℂ) + (i.val : ℂ)) / (p : ℂ)).im := by
      rw [div_eq_mul_inv, Complex.mul_im]
      have hinv_im : ((p : ℂ)⁻¹).im = 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
      have hinv_re : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [hinv_im, hinv_re, mul_zero, zero_add, Complex.add_im, Complex.natCast_im, add_zero]
      exact mul_pos τ.im_pos (inv_pos.mpr hp_pos)
    rw [actD, ofComplex_apply_of_im_pos him]
  rw [hV_eq, mul_comm (f _)]
  congr 1
  simp_rw [slashD, hD_eq]
  rw [← Finset.sum_div, div_eq_inv_mul]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j => f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) p

private lemma form_ext_coeff {N : ℕ} [NeZero N] (f g : Form N)
    (h : ∀ n : ℕ, coeff f n = coeff g n) : f = g := by
  have per : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have hq0 : qExpansion 1 (ModularFormClass.modularForm (f - g)) = 0 := by
    ext n
    change (qExpansion 1 (⇑f - ⇑g)).coeff n = 0
    rw [ModularForm.qExpansion_sub one_pos per f g, map_sub]
    exact sub_eq_zero.mpr (h n)
  have hmod0 : ModularFormClass.modularForm (f - g) = 0 :=
    (ModularForm.qExpansion_eq_zero_iff one_pos per _).mp hq0
  apply sub_eq_zero.mp
  ext z
  exact DFunLike.congr_fun hmod0 z

private def upLin {N p : ℕ} [NeZero N] [NeZero p] (hp : p.Prime) (hpN : p ∣ N) :
    Module.End ℂ (Form N) where
  toFun f := up f hpN
  map_add' f g := by
    ext τ
    simp only [CuspForm.coe_add, Pi.add_apply, up_apply _ hp hpN]
    rw [Finset.sum_add_distrib]; ring
  map_smul' c f := by
    ext τ
    simp only [CuspForm.coe_smul, Pi.smul_apply, smul_eq_mul, up_apply _ hp hpN, RingHom.id_apply]
    rw [← Finset.mul_sum]; ring

private lemma upLin_comm {N p r : ℕ} [NeZero N] [NeZero p] [NeZero r]
    (hp : p.Prime) (hpN : p ∣ N) (hr : r.Prime) (hrN : r ∣ N) :
    upLin hp hpN * upLin hr hrN = upLin hr hrN * upLin hp hpN := by
  apply LinearMap.ext; intro f
  apply form_ext_coeff; intro n
  change (qExpansion 1 (up (up f hrN) hpN)).coeff n = (qExpansion 1 (up (up f hpN) hrN)).coeff n
  rw [HasseWeilUp.coeff, HasseWeilUp.coeff, HasseWeilUp.coeff, HasseWeilUp.coeff]
  congr 1; ring

private lemma hecke_up_comm {N p q : ℕ} [NeZero N] [NeZero p] [NeZero q]
    (hp : p.Prime) (hpN : p ∣ N) (hq : q.Prime) (hqN : ¬ q ∣ N) (f : Form N) :
    hecke (up f hpN) hq hqN = up (hecke f hq hqN) hpN := by
  apply form_ext_coeff; intro n
  have hne : q ≠ p := fun h => hqN (h ▸ hpN)
  have hcop : q.Coprime p := (Nat.coprime_primes hq hp).mpr hne
  have hq_pn : q ∣ p * n ↔ q ∣ n := hcop.dvd_mul_left
  change (qExpansion 1 (hecke (up f hpN) hq hqN)).coeff n =
    (qExpansion 1 (up (hecke f hq hqN) hpN)).coeff n
  rw [HasseHecke.coeff, HasseWeilUp.coeff, HasseWeilUp.coeff, HasseWeilUp.coeff, HasseHecke.coeff]
  by_cases hqn : q ∣ n
  · have hqpn : q ∣ p * n := hq_pn.mpr hqn
    have hdiv : p * n / q = p * (n / q) := Nat.mul_div_assoc p hqn
    have hmul : p * (q * n) = q * (p * n) := by ring
    simp only [hqn, hqpn, ↓reduceIte, hdiv, hmul]
  · have hqpn : ¬ q ∣ p * n := mt hq_pn.mp hqn
    have hmul : p * (q * n) = q * (p * n) := by ring
    simp only [hqn, hqpn, ↓reduceIte, hmul]

private lemma up_involution_on_good_new {N p : ℕ} [NeZero N] [NeZero p]
    (hsq : Squarefree N) (hp : p.Prime) (hpN : p ∣ N) (a : ℕ → ℂ)
    (hnew : ∀ D : ℕ, 0 < D → D ∣ N → D < N →
      ¬ ∃ g : Form D, g ≠ 0 ∧ ∀ q : ℕ, q.Prime → ¬ (q ∣ N) → ∀ τ : ℍ,
        (q : ℂ) * g (ofComplex ((q : ℂ) * (τ : ℂ))) +
          ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
          a q * g τ)
    (h : Form N)
    (hgood : ∀ q : ℕ, q.Prime → ¬ (q ∣ N) → ∀ τ : ℍ,
      (q : ℂ) * h (ofComplex ((q : ℂ) * (τ : ℂ))) +
        ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q, h (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
        a q * h τ) :
    up (up h hpN) hpN = h := by
  obtain ⟨M, rfl⟩ := hpN
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 => NeZero.ne (p * M) (by simp [h0])
  haveI : NeZero M := ⟨hM_pos.ne'⟩
  have hpM : ¬ p ∣ M := by
    intro hdiv
    have hsq' := (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp
    exact hsq' (Nat.mul_dvd_mul_left p hdiv)
  have hcop : p.Coprime M := hp.coprime_iff_not_dvd.mpr hpM
  have hab : (p : ℤ) * p.gcdA M - (M : ℤ) * (-p.gcdB M) = 1 := by
    rw [mul_neg, sub_neg_eq_add, ← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one]; norm_num
  let W := PrimeTrace.W hab
  have hW_neg : ∀ u : Form (p * M),
      (∀ q : ℕ, q.Prime → ¬ (q ∣ p * M) → ∀ τ : ℍ,
        (q : ℂ) * u (ofComplex ((q : ℂ) * (τ : ℂ))) +
          ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q, u (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
          a q * u τ) →
      (up u (dvd_mul_right p M) : ℍ → ℂ) = -((u : ℍ → ℂ) ∣[(2 : ℤ)] W) := by
    intro u hugood
    obtain ⟨k, hk⟩ := PrimeTrace.trace hp hab u
    have hk0 : k = 0 := by
      by_contra hkne
      apply hnew M hM_pos (dvd_mul_left M p)
        (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hM_pos)
      refine ⟨k, hkne, fun q hq hqN τ => ?_⟩
      letI : NeZero q := ⟨hq.ne_zero⟩
      have hqM : ¬ q ∣ M := fun hd => hqN (dvd_mul_of_dvd_right hd p)
      rw [← hecke_apply_eq k hq hqM τ]
      have hcomm_U : slashSum q (U p u) = a q • (U p u) := by
        have h1 : hecke (up u (dvd_mul_right p M)) hq hqN = up (hecke u hq hqN) (dvd_mul_right p M) :=
          hecke_up_comm hp (dvd_mul_right p M) hq hqN u
        have h2 : hecke u hq hqN = a q • u := by
          ext z; rw [hecke_apply_eq u hq hqN z]; exact hugood q hq hqN z
        rw [h2] at h1
        have h3 : up (a q • u) (dvd_mul_right p M) = a q • up u (dvd_mul_right p M) :=
          (upLin hp (dvd_mul_right p M)).map_smul (a q) u
        rw [h3] at h1
        have h4 : (hecke (up u (dvd_mul_right p M)) hq hqN : ℍ → ℂ) = slashSum q (U p u) :=
          action q (up u (dvd_mul_right p M))
        rw [← h4, h1]; rfl
      have hcomm_W : slashSum q ((u : ℍ → ℂ) ∣[(2 : ℤ)] W) = a q • ((u : ℍ → ℂ) ∣[(2 : ℤ)] W) := by
        rw [HasseWeilCommute.commute hp.pos hq hqN _ _ hab W (by simpa using PrimeTrace.matW hab) u]
        have hu_slash : slashSum q u = a q • (u : ℍ → ℂ) := by
          rw [← action q u]
          funext z; change hecke u hq hqN z = a q * u z
          rw [hecke_apply_eq u hq hqN z]; exact hugood q hq hqN z
        rw [hu_slash, ModularForm.smul_slash]
        have hw : 0 < W.val.det := by
          have e : (p : ℝ) * p.gcdA M - (M : ℝ) * (-p.gcdB M) = 1 := by exact_mod_cast hab
          have d : W.val.det = (p : ℝ) := by
            rw [PrimeTrace.matW hab]; simp [Matrix.det_fin_two]; linear_combination (p : ℝ) * e
          rw [d]; exact_mod_cast hp.pos
        simp [σ, hw]
      have hslash_add : slashSum q (k : ℍ → ℂ) = a q • (k : ℍ → ℂ) := by
        rw [hk]
        have hlin : slashSum q (((u : ℍ → ℂ) ∣[(2 : ℤ)] W) + U p u) =
            slashSum q ((u : ℍ → ℂ) ∣[(2 : ℤ)] W) + slashSum q (U p u) := by
          unfold slashSum; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => SlashAction.add_slash ..
        rw [hlin, hcomm_W, hcomm_U, smul_add]
      have hk_eq : (hecke k hq hqM : ℍ → ℂ) = a q • (k : ℍ → ℂ) := (action q k).trans hslash_add
      exact congrFun hk_eq τ
    rw [hk0] at hk
    exact eq_neg_of_add_eq_zero_right (show ((u : ℍ → ℂ) ∣[(2 : ℤ)] W) + U p u = 0 from hk.symm)
  have hup_good : ∀ q : ℕ, q.Prime → ¬ (q ∣ p * M) → ∀ τ : ℍ,
      (q : ℂ) * (up h (dvd_mul_right p M)) (ofComplex ((q : ℂ) * (τ : ℂ))) +
        ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q,
          (up h (dvd_mul_right p M)) (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
        a q * (up h (dvd_mul_right p M)) τ := by
    intro q hq hqN τ
    letI : NeZero q := ⟨hq.ne_zero⟩
    rw [← hecke_apply_eq (up h (dvd_mul_right p M)) hq hqN τ,
      hecke_up_comm hp (dvd_mul_right p M) hq hqN h]
    have h1 : hecke h hq hqN = a q • h := by
      ext z; rw [hecke_apply_eq h hq hqN z]; exact hgood q hq hqN z
    rw [h1]
    have h2 : up (a q • h) (dvd_mul_right p M) = a q • up h (dvd_mul_right p M) :=
      (upLin hp (dvd_mul_right p M)).map_smul (a q) h
    rw [h2]; rfl
  have h1 := hW_neg h hgood
  have h2 := hW_neg (up h (dvd_mul_right p M)) hup_good
  ext τ
  have h3 : (up (up h (dvd_mul_right p M)) (dvd_mul_right p M) : ℍ → ℂ) = (h : ℍ → ℂ) := by
    rw [h2, h1, SlashAction.neg_slash, neg_neg, ← SlashAction.slash_mul]
    exact HasseAtkin.invSq hp.pos h W _ _ hab (by simpa using PrimeTrace.matW hab)
  exact congrFun h3 τ

private lemma simultaneous_eigen_to_Eigen_New {N : ℕ} [NeZero N] (a : ℕ → ℂ) (ε : ℕ → ℤ)
    (g : Form N) (hg_ne : g ≠ 0)
    (hgood : ∀ q : ℕ, q.Prime → ¬ (q ∣ N) → ∀ τ : ℍ,
      (q : ℂ) * g (ofComplex ((q : ℂ) * (τ : ℂ))) +
        ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
        a q * g τ)
    (hbad : ∀ (p : ℕ) (hp : p.Prime) (hpN : p ∣ N),
      letI : NeZero p := ⟨hp.ne_zero⟩
      up g hpN = (ε p : ℂ) • g)
    (hnew : ∀ D : ℕ, 0 < D → D ∣ N → D < N →
      ¬ ∃ h : Form D, h ≠ 0 ∧ ∀ q : ℕ, q.Prime → ¬ (q ∣ N) → ∀ τ : ℍ,
        (q : ℂ) * h (ofComplex ((q : ℂ) * (τ : ℂ))) +
          ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q, h (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
          a q * h τ) :
    ∃ g' : Form N, Eigen g' ∧ New g' ∧
      (∀ q : ℕ, q.Prime → ¬ (q ∣ N) → coeff g' q = a q) ∧
      (∀ p : ℕ, p.Prime → p ∣ N → coeff g' p = (ε p : ℂ)) := by
  have per : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have hrec_g : ∀ p : ℕ, p.Prime → ∀ n : ℕ,
      coeff g (p * n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * coeff g (n / p) else 0) =
        (if p ∣ N then (ε p : ℂ) else a p) * coeff g n := by
    intro p hp n
    letI : NeZero p := ⟨hp.ne_zero⟩
    by_cases hpN : p ∣ N
    · simp only [hpN, ↓reduceIte, add_zero]
      have h1 := hbad p hp hpN
      have h2 := congrArg (fun u : Form N => (qExpansion 1 u).coeff n) h1
      rw [HasseWeilUp.coeff, CuspForm.coe_smul, ModularForm.qExpansion_smul one_pos per] at h2
      dsimp only [Primitive.coeff]
      simpa only [PowerSeries.coeff_smul, smul_eq_mul] using h2
    · simp only [hpN, ↓reduceIte]
      have h1 : hecke g hp hpN = a p • g := by
        ext τ; rw [hecke_apply_eq g hp hpN τ]; exact hgood p hp hpN τ
      have h2 := congrArg (fun u : Form N => (qExpansion 1 u).coeff n) h1
      rw [HasseHecke.coeff, CuspForm.coe_smul, ModularForm.qExpansion_smul one_pos per] at h2
      dsimp only [Primitive.coeff]
      simpa only [PowerSeries.coeff_smul, smul_eq_mul] using h2
  have hc1_ne : coeff g 1 ≠ 0 := by
    intro hc1
    have hall : ∀ n : ℕ, coeff g n = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rcases n with _ | _ | m
        · exact CuspFormClass.qExpansion_coeff_zero g one_pos per
        · exact hc1
        · obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (show m + 2 ≠ 1 by omega)
          have hk_lt : k < m + 2 := by
            have hk_pos : 0 < k := by
              by_contra h0; have : k = 0 := by omega
              rw [this, mul_zero] at hk; omega
            have hp2 : 2 ≤ p := hp.two_le
            nlinarith
          have hr := hrec_g p hp k
          rw [ih k hk_lt, ih (k / p) (lt_of_le_of_lt (Nat.div_le_self k p) hk_lt),
            mul_zero, mul_zero, ite_self, ite_self, add_zero] at hr
          rwa [hk]
    exact hg_ne (form_ext_coeff g 0 fun n => by
      rw [hall n]; change (0 : ℂ) = (qExpansion 1 (0 : ℍ → ℂ)).coeff n
      rw [UpperHalfPlane.qExpansion_zero]; rfl)
  let α : ℂ := (coeff g 1)⁻¹
  let g' : Form N := α • g
  have hcg' : ∀ n : ℕ, Primitive.coeff g' n = α * Primitive.coeff g n := fun n => by
    change (qExpansion 1 (⇑(α • g))).coeff n = _
    rw [CuspForm.coe_smul, ModularForm.qExpansion_smul one_pos per]
    simp only [PowerSeries.coeff_smul, smul_eq_mul]; rfl
  have hc1' : coeff g' 1 = 1 := by rw [hcg' 1]; exact inv_mul_cancel₀ hc1_ne
  have hrec' : ∀ p : ℕ, p.Prime → ∀ n : ℕ,
      coeff g' (p * n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * coeff g' (n / p) else 0) =
        (if p ∣ N then (ε p : ℂ) else a p) * coeff g' n := by
    intro p hp n
    have hr := hrec_g p hp n
    rw [hcg' (p * n), hcg' n]
    by_cases hpN : p ∣ N
    · simp only [hpN, ↓reduceIte, add_zero] at hr ⊢
      linear_combination α * hr
    · by_cases hpn : p ∣ n
      · simp only [hpN, hpn, ↓reduceIte] at hr ⊢
        rw [hcg' (n / p)]
        linear_combination α * hr
      · simp only [hpN, hpn, ↓reduceIte, add_zero] at hr ⊢
        linear_combination α * hr
  have hprime_val : ∀ p : ℕ, p.Prime → coeff g' p = if p ∣ N then (ε p : ℂ) else a p := by
    intro p hp
    have hr := hrec' p hp 1
    simp only [mul_one, hp.not_dvd_one, ↓reduceIte, ite_self, add_zero, hc1'] at hr
    exact hr
  have heig' : Eigen g' := ⟨hc1', fun p hp n _ => by rw [hprime_val p hp]; exact hrec' p hp n⟩
  have hnew' : New g' := by
    intro D hD hDN hDlt h hh_eig hmatch
    haveI : NeZero D := ⟨hD.ne'⟩
    have hh_ne : h ≠ 0 := by
      intro h0
      have := hh_eig.1
      rw [h0] at this
      change (qExpansion (1 : ℝ) (0 : ℍ → ℂ)).coeff 1 = 1 at this
      rw [UpperHalfPlane.qExpansion_zero, map_zero] at this
      exact zero_ne_one this
    apply hnew D hD hDN hDlt
    refine ⟨h, hh_ne, fun q hq hqN τ => ?_⟩
    letI : NeZero q := ⟨hq.ne_zero⟩
    have hqD : ¬ q ∣ D := fun hd => hqN (dvd_trans hd hDN)
    rw [← hecke_apply_eq h hq hqD τ]
    have hhecke_eq : hecke h hq hqD = a q • h := by
      apply form_ext_coeff; intro n
      have hmq : coeff h q = a q := by
        rw [hmatch q hq hqN, hprime_val q hq, if_neg hqN]
      have hperD : (1 : ℝ) ∈ (G D).strictPeriods := by simp [G]
      change (qExpansion 1 (hecke h hq hqD)).coeff n = (qExpansion 1 (⇑(a q • h))).coeff n
      rw [HasseHecke.coeff, CuspForm.coe_smul, ModularForm.qExpansion_smul one_pos hperD]
      simp only [PowerSeries.coeff_smul, smul_eq_mul]
      rcases n with _ | m
      · rw [mul_zero, CuspFormClass.qExpansion_coeff_zero h one_pos hperD,
          Nat.zero_div, CuspFormClass.qExpansion_coeff_zero h one_pos hperD]
        simp
      · have hr := hh_eig.2 q hq (m + 1) (Nat.succ_pos m)
        simp only [hqD, ↓reduceIte, hmq] at hr
        exact hr
    rw [hhecke_eq]; rfl
  exact ⟨g', heig', hnew',
    fun q hq hqN => by rw [hprime_val q hq, if_neg hqN],
    fun p hp hpN => by rw [hprime_val p hp, if_pos hpN]⟩

theorem main_proof :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro N hN_pos hN_sq f a hf_ne hf_good hf_new p₀ hp₀ hp₀N
  haveI : NeZero N := ⟨hN_pos.ne'⟩
  -- Build the commuting involution family on the good-prime eigenspace `V_a`
  let goodPred : Form N → Prop := fun h =>
    ∀ q : ℕ, q.Prime → ¬ (q ∣ N) → ∀ τ : ℍ,
      (q : ℂ) * h (ofComplex ((q : ℂ) * (τ : ℂ))) +
        ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q, h (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
        a q * h τ
  have hgood_add : ∀ {u v : Form N}, goodPred u → goodPred v → goodPred (u + v) := by
    intro u v hu hv q hq hqN τ
    simp only [CuspForm.coe_add, Pi.add_apply]
    rw [Finset.sum_add_distrib]
    linear_combination hu q hq hqN τ + hv q hq hqN τ
  have hgood_smul : ∀ (c : ℂ) {u : Form N}, goodPred u → goodPred (c • u) := by
    intro c u hu q hq hqN τ
    simp only [CuspForm.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    linear_combination c * hu q hq hqN τ
  have hgood_up : ∀ (p : ℕ) [NeZero p] (hp : p.Prime) (hpN : p ∣ N) {u : Form N},
      goodPred u → goodPred (up u hpN) := by
    intro p _ hp hpN u hu q hq hqN τ
    letI : NeZero q := ⟨hq.ne_zero⟩
    rw [← hecke_apply_eq (up u hpN) hq hqN τ, hecke_up_comm hp hpN hq hqN u]
    have h1 : hecke u hq hqN = a q • u := by
      ext z; rw [hecke_apply_eq u hq hqN z]; exact hu q hq hqN z
    rw [h1]
    have h2 : up (a q • u) hpN = a q • up u hpN := (upLin hp hpN).map_smul (a q) u
    rw [h2]; rfl
  -- Decompose `f` into a finite sum of simultaneous `U_p`-eigenforms over `N.primeFactors`
  let P_op : ∀ (p : ℕ), p.Prime → p ∣ N → Bool → Module.End ℂ (Form N) := fun p hp hpN b =>
    letI : NeZero p := ⟨hp.ne_zero⟩
    ((2 : ℂ)⁻¹) • (1 + (if b then (1 : ℂ) else (-1 : ℂ)) • upLin hp hpN)
  have hdecomp : ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ p ∣ N) →
      ∃ (ι : Type) (_ : Fintype ι) (comp : ι → Form N) (sign : ι → ℕ → ℤ),
        f = ∑ i : ι, comp i ∧
        ∀ i : ι, goodPred (comp i) ∧
          ∀ p ∈ s, ∀ (hp : p.Prime) (hpN : p ∣ N),
            letI : NeZero p := ⟨hp.ne_zero⟩
            (sign i p = 1 ∨ sign i p = -1) ∧ up (comp i) hpN = (sign i p : ℂ) • comp i := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Unit, inferInstance, fun _ => f, fun _ _ => 1, by simp, fun _ => ⟨hf_good, by simp⟩⟩
    | @insert p t hpt ih =>
      obtain ⟨hp, hpN⟩ := hs p (Finset.mem_insert_self p t)
      letI : NeZero p := ⟨hp.ne_zero⟩
      obtain ⟨ι, hfin, comp, sign, hf_sum, hcomp⟩ :=
        ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
      let comp' : ι × Bool → Form N := fun ib => P_op p hp hpN ib.2 (comp ib.1)
      let sign' : ι × Bool → ℕ → ℤ := fun ib q =>
        if q = p then (if ib.2 then 1 else -1) else sign ib.1 q
      refine ⟨ι × Bool, inferInstance, comp', sign', ?_, ?_⟩
      · rw [hf_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fintype.sum_bool, comp', P_op, LinearMap.smul_apply, LinearMap.add_apply,
          Module.End.one_apply, Bool.false_eq_true, ↓reduceIte]
        ext τ
        simp only [CuspForm.coe_add, CuspForm.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · rintro ⟨i, b⟩
        obtain ⟨hgi, hsi⟩ := hcomp i
        refine ⟨?_, ?_⟩
        · change goodPred (((2 : ℂ)⁻¹) • (comp i + (if b then (1 : ℂ) else (-1 : ℂ)) • up (comp i) hpN))
          exact hgood_smul _ (hgood_add hgi (hgood_smul _ (hgood_up p hp hpN hgi)))
        · intro q hq_mem hq hqN
          letI : NeZero q := ⟨hq.ne_zero⟩
          rcases Finset.mem_insert.mp hq_mem with rfl | hqt
          · refine ⟨by cases b <;> simp [sign'], ?_⟩
            have hinv : up (up (comp i) hpN) hpN = comp i :=
              up_involution_on_good_new hN_sq hp hpN a hf_new (comp i) hgi
            change upLin hp hpN (((2 : ℂ)⁻¹) • (comp i + (if b then (1 : ℂ) else (-1 : ℂ)) • up (comp i) hpN)) = _
            rw [(upLin hp hpN).map_smul, (upLin hp hpN).map_add, (upLin hp hpN).map_smul]
            change ((2 : ℂ)⁻¹) • (up (comp i) hpN +
              (if b then (1 : ℂ) else (-1 : ℂ)) • up (up (comp i) hpN) hpN) = _
            rw [hinv]
            simp only [sign', comp', P_op, upLin, LinearMap.smul_apply, LinearMap.add_apply,
              Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
            cases b <;> ext τ <;>
              simp only [CuspForm.coe_add, CuspForm.coe_smul, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg] <;> ring
          · have hqp : q ≠ p := fun h => hpt (h ▸ hqt)
            obtain ⟨hpm, hup_q⟩ := hsi q hqt hq hqN
            refine ⟨by simp [sign', hqp, hpm], ?_⟩
            simp only [sign', hqp, ↓reduceIte]
            change upLin hq hqN (((2 : ℂ)⁻¹) • (comp i + (if b then (1 : ℂ) else (-1 : ℂ)) • up (comp i) hpN)) = _
            rw [(upLin hq hqN).map_smul, (upLin hq hqN).map_add, (upLin hq hqN).map_smul]
            have hcomm : up (up (comp i) hpN) hqN = up (up (comp i) hqN) hpN :=
              congrFun (congrArg DFunLike.coe (upLin_comm hq hqN hp hpN)) (comp i)
            change ((2 : ℂ)⁻¹) • (up (comp i) hqN +
              (if b then (1 : ℂ) else (-1 : ℂ)) • up (up (comp i) hpN) hqN) = _
            rw [hcomm, hup_q]
            have hsmul_p : up ((sign i q : ℂ) • comp i) hpN = (sign i q : ℂ) • up (comp i) hpN :=
              (upLin hp hpN).map_smul _ _
            rw [hsmul_p]
            simp only [comp', P_op, upLin, LinearMap.smul_apply, LinearMap.add_apply,
              Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk]
            ext τ
            simp only [CuspForm.coe_add, CuspForm.coe_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]
            ring
  obtain ⟨ι, hfin, comp, sign, hf_sum, hcomp⟩ := hdecomp N.primeFactors fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq⟩
  -- Since `f ≠ 0`, at least one `comp i₀ ≠ 0`
  have hex_ne : ∃ i₀ : ι, comp i₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hf_ne
    rw [hf_sum]
    exact Finset.sum_eq_zero fun i _ => hall i
  obtain ⟨i₀, hi₀_ne⟩ := hex_ne
  -- Show every nonzero `comp i` has the exact same `sign i p = sign i₀ p` at all `p ∣ N` via `multiplicity`
  have hsame_sign : ∀ i : ι, comp i ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ N → sign i p = sign i₀ p := by
    intro i hi_ne p hp hpN
    have hbad_i : ∀ (q : ℕ) (hq : q.Prime) (hqN : q ∣ N),
        letI : NeZero q := ⟨hq.ne_zero⟩
        up (comp i) hqN = (sign i q : ℂ) • comp i := fun q hq hqN =>
      ((hcomp i).2 q (Nat.mem_primeFactors.mpr ⟨hq, hqN, hN_pos.ne'⟩) hq hqN).2
    have hbad_i₀ : ∀ (q : ℕ) (hq : q.Prime) (hqN : q ∣ N),
        letI : NeZero q := ⟨hq.ne_zero⟩
        up (comp i₀) hqN = (sign i₀ q : ℂ) • comp i₀ := fun q hq hqN =>
      ((hcomp i₀).2 q (Nat.mem_primeFactors.mpr ⟨hq, hqN, hN_pos.ne'⟩) hq hqN).2
    obtain ⟨g_i, heig_i, hnew_i, hgood_i, hbad_gi⟩ :=
      simultaneous_eigen_to_Eigen_New a (sign i) (comp i) hi_ne (hcomp i).1 hbad_i hf_new
    obtain ⟨g₀, heig₀, hnew₀, hgood₀, hbad_g₀⟩ :=
      simultaneous_eigen_to_Eigen_New a (sign i₀) (comp i₀) hi₀_ne (hcomp i₀).1 hbad_i₀ hf_new
    have heq : g_i = g₀ :=
      multiplicity N hN_pos g_i g₀ heig_i hnew_i heig₀ hnew₀ N hN_pos fun q hq hqN =>
        (hgood_i q hq hqN).trans (hgood₀ q hq hqN).symm
    have hcp : (sign i p : ℂ) = (sign i₀ p : ℂ) := by
      rw [← hbad_gi p hp hpN, ← hbad_g₀ p hp hpN, heq]
    exact_mod_cast hcp
  -- Therefore `U_{p₀} (comp i) = (sign i₀ p₀) • comp i` for EVERY `i` (both zero and nonzero!)
  letI : NeZero p₀ := ⟨hp₀.ne_zero⟩
  have hp₀_mem : p₀ ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀, hp₀N, hN_pos.ne'⟩
  have hε_pm : sign i₀ p₀ = 1 ∨ sign i₀ p₀ = -1 := ((hcomp i₀).2 p₀ hp₀_mem hp₀ hp₀N).1
  refine ⟨sign i₀ p₀, hε_pm, fun τ => ?_⟩
  rw [← up_apply f hp₀ hp₀N τ]
  have hup_f : up f hp₀N = (sign i₀ p₀ : ℂ) • f := by
    rw [hf_sum]
    change upLin hp₀ hp₀N (∑ i : ι, comp i) = (sign i₀ p₀ : ℂ) • ∑ i : ι, comp i
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : comp i = 0
    · simp [hi]
    · have h1 := ((hcomp i).2 p₀ hp₀_mem hp₀ hp₀N).2
      rw [hsame_sign i hi p₀ hp₀ hp₀N] at h1
      exact h1
  rw [hup_f]; rfl

end

end ProposalCH1Bridge

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 :=
  ProposalCH1Bridge.main_proof
