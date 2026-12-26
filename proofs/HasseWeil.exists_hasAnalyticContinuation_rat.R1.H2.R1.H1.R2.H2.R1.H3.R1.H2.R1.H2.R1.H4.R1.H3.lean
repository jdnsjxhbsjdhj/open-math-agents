import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a6a82ebfa10b6927c2593fc8ed087562481f709/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.lean#L218-L370

/-!
Proves OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3:
every normalized simultaneous weight-2 cusp eigenform g ∈ S₂(Γ₀(M)) satisfies the full Euler
product (coprime multiplicativity and prime-power recurrences at all primes) and has algebraically
integral q-expansion coefficients ∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 g).coeff n).
-/

namespace IntegralTransport

/-
# Integrality of primitive eigenforms at arbitrary levels

The Galois conjugation, period lattice and Hecke operator arguments
adapt the earlier general constructions of this project. The Galois
orbit stays primitive by transporting any lower-level witness back.
-/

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

def AwayIntegral {N : ℕ} (f : Form N) : Prop :=
  ∃ S : ℕ, 0 < S ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ S → ∃ z : ℤ, coeff f p = (z : ℂ)

end Primitive

section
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

end HasseWeilUp
end
end

namespace AllLevels

/-- The additive group generated by positive coefficients is finitely generated.
No closure under multiplication or integrality is assumed. -/
def FiniteSpan : Prop :=
  ∀ M : ℕ, 0 < M →
    ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
    (a 1 = 1 ∧
      (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
        a (q * n) + (if q ∣ M then 0 else if q ∣ n then (q : ℂ) * a (n / q) else 0) =
          a q * a n)) →
    (Submodule.span ℤ (a '' Set.Ioi 0)).FG

/-- Prime eigenvalues of a normalised eigenform can be conjugated simultaneously. -/
def Transport : Prop :=
  ∀ M : ℕ, 0 < M →
    ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
    (a 1 = 1 ∧
      (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
        a (q * n) + (if q ∣ M then 0 else if q ∣ n then (q : ℂ) * a (n / q) else 0) =
          a q * a n)) →
    ∀ x : ℕ → algebraicClosure ℚ ℂ, (∀ q : ℕ, q.Prime → (x q : ℂ) = a q) →
    ∀ σ : (algebraicClosure ℚ ℂ) ≃ₐ[ℚ] (algebraicClosure ℚ ℂ),
      ∃ h : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let b := fun n : ℕ => (UpperHalfPlane.qExpansion 1 h).coeff n
        (b 1 = 1 ∧
          (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
            b (q * n) + (if q ∣ M then 0 else if q ∣ n then (q : ℂ) * b (n / q) else 0) =
              b q * b n)) ∧
        ∀ q : ℕ, q.Prime → b q = (σ (x q) : ℂ)

lemma integral_of_span {M : ℕ} (a : ℕ → ℂ) (ha : a 1 = 1)
    (hr : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      a (q * n) + (if q ∣ M then 0 else if q ∣ n then (q : ℂ) * a (n / q) else 0) =
        a q * a n)
    (fg : (Submodule.span ℤ (a '' Set.Ioi 0)).FG) (q : ℕ) (hq : q.Prime) :
    IsIntegral ℤ (a q) := by
  let L := Submodule.span ℤ (a '' Set.Ioi 0)
  have inc (n : ℕ) (hn : 0 < n) : a n ∈ L :=
    Submodule.subset_span ⟨n, hn, rfl⟩
  have hL : L ≠ ⊥ := by
    intro hz
    have hm := inc 1 Nat.one_pos
    rw [hz, Submodule.mem_bot, ha] at hm
    exact one_ne_zero hm
  apply isIntegral_of_smul_mem_submodule L hL fg
  intro y hy
  change a q * y ∈ L
  change y ∈ Submodule.span ℤ (a '' Set.Ioi 0) at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, hn, rfl⟩ := hy
    change 0 < n at hn
    rw [← hr q hq n hn]
    apply L.add_mem (inc _ (Nat.mul_pos hq.pos hn))
    split
    · exact L.zero_mem
    split
    · next hdiv =>
        have hpos := Nat.div_pos (Nat.le_of_dvd hn hdiv) hq.pos
        simpa only [zsmul_eq_mul, Int.cast_natCast] using
          L.smul_mem (q : ℤ) (inc _ hpos)
    · exact L.zero_mem
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact L.add_mem hx hy
  | smul z x _ hx => rw [mul_smul_comm]; exact L.smul_mem z hx
section
open scoped MatrixGroups UpperHalfPlane ModularForm Topology Pointwise
open Matrix UpperHalfPlane CongruenceSubgroup Filter Function SpecialLinearGroup
open ConjAct Metric

namespace HassePrimitive

noncomputable abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

private theorem discPrimitive {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) :
    ∃ F : ℍ → ℂ, (∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) ∧
      IsZeroAtImInfty F := by
  let h := Γ.strictWidthInfty
  have hh : 0 < h := Γ.strictWidthInfty_pos
  have hp : h ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  let g := cuspFunction h f
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) := fun _ hz =>
    (ModularFormClass.differentiableAt_cuspFunction f hh hp (mem_ball_zero_iff.mp hz)).differentiableWithinAt
  let c : ℂ := 2 * Real.pi * Complex.I / h
  have hc : c ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hh.ne')
  have hdiff : DifferentiableOn ℂ (fun q => dslope g 0 q / c) (Metric.ball 0 1) :=
    ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ one_pos)).mpr hg).div_const _
  obtain ⟨P, hP, hP'⟩ := hdiff.isExactOn_ball.with_val_at 0 0
  let F := fun z : ℍ => P (Periodic.qParam h z)
  refine ⟨F, ?_, ?_⟩
  · intro z
    have hq : HasDerivAt (Periodic.qParam h) (Periodic.qParam h z * c) z := by
      simpa [Periodic.qParam, c] using! (((hasDerivAt_id' (z : ℂ)).const_mul
        (2 * Real.pi * Complex.I)).div_const (h : ℂ)).cexp
    have hm : Periodic.qParam h z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one hh z.im_pos)
    have hd := (hP' _ hm).comp (z : ℂ) hq
    have ha : Periodic.qParam h z * dslope g 0 (Periodic.qParam h z) = f z := by
      have h0 : g 0 = 0 := CuspFormClass.cuspFunction_apply_zero f hh hp
      simpa only [sub_zero, smul_eq_mul, h0,
        show g (Periodic.qParam h z) = f z from SlashInvariantFormClass.eq_cuspFunction f z hp hh.ne']
        using sub_smul_dslope g 0 (Periodic.qParam h z)
    rw [show dslope g 0 (Periodic.qParam h z) / c * (Periodic.qParam h z * c) =
      f z by field_simp; rwa [mul_comm]] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw
    exact congrArg (P ∘ Periodic.qParam h) hw
  · have hct := (hP' 0 (Metric.mem_ball_self one_pos)).continuousAt
    have ht := hct.tendsto.comp (qParam_tendsto_atImInfty hh)
    rw [hP] at ht
    exact ht

private theorem boundedOfPrimitive {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (F : ℍ → ℂ)
    (dF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) :
    IsBoundedAtImInfty F := by
  obtain ⟨P, dP, hP⟩ := discPrimitive f
  have hp := (UpperHalfPlane.mdifferentiable_iff (f := P)).mp (fun z => mdifferentiableAt_iff.mpr (dP z).differentiableAt)
  have hf := (UpperHalfPlane.mdifferentiable_iff (f := F)).mp (fun z => mdifferentiableAt_iff.mpr (dF z).differentiableAt)
  obtain ⟨a, ha⟩ := isOpen_upperHalfPlaneSet.exists_eq_add_of_deriv_eq
    (convex_halfSpace_im_gt 0).isPreconnected hf hp
    (fun _ hz => (dF ⟨_, hz⟩).deriv.trans (dP ⟨_, hz⟩).deriv.symm)
  have heq : F = P + Function.const ℍ a := by
    funext z
    simpa using ha (show 0 < (z : ℂ).im from z.im_pos)
  rw [heq]
  exact BoundedAtFilter.add hP.isBoundedAtImInfty (const_boundedAtFilter _ _)

private theorem boundedSlash {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (F : ℍ → ℂ)
    (dF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) (g : SL(2, ℤ)) :
    IsBoundedAtImInfty (F ∣[(0 : ℤ)] g) := by
  have : ((toConjAct (g : GL (Fin 2) ℝ)⁻¹) • Γ).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
      using! Subgroup.IsArithmetic.conj Γ (mapGL ℚ g)⁻¹
  refine boundedOfPrimitive (CuspForm.translate f g) _ fun z => ?_
  let B : GL (Fin 2) ℝ := g
  have hdet : B.val.det = 1 := by exact (g.map (Int.castRingHom ℝ)).property
  have hd := (hasStrictDerivAt_smul (g := B) (by rw [hdet]; norm_num) z).hasDerivAt
  have aux : HasDerivAt (F ∘ ofComplex) (f (B • z)) (↑(B • ofComplex (z : ℂ)) : ℂ) := by
    simpa using dF (B • z)
  have hs := aux.comp (z : ℂ) hd
  simp only [CuspForm.coe_translate, ModularForm.SL_slash_def]
  rw [hdet] at hs
  simpa [Function.comp_def, B, div_eq_mul_inv] using! hs

theorem primitive {N : ℕ} [NeZero N] (f : CuspForm (G N) 2) (hf : (f : ℍ → ℂ) ≠ 0) :
    ∃ F : ℍ → ℂ, (∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) ∧
      ¬ (∀ B ∈ G N, ∀ z : ℍ, F (B • z) = F z) := by
  obtain ⟨F, dF, _⟩ := discPrimitive f
  refine ⟨F, dF, fun hinv => hf ?_⟩
  let m : ModularForm (G N) 0 := {
    toFun := F
    holo' := fun z => mdifferentiableAt_iff.mpr (dF z).differentiableAt
    slash_action_eq' := by
      intro B hB
      obtain ⟨g, hg, rfl⟩ := hB
      change F ∣[(0 : ℤ)] g = F
      funext z
      simpa [ModularForm.SL_slash_apply] using! hinv (mapGL ℝ g) ⟨g, hg, rfl⟩ z
    bdd_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun g _ => boundedSlash f F dF g }
  obtain ⟨a, ha⟩ := ModularForm.eq_const_of_weight_zero m
  change F = Function.const ℍ a at ha
  funext z
  have h := dF z
  rw [ha] at h
  exact h.unique (hasDerivAt_const (z : ℂ) a)

end HassePrimitive
end

section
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
end

section
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
noncomputable section
namespace PeriodLattice

variable {N p : ℕ}

def A (B : Gamma0 N) : GL (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.mapGL ℝ B.val

lemma A_mem (B : Gamma0 N) : A B ∈ G N := ⟨B, B.property, rfl⟩

lemma diff_eq (u : ℍ → ℂ) (hu : ∀ z : ℍ, HasDerivAt (u ∘ ofComplex) 0 (z : ℂ))
    (z w : ℍ) : u z = u w := by
  have h := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (f := u ∘ ofComplex)
    (fun x hx => (hu ⟨x,hx⟩).differentiableAt.differentiableWithinAt)
    (fun x hx => (hu ⟨x,hx⟩).deriv) z.im_pos w.im_pos
  simpa using h

lemma translate_deriv {f F : ℍ → ℂ}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ))
    (B : GL (Fin 2) ℝ) (hB : 0 < B.det.val) (z : ℍ) :
    HasDerivAt (fun x : ℂ => F (B • ofComplex x)) ((f ∣[(2 : ℤ)] B) z) (z : ℂ) := by
  have h : HasDerivAt (F ∘ ofComplex) (f (B • z))
      ((B • ofComplex z : ℍ) : ℂ) := by simpa using hF (B • z)
  have ht := h.comp (z : ℂ) (hasStrictDerivAt_smul (g := B) hB z).hasDerivAt
  have eq : (f ∣[(2 : ℤ)] B) z = f (B • z) * (B.val.det / denom B z ^ 2) := by
    have de : B.val.det = B.det.val := rfl
    rw [ModularForm.slash_def, de, abs_of_pos hB]; simp [UpperHalfPlane.σ, show 0 < B.val.det from hB, div_eq_mul_inv, mul_assoc]
  rw [eq]
  simpa only [Function.comp_def, ofComplex_apply] using ht

def v {N : ℕ} (F : ℍ → ℂ) (z₀ : ℍ) (B : Gamma0 N) : ℂ :=
  F (A B • z₀) - F z₀

lemma v_eq {F : ℍ → ℂ} {f : CuspForm (G N) 2}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ))
    (z₀ : ℍ) (B : Gamma0 N) (z : ℍ) :
    F (A B • z) - F z = v F z₀ B := by
  apply diff_eq (fun w => F (A B • w) - F w) _ z z₀
  intro w
  have hd : 0 < (A B).det.val := by
    change 0 < (Matrix.SpecialLinearGroup.mapGL ℝ B.val).det.val
    simp
  have h := (translate_deriv (f := ⇑f) hF (A B) hd w).sub (hF w)
  rw [SlashInvariantFormClass.slash_action_eq f _ (A_mem B), sub_self] at h
  exact h

def periods (N : ℕ) (F : ℍ → ℂ) (z₀ : ℍ) : Submodule ℤ ℂ :=
  Submodule.span ℤ (Set.range (v (N := N) F z₀))

lemma fg_periods [NeZero N] {F : ℍ → ℂ} {f : CuspForm (G N) 2}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ))
    (z₀ : ℍ) : (periods N F z₀).FG := by
  classical
  let : Group.FG SL(2, ℤ) :=
    ⟨⟨{ModularGroup.S, ModularGroup.T}, by
      simpa using _root_.SpecialLinearGroup.SL2Z_generators⟩⟩
  obtain ⟨S, hS⟩ := (inferInstance : Group.FG (Gamma0 N)).1
  have mul (B C : Gamma0 N) : v F z₀ (B*C) = v F z₀ B + v F z₀ C := by
    rw [← v_eq hF z₀ B (A C • z₀)]
    have h : A (B*C) = A B * A C := by simp [A]
    unfold v
    rw [h, mul_smul]
    abel
  have one : v F z₀ (1 : Gamma0 N) = 0 := by simp [v,A]
  let U := Submodule.span ℤ (v (N := N) F z₀ '' (S : Set (Gamma0 N)))
  refine (Submodule.fg_span (R := ℤ)
    (S.finite_toSet.image (v (N := N) F z₀))).of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨B, rfl⟩
  have hb : B ∈ Subgroup.closure (S : Set (Gamma0 N)) := by rw [hS]; exact Subgroup.mem_top _
  change v F z₀ B ∈ U
  induction hb using Subgroup.closure_induction with
  | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
  | one => rw [one]; exact U.zero_mem
  | mul x y _ _ hx hy => rw [mul]; exact U.add_mem hx hy
  | inv x _ hx =>
    have h := mul x⁻¹ x
    rw [inv_mul_cancel, one] at h
    rw [eq_neg_of_add_eq_zero_left h.symm]
    exact U.neg_mem hx

lemma stable {F : ℍ → ℂ} {f : CuspForm (G N) 2}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ))
    (z₀ : ℍ) {ι : Type} [Fintype ι] (d : ι → GL (Fin 2) ℝ)
    (hd : ∀ i, 0 < (d i).det.val)
    (hp : ∀ B : Gamma0 N, ∃ e : ι → ι, Function.Bijective e ∧ ∀ i,
      ∃ C ∈ G N, d i * A B = C * d (e i))
    (a : ℂ) (he : ∀ z : ℍ, (∑ i, ((f : ℍ → ℂ) ∣[(2 : ℤ)] d i) z) = a * f z) :
    ∀ y ∈ periods N F z₀, a * y ∈ periods N F z₀ := by
  have diff (z : ℍ) :
      (∑ i, F (d i • z)) - a * F z = (∑ i, F (d i • z₀)) - a * F z₀ := by
    apply diff_eq (fun w => (∑ i, F (d i • w)) - a * F w) _ z z₀
    intro w
    have h := (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i x => F (d i • ofComplex x))
      (A' := fun i => ((f : ℍ → ℂ) ∣[(2 : ℤ)] d i) w)
      (fun i _ => translate_deriv (f := ⇑f) hF _ (hd i) w)).sub ((hF w).const_mul a)
    rw [he,sub_self] at h
    exact h
  let P := periods N F z₀
  intro y hy
  change y ∈ Submodule.span ℤ _ at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨B,rfl⟩ := hy
    obtain ⟨e, bij, rel⟩ := hp B
    have h := diff (A B • z₀)
    have re : (∑ i, F (d (e i) • z₀)) = ∑ i, F (d i • z₀) :=
      Equiv.sum_comp (Equiv.ofBijective e bij) (fun j => F (d j • z₀))
    have eq : a * v F z₀ B = ∑ i, (F (d i • A B • z₀) - F (d (e i) • z₀)) := by
      rw [Finset.sum_sub_distrib, re, v, mul_sub]
      linear_combination -h
    rw [eq]
    apply P.sum_mem
    intro i _
    obtain ⟨_,⟨C,hC,rfl⟩,r⟩ := rel i
    rw [← mul_smul, r, mul_smul]
    change F (A (⟨C,hC⟩ : Gamma0 N) • d (e i) • z₀) - _ ∈ _
    rw [v_eq hF z₀]
    exact Submodule.subset_span ⟨_,rfl⟩
  | zero => rw [mul_zero]; exact P.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact P.add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact P.smul_mem r hx

lemma finish (a : ℕ → ℂ) (ha : a 1 = 1)
    (hr : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      a (q * n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ) * a (n / q) else 0) =
      a q * a n)
    (P : Submodule ℤ ℂ) (fg : P.FG) (v₀ : ℂ) (hne : v₀ ≠ 0) (hv : v₀ ∈ P)
    (hs : ∀ q : ℕ, q.Prime → ∀ x ∈ P, a q * x ∈ P) :
    (Submodule.span ℤ (a '' Set.Ioi 0)).FG := by
  have h (n : ℕ) (hn : 0 < n) : a n * v₀ ∈ P := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases he : n = 1
      · rw [he, ha, one_mul]; exact hv
      let q := n.minFac
      have hq := Nat.minFac_prime he
      have hd : q ∣ n := Nat.minFac_dvd n
      let k := n / q
      have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos
      have hlt : k < n := Nat.div_lt_self hn hq.one_lt
      have hqk : q*k = n := Nat.mul_div_cancel' hd
      have r := hr q hq k hk
      rw [hqk] at r
      rw [eq_sub_of_add_eq r, sub_mul, mul_assoc]
      apply P.sub_mem (hs q hq _ (ih k hlt hk))
      split
      · rw [zero_mul]; exact P.zero_mem
      split
      · next hdiv =>
        have hpos := Nat.div_pos (Nat.le_of_dvd hk hdiv) hq.pos
        rw [mul_assoc]
        simpa only [zsmul_eq_mul, Int.cast_natCast] using
          P.smul_mem (q : ℤ) (ih _ ((Nat.div_le_self k q).trans_lt hlt) hpos)
      · rw [zero_mul]; exact P.zero_mem
  let l := LinearMap.mulRight ℤ v₀⁻¹
  apply (fg.map l).of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨n,hn,rfl⟩
  exact ⟨_,h n hn,show a n * v₀ * v₀⁻¹ = a n by field_simp⟩
end PeriodLattice
end
end

section
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp GoodCosets Function.Periodic
noncomputable section
namespace PeriodLattice
variable {p N : ℕ} [NeZero N] [NeZero p]

lemma detE : 0 < (E p).det.val := by
  change 0 < (E p).val.det
  simp [matrixE, Matrix.det_fin_two, NeZero.pos p]

lemma actE (z : ℍ) : ((E p • z : ℍ) : ℂ) = p * (z : ℂ) := by
  rw [coe_smul_of_det_pos (detE (p:=p))]
  simp [num, denom, matrixE]

lemma slashE (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] E p) z = p * f (E p • z) := by
  have det : (E p).det.val = p := by
    change (E p).val.det = _
    simp [matrixE, Matrix.det_fin_two]
  rw [ModularForm.slash_def]
  simp [UpperHalfPlane.σ, denom, matrixE, det, NeZero.pos p, mul_comm]

lemma q_pow_E (z : ℍ) : qParam 1 ((E p • z : ℍ) : ℂ) = qParam 1 z ^ p := by
  simp only [qParam, actE, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma hasSumD (f : CuspForm (G N) 2) (z : ℍ) :
    HasSum (fun n : ℕ => (qExpansion 1 f).coeff (p*n) * qParam 1 z ^ n)
      (∑ i : Fin p, ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) z) := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have S := hasSum_sum (s := Finset.univ) (fun (i : Fin p) _ =>
    (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (D i • z)).div_const (p : ℂ))
  simp_rw [sum_q] at S
  have hi : Function.Injective (fun m : ℕ => p*m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  have S' := (hi.hasSum_iff (f := fun m : ℕ => if p ∣ m then
    (qExpansion 1 f).coeff m * qParam 1 ((z : ℂ) / p) ^ m else 0)
    (by intro m hm; exact if_neg (fun h => hm (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩)))).mpr S
  simp only [slashD]
  simpa only [Function.comp_def, dvd_mul_right, if_true, pow_mul, q_pow] using S'

lemma hasSumE (f : CuspForm (G N) 2) (z : ℍ) :
    HasSum (fun n : ℕ => (if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p)
      else 0) * qParam 1 z ^ n) (((f : ℍ → ℂ) ∣[(2 : ℤ)] E p) z) := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have hi : Function.Injective (fun m : ℕ => p*m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  rw [slashE]
  apply (hi.hasSum_iff ?_).mp
  · simpa only [Function.comp_def, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (NeZero.pos p),
      pow_mul, q_pow_E, mul_assoc] using
      (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (E p • z)).mul_left (p : ℂ)
  · intro m hm
    have h : ¬ p ∣ m := fun h => hm (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩)
    simp [h]

lemma prime_action (f : CuspForm (G N) 2) (r : ∀ n : ℕ, 0 < n →
      (qExpansion 1 f).coeff (p*n) +
        (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0) =
        (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff n) (z : ℍ) :
    (∑ i : Fin p, ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) z) +
        (if p ∣ N then 0 else ((f : ℍ → ℂ) ∣[(2 : ℤ)] E p) z) =
      (qExpansion 1 f).coeff p * f z := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have S := (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period z).mul_left
    ((qExpansion 1 f).coeff p)
  have S' : HasSum (fun n : ℕ =>
      (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0)
          * qParam 1 z ^ n) (if p ∣ N then 0 else ((f : ℍ → ℂ) ∣[(2 : ℤ)] E p) z) := by
    by_cases h : p ∣ N
    · simp only [if_pos h,zero_mul]; exact hasSum_zero
    · simp only [if_neg h]; exact hasSumE f z
  refine ((hasSumD f z).add S').unique ?_
  apply S.congr_fun
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [CuspFormClass.qExpansion_coeff_zero f (by norm_num : (0 : ℝ) < 1) period]
  · rw [← add_mul, r n hn, mul_assoc]
end PeriodLattice
end


open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp GoodCosets Function.Periodic
noncomputable section
namespace PeriodLattice

theorem lattice
    (primitive : ∀ {N : ℕ} [NeZero N] (f : CuspForm (G N) 2), (f : ℍ → ℂ) ≠ 0 →
      ∃ F : ℍ → ℂ, (∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) ∧
        ¬ (∀ B ∈ G N, ∀ z : ℍ, F (B • z) = F z))
    (good : ∀ {p N : ℕ} [NeZero p] (A : SL(2, ℤ)), A ∈ Gamma0 N → p.Prime → ¬ p ∣ N →
      ∃ e : Option (Fin p) → Option (Fin p), Function.Bijective e ∧ ∀ i,
        ∃ B ∈ G N, Dext i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * Dext (e i)) :
    AllLevels.FiniteSpan := by
  intro N hN f a hf
  let : NeZero N := ⟨hN.ne'⟩
  have hnz : (f : ℍ → ℂ) ≠ 0 := by
    intro h
    have h1 := hf.1
    change (qExpansion 1 f).coeff 1 = 1 at h1
    simp [h, qExpansion_zero] at h1
  obtain ⟨F,hF,hne⟩ := primitive f hnz
  push Not at hne
  obtain ⟨_,⟨B,hB,rfl⟩,z₀,hz₀⟩ := hne
  let B₀ : Gamma0 N := ⟨B,hB⟩
  refine finish a hf.1 hf.2 (periods N F z₀) (fg_periods (f:=f) hF z₀)
    (v F z₀ B₀) (sub_ne_zero.mpr hz₀) (Submodule.subset_span ⟨B₀,rfl⟩) ?_
  intro p hp
  let : NeZero p := ⟨hp.ne_zero⟩
  have hd (i : Fin p) : 0 < (D i).det.val := by rw [detD]; exact_mod_cast hp.pos
  by_cases h : p ∣ N
  · apply stable (f:=f) hF z₀ D hd (fun C => permute C.val C.property h)
    intro z
    simpa only [if_pos h, add_zero] using prime_action f (hf.2 p hp) z
  · have hd' : ∀ i : Option (Fin p), 0 < (Dext i).det.val := by
      rintro (_|i)
      · exact detE
      · exact hd i
    apply stable (f:=f) hF z₀ Dext hd' (fun C => good C.val C.property hp h)
    intro z
    rw [Fintype.sum_option,add_comm]
    simpa only [Dext, if_neg h] using prime_action f (hf.2 p hp) z

end PeriodLattice
end
end

theorem PeriodLattice.finiteSpan : AllLevels.FiniteSpan :=
  PeriodLattice.lattice (@HassePrimitive.primitive) (@GoodCosets.permute_good)


end AllLevels

end IntegralTransport

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro M hM g
  dsimp only
  intro hb1 hbrec
  haveI : NeZero M := ⟨hM.ne'⟩
  let Γ := (CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [CongruenceSubgroup.strictWidthInfty_Gamma0 M] at h
  let c : ℕ → ℂ := fun n => (UpperHalfPlane.qExpansion 1 g).coeff n
  change c 1 = 1 at hb1
  change ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n → c (p * n) +
    (if p ∣ M then 0 else if p ∣ n then (p : ℂ) * c (n / p) else 0) = c p * c n at hbrec
  have hc0 : c 0 = 0 := CuspFormClass.qExpansion_coeff_zero g hh hΓ
  have hrec0 : ∀ (p : ℕ), p.Prime → ∀ n : ℕ,
      c (p * n) + (if ¬ p ∣ M ∧ p ∣ n then (p : ℂ) * c (n / p) else 0) = c p * c n := by
    intro p hp n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc0]
    · have h := hbrec p hp n hn
      by_cases hpM : p ∣ M
      · simp only [hpM, ↓reduceIte, not_true_eq_false, false_and] at h ⊢
        exact h
      · simp only [hpM, ↓reduceIte, not_false_eq_true, true_and] at h ⊢
        exact h
  have hbmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro n hcop
      rcases m with _ | _ | m'
      · simp [hc0]
      · simp [hb1]
      · have hne1 : m' + 2 ≠ 1 := by omega
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
        obtain ⟨m₁, hm₁⟩ := hpdvd
        have hm₁_lt : m₁ < m' + 2 := by
          have hp2 : 2 ≤ p := hp.two_le
          have hm₁_pos : 0 < m₁ := by
            by_contra h0
            have hm₁0 : m₁ = 0 := by omega
            rw [hm₁0, mul_zero] at hm₁
            omega
          nlinarith
        have hcop_m₁ : m₁.Coprime n := by
          rw [hm₁] at hcop
          exact (Nat.coprime_mul_iff_left.mp hcop).2
        have hcop_p : p.Coprime n := by
          rw [hm₁] at hcop
          exact (Nat.coprime_mul_iff_left.mp hcop).1
        have hp_ndvd_n : ¬ p ∣ n := by
          intro hpn
          have : p ∣ Nat.gcd p n := Nat.dvd_gcd dvd_rfl hpn
          rw [hcop_p.gcd_eq_one] at this
          exact hp.not_dvd_one this
        have h1 := hrec0 p hp (m₁ * n)
        have h2 := hrec0 p hp m₁
        have hih1 : c (m₁ * n) = c m₁ * c n := ih m₁ hm₁_lt n hcop_m₁
        rw [hm₁, mul_assoc]
        by_cases hpm₁ : p ∣ m₁
        · obtain ⟨m₂, hm₂⟩ := hpm₁
          have hm₂_lt : m₂ < m' + 2 := by
            have : m₂ ≤ m₁ := by
              rw [hm₂]
              exact Nat.le_mul_of_pos_left m₂ hp.pos
            omega
          have hcop_m₂ : m₂.Coprime n := by
            rw [hm₂] at hcop_m₁
            exact (Nat.coprime_mul_iff_left.mp hcop_m₁).2
          have hih2 : c (m₂ * n) = c m₂ * c n := ih m₂ hm₂_lt n hcop_m₂
          have hdiv1 : m₁ * n / p = m₂ * n := by
            rw [hm₂, mul_assoc, Nat.mul_div_right _ hp.pos]
          have hdiv2 : m₁ / p = m₂ := by
            rw [hm₂, Nat.mul_div_right _ hp.pos]
          have hdvd1 : p ∣ m₁ * n := by rw [hm₂, mul_assoc]; exact dvd_mul_right p (m₂ * n)
          have hdvd2 : p ∣ m₁ := by rw [hm₂]; exact dvd_mul_right p m₂
          by_cases hpM : p ∣ M
          · simp only [hpM, not_true_eq_false, false_and, ↓reduceIte, add_zero] at h1 h2
            rw [h1, hih1, ← mul_assoc, ← h2]
          · simp only [hpM, not_false_eq_true, hdvd1, hdvd2, and_self, ↓reduceIte,
              hdiv1, hdiv2] at h1 h2
            rw [hih1, hih2] at h1
            linear_combination h1 - c n * h2
        · have hndvd1 : ¬ p ∣ m₁ * n := fun h =>
            (hp.dvd_mul.mp h).elim hpm₁ hp_ndvd_n
          simp only [hndvd1, hpm₁, and_false, ↓reduceIte, add_zero] at h1 h2
          rw [h1, hih1, ← mul_assoc, ← h2]
  have hbgood : ∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ k : ℕ,
      c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k) := by
    intro p hp hpM k
    have h := hrec0 p hp (p ^ (k + 1))
    have hpow : p * p ^ (k + 1) = p ^ (k + 2) := by rw [pow_succ, pow_succ]; ring
    have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
    have hdiv : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [hpow, hdiv] at h
    simp only [hpM, not_false_eq_true, hdvd, and_self, ↓reduceIte] at h
    linear_combination h
  have hbbad : ∀ p : ℕ, p.Prime → p ∣ M → ∀ k : ℕ,
      c (p ^ (k + 1)) = c p * c (p ^ k) := by
    intro p hp hpM k
    have h := hrec0 p hp (p ^ k)
    have hpow : p * p ^ k = p ^ (k + 1) := by rw [pow_succ]; ring
    rw [hpow] at h
    simp only [hpM, not_true_eq_false, false_and, ↓reduceIte, add_zero] at h
    exact h
  have hprime_int : ∀ p : ℕ, p.Prime → IsIntegral ℤ (c p) := fun p hp =>
    IntegralTransport.AllLevels.integral_of_span (M := M) c hb1 hbrec
      (IntegralTransport.AllLevels.PeriodLattice.finiteSpan M hM g ⟨hb1, hbrec⟩) p hp
  have hbint : ∀ n : ℕ, IsIntegral ℤ (c n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · subst n; rw [hc0]; exact isIntegral_zero
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      by_cases h1 : n = 1
      · subst n; rw [hb1]; exact isIntegral_one
      obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd h1
      let m := n / q
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hq.pos
      have hm_lt : m < n := Nat.div_lt_self hpos hq.one_lt
      have heq := eq_sub_of_add_eq (hbrec q hq m hm_pos)
      have hqm : q * m = n := Nat.mul_div_cancel' hdvd
      rw [hqm] at heq
      rw [heq]
      refine IsIntegral.sub (IsIntegral.mul (hprime_int q hq) (ih m hm_lt)) ?_
      split_ifs
      · exact isIntegral_zero
      · exact IsIntegral.mul (isIntegral_natCast q)
          (ih (m / q) ((Nat.div_lt_self hm_pos hq.one_lt).trans hm_lt))
      · exact isIntegral_zero
  exact ⟨hbmul, hbgood, hbbad, hbint⟩
