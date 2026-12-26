import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a6a82ebfa10b6927c2593fc8ed087562481f709/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.lean

/-!
Direct proof of `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H3`:
Deligne-Serre lifting lemma for weight-2 cusp forms on `Γ₀(K)` to `AlgebraicClosure (ZMod 3)`,
producing a characteristic-0 normalized simultaneous weight-2 `T_p`/`U_p` eigenform `g₀` on `Γ₀(K)`
with algebraically integral `q`-expansion coefficients and a compatible reduction homomorphism
`φ₀ : A₀ →+* AlgebraicClosure (ZMod 3)` matching `φ(c_p)` for all primes `p ∤ K`.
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

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H3


open Complex Real UpperHalfPlane CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups UpperHalfPlane ModularForm

noncomputable section

/-! ## Section 1: Finite-dimensionality of `CuspForm Γ k` -/

private theorem detects_level_one (k : ℤ) :
    ∃ S : Finset ℍ, ∀ f : ModularForm 𝒮ℒ k, (∀ z ∈ S, f z = 0) → f = 0 := by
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

private theorem cuspFinite (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne] (k : ℤ) :
    FiniteDimensional ℂ (CuspForm Γ k) := by
  obtain ⟨S, hs⟩ := detects_level_one (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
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

/-! ## Section 2: Good-prime weight-2 Hecke operators `T_p` on `CuspForm (Γ₀(K)) 2` -/

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

namespace HeckeOp

section Up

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
    have divis : (p : ℤ) ∣ b + x * d - (a + x * c) * y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [x, y, hc', hrel]
    obtain ⟨t, ht⟩ := divis
    let B : SL(2, ℤ) := ⟨!![a + x * c, t; (p : ℤ) * c, d - c * y], by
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
    fin_cases r <;> fin_cases s <;> simp [B, a, c, d, x, y] <;>
      first | ring1 | linear_combination ht'

lemma invariant_up (f : CuspForm (G N) 2) (hpN : p ∣ N) (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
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
  slash_action_eq' := invariant_up f hpN
  holo' := MDifferentiable.sum (t := (Finset.univ : Finset (Fin p)))
    (fun i _ => (CuspFormClass.holo f).slash 2 (D i))
  zero_at_cusps' hc := zero f hc

open Function.Periodic in
lemma q_act (i : Fin p) (z : ℍ) :
    qParam 1 ((D i • z : ℍ) : ℂ) = qParam 1 ((z : ℂ) / p) *
      Complex.exp (2 * Real.pi * Complex.I / p) ^ i.val := by
  rw [← Complex.exp_nat_mul]
  simp only [qParam, actD, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  ring

open Function.Periodic in
lemma q_pow (z : ℍ) : qParam 1 ((z : ℂ) / p) ^ p = qParam 1 z := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  field_simp

open Function.Periodic in
lemma sum_q (z : ℍ) (m : ℕ) (a : ℂ) :
    (∑ i : Fin p, a * qParam 1 ((D i • z : ℍ) : ℂ) ^ m / p) =
      if p ∣ m then a * qParam 1 ((z : ℂ) / p) ^ m else 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have pow (i : Fin p) : qParam 1 ((D i • z : ℍ) : ℂ) ^ m =
      qParam 1 ((z : ℂ) / p) ^ m * (ζ ^ m) ^ i.val := by
    rw [q_act, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [pow, ← mul_assoc]
  rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (ζ ^ m) ^ i)]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).mpr h]
    simp
  · rw [geom_sum_eq (mt (hζ.pow_eq_one_iff_dvd m).mp h), ← pow_mul, Nat.mul_comm, pow_mul,
      hζ.pow_eq_one]
    simp

open Function.Periodic in
lemma up_coeff [NeZero N] (f : CuspForm (G N) 2) (hpN : p ∣ N) (n : ℕ) :
    (qExpansion 1 (up f hpN)).coeff n = (qExpansion 1 f).coeff (p * n) := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique (c := fun n => (qExpansion 1 f).coeff (p * n))
    (f := up f hpN) (by norm_num : (0 : ℝ) < 1) period _ n
  intro z
  have S := hasSum_sum (s := Finset.univ) (fun (i : Fin p) _ =>
    (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (D i • z)).div_const (p : ℂ))
  simp_rw [sum_q] at S
  have hi : Function.Injective (fun m : ℕ => p * m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  have S' := (hi.hasSum_iff (f := fun m : ℕ => if p ∣ m then
    (qExpansion 1 f).coeff m * qParam 1 ((z : ℂ) / p) ^ m else 0)
    (by intro m hm; exact if_neg (fun h => hm (by obtain ⟨k, rfl⟩ := h; exact ⟨k, rfl⟩)))).mpr S
  change HasSum _ ((U p f) z)
  simp only [U, Finset.sum_apply, slashD]
  simpa only [Function.comp_def, dvd_mul_right, if_true, pow_mul, q_pow, smul_eq_mul] using S'

end Up

section GoodCosets

variable {p N : ℕ} [NeZero p]

def E (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

lemma matrixE (p : ℕ) [NeZero p] : (E p).val = !![(p : ℝ), 0; 0, 1] := rfl

def Dext : Option (Fin p) → GL (Fin 2) ℝ
  | some i => D i
  | none => E p

private def slope [Fact p.Prime] (x y : ZMod p) : Option (Fin p) :=
  if x = 0 then none else some ⟨(y / x).val, ZMod.val_lt _⟩

private lemma slope_none [Fact p.Prime] {x y : ZMod p} (h : slope x y = none) : x = 0 := by
  by_contra hn
  simp [slope, hn] at h

private lemma slope_some [Fact p.Prime] {x y : ZMod p} {j : Fin p} (h : slope x y = some j) :
    y = x * j.val := by
  by_cases hn : x = 0
  · simp [slope, hn] at h
  · simp only [slope, if_neg hn, Option.some.injEq] at h
    subst j
    rw [ZMod.natCast_zmod_val]
    field_simp

private lemma cross [Fact p.Prime] {x y z w : ZMod p} (h : slope x y = slope z w) :
    x * w - y * z = 0 := by
  cases hj : slope z w with
  | none => rw [slope_none (h.trans hj), slope_none hj]; ring
  | some j => rw [slope_some (h.trans hj), slope_some hj]; ring

private lemma slope_inj [Fact p.Prime] (a b c d : ZMod p) (hd : a * d - b * c = 1) :
    Function.Injective (fun i : Option (Fin p) => match i with
      | none => slope c d
      | some k => slope (a + (k.val : ZMod p) * c) (b + (k.val : ZMod p) * d)) := by
  have neq (i : Fin p) :
      slope (a + (i.val : ZMod p) * c) (b + (i.val : ZMod p) * d) ≠ slope c d := by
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
    change slope (a + (i.val : ZMod p) * c) (b + (i.val : ZMod p) * d) =
      slope (a + (j.val : ZMod p) * c) (b + (j.val : ZMod p) * d) → _
    intro h
    have h' := cross h
    have eq : (i.val : ZMod p) = j.val := by
      linear_combination ((j.val : ZMod p) - i.val) * hd - h'
    exact congrArg some (Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) i.isLt j.isLt))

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
    | some k => slope ((a : ZMod p) + (k.val : ZMod p) * c) (b + (k.val : ZMod p) * d)
  have detp : (a : ZMod p) * d - b * c = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hd
  have cast (C : SL(2, ℤ)) (u v : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
  refine ⟨e, Finite.injective_iff_bijective.mp (slope_inj (p := p) a b c d detp), ?_⟩
  intro i
  cases hi : e i with
  | none =>
    cases i with
    | none =>
      change slope (c : ZMod p) d = none at hi
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp (slope_none hi)
      have tn : (N : ℤ) ∣ t := by
        have hcop : IsCoprime (N : ℤ) (p : ℤ) :=
          (hp.coprime_iff_not_dvd.mpr hpN).symm.isCoprime
        apply hcop.dvd_of_dvd_mul_left
        rw [← ht]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc
      let B : SL(2, ℤ) := ⟨!![a, p * b; t, d], by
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
      fin_cases r <;> fin_cases s <;> simp [B, a, b, d] <;> first | ring1 | linear_combination ht'
    | some i =>
      let x : ℤ := i.val
      change slope ((a : ZMod p) + (i.val : ZMod p) * (c : ZMod p))
        ((b : ZMod p) + (i.val : ZMod p) * (d : ZMod p)) = none at hi
      have divis : (p : ℤ) ∣ a + x * c := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [x] using slope_none hi
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![t, b + x * d; c, p * d], by
        simp [Matrix.det_fin_two]
        linear_combination hd - d * ht⟩
      have hB : B ∈ Gamma0 N := Gamma0_mem.mpr hc
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [x, a, c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, matrixD, Matrix.mul_apply,
        Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B, b, c, d, x] <;> first | ring1 | linear_combination ht'
  | some j =>
    let y : ℤ := j.val
    cases i with
    | none =>
      change slope (c : ZMod p) d = some j at hi
      have divis : (p : ℤ) ∣ d - c * y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [y] using sub_eq_zero.mpr (slope_some hi)
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![p * a, b - a * y; c, t], by
        simp [Matrix.det_fin_two]
        linear_combination hd - a * ht⟩
      have hB : B ∈ Gamma0 N := Gamma0_mem.mpr hc
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [y, d, c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, matrixD, Matrix.mul_apply,
        Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B, a, b, c, y] <;> first | ring1 | linear_combination ht'
    | some i =>
      let x : ℤ := i.val
      change slope ((a : ZMod p) + (i.val : ZMod p) * (c : ZMod p))
        ((b : ZMod p) + (i.val : ZMod p) * (d : ZMod p)) = some j at hi
      have divis : (p : ℤ) ∣ b + x * d - (a + x * c) * y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [x, y] using sub_eq_zero.mpr (slope_some hi)
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![a + x * c, t; (p : ℤ) * c, d - c * y], by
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
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B, a, c, d, x, y] <;>
        first | ring1 | linear_combination ht'

end GoodCosets

section GoodHecke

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
lemma conjV (A : SL(2, ℤ)) (hA : A ∈ Gamma0 (p * N)) :
    ∃ B ∈ G N, V p * Matrix.SpecialLinearGroup.mapGL ℝ A = B * V p := by
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod (p * N)) = 0 := Gamma0_mem.mp hA
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c (p * N)).mp hc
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
  fin_cases r <;> fin_cases s <;> simp [B, a, b, d, ht'] <;> ring

def old (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p * N)) 2 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨A, hA, rfl⟩
    apply SlashInvariantFormClass.slash_action_eq f
    refine ⟨A, Gamma0_mem.mpr ?_, rfl⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr
      ((show (N : ℤ) ∣ ((p * N : ℕ) : ℤ) by simp).trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (p * N)).mp (Gamma0_mem.mp hA)))
  holo' := CuspFormClass.holo f
  zero_at_cusps' := by
    intro c hc
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

def shifted (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p * N)) 2 where
  toFun := (f : ℍ → ℂ) ∣[(2 : ℤ)] V p
  slash_action_eq' := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨B, hB, e⟩ := conjV A hA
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

open Function.Periodic in
lemma shifted_coeff (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) (m : ℕ) :
    (qExpansion 1 (shifted p f)).coeff m =
    if p ∣ m then (qExpansion 1 f).coeff (m / p) * p else 0 := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have period' : (1 : ℝ) ∈ (G (p * N)).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique
    (c := fun n => if p ∣ n then (qExpansion 1 f).coeff (n / p) * p else 0)
    (f := shifted p f) (by norm_num : (0 : ℝ) < 1) period' _ m
  intro z
  have hi : Function.Injective (fun n : ℕ => p * n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  apply (hi.hasSum_iff (by
    intro n hn
    have h : ¬ p ∣ n := fun h => hn (by obtain ⟨k, rfl⟩ := h; exact ⟨k, rfl⟩)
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

lemma E_eq_V (p : ℕ) [NeZero p] : E p = V p := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [matrixE, matrixV]

def slashSum (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i : Option (Fin p), f ∣[(2 : ℤ)] Dext i

omit [NeZero N] in
lemma invariant_good (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N)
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

def raised (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p * N)) 2 :=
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
    exact invariant_good f hp hpN γ hγ
  holo' := CuspFormClass.holo (raised p f)
  zero_at_cusps' := by
    intro c hc
    apply CuspFormClass.zero_at_cusps (raised p f)
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

lemma hecke_apply (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N) (τ : ℍ) :
    hecke f hp hpN τ =
      (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) := by
  have h1 : (hecke f hp hpN : ℍ → ℂ) τ = ((f : ℍ → ℂ) ∣[(2 : ℤ)] V p) τ +
      ∑ i : Fin p, ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) τ := by
    change (raised p f : ℍ → ℂ) τ = _
    rw [action, slashSum, Finset.sum_apply, Fintype.sum_option]
    simp [Dext, E_eq_V]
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

lemma hecke_coeff (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N) (n : ℕ) :
    (qExpansion 1 (hecke f hp hpN)).coeff n = (qExpansion 1 f).coeff (p * n) +
      if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n / p) else 0 := by
  have period : (1 : ℝ) ∈ (G (p * N)).strictPeriods := by simp [G]
  change (qExpansion 1 (raised p f)).coeff n = _
  rw [raised, FunLike.coe_add, ModularForm.qExpansion_add one_pos period, map_add,
    shifted_coeff, up_coeff]
  rw [add_comm, mul_comm _ (p : ℂ)]
  rfl

def heckeLin (hp : p.Prime) (hpN : ¬ p ∣ N) : Module.End ℂ (CuspForm (G N) 2) where
  toFun f := hecke f hp hpN
  map_add' f g := by
    ext τ
    simp only [CuspForm.coe_add, Pi.add_apply, hecke_apply]
    rw [Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    ext τ
    simp only [CuspForm.coe_smul, Pi.smul_apply, smul_eq_mul, hecke_apply, RingHom.id_apply]
    rw [← Finset.mul_sum]
    ring

end GoodHecke

private lemma cuspForm_ext_qExpansion {N : ℕ} [NeZero N] (f g : CuspForm (G N) 2)
    (h : ∀ n : ℕ, (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) : f = g := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have hq0 : qExpansion 1 (ModularFormClass.modularForm (f - g)) = 0 := by
    ext n
    change (qExpansion 1 (⇑f - ⇑g)).coeff n = 0
    rw [ModularForm.qExpansion_sub one_pos period f g, map_sub, h n, sub_self]
  have hmod0 : ModularFormClass.modularForm (f - g) = 0 :=
    (ModularForm.qExpansion_eq_zero_iff one_pos period _).mp hq0
  apply sub_eq_zero.mp
  ext z
  exact DFunLike.congr_fun hmod0 z

private lemma heckeLin_comm {K p q : ℕ} [NeZero K]
    (hp : p.Prime) (hpK : ¬ p ∣ K) (hq : q.Prime) (hqK : ¬ q ∣ K) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : NeZero q := ⟨hq.ne_zero⟩
    heckeLin (N := K) hp hpK * heckeLin (N := K) hq hqK =
      heckeLin (N := K) hq hqK * heckeLin (N := K) hp hpK := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  apply LinearMap.ext
  intro f
  apply cuspForm_ext_qExpansion
  intro n
  by_cases hpq : p = q
  · subst hpq; rfl
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hq_pn : q ∣ p * n ↔ q ∣ n := hcop.symm.dvd_mul_left
  have hp_qn : p ∣ q * n ↔ p ∣ n := hcop.dvd_mul_left
  change (qExpansion 1 (hecke (hecke f hq hqK) hp hpK)).coeff n =
    (qExpansion 1 (hecke (hecke f hp hpK) hq hqK)).coeff n
  simp only [hecke_coeff, hq_pn, hp_qn]
  by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n
  · have hq_np : q ∣ n / p := by
      have : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpn]
      exact hcop.symm.dvd_mul_left.mp this
    have hp_nq : p ∣ n / q := by
      have : p ∣ q * (n / q) := by rwa [Nat.mul_div_cancel' hqn]
      exact hcop.dvd_mul_left.mp this
    have hmul : q * (p * n) = p * (q * n) := by ring
    have hdiv1 : p * n / q = p * (n / q) := Nat.mul_div_assoc p hqn
    have hdiv2 : q * n / p = q * (n / p) := Nat.mul_div_assoc q hpn
    have hdiv3 : n / p / q = n / q / p := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    simp only [hpn, hqn, hq_np, hp_nq, ↓reduceIte, hmul, hdiv1, hdiv2, hdiv3]
    ring
  · have hq_np : ¬ q ∣ n / p := by
      intro hd
      exact hqn (Nat.dvd_trans hd (Nat.div_dvd_of_dvd hpn))
    have hdiv2 : q * n / p = q * (n / p) := Nat.mul_div_assoc q hpn
    have hmul : q * (p * n) = p * (q * n) := by ring
    simp only [hpn, hqn, hq_np, ↓reduceIte, hmul, hdiv2]
    ring
  · have hp_nq : ¬ p ∣ n / q := by
      intro hd
      exact hpn (Nat.dvd_trans hd (Nat.div_dvd_of_dvd hqn))
    have hdiv1 : p * n / q = p * (n / q) := Nat.mul_div_assoc p hqn
    have hmul : q * (p * n) = p * (q * n) := by ring
    simp only [hpn, hqn, hp_nq, ↓reduceIte, hmul, hdiv1]
    ring
  · have hmul : q * (p * n) = p * (q * n) := by ring
    simp only [hpn, hqn, ↓reduceIte, hmul]

end HeckeOp


section CommAlg


variable {B : Type*} [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]

private lemma isMaximal_of_isPrime_fd {𝔮 : Ideal B} (h𝔮 : 𝔮.IsPrime) : 𝔮.IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  haveI : IsDomain (B ⧸ 𝔮) := Ideal.Quotient.isDomain 𝔮
  haveI : FiniteDimensional ℂ (B ⧸ 𝔮) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ ℂ 𝔮).toLinearMap Ideal.Quotient.mk_surjective
  refine ⟨exists_pair_ne (B ⧸ 𝔮), mul_comm, fun {x} hx => ?_⟩
  let L : (B ⧸ 𝔮) →ₗ[ℂ] (B ⧸ 𝔮) := LinearMap.mulLeft ℂ x
  have hinj : Function.Injective L := fun a b hab =>
    mul_left_cancel₀ hx (by simpa [L] using hab)
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨y, hy⟩ := hsurj 1
  exact ⟨y, by simpa [L, mul_comm] using hy⟩

private lemma finite_maximalIdeals_fd : Set.Finite { 𝔮 : Ideal B | 𝔮.IsMaximal } := by
  by_contra hinf
  obtain ⟨s, hs_sub, hs_card⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℂ B + 1)
  have hcop : Pairwise fun i j : s => IsCoprime i.1 j.1 := by
    intro i j hij
    have hi : i.1.IsMaximal := hs_sub i.2
    have hj : j.1.IsMaximal := hs_sub j.2
    have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    exact Ideal.isCoprime_iff_sup_eq.mpr (hi.coprime_of_ne hj hne)
  let e := Ideal.quotientInfRingEquivPiQuotient (fun i : s => i.1) hcop
  let f : B →ₗ[ℂ] ∀ i : s, B ⧸ i.1 := {
    toFun := fun b i => Ideal.Quotient.mk i.1 b
    map_add' := fun _ _ => by ext; simp
    map_smul' := fun c b => by
      ext i
      exact map_smul (Ideal.Quotient.mkₐ ℂ i.1) c b }
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨q, hq⟩ := e.surjective y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨b, ?_⟩
    ext i
    exact congrFun hq i
  have hle : Module.finrank ℂ (∀ i : s, B ⧸ i.1) ≤ Module.finrank ℂ B :=
    LinearMap.finrank_le_finrank_of_surjective hf_surj
  have hpi : Module.finrank ℂ (∀ i : s, B ⧸ i.1) = ∑ i : s, Module.finrank ℂ (B ⧸ i.1) :=
    Module.finrank_pi_fintype ℂ
  have hge : s.card ≤ ∑ i : s, Module.finrank ℂ (B ⧸ i.1) := by
    calc s.card = ∑ _i : s, 1 := by simp
      _ ≤ ∑ i : s, Module.finrank ℂ (B ⧸ i.1) := by
        apply Finset.sum_le_sum
        intro i _
        haveI : i.1.IsMaximal := hs_sub i.2
        letI : Field (B ⧸ i.1) := Ideal.Quotient.field i.1
        exact Module.finrank_pos
  omega

private lemma exists_finset_maximalIdeals_prod_pow_eq_bot [Nontrivial B] :
    ∃ (Ms : Finset (Ideal B)) (N : ℕ), 0 < N ∧
      (∀ 𝔮 ∈ Ms, 𝔮.IsMaximal) ∧ (∏ 𝔮 ∈ Ms, 𝔮) ^ N = ⊥ := by
  let Ms : Finset (Ideal B) := finite_maximalIdeals_fd (B := B).toFinset
  have hMs : ∀ 𝔮 ∈ Ms, 𝔮.IsMaximal := fun 𝔮 h𝔮 =>
    (Set.Finite.mem_toFinset _).mp h𝔮
  let J : Ideal B := ∏ 𝔮 ∈ Ms, 𝔮
  have hJ_le_rad : J ≤ (⊥ : Ideal B).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P hP => ?_
    have hPmax : P.IsMaximal := isMaximal_of_isPrime_fd hP.2
    have hPmem : P ∈ Ms := (Set.Finite.mem_toFinset _).mpr hPmax
    exact Ideal.prod_le_inf.trans (Finset.inf_le hPmem)
  haveI : IsNoetherianRing B := isNoetherian_of_tower ℂ inferInstance
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ_le_rad (IsNoetherian.noetherian J)
  refine ⟨Ms, n + 1, Nat.succ_pos n, hMs, ?_⟩
  rw [eq_bot_iff]
  exact (Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn

private lemma algHom_of_isMaximal_fd {𝔮 : Ideal B} (h𝔮 : 𝔮.IsMaximal) :
    ∃ χ : B →ₐ[ℂ] ℂ, RingHom.ker χ.toRingHom = 𝔮 := by
  haveI : 𝔮.IsMaximal := h𝔮
  letI : Field (B ⧸ 𝔮) := Ideal.Quotient.field 𝔮
  haveI : FiniteDimensional ℂ (B ⧸ 𝔮) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ ℂ 𝔮).toLinearMap Ideal.Quotient.mk_surjective
  haveI : Algebra.IsIntegral ℂ (B ⧸ 𝔮) := Algebra.IsIntegral.of_finite ℂ (B ⧸ 𝔮)
  have hbij : Function.Bijective (Algebra.ofId ℂ (B ⧸ 𝔮)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := B ⧸ 𝔮)
  let e : ℂ ≃ₐ[ℂ] (B ⧸ 𝔮) := AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ 𝔮)) hbij
  let χ : B →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ 𝔮)
  refine ⟨χ, ?_⟩
  ext b
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.comp_apply, AlgEquiv.coe_algHom, χ]
  constructor
  · intro hb
    have h0 : (Ideal.Quotient.mkₐ ℂ 𝔮) b = 0 := by
      have := congrArg e hb
      simpa using this
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  · intro hb
    have h0 : (Ideal.Quotient.mkₐ ℂ 𝔮) b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    simp [h0]

private lemma ideal_comap_mul_le {A C : Type*} [CommRing A] [CommRing C] (f : A →+* C)
    (I₁ I₂ : Ideal C) : I₁.comap f * I₂.comap f ≤ (I₁ * I₂).comap f := by
  rw [Ideal.mul_le]
  intro a ha b hb
  rw [Ideal.mem_comap, map_mul]
  exact Ideal.mul_mem_mul ha hb

private lemma ideal_pow_mono {A : Type*} [CommRing A] {I₁ I₂ : Ideal A}
    (hle : I₁ ≤ I₂) (k : ℕ) : I₁ ^ k ≤ I₂ ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih hle

private lemma ideal_prod_comap_le {A C ι : Type*} [CommRing A] [CommRing C] (f : A →+* C)
    (s : Finset ι) (F : ι → Ideal C) :
    ∏ i ∈ s, (F i).comap f ≤ (∏ i ∈ s, F i).comap f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact (Ideal.mul_mono le_rfl ih).trans (ideal_comap_mul_le f _ _)

private lemma ideal_pow_comap_le {A C : Type*} [CommRing A] [CommRing C] (f : A →+* C)
    (J : Ideal C) (k : ℕ) : (J.comap f) ^ k ≤ (J ^ k).comap f := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (Ideal.mul_mono ih le_rfl).trans (ideal_comap_mul_le f _ _)

private lemma ideal_le_of_pow_le_prime {A : Type*} [CommRing A] {P J : Ideal A}
    (hP : P.IsPrime) {k : ℕ} (hk : J ^ k ≤ P) : J ≤ P := by
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top] at hk
    exact absurd (top_le_iff.mp hk) hP.ne_top
  | succ n ih =>
    rw [pow_succ] at hk
    rcases hP.mul_le.mp hk with h1 | h2
    · exact ih h1
    · exact h2

private lemma exists_mem_le_of_prod_le_prime {A ι : Type*} [CommRing A] {P : Ideal A}
    (hP : P.IsPrime) (s : Finset ι) (F : ι → Ideal A) (hprod : ∏ i ∈ s, F i ≤ P) :
    ∃ i ∈ s, F i ≤ P := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top] at hprod
    exact absurd (top_le_iff.mp hprod) hP.ne_top
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat] at hprod
    rcases hP.mul_le.mp hprod with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · obtain ⟨i, hi, hle⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hi, hle⟩

private lemma lift_prime_to_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Nontrivial B] (eval : B →ₐ[ℂ] Module.End ℂ V) (heval_inj : Function.Injective eval)
    (𝕋 : Subring B) (𝔭₀ : Ideal 𝕋) (h𝔭₀ : 𝔭₀.IsPrime) :
    ∃ (g : V) (χ : B →ₐ[ℂ] ℂ),
      g ≠ 0 ∧
      (∀ T : B, eval T g = χ T • g) ∧
      (∀ T : 𝕋, χ T.1 = 0 → T ∈ 𝔭₀) := by
  obtain ⟨Ms, N, hN_pos, hMs_max, hMs_pow⟩ :=
    exists_finset_maximalIdeals_prod_pow_eq_bot (B := B)
  have hprod_le : (∏ 𝔮 ∈ Ms, 𝔮.comap 𝕋.subtype) ^ N ≤ 𝔭₀ := by
    have h1 : (∏ 𝔮 ∈ Ms, 𝔮.comap 𝕋.subtype) ^ N ≤ ((∏ 𝔮 ∈ Ms, 𝔮) ^ N).comap 𝕋.subtype :=
      (ideal_pow_mono (ideal_prod_comap_le 𝕋.subtype Ms id) N).trans
        (ideal_pow_comap_le 𝕋.subtype _ N)
    rw [hMs_pow] at h1
    have hbot : (⊥ : Ideal B).comap 𝕋.subtype = ⊥ := by
      ext x
      rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [hbot] at h1
    exact h1.trans bot_le
  have hprod_le' : ∏ 𝔮 ∈ Ms, 𝔮.comap 𝕋.subtype ≤ 𝔭₀ :=
    ideal_le_of_pow_le_prime h𝔭₀ hprod_le
  obtain ⟨𝔮, h𝔮_mem, h𝔮_le⟩ :=
    exists_mem_le_of_prod_le_prime h𝔭₀ Ms (fun 𝔮 => 𝔮.comap 𝕋.subtype) hprod_le'
  have h𝔮_max : 𝔮.IsMaximal := hMs_max 𝔮 h𝔮_mem
  obtain ⟨χ, hχ_ker⟩ := algHom_of_isMaximal_fd h𝔮_max
  let J : Ideal B := ∏ 𝔮' ∈ Ms.erase 𝔮, 𝔮' ^ N
  have h𝔮J_bot : 𝔮 ^ N * J = ⊥ := by
    have h1 : 𝔮 ^ N * J = ∏ 𝔮' ∈ Ms, 𝔮' ^ N :=
      Finset.mul_prod_erase Ms (fun 𝔮' => 𝔮' ^ N) h𝔮_mem
    have h2 : ∏ 𝔮' ∈ Ms, 𝔮' ^ N = (∏ 𝔮' ∈ Ms, 𝔮') ^ N :=
      Finset.prod_pow Ms N (fun 𝔮' => 𝔮')
    rw [h1, h2, hMs_pow]
  have h𝔮J_cop : IsCoprime (𝔮 ^ N) J := by
    apply IsCoprime.prod_right
    intro 𝔮' h𝔮'
    have hne : 𝔮 ≠ 𝔮' := (Finset.mem_erase.mp h𝔮').1.symm
    have h𝔮'_max : 𝔮'.IsMaximal := hMs_max 𝔮' (Finset.mem_erase.mp h𝔮').2
    exact (Ideal.isCoprime_iff_sup_eq.mpr (h𝔮_max.coprime_of_ne h𝔮'_max hne)).pow
  have hJ_ne_bot : J ≠ ⊥ := by
    intro hbot
    have htop : 𝔮 ^ N = ⊤ := by
      have := Ideal.isCoprime_iff_sup_eq.mp h𝔮J_cop
      rwa [hbot, sup_bot_eq] at this
    have hle : 𝔮 ^ N ≤ 𝔮 := Ideal.pow_le_self hN_pos.ne'
    rw [htop] at hle
    exact h𝔮_max.ne_top (top_le_iff.mp hle)
  obtain ⟨e, heJ, he_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ_ne_bot
  have he1_ne : eval e ≠ 0 := fun h0 => he_ne (heval_inj (h0.trans (map_zero eval).symm))
  have hex_v0 : ∃ v₀ : V, eval e v₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact he1_ne (LinearMap.ext hall)
  obtain ⟨v₀, hv₀⟩ := hex_v0
  have hex_kill : ∃ k : ℕ, ∀ T ∈ 𝔮 ^ k, eval T (eval e v₀) = 0 := by
    refine ⟨N, fun T hT => ?_⟩
    have hTe : T * e ∈ 𝔮 ^ N * J := Ideal.mul_mem_mul hT heJ
    rw [h𝔮J_bot, Ideal.mem_bot] at hTe
    have : eval T (eval e v₀) = eval (T * e) v₀ := by rw [map_mul]; rfl
    rw [this, hTe, map_zero, LinearMap.zero_apply]
  let k₀ : ℕ := Nat.find hex_kill
  have hk₀_spec : ∀ T ∈ 𝔮 ^ k₀, eval T (eval e v₀) = 0 := Nat.find_spec hex_kill
  have hk₀_ne_zero : k₀ ≠ 0 := by
    intro h0
    have h1 := hk₀_spec 1 (by rw [h0, pow_zero, Ideal.one_eq_top]; trivial)
    rw [map_one] at h1
    exact hv₀ h1
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne_zero
  have hm_not : ¬ ∀ T ∈ 𝔮 ^ m, eval T (eval e v₀) = 0 :=
    Nat.find_min hex_kill (by omega)
  push_neg at hm_not
  obtain ⟨T₀, hT₀_mem, hg_ne⟩ := hm_not
  let g : V := eval T₀ (eval e v₀)
  have hg_kill : ∀ S ∈ 𝔮, eval S g = 0 := by
    intro S hS
    have hST₀ : S * T₀ ∈ 𝔮 ^ k₀ := by
      rw [hm, pow_succ']
      exact Ideal.mul_mem_mul hS hT₀_mem
    have : eval S g = eval (S * T₀) (eval e v₀) := by rw [map_mul]; rfl
    rw [this]
    exact hk₀_spec (S * T₀) hST₀
  have hg_eig : ∀ T : B, eval T g = χ T • g := by
    intro T
    have hmem : T - algebraMap ℂ B (χ T) ∈ 𝔮 := by
      rw [← hχ_ker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, AlgHom.commutes]
      simp
    have h0 := hg_kill _ hmem
    rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply] at h0
    exact sub_eq_zero.mp h0
  refine ⟨g, χ, hg_ne, hg_eig, fun T hT => ?_⟩
  apply h𝔮_le
  rw [Ideal.mem_comap, ← hχ_ker, RingHom.mem_ker]
  exact hT


end CommAlg


/-! ## Section 4: Simultaneous `U_p` Diagonalization, Integrality, and Integral Extension -/

section Helpers

private lemma form_ext_coeff {K : ℕ} [NeZero K] (f g : CuspForm (G K) 2)
    (h : ∀ n : ℕ, (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) : f = g := by
  have per : (1 : ℝ) ∈ (G K).strictPeriods := by simp [G]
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

private def upLin {K p : ℕ} [NeZero K] [NeZero p] (hpK : p ∣ K) :
    Module.End ℂ (CuspForm (G K) 2) where
  toFun f := IntegralTransport.HasseWeilUp.up f hpK
  map_add' f g := by
    apply form_ext_coeff; intro n
    have per : (1 : ℝ) ∈ (G K).strictPeriods := by simp [G]
    rw [IntegralTransport.HasseWeilUp.coeff, CuspForm.coe_add,
      ModularForm.qExpansion_add one_pos per f g, map_add,
      CuspForm.coe_add, ModularForm.qExpansion_add one_pos per, map_add,
      IntegralTransport.HasseWeilUp.coeff, IntegralTransport.HasseWeilUp.coeff]
  map_smul' c f := by
    apply form_ext_coeff; intro n
    have per : (1 : ℝ) ∈ (G K).strictPeriods := by simp [G]
    rw [IntegralTransport.HasseWeilUp.coeff, CuspForm.coe_smul,
      ModularForm.qExpansion_smul one_pos per c f, RingHom.id_apply,
      CuspForm.coe_smul, ModularForm.qExpansion_smul one_pos per c,
      PowerSeries.coeff_smul, PowerSeries.coeff_smul, IntegralTransport.HasseWeilUp.coeff]

private lemma upLin_coeff {K p : ℕ} [NeZero K] [NeZero p] (hpK : p ∣ K)
    (f : CuspForm (G K) 2) (n : ℕ) :
    (qExpansion 1 (upLin hpK f)).coeff n = (qExpansion 1 f).coeff (p * n) :=
  IntegralTransport.HasseWeilUp.coeff f hpK n

private lemma upLin_comm {K p q : ℕ} [NeZero K] [NeZero p] [NeZero q]
    (hpK : p ∣ K) (hqK : q ∣ K) :
    upLin (K := K) hpK * upLin (K := K) hqK = upLin (K := K) hqK * upLin (K := K) hpK := by
  apply LinearMap.ext; intro f
  apply form_ext_coeff; intro n
  change (qExpansion 1 (upLin hpK (upLin hqK f))).coeff n =
    (qExpansion 1 (upLin hqK (upLin hpK f))).coeff n
  rw [upLin_coeff, upLin_coeff, upLin_coeff, upLin_coeff]
  congr 1; ring

private lemma heckeLin_upLin_comm {K p q : ℕ} [NeZero K] [NeZero p] [NeZero q]
    (hp : p.Prime) (hpK : ¬ p ∣ K) (hq : q.Prime) (hqK : q ∣ K) :
    HeckeOp.heckeLin (N := K) hp hpK * upLin (K := K) hqK =
      upLin (K := K) hqK * HeckeOp.heckeLin (N := K) hp hpK := by
  apply LinearMap.ext; intro f
  apply form_ext_coeff; intro n
  have hne : p ≠ q := fun h => hpK (h ▸ hqK)
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have hp_qn : p ∣ q * n ↔ p ∣ n := hcop.dvd_mul_left
  change (qExpansion 1 (HeckeOp.hecke (upLin hqK f) hp hpK)).coeff n =
    (qExpansion 1 (upLin hqK (HeckeOp.hecke f hp hpK))).coeff n
  rw [HeckeOp.hecke_coeff, upLin_coeff, upLin_coeff, upLin_coeff, HeckeOp.hecke_coeff]
  by_cases hpn : p ∣ n
  · have hpqn : p ∣ q * n := hp_qn.mpr hpn
    have hdiv : q * n / p = q * (n / p) := Nat.mul_div_assoc q hpn
    have hmul : q * (p * n) = p * (q * n) := by ring
    simp only [hpn, hpqn, ↓reduceIte, hdiv, hmul]
  · have hpqn : ¬ p ∣ q * n := mt hp_qn.mp hpn
    have hmul : q * (p * n) = p * (q * n) := by ring
    simp only [hpn, hpqn, ↓reduceIte, hmul]

private lemma exists_simultaneous_eigenvector_of_comm {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W]
    {ι : Type*} (U : ι → Module.End ℂ W) (hcomm : ∀ i j, U i * U j = U j * U i) :
    ∃ (w : W) (lam : ι → ℂ), w ≠ 0 ∧ ∀ i, U i w = lam i • w := by
  let S_op : Set (Module.End ℂ W) := Set.range U
  have hS_comm : ∀ x ∈ S_op, ∀ y ∈ S_op, x * y = y * x := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hcomm i j
  let C_sub : Subalgebra ℂ (Module.End ℂ W) := Algebra.adjoin ℂ S_op
  have hC_comm : ∀ x y : C_sub, x * y = y * x := by
    have h1 : ∀ x ∈ C_sub, ∀ y ∈ S_op, x * y = y * x := by
      intro x hx y hy
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact hS_comm x hx y hy
      | algebraMap c => simp [Algebra.commutes]
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
      | mul x₁ x₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
    intro x y
    rcases y with ⟨y, hy⟩
    apply Subtype.ext
    change x.1 * y = y * x.1
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact h1 x.1 x.2 y hy
    | algebraMap c => simp [Algebra.commutes]
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
    | mul y₁ y₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
  letI instCommRingC : CommRing C_sub :=
    { (inferInstance : Ring C_sub) with mul_comm := hC_comm }
  haveI : FiniteDimensional ℂ C_sub := show Module.Finite ℂ C_sub.toSubmodule from inferInstance
  obtain ⟨w₁, w₂, hwne⟩ := exists_pair_ne W
  have hw0 : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hwne
  haveI : Nontrivial C_sub := ⟨⟨1, 0, fun h10 => by
    have h10' : (1 : Module.End ℂ W) = 0 := congrArg Subtype.val h10
    exact hw0 (by simpa using congrArg (fun X : Module.End ℂ W => X (w₁ - w₂)) h10')⟩⟩
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal C_sub
  let 𝕋_top : Subring C_sub := ⊤
  let 𝔭₀ : Ideal 𝕋_top := 𝔪.comap 𝕋_top.subtype
  have h𝔭₀ : 𝔭₀.IsPrime := Ideal.IsPrime.comap 𝕋_top.subtype (hK := h𝔪.isPrime)
  obtain ⟨w, χ, hw_ne, hw_eig, _⟩ :=
    lift_prime_to_eigenvector (B := C_sub) C_sub.val Subtype.val_injective 𝕋_top 𝔭₀ h𝔭₀
  refine ⟨w, fun i => χ ⟨U i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, hw_ne, fun i => ?_⟩
  exact hw_eig ⟨U i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

private lemma exists_full_eigenform_of_good {K : ℕ} [NeZero K]
    (μ : ℕ → ℂ) (g : CuspForm (G K) 2) (hg_ne : g ≠ 0)
    (hg_good : ∀ (p : ℕ) (hp : p.Prime) (hpK : ¬ p ∣ K),
      letI : NeZero p := ⟨hp.ne_zero⟩
      HeckeOp.heckeLin (N := K) hp hpK g = μ p • g) :
    ∃ g₀ : CuspForm (G K) 2,
      (qExpansion 1 g₀).coeff 1 = 1 ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ K → (qExpansion 1 g₀).coeff p = μ p) ∧
      ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        (qExpansion 1 g₀).coeff (p * n) +
          (if p ∣ K then 0 else if p ∣ n then (p : ℂ) * (qExpansion 1 g₀).coeff (n / p) else 0) =
          (qExpansion 1 g₀).coeff p * (qExpansion 1 g₀).coeff n := by
  let V := CuspForm (G K) 2
  haveI : (G K).IsArithmetic := by unfold G; infer_instance
  haveI : (G K).HasDetOne := by unfold G; infer_instance
  haveI : FiniteDimensional ℂ V := cuspFinite (G K) 2
  have per : (1 : ℝ) ∈ (G K).strictPeriods := by simp [G]
  let W : Submodule ℂ V := {
    carrier := { h : V | ∀ (p : ℕ) (hp : p.Prime) (hpK : ¬ p ∣ K),
      letI : NeZero p := ⟨hp.ne_zero⟩
      HeckeOp.heckeLin (N := K) hp hpK h = μ p • h }
    zero_mem' := fun p hp hpK => by
      letI : NeZero p := ⟨hp.ne_zero⟩
      simp
    add_mem' := fun {u v} hu hv p hp hpK => by
      letI : NeZero p := ⟨hp.ne_zero⟩
      rw [map_add, hu p hp hpK, hv p hp hpK, smul_add]
    smul_mem' := fun c {u} hu p hp hpK => by
      letI : NeZero p := ⟨hp.ne_zero⟩
      rw [map_smul, hu p hp hpK, smul_comm] }
  haveI : FiniteDimensional ℂ W := inferInstance
  haveI : Nontrivial W := ⟨⟨⟨g, hg_good⟩, 0, fun h0 => hg_ne (congrArg Subtype.val h0)⟩⟩
  let ι := { p : ℕ // p.Prime ∧ p ∣ K }
  let U_W : ι → Module.End ℂ W := fun q =>
    letI : NeZero q.1 := ⟨q.2.1.ne_zero⟩
    { toFun := fun w => ⟨upLin q.2.2 w.1, fun p hp hpK => by
        letI : NeZero p := ⟨hp.ne_zero⟩
        have hcomm := congrFun (congrArg DFunLike.coe (heckeLin_upLin_comm hp hpK q.2.1 q.2.2)) w.1
        change HeckeOp.heckeLin hp hpK (upLin q.2.2 w.1) = μ p • upLin q.2.2 w.1
        change HeckeOp.heckeLin hp hpK (upLin q.2.2 w.1) = upLin q.2.2 (HeckeOp.heckeLin hp hpK w.1) at hcomm
        rw [hcomm, w.2 p hp hpK, map_smul]⟩
      map_add' := fun u v => Subtype.ext ((upLin q.2.2).map_add u.1 v.1)
      map_smul' := fun c u => Subtype.ext ((upLin q.2.2).map_smul c u.1) }
  have hU_comm : ∀ i j : ι, U_W i * U_W j = U_W j * U_W i := by
    intro i j
    letI : NeZero i.1 := ⟨i.2.1.ne_zero⟩
    letI : NeZero j.1 := ⟨j.2.1.ne_zero⟩
    apply LinearMap.ext; intro w
    apply Subtype.ext
    exact congrFun (congrArg DFunLike.coe (upLin_comm (K := K) i.2.2 j.2.2)) w.1
  obtain ⟨h₀, lam_bad, hh₀_ne, hh₀_bad⟩ := exists_simultaneous_eigenvector_of_comm U_W hU_comm
  have hh₀_val_ne : h₀.1 ≠ 0 := fun h0 => hh₀_ne (Subtype.ext h0)
  let lam : ℕ → ℂ := fun p =>
    if hp : p.Prime ∧ p ∣ K then lam_bad ⟨p, hp⟩ else μ p
  have hrec_h₀ : ∀ p : ℕ, p.Prime → ∀ n : ℕ,
      (qExpansion 1 h₀.1).coeff (p * n) +
        (if p ∣ K then 0 else if p ∣ n then (p : ℂ) * (qExpansion 1 h₀.1).coeff (n / p) else 0) =
        lam p * (qExpansion 1 h₀.1).coeff n := by
    intro p hp n
    letI : NeZero p := ⟨hp.ne_zero⟩
    by_cases hpK : p ∣ K
    · simp only [hpK, ↓reduceIte, add_zero]
      have hlam : lam p = lam_bad ⟨p, hp, hpK⟩ := by simp [lam, hp, hpK]
      rw [hlam]
      have h1 : upLin hpK h₀.1 = lam_bad ⟨p, hp, hpK⟩ • h₀.1 :=
        congrArg Subtype.val (hh₀_bad ⟨p, hp, hpK⟩)
      have h2 := congrArg (fun u : V => (qExpansion 1 u).coeff n) h1
      rw [upLin_coeff, CuspForm.coe_smul, ModularForm.qExpansion_smul one_pos per] at h2
      simpa only [PowerSeries.coeff_smul, smul_eq_mul] using h2
    · simp only [hpK, ↓reduceIte]
      have hlam : lam p = μ p := by simp [lam, hpK]
      rw [hlam]
      have h1 : HeckeOp.heckeLin hp hpK h₀.1 = μ p • h₀.1 := h₀.2 p hp hpK
      have h2 := congrArg (fun u : V => (qExpansion 1 u).coeff n) h1
      change (qExpansion 1 (HeckeOp.hecke h₀.1 hp hpK)).coeff n =
        (qExpansion 1 (⇑(μ p • h₀.1))).coeff n at h2
      rw [HeckeOp.hecke_coeff, CuspForm.coe_smul, ModularForm.qExpansion_smul one_pos per] at h2
      simpa only [PowerSeries.coeff_smul, smul_eq_mul] using h2
  have hc1_ne : (qExpansion 1 h₀.1).coeff 1 ≠ 0 := by
    intro hc1
    have hall : ∀ n : ℕ, (qExpansion 1 h₀.1).coeff n = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rcases n with _ | _ | m'
        · exact CuspFormClass.qExpansion_coeff_zero h₀.1 one_pos per
        · exact hc1
        · obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (show m' + 2 ≠ 1 by omega)
          have hk_lt : k < m' + 2 := by
            have hk_pos : 0 < k := by
              by_contra h0; have : k = 0 := by omega
              rw [this, mul_zero] at hk; omega
            have hp2 : 2 ≤ p := hp.two_le
            nlinarith
          have hr := hrec_h₀ p hp k
          rw [ih k hk_lt, ih (k / p) (lt_of_le_of_lt (Nat.div_le_self k p) hk_lt),
            mul_zero, mul_zero, ite_self, ite_self, add_zero] at hr
          rwa [hk]
    exact hh₀_val_ne (form_ext_coeff h₀.1 0 fun n => by
      rw [hall n]; change (0 : ℂ) = (qExpansion 1 (0 : ℍ → ℂ)).coeff n
      rw [UpperHalfPlane.qExpansion_zero]; rfl)
  let α : ℂ := ((qExpansion 1 h₀.1).coeff 1)⁻¹
  let g₀ : V := α • h₀.1
  have hcg₀ : ∀ n : ℕ, (qExpansion 1 g₀).coeff n = α * (qExpansion 1 h₀.1).coeff n := fun n => by
    change (qExpansion 1 (⇑(α • h₀.1))).coeff n = _
    rw [CuspForm.coe_smul, ModularForm.qExpansion_smul one_pos per]
    simp only [PowerSeries.coeff_smul, smul_eq_mul]
  have hc1' : (qExpansion 1 g₀).coeff 1 = 1 := by rw [hcg₀ 1]; exact inv_mul_cancel₀ hc1_ne
  have hrec' : ∀ p : ℕ, p.Prime → ∀ n : ℕ,
      (qExpansion 1 g₀).coeff (p * n) +
        (if p ∣ K then 0 else if p ∣ n then (p : ℂ) * (qExpansion 1 g₀).coeff (n / p) else 0) =
        lam p * (qExpansion 1 g₀).coeff n := by
    intro p hp n
    have hr := hrec_h₀ p hp n
    rw [hcg₀ (p * n), hcg₀ n]
    by_cases hpK : p ∣ K
    · simp only [hpK, ↓reduceIte, add_zero] at hr ⊢
      linear_combination α * hr
    · by_cases hpn : p ∣ n
      · simp only [hpK, hpn, ↓reduceIte] at hr ⊢
        rw [hcg₀ (n / p)]
        linear_combination α * hr
      · simp only [hpK, hpn, ↓reduceIte, add_zero] at hr ⊢
        linear_combination α * hr
  have hprime_val : ∀ p : ℕ, p.Prime → (qExpansion 1 g₀).coeff p = lam p := by
    intro p hp
    have hr := hrec' p hp 1
    simp only [mul_one, hp.not_dvd_one, ↓reduceIte, ite_self, add_zero, hc1'] at hr
    exact hr
  refine ⟨g₀, hc1', fun p hp hpK => by rw [hprime_val p hp]; simp [lam, hpK], fun p hp n _ => ?_⟩
  rw [hprime_val p hp]
  exact hrec' p hp n

private lemma eig_of_unified_rec {K : ℕ} (c : ℕ → ℂ) (hc1 : c 1 = 1)
    (hrec : ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      c (p * n) + (if p ∣ K then 0 else if p ∣ n then (p : ℂ) * c (n / p) else 0) =
        c p * c n) :
    (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ k : ℕ,
      c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k)) ∧
    (∀ p : ℕ, p.Prime → p ∣ K → ∀ k : ℕ, c (p ^ (k + 1)) = c p * c (p ^ k)) := by
  have hgood : ∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ k : ℕ,
      c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k) := by
    intro p hp hpK k
    have hpos : 0 < p ^ (k + 1) := pow_pos hp.pos _
    have hr := hrec p hp (p ^ (k + 1)) hpos
    have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
    have hdiv : p ^ (k + 1) / p = p ^ k := by
      rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
    have hmul : p * p ^ (k + 1) = p ^ (k + 2) := (pow_succ' p (k + 1)).symm
    simp only [hpK, hdvd, ↓reduceIte, hdiv, hmul] at hr
    linear_combination hr
  have hbad : ∀ p : ℕ, p.Prime → p ∣ K → ∀ k : ℕ, c (p ^ (k + 1)) = c p * c (p ^ k) := by
    intro p hp hpK k
    have hpos : 0 < p ^ k := pow_pos hp.pos _
    have hr := hrec p hp (p ^ k) hpos
    have hmul : p * p ^ k = p ^ (k + 1) := (pow_succ' p k).symm
    simp only [hpK, ↓reduceIte, add_zero, hmul] at hr
    exact hr
  have hmul_cop : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro n hcop
      rcases m with _ | _ | m'
      · have hn1 : n = 1 := by simpa using hcop
        subst hn1
        simp [hc1]
      · simp [hc1]
      · rcases n with _ | n'
        · have hm1 : m' + 2 = 1 := by simpa using hcop
          omega
        · have hm_ne1 : m' + 2 ≠ 1 := by omega
          obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hm_ne1
          let r : ℕ := (m' + 2) / p
          have hpr : p * r = m' + 2 := Nat.mul_div_cancel' hdvd
          have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
          have hr_lt : r < m' + 2 := Nat.div_lt_self (by omega) hp.one_lt
          have hpn : ¬ p ∣ n' + 1 := fun h =>
            hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd h)
          have hcop_rn : r.Coprime (n' + 1) :=
            Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd) hcop
          have hcop_pdiv : ∀ (hd : p ∣ r), (r / p).Coprime (n' + 1) := fun hd =>
            Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hd) hcop_rn
          have h1 := hrec p hp (r * (n' + 1)) (Nat.mul_pos hr_pos (Nat.succ_pos n'))
          have h2 := hrec p hp r hr_pos
          have hmul_assoc : p * (r * (n' + 1)) = (m' + 2) * (n' + 1) := by
            rw [← mul_assoc, hpr]
          rw [hmul_assoc] at h1
          rw [hpr] at h2
          by_cases hpK : p ∣ K
          · simp only [hpK, ↓reduceIte, add_zero] at h1 h2
            rw [h1, h2, ih r hr_lt (n' + 1) hcop_rn]
            ring
          · by_cases hpr_dvd : p ∣ r
            · have hprn_dvd : p ∣ r * (n' + 1) := dvd_mul_of_dvd_left hpr_dvd _
              have hdiv_mul : r * (n' + 1) / p = (r / p) * (n' + 1) :=
                (Nat.div_mul_right_comm hpr_dvd (n' + 1)).symm
              have hrp_lt : r / p < m' + 2 :=
                lt_of_le_of_lt (Nat.div_le_self r p) hr_lt
              simp only [hpK, hpr_dvd, hprn_dvd, ↓reduceIte, hdiv_mul] at h1 h2
              rw [ih r hr_lt (n' + 1) hcop_rn,
                ih (r / p) hrp_lt (n' + 1) (hcop_pdiv hpr_dvd)] at h1
              linear_combination h1 + c (n' + 1) * (-h2)
            · have hprn_ndvd : ¬ p ∣ r * (n' + 1) := fun hd =>
                (hp.dvd_mul.mp hd).elim hpr_dvd hpn
              simp only [hpK, hpr_dvd, hprn_ndvd, ↓reduceIte, add_zero] at h1 h2
              rw [h1, h2, ih r hr_lt (n' + 1) hcop_rn]
              ring
  exact ⟨hmul_cop, hgood, hbad⟩

private lemma isIntegral_all_of_primes {K : ℕ} (c : ℕ → ℂ) (hc0 : c 0 = 0) (hc1 : c 1 = 1)
    (hrec : ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      c (p * n) + (if p ∣ K then 0 else if p ∣ n then (p : ℂ) * c (n / p) else 0) =
        c p * c n)
    (hprime : ∀ p : ℕ, p.Prime → IsIntegral ℤ (c p)) (n : ℕ) :
    IsIntegral ℤ (c n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m'
    · rw [hc0]; exact isIntegral_zero
    · rw [hc1]; exact isIntegral_one
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (show m' + 2 ≠ 1 by omega)
      let r : ℕ := (m' + 2) / p
      have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
      have hr_lt : r < m' + 2 := Nat.div_lt_self (by omega) hp.one_lt
      have hpr : p * r = m' + 2 := Nat.mul_div_cancel' hdvd
      have hr := eq_sub_of_add_eq (hrec p hp r hr_pos)
      rw [hpr] at hr
      rw [hr]
      refine IsIntegral.sub ((hprime p hp).mul (ih r hr_lt)) ?_
      split_ifs
      · exact isIntegral_zero
      · exact (isIntegral_natCast (R := ℤ) p).mul
          (ih (r / p) (lt_of_le_of_lt (Nat.div_le_self r p) hr_lt))
      · exact isIntegral_zero

private lemma exists_field_lift {K L M : Type*} [Field K] [Field L] [Field M] [IsAlgClosed M]
    (j : K →+* L) (ι : K →+* M)
    (halg : ∀ y : L, ∃ p : Polynomial K, p ≠ 0 ∧ Polynomial.eval₂ j y p = 0) :
    ∃ f : L →+* M, f.comp j = ι := by
  letI : Algebra K L := j.toAlgebra
  letI : Algebra K M := ι.toAlgebra
  haveI : Algebra.IsAlgebraic K L := ⟨fun y => by
    obtain ⟨p, hp0, hpe⟩ := halg y
    exact ⟨p, hp0, hpe⟩⟩
  let f : L →ₐ[K] M := IsAlgClosed.lift
  exact ⟨f.toRingHom, RingHom.ext fun x => f.commutes x⟩

private lemma extend_hom_to_algClosure [Fact (Nat.Prime 3)]
    (R₀ : Subring ℂ) (ψ : R₀ →+* AlgebraicClosure (ZMod 3))
    (hR₀_int : ∀ x : R₀, IsIntegral ℤ (x : ℂ)) :
    ∃ (A₀ : Subring ℂ),
      (∀ z : ℂ, IsIntegral ℤ z → z ∈ A₀) ∧
      ∃ φ₀ : A₀ →+* AlgebraicClosure (ZMod 3),
        ∀ x : R₀, ∃ hx : (x : ℂ) ∈ A₀, φ₀ ⟨(x : ℂ), hx⟩ = ψ x := by
  let F₃ := AlgebraicClosure (ZMod 3)
  let A₀ : Subring ℂ := (integralClosure ℤ ℂ).toSubring
  have hA₀_all : ∀ z : ℂ, IsIntegral ℤ z → z ∈ A₀ := fun _ hz => hz
  have hR₀_le : R₀ ≤ A₀ := fun x hx => hR₀_int ⟨x, hx⟩
  let ι_sub : R₀ →+* A₀ := Subring.inclusion hR₀_le
  let 𝔓 : Ideal R₀ := RingHom.ker ψ
  have h𝔓_prime : 𝔓.IsPrime := RingHom.ker_isPrime ψ
  haveI : 𝔓.IsPrime := h𝔓_prime
  haveI : IsDomain (R₀ ⧸ 𝔓) := Ideal.Quotient.isDomain 𝔓
  let ι : (R₀ ⧸ 𝔓) →+* F₃ := Ideal.Quotient.lift 𝔓 ψ (fun _ h => h)
  have hι_inj : Function.Injective ι := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq]
    change ψ (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hab
  haveI : CharP F₃ 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) F₃).injective 3
  haveI : CharP (R₀ ⧸ 𝔓) 3 := RingHom.charP ι hι_inj 3
  letI : Algebra (ZMod 3) (R₀ ⧸ 𝔓) := (ZMod.castHom (dvd_refl 3) (R₀ ⧸ 𝔓)).toAlgebra
  let ι_alg : (R₀ ⧸ 𝔓) →ₐ[ZMod 3] F₃ :=
    { ι with
      commutes' := fun r => by
        change ι (ZMod.castHom (dvd_refl 3) (R₀ ⧸ 𝔓) r) = algebraMap (ZMod 3) F₃ r
        rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast, map_natCast] }
  have h𝔓_max : 𝔓.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    refine ⟨exists_pair_ne (R₀ ⧸ 𝔓), mul_comm, fun {x} hx => ?_⟩
    have h_alg : IsAlgebraic (ZMod 3) (ι_alg x) := Algebra.IsAlgebraic.isAlgebraic (ι_alg x)
    have h_int_img : IsIntegral (ZMod 3) (ι_alg x) := h_alg.isIntegral
    have h_int : IsIntegral (ZMod 3) x := (isIntegral_algHom_iff ι_alg hι_inj).mp h_int_img
    let P : Polynomial (ZMod 3) := minpoly (ZMod 3) x
    have hP_mon : P.Monic := minpoly.monic h_int
    have hP_aeval : Polynomial.aeval x P = 0 := minpoly.aeval (ZMod 3) x
    have hP0_ne : P.coeff 0 ≠ 0 := by
      intro h0
      have hdecomp : Polynomial.X * P.divX = P := by
        have h := Polynomial.X_mul_divX_add P
        rw [h0, map_zero, add_zero] at h
        exact h
      have hdiv_eval : Polynomial.aeval x P.divX = 0 := by
        have hmul : x * Polynomial.aeval x P.divX = 0 := by
          have h1 := congrArg (Polynomial.aeval x) hdecomp
          rw [map_mul, Polynomial.aeval_X, hP_aeval] at h1
          exact h1
        exact (mul_eq_zero.mp hmul).resolve_left hx
      have hdiv_ne : P.divX ≠ 0 := by
        intro hdz
        rw [hdz, mul_zero] at hdecomp
        exact hP_mon.ne_zero hdecomp.symm
      have hle : P.degree ≤ (P.divX * Polynomial.C (P.divX.leadingCoeff)⁻¹).degree :=
        minpoly.min (ZMod 3) x
          (Polynomial.monic_mul_leadingCoeff_inv hdiv_ne)
          (by simp [hdiv_eval])
      have hdeg_eq : (P.divX * Polynomial.C (P.divX.leadingCoeff)⁻¹).degree = P.divX.degree := by
        rw [Polynomial.degree_mul,
          Polynomial.degree_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hdiv_ne)), add_zero]
      rw [hdeg_eq] at hle
      exact not_lt_of_ge hle (Polynomial.degree_divX_lt hP_mon.ne_zero)
    let y : R₀ ⧸ 𝔓 := -(algebraMap (ZMod 3) (R₀ ⧸ 𝔓) (P.coeff 0)⁻¹) * Polynomial.aeval x P.divX
    refine ⟨y, ?_⟩
    have hsum : x * Polynomial.aeval x P.divX + algebraMap (ZMod 3) (R₀ ⧸ 𝔓) (P.coeff 0) = 0 := by
      have h := congrArg (Polynomial.aeval x) (Polynomial.X_mul_divX_add P)
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hP_aeval] at h
      exact h
    have hmul : x * Polynomial.aeval x P.divX = -(algebraMap (ZMod 3) (R₀ ⧸ 𝔓) (P.coeff 0)) :=
      eq_neg_of_add_eq_zero_left hsum
    have hinv : algebraMap (ZMod 3) (R₀ ⧸ 𝔓) (P.coeff 0)⁻¹ *
        algebraMap (ZMod 3) (R₀ ⧸ 𝔓) (P.coeff 0) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hP0_ne, map_one]
    dsimp only [y]
    rw [neg_mul, mul_neg, mul_left_comm, hmul, mul_neg, neg_neg, hinv]
  haveI : 𝔓.IsMaximal := h𝔓_max
  letI : Algebra R₀ A₀ := ι_sub.toAlgebra
  haveI : Algebra.IsIntegral R₀ A₀ := ⟨fun a => by
    obtain ⟨p, hp_mon, hp_eval⟩ := a.2
    refine ⟨p.map (Int.castRingHom R₀), hp_mon.map _, ?_⟩
    apply Subtype.ext
    change ((Polynomial.eval₂ (algebraMap R₀ A₀) a (p.map (Int.castRingHom R₀)) : A₀) : ℂ) = 0
    have hhom : A₀.subtype.comp ((algebraMap R₀ A₀).comp (Int.castRingHom R₀)) =
        Int.castRingHom ℂ := RingHom.ext_int _ _
    have hev : ((Polynomial.eval₂ (algebraMap R₀ A₀) a (p.map (Int.castRingHom R₀)) : A₀) : ℂ) =
        Polynomial.eval₂ (Int.castRingHom ℂ) (a : ℂ) p := by
      rw [Polynomial.eval₂_map]
      exact (Polynomial.hom_eval₂ p _ A₀.subtype a).trans (by rw [hhom]; rfl)
    rw [hev]
    exact hp_eval⟩
  have hker : RingHom.ker (algebraMap R₀ A₀) ≤ 𝔓 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have hx0 : x = 0 := Subtype.ext (congrArg (fun z : A₀ => (z : ℂ)) hx)
    rw [hx0]
    exact 𝔓.zero_mem
  obtain ⟨𝔔, h𝔔_max, h𝔔_comap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral 𝔓 hker
  haveI : 𝔔.IsMaximal := h𝔔_max
  letI : Field (R₀ ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  letI : Field (A₀ ⧸ 𝔔) := Ideal.Quotient.field 𝔔
  let j : (R₀ ⧸ 𝔓) →+* (A₀ ⧸ 𝔔) := Ideal.quotientMap 𝔔 ι_sub (le_of_eq h𝔔_comap.symm)
  obtain ⟨lift_hom, hlift⟩ := exists_field_lift j ι (fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hp_mon, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := R₀) a
    have hq_mon : (p.map (Ideal.Quotient.mk 𝔓)).Monic := hp_mon.map _
    refine ⟨p.map (Ideal.Quotient.mk 𝔓), hq_mon.ne_zero, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : j.comp (Ideal.Quotient.mk 𝔓) = (Ideal.Quotient.mk 𝔔).comp ι_sub := by
      ext r; rfl
    rw [hcomp, ← Polynomial.hom_eval₂ (p := p) ι_sub (Ideal.Quotient.mk 𝔔)]
    change Ideal.Quotient.mk 𝔔 (Polynomial.eval₂ (algebraMap R₀ A₀) a p) = 0
    rw [hp_eval, map_zero])
  let φ₀ : A₀ →+* F₃ := lift_hom.comp (Ideal.Quotient.mk 𝔔)
  refine ⟨A₀, hA₀_all, φ₀, fun x => ⟨hR₀_le x.2, ?_⟩⟩
  change lift_hom (Ideal.Quotient.mk 𝔔 (ι_sub x)) = ψ x
  have hmk : Ideal.Quotient.mk 𝔔 (ι_sub x) = j (Ideal.Quotient.mk 𝔓 x) := rfl
  rw [hmk]
  exact congrFun (congrArg DFunLike.coe hlift) (Ideal.Quotient.mk 𝔓 x)

private lemma build_good_subring_hom [Fact (Nat.Prime 3)]
    {B : Type*} [CommRing B] (𝕋 : Subring B)
    (χ : B →+* ℂ) (ψ : 𝕋 →+* AlgebraicClosure (ZMod 3))
    (hker : ∀ t : 𝕋, χ t.1 = 0 → ψ t = 0) :
    let R₀ : Subring ℂ := (χ.comp 𝕋.subtype).range
    ∃ ψ_bar : R₀ →+* AlgebraicClosure (ZMod 3),
      ∀ t : 𝕋, ψ_bar ⟨χ t.1, ⟨t, rfl⟩⟩ = ψ t := by
  intro R₀
  let eval_c : 𝕋 →+* ℂ := χ.comp 𝕋.subtype
  have huniq : ∀ t₁ t₂ : 𝕋, eval_c t₁ = eval_c t₂ → ψ t₁ = ψ t₂ := by
    intro t₁ t₂ heq
    have h0 : χ (t₁ - t₂).1 = 0 := by
      change eval_c (t₁ - t₂) = 0
      rw [map_sub, heq, sub_self]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact hker (t₁ - t₂) h0)
  let f : R₀ → AlgebraicClosure (ZMod 3) := fun z => ψ z.2.choose
  have hf_spec : ∀ (z : R₀) (t : 𝕋), eval_c t = z.1 → f z = ψ t :=
    fun z t ht => huniq z.2.choose t (z.2.choose_spec.trans ht.symm)
  refine ⟨{
    toFun := f
    map_one' := by rw [hf_spec 1 1 (map_one _), map_one]
    map_zero' := by rw [hf_spec 0 0 (map_zero _), map_zero]
    map_add' := fun z₁ z₂ => by
      rw [hf_spec (z₁ + z₂) (z₁.2.choose + z₂.2.choose)
        (by rw [map_add, z₁.2.choose_spec, z₂.2.choose_spec]; rfl), map_add]
    map_mul' := fun z₁ z₂ => by
      rw [hf_spec (z₁ * z₂) (z₁.2.choose * z₂.2.choose)
        (by rw [map_mul, z₁.2.choose_spec, z₂.2.choose_spec]; rfl), map_mul] }, fun t => ?_⟩
  exact hf_spec ⟨χ t.1, ⟨t, rfl⟩⟩ t rfl

end Helpers

/-! ## Section 5: Main Proof -/

theorem main_proof :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro K hK_pos F
  dsimp only
  intro _hF_int A hA φ hφ1 hhecke
  haveI : NeZero K := ⟨hK_pos.ne'⟩
  let F₃ := AlgebraicClosure (ZMod 3)
  let V := CuspForm (G K) 2
  haveI : (G K).IsArithmetic := by unfold G; infer_instance
  haveI : (G K).HasDetOne := by unfold G; infer_instance
  haveI : FiniteDimensional ℂ V := cuspFinite (G K) 2
  have hperiod : (1 : ℝ) ∈ (G K).strictPeriods := by simp [G]
  have coeff_zero : ∀ n : ℕ, (qExpansion 1 (0 : V)).coeff n = 0 := fun n => by
    change (qExpansion 1 (0 : ℍ → ℂ)).coeff n = 0
    rw [UpperHalfPlane.qExpansion_zero]
    rfl
  have hF_ne : F ≠ 0 := by
    intro h0
    have h1 : (⟨(qExpansion 1 F).coeff 1, hA 1⟩ : A) = 0 := by
      apply Subtype.ext
      simpa [h0] using coeff_zero 1
    rw [h1, map_zero] at hφ1
    exact zero_ne_one hφ1
  haveI : Nontrivial V := ⟨⟨F, 0, hF_ne⟩⟩
  -- Define good-prime Hecke operators `T_p` for `p ∤ K`
  let T_op : ∀ (p : ℕ), p.Prime → ¬ p ∣ K → Module.End ℂ V := fun p hp hpK =>
    letI : NeZero p := ⟨hp.ne_zero⟩
    HeckeOp.heckeLin (N := K) hp hpK
  let S_op : Set (Module.End ℂ V) :=
    { T | ∃ (p : ℕ) (hp : p.Prime) (hpK : ¬ p ∣ K), T = T_op p hp hpK }
  have hS_comm : ∀ x ∈ S_op, ∀ y ∈ S_op, x * y = y * x := by
    rintro _ ⟨p, hp, hpK, rfl⟩ _ ⟨q, hq, hqK, rfl⟩
    exact HeckeOp.heckeLin_comm hp hpK hq hqK
  let B_sub : Subalgebra ℂ (Module.End ℂ V) := Algebra.adjoin ℂ S_op
  have hB_comm : ∀ x y : B_sub, x * y = y * x := by
    have h1 : ∀ x ∈ B_sub, ∀ y ∈ S_op, x * y = y * x := by
      intro x hx y hy
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact hS_comm x hx y hy
      | algebraMap c => simp [Algebra.commutes]
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
      | mul x₁ x₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
    intro x y
    rcases y with ⟨y, hy⟩
    apply Subtype.ext
    change x.1 * y = y * x.1
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact h1 x.1 x.2 y hy
    | algebraMap c => simp [Algebra.commutes]
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
    | mul y₁ y₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
  letI instCommRingB : CommRing B_sub :=
    { (inferInstance : Ring B_sub) with mul_comm := hB_comm }
  haveI : FiniteDimensional ℂ B_sub := show Module.Finite ℂ B_sub.toSubmodule from inferInstance
  haveI : Nontrivial B_sub := ⟨⟨1, 0, fun h10 => by
    have h10' : (1 : Module.End ℂ V) = 0 := congrArg Subtype.val h10
    exact hF_ne (by simpa using congrArg (fun T : Module.End ℂ V => T F) h10')⟩⟩
  let S_B : Set B_sub :=
    { T | ∃ (p : ℕ) (hp : p.Prime) (hpK : ¬ p ∣ K), T.1 = T_op p hp hpK }
  let 𝕋 : Subring B_sub := Subring.closure S_B
  -- `inA` and `inI` predicates on `V`
  let inA : V → Prop := fun f => ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ A
  let inI : V → Prop := fun f => ∀ n : ℕ,
    ∃ hm : (qExpansion 1 f).coeff n ∈ A, φ ⟨(qExpansion 1 f).coeff n, hm⟩ = 0
  have coeff_add : ∀ (f g : V) (n : ℕ),
      (qExpansion 1 (⇑(f + g) : ℍ → ℂ)).coeff n =
        (qExpansion 1 f).coeff n + (qExpansion 1 g).coeff n := fun f g n => by
    rw [CuspForm.coe_add, ModularForm.qExpansion_add one_pos hperiod f g, map_add]
  have coeff_smul : ∀ (c : ℂ) (f : V) (n : ℕ),
      (qExpansion 1 (⇑(c • f) : ℍ → ℂ)).coeff n = c * (qExpansion 1 f).coeff n := fun c f n => by
    rw [CuspForm.coe_smul, ModularForm.qExpansion_smul one_pos hperiod c f]; simp
  have coeff_neg : ∀ (f : V) (n : ℕ),
      (qExpansion 1 (⇑(-f) : ℍ → ℂ)).coeff n = -(qExpansion 1 f).coeff n := fun f n => by
    rw [CuspForm.coe_neg, ModularForm.qExpansion_neg one_pos hperiod f, map_neg]
  have coeff_sub : ∀ (f g : V) (n : ℕ),
      (qExpansion 1 (⇑(f - g) : ℍ → ℂ)).coeff n =
        (qExpansion 1 f).coeff n - (qExpansion 1 g).coeff n := fun f g n => by
    rw [CuspForm.coe_sub, ModularForm.qExpansion_sub one_pos hperiod f g, map_sub]
  have inA_zero : inA 0 := fun n => by rw [coeff_zero n]; exact A.zero_mem
  have inI_zero : inI 0 := fun n => ⟨inA_zero n, by
    have : (⟨(qExpansion 1 (0 : V)).coeff n, inA_zero n⟩ : A) = 0 := Subtype.ext (coeff_zero n)
    rw [this, map_zero]⟩
  have inA_add : ∀ {f g : V}, inA f → inA g → inA (f + g) := fun hf hg n => by
    rw [coeff_add]; exact A.add_mem (hf n) (hg n)
  have inA_neg : ∀ {f : V}, inA f → inA (-f) := fun hf n => by
    rw [coeff_neg]; exact A.neg_mem (hf n)
  have inI_add : ∀ {f g : V}, inI f → inI g → inI (f + g) := fun {f g} hf hg n => by
    obtain ⟨hfA, hfI⟩ := hf n
    obtain ⟨hgA, hgI⟩ := hg n
    have hM : (qExpansion 1 (⇑(f + g) : ℍ → ℂ)).coeff n ∈ A := by
      rw [coeff_add]; exact A.add_mem hfA hgA
    refine ⟨hM, ?_⟩
    have heq : (⟨(qExpansion 1 (⇑(f + g) : ℍ → ℂ)).coeff n, hM⟩ : A) =
        ⟨(qExpansion 1 f).coeff n, hfA⟩ + ⟨(qExpansion 1 g).coeff n, hgA⟩ :=
      Subtype.ext (coeff_add f g n)
    rw [heq, map_add, hfI, hgI, add_zero]
  have inI_neg : ∀ {f : V}, inI f → inI (-f) := fun {f} hf n => by
    obtain ⟨hfA, hfI⟩ := hf n
    have hM : (qExpansion 1 (⇑(-f) : ℍ → ℂ)).coeff n ∈ A := by
      rw [coeff_neg]; exact A.neg_mem hfA
    refine ⟨hM, ?_⟩
    have heq : (⟨(qExpansion 1 (⇑(-f) : ℍ → ℂ)).coeff n, hM⟩ : A) =
        -⟨(qExpansion 1 f).coeff n, hfA⟩ := Subtype.ext (coeff_neg f n)
    rw [heq, map_neg, hfI, neg_zero]
  have inI_smul : ∀ (r : A) {f : V}, inI f → inI ((r : ℂ) • f) := fun r {f} hf n => by
    obtain ⟨hfA, hfI⟩ := hf n
    have hM : (qExpansion 1 (⇑((r : ℂ) • f) : ℍ → ℂ)).coeff n ∈ A := by
      rw [coeff_smul]; exact A.mul_mem r.2 hfA
    refine ⟨hM, ?_⟩
    have heq : (⟨(qExpansion 1 (⇑((r : ℂ) • f) : ℍ → ℂ)).coeff n, hM⟩ : A) =
        r * ⟨(qExpansion 1 f).coeff n, hfA⟩ := Subtype.ext (coeff_smul r f n)
    rw [heq, map_mul, hfI, mul_zero]
  let Good : Subring B_sub := {
    carrier := { T : B_sub | (∀ f : V, inA f → inA (T.1 f)) ∧
      (∀ f : V, inI f → inI (T.1 f)) ∧ ∃ r : A, inI (T.1 F - (r : ℂ) • F) }
    zero_mem' := ⟨fun _ _ => inA_zero, fun _ _ => inI_zero, ⟨0, by simpa using inI_zero⟩⟩
    one_mem' := ⟨fun _ hf => hf, fun _ hf => hf, ⟨1, by simpa using inI_zero⟩⟩
    add_mem' := by
      rintro T₁ T₂ ⟨hA₁, hI₁, r₁, hr₁⟩ ⟨hA₂, hI₂, r₂, hr₂⟩
      refine ⟨fun f hf => inA_add (hA₁ f hf) (hA₂ f hf),
        fun f hf => inI_add (hI₁ f hf) (hI₂ f hf), ⟨r₁ + r₂, ?_⟩⟩
      have heq : (T₁ + T₂).1 F - (((r₁ + r₂ : A) : ℂ) • F) =
          (T₁.1 F - (r₁ : ℂ) • F) + (T₂.1 F - (r₂ : ℂ) • F) := by
        change T₁.1 F + T₂.1 F - ((r₁ : ℂ) + (r₂ : ℂ)) • F = _
        rw [add_smul]; abel
      rw [heq]; exact inI_add hr₁ hr₂
    neg_mem' := by
      rintro T ⟨hA', hI', r, hr⟩
      refine ⟨fun f hf => inA_neg (hA' f hf), fun f hf => inI_neg (hI' f hf), ⟨-r, ?_⟩⟩
      have heq : (-T).1 F - (((-r : A) : ℂ) • F) = -(T.1 F - (r : ℂ) • F) := by
        change -T.1 F - (-(r : ℂ)) • F = _
        rw [_root_.neg_smul]; abel
      rw [heq]; exact inI_neg hr
    mul_mem' := by
      rintro T₁ T₂ ⟨hA₁, hI₁, r₁, hr₁⟩ ⟨hA₂, hI₂, r₂, hr₂⟩
      refine ⟨fun f hf => hA₁ _ (hA₂ f hf), fun f hf => hI₁ _ (hI₂ f hf), ⟨r₁ * r₂, ?_⟩⟩
      have heq : (T₁ * T₂).1 F - (((r₁ * r₂ : A) : ℂ) • F) =
          T₁.1 (T₂.1 F - (r₂ : ℂ) • F) + (r₂ : ℂ) • (T₁.1 F - (r₁ : ℂ) • F) := by
        change T₁.1 (T₂.1 F) - ((r₁ : ℂ) * (r₂ : ℂ)) • F = _
        rw [map_sub, map_smul, smul_sub, mul_comm (r₁ : ℂ) (r₂ : ℂ), mul_smul]; abel
      rw [heq]; exact inI_add (hI₁ _ hr₂) (inI_smul r₂ hr₁) }
  have hTp_inI : ∀ (p : ℕ) (hp : p.Prime) (hpK : ¬ p ∣ K),
      inI (T_op p hp hpK F - ((⟨(qExpansion 1 F).coeff p, hA p⟩ : A) : ℂ) • F) := by
    intro p hp hpK n
    letI : NeZero p := ⟨hp.ne_zero⟩
    have hcoeff : (qExpansion 1 (T_op p hp hpK F)).coeff n =
        (qExpansion 1 F).coeff (p * n) +
          if p ∣ n then (p : ℂ) * (qExpansion 1 F).coeff (n / p) else 0 :=
      HeckeOp.hecke_coeff F hp hpK n
    have hval : (qExpansion 1 (⇑(T_op p hp hpK F - ((⟨(qExpansion 1 F).coeff p, hA p⟩ : A) : ℂ) • F) : ℍ → ℂ)).coeff n =
        (qExpansion 1 F).coeff (p * n) +
          (if p ∣ n then (p : ℂ) * (qExpansion 1 F).coeff (n / p) else 0) -
          (qExpansion 1 F).coeff p * (qExpansion 1 F).coeff n := by
      rw [coeff_sub, hcoeff, coeff_smul]
    have hM : (qExpansion 1 (⇑(T_op p hp hpK F - ((⟨(qExpansion 1 F).coeff p, hA p⟩ : A) : ℂ) • F) : ℍ → ℂ)).coeff n ∈ A := by
      rw [hval]
      refine A.sub_mem (A.add_mem (hA (p * n)) ?_) (A.mul_mem (hA p) (hA n))
      split_ifs
      · exact A.mul_mem (natCast_mem A p) (hA (n / p))
      · exact A.zero_mem
    refine ⟨hM, ?_⟩
    have hrel := hhecke p hp hpK n
    by_cases hpn : p ∣ n
    · have heq : (⟨(qExpansion 1 (⇑(T_op p hp hpK F - ((⟨(qExpansion 1 F).coeff p, hA p⟩ : A) : ℂ) • F) : ℍ → ℂ)).coeff n, hM⟩ : A) =
          ⟨(qExpansion 1 F).coeff (p * n), hA (p * n)⟩ +
            (p : A) * ⟨(qExpansion 1 F).coeff (n / p), hA (n / p)⟩ -
            ⟨(qExpansion 1 F).coeff p, hA p⟩ * ⟨(qExpansion 1 F).coeff n, hA n⟩ := by
        apply Subtype.ext; change (qExpansion 1 (⇑(T_op p hp hpK F - ((⟨(qExpansion 1 F).coeff p, hA p⟩ : A) : ℂ) • F) : ℍ → ℂ)).coeff n = _
        rw [hval]; push_cast; simp [hpn]
      rw [heq, map_sub, map_add, map_mul, map_natCast, map_mul]
      simp only [hpn, ↓reduceIte] at hrel
      exact sub_eq_zero.mpr hrel
    · have heq : (⟨(qExpansion 1 (⇑(T_op p hp hpK F - ((⟨(qExpansion 1 F).coeff p, hA p⟩ : A) : ℂ) • F) : ℍ → ℂ)).coeff n, hM⟩ : A) =
          ⟨(qExpansion 1 F).coeff (p * n), hA (p * n)⟩ -
            ⟨(qExpansion 1 F).coeff p, hA p⟩ * ⟨(qExpansion 1 F).coeff n, hA n⟩ := by
        apply Subtype.ext; change (qExpansion 1 (⇑(T_op p hp hpK F - ((⟨(qExpansion 1 F).coeff p, hA p⟩ : A) : ℂ) • F) : ℍ → ℂ)).coeff n = _
        rw [hval]; push_cast; simp [hpn]
      rw [heq, map_sub, map_mul]
      simp only [hpn, ↓reduceIte, add_zero] at hrel
      exact sub_eq_zero.mpr hrel
  have h𝕋_le_Good : 𝕋 ≤ Good := by
    rw [Subring.closure_le]
    rintro T ⟨p, hp, hpK, hT⟩
    letI : NeZero p := ⟨hp.ne_zero⟩
    have hcoeff : ∀ (f : V) (n : ℕ),
        (qExpansion 1 (T.1 f)).coeff n = (qExpansion 1 f).coeff (p * n) +
          if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n / p) else 0 := fun f n => by
      rw [hT]; exact HeckeOp.hecke_coeff f hp hpK n
    refine ⟨?_, ?_, ⟨⟨(qExpansion 1 F).coeff p, hA p⟩, hT.symm ▸ hTp_inI p hp hpK⟩⟩
    · intro f hf n
      rw [hcoeff]
      refine A.add_mem (hf (p * n)) ?_
      split_ifs
      · exact A.mul_mem (natCast_mem A p) (hf (n / p))
      · exact A.zero_mem
    · intro f hf n
      obtain ⟨hA1, hI1⟩ := hf (p * n)
      obtain ⟨hA2, hI2⟩ := hf (n / p)
      have hM : (qExpansion 1 (T.1 f)).coeff n ∈ A := by
        rw [hcoeff]
        refine A.add_mem hA1 ?_
        split_ifs
        · exact A.mul_mem (natCast_mem A p) hA2
        · exact A.zero_mem
      refine ⟨hM, ?_⟩
      by_cases hpn : p ∣ n
      · have heq : (⟨(qExpansion 1 (T.1 f)).coeff n, hM⟩ : A) =
            ⟨(qExpansion 1 f).coeff (p * n), hA1⟩ + (p : A) * ⟨(qExpansion 1 f).coeff (n / p), hA2⟩ := by
          apply Subtype.ext; push_cast; simp [hcoeff, hpn]
        rw [heq, map_add, map_mul, hI1, hI2, mul_zero, add_zero]
      · have heq : (⟨(qExpansion 1 (T.1 f)).coeff n, hM⟩ : A) =
            ⟨(qExpansion 1 f).coeff (p * n), hA1⟩ := by
          apply Subtype.ext; simp [hcoeff, hpn]
        rw [heq, hI1]
  have hscalar_uniq : ∀ (T : B_sub) (r₁ r₂ : A),
      inI (T.1 F - (r₁ : ℂ) • F) → inI (T.1 F - (r₂ : ℂ) • F) → φ r₁ = φ r₂ := by
    intro T r₁ r₂ hr₁ hr₂
    have hdiff : inI (((r₂ - r₁ : A) : ℂ) • F) := by
      have heq : (((r₂ - r₁ : A) : ℂ) • F) = (T.1 F - (r₁ : ℂ) • F) + -(T.1 F - (r₂ : ℂ) • F) := by
        push_cast; rw [sub_smul]; abel
      rw [heq]; exact inI_add hr₁ (inI_neg hr₂)
    obtain ⟨hdA, hdI⟩ := hdiff 1
    have hmul : (r₂ - r₁) * ⟨(qExpansion 1 F).coeff 1, hA 1⟩ =
        ⟨(qExpansion 1 (((r₂ - r₁ : A) : ℂ) • F)).coeff 1, hdA⟩ :=
      Subtype.ext (coeff_smul ((r₂ - r₁ : A) : ℂ) F 1).symm
    have h0 : φ ((r₂ - r₁) * ⟨(qExpansion 1 F).coeff 1, hA 1⟩) = 0 := by rw [hmul]; exact hdI
    rw [map_mul, hφ1, mul_one, map_sub] at h0
    exact (sub_eq_zero.mp h0).symm
  have hex_r : ∀ T : 𝕋, ∃ r : A, inI (T.1.1 F - (r : ℂ) • F) := fun T => (h𝕋_le_Good T.2).2.2
  let ψ_fun : 𝕋 → F₃ := fun T => φ (hex_r T).choose
  have hψ_spec : ∀ (T : 𝕋) (r : A), inI (T.1.1 F - (r : ℂ) • F) → ψ_fun T = φ r :=
    fun T r hr => hscalar_uniq T.1 _ r (hex_r T).choose_spec hr
  let ψ : 𝕋 →+* F₃ := {
    toFun := ψ_fun
    map_one' := by rw [hψ_spec 1 1 (by simpa using inI_zero), map_one]
    map_zero' := by rw [hψ_spec 0 0 (by simpa using inI_zero), map_zero]
    map_add' := fun T₁ T₂ => by
      have hr₁ := (hex_r T₁).choose_spec
      have hr₂ := (hex_r T₂).choose_spec
      have hadd : inI ((T₁ + T₂).1.1 F - (((hex_r T₁).choose + (hex_r T₂).choose : A) : ℂ) • F) := by
        have heq : (T₁ + T₂).1.1 F - (((hex_r T₁).choose + (hex_r T₂).choose : A) : ℂ) • F =
            (T₁.1.1 F - ((hex_r T₁).choose : ℂ) • F) + (T₂.1.1 F - ((hex_r T₂).choose : ℂ) • F) := by
          change T₁.1.1 F + T₂.1.1 F - (((hex_r T₁).choose : ℂ) + ((hex_r T₂).choose : ℂ)) • F = _
          rw [add_smul]; abel
        rw [heq]; exact inI_add hr₁ hr₂
      rw [hψ_spec (T₁ + T₂) _ hadd, map_add]
    map_mul' := fun T₁ T₂ => by
      have hr₁ := (hex_r T₁).choose_spec
      have hr₂ := (hex_r T₂).choose_spec
      have hI₁ := (h𝕋_le_Good T₁.2).2.1
      have hmul : inI ((T₁ * T₂).1.1 F - (((hex_r T₁).choose * (hex_r T₂).choose : A) : ℂ) • F) := by
        have heq : (T₁ * T₂).1.1 F - (((hex_r T₁).choose * (hex_r T₂).choose : A) : ℂ) • F =
            T₁.1.1 (T₂.1.1 F - ((hex_r T₂).choose : ℂ) • F) +
              ((hex_r T₂).choose : ℂ) • (T₁.1.1 F - ((hex_r T₁).choose : ℂ) • F) := by
          change T₁.1.1 (T₂.1.1 F) - (((hex_r T₁).choose : ℂ) * ((hex_r T₂).choose : ℂ)) • F = _
          rw [map_sub, map_smul, smul_sub, mul_comm ((hex_r T₁).choose : ℂ), mul_smul]; abel
        rw [heq]; exact inI_add (hI₁ _ hr₂) (inI_smul _ hr₁)
      rw [hψ_spec (T₁ * T₂) _ hmul, map_mul] }
  let 𝔭₀ : Ideal 𝕋 := RingHom.ker ψ
  have h𝔭₀_prime : 𝔭₀.IsPrime := RingHom.ker_isPrime ψ
  -- Step 1: Lift `𝔭₀` to a nonzero good-prime simultaneous eigenform `g ∈ V`
  obtain ⟨g, χ, hg_ne, hg_eig, hχ_ker⟩ :=
    lift_prime_to_eigenvector (B := B_sub) B_sub.val Subtype.val_injective 𝕋 𝔭₀ h𝔭₀_prime
  let μ : ℕ → ℂ := fun p =>
    if hp : p.Prime ∧ ¬ p ∣ K then
      χ ⟨T_op p hp.1 hp.2, Algebra.subset_adjoin ⟨p, hp.1, hp.2, rfl⟩⟩
    else 0
  have hg_good : ∀ (p : ℕ) (hp : p.Prime) (hpK : ¬ p ∣ K),
      letI : NeZero p := ⟨hp.ne_zero⟩
      HeckeOp.heckeLin (N := K) hp hpK g = μ p • g := by
    intro p hp hpK
    letI : NeZero p := ⟨hp.ne_zero⟩
    let TpB : B_sub := ⟨T_op p hp hpK, Algebra.subset_adjoin ⟨p, hp, hpK, rfl⟩⟩
    have hμp : μ p = χ TpB := by simp [μ, hp, hpK, TpB]
    rw [hμp]
    exact hg_eig TpB
  -- Step 2: Diagonalize `U_p` (`p ∣ K`) inside the good-prime eigenspace and normalize
  obtain ⟨g₀, hg₀_c1, hg₀_good, hg₀_rec⟩ := exists_full_eigenform_of_good μ g hg_ne hg_good
  -- Step 3: Prove `eig K g₀` and `∀ n, IsIntegral ℤ (coeff g₀ n)` via `PeriodLattice.finiteSpan`
  have hg₀_eig := eig_of_unified_rec (fun n => (qExpansion 1 g₀).coeff n) hg₀_c1 hg₀_rec
  have hg₀_span : (Submodule.span ℤ ((fun n => (qExpansion 1 g₀).coeff n) '' Set.Ioi 0)).FG :=
    IntegralTransport.AllLevels.PeriodLattice.finiteSpan K hK_pos g₀ ⟨hg₀_c1, hg₀_rec⟩
  have hg₀_prime_int : ∀ p : ℕ, p.Prime → IsIntegral ℤ ((qExpansion 1 g₀).coeff p) :=
    IntegralTransport.AllLevels.integral_of_span (M := K) _ hg₀_c1 hg₀_rec hg₀_span
  have hg₀_c0 : (qExpansion 1 g₀).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero g₀ one_pos hperiod
  have hg₀_int : ∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 g₀).coeff n) :=
    isIntegral_all_of_primes _ hg₀_c0 hg₀_c1 hg₀_rec hg₀_prime_int
  -- Step 4: Build `ψ_bar` on `R₀ = (χ|_𝕋).range` and extend to `A₀ = integralClosure ℤ ℂ`
  let R₀ : Subring ℂ := (χ.toRingHom.comp 𝕋.subtype).range
  obtain ⟨ψ_bar, hψ_bar⟩ := build_good_subring_hom 𝕋 χ.toRingHom ψ hχ_ker
  have hR₀_int : ∀ x : R₀, IsIntegral ℤ (x : ℂ) := by
    let IntSub : Subring B_sub := {
      carrier := { T : B_sub | IsIntegral ℤ (χ T) }
      zero_mem' := show IsIntegral ℤ (χ 0) by rw [map_zero]; exact isIntegral_zero
      one_mem' := show IsIntegral ℤ (χ 1) by rw [map_one]; exact isIntegral_one
      add_mem' := fun h₁ h₂ => show IsIntegral ℤ (χ (_ + _)) by rw [map_add]; exact h₁.add h₂
      neg_mem' := fun h₁ => show IsIntegral ℤ (χ (-_)) by rw [map_neg]; exact h₁.neg
      mul_mem' := fun h₁ h₂ => show IsIntegral ℤ (χ (_ * _)) by rw [map_mul]; exact h₁.mul h₂ }
    have h𝕋_int : 𝕋 ≤ IntSub := by
      rw [Subring.closure_le]
      rintro T ⟨p, hp, hpK, hT⟩
      change IsIntegral ℤ (χ T)
      have hTeq : T = ⟨T_op p hp hpK, Algebra.subset_adjoin ⟨p, hp, hpK, rfl⟩⟩ := Subtype.ext hT
      have hχeq : χ T = (qExpansion 1 g₀).coeff p := by
        rw [hg₀_good p hp hpK, hTeq]
        simp [μ, hp, hpK]
      rw [hχeq]
      exact hg₀_prime_int p hp
    rintro ⟨z, t, rfl⟩
    exact h𝕋_int t.2
  obtain ⟨A₀, hA₀_all, φ₀, hφ₀_ext⟩ := extend_hom_to_algClosure R₀ ψ_bar hR₀_int
  refine ⟨K, hK_pos, dvd_refl K, g₀, ⟨hg₀_c1, hg₀_eig.1, hg₀_eig.2.1, hg₀_eig.2.2⟩, hg₀_int,
    A₀, fun n => hA₀_all _ (hg₀_int n), φ₀, fun p hp hpK => ?_⟩
  let TpB : B_sub := ⟨T_op p hp hpK, Algebra.subset_adjoin ⟨p, hp, hpK, rfl⟩⟩
  let Tp𝕋 : 𝕋 := ⟨TpB, Subring.subset_closure ⟨p, hp, hpK, rfl⟩⟩
  have hgp_eq : (qExpansion 1 g₀).coeff p = χ Tp𝕋.1 := by
    rw [hg₀_good p hp hpK]; simp [μ, hp, hpK, TpB, Tp𝕋]
  obtain ⟨hmem_ext, hφ₀_eq⟩ := hφ₀_ext ⟨χ Tp𝕋.1, ⟨Tp𝕋, rfl⟩⟩
  have hsub_eq : (⟨(qExpansion 1 g₀).coeff p, hA₀_all _ (hg₀_int p)⟩ : A₀) =
      ⟨χ Tp𝕋.1, hmem_ext⟩ := Subtype.ext hgp_eq
  rw [hsub_eq, hφ₀_eq]
  exact (hψ_bar Tp𝕋).trans (hψ_spec Tp𝕋 ⟨(qExpansion 1 F).coeff p, hA p⟩ (hTp_inI p hp hpK))

end

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H3

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H3 :=
  OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H3.main_proof
