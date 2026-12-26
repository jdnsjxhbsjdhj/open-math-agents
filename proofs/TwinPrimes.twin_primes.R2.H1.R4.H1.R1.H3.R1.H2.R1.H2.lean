import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
The uniform Taylor-kernel estimate is transferred to a completed rectangle.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
section
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
structure TranslatedTaylor (e : ℝ) : Prop where
  bound :
    let Qs:=Finset (ℕ×ℕ)
     let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
     ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
     (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
     let boxes(P N L μ:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ):=
     1≤P∧P≤L∧1≤N∧N≤L∧P≤(A:ℝ)∧(I:ℝ)≤2*P∧
     (∀ i∈range I,(A:ℝ)+i≤2*P)∧
     (∀ j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc N (2*N))∧
     (∀ q:Q,let (u,s):=q.val
     1<u∧u.Coprime s∧↑(u*s)∈Set.Icc L (2*L)∧((u*s).divisors.card:ℝ)≤μ)
     let z(P L Y:ℝ):ℝ:=max 1 (Y^2*P/L^2)
     let p(e P N L μ Y r A:ℝ):ℝ:=
     (1+log Y)^2*(sqrt (r*P)+sqrt (μ*(L*P)*(L*P)^e*(1+sqrt (N*z P L Y/L))*(1+sqrt (N/L))))*sqrt A
     let m(Q:Qs)(J:ℕ)(d:Q→ℕ→ℂ):ℝ:=∑ q∈Q.attach,∑ j∈range J,‖d q j‖^2
     let g(u s K:ℕ)(j n:ℤ)(F:ℝ→ℝ→ℝ):=
     ∑ c∈(Icc 1 K).filter (fun c=>s∣c∧u.Coprime c),
     let w:ℝ:=c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
     w⁻¹ • (k c (j*u.gcdA c) n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
     let r:=z^2+(w*x/N)^2
     (N/(x^2*sqrt (N*M))) • ((F x (M*x/N/r):ℂ)*
     Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
     let h(x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
     let H(P N Y:ℝ):ℕ:=let l:=(1/4096)/(2*(P+N)*Y);⌊sqrt ((64/Y)/l)/l⌋₊
     ∃ V≥(0:ℝ),∀ (P N L μ Y:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ),
     boxes P N L μ Q A B I J→1≤Y→∀ K≥H P N Y,∀ (d:Q→ℕ→ℂ)(t s:ℝ),
     t∈Set.Icc 0 64→s∈Set.Icc 0 64→
     (∑ q∈Q.attach,‖∑ i∈range I,∑ j∈range J,d q j*
     g q.1.1 q.1.2 K (A+i) (B+j) (fun x y=>h (Y*x) t*h (Y*y) s/Y)‖)≤
     V*p e P N L μ Y Q.card (m Q J d)
end

namespace H1.ShortC2
end H1.ShortC2
namespace H1AWu
end H1AWu
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1Head.Spectrum
end H1Head.Spectrum
namespace H1LowTail
end H1LowTail
namespace H1Spectrum
end H1Spectrum
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer
end H1Transfer
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u
theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanDescent -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_eq_sum_units (q : ℕ) [NeZero q] (a : ZMod q) (d : ℤ) :
    completeKloosterman q a d =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) +
        (d : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  classical
  rw [completeKloosterman_eq]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hn : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hn]
  · intro u
    simp [u.isUnit, ZMod.inv_coe_unit]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1S1MixedDifferenceBudget -/
section
open Finset MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
theorem norm_rectangular_difference_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f f₁ f₁₂ : ℝ → ℝ → E) {a b c d M : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h₁ : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, HasDerivAt (fun t => f t y) (f₁ x y) x)
    (h₁c : ∀ y ∈ Icc c d, ContinuousOn (fun x => f₁ x y) (Icc a b))
    (h₁₂ : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (f₁ x) (f₁₂ x y) y)
    (h₁₂c : ∀ x ∈ Icc a b, ContinuousOn (f₁₂ x) (Icc c d))
    (hM : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ‖f₁₂ x y‖ ≤ M) :
    ‖(f b d-f a d)-(f b c-f a c)‖ ≤ (b-a)*(d-c)*M := by
  have hA (y : ℝ) (hy : y ∈ Icc c d) : IntervalIntegrable (fun x => f₁ x y) volume a b := by
    exact ((uIcc_of_le hab).symm ▸ h₁c y hy).intervalIntegrable
  have hB (x : ℝ) (hx : x ∈ Icc a b) : IntervalIntegrable (f₁₂ x) volume c d := by
    exact ((uIcc_of_le hcd).symm ▸ h₁₂c x hx).intervalIntegrable
  have h₀ (y : ℝ) (hy : y ∈ Icc c d) : (∫ x in a..b,f₁ x y) = f b y-f a y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => h₁ y hy x (uIcc_of_le hab ▸ hx)) (hA y hy)
  have hx₀ (x : ℝ) (hx : x ∈ Icc a b) : (∫ y in c..d,f₁₂ x y) = f₁ x d-f₁ x c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => h₁₂ x hx y (uIcc_of_le hcd ▸ hy)) (hB x hx)
  rw [← h₀ d ⟨hcd,le_rfl⟩,← h₀ c ⟨le_rfl,hcd⟩,
    ← intervalIntegral.integral_sub (hA d ⟨hcd,le_rfl⟩) (hA c ⟨le_rfl,hcd⟩)]
  have he : (∫ x in a..b,f₁ x d-f₁ x c) = ∫ x in a..b,∫ y in c..d,f₁₂ x y := by
    apply intervalIntegral.integral_congr
    exact fun x hx => (hx₀ x (uIcc_of_le hab ▸ hx)).symm
  rw [he]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M*(d-c))
    (f := fun x => ∫ y in c..d,f₁₂ x y) (fun x hx => by
      have hx' := Ioc_subset_Icc_self (uIoc_of_le hab ▸ hx)
      have hinner := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := M)
        (f := f₁₂ x) (fun y hy => hM x hx' y (Ioc_subset_Icc_self (uIoc_of_le hcd ▸ hy)))
      simpa only [abs_of_nonneg (sub_nonneg.2 hcd)] using hinner)
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at h
  exact h.trans_eq (by ring)
end
end H1.ShortC2
end
/- H1S1SchwartzReciprocal -/
section
open Filter Real
open scoped SchwartzMap ContDiff Topology
namespace H1.ShortC2
noncomputable section
def schwartzReciprocal (f : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ := if x = 0 then 0 else f x⁻¹
theorem norm_schwartzReciprocal_le (f : 𝓢(ℝ, ℂ)) (k : ℕ) (x : ℝ) :
    ‖schwartzReciprocal f x‖ ≤ SchwartzMap.seminorm ℂ k 0 f*|x|^k := by
  by_cases hx : x = 0
  · rw [schwartzReciprocal,if_pos hx,norm_zero]
    positivity
  · rw [schwartzReciprocal,if_neg hx]
    have h := SchwartzMap.norm_pow_mul_le_seminorm ℂ f k x⁻¹
    rw [Real.norm_eq_abs,abs_inv,inv_pow] at h
    apply (div_le_iff₀ (pow_pos (abs_pos.2 hx) k)).1
    simpa only [div_eq_mul_inv,mul_comm] using h
private def schwartzReciprocalDerivative (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => (-(y^2):ℝ)) (SchwartzMap.derivCLM ℝ ℂ f)
private theorem schwartzReciprocalDerivative_apply (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    schwartzReciprocalDerivative f y = -(y^2) • deriv f y := by
  unfold schwartzReciprocalDerivative
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),SchwartzMap.derivCLM_apply]
private theorem hasDerivAt_schwartzReciprocal_zero (f : 𝓢(ℝ, ℂ)) :
    HasDerivAt (schwartzReciprocal f) 0 0 := by
  apply hasDerivAt_iff_isLittleO_nhds_zero.2
  have hzero : schwartzReciprocal f 0 = 0 := if_pos rfl
  simp only [zero_add,hzero,sub_zero,smul_zero]
  apply Asymptotics.isLittleO_iff.2
  intro ε hε
  let A := SchwartzMap.seminorm ℂ 2 0 f
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hr : 0 < ε/(A+1) := div_pos hε (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with x hx
  have hx' : |x| * (A+1) ≤ ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hx
    exact (lt_div_iff₀ (by positivity : 0 < A+1)).1 hx |>.le
  have h : A * |x| ≤ ε := by nlinarith only [hx',abs_nonneg x]
  rw [Real.norm_eq_abs]
  exact (norm_schwartzReciprocal_le f 2 x).trans (by
    change A * |x|^2 ≤ ε * |x|
    exact (le_of_eq (by ring : A * |x|^2 = (A * |x|) * |x|)).trans (mul_le_mul_of_nonneg_right h (abs_nonneg x)))
private theorem hasDerivAt_schwartzReciprocal (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (schwartzReciprocal f) (schwartzReciprocal (schwartzReciprocalDerivative f) x) x := by
  by_cases hx : x = 0
  · subst x
    rw [show schwartzReciprocal (schwartzReciprocalDerivative f) 0 = 0 from if_pos rfl]
    exact hasDerivAt_schwartzReciprocal_zero f
  have h := (f.hasDerivAt x⁻¹).scomp x (hasDerivAt_inv hx)
  have hd : schwartzReciprocal (schwartzReciprocalDerivative f) x = (-(x^2)⁻¹) • deriv f x⁻¹ := by
    rw [schwartzReciprocal,if_neg hx,schwartzReciprocalDerivative_apply,inv_pow]
  rw [hd]
  apply h.congr_of_eventuallyEq
  have hOpen : IsOpen {y : ℝ | y ≠ 0} :=
    (isClosed_eq continuous_id continuous_const).isOpen_compl
  filter_upwards [hOpen.mem_nhds hx] with y hy
  exact if_neg hy
theorem schwartzReciprocal_smooth (f : 𝓢(ℝ, ℂ)) : ContDiff ℝ ∞ (schwartzReciprocal f) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing f with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 (fun x => (hasDerivAt_schwartzReciprocal f x).continuousAt))
  | succ k ih =>
    have hd : deriv (schwartzReciprocal f) = schwartzReciprocal (schwartzReciprocalDerivative f) :=
      funext (fun x => (hasDerivAt_schwartzReciprocal f x).deriv)
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,hd]
    exact ⟨fun x => (hasDerivAt_schwartzReciprocal f x).differentiableAt,
      fun h => False.elim (by simp at h),ih _⟩
end
end H1.ShortC2
end
/- H1CShortC2Abel -/
section
open MeasureTheory Set
namespace H1.ShortC2
noncomputable def abelKernel (x : ℝ) : ℝ := (Real.sqrt x)⁻¹
private theorem betaIntegral_half_half :
    Complex.betaIntegral (1/2) (1/2) = (Real.pi : ℂ) := by
  have hpos : 0 < ((1/2 : ℂ).re) := by norm_num
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral hpos hpos
  rw [show (1/2 : ℂ) + 1/2 = 1 by norm_num, Complex.Gamma_one, one_mul] at hbeta
  have hreflect := Complex.Gamma_mul_Gamma_one_sub (1/2 : ℂ)
  rw [show 1-(1/2 : ℂ) = 1/2 by norm_num, mul_one_div,
    Complex.sin_pi_div_two, div_one] at hreflect
  exact hbeta.symm.trans hreflect
private theorem ofReal_abelKernel {x : ℝ} (hx : 0 ≤ x) :
    (abelKernel x : ℂ) = (x : ℂ) ^ ((1/2 : ℂ)-1) := by
  calc
    (abelKernel x : ℂ) = ((x ^ (-(1/2 : ℝ)) : ℝ) : ℂ) := by
      rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow]
      rfl
    _ = (x : ℂ) ^ ((-(1/2 : ℝ)) : ℂ) := by
      simpa only [Complex.ofReal_neg] using Complex.ofReal_cpow hx (-(1/2 : ℝ))
    _ = _ := by congr 1; push_cast; ring
theorem integral_abelKernel_mul_abelKernel {s : ℝ} (hs : 0 < s) :
    (∫ t in 0..s, abelKernel t * abelKernel (s-t)) = Real.pi := by
  have h := Complex.betaIntegral_scaled (1/2 : ℂ) (1/2 : ℂ) hs
  rw [show (1/2 : ℂ)+1/2-1 = 0 by norm_num, Complex.cpow_zero, one_mul,
    betaIntegral_half_half] at h
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, ← h]
  rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [Complex.ofReal_mul, ofReal_abelKernel ht.1.le,
    ofReal_abelKernel (sub_nonneg.mpr ht.2), Complex.ofReal_sub]
end H1.ShortC2
end
/- H1S1AbelCosine -/
section
open Function MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
def cosineAbelKernel (A s : ℝ) : ℝ := abelKernel s * cos (A*sqrt s)
def coshAbelKernel (A s : ℝ) : ℝ := abelKernel s * cosh (A*sqrt s)
private def abelCircleProfile (A R θ : ℝ) : ℝ := cosh (A*(R*cos θ))*cos (A*(R*sin θ))
private theorem cosh_circle_re (A R θ : ℝ) :
    (Complex.cosh ((A:ℂ)*circleMap 0 R θ)).re = abelCircleProfile A R θ := by
  let z := (A:ℂ)*circleMap 0 R θ
  have hx : z.re = A*(R*cos θ) := by
    simp only [z,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,circleMap_zero_re]
  have hy : z.im = A*(R*sin θ) := by
    simp only [z,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,circleMap_zero_im]
  change (Complex.cosh z).re = _
  rw [← Complex.re_add_im z,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
  rw [hx,hy]
  rfl
private theorem integral_abelCircleProfile_quarter (A R : ℝ) :
    (∫ θ in (0:ℝ)..(π/2), abelCircleProfile A R θ) = π/2 := by
  let g (z : ℂ) := Complex.cosh ((A:ℂ)*z)
  let G (θ : ℝ) := g (circleMap 0 R θ)
  let f := abelCircleProfile A R
  have hlin : Differentiable ℂ (fun z : ℂ => (A:ℂ)*z) :=
    fun z => ((hasDerivAt_id z).const_mul (A:ℂ)).differentiableAt
  have hg : Differentiable ℂ g := hlin.ccosh
  have hG : Continuous G := hg.continuous.comp (continuous_circleMap 0 R)
  have hf : Continuous f := by
    change Continuous (fun θ => cosh (A*(R*cos θ))*cos (A*(R*sin θ)))
    fun_prop
  have h := hg.diffContOnCl.circleAverage (c := (0:ℂ)) (R := R)
  have hav : (2*π)⁻¹ • (∫ θ in (0:ℝ)..(2*π),G θ) = (1:ℂ) := by
    simpa only [circleAverage_def,g,G,mul_zero,Complex.cosh_zero] using h
  have hre := congrArg Complex.re hav
  rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.one_re] at hre
  have hRe : (∫ θ in (0:ℝ)..(2*π),(G θ).re) = (∫ θ in (0:ℝ)..(2*π),G θ).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hG.intervalIntegrable _ _)
  rw [← hRe] at hre
  change (2*π)⁻¹*(∫ θ in (0:ℝ)..(2*π),(G θ).re) = 1 at hre
  simp_rw [show ∀ θ, (G θ).re = f θ from cosh_circle_re A R] at hre
  have hRef (θ : ℝ) : f (π-θ) = f θ := by
    simp only [f,abelCircleProfile,cos_pi_sub,sin_pi_sub,mul_neg,cosh_neg]
  have hPeriod (θ : ℝ) : f (θ+π) = f θ := by
    simp only [f,abelCircleProfile,cos_add_pi,sin_add_pi,mul_neg,cosh_neg,cos_neg]
  have hHalf : (∫ θ in (π/2)..π,f θ) = ∫ θ in (0:ℝ)..(π/2),f θ := by
    have hI := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π/2) f π
    simpa only [hRef,show π-π/2 = π/2 by ring,sub_zero] using hI.symm
  have hFull : (∫ θ in π..(2*π),f θ) = ∫ θ in (0:ℝ)..π,f θ := by
    have hI := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := π) f π
    simpa only [hPeriod,zero_add,← two_mul] using hI.symm
  have e₀ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (π/2)) (hf.intervalIntegrable (π/2) π)
  have e₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 π) (hf.intervalIntegrable π (2*π))
  have hp : (2*π : ℝ) ≠ 0 := by positivity
  have htotal : (∫ θ in (0:ℝ)..(2*π),f θ) = 2*π := by
    rwa [inv_mul_eq_div,div_eq_iff hp,one_mul] at hre
  rw [hHalf] at e₀
  rw [hFull,htotal] at e₁
  linarith only [e₀,e₁]
theorem integral_cosineAbel_mul_coshAbel (A : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ u in (0:ℝ)..s, cosineAbelKernel A u * coshAbelKernel A (s-u)) = π := by
  let F (θ : ℝ) := s*(sin θ)^2
  let D (θ : ℝ) := s*(2*sin θ*cos θ)
  let g (u : ℝ) := cosineAbelKernel A u*coshAbelKernel A (s-u)
  have h₀ : (0:ℝ) ≤ π/2 := by positivity
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hD (θ : ℝ) : HasDerivAt F (D θ) θ := by
    have h := ((hasDerivAt_sin θ).mul (hasDerivAt_sin θ)).const_mul s
    have e : s*(cos θ*sin θ+sin θ*cos θ) = D θ := by dsimp only [D]; ring
    simpa only [F,pow_two,e,Pi.mul_apply] using h
  have hθ {θ : ℝ} (h : θ ∈ Ioo 0 (π/2)) : 0 < sin θ ∧ 0 < cos θ := by
    have hπ : π/2 < π := by linarith only [Real.pi_pos]
    exact ⟨sin_pos_of_pos_of_lt_pi h.1 (h.2.trans hπ),cos_pos_of_mem_Ioo ⟨by linarith only [h.1,h₀],h.2⟩⟩
  have hDpos (θ : ℝ) (h : θ ∈ Ioo 0 (π/2)) : 0 ≤ D θ :=
    mul_nonneg hs.le (mul_nonneg (mul_nonneg (by norm_num) (hθ h).1.le) (hθ h).2.le)
  have hSub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := π/2) (f := F) (f' := D) (g := g) hF.continuousOn
    (fun θ _ => hD θ) (fun θ h => hDpos θ (by simpa only [min_eq_left h₀,max_eq_right h₀] using h))
  have hStart : F 0 = 0 := by simp [F]
  have hEnd : F (π/2) = s := by simp [F]
  change (∫ u in (0:ℝ)..s,g u) = π
  rw [← hStart,← hEnd,← hSub]
  have he : (∫ θ in (0:ℝ)..(π/2), (g ∘ F) θ*D θ) =
      ∫ θ in (0:ℝ)..(π/2), 2*abelCircleProfile A (sqrt s) θ := by
    apply intervalIntegral.integral_congr_Ioo_of_le h₀
    intro θ h
    obtain ⟨hSin,hCos⟩ := hθ h
    have hR : 0 < sqrt s := sqrt_pos.2 hs
    have hC : s-F θ = s*(cos θ)^2 := by
      dsimp only [F]
      nlinarith only [congrArg (s*·) (sin_sq_add_cos_sq θ)]
    have hS₁ : sqrt (F θ) = sqrt s*sin θ := by
      simp only [F,sqrt_mul hs.le,sqrt_sq hSin.le]
    have hS₂ : sqrt (s-F θ) = sqrt s*cos θ := by
      rw [hC,sqrt_mul hs.le,sqrt_sq hCos.le]
    have hScale : D θ = (sqrt s*sin θ)*(sqrt s*cos θ)*2 := by
      calc
        D θ = (sqrt s)^2*(2*sin θ*cos θ) := by rw [sq_sqrt hs.le]
        _ = _ := by ring
    simp only [comp_apply,g,cosineAbelKernel,coshAbelKernel,abelKernel,hS₁,hS₂,abelCircleProfile,hScale]
    field_simp [hR.ne',hSin.ne',hCos.ne']
    <;> ring
  rw [he,intervalIntegral.integral_const_mul,integral_abelCircleProfile_quarter]
  ring
end
end H1.ShortC2
end
/- H1S1AbelInverse -/
section
open Filter Function MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
def radialConvolution (f g : ℝ → ℝ) : ℝ → ℝ := convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume
theorem radialConvolution_apply (f g : ℝ → ℝ) (s : ℝ) :
    radialConvolution f g s = ∫ u, f u*g (s-u) := rfl
private theorem halfline_integrand_eq_indicator {f g : ℝ → ℝ}
    (hf : ∀ u ≤ 0, f u = 0) (hg : ∀ u ≤ 0, g u = 0) (s : ℝ) :
    (fun u => f u*g (s-u)) = (Ioc 0 s).indicator (fun u => f u*g (s-u)) := by
  funext u
  by_cases h : u ∈ Ioc 0 s
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    by_cases hu : 0 < u
    · exact mul_eq_zero.mpr (Or.inr (hg (s-u) (sub_nonpos.mpr
        (le_of_not_ge fun hsu => h ⟨hu,hsu⟩))))
    · exact mul_eq_zero.mpr (Or.inl (hf u (le_of_not_gt hu)))
private theorem radialConvolution_of_nonpos {f g : ℝ → ℝ}
    (hf : ∀ u ≤ 0, f u = 0) (hg : ∀ u ≤ 0, g u = 0) {s : ℝ} (hs : s ≤ 0) :
    radialConvolution f g s = 0 := by
  rw [radialConvolution_apply,halfline_integrand_eq_indicator hf hg,Ioc_eq_empty_of_le hs]
  simp
theorem radialConvolution_eq_intervalIntegral {f g : ℝ → ℝ}
    (hf : ∀ u ≤ 0, f u = 0) (hg : ∀ u ≤ 0, g u = 0) {s : ℝ} (hs : 0 ≤ s) :
    radialConvolution f g s = ∫ u in (0:ℝ)..s, f u*g (s-u) := by
  rw [radialConvolution_apply,intervalIntegral.integral_of_le hs,← integral_indicator measurableSet_Ioc]
  exact congrArg (fun F : ℝ → ℝ => ∫ u,F u) (halfline_integrand_eq_indicator hf hg s)
private theorem convolutionExistsAt_of_interval {f g : ℝ → ℝ}
    (hf : ∀ u ≤ 0, f u = 0) (hg : ∀ u ≤ 0, g u = 0) {s : ℝ}
    (hi : 0 < s → IntervalIntegrable (fun u => f u*g (s-u)) volume 0 s) :
    ConvolutionExistsAt f g s (ContinuousLinearMap.mul ℝ ℝ) volume := by
  change Integrable (fun u => f u*g (s-u))
  rw [halfline_integrand_eq_indicator hf hg,integrable_indicator_iff measurableSet_Ioc]
  by_cases hs : 0 < s
  · exact (hi hs).1
  · rw [Ioc_eq_empty_of_le (le_of_not_gt hs)]
    exact integrableOn_empty
private theorem abelKernel_nonneg (u : ℝ) : 0 ≤ abelKernel u := inv_nonneg.mpr (sqrt_nonneg u)
private theorem abelKernel_nonpos {u : ℝ} (hu : u ≤ 0) : abelKernel u = 0 := by
  rw [abelKernel,sqrt_eq_zero_of_nonpos hu,inv_zero]
private theorem measurable_abelKernel : Measurable abelKernel := continuous_sqrt.measurable.inv
theorem intervalIntegrable_abelKernel (s : ℝ) :
    IntervalIntegrable abelKernel volume 0 s := by
  by_cases hs : 0 ≤ s
  · have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s)
      (r := -(1/2:ℝ)) (by norm_num)
    apply h.congr
    intro u hu
    rw [uIoc_of_le hs] at hu
    change u^(-(1/2:ℝ)) = abelKernel u
    rw [Real.rpow_neg hu.1.le,← sqrt_eq_rpow]
    rfl
  · apply ((continuous_const (y := (0:ℝ))).intervalIntegrable (μ := volume) 0 s).congr
    intro u hu
    rw [uIoc_of_ge (le_of_not_ge hs)] at hu
    exact (abelKernel_nonpos hu.2).symm
private theorem intervalIntegrable_abel_product {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun u => abelKernel u*abelKernel (s-u)) volume 0 s := by
  by_contra hi
  have h := integral_abelKernel_mul_abelKernel hs
  rw [intervalIntegral.integral_undef hi] at h
  exact Real.pi_pos.ne' h.symm
private theorem abel_product_local_bound {w₁ w₂ : ℝ → ℝ} (h₁ : Continuous w₁) (h₂ : Continuous w₂)
    {S : ℝ} (hS : 0 ≤ S) :
    ∃ C ≥ 0, ∀ {s u : ℝ}, s ≤ S → u ∈ Icc 0 s →
      ‖abelKernel u*w₁ u‖*‖abelKernel (s-u)*w₂ (s-u)‖ ≤ C*(abelKernel u*abelKernel (s-u)) := by
  obtain ⟨C₁,hC₁⟩ := (isCompact_Icc (a := 0) (b := S)).exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨C₂,hC₂⟩ := (isCompact_Icc (a := 0) (b := S)).exists_bound_of_continuousOn h₂.continuousOn
  have h₁' : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 ⟨le_rfl,hS⟩)
  have h₂' : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0 ⟨le_rfl,hS⟩)
  refine ⟨C₁*C₂,mul_nonneg h₁' h₂',fun {s u} hs hu => ?_⟩
  have hw₁ := hC₁ u ⟨hu.1,hu.2.trans hs⟩
  have hw₂ := hC₂ (s-u) ⟨sub_nonneg.mpr hu.2,(sub_le_self s hu.1).trans hs⟩
  rw [norm_mul,norm_mul, Real.norm_of_nonneg (abelKernel_nonneg u),
    Real.norm_of_nonneg (abelKernel_nonneg (s-u)),mul_mul_mul_comm, mul_comm (C₁*C₂)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hw₁ hw₂ (norm_nonneg _) h₁') (mul_nonneg (abelKernel_nonneg _) (abelKernel_nonneg _))
private theorem abel_product_integrable_and_norm_bound {w₁ w₂ : ℝ → ℝ}
    (h₁ : Continuous w₁) (h₂ : Continuous w₂) {S : ℝ} (hS : 0 ≤ S) :
    let g₁ (u : ℝ) := ‖abelKernel u*w₁ u‖
    let g₂ (u : ℝ) := ‖abelKernel u*w₂ u‖
    ∃ C ≥ 0, ∀ {s : ℝ}, s ≤ S →
      ConvolutionExistsAt g₁ g₂ s (ContinuousLinearMap.mul ℝ ℝ) volume ∧
      ‖radialConvolution g₁ g₂ s‖ ≤ C := by
  let g₁ (u : ℝ) := ‖abelKernel u*w₁ u‖
  let g₂ (u : ℝ) := ‖abelKernel u*w₂ u‖
  have hg₁ (u : ℝ) (hu : u ≤ 0) : g₁ u = 0 := by simp [g₁,abelKernel_nonpos hu]
  have hg₂ (u : ℝ) (hu : u ≤ 0) : g₂ u = 0 := by simp [g₂,abelKernel_nonpos hu]
  obtain ⟨C,hC,h⟩ := abel_product_local_bound h₁ h₂ hS
  refine ⟨C*π,by positivity,?_⟩
  intro s hs
  have hx (hs' : 0 < s) : IntervalIntegrable (fun u => g₁ u*g₂ (s-u)) volume 0 s := by
    have hL : IntervalIntegrable (fun u => C*(abelKernel u*abelKernel (s-u))) volume 0 s :=
      (intervalIntegrable_abel_product hs').const_mul _
    refine hL.mono_fun ?_ ?_
    · have hm₁ : Measurable g₁ := (measurable_abelKernel.mul h₁.measurable).norm
      have hm₂ : Measurable g₂ := (measurable_abelKernel.mul h₂.measurable).norm
      exact (hm₁.mul (hm₂.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [uIoc_of_le hs'.le] at hu
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg hC (mul_nonneg (abelKernel_nonneg _) (abelKernel_nonneg _)))]
      exact h hs ⟨hu.1.le,hu.2⟩
  refine ⟨convolutionExistsAt_of_interval hg₁ hg₂ hx,?_⟩
  rcases le_or_gt s 0 with hs₀ | hs₀
  · rw [radialConvolution_of_nonpos hg₁ hg₂ hs₀,norm_zero]; positivity
  · rw [radialConvolution_eq_intervalIntegral hg₁ hg₂ hs₀.le]
    have hb : IntervalIntegrable (fun u => C*(abelKernel u*abelKernel (s-u))) volume 0 s :=
      (intervalIntegrable_abel_product hs₀).const_mul _
    calc
      _ ≤ ∫ u in (0:ℝ)..s, ‖g₁ u*g₂ (s-u)‖ := intervalIntegral.norm_integral_le_integral_norm hs₀.le
      _ ≤ ∫ u in (0:ℝ)..s, C*(abelKernel u*abelKernel (s-u)) := by
        apply intervalIntegral.integral_mono_on hs₀.le (hx hs₀).norm hb
        intro u hu
        change ‖g₁ u*g₂ (s-u)‖ ≤ _
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact h hs hu
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_abelKernel_mul_abelKernel hs₀]
private theorem convolutionExistsAt_continuous_abel {f w : ℝ → ℝ}
    (hf : Continuous f) (hf₀ : ∀ u ≤ 0, f u = 0) (hw : Continuous w) (s : ℝ) :
    ConvolutionExistsAt f (fun u => abelKernel u*w u) s (ContinuousLinearMap.mul ℝ ℝ) volume := by
  apply convolutionExistsAt_of_interval hf₀ (fun _ hu => by rw [abelKernel_nonpos hu,zero_mul])
  intro hs
  let F (u : ℝ) := f u*w (s-u)
  have hF : Continuous F := hf.mul (hw.comp (continuous_const.sub continuous_id))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := s)).exists_bound_of_continuousOn hF.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl,hs.le⟩)
  have hI : IntervalIntegrable (fun u => C*abelKernel (s-u)) volume 0 s := by
    have h := ((intervalIntegrable_abelKernel s).const_mul C).comp_sub_left s
    simpa only [sub_self,sub_zero] using h.symm
  apply hI.mono_fun
    (hf.measurable.mul ((measurable_abelKernel.mul hw.measurable).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [uIoc_of_le hs.le] at hu
  have he : f u*(abelKernel (s-u)*w (s-u)) = F u*abelKernel (s-u) := by dsimp only [F]; ring
  change ‖f u*(abelKernel (s-u)*w (s-u))‖ ≤ ‖C*abelKernel (s-u)‖
  rw [he,norm_mul,Real.norm_of_nonneg (abelKernel_nonneg _),
    Real.norm_of_nonneg (mul_nonneg hC₀ (abelKernel_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hC u ⟨hu.1.le,hu.2⟩) (abelKernel_nonneg _)
private theorem radialConvolution_comm (f g : ℝ → ℝ) (s : ℝ) :
    radialConvolution f g s = radialConvolution g f s := by
  rw [radialConvolution_apply,radialConvolution_apply,
    ← integral_sub_left_eq_self (fun u => g u*f (s-u)) volume s]
  simp only [sub_sub_cancel,mul_comm (g _)]
private theorem coshAbel_cosineAbel_convolution {A s : ℝ} (hs : 0 < s) :
    radialConvolution (coshAbelKernel A) (cosineAbelKernel A) s = π := by
  rw [radialConvolution_comm,radialConvolution_eq_intervalIntegral
    (fun _ hu => by simp [cosineAbelKernel,abelKernel_nonpos hu])
    (fun _ hu => by simp [coshAbelKernel,abelKernel_nonpos hu]) hs.le]
  exact integral_cosineAbel_mul_coshAbel A hs
theorem cosineAbel_convolution_inverse {F F' : ℝ → ℝ} (hF : ∀ u, HasDerivAt F (F' u) u)
    (hF' : Continuous F') (hF₀ : F 0 = 0) (hF'₀ : ∀ u ≤ 0, F' u = 0) (A : ℝ)
    {s : ℝ} (hs : 0 < s) :
    radialConvolution (fun u => π⁻¹*radialConvolution F' (coshAbelKernel A) u)
      (cosineAbelKernel A) s = F s := by
  let g := coshAbelKernel A
  let k := cosineAbelKernel A
  let g₀ (u : ℝ) := ‖g u‖
  let k₀ (u : ℝ) := ‖k u‖
  have hg₀ (u : ℝ) (hu : u ≤ 0) : g₀ u = 0 := by simp [g₀,g,coshAbelKernel,abelKernel_nonpos hu]
  have hk₀ (u : ℝ) (hu : u ≤ 0) : k₀ u = 0 := by simp [k₀,k,cosineAbelKernel,abelKernel_nonpos hu]
  have hv : Continuous (fun z => cosh (A*sqrt z)) := by fun_prop
  have hw : Continuous (fun z => cos (A*sqrt z)) := by fun_prop
  have hmeas₁ : Measurable g := measurable_abelKernel.mul hv.measurable
  have hmeas₂ : Measurable k := measurable_abelKernel.mul hw.measurable
  have hF'Norm : Continuous (fun u => ‖F' u‖) := hF'.norm
  have hF'Norm₀ (u : ℝ) (hu : u ≤ 0) : ‖F' u‖ = 0 := by rw [hF'₀ u hu,norm_zero]
  have h₁ : ∀ᵐ y : ℝ, ConvolutionExistsAt F' g y (ContinuousLinearMap.mul ℝ ℝ) volume :=
    Eventually.of_forall (convolutionExistsAt_continuous_abel hF' hF'₀ hv)
  have h₂ : ∀ᵐ y : ℝ, ConvolutionExistsAt g₀ k₀ y (ContinuousLinearMap.mul ℝ ℝ) volume :=
    Eventually.of_forall fun y => by
      obtain ⟨C,_,hC⟩ := abel_product_integrable_and_norm_bound hv hw (le_max_left (0:ℝ) y)
      exact (hC (le_max_right 0 y)).1
  obtain ⟨C,hC,hBound⟩ := abel_product_integrable_and_norm_bound hv hw hs.le
  have h₃ : ConvolutionExistsAt (fun u => ‖F' u‖) (radialConvolution g₀ k₀) s (ContinuousLinearMap.mul ℝ ℝ) volume := by
    apply convolutionExistsAt_of_interval hF'Norm₀ (fun _ hu => radialConvolution_of_nonpos hg₀ hk₀ hu)
    intro _
    have hM : AEStronglyMeasurable (fun u => radialConvolution g₀ k₀ (s-u)) volume := by
      let G (p : ℝ × ℝ) := g₀ p.2*k₀ (s-p.1-p.2)
      have hG : StronglyMeasurable G := ((hmeas₁.norm.comp measurable_snd).mul (hmeas₂.norm.comp
        ((measurable_const.sub measurable_fst).sub measurable_snd))).stronglyMeasurable
      exact (hG.integral_prod_right' (ν := volume)).aestronglyMeasurable
    have hI : IntervalIntegrable (fun u => C*‖F' u‖) volume 0 s :=
      (hF'Norm.const_mul C).intervalIntegrable _ _
    refine hI.mono_fun (hF'Norm.aestronglyMeasurable.mul (hM.mono_ac Measure.restrict_le_self.absolutelyContinuous)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le hs.le] at hu
    rw [norm_mul,Real.norm_of_nonneg (norm_nonneg (F' u)),
      Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _)),mul_comm C]
    exact mul_le_mul_of_nonneg_left (hBound (sub_le_self s hu.1.le)).2 (norm_nonneg _)
  have hassoc : radialConvolution (radialConvolution F' g) k s =
      radialConvolution F' (radialConvolution g k) s :=
    convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (fun x y z => mul_assoc x y z)
      hF'.aestronglyMeasurable hmeas₁.aestronglyMeasurable hmeas₂.aestronglyMeasurable h₁ h₂ h₃
  have hflat (u : ℝ) (hu : u ≤ 0) : radialConvolution g k u = 0 :=
    radialConvolution_of_nonpos (fun _ h => by simp [g,coshAbelKernel,abelKernel_nonpos h])
      (fun _ h => by simp [k,cosineAbelKernel,abelKernel_nonpos h]) hu
  have hscale (v : ℝ) : (π⁻¹*radialConvolution F' g v)*k (s-v) =
      π⁻¹*(radialConvolution F' g v*k (s-v)) := mul_assoc _ _ _
  change radialConvolution (fun u => π⁻¹*radialConvolution F' g u) k s = F s
  rw [radialConvolution_apply]
  simp_rw [hscale]
  rw [integral_const_mul,← radialConvolution_apply,hassoc,radialConvolution_eq_intervalIntegral hF'₀ hflat hs.le]
  have hf : (∫ u in (0:ℝ)..s, F' u*radialConvolution g k (s-u)) = π*(F s-F 0) := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (fun u _ => hF u) (hF'.intervalIntegrable _ _)
    rw [← he,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le hs.le
    intro u hu
    change F' u*radialConvolution (coshAbelKernel A) (cosineAbelKernel A) (s-u) = π*F' u
    rw [coshAbel_cosineAbel_convolution (sub_pos.mpr hu.2),mul_comm]
  rw [hf,hF₀,sub_zero,← mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne',one_mul]
end
end H1.ShortC2
end
/- H1S1AbelProfile -/
section
open Function MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
def inverseCosineAbel (F' : ℝ → ℝ) (A p : ℝ) : ℝ :=
  (2*sqrt p/π)*∫ v in (0:ℝ)..1, F' (p*(1-v^2))*cosh (A*sqrt p*v)
theorem continuous_inverseCosineAbel {F' : ℝ → ℝ} (hF' : Continuous F') :
    Continuous (uncurry (inverseCosineAbel F')) := by
  let G (z : (ℝ × ℝ) × ℝ) := F' (z.1.2*(1-z.2^2))*cosh (z.1.1*sqrt z.1.2*z.2)
  have hG : Continuous G := by
    change Continuous (fun z : (ℝ × ℝ) × ℝ => F' (z.1.2*(1-z.2^2))*cosh (z.1.1*sqrt z.1.2*z.2))
    fun_prop
  let S (p : ℝ × ℝ) := 2*sqrt p.2/π
  have hS : Continuous S := (continuous_sqrt.comp continuous_snd |>.const_mul 2).div_const _
  exact hS.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hG 0 1)
theorem inverseCosineAbel_zero_left {F' : ℝ → ℝ} {p a : ℝ} (hp : p ≤ a)
    (hF' : ∀ u ≤ a, F' u = 0) (A : ℝ) :
    inverseCosineAbel F' A p = 0 := by
  by_cases hp₀ : 0 ≤ p
  · have h0 : (∫ v in (0:ℝ)..1, F' (p*(1-v^2))*cosh (A*sqrt p*v)) = 0 := by
      trans (∫ v in (0:ℝ)..1, (0:ℝ))
      swap
      · exact intervalIntegral.integral_zero
      apply intervalIntegral.integral_congr
      intro v _
      have hle : p*(1-v^2) ≤ p := by nlinarith only [mul_nonneg hp₀ (sq_nonneg v)]
      simp only [hF' _ (hle.trans hp),zero_mul]
    rw [inverseCosineAbel,h0,mul_zero]
  · rw [inverseCosineAbel,sqrt_eq_zero_of_nonpos (le_of_not_ge hp₀),mul_zero,zero_div,zero_mul]
theorem inverseCosineAbel_eq_convolution {F' : ℝ → ℝ} (hF' : ∀ u ≤ 0, F' u = 0)
    (A p : ℝ) :
    inverseCosineAbel F' A p = π⁻¹*radialConvolution F' (coshAbelKernel A) p := by
  rcases le_or_gt p 0 with hp | hp
  · have h0 : radialConvolution F' (coshAbelKernel A) p = 0 := by
      rw [radialConvolution_apply]
      have h (v : ℝ) : F' v*coshAbelKernel A (p-v) = 0 := by
        rcases le_or_gt v 0 with hv | hv
        · rw [hF' _ hv,zero_mul]
        · have hv' : p-v ≤ 0 := sub_nonpos.mpr (hp.trans hv.le)
          simp only [coshAbelKernel,abelKernel,sqrt_eq_zero_of_nonpos hv', inv_zero,zero_mul,mul_zero]
      simp only [h,integral_zero]
    simp only [h0,inverseCosineAbel,sqrt_eq_zero_of_nonpos hp,mul_zero,zero_div,zero_mul]
  rw [radialConvolution_eq_intervalIntegral hF' (fun u hu => by
    simp only [coshAbelKernel,abelKernel,sqrt_eq_zero_of_nonpos hu,inv_zero,zero_mul]) hp.le]
  let H (v : ℝ) := F' (p-v)*coshAbelKernel A v
  have hrev : (∫ u in (0:ℝ)..p,F' u*coshAbelKernel A (p-u)) = ∫ v in (0:ℝ)..p,H v := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := p) H p
    simpa only [sub_self,sub_zero, H,sub_sub_cancel] using h
  rw [hrev]
  let R := sqrt p
  have hR : 0 < R := sqrt_pos.2 hp
  let F (v : ℝ) := v^2
  let D (v : ℝ) := 2*v
  have hC : Continuous F := continuous_id.pow 2
  have hDeriv (v : ℝ) : HasDerivAt F (D v) v := by
    have h := (hasDerivAt_id v).pow 2
    rw [show (id : ℝ → ℝ)^2 = F from rfl] at h
    simpa only [D,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using h
  have hSub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := H) (a := 0) (b := R)
    (f := F) (f' := D) hC.continuousOn (fun v _ => hDeriv v) (fun v hv => by
      rw [min_eq_left hR.le,max_eq_right hR.le] at hv
      exact mul_nonneg (by norm_num) hv.1.le)
  change (∫ v in (0:ℝ)..R,H (v^2)*(2*v)) = ∫ v in (0:ℝ)^2..R^2,H v at hSub
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),show R^2 = p from sq_sqrt hp.le] at hSub
  have hInt : (∫ v in (0:ℝ)..p,H v) = ∫ v in (0:ℝ)..R,2*(F' (p-v^2)*cosh (A*v)) := by
    rw [← hSub]
    apply intervalIntegral.integral_congr_Ioo_of_le hR.le
    intro v hv
    change H (v^2)*(2*v) = 2*(F' (p-v^2)*cosh (A*v))
    simp only [H,coshAbelKernel,abelKernel,sqrt_sq hv.1.le]
    field_simp [hv.1.ne']
    <;> ring
  let g (v : ℝ) := F' (p-v^2)*cosh (A*v)
  have hg := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (c := R) (f := g)
  rw [mul_zero,mul_one] at hg
  have hE (v : ℝ) : g (R*v) = F' (p*(1-v^2))*cosh (A*R*v) := by
    dsimp only [g]
    rw [mul_pow,show R^2 = p from sq_sqrt hp.le,mul_assoc A]
    congr 2
    ring
  simp_rw [hE] at hg
  rw [hInt,intervalIntegral.integral_const_mul,← show _ = (∫ v in (0:ℝ)..R,g v) from hg]
  dsimp only [inverseCosineAbel,R]
  ring
theorem inverseCosineAbel_forward {F F' : ℝ → ℝ} (hF : ∀ u, HasDerivAt F (F' u) u)
    (hF' : Continuous F') (hF₀ : F 0 = 0) (hF'₀ : ∀ u ≤ 0, F' u = 0)
    (A : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ u in (0:ℝ)..s, inverseCosineAbel F' A u*cosineAbelKernel A (s-u)) = F s := by
  rw [← radialConvolution_eq_intervalIntegral (f := inverseCosineAbel F' A) (g := cosineAbelKernel A)
    (fun _ hu => inverseCosineAbel_zero_left hu hF'₀ A) (fun u hu => by
      simp only [cosineAbelKernel,abelKernel,sqrt_eq_zero_of_nonpos hu,inv_zero,zero_mul]) hs.le]
  rw [show inverseCosineAbel F' A = fun u => π⁻¹*radialConvolution F' (coshAbelKernel A) u from
    funext (inverseCosineAbel_eq_convolution hF'₀ A)]
  exact cosineAbel_convolution_inverse hF hF' hF₀ hF'₀ A hs
end
end H1.ShortC2
end
/- H1S1AbelProfileBounds -/
section
open Function MeasureTheory Real Set Filter Topology
namespace H1.ShortC2
noncomputable section
def coshAbelKernelDerivative (A p : ℝ) : ℝ :=
  (A*sqrt p*sinh (A*sqrt p)-cosh (A*sqrt p))/(2*p*sqrt p)
theorem hasDerivAt_coshAbelKernel {p : ℝ} (hp : 0 < p) (A : ℝ) :
    HasDerivAt (coshAbelKernel A) (coshAbelKernelDerivative A p) p := by
  have hR : 0 < sqrt p := sqrt_pos.2 hp
  have h := ((hasDerivAt_sqrt hp.ne').inv hR.ne').mul (((hasDerivAt_sqrt hp.ne').const_mul A).cosh)
  change HasDerivAt (coshAbelKernel A) _ p at h
  refine h.congr_deriv ?_
  let R := sqrt p
  change -(1/(2*R))/R^2*cosh (A*R)+R⁻¹*(sinh (A*R)*(A*(1/(2*R)))) =
    (A*R*sinh (A*R)-cosh (A*R))/(2*p*R)
  have hpR : p = R^2 := (sq_sqrt hp.le).symm
  rw [hpR]
  field_simp [hR.ne']
  <;> ring
private theorem abs_sinh_le_cosh (x : ℝ) : |sinh x| ≤ cosh x := by
  rw [abs_sinh,← cosh_abs x,sinh_eq,cosh_eq]
  linarith only [exp_pos (-|x|)]
theorem coshAbelKernelDerivative_bound {A M S p : ℝ} (hA : |A| ≤ M) (hM : 0 ≤ M)
    (hp : 0 < p) (hS : p ≤ S) :
    |coshAbelKernelDerivative A p| ≤ ((M*sqrt S+1)*cosh (M*sqrt S))/(2*p*sqrt p) := by
  have hArg : |A*sqrt p| ≤ M*sqrt S := by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul hA (sqrt_le_sqrt hS) (sqrt_nonneg _) hM
  have hCosh := cosh_le_cosh.mpr (by rwa [abs_of_nonneg (mul_nonneg hM (sqrt_nonneg _))] :
    |A*sqrt p| ≤ |M*sqrt S|)
  rw [coshAbelKernelDerivative,abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*p*sqrt p)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ |A*sqrt p| * |sinh (A*sqrt p)|+cosh (A*sqrt p) := by
      exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (cosh_pos _).le])
    _ ≤ (M*sqrt S)*cosh (M*sqrt S)+cosh (M*sqrt S) := add_le_add
      (mul_le_mul hArg ((abs_sinh_le_cosh _).trans hCosh) (abs_nonneg _) (by positivity)) hCosh
    _ = _ := by ring
theorem inverseCosineAbel_far_eq {F F' : ℝ → ℝ} {a b p : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbp : b < p)
    (hF : ∀ u, HasDerivAt F (F' u) u) (hF' : Continuous F')
    (haF : F a = 0) (hbF : F b = 0) (hs : ∀ u ∉ Icc a b, F' u = 0) (A : ℝ) :
    inverseCosineAbel F' A p = π⁻¹ * ∫ v in a..b, F v*coshAbelKernelDerivative A (p-v) := by
  have hp : 0 < p := (ha.trans_le hab).trans hbp
  have hleft (u : ℝ) (hu : u ≤ 0) : F' u = 0 :=
    hs _ (fun h => not_le_of_gt (hu.trans_lt ha) h.1)
  let V (v : ℝ) := F' v*coshAbelKernel A (p-v)
  have hV₁ : support V ⊆ Ioc 0 p := by
    intro x hx
    have h : x ∈ Icc a b := by
      by_contra hh
      exact hx (by simp only [V,hs x hh,zero_mul])
    exact ⟨ha.trans_le h.1,h.2.trans hbp.le⟩
  have hsmall : (∫ v in (0:ℝ)..p,V v) = ∫ v in a..b,V v := by
    have hF'a : F' a = 0 := by
      have h : F' =ᶠ[𝓝[<] a] fun _ => (0:ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact hs _ (fun h => (not_le_of_gt (show x < a from hx)) h.1)
      have : NeBot (𝓝[Iio a] a) := nhdsWithin_Iio_neBot le_rfl
      exact tendsto_nhds_unique hF'.continuousAt.continuousWithinAt
        (tendsto_const_nhds.congr' h.symm)
    have hV₂ : support V ⊆ Ioc a b := by
      intro x hx
      have h : x ∈ Icc a b := by
        by_contra hh
        exact hx (by simp only [V,hs x hh,zero_mul])
      have hne : a ≠ x := by rintro rfl; exact hx (by simp only [V,hF'a,zero_mul])
      exact ⟨lt_of_le_of_ne h.1 hne,h.2⟩
    rw [intervalIntegral.integral_eq_integral_of_support_subset hV₁,
      intervalIntegral.integral_eq_integral_of_support_subset hV₂]
  rw [inverseCosineAbel_eq_convolution hleft A,radialConvolution_eq_intervalIntegral hleft
    (fun u hu => by simp [coshAbelKernel,abelKernel,sqrt_eq_zero_of_nonpos hu]) hp.le,hsmall]
  let k (v : ℝ) := coshAbelKernel A (p-v)
  let k' (v : ℝ) := -coshAbelKernelDerivative A (p-v)
  have hDiff (v : ℝ) (hv : v ≤ b) : HasDerivAt k (k' v) v := by
    have h := (hasDerivAt_coshAbelKernel (sub_pos.mpr (hv.trans_lt hbp)) A).comp v
      ((hasDerivAt_const v p).sub (hasDerivAt_id v))
    simpa only [k,k',Function.comp_def,Pi.sub_apply,id_eq,zero_sub,mul_neg,mul_one] using h
  have hkC : ContinuousOn k (uIcc a b) := fun v hv => (hDiff v (by
    rw [uIcc_of_le hab] at hv
    exact hv.2)).continuousAt.continuousWithinAt
  have hk'C : ContinuousOn k' (Icc a b) := by
    intro v hv
    have hpv : 0 < p-v := sub_pos.mpr (hv.2.trans_lt hbp)
    let l (x : ℝ) := p-x
    have hl : ContinuousAt l v := continuous_const.sub continuous_id |>.continuousAt
    have hR : ContinuousAt (fun x => sqrt (l x)) v := continuous_sqrt.continuousAt.comp hl
    have hs : ContinuousAt (fun x => A*sqrt (l x)) v := hR.const_mul _
    have hu := ((hs.mul (Real.continuous_sinh.continuousAt.comp hs)).sub
      (Real.continuous_cosh.continuousAt.comp hs))
    have hd : ContinuousAt (fun x => 2*l x*sqrt (l x)) v := (hl.const_mul 2).mul hR
    exact ((hu.div hd (by change 2*(p-v)*sqrt (p-v) ≠ 0; positivity)).neg).continuousWithinAt
  have hProd := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := k) (v := F)
    (u' := k') (v' := F') hkC
    ((continuous_iff_continuousAt.2 fun u => (hF u).continuousAt).continuousOn)
    (fun v hv => hDiff v (by simpa only [max_eq_right hab] using hv.2.le))
    (fun v _ => hF v) (hk'C.intervalIntegrable_of_Icc hab) (hF'.intervalIntegrable a b)
  have he (v : ℝ) : V v = k v*F' v := mul_comm _ _
  change π⁻¹*(∫ v in a..b,V v) = _
  simp_rw [he]
  rw [hProd,haF,hbF,mul_zero,mul_zero,sub_zero,zero_sub,← intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only [k']
  ring
theorem inverseCosineAbel_far_bound {F F' : ℝ → ℝ} {a b p S M A : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hp : 2*b ≤ p) (hS : p ≤ S)
    (hF : ∀ u, HasDerivAt F (F' u) u) (hF' : Continuous F')
    (haF : F a = 0) (hbF : F b = 0) (hs : ∀ u ∉ Icc a b, F' u = 0) (hA : |A| ≤ M) :
    |inverseCosineAbel F' A p| ≤
      (2*((M*sqrt S+1)*cosh (M*sqrt S))/(π*p*sqrt p))*(∫ v in a..b, |F v|) := by
  have hb := ha.trans_le hab
  have hbp : b < p := by linarith only [hb,hp]
  have hp₀ := hb.trans hbp
  have hM := (abs_nonneg _).trans hA
  let D := (M*sqrt S+1)*cosh (M*sqrt S)
  have hD : 0 ≤ D := mul_nonneg (by positivity) (cosh_pos _).le
  let K := (2*D)/(p*sqrt p)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hRoot : 0 < sqrt p := sqrt_pos.2 hp₀
  have hPoint (v : ℝ) (hv : v ∈ Icc a b) :
      |coshAbelKernelDerivative A (p-v)| ≤ K := by
    have hGap : 0 < p-v := sub_pos.mpr (hv.2.trans_lt hbp)
    have hHalf : p/2 ≤ p-v := by linarith only [hp,hv.2]
    have hHalfRoot : sqrt p/2 ≤ sqrt (p-v) := by
      apply (sq_le_sq₀ (by positivity) (sqrt_nonneg (p-v))).1
      rw [div_pow,sq_sqrt hp₀.le,sq_sqrt hGap.le]
      linarith only [hHalf,hp₀]
    have hArg : p-v ≤ S := (sub_le_self _ (ha.le.trans hv.1)).trans hS
    have hDen : (p*sqrt p)/2 ≤ 2*(p-v)*sqrt (p-v) := calc
      _ = p*(sqrt p/2) := by ring
      _ ≤ _ := mul_le_mul (by linarith only [hHalf]) hHalfRoot (by positivity) (by positivity)
    refine (coshAbelKernelDerivative_bound hA hM hGap hArg).trans ?_
    calc
      _ ≤ D/((p*sqrt p)/2) := div_le_div_of_nonneg_left hD (by positivity) hDen
      _ = K := by dsimp only [K]; ring
  let k (v : ℝ) := coshAbelKernelDerivative A (p-v)
  have hk : ContinuousOn k (Icc a b) := by
    intro v hv
    have hgap := sub_pos.mpr (hv.2.trans_lt hbp)
    let G (v : ℝ) := p-v
    have hG : Continuous G := continuous_const.sub continuous_id
    have hR : ContinuousAt (fun v => sqrt (G v)) v := continuous_sqrt.continuousAt.comp hG.continuousAt
    have hL : ContinuousAt (fun v => A*sqrt (G v)) v := hR.const_mul A
    have hn := (hL.mul (Real.continuous_sinh.continuousAt.comp hL)).sub (Real.continuous_cosh.continuousAt.comp hL)
    have hd := (hG.continuousAt.const_mul (2:ℝ)).mul hR
    exact (hn.div hd (by change 2*(p-v)*sqrt (p-v) ≠ 0; positivity)).continuousWithinAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hI : |∫ v in a..b,F v*k v| ≤ K*(∫ v in a..b, |F v|) := calc
    _ ≤ ∫ v in a..b, |F v*k v| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun v => F v*k v) hab
    _ ≤ ∫ v in a..b,K*|F v| := by
      apply intervalIntegral.integral_mono_on hab
        ((hFc.continuousOn.mul hk).abs.intervalIntegrable_of_Icc hab)
        ((hFc.abs.const_mul K).intervalIntegrable _ _)
      intro v hv
      change |F v*k v| ≤ K*|F v|
      rw [abs_mul,mul_comm K]
      exact mul_le_mul_of_nonneg_left (hPoint v hv) (abs_nonneg _)
    _ = _ := intervalIntegral.integral_const_mul _ _
  rw [inverseCosineAbel_far_eq ha hab hbp hF hF' haF hbF hs A,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  exact (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr Real.pi_pos.le)).trans_eq (by dsimp only [K,D]; ring)
end
end H1.ShortC2
end
/- H1S1ParametricInterval -/
section
open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology
namespace H1.ShortC2
noncomputable section
universe u
variable {H E : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private def parameterDerivative (F : H × ℝ → E) (z : H × ℝ) : H →L[ℝ] E :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H ℝ)
private theorem parameterDerivative_contDiffOn {H E : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] {F : H × ℝ → E} {S : Set (H × ℝ)} (hS : IsOpen S)
    {n : ℕ} (hF : ContDiffOn ℝ (n+1:ℕ) F S) : ContDiffOn ℝ (n:ℕ) (parameterDerivative F) S := by
  let pre := (ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip (ContinuousLinearMap.inl ℝ H ℝ)
  exact pre.contDiff.comp_contDiffOn (hF.fderiv_of_isOpen hS (by rw [Nat.cast_add,Nat.cast_one]))
private theorem intervalIntegrable_parameter_slice {H E : Type u} [NormedAddCommGroup H] [NormedAddCommGroup E] {F : H × ℝ → E} {S : Set (H × ℝ)}
    (hF : ContinuousOn F S) {a b : ℝ} {x : H} (hx : ∀ t ∈ uIcc a b, (x,t) ∈ S) :
    IntervalIntegrable (fun t => F (x,t)) volume a b :=
  (hF.comp (continuous_const.prodMk continuous_id).continuousOn hx).intervalIntegrable
private theorem hasFDerivAt_parameter_interval {F : H × ℝ → E} {s : Set H} {S : Set (H × ℝ)}
    {a b : ℝ} (hs : IsOpen s) (hS : IsOpen S) (hbox : s ×ˢ uIcc a b ⊆ S)
    (hF : ContDiffOn ℝ 1 F S) {x : H} (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ t in a..b,F (y,t)) (∫ t in a..b,parameterDerivative F (x,t)) x := by
  let D := parameterDerivative F
  have hD : ContinuousOn D S := (parameterDerivative_contDiffOn hS (n := 0) (by simpa using hF)).continuousOn
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 (hs.mem_nhds hx)
  let ρ := r/2
  have hρ : 0 < ρ := half_pos hr
  have hclosed : closedBall x ρ ⊆ s := (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hprod : closedBall x ρ ×ˢ uIcc a b ⊆ S := fun z hz => hbox ⟨hclosed hz.1,hz.2⟩
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x ρ).prod isCompact_uIcc).exists_bound_of_continuousOn (hD.mono hprod)
  have hFint (y : H) (hy : y ∈ s) : IntervalIntegrable (fun t => F (y,t)) volume a b :=
    intervalIntegrable_parameter_slice hF.continuousOn (fun _ ht => hbox ⟨hy,ht⟩)
  have hDint : IntervalIntegrable (fun t => D (x,t)) volume a b :=
    intervalIntegrable_parameter_slice hD (fun _ ht => hbox ⟨hx,ht⟩)
  have hSlice (y : H) (hy : y ∈ s) (t : ℝ) (ht : t ∈ uIcc a b) :
      HasFDerivAt (fun z => F (z,t)) (D (y,t)) y := by
    let i := ContinuousLinearMap.inl ℝ H ℝ
    have hi : HasFDerivAt (fun z : H => (z,t)) i y := by
      simpa [i] using! (i.hasFDerivAt (x := y)).add_const ((0:H),t)
    have hmem := hbox (show (y,t) ∈ s ×ˢ uIcc a b from ⟨hy,ht⟩)
    have h := ((hF.differentiableOn (by norm_num) _ hmem).differentiableAt (hS.mem_nhds hmem)).hasFDerivAt
    exact h.comp y hi
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x ρ) (bound := fun _ => M)
    (ball_mem_nhds _ hρ) _ (hFint x hx) (intervalIntegrable_iff.1 hDint).aestronglyMeasurable
    _ (continuous_const.intervalIntegrable a b) _
  · filter_upwards [ball_mem_nhds x hρ] with y hy
    exact (intervalIntegrable_iff.1 (hFint y (hclosed (ball_subset_closedBall hy)))).aestronglyMeasurable
  · exact Eventually.of_forall (fun t ht y hy => hM (y,t) ⟨ball_subset_closedBall hy,uIoc_subset_uIcc ht⟩)
  · exact Eventually.of_forall (fun t ht y hy =>
      hSlice y (hclosed (ball_subset_closedBall hy)) t (uIoc_subset_uIcc ht))
theorem contDiffOn_parameter_interval (n : ℕ) {a b : ℝ} {s : Set H} (hs : IsOpen s) :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {F : H × ℝ → E} {S : Set (H × ℝ)}, IsOpen S → s ×ˢ uIcc a b ⊆ S →
      ContDiffOn ℝ (n+1:ℕ) F S → ContDiffOn ℝ (n:ℕ) (fun y => ∫ t in a..b,F (y,t)) s := by
  induction n with
  | zero =>
    intro E _ _ _ F S hS hbox hF
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (hasFDerivAt_parameter_interval hs hS hbox (by simpa using hF) hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro E _ _ _ F S hS hbox hF
    have hDer (x : H) (hx : x ∈ s) := hasFDerivAt_parameter_interval hs hS hbox
      (hF.of_le (by exact_mod_cast (show 1 ≤ n+1+1 by omega))) hx
    have hD : ContDiffOn ℝ (n+1:ℕ) (parameterDerivative F) S := parameterDerivative_contDiffOn hS hF
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hDer x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (ih hS hbox hD).congr (fun x hx => (hDer x hx).fderiv)
end
end H1.ShortC2
end
/- H1S1AbelSmoothScale -/
section
open Function MeasureTheory Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def scaledAbelSource (F : ℝ → ℝ) (X p : ℝ) : ℝ := F (p/X^2)/X
def scaledAbelSourceDeriv (F' : ℝ → ℝ) (X p : ℝ) : ℝ := F' (p/X^2)/X^3
theorem scaledAbelSource_mass (F : ℝ → ℝ) {X : ℝ} (hX : 0 < X) (a b : ℝ) :
    (∫ p in X^2*a..X^2*b, |scaledAbelSource F X p|) = X*(∫ p in a..b, |F p|) := by
  let G (p : ℝ) := |scaledAbelSource F X p|
  have hX₂ := sq_pos_of_pos hX
  change (∫ p in X^2*a..X^2*b,G p) = _
  have hsub := intervalIntegral.integral_comp_mul_left (a := a) (b := b) G hX₂.ne'
  rw [show (∫ p in X^2*a..X^2*b,G p) = X^2*(∫ p in a..b,G (X^2*p)) by
    rw [hsub,smul_eq_mul]; field_simp [hX.ne']]
  have hG (p : ℝ) : G (X^2*p) = X⁻¹*|F p| := by
    unfold G scaledAbelSource
    rw [show X^2*p/X^2 = p by field_simp [hX.ne'],abs_div,abs_of_pos hX,div_eq_inv_mul]
  simp_rw [hG]
  rw [intervalIntegral.integral_const_mul]
  field_simp [hX.ne']
theorem hasDerivAt_scaledAbelSource {F F' : ℝ → ℝ}
    (hF : ∀ p, HasDerivAt F (F' p) p) {X : ℝ} (hX : 0 < X) (p : ℝ) :
    HasDerivAt (scaledAbelSource F X) (scaledAbelSourceDeriv F' X p) p := by
  have h := ((hF (p/X^2)).comp p ((hasDerivAt_id p).div_const (X^2))).div_const X
  have he : F' (p/X^2)*(1/X^2)/X = scaledAbelSourceDeriv F' X p := by
    unfold scaledAbelSourceDeriv
    field_simp [hX.ne']
  simpa only [scaledAbelSource,Function.comp_def,id_eq] using! h.congr_deriv he
theorem scaledAbelSource_zero_off {F : ℝ → ℝ} {a b X p : ℝ} (hX : 0 < X)
    (hF : ∀ v ∉ Icc a b, F v = 0) (hp : p ∉ Icc (X^2*a) (X^2*b)) : F (p/X^2) = 0 := by
  apply hF
  rintro ⟨hl,hr⟩
  have hX₂ := sq_pos_of_pos hX
  exact hp ⟨by simpa only [mul_comm a] using (le_div_iff₀ hX₂).1 hl,
    by simpa only [mul_comm b] using (div_le_iff₀ hX₂).1 hr⟩
theorem inverseCosineAbel_on_source_scale {X p : ℝ} (hX : 0 < X)
    (F' : ℝ → ℝ) (A : ℝ) :
    inverseCosineAbel (scaledAbelSourceDeriv F' X) A (X^2*p) =
      X⁻¹^2 * inverseCosineAbel F' (A*X) p := by
  rw [inverseCosineAbel,inverseCosineAbel,sqrt_mul (sq_nonneg X),sqrt_sq hX.le]
  have h (v : ℝ) : scaledAbelSourceDeriv F' X (X^2*p*(1-v^2))*cosh (A*(X*sqrt p)*v) =
      (X^3)⁻¹*(F' (p*(1-v^2))*cosh (A*X*sqrt p*v)) := by
    unfold scaledAbelSourceDeriv
    rw [show X^2*p*(1-v^2)/X^2 = p*(1-v^2) by field_simp [hX.ne'],
      show A*(X*sqrt p)*v = A*X*sqrt p*v by ring]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  let J := ∫ v in (0:ℝ)..1,F' (p*(1-v^2))*cosh (A*X*sqrt p*v)
  change (2*(X*sqrt p)/π)*((X^3)⁻¹*J) = X⁻¹^2*((2*sqrt p/π)*J)
  field_simp [hX.ne']
private theorem coshAbelKernelDerivative_on_scale {t p : ℝ} (ht : 0 < t) (hp : 0 < p)
    (A : ℝ) : coshAbelKernelDerivative A (t^2*p) =
      (t^3)⁻¹*coshAbelKernelDerivative (A*t) p := by
  unfold coshAbelKernelDerivative
  rw [sqrt_mul (sq_nonneg t),sqrt_sq ht.le,show A*(t*sqrt p) = A*t*sqrt p by ring]
  field_simp [ht.ne',hp.ne',(sqrt_pos.2 hp).ne']
def farAbelProfile (F : ℝ → ℝ) (a b θ A p : ℝ) : ℝ :=
  π⁻¹ * ∫ v in a..b, F v*coshAbelKernelDerivative A (p-θ*v)
theorem inverseCosineAbel_on_far_scale {F F' : ℝ → ℝ} {a b X t p : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hX : 0 < X) (ht : 0 < t)
    (hp : (X/t)^2*b < p) (hF : ∀ v, HasDerivAt F (F' v) v) (hF' : Continuous F')
    (haF : F a = 0) (hbF : F b = 0) (hs : ∀ v ∉ Icc a b, F' v = 0) (A : ℝ) :
    inverseCosineAbel (scaledAbelSourceDeriv F' X) A (t^2*p) =
      X/t^3 * farAbelProfile F a b ((X/t)^2) (A*t) p := by
  have hX₂ : 0 < X^2 := sq_pos_of_pos hX
  have ht₂ : 0 < t^2 := sq_pos_of_pos ht
  have hXT (v : ℝ) : t^2*((X/t)^2*v) = X^2*v := by field_simp [ht.ne']
  have hbp : X^2*b < t^2*p := by
    rw [← hXT]
    exact mul_lt_mul_of_pos_left hp ht₂
  have he (v : ℝ) : X^2*v/X^2 = v := by field_simp [hX.ne']
  have hFs (v : ℝ) (hv : v ∉ Icc (X^2*a) (X^2*b)) : scaledAbelSourceDeriv F' X v = 0 := by
    simp only [scaledAbelSourceDeriv,scaledAbelSource_zero_off hX hs hv,zero_div]
  have hFc : Continuous (scaledAbelSourceDeriv F' X) :=
    (hF'.comp (continuous_id.div_const _)).div_const _
  rw [inverseCosineAbel_far_eq (mul_pos hX₂ ha) (mul_le_mul_of_nonneg_left hab hX₂.le) hbp
    (hasDerivAt_scaledAbelSource hF hX) hFc
    (by simp only [scaledAbelSource,he,haF,zero_div])
    (by simp only [scaledAbelSource,he,hbF,zero_div]) hFs]
  let G (v : ℝ) := scaledAbelSource F X v*coshAbelKernelDerivative A (t^2*p-v)
  change π⁻¹*(∫ v in X^2*a..X^2*b,G v) = _
  have hsub := intervalIntegral.integral_comp_mul_left (a := a) (b := b) G hX₂.ne'
  rw [show (∫ v in X^2*a..X^2*b,G v) = X^2*(∫ v in a..b,G (X^2*v)) by
    rw [hsub,smul_eq_mul]; field_simp [hX.ne']]
  have hG : (∫ v in a..b,G (X^2*v)) =
      ∫ v in a..b, (X*t^3)⁻¹*(F v*coshAbelKernelDerivative (A*t) (p-(X/t)^2*v)) := by
    apply intervalIntegral.integral_congr
    intro v hv
    have hvb : v ≤ b := (uIcc_of_le hab ▸ hv).2
    have hgap : 0 < p-(X/t)^2*v := sub_pos.2
      ((mul_le_mul_of_nonneg_left hvb (sq_nonneg _)).trans_lt hp)
    change F ((X^2*v)/X^2)/X*coshAbelKernelDerivative A (t^2*p-X^2*v) = _
    rw [he,← hXT v,← mul_sub,coshAbelKernelDerivative_on_scale ht hgap]
    ring
  rw [hG,intervalIntegral.integral_const_mul,farAbelProfile]
  field_simp [hX.ne',ht.ne']
end
end H1.ShortC2
end
/- H1ABackGramJacobian -/
section
noncomputable section
namespace H1Head.BFI
def gramBranchSign (right : Bool) : ℝ :=
  if right then 1 else -1
private theorem gramBranchSign_sq (right : Bool) : gramBranchSign right ^ 2 = 1 := by
  cases right <;> norm_num [gramBranchSign]
private theorem gramBranchSign_abs (right : Bool) : |gramBranchSign right| = 1 := by
  cases right <;> norm_num [gramBranchSign]
def gramSecondHeight (A B ξ : ℝ) : ℝ :=
  A / (ξ ^ 2 + B ^ 2)
def gramInverseBranch (A B : ℝ) (right : Bool) (v : ℝ) : ℝ :=
  gramBranchSign right * Real.sqrt (A / v - B ^ 2)
def gramInverseDerivative (A B : ℝ) (right : Bool) (v : ℝ) : ℝ :=
  gramBranchSign right * ((-A / v ^ 2) / (2 * Real.sqrt (A / v - B ^ 2)))
private theorem gramRadicand_pos {A B v : ℝ} (hB : 0 < B)
    (hv : v ∈ Set.Ioo 0 (A / B ^ 2)) : 0 < A / v - B ^ 2 := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ hv.1).2
  simpa only [mul_comm] using (lt_div_iff₀ (by positivity : 0 < B ^ 2)).1 hv.2
theorem gramInverseBranch_hasDerivAt {A B v : ℝ} (hB : 0 < B)
    (hv : v ∈ Set.Ioo 0 (A / B ^ 2)) (right : Bool) :
    HasDerivAt (gramInverseBranch A B right) (gramInverseDerivative A B right v) v := by
  have hinner : HasDerivAt (fun t : ℝ => A / t - B ^ 2) (-A / v ^ 2) v := by
    have hquot : HasDerivAt (fun t : ℝ => A / t) ((0 * v - A * 1) / v ^ 2) v :=
      (hasDerivAt_const v A).div (hasDerivAt_id v) hv.1.ne'
    have hsub : HasDerivAt (fun t : ℝ => A / t - B ^ 2) ((0 * v - A * 1) / v ^ 2) v :=
      hquot.sub_const (B ^ 2)
    simpa only [zero_mul, mul_one, zero_sub] using hsub
  exact (hinner.sqrt (gramRadicand_pos hB hv).ne').const_mul (gramBranchSign right)
theorem gramInverseDerivative_abs {A B v : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hv : v ∈ Set.Ioo 0 (A / B ^ 2)) (right : Bool) :
    |gramInverseDerivative A B right v| =
      (A / v ^ 2) / (2 * Real.sqrt (A / v - B ^ 2)) := by
  have hden : 0 ≤ 2 * Real.sqrt (A / v - B ^ 2) := by positivity
  simp only [gramInverseDerivative, abs_mul (gramBranchSign right), gramBranchSign_abs,
    one_mul, abs_div, abs_neg, abs_of_nonneg hA.le, abs_of_nonneg (sq_nonneg v),
    abs_of_nonneg hden]
theorem gramSecondHeight_inverseBranch {A B v : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hv : v ∈ Set.Ioo 0 (A / B ^ 2)) (right : Bool) :
    gramSecondHeight A B (gramInverseBranch A B right v) = v := by
  have hsq : gramInverseBranch A B right v ^ 2 = A / v - B ^ 2 := by
    rw [gramInverseBranch, mul_pow, gramBranchSign_sq,
      Real.sq_sqrt (gramRadicand_pos hB hv).le, one_mul]
  rw [gramSecondHeight, hsq, sub_add_cancel]
  field_simp [hA.ne', hv.1.ne']
def gramHalfLine (right : Bool) : Set ℝ :=
  if right then Set.Ioi 0 else Set.Iio 0
theorem gramInverseBranch_image {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (right : Bool) :
    gramInverseBranch A B right '' Set.Ioo 0 (A / B ^ 2) = gramHalfLine right := by
  ext ξ
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hp : 0 < Real.sqrt (A / v - B ^ 2) :=
      Real.sqrt_pos.2 (gramRadicand_pos hB hv)
    cases right <;> simp [gramHalfLine, gramInverseBranch, gramBranchSign, hp]
  · intro hξ
    have hξ0 : ξ ≠ 0 := by
      cases right
      · exact (show ξ < 0 by simpa [gramHalfLine] using hξ).ne
      · exact (show 0 < ξ by simpa [gramHalfLine] using hξ).ne'
    have hden : 0 < ξ ^ 2 + B ^ 2 := by positivity
    have hsq : B ^ 2 < ξ ^ 2 + B ^ 2 := lt_add_of_pos_left _ (sq_pos_of_ne_zero hξ0)
    let v := gramSecondHeight A B ξ
    have hv : v ∈ Set.Ioo 0 (A / B ^ 2) := by
      refine ⟨div_pos hA hden, ?_⟩
      unfold v gramSecondHeight
      exact div_lt_div_of_pos_left hA (by positivity) hsq
    have hr : A / v - B ^ 2 = ξ ^ 2 := by
      dsimp [v, gramSecondHeight]
      field_simp [hA.ne', hden.ne']
      <;> ring
    refine ⟨v, hv, ?_⟩
    rw [gramInverseBranch, hr, Real.sqrt_sq_eq_abs]
    cases right
    · have hn : ξ < 0 := by simpa [gramHalfLine] using hξ
      simp [gramBranchSign, abs_of_neg hn]
    · have hp : 0 < ξ := by simpa [gramHalfLine] using hξ
      simp [gramBranchSign, abs_of_pos hp]
theorem gramInverseBranch_injOn {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (right : Bool) :
    Set.InjOn (gramInverseBranch A B right) (Set.Ioo 0 (A / B ^ 2)) := by
  intro v hv w hw heq
  calc
    v = gramSecondHeight A B (gramInverseBranch A B right v) :=
      (gramSecondHeight_inverseBranch hA hB hv right).symm
    _ = gramSecondHeight A B (gramInverseBranch A B right w) :=
      congrArg (gramSecondHeight A B) heq
    _ = w := gramSecondHeight_inverseBranch hA hB hw right
def gramScale (n m c : ℝ) : ℝ :=
  Real.sqrt (n * m) / c
theorem gramScale_sq {n m c : ℝ} (hn : 0 < n) (hm : 0 < m) :
    gramScale n m c ^ 2 = n * m / c ^ 2 := by
  rw [gramScale, div_pow, Real.sq_sqrt (mul_nonneg hn.le hm.le)]
theorem gramRadialRange_top {n m c u : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hc : 0 < c) (hu : 0 < u) :
    (m * u / n) / (c * u / n) ^ 2 = gramScale n m c ^ 2 / u := by
  rw [gramScale_sq hn hm]
  field_simp [hn.ne', hc.ne', hu.ne']
  <;> ring
theorem gramScaledBranch_eq {n m c u v : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (right : Bool) :
    gramInverseBranch (m * u / n) (c * u / n) right v =
      gramBranchSign right * (Real.sqrt (m / n) * Real.sqrt (u / v) *
        Real.sqrt (1 - u * v / gramScale n m c ^ 2)) := by
  have hr : (m * u / n) / v - (c * u / n) ^ 2 =
      (m / n) * (u / v) * (1 - u * v / gramScale n m c ^ 2) := by
    rw [gramScale_sq hn hm]
    field_simp [hn.ne', hm.ne', hc.ne', hv.ne']
    <;> ring
  rw [gramInverseBranch, hr, Real.sqrt_mul (by positivity : 0 ≤ (m / n) * (u / v)),
    Real.sqrt_mul (div_nonneg hm.le hn.le)]
private theorem gramSqrtScale_mul {n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    Real.sqrt (m / n) * Real.sqrt (n * m) = m := by
  rw [← Real.sqrt_mul (div_nonneg hm.le hn.le)]
  have h : (m / n) * (n * m) = m ^ 2 := by
    field_simp [hn.ne']
  rw [h, Real.sqrt_sq hm.le]
private theorem gramSqrtRatio_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    v * Real.sqrt (u / v) = Real.sqrt (u * v) := by
  calc
    _ = Real.sqrt (v ^ 2) * Real.sqrt (u / v) := by rw [Real.sqrt_sq hv.le]
    _ = Real.sqrt (v ^ 2 * (u / v)) := (Real.sqrt_mul (sq_nonneg v) _).symm
    _ = _ := by
      congr 1
      field_simp [hv.ne']
      <;> ring
theorem gramScaledBranch_absDeriv_density {n m c u v : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hu : 0 < u)
    (hv : v ∈ Set.Ioo 0 (gramScale n m c ^ 2 / u)) (right : Bool) :
    (n / (u ^ 2 * Real.sqrt (n * m))) *
       |gramInverseDerivative (m * u / n) (c * u / n) right v| =
      1 / (2 * (u * v) * Real.sqrt (u * v) *
        Real.sqrt (1 - u * v / gramScale n m c ^ 2)) := by
  have hvtop : v ∈ Set.Ioo 0 ((m * u / n) / (c * u / n) ^ 2) := by
    rwa [gramRadialRange_top hn hm hc hu]
  have hv0 := hv.1
  have hT : 0 < gramScale n m c ^ 2 := by rw [gramScale_sq hn hm]; positivity
  have hz : 0 < 1 - u * v / gramScale n m c ^ 2 := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hT).2
    simpa only [mul_comm, one_mul] using (lt_div_iff₀ hu).1 hv.2
  let w := Real.sqrt (1 - u * v / gramScale n m c ^ 2)
  have hw : 0 < w := Real.sqrt_pos.2 hz
  have hρ : 0 < Real.sqrt (u / v) := by positivity
  have hμ : 0 < Real.sqrt (m / n) := by positivity
  have hnm : 0 < Real.sqrt (n * m) := by positivity
  have hr :
      Real.sqrt ((m * u / n) / v - (c * u / n) ^ 2) =
        Real.sqrt (m / n) * Real.sqrt (u / v) * w := by
    simpa only [gramInverseBranch, gramBranchSign, if_true, one_mul, w] using
      gramScaledBranch_eq hn hm hc hu hv0 true
  rw [gramInverseDerivative_abs (by positivity) (by positivity) hvtop, hr,
    ← gramSqrtRatio_mul hu hv0]
  change n / (u ^ 2 * Real.sqrt (n * m)) *
      (((m * u / n) / v ^ 2) / (2 * (Real.sqrt (m / n) * Real.sqrt (u / v) * w))) =
    1 / (2 * (u * v) * (v * Real.sqrt (u / v)) * w)
  calc
    _ = m / (2 * u * v ^ 2 * (Real.sqrt (m / n) * Real.sqrt (n * m)) *
      Real.sqrt (u / v) * w) := by
        field_simp [hn.ne', hu.ne', hv0.ne', hnm.ne', hμ.ne', hρ.ne', hw.ne']
        <;> ring
    _ = _ := by
      rw [gramSqrtScale_mul hn hm]
      field_simp [hm.ne', hu.ne', hv0.ne', hρ.ne', hw.ne']
      <;> ring
end H1Head.BFI
end
end
/- H1ABackGramIntegral -/
section
noncomputable section
open MeasureTheory
namespace H1Head.BFI
theorem gramInverseBranch_integral {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (right : Bool) (g : ℝ → ℂ) :
    (∫ ξ in gramHalfLine right, g ξ) =
      ∫ v in Set.Ioo 0 (A / B ^ 2),
        |gramInverseDerivative A B right v| • g (gramInverseBranch A B right v) := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (f := gramInverseBranch A B right) (f' := gramInverseDerivative A B right)
    measurableSet_Ioo (fun v hv => (gramInverseBranch_hasDerivAt hB hv right).hasDerivWithinAt)
    (gramInverseBranch_injOn hA hB right) g
  rwa [gramInverseBranch_image hA hB right] at h
theorem gramInverseBranch_phase {n m c u v : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hu : 0 < u)
    (hv : v ∈ Set.Ioo 0 (gramScale n m c ^ 2 / u))
    (right : Bool) (ε₁ ε₂ : ℝ) :
    let ξ := gramInverseBranch (m * u / n) (c * u / n) right v
    let D := ξ ^ 2 + (c * u / n) ^ 2
    ξ / c * (ε₁ * n + ε₂ * m / D) =
      gramBranchSign right * (ε₁ * Real.sqrt (u / v) + ε₂ * Real.sqrt (v / u)) *
        Real.sqrt (gramScale n m c ^ 2 - u * v) := by
  let A := m * u / n
  let B := c * u / n
  let ξ := gramInverseBranch A B right v
  let D := ξ ^ 2 + B ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hv' : v ∈ Set.Ioo 0 (A / B ^ 2) := by
    have htop : A / B ^ 2 = gramScale n m c ^ 2 / u :=
      gramRadialRange_top hn hm hc hu
    rwa [htop]
  have hvD : A / D = v := gramSecondHeight_inverseBranch hA hB hv' right
  have hprod : v * D = A := (eq_div_iff hD.ne').1 hvD.symm
  have hmd : m / D = n * v / u := by
    apply (div_eq_iff hD.ne').2
    calc
      m = (n / u) * A := by
        dsimp [A]
        field_simp [hn.ne', hu.ne']
      _ = (n * v / u) * D := by
        rw [← hprod]
        ring
  have hnr : n * Real.sqrt (m / n) = Real.sqrt (n * m) := by
    calc
      _ = Real.sqrt (n ^ 2) * Real.sqrt (m / n) := by rw [Real.sqrt_sq hn.le]
      _ = Real.sqrt (n ^ 2 * (m / n)) := (Real.sqrt_mul (sq_nonneg n) _).symm
      _ = _ := by
        congr 1
        field_simp [hn.ne']
  have ht : 0 < gramScale n m c := by unfold gramScale; positivity
  have htr :
      gramScale n m c * Real.sqrt (1 - u * v / gramScale n m c ^ 2) =
        Real.sqrt (gramScale n m c ^ 2 - u * v) := by
    calc
      _ = Real.sqrt (gramScale n m c ^ 2) *
          Real.sqrt (1 - u * v / gramScale n m c ^ 2) := by rw [Real.sqrt_sq ht.le]
      _ = Real.sqrt (gramScale n m c ^ 2 *
          (1 - u * v / gramScale n m c ^ 2)) :=
        (Real.sqrt_mul (sq_nonneg (gramScale n m c)) _).symm
      _ = _ := by
        congr 1
        field_simp [ht.ne']
        <;> ring
  have hx :
      n * ξ / c = gramBranchSign right * Real.sqrt (u / v) *
        Real.sqrt (gramScale n m c ^ 2 - u * v) := by
    change n * gramInverseBranch (m * u / n) (c * u / n) right v / c = _
    rw [gramScaledBranch_eq hn hm hc hu hv.1 right]
    calc
      _ = gramBranchSign right * Real.sqrt (u / v) *
        ((n * Real.sqrt (m / n)) / c *
          Real.sqrt (1 - u * v / gramScale n m c ^ 2)) := by ring
      _ = _ := by
        rw [hnr]
        exact congrArg (fun t => gramBranchSign right * Real.sqrt (u / v) * t) htr
  have hratio : (v / u) * Real.sqrt (u / v) = Real.sqrt (v / u) := by
    have hroot : 0 ≤ (v / u) * Real.sqrt (u / v) :=
      mul_nonneg (div_nonneg hv.1.le hu.le) (Real.sqrt_nonneg _)
    calc
      _ = Real.sqrt (((v / u) * Real.sqrt (u / v)) ^ 2) := by rw [Real.sqrt_sq hroot]
      _ = _ := by
        congr 1
        rw [mul_pow, Real.sq_sqrt (div_nonneg hu.le hv.1.le)]
        field_simp [hu.ne', hv.1.ne']
        <;> ring
  change ξ / c * (ε₁ * n + ε₂ * m / D) = _
  rw [show ε₂ * m / D = ε₂ * (m / D) by ring, hmd]
  calc
    _ = (n * ξ / c) * (ε₁ + ε₂ * (v / u)) := by ring
    _ = gramBranchSign right *
        (ε₁ * Real.sqrt (u / v) + ε₂ * ((v / u) * Real.sqrt (u / v))) *
        Real.sqrt (gramScale n m c ^ 2 - u * v) := by rw [hx]; ring
    _ = _ := by rw [hratio]
theorem gramOscillation_two_signs (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I) =
      (2 : ℂ) * (Real.cos x : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  ring
theorem gramBranchCharacters_add {n m c u v : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hu : 0 < u)
    (hv : v ∈ Set.Ioo 0 (gramScale n m c ^ 2 / u))
    (ε₁ ε₂ : ℝ) :
    let θ (right : Bool) :=
      let ξ := gramInverseBranch (m * u / n) (c * u / n) right v
      let D := ξ ^ 2 + (c * u / n) ^ 2
      ξ / c * (ε₁ * n + ε₂ * m / D)
    let E (t : ℝ) := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
    E (θ true) + E (θ false) =
      (2 : ℂ) * (Real.cos
        (2 * Real.pi * ((ε₁ * Real.sqrt (u / v) + ε₂ * Real.sqrt (v / u)) *
          Real.sqrt (gramScale n m c ^ 2 - u * v))) : ℂ) := by
  let θ (right : Bool) :=
    let ξ := gramInverseBranch (m * u / n) (c * u / n) right v
    let D := ξ ^ 2 + (c * u / n) ^ 2
    ξ / c * (ε₁ * n + ε₂ * m / D)
  let E (t : ℝ) := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
  let z := (ε₁ * Real.sqrt (u / v) + ε₂ * Real.sqrt (v / u)) *
    Real.sqrt (gramScale n m c ^ 2 - u * v)
  change E (θ true) + E (θ false) = (2 : ℂ) * (Real.cos (2 * Real.pi * z) : ℂ)
  have hp : θ true = z := by
    simpa [θ, z, gramBranchSign] using
      (gramInverseBranch_phase hn hm hc hu hv true ε₁ ε₂)
  have hm' : θ false = -z := by
    calc
      θ false = gramBranchSign false *
          (ε₁ * Real.sqrt (u / v) + ε₂ * Real.sqrt (v / u)) *
          Real.sqrt (gramScale n m c ^ 2 - u * v) :=
        gramInverseBranch_phase hn hm hc hu hv false ε₁ ε₂
      _ = -z := by
        change (-1 : ℝ) * (ε₁ * Real.sqrt (u / v) + ε₂ * Real.sqrt (v / u)) *
          Real.sqrt (gramScale n m c ^ 2 - u * v) = -z
        dsimp [z]
        ring
  rw [hp, hm']
  simpa only [E, mul_neg, Complex.ofReal_neg] using
    (gramOscillation_two_signs (2 * Real.pi * z))
end H1Head.BFI
end
end
/- H1ABackGramCosine -/
section
noncomputable section
open MeasureTheory
namespace H1Head.BFI
def gramUnfoldedPhase (n m c ε₁ ε₂ u ξ : ℝ) : ℝ :=
  ξ / c * (ε₁ * n + ε₂ * m / (ξ ^ 2 + (c * u / n) ^ 2))
def gramFourierCharacter (θ : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)
def gramUnfoldedIntegrand (n m c ε₁ ε₂ : ℝ) (W : ℝ → ℝ → ℂ) (u ξ : ℝ) : ℂ :=
  (n / (u ^ 2 * Real.sqrt (n * m)) : ℝ) •
    (W u (gramSecondHeight (m * u / n) (c * u / n) ξ) *
      gramFourierCharacter (gramUnfoldedPhase n m c ε₁ ε₂ u ξ))
def gramCosineAngle (n m c ε₁ ε₂ u v : ℝ) : ℝ :=
  2 * Real.pi * ((ε₁ * Real.sqrt (u / v) + ε₂ * Real.sqrt (v / u)) *
    Real.sqrt (gramScale n m c ^ 2 - u * v))
def gramCosineIntegrand (n m c ε₁ ε₂ : ℝ) (W : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ :=
  (1 / ((u * v) * Real.sqrt (u * v) *
    Real.sqrt (1 - u * v / gramScale n m c ^ 2)) : ℝ) •
    (W u v * (Real.cos (gramCosineAngle n m c ε₁ ε₂ u v) : ℂ))
theorem gramUnfoldedIntegral_eq_cosine {n m c u : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hu : 0 < u)
    (ε₁ ε₂ : ℝ) (W : ℝ → ℝ → ℂ)
    (hF : Integrable (gramUnfoldedIntegrand n m c ε₁ ε₂ W u)) :
    (∫ ξ : ℝ, gramUnfoldedIntegrand n m c ε₁ ε₂ W u ξ) =
      ∫ v in Set.Ioo 0 (gramScale n m c ^ 2 / u),
        gramCosineIntegrand n m c ε₁ ε₂ W u v := by
  let A := m * u / n
  let B := c * u / n
  let T := gramScale n m c
  let s := Set.Ioo 0 (T ^ 2 / u)
  let f := gramUnfoldedIntegrand n m c ε₁ ε₂ W u
  let F (right : Bool) (v : ℝ) :=
    |gramInverseDerivative A B right v| • f (gramInverseBranch A B right v)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hT : 0 < T := by dsimp [T, gramScale]; positivity
  have htop : A / B ^ 2 = T ^ 2 / u := gramRadialRange_top hn hm hc hu
  have hsplit : (∫ ξ : ℝ, f ξ) =
      (∫ ξ in gramHalfLine true, f ξ) + ∫ ξ in gramHalfLine false, f ξ := by
    have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hF
    rw [Set.compl_Ioi, integral_Iic_eq_integral_Iio] at h
    exact h.symm
  have hbranch (right : Bool) : (∫ ξ in gramHalfLine right, f ξ) = ∫ v in s, F right v := by
    simpa only [htop, F, s] using gramInverseBranch_integral hA hB right f
  have hi (right : Bool) : IntegrableOn (F right) s := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (f := gramInverseBranch A B right) (f' := gramInverseDerivative A B right)
      measurableSet_Ioo (fun v hv => (gramInverseBranch_hasDerivAt hB hv right).hasDerivWithinAt)
      (gramInverseBranch_injOn hA hB right) f
    rw [gramInverseBranch_image hA hB right, htop] at h
    exact h.1 hF.integrableOn
  change (∫ ξ : ℝ, f ξ) = ∫ v in s, gramCosineIntegrand n m c ε₁ ε₂ W u v
  rw [hsplit, hbranch true, hbranch false, ← integral_add (hi true) (hi false)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have hv' : v ∈ Set.Ioo 0 (A / B ^ 2) := by rwa [htop]
  let L := 1 / (2 * (u * v) * Real.sqrt (u * v) * Real.sqrt (1 - u * v / T ^ 2))
  let E (right : Bool) :=
    gramFourierCharacter (gramUnfoldedPhase n m c ε₁ ε₂ u (gramInverseBranch A B right v))
  have hb (right : Bool) : F right v = L • (W u v * E right) := by
    change |gramInverseDerivative A B right v| •
        ((n / (u ^ 2 * Real.sqrt (n * m)) : ℝ) •
          (W u (gramSecondHeight A B (gramInverseBranch A B right v)) * E right)) =
      L • (W u v * E right)
    rw [gramSecondHeight_inverseBranch hA hB hv' right, smul_smul,
      mul_comm |gramInverseDerivative A B right v|]
    exact congrArg (fun sf : ℝ => sf • (W u v * E right))
      (gramScaledBranch_absDeriv_density hn hm hc hu hv right)
  change F true v + F false v = _
  rw [hb true, hb false, ← smul_add, ← mul_add]
  have hchar : E true + E false = (2 : ℂ) *
      (Real.cos (gramCosineAngle n m c ε₁ ε₂ u v) : ℂ) :=
    gramBranchCharacters_add hn hm hc hu hv ε₁ ε₂
  rw [hchar]
  let K := (Real.cos (gramCosineAngle n m c ε₁ ε₂ u v) : ℂ)
  have he : W u v * ((2 : ℂ) * K) = (2 : ℝ) • (W u v * K) := by
    rw [Algebra.smul_def]
    norm_num
    <;> ring
  change L • (W u v * ((2 : ℂ) * K)) = _
  rw [he, smul_smul]
  have hv0 : 0 < v := hv.1
  have hp : 0 < 1 - u * v / T ^ 2 := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (sq_pos_of_pos hT)).2
    simpa only [one_mul, mul_comm u v] using (lt_div_iff₀ hu).1 hv.2
  have hroot : 0 < Real.sqrt (u * v) := by positivity
  have hroot' : 0 < Real.sqrt (1 - u * v / T ^ 2) := Real.sqrt_pos.2 hp
  have hscalar : L * 2 = 1 / ((u * v) * Real.sqrt (u * v) * Real.sqrt (1 - u * v / T ^ 2)) := by
    dsimp [L]
    field_simp [hu.ne', hv0.ne', hroot.ne', hroot'.ne']
    <;> ring
  exact congrArg (fun sf : ℝ => sf • (W u v * K)) hscalar
theorem gramIteratedUnfoldedIntegral_eq_cosine {n m c : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (ε₁ ε₂ : ℝ) (W : ℝ → ℝ → ℂ)
    (hF : ∀ u > 0, Integrable (gramUnfoldedIntegrand n m c ε₁ ε₂ W u)) :
    (∫ u in Set.Ioi 0, ∫ ξ : ℝ, gramUnfoldedIntegrand n m c ε₁ ε₂ W u ξ) =
      ∫ u in Set.Ioi 0, ∫ v in Set.Ioo 0 (gramScale n m c ^ 2 / u),
        gramCosineIntegrand n m c ε₁ ε₂ W u v := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  exact gramUnfoldedIntegral_eq_cosine hn hm hc hu ε₁ ε₂ W (hF u hu)
theorem gramUnfoldedIntegrand_integrable {n m c u δ : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hu : 0 < u) (hδ : 0 < δ)
    (ε₁ ε₂ : ℝ) (W : ℝ → ℝ → ℂ) (hW : Continuous (W u))
    (hWlow : ∀ v < δ, W u v = 0) :
    Integrable (gramUnfoldedIntegrand n m c ε₁ ε₂ W u) := by
  let A := m * u / n
  let B := c * u / n
  let D (ξ : ℝ) := ξ ^ 2 + B ^ 2
  let f := gramUnfoldedIntegrand n m c ε₁ ε₂ W u
  let R := Real.sqrt (A / δ)
  have hB : 0 < B := by dsimp [B]; positivity
  have hD0 (ξ : ℝ) : 0 < D ξ := by dsimp [D]; positivity
  have hD : Continuous D := (continuous_id.pow 2).add continuous_const
  have hquot (k : ℝ) : Continuous (fun ξ => k / D ξ) :=
    continuous_const.div hD (fun ξ => (hD0 ξ).ne')
  have hphase : Continuous (gramUnfoldedPhase n m c ε₁ ε₂ u) :=
    (continuous_id.div_const c).mul (continuous_const.add (hquot (ε₂ * m)))
  have hchar : Continuous gramFourierCharacter := by
    unfold gramFourierCharacter
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hcont : Continuous f :=
    ((hW.comp (hquot A)).mul (hchar.comp hphase)).const_smul (n / (u ^ 2 * Real.sqrt (n * m)))
  refine hcont.integrable_of_hasCompactSupport ?_
  have hsub : Function.support f ⊆ Set.Icc (-R) R := by
    intro ξ hξ
    change f ξ ≠ 0 at hξ
    have hv : δ ≤ A / D ξ := by
      by_contra! hh
      have hheight : gramSecondHeight (m * u / n) (c * u / n) ξ = A / D ξ := rfl
      exact hξ (by simp [f, gramUnfoldedIntegrand, hheight, hWlow _ hh])
    have hsq : ξ ^ 2 ≤ A / δ := by
      apply (le_div_iff₀ hδ).2
      calc
        _ ≤ D ξ * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg B)) hδ.le
        _ = δ * D ξ := mul_comm _ _
        _ ≤ A := (le_div_iff₀ (hD0 ξ)).1 hv
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at h
    exact abs_le.mp h
  change IsCompact (closure (Function.support f))
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
end H1Head.BFI
end
end
/- H1S1InverseOrbitalProfile -/
section
open Function MeasureTheory Real Set Filter Topology
open H1Head.BFI
namespace H1.ShortC2
noncomputable section
def orbitalAngleScale (ε₁ ε₂ w : ℝ) : ℝ := 2*π*(ε₁*w+ε₂*w⁻¹)
def inverseOrbitalProfile (F' B χ : ℝ → ℝ) (ε₁ ε₂ u v : ℝ) : ℂ :=
  if 0 < u ∧ 0 < v then
    let p := u*v
    let w := sqrt (u/v)
    (2*p*sqrt p*B w*χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p:ℝ)
  else 0
theorem inverseOrbitalProfile_zero_of_prod_le {F' B χ : ℝ → ℝ} {a u v : ℝ}
    (hF' : ∀ s ≤ a, F' s = 0) (h : u*v ≤ a) (ε₁ ε₂ : ℝ) :
    inverseOrbitalProfile F' B χ ε₁ ε₂ u v = 0 := by
  unfold inverseOrbitalProfile
  split_ifs <;> simp only [inverseCosineAbel_zero_left h hF',mul_zero,Complex.ofReal_zero]
theorem continuous_inverseOrbitalProfile {F' B χ : ℝ → ℝ}
    (hF' : Continuous F') (hB : Continuous B) (hχ : Continuous χ)
    {a : ℝ} (ha : 0 < a) (hleft : ∀ p ≤ a, F' p = 0) (ε₁ ε₂ : ℝ) :
    Continuous (uncurry (inverseOrbitalProfile F' B χ ε₁ ε₂)) := by
  let P (z : ℝ × ℝ) := z.1*z.2
  let W (z : ℝ × ℝ) := sqrt (z.1/z.2)
  let A (z : ℝ × ℝ) := orbitalAngleScale ε₁ ε₂ (W z)
  let G (z : ℝ × ℝ) := (2*(P z)*sqrt (P z)*B (W z)*χ (P z)*inverseCosineAbel F' (A z) (P z):ℝ)
  have hP : Continuous P := continuous_fst.mul continuous_snd
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : 0 < z.1 ∧ 0 < z.2
  · have hW : ContinuousAt W z := continuous_sqrt.continuousAt.comp
      (continuous_fst.continuousAt.div continuous_snd.continuousAt h.2.ne')
    have hw : W z ≠ 0 := (sqrt_pos.2 (div_pos h.1 h.2)).ne'
    have hA : ContinuousAt A z := (((hW.const_mul ε₁).add ((hW.inv₀ hw).const_mul ε₂)).const_mul _)
    have hb : ContinuousAt (fun z : ℝ × ℝ => inverseCosineAbel F' (A z) (P z)) z :=
      (continuous_inverseCosineAbel hF').continuousAt.comp (hA.prodMk hP.continuousAt)
    have hG : ContinuousAt G z :=
      ((((hP.continuousAt.const_mul 2).mul (continuous_sqrt.continuousAt.comp hP.continuousAt)).mul
        (hB.continuousAt.comp hW)).mul (hχ.continuousAt.comp hP.continuousAt)).mul hb
    refine (Complex.continuous_ofReal.continuousAt.comp (f := G) hG).congr ?_
    have h₁ := continuous_fst.continuousAt (Ioi_mem_nhds h.1)
    have h₂ := continuous_snd.continuousAt (Ioi_mem_nhds h.2)
    filter_upwards [h₁,h₂] with y hy₁ hy₂
    symm
    exact if_pos (show 0 < y.1 ∧ 0 < y.2 from ⟨hy₁,hy₂⟩)
  · have hz : ContinuousAt (fun _ : ℝ × ℝ => (0:ℂ)) z := continuousAt_const
    apply hz.congr
    rcases lt_or_ge z.1 0 with h₁ | h₁
    · filter_upwards [continuous_fst.continuousAt (Iio_mem_nhds h₁)] with y hy
      symm
      exact if_neg (show ¬ (0 < y.1 ∧ 0 < y.2) from fun h => (not_lt_of_gt (show y.1 < 0 from hy)) h.1)
    rcases lt_or_ge z.2 0 with h₂ | h₂
    · filter_upwards [continuous_snd.continuousAt (Iio_mem_nhds h₂)] with y hy
      symm
      exact if_neg (show ¬ (0 < y.1 ∧ 0 < y.2) from fun h => (not_lt_of_gt (show y.2 < 0 from hy)) h.2)
    have he : P z = 0 := by
      rcases le_or_gt z.1 0 with hc | hc
      · change z.1*z.2 = 0
        rw [le_antisymm hc h₁,zero_mul]
      · have hc' : z.2 ≤ 0 := le_of_not_gt fun hc₂ => h ⟨hc,hc₂⟩
        change z.1*z.2 = 0
        rw [le_antisymm hc' h₂,mul_zero]
    have hnear : ∀ᶠ y in 𝓝 z, P y < a := hP.continuousAt (Iio_mem_nhds (he.symm ▸ ha))
    filter_upwards [hnear] with y hy
    exact (inverseOrbitalProfile_zero_of_prod_le hleft hy.le ε₁ ε₂).symm
theorem inverseOrbitalProfile_lower_height {F' B χ : ℝ → ℝ} {a u v : ℝ}
    (ha : 0 < a) (hF' : ∀ s ≤ a, F' s = 0) (hB : ∀ w ∉ Icc (2:ℝ) 3, B w = 0)
    {ε₁ ε₂ : ℝ} (hnz : inverseOrbitalProfile F' B χ ε₁ ε₂ u v ≠ 0) :
    sqrt a/3 ≤ v := by
  have hpos : 0 < u ∧ 0 < v := by by_contra h; exact hnz (if_neg h)
  have hp : a < u*v := by
    by_contra! h
    exact hnz (inverseOrbitalProfile_zero_of_prod_le hF' h ε₁ ε₂)
  let w := sqrt (u/v)
  have hw : 0 < w := sqrt_pos.2 (div_pos hpos.1 hpos.2)
  have hw' : w ∈ Icc (2:ℝ) 3 := by
    by_contra h
    exact hnz (by simp only [inverseOrbitalProfile,if_pos hpos,show sqrt (u/v) = w from rfl,
      hB w h,mul_zero,zero_mul,Complex.ofReal_zero])
  have he : v = sqrt (u*v)/w := by
    apply (sq_eq_sq₀ hpos.2.le (by positivity)).1
    rw [div_pow,sq_sqrt (mul_pos hpos.1 hpos.2).le,show w^2 = u/v from sq_sqrt (div_pos hpos.1 hpos.2).le]
    field_simp [hpos.1.ne',hpos.2.ne']
  rw [he]
  exact (div_le_div_of_nonneg_right (sqrt_le_sqrt hp.le) (by norm_num : (0:ℝ) ≤ 3)).trans
    (div_le_div_of_nonneg_left (sqrt_nonneg _) hw hw'.2)
theorem inverseOrbitalProfile_strip_pointwise {n m c u p : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hu : 0 < u)
    (hp : p ∈ Ioo 0 ((gramScale n m c)^2)) (F' B χ : ℝ → ℝ) (ε₁ ε₂ : ℝ) :
    let T := gramScale n m c
    let w := u/sqrt p
    let A := orbitalAngleScale ε₁ ε₂ w
    u⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ (inverseOrbitalProfile F' B χ ε₁ ε₂) u (p/u) =
      ((2*T*(B w/u)*χ p*inverseCosineAbel F' A p*cosineAbelKernel A (T^2-p):ℝ):ℂ) := by
  let T := gramScale n m c
  let w := u/sqrt p
  let A := orbitalAngleScale ε₁ ε₂ w
  have hT : 0 < T := by dsimp only [T,gramScale]; positivity
  have hRoot : 0 < sqrt p := sqrt_pos.2 hp.1
  have hGap : 0 < sqrt (T^2-p) := sqrt_pos.2 (sub_pos.mpr hp.2)
  have hUV : u*(p/u) = p := by field_simp [hu.ne']
  have hw : sqrt (u/(p/u)) = w := by
    have he : u/(p/u) = u^2/p := by field_simp [hu.ne',hp.1.ne']
    rw [he,sqrt_div (sq_nonneg u),sqrt_sq hu.le]
  have hwi : sqrt ((p/u)/u) = w⁻¹ := by
    rw [div_div,← pow_two,sqrt_div hp.1.le,sqrt_sq hu.le,show w = u/sqrt p from rfl,inv_div]
  have hRad : sqrt (1-p/T^2) = sqrt (T^2-p)/T := by
    rw [show 1-p/T^2 = (T^2-p)/T^2 by field_simp [hT.ne'],
      sqrt_div (sub_nonneg.mpr hp.2.le),sqrt_sq hT.le]
  change _ = ((2*T*(B w/u)*χ p*inverseCosineAbel F' A p*cosineAbelKernel A (T^2-p):ℝ):ℂ)
  rw [gramCosineIntegrand,gramCosineAngle,inverseOrbitalProfile,if_pos ⟨hu,div_pos hp.1 hu⟩,
    hUV,hw,hwi,show gramScale n m c = T from rfl,hRad]
  simp only [Complex.real_smul,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  unfold cosineAbelKernel abelKernel
  rw [show 2*π*((ε₁*w+ε₂*w⁻¹)*sqrt (T^2-p)) = A*sqrt (T^2-p) by
    dsimp only [A,orbitalAngleScale]; ring,
    show orbitalAngleScale ε₁ ε₂ w = A from rfl]
  field_simp [hu.ne',hp.1.ne',hRoot.ne',hGap.ne',hT.ne']
end
end H1.ShortC2
end
/- H1CShortC2GramProduct -/
section
open Function MeasureTheory Set
namespace H1.ShortC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private theorem integral_Ioo_div_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T c : ℝ} (hc : 0 < c) (G : ℝ → E) :
    (∫ v in Ioo 0 (T/c), G v) = ∫ p in Ioo 0 T, c⁻¹ • G (p/c) := by
  have hinj : Injective (fun p : ℝ => p/c) := by
    intro x y hxy
    calc
      x = (x/c)*c := (div_mul_cancel₀ _ hc.ne').symm
      _ = (y/c)*c := congrArg (fun z : ℝ => z*c) hxy
      _ = y := div_mul_cancel₀ _ hc.ne'
  have himage : (fun p : ℝ => p/c) '' Ioo 0 T = Ioo 0 (T/c) := by
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨div_pos hp.1 hc, div_lt_div_of_pos_right hp.2 hc⟩
    · intro hv
      refine ⟨v*c, ⟨mul_pos hv.1 hc, (lt_div_iff₀ hc).1 hv.2⟩, ?_⟩
      exact mul_div_cancel_right₀ _ hc.ne'
  have heq : (fun p : ℝ => p/c) = fun p => c⁻¹*p := by
    funext p
    rw [div_eq_mul_inv, mul_comm]
  have hder : ∀ p ∈ Ioo 0 T,
      HasDerivWithinAt (fun p : ℝ => p/c) c⁻¹ (Ioo 0 T) p := by
    intro p _
    rw [heq]
    exact (hasDerivAt_const_mul (x := p) c⁻¹).hasDerivWithinAt
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder
    hinj.injOn G
  simpa only [himage, abs_of_nonneg (inv_nonneg.2 hc.le)] using hh
private theorem integral_Ioi_mul_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ} (ha : 0 < a) (G : ℝ → E) :
    (∫ u in Ioi 0, G u) = ∫ w in Ioi 0, a • G (a*w) := by
  have himage : (fun w : ℝ => a*w) '' Ioi 0 = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mul_pos ha hw
    · intro hu
      refine ⟨u/a, div_pos hu ha, ?_⟩
      change a*(u/a)=u
      rw [mul_comm a, div_mul_cancel₀ _ ha.ne']
  have hh := integral_image_eq_integral_abs_deriv_smul
    (s := Ioi 0) (f' := fun _ => a) measurableSet_Ioi
    (fun w _ => (hasDerivAt_const_mul (x := w) a).hasDerivWithinAt)
    (fun x _ y _ h => mul_left_cancel₀ ha.ne' h) G
  simpa only [himage, abs_of_pos ha] using hh
theorem integral_radial_product_ratio {T : ℝ} (F : ℝ → ℝ → E)
    (hF : Integrable (uncurry fun u p => u⁻¹ • F u (p/u))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 T)))) :
    (∫ u in Ioi 0, ∫ v in Ioo 0 (T/u), F u v) =
      ∫ p in Ioo 0 T, ∫ w in Ioi 0,
        w⁻¹ • F (Real.sqrt p*w) (Real.sqrt p/w) := by
  calc
    _ = ∫ u in Ioi 0, ∫ p in Ioo 0 T, u⁻¹ • F u (p/u) := by
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu => integral_Ioo_div_scale hu (F u)
    _ = ∫ p in Ioo 0 T, ∫ u in Ioi 0, u⁻¹ • F u (p/u) :=
      integral_integral_swap hF
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
      let a := Real.sqrt p
      have ha : 0 < a := Real.sqrt_pos.2 hp.1
      have he : a*a=p := Real.mul_self_sqrt hp.1.le
      rw [integral_Ioi_mul_scale ha]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hw' : 0 < w := hw
      change a • ((a*w)⁻¹ • F (a*w) (p/(a*w))) = w⁻¹ • F (a*w) (a/w)
      have hscale : a*(a*w)⁻¹=w⁻¹ := by field_simp [ha.ne', hw'.ne']
      have hratio : p/(a*w)=a/w := by
        rw [← he]
        field_simp [ha.ne', hw'.ne']
      rw [smul_smul, hscale, hratio]
end H1.ShortC2
end
/- H1S1InverseOrbitalIntegral -/
section
open Function MeasureTheory Real Set Filter
open H1Head.BFI
namespace H1.ShortC2
noncomputable section
private theorem ae_volume_strip {s : ℝ} :
    ∀ᵐ p ∂(volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) s)),
      p ∈ (Ioi (0:ℝ)) ×ˢ (Ioo (0:ℝ) s) := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioo)).2
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with u hu
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact ⟨hu,hv⟩
theorem integrable_abel_product_domination {s l r C : ℝ} (hs : 0 ≤ s) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) (h : ∀ u ∈ Ioi (0:ℝ), ∀ p ∈ Ioo (0:ℝ) s,
      ‖f (u,p)‖ ≤ ((Icc l r).indicator (fun _ => C) u)*abelKernel (s-p)) :
    Integrable f ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo 0 s))) := by
  have hI : Integrable ((Icc l r).indicator (fun _ => C)) (volume : Measure ℝ) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hA : IntervalIntegrable (fun p => abelKernel (s-p)) volume 0 s := by
    simpa only [sub_self,sub_zero] using ((intervalIntegrable_abelKernel s).comp_sub_left s).symm
  have hA' : Integrable (fun p => abelKernel (s-p)) (volume.restrict (Ioo 0 s)) :=
    hA.1.mono_set Ioo_subset_Ioc_self
  exact ((hI.mono_measure Measure.restrict_le_self).mul_prod hA').mono' hf.aestronglyMeasurable
    (ae_volume_strip.mono fun ⟨u,p⟩ hp => h u hp.1 p hp.2)
private def orbitalCoefficient (F' B χ : ℝ → ℝ) (ε₁ ε₂ w p : ℝ) : ℝ :=
  B w*χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p
private def orbitalRatioIntegrand (F' B χ : ℝ → ℝ) (ε₁ ε₂ s w p : ℝ) : ℝ :=
  (orbitalCoefficient F' B χ ε₁ ε₂ w p/w)*cosineAbelKernel (orbitalAngleScale ε₁ ε₂ w) (s-p)
private theorem measurable_orbitalAngleScale (ε₁ ε₂ : ℝ) : Measurable (orbitalAngleScale ε₁ ε₂) := by
  unfold orbitalAngleScale
  exact measurable_const.mul ((measurable_const.mul measurable_id).add (measurable_const.mul measurable_inv))
private theorem measurable_orbitalCoefficient {F' B χ : ℝ → ℝ}
    (hF' : Continuous F') (hB : Continuous B) (hχ : Continuous χ) (ε₁ ε₂ : ℝ) :
      Measurable (uncurry (orbitalCoefficient F' B χ ε₁ ε₂)) := by
  exact ((hB.measurable.comp measurable_fst).mul (hχ.measurable.comp measurable_snd)).mul
    ((continuous_inverseCosineAbel hF').measurable.comp
      (((measurable_orbitalAngleScale ε₁ ε₂).comp measurable_fst).prodMk measurable_snd))
private theorem measurable_abelKernel_local : Measurable abelKernel := continuous_sqrt.measurable.inv
private theorem norm_cosineAbelKernel_le (A p : ℝ) : ‖cosineAbelKernel A p‖ ≤ abelKernel p := by
  have h₀ : 0 ≤ abelKernel p := inv_nonneg.mpr (sqrt_nonneg _)
  rw [cosineAbelKernel,norm_mul,Real.norm_of_nonneg h₀,Real.norm_eq_abs]
  exact mul_le_of_le_one_right h₀ (abs_cos_le_one _)
private theorem orbitalCoefficient_bound {F' B χ : ℝ → ℝ}
    (hF' : Continuous F') (hB : Continuous B) (hχ : Continuous χ)
    {s : ℝ} (hs : 0 ≤ s) (ε₁ ε₂ : ℝ) :
    ∃ C ≥ 0, ∀ w ∈ Icc (2:ℝ) 3, ∀ p ∈ Icc 0 s,
      ‖orbitalCoefficient F' B χ ε₁ ε₂ w p‖ ≤ C := by
  let w₀ (w : ℝ) := max 1 w
  let A (w : ℝ) := orbitalAngleScale ε₁ ε₂ (w₀ w)
  let f (z : ℝ × ℝ) := B z.1*χ z.2*inverseCosineAbel F' (A z.1) z.2
  have hw₀ : Continuous w₀ := continuous_const.max continuous_id
  have hA : Continuous A := by
    exact ((hw₀.const_mul ε₁).add ((hw₀.inv₀ (fun w =>
      (zero_lt_one.trans_le (le_max_left 1 w)).ne')).const_mul ε₂)).const_mul _
  have hf : Continuous f := ((hB.comp continuous_fst).mul (hχ.comp continuous_snd)).mul
    ((continuous_inverseCosineAbel hF').comp ((hA.comp continuous_fst).prodMk continuous_snd))
  have hs' : IsCompact (Icc (2:ℝ) 3 ×ˢ Icc 0 s) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hs'.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun w hw p hp => ?_⟩
  have he : w₀ w = w := max_eq_right ((by norm_num : (1:ℝ) ≤ 2).trans hw.1)
  exact (show ‖orbitalCoefficient F' B χ ε₁ ε₂ w p‖ ≤ C from
    by simpa only [f,A,he,orbitalCoefficient] using hC (w,p) ⟨hw,hp⟩).trans (le_max_left _ _)
private theorem integrable_orbitalRatioIntegrand {F' B χ : ℝ → ℝ}
    (hF' : Continuous F') (hB : Continuous B) (hχ : Continuous χ)
    (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0) {s : ℝ} (hs : 0 ≤ s) (ε₁ ε₂ : ℝ) :
    Integrable (uncurry (orbitalRatioIntegrand F' B χ ε₁ ε₂ s))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 s))) := by
  obtain ⟨C,hC,hBound⟩ := orbitalCoefficient_bound hF' hB hχ hs ε₁ ε₂
  apply integrable_abel_product_domination hs (C := C) (l := 2) (r := 3)
  · have hA := (measurable_orbitalAngleScale ε₁ ε₂).comp (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
    have hP : Measurable (fun z : ℝ × ℝ => s-z.2) := measurable_const.sub measurable_snd
    exact ((measurable_orbitalCoefficient hF' hB hχ ε₁ ε₂).div measurable_fst).mul
      ((measurable_abelKernel_local.comp hP).mul (continuous_cos.measurable.comp (hA.mul
        (continuous_sqrt.measurable.comp hP))))
  · intro w hw p hp
    by_cases h : w ∈ Icc (2:ℝ) 3
    · rw [indicator_of_mem h]
      change ‖(orbitalCoefficient F' B χ ε₁ ε₂ w p/w)*cosineAbelKernel _ _‖ ≤ _
      rw [norm_mul,norm_div,Real.norm_of_nonneg hw.le]
      have h' : ‖orbitalCoefficient F' B χ ε₁ ε₂ w p‖/w ≤ C :=
        (div_le_self (norm_nonneg _) ((by norm_num : (1:ℝ) ≤ 2).trans h.1)).trans
          (hBound _ h _ ⟨hp.1.le,hp.2.le⟩)
      exact mul_le_mul h' (norm_cosineAbelKernel_le _ _) (norm_nonneg _) hC
    · simp [orbitalRatioIntegrand,orbitalCoefficient,hBs w h,indicator_of_notMem h]
private theorem integrable_inverseOrbital_strip {n m c : ℝ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    {F' B χ : ℝ → ℝ} (hF' : Continuous F') (hB : Continuous B) (hχ : Continuous χ)
    (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0) {a : ℝ} (ha : 0 < a) (hleft : ∀ p ≤ a, F' p = 0)
    (ε₁ ε₂ : ℝ) :
    let T := gramScale n m c
    Integrable (uncurry fun u p => u⁻¹ • gramCosineIntegrand n m c ε₁ ε₂
        (inverseOrbitalProfile F' B χ ε₁ ε₂) u (p/u))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 (T^2)))) := by
  let T := gramScale n m c
  have hT : 0 < T := by dsimp only [T,gramScale]; positivity
  let w (z : ℝ × ℝ) := z.1/sqrt z.2
  let s := T^2
  let A (z : ℝ × ℝ) := orbitalAngleScale ε₁ ε₂ (w z)
  let g (z : ℝ × ℝ) := (2*T/z.1)*orbitalCoefficient F' B χ ε₁ ε₂ (w z) z.2*cosineAbelKernel (A z) (s-z.2)
  obtain ⟨C,hC,hBound⟩ := orbitalCoefficient_bound hF' hB hχ (sq_nonneg T) ε₁ ε₂
  have gInt : Integrable g ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 s))) := by
    apply integrable_abel_product_domination (sq_nonneg T) (C := 2*T/(2*sqrt a)*C)
      (l := 2*sqrt a) (r := 3*sqrt s)
    · have hw : Measurable w := measurable_fst.div (continuous_sqrt.measurable.comp measurable_snd)
      have hA := (measurable_orbitalAngleScale ε₁ ε₂).comp hw
      have hP : Measurable (fun z : ℝ × ℝ => s-z.2) := measurable_const.sub measurable_snd
      exact ((measurable_const.div measurable_fst).mul
        ((measurable_orbitalCoefficient hF' hB hχ ε₁ ε₂).comp (hw.prodMk measurable_snd))).mul
        ((measurable_abelKernel_local.comp hP).mul (continuous_cos.measurable.comp (hA.mul
          (continuous_sqrt.measurable.comp hP))))
    · intro u hu p hp
      have hR : 0 < sqrt p := sqrt_pos.2 hp.1
      have ha' : 0 < sqrt a := sqrt_pos.2 ha
      have hC' : 0 ≤ 2*T/(2*sqrt a)*C := by positivity
      have hInd : 0 ≤ (Icc (2*sqrt a) (3*sqrt s)).indicator (fun _ => (2*T/(2*sqrt a))*C) u :=
        indicator_nonneg (fun _ _ => hC') u
      have hEq : u = w (u,p)*sqrt p := (div_mul_cancel₀ u hR.ne').symm
      by_cases hp' : p ≤ a
      · have h0 (z : ℝ) := inverseCosineAbel_zero_left hp' hleft z
        simp only [g,orbitalCoefficient,h0,mul_zero,zero_mul,norm_zero]
        exact mul_nonneg hInd (inv_nonneg.mpr (sqrt_nonneg _))
      by_cases h : w (u,p) ∈ Icc (2:ℝ) 3
      · have he₁ : 2*sqrt a ≤ u := (mul_le_mul h.1 (sqrt_le_sqrt (le_of_not_ge hp')) ha'.le
          ((by norm_num : (0:ℝ) ≤ 2).trans h.1)).trans_eq hEq.symm
        have he₂ : u ≤ 3*sqrt s := hEq.trans_le (mul_le_mul h.2 (sqrt_le_sqrt hp.2.le) hR.le (by norm_num))
        rw [indicator_of_mem (show u ∈ Icc (2*sqrt a) (3*sqrt s) from ⟨he₁,he₂⟩)]
        change ‖(2*T/u)*orbitalCoefficient F' B χ ε₁ ε₂ (w (u,p)) p*cosineAbelKernel (A (u,p)) (s-p)‖ ≤ _
        rw [norm_mul,norm_mul,Real.norm_of_nonneg (div_nonneg (by positivity : 0 ≤ 2*T) hu.le)]
        have hQ : 2*T/u ≤ 2*T/(2*sqrt a) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) he₁
        exact mul_le_mul (mul_le_mul hQ (hBound _ h _ ⟨hp.1.le,hp.2.le⟩) (norm_nonneg _) (by positivity))
          (norm_cosineAbelKernel_le _ _) (norm_nonneg _) (by positivity)
      · simp only [g,orbitalCoefficient,hBs _ h,zero_mul,mul_zero,norm_zero]
        exact mul_nonneg hInd (inv_nonneg.mpr (sqrt_nonneg _))
  refine (Complex.ofRealCLM.integrable_comp gInt).congr (ae_volume_strip.mono fun ⟨u,p⟩ hp => ?_)
  change ((g (u,p):ℝ):ℂ) =
    u⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ (inverseOrbitalProfile F' B χ ε₁ ε₂) u (p/u)
  rw [inverseOrbitalProfile_strip_pointwise hn hm hc hp.1 hp.2]
  simp only [g,w,A,s,orbitalCoefficient]
  congr 1
  ring
private theorem inverseOrbitalProfile_ratio_pointwise {n m c w p : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hw : 0 < w)
    (hp : p ∈ Ioo 0 ((gramScale n m c)^2)) (F' B χ : ℝ → ℝ) (ε₁ ε₂ : ℝ) :
    let T := gramScale n m c
    w⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ (inverseOrbitalProfile F' B χ ε₁ ε₂) (sqrt p*w) (sqrt p/w) =
      ((2*T*orbitalRatioIntegrand F' B χ ε₁ ε₂ (T^2) w p:ℝ):ℂ) := by
  let T := gramScale n m c
  let r := sqrt p
  have hr : 0 < r := sqrt_pos.2 hp.1
  let u := r*w
  have hu : 0 < u := mul_pos hr hw
  have he : p/u = r/w := by
    rw [← show r^2 = p from sq_sqrt hp.1.le]
    dsimp only [u]
    field_simp [hr.ne',hw.ne']
  have hW : u/r = w := by dsimp only [u]; field_simp [hr.ne']
  have hU : r*u⁻¹ = w⁻¹ := by dsimp only [u]; field_simp [hr.ne',hw.ne']
  change w⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ (inverseOrbitalProfile F' B χ ε₁ ε₂) u (r/w) = _
  rw [← he, ← hU, ← smul_smul, inverseOrbitalProfile_strip_pointwise hn hm hc hu hp]
  change r • (((2*T*(B (u/r)/u)*χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ (u/r)) p*
    cosineAbelKernel (orbitalAngleScale ε₁ ε₂ (u/r)) (T^2-p):ℝ):ℂ)) = _
  rw [hW,Complex.real_smul,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  simp only [orbitalRatioIntegrand,orbitalCoefficient,u]
  field_simp [hr.ne',hw.ne']
  <;> ring
theorem unfoldedGram_inverseOrbital_integrable {n m c : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) {F' B χ : ℝ → ℝ}
    (hF' : Continuous F') (hB : Continuous B) (hχ : Continuous χ) {a : ℝ} (ha : 0 < a)
    (hleft : ∀ p ≤ a, F' p = 0) (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0) (ε₁ ε₂ : ℝ) :
    let W := inverseOrbitalProfile F' B χ ε₁ ε₂
    ∀ u > 0, Integrable (gramUnfoldedIntegrand n m c ε₁ ε₂ W u) := by
  let W := inverseOrbitalProfile F' B χ ε₁ ε₂
  have hW : Continuous (uncurry W) := continuous_inverseOrbitalProfile hF' hB hχ ha hleft ε₁ ε₂
  change ∀ u > 0, Integrable (gramUnfoldedIntegrand n m c ε₁ ε₂ W u)
  intro u hu
  apply gramUnfoldedIntegrand_integrable (δ := sqrt a/3) hn hc hu (div_pos (sqrt_pos.2 ha) (by norm_num))
    ε₁ ε₂ W (hW.comp (continuous_const.prodMk continuous_id))
  intro v hv
  by_contra hnz
  exact (not_le_of_gt hv) (inverseOrbitalProfile_lower_height ha hleft hBs hnz)
theorem unfoldedGram_eq_inverseOrbital_cutoff {n m c : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) {F' B χ : ℝ → ℝ}
    (hF' : Continuous F')
    (hB : Continuous B) (hχ : Continuous χ) {a : ℝ} (ha : 0 < a)
    (hleft : ∀ p ≤ a, F' p = 0) (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0)
    (ε₁ ε₂ : ℝ) :
    let T := gramScale n m c
    (∫ u in Ioi 0, ∫ ξ, gramUnfoldedIntegrand n m c ε₁ ε₂
      (inverseOrbitalProfile F' B χ ε₁ ε₂) u ξ) =
      ((2*T*(∫ w in Ioi (0:ℝ), (B w/w)*(∫ p in (0:ℝ)..(T^2),
        χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p*
          cosineAbelKernel (orbitalAngleScale ε₁ ε₂ w) (T^2-p))):ℝ):ℂ) := by
  let T := gramScale n m c
  have hT : 0 < T := by dsimp only [T,gramScale]; positivity
  let W := inverseOrbitalProfile F' B χ ε₁ ε₂
  let s := T^2
  let I := orbitalRatioIntegrand F' B χ ε₁ ε₂ s
  have hI : Integrable (uncurry I) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 s))) :=
    integrable_orbitalRatioIntegrand hF' hB hχ hBs (sq_nonneg T) ε₁ ε₂
  have hUnfold := unfoldedGram_inverseOrbital_integrable hn hm hc hF' hB hχ ha hleft hBs ε₁ ε₂
  change (∫ u in Ioi 0, ∫ ξ, gramUnfoldedIntegrand n m c ε₁ ε₂ W u ξ) = _
  rw [gramIteratedUnfoldedIntegral_eq_cosine hn hm hc ε₁ ε₂ W hUnfold,
    integral_radial_product_ratio (gramCosineIntegrand n m c ε₁ ε₂ W)
      (integrable_inverseOrbital_strip hn hm hc hF' hB hχ hBs ha hleft ε₁ ε₂)]
  have he :
      (∫ p in Ioo 0 s, ∫ w in Ioi 0,
        w⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ W (sqrt p*w) (sqrt p/w)) =
        ∫ p in Ioo 0 s, ∫ w in Ioi 0, ((2*T*I w p:ℝ):ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro p hp
    apply setIntegral_congr_fun measurableSet_Ioi
    intro w hw
    exact inverseOrbitalProfile_ratio_pointwise hn hm hc hw hp F' B χ ε₁ ε₂
  rw [he]
  simp_rw [integral_complex_ofReal,integral_const_mul]
  have hSwap := integral_integral_swap (f := I) hI
  rw [← hSwap]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w _
  change (∫ p in Ioo 0 s,I w p) = (B w/w)*(∫ p in (0:ℝ)..(T^2),
    χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p*
      cosineAbelKernel (orbitalAngleScale ε₁ ε₂ w) (T^2-p))
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (sq_nonneg T),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  simp only [I,orbitalRatioIntegrand,orbitalCoefficient,s]
  ring
theorem unfoldedGram_eq_inverseOrbital_source {n m c : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) {F F' B χ : ℝ → ℝ}
    (hF : ∀ u, HasDerivAt F (F' u) u) (hF' : Continuous F') (hF₀ : F 0 = 0)
    (hB : Continuous B) (hχ : Continuous χ) {a : ℝ} (ha : 0 < a)
    (hleft : ∀ p ≤ a, F' p = 0) (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0)
    (hBmass : (∫ w in Ioi (0:ℝ), B w/w) = 1)
    (hχ₁ : ∀ p ∈ Ioo 0 ((gramScale n m c)^2), χ p = 1) (ε₁ ε₂ : ℝ) :
    let T := gramScale n m c
    (∫ u in Ioi 0, ∫ ξ, gramUnfoldedIntegrand n m c ε₁ ε₂
      (inverseOrbitalProfile F' B χ ε₁ ε₂) u ξ) = ((2*T*F (T^2):ℝ):ℂ) := by
  let T := gramScale n m c
  have hT : 0 < T := by dsimp only [T,gramScale]; positivity
  dsimp only
  rw [unfoldedGram_eq_inverseOrbital_cutoff hn hm hc hF' hB hχ ha hleft hBs]
  change ((2*T*(∫ w in Ioi (0:ℝ), (B w/w)*(∫ p in (0:ℝ)..(T^2),
    χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p*
      cosineAbelKernel (orbitalAngleScale ε₁ ε₂ w) (T^2-p))):ℝ):ℂ) = ((2*T*F (T^2):ℝ):ℂ)
  have hRec (w : ℝ) : (∫ p in (0:ℝ)..(T^2), χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p*
      cosineAbelKernel (orbitalAngleScale ε₁ ε₂ w) (T^2-p)) = F (T^2) := by
    rw [intervalIntegral.integral_of_le (sq_nonneg T),integral_Ioc_eq_integral_Ioo]
    rw [setIntegral_congr_fun measurableSet_Ioo (fun p hp => by rw [hχ₁ p hp,one_mul]),
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (sq_nonneg T)]
    exact inverseCosineAbel_forward hF hF' hF₀ (fun p hp => hleft p (hp.trans ha.le)) _ (sq_pos_of_pos hT)
  simp_rw [hRec]
  rw [integral_mul_const,hBmass,one_mul]
end
end H1.ShortC2
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff -/
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1S1Poisson -/
section
open Finset
open scoped BigOperators FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Spectrum
noncomputable section
def bfiPoissonWeight (D c : ℝ) (j : ℤ) : ℂ :=
  (D / c) • (𝓕 dyadicCutoffSchwartz) ((D / c) * j)
end
end H1Spectrum
end
/- H1TwoCuspOrbits -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups
namespace H1.ShortC2
noncomputable section
abbrev TwoCuspModulus (r s : ℕ) := {c : ℕ // 0 < c ∧ s ∣ c ∧ r.Coprime c}
instance {r s : ℕ} (c : TwoCuspModulus r s) : NeZero c.val := ⟨c.property.1.ne'⟩
def twoCuspLevelUnit {r s : ℕ} (c : TwoCuspModulus r s) : (ZMod c.val)ˣ :=
  ZMod.unitOfCoprime r c.property.2.2
end
end H1.ShortC2
end
/- H1TwoCuspHorizontal -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane MeasureTheory Set
open H1Head.Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
def twoCuspWidth {r s : ℕ} (c : TwoCuspModulus r s) : ℝ := (c.val:ℝ)*Real.sqrt (r:ℝ)
theorem twoCuspWidth_one_le {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s) :
    1 ≤ twoCuspWidth c := by
  have hc : 1 ≤ (c.val:ℝ) := by exact_mod_cast c.property.1
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hs : 1 ≤ Real.sqrt (r:ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt hr
  exact one_le_mul_of_one_le_of_one_le hc hs
theorem twoCuspWidth_pos {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s) :
    0 < twoCuspWidth c := zero_lt_one.trans_le (twoCuspWidth_one_le hr c)
end
end H1.ShortC2
end
/- H1TwoCuspFiniteGram -/
section
open Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open H1Head.Spectrum
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
def twoCuspModuli (r s C : ℕ) : Finset (TwoCuspModulus r s) := by
  classical
  let t := (Finset.Icc 1 C).filter (fun c => s ∣ c ∧ r.Coprime c)
  let e (c : t) : TwoCuspModulus r s :=
    ⟨c.val, (Finset.mem_Icc.mp (Finset.mem_filter.mp c.property).1).1,
      (Finset.mem_filter.mp c.property).2⟩
  exact t.attach.map ⟨e, fun _ _ h => Subtype.ext (congrArg (fun c : TwoCuspModulus r s => c.val) h)⟩
@[simp]
theorem mem_twoCuspModuli {r s C : ℕ} (c : TwoCuspModulus r s) :
    c ∈ twoCuspModuli r s C ↔ c.val ≤ C := by
  classical
  unfold twoCuspModuli
  rw [Finset.mem_map]
  constructor
  · rintro ⟨c',_,he⟩
    have hc := (Finset.mem_Icc.mp (Finset.mem_filter.mp c'.property).1).2
    exact (congrArg Subtype.val he) ▸ hc
  · intro hc
    let c' : ((Finset.Icc 1 C).filter (fun c => s ∣ c ∧ r.Coprime c)) :=
      ⟨c.val,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.property.1,hc⟩,c.property.2⟩⟩
    exact ⟨c',Finset.mem_attach _ _,Subtype.ext rfl⟩
end
end H1.ShortC2
end
/- H1S1AbelTailCancellation -/
section
open Function Filter MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
private theorem integrable_translated_product {f k d : ℝ → ℝ}
    (hf : Continuous f) (hfi : Integrable f) (hk : Measurable k) (hki : Integrable k)
    (hd : Measurable d) :
    Integrable (fun x : ℝ × ℝ => f x.1*k (x.2+d x.1)) (volume.prod volume) := by
  have hm : Measurable (fun x : ℝ × ℝ => f x.1*k (x.2+d x.1)) :=
    (hf.measurable.comp measurable_fst).mul (hk.comp (measurable_snd.add (hd.comp measurable_fst)))
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  constructor
  · exact Eventually.of_forall fun x => (hki.comp_add_right (d x)).const_mul (f x)
  · have he (x : ℝ) : (∫ y, ‖f x*k (y+d x)‖) = ‖f x‖*(∫ t, ‖k t‖) := by
      simp_rw [norm_mul]
      rw [integral_const_mul,integral_add_right_eq_self (fun t => ‖k t‖) (d x)]
    simp_rw [he]
    exact hfi.norm.mul_const _
private theorem integral_translated_integrationByParts {F F' G G' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : Continuous F')
    (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : Continuous G')
    (ha : F a = 0) (hb : F b = 0)
    (hFs : ∀ x ∉ Icc a b, F x = 0) (hF's : ∀ x ∉ Icc a b, F' x = 0) (u : ℝ) :
    (∫ x, F' x*G (x+u)) = -(∫ x, F x*G' (x+u)) := by
  let W (x : ℝ) := G (x+u)
  let W' (x : ℝ) := G' (x+u)
  have h₁ : Continuous F := continuous_iff_continuousAt.2 (fun x => (hF x).continuousAt)
  have h₂ (x : ℝ) : HasDerivAt W (W' x) x := by
    simpa only [W,W',comp_def,id_eq,mul_one] using (hG (x+u)).comp x ((hasDerivAt_id x).add_const u)
  have h₃ : Continuous W := continuous_iff_continuousAt.2 (fun x => (h₂ x).continuousAt)
  have h₄ : Continuous W' := hG'.comp (continuous_id.add_const _)
  change (∫ x,F' x*W x) = -(∫ x,F x*W' x)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)
    (f := fun x => F' x*W x) (fun x hx => by rw [hF's x hx,zero_mul]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)
    (f := fun x => F x*W' x) (fun x hx => by rw [hFs x hx,zero_mul]),
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hab]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) (u := W) (v := F) (u' := W') (v' := F') h₃.continuousOn h₁.continuousOn
    (fun x _ => h₂ x) (fun x _ => hF x) (h₄.intervalIntegrable a b) (hF'.intervalIntegrable a b)
  simpa only [mul_comm (W _),mul_comm (W' _),ha,hb,mul_zero,zero_mul,sub_zero,zero_sub] using h
theorem radialConvolution_derivative_test_bound {F F' K G G' : ℝ → ℝ} {a b M L : ℝ}
    (hab : a ≤ b) (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : Continuous F')
    (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : Continuous G')
    (ha : F a = 0) (hb : F b = 0)
    (hFs : ∀ x ∉ Icc a b, F x = 0) (hF's : ∀ x ∉ Icc a b, F' x = 0)
    (hK : Measurable K) (hKi : Integrable K)
    (hM : ∀ x, ‖G x‖ ≤ M) (hL : ∀ x, ‖G' x‖ ≤ L) :
    ‖∫ p, radialConvolution F' K p*G p‖ ≤ L*(∫ p, ‖F p‖)*(∫ p, ‖K p‖) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 (fun x => (hF x).continuousAt)
  have hGc : Continuous G := continuous_iff_continuousAt.2 (fun x => (hG x).continuousAt)
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc hFs)
  have hF'i : Integrable F' := hF'.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc hF's)
  let E (p s : ℝ) := F' s*K (p-s)*G p
  let J (s t : ℝ) := F' s*K t*G (s+t)
  have hE : Integrable (uncurry E) (volume.prod volume) := by
    have hbase := integrable_translated_product hF' hF'i hK hKi measurable_neg
    have hweighted := hbase.mul_bdd (hGc.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall (fun x : ℝ × ℝ => hM x.2))
    change Integrable ((fun x : ℝ × ℝ => F' x.1*K (x.2-x.1)*G x.2) ∘ Prod.swap) (volume.prod volume)
    simpa only [sub_eq_add_neg,comp_def] using hweighted.swap
  have hJ : Integrable (uncurry J) (volume.prod volume) := by
    have hi := integrable_translated_product hF' hF'i hK hKi (measurable_const (a := (0:ℝ)))
    simp only [add_zero] at hi
    exact hi.mul_bdd (hGc.measurable.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall (fun x => hM (x.1+x.2)))
  have hSwap : (∫ p, radialConvolution F' K p*G p) = -∫ t, K t*(∫ s, F s*G' (s+t)) := by
    calc
      _ = ∫ p, ∫ s, E p s := by
        simp only [radialConvolution_apply,E,integral_mul_const]
      _ = ∫ s, ∫ p, E p s := integral_integral_swap hE
      _ = ∫ s, ∫ t, J s t := by
        refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
        have he (t : ℝ) : J s t = E (s+t) s := by simp only [E,J,add_sub_cancel_left]
        calc
          _ = ∫ t,E (s+t) s := (integral_add_left_eq_self (fun p => E p s) s).symm
          _ = _ := integral_congr_ae (Eventually.of_forall (fun t => (he t).symm))
      _ = ∫ t, ∫ s, J s t := integral_integral_swap hJ
      _ = _ := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
        have he (s : ℝ) : J s t = K t*(F' s*G (s+t)) := by dsimp only [J]; ring
        simp_rw [he,integral_const_mul,integral_translated_integrationByParts hab hF hF' hG hG' ha hb hFs hF's,
          mul_neg]
  rw [hSwap,norm_neg]
  have hInner (t : ℝ) : ‖∫ s, F s*G' (s+t)‖ ≤ L*∫ s, ‖F s‖ := calc
    _ ≤ ∫ s, ‖F s*G' (s+t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, L*‖F s‖ := integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
      (hFi.norm.const_mul L) (Eventually.of_forall (fun s => by
        change ‖F s*G' (s+t)‖ ≤ L*‖F s‖
        rw [norm_mul,mul_comm L]; exact mul_le_mul_of_nonneg_left (hL _) (norm_nonneg _)))
    _ = _ := integral_const_mul _ _
  calc
    _ ≤ ∫ t, ‖K t*(∫ s, F s*G' (s+t))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (L*(∫ s, ‖F s‖))*‖K t‖ := integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
      (hKi.norm.const_mul _) (Eventually.of_forall (fun t => by
        change ‖K t*(∫ s, F s*G' (s+t))‖ ≤ (L*(∫ s, ‖F s‖))*‖K t‖
        rw [norm_mul,mul_comm (L*(∫ s, ‖F s‖))]; exact mul_le_mul_of_nonneg_left (hInner t) (norm_nonneg _)))
    _ = _ := integral_const_mul _ _
end
end H1.ShortC2
end
/- H1S1AbelTailKernel -/
section
open Function Filter MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
private theorem coshAbelKernel_interval_norm_le (A : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    IntervalIntegrable (coshAbelKernel A) volume 0 S ∧
    (∫ u in (0:ℝ)..S, ‖coshAbelKernel A u‖) ≤ 2*sqrt S*cosh (|A| * sqrt S) := by
  let C := cosh (|A| * sqrt S)
  have hC : 0 ≤ C := (cosh_pos _).le
  have hm : Measurable (coshAbelKernel A) := by
    unfold coshAbelKernel abelKernel
    exact continuous_sqrt.measurable.inv.mul (continuous_cosh.comp (continuous_sqrt.const_mul A)).measurable
  have hbound (u : ℝ) (hu : u ∈ Icc 0 S) : ‖coshAbelKernel A u‖ ≤ C*abelKernel u := by
    have he : cosh (A*sqrt u) ≤ C := by
      apply cosh_le_cosh.mpr
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg u),abs_of_nonneg (by positivity : 0 ≤ |A| * sqrt S)]
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu.2) (abs_nonneg _)
    unfold coshAbelKernel abelKernel
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg u)),
      Real.norm_of_nonneg (cosh_pos _).le,mul_comm C]
    exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (sqrt_nonneg u))
  have hI : IntervalIntegrable (fun u => C*abelKernel u) volume 0 S := (intervalIntegrable_abelKernel S).const_mul C
  have hi : IntervalIntegrable (coshAbelKernel A) volume 0 S := by
    apply hI.mono_fun
    · exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [uIoc_of_le hS] at hu
      change ‖coshAbelKernel A u‖ ≤ ‖C*(sqrt u)⁻¹‖
      rw [Real.norm_of_nonneg (mul_nonneg hC (inv_nonneg.2 (sqrt_nonneg u)))]
      exact hbound u ⟨hu.1.le,hu.2⟩
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ u in (0:ℝ)..S,C*abelKernel u := intervalIntegral.integral_mono_on hS hi.norm hI hbound
    _ = _ := by
      have he : (∫ u in (0:ℝ)..S,abelKernel u) = ∫ u in (0:ℝ)..S,u^(-(1/2:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hS] at hu
        change (sqrt u)⁻¹ = u^(-(1/2:ℝ))
        rw [rpow_neg hu.1,← sqrt_eq_rpow]
      rw [intervalIntegral.integral_const_mul,he,integral_rpow (Or.inl (by norm_num)),
        show -(1/2 : ℝ)+1=1/2 by norm_num,zero_rpow (by norm_num),sub_zero,← sqrt_eq_rpow]
      dsimp only [C]; ring
theorem inverseCosineAbel_cutoff_test_bound {F F' G G' : ℝ → ℝ} {a b S M L : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hS : 0 ≤ S)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : Continuous F')
    (haF : F a = 0) (hbF : F b = 0)
    (hFs : ∀ x ∉ Icc a b, F x = 0) (hF's : ∀ x ∉ Icc a b, F' x = 0)
    (hF'₀ : ∀ x ≤ 0, F' x = 0) (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : Continuous G')
    (hGs : ∀ x > S, G x = 0) (hM : ∀ x, ‖G x‖ ≤ M) (hL : ∀ x, ‖G' x‖ ≤ L)
    (A : ℝ) :
    ‖∫ p, inverseCosineAbel F' A p*G p‖ ≤ L*(∫ p, ‖F p‖)*(2*sqrt S*cosh (|A| * sqrt S)/π) := by
  let K := (Ioc 0 S).indicator (coshAbelKernel A)
  have hK : Measurable K := by
    apply Measurable.indicator _ measurableSet_Ioc
    unfold coshAbelKernel abelKernel
    exact continuous_sqrt.measurable.inv.mul (continuous_cosh.comp (continuous_sqrt.const_mul A)).measurable
  obtain ⟨hKi,hKn⟩ := coshAbelKernel_interval_norm_le A hS
  have hKint : Integrable K := (integrable_indicator_iff measurableSet_Ioc).2 hKi.1
  have hKmass : (∫ p, ‖K p‖) ≤ 2*sqrt S*cosh (|A| * sqrt S) := by
    have he (p : ℝ) : ‖K p‖ = (Ioc 0 S).indicator (fun t => ‖coshAbelKernel A t‖) p := by
      by_cases hp : p ∈ Ioc 0 S <;> simp [K,hp]
    simp_rw [he]
    rwa [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hS]
  have hConv (p : ℝ) (hp : p ≤ S) : radialConvolution F' (coshAbelKernel A) p = radialConvolution F' K p := by
    rw [radialConvolution_apply,radialConvolution_apply]
    refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
    change F' t*coshAbelKernel A (p-t) = F' t*K (p-t)
    by_cases ht : t ∈ Icc a b
    · have hlt : p-t ≤ S := (sub_le_self _ (ha.trans ht.1)).trans hp
      by_cases hz : 0 < p-t
      · rw [show K (p-t) = coshAbelKernel A (p-t) from
          indicator_of_mem (show p-t ∈ Ioc 0 S from ⟨hz,hlt⟩) _]
      · have hzero : coshAbelKernel A (p-t) = 0 := by
          simp [coshAbelKernel,abelKernel,sqrt_eq_zero_of_nonpos (le_of_not_gt hz)]
        rw [hzero,show K (p-t) = 0 from indicator_of_notMem
          (show p-t ∉ Ioc 0 S from fun h => hz h.1) _]
    · rw [hF's t ht,zero_mul,zero_mul]
  have he (p : ℝ) : inverseCosineAbel F' A p*G p = π⁻¹*(radialConvolution F' K p*G p) := by
    by_cases hp : p ≤ S
    · rw [inverseCosineAbel_eq_convolution hF'₀,hConv p hp,mul_assoc]
    · simp [hGs p (lt_of_not_ge hp)]
  simp_rw [he]
  rw [integral_const_mul,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  have h := radialConvolution_derivative_test_bound hab hF hF' hG hG' haF hbF hFs hF's
    hK hKint hM hL
  have hLmass : 0 ≤ L*(∫ p, ‖F p‖) := mul_nonneg ((norm_nonneg _).trans (hL 0))
    (integral_nonneg (fun _ => norm_nonneg _))
  calc
    _ ≤ π⁻¹*(L*(∫ p, ‖F p‖)*(∫ p, ‖K p‖)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ π⁻¹*(L*(∫ p, ‖F p‖)*(2*sqrt S*cosh (|A| * sqrt S))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKmass hLmass) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv]; ring
end
end H1.ShortC2
end
/- H1S1AbelLargeArgument -/
section
open Filter Function MeasureTheory Real Set
open scoped Topology
namespace H1.ShortC2
noncomputable section
private def scaledCosineKernel (A T p : ℝ) : ℝ := T*cosineAbelKernel A (T^2-p)
private def scaledCosineKernelDeriv (A T p : ℝ) : ℝ :=
  let v := T^2-p
  T*(A*sin (A*sqrt v)/(2*v)+cos (A*sqrt v)/(2*v*sqrt v))
private theorem scaledCosineKernel_hasDerivAt {T p : ℝ} (hp : p < T^2) (A : ℝ) :
    HasDerivAt (scaledCosineKernel A T) (scaledCosineKernelDeriv A T p) p := by
  let v := T^2-p
  have hv : 0 < v := sub_pos.2 hp
  let V (x : ℝ) := T^2-x
  have hV : HasDerivAt V (-1) p := (hasDerivAt_id p).const_sub (T^2)
  have hR := hV.sqrt (ne_of_gt hv)
  have hR₀ : sqrt v ≠ 0 := (sqrt_pos.2 hv).ne'
  have hvalue : scaledCosineKernel A T = fun x => T*(cos (A*sqrt (V x))/sqrt (V x)) := by
    funext x
    simp only [V,scaledCosineKernel,cosineAbelKernel,abelKernel,div_eq_mul_inv,mul_comm (cos _)]
  rw [hvalue]
  have h := (((hR.const_mul A).cos).div hR hR₀).const_mul T
  refine h.congr_deriv ?_
  change T*(((-sin (A*sqrt v)*(A*(-1/(2*sqrt v))))*sqrt v-
    cos (A*sqrt v)*(-1/(2*sqrt v)))/(sqrt v)^2) = _
  change _ = T*(A*sin (A*sqrt v)/(2*v)+cos (A*sqrt v)/(2*v*sqrt v))
  rw [sq_sqrt hv.le]
  field_simp [hv.ne',hR₀]
  ring
private theorem scaledCosineKernel_large_bounds {T p S : ℝ} (hT : 1 ≤ T) (hTS : 2*S ≤ T^2)
    (hp : p ≤ S) (A : ℝ) :
    ‖scaledCosineKernel A T p‖ ≤ 2 ∧ ‖scaledCosineKernelDeriv A T p‖ ≤ |A| + 2 := by
  let v := T^2-p
  have hT₀ := zero_lt_one.trans_le hT
  have hv : 0 < v := by dsimp only [v]; linarith only [hTS,hp,sq_pos_of_pos hT₀]
  have hTr : T/2 ≤ sqrt v := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).1
    rw [div_pow,sq_sqrt hv.le]
    dsimp only [v]; linarith only [hTS,hp,sq_nonneg T]
  have hTv : T ≤ 2*v := by
    dsimp only [v]
    nlinarith only [hTS,hp,mul_le_mul_of_nonneg_left hT hT₀.le]
  have hR : 0 < sqrt v := sqrt_pos.2 hv
  have hR₁ : 1/2 ≤ sqrt v := (by linarith only [hT] : 1/2 ≤ T/2).trans hTr
  refine ⟨?_,?_⟩
  · change ‖T*((sqrt v)⁻¹*cos (A*sqrt v))‖ ≤ 2
    rw [norm_mul,norm_mul,Real.norm_of_nonneg hT₀.le,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le),Real.norm_eq_abs]
    calc
      _ ≤ T*((sqrt v)⁻¹*1) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (inv_nonneg.mpr hR.le)) hT₀.le
      _ ≤ _ := by rw [mul_one,← div_eq_mul_inv]; exact (div_le_iff₀ hR).2 (by linarith only [hTr])
  · change ‖T*(A*sin (A*sqrt v)/(2*v)+cos (A*sqrt v)/(2*v*sqrt v))‖ ≤ _
    have hv₂ : 0 < 2*v := by positivity
    have hA : |A*sin (A*sqrt v)/(2*v)| ≤ |A|/(2*v) := by
      rw [abs_div,abs_mul,abs_of_pos hv₂]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)) hv₂.le
    have hC : |cos (A*sqrt v)/(2*v*sqrt v)| ≤ 1/(2*v*sqrt v) := by
      rw [abs_div,abs_of_pos (mul_pos hv₂ hR)]
      exact div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity)
    rw [norm_mul,Real.norm_of_nonneg hT₀.le,Real.norm_eq_abs]
    calc
      _ ≤ T*(|A|/(2*v)+1/(2*v*sqrt v)) := mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add hA hC)) hT₀.le
      _ = (T/(2*v)) * |A| + (T/(2*v))*(1/sqrt v) := by ring
      _ ≤ 1 * |A| + 1*2 := by
        have ht : T/(2*v) ≤ 1 := (div_le_one₀ hv₂).2 hTv
        have hs : 1/sqrt v ≤ 2 := (div_le_iff₀ hR).2 (by linarith only [hR₁])
        exact add_le_add (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
          (mul_le_mul ht hs (by positivity) zero_le_one)
      _ = _ := by ring
theorem inverseCosineAbel_large_argument_le {F F' χ χ' : ℝ → ℝ} {a b S T B₀ B₁ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hS : 0 ≤ S) (hT : 1 ≤ T) (hTS : 2*S ≤ T^2)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : Continuous F') (haF : F a = 0) (hbF : F b = 0)
    (hFs : ∀ x ∉ Icc a b, F x = 0) (hF's : ∀ x ∉ Icc a b, F' x = 0)
    (hF'₀ : ∀ x ≤ 0, F' x = 0)
    (hχ : ∀ p, HasDerivAt χ (χ' p) p) (hχ' : Continuous χ')
    (hχs : ∀ p > S, χ p = 0 ∧ χ' p = 0)
    (hB₀ : ∀ p, ‖χ p‖ ≤ B₀) (hB₁ : ∀ p, ‖χ' p‖ ≤ B₁) (A : ℝ) :
    ‖T*(∫ p in (0:ℝ)..(T^2), χ p*inverseCosineAbel F' A p*cosineAbelKernel A (T^2-p))‖ ≤
      (2*B₁+(|A| + 2)*B₀)*(∫ p, ‖F p‖)*(2*sqrt S*cosh (|A| * sqrt S)/π) := by
  let G (p : ℝ) := χ p*scaledCosineKernel A T p
  let G' (p : ℝ) := χ' p*scaledCosineKernel A T p+χ p*scaledCosineKernelDeriv A T p
  have hχc : Continuous χ := continuous_iff_continuousAt.2 (fun p => (hχ p).continuousAt)
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hsT : S < T^2 := by linarith only [hTS,sq_pos_of_pos hT₀]
  have h0 (p : ℝ) (hp : S < p) : G p = 0 ∧ G' p = 0 := by
    obtain ⟨h₀,h₁⟩ := hχs p hp
    simp only [G,G',h₀,h₁,zero_mul,zero_add,and_self]
  have hG (p : ℝ) : HasDerivAt G (G' p) p := by
    by_cases hp : p < T^2
    · exact (hχ p).mul (scaledCosineKernel_hasDerivAt hp A)
    · have hpos := hsT.trans_le (le_of_not_gt hp)
      have he : G =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
        Filter.mem_of_superset (Ioi_mem_nhds hpos) (fun p hp => (h0 p hp).1)
      rw [(h0 p hpos).2]
      exact (hasDerivAt_const p (0:ℝ)).congr_of_eventuallyEq he
  have hGc : Continuous G' := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : p < T^2
    · have hD : ContinuousAt (fun x : ℝ => T^2-x) p := (continuous_const.sub continuous_id).continuousAt
      have hR : ContinuousAt (fun x : ℝ => sqrt (T^2-x)) p := continuous_sqrt.continuousAt.comp hD
      have hArg : ContinuousAt (fun x : ℝ => A*sqrt (T^2-x)) p := hR.const_mul A
      have hD₀ := sub_pos.2 hp
      have hR₀ := sqrt_pos.2 hD₀
      have hder : ContinuousAt (scaledCosineKernelDeriv A T) p := by
        unfold scaledCosineKernelDeriv
        have h₂ : 2*(T^2-p) ≠ 0 := mul_ne_zero (by norm_num) hD₀.ne'
        exact (((continuous_sin.continuousAt.comp hArg).const_mul A |>.div (hD.const_mul 2)
          h₂).add ((continuous_cos.continuousAt.comp hArg).div
          ((hD.const_mul 2).mul hR) (mul_ne_zero h₂ hR₀.ne'))).const_mul T
      exact (hχ'.continuousAt.mul (scaledCosineKernel_hasDerivAt hp A).continuousAt).add
        (hχc.continuousAt.mul hder)
    · have hpos := hsT.trans_le (le_of_not_gt hp)
      have he : G' =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
        Filter.mem_of_superset (Ioi_mem_nhds hpos) (fun p hp => (h0 p hp).2)
      exact continuousAt_const.congr he.symm
  have hM (p : ℝ) : ‖G p‖ ≤ 2*B₀ := by
    by_cases hp : p ≤ S
    · dsimp only [G]
      rw [norm_mul,mul_comm 2]
      exact mul_le_mul (hB₀ p) (scaledCosineKernel_large_bounds hT hTS hp A).1 (norm_nonneg _) ((norm_nonneg _).trans (hB₀ p))
    · rw [(h0 p (lt_of_not_ge hp)).1,norm_zero]
      exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (hB₀ p))
  have hL (p : ℝ) : ‖G' p‖ ≤ 2*B₁+(|A| + 2)*B₀ := by
    by_cases hp : p ≤ S
    · obtain ⟨h₁,h₂⟩ := scaledCosineKernel_large_bounds hT hTS hp A
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      rw [mul_comm 2 B₁,mul_comm (|A| + 2) B₀]
      exact add_le_add (mul_le_mul (hB₁ p) h₁ (norm_nonneg _) ((norm_nonneg _).trans (hB₁ p)))
        (mul_le_mul (hB₀ p) h₂ (norm_nonneg _) ((norm_nonneg _).trans (hB₀ p)))
    · rw [(h0 p (lt_of_not_ge hp)).2,norm_zero]
      have : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ p)
      have : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ p)
      positivity
  have hMass := inverseCosineAbel_cutoff_test_bound ha hab hS hF hF' haF hbF hFs hF's hF'₀ hG hGc
    (fun p hp => (h0 p hp).1) hM hL A
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (0:ℝ) (T^2))
    (f := fun p => inverseCosineAbel F' A p*G p) (fun p hp => by
      by_cases h : p ≤ 0
      · rw [inverseCosineAbel_zero_left h hF'₀,zero_mul]
      · rw [(h0 p (hsT.trans (lt_of_not_ge fun h' => hp ⟨lt_of_not_ge h,h'⟩))).1,mul_zero]),
    ← intervalIntegral.integral_of_le (sq_nonneg T)] at hMass
  refine le_trans (le_of_eq (congrArg norm ?_)) hMass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  dsimp only [G,scaledCosineKernel]
  ring
end
end H1.ShortC2
end
/- H1S1AbelTruncatedTail -/
section
open Filter Function MeasureTheory Real Set
open scoped Topology ContDiff
namespace H1.ShortC2
noncomputable section
private def smallProductCutoff (p : ℝ) : ℝ := smoothTransition (2-4*p)
private theorem smallProductCutoff_smooth : ContDiff ℝ ∞ smallProductCutoff :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
private theorem smallProductCutoff_deriv_continuous : Continuous (deriv smallProductCutoff) :=
  (smallProductCutoff_smooth.of_le (show (1:ℕ∞ω) ≤ ∞ from
    WithTop.coe_le_coe.2 (show (1:ℕ∞) ≤ ⊤ from le_top))).continuous_deriv_one
private theorem smallProductCutoff_one {p : ℝ} (hp : p ≤ 1/4) : smallProductCutoff p = 1 :=
  smoothTransition.one_of_one_le (by linarith only [hp])
private theorem smallProductCutoff_zero {p : ℝ} (hp : 1/2 ≤ p) : smallProductCutoff p = 0 :=
  smoothTransition.zero_of_nonpos (by linarith only [hp])
private theorem smallProductCutoff_deriv_zero {p : ℝ} (hp : (1/2:ℝ) < p) : deriv smallProductCutoff p = 0 := by
  have h : smallProductCutoff =ᶠ[𝓝 p] (fun _ => 0) :=
    Filter.mem_of_superset (Ioi_mem_nhds hp) (fun _ ht => smallProductCutoff_zero (show (1/2:ℝ) < _ from ht).le)
  rw [h.deriv_eq,deriv_const]
private theorem smallProductCutoff_deriv_bounded : ∃ L ≥ 0, ∀ p, ‖deriv smallProductCutoff p‖ ≤ L := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (smallProductCutoff_deriv_continuous.continuousOn (s := Icc (1/4:ℝ) (1/2)))
  refine ⟨max 0 L,le_max_left _ _,fun p => ?_⟩
  rcases lt_or_ge p (1/4) with h | h
  · have he : smallProductCutoff =ᶠ[𝓝 p] (fun _ => 1) :=
      Filter.mem_of_superset (Iio_mem_nhds h) (fun q hq => smallProductCutoff_one (show q < (1/4:ℝ) from hq).le)
    rw [he.deriv_eq,deriv_const,norm_zero]
    exact le_max_left _ _
  · rcases le_or_gt p (1/2) with h' | h'
    · exact (hL p ⟨h,h'⟩).trans (le_max_right _ _)
    · rw [smallProductCutoff_deriv_zero h',norm_zero]
      exact le_max_left _ _
private theorem cosineAbelKernel_norm_le (A p : ℝ) : ‖cosineAbelKernel A p‖ ≤ abelKernel p := by
  rw [cosineAbelKernel,abelKernel,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (sqrt_nonneg _)) (abs_cos_le_one _)
private theorem shiftedAbelKernel_intervalIntegrable (v a b : ℝ) :
    IntervalIntegrable (fun p => abelKernel (v-p)) volume a b := by
  have h := ((intervalIntegrable_abelKernel (v-b)).symm.trans (intervalIntegrable_abelKernel (v-a))).comp_sub_left v
  simpa only [sub_sub_cancel] using h.symm
private theorem weighted_cosineAbelKernel_integrable {G : ℝ → ℝ} (hG : Continuous G) (A T : ℝ)
    {u v : ℝ} : IntervalIntegrable (fun p => G p*cosineAbelKernel A (T^2-p)) volume u v := by
  have hI := shiftedAbelKernel_intervalIntegrable (T^2) u v
  have hJ : IntervalIntegrable (fun p => cosineAbelKernel A (T^2-p)) volume u v := by
    apply hI.mono_fun
    · exact ((continuous_sqrt.measurable.inv.mul (continuous_cos.measurable.comp
        (continuous_sqrt.const_mul A).measurable)).comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
    · exact Eventually.of_forall (fun p => (cosineAbelKernel_norm_le A (T^2-p)).trans
        (le_abs_self (abelKernel (T^2-p))))
  simpa only [mul_comm] using hJ.mul_continuousOn hG.continuousOn
private theorem scaled_integral_cosineAbelKernel_le {G : ℝ → ℝ} (hG : Continuous G)
    (A : ℝ) {T S M : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hGs : ∀ p > S, G p = 0) (hGm : ∀ p, ‖G p‖ ≤ M) :
    ‖T*(∫ p in (0:ℝ)..(T^2), G p*cosineAbelKernel A (T^2-p))‖ ≤ 2*S*M := by
  let Z := min S (T^2)
  let f (p : ℝ) := G p*cosineAbelKernel A (T^2-p)
  have hZ : 0 ≤ Z := le_min hS (sq_nonneg T)
  have hZT : Z ≤ T^2 := min_le_right _ _
  have hf (u v : ℝ) : IntervalIntegrable f volume u v := weighted_cosineAbelKernel_integrable hG A T
  have hz : (∫ p in Z..(T^2), f p) = 0 := by
    rw [intervalIntegral.integral_of_le hZT]
    calc
      _ = ∫ p in Ioc Z (T^2),(0:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro p hp
        have hp' : S < p := lt_of_not_ge (fun h => (not_lt_of_ge (le_min h hp.2)) hp.1)
        simp only [f,hGs p hp',zero_mul]
      _ = 0 := by simp
  change ‖T*(∫ p in (0:ℝ)..(T^2),f p)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 Z) (hf Z (T^2)),hz,add_zero,
    norm_mul,Real.norm_of_nonneg hT]
  have hK := shiftedAbelKernel_intervalIntegrable (T^2) 0 Z
  have hKn : (∫ p in (0:ℝ)..Z,abelKernel (T^2-p)) = 2*(T-sqrt (T^2-Z)) := by
    rw [intervalIntegral.integral_comp_sub_left,sub_zero]
    have he : (∫ p in (T^2-Z)..(T^2),abelKernel p) = ∫ p in (T^2-Z)..(T^2),p^(-(1/2:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro p hp
      have hp₀ := (sub_nonneg.2 hZT).trans (uIcc_of_le (sub_le_self _ hZ) ▸ hp).1
      change (sqrt p)⁻¹ = p^(-(1/2:ℝ))
      rw [rpow_neg hp₀,← sqrt_eq_rpow]
    rw [he,integral_rpow (Or.inl (by norm_num)),show -(1/2:ℝ)+1=1/2 by norm_num,
      ← sqrt_eq_rpow,← sqrt_eq_rpow,sqrt_sq hT]
    ring
  have hr := sqrt_nonneg (T^2-Z)
  have hTr : 0 ≤ T-sqrt (T^2-Z) := sub_nonneg.2 (by
    have h := sqrt_le_sqrt (sub_le_self (T^2) hZ)
    rwa [sqrt_sq hT] at h)
  have hScale : T*(T-sqrt (T^2-Z)) ≤ S := by
    have h := sq_sqrt (sub_nonneg.2 hZT)
    nlinarith only [h,mul_nonneg hr hTr,show Z ≤ S from min_le_left _ _]
  calc
    _ ≤ T*(∫ p in (0:ℝ)..Z, ‖f p‖) := mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm hZ) hT
    _ ≤ T*(∫ p in (0:ℝ)..Z, M*abelKernel (T^2-p)) := by
      apply mul_le_mul_of_nonneg_left _ hT
      apply intervalIntegral.integral_mono_on hZ (hf _ _).norm (hK.const_mul M)
      intro p _
      exact (norm_mul _ _).le.trans (mul_le_mul (hGm p) (cosineAbelKernel_norm_le A (T^2-p)) (norm_nonneg _) hM)
    _ = 2*M*(T*(T-sqrt (T^2-Z))) := by rw [intervalIntegral.integral_const_mul,hKn]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hScale (by positivity : 0 ≤ 2*M)).trans_eq (by ring)
theorem inverseCosineAbel_truncated_tail_le {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {F F' χ : ℝ → ℝ} {a b T A : ℝ} (ha : 0 < a) (hab : a ≤ b)
      (hb : b ≤ 1/8) (hT : 1 ≤ T) (hA : |A| ≤ M)
      (hF : ∀ p, HasDerivAt F (F' p) p) (hF' : Continuous F')
      (haF : F a = 0) (hbF : F b = 0) (hs : ∀ p ∉ Icc a b, F p = 0 ∧ F' p = 0)
      (hχ : Continuous χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
      (hχa : ∀ p ≤ 1, χ p = 1) (hχb : ∀ p > 2, χ p = 0),
      ‖T*(∫ p in (0:ℝ)..(T^2), χ p*inverseCosineAbel F' A p*cosineAbelKernel A (T^2-p))‖ ≤
        C*(∫ p in a..b, |F p|) := by
  obtain ⟨L,hL,hLd⟩ := smallProductCutoff_deriv_bounded
  let C₁ := (2*L+(M+2))*(2*sqrt (1/2)*cosh (M*sqrt (1/2))/π)
  let C₂ := 16*((M*sqrt 2+1)*cosh (M*sqrt 2))/π
  refine ⟨C₁+4*C₂,by dsimp only [C₁,C₂]; positivity,?_⟩
  intro F F' χ a b T A ha hab hb hT hA hF hF' haF hbF hs hχ hχ₀ hχ₁ hχa hχb
  let θ := smallProductCutoff
  let W := ∫ p in a..b, |F p|
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _)
  have hθ₀ (p : ℝ) : 0 ≤ θ p := smoothTransition.nonneg _
  have hθ₁ (p : ℝ) : θ p ≤ 1 := smoothTransition.le_one _
  have hW' : (∫ p, ‖F p‖) = W := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b) (f := fun p => ‖F p‖)
      (fun p hp => by rw [(hs p hp).1,norm_zero]),integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
    simp only [W,Real.norm_eq_abs]
  have hT₂ : 2*(1/2:ℝ) ≤ T^2 := by nlinarith only [hT,sq_nonneg (T-1)]
  have hmain := inverseCosineAbel_large_argument_le ha.le hab (by norm_num : (0:ℝ) ≤ 1/2) hT hT₂
    hF hF' haF hbF (fun p hp => (hs p hp).1) (fun p hp => (hs p hp).2)
    (fun p hp => (hs p (fun h => not_le_of_gt (hp.trans_lt ha) h.1)).2)
    (χ := θ) (fun p => (smallProductCutoff_smooth.differentiable (by simp) p).hasDerivAt)
    smallProductCutoff_deriv_continuous
    (fun p hp => ⟨smallProductCutoff_zero hp.le,smallProductCutoff_deriv_zero hp⟩)
    (fun p => by rw [Real.norm_of_nonneg (hθ₀ p)]; exact hθ₁ p) hLd A
  have hmain' : ‖T*(∫ p in (0:ℝ)..(T^2), θ p*inverseCosineAbel F' A p*cosineAbelKernel A (T^2-p))‖ ≤ C₁*W := by
    rw [hW',mul_one] at hmain
    refine hmain.trans ?_
    have hc : cosh (|A| * sqrt (1/2)) ≤ cosh (M*sqrt (1/2)) := by
      apply cosh_le_cosh.mpr
      rw [abs_mul,abs_mul,abs_abs,abs_of_nonneg hM,abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right hA (sqrt_nonneg _)
    dsimp only [C₁]
    calc
      _ ≤ (2*L+(M+2))*W*(2*sqrt (1/2)*cosh (M*sqrt (1/2))/π) := by gcongr
      _ = _ := by ring
  let K := inverseCosineAbel F' A
  let G (p : ℝ) := (χ p-θ p)*K p
  have hK : Continuous K := (continuous_inverseCosineAbel hF').comp (continuous_const.prodMk continuous_id)
  have hG : Continuous G := (hχ.sub smallProductCutoff_smooth.continuous).mul hK
  have hsG (p : ℝ) (hp : 2 < p) : G p = 0 := by
    change (χ p-smallProductCutoff p)*K p = 0
    rw [hχb p hp,smallProductCutoff_zero (p := p) (by linarith only [hp]),sub_self,zero_mul]
  have hGb (p : ℝ) : ‖G p‖ ≤ C₂*W := by
    by_cases h₀ : p ≤ 1/4
    · simp only [G,θ,hχa p (h₀.trans (by norm_num)),smallProductCutoff_one h₀,sub_self,zero_mul,norm_zero]
      dsimp only [C₂]; positivity
    by_cases h₁ : p ≤ 2
    · have hp : 0 < p := (by norm_num : (0:ℝ) < 1/4).trans (lt_of_not_ge h₀)
      have hpr : 1/2 ≤ sqrt p := by
        rw [← show sqrt (1/4:ℝ) = 1/2 by norm_num]
        exact sqrt_le_sqrt (le_of_not_ge h₀)
      have hden : 1/8 ≤ p*sqrt p := by nlinarith only [mul_le_mul (le_of_not_ge h₀) hpr (by norm_num) hp.le]
      have hFar := inverseCosineAbel_far_bound ha hab (by linarith only [hb,lt_of_not_ge h₀] : 2*b ≤ p)
        h₁ hF hF' haF hbF (fun p hp => (hs p hp).2) hA
      have hχθ : |χ p-θ p| ≤ 1 := abs_le.2 ⟨by linarith only [hχ₀ p,hθ₁ p],by linarith only [hχ₁ p,hθ₀ p]⟩
      rw [show G p = _ from rfl,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (abs_nonneg _) hχθ).trans (hFar.trans ?_)
      apply mul_le_mul_of_nonneg_right _ hW
      dsimp only [C₂]
      rw [show π*p*sqrt p = π*(p*sqrt p) by ring,show 16*((M*sqrt 2+1)*cosh (M*sqrt 2))/π =
        (2*((M*sqrt 2+1)*cosh (M*sqrt 2)))/(π*(1/8)) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hden Real.pi_pos.le)
    · rw [hsG p (lt_of_not_ge h₁),norm_zero]
      dsimp only [C₂]; positivity
  have he : (∫ p in (0:ℝ)..(T^2),χ p*K p*cosineAbelKernel A (T^2-p)) =
      (∫ p in (0:ℝ)..(T^2), θ p*K p*cosineAbelKernel A (T^2-p))+
      (∫ p in (0:ℝ)..(T^2), G p*cosineAbelKernel A (T^2-p)) := by
    have hθK : Continuous (fun p => θ p*K p) := smallProductCutoff_smooth.continuous.mul hK
    rw [← intervalIntegral.integral_add (weighted_cosineAbelKernel_integrable hθK A T)
      (weighted_cosineAbelKernel_integrable hG A T)]
    apply intervalIntegral.integral_congr
    intro p _
    dsimp only [G]; ring
  change ‖T*(∫ p in (0:ℝ)..(T^2),χ p*K p*cosineAbelKernel A (T^2-p))‖ ≤ _
  rw [he,mul_add]
  exact (norm_add_le _ _).trans ((add_le_add hmain' (scaled_integral_cosineAbelKernel_le hG A
    (zero_le_one.trans hT) (by norm_num : (0:ℝ) ≤ 2) (by dsimp only [C₂]; positivity) hsG hGb)).trans_eq (by ring))
end
end H1.ShortC2
end
/- H1S1OrbitalTail -/
section
open Filter MeasureTheory Real Set
open H1Head.BFI
namespace H1.ShortC2
noncomputable section
private theorem integrable_ratio_weight {B : ℝ → ℝ} (hB : Continuous B)
    (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0) : IntegrableOn (fun w => B w/w) (Ioi (0:ℝ)) := by
  have h : ContinuousOn (fun w => B w/w) (Icc (2:ℝ) 3) :=
    hB.continuousOn.div continuous_id.continuousOn (fun w hw =>
      ((by norm_num : 0 < (2:ℝ)).trans_le hw.1).ne')
  have hI : IntegrableOn (fun w => B w/w) (Icc (2:ℝ) 3) := h.integrableOn_compact isCompact_Icc
  have hJ := (integrable_indicator_iff measurableSet_Icc).2 hI
  have he : (Icc (2:ℝ) 3).indicator (fun w => B w/w) = (fun w => B w/w) := by
    funext w
    by_cases hw : w ∈ Icc (2:ℝ) 3
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw,hBs w hw,zero_div]
  rw [he] at hJ
  exact hJ.integrableOn
private theorem orbitalAngleScale_abs_le {ε₁ ε₂ w : ℝ} (h₁ : |ε₁| ≤ 1) (h₂ : |ε₂| ≤ 1)
    (hw : w ∈ Icc (2:ℝ) 3) : |orbitalAngleScale ε₁ ε₂ w| ≤ 8*π := by
  have hw₀ := (by norm_num : (0:ℝ) < 2).trans_le hw.1
  have hwi : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ((by norm_num : (1:ℝ) ≤ 2).trans hw.1)
  rw [orbitalAngleScale,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π)]
  calc
    _ ≤ (2*π)*(|ε₁*w|+|ε₂*w⁻¹|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ (2*π)*(3+1) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hw₀.le,abs_of_nonneg (inv_nonneg.2 hw₀.le)]
      exact mul_le_mul_of_nonneg_left (add_le_add (by simpa only [one_mul] using
        (mul_le_mul h₁ hw.2 hw₀.le (by norm_num))) (by simpa only [one_mul] using
        (mul_le_mul h₂ hwi (inv_nonneg.2 hw₀.le) zero_le_one))) (by positivity)
    _ = _ := by ring
theorem unfoldedGram_inverseOrbital_error_le :
    ∃ C ≥ 0, ∀ {n m c : ℝ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
      {F F' B χ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/8)
      (hF : ∀ p, HasDerivAt F (F' p) p) (hF' : Continuous F') (haF : F a = 0) (hbF : F b = 0)
      (hs : ∀ p ∉ Icc a b, F p = 0 ∧ F' p = 0)
      (hB : Continuous B) (hB₀ : ∀ w, 0 ≤ B w) (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0)
      (hBmass : (∫ w in Ioi (0:ℝ), B w/w) = 1)
      (hχ : Continuous χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
      (hχa : ∀ p ≤ 1, χ p = 1) (hχb : ∀ p > 2, χ p = 0)
      {ε₁ ε₂ : ℝ} (h₁ : |ε₁| ≤ 1) (h₂ : |ε₂| ≤ 1),
      let T := gramScale n m c
      let G := ∫ u in Ioi (0:ℝ), ∫ ξ, gramUnfoldedIntegrand n m c ε₁ ε₂
        (inverseOrbitalProfile F' B χ ε₁ ε₂) u ξ
      ‖G-((2*T*F (T^2):ℝ):ℂ)‖ ≤ if T ≤ 1 then 0 else C*(∫ p in a..b, |F p|) := by
  obtain ⟨K,hK,hTail⟩ := inverseCosineAbel_truncated_tail_le (M := 8*π) (by positivity)
  refine ⟨2*K,by positivity,?_⟩
  intro n m c hn hm hc F F' B χ a b ha hab hb hF hF' haF hbF hs hB hB₀ hBs hBmass hχ hχ₀ hχ₁ hχa hχb ε₁ ε₂ h₁ h₂
  let T := gramScale n m c
  have hT : 0 < T := by dsimp only [T,gramScale]; positivity
  let G := ∫ u in Ioi (0:ℝ), ∫ ξ, gramUnfoldedIntegrand n m c ε₁ ε₂ (inverseOrbitalProfile F' B χ ε₁ ε₂) u ξ
  change ‖G-((2*T*F (T^2):ℝ):ℂ)‖ ≤ if T ≤ 1 then 0 else _
  have hleft (p : ℝ) (hp : p ≤ a/2) : F' p = 0 := (hs p (fun h =>
    (not_le_of_gt (hp.trans_lt (half_lt_self ha))) h.1)).2
  by_cases hT₁ : T ≤ 1
  · rw [if_pos hT₁,show G = ((2*T*F (T^2):ℝ):ℂ) from
      unfoldedGram_eq_inverseOrbital_source hn hm hc hF hF'
        (hs 0 (fun h => ha.not_ge h.1)).1 hB hχ (half_pos ha) hleft hBs hBmass
        (fun p hp => hχa p (hp.2.le.trans (by nlinarith only [hT₁,mul_le_mul_of_nonneg_left hT₁ hT.le]))) ε₁ ε₂,
      sub_self,norm_zero]
  have hT' : 1 < T := lt_of_not_ge hT₁
  have hFzero : F (T^2) = 0 := (hs _ (fun h => by nlinarith only [h.2,hb,hT',sq_nonneg (T-1)])).1
  rw [if_neg hT₁,hFzero,mul_zero,Complex.ofReal_zero,sub_zero]
  let W := ∫ p in a..b, |F p|
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _)
  let I (w : ℝ) := ∫ p in (0:ℝ)..(T^2),χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p*
    cosineAbelKernel (orbitalAngleScale ε₁ ε₂ w) (T^2-p)
  let f (w : ℝ) := (B w/w)*(T*I w)
  have hOut : G = ((2*(∫ w in Ioi (0:ℝ), f w):ℝ):ℂ) := by
    rw [show G = ((2*T*(∫ w in Ioi (0:ℝ), (B w/w)*I w):ℝ):ℂ) from
      unfoldedGram_eq_inverseOrbital_cutoff hn hm hc hF' hB hχ (half_pos ha) hleft hBs ε₁ ε₂]
    congr 1
    rw [mul_assoc,← integral_const_mul]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro w _
    dsimp only [f]; ring
  rw [hOut,Complex.norm_real,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hPoint (w : ℝ) (hw : w ∈ Ioi (0:ℝ)) : ‖f w‖ ≤ (K*W)*(B w/w) := by
    have hbw : 0 ≤ B w/w := div_nonneg (hB₀ w) hw.le
    by_cases hw' : w ∈ Icc (2:ℝ) 3
    · have ht := hTail ha hab hb hT'.le (orbitalAngleScale_abs_le h₁ h₂ hw') hF hF' haF hbF hs
        hχ hχ₀ hχ₁ hχa hχb
      rw [show f w = _ from rfl,norm_mul,Real.norm_of_nonneg hbw,mul_comm (K*W)]
      exact mul_le_mul_of_nonneg_left ht hbw
    · simp only [f,hBs w hw',zero_div,zero_mul,norm_zero,mul_zero,le_rfl]
  have hi := (integrable_ratio_weight hB hBs).const_mul (K*W)
  have h : ‖∫ w in Ioi (0:ℝ), f w‖ ≤ K*W := calc
    _ ≤ ∫ w in Ioi (0:ℝ), ‖f w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w in Ioi (0:ℝ), (K*W)*(B w/w) := integral_mono_of_nonneg
      (Eventually.of_forall (fun w => norm_nonneg (f w))) hi
      ((ae_restrict_mem measurableSet_Ioi).mono hPoint)
    _ = _ := by rw [integral_const_mul,hBmass,mul_one]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by dsimp only [W]; ring)
end
end H1.ShortC2
end
/- H1S1InverseAbelFamily -/
section
open Function MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
theorem contDiffOn_inverseCosineAbel_family {k : ℕ} {U : Set H} (hU : IsOpen U)
    {F : H → ℝ → ℝ} (hF : ContDiffOn ℝ (k+1:ℕ) (uncurry F) (U ×ˢ univ)) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ => inverseCosineAbel (F z.1) z.2.1 z.2.2)
      (U ×ˢ ((univ : Set ℝ) ×ˢ Ioi 0)) := by
  let V : Set (H × ℝ × ℝ) := U ×ˢ ((univ : Set ℝ) ×ˢ Ioi 0)
  let S := V ×ˢ (univ : Set ℝ)
  have hV : IsOpen V := hU.prod (isOpen_univ.prod isOpen_Ioi)
  let p (z : (H × ℝ × ℝ) × ℝ) := z.1.2.2
  let A (z : (H × ℝ × ℝ) × ℝ) := z.1.2.1
  have hp : ContDiff ℝ (k+1:ℕ) p := by dsimp only [p]; fun_prop
  have hA : ContDiff ℝ (k+1:ℕ) A := by dsimp only [A]; fun_prop
  have hP₀ (z : (H × ℝ × ℝ) × ℝ) (hz : z ∈ S) : 0 < p z := hz.1.2.2
  have hR : ContDiffOn ℝ (k+1:ℕ) (fun z => sqrt (p z)) S := hp.contDiffOn.sqrt (fun z hz => (hP₀ z hz).ne')
  let f (z : (H × ℝ × ℝ) × ℝ) := (z.1.1,p z*(1-z.2^2))
  have hf : ContDiff ℝ (k+1:ℕ) f := by dsimp only [f,p]; fun_prop
  have hMap : MapsTo f S (U ×ˢ univ) := by
    intro z hz
    exact ⟨hz.1.1,mem_univ _⟩
  have hFc := hF.comp hf.contDiffOn hMap
  let G (z : (H × ℝ × ℝ) × ℝ) := F z.1.1 (p z*(1-z.2^2))*cosh (A z*sqrt (p z)*z.2)
  have hG : ContDiffOn ℝ (k+1:ℕ) G S := hFc.mul ((hA.contDiffOn.mul hR).mul contDiff_snd.contDiffOn).cosh
  have hI := contDiffOn_parameter_interval k (a := 0) (b := 1) hV (hV.prod isOpen_univ)
    (fun _ hz => ⟨hz.1,mem_univ _⟩) hG
  have hRad : ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ => sqrt z.2.2) V :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.sqrt (fun z hz => (show 0 < z.2.2 from hz.2.2).ne')
  exact ((contDiff_const.contDiffOn.mul hRad).div_const π).mul hI
theorem contDiffOn_farAbelProfile_family {k : ℕ} {U : Set H} (hU : IsOpen U)
    {F : H → ℝ → ℝ} (hF : ContDiffOn ℝ (k+1:ℕ) (uncurry F) (U ×ˢ univ))
    {a b : ℝ} (hab : a ≤ b) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ × ℝ => farAbelProfile (F z.1) a b z.2.1 z.2.2.1 z.2.2.2)
      {z | z.1 ∈ U ∧ z.2.1*a < z.2.2.2 ∧ z.2.1*b < z.2.2.2} := by
  let V : Set (H × ℝ × ℝ × ℝ) := {z | z.1 ∈ U ∧ z.2.1*a < z.2.2.2 ∧ z.2.1*b < z.2.2.2}
  have hθ : Continuous (fun z : H × ℝ × ℝ × ℝ => z.2.1) := continuous_fst.comp continuous_snd
  have hp : Continuous (fun z : H × ℝ × ℝ × ℝ => z.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hV : IsOpen V := (hU.preimage continuous_fst).inter ((isOpen_lt (hθ.mul continuous_const) hp).inter
    (isOpen_lt (hθ.mul continuous_const) hp))
  let p (z : (H × ℝ × ℝ × ℝ) × ℝ) := z.1.2.2.2-z.1.2.1*z.2
  let A (z : (H × ℝ × ℝ × ℝ) × ℝ) := z.1.2.2.1
  let S := (V ×ˢ (univ : Set ℝ)) ∩ {z | 0 < p z}
  have hp' : ContDiff ℝ (k+1:ℕ) p := by dsimp only [p]; fun_prop
  have hA : ContDiff ℝ (k+1:ℕ) A := by dsimp only [A]; fun_prop
  have hS : IsOpen S := (hV.prod isOpen_univ).inter (isOpen_lt continuous_const hp'.continuous)
  have hbox : V ×ˢ uIcc a b ⊆ S := by
    intro z hz
    refine ⟨⟨hz.1,mem_univ _⟩,?_⟩
    have ht := uIcc_of_le hab ▸ hz.2
    change 0 < p z
    rcases le_total 0 z.1.2.1 with h | h
    · exact sub_pos.2 ((mul_le_mul_of_nonneg_left ht.2 h).trans_lt hz.1.2.2)
    · exact sub_pos.2 ((mul_le_mul_of_nonpos_left ht.1 h).trans_lt hz.1.2.1)
  have hP₀ (z : (H × ℝ × ℝ × ℝ) × ℝ) (hz : z ∈ S) : 0 < p z := hz.2
  let f (z : (H × ℝ × ℝ × ℝ) × ℝ) := (z.1.1,z.2)
  have hf : ContDiff ℝ (k+1:ℕ) f := by dsimp only [f]; fun_prop
  have hMap : MapsTo f S (U ×ˢ univ) := by
    intro z hz
    exact ⟨hz.1.1.1,mem_univ _⟩
  have hFc := hF.comp hf.contDiffOn hMap
  have hR : ContDiffOn ℝ (k+1:ℕ) (fun z => sqrt (p z)) S := hp'.contDiffOn.sqrt (fun z hz => (hP₀ z hz).ne')
  have hAR := hA.contDiffOn.mul hR
  let G (z : (H × ℝ × ℝ × ℝ) × ℝ) := F z.1.1 z.2*coshAbelKernelDerivative (A z) (p z)
  have hG : ContDiffOn ℝ (k+1:ℕ) G S := by
    unfold G coshAbelKernelDerivative
    exact hFc.mul (((hAR.mul hAR.sinh).sub hAR.cosh).div
      ((contDiff_const.contDiffOn.mul hp'.contDiffOn).mul hR)
      (fun z hz => mul_ne_zero (mul_ne_zero (by norm_num) (hP₀ z hz).ne') (sqrt_pos.2 (hP₀ z hz)).ne'))
  exact contDiff_const.contDiffOn.mul (contDiffOn_parameter_interval k hV hS hbox hG)
end
end H1.ShortC2
end
/- H1S1AbelFamilyDerivative -/
section
open Function Set
namespace H1.ShortC2
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
theorem contDiffOn_abelSource_deriv {k : ℕ} {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ}
    (hF : ContDiffOn ℝ (k+1:ℕ) (uncurry F) (U ×ˢ univ)) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ => deriv (F z.1) z.2) (U ×ˢ univ) := by
  let S := U ×ˢ (univ : Set ℝ)
  have hS : IsOpen S := hU.prod isOpen_univ
  let e := ContinuousLinearMap.apply ℝ ℝ ((0:H), (1:ℝ))
  have h := e.contDiff.comp_contDiffOn (hF.fderiv_of_isOpen hS (by rw [Nat.cast_add,Nat.cast_one]))
  refine h.congr ?_
  intro z hz
  let i := ContinuousLinearMap.inr ℝ H ℝ
  have hi : HasDerivAt (fun t : ℝ => (z.1,t)) ((0:H),(1:ℝ)) z.2 := by
    have h := ((i.hasFDerivAt (x := z.2)).add_const (z.1,0)).hasDerivAt
    simpa only [i,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero] using h
  have hDiff : DifferentiableAt ℝ (uncurry F) z :=
    (hF.differentiableOn (by positivity) z hz).differentiableAt (hS.mem_nhds hz)
  have hDer := hDiff.hasFDerivAt.comp_hasDerivAt z.2 hi
  exact hDer.deriv
theorem contDiffOn_inverseCosineAbel_deriv_family {k : ℕ} {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ}
    (hF : ContDiffOn ℝ (k+2:ℕ) (uncurry F) (U ×ˢ univ)) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ => inverseCosineAbel (deriv (F z.1)) z.2.1 z.2.2)
      (U ×ˢ ((univ : Set ℝ) ×ˢ Ioi 0)) :=
  contDiffOn_inverseCosineAbel_family (k := k) (F := fun z => deriv (F z)) hU
    (contDiffOn_abelSource_deriv (k := k+1) hU hF)
end
end H1.ShortC2
end
/- H1S1OrbitalNormalized -/
section
open Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def farOrbitalProfile (F B χ : ℝ → ℝ) (a b ε₁ ε₂ t θ u v : ℝ) : ℝ :=
  let p := u*v
  let w := sqrt (u/v)
  2*p*sqrt p*B w*χ (t^2*p)*farAbelProfile F a b θ (orbitalAngleScale ε₁ ε₂ w*t) p
theorem inverseOrbitalProfile_on_far_scale {F F' B χ : ℝ → ℝ} {a b X t u v : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hX : 0 < X) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hp : (X/t)^2*b < u*v) (hF : ∀ p, HasDerivAt F (F' p) p) (hF' : Continuous F')
    (haF : F a = 0) (hbF : F b = 0) (hs : ∀ p ∉ Icc a b, F' p = 0) (ε₁ ε₂ : ℝ) :
    inverseOrbitalProfile (scaledAbelSourceDeriv F' X) B χ ε₁ ε₂ (t*u) (t*v) =
      ((X*farOrbitalProfile F B χ a b ε₁ ε₂ t ((X/t)^2) u v:ℝ):ℂ) := by
  rw [inverseOrbitalProfile,if_pos ⟨mul_pos ht hu,mul_pos ht hv⟩]
  change ((2*((t*u)*(t*v))*sqrt ((t*u)*(t*v))*B (sqrt ((t*u)/(t*v)))*χ ((t*u)*(t*v))*
    inverseCosineAbel (scaledAbelSourceDeriv F' X) (orbitalAngleScale ε₁ ε₂ (sqrt ((t*u)/(t*v))))
      ((t*u)*(t*v)):ℝ):ℂ) = _
  rw [show (t*u)*(t*v) = t^2*(u*v) by ring,show (t*u)/(t*v)=u/v by field_simp [ht.ne',hv.ne'],
    sqrt_mul (sq_nonneg t),sqrt_sq ht.le,inverseCosineAbel_on_far_scale ha hab hX ht hp hF hF' haF hbF hs]
  congr 1
  dsimp only [farOrbitalProfile]
  field_simp [ht.ne']
  <;> ring
theorem inverseOrbitalProfile_on_source_scale {X u v : ℝ}
    (hX : 0 < X) (hu : 0 < u) (hv : 0 < v) (F' B χ : ℝ → ℝ) (ε₁ ε₂ : ℝ) :
    let p := u*v
    let w := sqrt (u/v)
    inverseOrbitalProfile (scaledAbelSourceDeriv F' X) B χ ε₁ ε₂ (X*u) (X*v) =
      ((X*(2*p*sqrt p*B w*χ (X^2*p)*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w*X) p):ℝ):ℂ) := by
  dsimp only
  rw [inverseOrbitalProfile,if_pos ⟨mul_pos hX hu,mul_pos hX hv⟩]
  change ((2*((X*u)*(X*v))*sqrt ((X*u)*(X*v))*B (sqrt ((X*u)/(X*v)))*χ ((X*u)*(X*v))*
    inverseCosineAbel (scaledAbelSourceDeriv F' X) (orbitalAngleScale ε₁ ε₂ (sqrt ((X*u)/(X*v))))
      ((X*u)*(X*v)):ℝ):ℂ) = _
  rw [show (X*u)*(X*v) = X^2*(u*v) by ring,show (X*u)/(X*v)=u/v by field_simp [hX.ne',hv.ne'],
    sqrt_mul (sq_nonneg X),sqrt_sq hX.le,inverseCosineAbel_on_source_scale hX]
  congr 1
  field_simp [hX.ne']
  <;> ring
end
end H1.ShortC2
end
/- H1S1InverseOrbitalFamily -/
section
open Function Real Set
namespace H1.ShortC2
noncomputable section
private def normalizedOrbitalFactor (B χ : ℝ → ℝ) (t u v : ℝ) : ℝ :=
  2*(u*v)*sqrt (u*v)*B (sqrt (u/v))*χ (t^2*(u*v))
private theorem contDiffOn_normalizedOrbitalCoordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {S : Set E} {t u v : E → ℝ} {B χ : ℝ → ℝ} (hB : ContDiff ℝ (k:ℕ) B) (hχ : ContDiff ℝ (k:ℕ) χ)
    (ht : ContDiffOn ℝ (k:ℕ) t S) (hu : ContDiffOn ℝ (k:ℕ) u S) (hv : ContDiffOn ℝ (k:ℕ) v S)
    (hp : ∀ q ∈ S, 0 < u q ∧ 0 < v q) (e₁ e₂ : ℝ) :
    ContDiffOn ℝ (k:ℕ) (fun z => normalizedOrbitalFactor B χ (t z) (u z) (v z)) S ∧
    ContDiffOn ℝ (k:ℕ) (fun z => orbitalAngleScale e₁ e₂ (sqrt (u z/v z))*t z) S := by
  let w (z : E) := sqrt (u z/v z)
  have hw : ContDiffOn ℝ (k:ℕ) w S := (hu.div hv (fun z hz => (hp z hz).2.ne')).sqrt
    (fun z hz => (div_pos (hp z hz).1 (hp z hz).2).ne')
  have hw₀ (z : E) (hz : z ∈ S) : 0 < w z := sqrt_pos.2 (div_pos (hp z hz).1 (hp z hz).2)
  have hRoot : ContDiffOn ℝ (k:ℕ) (fun z => sqrt (u z*v z)) S := (hu.mul hv).sqrt
    (fun z hz => (mul_pos (hp z hz).1 (hp z hz).2).ne')
  refine ⟨?_,?_⟩
  · exact ((((contDiff_const.contDiffOn.mul (hu.mul hv)).mul hRoot).mul (hB.comp_contDiffOn hw)).mul
      (hχ.comp_contDiffOn ((ht.pow 2).mul (hu.mul hv))))
  · unfold orbitalAngleScale
    exact (contDiff_const.contDiffOn.mul ((contDiff_const.contDiffOn.mul hw).add
      (contDiff_const.contDiffOn.mul (hw.inv (fun z hz => (hw₀ z hz).ne'))))).mul ht
def nearOrbitalProfile (F' B χ : ℝ → ℝ) (e₁ e₂ t u v : ℝ) : ℝ :=
  normalizedOrbitalFactor B χ t u v * inverseCosineAbel F' (orbitalAngleScale e₁ e₂ (sqrt (u/v))*t) (u*v)
theorem inverseOrbitalProfile_on_near_family {X u v : ℝ}
    (hX : 0 < X) (hu : 0 < u) (hv : 0 < v) (F' B χ : ℝ → ℝ) (e₁ e₂ : ℝ) :
    inverseOrbitalProfile (scaledAbelSourceDeriv F' X) B χ e₁ e₂ (X*u) (X*v) =
      ((X*nearOrbitalProfile F' B χ e₁ e₂ X u v:ℝ):ℂ) :=
  inverseOrbitalProfile_on_source_scale hX hu hv F' B χ e₁ e₂
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
theorem contDiffOn_nearOrbitalProfile_family {k : ℕ} {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ}
    (hF : ContDiffOn ℝ (k+2:ℕ) (uncurry F) (U ×ˢ univ)) {B χ : ℝ → ℝ}
    (hB : ContDiff ℝ (k:ℕ) B) (hχ : ContDiff ℝ (k:ℕ) χ) (e₁ e₂ : ℝ) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ × ℝ => nearOrbitalProfile (deriv (F z.1)) B χ e₁ e₂
      z.2.1 z.2.2.1 z.2.2.2) {z | z.1 ∈ U ∧ 0 < z.2.2.1 ∧ 0 < z.2.2.2} := by
  let S : Set (H × ℝ × ℝ × ℝ) := {z | z.1 ∈ U ∧ 0 < z.2.2.1 ∧ 0 < z.2.2.2}
  let t (z : H × ℝ × ℝ × ℝ) := z.2.1
  let u (z : H × ℝ × ℝ × ℝ) := z.2.2.1
  let v (z : H × ℝ × ℝ × ℝ) := z.2.2.2
  have ht : ContDiff ℝ (k:ℕ) t := by dsimp only [t]; fun_prop
  have hu : ContDiff ℝ (k:ℕ) u := by dsimp only [u]; fun_prop
  have hv : ContDiff ℝ (k:ℕ) v := by dsimp only [v]; fun_prop
  have hp (z : H × ℝ × ℝ × ℝ) (hz : z ∈ S) : 0 < u z ∧ 0 < v z := hz.2
  obtain ⟨hPref,hAngle⟩ := contDiffOn_normalizedOrbitalCoordinates hB hχ ht.contDiffOn hu.contDiffOn hv.contDiffOn hp e₁ e₂
  have hI := contDiffOn_inverseCosineAbel_deriv_family (k := k) hU hF
  have hMap : MapsTo (fun z : H × ℝ × ℝ × ℝ => (z.1,orbitalAngleScale e₁ e₂ (sqrt (u z/v z))*t z,u z*v z))
      S (U ×ˢ ((univ : Set ℝ) ×ˢ Ioi 0)) := by
    intro z hz
    exact ⟨hz.1,mem_univ _,mul_pos (hp z hz).1 (hp z hz).2⟩
  exact hPref.mul (hI.comp (contDiff_fst.contDiffOn.prodMk (hAngle.prodMk (hu.mul hv).contDiffOn)) hMap)
theorem contDiffOn_farOrbitalProfile_family {k : ℕ} {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ}
    (hF : ContDiffOn ℝ (k+1:ℕ) (uncurry F) (U ×ˢ univ)) {a b : ℝ} (hab : a ≤ b) {B χ : ℝ → ℝ}
    (hB : ContDiff ℝ (k:ℕ) B) (hχ : ContDiff ℝ (k:ℕ) χ) (e₁ e₂ : ℝ) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ × ℝ × ℝ => farOrbitalProfile (F z.1) B χ a b e₁ e₂
      z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      {z | z.1 ∈ U ∧ 0 < z.2.2.2.1 ∧ 0 < z.2.2.2.2 ∧
        z.2.2.1*a < z.2.2.2.1*z.2.2.2.2 ∧ z.2.2.1*b < z.2.2.2.1*z.2.2.2.2} := by
  let t (z : H × ℝ × ℝ × ℝ × ℝ) := z.2.1
  let θ (z : H × ℝ × ℝ × ℝ × ℝ) := z.2.2.1
  let u (z : H × ℝ × ℝ × ℝ × ℝ) := z.2.2.2.1
  let v (z : H × ℝ × ℝ × ℝ × ℝ) := z.2.2.2.2
  let S : Set (H × ℝ × ℝ × ℝ × ℝ) := {z | z.1 ∈ U ∧ 0 < u z ∧ 0 < v z ∧ θ z*a < u z*v z ∧ θ z*b < u z*v z}
  have ht : ContDiff ℝ (k:ℕ) t := by dsimp only [t]; fun_prop
  have hθ : ContDiff ℝ (k:ℕ) θ := by dsimp only [θ]; fun_prop
  have hu : ContDiff ℝ (k:ℕ) u := by dsimp only [u]; fun_prop
  have hv : ContDiff ℝ (k:ℕ) v := by dsimp only [v]; fun_prop
  have hp (z : H × ℝ × ℝ × ℝ × ℝ) (hz : z ∈ S) : 0 < u z ∧ 0 < v z := ⟨hz.2.1,hz.2.2.1⟩
  obtain ⟨hPref,hAngle⟩ := contDiffOn_normalizedOrbitalCoordinates hB hχ ht.contDiffOn hu.contDiffOn hv.contDiffOn hp e₁ e₂
  have hI := contDiffOn_farAbelProfile_family (k := k) hU hF hab
  have hMap : MapsTo (fun z : H × ℝ × ℝ × ℝ × ℝ => (z.1,θ z,orbitalAngleScale e₁ e₂ (sqrt (u z/v z))*t z,u z*v z)) S
      {z | z.1 ∈ U ∧ z.2.1*a < z.2.2.2 ∧ z.2.1*b < z.2.2.2} := by
    intro z hz
    exact ⟨hz.1,hz.2.2.2⟩
  exact hPref.mul (hI.comp (contDiff_fst.contDiffOn.prodMk (hθ.contDiffOn.prodMk
    (hAngle.prodMk (hu.mul hv).contDiffOn))) hMap)
end
end H1.ShortC2
end
/- H1S1LogRadialTests -/
section
open Filter Function MeasureTheory Real Set
open H1.ShortC2 H1Head.Spectrum
open scoped ContDiff
open scoped ENNReal
namespace H1Spectrum
noncomputable section
private def unitLogWindow (x : ℝ) : ℝ := smoothTransition x * smoothTransition (1-x)
private theorem unitLogWindow_smooth : ContDiff ℝ ∞ unitLogWindow :=
  smoothTransition.contDiff.mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
private def unitLogWindowMass : ℝ := ∫ x in (0:ℝ)..1, unitLogWindow x
private theorem unitLogWindowMass_pos : 0 < unitLogWindowMass :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (unitLogWindow_smooth.continuous.intervalIntegrable _ _)
    (fun _ hx => mul_pos (smoothTransition.pos_of_pos hx.1) (smoothTransition.pos_of_pos (sub_pos.mpr hx.2)))
    zero_lt_one
def normalizedLogWindow (L δ x : ℝ) : ℝ := unitLogWindow ((x-L)/δ)/(unitLogWindowMass*δ)
theorem normalizedLogWindow_smooth (L δ : ℝ) : ContDiff ℝ ∞ (normalizedLogWindow L δ) :=
  (unitLogWindow_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)).div_const _
theorem normalizedLogWindow_support {L δ : ℝ} (hδ : 0 < δ) :
    support (normalizedLogWindow L δ) ⊆ Ioo L (L+δ) := by
  intro x hx
  apply mem_Ioo.mpr
  change normalizedLogWindow L δ x ≠ 0 at hx
  constructor
  · by_contra! he
    exact hx (by simp [normalizedLogWindow,unitLogWindow,
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hδ.le)])
  · by_contra! he
    have ht : 1 ≤ (x-L)/δ := (le_div_iff₀ hδ).2 (by linarith)
    exact hx (by simp [normalizedLogWindow,unitLogWindow,
      smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)])
theorem normalizedLogWindow_nonneg {L δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ normalizedLogWindow L δ x :=
  div_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    (mul_nonneg unitLogWindowMass_pos.le hδ.le)
theorem normalizedLogWindow_mass {L δ : ℝ} (hδ : 0 < δ) :
    (∫ x in L..(L+δ), normalizedLogWindow L δ x) = 1 := by
  simp only [normalizedLogWindow,sub_div,intervalIntegral.integral_div]
  rw [intervalIntegral.integral_comp_div_sub _ hδ.ne',sub_self,
    show (L+δ)/δ-L/δ = 1 by field_simp [hδ.ne']; ring]
  change (δ*unitLogWindowMass)/(unitLogWindowMass*δ) = 1
  field_simp [hδ.ne',unitLogWindowMass_pos.ne']
end
end H1Spectrum
end
/- H1S1SwapCutoffs -/
section
open Function MeasureTheory Real Set H1Spectrum
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def swapAbelRatio (w : ℝ) : ℝ := w*normalizedLogWindow 2 1 w
private theorem swapAbelRatio_window_zero {w : ℝ} (hw : w ∉ Icc (2:ℝ) 3) : normalizedLogWindow 2 1 w = 0 := by
  apply notMem_support.mp
  intro hn
  have h := normalizedLogWindow_support (L := 2) zero_lt_one hn
  exact hw ⟨h.1.le,by simpa only [show (2:ℝ)+1 = 3 by norm_num] using h.2.le⟩
theorem swapAbelRatio_smooth : ContDiff ℝ ∞ swapAbelRatio := contDiff_id.mul (normalizedLogWindow_smooth 2 1)
theorem swapAbelRatio_nonneg (w : ℝ) : 0 ≤ swapAbelRatio w := by
  by_cases h : w ∈ Icc (2:ℝ) 3
  · exact mul_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans h.1) (normalizedLogWindow_nonneg zero_lt_one w)
  · simp only [swapAbelRatio,swapAbelRatio_window_zero h,mul_zero,le_rfl]
theorem swapAbelRatio_zero {w : ℝ} (hw : w ∉ Icc (2:ℝ) 3) : swapAbelRatio w = 0 := by
  simp only [swapAbelRatio,swapAbelRatio_window_zero hw,mul_zero]
theorem swapAbelRatio_mass : (∫ w in Ioi (0:ℝ), swapAbelRatio w/w) = 1 := by
  calc
    _ = ∫ w in Ioi (0:ℝ), normalizedLogWindow 2 1 w := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro w hw
      dsimp only [swapAbelRatio]
      field_simp [(show 0 < w from hw).ne']
    _ = ∫ w in Icc (2:ℝ) 3, normalizedLogWindow 2 1 w :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun _ hw => (by norm_num : (0:ℝ) < 2).trans_le hw.1)
        (fun _ hw => swapAbelRatio_window_zero hw.2)
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (2:ℝ) ≤ 3)]
      simpa only [show (2:ℝ)+1 = 3 by norm_num] using normalizedLogWindow_mass (L := 2) zero_lt_one
def swapAbelProductCutoff (p : ℝ) : ℝ := smoothTransition (2-p)
theorem swapAbelProductCutoff_smooth : ContDiff ℝ ∞ swapAbelProductCutoff :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
theorem swapAbelProductCutoff_mem (p : ℝ) : swapAbelProductCutoff p ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
theorem swapAbelProductCutoff_one {p : ℝ} (hp : p ≤ 1) : swapAbelProductCutoff p = 1 :=
  smoothTransition.one_of_one_le (by linarith only [hp])
theorem swapAbelProductCutoff_zero {p : ℝ} (hp : 2 < p) : swapAbelProductCutoff p = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.2 hp.le)
end
end H1.ShortC2
end
/- H1S1OrbitalHeightPartition -/
section
open Finset Real Set
namespace H1.ShortC2
noncomputable section
def orbitalHeightAnnulus (s r : ℝ) : ℝ := swapAbelProductCutoff (r/(2*s))-swapAbelProductCutoff (r/s)
theorem orbitalHeightAnnulus_support {s r : ℝ} (hs : 0 < s) (h : orbitalHeightAnnulus s r ≠ 0) :
    s < r ∧ r ≤ 4*s := by
  constructor
  · by_contra! hr
    have h₁ : r/s ≤ 1 := (div_le_one hs).2 hr
    have h₂ : r/(2*s) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hs,hr])
    exact h (by simp only [orbitalHeightAnnulus,swapAbelProductCutoff_one h₁,swapAbelProductCutoff_one h₂,sub_self])
  · by_contra! hr
    have h₁ : 2 < r/s := (lt_div_iff₀ hs).2 (by linarith only [hs,hr])
    have h₂ : 2 < r/(2*s) := (lt_div_iff₀ (by positivity)).2 (by linarith only [hr])
    exact h (by simp only [orbitalHeightAnnulus,swapAbelProductCutoff_zero h₁,swapAbelProductCutoff_zero h₂,sub_self])
theorem orbitalHeightAnnulus_sum (s r : ℝ) (k : ℕ) :
    swapAbelProductCutoff (r/s)+∑ j ∈ range k, orbitalHeightAnnulus ((2:ℝ)^j*s) r =
      swapAbelProductCutoff (r/((2:ℝ)^k*s)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,← add_assoc,ih,orbitalHeightAnnulus,pow_succ]
    rw [show 2*(2^k*s) = 2^k*2*s by ring]
    abel
end
end H1.ShortC2
end
/- H1S1SwapHeightSlices -/
section
open Finset Real Set
namespace H1.ShortC2
noncomputable section
theorem exists_swapped_height_top {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1/16) :
    ∃ k : ℕ, (2:ℝ)^k*(8*t) ∈ Icc (1/4:ℝ) (1/2) := by
  have hex : ∃ k : ℕ, (1/4:ℝ) ≤ (2:ℝ)^k*(8*t) := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((1/4:ℝ)/(8*t)) (by norm_num : (1:ℝ) < 2)
    exact ⟨k,(div_le_iff₀ (mul_pos (by norm_num) ht)).1 hk.le⟩
  let k := Nat.find hex
  refine ⟨k,Nat.find_spec hex,?_⟩
  rcases Nat.eq_zero_or_pos k with h | h
  · rw [h,pow_zero,one_mul]
    linarith only [ht₁]
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have hlt : (2:ℝ)^j*(8*t) < 1/4 := lt_of_not_ge (Nat.find_min hex (show j < k from hj.symm ▸ Nat.lt_succ_self j))
    rw [hj,pow_succ]
    linarith only [hlt,show (2:ℝ)^j*2*(8*t) = 2*((2:ℝ)^j*(8*t)) by ring]
theorem swapped_height_partition (t r : ℝ) (k : ℕ) :
    swapAbelProductCutoff (r/(8*t)) + (∑ j ∈ range k, orbitalHeightAnnulus ((2:ℝ)^j*(8*t)) r) +
      (1-swapAbelProductCutoff (r/((2:ℝ)^k*(8*t)))) = 1 := by
  rw [orbitalHeightAnnulus_sum]
  ring
theorem swapped_height_dilation_scales {t : ℝ} (ht : 0 < t) {k j : ℕ} (hj : j ≤ k)
    (hs : (2:ℝ)^k*(8*t) ≤ 1/2) :
    let s := (2:ℝ)^j*(8*t)
    8*t ≤ s ∧ s ≤ 1 ∧ 1 ≤ s⁻¹ ∧ s⁻¹ ≤ t⁻¹ := by
  let s := (2:ℝ)^j*(8*t)
  have h : 8*t ≤ s := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have h₂ : s ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)).trans
    (hs.trans (by norm_num))
  have hts : t ≤ s := by linarith only [h,ht]
  exact ⟨h,h₂,(one_le_inv₀ (ht.trans_le hts)).2 h₂,inv_anti₀ ht hts⟩
theorem swapped_height_coefficients_le {t : ℝ} (ht : 0 < t) (k : ℕ) :
    t/(8*t)+(∑ j ∈ range k,t/((2:ℝ)^j*(8*t)))+t/((2:ℝ)^k*(8*t)) ≤ 1/2 := by
  have he (j : ℕ) : t/((2:ℝ)^j*(8*t)) = (1/8)*(1/2)^j := by
    rw [div_pow,one_pow]
    field_simp [ht.ne']
  have hg (n : ℕ) : (∑ j ∈ range n,(1/2:ℝ)^j) = 2*(1-(1/2:ℝ)^n) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [show t/(8*t) = 1/8 by field_simp [ht.ne']]
  simp_rw [he,← mul_sum,hg]
  nlinarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) k]
end
end H1.ShortC2
end
/- H1S1SwappedNormalizedSlices -/
section
open Filter Function Real Set
open scoped Topology ContDiff
namespace H1.ShortC2
noncomputable section
private theorem contDiffOn_height_cutoff_extension {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {U : Set H} (hU : IsOpen U) {c d : ℝ} (hcd : c < d) (hd : 0 < d)
    {k : ℕ} {f : H × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (k:ℕ) f {z | z.1 ∈ U ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧ c < z.2.1*z.2.2})
    (hzero : ∀ z, z.1 ∈ U → (z.2.1 ≤ 0 ∨ z.2.2 ≤ 0 ∨ z.2.1*z.2.2 < d) → f z = 0) :
    ContDiffOn ℝ (k:ℕ) f (U ×ˢ univ) := by
  let S : Set (H × ℝ × ℝ) := {z | z.1 ∈ U ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧ c < z.2.1*z.2.2}
  have hP : Continuous (fun z : H × ℝ × ℝ => z.2.1*z.2.2) := by fun_prop
  have hUu : Continuous (fun z : H × ℝ × ℝ => z.2.1) := by fun_prop
  have hUv : Continuous (fun z : H × ℝ × ℝ => z.2.2) := by fun_prop
  have hS : IsOpen S := (hU.preimage continuous_fst).inter ((isOpen_lt continuous_const hUu).inter
    ((isOpen_lt continuous_const hUv).inter (isOpen_lt continuous_const hP)))
  have hU' : IsOpen (U ×ˢ (univ : Set (ℝ × ℝ))) := hU.prod isOpen_univ
  apply hU'.contDiffOn_iff.2
  intro z hz
  have hLocal (p : Set (H × ℝ × ℝ)) (hp : p ∈ 𝓝 z)
      (hZ : ∀ w ∈ p, w.2.1 ≤ 0 ∨ w.2.2 ≤ 0 ∨ w.2.1*w.2.2 < d) : ContDiffAt ℝ (k:ℕ) f z := by
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hU'.mem_nhds hz,hp] with w hw hp'
    exact hzero w hw.1 (hZ w hp')
  by_cases hu : z.2.1 < 0
  · exact hLocal _ (hUu.continuousAt (Iio_mem_nhds hu)) (fun _ hw => Or.inl (le_of_lt hw))
  by_cases hv : z.2.2 < 0
  · exact hLocal _ (hUv.continuousAt (Iio_mem_nhds hv)) (fun _ hw => Or.inr (Or.inl (le_of_lt hw)))
  by_cases hp : z.2.1*z.2.2 < d
  · exact hLocal _ (hP.continuousAt (Iio_mem_nhds hp)) (fun _ hw => Or.inr (Or.inr hw))
  have hy : 0 < z.2.1*z.2.2 := hd.trans_le (le_of_not_gt hp)
  have hu' : 0 < z.2.1 := lt_of_le_of_ne (le_of_not_gt hu) (fun h => hy.ne' (by rw [← h,zero_mul]))
  have hv' : 0 < z.2.2 := lt_of_le_of_ne (le_of_not_gt hv) (fun h => hy.ne' (by rw [← h,mul_zero]))
  exact hf.contDiffAt (hS.mem_nhds ⟨hz.1,hu',hv',hcd.trans_le (le_of_not_gt hp)⟩)
def switchedNearProfile (F' B χ : ℝ → ℝ) (e₁ e₂ t u v : ℝ) : ℝ :=
  if 0 < u ∧ 0 < v then
    swapAbelProductCutoff (sqrt (u*v))*nearOrbitalProfile F' B χ e₁ e₂ t (8*u) (8*v)
  else 0
def switchedFarProfile (H F B χ : ℝ → ℝ) (a b e₁ e₂ s θ u v : ℝ) : ℝ :=
  if 0 < u ∧ 0 < v then H (sqrt (u*v))*farOrbitalProfile F B χ a b e₁ e₂ s θ u v else 0
theorem contDiffOn_switchedNearProfile {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ} {k : ℕ}
    (hF : ContDiffOn ℝ (k+2:ℕ) (uncurry F) (U ×ˢ univ))
    (hFlat : ∀ z ∈ U, ∀ p ≤ (1/512:ℝ), deriv (F z) p = 0)
    {B χ : ℝ → ℝ} (hB : ContDiff ℝ (k:ℕ) B) (hχ : ContDiff ℝ (k:ℕ) χ) (e₁ e₂ : ℝ) (t : H → ℝ)
    (ht : ContDiffOn ℝ (k:ℕ) t U) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ => switchedNearProfile (deriv (F z.1)) B χ e₁ e₂ (t z.1) z.2.1 z.2.2)
      (U ×ˢ univ) := by
  let S : Set (H × ℝ × ℝ) := {z | z.1 ∈ U ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧ (0:ℝ) < z.2.1*z.2.2}
  refine contDiffOn_height_cutoff_extension hU (by norm_num : (0:ℝ) < 1/32768) (by norm_num) ?_ ?_
  · have hU₁ : ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ => t z.1) S :=
      ht.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
    have hu : ContDiff ℝ (k:ℕ) (fun z : H × ℝ × ℝ => 8*z.2.1) := by fun_prop
    have hv : ContDiff ℝ (k:ℕ) (fun z : H × ℝ × ℝ => 8*z.2.2) := by fun_prop
    have hMap := contDiff_fst.contDiffOn.prodMk (hU₁.prodMk (hu.contDiffOn.prodMk hv.contDiffOn))
    have hh := (contDiffOn_nearOrbitalProfile_family hU hF hB hχ e₁ e₂).comp hMap (fun z (hz : z ∈ S) =>
      ⟨hz.1,mul_pos (by norm_num) hz.2.1,mul_pos (by norm_num) hz.2.2.1⟩)
    have hP : ContDiff ℝ (k:ℕ) (fun z : H × ℝ × ℝ => z.2.1*z.2.2) := by fun_prop
    have hR := hP.contDiffOn.sqrt (fun z (hz : z ∈ S) => hz.2.2.2.ne')
    have hk : ((k:ℕ):ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (show (k:ℕ∞) ≤ ⊤ from le_top)
    have hp := (swapAbelProductCutoff_smooth.of_le hk).comp_contDiffOn hR
    refine (hp.mul hh).congr ?_
    intro z hz
    have hz₀ : 0 < z.2.1 ∧ 0 < z.2.2 := ⟨hz.2.1,hz.2.2.1⟩
    simp only [switchedNearProfile,if_pos hz₀,Function.comp_apply]
  · intro z hz h
    by_cases hp : 0 < z.2.1 ∧ 0 < z.2.2
    · rcases h with h | h | h
      · exact (h.not_gt hp.1).elim
      · exact (h.not_gt hp.2).elim
      have hprod : (8*z.2.1)*(8*z.2.2) ≤ 1/512 := by nlinarith only [h]
      simp only [switchedNearProfile,if_pos hp,nearOrbitalProfile,
        inverseCosineAbel_zero_left hprod (hFlat z.1 hz),mul_zero]
    · exact if_neg hp
theorem contDiffOn_switchedFarProfile {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ} {k : ℕ}
    (hF : ContDiffOn ℝ (k+1:ℕ) (uncurry F) (U ×ˢ univ))
    {G B χ : ℝ → ℝ} (hG : ContDiff ℝ (k:ℕ) G) (hG₀ : ∀ r ≤ 1, G r = 0)
    (hB : ContDiff ℝ (k:ℕ) B) (hχ : ContDiff ℝ (k:ℕ) χ) (e₁ e₂ : ℝ) :
    ContDiffOn ℝ (k:ℕ) (fun z : (H × ℝ × ℝ) × ℝ × ℝ =>
      switchedFarProfile G (F z.1.1) B χ (1/512) 32 e₁ e₂ z.1.2.1 z.1.2.2 z.2.1 z.2.2)
      ((U ×ˢ ((univ : Set ℝ) ×ˢ Iio (1/48:ℝ))) ×ˢ univ) := by
  let V := U ×ˢ ((univ : Set ℝ) ×ˢ Iio (1/48:ℝ))
  have hV : IsOpen V := hU.prod (isOpen_univ.prod isOpen_Iio)
  let S : Set ((H × ℝ × ℝ) × ℝ × ℝ) := {z | z.1 ∈ V ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧ (3/4:ℝ) < z.2.1*z.2.2}
  refine contDiffOn_height_cutoff_extension hV (by norm_num : (3/4:ℝ) < 1) zero_lt_one ?_ ?_
  · let p (z : (H × ℝ × ℝ) × ℝ × ℝ) := (z.1.1,z.1.2.1,z.1.2.2,z.2.1,z.2.2)
    have hp : ContDiff ℝ (k:ℕ) p := by dsimp only [p]; fun_prop
    have hApp := (contDiffOn_farOrbitalProfile_family hU hF (by norm_num : (1/512:ℝ) ≤ 32) hB hχ e₁ e₂).comp
      (hp.contDiffOn (s := S)) (fun z hz => by
        have hθ : z.1.2.2 < 1/48 := hz.1.2.2
        have ha : z.1.2.2*(1/512) < z.2.1*z.2.2 := by linarith only [hθ,hz.2.2.2]
        have hb : z.1.2.2*32 < z.2.1*z.2.2 := by linarith only [hθ,hz.2.2.2]
        exact ⟨hz.1.1,hz.2.1,hz.2.2.1,ha,hb⟩)
    have hP : ContDiff ℝ (k:ℕ) (fun z : (H × ℝ × ℝ) × ℝ × ℝ => z.2.1*z.2.2) := by fun_prop
    have hR := (hP.contDiffOn (s := S)).sqrt (fun _ hz =>
      ((by norm_num : (0:ℝ) < 3/4).trans hz.2.2.2).ne')
    refine ((hG.comp_contDiffOn hR).mul hApp).congr ?_
    intro z hz
    have hz₀ : 0 < z.2.1 ∧ 0 < z.2.2 := ⟨hz.2.1,hz.2.2.1⟩
    simp only [switchedFarProfile,if_pos hz₀,Function.comp_apply,p]
  · intro z hz h
    by_cases hp : 0 < z.2.1 ∧ 0 < z.2.2
    · rcases h with h | h | h
      · exact (h.not_gt hp.1).elim
      · exact (h.not_gt hp.2).elim
      have hRoot : sqrt (z.2.1*z.2.2) ≤ 1 := sqrt_le_one.mpr h.le
      simp only [switchedFarProfile,if_pos hp,hG₀ _ hRoot,zero_mul]
    · exact if_neg hp
end
end H1.ShortC2
end
/- H1S1ActualSwappedSlices -/
section
open Finset Real Set
namespace H1.ShortC2
noncomputable section
def switchedInverseWeight (F' B χ : ℝ → ℝ) (e₁ e₂ t u v : ℝ) : ℝ :=
  (inverseOrbitalProfile (scaledAbelSourceDeriv F' t) B χ e₁ e₂ u v).re
theorem ofReal_switchedInverseWeight (F' B χ : ℝ → ℝ) (e₁ e₂ t u v : ℝ) :
    (switchedInverseWeight F' B χ e₁ e₂ t u v:ℂ) =
      inverseOrbitalProfile (scaledAbelSourceDeriv F' t) B χ e₁ e₂ u v := by
  unfold switchedInverseWeight inverseOrbitalProfile
  split <;> simp only [Complex.ofReal_re,Complex.zero_re,Complex.ofReal_zero]
private theorem sqrt_rescaled_height_product {s u v : ℝ} (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) :
    sqrt ((u/s)*(v/s)) = sqrt (u*v)/s := by
  rw [div_mul_div_comm,← pow_two,sqrt_div (mul_nonneg hu.le hv.le),sqrt_sq hs.le]
theorem switchedInverseWeight_near_eq {F' B χ : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (e₁ e₂ u v : ℝ) :
    let s := 8*t
    swapAbelProductCutoff (sqrt (u*v)/s)*switchedInverseWeight F' B χ e₁ e₂ t u v =
      t*switchedNearProfile F' B χ e₁ e₂ t (u/s) (v/s) := by
  dsimp only
  let s := 8*t
  have hs : 0 < s := by dsimp only [s]; positivity
  by_cases h : 0 < u ∧ 0 < v
  · have hE₁ : t*(u/t) = u := by field_simp
    have hE₂ : t*(v/t) = v := by field_simp
    have hInv := inverseOrbitalProfile_on_near_family ht (div_pos h.1 ht) (div_pos h.2 ht) F' B χ e₁ e₂
    rw [hE₁,hE₂] at hInv
    have hNear : switchedInverseWeight F' B χ e₁ e₂ t u v =
        t*nearOrbitalProfile F' B χ e₁ e₂ t (u/t) (v/t) := by
      have he := congrArg Complex.re hInv
      exact he
    have h₁ : 8*(u/s) = u/t := by dsimp only [s]; field_simp
    have h₂ : 8*(v/s) = v/t := by dsimp only [s]; field_simp
    change swapAbelProductCutoff (sqrt (u*v)/s)*switchedInverseWeight F' B χ e₁ e₂ t u v =
      t*switchedNearProfile F' B χ e₁ e₂ t (u/s) (v/s)
    rw [hNear,switchedNearProfile,if_pos ⟨div_pos h.1 hs,div_pos h.2 hs⟩,
      sqrt_rescaled_height_product hs h.1 h.2,h₁,h₂]
    ring
  · have h' : ¬ (0 < u/s ∧ 0 < v/s) := fun h' => h ⟨(div_pos_iff_of_pos_right hs).1 h'.1,(div_pos_iff_of_pos_right hs).1 h'.2⟩
    change swapAbelProductCutoff (sqrt (u*v)/s)*switchedInverseWeight F' B χ e₁ e₂ t u v =
      t*switchedNearProfile F' B χ e₁ e₂ t (u/s) (v/s)
    simp only [switchedInverseWeight,inverseOrbitalProfile,if_neg h,Complex.zero_re,mul_zero,switchedNearProfile,if_neg h']
theorem switchedInverseWeight_far_eq {F F' B χ G : ℝ → ℝ} {t s : ℝ} (ht : 0 < t) (hs : 8*t ≤ s)
    (hF : ∀ p, HasDerivAt F (F' p) p) (hF' : Continuous F')
    (hFlat : ∀ p, p ≤ 1/512 ∨ 32 ≤ p → F p = 0 ∧ F' p = 0) (hG₀ : ∀ r ≤ 1, G r = 0)
    (e₁ e₂ u v : ℝ) :
    G (sqrt (u*v)/s)*switchedInverseWeight F' B χ e₁ e₂ t u v =
      t*switchedFarProfile G F B χ (1/512) 32 e₁ e₂ s ((t/s)^2) (u/s) (v/s) := by
  have hs₀ : 0 < s := (mul_pos (by norm_num) ht).trans_le hs
  by_cases h : 0 < u ∧ 0 < v
  · have hu := div_pos h.1 hs₀
    have hv := div_pos h.2 hs₀
    rw [switchedFarProfile,if_pos ⟨hu,hv⟩,sqrt_rescaled_height_product hs₀ h.1 h.2]
    by_cases hG : G (sqrt (u*v)/s) = 0
    · simp only [hG,zero_mul,mul_zero]
    have hp : s^2 < u*v := by
      have hR : s < sqrt (u*v) := lt_of_not_ge (fun hn => hG (hG₀ _ ((div_le_one hs₀).2 hn)))
      have h' := (sq_lt_sq₀ hs₀.le (sqrt_nonneg _)).2 hR
      rwa [sq_sqrt (mul_nonneg h.1.le h.2.le)] at h'
    have hGap : (t/s)^2*32 < (u/s)*(v/s) := by
      rw [div_pow,div_mul_eq_mul_div,div_mul_div_comm,← pow_two s]
      apply (div_lt_div_iff_of_pos_right (sq_pos_of_pos hs₀)).2
      have hs' := pow_le_pow_left₀ (show 0 ≤ 8*t by positivity) hs 2
      nlinarith only [hp,hs',sq_pos_of_pos ht]
    have hInv := inverseOrbitalProfile_on_far_scale (B := B) (χ := χ) (by norm_num : (0:ℝ) < 1/512)
      (by norm_num : (1/512:ℝ) ≤ 32) ht hs₀ hu hv hGap hF hF'
      (hFlat _ (Or.inl le_rfl)).1 (hFlat _ (Or.inr le_rfl)).1
      (fun p hp => (hFlat p (by
        by_cases hl : p ≤ 1/512
        · exact Or.inl hl
        · exact Or.inr (le_of_not_ge fun hh => hp ⟨(lt_of_not_ge hl).le,hh⟩))).2) e₁ e₂
    rw [show s*(u/s) = u by field_simp,show s*(v/s) = v by field_simp] at hInv
    rw [switchedInverseWeight,hInv,Complex.ofReal_re]
    ring
  · have h' : ¬ (0 < u/s ∧ 0 < v/s) := fun h' => h ⟨(div_pos_iff_of_pos_right hs₀).1 h'.1,(div_pos_iff_of_pos_right hs₀).1 h'.2⟩
    simp only [switchedInverseWeight,inverseOrbitalProfile,if_neg h,Complex.zero_re,mul_zero,switchedFarProfile,if_neg h']
theorem switchedInverseWeight_height_decomposition {F F' B χ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hF : ∀ p, HasDerivAt F (F' p) p) (hF' : Continuous F')
    (hFlat : ∀ p, p ≤ 1/512 ∨ 32 ≤ p → F p = 0 ∧ F' p = 0) (e₁ e₂ u v : ℝ) (k : ℕ) :
    let s (j : ℕ) := (2:ℝ)^j*(8*t)
    let G := switchedInverseWeight F' B χ e₁ e₂ t
    G u v = t*switchedNearProfile F' B χ e₁ e₂ t (u/(8*t)) (v/(8*t)) +
      (∑ j ∈ range k, t*switchedFarProfile (orbitalHeightAnnulus 1) F B χ (1/512) 32 e₁ e₂
        (s j) ((t/s j)^2) (u/s j) (v/s j)) +
      t*switchedFarProfile (fun r => 1-swapAbelProductCutoff r) F B χ (1/512) 32 e₁ e₂
        (s k) ((t/s k)^2) (u/s k) (v/s k) := by
  dsimp only
  let s (j : ℕ) := (2:ℝ)^j*(8*t)
  let r := sqrt (u*v)
  let G := switchedInverseWeight F' B χ e₁ e₂ t u v
  have hScale (j : ℕ) : 8*t ≤ s j := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hAnn (j : ℕ) : orbitalHeightAnnulus 1 (r/s j) = orbitalHeightAnnulus (s j) r := by
    simp only [orbitalHeightAnnulus,div_one,mul_one,div_div,mul_comm (s j) 2]
  have hAnn₀ (z : ℝ) (hz : z ≤ 1) : orbitalHeightAnnulus 1 z = 0 := by
    simp only [orbitalHeightAnnulus,div_one,mul_one,swapAbelProductCutoff_one hz,
      swapAbelProductCutoff_one (by linarith only [hz] : z/2 ≤ 1),sub_self]
  have hTop₀ (z : ℝ) (hz : z ≤ 1) : 1-swapAbelProductCutoff z = 0 := by
    rw [swapAbelProductCutoff_one hz,sub_self]
  have hNear := switchedInverseWeight_near_eq (F' := F') (B := B) (χ := χ) ht e₁ e₂ u v
  have hFar (j : ℕ) := switchedInverseWeight_far_eq (B := B) (χ := χ) ht (hScale j) hF hF' hFlat hAnn₀ e₁ e₂ u v
  have hTop := switchedInverseWeight_far_eq (B := B) (χ := χ) ht (hScale k) hF hF' hFlat hTop₀ e₁ e₂ u v
  dsimp only at hNear
  have hFarSum : (∑ j ∈ range k,t*switchedFarProfile (orbitalHeightAnnulus 1) F B χ (1/512) 32 e₁ e₂
      (s j) ((t/s j)^2) (u/s j) (v/s j)) = ∑ j ∈ range k, orbitalHeightAnnulus (s j) r*G := by
    apply sum_congr rfl
    intro j _
    refine (hFar j).symm.trans ?_
    change orbitalHeightAnnulus 1 (r/s j)*G = _
    rw [hAnn]
  change G = t*switchedNearProfile F' B χ e₁ e₂ t (u/(8*t)) (v/(8*t)) +
    (∑ j ∈ range k,t*switchedFarProfile (orbitalHeightAnnulus 1) F B χ (1/512) 32 e₁ e₂
      (s j) ((t/s j)^2) (u/s j) (v/s j)) + t*switchedFarProfile (fun r => 1-swapAbelProductCutoff r)
        F B χ (1/512) 32 e₁ e₂ (s k) ((t/s k)^2) (u/s k) (v/s k)
  rw [← hNear,← hTop,hFarSum,← sum_mul,← add_mul,← add_mul]
  change G = (swapAbelProductCutoff (r/(8*t))+(∑ j ∈ range k,orbitalHeightAnnulus (s j) r)+
    (1-swapAbelProductCutoff (r/s k)))*G
  rw [swapped_height_partition t r k,one_mul]
end
end H1.ShortC2
end
/- H1S1SwappedSliceSupport -/
section
open Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def swappedSliceCutoff (u : ℝ) : ℝ := smoothTransition (2048*u-1)*smoothTransition (2-u/24)
theorem swappedSliceCutoff_smooth : ContDiff ℝ ∞ swappedSliceCutoff := by
  unfold swappedSliceCutoff
  exact (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))
theorem swappedSliceCutoff_zero {u : ℝ} (h : u ∉ Icc (1/2048:ℝ) 48) : swappedSliceCutoff u = 0 := by
  rcases le_or_gt (1/2048:ℝ) u with hu | hu
  · have hu' : 48 < u := lt_of_not_ge (fun h' => h ⟨hu,h'⟩)
    simp only [swappedSliceCutoff,smoothTransition.zero_of_nonpos (by linarith only [hu'] : 2-u/24 ≤ 0),mul_zero]
  · simp only [swappedSliceCutoff,smoothTransition.zero_of_nonpos (by linarith only [hu] : 2048*u-1 ≤ 0),zero_mul]
theorem swappedSliceCutoff_one {u : ℝ} (h : u ∈ Icc (1/1024:ℝ) 24) : swappedSliceCutoff u = 1 := by
  rw [swappedSliceCutoff,smoothTransition.one_of_one_le (by linarith only [h.1]),
    smoothTransition.one_of_one_le (by linarith only [h.2]),one_mul]
private theorem normalized_heights_of_radius {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hw : sqrt (u/v) ∈ Icc (2:ℝ) 3) (hr : sqrt (u*v) ∈ Icc (1/192:ℝ) 8) :
    u ∈ Icc (1/1024:ℝ) 24 ∧ v ∈ Icc (1/1024:ℝ) 24 := by
  let r := sqrt (u*v)
  let w := sqrt (u/v)
  have hr₀ : 0 < r := sqrt_pos.2 (mul_pos hu hv)
  have hw₀ : 0 < w := sqrt_pos.2 (div_pos hu hv)
  have hU : u = r*w := by
    apply (sq_eq_sq₀ hu.le (mul_nonneg hr₀.le hw₀.le)).1
    rw [mul_pow,show r^2 = u*v from sq_sqrt (mul_pos hu hv).le,show w^2 = u/v from sq_sqrt (div_pos hu hv).le]
    field_simp [hv.ne']
  have hV : v = r/w := by
    apply (sq_eq_sq₀ hv.le (div_nonneg hr₀.le hw₀.le)).1
    rw [div_pow,show r^2 = u*v from sq_sqrt (mul_pos hu hv).le,show w^2 = u/v from sq_sqrt (div_pos hu hv).le]
    field_simp [hu.ne',hv.ne']
  change w ∈ Icc (2:ℝ) 3 at hw
  change r ∈ Icc (1/192:ℝ) 8 at hr
  rw [hU,hV]
  exact ⟨⟨by nlinarith only [mul_le_mul hr.1 hw.1 (by norm_num : (0:ℝ) ≤ 2) hr₀.le],
    by nlinarith only [mul_le_mul hr.2 hw.2 hw₀.le (by norm_num : (0:ℝ) ≤ 8)]⟩,
    ⟨(le_div_iff₀ hw₀).2 (by nlinarith only [mul_le_mul_of_nonneg_left hw.2 (by norm_num : (0:ℝ) ≤ 1/1024),hr.1]),
    (div_le_iff₀ hw₀).2 (by nlinarith only [mul_le_mul_of_nonneg_left hw.1 (by norm_num : (0:ℝ) ≤ 24),hr.2])⟩⟩
theorem switchedNearProfile_support {F' B χ : ℝ → ℝ} (hFlat : ∀ p ≤ (1/512:ℝ), F' p = 0)
    (hB : ∀ w ∉ Icc (2:ℝ) 3, B w = 0) {e₁ e₂ t u v : ℝ}
    (h : switchedNearProfile F' B χ e₁ e₂ t u v ≠ 0) :
    u ∈ Icc (1/1024:ℝ) 24 ∧ v ∈ Icc (1/1024:ℝ) 24 := by
  have hp : 0 < u ∧ 0 < v := by
    by_contra h'
    exact h (if_neg h')
  have hB' : sqrt (u/v) ∈ Icc (2:ℝ) 3 := by
    by_contra hw
    have hratio : (8*u)/(8*v) = u/v := by field_simp
    apply h
    rw [switchedNearProfile,if_pos hp,nearOrbitalProfile]
    change swapAbelProductCutoff (sqrt (u*v))*(2*((8*u)*(8*v))*sqrt ((8*u)*(8*v))*
      B (sqrt ((8*u)/(8*v)))*χ (t^2*((8*u)*(8*v)))*
      inverseCosineAbel F' (orbitalAngleScale e₁ e₂ (sqrt ((8*u)/(8*v)))*t) ((8*u)*(8*v))) = 0
    rw [hratio,hB _ hw,mul_zero,zero_mul,zero_mul,mul_zero]
  have hRlo : (1/192:ℝ) ≤ sqrt (u*v) := by
    by_contra! hl
    have hsmall : (8*u)*(8*v) ≤ 1/512 := by
      have h' := (sq_lt_sq₀ (sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 1/192)).2 hl
      rw [sq_sqrt (mul_nonneg hp.1.le hp.2.le)] at h'
      nlinarith only [h']
    exact h (by simp only [switchedNearProfile,if_pos hp,nearOrbitalProfile,
      inverseCosineAbel_zero_left hsmall hFlat,mul_zero])
  have hRhi : sqrt (u*v) ≤ 8 := by
    by_contra! hh
    exact h (by simp only [switchedNearProfile,if_pos hp,
      swapAbelProductCutoff_zero ((by norm_num : (2:ℝ) < 8).trans hh),zero_mul])
  exact normalized_heights_of_radius hp.1 hp.2 hB' ⟨hRlo,hRhi⟩
theorem switchedFarProfile_support {G F B χ : ℝ → ℝ} (hG₀ : ∀ r ≤ 1, G r = 0)
    (hB : ∀ w ∉ Icc (2:ℝ) 3, B w = 0) {a b e₁ e₂ s θ u v : ℝ}
    (hHi : ∀ r > 8, G r*χ (s^2*r^2) = 0)
    (h : switchedFarProfile G F B χ a b e₁ e₂ s θ u v ≠ 0) :
    u ∈ Icc (1/1024:ℝ) 24 ∧ v ∈ Icc (1/1024:ℝ) 24 := by
  have hp : 0 < u ∧ 0 < v := by
    by_contra h'
    exact h (if_neg h')
  have hB' : sqrt (u/v) ∈ Icc (2:ℝ) 3 := by
    by_contra hw
    exact h (by simp only [switchedFarProfile,if_pos hp,farOrbitalProfile,hB _ hw,mul_zero,zero_mul])
  have hl : 1 < sqrt (u*v) := lt_of_not_ge (fun hl => h (by
    simp only [switchedFarProfile,if_pos hp,hG₀ _ hl,zero_mul]))
  have hh : sqrt (u*v) ≤ 8 := by
    by_contra! hh
    have he := hHi (sqrt (u*v)) hh
    rw [sq_sqrt (mul_nonneg hp.1.le hp.2.le)] at he
    rcases mul_eq_zero.mp he with hG | hχ
    · exact h (by simp only [switchedFarProfile,if_pos hp,hG,zero_mul])
    · exact h (by simp only [switchedFarProfile,if_pos hp,farOrbitalProfile,hχ,mul_zero,zero_mul])
  exact normalized_heights_of_radius hp.1 hp.2 hB' ⟨(by norm_num : (1/192:ℝ) ≤ 1).trans hl.le,hh⟩
end
end H1.ShortC2
end
/- H1S1ActualSwappedHeightKind -/
section
open Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
inductive SwappedHeightKind where
  | near
  | annulus
  | top
theorem orbitalHeightAnnulus_one_zero {r : ℝ} (hr : r ≤ 1) : orbitalHeightAnnulus 1 r = 0 := by
  simp only [orbitalHeightAnnulus,div_one,mul_one,swapAbelProductCutoff_one hr,
    swapAbelProductCutoff_one (by linarith only [hr] : r/2 ≤ 1),sub_self]
end
end H1.ShortC2
end
/- H1S1TaylorSeparation -/
section
open Filter MeasureTheory Real Set
open scoped Topology
namespace H1.ShortC2
noncomputable section
def truncatedTaylorKernel (n : ℕ) (x t : ℝ) : ℝ := (max (x-t) 0)^n/(n.factorial:ℝ)
theorem continuous_truncatedTaylorKernel (n : ℕ) : Continuous (Function.uncurry (truncatedTaylorKernel n)) := by
  unfold Function.uncurry truncatedTaylorKernel
  fun_prop
private theorem iteratedDeriv_zero_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : ℝ} (hf : ∀ t < a, f t = 0) (n : ℕ) (t : ℝ) (ht : t < a) :
    iteratedDeriv n f t = 0 := by
  induction n generalizing t with
  | zero => simpa only [iteratedDeriv_zero] using hf t ht
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ((hasDerivAt_const t (0:E)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds ht) (fun x hx => ih x hx))).deriv
theorem eq_integral_truncatedTaylorKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (hn : n ≠ 0) {f : ℝ → E} {A B A₀ x : ℝ}
    (hf : ContDiff ℝ (n+1:ℕ) f) (hA : A < A₀) (hleft : ∀ t < A₀, f t = 0)
    (hx : x ∈ Icc A B) :
    f x = ∫ t in A..B, truncatedTaylorKernel n x t • iteratedDeriv (n+1) f t := by
  let g (t : ℝ) := truncatedTaylorKernel n x t • iteratedDeriv (n+1) f t
  have hZero (t : ℝ) (ht : x ≤ t) : g t = 0 := by
    simp only [g,truncatedTaylorKernel,max_eq_right (sub_nonpos.2 ht),zero_pow hn,zero_div,zero_smul]
  have hTail : (∫ t in x..B,g t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := x) (b := B)]
    apply intervalIntegral.integral_congr
    exact fun t ht => hZero t ((uIcc_of_le hx.2 ▸ ht).1)
  have hGc : Continuous g := by
    have h₀ : Continuous (truncatedTaylorKernel n x) :=
      (continuous_truncatedTaylorKernel n).comp (continuous_const.prodMk continuous_id)
    exact h₀.smul (hf.continuous_iteratedDeriv (n+1) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable A x) (hGc.intervalIntegrable x B),hTail,add_zero]
  rcases eq_or_lt_of_le hx.1 with hEq | hLt
  · rw [← hEq,intervalIntegral.integral_same]
    exact hleft A hA
  have hUA : A ∈ uIcc A x := left_mem_uIcc
  have hWithin (k : ℕ) (hk : k ≤ n+1) (t : ℝ) (ht : t ∈ uIcc A x) :
      iteratedDerivWithin k f (uIcc A x) t = iteratedDeriv k f t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hLt.ne)
      (hf.of_le (by exact_mod_cast hk)).contDiffAt ht
  have hTaylor : taylorWithinEval f n (uIcc A x) A x = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hWithin k (Finset.mem_range.1 hk).le _ hUA,iteratedDeriv_zero_left hleft k A hA,smul_zero]
  have h := taylor_integral_remainder (n := n) (x₀ := A) (x := x) hf.contDiffOn
  rw [hTaylor,sub_zero] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro t ht
  have htx : t ≤ x := (uIcc_of_le hLt.le ▸ ht).2
  change ((x-t)^n/(n.factorial:ℝ)) • iteratedDerivWithin (n+1) f (uIcc A x) t = g t
  rw [hWithin _ le_rfl _ ht]
  simp only [g,truncatedTaylorKernel,max_eq_left (sub_nonneg.2 htx)]
theorem eq_integral_tensorTaylorKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0)
    (f : ℝ → ℝ → E) {A B A₀ C D C₀ x y : ℝ} (hA : A < A₀) (hC : C < C₀)
    (h₁ : ∀ y, ContDiff ℝ (k+1:ℕ) (fun x => f x y)) (hleft : ∀ y x, x < A₀ → f x y = 0)
    (h₂ : ∀ t, ContDiff ℝ (l+1:ℕ) (fun y => iteratedDeriv (k+1) (fun x => f x y) t))
    (hbot : ∀ x y, y < C₀ → f x y = 0) (hx : x ∈ Icc A B) (hy : y ∈ Icc C D) :
    f x y = ∫ t in A..B, ∫ s in C..D,
      (truncatedTaylorKernel k x t * truncatedTaylorKernel l y s) •
        iteratedDeriv (l+1) (fun s => iteratedDeriv (k+1) (fun z => f z s) t) s := by
  let F (t y : ℝ) := iteratedDeriv (k+1) (fun x => f x y) t
  rw [eq_integral_truncatedTaylorKernel hk (h₁ y) hA (hleft y) hx]
  apply intervalIntegral.integral_congr
  intro t _
  have hzero (s : ℝ) (hs : s < C₀) : F t s = 0 :=
    iteratedDeriv_zero_left (a := t+1) (fun z _ => hbot z s hs) (k+1) t (by linarith)
  change truncatedTaylorKernel k x t • F t y = ∫ s in C..D,
    (truncatedTaylorKernel k x t * truncatedTaylorKernel l y s) • iteratedDeriv (l+1) (F t) s
  rw [eq_integral_truncatedTaylorKernel hl (f := F t) (h₂ t) hC hzero hy,← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr (fun s _ => smul_smul _ _ _)
end
end H1.ShortC2
end
/- H1S1RadialTaylorTests -/
section
open Function Set Real
namespace H1.ShortC2
open H1Spectrum
noncomputable section
theorem contDiffOn_iteratedDeriv_family {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [ProperSpace H] {U : Set H} (hU : IsOpen U)
    {F : H → ℝ → ℝ} (k l : ℕ) (hF : ContDiffOn ℝ (k+l:ℕ) (uncurry F) (U ×ˢ univ)) :
    ContDiffOn ℝ (l:ℕ) (fun z : H × ℝ => iteratedDeriv k (F z.1) z.2) (U ×ˢ univ) := by
  induction k generalizing l with
  | zero =>
    rw [Nat.zero_add] at hF
    refine hF.congr ?_
    rintro ⟨p,x⟩ _
    simp only [iteratedDeriv_zero,uncurry]
  | succ k ih =>
    rw [show k.succ+l = k+(l+1) by omega] at hF
    have h := ih (l+1) hF
    simpa only [iteratedDeriv_succ,uncurry] using
      contDiffOn_abelSource_deriv (k := l) hU (F := fun p => iteratedDeriv k (F p)) h
end
end H1.ShortC2
end
/- H1S1TaylorPairing -/
section
open Function MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
variable {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
def tensorTaylorTest (k l : ℕ) (x χ : C(U,ℝ)) (y ψ : C(V,ℝ)) (t s : ℝ) : C(U × V,ℝ) :=
  ⟨fun z => (χ z.1*truncatedTaylorKernel k (x z.1) t)*(ψ z.2*truncatedTaylorKernel l (y z.2) s), by
    have hx : Continuous (fun z : U × V => x z.1) := x.continuous.comp continuous_fst
    have hy : Continuous (fun z : U × V => y z.2) := y.continuous.comp continuous_snd
    have h₁ := (continuous_truncatedTaylorKernel k).comp (hx.prodMk (continuous_const (y := t)))
    have h₂ := (continuous_truncatedTaylorKernel l).comp (hy.prodMk (continuous_const (y := s)))
    exact ((χ.continuous.comp continuous_fst).mul h₁).mul ((ψ.continuous.comp continuous_snd).mul h₂)⟩
def tensorTaylorMixedDerivative (k l : ℕ) (f : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  iteratedDeriv (l+1) (fun s => iteratedDeriv (k+1) (fun z => f z s) t) s
end
end H1.ShortC2
end
/- H1S1TaylorLevelFamily -/
section
open Function MeasureTheory Real Set Finset
namespace H1.ShortC2
noncomputable section
variable {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] [CompactSpace U] [CompactSpace V]
def tensorTaylorWindow (x χ : C(U,ℝ)) (y ψ : C(V,ℝ)) (f : ℝ → ℝ → ℝ) (hf : Continuous (uncurry f)) :
    C(U × V,ℝ) :=
  ⟨fun z => χ z.1*ψ z.2*f (x z.1) (y z.2),
    ((χ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)).mul
      (hf.comp ((x.continuous.comp continuous_fst).prodMk (y.continuous.comp continuous_snd)))⟩
theorem continuous_tensorTest_parameters (k l : ℕ) (x χ : C(U,ℝ)) (y ψ : C(V,ℝ)) :
    Continuous (uncurry (tensorTaylorTest k l x χ y ψ)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let E := (ℝ × ℝ) × U × V
  have hx : Continuous (fun z : E => x z.2.1) := x.continuous.comp (continuous_fst.comp continuous_snd)
  have hy : Continuous (fun z : E => y z.2.2) := y.continuous.comp (continuous_snd.comp continuous_snd)
  have h₁ := (continuous_truncatedTaylorKernel k).comp (hx.prodMk (continuous_fst.comp continuous_fst))
  have h₂ := (continuous_truncatedTaylorKernel l).comp (hy.prodMk (continuous_snd.comp continuous_fst))
  exact ((χ.continuous.comp (continuous_fst.comp continuous_snd)).mul h₁).mul
    ((ψ.continuous.comp (continuous_snd.comp continuous_snd)).mul h₂)
theorem tensorTaylorWindow_pairing_integral {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0)
    (x χ : C(U,ℝ)) (y ψ : C(V,ℝ)) (f : ℝ → ℝ → ℝ) (hf : Continuous (uncurry f))
    (L : C(U × V,ℝ) →L[ℝ] ℂ) {A B A₀ C D C₀ : ℝ} (hA : A < A₀) (hC : C < C₀)
    (hx : ∀ u, x u ∈ Icc A B) (hy : ∀ v, y v ∈ Icc C D)
    (h₁ : ∀ y, ContDiff ℝ (k+1:ℕ) (fun x => f x y)) (hleft : ∀ y x, x < A₀ → f x y = 0)
    (h₂ : ∀ t, ContDiff ℝ (l+1:ℕ) (fun y => iteratedDeriv (k+1) (fun x => f x y) t))
    (hbot : ∀ x y, y < C₀ → f x y = 0) (hd : Continuous (uncurry (tensorTaylorMixedDerivative k l f))) :
    L (tensorTaylorWindow x χ y ψ f hf) =
      ∫ t in A..B, ∫ s in C..D, tensorTaylorMixedDerivative k l f t s • L (tensorTaylorTest k l x χ y ψ t s) := by
  let T := tensorTaylorTest k l x χ y ψ
  let d := tensorTaylorMixedDerivative k l f
  let F (t s : ℝ) := d t s • T t s
  have hF : Continuous (uncurry F) := hd.smul (continuous_tensorTest_parameters k l x χ y ψ)
  have hFt (t : ℝ) : Continuous (F t) := by
    change Continuous (fun s : ℝ => uncurry F (t,s))
    exact hF.comp ((continuous_const : Continuous (fun _ : ℝ => t)).prodMk continuous_id)
  have hJ : Continuous (fun t => ∫ s in C..D,F t s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF C D
  have hW : tensorTaylorWindow x χ y ψ f hf = ∫ t in A..B,∫ s in C..D,F t s := by
    apply ContinuousMap.ext
    intro z
    let e : C(U × V,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ z
    change χ z.1*ψ z.2*f (x z.1) (y z.2) = e (∫ t in A..B,∫ s in C..D,F t s)
    rw [← e.intervalIntegral_comp_comm (hJ.intervalIntegrable A B)]
    have he (t : ℝ) : e (∫ s in C..D,F t s) = ∫ s in C..D,e (F t s) :=
      (e.intervalIntegral_comp_comm ((hFt t).intervalIntegrable C D)).symm
    simp_rw [he]
    rw [eq_integral_tensorTaylorKernel hk hl f hA hC h₁ hleft h₂ hbot (hx z.1) (hy z.2),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change (χ z.1*ψ z.2)*((truncatedTaylorKernel k (x z.1) t*truncatedTaylorKernel l (y z.2) s) • d t s) =
      d t s • ((χ z.1*truncatedTaylorKernel k (x z.1) t)*(ψ z.2*truncatedTaylorKernel l (y z.2) s))
    simp only [smul_eq_mul]
    ring
  rw [hW,← L.intervalIntegral_comp_comm (hJ.intervalIntegrable A B)]
  apply intervalIntegral.integral_congr
  intro t _
  change L (∫ s in C..D,F t s) = ∫ s in C..D,d t s • L (T t s)
  rw [← L.intervalIntegral_comp_comm ((hFt t).intervalIntegrable C D)]
  simp only [F,map_smul]
end
end H1.ShortC2
end
/- H1S1OrbitalPrefix -/
section
open Finset
namespace H1.ShortC2
private theorem sum_apply_prefix_difference {V E : Type*} [AddCommGroup V] [AddCommGroup E]
    (L : ℕ → V →+ E) (w : ℕ → V) (I : ℕ) :
    (∑ i ∈ range I, L i (w i)) = (∑ i ∈ range I, L i (w I)) +
      ∑ i ∈ range I, ∑ s ∈ range (i+1), L s (w i-w (i+1)) := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [sum_range_succ (fun i => L i (w i)),ih,sum_range_succ (fun i => L i (w (I+1))),
      sum_range_succ (fun i => ∑ s ∈ range (i+1), L s (w i-w (i+1))),
      sum_range_succ (fun s => L s (w I-w (I+1)))]
    simp only [map_sub,sum_sub_distrib]
    abel
theorem orbitalProfile_rectangle_prefix_identity {V E : Type*} [AddCommGroup V] [AddCommGroup E]
    (L : ℕ → ℕ → V →+ E) (w : ℕ → ℕ → V) (I J : ℕ)
    (hI : ∀ j, w I j = 0) (hJ : ∀ i, w i J = 0) :
    (∑ i ∈ range I, ∑ j ∈ range J, L i j (w i j)) =
      ∑ i ∈ range I, ∑ j ∈ range J, ∑ s ∈ range (i+1), ∑ t ∈ range (j+1),
        L s t ((w i j-w (i+1) j)-(w i (j+1)-w (i+1) (j+1))) := by
  have h₁ (j : ℕ) : (∑ i ∈ range I, L i j (w i j)) =
      ∑ i ∈ range I, ∑ s ∈ range (i+1), L s j (w i j-w (i+1) j) := by
    simpa only [hI,map_zero,sum_const_zero,zero_add] using
      sum_apply_prefix_difference (fun i => L i j) (fun i => w i j) I
  have h₂ (i s : ℕ) : (∑ j ∈ range J, L s j (w i j-w (i+1) j)) =
      ∑ j ∈ range J, ∑ t ∈ range (j+1), L s t ((w i j-w (i+1) j)-(w i (j+1)-w (i+1) (j+1))) := by
    simpa only [hJ,sub_self,map_zero,sum_const_zero,zero_add] using
      sum_apply_prefix_difference (L s) (fun j => w i j-w (i+1) j) J
  calc
    _ = ∑ j ∈ range J, ∑ i ∈ range I, L i j (w i j) := sum_comm
    _ = ∑ i ∈ range I, ∑ j ∈ range J, ∑ s ∈ range (i+1), L s j (w i j-w (i+1) j) := by
      simp_rw [h₁]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [h₂]
      exact sum_comm
end H1.ShortC2
end
/- H1S1TaylorPrefix -/
section
open Finset Function MeasureTheory Set Real
namespace H1.ShortC2
noncomputable section
def rectangleMixedDifference (d : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (d i j-d (i+1) j)-(d i (j+1)-d (i+1) (j+1))
private theorem sum_double_intervalIntegral_comm {ι : Type*} (Q : Finset ι)
    (F : ι → ℝ → ℝ → ℂ) (hF : ∀ q ∈ Q, Continuous (uncurry (F q))) (A B C D : ℝ) :
    (∑ q ∈ Q, ∫ t in A..B, ∫ s in C..D, F q t s) =
      ∫ t in A..B, ∫ s in C..D, ∑ q ∈ Q,F q t s := by
  have hOuter (q : ι) (hq : q ∈ Q) : Continuous (fun t => ∫ s in C..D,F q t s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (hF q hq) C D
  rw [← intervalIntegral.integral_finset_sum (fun q hq => (hOuter q hq).intervalIntegrable A B)]
  apply intervalIntegral.integral_congr
  intro t _
  exact (intervalIntegral.integral_finset_sum fun q hq => by
    have h : Continuous (fun s : ℝ => F q t s) := by
      change Continuous (fun s : ℝ => uncurry (F q) (t,s))
      exact (hF q hq).comp (continuous_const.prodMk continuous_id)
    exact h.intervalIntegrable C D).symm
theorem norm_sum_scalar_rectangle_le_of_prefix {ι : Type*} (Q : Finset ι) (I J : ℕ)
    (d : ι → ℕ → ℕ → ℝ) (G : ι → ℕ → ℕ → ℂ)
    (hd₁ : ∀ q ∈ Q, ∀ j, d q I j = 0) (hd₂ : ∀ q ∈ Q, ∀ i, d q i J = 0)
    (w : ℕ → ℕ → ℝ) (hw : ∀ i ∈ range I, ∀ j ∈ range J, 0 ≤ w i j)
    (hD : ∀ q ∈ Q, ∀ i ∈ range I, ∀ j ∈ range J, |rectangleMixedDifference (d q) i j| ≤ w i j)
    {K : ℝ} (hG : ∀ i ∈ range I, ∀ j ∈ range J,
      (∑ q ∈ Q, ‖∑ k ∈ range (i+1), ∑ l ∈ range (j+1), G q k l‖) ≤ K) :
    ‖∑ q ∈ Q, ∑ i ∈ range I, ∑ j ∈ range J, d q i j • G q i j‖ ≤
      (∑ i ∈ range I, ∑ j ∈ range J, w i j)*K := by
  have hEq (q : ι) (hq : q ∈ Q) :
      (∑ i ∈ range I, ∑ j ∈ range J, d q i j • G q i j) =
        ∑ i ∈ range I, ∑ j ∈ range J, rectangleMixedDifference (d q) i j •
          (∑ k ∈ range (i+1), ∑ l ∈ range (j+1), G q k l) := by
    let L (i j : ℕ) : ℝ →+ ℂ :=
      { toFun := fun c => c • G q i j
        map_zero' := zero_smul _ _
        map_add' := fun x y => add_smul x y _ }
    have he := orbitalProfile_rectangle_prefix_identity L (d q) I J (hd₁ q hq) (hd₂ q hq)
    simpa only [L,AddMonoidHom.coe_mk,ZeroHom.coe_mk,rectangleMixedDifference,Finset.smul_sum] using he
  have hOrd : (∑ q ∈ Q, ∑ i ∈ range I, ∑ j ∈ range J, rectangleMixedDifference (d q) i j •
      (∑ k ∈ range (i+1), ∑ l ∈ range (j+1), G q k l)) =
      ∑ i ∈ range I, ∑ j ∈ range J, ∑ q ∈ Q, rectangleMixedDifference (d q) i j •
        (∑ k ∈ range (i+1), ∑ l ∈ range (j+1), G q k l) :=
    calc
      _ = ∑ i ∈ range I, ∑ q ∈ Q, ∑ j ∈ range J, rectangleMixedDifference (d q) i j •
          (∑ k ∈ range (i+1), ∑ l ∈ range (j+1), G q k l) := sum_comm
      _ = _ := sum_congr rfl (fun _ _ => sum_comm)
  rw [sum_congr rfl hEq,hOrd]
  calc
    _ ≤ ∑ i ∈ range I, ∑ j ∈ range J, w i j*K := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => (norm_sum_le _ _).trans
        (sum_le_sum fun j hj => (norm_sum_le _ _).trans ?_))
      calc
        _ ≤ ∑ q ∈ Q, w i j*‖∑ k ∈ range (i+1), ∑ l ∈ range (j+1), G q k l‖ := by
          apply sum_le_sum
          intro q hq
          rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hD q hq i hi j hj) (norm_nonneg _)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hG i hi j hj) (hw i hi j hj)
    _ = _ := by simp only [Finset.sum_mul]
theorem norm_sum_pairing_taylor_prefix_le {ι U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [CompactSpace U] [CompactSpace V] (Q : Finset ι) (I J : ℕ)
    {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0) (x χ : C(U,ℝ)) (y ψ : C(V,ℝ))
    (f : ι → ℕ → ℕ → ℝ → ℝ → ℝ) (hf : ∀ q i j, Continuous (uncurry (f q i j)))
    (L : ι → ℕ → ℕ → C(U × V,ℝ) →L[ℝ] ℂ)
    {A B A₀ C D C₀ K : ℝ} (hAB : A ≤ B) (hCD : C ≤ D) (hA : A < A₀) (hC : C < C₀)
    (hx : ∀ u, x u ∈ Icc A B) (hy : ∀ v, y v ∈ Icc C D)
    (h₁ : ∀ q i j v, ContDiff ℝ (k+1:ℕ) (fun u => f q i j u v))
    (hleft : ∀ q i j v u, u < A₀ → f q i j u v = 0)
    (h₂ : ∀ q i j t, ContDiff ℝ (l+1:ℕ) (fun v => iteratedDeriv (k+1) (fun u => f q i j u v) t))
    (hbot : ∀ q i j u v, v < C₀ → f q i j u v = 0)
    (hd : ∀ q i j, Continuous (uncurry (tensorTaylorMixedDerivative k l (f q i j))))
    (h₀₁ : ∀ q j, f q I j = 0) (h₀₂ : ∀ q i, f q i J = 0)
    (w : ℕ → ℕ → ℝ) (hw : ∀ i ∈ range I, ∀ j ∈ range J, 0 ≤ w i j)
    (hΔ : ∀ q ∈ Q, ∀ i ∈ range I, ∀ j ∈ range J, ∀ t ∈ Icc A B, ∀ s ∈ Icc C D,
      |rectangleMixedDifference (fun i j => tensorTaylorMixedDerivative k l (f q i j) t s) i j| ≤ w i j)
    (hL : ∀ i ∈ range I, ∀ j ∈ range J, ∀ t ∈ Icc A B, ∀ s ∈ Icc C D,
      (∑ q ∈ Q, ‖∑ r ∈ range (i+1), ∑ p ∈ range (j+1), L q r p (tensorTaylorTest k l x χ y ψ t s)‖) ≤ K) :
    ‖∑ q ∈ Q, ∑ i ∈ range I, ∑ j ∈ range J,
      L q i j (tensorTaylorWindow x χ y ψ (f q i j) (hf q i j))‖ ≤
      (B-A)*(D-C)*((∑ i ∈ range I, ∑ j ∈ range J, w i j)*K) := by
  let T := tensorTaylorTest k l x χ y ψ
  let d (q : ι) (i j : ℕ) := tensorTaylorMixedDerivative k l (f q i j)
  let F (q : ι) (i j : ℕ) (t s : ℝ) := d q i j t s • L q i j (T t s)
  have hF (q : ι) (i j : ℕ) : Continuous (uncurry (F q i j)) :=
    (hd q i j).smul ((L q i j).continuous.comp (continuous_tensorTest_parameters k l x χ y ψ))
  have hEq (q : ι) (i j : ℕ) : L q i j (tensorTaylorWindow x χ y ψ (f q i j) (hf q i j)) =
      ∫ t in A..B, ∫ s in C..D, F q i j t s :=
    tensorTaylorWindow_pairing_integral hk hl x χ y ψ (f q i j) (hf q i j)
      (L q i j) hA hC hx hy (h₁ q i j) (hleft q i j) (h₂ q i j) (hbot q i j) (hd q i j)
  have hz (t s : ℝ) : tensorTaylorMixedDerivative k l 0 t s = 0 := by
    simp only [tensorTaylorMixedDerivative,Pi.zero_apply,iteratedDeriv_const,ite_self]
  have hD₁ (t s : ℝ) (q : ι) (j : ℕ) : d q I j t s = 0 := by
    change tensorTaylorMixedDerivative k l (f q I j) t s = 0
    rw [h₀₁]
    exact hz t s
  have hD₂ (t s : ℝ) (q : ι) (i : ℕ) : d q i J t s = 0 := by
    change tensorTaylorMixedDerivative k l (f q i J) t s = 0
    rw [h₀₂]
    exact hz t s
  have hRep : (∑ q ∈ Q, ∑ i ∈ range I, ∑ j ∈ range J,
      L q i j (tensorTaylorWindow x χ y ψ (f q i j) (hf q i j))) =
      ∫ t in A..B, ∫ s in C..D, ∑ q ∈ Q, ∑ i ∈ range I, ∑ j ∈ range J, F q i j t s := by
    simp only [hEq]
    have hJ (q : ι) (i : ℕ) := sum_double_intervalIntegral_comm (range J) (F q i)
      (fun j _ => hF q i j) A B C D
    simp only [hJ]
    have hFc (q : ι) (i : ℕ) : Continuous (fun p : ℝ × ℝ => ∑ j ∈ range J,F q i j p.1 p.2) :=
      continuous_finset_sum _ fun j _ => hF q i j
    have hI (q : ι) := sum_double_intervalIntegral_comm (range I) (fun i t s => ∑ j ∈ range J,F q i j t s)
      (fun i _ => hFc q i) A B C D
    simp only [hI]
    exact sum_double_intervalIntegral_comm Q (fun q t s => ∑ i ∈ range I,∑ j ∈ range J,F q i j t s)
      (fun q _ => continuous_finset_sum _ fun i _ => hFc q i) A B C D
  have hPt (t : ℝ) (ht : t ∈ Icc A B) (s : ℝ) (hs : s ∈ Icc C D) :
      ‖∑ q ∈ Q, ∑ i ∈ range I, ∑ j ∈ range J, F q i j t s‖ ≤
        (∑ i ∈ range I, ∑ j ∈ range J, w i j)*K := by
    exact norm_sum_scalar_rectangle_le_of_prefix Q I J (fun q i j => d q i j t s)
      (fun q i j => L q i j (T t s)) (fun q _ j => hD₁ t s q j) (fun q _ i => hD₂ t s q i)
      w hw (fun q hq i hi j hj => hΔ q hq i hi j hj t ht s hs) (fun i hi j hj => hL i hi j hj t ht s hs)
  rw [hRep]
  let H := (∑ i ∈ range I, ∑ j ∈ range J, w i j)*K
  have hIn (t : ℝ) (ht : t ∈ Icc A B) :
      ‖∫ s in C..D,∑ q ∈ Q,∑ i ∈ range I,∑ j ∈ range J,F q i j t s‖ ≤ H*(D-C) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := C) (b := D) (C := H)
      (f := fun s => ∑ q ∈ Q,∑ i ∈ range I,∑ j ∈ range J,F q i j t s)
      (fun s hs => hPt t ht s (Ioc_subset_Icc_self (uIoc_of_le hCD ▸ hs)))
    rwa [abs_of_nonneg (sub_nonneg.mpr hCD)] at hh
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := A) (b := B) (C := H*(D-C))
    (f := fun t => ∫ s in C..D,∑ q ∈ Q,∑ i ∈ range I,∑ j ∈ range J,F q i j t s)
    (fun t ht => hIn t (Ioc_subset_Icc_self (uIoc_of_le hAB ▸ ht)))
  rw [abs_of_nonneg (sub_nonneg.mpr hAB)] at hh
  exact hh.trans_eq (by dsimp only [H]; ring)
end
end H1.ShortC2
end
/- H1S1OrbitalPairing -/
section
open Function MeasureTheory Real Set
open H1Head.BFI
namespace H1.ShortC2
noncomputable section
variable {A Z : Type*} [MeasurableSpace A] [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
private theorem integrable_profile_weight {μ : Measure A} {p : A → Z} (hp : Measurable p)
    {g : A → ℂ} (hg : Integrable g μ) (f : C(Z,ℝ)) : Integrable (fun z => f (p z) • g z) μ := by
  refine ((hg.norm).const_mul ‖f‖).mono' ?_ ?_
  · exact ((f.continuous.measurable.comp hp).aestronglyMeasurable.smul hg.aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun z => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _))
def profileIntegralCLM (μ : Measure A) (p : A → Z) (hp : Measurable p) (g : A → ℂ) (hg : Integrable g μ) :
    C(Z,ℝ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ z, f (p z) • g z ∂μ
      map_add' := fun f h => by
        simp only [ContinuousMap.add_apply,add_smul]
        exact integral_add (integrable_profile_weight hp hg f) (integrable_profile_weight hp hg h)
      map_smul' := fun r f => by
        simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_smul,integral_smul,RingHom.id_apply] }
    (∫ z, ‖g z‖ ∂μ) (fun f => by
      calc
        _ ≤ ∫ z, ‖f (p z) • g z‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, ‖f‖*‖g z‖ ∂μ := integral_mono (integrable_profile_weight hp hg f).norm
          (hg.norm.const_mul ‖f‖) (fun z => by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _))
        _ = _ := by rw [integral_const_mul,mul_comm])
section Orbital
variable {a b : ℝ}
def clampOrbitalHeight (hab : a ≤ b) (u : ℝ) : Icc a b :=
  ⟨max a (min b u),le_max_left _ _,max_le hab (min_le_left _ _)⟩
private theorem continuous_clampOrbitalHeight (hab : a ≤ b) : Continuous (clampOrbitalHeight hab) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
theorem clampOrbitalHeight_of_mem (hab : a ≤ b) {u : ℝ} (hu : u ∈ Icc a b) :
    (clampOrbitalHeight hab u : ℝ) = u := by
  change max a (min b u) = u
  rw [min_eq_right hu.2,max_eq_right hu.1]
def orbitalHeightBox (n m a b : ℝ) : Set (ℝ × ℝ) :=
  Icc a b ×ˢ Icc (-sqrt (m*b/(n*a))) (sqrt (m*b/(n*a)))
private theorem orbital_support_bound {n m c : ℝ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    (ha : 0 < a) {u ξ : ℝ} (hu : u ∈ Icc a b)
    (hv : gramSecondHeight (m*u/n) (c*u/n) ξ ∈ Icc a b) : (u,ξ) ∈ orbitalHeightBox n m a b := by
  let d := ξ^2+(c*u/n)^2
  have hu₀ : 0 < u := ha.trans_le hu.1
  have hd : 0 < d := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (div_pos (mul_pos hc hu₀) hn))
  have h := (le_div_iff₀ hd).1 (show a ≤ (m*u/n)/d from hv.1)
  have hd' : ξ^2 ≤ d := le_add_of_nonneg_right (sq_nonneg _)
  have hξ : ξ^2 ≤ m*b/(n*a) := by
    rw [← div_div]
    apply (le_div_iff₀ ha).2
    rw [mul_comm (ξ^2) a]
    exact ((mul_le_mul_of_nonneg_left hd' ha.le).trans h).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 hm.le) hn.le)
  have hR := sqrt_le_sqrt hξ
  rw [sqrt_sq_eq_abs] at hR
  exact ⟨hu,abs_le.1 hR⟩
private theorem orbitalDensity_continuousOn {n m c : ℝ} (hn : 0 < n) (hc : 0 < c)
    (ε₁ ε₂ : ℝ) {w : ℝ → ℝ → ℂ} (hw : Continuous (uncurry w)) :
    ContinuousOn (uncurry (gramUnfoldedIntegrand n m c ε₁ ε₂ w)) (Ioi 0 ×ˢ (univ : Set ℝ)) := by
  let S := Ioi (0:ℝ) ×ˢ (univ : Set ℝ)
  let D (x : ℝ × ℝ) := x.2^2+(c*x.1/n)^2
  have hD : Continuous D := by dsimp only [D]; fun_prop
  have hD₀ (x : ℝ × ℝ) (hx : x ∈ S) : D x ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos
      (div_pos (mul_pos hc (show 0 < x.1 from hx.1)) hn))).ne'
  have hq (k : ℝ) : ContinuousOn (fun x : ℝ × ℝ => k/D x) S := continuous_const.continuousOn.div hD.continuousOn hD₀
  have hHeight : ContinuousOn (fun x : ℝ × ℝ => (m*x.1/n)/D x) S :=
    ((continuous_fst.const_mul m).div_const n).continuousOn.div hD.continuousOn hD₀
  have hPhase : ContinuousOn (fun x : ℝ × ℝ => gramUnfoldedPhase n m c ε₁ ε₂ x.1 x.2) S :=
    (continuous_snd.div_const c).continuousOn.mul (continuous_const.continuousOn.add (hq _))
  have hChar : Continuous gramFourierCharacter := by unfold gramFourierCharacter; fun_prop
  have hFac : ContinuousOn (fun x : ℝ × ℝ => n/(x.1^2*sqrt (n*m))) S := by
    by_cases h : sqrt (n*m) = 0
    · simp only [h,mul_zero,div_zero,continuousOn_const]
    exact continuous_const.continuousOn.div ((continuous_fst.pow 2).mul_const _).continuousOn
      (fun x hx => mul_ne_zero (pow_ne_zero _ (show 0 < x.1 from hx.1).ne') h)
  exact hFac.smul ((hw.comp_continuousOn (continuous_fst.continuousOn.prodMk hHeight)).mul (hChar.comp_continuousOn hPhase))
theorem exists_orbitalProfilePairing {n m c : ℝ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    (ha : 0 < a) (hab : a ≤ b) (ε₁ ε₂ : ℝ)
    (χ ψ : ℝ → ℝ) (hχ : Continuous χ) (hψ : Continuous ψ)
    (hχs : ∀ u ∉ Icc a b, χ u = 0) (hψs : ∀ u ∉ Icc a b, ψ u = 0) :
    letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
    ∃ L : C(Icc a b × Icc a b,ℝ) →L[ℝ] ℂ,
      ∀ f : C(Icc a b × Icc a b,ℝ),
      L f = ∫ u in Ioi (0:ℝ), ∫ ξ, gramUnfoldedIntegrand n m c ε₁ ε₂
        (fun u v => ((χ u*ψ v*f (clampOrbitalHeight hab u,clampOrbitalHeight hab v):ℝ):ℂ)) u ξ := by
  letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  let R := sqrt (m*b/(n*a))
  let D := orbitalHeightBox n m a b
  let v (z : ℝ × ℝ) := gramSecondHeight (m*z.1/n) (c*z.1/n) z.2
  let q (z : ℝ × ℝ) := (clampOrbitalHeight hab z.1,clampOrbitalHeight hab (v z))
  have hvm : Measurable v := by unfold v gramSecondHeight; fun_prop
  have hq : Measurable q := ((continuous_clampOrbitalHeight hab).measurable.comp measurable_fst).prodMk
    ((continuous_clampOrbitalHeight hab).measurable.comp hvm)
  let k := uncurry (gramUnfoldedIntegrand n m c ε₁ ε₂ (fun u v => ((χ u*ψ v:ℝ):ℂ)))
  have hW : Continuous (uncurry (fun u v => ((χ u*ψ v:ℝ):ℂ))) := by unfold uncurry; fun_prop
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hkC : ContinuousOn k D := (orbitalDensity_continuousOn hn hc ε₁ ε₂ hW).mono
    (fun _ hz => ⟨ha.trans_le hz.1.1,mem_univ _⟩)
  have hkp : IntegrableOn k D := hkC.integrableOn_compact hD
  refine ⟨profileIntegralCLM (volume.restrict D) q hq k hkp,?_⟩
  intro f
  let W (u v : ℝ) := ((χ u*ψ v*f (clampOrbitalHeight hab u,clampOrbitalHeight hab v):ℝ):ℂ)
  let G := uncurry (gramUnfoldedIntegrand n m c ε₁ ε₂ W)
  have hE (z : ℝ × ℝ) : f (q z) • k z = G z := by
    simp only [q,k,G,W,uncurry,gramUnfoldedIntegrand,v,Complex.real_smul,Complex.ofReal_mul]
    ring
  change (∫ z in D, f (q z) • k z) = ∫ u in Ioi (0:ℝ), ∫ ξ,G (u,ξ)
  simp_rw [hE]
  have hG : IntegrableOn G D := by
    have hi : Integrable (fun z => f (q z) • k z) (volume.restrict D) :=
      integrable_profile_weight (p := q) hq hkp f
    simp only [hE] at hi
    exact hi
  have hvProd : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := Measure.volume_eq_prod ℝ ℝ
  change (∫ z in Icc a b ×ˢ Icc (-R) R,G z) = _
  rw [hvProd,setIntegral_prod _ (hvProd ▸ hG)]
  have hSupport (u ξ : ℝ) (hnz : G (u,ξ) ≠ 0) : (u,ξ) ∈ D := by
    have hu : u ∈ Icc a b := by
      by_contra h
      apply hnz
      simp only [G,W,uncurry,gramUnfoldedIntegrand,hχs _ h,zero_mul,Complex.ofReal_zero,smul_zero]
    have hv : v (u,ξ) ∈ Icc a b := by
      by_contra h
      apply hnz
      simp only [G,W,uncurry,gramUnfoldedIntegrand,show gramSecondHeight (m*u/n) (c*u/n) ξ = v (u,ξ) from rfl,
        hψs _ h,mul_zero,zero_mul,Complex.ofReal_zero,smul_zero]
    exact orbital_support_bound hn hm hc ha hu hv
  calc
    _ = ∫ u in Icc a b, ∫ ξ,G (u,ξ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u _
      change _ = ∫ ξ,G (u,ξ)
      conv_rhs => rw [← setIntegral_univ]
      exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _) (fun ξ hξ =>
        not_ne_iff.1 (fun hz => hξ.2 (hSupport u ξ hz).2))).symm
    _ = _ := (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hu => ha.trans_le hu.1) (fun u hu => by
        have he (ξ : ℝ) : G (u,ξ) = 0 := not_ne_iff.1 (fun hz => hu.2 (hSupport u ξ hz).1)
        simp only [he,integral_zero])).symm
end Orbital
end
end H1.ShortC2
end
/- H1S1SwappedFrequencyWeights -/
section
open Finset Real Set
namespace H1.ShortC2
noncomputable section
def frequencyPrefixWeight (P : ℝ) (I i : ℕ) : ℝ := if i+1 < I then P⁻¹ else 1
theorem frequencyPrefixWeight_nonneg {P : ℝ} (hP : 0 < P) (I i : ℕ) : 0 ≤ frequencyPrefixWeight P I i := by
  unfold frequencyPrefixWeight
  split <;> positivity
theorem sum_frequencyPrefixWeight_le {P : ℝ} (hP : 0 < P) {I : ℕ} (hI : (I:ℝ) ≤ 2*P) :
    (∑ i ∈ range I,frequencyPrefixWeight P I i) ≤ 3 := by
  cases I with
  | zero => simp
  | succ I =>
    rw [sum_range_succ]
    have hEnd : frequencyPrefixWeight P (I+1) I = 1 := if_neg (lt_irrefl _)
    have hPre (i : ℕ) (hi : i ∈ range I) : frequencyPrefixWeight P (I+1) i = P⁻¹ :=
      if_pos (Nat.succ_lt_succ (mem_range.1 hi))
    rw [hEnd,sum_congr rfl hPre,sum_const,card_range,nsmul_eq_mul]
    have hI' : (I:ℝ) ≤ 2*P := by
      have h : (I:ℝ) ≤ (I.succ:ℝ) := Nat.cast_le.2 (Nat.le_succ _)
      exact h.trans hI
    have hh := mul_le_mul_of_nonneg_right hI' (inv_nonneg.2 hP.le)
    rw [mul_assoc 2,mul_inv_cancel₀ hP.ne',mul_one] at hh
    linarith only [hh]
end
end H1.ShortC2
end
/- H1S1SwappedTaylorDerivatives -/
section
open Function Set
namespace H1.ShortC2
noncomputable section
theorem contDiffOn_first_height_derivatives {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] {U : Set H} (hU : IsOpen U) {f : H → ℝ → ℝ → ℝ} (k d : ℕ)
    (hf : ContDiffOn ℝ (k+d:ℕ) (fun p : H × ℝ × ℝ => f p.1 p.2.1 p.2.2) (U ×ˢ univ)) :
    ContDiffOn ℝ (d:ℕ) (fun p : H × ℝ × ℝ => iteratedDeriv k (fun x => f p.1 x p.2.2) p.2.1)
      (U ×ˢ univ) := by
  let V := U ×ˢ (univ : Set ℝ)
  let F (q : H × ℝ) (x : ℝ) := f q.1 x q.2
  let P (q : (H × ℝ) × ℝ) : H × ℝ × ℝ := (q.1.1,q.2,q.1.2)
  have hP : ContDiff ℝ (k+d:ℕ) P := by dsimp only [P]; fun_prop
  have hF : ContDiffOn ℝ (k+d:ℕ) (uncurry F) (V ×ˢ univ) :=
    hf.comp hP.contDiffOn (fun _ hz => ⟨hz.1.1,mem_univ _⟩)
  have hD := contDiffOn_iteratedDeriv_family (hU.prod isOpen_univ) k d hF
  let inv (p : H × ℝ × ℝ) : (H × ℝ) × ℝ := ((p.1,p.2.2),p.2.1)
  have hInv : ContDiff ℝ (d:ℕ) inv := by dsimp only [inv]; fun_prop
  exact hD.comp hInv.contDiffOn (fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩)
theorem contDiffOn_tensorTaylorMixedDerivative_family {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] {U : Set H} (hU : IsOpen U) {f : H → ℝ → ℝ → ℝ} (k l d : ℕ)
    (hf : ContDiffOn ℝ ((k+1)+(l+1+d):ℕ) (fun p : H × ℝ × ℝ => f p.1 p.2.1 p.2.2) (U ×ˢ univ)) :
    ContDiffOn ℝ (d:ℕ) (fun p : H × ℝ × ℝ => tensorTaylorMixedDerivative k l (f p.1) p.2.1 p.2.2)
      (U ×ˢ univ) := by
  have h₁ : ContDiffOn ℝ (l+1+d:ℕ) (fun p : H × ℝ × ℝ =>
      iteratedDeriv (k+1) (fun x => f p.1 x p.2.2) p.2.1) (U ×ˢ univ) :=
    contDiffOn_first_height_derivatives (f := f) hU (k+1) (l+1+d) hf
  let V := U ×ˢ (univ : Set ℝ)
  let F (q : H × ℝ) (y : ℝ) := iteratedDeriv (k+1) (fun x => f q.1 x y) q.2
  let P (q : (H × ℝ) × ℝ) : H × ℝ × ℝ := (q.1.1,q.1.2,q.2)
  have hP : ContDiff ℝ (l+1+d:ℕ) P := by dsimp only [P]; fun_prop
  have hF : ContDiffOn ℝ (l+1+d:ℕ) (uncurry F) (V ×ˢ univ) :=
    h₁.comp hP.contDiffOn (fun _ hz => ⟨hz.1.1,mem_univ _⟩)
  have hD := contDiffOn_iteratedDeriv_family (hU.prod isOpen_univ) (l+1) d hF
  let inv (p : H × ℝ × ℝ) : (H × ℝ) × ℝ := ((p.1,p.2.1),p.2.2)
  have hInv : ContDiff ℝ (d:ℕ) inv := by dsimp only [inv]; fun_prop
  have hCompose := hD.comp (hInv.contDiffOn (s := U ×ˢ univ))
    (fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩)
  exact hCompose
private theorem contDiffOn_directional_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} {k : ℕ} (hf : ContDiffOn ℝ (k+1:ℕ) f U) (v : E) :
    ContDiffOn ℝ (k:ℕ) (fun z => fderiv ℝ f z v) U :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hU (by rw [Nat.cast_add,Nat.cast_one]))
theorem exists_frequency_derivative_bounds {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set (H × ℝ × ℝ)} (hU : IsOpen U) {D : Set H} (hD : IsCompact D)
    (hSub : D ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (1:ℝ) 2) ⊆ U)
    (f : H → ℝ → ℝ → ℝ) (hf : ContDiffOn ℝ (2:ℕ) (fun p : H × ℝ × ℝ => f p.1 p.2.1 p.2.2) U) :
    ∃ M ≥ 0, ∃ f₁ f₂ f₁₂ : H → ℝ → ℝ → ℝ, ∀ p ∈ D,
      (∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (fun t => f p t y) (f₁ p x y) x) ∧
      (∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (f p x) (f₂ p x y) y) ∧
      (∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (f₁ p x) (f₁₂ p x y) y) ∧
      (∀ y ∈ Icc (1:ℝ) 2, ContinuousOn (fun x => f₁ p x y) (Icc (1:ℝ) 2)) ∧
      (∀ x ∈ Icc (1:ℝ) 2, ContinuousOn (f₁₂ p x) (Icc (1:ℝ) 2)) ∧
      (∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2,
        |f p x y| ≤ M ∧ |f₁ p x y| ≤ M ∧ |f₂ p x y| ≤ M ∧ |f₁₂ p x y| ≤ M) := by
  let v₁ : H × ℝ × ℝ := (0,1,0)
  let v₂ : H × ℝ × ℝ := (0,0,1)
  let F (p : H × ℝ × ℝ) := f p.1 p.2.1 p.2.2
  let F₁ (p : H × ℝ × ℝ) := fderiv ℝ F p v₁
  let F₂ (p : H × ℝ × ℝ) := fderiv ℝ F p v₂
  let F₁₂ (p : H × ℝ × ℝ) := fderiv ℝ F₁ p v₂
  have hF₁ : ContDiffOn ℝ (1:ℕ) F₁ U := contDiffOn_directional_derivative hU (k := 1) hf v₁
  have hF₂ : ContDiffOn ℝ (1:ℕ) F₂ U := contDiffOn_directional_derivative hU (k := 1) hf v₂
  have hF₁₂ : ContDiffOn ℝ (0:ℕ) F₁₂ U := contDiffOn_directional_derivative hU (k := 0) hF₁ v₂
  let S := D ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (1:ℝ) 2)
  have hS : IsCompact S := hD.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M₀,hM₀⟩ := hS.exists_bound_of_continuousOn (hf.continuousOn.mono hSub)
  obtain ⟨M₁,hM₁⟩ := hS.exists_bound_of_continuousOn (hF₁.continuousOn.mono hSub)
  obtain ⟨M₂,hM₂⟩ := hS.exists_bound_of_continuousOn (hF₂.continuousOn.mono hSub)
  obtain ⟨M₁₂,hM₁₂⟩ := hS.exists_bound_of_continuousOn (hF₁₂.continuousOn.mono hSub)
  let M := max 0 (max (max M₀ M₁) (max M₂ M₁₂))
  refine ⟨M,le_max_left _ _,fun p x y => F₁ (p,x,y),fun p x y => F₂ (p,x,y),fun p x y => F₁₂ (p,x,y),?_⟩
  intro p hp
  have hMem (x y : ℝ) (hx : x ∈ Icc (1:ℝ) 2) (hy : y ∈ Icc (1:ℝ) 2) : (p,x,y) ∈ U := hSub ⟨hp,hx,hy⟩
  have hl (x y : ℝ) : HasDerivAt (fun t : ℝ => (p,t,y)) v₁ x := by
    let L := (ContinuousLinearMap.inr ℝ H (ℝ × ℝ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
    simpa only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk,zero_add,add_zero,v₁] using ((L.hasFDerivAt (x := x)).add_const (p,0,y)).hasDerivAt
  have hr (x y : ℝ) : HasDerivAt (fun t : ℝ => (p,x,t)) v₂ y := by
    let L := (ContinuousLinearMap.inr ℝ H (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
    simpa only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk,zero_add,add_zero,v₂] using ((L.hasFDerivAt (x := y)).add_const (p,x,0)).hasDerivAt
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy
    exact ((hf.differentiableOn (by norm_num) (p,x,y) (hMem x y hx hy)).differentiableAt
      (hU.mem_nhds (hMem x y hx hy))).hasFDerivAt.comp_hasDerivAt x (hl x y)
  · intro x hx y hy
    exact ((hf.differentiableOn (by norm_num) (p,x,y) (hMem x y hx hy)).differentiableAt
      (hU.mem_nhds (hMem x y hx hy))).hasFDerivAt.comp_hasDerivAt y (hr x y)
  · intro x hx y hy
    exact ((hF₁.differentiableOn (by norm_num) (p,x,y) (hMem x y hx hy)).differentiableAt
      (hU.mem_nhds (hMem x y hx hy))).hasFDerivAt.comp_hasDerivAt y (hr x y)
  · intro y hy
    exact hF₁.continuousOn.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun x hx => hMem x y hx hy)
  · intro x hx
    exact hF₁₂.continuousOn.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun y hy => hMem x y hx hy)
  · intro x hx y hy
    have hs : (p,x,y) ∈ S := ⟨hp,hx,hy⟩
    have hb₀ : M₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hb₁ : M₁ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hb₂ : M₂ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hb₁₂ : M₁₂ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨(Real.norm_eq_abs _ ▸ hM₀ _ hs).trans hb₀,(Real.norm_eq_abs _ ▸ hM₁ _ hs).trans hb₁,
      (Real.norm_eq_abs _ ▸ hM₂ _ hs).trans hb₂,(Real.norm_eq_abs _ ▸ hM₁₂ _ hs).trans hb₁₂⟩
end
end H1.ShortC2
end
/- H1S1CompletedPoissonSource -/
section
open Real Set
open scoped FourierTransform ContDiff Topology
open H1Head.BFI H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
def completedPoissonAbelSource (w : ℝ → ℂ) (ρ ν p : ℝ) : ℂ :=
  if 0 < p then
    w (ρ/sqrt p) * (𝓕 dyadicCutoffSchwartz) (ν*(sqrt p/ρ))/((2*sqrt p:ℝ):ℂ)
  else 0
theorem completedPoissonAbelSource_smoothOn {w : ℝ → ℂ} {a b : ℝ}
    (hw : ContDiff ℝ ∞ w) (hb : 0 < b)
    (hws : ∀ u ∉ Set.Icc a b, w u = 0) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => completedPoissonAbelSource w z.1 z.2.1 z.2.2)
      {z | 0 < z.1} := by
  let s : Set (ℝ × ℝ × ℝ) := {z | 0 < z.1}
  let p (z : ℝ × ℝ × ℝ) := z.2.2
  let ρ (z : ℝ × ℝ × ℝ) := z.1
  let ν (z : ℝ × ℝ × ℝ) := z.2.1
  have hs : IsOpen s := isOpen_lt continuous_const continuous_fst
  have hp : ContDiff ℝ ∞ p := contDiff_snd.comp contDiff_snd
  have hρ : ContDiff ℝ ∞ ρ := contDiff_fst
  have hν : ContDiff ℝ ∞ ν := contDiff_fst.comp contDiff_snd
  let F := fun z : ℝ × ℝ × ℝ => completedPoissonAbelSource w (ρ z) (ν z) (p z)
  change ContDiffOn ℝ ∞ F s
  intro z hz
  rcases lt_or_ge 0 (p z) with hzP | hzP
  · let t : Set (ℝ × ℝ × ℝ) := s ∩ {x | 0 < p x}
    have ht : IsOpen t := hs.inter (isOpen_lt continuous_const hp.continuous)
    have hzt : z ∈ t := ⟨hz,hzP⟩
    have hpS : ContDiffOn ℝ ∞ (fun x => sqrt (p x)) t :=
      hp.contDiffOn.sqrt (fun x hx => (show 0 < p x from hx.2).ne')
    have hArg₁ : ContDiffOn ℝ ∞ (fun x => ρ x/sqrt (p x)) t :=
      hρ.contDiffOn.div hpS (fun x hx => (sqrt_pos.2 (show 0 < p x from hx.2)).ne')
    have hArg₂ : ContDiffOn ℝ ∞ (fun x => ν x*(sqrt (p x)/ρ x)) t :=
      hν.contDiffOn.mul (hpS.div hρ.contDiffOn (fun x hx => (show 0 < ρ x from hx.1).ne'))
    have hHat : ContDiff ℝ ∞ (fun x : ℝ => (𝓕 dyadicCutoffSchwartz) x) := (𝓕 dyadicCutoffSchwartz).smooth'
    have hNum : ContDiffOn ℝ ∞ (fun x =>
        w (ρ x/sqrt (p x)) * (𝓕 dyadicCutoffSchwartz) (ν x*(sqrt (p x)/ρ x))) t :=
      (hw.comp_contDiffOn hArg₁).mul (hHat.comp_contDiffOn hArg₂)
    have hDen : ContDiffOn ℝ ∞ (fun x => 2*sqrt (p x)) t := contDiff_const.contDiffOn.mul hpS
    have hDenInv : ContDiffOn ℝ ∞ (fun x => (((2*sqrt (p x))⁻¹:ℝ):ℂ)) t :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hDen.inv (fun x hx =>
        (mul_pos (by norm_num : (0:ℝ) < 2) (sqrt_pos.2 (show 0 < p x from hx.2))).ne'))
    have hForm : ContDiffOn ℝ ∞ (fun x =>
        w (ρ x/sqrt (p x)) * (𝓕 dyadicCutoffSchwartz) (ν x*(sqrt (p x)/ρ x)) /
          ((2*sqrt (p x):ℝ):ℂ)) t := by
      simpa only [Complex.ofReal_inv,div_eq_mul_inv] using hNum.mul hDenInv
    have hF : ContDiffOn ℝ ∞ F t :=
      hForm.congr (fun x hx => if_pos (show 0 < p x from hx.2))
    exact ((hF z hzt).contDiffAt (ht.mem_nhds hzt)).contDiffWithinAt
  · let t : Set (ℝ × ℝ × ℝ) := {x | b*sqrt (p x) < ρ x}
    have ht : IsOpen t := isOpen_lt ((continuous_sqrt.comp hp.continuous).const_mul b) hρ.continuous
    have hzt : z ∈ t := by
      change b*sqrt (p z) < ρ z
      rw [sqrt_eq_zero_of_nonpos hzP,mul_zero]
      exact hz
    have he : F =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [ht.mem_nhds hzt] with x hx
      by_cases h : 0 < p x
      · have hb' : b < ρ x/sqrt (p x) := (lt_div_iff₀ (sqrt_pos.2 h)).2 hx
        simp only [F,completedPoissonAbelSource,if_pos h,hws _ (fun h => hb'.not_ge h.2),zero_mul,zero_div]
      · exact if_neg h
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
theorem completedPoissonAbelSource_support {w : ℝ → ℂ} {a b ρ ν p : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hρ : 0 < ρ) (hw : ∀ u ∉ Set.Icc a b, w u = 0) (hp : completedPoissonAbelSource w ρ ν p ≠ 0) :
    p ∈ Set.Icc ((ρ/b)^2) ((ρ/a)^2) := by
  have hp₀ : 0 < p := lt_of_not_ge fun h => hp (if_neg (not_lt_of_ge h))
  have hs := sqrt_pos.2 hp₀
  have hb := ha.trans_le hab
  have harg : ρ/sqrt p ∈ Set.Icc a b := by
    by_contra h
    exact hp (by simp only [completedPoissonAbelSource,if_pos hp₀,hw _ h,zero_mul,zero_div])
  have hlo : ρ/b ≤ sqrt p := (div_le_iff₀ hb).2 (by
    simpa only [mul_comm] using (div_le_iff₀ hs).1 harg.2)
  have hhi : sqrt p ≤ ρ/a := (le_div_iff₀ ha).2 (by
    simpa only [mul_comm] using (le_div_iff₀ hs).1 harg.1)
  exact ⟨(pow_le_pow_left₀ (div_nonneg hρ.le hb.le) hlo 2).trans_eq (sq_sqrt hp₀.le),
    (sq_sqrt hp₀.le).symm.le.trans (pow_le_pow_left₀ hs.le hhi 2)⟩
theorem completedPoissonAbelSource_evaluate {c C X ζ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hX : 0 < X) (hζ : 0 < ζ) (D : ℝ) (j : ℤ) (w : ℝ → ℂ) :
    let T := ζ/c
    let ρ := ζ/(C*X)
    let ν := (D/C)*j
    let F := completedPoissonAbelSource w ρ ν
    ((2*(T/X):ℝ):ℂ)*F ((T/X)^2) = w (c/C)*(𝓕 dyadicCutoffSchwartz) ((D/c)*j) := by
  let T := ζ/c
  let ρ := ζ/(C*X)
  let ν := (D/C)*j
  have hTX : 0 < T/X := div_pos (div_pos hζ hc) hX
  have hArg₁ : ρ/(T/X) = c/C := by dsimp only [ρ,T]; field_simp
  have hArg₂ : ν*((T/X)/ρ) = (D/c)*j := by dsimp only [ρ,T,ν]; field_simp
  change ((2*(T/X):ℝ):ℂ)*completedPoissonAbelSource w ρ ν ((T/X)^2) = _
  rw [completedPoissonAbelSource,if_pos (sq_pos_of_pos hTX),sqrt_sq hTX.le,hArg₁,hArg₂]
  have hden : ((2*(T/X):ℝ):ℂ) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num : (0:ℝ) < 2) hTX).ne'
  rw [← mul_div_assoc]
  exact mul_div_cancel_left₀ _ hden
theorem bfiPoissonWeight_eq_completedAbelSource {c C D r X : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hr : 0 < r) (hX : 0 < X) {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0) (w : ℝ → ℂ) :
    let ζ := sqrt ((j.natAbs:ℝ)*n.natAbs)/sqrt r
    let ρ := ζ/(C*X)
    let ν := (D/C)*j
    let T := gramScale (j.natAbs:ℝ) (n.natAbs:ℝ) (c*sqrt r)
    let F := completedPoissonAbelSource w ρ ν
    w (c/C)*bfiPoissonWeight D c j =
      (D*sqrt r) • ((c*sqrt r)⁻¹ •
        (((2*T*scaledAbelSource (fun p => (F p).re) X (T^2):ℝ):ℂ)+
          ((2*T*scaledAbelSource (fun p => (F p).im) X (T^2):ℝ):ℂ)*Complex.I)) := by
  let ζ := sqrt ((j.natAbs:ℝ)*n.natAbs)/sqrt r
  let T := gramScale (j.natAbs:ℝ) (n.natAbs:ℝ) (c*sqrt r)
  let ρ := ζ/(C*X)
  let ν := (D/C)*j
  let F := completedPoissonAbelSource w ρ ν
  have hr₀ := sqrt_pos.2 hr
  have hζ : 0 < ζ := div_pos (sqrt_pos.2 (mul_pos (Nat.cast_pos.2 (Int.natAbs_pos.2 hj))
    (Nat.cast_pos.2 (Int.natAbs_pos.2 hn)))) hr₀
  have hT : ζ/c = T := by
    dsimp only [ζ,T,gramScale]
    rw [div_div,mul_comm (sqrt r) c]
  have hEval := completedPoissonAbelSource_evaluate hc hC hX hζ D j w
  dsimp only at hEval
  change ((2*((ζ/c)/X):ℝ):ℂ)*F (((ζ/c)/X)^2) = _ at hEval
  rw [hT] at hEval
  change _ = (D*sqrt r) • ((c*sqrt r)⁻¹ •
    (((2*T*scaledAbelSource (fun p => (F p).re) X (T^2):ℝ):ℂ)+
      ((2*T*scaledAbelSource (fun p => (F p).im) X (T^2):ℝ):ℂ)*Complex.I))
  have hSource :
      (((2*T*scaledAbelSource (fun p => (F p).re) X (T^2):ℝ):ℂ)+
        ((2*T*scaledAbelSource (fun p => (F p).im) X (T^2):ℝ):ℂ)*Complex.I) =
        ((2*(T/X):ℝ):ℂ)*F ((T/X)^2) := by
    rw [scaledAbelSource,scaledAbelSource,← div_pow]
    conv_rhs => rw [← Complex.re_add_im (F ((T/X)^2))]
    push_cast
    ring
  rw [hSource,hEval,bfiPoissonWeight]
  simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_inv]
  have hz : (sqrt r:ℂ) ≠ 0 := by exact_mod_cast hr₀.ne'
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp [hz,hc']
end
end H1.ShortC2
end
/- H1S1CompletedGramCell -/
section
open Function MeasureTheory Real Set
open scoped FourierTransform
open H1Head.BFI H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
def completedAbelOrbital (F : ℝ → ℂ) (X : ℝ) (j n : ℤ) (c : ℝ) : ℂ :=
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  let e₁ := -(n:ℝ)/N
  let e₂ := -(j:ℝ)/M
  let U (g : ℝ → ℝ) := ∫ u in Set.Ioi (0:ℝ), ∫ ξ,
    gramUnfoldedIntegrand N M c e₁ e₂
      (fun u v => (switchedInverseWeight (deriv g) swapAbelRatio swapAbelProductCutoff e₁ e₂ X u v:ℂ)) u ξ
  U (fun p => (F p).re) + U (fun p => (F p).im)*Complex.I
def completedAbelCell (F : ℝ → ℂ) (X T : ℝ) : ℂ :=
  ((2*T*scaledAbelSource (fun p => (F p).re) X (T^2):ℝ):ℂ) +
  ((2*T*scaledAbelSource (fun p => (F p).im) X (T^2):ℝ):ℂ)*Complex.I
def completedAbelCellResidual (F : ℝ → ℂ) (X : ℝ) (j n : ℤ) (c : ℝ) : ℂ :=
  completedAbelOrbital F X j n c - completedAbelCell F X (gramScale (n.natAbs:ℝ) (j.natAbs:ℝ) c)
theorem bfiCompletedSignedCell_eq_orbital_sub_residual {c r : ℕ} [NeZero c]
    (hr : 0 < r) (u : (ZMod c)ˣ) {C X : ℝ} (hC : 0 < C) (hX : 0 < X)
    (D : ℝ) (w : ℝ → ℂ) {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0) :
    let B := (c:ℝ)*sqrt (r:ℝ)
    let ρ := sqrt ((j.natAbs:ℝ)*n.natAbs)/(sqrt (r:ℝ)*(C*X))
    let F := completedPoissonAbelSource w ρ ((D/C)*j)
    let S := completeKloosterman c ((j:ZMod c)*(↑u⁻¹:ZMod c)) n
    w ((c:ℝ)/C)*bfiPoissonWeight D c j * S =
      (D*sqrt (r:ℝ)) • (B⁻¹ • (S*(completedAbelOrbital F X j n B-completedAbelCellResidual F X j n B))) := by
  let R := (r:ℝ)
  let B := (c:ℝ)*sqrt R
  let ρ := sqrt ((j.natAbs:ℝ)*n.natAbs)/(sqrt R*(C*X))
  let F := completedPoissonAbelSource w ρ ((D/C)*j)
  let S := completeKloosterman c ((j:ZMod c)*(↑u⁻¹:ZMod c)) n
  let T := gramScale (n.natAbs:ℝ) (j.natAbs:ℝ) B
  have hc : (0:ℝ) < c := Nat.cast_pos.2 (NeZero.pos c)
  have hR : 0 < R := Nat.cast_pos.2 hr
  have he := bfiPoissonWeight_eq_completedAbelSource (D := D) hc hC hR hX hj hn w
  dsimp only at he
  change _ = (D*sqrt R) • (B⁻¹ • (S*(completedAbelOrbital F X j n B-completedAbelCellResidual F X j n B)))
  rw [completedAbelCellResidual,sub_sub_cancel]
  have hT : gramScale (j.natAbs:ℝ) (n.natAbs:ℝ) B = T := by
    dsimp only [T,gramScale]
    rw [mul_comm ((j.natAbs:ℝ)) (n.natAbs:ℝ)]
  rw [div_div,hT] at he
  change w ((c:ℝ)/C)*bfiPoissonWeight D c j = (D*sqrt R) • (B⁻¹ • completedAbelCell F X T) at he
  rw [he]
  simp only [Complex.real_smul]
  ring
theorem norm_completedAbelCellResidual_le :
    ∃ C ≥ 0, ∀ {F : ℝ → ℂ} {a b X c : ℝ}, 0 < a → a ≤ b → 0 < X → X^2*b ≤ 1/8 → 0 < c →
      ContDiff ℝ 1 (fun p => (F p).re) → ContDiff ℝ 1 (fun p => (F p).im) →
      F a = 0 → F b = 0 →
      (∀ p ∉ Set.Icc a b, F p = 0 ∧ deriv (fun p => (F p).re) p = 0 ∧ deriv (fun p => (F p).im) p = 0) →
      ∀ {j n : ℤ}, j ≠ 0 → n ≠ 0 →
      ‖completedAbelCellResidual F X j n c‖ ≤
        if gramScale (n.natAbs:ℝ) (j.natAbs:ℝ) c ≤ 1 then 0
        else C*X*(∫ p in a..b, (|(F p).re|+|(F p).im|)) := by
  obtain ⟨C,hC,hB⟩ := unfoldedGram_inverseOrbital_error_le
  refine ⟨C,hC,?_⟩
  intro F a b X c ha hab hX hXb hc hRe hIm hFa hFb hSupp j n hj hn
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  let e₁ := -(n:ℝ)/N
  let e₂ := -(j:ℝ)/M
  let T := gramScale N M c
  have hN : 0 < N := Nat.cast_pos.2 (Int.natAbs_pos.2 hn)
  have hM : 0 < M := Nat.cast_pos.2 (Int.natAbs_pos.2 hj)
  have hAngle {z : ℤ} (hz : z ≠ 0) : |-(z:ℝ)/(z.natAbs:ℝ)| ≤ 1 := by
    have he : |(z:ℝ)| = (z.natAbs:ℝ) := by
      simpa only [Int.cast_abs,Int.cast_natCast] using
        (congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs z)).symm
    rw [abs_div,abs_neg,he,abs_of_nonneg (Nat.cast_nonneg _),
      div_self (Nat.cast_pos.2 (Int.natAbs_pos.2 hz) : (0:ℝ) < z.natAbs).ne']
  let E (g : ℝ → ℝ) :=
    (∫ u in Set.Ioi (0:ℝ), ∫ ξ, gramUnfoldedIntegrand N M c e₁ e₂
      (inverseOrbitalProfile (scaledAbelSourceDeriv (deriv g) X) swapAbelRatio swapAbelProductCutoff e₁ e₂) u ξ) -
        ((2*T*scaledAbelSource g X (T^2):ℝ):ℂ)
  have hEach (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hga : g a = 0) (hgb : g b = 0)
      (hs : ∀ p ∉ Set.Icc a b, g p = 0 ∧ deriv g p = 0) :
      ‖E g‖ ≤ if T ≤ 1 then 0 else C*(X*(∫ p in a..b, |g p|)) := by
    have hX₂ := sq_pos_of_pos hX
    have hD (p : ℝ) : HasDerivAt g (deriv g p) p := (hg.differentiable (by norm_num) p).hasDerivAt
    have hFn (p : ℝ) (hp : p ∉ Set.Icc (X^2*a) (X^2*b)) :
        scaledAbelSource g X p = 0 ∧ scaledAbelSourceDeriv (deriv g) X p = 0 := by
      simp only [scaledAbelSource,scaledAbelSourceDeriv,
        scaledAbelSource_zero_off hX (fun v hv => (hs v hv).1) hp,
        scaledAbelSource_zero_off hX (fun v hv => (hs v hv).2) hp,zero_div,and_self]
    have hCont : Continuous (scaledAbelSourceDeriv (deriv g) X) :=
      (hg.continuous_deriv_one.comp (continuous_id.div_const _)).div_const _
    have hRescale (p : ℝ) : X^2*p/X^2 = p := by field_simp [hX.ne']
    have h := hB hN hM hc (mul_pos hX₂ ha) (mul_le_mul_of_nonneg_left hab hX₂.le) hXb
      (hasDerivAt_scaledAbelSource hD hX) hCont
      (by simp only [scaledAbelSource,hRescale,hga,zero_div])
      (by simp only [scaledAbelSource,hRescale,hgb,zero_div]) hFn
      swapAbelRatio_smooth.continuous swapAbelRatio_nonneg (fun _ h => swapAbelRatio_zero h) swapAbelRatio_mass
      swapAbelProductCutoff_smooth.continuous (fun p => (swapAbelProductCutoff_mem p).1)
      (fun p => (swapAbelProductCutoff_mem p).2) (fun _ h => swapAbelProductCutoff_one h)
      (fun _ h => swapAbelProductCutoff_zero h) (hAngle hn) (hAngle hj)
    dsimp only at h
    rw [scaledAbelSource_mass g hX a b] at h
    exact h
  let g₁ := fun p => (F p).re
  let g₂ := fun p => (F p).im
  have h₁ := hEach g₁ hRe (by simp [g₁,hFa]) (by simp [g₁,hFb])
    (fun p hp => ⟨by simp [g₁,(hSupp p hp).1],(hSupp p hp).2.1⟩)
  have h₂ := hEach g₂ hIm (by simp [g₂,hFa]) (by simp [g₂,hFb])
    (fun p hp => ⟨by simp [g₂,(hSupp p hp).1],(hSupp p hp).2.2⟩)
  have he : completedAbelCellResidual F X j n c = E g₁+E g₂*Complex.I := by
    simp only [completedAbelCellResidual,completedAbelOrbital,completedAbelCell,E,
      ofReal_switchedInverseWeight,g₁,g₂,T,e₁,e₂,N,M]
    ring
  rw [he]
  have h := (norm_add_le (E g₁) (E g₂*Complex.I)).trans_eq (by rw [norm_mul,Complex.norm_I,mul_one])
  by_cases hT : T ≤ 1
  · rw [if_pos hT] at h₁ h₂ ⊢
    exact h.trans ((add_le_add h₁ h₂).trans_eq (by norm_num))
  · rw [if_neg hT] at h₁ h₂ ⊢
    have hI := intervalIntegral.integral_add (μ := volume) (hRe.continuous.abs.intervalIntegrable a b)
      (hIm.continuous.abs.intervalIntegrable a b)
    exact h.trans ((add_le_add h₁ h₂).trans_eq (by rw [hI]; dsimp only [g₁,g₂]; ring))
end
end H1.ShortC2
end
/- H1S1CompletedPoissonResidual -/
section
open Filter MeasureTheory Real Set
open H1Head.BFI H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff FourierTransform Topology
namespace H1.ShortC2
noncomputable section
theorem completedPoissonAbelSource_smooth {w : ℝ → ℂ} {a b ρ : ℝ}
    (hw : ContDiff ℝ ∞ w) (hb : 0 < b) (hws : ∀ u ∉ Icc a b, w u = 0)
    (hρ : 0 < ρ) (ν : ℝ) : ContDiff ℝ ∞ (completedPoissonAbelSource w ρ ν) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hOn := completedPoissonAbelSource_smoothOn hw hb hws
  have hOpen : IsOpen {z : ℝ × ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have hGraph : ContDiff ℝ ∞ (fun u : ℝ => (ρ,ν,u)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  exact (hOn.contDiffAt (hOpen.mem_nhds (show (ρ,ν,p) ∈ _ from hρ))).comp p hGraph.contDiffAt
end
end H1.ShortC2
end
/- H1S1CompletedPoissonHeight -/
section
open Filter Finset Function Real Set
open H1Head.BFI H1Spectrum
open scoped ContDiff Topology
namespace H1.ShortC2
noncomputable section
def completedPoissonParameters : Set (ℝ × ℝ) :=
  Ioo (1/4:ℝ) (5/2) ×ˢ univ
theorem isOpen_completedPoissonParameters : IsOpen completedPoissonParameters :=
  isOpen_Ioo.prod isOpen_univ
def completedPoissonSourcePart (w : ℝ → ℂ) (imaginary : Bool) (z : ℝ × ℝ) (p : ℝ) : ℝ :=
  if imaginary then (completedPoissonAbelSource w z.1 z.2 p).im
  else (completedPoissonAbelSource w z.1 z.2 p).re
theorem completedPoissonSourcePart_flat {w : ℝ → ℂ}
    (hs : ∀ u ∉ Icc (1/2:ℝ) 3, w u = 0) (imaginary : Bool)
    {z : ℝ × ℝ} (hz : z ∈ completedPoissonParameters) {p : ℝ}
    (hp : p ≤ 1/512 ∨ 32 ≤ p) :
    completedPoissonSourcePart w imaginary z p = 0 ∧
      deriv (completedPoissonSourcePart w imaginary z) p = 0 := by
  have hρ : 0 < z.1 := (by norm_num : (0:ℝ) < 1/4).trans hz.1.1
  have hlo : (1/512:ℝ) < (z.1/3)^2 := by
    have hz₁ : (1/4:ℝ) < z.1 := hz.1.1
    have h : (1/12:ℝ) < z.1/3 := (lt_div_iff₀ (by norm_num)).2 (by linarith only [hz₁])
    exact (by norm_num : (1/512:ℝ) < (1/12)^2).trans
      (pow_lt_pow_left₀ h (by norm_num) (by decide : 2 ≠ 0))
  have hhi : (z.1/(1/2))^2 < 32 := by
    have he : 5*(1/2:ℝ) = 5/2 := by norm_num
    have h : z.1/(1/2) < 5 := (div_lt_iff₀ (by norm_num)).2 (he.symm ▸ hz.1.2)
    exact (pow_lt_pow_left₀ h (div_nonneg hρ.le (by norm_num)) (by decide : 2 ≠ 0)).trans
      (by norm_num : (5:ℝ)^2 < 32)
  let K := Set.Icc ((z.1/3)^2) ((z.1/(1/2))^2)
  have hpK : p ∉ K := fun h => hp.elim (fun hle => (hle.trans_lt hlo).not_ge h.1)
    (fun hle => (hhi.trans_le hle).not_ge h.2)
  have hzero (x : ℝ) (hx : x ∉ K) : completedPoissonSourcePart w imaginary z x = 0 := by
    have he : completedPoissonAbelSource w z.1 z.2 x = 0 := by
      by_contra h
      exact hx (completedPoissonAbelSource_support (by norm_num) (by norm_num) hρ hs h)
    cases imaginary <;> simp only [completedPoissonSourcePart,Bool.false_eq_true,if_true,if_false,
      he,Complex.zero_re,Complex.zero_im]
  refine ⟨hzero p hpK,((hasDerivAt_const p (0:ℝ)).congr_of_eventuallyEq ?_).deriv⟩
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hpK] with x hx
  exact hzero x hx
end
end H1.ShortC2
end
/- H1S1CompletedPoissonScales -/
section
open Real Set H1Spectrum
namespace H1.ShortC2
noncomputable section
def completedPoissonScale (C M N R : ℝ) : ℝ := sqrt (M*N/R)/C
theorem completedPoissonScale_pos {C M N R : ℝ} (hC : 0 < C)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) : 0 < completedPoissonScale C M N R :=
  div_pos (sqrt_pos.2 (div_pos (mul_pos hM hN) hR)) hC
theorem completedPoissonScale_sq {C M N R : ℝ} (_hC : 0 < C)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) :
    completedPoissonScale C M N R ^ 2 = M*N/(C^2*R) := by
  rw [completedPoissonScale,div_pow,sq_sqrt (by positivity),div_div,mul_comm R]
end
end H1.ShortC2
end
/- H1S1CompletedPoissonSlices -/
section
open Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
abbrev CompletedHeightParameters := ℝ × ℝ × ℝ × ℝ
def completedHeightMagnitude (positive : Bool) (y : ℝ) : ℝ := if positive then y else 3-y
end
end H1.ShortC2
end
/- H1S1CompletedTaylorPrefixBound -/
section
open Finset Real Set H1Spectrum
namespace H1.ShortC2
noncomputable section
def completedGramLowerHeight (P N Y : ℝ) : ℝ := (1/4096)/(2*(P+N)*Y)
def completedGramUpperHeight (Y : ℝ) : ℝ := 64/Y
def completedGramModulusLimit (P N Y : ℝ) : ℕ :=
  let lo := completedGramLowerHeight P N Y
  let hi := completedGramUpperHeight Y
  ⌊sqrt (hi/lo)/lo⌋₊
end
end H1.ShortC2
end
/- H1S1CompletedFrequencyWeights -/
section
open Finset Real Set
namespace H1.ShortC2
noncomputable section
def completedFrequencyRectangle (P N A B : ℝ) (I J : ℕ) (f : ℝ → ℝ → ℝ) (i j : ℕ) : ℝ :=
  if i < I ∧ j < J then f ((A+i)/P) ((B+j)/N) else 0
theorem completed_frequency_mixedDifference_le {P N M : ℝ} (hP : 0 < P) (hN : 0 < N) (hM : 0 ≤ M)
    (A B : ℝ) (I J : ℕ)
    (hI : ∀ i ∈ range I, (A+i)/P ∈ Icc (1:ℝ) 2)
    (hJ : ∀ j ∈ range J, (B+j)/N ∈ Icc (1:ℝ) 2)
    (f f₁ f₂ f₁₂ : ℝ → ℝ → ℝ)
    (h₁ : ∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (fun t => f t y) (f₁ x y) x)
    (h₂ : ∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (f x) (f₂ x y) y)
    (h₁₂ : ∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (f₁ x) (f₁₂ x y) y)
    (hc₁ : ∀ y ∈ Icc (1:ℝ) 2, ContinuousOn (fun x => f₁ x y) (Icc (1:ℝ) 2))
    (hc₁₂ : ∀ x ∈ Icc (1:ℝ) 2, ContinuousOn (f₁₂ x) (Icc (1:ℝ) 2))
    (hv : ∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2,
      |f x y| ≤ M ∧ |f₁ x y| ≤ M ∧ |f₂ x y| ≤ M ∧ |f₁₂ x y| ≤ M) :
    ∀ i ∈ range I, ∀ j ∈ range J,
      |rectangleMixedDifference (completedFrequencyRectangle P N A B I J f) i j| ≤
        M*frequencyPrefixWeight P I i*frequencyPrefixWeight N J j := by
  let x (i : ℕ) := (A+i)/P
  let y (j : ℕ) := (B+j)/N
  have hxstep (i : ℕ) : x (i+1)-x i = P⁻¹ := by dsimp only [x]; push_cast; ring
  have hystep (j : ℕ) : y (j+1)-y j = N⁻¹ := by dsimp only [y]; push_cast; ring
  have hPos : 0 ≤ P⁻¹ := inv_nonneg.2 hP.le
  have hNPos : 0 ≤ N⁻¹ := inv_nonneg.2 hN.le
  intro i hi j hj
  have hx := hI i hi
  have hy := hJ j hj
  have hX : x i ≤ x (i+1) := sub_nonneg.1 (by rw [hxstep i]; exact hPos)
  have hY : y j ≤ y (j+1) := sub_nonneg.1 (by rw [hystep j]; exact hNPos)
  by_cases hi' : i+1 < I
  · have hx' := hI (i+1) (mem_range.2 hi')
    by_cases hj' : j+1 < J
    · have hy' := hJ (j+1) (mem_range.2 hj')
      have hIx : Icc (x i) (x (i+1)) ⊆ Icc (1:ℝ) 2 := Icc_subset_Icc hx.1 hx'.2
      have hJy : Icc (y j) (y (j+1)) ⊆ Icc (1:ℝ) 2 := Icc_subset_Icc hy.1 hy'.2
      have h := norm_rectangular_difference_le f f₁ f₁₂ hX hY
        (fun y hy x hx => h₁ x (hIx hx) y (hJy hy)) (fun y hy => (hc₁ y (hJy hy)).mono hIx)
        (fun x hx y hy => h₁₂ x (hIx hx) y (hJy hy)) (fun x hx => (hc₁₂ x (hIx hx)).mono hJy)
        (fun x hx y hy => by simpa only [Real.norm_eq_abs] using (hv x (hIx hx) y (hJy hy)).2.2.2)
      simp only [rectangleMixedDifference,completedFrequencyRectangle,mem_range.1 hi,mem_range.1 hj,hi',hj',
        and_self,if_true,frequencyPrefixWeight]
      change |(f (x i) (y j)-f (x (i+1)) (y j))-(f (x i) (y (j+1))-f (x (i+1)) (y (j+1)))| ≤ _
      rw [show (f (x i) (y j)-f (x (i+1)) (y j))-(f (x i) (y (j+1))-f (x (i+1)) (y (j+1))) =
        (f (x (i+1)) (y (j+1))-f (x i) (y (j+1)))-(f (x (i+1)) (y j)-f (x i) (y j)) by ring]
      rw [Real.norm_eq_abs,hxstep,hystep] at h
      exact h.trans_eq (by ring)
    · have h := (convex_Icc (1:ℝ) 2).norm_image_sub_le_of_norm_deriv_le
        (fun u hu => (h₁ u hu (y j) hy).differentiableAt)
        (fun u hu => by rw [(h₁ u hu (y j) hy).deriv,Real.norm_eq_abs]; exact (hv u hu (y j) hy).2.1)
        hx hx'
      simp only [rectangleMixedDifference,completedFrequencyRectangle,mem_range.1 hi,mem_range.1 hj,hi',hj',
        and_self,and_false,if_true,if_false,sub_self,sub_zero,frequencyPrefixWeight,mul_one]
      change |f (x i) (y j)-f (x (i+1)) (y j)| ≤ _
      rw [abs_sub_comm]
      change ‖f (x (i+1)) (y j)-f (x i) (y j)‖ ≤ M*‖x (i+1)-x i‖ at h
      simpa only [Real.norm_eq_abs,hxstep,abs_of_nonneg hPos] using h
  · by_cases hj' : j+1 < J
    · have hy' := hJ (j+1) (mem_range.2 hj')
      have h := (convex_Icc (1:ℝ) 2).norm_image_sub_le_of_norm_deriv_le
        (fun v hv => (h₂ (x i) hx v hv).differentiableAt)
        (fun v hv' => by rw [(h₂ (x i) hx v hv').deriv,Real.norm_eq_abs]; exact (hv (x i) hx v hv').2.2.1)
        hy hy'
      simp only [rectangleMixedDifference,completedFrequencyRectangle,mem_range.1 hi,mem_range.1 hj,hi',hj',
        and_self,false_and,if_true,if_false,sub_zero,frequencyPrefixWeight,mul_one]
      change |f (x i) (y j)-f (x i) (y (j+1))| ≤ _
      rw [abs_sub_comm]
      change ‖f (x i) (y (j+1))-f (x i) (y j)‖ ≤ M*‖y (j+1)-y j‖ at h
      simpa only [Real.norm_eq_abs,hystep,abs_of_nonneg hNPos] using h
    · simp only [rectangleMixedDifference,completedFrequencyRectangle,mem_range.1 hi,mem_range.1 hj,hi',hj',
        and_self,and_false,false_and,if_true,if_false,sub_self,sub_zero,frequencyPrefixWeight,mul_one]
      exact (hv (x i) hx (y j) hy).1
theorem sum_completed_frequencyPrefixWeight_le {P N M : ℝ} (hP : 0 < P) (hN : 0 < N) (hM : 0 ≤ M)
    {I J : ℕ} (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*N) :
    (∑ i ∈ range I,∑ j ∈ range J, M*frequencyPrefixWeight P I i*frequencyPrefixWeight N J j) ≤ 9*M := by
  simp only [← mul_sum,← sum_mul]
  have hI' := sum_frequencyPrefixWeight_le hP hI
  have hJ' := sum_frequencyPrefixWeight_le hN hJ
  calc
    _ ≤ (M*3)*3 := mul_le_mul (mul_le_mul_of_nonneg_left hI' hM) hJ'
      (sum_nonneg (fun _ _ => frequencyPrefixWeight_nonneg hN _ _)) (by positivity)
    _ = _ := by ring
end
end H1.ShortC2
end
/- H1S1CompletedPoissonMain -/
section
open Finset Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
theorem completedGramModulusLimit_mono {P N Y Y' : ℝ}
    (hPN : 0 < P+N) (hY : 0 < Y) (hYY' : Y ≤ Y') :
    completedGramModulusLimit P N Y ≤ completedGramModulusLimit P N Y' := by
  have hY' := hY.trans_le hYY'
  have h (s : ℝ) (hs : 0 < s) : completedGramUpperHeight s/completedGramLowerHeight P N s =
      (64:ℝ)*(2*(P+N))/(1/4096) := by
    unfold completedGramUpperHeight completedGramLowerHeight
    field_simp [hs.ne',hPN.ne']
  unfold completedGramModulusLimit
  dsimp only
  rw [h Y hY,h Y' hY']
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_left (sqrt_nonneg _)
    (div_pos (by norm_num) (mul_pos (by positivity) hY'))
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by positivity) hY) (by gcongr)
end
end H1.ShortC2
end
/- H1S1CompletedAbelFamily -/
section
open Filter Finset Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def completedAbelFamilySlice {A : Type*} (F : A → ℝ → ℝ) (kind : SwappedHeightKind) (e : ℝ)
    (a : A) (s θ u v : ℝ) : ℝ :=
  match kind with
  | .near => switchedNearProfile (deriv (F a)) swapAbelRatio swapAbelProductCutoff e (-1) s u v
  | .annulus => switchedFarProfile (orbitalHeightAnnulus 1) (F a) swapAbelRatio swapAbelProductCutoff
      (1/512) 32 e (-1) s θ u v
  | .top => switchedFarProfile (fun r => 1-swapAbelProductCutoff r) (F a) swapAbelRatio swapAbelProductCutoff
      (1/512) 32 e (-1) s θ u v
theorem completedAbelFamilySlice_smoothOn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [ProperSpace A]
    {U : Set A} (hU : IsOpen U) {F : A → ℝ → ℝ} (hF : ContDiffOn ℝ ∞ (uncurry F) (U ×ˢ univ))
    (hFlat : ∀ a ∈ U, ∀ p ≤ (1/512:ℝ), deriv (F a) p = 0) (kind : SwappedHeightKind) (e : ℝ) (k : ℕ) :
    ContDiffOn ℝ (k:ℕ) (fun z : (A × ℝ × ℝ) × ℝ × ℝ =>
      completedAbelFamilySlice F kind e z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2)
      ((U ×ˢ ((univ : Set ℝ) ×ˢ Iio (1/48:ℝ))) ×ˢ univ) := by
  have hOrder (j : ℕ) : (j:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hB := swapAbelRatio_smooth.of_le (hOrder k)
  have hχ := swapAbelProductCutoff_smooth.of_le (hOrder k)
  have hAnn : ContDiff ℝ (k:ℕ) (orbitalHeightAnnulus 1) :=
    (hχ.comp (contDiff_id.div_const _)).sub (hχ.comp (contDiff_id.div_const _))
  have hTop : ContDiff ℝ (k:ℕ) (fun r => 1-swapAbelProductCutoff r) := contDiff_const.sub hχ
  cases kind with
  | near =>
    let V := U ×ˢ (univ : Set (ℝ × ℝ))
    have hV : IsOpen V := hU.prod isOpen_univ
    have hMap : ContDiff ℝ (k+2:ℕ) (fun z : (A × ℝ × ℝ) × ℝ => (z.1.1,z.2)) := by fun_prop
    have hFam : ContDiffOn ℝ (k+2:ℕ) (uncurry (fun z : A × ℝ × ℝ => F z.1)) (V ×ˢ univ) :=
      (hF.of_le (hOrder (k+2))).comp hMap.contDiffOn (fun z hz => ⟨hz.1.1,mem_univ _⟩)
    have h := contDiffOn_switchedNearProfile (F := fun z : A × ℝ × ℝ => F z.1) hV hFam
      (fun a ha p hp => hFlat a.1 ha.1 p hp) hB hχ e (-1)
      (fun z : A × ℝ × ℝ => z.2.1) contDiff_snd.fst.contDiffOn
    exact h.mono (fun z hz => ⟨⟨hz.1.1,mem_univ _⟩,hz.2⟩)
  | annulus =>
    exact contDiffOn_switchedFarProfile hU (hF.of_le (hOrder (k+1))) hAnn
      (fun _ h => orbitalHeightAnnulus_one_zero h) hB hχ e (-1)
  | top =>
    exact contDiffOn_switchedFarProfile hU (hF.of_le (hOrder (k+1))) hTop
      (fun _ h => by rw [swapAbelProductCutoff_one h,sub_self]) hB hχ e (-1)
theorem completedAbelFamilySlice_support {A : Type*} {F : A → ℝ → ℝ} {a : A}
    (hFlat : ∀ p ≤ (1/512:ℝ), deriv (F a) p = 0) (kind : SwappedHeightKind) (e : ℝ) {s θ u v : ℝ}
    (hTop : kind = .top → 1/4 ≤ s) (h : completedAbelFamilySlice F kind e a s θ u v ≠ 0) :
    u ∈ Icc (1/1024:ℝ) 24 ∧ v ∈ Icc (1/1024:ℝ) 24 := by
  cases kind with
  | near => exact switchedNearProfile_support hFlat (fun _ h => swapAbelRatio_zero h) h
  | annulus =>
    apply switchedFarProfile_support (G := orbitalHeightAnnulus 1) (fun _ hr => orbitalHeightAnnulus_one_zero hr)
      (fun _ h => swapAbelRatio_zero h) _ h
    intro r hr
    have h₀ : orbitalHeightAnnulus 1 r = 0 := not_ne_iff.1 fun h =>
      (by linarith only [hr] : ¬ r ≤ 4*1) (orbitalHeightAnnulus_support zero_lt_one h).2
    rw [h₀,zero_mul]
  | top =>
    apply switchedFarProfile_support (G := fun r => 1-swapAbelProductCutoff r)
      (fun _ hr => by rw [swapAbelProductCutoff_one hr,sub_self]) (fun _ h => swapAbelRatio_zero h) _ h
    intro r hr
    have hs := hTop rfl
    have hR : 2 < s*r := by
      have hh := mul_lt_mul_of_pos_right hr (show 0 < s by linarith only [hs])
      nlinarith only [hh,hs]
    have hP := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith only [hR])).2 hR
    rw [mul_pow] at hP
    rw [swapAbelProductCutoff_zero (by linarith only [hP] : 2 < s^2*r^2),mul_zero]
theorem completedAbelFamily_height_decomposition {A : Type*} {F : A → ℝ → ℝ} {a : A}
    (hF : ContDiff ℝ 1 (F a)) (hFlat : ∀ p, p ≤ 1/512 ∨ 32 ≤ p → F a p = 0 ∧ deriv (F a) p = 0)
    {X : ℝ} (hX : 0 < X) (e u v : ℝ) (k : ℕ) :
    let s (j : ℕ) := (2:ℝ)^j*(8*X)
    switchedInverseWeight (deriv (F a)) swapAbelRatio swapAbelProductCutoff e (-1) X u v =
      X*completedAbelFamilySlice F .near e a X 0 (u/(8*X)) (v/(8*X)) +
      (∑ j ∈ range k, X*completedAbelFamilySlice F .annulus e a (s j) ((X/s j)^2) (u/s j) (v/s j)) +
      X*completedAbelFamilySlice F .top e a (s k) ((X/s k)^2) (u/s k) (v/s k) :=
  switchedInverseWeight_height_decomposition hX (fun p => (hF.differentiable (by norm_num) p).hasDerivAt)
    hF.continuous_deriv_one hFlat e (-1) u v k
end
end H1.ShortC2
end
/- H1S1CompletedAbelMain -/
section
open Finset Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
abbrev AbelFamilyParameters := ℝ × ℝ × ℝ × ℝ
def completedFrequencyBase (positive : Bool) (B : ℤ) (N : ℝ) : ℝ :=
  if positive then (B:ℝ) else (B:ℝ)+3*N
theorem completedFrequency_coordinate (positive : Bool) {B : ℤ} {j : ℕ} {N : ℝ} (hN : 0 < N)
    (hRange : ((B+(j:ℤ)).natAbs:ℝ) ∈ Icc N (2*N))
    (hSign : if positive then 0 < B+(j:ℤ) else B+(j:ℤ) < 0) :
    let y := (completedFrequencyBase positive B N+j)/N
    y ∈ Icc (1:ℝ) 2 ∧ completedHeightMagnitude positive y = ((B+(j:ℤ)).natAbs:ℝ)/N ∧
      (-(B+(j:ℤ):ℤ):ℝ)/((B+(j:ℤ)).natAbs:ℝ) = if positive then -1 else 1 := by
  dsimp only
  let n : ℤ := B+(j:ℤ)
  let y := (completedFrequencyBase positive B N+j)/N
  have hn : (n.natAbs:ℝ) ≠ 0 := (hN.trans_le hRange.1).ne'
  have he : (n.natAbs:ℝ) = |(n:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs n)
  change y ∈ Icc (1:ℝ) 2 ∧ completedHeightMagnitude positive y = (n.natAbs:ℝ)/N ∧
    (-(n:ℝ))/(n.natAbs:ℝ) = if positive then -1 else 1
  have hY : (n.natAbs:ℝ)/N ∈ Icc (1:ℝ) 2 :=
    ⟨(one_le_div hN).2 hRange.1,(div_le_iff₀ hN).2 hRange.2⟩
  cases positive
  · have hNeg : (n:ℝ) < 0 := by exact_mod_cast hSign
    have hn' := he.trans (abs_of_neg hNeg)
    have hy : y = 3-(n.natAbs:ℝ)/N := by
      simp only [y,completedFrequencyBase,Bool.false_eq_true,if_false,hn',n,Int.cast_add,Int.cast_natCast]
      field_simp [hN.ne']
      <;> ring
    refine ⟨⟨by linarith only [hy,hY.2],by linarith only [hy,hY.1]⟩,?_,?_⟩
    · simp only [completedHeightMagnitude,Bool.false_eq_true,if_false,hy]
      ring
    · rw [← hn',div_self hn]
      rfl
  · have hPos : 0 < (n:ℝ) := by exact_mod_cast hSign
    have hn' := he.trans (abs_of_pos hPos)
    have hy : y = (n.natAbs:ℝ)/N := by
      simp only [y,completedFrequencyBase,if_true,hn',n,Int.cast_add,Int.cast_natCast]
    refine ⟨hy.symm ▸ hY,hy,?_⟩
    rw [← hn',neg_div,div_self hn]
    rfl
def completedAbelHeightSourceParameter (z : CompletedHeightParameters × ℝ × ℝ) : AbelFamilyParameters :=
  (z.1.1,z.1.2.1,z.2.1,z.2.2)
def completedAbelHeightDomain (U : Set AbelFamilyParameters) : Set (CompletedHeightParameters × ℝ × ℝ) :=
  completedAbelHeightSourceParameter ⁻¹' U ∩ {z | z.1.2.2.2 < 1/48}
theorem isOpen_completedAbelHeightDomain {U : Set AbelFamilyParameters} (hU : IsOpen U) :
    IsOpen (completedAbelHeightDomain U) := by
  apply (hU.preimage (show Continuous completedAbelHeightSourceParameter by
    unfold completedAbelHeightSourceParameter; fun_prop)).inter
  exact isOpen_lt (continuous_fst.snd.snd.snd : Continuous
    (fun z : CompletedHeightParameters × ℝ × ℝ => z.1.2.2.2)) continuous_const
def completedAbelHeightProfile (F : AbelFamilyParameters → ℝ → ℝ) (kind : SwappedHeightKind)
    (positive : Bool) (z : CompletedHeightParameters × ℝ × ℝ) : ℝ → ℝ → ℝ :=
  completedAbelFamilySlice F kind (if positive then -1 else 1)
    (completedAbelHeightSourceParameter z) z.1.2.2.1 z.1.2.2.2
theorem completedAbelHeightProfile_smoothOn {U : Set AbelFamilyParameters} (hU : IsOpen U)
    {F : AbelFamilyParameters → ℝ → ℝ} (hF : ContDiffOn ℝ ∞ (uncurry F) (U ×ˢ univ))
    (hFlat : ∀ a ∈ U, ∀ p, p ≤ 1/512 ∨ 32 ≤ p → F a p = 0 ∧ deriv (F a) p = 0)
    (kind : SwappedHeightKind) (positive : Bool) :
    ContDiffOn ℝ (14:ℕ) (fun q : (CompletedHeightParameters × ℝ × ℝ) × ℝ × ℝ =>
      completedAbelHeightProfile F kind positive q.1 q.2.1 q.2.2)
      (completedAbelHeightDomain U ×ˢ univ) := by
  let m (z : (CompletedHeightParameters × ℝ × ℝ) × ℝ × ℝ) :=
    ((completedAbelHeightSourceParameter z.1,z.1.1.2.2.1,z.1.1.2.2.2),z.2)
  have hm : ContDiff ℝ (14:ℕ) m := by
    dsimp only [m,completedAbelHeightSourceParameter]
    fun_prop
  exact (completedAbelFamilySlice_smoothOn hU hF
    (fun a ha p hp => (hFlat a ha p (Or.inl hp)).2) kind (if positive then -1 else 1) 14).comp hm.contDiffOn
    (fun z hz => ⟨⟨hz.1.1,mem_univ _,hz.1.2⟩,mem_univ _⟩)
end
end H1.ShortC2
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPhase -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def wPhaseInverse (n m : ℕ) : ℤ := n.gcdA m
theorem wPhaseInverse_spec {n m : ℕ} (h : n.Coprime m) :
    Int.ModEq m ((n : ℤ) * wPhaseInverse n m) 1 := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨n.gcdB m, ?_⟩
  have hb := Nat.gcd_eq_gcd_ab n m
  rw [h.gcd_eq_one, Nat.cast_one] at hb
  dsimp [wPhaseInverse]
  linarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1S1CompletedFourierCompact -/
section
open Filter Real Set
open scoped ContDiff FourierTransform SchwartzMap Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
def compactSchwartzWeight (f : 𝓢(ℝ, ℂ)) (a t : ℝ) : ℂ :=
  if a < 1/2 then schwartzReciprocal f (a/((1-a)*t)) else f (((1-a)*t)/a)
theorem compactSchwartzWeight_eq {f : 𝓢(ℝ, ℂ)} {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    compactSchwartzWeight f a t = f (((1-a)*t)/a) := by
  unfold compactSchwartzWeight
  split_ifs with hs
  · have hAt : (1-a)*t ≠ 0 := mul_ne_zero (by linarith only [hs]) ht.ne'
    rw [schwartzReciprocal,if_neg (div_ne_zero ha.ne' hAt),inv_div]
  · rfl
theorem compactSchwartzWeight_contDiffOn (f : 𝓢(ℝ, ℂ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => compactSchwartzWeight f z.1 z.2)
      (univ ×ˢ Ioi (0:ℝ)) := by
  intro z hz
  have ht : 0 < z.2 := hz.2
  let a : ℝ × ℝ → ℝ := Prod.fst
  let t : ℝ × ℝ → ℝ := Prod.snd
  let p (z : ℝ × ℝ) := (1-a z)*t z
  have hp : ContDiff ℝ ∞ p := by dsimp only [p,a,t]; fun_prop
  rcases lt_or_ge (0:ℝ) z.1 with ha | ha
  · have h : ContDiffAt ℝ ∞ (fun z => f (p z/a z)) z :=
      f.smooth'.contDiffAt.comp _ (hp.contDiffAt.div contDiff_fst.contDiffAt ha.ne')
    refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hA : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
    have hT : IsOpen {z : ℝ × ℝ | 0 < z.2} := isOpen_lt continuous_const continuous_snd
    filter_upwards [hA.mem_nhds ha,hT.mem_nhds ht] with y hy hy'
    exact compactSchwartzWeight_eq hy hy'
  · have hp₀ : p z ≠ 0 := mul_ne_zero (by dsimp only [a]; linarith only [ha]) ht.ne'
    have h : ContDiffAt ℝ ∞ (fun z => schwartzReciprocal f (a z/p z)) z :=
      (schwartzReciprocal_smooth f).contDiffAt.comp _ (contDiff_fst.contDiffAt.div hp.contDiffAt hp₀)
    refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hA : IsOpen {z : ℝ × ℝ | z.1 < 1/2} := isOpen_lt continuous_fst continuous_const
    filter_upwards [hA.mem_nhds (show z.1 < 1/2 by linarith only [ha])] with y hy
    exact if_pos hy
theorem compactSchwartzWeight_pos_scale {f : 𝓢(ℝ, ℂ)} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    compactSchwartzWeight f (1/(1+s)) t = f (s*t) := by
  have h : 0 < 1+s := by positivity
  rw [compactSchwartzWeight_eq (div_pos zero_lt_one h) ht]
  congr 1
  field_simp [h.ne']
  <;> ring
private def weightedFourierSchwartz (f : 𝓢(ℝ, ℂ)) (k : ℕ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun u : ℝ => (1+u^2)^k) f
private theorem weightedFourierSchwartz_apply (f : 𝓢(ℝ, ℂ)) (k : ℕ) (u : ℝ) :
    weightedFourierSchwartz f k u = (1+u^2)^k • f u := by
  unfold weightedFourierSchwartz
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
def normalizedCompactSchwartzWeight (f : 𝓢(ℝ, ℂ)) (k : ℕ) (a t : ℝ) : ℂ :=
  ((a^2+(1-a)^2)/(a^2+((1-a)*t)^2))^k • compactSchwartzWeight (weightedFourierSchwartz f k) a t
private theorem compact_weight_den_pos (a : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < a^2+((1-a)*t)^2 := by
  by_cases h : a = 0
  · simp only [h,zero_pow (by decide : 2 ≠ 0),sub_zero,one_mul,zero_add]
    positivity
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
theorem normalizedCompactSchwartzWeight_contDiffOn (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => normalizedCompactSchwartzWeight f k z.1 z.2)
      (univ ×ˢ Ioi (0:ℝ)) := by
  have hn : ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.1^2+(1-z.1)^2) := by fun_prop
  have hd : ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.1^2+((1-z.1)*z.2)^2) := by fun_prop
  exact ((hn.contDiffOn.div hd.contDiffOn (fun z hz => (compact_weight_den_pos z.1 hz.2).ne')).pow k).smul
    (compactSchwartzWeight_contDiffOn _)
theorem normalizedCompactSchwartzWeight_pos_scale {f : 𝓢(ℝ, ℂ)} (k : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 < t) :
    normalizedCompactSchwartzWeight f k (1/(1+s)) t = (1+s^2)^k • f (s*t) := by
  have h₁ : 1+s ≠ 0 := (by positivity : 0 < 1+s).ne'
  have ha : 1-1/(1+s) = s/(1+s) := by field_simp [h₁]; ring
  have h₂ : 1+(s*t)^2 ≠ 0 := (by positivity : 0 < 1+(s*t)^2).ne'
  have he : ((1/(1+s))^2+(1-1/(1+s))^2)/((1/(1+s))^2+((1-1/(1+s))*t)^2) =
      (1+s^2)/(1+(s*t)^2) := by
    rw [ha]
    field_simp [h₁,h₂]
  rw [normalizedCompactSchwartzWeight,compactSchwartzWeight_pos_scale hs ht,
    weightedFourierSchwartz_apply,he,smul_smul,← mul_pow,div_mul_cancel₀ _ h₂]
end
end H1.ShortC2
end
/- H1S1CompletedCompactSource -/
section
open Filter Function Real Set
open scoped ContDiff FourierTransform Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
def completedCompactAbelSource (w : ℝ → ℂ) (k : ℕ) (ρ a x p : ℝ) : ℂ :=
  if 0 < p then w (ρ/sqrt p)*normalizedCompactSchwartzWeight (𝓕 dyadicCutoffSchwartz) k a (x*(sqrt p/ρ))/
    ((2*sqrt p:ℝ):ℂ) else 0
theorem completedCompactAbelSource_eq {w : ℝ → ℂ} (k : ℕ) {ρ s x p : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) (hx : 0 < x) :
    completedCompactAbelSource w k ρ (1/(1+s)) x p = (1+s^2)^k • completedPoissonAbelSource w ρ (s*x) p := by
  by_cases hp : 0 < p
  · rw [completedCompactAbelSource,completedPoissonAbelSource,if_pos hp,if_pos hp,
      normalizedCompactSchwartzWeight_pos_scale k hs (mul_pos hx (div_pos (sqrt_pos.2 hp) hρ)),← mul_assoc s]
    simp only [Complex.real_smul]
    ring
  · rw [completedCompactAbelSource,completedPoissonAbelSource,if_neg hp,if_neg hp,smul_zero]
theorem completedCompactAbelSource_support {w : ℝ → ℂ} (k : ℕ) {ρ a x p : ℝ} (hρ : 0 < ρ)
    (hw : ∀ t ∉ Icc (1/2:ℝ) 3, w t = 0) (hp : completedCompactAbelSource w k ρ a x p ≠ 0) :
    p ∈ Icc ((ρ/3)^2) ((ρ/(1/2))^2) := by
  have hp₀ : 0 < p := lt_of_not_ge (fun h => hp (if_neg (not_lt_of_ge h)))
  have hSp := sqrt_pos.2 hp₀
  have hw' : w (ρ/sqrt p) ≠ 0 := fun h => hp (by simp only [completedCompactAbelSource,if_pos hp₀,h,zero_mul,zero_div])
  have harg : ρ/sqrt p ∈ Icc (1/2:ℝ) 3 := by by_contra h; exact hw' (hw _ h)
  have hlo : ρ/3 ≤ sqrt p := (div_le_iff₀ (by norm_num)).2 <| by
    simpa only [mul_comm] using (div_le_iff₀ hSp).1 harg.2
  have hhi : sqrt p ≤ ρ/(1/2) := (le_div_iff₀ (by norm_num)).2 <| by
    simpa only [mul_comm] using (le_div_iff₀ hSp).1 harg.1
  exact ⟨(pow_le_pow_left₀ (by positivity) hlo 2).trans_eq (sq_sqrt hp₀.le),
    (sq_sqrt hp₀.le).symm.le.trans (pow_le_pow_left₀ hSp.le hhi 2)⟩
theorem completedCompactAbelSource_smoothOn {w : ℝ → ℂ} (k : ℕ)
    (hw : ContDiff ℝ ∞ w) (hs : ∀ t ∉ Icc (1/2:ℝ) 3, w t = 0) :
    ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × ℝ => completedCompactAbelSource w k z.1.1 z.1.2.1 z.1.2.2 z.2)
      {z | 0 < z.1.1 ∧ 0 < z.1.2.2} := by
  let ρ : (ℝ × ℝ × ℝ) × ℝ → ℝ := Prod.fst ∘ Prod.fst
  let a : (ℝ × ℝ × ℝ) × ℝ → ℝ := Prod.fst ∘ Prod.snd ∘ Prod.fst
  let b : (ℝ × ℝ × ℝ) × ℝ → ℝ := Prod.snd ∘ Prod.snd ∘ Prod.fst
  let p : (ℝ × ℝ × ℝ) × ℝ → ℝ := Prod.snd
  have hρ : ContDiff ℝ ∞ ρ := contDiff_fst.comp contDiff_fst
  have ha : ContDiff ℝ ∞ a := contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hb : ContDiff ℝ ∞ b := contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hp : ContDiff ℝ ∞ p := contDiff_snd
  let U : Set ((ℝ × ℝ × ℝ) × ℝ) := {z | 0 < ρ z ∧ 0 < b z}
  let V : Set ((ℝ × ℝ × ℝ) × ℝ) := U ∩ {z | 0 < p z}
  have hU : IsOpen U := (isOpen_lt continuous_const hρ.continuous).inter (isOpen_lt continuous_const hb.continuous)
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const hp.continuous)
  intro z hz
  change z ∈ U at hz
  rcases lt_or_ge (0:ℝ) (p z) with hP | hP
  · have hS : ContDiffOn ℝ ∞ (fun z => sqrt (p z)) V := hp.contDiffOn.sqrt (fun z hz => (show 0 < p z from hz.2).ne')
    have hNZ₁ (z : (ℝ × ℝ × ℝ) × ℝ) (hz : z ∈ V) : sqrt (p z) ≠ 0 := (sqrt_pos.2 hz.2).ne'
    have hNZ₂ (z : (ℝ × ℝ × ℝ) × ℝ) (hz : z ∈ V) : ρ z ≠ 0 := (show 0 < ρ z from hz.1.1).ne'
    have hArg₁ := hρ.contDiffOn.div hS hNZ₁
    have hArg₂ := hb.contDiffOn.mul (hS.div hρ.contDiffOn hNZ₂)
    have hFourier : ContDiffOn ℝ ∞ (fun z =>
        normalizedCompactSchwartzWeight (𝓕 dyadicCutoffSchwartz) k (a z) (b z*(sqrt (p z)/ρ z))) V :=
      (normalizedCompactSchwartzWeight_contDiffOn (𝓕 dyadicCutoffSchwartz) k).comp
      (ha.contDiffOn.prodMk hArg₂) (fun z (hz : z ∈ V) => ⟨mem_univ _,mul_pos hz.1.2 (div_pos (sqrt_pos.2 hz.2) hz.1.1)⟩)
    have hDen : ContDiffOn ℝ ∞ (fun z => 2*sqrt (p z)) V := contDiff_const.contDiffOn.mul hS
    have hDenInv : ContDiffOn ℝ ∞ (fun z => (((2*sqrt (p z))⁻¹:ℝ):ℂ)) V :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hDen.inv (fun z hz => mul_ne_zero (by norm_num) (hNZ₁ z hz)))
    have hWeight : ContDiffOn ℝ ∞ (fun z => w (ρ z/sqrt (p z))) V := hw.comp_contDiffOn hArg₁
    have hF : ContDiffOn ℝ ∞ (fun z => w (ρ z/sqrt (p z)) *
        normalizedCompactSchwartzWeight (𝓕 dyadicCutoffSchwartz) k (a z) (b z*(sqrt (p z)/ρ z)) /
          ((2*sqrt (p z):ℝ):ℂ)) V := by
      simpa only [Complex.ofReal_inv,div_eq_mul_inv] using (hWeight.mul hFourier).mul hDenInv
    have h : ContDiffOn ℝ ∞ (fun z => completedCompactAbelSource w k (ρ z) (a z) (b z) (p z)) V :=
      hF.congr (fun z hz => if_pos (show 0 < p z from hz.2))
    exact (h.contDiffAt (hV.mem_nhds ⟨hz,hP⟩)).contDiffWithinAt
  · let T : Set ((ℝ × ℝ × ℝ) × ℝ) := {z | 3*sqrt (p z) < ρ z}
    have hT : IsOpen T := isOpen_lt ((continuous_sqrt.comp hp.continuous).const_mul 3) hρ.continuous
    have hzt : z ∈ T := by
      change 3*sqrt (p z) < ρ z
      rw [sqrt_eq_zero_of_nonpos hP,mul_zero]
      exact hz.1
    have hZero : ContDiffAt ℝ ∞ (fun _ : (ℝ × ℝ × ℝ) × ℝ => (0:ℂ)) z := contDiffAt_const
    refine (hZero.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hT.mem_nhds hzt] with x hx
    by_cases h : 0 < p x
    · have hOut : 3 < ρ x/sqrt (p x) := (lt_div_iff₀ (sqrt_pos.2 h)).2 hx
      have hW : w (x.1.1/sqrt x.2) = 0 := hs _ (fun hy => hOut.not_ge hy.2)
      simp only [completedCompactAbelSource,if_pos (show 0 < x.2 from h),hW,zero_mul,zero_div]
    · exact if_neg h
def completedCompactAbelPart (w : ℝ → ℂ) (k : ℕ) (imaginary : Bool) (z : ℝ × ℝ × ℝ) (p : ℝ) : ℝ :=
  if imaginary then (completedCompactAbelSource w k z.1 z.2.1 z.2.2 p).im
  else (completedCompactAbelSource w k z.1 z.2.1 z.2.2 p).re
theorem completedCompactAbelPart_smoothOn {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hs : ∀ t ∉ Icc (1/2:ℝ) 3, w t = 0) (k : ℕ) (imaginary : Bool) :
    ContDiffOn ℝ ∞ (uncurry (completedCompactAbelPart w k imaginary)) ({z : ℝ × ℝ × ℝ | (z.1,z.2.1) ∈ completedPoissonParameters ∧ 0 < z.2.2} ×ˢ univ) := by
  let S := {z : ℝ × ℝ × ℝ | (z.1,z.2.1) ∈ completedPoissonParameters ∧ 0 < z.2.2} ×ˢ (univ : Set ℝ)
  have hSub : S ⊆ {z : (ℝ × ℝ × ℝ) × ℝ | 0 < z.1.1 ∧ 0 < z.1.2.2} :=
    fun _ hz => ⟨(by norm_num : (0:ℝ) < 1/4).trans hz.1.1.1.1,hz.1.2⟩
  have h := (completedCompactAbelSource_smoothOn k hw hs).mono hSub
  cases imaginary
  · exact Complex.reCLM.contDiff.comp_contDiffOn h
  · exact Complex.imCLM.contDiff.comp_contDiffOn h
theorem completedCompactAbelPart_flat {w : ℝ → ℂ} (hs : ∀ t ∉ Icc (1/2:ℝ) 3, w t = 0)
    (k : ℕ) (imaginary : Bool) {z : ℝ × ℝ × ℝ} (hz : (z.1,z.2.1) ∈ completedPoissonParameters) {p : ℝ}
    (hp : p ≤ 1/512 ∨ 32 ≤ p) :
    completedCompactAbelPart w k imaginary z p = 0 ∧ deriv (completedCompactAbelPart w k imaginary z) p = 0 := by
  have hρ := (by norm_num : (0:ℝ) < 1/4).trans hz.1.1
  let S := Icc ((z.1/3)^2) ((z.1/(1/2))^2)
  have hlo : (1/512:ℝ) < (z.1/3)^2 := by
    have hh : (1/12:ℝ) < z.1/3 := by linarith only [hz.1.1]
    exact (by norm_num : (1/512:ℝ) < (1/12)^2).trans (pow_lt_pow_left₀ hh (by norm_num) (by decide : 2 ≠ 0))
  have hhi : (z.1/(1/2))^2 < 32 := by
    have hh : z.1/(1/2) < 5 := by linarith only [hz.1.2]
    exact (pow_lt_pow_left₀ hh (by positivity) (by decide : 2 ≠ 0)).trans (by norm_num)
  have hpS : p ∉ S := fun h => hp.elim (fun hle => (hle.trans_lt hlo).not_ge h.1)
    (fun hle => (hhi.trans_le hle).not_ge h.2)
  have hzero (x : ℝ) (hx : x ∉ S) : completedCompactAbelPart w k imaginary z x = 0 := by
    have he : completedCompactAbelSource w k z.1 z.2.1 z.2.2 x = 0 := by
      by_contra h
      exact hx (completedCompactAbelSource_support k hρ hs h)
    cases imaginary <;> simp [completedCompactAbelPart,he]
  refine ⟨hzero p hpS,((hasDerivAt_const p (0:ℝ)).congr_of_eventuallyEq ?_).deriv⟩
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hpS] with x hx
  exact hzero x hx
end
end H1.ShortC2
end
/- H1S1CompletedAbelScalar -/
section
open Finset MeasureTheory Real H1Head.BFI
namespace H1.ShortC2
noncomputable section
theorem switchedInverseWeight_const_mul (c : ℝ) (F B χ : ℝ → ℝ) (e₁ e₂ X u v : ℝ) :
    switchedInverseWeight (fun p => c*F p) B χ e₁ e₂ X u v =
      c*switchedInverseWeight F B χ e₁ e₂ X u v := by
  unfold switchedInverseWeight inverseOrbitalProfile
  split_ifs
  · simp only [Complex.ofReal_re, inverseCosineAbel,scaledAbelSourceDeriv]
    have he (z a : ℝ) : c*F z/X^3*cosh a = c*(F z/X^3*cosh a) := by ring
    simp_rw [he,intervalIntegral.integral_const_mul]
    ring
  · simp only [Complex.zero_re,mul_zero]
theorem gramUnfoldedIntegrand_realWeight_const_mul (n m c e₁ e₂ d u ξ : ℝ) (F : ℝ → ℝ → ℝ) :
    gramUnfoldedIntegrand n m c e₁ e₂ (fun a b => (d*F a b:ℝ)) u ξ =
      (d:ℂ)*gramUnfoldedIntegrand n m c e₁ e₂ (fun a b => (F a b:ℂ)) u ξ := by
  simp only [gramUnfoldedIntegrand,Complex.ofReal_mul,Complex.real_smul]
  ring
end
end H1.ShortC2
end
/- H1S1CompletedCompactMain -/
section
open Finset Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def completedCompactFamilyParameter (positive : Bool) (z : AbelFamilyParameters) : ℝ × ℝ × ℝ :=
  (sqrt (z.2.2.1*completedHeightMagnitude positive z.2.2.2/z.1),z.2.1,z.2.2.1)
def completedCompactFamilyDomain (positive : Bool) : Set AbelFamilyParameters :=
  {z | 0 < z.1 ∧ 0 < z.2.2.1 ∧ 0 < completedHeightMagnitude positive z.2.2.2} ∩
  (completedCompactFamilyParameter positive ⁻¹' {p : ℝ × ℝ × ℝ | (p.1,p.2.1) ∈ completedPoissonParameters ∧ 0 < p.2.2})
theorem isOpen_completedCompactFamilyDomain (positive : Bool) : IsOpen (completedCompactFamilyDomain positive) := by
  let A : Set AbelFamilyParameters :=
    {z | 0 < z.1 ∧ 0 < z.2.2.1 ∧ 0 < completedHeightMagnitude positive z.2.2.2}
  have hm : Continuous (completedHeightMagnitude positive) := by
    cases positive <;> unfold completedHeightMagnitude <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have h₀ : IsOpen {z : AbelFamilyParameters | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have h₁ : IsOpen {z : AbelFamilyParameters | 0 < z.2.2.1} := isOpen_lt continuous_const continuous_snd.snd.fst
  have h₂ : IsOpen {z : AbelFamilyParameters | 0 < completedHeightMagnitude positive z.2.2.2} :=
    isOpen_lt continuous_const (hm.comp continuous_snd.snd.snd)
  have hA : IsOpen A := h₀.inter (h₁.inter h₂)
  have hP : ContinuousOn (completedCompactFamilyParameter positive) A := by
    unfold completedCompactFamilyParameter
    exact (((continuous_snd.snd.fst.mul (hm.comp continuous_snd.snd.snd)).continuousOn.div
      continuous_fst.continuousOn (fun z (hz : z ∈ A) => hz.1.ne')).sqrt).prodMk
      ((continuous_snd.fst.prodMk continuous_snd.snd.fst).continuousOn)
  have hO : IsOpen {p : ℝ × ℝ × ℝ | (p.1,p.2.1) ∈ completedPoissonParameters ∧ 0 < p.2.2} :=
    (isOpen_completedPoissonParameters.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (isOpen_lt continuous_const continuous_snd.snd)
  exact hP.isOpen_inter_preimage hA hO
def completedCompactFamilyPart (w : ℝ → ℂ) (k : ℕ) (im positive : Bool) (z : AbelFamilyParameters) : ℝ → ℝ :=
  completedCompactAbelPart w k im (completedCompactFamilyParameter positive z)
theorem completedCompactFamilyPart_smoothOn {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hws : ∀ t ∉ Icc (1/2:ℝ) 3, w t = 0) (k : ℕ) (im positive : Bool) :
    ContDiffOn ℝ ∞ (uncurry (completedCompactFamilyPart w k im positive))
      (completedCompactFamilyDomain positive ×ˢ univ) := by
  let U := completedCompactFamilyDomain positive
  have hm : ContDiff ℝ ∞ (completedHeightMagnitude positive) := by
    cases positive <;> unfold completedHeightMagnitude <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hp : ContDiffOn ℝ ∞ (completedCompactFamilyParameter positive) U := by
    have hr : ContDiff ℝ ∞ (fun z : AbelFamilyParameters => z.1) := contDiff_fst
    have hn : ContDiff ℝ ∞ (fun z : AbelFamilyParameters => z.2.2.1*completedHeightMagnitude positive z.2.2.2) :=
      contDiff_snd.snd.fst.mul (hm.comp contDiff_snd.snd.snd)
    exact ((hn.contDiffOn.div hr.contDiffOn (fun z (hz : z ∈ U) => hz.1.1.ne')).sqrt
      (fun z (hz : z ∈ U) => (div_pos (mul_pos hz.1.2.1 hz.1.2.2) hz.1.1).ne')).prodMk
      ((contDiff_snd.fst.prodMk contDiff_snd.snd.fst).contDiffOn)
  have h := (hp.comp contDiff_fst.contDiffOn (fun _ (hz : _ ∈ U ×ˢ (univ : Set ℝ)) => hz.1)).prodMk
    contDiff_snd.contDiffOn
  exact (completedCompactAbelPart_smoothOn hw hws k im).comp h
    (fun z hz => ⟨hz.1.2,mem_univ _⟩)
end
end H1.ShortC2
end
/- H1BTypeIIFullLevelWuLiSmallFactorPoissonZero -/
section
noncomputable section
open Finset H1Head.Pascadi H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform
namespace H1LowTail
private theorem fouvrySmallFactor_levelUnit_inv {u q : ℕ} [NeZero q] (hu : u.Coprime q) :
    (↑(ZMod.unitOfCoprime u hu)⁻¹ : ZMod q) = (wPhaseInverse u q : ZMod q) := by
  rw [← ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime]
  apply ZMod.inv_eq_of_mul_eq_one
  have he := (ZMod.intCast_eq_intCast_iff ((u : ℤ)*wPhaseInverse u q) 1 q).mpr
    (wPhaseInverse_spec hu)
  simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_one] using he
theorem fouvrySmallFactor_completeKloosterman_level_unit {q u : ℕ} [NeZero q]
    (hu : u.Coprime q) (j ℓ : ℤ) :
    completeKloosterman q (j : ZMod q) (ℓ*wPhaseInverse u q) =
      completeKloosterman q ((j : ZMod q)*(u : ZMod q)⁻¹) ℓ := by
  let v := ZMod.unitOfCoprime u hu
  have hV : (↑v⁻¹ : ZMod q) = (wPhaseInverse u q : ZMod q) :=
    fouvrySmallFactor_levelUnit_inv hu
  have hAct : (↑v⁻¹ : ZMod q) = (u : ZMod q)⁻¹ := by
    rw [← ZMod.inv_coe_unit,show (v : ZMod q) = u from rfl]
  have hInv : (↑v⁻¹ : ZMod q)*(v : ZMod q) = 1 := by
    rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
  rw [← hAct,completeKloosterman_eq_sum_units,completeKloosterman_eq_sum_units]
  apply Fintype.sum_equiv (Equiv.mulLeft v)
  intro z
  change ZMod.stdAddChar ((j : ZMod q)*(z : ZMod q) +
    ((ℓ*wPhaseInverse u q : ℤ) : ZMod q)*(↑z⁻¹ : ZMod q)) =
      ZMod.stdAddChar (((j : ZMod q)*(↑v⁻¹ : ZMod q))*((v*z : (ZMod q)ˣ) : ZMod q) +
        (ℓ : ZMod q)*(↑((v*z)⁻¹) : ZMod q))
  simp only [Int.cast_mul,← hV,mul_inv_rev,Units.val_mul]
  congr 1
  calc
    _ = (j : ZMod q)*(z : ZMod q) + (ℓ : ZMod q)*((↑z⁻¹ : ZMod q)*(↑v⁻¹ : ZMod q)) := by ring
    _ = _ := by
      rw [show ((j : ZMod q)*(↑v⁻¹ : ZMod q))*((v : ZMod q)*(z : ZMod q)) =
        (j : ZMod q)*((↑v⁻¹ : ZMod q)*(v : ZMod q))*(z : ZMod q) by ring,hInv,mul_one]
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorCusp -/
section
noncomputable section
open Finset Real MeasureTheory Set H1.ShortC2 H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform ComplexConjugate InnerProductSpace
namespace H1LowTail
def fouvrySmallFactorCompletedFrequency (u q : ℕ) (D : ℝ) (j ℓ : ℤ) : ℂ :=
  if hq : 0 < q then
    letI : NeZero q := ⟨hq.ne'⟩
    ((D/(q:ℝ)) • (𝓕 dyadicCutoffSchwartz) ((D/(q:ℝ))*j)) *
      completeKloosterman q (j : ZMod q) (ℓ*wPhaseInverse u q)
  else 0
private theorem completed_cusp_term {u s r : ℕ} (hu : 0 < u) (hs : 0 < s) (hr : 0 < r)
    (hcop : u.Coprime (r*s)) (D : ℝ) (w : ℕ → ℂ) (j ℓ : ℤ) :
    let c : TwoCuspModulus u s := ⟨r*s,Nat.mul_pos hr hs,dvd_mul_left s r,hcop⟩
    letI : NeZero c.val := ⟨c.property.1.ne'⟩
    w r * fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ =
      (D*sqrt (u:ℝ)) • ((twoCuspWidth c)⁻¹ •
        (w (c.val/s) * (𝓕 dyadicCutoffSchwartz) ((D/(c.val:ℝ))*j) *
          completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) ℓ)) := by
  intro c
  let q := r*s
  have hq : 0 < q := Nat.mul_pos hr hs
  have : NeZero q := ⟨hq.ne'⟩
  have hU : (↑(twoCuspLevelUnit c)⁻¹ : ZMod q) = (u : ZMod q)⁻¹ := by
    rw [← ZMod.inv_coe_unit]
    rfl
  have hBack : q/s = r := Nat.mul_div_cancel r hs
  have hScalar : (D*sqrt (u:ℝ))*(twoCuspWidth c)⁻¹ = D/(q:ℝ) := by
    have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
    have hu₀ : 0 < sqrt (u:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hu)
    change (D*sqrt (u:ℝ))*((q:ℝ)*sqrt (u:ℝ))⁻¹ = D/(q:ℝ)
    field_simp
  let a := (𝓕 dyadicCutoffSchwartz) ((D/(q:ℝ))*j)
  let K := completeKloosterman q ((j:ZMod q)*(u : ZMod q)⁻¹) ℓ
  have hTerm : fouvrySmallFactorCompletedFrequency u q D j ℓ = ((D/(q:ℝ)) • a)*K := by
    unfold fouvrySmallFactorCompletedFrequency
    rw [dif_pos hq]
    exact congrArg (fun z : ℂ => ((D/(q:ℝ)) • a)*z)
      (fouvrySmallFactor_completeKloosterman_level_unit (q := q) hcop j ℓ)
  change w r*fouvrySmallFactorCompletedFrequency u q D j ℓ =
    (D*sqrt (u:ℝ)) • (twoCuspWidth c)⁻¹ •
      (w (q/s)*a*completeKloosterman q ((j:ZMod q)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod q)) ℓ)
  rw [hTerm,hBack,hU,smul_smul,hScalar]
  change w r*(((D/(q:ℝ)) • a)*K) = (D/(q:ℝ)) • (w r*a*K)
  simp only [Complex.real_smul]
  ring
theorem fouvrySmallFactor_completed_cusp_sum {u s K : ℕ}
    (hu : 0 < u) (hs : 0 < s) (D : ℝ) (w : ℕ → ℂ) (j ℓ : ℤ) :
    (∑ r ∈ Finset.Icc 1 (K/s), w r * (if u.Coprime (r*s) then
      fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ else 0)) =
    (D*sqrt (u:ℝ)) • ∑ c ∈ twoCuspModuli u s K, (twoCuspWidth c)⁻¹ •
      (w (c.val/s) * (𝓕 dyadicCutoffSchwartz) ((D/(c.val:ℝ))*j) *
        completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) ℓ) := by
  classical
  let R := Finset.Icc 1 (K/s)
  let A := R.filter (fun r => u.Coprime (r*s))
  let F (r : ℕ) := w r * fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ
  let G (c : TwoCuspModulus u s) := (twoCuspWidth c)⁻¹ •
    (w (c.val/s) * (𝓕 dyadicCutoffSchwartz) ((D/(c.val:ℝ))*j) *
      completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) ℓ)
  have hA (r : A) : 1 ≤ r.val ∧ r.val ≤ K/s ∧ u.Coprime (r.val*s) := by
    obtain ⟨hR,hcop⟩ := mem_filter.mp r.property
    exact ⟨(Finset.mem_Icc.mp hR).1,(Finset.mem_Icc.mp hR).2,hcop⟩
  let toModulus (r : A) : TwoCuspModulus u s :=
    ⟨r.val*s, Nat.mul_pos (hA r).1 hs, dvd_mul_left s r.val, (hA r).2.2⟩
  let embed : A ↪ TwoCuspModulus u s :=
    ⟨toModulus, fun r v h =>
      Subtype.ext ((Nat.mul_left_inj hs.ne').mp (congrArg Subtype.val h))⟩
  have hModuli : A.attach.map embed = twoCuspModuli u s K := by
    ext c
    rw [mem_map,mem_twoCuspModuli]
    constructor
    · rintro ⟨r,_,rfl⟩
      exact (Nat.le_div_iff_mul_le hs).mp (hA r).2.1
    · intro hc
      have hmul : c.val/s*s = c.val := Nat.div_mul_cancel c.property.2.1
      have hpos : 1 ≤ c.val/s := Nat.pos_of_ne_zero (fun h =>
        c.property.1.ne' (by simpa only [h,zero_mul] using hmul.symm))
      let r : A := ⟨c.val/s,mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpos,Nat.div_le_div_right hc⟩,hmul.symm ▸ c.property.2.2⟩⟩
      exact ⟨r,mem_attach A r,Subtype.ext hmul⟩
  change _ = (D*sqrt (u:ℝ)) • ∑ c ∈ twoCuspModuli u s K,G c
  calc
    _ = ∑ r ∈ A,F r := by
      rw [show A = R.filter (fun r => u.Coprime (r*s)) from rfl,sum_filter]
      apply sum_congr rfl
      intro r _
      simp only [mul_ite,mul_zero,F]
    _ = ∑ r ∈ A.attach,F r.val := (sum_attach A F).symm
    _ = ∑ r ∈ A.attach,(D*sqrt (u:ℝ)) • G (embed r) :=
      sum_congr rfl (fun r _ => completed_cusp_term hu hs (hA r).1 (hA r).2.2 D w j ℓ)
    _ = (D*sqrt (u:ℝ)) • ∑ c ∈ twoCuspModuli u s K,G c := by
      rw [← smul_sum,← hModuli,sum_map]
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorProfile -/
section
noncomputable section
open Finset Function MeasureTheory Real Set H1Head.BFI H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ComplexConjugate
namespace H1LowTail
def fouvrySmallFactorProfileSum {u s : ℕ} (K : ℕ) (j n : ℤ) (W : ℝ → ℝ → ℝ) : ℂ :=
  ∑ c ∈ twoCuspModuli u s K, (twoCuspWidth c)⁻¹ •
    (completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n *
      ∫ t in Ioi (0:ℝ), ∫ ξ : ℝ,
        gramUnfoldedIntegrand (n.natAbs:ℝ) (j.natAbs:ℝ) (twoCuspWidth c)
          (-(n:ℝ)/n.natAbs) (-(j:ℝ)/j.natAbs) (fun x y => (W x y:ℂ)) t ξ)
theorem exists_fouvrySmallFactorProfilePairing {u s : ℕ} (hu : 0 < u) (K : ℕ)
    {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0)
    {a b Y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hY : 0 < Y)
    (χ ψ : ℝ → ℝ) (hχ : Continuous χ) (hψ : Continuous ψ)
    (hχs : ∀ x ∉ Icc a b, χ x = 0) (hψs : ∀ x ∉ Icc a b, ψ x = 0) :
    letI : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
    ∃ L : C(Set.Icc a b × Set.Icc a b,ℝ) →L[ℝ] ℂ,
      ∀ f : C(Set.Icc a b × Set.Icc a b,ℝ),
        L f = fouvrySmallFactorProfileSum (u := u) (s := s) K j n (fun x y =>
          (χ (Y*x)/sqrt Y)*(ψ (Y*y)/sqrt Y)*f (clampOrbitalHeight hab (Y*x),clampOrbitalHeight hab (Y*y))) := by
  let A := a/Y
  let B := b/Y
  let _ : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  let _ : CompactSpace (Set.Icc A B) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hAB : A ≤ B := div_le_div_of_nonneg_right hab hY.le
  have hA : 0 < A := div_pos ha hY
  let F (x : ℝ) := χ (Y*x)/sqrt Y
  let G (x : ℝ) := ψ (Y*x)/sqrt Y
  have hF : Continuous F := (hχ.comp (continuous_const.mul continuous_id)).div_const _
  have hG : Continuous G := (hψ.comp (continuous_const.mul continuous_id)).div_const _
  have hSupport (x : ℝ) : x ∈ Set.Icc A B ↔ Y*x ∈ Set.Icc a b := by
    change a/Y ≤ x ∧ x ≤ b/Y ↔ a ≤ Y*x ∧ Y*x ≤ b
    rw [div_le_iff₀ hY,le_div_iff₀ hY,mul_comm x Y]
  have hFs (x : ℝ) (hx : x ∉ Set.Icc A B) : F x = 0 := by
    simp only [F,hχs _ (fun h => hx ((hSupport x).2 h)),zero_div]
  have hGs (x : ℝ) (hx : x ∉ Set.Icc A B) : G x = 0 := by
    simp only [G,hψs _ (fun h => hx ((hSupport x).2 h)),zero_div]
  let q : C(Set.Icc A B,Set.Icc a b) :=
    ⟨fun x => ⟨Y*x.val,(hSupport x.val).1 x.property⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  let D : C(Set.Icc A B × Set.Icc A B,Set.Icc a b × Set.Icc a b) :=
    ⟨fun w => (q w.1,q w.2),(q.continuous.comp continuous_fst).prodMk (q.continuous.comp continuous_snd)⟩
  have hn₀ : (0:ℝ) < n.natAbs := Nat.cast_pos.2 (Int.natAbs_pos.2 hn)
  have hj₀ : (0:ℝ) < j.natAbs := Nat.cast_pos.2 (Int.natAbs_pos.2 hj)
  have hEach (c : TwoCuspModulus u s) :=
    exists_orbitalProfilePairing hn₀ hj₀ (twoCuspWidth_pos hu c) hA hAB
      (-(n:ℝ)/n.natAbs) (-(j:ℝ)/j.natAbs) F G hF hG hFs hGs
  choose P hP using hEach
  let coeff (c : TwoCuspModulus u s) : ℂ :=
    ((twoCuspWidth c)⁻¹:ℝ)*
      completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n
  let L : C(Set.Icc a b × Set.Icc a b,ℝ) →L[ℝ] ℂ :=
    ∑ c ∈ twoCuspModuli u s K, coeff c • ((P c).comp (ContinuousMap.compCLM ℝ ℝ D))
  refine ⟨L,?_⟩
  intro f
  have hClamp (x : ℝ) (hx : x ∈ Set.Icc A B) :
      q (clampOrbitalHeight hAB x) = clampOrbitalHeight hab (Y*x) := by
    apply Subtype.ext
    change Y*(clampOrbitalHeight hAB x : ℝ) = (clampOrbitalHeight hab (Y*x) : ℝ)
    rw [clampOrbitalHeight_of_mem hAB hx,clampOrbitalHeight_of_mem hab ((hSupport x).1 hx)]
  have hScale (x y : ℝ) : F x*G y*(f.comp D) (clampOrbitalHeight hAB x,clampOrbitalHeight hAB y) =
      F x*G y*f (clampOrbitalHeight hab (Y*x),clampOrbitalHeight hab (Y*y)) := by
    by_cases hx : x ∈ Set.Icc A B
    · by_cases hy : y ∈ Set.Icc A B
      · change F x*G y*f (q (clampOrbitalHeight hAB x),q (clampOrbitalHeight hAB y)) = _
        rw [hClamp x hx,hClamp y hy]
      · simp only [hGs _ hy,mul_zero,zero_mul]
    · simp only [hFs _ hx,zero_mul]
  unfold L fouvrySmallFactorProfileSum
  rw [_root_.sum_apply]
  apply sum_congr rfl
  intro c _
  rw [smul_apply,ContinuousLinearMap.comp_apply,ContinuousMap.compCLM_apply,hP c]
  simp_rw [hScale]
  simp only [coeff,Complex.real_smul,smul_eq_mul,mul_assoc,F,G]
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorTaylor -/
section
open Finset Function Real Set H1.ShortC2
namespace H1LowTail
noncomputable section
theorem norm_fouvrySmallFactorProfileBox_le_of_prefix
    (Q : Finset (ℕ × ℕ)) (hQ : ∀ q : Q, 0 < q.val.1) (K I J : ℕ) (A B : ℤ)
    (hI : ∀ i ∈ range I, A+(i:ℤ) ≠ 0) (hJ : ∀ j ∈ range J, B+(j:ℤ) ≠ 0)
    {a b Y A₀ B₀ A₁ B₁ C₀ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hY : 0 < Y)
    (hA₀ : A₀ ≤ a) (hB₀ : b ≤ B₀) (hA₁ : A₀ < A₁) (hB₁ : A₀ < B₁)
    (χ ψ : ℝ → ℝ) (hχ : Continuous χ) (hψ : Continuous ψ)
    (hχs : ∀ u ∉ Set.Icc a b, χ u = 0) (hψs : ∀ u ∉ Set.Icc a b, ψ u = 0)
    (c : Q → ℕ → ℂ) (f : Q → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hf : ∀ q i j, Continuous (uncurry (f q i j)))
    (h₁ : ∀ q i j v, ContDiff ℝ (6:ℕ) (fun u => f q i j u v))
    (hleft : ∀ q i j v u, u < A₁ → f q i j u v = 0)
    (h₂ : ∀ q i j t, ContDiff ℝ (6:ℕ) (fun v => iteratedDeriv 6 (fun u => f q i j u v) t))
    (hbot : ∀ q i j u v, v < B₁ → f q i j u v = 0)
    (hd : ∀ q i j, Continuous (uncurry (tensorTaylorMixedDerivative 5 5 (f q i j))))
    (h₀₁ : ∀ q j, f q I j = 0) (h₀₂ : ∀ q i, f q i J = 0)
    (w : ℕ → ℕ → ℝ) (hw : ∀ i ∈ range I, ∀ j ∈ range J, 0 ≤ w i j)
    (hΔ : ∀ q : Q, ∀ i ∈ range I, ∀ j ∈ range J, ∀ t ∈ Set.Icc A₀ B₀, ∀ s ∈ Set.Icc A₀ B₀,
      |rectangleMixedDifference (fun i j => tensorTaylorMixedDerivative 5 5 (f q i j) t s) i j| ≤ w i j)
    (hPrefix : ∀ i ∈ range I, ∀ j ∈ range J, ∀ t ∈ Set.Icc A₀ B₀, ∀ s ∈ Set.Icc A₀ B₀,
      (∑ q ∈ Q.attach, ‖∑ k ∈ range (i+1), ∑ l ∈ range (j+1), c q l*
        fouvrySmallFactorProfileSum (u := q.val.1) (s := q.val.2) K (A+k) (B+l) (fun u v =>
          (χ (Y*u)/sqrt Y)*(ψ (Y*v)/sqrt Y)*
            (truncatedTaylorKernel 5 (Y*u) t * truncatedTaylorKernel 5 (Y*v) s))‖) ≤ C₀) :
    ‖∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J, c q j*
      fouvrySmallFactorProfileSum (u := q.val.1) (s := q.val.2) K (A+i) (B+j) (fun u v =>
        (χ (Y*u)/sqrt Y)*(ψ (Y*v)/sqrt Y)*f q i j (Y*u) (Y*v))‖ ≤
      (B₀-A₀)^2*((∑ i ∈ range I, ∑ j ∈ range J,w i j)*C₀) := by
  classical
  let S := Set.Icc a b
  let _ : CompactSpace S := isCompact_iff_compactSpace.1 isCompact_Icc
  let x : C(S,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  have hEach (q : Q) (i : ↥(range I)) (j : ↥(range J)) :=
    exists_fouvrySmallFactorProfilePairing (s := q.val.2) (hQ q) K (hI i.val i.property) (hJ j.val j.property)
      ha hab hY χ ψ hχ hψ hχs hψs
  choose P hP using hEach
  let L (q : Q) (i j : ℕ) : C(S × S,ℝ) →L[ℝ] ℂ :=
    if hi : i ∈ range I then if hj : j ∈ range J then c q j • P q ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
  have hRealize (q : Q) {i j : ℕ} (hi : i ∈ range I) (hj : j ∈ range J)
      (W : C(S × S,ℝ)) (G : ℝ → ℝ → ℝ) (hG : ∀ u v : S, W (u,v) = G u.val v.val) :
      L q i j W = c q j*fouvrySmallFactorProfileSum (u := q.val.1) (s := q.val.2) K (A+i) (B+j) (fun u v =>
        (χ (Y*u)/sqrt Y)*(ψ (Y*v)/sqrt Y)*G (Y*u) (Y*v)) := by
    have hClamp (u v : ℝ) :
        (χ (Y*u)/sqrt Y)*(ψ (Y*v)/sqrt Y)*W (clampOrbitalHeight hab (Y*u),clampOrbitalHeight hab (Y*v)) =
        (χ (Y*u)/sqrt Y)*(ψ (Y*v)/sqrt Y)*G (Y*u) (Y*v) := by
      by_cases hu : Y*u ∈ Set.Icc a b
      · by_cases hv : Y*v ∈ Set.Icc a b
        · rw [hG,clampOrbitalHeight_of_mem hab hu,clampOrbitalHeight_of_mem hab hv]
        · simp only [hψs _ hv,zero_div,mul_zero,zero_mul]
      · simp only [hχs _ hu,zero_div,zero_mul]
    simp only [L,dif_pos hi,dif_pos hj,smul_apply,smul_eq_mul,hP]
    simp only [hClamp]
  have hx (u : S) : x u ∈ Set.Icc A₀ B₀ :=
    ⟨hA₀.trans u.property.1,u.property.2.trans hB₀⟩
  have hAB : A₀ ≤ B₀ := hA₀.trans (hab.trans hB₀)
  have hTest (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J)
      (t : ℝ) (ht : t ∈ Set.Icc A₀ B₀) (s : ℝ) (hs : s ∈ Set.Icc A₀ B₀) :
      (∑ q ∈ Q.attach, ‖∑ k ∈ range (i+1), ∑ l ∈ range (j+1),
        L q k l (tensorTaylorTest 5 5 x 1 x 1 t s)‖) ≤ C₀ := by
    have he (q : Q) {k l : ℕ} (hk : k ∈ range (i+1)) (hl : l ∈ range (j+1)) :=
      hRealize q (mem_range.2 (lt_of_lt_of_le (mem_range.1 hk) (mem_range.1 hi)))
        (mem_range.2 (lt_of_lt_of_le (mem_range.1 hl) (mem_range.1 hj)))
        (tensorTaylorTest 5 5 x 1 x 1 t s)
        (fun u v => truncatedTaylorKernel 5 u t*truncatedTaylorKernel 5 v s)
        (fun (u v : S) => by
          change (1*truncatedTaylorKernel 5 u.val t)*(1*truncatedTaylorKernel 5 v.val s) = _
          simp only [one_mul])
    have hEq (q : Q) : (∑ k ∈ range (i+1),∑ l ∈ range (j+1), L q k l (tensorTaylorTest 5 5 x 1 x 1 t s)) =
        ∑ k ∈ range (i+1),∑ l ∈ range (j+1), c q l*
          fouvrySmallFactorProfileSum (u := q.val.1) (s := q.val.2) K (A+k) (B+l) (fun u v =>
            (χ (Y*u)/sqrt Y)*(ψ (Y*v)/sqrt Y)*
              (truncatedTaylorKernel 5 (Y*u) t*truncatedTaylorKernel 5 (Y*v) s)) :=
      sum_congr rfl (fun _ hk => sum_congr rfl (fun _ hl => he q hk hl))
    simpa only [hEq] using hPrefix i hi j hj t ht s hs
  have hBound := norm_sum_pairing_taylor_prefix_le Q.attach I J (by decide : 5 ≠ 0) (by decide : 5 ≠ 0)
    x 1 x 1 f hf L hAB hAB hA₁ hB₁ hx hx h₁ hleft h₂ hbot hd h₀₁ h₀₂ w hw
    (fun q _ i hi j hj t ht s hs => hΔ q i hi j hj t ht s hs) hTest
  have hBox :
      (∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J,
        L q i j (tensorTaylorWindow x 1 x 1 (f q i j) (hf q i j))) =
        ∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J, c q j*
          fouvrySmallFactorProfileSum (u := q.val.1) (s := q.val.2) K (A+i) (B+j) (fun u v =>
            (χ (Y*u)/sqrt Y)*(ψ (Y*v)/sqrt Y)*f q i j (Y*u) (Y*v)) :=
    sum_congr rfl (fun q _ => sum_congr rfl (fun i hi => sum_congr rfl (fun j hj =>
      hRealize q hi hj _ (f q i j) (fun u v => by
        change ((1:ℝ)*1)*f q i j u.val v.val = _
        simp only [one_mul]))))
  rw [hBox] at hBound
  simpa only [pow_two] using hBound
end
end H1LowTail
end
/- H1BTypeIIFullLevelWuLiSmallFactorLinearity -/
section
open Finset Function Real Set H1.ShortC2
namespace H1LowTail
noncomputable section
theorem fouvrySmallFactorProfileSum_sum_smul {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (F : ι → ℝ → ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hF : ∀ i ∈ I, Continuous (uncurry (F i)))
    (hFs : ∀ i ∈ I, ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → F i u v = 0)
    {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0) {r s : ℕ} (hr : 0 < r) (K : ℕ) :
    fouvrySmallFactorProfileSum (u := r) (s := s) K j n (fun u v => ∑ i ∈ I,w i*F i u v) =
      ∑ i ∈ I,w i • fouvrySmallFactorProfileSum (u := r) (s := s) K j n (F i) := by
  let lo := a/2
  let hi := b+1
  have hlo : 0 < lo := half_pos ha
  have hab' : lo ≤ hi := by dsimp only [lo,hi]; linarith only [ha,hab]
  let S := Icc lo hi
  letI : CompactSpace S := isCompact_iff_compactSpace.1 isCompact_Icc
  let χ (u : ℝ) := smoothTransition ((2/a)*u-1)*smoothTransition (b+1-u)
  have hχ : Continuous χ := smoothTransition.continuous.comp ((continuous_const.mul continuous_id).sub continuous_const) |>.mul
    (smoothTransition.continuous.comp (continuous_const.sub continuous_id))
  have hχs (u : ℝ) (hu : u ∉ S) : χ u = 0 := by
    by_cases h : lo ≤ u
    · have hu' : hi < u := lt_of_not_ge (fun h' => hu ⟨h,h'⟩)
      have h' : b+1-u ≤ 0 := by dsimp only [hi] at hu'; linarith only [hu']
      simp only [χ,smoothTransition.zero_of_nonpos h',mul_zero]
    · have h₀ : u ≤ a/2 := (lt_of_not_ge h).le
      have h' : (2/a)*u-1 ≤ 0 := by
        rw [div_mul_eq_mul_div]
        exact sub_nonpos.2 ((div_le_one ha).2 (by linarith only [h₀]))
      simp only [χ,smoothTransition.zero_of_nonpos h',zero_mul]
  have hχ₁ (u : ℝ) (hu : u ∈ Icc a b) : χ u = 1 := by
    have h₀ : 1 ≤ (2/a)*u-1 := by
      rw [div_mul_eq_mul_div]
      have h := (le_div_iff₀ ha).2 (mul_le_mul_of_nonneg_left hu.1 (by norm_num : (0:ℝ) ≤ 2))
      linarith only [h]
    simp only [χ,smoothTransition.one_of_one_le h₀,smoothTransition.one_of_one_le (by linarith only [hu.2] : 1 ≤ b+1-u),one_mul]
  have hSS : Icc a b ⊆ S := Icc_subset_Icc (by dsimp only [lo]; linarith only [ha]) (by dsimp only [hi]; linarith)
  obtain ⟨L,hL⟩ := exists_fouvrySmallFactorProfilePairing (s := s) hr K hj hn hlo hab' zero_lt_one χ χ hχ hχ hχs hχs
  let f (i : I) : C(S × S,ℝ) := ⟨fun p => F i p.1 p.2,
    (hF i i.property).comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hEval (g : C(S × S,ℝ)) (d : ℝ → ℝ → ℝ)
      (hd : ∀ u v, g (u,v) = d u v) (hds : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → d u v = 0) :
      L g = fouvrySmallFactorProfileSum (u := r) (s := s) K j n d := by
    have h (u v : ℝ) : χ u*χ v*g (clampOrbitalHeight hab' u,clampOrbitalHeight hab' v) = d u v := by
      by_cases hu : u ∈ S
      · by_cases hv : v ∈ S
        · rw [hd,clampOrbitalHeight_of_mem hab' hu,clampOrbitalHeight_of_mem hab' hv]
          by_cases hz : (u,v) ∈ Icc a b ×ˢ Icc a b
          · rw [hχ₁ u hz.1,hχ₁ v hz.2,one_mul,one_mul]
          · rw [hds _ _ hz,mul_zero]
        · simp only [hχs _ hv,mul_zero,zero_mul,hds _ _ (fun hz => hv (hSS hz.2))]
      · simp only [hχs _ hu,zero_mul,hds _ _ (fun hz => hu (hSS hz.1))]
    rw [hL g]
    simp only [one_mul,sqrt_one,div_one,h]
  have hEach (i : I) : L (f i) = fouvrySmallFactorProfileSum (u := r) (s := s) K j n (F i) :=
    hEval (f i) (F i) (fun _ _ => rfl) (hFs i i.property)
  have hSum : L (∑ i ∈ I.attach,w i.val • f i) =
      fouvrySmallFactorProfileSum (u := r) (s := s) K j n (fun u v => ∑ i ∈ I,w i*F i u v) := by
    refine hEval _ _ ?_ ?_
    · intro u v
      simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
      exact sum_attach I (fun i => w i*F i u v)
    · intro u v h
      exact sum_eq_zero (fun i hi => by rw [hFs i hi u v h,mul_zero])
  rw [← hSum,map_sum]
  simp only [map_smul,hEach]
  exact sum_attach I (fun i => w i • fouvrySmallFactorProfileSum (u := r) (s := s) K j n (F i))
def fouvrySmallFactorProfileBox (Q : Finset (ℕ × ℕ)) (K : ℕ) (A B : ℤ) (I J : ℕ)
    (d : Q → ℕ → ℂ) (F : Q → ℕ → ℕ → ℝ → ℝ → ℝ) : ℂ :=
  ∑ q ∈ Q.attach,∑ i ∈ range I,∑ j ∈ range J,d q j*fouvrySmallFactorProfileSum (u := q.val.1) (s := q.val.2) K (A+i) (B+j) (F q i j)
theorem fouvrySmallFactorProfileBox_sum_smul {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (Q : Finset (ℕ × ℕ)) (hq : ∀ q : Q, 0 < q.val.1) (K : ℕ) (A B : ℤ) (I J : ℕ)
    (hI : ∀ i ∈ range I, A+(i:ℤ) ≠ 0) (hJ : ∀ j ∈ range J, B+(j:ℤ) ≠ 0)
    (d : Q → ℕ → ℂ) (F : ι → Q → ℕ → ℕ → ℝ → ℝ → ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hF : ∀ s ∈ S, ∀ (q : Q), ∀ i ∈ range I, ∀ j ∈ range J, Continuous (uncurry (F s q i j)))
    (hFs : ∀ s ∈ S, ∀ (q : Q), ∀ i ∈ range I, ∀ j ∈ range J, ∀ u v,
      (u,v) ∉ Icc a b ×ˢ Icc a b → F s q i j u v = 0) :
    fouvrySmallFactorProfileBox Q K A B I J d (fun q i j u v => ∑ s ∈ S,w s*F s q i j u v) =
      ∑ s ∈ S,w s • fouvrySmallFactorProfileBox Q K A B I J d (F s) := by
  let G (s : ι) (q : Q) (i j : ℕ) := w s • (d q j*fouvrySmallFactorProfileSum (u := q.val.1) (s := q.val.2) K (A+i) (B+j) (F s q i j))
  unfold fouvrySmallFactorProfileBox
  simp only [smul_sum]
  calc
    _ = ∑ q ∈ Q.attach,∑ i ∈ range I,∑ j ∈ range J,∑ s ∈ S,G s q i j := by
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [fouvrySmallFactorProfileSum_sum_smul S w (fun s => F s q i j) ha hab
        (fun s hs => hF s hs q i hi j hj) (fun s hs => hFs s hs q i hi j hj) (hI i hi) (hJ j hj) (s := q.val.2) (hq q),mul_sum]
      exact sum_congr rfl (fun _ _ => by simp only [G,Complex.real_smul]; ring)
    _ = ∑ q ∈ Q.attach,∑ i ∈ range I,∑ s ∈ S,∑ j ∈ range J,G s q i j :=
      sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_comm))
    _ = ∑ q ∈ Q.attach,∑ s ∈ S,∑ i ∈ range I,∑ j ∈ range J,G s q i j := sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := sum_comm
end
end H1LowTail
end
/- H1BTypeIIFullLevelWuLiSmallFactorAbel -/
section
noncomputable section
open Real Set H1.ShortC2 H1Spectrum H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform ContDiff
namespace H1LowTail
theorem fouvrySmallFactor_completedAbelCellResidual_eq_zero {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) (hws : ∀ u ∉ Icc (1/2:ℝ) 3, w u = 0)
    {ρ ν X B : ℝ} (hρ : ρ ∈ Ioo (1/4:ℝ) (5/2)) (hX : 0 < X) (hX' : X ≤ 1/16)
    (hB : 0 < B) {j ℓ : ℤ} (hj : j ≠ 0) (hℓ : ℓ ≠ 0)
    (hScale : gramScale (ℓ.natAbs:ℝ) (j.natAbs:ℝ) B ≤ 1) :
    completedAbelCellResidual (completedPoissonAbelSource w ρ ν) X j ℓ B = 0 := by
  obtain ⟨C,_,hBound⟩ := norm_completedAbelCellResidual_le
  let F := completedPoissonAbelSource w ρ ν
  have hSmooth := completedPoissonAbelSource_smooth hw (by norm_num : (0:ℝ) < 3) hws
    ((by norm_num : (0:ℝ) < 1/4).trans hρ.1) ν
  have hFlat (p : ℝ) (hp : p ≤ 1/512 ∨ 32 ≤ p) :
      F p = 0 ∧ deriv (fun v => (F v).re) p = 0 ∧ deriv (fun v => (F v).im) p = 0 := by
    have hz : (ρ,ν) ∈ completedPoissonParameters := ⟨hρ,mem_univ _⟩
    have hRe := completedPoissonSourcePart_flat hws false hz hp
    have hIm := completedPoissonSourcePart_flat hws true hz hp
    change (F p).re = 0 ∧ deriv (fun v => (F v).re) p = 0 at hRe
    change (F p).im = 0 ∧ deriv (fun v => (F v).im) p = 0 at hIm
    refine ⟨?_,hRe.2,hIm.2⟩
    exact Complex.ext hRe.1 hIm.1
  have hXb : X^2*32 ≤ 1/8 := by
    have h := pow_le_pow_left₀ hX.le hX' 2
    nlinarith only [h]
  have h := hBound (F := F) (a := 1/512) (b := 32) (by norm_num) (by norm_num)
    hX hXb hB (Complex.reCLM.contDiff.comp (hSmooth.of_le (by exact WithTop.coe_le_coe.2 le_top)))
    (Complex.imCLM.contDiff.comp (hSmooth.of_le (by exact WithTop.coe_le_coe.2 le_top)))
    (hFlat _ (Or.inl le_rfl)).1 (hFlat _ (Or.inr le_rfl)).1 (fun p hp => by
      by_cases h₁ : p ≤ 1/512
      · exact hFlat p (Or.inl h₁)
      · have h₂ : 32 < p := lt_of_not_ge fun h => hp ⟨(lt_of_not_ge h₁).le,h⟩
        exact hFlat p (Or.inr h₂.le)) hj hℓ
  rw [if_pos hScale] at h
  exact norm_le_zero_iff.1 h
theorem fouvrySmallFactor_completed_cusp_cell_eq_orbital {u s : ℕ}
    (hu : 0 < u) (hs : 0 < s) (c : TwoCuspModulus u s)
    {C D X : ℝ} (hC : 0 < C) (hX : 0 < X) (hX' : X ≤ 1/16)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hws : ∀ u ∉ Icc (1/2:ℝ) 3, w u = 0)
    {j ℓ : ℤ} (hj : j ≠ 0) (hℓ : ℓ ≠ 0)
    (hScale : gramScale (ℓ.natAbs:ℝ) (j.natAbs:ℝ) (twoCuspWidth c) ≤ 1) :
    let C' := C*(s:ℝ)
    let ρ := sqrt ((j.natAbs:ℝ)*ℓ.natAbs)/(sqrt (u:ℝ)*(C'*X))
    let F := completedPoissonAbelSource w ρ ((D/C')*j)
    let K := completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) ℓ
    ρ ∈ Ioo (1/4:ℝ) (5/2) →
    w (((c.val/s:ℕ):ℝ)/C)*bfiPoissonWeight D c.val j*K =
      (D*sqrt (u:ℝ)) • ((twoCuspWidth c)⁻¹ •
        (K*completedAbelOrbital F X j ℓ (twoCuspWidth c))) := by
  intro C' ρ F K hρ
  haveI : NeZero c.val := ⟨c.property.1.ne'⟩
  have hs₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hC' : 0 < C' := mul_pos hC hs₀
  have hWidth := twoCuspWidth_pos hu c
  have hDiv : ((c.val/s:ℕ):ℝ)/C = (c.val:ℝ)/C' := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.div_mul_cancel c.property.2.1)
    simp only [Nat.cast_mul] at h
    apply (div_eq_div_iff hC.ne' hC'.ne').2
    change ((c.val/s:ℕ):ℝ)*(C*(s:ℝ)) = (c.val:ℝ)*C
    rw [mul_left_comm,h,mul_comm]
  have hZero : completedAbelCellResidual F X j ℓ (twoCuspWidth c) = 0 :=
    fouvrySmallFactor_completedAbelCellResidual_eq_zero hw hws hρ hX hX' hWidth hj hℓ hScale
  have he := bfiCompletedSignedCell_eq_orbital_sub_residual hu (twoCuspLevelUnit c) hC' hX D w hj hℓ
  change w ((c.val:ℝ)/C')*bfiPoissonWeight D c.val j*K =
    (D*sqrt (u:ℝ)) • ((twoCuspWidth c)⁻¹ •
      (K*(completedAbelOrbital F X j ℓ (twoCuspWidth c)-
        completedAbelCellResidual F X j ℓ (twoCuspWidth c)))) at he
  rw [hDiv]
  rw [hZero,sub_zero] at he
  exact he
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorAbelReturn -/
section
noncomputable section
open Finset MeasureTheory Real Set H1Spectrum H1.ShortC2 H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff FourierTransform
namespace H1LowTail
def fouvrySmallFactorPoissonRow {u s : ℕ} (K : ℕ) (w : ℝ → ℂ) (C D : ℝ) (j ℓ : ℤ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 (K/s), w ((r:ℝ)/C) * (if u.Coprime (r*s) then
    fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ else 0)
def fouvrySmallFactorAbelProfile (w : ℝ → ℂ) (im : Bool) (C D X : ℝ) (u s : ℕ) (j ℓ : ℤ) :
    ℝ → ℝ → ℝ :=
  let C' := C*(s:ℝ)
  let ρ := sqrt ((j.natAbs:ℝ)*ℓ.natAbs)/(sqrt (u:ℝ)*(C'*X))
  switchedInverseWeight (deriv (completedPoissonSourcePart w im (ρ,(D/C')*j)))
    swapAbelRatio swapAbelProductCutoff (-(ℓ:ℝ)/ℓ.natAbs) (-(j:ℝ)/j.natAbs) X
theorem fouvrySmallFactorProfileSum_const_mul {u s : ℕ} (K : ℕ) (j ℓ : ℤ) (c : ℝ)
    (F : ℝ → ℝ → ℝ) :
    fouvrySmallFactorProfileSum (u := u) (s := s) K j ℓ (fun x y => c*F x y) =
      (c:ℂ)*fouvrySmallFactorProfileSum (u := u) (s := s) K j ℓ F := by
  unfold fouvrySmallFactorProfileSum
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  simp_rw [gramUnfoldedIntegrand_realWeight_const_mul,integral_const_mul]
  simp only [Complex.real_smul]
  ring
theorem fouvrySmallFactorPoissonRow_eq_profiles {u s : ℕ} (hu : 0 < u) (hs : 0 < s)
    (K : ℕ) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hws : ∀ u ∉ Icc (1/2:ℝ) 3, w u = 0)
    {C D X : ℝ} (hC : 0 < C) (hX : 0 < X) (hX' : X ≤ 1/16) {j ℓ : ℤ}
    (hj : j ≠ 0) (hℓ : ℓ ≠ 0)
    (hρ : sqrt ((j.natAbs:ℝ)*ℓ.natAbs)/(sqrt (u:ℝ)*(C*(s:ℝ)*X)) ∈ Ioo (1/4:ℝ) (5/2))
    (hScale : ∀ c ∈ twoCuspModuli u s K, gramScale (ℓ.natAbs:ℝ) (j.natAbs:ℝ) (twoCuspWidth c) ≤ 1) :
    fouvrySmallFactorPoissonRow (u := u) (s := s) K w C D j ℓ =
      (D*sqrt (u:ℝ)) • (fouvrySmallFactorProfileSum (u := u) (s := s) K j ℓ
        (fouvrySmallFactorAbelProfile w false C D X u s j ℓ) +
        fouvrySmallFactorProfileSum (u := u) (s := s) K j ℓ
          (fouvrySmallFactorAbelProfile w true C D X u s j ℓ)*Complex.I) := by
  let cset := twoCuspModuli u s K
  let a := D*sqrt (u:ℝ)
  let c₀ := C*(s:ℝ)
  let ρ := sqrt ((j.natAbs:ℝ)*ℓ.natAbs)/(sqrt (u:ℝ)*(c₀*X))
  let F := completedPoissonAbelSource w ρ ((D/c₀)*j)
  let G (c : TwoCuspModulus u s) := completeKloosterman c.val
    ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) ℓ
  let ell (c : TwoCuspModulus u s) := (twoCuspWidth c)⁻¹
  have hReindex := fouvrySmallFactor_completed_cusp_sum (K := K) hu hs D (fun r => w ((r:ℝ)/C)) j ℓ
  change fouvrySmallFactorPoissonRow (u := u) (s := s) K w C D j ℓ = _ at hReindex
  rw [hReindex]
  have hCell (c : TwoCuspModulus u s) (hc : c ∈ cset) :
      a • (ell c • (w (((c.val/s:ℕ):ℝ)/C) * (𝓕 dyadicCutoffSchwartz) ((D/(c.val:ℝ))*j)*G c)) =
        a • (ell c • (G c*completedAbelOrbital F X j ℓ (twoCuspWidth c))) := by
    have h := fouvrySmallFactor_completed_cusp_cell_eq_orbital (D := D) hu hs c hC hX hX' hw hws hj hℓ (hScale c hc) hρ
    have hc₀ : 0 < (c.val:ℝ) := Nat.cast_pos.mpr c.property.1
    have hu₀ : 0 < sqrt (u:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hu)
    have hScalar : a*ell c = D/(c.val:ℝ) := by
      dsimp only [a,ell,twoCuspWidth]
      field_simp
    calc
      _ = w (((c.val/s:ℕ):ℝ)/C)*bfiPoissonWeight D c.val j*G c := by
        rw [smul_smul,hScalar]
        simp only [bfiPoissonWeight,Complex.real_smul]
        ring
      _ = _ := h
  rw [smul_sum]
  simp only [fouvrySmallFactorProfileSum,fouvrySmallFactorAbelProfile,Finset.sum_mul,← sum_add_distrib,smul_sum]
  apply sum_congr rfl
  intro c hc
  rw [hCell c hc]
  have hRe (x y : ℝ) : completedPoissonSourcePart w false (x,y) =
      (fun p => (completedPoissonAbelSource w x y p).re) := rfl
  have hIm (x y : ℝ) : completedPoissonSourcePart w true (x,y) =
      (fun p => (completedPoissonAbelSource w x y p).im) := rfl
  simp only [completedAbelOrbital,hRe,hIm,a,ell,G,F,ρ,c₀,Complex.real_smul]
  ring
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorParameters -/
section
noncomputable section
open Real Set H1.ShortC2
namespace H1LowTail
theorem fouvrySmallFactor_completed_parameters
    {P F L S C D u s j n : ℝ} (hP : 0 < P) (hF : 0 < F) (hL : 0 < L) (hS : 0 < S)
    (hC : 0 < C) (hD : 0 ≤ D) (hu : 0 < u)
    (hs : s ∈ Icc S (2*S)) (hlevel : u*s ∈ Icc L (2*L))
    (hj : j ∈ Icc P (2*P)) (hn : n ∈ Icc F (2*F)) :
    let X := completedPoissonScale (C*sqrt S) P F L
    let ρ := sqrt (j*n)/(sqrt u*(C*s*X))
    ρ = sqrt ((j/P)*(n/F)/(((u*s)/L)*(s/S))) ∧
      ρ ∈ Icc (1/2:ℝ) 2 ∧ (D/(C*s))*j = (D*P/(C*S))*((j/P)/(s/S)) := by
  intro X ρ
  have hs₀ : 0 < s := hS.trans_le hs.1
  have hj₀ : 0 < j := hP.trans_le hj.1
  have hn₀ : 0 < n := hF.trans_le hn.1
  have hC' : 0 < C*sqrt S := mul_pos hC (sqrt_pos.mpr hS)
  have hX : 0 < X := completedPoissonScale_pos hC' hP hF hL
  have hXsq : X^2 = P*F/(C^2*S*L) := by
    rw [show X^2 = _ from completedPoissonScale_sq hC' hP hF hL,mul_pow,sq_sqrt hS.le]
  have hRSq : ρ^2 = (j/P)*(n/F)/(((u*s)/L)*(s/S)) := by
    dsimp only [ρ]
    rw [div_pow,mul_pow,sq_sqrt (mul_nonneg hj₀.le hn₀.le),sq_sqrt hu.le,mul_pow,mul_pow,hXsq]
    field_simp
  have hρ₀ : 0 ≤ ρ := div_nonneg (sqrt_nonneg _) (by positivity)
  refine ⟨(sqrt_sq hρ₀).symm.trans (congrArg sqrt hRSq),⟨?_,?_⟩,?_⟩
  · apply (sq_le_sq₀ (by norm_num) hρ₀).1
    rw [hRSq]
    have h₁ : 1 ≤ (j/P)*(n/F) :=
      one_le_mul_of_one_le_of_one_le ((one_le_div hP).2 hj.1) ((one_le_div hF).2 hn.1)
    have h₂ : (u*s/L)*(s/S) ≤ 4 :=
      (mul_le_mul ((div_le_iff₀ hL).2 hlevel.2) ((div_le_iff₀ hS).2 hs.2)
        (by positivity) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num)
    exact (le_div_iff₀ (by positivity)).2 (by nlinarith only [h₁,h₂])
  · apply (sq_le_sq₀ hρ₀ (by norm_num)).1
    rw [hRSq]
    have h₁ : (j/P)*(n/F) ≤ 4 :=
      (mul_le_mul ((div_le_iff₀ hP).2 hj.2) ((div_le_iff₀ hF).2 hn.2)
        (by positivity) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num)
    have h₂ : 1 ≤ (u*s/L)*(s/S) :=
      one_le_mul_of_one_le_of_one_le ((one_le_div hL).2 hlevel.1) ((one_le_div hS).2 hs.1)
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [h₁,h₂])
  · field_simp
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorCompact -/
section
noncomputable section
open Real Set H1.ShortC2
open scoped ContDiff
namespace H1LowTail
theorem fouvrySmallFactor_compactFamilyBox_subset (positive : Bool) :
    Set.Icc 1 4 ×ˢ (Set.Icc 0 1 ×ˢ (Set.Icc 1 2 ×ˢ Set.Icc 1 2)) ⊆ completedCompactFamilyDomain positive := by
  rintro ⟨r,a,x,y⟩ ⟨hr,ha,hx,hy⟩
  have hr₀ := zero_lt_one.trans_le hr.1
  have hx₀ := zero_lt_one.trans_le hx.1
  have hm : completedHeightMagnitude positive y ∈ Icc (1:ℝ) 2 := by
    cases positive
    · change 3-y ∈ Icc (1:ℝ) 2
      exact ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    · exact hy
  have hRatio₁ : (1/4:ℝ) ≤ x*completedHeightMagnitude positive y/r :=
    (le_div_iff₀ hr₀).2 (by nlinarith only [hr.2,one_le_mul_of_one_le_of_one_le hx.1 hm.1])
  have hRatio₂ : x*completedHeightMagnitude positive y/r ≤ 4 := by
    apply (div_le_iff₀ hr₀).2
    have h := mul_le_mul hx.2 hm.2 (zero_le_one.trans hm.1) (by norm_num : (0:ℝ) ≤ 2)
    nlinarith only [h,hr.1]
  have hLower : (1/4:ℝ) < sqrt (x*completedHeightMagnitude positive y/r) :=
    (by rw [show (1/4:ℝ) = (1/2:ℝ)^2 by norm_num, sqrt_sq (by norm_num)]; norm_num :
      (1/4:ℝ) < sqrt (1/4)).trans_le (sqrt_le_sqrt hRatio₁)
  have hUpper : sqrt (x*completedHeightMagnitude positive y/r) < 5/2 :=
    (sqrt_le_sqrt hRatio₂).trans_lt (by norm_num)
  exact ⟨⟨hr₀,hx₀,zero_lt_one.trans_le hm.1⟩,⟨⟨⟨hLower,hUpper⟩,mem_univ _⟩,hx₀⟩⟩
theorem fouvrySmallFactor_compactAbelPart_eq {w : ℝ → ℂ} (k : ℕ) (im : Bool)
    {ρ b x : ℝ} (hρ : 0 < ρ) (hb : 0 ≤ b) (hx : 0 < x) :
    completedCompactAbelPart w k im (ρ,1/(1+b),x) =
      fun p => (1+b^2)^k * completedPoissonSourcePart w im (ρ,b*x) p := by
  funext p
  have he := completedCompactAbelSource_eq (w := w) (p := p) k hρ hb hx
  cases im
  · change (completedCompactAbelSource w k ρ (1/(1+b)) x p).re = _
    rw [he,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  · change (completedCompactAbelSource w k ρ (1/(1+b)) x p).im = _
    rw [he,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rfl
theorem fouvrySmallFactor_compactProfile_eq {w : ℝ → ℂ} (k : ℕ) (im positive : Bool)
    {r b x y X e₂ : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (hx : 0 < x)
    (hy : 0 < completedHeightMagnitude positive y) :
    let ρ := sqrt (x*completedHeightMagnitude positive y/r)
    switchedInverseWeight (deriv (completedCompactFamilyPart w k im positive (r,1/(1+b),x,y)))
      swapAbelRatio swapAbelProductCutoff (if positive then -1 else 1) e₂ X =
      fun u v => (1+b^2)^k * switchedInverseWeight
        (deriv (completedPoissonSourcePart w im (ρ,b*x)))
        swapAbelRatio swapAbelProductCutoff (if positive then -1 else 1) e₂ X u v := by
  intro ρ
  have hρ : 0 < ρ := sqrt_pos.2 (div_pos (mul_pos hx hy) hr)
  funext u v
  change switchedInverseWeight (deriv (completedCompactAbelPart w k im (ρ,1/(1+b),x)))
    swapAbelRatio swapAbelProductCutoff (if positive then -1 else 1) e₂ X u v = _
  rw [fouvrySmallFactor_compactAbelPart_eq k im hρ hb hx,deriv_const_mul_field',switchedInverseWeight_const_mul]
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorWeightedBox -/
section
section
open Finset Function Real Set H1.ShortC2
open scoped ContDiff
namespace H1LowTail
noncomputable section
def fouvrySmallFactorHeightParameterBox (B : ℝ) : Set CompletedHeightParameters :=
  Set.Icc 1 4 ×ˢ (Set.Icc 0 B ×ˢ (Set.Icc 0 (1/2) ×ˢ Set.Icc 0 (1/64)))
end
end H1LowTail
end
section
noncomputable section
open Finset Function Real Set H1.ShortC2 H1Spectrum H1Head.BFI
open scoped ContDiff
namespace H1LowTail
def fouvrySmallFactorCompletedRect (Q : Finset (ℕ × ℕ)) (K : ℕ)
    (w : ℝ → ℂ) (C D : ℝ) (A B : ℤ) (I J : ℕ) (d : Q → ℕ → ℂ) : ℂ :=
  ∑ q ∈ Q.attach,∑ i ∈ range I,∑ j ∈ range J,d q j*
    fouvrySmallFactorPoissonRow (u := q.val.1) (s := q.val.2) K w C D (A+i) (B+j)
end H1LowTail
end
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSmoothing -/
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff FourierTransform
namespace H1LowTail
def fouvrySmallFactorLeft (C : ℝ) := ⌈C/2⌉₊
def fouvrySmallFactorRight (C : ℝ) := ⌊3*C⌋₊
theorem fouvrySmallFactor_dyadic_support (u : ℝ) (hu : u ∉ Set.Icc (1/2:ℝ) 3) :
    dyadicCutoff u = 0 := by
  by_contra h
  exact hu (dyadicCutoff_tsupport_subset (subset_closure
    (show u ∈ Function.support dyadicCutoff from h)))
theorem fouvrySmallFactor_endpoints {C : ℝ} (hC : 1 ≤ C) :
    let l := fouvrySmallFactorLeft C
    let b := fouvrySmallFactorRight C
    0 < l ∧ l ≤ b ∧ C/2 ≤ (l:ℝ) ∧ (b:ℝ) ≤ 3*C ∧ (b:ℝ)/l ≤ 6 := by
  intro l b
  have hC₀ := zero_lt_one.trans_le hC
  have hleft : C/2 ≤ (l:ℝ) := Nat.le_ceil _
  have hright : (b:ℝ) ≤ 3*C := Nat.floor_le (by positivity)
  have hl₀ : 0 < (l:ℝ) := lt_of_lt_of_le (by positivity) hleft
  refine ⟨Nat.cast_pos.mp hl₀,Nat.le_floor ?_,hleft,hright,(div_le_iff₀ hl₀).mpr ?_⟩
  · have hlt : (l:ℝ) < C/2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hlt,hC]
  · linarith only [hleft,hright]
end H1LowTail
end
end
/- H1DoubleSpectrum -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
open scoped ContDiff
variable {P F L C S m n : ℝ} {u s : ℕ}
theorem gram_ok (_hP : 0 < P) (hF : 0 < F) (_hS : 0 < S) (hL : 0 < L)
    (hProd : 4*P*F ≤ S*L) (hm : 0 ≤ m) (_hn : 0 ≤ n) (hm' : m ≤ 2*P) (hn' : n ≤ 2*F)
    (hu : 0 < u) (hs : S ≤ s) (hl : L ≤ ((u*s:ℕ):ℝ)) (c : TwoCuspModulus u s) :
    gramScale n m (twoCuspWidth c) ≤ 1 := by
  have hc₀ : (0:ℝ) < c.val := Nat.cast_pos.mpr c.property.1
  have hsc : (s:ℝ) ≤ c.val := Nat.cast_le.mpr (Nat.le_of_dvd c.property.1 c.property.2.1)
  have hu' : (0:ℝ) < u := by positivity
  have hscale : n*m ≤ ((c.val:ℝ)*sqrt u)^2 := by
    rw [mul_pow,sq_sqrt hu'.le]
    rw [Nat.cast_mul] at hl
    calc
      _ ≤ 2*F*(2*P) := mul_le_mul hn' hm' hm (by positivity)
      _ = 4*P*F := by ring
      _ ≤ S*L := hProd
      _ ≤ (s:ℝ)*((u:ℝ)*s) := mul_le_mul hs hl hL.le (Nat.cast_nonneg _)
      _ = (s:ℝ)^2*u := by ring
      _ ≤ _ := by gcongr
  rw [gramScale,twoCuspWidth,div_le_one (by positivity)]
  exact (sqrt_le_sqrt hscale).trans_eq (sqrt_sq (by positivity))
theorem scale_ok (hP : 0 < P) (hF : 0 < F) (hS : 0 < S) (hL : 0 < L)
    (hProd : 4*P*F ≤ S*L) (hC : 16 ≤ C) :
    completedPoissonScale (C*sqrt S) P F L ≤ 1/16 := by
  have hC' : 0 < C := by linarith only [hC]
  unfold completedPoissonScale
  rw [div_le_iff₀ (by positivity)]
  have hpf : P*F/L ≤ S := (div_le_iff₀ hL).mpr (by nlinarith only [hProd,mul_pos hP hF])
  exact (sqrt_le_sqrt hpf).trans (by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sqrt_nonneg _) (by linarith only [hC]))
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1DoubleSigns -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {Q : Finset Pair} {C D α P F : ℝ} {M J K n j : ℕ}
def weight (t : ℝ) := (dyadicCutoff t:ℂ)
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
end
open Filter Finset Real MeasureTheory H1LowTail H1Head.BFI H1.ShortC2
open H1Tail.Flow.PrimeBox.Two.Double H1Tail.Flow.PrimeBox.Two.Double.Translate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators FourierTransform ContDiff SchwartzMap Interval

private theorem inverse_from_bezout {u c : ℕ} [NeZero c] (h : u.Coprime c) :
    (↑(ZMod.unitOfCoprime u h)⁻¹ : ZMod c) = (u.gcdA c:ZMod c) := by
  rw [← ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime]
  apply ZMod.inv_eq_of_mul_eq_one
  have he := (ZMod.intCast_eq_intCast_iff ((u : ℤ)*wPhaseInverse u c) 1 c).mpr
    (wPhaseInverse_spec h)
  simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_one,wPhaseInverse] using he

private theorem orbital_formula (u s K : ℕ) (j n : ℤ) (F : ℝ → ℝ → ℝ) :
    let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
      ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
       (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
    let g(u s K:ℕ)(j n:ℤ)(F:ℝ→ℝ→ℝ):=
     ∑ c∈(Icc 1 K).filter (fun c=>s∣c∧u.Coprime c),
      let w:ℝ:=c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
      w⁻¹ • (k c (j*u.gcdA c) n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
       let r:=z^2+(w*x/N)^2
       (N/(x^2*sqrt (N*M))) • ((F x (M*x/N/r):ℂ)*
        Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
    g u s K j n F = fouvrySmallFactorProfileSum (u := u) (s := s) K j n F := by
  intro k g
  classical
  unfold fouvrySmallFactorProfileSum twoCuspModuli
  rw [sum_map]
  simp only [g, ← sum_attach ((Icc 1 K).filter (fun c : ℕ => s ∣ c ∧ u.Coprime c))]
  apply sum_congr rfl
  intro c _
  have hc : 0 < c.val := (mem_Icc.mp (mem_filter.mp c.property).1).1
  letI : NeZero c.val := ⟨hc.ne'⟩
  simp only [k,dif_pos hc,twoCuspLevelUnit,inverse_from_bezout,Int.cast_mul]
  rfl

private theorem scale_weight {P L Y : ℝ} (hP : 0 < P) (hL : 0 < L) :
    Y*Y/(P*(L/P)^(2:ℝ)) = Y^2*P/L^2 := by
  rw [rpow_two]
  field_simp <;> ring

private theorem scale_min {P L Y : ℝ} (hP : 0 < P) (hL : 0 < L) :
    Y*Y ≤ P*(L/P)^(2:ℝ)*max 1 (Y^2*P/L^2) := by
  let d := P*(L/P)^(2:ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  rw [← scale_weight hP hL]
  calc
    _ ≤ max 1 (Y*Y/d)*d := (div_le_iff₀ hd).mp (le_max_right _ _)
    _ = _ := mul_comm _ _

private theorem same_sign_interval {B : ℤ} {J : ℕ}
    (hn : ∀ j ∈ range J, B+(j:ℤ) ≠ 0) :
    ∀ j ∈ range J, if 0 < B then 0 < B+(j:ℤ) else B+(j:ℤ) < 0 := by
  intro j hj
  split_ifs with hB
  · omega
  induction j with
  | zero => have := hn 0 hj; omega
  | succ j ih =>
    have hh := hn (j+1) hj
    have hl := mem_range.mp hj
    have hg := ih (mem_range.mpr (by omega))
    omega

private theorem signed_interval_length {B : ℤ} {J : ℕ} {N : ℝ} (hN : 1 ≤ N)
    (hJ : ∀ j ∈ range J, ((B+(j:ℤ)).natAbs:ℝ) ∈ Set.Icc N (2*N)) : (J:ℝ) ≤ 2*N := by
  rcases Nat.eq_zero_or_pos J with h | h
  · subst J
    simpa using (show 0 ≤ 2*N by positivity)
  have hn (j : ℕ) (hj : j ∈ range J) : B+(j:ℤ) ≠ 0 := by
    intro hz
    have hbad := (hJ j hj).1
    simp only [hz,Int.natAbs_zero,Nat.cast_zero] at hbad
    linarith only [hN,hbad]
  let j := J-1
  have hj : j ∈ range J := mem_range.mpr (by omega)
  have hcast : (j:ℝ)+1 = J := by
    exact_mod_cast (show j+1 = J by unfold j; omega)
  have hb : ((B.natAbs:ℕ):ℝ) ∈ Set.Icc N (2*N) := by
    simpa only [Nat.cast_zero,add_zero] using hJ 0 (mem_range.mpr h)
  have hc := hJ j hj
  have hp := same_sign_interval hn j hj
  by_cases hs : 0 < B
  · rw [if_pos hs] at hp
    have hbEq := congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg hs.le)
    have hcEq := congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg hp.le)
    simp only [Int.cast_natCast,Int.cast_add] at hbEq hcEq
    rw [hbEq] at hb
    rw [hcEq] at hc
    linarith only [hN,hcast,hb.1,hc.2]
  · rw [if_neg hs] at hp
    have hb' : B ≤ 0 := le_of_not_gt hs
    have hbEq := congrArg (fun z : ℤ => (z:ℝ)) (Int.ofNat_natAbs_of_nonpos hb')
    have hcEq := congrArg (fun z : ℤ => (z:ℝ)) (Int.ofNat_natAbs_of_nonpos hp.le)
    simp only [Int.cast_natCast,Int.cast_neg,Int.cast_add] at hbEq hcEq
    rw [hbEq] at hb
    rw [hcEq] at hc
    linarith only [hN,hcast,hb.2,hc.1]
/- H1ChenEndpoint -/
section
section
open Finset Real Set H1Spectrum H1.ShortC2
namespace H1LowTail
noncomputable section
section
variable {ε : ℝ}
theorem norm_fouvrySmallFactorTaylorPrefix_le_endpoint (hEst : TranslatedTaylor ε)  (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ {P R N Y Z : ℝ} (hP : 1 ≤ P) (hPR : P ≤ R) (hN : 1 ≤ N) (hNR : N ≤ R)
      (hY : 1 ≤ Y) (hZ : 1 ≤ Z) (hScale : Y*Y ≤ (P*(R/P)^(2:ℝ))*Z)
      (Q : Finset (ℕ × ℕ)) (hQ : ∀ q : Q, 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
        ((q.val.1*q.val.2:ℕ):ℝ) ∈ Icc R (2*R))
      {μ : ℝ} (hμ : 0 ≤ μ) (hDiv : ∀ q : Q, ((q.val.1*q.val.2).divisors.card:ℝ) ≤ μ)
      (A B : ℤ) (I J : ℕ) (hA : P ≤ (A:ℝ)) (hI : (I:ℝ) ≤ 2*P)
      (hAu : ∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P)
      (hJ : ∀ j ∈ range J, ((B+(j:ℤ)).natAbs:ℝ) ∈ Icc N (2*N))
      (d : Q → ℕ → ℂ) {K : ℕ} (hK : completedGramModulusLimit P N Y ≤ K)
      (i : ℕ) (_ : i ∈ range I) (j : ℕ) (_ : j ∈ range J)
      (t : ℝ) (_ : t ∈ Icc (0:ℝ) 64) (s : ℝ) (_ : s ∈ Icc (0:ℝ) 64),
      let χ := swappedSliceCutoff
      let coeffMass := ∑ q ∈ Q.attach,∑ l ∈ range J,‖d q l‖^2
      (∑ q ∈ Q.attach,‖∑ k ∈ range (i+1),∑ l ∈ range (j+1),d q l*
        fouvrySmallFactorProfileSum (u := q.val.1) (s := q.val.2) K (A+k) (B+l) (fun u v =>
          (χ (Y*u)/sqrt Y)*(χ (Y*v)/sqrt Y)*
            (truncatedTaylorKernel 5 (Y*u) t*truncatedTaylorKernel 5 (Y*v) s))‖) ≤
        C*(1+log Y)^2*(sqrt ((Q.card:ℝ)*P)+
          sqrt (μ*(R*P)*(R*P)^ε*(1+sqrt (N*Z/R))*(1+sqrt (N/R))))*sqrt coeffMass :=
  by
    obtain ⟨V,hV,h⟩ := hEst.bound
    refine ⟨V,hV,?_⟩
    intro P L N Y Z hP hPL hN hNL hY hZ hScale Q hQ μ hμ hDiv A B I J hA hI hAu hJ
      d K hK i hi j hj t ht s hs
    have hi' : i+1 ≤ I := mem_range.mp hi
    have hj' : j+1 ≤ J := mem_range.mp hj
    have hP₀ := zero_lt_one.trans_le hP
    have hL₀ := hP₀.trans_le hPL
    have hz : max 1 (Y^2*P/L^2) ≤ Z := by
      rw [← scale_weight hP₀ hL₀]
      refine max_le hZ ((div_le_iff₀ (show 0 < P*(L/P)^(2:ℝ) by positivity)).mpr ?_)
      rwa [mul_comm Z]
    have hh := h P N L μ Y Q A B (i+1) (j+1)
      ⟨hP,hPL,hN,hNL,hA,(Nat.cast_le.mpr hi').trans hI,
        (fun k hk => by simpa only [Int.cast_add,Int.cast_natCast] using hAu k (range_mono hi' hk)),
        (fun k hk => hJ k (range_mono hj' hk)),
        (fun q => ⟨(hQ q).1,(hQ q).2.2.1,(hQ q).2.2.2,hDiv q⟩)⟩ hY K hK d t s ht hs
    have he (q : Q) (r l : ℕ) := orbital_formula q.val.1 q.val.2 K (A+r) (B+l)
      (fun x y =>
        let h (x t : ℝ) := smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
        h (Y*x) t * h (Y*y) s / Y)
    dsimp only at he
    simp_rw [he] at hh
    have hf (x y : ℝ) :
        ((swappedSliceCutoff (Y*x)/sqrt Y)*(swappedSliceCutoff (Y*y)/sqrt Y)*
          (truncatedTaylorKernel 5 (Y*x) t*truncatedTaylorKernel 5 (Y*y) s)) =
        let h (x t : ℝ) := smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
        h (Y*x) t*h (Y*y) s/Y := by
      rw [div_mul_div_comm,mul_self_sqrt (zero_le_one.trans hY)]
      dsimp only [swappedSliceCutoff,truncatedTaylorKernel]
      norm_num [Nat.factorial]
      ring
    dsimp only at hf ⊢
    simp_rw [hf]
    have hMass : (∑ q ∈ Q.attach,∑ l ∈ range (j+1),‖d q l‖^2) ≤
        ∑ q ∈ Q.attach,∑ l ∈ range J,‖d q l‖^2 :=
      sum_le_sum (fun q _ => sum_le_sum_of_subset_of_nonneg (range_mono hj') (fun _ _ _ => sq_nonneg _))
    simp only [mul_assoc] at hh ⊢
    refine hh.trans ?_
    gcongr <;> first | exact hz | exact hMass | positivity
end
end
end H1LowTail
end
section
open Finset Function Real Set H1.ShortC2
open scoped ContDiff
namespace H1LowTail
noncomputable section
section
variable {ε : ℝ}
theorem norm_fouvrySmallFactorSmoothSlice_le_endpoint (hEst : TranslatedTaylor ε) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H]
    {D : Set H} (hD : IsCompact D) {U : Set (H × ℝ × ℝ)} (hU : IsOpen U)
    (hDU : D ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (1:ℝ) 2) ⊆ U)
    (f : H × ℝ × ℝ → ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ (14:ℕ) (fun p : (H × ℝ × ℝ) × ℝ × ℝ => f p.1 p.2.1 p.2.2) (U ×ˢ Set.univ))
     (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ {P R N Y Z : ℝ} (hP : 1 ≤ P) (hPR : P ≤ R) (hN : 1 ≤ N) (hNR : N ≤ R)
      (hY : 1 ≤ Y) (hZ : 1 ≤ Z) (hScale : Y*Y ≤ (P*(R/P)^(2:ℝ))*Z)
      (Q : Finset (ℕ × ℕ)) (hQ : ∀ q : Q, 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
        ((q.val.1*q.val.2:ℕ):ℝ) ∈ Icc R (2*R))
      {μ : ℝ} (hμ : 0 ≤ μ) (hDiv : ∀ q : Q, ((q.val.1*q.val.2).divisors.card:ℝ) ≤ μ)
      (A B : ℤ) (I J : ℕ) (hA : P ≤ (A:ℝ)) (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*N)
      (hAu : ∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P)
      (hBu : ∀ j ∈ range J, ((B+(j:ℤ)).natAbs:ℝ) ∈ Icc N (2*N))
      (b : ℝ) (hB : ∀ j ∈ range J, (b+(j:ℝ))/N ∈ Icc (1:ℝ) 2)
      (d : Q → ℕ → ℂ) {K : ℕ} (hK : completedGramModulusLimit P N Y ≤ K)
      (z : Q → H) (hz : ∀ q, z q ∈ D)
      (hSupp : ∀ (q : Q), ∀ i ∈ range I, ∀ j ∈ range J, ∀ u v,
        f (z q,((A:ℝ)+i)/P,(b+j)/N) u v ≠ 0 →
          u ∈ Icc (1/1024:ℝ) 24 ∧ v ∈ Icc (1/1024:ℝ) 24),
      let coeffMass := ∑ q ∈ Q.attach,∑ j ∈ range J,‖d q j‖^2
      ‖∑ q ∈ Q.attach,∑ i ∈ range I,∑ j ∈ range J,d q j*
        fouvrySmallFactorProfileSum (u := q.val.1) (s := q.val.2) K (A+i) (B+j)
          (fun u v => (1/Y)*f (z q,((A:ℝ)+i)/P,(b+j)/N) (Y*u) (Y*v))‖ ≤
      C*(1+log Y)^2*(sqrt ((Q.card:ℝ)*P)+
          sqrt (μ*(R*P)*(R*P)^ε*(1+sqrt (N*Z/R))*(1+sqrt (N/R))))*sqrt coeffMass := by
  let χ := swappedSliceCutoff
  let g (p : H × ℝ × ℝ) (u v : ℝ) := χ u*χ v*f p u v
  let G (p : (H × ℝ × ℝ) × ℝ × ℝ) := g p.1 p.2.1 p.2.2
  have hχ : ContDiff ℝ (14:ℕ) χ := swappedSliceCutoff_smooth.of_le (WithTop.coe_le_coe.2 le_top)
  have hg : ContDiffOn ℝ (14:ℕ) G (U ×ˢ Set.univ) :=
    ((hχ.comp (contDiff_fst.comp contDiff_snd)).mul (hχ.comp (contDiff_snd.comp contDiff_snd))).contDiffOn.mul hf
  have hg₆ : ContDiffOn ℝ (6:ℕ) G (U ×ˢ Set.univ) := hg.of_le (by norm_num)
  let Δ (p : (H × ℝ × ℝ) × ℝ × ℝ) := tensorTaylorMixedDerivative 5 5 (g p.1) p.2.1 p.2.2
  have hΔ : ContDiffOn ℝ (2:ℕ) Δ (U ×ˢ Set.univ) := contDiffOn_tensorTaylorMixedDerivative_family hU 5 5 2 hg
  let reorder (p : (H × ℝ × ℝ) × ℝ × ℝ) : (H × ℝ × ℝ) × ℝ × ℝ := ((p.1.1,p.2.1,p.2.2),p.1.2.1,p.1.2.2)
  let U' := reorder ⁻¹' (U ×ˢ (univ : Set (ℝ × ℝ)))
  have hReorder : ContDiff ℝ (2:ℕ) reorder := by dsimp only [reorder]; fun_prop
  have hU' : IsOpen U' := (hU.prod isOpen_univ).preimage hReorder.continuous
  let D' := D ×ˢ (Icc (0:ℝ) 64 ×ˢ Icc (0:ℝ) 64)
  have hD' : IsCompact D' := hD.prod (isCompact_Icc.prod isCompact_Icc)
  let k (p : H × ℝ × ℝ) (x y : ℝ) : ℝ := Δ ((p.1,x,y),p.2.1,p.2.2)
  have hk : ContDiffOn ℝ (2:ℕ) (fun p : (H × ℝ × ℝ) × ℝ × ℝ => k p.1 p.2.1 p.2.2) U' :=
    hΔ.comp hReorder.contDiffOn (fun _ hp => hp)
  have hDU' : D' ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (1:ℝ) 2) ⊆ U' :=
    fun p hp => ⟨hDU ⟨hp.1.1,hp.2.1,hp.2.2⟩,mem_univ _⟩
  obtain ⟨M,hM,k₁,k₂,k₁₂,hkData⟩ := exists_frequency_derivative_bounds hU' hD' hDU' k hk
  let dg (p : (H × ℝ × ℝ) × ℝ × ℝ) := iteratedDeriv 6 (fun u => g p.1 u p.2.2) p.2.1
  have hDer : ContDiffOn ℝ (6:ℕ) dg (U ×ˢ Set.univ) :=
    contDiffOn_first_height_derivatives hU 6 6 (hg.of_le (by norm_num))
  have hSec {n : ℕ} {G : (H × ℝ × ℝ) × ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ (n:ℕ) G (U ×ˢ Set.univ))
      {p : H × ℝ × ℝ} (hp : p ∈ U) {V : ℝ → ℝ × ℝ} (hV : ContDiff ℝ (n:ℕ) V) :
      ContDiff ℝ (n:ℕ) (fun t => G (p,V t)) := by
    apply contDiffOn_univ.1
    exact hG.comp ((contDiff_const.prodMk hV).contDiffOn (s := Set.univ)) (fun _ _ => ⟨hp,mem_univ _⟩)
  have hCont {G : (H × ℝ × ℝ) × ℝ × ℝ → ℝ} (hG : ContinuousOn G (U ×ˢ Set.univ))
      {p : H × ℝ × ℝ} (hp : p ∈ U) : Continuous (fun uv : ℝ × ℝ => G (p,uv)) := by
    apply continuousOn_univ.1
    exact hG.comp ((continuous_const.prodMk continuous_id).continuousOn (s := Set.univ)) (fun _ _ => ⟨hp,mem_univ _⟩)
  obtain ⟨L,hL,hPrefix⟩ := (norm_fouvrySmallFactorTaylorPrefix_le_endpoint (hEst := hEst)) hε
  refine ⟨64^2*(9*M)*L,by positivity,?_⟩
  intro P R N Y Z hP hPR hN hNR hY hZ hScale Q hQ μ hμ hDiv A B I J hA hI hJ hAu hBu b hB d K hK z hz hSupp
  dsimp only
  have hP₀ := zero_lt_one.trans_le hP
  have hN₀ := zero_lt_one.trans_le hN
  have hY₀ := zero_lt_one.trans_le hY
  let x (i : ℕ) := ((A:ℝ)+i)/P
  let y (j : ℕ) := (b+j)/N
  have hX (i : ℕ) (hi : i ∈ range I) : x i ∈ Icc (1:ℝ) 2 := by
    constructor
    · exact (one_le_div hP₀).2 (hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    · exact (div_le_iff₀ hP₀).2 (by simpa only [Int.cast_add,Int.cast_natCast] using hAu i hi)
  have hAn (i : ℕ) (hi : i ∈ range I) : A+(i:ℤ) ≠ 0 := by
    have h : 0 < (A:ℝ)+(i:ℝ) := hP₀.trans_le (hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    exact (show 0 < A+(i:ℤ) by exact_mod_cast h).ne'
  have hBn (j : ℕ) (hj : j ∈ range J) : B+(j:ℤ) ≠ 0 := by
    intro he
    have h := hN₀.trans_le (hBu j hj).1
    simp only [he,Int.natAbs_zero,Nat.cast_zero,lt_irrefl] at h
  let F (q : Q) (i j : ℕ) : ℝ → ℝ → ℝ := if i < I ∧ j < J then g (z q,x i,y j) else 0
  have hMemb (q : Q) (i j : ℕ) (h : i < I ∧ j < J) : (z q,x i,y j) ∈ U :=
    hDU ⟨hz q,hX i (mem_range.2 h.1),hB j (mem_range.2 h.2)⟩
  have hF (q : Q) (i j : ℕ) : Continuous (uncurry (F q i j)) := by
    by_cases h : i < I ∧ j < J
    · rw [show F q i j = g (z q,x i,y j) from if_pos h]
      exact hCont (G := G) hg.continuousOn (hMemb q i j h)
    · rw [show F q i j = 0 from if_neg h]
      exact continuous_const
  have h₁ (q : Q) (i j : ℕ) (v : ℝ) : ContDiff ℝ (6:ℕ) (fun u => F q i j u v) := by
    by_cases h : i < I ∧ j < J
    · rw [show F q i j = g (z q,x i,y j) from if_pos h]
      exact hSec (G := G) hg₆ (hMemb q i j h) (V := fun u => (u,v)) (contDiff_id.prodMk contDiff_const)
    · simp only [F,h,if_false,Pi.zero_apply]
      exact contDiff_const
  have h₂ (q : Q) (i j : ℕ) (t : ℝ) : ContDiff ℝ (6:ℕ) (fun v => iteratedDeriv 6 (fun u => F q i j u v) t) := by
    by_cases h : i < I ∧ j < J
    · rw [show F q i j = g (z q,x i,y j) from if_pos h]
      change ContDiff ℝ (6:ℕ) (fun v : ℝ => dg ((z q,x i,y j),t,v))
      exact hSec (G := dg) hDer (hMemb q i j h) (V := fun v => (t,v)) (contDiff_const.prodMk contDiff_id)
    · simp only [F,h,if_false,Pi.zero_apply,iteratedDeriv_const,ite_self]
      exact contDiff_const
  have hΔ₀ (t s : ℝ) : tensorTaylorMixedDerivative 5 5 0 t s = 0 := by
    simp only [tensorTaylorMixedDerivative,Pi.zero_apply,iteratedDeriv_const,ite_self]
  have hΔc (q : Q) (i j : ℕ) : Continuous (uncurry (tensorTaylorMixedDerivative 5 5 (F q i j))) := by
    by_cases h : i < I ∧ j < J
    · rw [show F q i j = g (z q,x i,y j) from if_pos h]
      exact hCont (G := Δ) hΔ.continuousOn (hMemb q i j h)
    · rw [show F q i j = 0 from if_neg h]
      change Continuous (fun p : ℝ × ℝ => tensorTaylorMixedDerivative 5 5 0 p.1 p.2)
      simp only [hΔ₀]
      exact continuous_const
  let a : ℝ := 1/4096
  have hχsmall (u : ℝ) (hu : u < a) : χ u = 0 :=
    swappedSliceCutoff_zero (fun h => hu.not_ge ((by norm_num [a] : a ≤ 1/2048).trans h.1))
  have hLeft (q : Q) (i j : ℕ) (v u : ℝ) (hu : u < a) : F q i j u v = 0 := by
    by_cases h : i < I ∧ j < J
    · rw [show F q i j = g (z q,x i,y j) from if_pos h]
      simp only [g,hχsmall u hu,zero_mul]
    · exact congrFun (congrFun (show F q i j = 0 from if_neg h) u) v
  have hBot (q : Q) (i j : ℕ) (u v : ℝ) (hv : v < a) : F q i j u v = 0 := by
    by_cases h : i < I ∧ j < J
    · rw [show F q i j = g (z q,x i,y j) from if_pos h]
      simp only [g,hχsmall v hv,mul_zero,zero_mul]
    · exact congrFun (congrFun (show F q i j = 0 from if_neg h) u) v
  let w (i j : ℕ) := M*frequencyPrefixWeight P I i*frequencyPrefixWeight N J j
  have hw (i : ℕ) (_ : i ∈ range I) (j : ℕ) (_ : j ∈ range J) : 0 ≤ w i j :=
    mul_nonneg (mul_nonneg hM (frequencyPrefixWeight_nonneg hP₀ _ _)) (frequencyPrefixWeight_nonneg hN₀ _ _)
  have hDiff (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 64)
      (s : ℝ) (hs : s ∈ Icc (0:ℝ) 64) :
      |rectangleMixedDifference (fun i j => tensorTaylorMixedDerivative 5 5 (F q i j) t s) i j| ≤ w i j := by
    let p : H × ℝ × ℝ := (z q,t,s)
    obtain ⟨h₁,h₂,h₁₂,hc₁,hc₁₂,hv⟩ := hkData p ⟨hz q,ht,hs⟩
    have hRep (r l : ℕ) : tensorTaylorMixedDerivative 5 5 (F q r l) t s = completedFrequencyRectangle P N A b I J (k p) r l := by
      by_cases h : r < I ∧ l < J
      · rw [show F q r l = g (z q,x r,y l) from if_pos h]
        exact (show completedFrequencyRectangle P N A b I J (k p) r l = _ from if_pos h).symm
      · rw [show F q r l = 0 from if_neg h,hΔ₀]
        exact (show completedFrequencyRectangle P N A b I J (k p) r l = 0 from if_neg h).symm
    simp_rw [hRep]
    exact completed_frequency_mixedDifference_le hP₀ hN₀ hM A b I J hX hB (k p) (k₁ p) (k₂ p) (k₁₂ p)
      h₁ h₂ h₁₂ hc₁ hc₁₂ hv i hi j hj
  let D₂ := ∑ q ∈ Q.attach,∑ j ∈ range J,‖d q j‖^2
  let T := L*(1+log Y)^2*(sqrt ((Q.card:ℝ)*P)+sqrt (μ*(R*P)*(R*P)^ε*(1+sqrt (N*Z/R))*(1+sqrt (N/R))))*sqrt D₂
  have hχs (u : ℝ) (hu : u ∉ Icc a 64) : χ u = 0 :=
    swappedSliceCutoff_zero (fun h => hu ⟨(by norm_num [a] : a ≤ 1/2048).trans h.1,h.2.trans (by norm_num)⟩)
  have hh := norm_fouvrySmallFactorProfileBox_le_of_prefix Q (fun q => zero_lt_one.trans (hQ q).1) K I J A B hAn hBn (a := a) (b := 64)
    (A₀ := 0) (B₀ := 64) (A₁ := a) (B₁ := a) (C₀ := T) (by norm_num [a]) (by norm_num [a]) hY₀
    (by norm_num [a]) le_rfl (by norm_num [a]) (by norm_num [a]) χ χ hχ.continuous hχ.continuous hχs hχs
    d F hF h₁ hLeft h₂ hBot hΔc (fun _ _ => if_neg (fun h => (lt_irrefl I) h.1))
    (fun _ _ => if_neg (fun h => (lt_irrefl J) h.2)) w hw hDiff
    (hPrefix hP hPR hN hNR hY hZ hScale Q hQ hμ hDiv A B I J hA hI hAu hBu d hK)
  have hEq (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) (u v : ℝ) :
      (χ (Y*u)/sqrt Y)*(χ (Y*v)/sqrt Y)*F q i j (Y*u) (Y*v) = (1/Y)*f (z q,x i,y j) (Y*u) (Y*v) := by
    rw [show F q i j = g (z q,x i,y j) from if_pos ⟨mem_range.1 hi,mem_range.1 hj⟩]
    by_cases h : f (z q,x i,y j) (Y*u) (Y*v) = 0
    · simp only [g,h,mul_zero]
    · obtain ⟨hu,hv⟩ := hSupp q i hi j hj _ _ h
      simp only [g,show χ (Y*u) = 1 from swappedSliceCutoff_one hu,
        show χ (Y*v) = 1 from swappedSliceCutoff_one hv,one_mul]
      rw [← pow_two (1/sqrt Y),div_pow,one_pow,sq_sqrt hY₀.le]
  have he (q : Q) :
      (∑ i ∈ range I,∑ j ∈ range J,d q j*fouvrySmallFactorProfileSum (u := q.val.1) (s := q.val.2) K (A+i) (B+j)
        (fun u v => (χ (Y*u)/sqrt Y)*(χ (Y*v)/sqrt Y)*F q i j (Y*u) (Y*v))) =
      ∑ i ∈ range I,∑ j ∈ range J,d q j*fouvrySmallFactorProfileSum (u := q.val.1) (s := q.val.2) K (A+i) (B+j)
        (fun u v => (1/Y)*f (z q,x i,y j) (Y*u) (Y*v)) :=
    sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => by
      rw [show (fun u v => (χ (Y*u)/sqrt Y)*(χ (Y*v)/sqrt Y)*F q i j (Y*u) (Y*v)) = _ from
        funext (fun u => funext (hEq q i hi j hj u))]))
  simp_rw [he] at hh
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  refine hh.trans ?_
  have hW := sum_completed_frequencyPrefixWeight_le hP₀ hN₀ hM hI hJ
  rw [sub_zero]
  calc
    _ ≤ (64:ℝ)^2*((9*M)*T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW hT) (sq_nonneg (64:ℝ))
    _ = _ := by dsimp only [T,D₂]; ring
end
end
end H1LowTail
end
section
open Finset Function Real Set H1.ShortC2
open scoped ContDiff
namespace H1LowTail
noncomputable section
section
variable {ε : ℝ}
theorem norm_fouvrySmallFactorAbelFamilyBox_le_endpoint (hEst : TranslatedTaylor ε) {U : Set AbelFamilyParameters} (hU : IsOpen U)
    (F : AbelFamilyParameters → ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (U ×ˢ univ))
    (hFlat : ∀ a ∈ U, ∀ p, p ≤ 1/512 ∨ 32 ≤ p → F a p = 0 ∧ deriv (F a) p = 0)
    (positive : Bool) (Bmax : ℝ)
    (hBoxU : Set.Icc 1 4 ×ˢ (Set.Icc 0 Bmax ×ˢ (Set.Icc 1 2 ×ˢ Set.Icc 1 2)) ⊆ U)
     (hε : 0 < ε) :
    ∃ L ≥ 0, ∀ {P R N X Z : ℝ} (hP : 1 ≤ P) (hPR : P ≤ R) (hN : 1 ≤ N) (hNR : N ≤ R)
      (hX : 0 < X) (hX₁ : X ≤ 1/16) (hZ : 1 ≤ Z) (hXZ : X⁻¹*X⁻¹ ≤ (P*(R/P)^(2:ℝ))*Z)
      (Q : Finset (ℕ × ℕ)) (hQ : ∀ q : Q, 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
        ((q.val.1*q.val.2:ℕ):ℝ) ∈ Set.Icc R (2*R))
      {μ : ℝ} (hμ : 0 ≤ μ) (hDiv : ∀ q : Q, ((q.val.1*q.val.2).divisors.card:ℝ) ≤ μ)
      (ρ ν : Q → ℝ) (hρ : ∀ q, ρ q ∈ Set.Icc 1 4) (hν : ∀ q, ν q ∈ Set.Icc 0 Bmax)
      (A B : ℤ) (I J : ℕ) (hA : P ≤ (A:ℝ)) (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*N)
      (hAu : ∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P)
      (hBu : ∀ j ∈ range J, ((B+(j:ℤ)).natAbs:ℝ) ∈ Set.Icc N (2*N))
      (hSign : ∀ j ∈ range J, if positive then 0 < B+(j:ℤ) else B+(j:ℤ) < 0)
      (d : Q → ℕ → ℂ) (K : ℕ),
      completedGramModulusLimit P N X⁻¹ ≤ K →
      ‖fouvrySmallFactorProfileBox Q K A B I J d
        (fun q i j => switchedInverseWeight
          (deriv (F (ρ q,ν q,((A:ℝ)+i)/P,(completedFrequencyBase positive B N+j)/N)))
          swapAbelRatio swapAbelProductCutoff (if positive then -1 else 1) (-1) X)‖ ≤
      L*(1+log X⁻¹)^2*(sqrt ((Q.card:ℝ)*P)+
        sqrt (μ*(R*P)*(R*P)^ε*(1+sqrt (N*Z/R))*(1+sqrt (N/R))))*sqrt (∑ q ∈ Q.attach,∑ j ∈ range J,‖d q j‖^2) := by
  classical
  let U' : Set (CompletedHeightParameters × ℝ × ℝ) := completedAbelHeightDomain U
  let S₀ (kind : SwappedHeightKind) := completedAbelHeightProfile F kind positive
  have hU' : IsOpen U' := isOpen_completedAbelHeightDomain hU
  have hDU : fouvrySmallFactorHeightParameterBox Bmax ×ˢ (Set.Icc (1:ℝ) 2 ×ˢ Set.Icc (1:ℝ) 2) ⊆ U' :=
    fun _ hz => ⟨hBoxU ⟨hz.1.1,hz.1.2.1,hz.2⟩,hz.1.2.2.2.2.trans_lt (by norm_num)⟩
  have hCompact : IsCompact (fouvrySmallFactorHeightParameterBox Bmax) := by
    unfold fouvrySmallFactorHeightParameterBox
    exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hS₀ (kind : SwappedHeightKind) := (norm_fouvrySmallFactorSmoothSlice_le_endpoint (hEst := hEst))
    hCompact hU' hDU (S₀ kind)
    (completedAbelHeightProfile_smoothOn hU hF hFlat kind positive) hε
  let B₀ (kind : SwappedHeightKind) := Classical.choose (hS₀ kind)
  have hB₀ (kind : SwappedHeightKind) : 0 ≤ B₀ kind := (Classical.choose_spec (hS₀ kind)).1
  let L := B₀ .near + B₀ .annulus + B₀ .top
  have hL : 0 ≤ L := add_nonneg (add_nonneg (hB₀ _) (hB₀ _)) (hB₀ _)
  have hMax (kind : SwappedHeightKind) : B₀ kind ≤ L := by
    cases kind
    · exact (le_add_of_nonneg_right (hB₀ .annulus)).trans (le_add_of_nonneg_right (hB₀ .top))
    · exact (le_add_of_nonneg_left (hB₀ .near)).trans (le_add_of_nonneg_right (hB₀ .top))
    · exact le_add_of_nonneg_left (add_nonneg (hB₀ .near) (hB₀ .annulus))
  refine ⟨L,hL,?_⟩
  intro P R N X Z hP hPR hN hNR hX hX₁ hZ hXZ Q hQ μ hμ hDiv ρ ν hρ hν
    A B I J hA hI hJ hAu hBu hSign d K hK
  have hP₀ := zero_lt_one.trans_le hP
  have hN₀ := zero_lt_one.trans_le hN
  obtain ⟨k,hk⟩ := exists_swapped_height_top hX hX₁
  let s (j : ℕ) := (2:ℝ)^j*(8*X)
  let b := completedFrequencyBase positive B N
  let x (i : ℕ) := ((A:ℝ)+i)/P
  let y (j : ℕ) := (b+j)/N
  let e₁ : ℝ := if positive then -1 else 1
  have hPos (i : ℕ) : 0 < A+(i:ℤ) := by
    have h := hP₀.trans_le (hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg i)))
    exact_mod_cast h
  have hNe (j : ℕ) (hj : j ∈ range J) : B+(j:ℤ) ≠ 0 := by
    have h := hN₀.trans_le (hBu j hj).1
    intro hn
    simp only [hn,Int.natAbs_zero,Nat.cast_zero,lt_irrefl] at h
  have hx (i : ℕ) (hi : i ∈ range I) : x i ∈ Set.Icc (1:ℝ) 2 :=
    ⟨(one_le_div hP₀).2 (hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))),
      (div_le_iff₀ hP₀).2 (by simpa only [Int.cast_add,Int.cast_natCast] using hAu i hi)⟩
  have hSigns (j : ℕ) (hj : j ∈ range J) :
      y j ∈ Set.Icc (1:ℝ) 2 ∧ completedHeightMagnitude positive (y j) = ((B+(j:ℤ)).natAbs:ℝ)/N ∧
      (-(B+(j:ℤ):ℤ):ℝ)/((B+(j:ℤ)).natAbs:ℝ) = e₁ :=
    completedFrequency_coordinate positive hN₀ (hBu j hj) (hSign j hj)
  let params (kind : SwappedHeightKind) (τ : ℝ) (q : Q) : CompletedHeightParameters :=
    (ρ q,ν q,if kind = .near then X else τ,(X/τ)^2)
  have hBox (kind : SwappedHeightKind) (τ : ℝ) (hτ : 8*X ≤ τ) (hτ' : τ ≤ 1/2) (q : Q) :
      params kind τ q ∈ fouvrySmallFactorHeightParameterBox Bmax := by
    have hτ₀ := (mul_pos (by norm_num) hX).trans_le hτ
    have hXτ : X/τ ≤ 1/8 := (div_le_iff₀ hτ₀).2 (by linarith only [hτ])
    refine ⟨hρ q,hν q,?_,⟨sq_nonneg _,?_⟩⟩
    · change (if kind = .near then X else τ) ∈ Set.Icc (0:ℝ) (1/2)
      split
      · exact ⟨hX.le,hX₁.trans (by norm_num)⟩
      · exact ⟨hτ₀.le,hτ'⟩
    · exact (pow_le_pow_left₀ (div_nonneg hX.le hτ₀.le) hXτ 2).trans (by norm_num)
  have hMem (kind : SwappedHeightKind) (τ : ℝ) (hτ : 8*X ≤ τ) (hτ' : τ ≤ 1/2) (q : Q)
      (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) :
      (params kind τ q,x i,y j) ∈ U' :=
    hDU ⟨hBox kind τ hτ hτ' q,hx i hi,(hSigns j hj).1⟩
  let prof (kind : SwappedHeightKind) (τ : ℝ) (q : Q) (i j : ℕ) := S₀ kind (params kind τ q,x i,y j)
  let scaled (kind : SwappedHeightKind) (τ : ℝ) (q : Q) (i j : ℕ) (u v : ℝ) :=
    τ*prof kind τ q i j (u/τ) (v/τ)
  let budget := (1+log X⁻¹)^2*(sqrt ((Q.card:ℝ)*P)+
    sqrt (μ*(R*P)*(R*P)^ε*(1+sqrt (N*Z/R))*(1+sqrt (N/R))))*sqrt (∑ q ∈ Q.attach,∑ j ∈ range J,‖d q j‖^2)
  have hBudget : 0 ≤ budget :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))) (sqrt_nonneg _)
  have hProfS (kind : SwappedHeightKind) (τ : ℝ) (hτ : 8*X ≤ τ) (hτ' : τ ≤ 1/2)
      (hτTop : kind = .top → 1/4 ≤ τ) (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J)
      (u v : ℝ) (h : prof kind τ q i j u v ≠ 0) :
      u ∈ Set.Icc (1/1024:ℝ) 24 ∧ v ∈ Set.Icc (1/1024:ℝ) 24 := by
    have hp := hMem kind τ hτ hτ' q i hi j hj
    apply completedAbelFamilySlice_support (F := F) (fun p hp' => (hFlat _ hp.1 p (Or.inl hp')).2)
      kind e₁ _ h
    intro he
    change (1/4:ℝ) ≤ if kind = .near then X else τ
    have hNot : SwappedHeightKind.top ≠ .near := by intro e; cases e
    rw [if_neg (fun hn => hNot (he.symm.trans hn))]
    exact hτTop he
  have hBound (kind : SwappedHeightKind) (τ : ℝ) (hτ : 8*X ≤ τ) (hτ' : τ ≤ 1/2)
      (hτTop : kind = .top → 1/4 ≤ τ) :
      ‖fouvrySmallFactorProfileBox Q K A B I J d (scaled kind τ)‖ ≤ L*budget := by
    have hτ₀ := (mul_pos (by norm_num) hX).trans_le hτ
    have hYn : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ₀).2 (hτ'.trans (by norm_num))
    have hXt : X ≤ τ := by linarith only [hX,hτ]
    have hYY := inv_anti₀ hX hXt
    have hK' := (completedGramModulusLimit_mono (add_pos hP₀ hN₀) (inv_pos.2 hτ₀) hYY).trans hK
    have hScale := (mul_le_mul hYY hYY (inv_nonneg.mpr hτ₀.le) (inv_nonneg.mpr hX.le)).trans hXZ
    have he (u : ℝ) : τ⁻¹*u = u/τ := by rw [div_eq_mul_inv,mul_comm]
    have hScale' : 1/τ⁻¹ = τ := by simp
    have hlog : (1+log τ⁻¹)^2 ≤ (1+log X⁻¹)^2 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hYn))
        (add_le_add le_rfl (log_le_log (inv_pos.2 hτ₀) hYY)) 2
    have bound (L' : ℝ) (hL' : 0 ≤ L') (hL'L : L' ≤ L)
        (hb : ‖fouvrySmallFactorProfileBox Q K A B I J d (scaled kind τ)‖ ≤
          L'*(1+log τ⁻¹)^2*(sqrt ((Q.card:ℝ)*P)+sqrt (μ*(R*P)*(R*P)^ε*(1+sqrt (N*Z/R))*(1+sqrt (N/R))))*
            sqrt (∑ q ∈ Q.attach,∑ j ∈ range J,‖d q j‖^2)) :
        ‖fouvrySmallFactorProfileBox Q K A B I J d (scaled kind τ)‖ ≤ L*budget := by
      refine hb.trans ?_
      dsimp only [budget]
      calc
        _ ≤ L*(1+log X⁻¹)^2*(sqrt ((Q.card:ℝ)*P)+sqrt (μ*(R*P)*(R*P)^ε*(1+sqrt (N*Z/R))*(1+sqrt (N/R))))*
            sqrt (∑ q ∈ Q.attach,∑ j ∈ range J,‖d q j‖^2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul hL'L hlog (sq_nonneg _) hL)
              (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))) (sqrt_nonneg _)
        _ = _ := by simp only [mul_assoc]
    refine bound (B₀ kind) (hB₀ kind) (hMax kind) ?_
    simpa only [fouvrySmallFactorProfileBox,scaled,prof,he,hScale',B₀] using
      (Classical.choose_spec (hS₀ kind)).2 hP hPR hN hNR hYn hZ hScale Q hQ hμ hDiv A B I J hA hI hJ hAu hBu b
        (fun j hj => (hSigns j hj).1) d hK' (params kind τ) (hBox kind τ hτ hτ')
        (hProfS kind τ hτ hτ' hτTop)
  let S := ({()} : Finset Unit).disjSum ((range k).disjSum ({()} : Finset Unit))
  let kind : Unit ⊕ (ℕ ⊕ Unit) → SwappedHeightKind := Sum.elim (fun _ => .near) (Sum.elim (fun _ => .annulus) (fun _ => .top))
  let scale : Unit ⊕ (ℕ ⊕ Unit) → ℝ := Sum.elim (fun _ => 8*X) (Sum.elim s (fun _ => s k))
  let weight (σ : Unit ⊕ (ℕ ⊕ Unit)) := X/(scale σ)
  have hScaleRange (j : ℕ) (hj : j ≤ k) : 8*X ≤ s j ∧ s j ≤ 1/2 := by
    exact ⟨(swapped_height_dilation_scales hX hj hk.2).1,
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)).trans hk.2⟩
  have hData (σ : Unit ⊕ (ℕ ⊕ Unit)) (hσ : σ ∈ S) :
      8*X ≤ scale σ ∧ scale σ ≤ 1/2 ∧ (kind σ = .top → 1/4 ≤ scale σ) := by
    rcases σ with _ | σ
    · exact ⟨le_rfl,by change 8*X ≤ 1/2; linarith only [hX₁],by simp [kind]⟩
    rcases σ with j | _
    · have h := hScaleRange j (mem_range.1 (inl_mem_disjSum.1 (inr_mem_disjSum.1 hσ))).le
      exact ⟨h.1,h.2,by simp [kind]⟩
    · exact ⟨(hScaleRange k le_rfl).1,hk.2,fun _ => hk.1⟩
  have hScalePos (σ : Unit ⊕ (ℕ ⊕ Unit)) (hσ : σ ∈ S) : 0 < scale σ :=
    (mul_pos (by norm_num) hX).trans_le (hData σ hσ).1
  have hCont (σ : Unit ⊕ (ℕ ⊕ Unit)) (hσ : σ ∈ S) (q : Q) (i : ℕ) (hi : i ∈ range I)
      (j : ℕ) (hj : j ∈ range J) : Continuous (uncurry (scaled (kind σ) (scale σ) q i j)) := by
    let τ := scale σ
    let p := (params (kind σ) τ q,x i,y j)
    have hp := hMem (kind σ) τ (hData σ hσ).1 (hData σ hσ).2.1 q i hi j hj
    let m (uv : ℝ × ℝ) := (p,uv.1/τ,uv.2/τ)
    have hm : Continuous m := by dsimp only [m]; fun_prop
    exact (continuousOn_univ.mp ((completedAbelHeightProfile_smoothOn hU hF hFlat (kind σ) positive).continuousOn.comp
      hm.continuousOn (fun uv _ => ⟨hp,mem_univ _⟩))).const_mul τ
  have hSupp (σ : Unit ⊕ (ℕ ⊕ Unit)) (hσ : σ ∈ S) (q : Q) (i : ℕ) (hi : i ∈ range I)
      (j : ℕ) (hj : j ∈ range J) (u v : ℝ) (h : (u,v) ∉ Set.Icc (X/128) 24 ×ˢ Set.Icc (X/128) 24) :
      scaled (kind σ) (scale σ) q i j u v = 0 := by
    apply not_ne_iff.1
    intro hn
    have hτ := hData σ hσ
    obtain ⟨hu,hv⟩ := hProfS (kind σ) (scale σ) hτ.1 hτ.2.1 hτ.2.2 q i hi j hj _ _ (right_ne_zero_of_mul hn)
    have hlo : X/128 ≤ (1/1024:ℝ)*scale σ := by linarith only [hτ.1]
    have hhi : (24:ℝ)*scale σ ≤ 24 := by linarith only [hτ.2.1]
    exact h ⟨⟨hlo.trans ((le_div_iff₀ (hScalePos σ hσ)).1 hu.1),((div_le_iff₀ (hScalePos σ hσ)).1 hu.2).trans hhi⟩,
      ⟨hlo.trans ((le_div_iff₀ (hScalePos σ hσ)).1 hv.1),((div_le_iff₀ (hScalePos σ hσ)).1 hv.2).trans hhi⟩⟩
  let target (q : Q) (i j : ℕ) := switchedInverseWeight
    (deriv (F (ρ q,ν q,x i,y j))) swapAbelRatio swapAbelProductCutoff e₁ (-1) X
  have hPoint (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) (u v : ℝ) :
      target q i j u v = ∑ σ ∈ S,weight σ*scaled (kind σ) (scale σ) q i j u v := by
    let p : AbelFamilyParameters := (ρ q,ν q,x i,y j)
    have hp : p ∈ U := (hMem .near (8*X) le_rfl (by linarith only [hX₁]) q i hi j hj).1
    have hF₁ : ContDiff ℝ 1 (F p) := by
      apply contDiffOn_univ.1
      have hOn := hF.of_le (show (1:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.2 le_top)
      exact hOn.comp (contDiff_const.prodMk (contDiff_id : ContDiff ℝ 1 (fun t : ℝ => t))).contDiffOn
        (fun _ _ => ⟨hp,mem_univ _⟩)
    have he (τ : ℝ) (hτ : 0 < τ) (z : ℝ) : X/τ*(τ*z) = X*z := by field_simp
    simp only [S,Finset.sum_disjSum,sum_singleton,weight,scaled,kind,scale,Sum.elim_inl,Sum.elim_inr]
    rw [he (8*X) (by positivity),he (s k) (by dsimp only [s]; positivity)]
    have hsum : (∑ l ∈ range k,X/(s l)*(s l*prof .annulus (s l) q i j (u/(s l)) (v/(s l)))) =
        ∑ l ∈ range k,X*prof .annulus (s l) q i j (u/(s l)) (v/(s l)) :=
      sum_congr rfl (fun l _ => he _ (by dsimp only [s]; positivity) _)
    rw [hsum]
    have hDecomp := completedAbelFamily_height_decomposition hF₁ (hFlat p hp) hX e₁ u v k
    have hAnnNear : SwappedHeightKind.annulus ≠ .near := by intro he; cases he
    have hTopNear : SwappedHeightKind.top ≠ .near := by intro he; cases he
    simpa only [target,prof,S₀,completedAbelHeightProfile,completedAbelHeightSourceParameter,
      completedAbelFamilySlice,params,s,e₁,p,add_assoc,hAnnNear,hTopNear,if_false,if_true] using hDecomp
  have hEq : fouvrySmallFactorProfileBox Q K A B I J d target =
        ∑ σ ∈ S,weight σ • fouvrySmallFactorProfileBox Q K A B I J d (scaled (kind σ) (scale σ)) := by
    have he := fouvrySmallFactorProfileBox_sum_smul S weight Q (fun q => zero_lt_one.trans (hQ q).1) K A B I J (fun i _ => (hPos i).ne') hNe
      d (fun σ => scaled (kind σ) (scale σ)) (div_pos hX (by norm_num)) (by linarith only [hX₁] : X/128 ≤ 24) hCont hSupp
    refine Eq.trans ?_ he
    unfold fouvrySmallFactorProfileBox
    exact sum_congr rfl (fun q _ => sum_congr rfl (fun i hi => sum_congr rfl (fun j hj =>
      congrArg (fun W => d q j * fouvrySmallFactorProfileSum (u := q.val.1) (s := q.val.2) K (A+i) (B+j) W)
        (funext (fun u => funext (hPoint q i hi j hj u))))))
  change ‖fouvrySmallFactorProfileBox Q K A B I J d target‖ ≤ _
  rw [hEq]
  have hWsum : (∑ σ ∈ S,weight σ) ≤ 1/2 := by
    simpa only [S,Finset.sum_disjSum,sum_singleton,weight,scale,Sum.elim_inl,Sum.elim_inr,add_assoc,s] using
      swapped_height_coefficients_le hX k
  calc
    _ ≤ ∑ σ ∈ S,weight σ*(L*budget) := (norm_sum_le _ _).trans (sum_le_sum (fun σ hσ => by
      have hτ := hData σ hσ
      have hw : 0 ≤ weight σ := div_nonneg hX.le (hScalePos σ hσ).le
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hBound (kind σ) (scale σ) hτ.1 hτ.2.1 hτ.2.2) hw))
    _ ≤ L*budget := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (mul_nonneg hL hBudget) (hWsum.trans (by norm_num))
    _ = _ := by simp only [budget,mul_assoc]
end
end
end H1LowTail
end
noncomputable section
open Finset Function Real Set H1.ShortC2 H1Spectrum H1Head.BFI
open scoped ContDiff
namespace H1LowTail
section
variable {ε : ℝ}
set_option maxHeartbeats 5500000 in
theorem norm_fouvrySmallFactorCompletedRect_le_endpoint (hEst : TranslatedTaylor ε) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hws : ∀ u ∉ Set.Icc (1/2:ℝ) 3, w u = 0) (k : ℕ) (positive : Bool)  (hε : 0 < ε) :
    ∃ L ≥ 0, ∀ {P R N S U C D : ℝ} (hP : 1 ≤ P) (hPR : P ≤ R) (hN : 1 ≤ N) (hNR : N ≤ R)
      (hS : 0 < S) (hU : 0 ≤ U) (hC : 0 < C) (hD : 0 ≤ D)
      (Q : Finset (ℕ × ℕ)) (hQ : ∀ q : Q, 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
        ((q.val.1*q.val.2:ℕ):ℝ) ∈ Set.Icc R (2*R))
      (hQu : ∀ q : Q, (q.val.1:ℝ) ≤ U) (hQs : ∀ q : Q, (q.val.2:ℝ) ∈ Set.Icc S (2*S))
      {μ : ℝ} (hμ : 0 ≤ μ) (hDiv : ∀ q : Q, ((q.val.1*q.val.2).divisors.card:ℝ) ≤ μ)
      (A B : ℤ) (I J : ℕ) (hA : P ≤ (A:ℝ)) (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*N)
      (hAu : ∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P)
      (hBu : ∀ j ∈ range J, ((B+(j:ℤ)).natAbs:ℝ) ∈ Set.Icc N (2*N))
      (hSign : ∀ j ∈ range J, if positive then 0 < B+(j:ℤ) else B+(j:ℤ) < 0)
      (d : Q → ℕ → ℂ) (K : ℕ),
      let X := completedPoissonScale (C*sqrt S) P N R
      let Z := max 1 ((X⁻¹*X⁻¹)/(P*(R/P)^(2:ℝ)))
      X ≤ 1/16 → completedGramModulusLimit P N X⁻¹ ≤ K →
      (∀ q : Q, ∀ i ∈ range I, ∀ j ∈ range J, ∀ c ∈ twoCuspModuli q.val.1 q.val.2 K,
        gramScale ((B+(j:ℤ)).natAbs:ℝ) ((A+(i:ℤ)).natAbs:ℝ) (twoCuspWidth c) ≤ 1) →
      ‖fouvrySmallFactorCompletedRect Q K w C D A B I J d‖ ≤
        L*(1+log X⁻¹)^2*(sqrt ((Q.card:ℝ)*P)+
          sqrt (μ*(R*P)*(R*P)^ε*(1+sqrt (N*Z/R))*(1+sqrt (N/R))))*
        (D*sqrt U/(1+(D*P/(2*C*S))^2)^k)*sqrt (∑ q ∈ Q.attach,∑ j ∈ range J,‖d q j‖^2) := by
  let F (im : Bool) := completedCompactFamilyPart w k im positive
  have hF (im : Bool) := completedCompactFamilyPart_smoothOn hw hws k im positive
  have hFlat (im : Bool) : ∀ z ∈ completedCompactFamilyDomain positive, ∀ p,
      p ≤ 1/512 ∨ 32 ≤ p → F im z p = 0 ∧ deriv (F im z) p = 0 := by
    intro z hz p hp
    exact completedCompactAbelPart_flat hws k im hz.2.1 hp
  have hMain (im : Bool) := (norm_fouvrySmallFactorAbelFamilyBox_le_endpoint (hEst := hEst))
    (isOpen_completedCompactFamilyDomain positive) (F im) (hF im) (hFlat im) positive 1
    (fouvrySmallFactor_compactFamilyBox_subset positive) hε
  obtain ⟨L₀,hL₀,hRe⟩ := hMain false
  obtain ⟨L₁,hL₁,hIm⟩ := hMain true
  refine ⟨L₀+L₁,add_nonneg hL₀ hL₁,?_⟩
  intro P R N S U C D hP hPR hN hNR hS hU hC hD Q hQ hQu hQs μ hμ hDiv A B I J hA hI hJ
    hAu hBu hSign d K X Z hX₁ hK hGram
  have hP₀ := zero_lt_one.trans_le hP
  have hR₀ := hP₀.trans_le hPR
  have hN₀ := zero_lt_one.trans_le hN
  have hX : 0 < X := completedPoissonScale_pos (mul_pos hC (sqrt_pos.2 hS)) hP₀ hN₀ hR₀
  let Y := P*(R/P)^(2:ℝ)
  have hY : 0 < Y := mul_pos hP₀ (rpow_pos_of_pos (div_pos hR₀ hP₀) _)
  have hZ : 1 ≤ Z := le_max_left ..
  have hXZ : X⁻¹*X⁻¹ ≤ Y*Z := calc
    _ = Y*((X⁻¹*X⁻¹)/Y) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) hY.le
  let r (q : Q) := ((q.val.1:ℝ)*q.val.2/R)*((q.val.2:ℝ)/S)
  let b (q : Q) := D*P/(C*(q.val.2:ℝ))
  let a (q : Q) := 1/(1+b q)
  let E (q : Q) := (1+(b q)^2)^k
  let d' (q : Q) (j : ℕ) := ((D*sqrt (q.val.1:ℝ)/E q:ℝ):ℂ)*d q j
  let e : ℝ := if positive then -1 else 1
  let x (i : ℕ) := ((A:ℝ)+i)/P
  let y (j : ℕ) := (completedFrequencyBase positive B N+j)/N
  have hb (q : Q) : 0 ≤ b q := by dsimp only [b]; positivity
  have ha (q : Q) : a q ∈ Set.Icc (0:ℝ) 1 := ⟨by dsimp only [a]; positivity,
    (div_le_one (by linarith only [hb q] : 0 < 1+b q)).2 (by linarith only [hb q])⟩
  have hE (q : Q) : 0 < E q := by dsimp only [E]; positivity
  have hr (q : Q) : r q ∈ Set.Icc (1:ℝ) 4 := by
    have h₁ := (hQ q).2.2.2
    rw [Nat.cast_mul] at h₁
    have h₂ := hQs q
    refine ⟨one_le_mul_of_one_le_of_one_le ((one_le_div hR₀).2 h₁.1) ((one_le_div hS).2 h₂.1),?_⟩
    exact (mul_le_mul ((div_le_iff₀ hR₀).2 h₁.2) ((div_le_iff₀ hS).2 h₂.2)
      (by positivity) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num)
  let G (im : Bool) (q : Q) (i j : ℕ) :=
    switchedInverseWeight (deriv (F im (r q,a q,x i,y j))) swapAbelRatio swapAbelProductCutoff e (-1) X
  have hData (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) :
      let m : ℤ := A+i
      let n : ℤ := B+j
      let ρ := sqrt ((m.natAbs:ℝ)*n.natAbs)/
        (sqrt (q.val.1:ℝ)*(C*(q.val.2:ℝ)*X))
      0 < m ∧ n ≠ 0 ∧ ρ ∈ Ioo (1/4:ℝ) (5/2) ∧
        ∀ im u v, G im q i j u v =
          E q*fouvrySmallFactorAbelProfile w im C D X q.val.1 q.val.2 m n u v := by
    intro m n ρ
    have hm₁ : P ≤ (m:ℝ) := by dsimp only [m]; push_cast; exact hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg i))
    have hm : 0 < m := by exact_mod_cast hP₀.trans_le hm₁
    have hn : n ≠ 0 := fun h => by
      have h' := hN₀.trans_le (hBu j hj).1
      simp only [show B+(j:ℤ) = 0 from h,Int.natAbs_zero,Nat.cast_zero,lt_irrefl] at h'
    obtain ⟨_,hMag,hNe⟩ := completedFrequency_coordinate positive hN₀ (hBu j hj) (hSign j hj)
    have hmAbs : (m.natAbs:ℝ) = (m:ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hm.le)
    have hxEq : x i = (m.natAbs:ℝ)/P := by
      rw [hmAbs]
      simp only [x,m,Int.cast_add,Int.cast_natCast]
    have hms : (m.natAbs:ℝ) ∈ Set.Icc P (2*P) := by
      rw [hmAbs]
      refine ⟨hm₁,?_⟩
      simpa only [m,Int.cast_add,Int.cast_natCast] using hAu i hi
    have hUq : 0 < (q.val.1:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (hQ q).1)
    have hData := fouvrySmallFactor_completed_parameters hP₀ hN₀ hR₀ hS hC hD hUq (hQs q)
      (by simpa only [Nat.cast_mul] using (hQ q).2.2.2) hms (hBu j hj)
    change ρ = sqrt (((m.natAbs:ℝ)/P)*((n.natAbs:ℝ)/N)/r q) ∧
      ρ ∈ Set.Icc (1/2:ℝ) 2 ∧ (D/(C*(q.val.2:ℝ)))*(m.natAbs:ℝ) = _ at hData
    refine ⟨hm,hn,⟨(by norm_num : (1/4:ℝ) < 1/2).trans_le hData.2.1.1,
      hData.2.1.2.trans_lt (by norm_num)⟩,?_⟩
    intro im u v
    have hxPos := div_pos (hP₀.trans_le hms.1) hP₀
    change completedHeightMagnitude positive (y j) = (n.natAbs:ℝ)/N at hMag
    have hyPos : 0 < completedHeightMagnitude positive (y j) := by
      rw [hMag]
      exact div_pos (hN₀.trans_le (hBu j hj).1) hN₀
    have hρEq : sqrt (x i*completedHeightMagnitude positive (y j)/r q) = ρ := by rw [hxEq,hMag,hData.1]
    have hFourier : b q*x i = (D/(C*(q.val.2:ℝ)))*(m:ℝ) := by
      rw [hxEq,hmAbs]
      dsimp only [b]
      field_simp
    have hmSign : -(m:ℝ)/(m.natAbs:ℝ) = -1 := by
      rw [hmAbs,neg_div,div_self (Int.cast_pos.2 hm : (0:ℝ) < m).ne']
    have he := congrFun (congrFun
      (fouvrySmallFactor_compactProfile_eq (w := w) k im positive
        (zero_lt_one.trans_le (hr q).1) (hb q) (hxEq.symm ▸ hxPos) hyPos (X := X) (e₂ := -1)) u) v
    rw [hρEq,hFourier] at he
    simpa only [G,F,a,E,fouvrySmallFactorAbelProfile,ρ,m,n,hNe,hmSign] using he
  have hBox (im : Bool) :
      fouvrySmallFactorProfileBox Q K A B I J d' (G im) =
        fouvrySmallFactorProfileBox Q K A B I J
          (fun q j => ((D*sqrt (q.val.1:ℝ):ℝ):ℂ)*d q j)
          (fun q i j => fouvrySmallFactorAbelProfile w im C D X q.val.1 q.val.2 (A+i) (B+j)) := by
    unfold fouvrySmallFactorProfileBox
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have he := (hData q i hi j hj).2.2.2 im
    rw [show G im q i j = _ from funext (fun u => funext (he u)),fouvrySmallFactorProfileSum_const_mul]
    dsimp only [d']
    rw [Complex.ofReal_div]
    have hEq : (E q:ℂ) ≠ 0 := fun hh => (hE q).ne' (Complex.ofReal_eq_zero.mp hh)
    field_simp [hEq]
  have hReturn : fouvrySmallFactorCompletedRect Q K w C D A B I J d =
      fouvrySmallFactorProfileBox Q K A B I J d' (G false) +
        fouvrySmallFactorProfileBox Q K A B I J d' (G true)*Complex.I := by
    rw [hBox false,hBox true]
    simp only [fouvrySmallFactorCompletedRect,fouvrySmallFactorProfileBox,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    obtain ⟨hm,hn,hρ,_⟩ := hData q i hi j hj
    rw [fouvrySmallFactorPoissonRow_eq_profiles (zero_lt_one.trans (hQ q).1) (hQ q).2.1 K
      hw hws hC hX hX₁ hm.ne' hn hρ (hGram q i hi j hj)]
    simp only [Complex.real_smul]
    ring
  let V := D*sqrt U/(1+(D*P/(2*C*S))^2)^k
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hCoeff (q : Q) (j : ℕ) : ‖d' q j‖ ≤ V*‖d q j‖ := by
    have hb₀ : 0 ≤ D*P/(2*C*S) := by positivity
    have hb₁ : D*P/(2*C*S) ≤ b q := by
      dsimp only [b]
      exact div_le_div_of_nonneg_left (mul_nonneg hD hP₀.le) (mul_pos hC (hS.trans_le (hQs q).1)) (by
        have h := mul_le_mul_of_nonneg_left (hQs q).2 hC.le
        linarith only [h,mul_assoc (2:ℝ) C S,mul_left_comm C (2:ℝ) S])
    have hGrowth : (1+(D*P/(2*C*S))^2)^k ≤ E q :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (sq_nonneg _))
        (add_le_add le_rfl (pow_le_pow_left₀ hb₀ hb₁ 2)) k
    have hPref : D*sqrt (q.val.1:ℝ)/E q ≤ V :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hQu q)) hD)
        (by positivity) hGrowth
    rw [show ‖d' q j‖ = (D*sqrt (q.val.1:ℝ)/E q)*‖d q j‖ by
      dsimp only [d']
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (by positivity) (hE q).le)] ]
    exact mul_le_mul_of_nonneg_right hPref (norm_nonneg _)
  have hMass : sqrt (∑ q ∈ Q.attach,∑ j ∈ range J,‖d' q j‖^2) ≤
      V*sqrt (∑ q ∈ Q.attach,∑ j ∈ range J,‖d q j‖^2) := by
    calc
      _ ≤ sqrt (V^2*(∑ q ∈ Q.attach,∑ j ∈ range J,‖d q j‖^2)) := by
        apply sqrt_le_sqrt
        simp only [mul_sum]
        exact sum_le_sum (fun q _ => sum_le_sum (fun j _ =>
          (pow_le_pow_left₀ (norm_nonneg _) (hCoeff q j) 2).trans_eq (mul_pow ..)))
      _ = _ := by rw [sqrt_mul (sq_nonneg V),sqrt_sq hV]
  have h₀ := hRe hP hPR hN hNR hX hX₁ hZ hXZ Q hQ hμ hDiv r a hr ha
    A B I J hA hI hJ hAu hBu hSign d' K hK
  have h₁ := hIm hP hPR hN hNR hX hX₁ hZ hXZ Q hQ hμ hDiv r a hr ha
    A B I J hA hI hJ hAu hBu hSign d' K hK
  rw [hReturn]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  refine (add_le_add h₀ h₁).trans ?_
  let W := (1+log X⁻¹)^2*(sqrt ((Q.card:ℝ)*P)+
    sqrt (μ*(R*P)*(R*P)^ε*(1+sqrt (N*Z/R))*(1+sqrt (N/R))))
  have hAdd (a b u v t : ℝ) : a*u*v*t+b*u*v*t = (a+b)*(u*v)*t := by ring
  have hFactor (a u v z t : ℝ) : a*(u*v)*(z*t) = a*u*v*z*t := by simp only [mul_assoc]
  calc
    _ = (L₀+L₁)*W*sqrt (∑ q ∈ Q.attach,∑ j ∈ range J,‖d' q j‖^2) := hAdd _ _ _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hMass
      (mul_nonneg (add_nonneg hL₀ hL₁) (mul_nonneg (sq_nonneg _) (add_nonneg
        (sqrt_nonneg _) (sqrt_nonneg _))))).trans_eq (hFactor _ _ _ _ _)
end
end H1LowTail
end
end

open Filter Finset Real MeasureTheory H1LowTail H1Head.BFI H1.ShortC2
open H1Tail.Flow.PrimeBox.Two.Double H1Tail.Flow.PrimeBox.Two.Double.Translate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators FourierTransform ContDiff SchwartzMap Interval

private theorem poisson_one_explicit {C D : ℝ} {K u s : ℕ} {j l : ℤ}
    (hC : 1 ≤ C) (hs : 0 < s) (hK : ⌊3*C⌋₊*s ≤ K) :
    let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
      ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
       (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
    let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
    let f(C D:ℝ)(u s:ℕ)(j l:ℤ):=
      ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(let q:=r*s;
        if u.Coprime q then (v (r/C):ℂ)*(((D/q:ℝ) • (𝓕 (fun z:ℝ=>(v z:ℂ))) (D/q*j))*
          k q j (l*u.gcdA q)) else 0)
    fouvrySmallFactorPoissonRow (u := u) (s := s) K weight C D j l = f C D u s j l := by
  intro k v f
  let A := Icc ⌈C/2⌉₊ ⌊3*C⌋₊
  have hsub : A ⊆ Icc 1 (K/s) := by
    intro r hr
    exact mem_Icc.mpr ⟨(fouvrySmallFactor_endpoints hC).1.trans_le (mem_Icc.mp hr).1,
      (mem_Icc.mp hr).2.trans ((Nat.le_div_iff_mul_le hs).mpr hK)⟩
  have hw : (fun z:ℝ => (v z:ℂ)) = (dyadicCutoffSchwartz : ℝ → ℂ) := rfl
  unfold fouvrySmallFactorPoissonRow
  dsimp only [f]
  rw [← sum_subset hsub]
  · refine sum_congr rfl (fun r hr => ?_)
    have hp : 0 < r*s := Nat.mul_pos ((fouvrySmallFactor_endpoints hC).1.trans_le
      (mem_Icc.mp hr).1) hs
    by_cases hcop : u.Coprime (r*s)
    · simp only [if_pos hcop, dif_pos hp, fouvrySmallFactorCompletedFrequency,
        completeKloosterman, reciprocalPhase, wPhaseInverse, hw, SchwartzMap.fourier_coe, k,
        weight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast] <;> rfl
    · simp only [if_neg hcop, mul_zero]
  · intro r _ hr
    have hC' : 0 < C := zero_lt_one.trans_le hC
    have he : weight ((r:ℝ)/C) = 0 := by
      rw [weight, Complex.ofReal_eq_zero]
      apply fouvrySmallFactor_dyadic_support
      rintro ⟨ha,hb⟩
      exact hr (mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith only [(le_div_iff₀ hC').mp ha]),
        Nat.le_floor ((div_le_iff₀ hC').mp hb)⟩)
    rw [he,zero_mul]

open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1.H2 := by
  classical
  dsimp only [OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1.H2]
  intro ε hε hypothesis
  let ev_hEst : TranslatedTaylor ε := ⟨hypothesis⟩
  have hw : ContDiff ℝ ∞ weight := Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff
  have hws (x : ℝ) (hx : x ∉ Set.Icc (1/2:ℝ) 3) : weight x = 0 := by
    rw [weight,fouvrySmallFactor_dyadic_support x hx,Complex.ofReal_zero]
  obtain ⟨V₀,hV₀,h₀⟩ := (norm_fouvrySmallFactorCompletedRect_le_endpoint (hEst := ev_hEst)) hw hws 0 false hε
  obtain ⟨V₁,hV₁,h₁⟩ := (norm_fouvrySmallFactorCompletedRect_le_endpoint (hEst := ev_hEst)) hw hws 0 true hε
  let V := V₀+V₁
  have hV := add_nonneg hV₀ hV₁
  refine ⟨V,hV,?_⟩
  intro P N L μ S U C D Q A B I J hg hC hD hprod hUQ d
  obtain ⟨hP,hPL,hN,hNL,hA,hI,hAu,hB,hQ⟩ := hg
  have hP₀ := zero_lt_one.trans_le hP
  have hN₀ := zero_lt_one.trans_le hN
  have hL₀ := hP₀.trans_le hPL
  have hS : 0 < S := (pos_of_mul_pos_left ((by positivity : 0 < 4*P*N).trans_le hprod) hL₀.le)
  have hC₀ : 0 < C := zero_lt_one.trans_le (by linarith only [hC])
  have hAu' (i : ℕ) (hi : i ∈ range I) : ((A+(i:ℤ)):ℝ) ≤ 2*P := by
    simpa only [Int.cast_add,Int.cast_natCast] using hAu i hi
  have hQ' (q : Q) : 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
      ((q.val.1*q.val.2:ℕ):ℝ) ∈ Set.Icc L (2*L) := by
    have hpos : 0 < q.val.1*q.val.2 := Nat.cast_pos.mp (hL₀.trans_le (hQ q).2.2.1.1)
    exact ⟨(hQ q).1,Nat.pos_of_ne_zero (fun h => by simp [h] at hpos),(hQ q).2.1,(hQ q).2.2.1⟩
  by_cases hEmpty : Q = ∅
  · subst Q
    simp
  obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
  have hU : 0 ≤ U := (Nat.cast_nonneg (α := ℝ) q.1).trans (hUQ ⟨q,hq⟩).1
  have hμ : 0 ≤ μ := (Nat.cast_nonneg (α := ℝ) (q.1*q.2).divisors.card).trans (hQ ⟨q,hq⟩).2.2.2
  let X := completedPoissonScale (C*sqrt S) P N L
  let K := completedGramModulusLimit P N X⁻¹ + ⌊3*C⌋₊*Q.sup Prod.snd
  have hK : completedGramModulusLimit P N X⁻¹ ≤ K := Nat.le_add_right _ _
  have hKq (q : Q) : ⌊3*C⌋₊*q.val.2 ≤ K :=
    (Nat.mul_le_mul_left _ (Finset.le_sup (f := Prod.snd) q.property)).trans (Nat.le_add_left _ _)
  have hX := scale_ok hP₀ hN₀ hS hL₀ hprod hC
  have hJ := signed_interval_length hN hB
  have hn (j : ℕ) (hj : j ∈ range J) : B+(j:ℤ) ≠ 0 := by
    intro hz
    have hbad := (hB j hj).1
    simp only [hz,Int.natAbs_zero,Nat.cast_zero] at hbad
    linarith only [hN,hbad]
  have hSign := same_sign_interval hn
  have hGram (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J)
      (c : TwoCuspModulus q.val.1 q.val.2) (_ : c ∈ twoCuspModuli q.val.1 q.val.2 K) :
      gramScale ((B+(j:ℤ)).natAbs:ℝ) ((A+(i:ℤ)).natAbs:ℝ) (twoCuspWidth c) ≤ 1 := by
    have ha : 0 < A+(i:ℤ) := by
      exact_mod_cast hP₀.trans_le (hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg i)))
    have he : ((A+(i:ℤ)).natAbs:ℝ) = ((A+(i:ℤ)):ℝ) := by
      simpa only [Int.cast_add,Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg ha.le)
    exact gram_ok hP₀ hN₀ hS hL₀ hprod (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (he.trans_le (hAu' i hi)) (hB j hj).2 (zero_lt_one.trans (hQ' q).1)
      (hUQ q).2.1 (hQ' q).2.2.2.1 c
  have heq (q : Q) (j l : ℤ) := @poisson_one_explicit C D K q.val.1 q.val.2 j l
    (by linarith only [hC]) (hQ' q).2.1 (hKq q)
  dsimp only at heq
  let Bnd := (1+log X⁻¹)^2*(sqrt ((Q.card:ℝ)*P)+
    sqrt (μ*(L*P)*(L*P)^ε*(1+sqrt (N*max 1 (X⁻¹*X⁻¹/(P*(L/P)^(2:ℝ)))/L))*(1+sqrt (N/L))))
  let Mass := sqrt (∑ q∈Q.attach,∑ j∈range J,‖d q j‖^2)
  have hbound : ‖fouvrySmallFactorCompletedRect Q K weight C D A B I J d‖ ≤ V*Bnd*(D*sqrt U)*Mass := by
    have h₀' := h₀ hP hPL hN hNL hS hU hC₀ hD Q hQ' (fun q => (hUQ q).1) (fun q => (hUQ q).2)
      hμ (fun q => (hQ q).2.2.2) A B I J hA hI hJ hAu' hB
    have h₁' := h₁ hP hPL hN hNL hS hU hC₀ hD Q hQ' (fun q => (hUQ q).1) (fun q => (hUQ q).2)
      hμ (fun q => (hQ q).2.2.2) A B I J hA hI hJ hAu' hB
    have hn₀ : 0 ≤ Bnd := mul_nonneg (sq_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    have hDM : 0 ≤ D*sqrt U := mul_nonneg hD (sqrt_nonneg _)
    have hMass : 0 ≤ Mass := sqrt_nonneg _
    by_cases hb : 0 < B
    · have hs (j : ℕ) (hj : j ∈ range J) : 0 < B+(j:ℤ) := by simpa only [if_pos hb] using hSign j hj
      have hx := h₁' hs d K hX hK hGram
      have hy : ‖fouvrySmallFactorCompletedRect Q K weight C D A B I J d‖ ≤ V₁*Bnd*(D*sqrt U)*Mass := by
        simpa only [Bnd,Mass,pow_zero,div_one,mul_assoc] using hx
      exact hy.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hV₀) hn₀) hDM) hMass)
    · have hs (j : ℕ) (hj : j ∈ range J) : B+(j:ℤ) < 0 := by simpa only [if_neg hb] using hSign j hj
      have hx := h₀' hs d K hX hK hGram
      have hy : ‖fouvrySmallFactorCompletedRect Q K weight C D A B I J d‖ ≤ V₀*Bnd*(D*sqrt U)*Mass := by
        simpa only [Bnd,Mass,pow_zero,div_one,mul_assoc] using hx
      exact hy.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV₁) hn₀) hDM) hMass)
  unfold fouvrySmallFactorCompletedRect at hbound
  simp_rw [heq] at hbound
  dsimp only [Bnd,Mass,X,completedPoissonScale] at hbound
  rw [inv_div,scale_weight hP₀ hL₀] at hbound
  convert hbound using 1 <;> ring

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
