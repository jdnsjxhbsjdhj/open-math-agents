import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1
import Mathlib
/-!
Uniform rectangular fourth moments give the actual coprime contribution by completion and dyadic summation.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

section
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff

structure H1FourthEstimate : Prop where
  moment : ∀ n:ℕ,0<n→∀ ψ:ℝ→ℂ,ContDiff ℝ ∞ ψ→ψ 0=0→(∀ y,‖ψ y‖≤1)→(∀ y,2< |y|→ψ y=0)→∀ᶠ x:ℝ in atTop,let D:=x^(2/(n:ℝ));let E:=D^2
    ∀ (L I:ℕ)(A a:ℤ)(S Q:Finset ℕ)(T F:Finset ℤ)(N R q H θ c w C W:ℝ),
    let J:=Ico A (A+I)
    let Y(i:ℤ):=ψ (i/H)
    let B:=4*N*R
    let r:=N/q
    8≤L→1≤I→ -↑I≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→0<H→(I:ℝ)/H≤6→(∀ i∉J,Y i=0)→(|θ-round θ| *I)^2≤D→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→0<c→0<w→w≤B*L→I*r*x≤c*w^2→E^48*c*w^2≤x*L→E^196*c^2*w^2*L^3≤x^2→E^197*(E^96)^7*c^16*w^23*L^8≤x^16→E^781*(E^96)^5*c^18*w^23*L^16≤x^18→C∈Set.Icc (N*R*L) (8*(N*R*L))→W∈Set.Icc 1 r→(∀ t∈T,|(t:ℝ)|≤B)→(∀ d∈Q,d/C∈Set.Icc 1 2)→(∀ f∈F,(f.natAbs:ℝ)∈Set.Icc W (5/4*W))→∀ u:ℕ→ℂ,(∀ s∈S,‖u s‖≤1)→(∑ d∈Q,∑ f∈F,if h:d=0 then 0 else
    letI:NeZero d:=⟨h⟩
    ∑ b∈T,if IsUnit (b:ZMod d) then
    ‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧d.Coprime s then
    conj (u s)*(Y i*fourierChar (θ*i))*ZMod.stdAddChar ((a:ZMod d)*(i:ZMod d)*(f:ZMod d)*((b:ZMod d)*(s:ZMod d))⁻¹) else 0‖^2
    else 0)≤((E^9)⁻¹)^2*(N^2*R^2*L^3)
end
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace H1.ShortC2
end H1.ShortC2
namespace H1AWu
end H1AWu
namespace H1Head
end H1Head
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1Head.Pascadi.Additive
end H1Head.Pascadi.Additive
namespace H1Head.Pascadi.LevelTrace
end H1Head.Pascadi.LevelTrace
namespace H1Head.Pascadi.W5.Third.Scale
end H1Head.Pascadi.W5.Third.Scale
namespace H1Head.Pascadi.WattReturn
end H1Head.Pascadi.WattReturn
namespace H1Head.Pascadi.WattSeedInput.Iteration
end H1Head.Pascadi.WattSeedInput.Iteration
namespace H1Head.Spectrum
end H1Head.Spectrum
namespace H1Joint.Mark.Direct.Rebate
end H1Joint.Mark.Direct.Rebate
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Spectrum
end H1Spectrum
namespace H1Tail
end H1Tail
namespace H1Tail.FiniteGain
end H1Tail.FiniteGain
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.Front
end H1Tail.Flow.Front
namespace H1Tail.Flow.Front.Tariff
end H1Tail.Flow.Front.Tariff
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
namespace H1Tail.Flow.PrimeBox.Two
end H1Tail.Flow.PrimeBox.Two
namespace H1Tail.Flow.PrimeBox.Two.Double
end H1Tail.Flow.PrimeBox.Two.Double
namespace H1Tail.Flow.PrimeBox.Two.Sift
end H1Tail.Flow.PrimeBox.Two.Sift
namespace H1Tail.Sparse.Cost
end H1Tail.Sparse.Cost
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.TypeIII.FreePair
end H1Tail.TypeIII.FreePair
namespace H1Tail.TypeIII.Unmarked
end H1Tail.TypeIII.Unmarked
namespace H1Tail.WuGrid.Fixed
end H1Tail.WuGrid.Fixed
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace TwinH2
end TwinH2
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.CharacterBilinear
end TwinH2.CharacterBilinear
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.MaynardW4
end TwinH2.MaynardW4
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k
theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]
theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)
theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp
private noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹
private theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)
private noncomputable def reciprocalTau (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := (fouvryTau k n : ℝ) / n
  map_zero' := by simp
private theorem reciprocalTau_succ (k : ℕ) :
    reciprocalTau (k + 1) = reciprocalTau k * reciprocalTau 1 := by
  ext n
  change (fouvryTau (k + 1) n : ℝ) / n = _
  rw [show fouvryTau (k + 1) = fouvryTau k * fouvryTau 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one, pow_succ]]
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq : (n : ℝ) = (d.1 : ℝ) * d.2 := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((fouvryTau k d.1 * fouvryTau 1 d.2 : ℕ) : ℝ) / n =
    ((fouvryTau k d.1 : ℝ) / d.1) * ((fouvryTau 1 d.2 : ℝ) / d.2)
  rw [heq, Nat.cast_mul, div_mul_div_comm]
private theorem sum_reciprocalTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, reciprocalTau k n) ≤ reciprocalSum N ^ k := by
  induction k with
  | zero =>
    simp only [reciprocalTau, fouvryTau, pow_zero, ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [reciprocalTau_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N, reciprocalTau k d.1 * reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((fouvryTau k d.1 : ℝ) / d.1) *
              ((fouvryTau 1 d.2 : ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N, reciprocalTau k d) * reciprocalSum N := by
        rw [sum_product, reciprocalSum, sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((fouvryTau 1 e : ℝ) / e) = _ * (e : ℝ)⁻¹
        rw [fouvryTau_order_one (mem_Ioc.mp he).1.ne', Nat.cast_one, one_div]
      _ ≤ reciprocalSum N ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg _)
theorem sum_fouvryTau_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- H1APascadiW6 -/
section
open Finset
open scoped ComplexConjugate
namespace H1Head.Pascadi
noncomputable section
abbrev W6Index := (ℕ × ℕ) × (ℤ × ℤ) × ℤ
def w6IndexFrequency (i : W6Index) : ℤ :=
  i.2.1.1 * (i.1.1 : ℤ) - i.2.1.2 * (i.1.2 : ℤ)
def w6OuterSupport (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ) : Finset W6Index :=
  ((S ×ˢ S) ×ˢ ((H ×ˢ H) ×ˢ F)).filter fun i =>
    (i.1.1*i.1.2).Coprime a.natAbs ∧ w6IndexFrequency i ≠ 0
end
end H1Head.Pascadi
end
/- H1ADivisorEnvelope -/
section
open Finset Real
namespace H1Head
private theorem succ_le_geometric_mul {b : ℝ} (hb : 1 < b) (e : ℕ) :
    (e : ℝ) + 1 ≤ (1 - b⁻¹)⁻¹ * b^e := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hc0 : 0 < b⁻¹ := inv_pos.mpr hb0
  have hc1 : b⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ hb0, one_mul]
    exact hb
  have hsum : (∑ j ∈ range (e + 1), (b⁻¹)^j) ≤ (1 - b⁻¹)⁻¹ := by
    calc
      _ ≤ 1 / (1 - b⁻¹) := by
        rw [le_div_iff₀ (sub_pos.mpr hc1), geom_sum_mul_neg]
        exact sub_le_self _ (pow_nonneg hc0.le _)
      _ = _ := one_div _
  have hfirst : ((e : ℝ) + 1) * (b⁻¹)^e ≤ ∑ j ∈ range (e + 1), (b⁻¹)^j := by
    calc
      _ = ∑ _j ∈ range (e + 1), (b⁻¹)^e := by
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        exact pow_le_pow_of_le_one hc0.le hc1.le (Nat.le_of_lt_succ (mem_range.mp hj))
  calc
    _ = (((e : ℝ) + 1) * (b⁻¹)^e) * b^e := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hfirst.trans hsum) (pow_nonneg hb0.le _)
theorem divisorCard_powerEnvelope (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^η := by
  let b : ℝ := (2 : ℝ)^η
  have hb : 1 < b := one_lt_rpow (by norm_num) hη
  let P : ℕ := ⌈(2 : ℝ)^η⁻¹⌉₊
  let K : ℝ := (1-b⁻¹)⁻¹
  have hbinv : b⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ (zero_lt_one.trans hb), one_mul]
    exact hb
  have hK : 1 ≤ K := by
    unfold K
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hbinv), one_mul]
    exact sub_le_self _ (inv_nonneg.mpr (zero_lt_one.trans hb).le)
  refine ⟨K^P, one_le_pow₀ hK, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [zero_rpow hη.ne']
  have hlarge (p : ℕ) (hp : P ≤ p) : (2 : ℝ) ≤ (p : ℝ)^η := by
    have hp' : (2 : ℝ)^η⁻¹ ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hp)
    have h := rpow_le_rpow (rpow_nonneg (by norm_num) _) hp' hη.le
    rwa [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ hη.ne', rpow_one] at h
  have htwo (e : ℕ) : (e : ℝ) + 1 ≤ (2 : ℝ)^e := by
    induction e with
    | zero => norm_num
    | succ e ih =>
      push_cast
      rw [pow_succ]
      linarith
  let κ (p : ℕ) : ℝ := if p < P then K else 1
  have hκ (p : ℕ) : 0 ≤ κ p := by
    by_cases hp : p < P <;> simp [κ, hp, zero_le_one.trans hK]
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤ κ p * ((p : ℝ)^η)^(n.factorization p) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < P
    · rw [show κ p = K by simp [κ, hsmall]]
      apply (succ_le_geometric_mul hb (n.factorization p)).trans
      have hbp : b ≤ (p : ℝ)^η := rpow_le_rpow (by norm_num) hp2 hη.le
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_lt_one.trans hb).le hbp _) (zero_le_one.trans hK)
    · rw [show κ p = 1 by simp [κ, hsmall], one_mul]
      exact (htwo _).trans (pow_le_pow_left₀ (by norm_num) (hlarge p (le_of_not_gt hsmall)) _)
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℝ)^η)^(n.factorization p)) = (n : ℝ)^η := by
    have hnprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    have hnprodReal : (∏ p ∈ n.primeFactors, (p : ℝ)^n.factorization p) = (n : ℝ) := by
      exact_mod_cast hnprod
    calc
      _ = ∏ p ∈ n.primeFactors, ((p : ℝ)^n.factorization p)^η := by
        apply prod_congr rfl
        intro p _
        rw [← rpow_mul_natCast (Nat.cast_nonneg p), mul_comm,
          rpow_natCast_mul (Nat.cast_nonneg p)]
      _ = _ := by
        rw [finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) η, hnprodReal]
  have hκprod : (∏ p ∈ n.primeFactors, κ p) ≤ K^P := by
    have hsub : (n.primeFactors.filter (· < P)) ⊆ range P := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp hp).2
    have hcard := card_le_card hsub
    unfold κ
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hK (by simpa using hcard)
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      exact_mod_cast Nat.card_divisors hn
    _ ≤ ∏ p ∈ n.primeFactors, (κ p * ((p : ℝ)^η)^(n.factorization p)) := by
      exact prod_le_prod (fun p _ => by positivity) hfac
    _ = _ * (n : ℝ)^η := by rw [prod_mul_distrib, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hκprod (rpow_nonneg (Nat.cast_nonneg n) _)
end H1Head
end
/- H1S1ComplementaryDyadic -/
section
open Finset Real
namespace H1.ShortC2
noncomputable section
theorem one_add_log_le_power {η x : ℝ} (hη : 0 < η) (hx : 1 ≤ x) :
    1+log x ≤ (1+η⁻¹)*x^η := by
  rw [add_mul,one_mul,← div_eq_inv_mul]
  exact add_le_add (one_le_rpow hx hη.le) (log_le_rpow_div (zero_le_one.trans hx) hη)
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
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_le_one (x : ℝ) : dyadicCutoff x ≤ 1 :=
  dyadicBump.le_one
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
def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (scaledDyadicCutoff M) :=
  dyadicCutoff_contDiff.comp (contDiff_id.div_const M)
theorem scaledDyadicCutoff_tsupport_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : x / M ∈ tsupport dyadicCutoff :=
    subset_closure (show x / M ∈ Function.support dyadicCutoff from hx)
  obtain ⟨h₁, h₂⟩ := dyadicCutoff_tsupport_subset hx'
  constructor
  · have := (le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂
theorem scaledDyadicCutoff_hasCompactSupport {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (scaledDyadicCutoff M) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (scaledDyadicCutoff_tsupport_subset hM)
def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
@[simp]
theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl
def scaledDyadicCutoffSchwartz (M : ℝ) (hM : 0 < M) : 𝓢(ℝ, ℂ) :=
  ((scaledDyadicCutoff_hasCompactSupport hM).comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (scaledDyadicCutoff_contDiff M))
theorem scaledDyadicCutoff_fourier {M : ℝ} (hM : 0 < M) (w : ℝ) :
    𝓕 (fun x ↦ (scaledDyadicCutoff M x : ℂ)) w =
      M • (𝓕 dyadicCutoffSchwartz) (M * w) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
  have hphase (x : ℝ) : x / M * (M * w) = x * w := by
    field_simp
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(x / M * (M * w))) •
        dyadicCutoffSchwartz (x / M) := by
      simp only [hphase, dyadicCutoffSchwartz_apply, scaledDyadicCutoff]
    _ = |M| • ∫ x : ℝ, Real.fourierChar (-(x * (M * w))) •
        dyadicCutoffSchwartz x :=
      MeasureTheory.Measure.integral_comp_div
        (fun x : ℝ ↦ Real.fourierChar (-(x * (M * w))) • dyadicCutoffSchwartz x) M
    _ = _ := by rw [abs_of_pos hM]
theorem schwartz_norm_le_rapidDecay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ k := by
  let B : ℝ := 2 ^ k *
    (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by linarith, fun x ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have h := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  change (1 + |x|) ^ k * ‖f x‖ ≤ B at h
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoffSchwartz_apply (M : ℝ) (hM : 0 < M) (x : ℝ) :
    scaledDyadicCutoffSchwartz M hM x = (scaledDyadicCutoff M x : ℂ) := rfl
theorem scaledDyadicCutoff_poisson_rescaled {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) =
      ∑' h : ℤ, (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
        fourier h (b / D : UnitAddCircle) := by
  have hMD : 0 < M / D := div_pos hM hD
  have hscale (z : ℤ) :
      (b / D + (z : ℝ)) / (M / D) = (b + D * z) / M := by
    field_simp
  convert (scaledDyadicCutoffSchwartz (M / D) hMD).tsum_eq_tsum_fourier (b / D)
      using 1
  · apply tsum_congr
    intro z
    simp only [scaledDyadicCutoffSchwartz_apply, scaledDyadicCutoff, hscale]
  · apply tsum_congr
    intro h
    rw [SchwartzMap.fourier_coe]
    exact congrArg (fun v : ℂ ↦ v * fourier h (b / D : UnitAddCircle))
      (scaledDyadicCutoff_fourier hMD h).symm
theorem poisson_decay_step {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t / (1 + t * (n + 1)) ^ 2 ≤
      1 / (1 + t * n) - 1 / (1 + t * (n + 1)) := by
  have hA : 0 < 1 + t * (n : ℝ) := by positivity
  have hB : 0 < 1 + t * ((n : ℝ) + 1) := by positivity
  calc
    _ ≤ t / ((1 + t * n) * (1 + t * (n + 1))) := by
      apply div_le_div_of_nonneg_left ht.le (mul_pos hA hB)
      nlinarith
    _ = _ := by field_simp; ring
theorem poisson_decay_sum_range_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Finset.range N, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (1 / (1 + t * (n : ℝ)) - 1 / (1 + t * ((n : ℝ) + 1))) :=
      Finset.sum_le_sum (fun n _ ↦ poisson_decay_step ht n)
    _ = 1 - 1 / (1 + t * (N : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, div_one]
        using Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (1 + t * (n : ℝ))) N
    _ ≤ 1 := sub_le_self _ (by positivity)
theorem poisson_decay_summable_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
theorem poisson_decay_tsum_nat_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2
theorem poissonNonzeroDecay_summable_tsum_le {t : ℝ} (ht : 0 < t) :
    Summable (poissonNonzeroDecay t) ∧ (∑' h : ℤ, poissonNonzeroDecay t h) ≤ 2 := by
  let a : ℕ → ℝ := fun n ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2
  have ha : Summable a := poisson_decay_summable_nat ht
  have hbound : (∑' n : ℕ, a n) ≤ 1 := poisson_decay_tsum_nat_le ht
  have hnat (n : ℕ) : poissonNonzeroDecay t ((n : ℤ) + 1) = a n := by
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [poissonNonzeroDecay, hn, abs_mul, abs_of_pos ht,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), a]
  have hneg (n : ℕ) : poissonNonzeroDecay t (-((n : ℤ) + 1)) = a n := by
    simpa only [poissonNonzeroDecay, neg_eq_zero, Int.cast_neg, mul_neg, abs_neg]
      using hnat n
  have hpos : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (n : ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
  have hminus : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (-((n : ℤ) + 1))) := by
    simpa only [hneg] using ha
  refine ⟨hpos.of_nat_of_neg_add_one hminus, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hminus, tsum_eq_zero_add']
  · simp only [Nat.cast_zero, show poissonNonzeroDecay t 0 = 0 from rfl,
      zero_add, Nat.cast_add, Nat.cast_one, hnat, hneg]
    linarith
  · simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
def dyadicCutoffPoissonRemainder (t x : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x : UnitAddCircle)
theorem dyadicCutoffPoissonRemainder_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) ∧
        ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) 2
  refine ⟨2 * C, by positivity, fun t ht x ↦ ?_⟩
  obtain ⟨hmajor, hsum⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) :
      ‖dyadicCutoffPoissonRemainder t x h‖ ≤ C * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, hh]
    · simp only [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, if_neg hh,
        norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one]
      calc
        _ ≤ t * (C / (1 + |t * h|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = _ := by ring
  have hnorm : Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) :=
    (hmajor.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  refine ⟨hnorm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, C * poissonNonzeroDecay t h :=
      hnorm.tsum_le_tsum hpoint (hmajor.mul_left C)
    _ = C * ∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum hC.le
    _ = 2 * C := by ring
theorem scaledDyadicCutoff_poisson_mainTerm {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
        (M / D) • (𝓕 dyadicCutoffSchwartz) 0 =
      ∑' h : ℤ, dyadicCutoffPoissonRemainder (M / D) (b / D) h := by
  obtain ⟨C, _, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  have hr := (hbound (M / D) (div_pos hM hD) (b / D)).1.of_norm
  let f : ℤ → ℂ := fun h ↦
    (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
      fourier h (b / D : UnitAddCircle)
  have hs : Summable (Function.update f 0 0) := by
    apply hr.congr
    intro h
    by_cases hh : h = 0 <;>
      simp [f, dyadicCutoffPoissonRemainder, hh]
  have heq := Summable.tsum_eq_add_tsum_ite' (f := f) 0 hs
  rw [scaledDyadicCutoff_poisson_rescaled hM hD]
  change (∑' h : ℤ, f h) - _ = _
  rw [heq]
  simp only [f, Int.cast_zero, mul_zero, fourier_zero, mul_one,
    add_sub_cancel_left, dyadicCutoffPoissonRemainder]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)
theorem scaledDyadicCutoff_mem_natSupport {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0) : m ∈ dyadicCutoffNatSupport M := by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3 * M))
theorem scaledDyadicCutoff_finset_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S)
    {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ S, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) := by
  classical
  let f : ℕ → ℂ := fun m ↦
    if Int.ModEq q (m : ℤ) a then (scaledDyadicCutoff M m : ℂ) else 0
  let g : ℤ → ℂ := fun z ↦ (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ)
  have hnonneg (z : Function.support g) : 0 ≤ a + (q : ℤ) * z.val := by
    have hz : scaledDyadicCutoff M ((a : ℝ) + q * z.val) ≠ 0 := by
      simpa only [g, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using z.property
    have hp := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hz).1
    have hp' : (0 : ℝ) ≤ a + (q : ℝ) * z.val := by linarith
    exact_mod_cast hp'
  let i : Function.support g → ℕ := fun z ↦ (a + (q : ℤ) * z.val).toNat
  have hcast (z : Function.support g) : (i z : ℤ) = a + (q : ℤ) * z.val :=
    Int.toNat_of_nonneg (hnonneg z)
  have hi : Function.Injective i := by
    intro z z' h
    have he := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    rw [hcast, hcast] at he
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_left_cancel he)
  have hf : Function.support f ⊆ Set.range i := by
    intro m hm
    have hm' : Int.ModEq q (m : ℤ) a ∧ scaledDyadicCutoff M m ≠ 0 := by
      simpa only [f, Function.mem_support, ne_eq, ite_eq_right_iff,
        Complex.ofReal_eq_zero, Classical.not_imp] using hm
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hm'.1.symm
    have he : a + (q : ℤ) * z = m := by linarith
    have heR : (a : ℝ) + (q : ℝ) * z = m := by exact_mod_cast he
    have hg : z ∈ Function.support g := by
      simpa only [Function.mem_support, g, heR, ne_eq, Complex.ofReal_eq_zero] using hm'.2
    refine ⟨⟨z, hg⟩, ?_⟩
    simp only [i, he, Int.toNat_natCast]
  have hfg (z : Function.support g) : f (i z) = g z := by
    have hc : Int.ModEq q (i z : ℤ) a := by
      rw [hcast]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val, by ring⟩
    have hr : (i z : ℝ) = (a : ℝ) + (q : ℝ) * z.val := by
      exact_mod_cast hcast z
    simp only [f, hc, if_pos, hr, g]
  calc
    _ = ∑' m : ℕ, f m := by
      symm
      apply tsum_eq_sum
      intro m hm
      have hw : scaledDyadicCutoff M m = 0 := by
        by_contra hw
        exact hm (hS m hw)
      simp [f, hw]
    _ = _ := tsum_eq_tsum_of_ne_zero_bij i hi hf hfg
theorem scaledDyadicCutoff_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) :=
  scaledDyadicCutoff_finset_progression_eq_tsum hM _
    (scaledDyadicCutoff_mem_natSupport hM) hq a
def dyadicCutoffMass : ℝ := ((𝓕 dyadicCutoffSchwartz) 0).re
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1S1RealRadialTest -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
namespace H1.ShortC2
noncomputable section
structure RealRadialTest (a : ℝ) where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ 1 toFun
  zero_below : ∀ u < a, toFun u = 0
  zero_above : ∃ b, ∀ u > b, toFun u = 0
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
theorem swapAbelRatio_zero {w : ℝ} (hw : w ∉ Icc (2:ℝ) 3) : swapAbelRatio w = 0 := by
  simp only [swapAbelRatio,swapAbelRatio_window_zero hw,mul_zero]
end
end H1.ShortC2
end
/- H1S1SwappedSliceSupport -/
section
open Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def swappedSliceReference : RealRadialTest (1/4096:ℝ) :=
  ⟨swapAbelRatio,swapAbelRatio_smooth.of_le (by simp),fun u hu => swapAbelRatio_zero (fun h => by linarith only [hu,h.1]),
    ⟨3,fun u hu => swapAbelRatio_zero (fun h => hu.not_ge h.2)⟩⟩
end
end H1.ShortC2
end
/- H1FrontWattProductMass -/
section
section
open Finset MeasureTheory Real H1Spectrum H1.ShortC2
open scoped ComplexConjugate
namespace H1Head.Pascadi
noncomputable section
def wattReferenceDiagonal : ℝ :=
  ‖∫ u in Set.Ioi (0:ℝ), ((swappedSliceReference.toFun u*swappedSliceReference.toFun u/u^2:ℝ):ℂ)‖
end
end H1Head.Pascadi
end
end
/- H1FrontWattCanonicalSeed -/
section
open Finset Real H1.ShortC2 H1Spectrum
open scoped ComplexConjugate ContDiff
namespace H1Head.Pascadi
noncomputable section
def wattRadialRatio (A B t s : ℝ) :=
  2*sqrt (64*4096*(B*s)/(A*t))*4096*(B*s)
end
end H1Head.Pascadi
open Real
end
/- H1AddThinSeedReturn -/
section
section
noncomputable section
open Finset Real H1.ShortC2 H1Spectrum
open scoped ComplexConjugate ContDiff InnerProductSpace
namespace H1Head.Pascadi.WattSeedInput.Iteration
variable {P V J T R D L : ℝ} {j : ℕ} {I : Finset ℤ} {α : ℤ → ℂ}
def factor : ℝ := max 2 (2*(2*sqrt (2*64/(1/4096:ℝ))/(1/4096)))
theorem factor_ge : 2 ≤ factor := le_max_left _ _
end H1Head.Pascadi.WattSeedInput.Iteration
end
end
end
/- H1S1CompletedPoissonScales -/
section
open Real Set H1Spectrum
namespace H1.ShortC2
noncomputable section
def completedPoissonScale (C M N R : ℝ) : ℝ := sqrt (M*N/R)/C
end
end H1.ShortC2
end
/- H1AddThinWattReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology
namespace H1Head.Pascadi.WattReturn
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def tailLength (P N R : ℝ) := sqrt (2*N*(2*P)/R)
end H1Head.Pascadi.WattReturn
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology
namespace H1Head.Pascadi.WattReturn
open WattSeedInput.Iteration
structure Frame where
  P : ℝ
  R : ℝ
  N : ℝ
  C : ℝ
  Z : ℝ
  W : ℝ
  V : ℝ
  H : ℝ
  A : ℝ
def Frame.X (d : Frame) := completedPoissonScale d.C d.P d.N d.R
def Frame.loss (d : Frame) (η : ℝ) :=
  d.A^η*d.X*sqrt (tailLength d.P d.N d.R)
end H1Head.Pascadi.WattReturn
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology
namespace H1Head.Pascadi.WattReturn
variable {S : Finset ℕ} {s L U : ℕ}
variable {a : ℤ} {P : Finset W6Index} {H : Finset ℤ}
def energyPrice (S : Finset ℕ) (H : Finset ℤ) (width L U : ℕ) (D E : ℝ) :=
  D*((S.card:ℝ)*((width:ℝ)/L*(E*U)+S.card)*(H.card:ℝ)^2)
end H1Head.Pascadi.WattReturn
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology
namespace H1Head.Pascadi.WattReturn
open WattSeedInput.Iteration
structure Marks where
  S : Finset ℕ
  H : Finset ℤ
  L : ℕ
  U : ℕ
  lower : ℤ
  width : ℕ
structure Marks.Valid (m : Marks) : Prop where
  pos : 0 < m.L
  range : ∀ t ∈ m.S, m.L ≤ t ∧ t ≤ m.U
  interval : ∀ h ∈ m.H, m.lower ≤ h ∧ h ≤ m.lower+m.width
def Marks.size (m : Marks) := (m.S.card:ℝ)^2*(m.H.card:ℝ)^2
def Marks.energy (m : Marks) (D : ℝ) := energyPrice m.S m.H m.width m.L m.U D D
end H1Head.Pascadi.WattReturn
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology
namespace H1Head.Pascadi.WattReturn
open WattSeedInput.Iteration
def depth (d : Frame) := Nat.log 2 ⌊d.N⌋₊+1
end H1Head.Pascadi.WattReturn
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology
namespace H1Head.Pascadi.WattReturn
open WattSeedInput.Iteration
def Frame.upper (d : Frame) := { d with R := 2*d.R, Z := 2*d.Z }
end H1Head.Pascadi.WattReturn
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology
namespace H1Head.Pascadi.WattReturn
open WattSeedInput.Iteration
def four {M : Type*} [Add M] (f : Bool → Bool → M) :=
  (f true true+f false true)+(f true false+f false false)
end H1Head.Pascadi.WattReturn
end
end
end
/- H1AddThinReferenceReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
variable {r : ℕ} [NeZero r] {s : ℕ} {A B : ℤ} {I J : ℕ}
  {H : Finset ℤ} {w : ℤ × ℤ → ℂ} {F : ℤ → ℤ → ℂ}
def axis (A : ℤ) (I : ℕ) := Ico A (A+I)
end H1Head.Pascadi.Additive
end
end
end
/- H1AddThinSignsReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
def envelope (a U : ℕ) (N Y D B : ℝ) : ℝ := D*B*(8*N^2/a+2^28*a*Y*N*U)
end H1Head.Pascadi.Additive
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
variable {g s t L U r I : ℕ} {V G : ℝ}
def logs (U : ℕ) := 1+log (U:ℝ)
def allowance (I L U : ℕ) (G : ℝ) := 16*G^2*(logs U)^2*(1+(I:ℝ)/L)
end H1Head.Pascadi.Additive
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
def price (M K : ℝ) (a I L U H : ℕ) (N Y G D B : ℝ) :=
  M^2*((U:ℝ)^2*(I*H:ℝ)*wattReferenceDiagonal +
    K*allowance I L U G*envelope a U N Y D B)
end H1Head.Pascadi.Additive
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
structure Family where
  a : ℕ
  L : ℕ
  U : ℕ
  A : ℤ
  I : ℕ
  H : Finset ℤ
  N : ℝ
  Y : ℝ
  G : ℝ
  D : ℝ
  B : ℝ
def Family.price (e : Family) (M K : ℝ) :=
  Additive.price M K e.a e.I e.L e.U e.H.card e.N e.Y e.G e.D e.B
structure Family.Valid (e : Family) : Prop where
  shift : 0 < e.a
  left : 0 < e.L
  large : 2*(e.a*e.a) ≤ e.L
  size : 0 < e.N
  height : 1 ≤ e.Y
  divisors : 0 ≤ e.D
  log : 0 ≤ e.B
end H1Head.Pascadi.Additive
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
def Family.total (e : Family) (S : Finset ℕ) (M K E : ℝ) :=
  e.price M K*((S.card:ℝ)*((e.I:ℝ)/e.L*(E*e.U)+S.card))
end H1Head.Pascadi.Additive
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
open scoped Classical
structure Box (e : Family) (S : Finset ℕ) (N T X : ℝ) : Prop where
  valid : e.Valid
  marks : ∀ s ∈ S, e.L ≤ s ∧ s ≤ e.U
  axis_eq : axis e.A e.I = e.H
  pos : 0 < N
  reach : 2*N ≤ e.N
  small : 2*N ≤ T*(e.L:ℝ)^2
  one : 1 ≤ X
  top : (e.U:ℝ) ≤ X
  cut : (8388608*(e.Y*e.N))^2 ≤ X
  log : 1+Real.log X ≤ e.B
  div : ∀ z : ℕ, (z:ℝ) ≤ X → (z.divisors.card:ℝ) ≤ e.D
end H1Head.Pascadi.Additive
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
open scoped Classical
structure Sizes (e : Family) (N C : ℝ) : Prop where
  pos : 0 < e.I
  nonneg : 0 ≤ C
  origin : |((e.A:ℝ)-e.I)/e.I| ≤ C
  comparable : (e.U:ℝ) ≤ C*e.L
  height : 2*N ≤ C*((e.a:ℝ)*e.L*e.I)
end H1Head.Pascadi.Additive
end
end
end
/- H1AddThinPairsReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open scoped InnerProductSpace ContDiff ComplexConjugate
namespace H1Head.Pascadi.WattReturn
open H1Head.Pascadi.Additive WattSeedInput.Iteration
def coupledCost (P R N T D E : ℝ) :=
  sqrt (2*R*T*(1+P/R)*(1+N/R)*D)+sqrt ((R+P)*T*E)
end H1Head.Pascadi.WattReturn
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
open WattReturn
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {D : Set V}
def Family.spectral (e : Additive.Family) (S : Finset ℕ) (Z M K : ℝ) :=
  sqrt (Z/e.Y)*(e.D*e.total S M K e.D)
end H1Head.Pascadi.Additive
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
open WattReturn
structure Constants where
  M : Bool → ℝ
  K : Bool → ℝ
  G : ℝ
  pos : ∀ σ, 0 < M σ
  nonneg : ∀ σ, 0 ≤ K σ
  grid : 0 ≤ G
def Constants.amount (c : Constants) (e : Additive.Family) (S : Finset ℕ) (Z : ℝ) :=
  max (e.spectral S (2*Z) (c.M true) (c.K true)) (e.spectral S (2*Z) (c.M false) (c.K false))
end H1Head.Pascadi.Additive
end
end
end
/- H1AddThinSmoothReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
def wave (x : ℝ) : ℂ := fourierChar x
def linear (t : ℝ) (n : ℤ) := wave (t*n)
end H1Head.Pascadi.Additive
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
def phaseCost (C ξ : ℝ) := 1+4*π*(|ξ| *(1+C))
end H1Head.Pascadi.Additive
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
def heightSample (ψ : ℝ → ℂ) (H : ℝ) (i : ℤ) := ψ ((i:ℝ)/H)
def heightTwist (ψ : ℝ → ℂ) (H θ : ℝ) (i : ℤ) := heightSample ψ H i*linear θ i
end H1Head.Pascadi.Additive
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def indices (n R : ℕ) := Icc (-((n*R:ℕ):ℤ)) ((n*R:ℕ):ℤ)
theorem indices_iff {n R : ℕ} {k : ℤ} : k ∈ indices n R ↔ k.natAbs ≤ n*R := by
  rw [indices,mem_Icc]
  omega
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c : ℕ} [NeZero c]
def reciprocal (a f b : ℤ) (S : Finset ℕ) (H : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (c : ℕ) [NeZero c] :=
  ∑ s ∈ S, ∑ i ∈ H, if s.Coprime a.natAbs ∧ c.Coprime s then
    conj (w s)*v i*ZMod.stdAddChar ((a:ZMod c)*(i:ZMod c)*(f:ZMod c)*((b:ZMod c)*(s:ZMod c))⁻¹) else 0
end H1Head.Pascadi.W5
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def width (i : ℕ) := (5/4:ℝ)^i
theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity
theorem width_one (i : ℕ) : 1 ≤ width i := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5/4)
theorem width_succ (i : ℕ) : width (i+1) = width i*(5/4) := pow_succ _ _
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
structure Cover (X : ℝ) (N : ℕ) : Prop where
  low : 1 ≤ X
  high : X ≤ 4/5*width N
  before : ∀ i ∈ range N, 4/5*width i < X
theorem exists_cover {X : ℝ} (hx : 1 ≤ X) : ∃ N, Cover X N := by
  have h : ∃ i : ℕ, X ≤ 4/5*width i := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (5/4*X) (by norm_num : (1:ℝ) < 5/4)
    exact ⟨i,by unfold width; linarith only [hi]⟩
  classical
  exact ⟨Nat.find h,hx,Nat.find_spec h,fun i hi => lt_of_not_ge (Nat.find_min h (mem_range.mp hi))⟩
theorem Cover.count {X : ℝ} {N : ℕ} (c : Cover X N) :
    (N:ℝ) ≤ 1+log (5/4*X)/log (5/4) := by
  have hl : 0 < log (5/4:ℝ) := log_pos (by norm_num)
  cases N with
  | zero =>
    have hh := log_nonneg (show (1:ℝ) ≤ 5/4*X by linarith only [c.low])
    rw [Nat.cast_zero]
    positivity
  | succ N =>
    have hh : width N ≤ 5/4*X := by linarith only [c.before N (mem_range.mpr (Nat.lt_succ_self _))]
    have ht := Real.log_le_log (width_pos N) hh
    rw [width,Real.log_pow] at ht
    rw [Nat.cast_succ,add_comm (N:ℝ)]
    exact add_le_add le_rfl ((le_div_iff₀ hl).mpr ht)
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def overhead (n : ℕ) := (1+2*(3*((n:ℝ)+1)))^(2*n)
end H1Head.Pascadi.W5
end
end
end
/- H1AddThinFourthReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def center (θ : ℝ) := θ-(round θ:ℝ)
end H1Head.Pascadi.W5
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
open WattReturn WattSeedInput.Iteration
structure Fees where
  L : ℝ
  free : Constants
  smooth : Constants
  M₁ : ℝ
  C₁ : ℝ
  M₂ : Bool → ℝ
  C₂ : Bool → ℝ
  J : ℕ
  pos : 0 ≤ L
  free_zero : free.G = 0
  smooth_zero : smooth.G = 0
  first : 1 ≤ M₁ ∧ 0 ≤ C₁
  second : ∀ τ, 1 ≤ M₂ τ ∧ 0 ≤ C₂ τ
structure Method where
  T₀ : ℝ
  C₀ : ℝ
  Y : ℝ
  ε : ℝ
  k : ℕ
  l : ℕ
  n : ℕ
  h : ℕ
  range : 0 ≤ T₀
  small : 0 < ε
  unit : ε ≤ 1
end H1Head.Pascadi.W5
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def before (a f : ℤ) (S : Finset ℕ) (H T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (c : ℕ) :=
  if hc : c = 0 then (0:ℝ) else
    letI : NeZero c := ⟨hc⟩
    ∑ b ∈ T, if IsUnit (b:ZMod c) then ‖reciprocal a f b S H w v c‖^2 else 0
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def fourth (a : ℤ) (S : Finset ℕ) (H T F : Finset ℤ) (Q : Finset ℕ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) (p : ℕ → ℤ → ℝ) :=
  ∑ c ∈ Q, ∑ f ∈ F, p c f*before a f S H T w v c
end H1Head.Pascadi.W5
end
end
end
/- H1AddThinUniformReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def band (W : ℝ) : Finset ℤ :=
  (indices 1 ⌊5/4*W⌋₊).filter fun f => W ≤ (f.natAbs:ℝ)
theorem mem_band {W : ℝ} (hw : 0 < W) (f : ℤ) :
    f ∈ band W ↔ (f.natAbs:ℝ) ∈ Set.Icc W (5/4*W) := by
  rw [band,mem_filter,indices_iff,one_mul,Nat.le_floor_iff (by positivity),Set.mem_Icc,and_comm]
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def OnBox (Q : Finset ℕ) (F : Finset ℤ) (C W : ℝ) : Prop :=
  (∀ c ∈ Q, (c:ℝ)/C ∈ Set.Icc (1:ℝ) 2) ∧ F ⊆ band W
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def period (r : ℕ) (B : ℝ) := 64*((r:ℝ)+1)*B
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def mainFee (S : Finset ℕ) (H : Finset ℤ) (M : ℕ) (C W : ℝ) :=
  32*W*((S.card:ℝ)*H.card*M*C + (S.card:ℝ)^2*H.card^2*M)
end H1Head.Pascadi.W5
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
structure Physical (Ψ : ℝ → ℂ) (m : WattReturn.Marks) (a : ℤ)
    (H : ℝ) (M : ℕ) : Prop where
  shift : a ≠ 0
  marks : ∀ s ∈ m.S, 0 < s
  scale : 0 < H
  unit : ∀ i ∈ m.H, ‖heightSample Ψ H i‖ ≤ 1
  outside : ∀ i ∉ m.H, heightSample Ψ H i = 0
  diagonal : ∀ s ∈ m.S, ∀ i ∈ m.H, (i.natAbs*s).divisors.card ≤ M
  det : ∀ y ∈ w6OuterSupport a m.S m.H {0}, (a*w6IndexFrequency y).natAbs.divisors.card ≤ M
def countLimit (B C : ℝ) := 1+log (1+C/B)/log (5/4)
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def boxPrice (m : WattReturn.Marks) (r M : ℕ) (B C C₀ W E : ℝ) :=
  (4:ℝ)^(r+1)*(2*period r B*mainFee m.S m.H M C W + countLimit B C₀*E)
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def divisorLog (W : ℝ) := 1+log (⌊5/4*W⌋₊:ℝ)
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def fourthPrice (m : WattReturn.Marks) (r M : ℕ) (B C W E : ℝ) :=
  4*(boxPrice m r M B C C W E*divisorLog W)
end H1Head.Pascadi.W5
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def peak (B C W : ℝ) := 5*C*W/(256*B)
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
open WattReturn H1Head.BFI
def enlarged (u : Frame) (P C : ℝ) := { u with P := P, C := C }
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
open WattReturn H1Head.BFI
def capLog (C R : ℝ) := (1+log (completedPoissonScale C 1 1 R)⁻¹)^2
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
open WattReturn H1Head.BFI
def upperMajor (u : Frame) (m : WattReturn.Marks) (P C T D E η : ℝ) :=
  capLog C u.R * coupledCost P u.R u.N T (2*u.R*m.energy D) E +
    |(enlarged u P C).loss η*(4*P*m.size)|
def upperTotal (u : Frame) (m : WattReturn.Marks) (P C T D E η : ℝ) :=
  (WattReturn.depth u:ℝ) * (upperMajor u m P C T D E η + upperMajor u.upper m P C T D E η)
end H1Head.Pascadi.W5
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
open WattReturn H1Head.BFI
structure Budget where
  R : ℝ
  N : ℝ
  X : ℝ
  Z : ℝ
def Budget.frame (q : Budget) (P C Z J U : ℝ) : Frame :=
  ⟨P,q.R,q.N,C,Z,U,2*q.R,J,q.X⟩
def Budget.cost (q : Budget) (m : WattReturn.Marks) (e : Additive.Family) (c : Constants)
    (P C L K η B : ℝ) :=
  K*B*upperTotal (q.frame P C q.Z 1 1) m P C (L*P) e.D (c.amount e m.S q.Z) η
variable {q : Budget} {j P₀ C₀ P C Z J U : ℝ} {e : Additive.Family}
def Budget.plain (q : Budget) (m : WattReturn.Marks) (e : Additive.Family)
    (p : Method) (b : Fees) (P C B : ℝ) :=
  4*q.cost m e b.free P C (b.M₁*q.X^p.ε*(e.D*4)) b.C₁ p.ε B
def Budget.smooth (q : Budget) (m : WattReturn.Marks) (e : Additive.Family)
    (p : Method) (b : Fees) (P C B : ℝ) (r : ℕ) :=
  overhead r * four (fun _ τ => q.cost m e b.smooth P C (b.M₂ τ*q.X^p.ε) (b.C₂ τ) p.ε B)
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
open WattReturn H1Head.BFI
structure Common (q : Budget) (p : Method) (b : Fees) (m : WattReturn.Marks)
    (e : Additive.Family) (a : ℤ) (B C W θ H : ℝ) : Prop where
  level : 1 < q.R
  second : 1 ≤ q.N
  height : 2*q.N ≤ q.X
  low : q.R ≤ (m.L:ℝ)^2
  high : (m.U:ℝ)^2 ≤ 4*q.R
  marks : m.Valid
  heights : ∀ i ∈ m.H, 2*(a.natAbs:ℝ)*i.natAbs*m.U ≤ q.N
  shift : a ≠ 0
  small : 5*W*q.N ≤ B*C*q.R
  tail : tailLength (peak B C W) q.N q.R ≤ q.X
  ceiling : 4*q.R ≤ q.X
  first : 2*peak B C W ≤ q.X
  box : Box e m.S q.N p.T₀ q.X
  sizes : Additive.Sizes e q.N p.C₀
  axis : e.H = m.H
  upper : m.U ≤ e.U
  match_shift : a.natAbs = e.a
  grid : b.L*(phaseCost p.C₀ (center θ*e.I))^2 ≤ e.G
  origin : (e.I:ℝ)/H ≤ p.Y
  reference : e.Y ≤ q.Z
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
open WattReturn H1Head.BFI
def Budget.bill (q : Budget) (m : WattReturn.Marks) (e : Additive.Family)
    (p : Method) (b : Fees) (B C W : ℝ) (r : ℕ) :=
  max (q.plain m e p b (peak B C W) C (2*period r B))
    (q.smooth m e p b (peak B C W) C (2*period r B) r)
end H1Head.Pascadi.W5
end
end
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
end AnalyticNumberTheory.Mertens
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWZeroMode -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem product_modEq_iff_of_coprime {q n : ℕ} (hn : n.Coprime q)
    {a b m : ℤ} (hb : Int.ModEq q (b * n) a) :
    Int.ModEq q (m * n) a ↔ Int.ModEq q m b := by
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  constructor
  · intro h
    have hm' : Int.ModEq q (m * n * v) m := by
      simpa only [mul_assoc, mul_one] using hv.mul_left m
    have hb' : Int.ModEq q (b * n * v) b := by
      simpa only [mul_assoc, mul_one] using hv.mul_left b
    exact hm'.symm.trans (((h.trans hb.symm).mul_right v).trans hb')
  · intro h
    exact (h.mul_right n).trans hb
theorem exists_product_crt_residue {q r n₁ n₂ : ℕ}
    (h₁ : n₁.Coprime q) (h₂ : n₂.Coprime r)
    (hc : Nat.ModEq (q.gcd r) n₁ n₂) (a : ℤ) :
    ∃ b : ℤ, Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m b := by
  let t := Nat.chineseRemainder' hc
  have htq : t.val.Coprime q := by
    change t.val.gcd q = 1
    rw [t.property.1.gcd_eq, h₁.gcd_eq_one]
  have htr : t.val.Coprime r := by
    change t.val.gcd r = 1
    rw [t.property.2.gcd_eq, h₂.gcd_eq_one]
  obtain ⟨v, hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b : ℤ := a * v
  have hb : Int.ModEq (q.lcm r) (b * t.val) a := by
    simpa only [b, mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul]
      using hv.mul_left a
  have hbq : Int.ModEq q (b * n₁) a :=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr : Int.ModEq r (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  refine ⟨b, hbq, hbr, fun m ↦ ?_⟩
  rw [product_modEq_iff_of_coprime h₁ hbq, product_modEq_iff_of_coprime h₂ hbr]
  simpa only [Int.lcm, Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := m) (b := b) (m := q) (n := r))
def productProgressionWeight (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ)
    (q r n₁ n₂ : ℕ) : ℝ :=
  ∑ m ∈ S, if Int.ModEq q ((m : ℤ) * n₁) a ∧
    Int.ModEq r ((m : ℤ) * n₂) a then w m else 0
def WCompatible (q r n₁ n₂ : ℕ) : Prop :=
  n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂
instance wCompatibleDecidable (q r n₁ n₂ : ℕ) : Decidable (WCompatible q r n₁ n₂) :=
  inferInstanceAs (Decidable (n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂))
def productCRTResidue (q r n₁ n₂ : ℕ) (a : ℤ) : ℤ :=
  if h : WCompatible q r n₁ n₂ then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 a)
  else 0
theorem productCRTResidue_spec {q r n₁ n₂ : ℕ} (a : ℤ)
    (hc : WCompatible q r n₁ n₂) :
    Int.ModEq q (productCRTResidue q r n₁ n₂ a * n₁) a ∧
      Int.ModEq r (productCRTResidue q r n₁ n₂ a * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m (productCRTResidue q r n₁ n₂ a) := by
  simpa only [productCRTResidue, dif_pos hc] using
    Classical.choose_spec (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 a)
theorem productProgressionWeight_eq_crt_progression
    (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ) {q r n₁ n₂ : ℕ}
    (hc : WCompatible q r n₁ n₂) :
    productProgressionWeight S w a q r n₁ n₂ =
      ∑ m ∈ S, if Int.ModEq (q.lcm r) (m : ℤ) (productCRTResidue q r n₁ n₂ a)
        then w m else 0 := by
  unfold productProgressionWeight
  simp_rw [(productCRTResidue_spec a hc).2.2]
theorem scaledDyadicCutoff_progression_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (b : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M,
      if Int.ModEq q (m : ℤ) b then scaledDyadicCutoff M m else 0) =
        (M / q) * dyadicCutoffMass +
          (∑' h : ℤ, dyadicCutoffPoissonRemainder (M / q) ((b : ℝ) / q) h).re := by
  have he := congrArg Complex.re
    (scaledDyadicCutoff_poisson_mainTerm (D := (q : ℝ)) hM
      (by exact_mod_cast hq) (b : ℝ))
  rw [← scaledDyadicCutoff_progression_eq_tsum hM hq b] at he
  simp only [Complex.sub_re, Complex.re_sum, apply_ite, Complex.ofReal_re,
    Complex.zero_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
def wPoissonFrequency (M : ℝ) (a : ℤ) (q r n₁ n₂ : ℕ) (h : ℤ) : ℂ :=
  dyadicCutoffPoissonRemainder (M / (q.lcm r))
    ((productCRTResidue q r n₁ n₂ a : ℝ) / (q.lcm r)) h
theorem productProgressionWeight_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) (a : ℤ) {q r n₁ n₂ : ℕ}
    (hq : q ≠ 0) (hr : r ≠ 0) (hc : WCompatible q r n₁ n₂) :
    productProgressionWeight (dyadicCutoffNatSupport M)
        (fun m ↦ scaledDyadicCutoff M m) a q r n₁ n₂ =
      (M / (q.lcm r)) * dyadicCutoffMass +
        (∑' h : ℤ, wPoissonFrequency M a q r n₁ n₂ h).re := by
  rw [productProgressionWeight_eq_crt_progression _ _ a hc]
  exact scaledDyadicCutoff_progression_eq_main_add_fourier hM
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq hr)) _
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H2SplitBFIBoxSum -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
abbrev BoxKernel := ℕ → ℕ → ℕ → ℕ → ℕ → ℂ
def bfiCellSum (P U V : Finset ℕ) (F : BoxKernel) : ℂ :=
  ∑ r ∈ V, ∑ i ∈ U, ∑ j ∈ U, ∑ p ∈ P, ∑ n ∈ P, F r i j p n
end TwinH2.Linnik
end
end
/- H1CFourierTruncation -/
section
noncomputable section
open Finset TwinH2.BFISection8 TwinH2.Linnik TwinH2.MaynardW4
open scoped BigOperators FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private def weightedDyadicMode (t : ℝ) (φ : ℤ → ℂ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else (t • (𝓕 dyadicCutoffSchwartz) (t*h)) * φ h
private theorem weightedDyadic_truncation (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ (φ : ℤ → ℂ), (∀ h, ‖φ h‖ ≤ 1) → ∀ H : ℕ,
      ‖(∑' h : ℤ, weightedDyadicMode t φ h) -
        ∑ h ∈ Icc (-(H : ℤ)) H, weightedDyadicMode t φ h‖ ≤ C/(1+t*((H : ℝ)+1))^k := by
  obtain ⟨C, hC, hdecay⟩ := schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k+2)
  refine ⟨2*C, by positivity, ?_⟩
  intro t ht φ hφ H
  obtain ⟨hs, hb⟩ := poissonNonzeroDecay_summable_tsum_le ht
  let G (h : ℤ) := if h.natAbs ≤ H then 0 else weightedDyadicMode t φ h
  let A : ℝ := C/(1+t*((H : ℝ)+1))^k
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hG (h : ℤ) : ‖G h‖ ≤ A * poissonNonzeroDecay t h := by
    by_cases hh : h.natAbs ≤ H
    · simp only [G, if_pos hh, norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have hne : h ≠ 0 := by intro hz; subst h; simp at hh
      have hH : (H : ℝ)+1 ≤ |(h : ℝ)| := by
        have hi : (H : ℤ)+1 ≤ |h| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hh))
        exact_mod_cast hi
      have hbase : 1+t*((H : ℝ)+1) ≤ 1+|t*(h : ℝ)| := by
        rw [abs_mul, abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow : (1+t*((H : ℝ)+1))^k ≤ (1+|t*(h : ℝ)|)^k :=
        pow_le_pow_left₀ (by positivity) hbase k
      simp only [G, if_neg hh, weightedDyadicMode, if_neg hne,
        norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, poissonNonzeroDecay]
      calc
        _ ≤ t*(C/(1+|t*(h : ℝ)|)^(k+2)) :=
          (mul_le_of_le_one_right (by positivity) (hφ h)).trans
            (mul_le_mul_of_nonneg_left (hdecay (t*h)) ht.le)
        _ = (C*t/(1+|t*(h : ℝ)|)^2)/(1+|t*(h : ℝ)|)^k := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (C*t/(1+|t*(h : ℝ)|)^2)/(1+t*((H : ℝ)+1))^k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = _ := by dsimp only [A]; ring
  have hnorm : Summable (fun h : ℤ => ‖G h‖) :=
    (hs.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) hG
  have htail : ‖∑' h : ℤ, G h‖ ≤ 2*C/(1+t*((H : ℝ)+1))^k := by
    apply (norm_tsum_le_tsum_norm hnorm).trans
    calc
      _ ≤ ∑' h : ℤ, A * poissonNonzeroDecay t h := hnorm.tsum_le_tsum hG (hs.mul_left A)
      _ = A * ∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
      _ ≤ A*2 := mul_le_mul_of_nonneg_left hb hA
      _ = _ := by dsimp only [A]; ring
  let P := Icc (-(H : ℤ)) H
  let F (h : ℤ) := if h ∈ P then weightedDyadicMode t φ h else 0
  have hP (h : ℤ) : h ∈ P ↔ h.natAbs ≤ H := by
    change h ∈ Icc (-(H : ℤ)) (H : ℤ) ↔ h.natAbs ≤ H
    rw [mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl : h.natAbs ≤ H ↔ h.natAbs ≤ H)
  have hF : Summable F := summable_of_ne_finset_zero (s := P) (fun h hh => by simp [F, hh])
  have hsum : (∑' h : ℤ, weightedDyadicMode t φ h) =
      (∑ h ∈ P, weightedDyadicMode t φ h) + ∑' h : ℤ, G h := by
    calc
      _ = ∑' h : ℤ, (F h + G h) := by
        apply tsum_congr
        intro h
        by_cases hh : h.natAbs ≤ H <;> simp [F, G, hP, hh]
      _ = (∑' h : ℤ, F h) + ∑' h : ℤ, G h := hF.tsum_add hnorm.of_norm
      _ = _ := by
        rw [tsum_eq_sum (s := P) (fun h hh => by simp [F, hh])]
        congr 1
        exact sum_congr rfl (fun h hh => by simp [F, hh])
  rw [hsum, add_sub_cancel_left]
  exact htail
theorem wPoissonFrequency_truncation_firstOmitted (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 0 < M → ∀ (a : ℤ) (d₁ d₂ n₁ n₂ H : ℕ),
      0 < d₁ → 0 < d₂ →
      ‖(∑' h : ℤ, wPoissonFrequency M a d₁ d₂ n₁ n₂ h) -
        ∑ h ∈ Icc (-(H : ℤ)) H, wPoissonFrequency M a d₁ d₂ n₁ n₂ h‖ ≤
        C/(1+(M/(d₁.lcm d₂ : ℝ))*((H : ℝ)+1))^k := by
  obtain ⟨C,hC,hbound⟩ := weightedDyadic_truncation k
  refine ⟨C,hC,?_⟩
  intro M hM a d₁ d₂ n₁ n₂ H hd₁ hd₂
  have hB : (0 : ℝ) < d₁.lcm d₂ := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁.ne' hd₂.ne'))
  let x := (MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.productCRTResidue
    d₁ d₂ n₁ n₂ a : ℝ)/(d₁.lcm d₂ : ℝ)
  let φ := fun h : ℤ => fourier h (x : UnitAddCircle)
  have hφ : ∀ h : ℤ, ‖φ h‖ ≤ 1 := by
    intro h
    simp only [φ, fourier_apply, Circle.norm_coe, le_refl]
  exact hbound (M/(d₁.lcm d₂ : ℝ)) (div_pos hM hB) φ hφ H
end H1LowTail
end
end
/- H1CFourierSigned -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
def lowTailPoissonBoxKernel (M : ℝ) (β f : ℕ → ℝ) : BoxKernel :=
  fun q i j n₁ n₂ =>
    if WCompatible (q*i) (q*j) n₁ n₂ then
      (β n₁ : ℂ)*conj (β n₂ : ℂ)*(f i : ℂ)*conj (f j : ℂ)*
        ∑' h : ℤ, wPoissonFrequency M (-2) (q*i) (q*j) n₁ n₂ h
    else 0
end H1LowTail
end
end
/- H1BTypeIIIRoughHardTransfer -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open scoped Topology
namespace H1Tail.TypeIII
def roughSiftingThreshold (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log x))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardOriginalAsymptotic -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Topology
namespace H1Tail.TypeIII
def roughSiftingPrimeProduct (z : ℝ) : ℕ :=
  ∏ p ∈ (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z), p
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelZeroSquare -/
section
noncomputable section
open Filter Finset TwinH2.Linnik H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1LowTail
def fullLevelShortSupport (x v : ℝ) : Finset ℕ :=
  (Icc (1 : ℕ) ⌊2*x^v⌋₊).filter (fun n : ℕ =>
    x^v < (n : ℝ) ∧ (n : ℝ) ≤ 2*x^v ∧ n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x)))
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuRowIntervals -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1Transfer
private def rowSign (b : Bool) : ℝ := if b then 1 else -1
private theorem rowSign_abs (b : Bool) : |rowSign b| = 1 := by
  cases b <;> simp [rowSign]
private theorem rowSign_mul_self (b : Bool) : rowSign b * rowSign b = 1 := by
  cases b <;> simp [rowSign]
private theorem rowSign_not (b : Bool) : rowSign (!b) = -rowSign b := by
  cases b <;> simp [rowSign]
private theorem sum_rowSign_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∑ σ : ι → Bool, rowSign (σ i) * rowSign (σ j)) =
      if i = j then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    simp [rowSign_mul_self]
  · let flip (σ : ι → Bool) := Function.update σ i (!σ i)
    have hFlip : Function.Involutive flip := by
      intro σ
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip]
      · simp [flip, Function.update_of_ne hk]
    let F (σ : ι → Bool) := rowSign (σ i) * rowSign (σ j)
    have hVal (σ : ι → Bool) : F (flip σ) = -F σ := by
      simp only [F, flip, Function.update_self, Function.update_of_ne (Ne.symm h), rowSign_not, neg_mul]
    let e : (ι → Bool) ≃ (ι → Bool) := ⟨flip, flip, hFlip, hFlip⟩
    have hSum : (∑ σ, F σ) = ∑ σ, -F σ :=
      Fintype.sum_equiv e F (fun σ => -F σ) (by
        intro σ
        change F σ = -F (flip σ)
        rw [hVal, neg_neg])
    rw [sum_neg_distrib] at hSum
    rw [if_neg h]
    change (∑ σ, F σ) = 0
    linarith only [hSum]
theorem signedRowSum_matching_le {α β ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset α) (B : Finset β) (F : α → β → ℝ) (f : α → ι) (g : β → ι)
    {K : ℝ}
    (hSigned : ∀ (u : α → ℝ) (v : β → ℝ), (∀ a ∈ A, |u a| ≤ 1) →
      (∀ b ∈ B, |v b| ≤ 1) → |∑ a ∈ A, ∑ b ∈ B, u a * v b * F a b| ≤ K)
    (u : α → ℝ) (v : β → ℝ) (hu : ∀ a ∈ A, |u a| ≤ 1) (hv : ∀ b ∈ B, |v b| ≤ 1) :
    |∑ a ∈ A, ∑ b ∈ B, if f a = g b then u a * v b * F a b else 0| ≤ K := by
  let C : ℝ := Fintype.card (ι → Bool)
  have hC : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  let J (σ : ι → Bool) :=
    ∑ a ∈ A, ∑ b ∈ B, (u a * rowSign (σ (f a))) * (v b * rowSign (σ (g b))) * F a b
  let D := ∑ a ∈ A, ∑ b ∈ B, if f a = g b then u a * v b * F a b else 0
  have hJ (σ : ι → Bool) : |J σ| ≤ K := by
    apply hSigned
    · intro a ha
      rw [abs_mul, rowSign_abs, mul_one]
      exact hu a ha
    · intro b hb
      rw [abs_mul, rowSign_abs, mul_one]
      exact hv b hb
  have hD : (∑ σ, J σ) = C * D := by
    unfold J D
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro a _
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro b _
    have hSplit (σ : ι → Bool) :
        (u a * rowSign (σ (f a))) * (v b * rowSign (σ (g b))) * F a b =
          (rowSign (σ (f a)) * rowSign (σ (g b))) * (u a * v b * F a b) := by ring
    simp_rw [hSplit]
    rw [← sum_mul, sum_rowSign_mul]
    split_ifs <;> simp [C]
  change |D| ≤ K
  apply (mul_le_mul_iff_of_pos_left hC).mp
  calc
    C * |D| = |∑ σ, J σ| := by rw [hD, abs_mul, abs_of_pos hC]
    _ ≤ ∑ σ, |J σ| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : ι → Bool, K := sum_le_sum fun σ _ => hJ σ
    _ = C * K := by simp only [sum_const, nsmul_eq_mul, card_univ, C]
theorem signedRowSum_lt_le {α β : Type*}
    (A : Finset α) (B : Finset β) (F : α → β → ℝ) {K : ℝ}
    (hSigned : ∀ (u : α → ℝ) (v : β → ℝ), (∀ a ∈ A, |u a| ≤ 1) →
      (∀ b ∈ B, |v b| ≤ 1) → |∑ a ∈ A, ∑ b ∈ B, u a * v b * F a b| ≤ K)
    (d : ℕ) (f : α → ℕ) (g : β → ℕ)
    (hf : ∀ a ∈ A, f a < 2 ^ d) (hg : ∀ b ∈ B, g b < 2 ^ d)
    (u : α → ℝ) (v : β → ℝ) (hu : ∀ a ∈ A, |u a| ≤ 1) (hv : ∀ b ∈ B, |v b| ≤ 1) :
    |∑ a ∈ A, ∑ b ∈ B, if f a < g b then u a * v b * F a b else 0| ≤ (d : ℝ) * K := by
  induction d generalizing f g with
  | zero =>
    have hZero (a : α) (ha : a ∈ A) (b : β) (hb : b ∈ B) : ¬f a < g b := by
      have h₁ := hf a ha
      have h₂ := hg b hb
      simp only [pow_zero] at h₁ h₂
      omega
    have h : (∑ a ∈ A, ∑ b ∈ B, if f a < g b then u a * v b * F a b else 0) = 0 := by
      apply sum_eq_zero
      intro a ha
      exact sum_eq_zero fun b hb => if_neg (hZero a ha b hb)
    simp [h]
  | succ d ih =>
    let f' (a : α) := f a / 2
    let g' (b : β) := g b / 2
    have hf' (a : α) (ha : a ∈ A) : f' a < 2 ^ d := by
      have h := hf a ha
      rw [pow_succ] at h
      change f a / 2 < _
      omega
    have hg' (b : β) (hb : b ∈ B) : g' b < 2 ^ d := by
      have h := hg b hb
      rw [pow_succ] at h
      change g b / 2 < _
      omega
    let idx (k : ℕ) : Fin (2 ^ d + 1) := ⟨min k (2 ^ d), Nat.lt_succ_of_le (min_le_right ..)⟩
    let u' (a : α) := if f a % 2 = 0 then u a else 0
    let v' (b : β) := if g b % 2 = 1 then v b else 0
    have hu' (a : α) (ha : a ∈ A) : |u' a| ≤ 1 := by
      dsimp only [u']
      split_ifs <;> simp [hu a ha]
    have hv' (b : β) (hb : b ∈ B) : |v' b| ≤ 1 := by
      dsimp only [v']
      split_ifs <;> simp [hv b hb]
    have hCell (a : α) (ha : a ∈ A) (b : β) (hb : b ∈ B) :
        (if f a < g b then u a * v b * F a b else 0) =
          (if f' a < g' b then u a * v b * F a b else 0) +
            (if idx (f' a) = idx (g' b) then u' a * v' b * F a b else 0) := by
      have hEq : idx (f' a) = idx (g' b) ↔ f' a = g' b := by
        rw [Fin.ext_iff]
        change min (f' a) (2 ^ d) = min (g' b) (2 ^ d) ↔ _
        rw [min_eq_left (hf' a ha).le, min_eq_left (hg' b hb).le]
      rw [if_congr hEq rfl rfl]
      dsimp only [f', g', u', v']
      split_ifs <;> first | omega | simp
    have hSum :
        (∑ a ∈ A, ∑ b ∈ B, if f a < g b then u a * v b * F a b else 0) =
          (∑ a ∈ A, ∑ b ∈ B, if f' a < g' b then u a * v b * F a b else 0) +
            (∑ a ∈ A, ∑ b ∈ B,
              if idx (f' a) = idx (g' b) then u' a * v' b * F a b else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      rw [← sum_add_distrib]
      exact sum_congr rfl fun b hb => hCell a ha b hb
    rw [hSum]
    exact (abs_add_le _ _).trans <| (add_le_add (ih f' g' hf' hg')
      (signedRowSum_matching_le A B F (idx ∘ f') (idx ∘ g') hSigned u' v' hu' hv')).trans_eq
        (by rw [Nat.cast_succ]; ring)
end H1Transfer
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchCuts -/
section
noncomputable section
open Finset H1Transfer
open scoped Classical
namespace H1Tail
variable {α β : Type*} {A : Finset α} {B : Finset β}
def ChenNested (A : Finset α) (B : Finset β) (P : α → β → Prop) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, (∀ b ∈ B, P a b → P a' b) ∨ (∀ b ∈ B, P a' b → P a b)
def ChenSignedBound (A : Finset α) (B : Finset β) (F : α → β → ℝ) (K : ℝ) : Prop :=
  ∀ (u : α → ℝ) (v : β → ℝ), (∀ a ∈ A, |u a| ≤ 1) → (∀ b ∈ B, |v b| ≤ 1) →
    |∑ a ∈ A, ∑ b ∈ B, u a*v b*F a b| ≤ K
def chenRankBits (A : Finset α) : ℕ := Nat.log 2 A.card+1
theorem ChenNested.rank {P : α → β → Prop} (h : ChenNested A B P) :
    ∃ (f : α → ℕ) (g : β → ℕ), (∀ a ∈ A, f a < 2^chenRankBits A) ∧
      (∀ b ∈ B, g b < 2^chenRankBits A) ∧ ∀ a ∈ A, ∀ b ∈ B, P a b ↔ f a < g b := by
  let U (a : α) := A.filter fun a' => ∃ b ∈ B, P a' b ∧ ¬ P a b
  let V (b : β) := A.filter fun a => P a b
  have hA : A.card < 2^chenRankBits A := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨fun a => (U a).card,fun b => (V b).card,
    fun a _ => (card_filter_le _ _).trans_lt hA,fun b _ => (card_filter_le _ _).trans_lt hA,?_⟩
  intro a ha b hb
  constructor
  · intro hp
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro a' ha'
      obtain ⟨ha',b',hb',hp',hn⟩ := mem_filter.mp ha'
      refine mem_filter.mpr ⟨ha',?_⟩
      rcases h a ha a' ha' with h₁ | h₂
      · exact h₁ b hb hp
      · exact (hn (h₂ b' hb' hp')).elim
    · intro hsub
      obtain ⟨_,b',_,hp',hn⟩ := mem_filter.mp (hsub (mem_filter.mpr ⟨ha,hp⟩))
      exact hn hp'
  · intro hlt
    by_contra hn
    apply hlt.not_ge
    apply card_le_card
    intro a' ha'
    obtain ⟨ha',hp⟩ := mem_filter.mp ha'
    exact mem_filter.mpr ⟨ha',b,hb,hp,hn⟩
theorem ChenSignedBound.cut {F : α → β → ℝ} {K : ℝ} (h : ChenSignedBound A B F K)
    {P : α → β → Prop} (hp : ChenNested A B P) :
    ChenSignedBound A B (fun a b => if P a b then F a b else 0) ((chenRankBits A:ℝ)*K) := by
  obtain ⟨f,g,hf,hg,hiff⟩ := hp.rank
  intro u v hu hv
  refine le_trans (le_of_eq ?_) (signedRowSum_lt_le A B F h (chenRankBits A) f g hf hg u v hu hv)
  congr 1
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  by_cases hh : P a b
  · simp [hh,(hiff a ha b hb).mp hh]
  · simp [hh,mt (hiff a ha b hb).mpr hh]
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchAffine -/
section
noncomputable section
open Finset Real MeasureTheory
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform
namespace H1Tail
theorem chenAffineIntegral {q : ℝ} (hq : 0 < q) (δ : ℝ) (f : ℝ → ℂ) :
    (∫ y : ℝ, f y) = q • ∫ τ : ℝ, f (q*τ+δ) := by
  have he := Measure.integral_comp_mul_left (fun y : ℝ => f (y+δ)) q
  rw [he,integral_add_right_eq_self,abs_of_pos (inv_pos.mpr hq),smul_smul,mul_inv_cancel₀ hq.ne',one_smul]
theorem chenFourier_char (h : ℤ) (z : UnitAddCircle) (t w δ : ℝ) :
    Complex.exp (((-2*π*t*(w*h):ℝ):ℂ)*Complex.I) *
        fourier h (z+((δ*w:ℝ):UnitAddCircle)) =
      fourier h ((-(t-δ)*w:ℝ):UnitAddCircle)*fourier h z := by
  have ha (x y : UnitAddCircle) : fourier h (x+y) = fourier h x*fourier h y := by
    simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  rw [ha,mul_comm (fourier h z),← mul_assoc]
  congr 1
  rw [fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem chenFourier_affine {q : ℝ} (hq : 0 < q) (m δ : ℝ) (z : UnitAddCircle) (h : ℤ) :
    (m/q) • (𝓕 dyadicCutoffSchwartz) (m/q*h) * fourier h (z+((δ*(m/q):ℝ):UnitAddCircle)) =
      m • ∫ τ : ℝ, (dyadicCutoff (q*τ+δ):ℂ)*
        (fourier h ((-m*τ:ℝ):UnitAddCircle)*fourier h z) := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,
    chenAffineIntegral hq δ,smul_smul,div_mul_cancel₀ _ hq.ne',smul_mul_assoc,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with τ
  rw [smul_eq_mul,dyadicCutoffSchwartz_apply,mul_right_comm,mul_comm _ (dyadicCutoff _:ℂ)]
  have ht : -(q*τ+δ-δ)*(m/q) = -m*τ := by field_simp; ring
  rw [chenFourier_char,ht]
end H1Tail
end
end
/- H1WuEqualContinuation -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem eventually_log_pow_le (A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (log x)^A ≤ x^η := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ) hη).bound zero_lt_one
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hm hx
  simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (log_pos hx).le _),
    abs_of_nonneg (rpow_nonneg (zero_lt_one.trans hx).le _),one_mul] using hm
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1DoubleCut -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Cut
variable {α δ : Type*} {I : Finset α} {J : Finset δ} {W Y : ℝ}
def UniformSquare (I : Finset α) (J : Finset δ) (e : α → δ → ℂ) (W Y : ℝ) :=
  ∀ w : δ → ℂ, (∀ b ∈ J, ‖w b‖ ≤ W) →
    ∑ a ∈ I, ‖∑ b ∈ J, w b * e a b‖^2 ≤ Y
theorem signed {e : α → δ → ℂ} (h : UniformSquare I J e W Y)
    (u : α → ℝ) {w : δ → ℂ} (hw : ∀ b ∈ J, ‖w b‖ ≤ W) :
    ChenSignedBound I J (fun a b => u a*(w b*e a b).re)
      (sqrt (∑ a ∈ I, (u a)^2)*sqrt Y) := by
  intro f g hf hg
  let v (b : δ) := (g b:ℂ)*w b
  have hW (b : δ) (hb : b ∈ J) : ‖v b‖ ≤ W := by
    unfold v
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg b hb)).trans (hw b hb)
  let z (a : α) := ∑ b ∈ J, v b * e a b
  have ha : 0 ≤ ∑ a ∈ I, (u a)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := (sum_nonneg fun _ _ => sq_nonneg _).trans (h v hW)
  have he : (∑ a ∈ I, ∑ b ∈ J, f a*g b*(u a*(w b*e a b).re)) =
      ∑ a ∈ I, (u a*f a)*(z a).re := by
    refine sum_congr rfl fun a _ => ?_
    simp only [z,v,Complex.re_sum,mul_sum,mul_assoc,Complex.re_ofReal_mul]
    exact sum_congr rfl fun b _ => by ring
  have hu : ∑ a ∈ I, (u a*f a)^2 ≤ ∑ a ∈ I,(u a)^2 := by
    refine sum_le_sum fun a ha => ?_
    rw [mul_pow,← sq_abs (f a)]
    exact mul_le_of_le_one_right (sq_nonneg _) ((pow_le_pow_left₀ (abs_nonneg _) (hf a ha) 2).trans_eq
      (one_pow 2))
  have hz : ∑ a ∈ I, (z a).re^2 ≤ Y := by
    refine le_trans ?_ (h v hW)
    refine sum_le_sum fun a _ => ?_
    rw [← sq_abs (z a).re]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt ha,sq_sqrt hY]
  exact (sum_mul_sq_le_sq_mul_sq I (fun a => u a*f a) (fun a => (z a).re)).trans
    (mul_le_mul hu hz (sum_nonneg fun _ _ => sq_nonneg _) ha)
theorem sharp {e : α → δ → ℂ} (h : UniformSquare I J e W Y)
    (u : α → ℝ) {w : δ → ℂ} (hw : ∀ b ∈ J, ‖w b‖ ≤ W)
    {P : α → δ → Prop} (hp : ChenNested I J P)
    {f : α → ℝ} (hf : ∀ a ∈ I, |f a| ≤ 1) :
    |∑ a ∈ I, ∑ b ∈ J, if P a b then u a*f a*(w b*e a b).re else 0| ≤
      (chenRankBits I:ℝ)*(sqrt (∑ a ∈ I, (u a)^2)*sqrt Y) := by
  have hc := ((signed h u hw).cut hp) f (fun _ => 1) hf (by simp)
  refine le_trans (le_of_eq ?_) hc
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [mul_one]
  split_ifs <;> ring
end Cut
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1AddThinCapacityReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive WattReturn WattSeedInput.Iteration
theorem height_phase_cut {u U M A H F : ℝ} (hu : |u| ≤ U) (hm : 0 < M)
    (ha : 0 < A) (hh : 0 < H) (hcut : H ≤ F*A/M) :
    |center (u*M/A)| *H ≤ U*F := by
  have h₀ : |center (u*M/A)| ≤ |u*M/A| := by
    simpa [center] using round_le (u*M/A) (0:ℤ)
  have hf : 0 ≤ F := by
    have h₁ := (le_div_iff₀ hm).mp hcut
    exact nonneg_of_mul_nonneg_left ((mul_pos hh hm).le.trans h₁) ha
  calc
    _ ≤ |u*M/A| *(F*A/M) := mul_le_mul h₀ hcut hh.le (abs_nonneg _)
    _ = |u| *F := by
      rw [abs_div, abs_mul, abs_of_pos hm, abs_of_pos ha]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hu hf
open H1Head.BFI
namespace AllBands
open H1Head.Pascadi.LevelTrace
def rho : ℝ := wattRadialRatio (5/4) (8/5) (4/5) (5/4)
structure Capacity (R N X Z C P₀ L T G D : ℝ) (k l n : ℕ) : Prop where
  depth : 1 ≤ T
  growth : 1 ≤ G
  level : 2*(factor^n*G) ≤ R
  reach : 2*R ≤ 16*G^n
  scale : T ≤ X
  cap : 32*P₀ ≤ X
  support : rho*P₀^2 ≤ X
  transfer : 4*(16*P₀*G^n)^2 ≤ X
  tail : X^6 ≤ T^k
  moment : X ≤ (T^2)^l
  tiny : 2*R*(L*(factor^n*G))^2 ≤ D
  step : factor^n*G*P₀^2 ≤ D
  radial : (rho*256*P₀^2 ≤ X ∧ 32^3*rho*256*factor^n*T^6*L^6*P₀ ≤ D) ∨
    ((48*L^3*T)^3 ≤ D ∧ (8*rho*(factor*factor^n)*T^2*L*P₀^2 ≤ D ∨
      ((factor*factor^n)*P₀^2 ≤ D ∧ 8*rho*(factor*factor^n)^4*T^6*L^6*P₀^7 ≤ D^4)))
  pay : C^2*D ≤ P₀^2*Z*R*N
variable {R N X Z C P₀ L T G D j W K P : ℝ} {k l n : ℕ}
structure Reserve (L E X T G : ℝ) (k l n : ℕ) : Prop where
  large : (2:ℝ)^40 ≤ E
  radial : rho ≤ E
  dilation : factor*factor^n ≤ E
  expansion : factor^n*G ≤ E
  depth : 1 ≤ T
  tiny : T ≤ E
  growth : 1 ≤ G
  level : 2*(factor^n*G) ≤ L^2
  reach : 2*L^2 ≤ 16*G^n
  scale : T ≤ X
  cap : 32*L^2 ≤ X
  support : rho*(L^2)^2 ≤ X
  transfer : 4*(16*L^2*G^n)^2 ≤ X
  tail : X^6 ≤ T^k
  moment : X ≤ (T^2)^l
end AllBands
end H1Head.Pascadi.W5
end
end
/- H1AddThirdReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
variable {α δ : Type*} {I : Finset α} {S : Finset δ} {W Y : ℝ}
theorem rotate (z : ℂ) : ∃ t : ℂ, ‖t‖ ≤ 1 ∧ (t*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  have hn := norm_ne_zero_iff.mpr hz
  refine ⟨conj z/(‖z‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self hn]
  · rw [div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_div,Complex.ofReal_re,sq, mul_div_cancel_right₀ _ hn]
def sharpSum (I : Finset α) (S : Finset δ) (P : α → δ → Prop)
    (w : δ → ℂ) (e : α → δ → ℂ) :=
  ∑ x ∈ I, ∑ s ∈ S, if P x s then w s * e x s else 0
theorem sharp_le {e : α → δ → ℂ} (h : Cut.UniformSquare I S e W Y)
    {w : δ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ W) {P : α → δ → Prop} (hp : ChenNested I S P) :
    ‖sharpSum I S P w e‖ ≤ (chenRankBits I:ℝ)*(√(I.card:ℝ)*√Y) := by
  obtain ⟨t,ht,he⟩ := rotate (sharpSum I S P w e)
  let z (s : δ) := t*w s
  have hz (s : δ) (hs : s ∈ S) : ‖z s‖ ≤ W := by
    rw [show z s = t*w s from rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hw s hs)
  have hc := Cut.sharp h (fun _ => 1) hz hp (f := fun _ => 1) (fun _ _ => by norm_num)
  have hh : (t*sharpSum I S P w e).re =
      (∑ x ∈ I, ∑ s ∈ S, if P x s then (1:ℝ)*1*(z s*e x s).re else 0) := by
    simp only [sharpSum,mul_sum,Complex.re_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun s _ => ?_
    by_cases hxs : P x s <;> simp [hxs,z,mul_assoc]
  rw [← hh,he,abs_norm] at hc
  simpa only [one_pow,sum_const,nsmul_eq_mul,mul_one] using hc
theorem weighted_square {e : α → δ → ℂ} (h : Cut.UniformSquare I S e W Y)
    {u : α → ℂ} {A : ℝ} (ha : ∀ x ∈ I, ‖u x‖ ≤ A) :
    Cut.UniformSquare I S (fun x s => u x * e x s) W (A^2*Y) := by
  intro w hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h w hw) (sq_nonneg A))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  simp_rw [mul_left_comm (w _) (u x),← mul_sum,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha x hx) 2) (sq_nonneg _)
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
variable {α β δ : Type*} {I : Finset α} {J : Finset β} {S : Finset δ}
  {D Y W : ℝ}
theorem sum_pull [DecidableEq β] (p : α → β) (hp : ∀ x ∈ I, p x ∈ J)
    (hm : ∀ y ∈ J, ((I.filter fun x => p x = y).card:ℝ) ≤ D)
    {g : β → ℝ} (hg : ∀ y ∈ J, 0 ≤ g y) :
    ∑ x ∈ I, g (p x) ≤ D*∑ y ∈ J, g y := by
  rw [← sum_fiberwise_of_maps_to hp (fun x => g (p x)),mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [sum_eq_card_nsmul (b := g y) (fun x hx => congrArg g (mem_filter.mp hx).2),nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hm y hy) (hg y hy)
theorem pull_square [DecidableEq β] {e : β → δ → ℂ}
    (h : Cut.UniformSquare J S e W Y) (p : α → β) (hp : ∀ x ∈ I, p x ∈ J)
    (hd : 0 ≤ D) (hm : ∀ y ∈ J, ((I.filter fun x => p x = y).card:ℝ) ≤ D) :
    Cut.UniformSquare I S (fun x s => e (p x) s) W (D*Y) := by
  intro w hw
  exact (sum_pull p hp hm (g := fun y => ‖∑ s ∈ S, w s*e y s‖^2)
    (fun _ _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left (h w hw) hd)
theorem pull_sharp [DecidableEq β] {e : β → δ → ℂ} (h : Cut.UniformSquare J S e W Y)
    (p : α → β) (hp : ∀ x ∈ I, p x ∈ J)
    (hd : 0 ≤ D) (hm : ∀ y ∈ J, ((I.filter fun x => p x = y).card:ℝ) ≤ D)
    {u : α → ℂ} {A : ℝ} (ha : ∀ x ∈ I, ‖u x‖ ≤ A)
    {w : δ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ W)
    {P : α → δ → Prop} (hc : ChenNested I S P) :
    ‖sharpSum I S P w (fun x s => u x*e (p x) s)‖ ≤
      (chenRankBits I:ℝ)*(√(I.card:ℝ)*√(A^2*(D*Y))) :=
  sharp_le (weighted_square (pull_square h p hp hd hm) ha) hw hc
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
abbrev Cell := ℕ × ℤ × ℤ
def rectangle (Q : Finset ℕ) (F T : Finset ℤ) : Finset Cell := Q ×ˢ F ×ˢ T
def column (a : ℤ) (H : Finset ℤ) (v : ℤ → ℂ) (y : Cell) (s : ℕ) :=
  if hc : y.1 = 0 then (0:ℂ) else
    let _ : NeZero y.1 := ⟨hc⟩
    if IsUnit (y.2.2:ZMod y.1) then
      ∑ i ∈ H, if s.Coprime a.natAbs ∧ y.1.Coprime s then
        v i*ZMod.stdAddChar ((a:ZMod y.1)*(i:ZMod y.1)*(y.2.1:ZMod y.1)*
          ((y.2.2:ZMod y.1)*(s:ZMod y.1))⁻¹) else 0
    else 0
theorem column_sum (a f b : ℤ) (H : Finset ℤ) (v : ℤ → ℂ) (S : Finset ℕ) (w : ℕ → ℂ)
    {c : ℕ} [NeZero c] (hb : IsUnit (b:ZMod c)) :
    (∑ s ∈ S, w s * column a H v (c,f,b) s) =
      reciprocal a f b S H (fun s => conj (w s)) v c := by
  simp only [column,dif_neg (NeZero.ne c),if_pos hb,mul_sum,reciprocal,starRingEnd_self_apply]
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
  split_ifs <;> simp only [mul_assoc,mul_zero]
theorem column_square (a f : ℤ) (H T : Finset ℤ) (v : ℤ → ℂ) (S : Finset ℕ) (w : ℕ → ℂ)
    (c : ℕ) :
    (∑ b ∈ T, ‖∑ s ∈ S, w s * column a H v (c,f,b) s‖^2) =
      before a f S H T (fun s => conj (w s)) v c := by
  by_cases hc : c = 0
  · simp [hc,column,before]
  let _ : NeZero c := ⟨hc⟩
  rw [before,dif_neg hc]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : IsUnit (b:ZMod c)
  · rw [if_pos hb,column_sum _ _ _ _ _ _ _ hb]
  · simp [column,hc,hb]
def FourthLimit (a : ℤ) (S : Finset ℕ) (H T F : Finset ℤ) (Q : Finset ℕ)
    (v : ℤ → ℂ) (Y : ℝ) : Prop :=
  ∀ w : ℕ → ℂ, (∀ s ∈ S, ‖w s‖ ≤ 1) → fourth a S H T F Q w v (fun _ _ => 1) ≤ Y
theorem rectangular {a : ℤ} {S : Finset ℕ} {H T F : Finset ℤ} {Q : Finset ℕ}
    {v : ℤ → ℂ} {Y : ℝ} (h : FourthLimit a S H T F Q v Y) :
    Cut.UniformSquare (rectangle Q F T) S (column a H v) 1 Y := by
  intro w hw
  have hb := h (fun s => conj (w s)) (fun s hs => by simpa only [Complex.norm_conj] using hw s hs)
  simp only [rectangle,sum_product,column_square,fourth,one_mul] at hb ⊢
  exact hb
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
structure Row where
  n : ℕ
  m : ℕ
  r : ℕ
  t : ℕ
  z : ℕ
  q : ℕ
  f : ℤ
  deriving DecidableEq
namespace Row
def b (x : Row) := x.m*x.r
def c (x : Row) := x.n*x.t*x.z
def point (x : Row) : Cell := (x.c,x.f,(x.b:ℤ))
def code (x : Row) := (x.r,x.n,x.z)
def labels (y : Cell) := y.2.2.natAbs.divisors ×ˢ y.1.divisors ×ˢ y.1.divisors
structure Live (d : ℕ) (x : Row) : Prop where
  n : 0 < x.n
  m : 0 < x.m
  r : 0 < x.r
  t : 0 < x.t
  z : 0 < x.z
  q : 0 < x.q
  nz : x.f ≠ 0
  relation : x.f*((d*x.q:ℕ):ℤ) = (x.n:ℤ)-x.m
variable {d : ℕ} {x y : Row}
theorem Live.b_pos (h : x.Live d) : 0 < x.b := Nat.mul_pos h.m h.r
theorem Live.c_pos (h : x.Live d) : 0 < x.c := Nat.mul_pos (Nat.mul_pos h.n h.t) h.z
theorem Live.label (h : x.Live d) : x.code ∈ labels x.point := by
  simp only [code,labels,point,Int.natAbs_natCast,mem_product,Nat.mem_divisors]
  exact ⟨⟨dvd_mul_left _ _,h.b_pos.ne'⟩,
    ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,h.c_pos.ne'⟩,
    dvd_mul_left _ _,h.c_pos.ne'⟩
theorem Live.recover (hx : x.Live d) (hy : y.Live d) (hd : 0 < d)
    (hp : x.point = y.point) (hl : x.code = y.code) : x = y := by
  have hn : x.n = y.n := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hl
  have hr : x.r = y.r := congrArg Prod.fst hl
  have hz : x.z = y.z := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hl
  have hf : x.f = y.f := congrArg (fun p : Cell => p.2.1) hp
  have hb : x.m*x.r = y.m*y.r :=
    Int.ofNat_inj.mp (congrArg (fun p : Cell => p.2.2) hp)
  have hc : x.n*x.t*x.z = y.n*y.t*y.z := congrArg Prod.fst hp
  rw [hr] at hb
  have hm := mul_right_cancel₀ hy.r.ne' hb
  rw [hn,hz] at hc
  have ht := mul_left_cancel₀ hy.n.ne' (mul_right_cancel₀ hy.z.ne' hc)
  have he := hx.relation
  rw [hf,hn,hm,← hy.relation] at he
  have hq := mul_left_cancel₀ hd.ne' (Int.ofNat_inj.mp (mul_left_cancel₀ hy.nz he))
  cases x
  cases y
  simp only [mk.injEq]
  exact ⟨hn,hm,hr,ht,hz,hq,hf⟩
theorem code_bound {I : Finset Row} (hd : 0 < d) (hi : ∀ x ∈ I, x.Live d) (p : Cell) :
    (I.filter fun x => x.point = p).card ≤
      p.2.2.natAbs.divisors.card*(p.1.divisors.card*p.1.divisors.card) := by
  have hc : (labels p).card = p.2.2.natAbs.divisors.card*(p.1.divisors.card*p.1.divisors.card) := by simp only [labels,card_product]
  rw [← hc]
  apply card_le_card_of_injOn code
  · intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    rw [← hp]
    exact (hi x hx).label
  · intro x hx y hy h
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hy,hp'⟩ := mem_filter.mp hy
    exact (hi x hx).recover (hi y hy) hd (hp.trans hp'.symm) h
end Row
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Row
abbrev Outer := ℕ × ℕ × ℕ × ℕ × ℕ
def outer (x : Row) : Outer := (x.n,x.m,x.r,x.t,x.z)
def diff (a : Outer) : ℕ := ((a.1:ℤ)-a.2.1).natAbs
variable {d : ℕ} {x y : Row} {N R S : Finset ℕ}
theorem Live.q_dvd (h : x.Live d) (hd : 0 < d) : x.q ∈ (diff x.outer).divisors := by
  change x.q ∈ ((x.n:ℤ)-x.m).natAbs.divisors
  rw [← h.relation,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (dvd_mul_left _ _) _,
    (Nat.mul_pos (Int.natAbs_pos.mpr h.nz) (Nat.mul_pos hd h.q)).ne'⟩
theorem Live.unique (hx : x.Live d) (hy : y.Live d) (hd : 0 < d)
    (he : x.outer = y.outer) (hq : x.q = y.q) : x = y := by
  simp only [outer,Prod.mk.injEq] at he
  obtain ⟨hn,hm,hr,ht,hz⟩ := he
  have h := hx.relation
  rw [hn,hm,hq,← hy.relation] at h
  have hf := mul_right_cancel₀ (Int.natCast_ne_zero.mpr (Nat.mul_pos hd hy.q).ne') h
  cases x
  cases y
  simp only [mk.injEq]
  exact ⟨hn,hm,hr,ht,hz,hq,hf⟩
end Row
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
open AllBands
def Supply (p : Method) (Ψ : ℝ → ℂ) (b : Fees) : Prop :=
  ∀ {m : WattReturn.Marks} {a : ℤ} {I F : Finset ℤ} {Q : Finset ℕ}
    {θ H W B C : ℝ} {r M : ℕ} {q : Budget} {e : Additive.Family} {T G D : ℝ},
    Physical Ψ m a H M → (∀ x ∈ I, |(x:ℝ)| ≤ B) →
    0 < B → 0 < C → 0 < W → W ≤ B → OnBox Q F C W → b.J ≤ 2*r →
    Common q p b m e a B C W θ H →
    Capacity q.R q.N q.X q.Z C (peak B C W) (5/4*W) T G D p.k p.l p.n →
    FourthLimit a m.S m.H I F Q (heightTwist Ψ H θ)
      (fourthPrice m r M B C W (q.bill m e p b B C W r))
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Row
variable {I I' : Finset Row} {S : Finset ℕ} {d : ℕ} {D N R L Q B C W : ℝ}
def bImage (I : Finset Row) := I.image (fun x => (x.b:ℤ))
theorem on_image (hc : 0 < C) (hw : 0 < W)
    (hi : ∀ x ∈ I, C ≤ x.c ∧ (x.c:ℝ) ≤ 2*C ∧
      W ≤ x.f.natAbs ∧ (x.f.natAbs:ℝ) ≤ 5/4*W) :
    OnBox (I.image c) (I.image f) C W := by
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨(one_le_div hc).mpr (hi x hx).1,(div_le_iff₀ hc).mpr (hi x hx).2.1⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_band hw _).mpr (hi x hx).2.2
end Row
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Row
theorem bits_mono {I I' : Finset Row} (h : I' ⊆ I) :
    chenRankBits I' ≤ chenRankBits I :=
  Nat.add_le_add_right (Nat.log_mono_right (card_le_card h)) _
end Row
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
theorem exists_slot (x : ℝ) : ∃ i : ℕ, x < width (i+1) := by
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 5/4)
  exact ⟨i,hi.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5/4) (Nat.le_succ _))⟩
def slot (x : ℝ) := Nat.find (exists_slot x)
theorem slot_range {x : ℝ} (hx : 1 ≤ x) :
    width (slot x) ≤ x ∧ x < 5/4*width (slot x) := by
  constructor
  · generalize he : slot x = k
    cases k with
    | zero => simpa [width] using hx
    | succ k =>
      have hk : k < Nat.find (exists_slot x) := by rw [← show slot x = Nat.find _ from rfl,he]; omega
      exact le_of_not_gt (Nat.find_min (exists_slot x) hk)
  · rw [mul_comm,← width_succ]
    exact Nat.find_spec (exists_slot x)
theorem slot_lt {x : ℝ} {i : ℕ} (hx : 1 ≤ x) (hi : x < width i) : slot x < i := by
  by_contra! hh
  have hle : width i ≤ width (slot x) := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5/4) hh
  exact hi.not_ge (hle.trans (slot_range hx).1)
namespace Row
def route (A : ℝ) (x : Row) := (slot (x.c/A),slot x.f.natAbs)
theorem route_box {A : ℝ} (ha : 0 < A) {x : Row} (hc : A ≤ x.c) (hf : x.f ≠ 0) :
    A*width (route A x).1 ≤ x.c ∧ (x.c:ℝ) ≤ 2*(A*width (route A x).1) ∧
    width (route A x).2 ≤ x.f.natAbs ∧ (x.f.natAbs:ℝ) ≤ 5/4*width (route A x).2 := by
  obtain ⟨hl,hu⟩ := slot_range ((one_le_div ha).mpr hc)
  have hf' : 1 ≤ (x.f.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hf
  obtain ⟨hv,ht⟩ := slot_range hf'
  refine ⟨?_,?_,hv,ht.le⟩
  · rw [mul_comm]
    exact (le_div_iff₀ ha).mp hl
  · refine ((div_lt_iff₀ ha).mp hu).le.trans ?_
    change 5/4*width (slot (x.c/A))*A ≤ 2*(A*width (slot (x.c/A)))
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [ha] : 5/4*A ≤ 2*A)
      (width_pos _).le |>.trans_eq (mul_assoc _ _ _)
theorem route_mem {A U : ℝ} {j : ℕ} (ha : 0 < A) {x : Row} (hc : A ≤ x.c)
    (hc' : (x.c:ℝ) ≤ 8*A) (hf : x.f ≠ 0) (hu : (x.f.natAbs:ℝ) ≤ U) (hj : Cover U j) :
    route A x ∈ range 10 ×ˢ range j := by
  refine mem_product.mpr ⟨mem_range.mpr (slot_lt ((one_le_div ha).mpr hc) ?_),
    mem_range.mpr (slot_lt ?_ ?_)⟩
  · have h : (8:ℝ) < width 10 := by norm_num [width]
    exact ((div_le_iff₀ ha).mpr hc').trans_lt h
  · exact_mod_cast Int.natAbs_pos.mpr hf
  · exact hu.trans_lt (hj.high.trans_lt (by linarith only [width_pos j]))
end Row
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Row
def logBands (U : ℝ) := 10*(1+log (5/4*U)/log (5/4))
theorem route_count {I : Finset Row} {A U : ℝ} (ha : 0 < A) (hu : 1 ≤ U)
    (hc : ∀ x ∈ I, A ≤ x.c ∧ (x.c:ℝ) ≤ 8*A)
    (hf : ∀ x ∈ I, x.f ≠ 0 ∧ (x.f.natAbs:ℝ) ≤ U) :
    ((I.image (route A)).card:ℝ) ≤ logBands U := by
  obtain ⟨j,hj⟩ := exists_cover hu
  have hs : I.image (route A) ⊆ range 10 ×ˢ range j := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact route_mem ha (hc x hx).1 (hc x hx).2 (hf x hx).1 (hf x hx).2 hj
  have hh := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)
  rw [card_product,card_range,card_range,Nat.cast_mul,Nat.cast_ofNat] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hj.count (by norm_num))
end Row
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
structure Dyad (J : Finset ℕ) (X : ℝ) : Prop where
  size : 1 ≤ X
  lower : ∀ n ∈ J, X ≤ n
  upper : ∀ n ∈ J, (n:ℝ) ≤ 2*X
  count : (J.card:ℝ) ≤ X
namespace Dyad
variable {J : Finset ℕ} {X : ℝ} {n : ℕ}
theorem pos (h : Dyad J X) : 0 < X := zero_lt_one.trans_le h.size
theorem active (h : Dyad J X) (hn : n ∈ J) : 0 < n :=
  Nat.cast_pos.mp (h.pos.trans_le (h.lower n hn))
end Dyad
end H1Head.Pascadi.W5.Third
end
end
/- H1AddScalePriceReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
structure Shape where
  S : Finset ℕ
  L : ℕ
  A : ℤ
  I : ℕ
  large : 8 ≤ L
  dyad : Dyad S L
  height : 1 ≤ I
  origin : -(I:ℤ) ≤ A
  start : A ≤ 0
namespace Shape
variable (s : Shape)
def marks : WattReturn.Marks :=
  ⟨s.S,Additive.axis s.A s.I,s.L,2*s.L,s.A,s.I⟩
end Shape
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
structure Overhead (E : ℝ) : Prop where
  large : (2:ℝ)^40 ≤ E
  diagonal : wattReferenceDiagonal ≤ E
namespace Overhead
variable {E : ℝ} (h : Overhead E)
theorem one (h : Overhead E) : 1 ≤ E := by linarith only [h.large]
theorem pos (h : Overhead E) : 0 < E := zero_lt_one.trans_le h.one
end Overhead
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
variable {L I B C W R N X E : ℝ}
theorem log_fifth : (1:ℝ)/5 ≤ log (5/4) := by
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (5/4:ℝ)⁻¹)
  rw [log_inv] at ht
  norm_num at ht
  linarith only [ht]
theorem log_half : (1:ℝ)/5 ≤ log 2 :=
  log_fifth.trans (log_le_log (by norm_num) (by norm_num))
theorem log_depth (o : Overhead E) (hl : 1+log X ≤ E) (hn : 1 ≤ N) (hx : N ≤ X) :
    ((Nat.log 2 ⌊N⌋₊+1:ℕ):ℝ) ≤ E^2 := by
  have h₀ : 0 < ⌊N⌋₊ := Nat.floor_pos.mpr hn
  have hu := Nat.cast_le (α := ℝ) |>.mpr (Nat.pow_log_le_self 2 h₀.ne')
  rw [Nat.cast_pow,Nat.cast_ofNat] at hu
  have hp := log_le_log (by positivity) (hu.trans ((Nat.floor_le (zero_le_one.trans hn)).trans hx))
  rw [log_pow] at hp
  have hh := mul_le_mul_of_nonneg_left log_half (Nat.cast_nonneg (Nat.log 2 ⌊N⌋₊))
  rw [Nat.cast_add,Nat.cast_one]
  nlinarith only [hh,hp,hl,o.large]
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
structure Fixed (b : Fees) (E : ℝ) : Prop extends Overhead E where
  freeM : ∀ σ, b.free.M σ ≤ E
  freeK : ∀ σ, b.free.K σ ≤ E
  smoothM : ∀ σ, b.smooth.M σ ≤ E
  smoothK : ∀ σ, b.smooth.K σ ≤ E
  firstM : b.M₁ ≤ E
  firstC : b.C₁ ≤ E
  secondM : ∀ σ, b.M₂ σ ≤ E
  secondC : ∀ σ, b.C₂ σ ≤ E
  line : 128*((b.J:ℝ)+1) ≤ E
  smoothing : overhead b.J ≤ E
  box : (4:ℝ)^(b.J+1) ≤ E
  phase : b.L ≤ E
end H1Head.Pascadi.W5.Third.Scale
end
end
/- H1LevelScales -/
section
noncomputable section
open H1.ShortC2 H1Spectrum Finset
namespace H1Head.Pascadi.W5.AllBands
open Real H1Head.Pascadi.WattSeedInput.Iteration
def liftScale (x : ℝ) (n : ℕ) := x^(2/(n:ℝ))
theorem lift_pow {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    liftScale x n ^ n = x^2 := by
  have hn' : (0:ℝ) < n := by positivity
  unfold liftScale
  rw [← Real.rpow_mul_natCast hx.le,div_mul_cancel₀ _ hn'.ne', Real.rpow_two]
theorem lift_epsilon {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (x^12)^(1/(6*(n:ℝ))) = liftScale x n := by
  rw [← Real.rpow_natCast_mul hx.le]
  unfold liftScale
  congr 1
  push_cast
  ring
theorem Reserve.of_scale {x E L U : ℝ} {n : ℕ}
    (hx : 512 ≤ x) (hl : 0 < L) (hlx : L ≤ x)
    (he : (2:ℝ)^40 ≤ E) (hr : rho ≤ E) (hel : E ≤ L)
    (hu : 1 ≤ U) (hU : U^n = x^2)
    (ha : factor*factor^n ≤ E) (hb : factor^n*U ≤ E) :
    Reserve L E (x^12) U U (36*n) (3*n) n := by
  have hx' : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx'
  have hE : 0 ≤ E := le_trans (by norm_num) he
  have hf : 1 ≤ factor^n := one_le_pow₀ (one_le_two.trans factor_ge)
  have hue : U ≤ E := (le_mul_of_one_le_left (zero_le_one.trans hu) hf).trans hb
  have hle : 2 ≤ L := le_trans (by norm_num : (2:ℝ) ≤ 2^40) (he.trans hel)
  have hsq := pow_le_pow_left₀ hl.le hlx 2
  have hg : 1024 ≤ x^4 := by
    exact le_trans (by norm_num : (1024:ℝ) ≤ 512^4) (pow_le_pow_left₀ (by norm_num) hx 4)
  have hxp : x ≤ x^12 := le_self_pow₀ hx' (by decide)
  refine ⟨he,hr,ha,hb,hu,hue,hu,?_,?_,(hue.trans hel).trans (hlx.trans hxp),?_,?_,?_,?_,?_⟩
  · have h₁ := hb.trans hel
    nlinarith only [h₁,mul_le_mul_of_nonneg_right hle hl.le]
  · rw [hU]
    linarith only [hsq,sq_nonneg x]
  · calc
      _ ≤ x^4*x^2 := mul_le_mul (by linarith only [hg]) hsq (sq_nonneg _) (by positivity)
      _ = x^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx' (by decide)
  · calc
      _ ≤ x*(x^2)^2 := mul_le_mul (hr.trans (hel.trans hlx))
        (pow_le_pow_left₀ (sq_nonneg _) hsq 2) (sq_nonneg _) hx₀.le
      _ = x^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx' (by decide)
  · rw [hU]
    calc
      _ ≤ 4*(16*x^2*x^2)^2 := by gcongr
      _ = 1024*x^8 := by ring
      _ ≤ x^4*x^8 := mul_le_mul_of_nonneg_right hg (by positivity)
      _ = _ := by ring
  · rw [mul_comm 36 n,pow_mul,hU]
    exact le_of_eq (by ring)
  · rw [mul_comm 3 n,pow_mul,← pow_mul U 2, mul_comm 2 n,pow_mul,hU]
    exact le_of_eq (by ring)
open Filter Real H1Head.Pascadi.WattSeedInput.Iteration
def liftEnvelope (x : ℝ) (n : ℕ) : ℝ := liftScale x n ^ 2
theorem liftEnvelope_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    liftEnvelope x n = x^(4/(n:ℝ)) := by
  unfold liftEnvelope liftScale
  rw [← Real.rpow_mul_natCast hx]
  push_cast
  congr 1
  ring
structure GlobalScale (x : ℝ) (n : ℕ) (A : ℝ) : Prop where
  base : 512 ≤ x
  size : 1 ≤ liftEnvelope x n
  fixed : A ≤ liftEnvelope x n
  epsilon : (x^12)^(1/(6*(n:ℝ))) ≤ liftEnvelope x n
  logarithm : 1+log (x^12) ≤ liftEnvelope x n
  divisors : ∀ d : ℕ, (d:ℝ) ≤ x^12 → (d.divisors.card:ℝ) ≤ liftEnvelope x n
  reserve : ∀ {L : ℝ}, liftEnvelope x n ≤ L → L ≤ x →
    Reserve L (liftEnvelope x n) (x^12) (liftScale x n) (liftScale x n) (36*n) (3*n) n
theorem eventually_global {n : ℕ} (hn : 0 < n) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, GlobalScale x n A := by
  have hn' : (0:ℝ) < n := by positivity
  let η : ℝ := 1/(6*(n:ℝ))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,hd⟩ := H1Head.divisorCard_powerEnvelope η hη
  have hU : Tendsto (fun x : ℝ => liftScale x n) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  filter_upwards [eventually_ge_atTop (512:ℝ),hU.eventually_ge_atTop 1,hU.eventually_ge_atTop A,
    hU.eventually_ge_atTop ((2:ℝ)^40),hU.eventually_ge_atTop rho,
    hU.eventually_ge_atTop (factor*factor^n),hU.eventually_ge_atTop (factor^n),
    hU.eventually_ge_atTop C,hU.eventually_ge_atTop (1+η⁻¹)]
    with x hx hu ha he hr hf hg hc ht
  have hx' : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx'
  have hux : liftScale x n ≤ liftEnvelope x n := le_self_pow₀ hu (by decide)
  have hu₀ := zero_le_one.trans hu
  have hxe : (x^12)^η = liftScale x n := lift_epsilon hx₀ n
  refine ⟨hx,hu.trans hux,ha.trans hux,hxe.trans_le hux,?_,?_,?_⟩
  · refine (one_add_log_le_power hη (one_le_pow₀ hx')).trans ?_
    rw [hxe,liftEnvelope,sq]
    exact mul_le_mul_of_nonneg_right ht hu₀
  · intro d hd'
    refine (hd d).trans ?_
    rw [liftEnvelope,sq]
    exact mul_le_mul hc ((Real.rpow_le_rpow (Nat.cast_nonneg _) hd' hη.le).trans_eq hxe)
      (by positivity) hu₀
  · intro L hel hlx
    have hl := zero_lt_one.trans_le (hu.trans (hux.trans hel))
    exact Reserve.of_scale hx hl hlx (he.trans hux) (hr.trans hux) hel hu
      (lift_pow hx₀ hn) (hf.trans hux)
      ((mul_le_mul_of_nonneg_right hg hu₀).trans_eq (sq _).symm)
end H1Head.Pascadi.W5.AllBands
end
end
/- H1AddScaleSavingReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
open Filter
def method {n : ℕ} (hn : 0 < n) (Y : ℝ) : Method where
  T₀ := 16
  C₀ := 8
  Y := Y
  ε := 1/(6*(n:ℝ))
  k := 36*n
  l := 3*n
  n := n
  h := n
  range := by norm_num
  small := by positivity
  unit := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact (div_le_one (by positivity)).mpr (by linarith only [h])
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
open AllBands
structure Samples (s : Shape) (Ψ : ℝ → ℂ) (H Y : ℝ) : Prop where
  pos : 0 < H
  span : (s.I:ℝ)/H ≤ Y
  size : ∀ i ∈ s.marks.H, ‖heightSample Ψ H i‖ ≤ 1
  support : ∀ i ∉ s.marks.H, heightSample Ψ H i = 0
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
variable {E N R L Q X Z : ℝ}
theorem bands_le (o : Overhead E) (hl : 1+log X ≤ E) (hn : 1 ≤ N) (hi : 5/4*N ≤ X) :
    0 ≤ Row.logBands N ∧ Row.logBands N ≤ E^2 := by
  have hh : 1 ≤ 5/4*N := by linarith only [hn]
  have hn' := zero_lt_one.trans_le hh
  have hlog := log_nonneg hh
  have hd : 0 < log (5/4:ℝ) := log_pos (by norm_num)
  have he := o.pos
  rw [Row.logBands]
  have h₁ : log (5/4*N)/log (5/4) ≤ 5*E := by
    refine (div_le_iff₀ hd).mpr ?_
    linarith only [hl,log_le_log hn' hi,mul_le_mul_of_nonneg_left log_fifth he.le]
  exact ⟨by positivity,by nlinarith only [h₁,o.large]⟩
theorem row_limits {x : ℝ} (hx : 512 ≤ x) (he : E ≤ x)
    (hn : 0 < N) (hr : 0 < R) (hl : 0 < L)
    (hn' : N ≤ x) (hr' : R ≤ x) (hl' : L ≤ x) :
    8*(N*R*L) ≤ x^12 ∧ 5/4*N ≤ x^12 ∧ E*(N^2*R^2*L) ≤ x^12 := by
  have hx' : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx'
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ x*(x*x*x) := by gcongr; linarith only [hx]
      _ = x^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx' (by decide)
  · calc
      _ ≤ x*x := by gcongr; linarith only [hx]
      _ = x^2 := (sq _).symm
      _ ≤ _ := pow_le_pow_right₀ hx' (by decide)
  · calc
      _ ≤ x*(x^2*x^2*x) := by gcongr
      _ = x^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx' (by decide)
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
open Filter AllBands
structure Regular (x : ℝ) (n : ℕ) (b : Fees) : Prop where
  global : GlobalScale x n 1
  fixed : Fixed b (liftEnvelope x n)
  extra : b.L*(1+4*π*(1+8))^2 ≤ liftScale x n
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
open AllBands
structure Profile (Ψ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ Ψ
  zero : Ψ 0 = 0
  size : ∀ y, ‖Ψ y‖ ≤ 1
  support : ∀ y, 2 < |y| → Ψ y = 0
def block {S : Finset ℕ} {L : ℕ} (hl : 8 ≤ L) (dy : Dyad S L) (H : ℝ) : Shape where
  S := S
  L := L
  A := -(⌊2*H⌋₊:ℤ)
  I := 2*⌊2*H⌋₊+1
  large := hl
  dyad := dy
  height := by omega
  origin := by omega
  start := by omega
variable {S : Finset ℕ} {L : ℕ} {H : ℝ} {Ψ : ℝ → ℂ}
theorem mem_block (hl : 8 ≤ L) (dy : Dyad S L) (H : ℝ) (i : ℤ) :
    i ∈ (block hl dy H).marks.H ↔ i.natAbs ≤ ⌊2*H⌋₊ := by
  simp only [Shape.marks,block,Additive.axis,mem_Ico]
  omega
theorem block_height (hl : 8 ≤ L) (dy : Dyad S L) (hh : 1/2 ≤ H) :
    ((block hl dy H).I:ℝ) ≤ 6*H := by
  simp only [block,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith only [hh,Nat.floor_le (by linarith only [hh] : 0 ≤ 2*H)]
theorem Profile.samples (hp : Profile Ψ) (hl : 8 ≤ L) (dy : Dyad S L) (hh : 1/2 ≤ H) :
    Samples (block hl dy H) Ψ H 6 := by
  have hh₀ : 0 < H := by linarith only [hh]
  refine ⟨hh₀,(div_le_iff₀ hh₀).mpr (block_height hl dy hh),fun _ _ => hp.size _,?_⟩
  intro i hi
  apply hp.support
  rw [abs_div,abs_of_pos hh₀,lt_div_iff₀ hh₀,← Int.cast_abs,← Nat.cast_natAbs]
  exact (Nat.floor_lt (by positivity : 0 ≤ 2*H)).mp
    (lt_of_not_ge (mt (mem_block hl dy H i).mpr hi))
theorem block_phase {u U M A F x : ℝ} {n : ℕ} (hl : 8 ≤ L) (dy : Dyad S L)
    (hh : 1/2 ≤ H) (hu : |u| ≤ U) (hm : 0 < M) (ha : 0 < A)
    (hcut : H ≤ F*A/M) (hf : (6*(U*F))^2 ≤ liftScale x n) :
    (|center (u*M/A)| *(block hl dy H).I)^2 ≤ liftScale x n := by
  have hh₀ : 0 < H := by linarith only [hh]
  have hv := height_phase_cut hu hm ha hh₀ hcut
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) hf
  linarith only [mul_le_mul_of_nonneg_left (block_height hl dy hh) (abs_nonneg (center (u*M/A))),hv]
end H1Head.Pascadi.W5.Third.Scale
end
end
/- H1AddDirectSavingReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
def Rectangles (m : WattReturn.Marks) (a : ℤ) (v : ℤ → ℂ) (B C W Y : ℝ) : Prop :=
  ∀ {T F : Finset ℤ} {Q : Finset ℕ}, (∀ t ∈ T, |(t:ℝ)| ≤ B) → OnBox Q F C W →
    FourthLimit a m.S m.H T F Q v Y
end H1Head.Pascadi.W5.Third
end
end
/- H1AddFlatReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
structure Cone (x E D c w L : ℝ) : Prop where
  diagonal : E^48*c*w^2 ≤ x*L
  step : E^196*c^2*w^2*L^3 ≤ x^2
  short : E^197*D^7*c^16*w^23*L^8 ≤ x^16
  radial : E^781*D^5*c^18*w^23*L^16 ≤ x^18
structure PhysicalSize (x E D c w L I B F : ℝ) : Prop where
  scale : 0 < x
  cost : 0 < E
  direct : 0 < D
  phase : 0 < c
  product : 0 < w
  mark : 0 < L
  height : 0 < I
  base : 0 < B
  frequency : 0 < F
  size : w ≤ B*L
  cut : I*F*x ≤ c*w^2
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
open AllBands Filter
def UniformRectangles (x : ℝ) (n : ℕ) (Ψ : ℝ → ℂ) : Prop :=
  ∀ {s : Shape} {a : ℤ} {N R Q H θ c w : ℝ},
    a.natAbs = 2 → Samples s Ψ H 6 → (|center θ| *s.I)^2 ≤ liftScale x n →
    0 < N → 1/2 ≤ R → 1 ≤ Q → Q ≤ N → 16 ≤ 4*N*R → N ≤ x → R ≤ x →
    liftEnvelope x n ≤ s.L → (s.L:ℝ) ≤ x →
    PhysicalSize x (liftEnvelope x n) (liftEnvelope x n^96) c w s.L s.I (4*N*R) (N/Q) →
    Cone x (liftEnvelope x n) (liftEnvelope x n^96) c w s.L →
    ∀ C ∈ Set.Icc (N*R*s.L) (8*(N*R*s.L)), ∀ W ∈ Set.Icc (1:ℝ) (N/Q),
      Rectangles s.marks a (heightTwist Ψ H θ) (4*N*R) C W
        (((liftEnvelope x n^9)⁻¹)^2*(N^2*R^2*s.L^3))
section
theorem uniform_rectangles (hEst : H1FourthEstimate) {n : ℕ} (hn : 0 < n) {Ψ : ℝ → ℂ} (pr : Profile Ψ) :
    ∀ᶠ x : ℝ in atTop, UniformRectangles x n Ψ :=
  by
  filter_upwards [hEst.moment n hn Ψ pr.smooth pr.zero pr.size pr.support] with x hab
  intro s a N R q H θ c u ha sm ph hN hR hq hqn hb hn' hr' hel hl p r C hC W hW T F Q ht hbox w hw
  have hS (i : ℕ) (hi : i ∈ s.S) : s.L ≤ i ∧ i ≤ 2*s.L := by
    exact_mod_cast And.intro (s.dyad.lower _ hi) (s.dyad.upper _ hi)
  have hF (f : ℤ) (hf : f ∈ F) := (mem_band (zero_lt_one.trans_le hW.1) f).mp (hbox.2 hf)
  have h := hab s.L s.I s.A a s.S Q T F N R q H θ c u C W s.large s.height s.origin
    s.start (by exact_mod_cast s.dyad.count) hS ha sm.pos sm.span sm.support ph
    hN hR hq hqn hb hn' hr' hel hl p.phase p.product p.size p.cut r.diagonal r.step
    r.short r.radial hC hW ht hbox.1 hF w hw
  simp only [fourth,one_mul]
  exact h
end
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Row
variable {d : ℕ} {N R T S : Finset ℕ}
theorem independent_rows {I : Finset Row} {D : ℝ} (hd : 0 < d)
    (hi : ∀ x ∈ I, x.Live d)
    (hm : ∀ x ∈ I, x.outer ∈ (N ×ˢ N ×ˢ R ×ˢ T ×ˢ S))
    (ht : ∀ n ∈ N, ∀ m ∈ N, (((n:ℤ)-m).natAbs.divisors.card:ℝ) ≤ D) :
    (I.card:ℝ) ≤ D*((N.card:ℝ)^2*(R.card:ℝ)*T.card*S.card) := by
  have hf (u : Outer) (hu : u ∈ (N ×ˢ N ×ˢ R ×ˢ T ×ˢ S)) :
      ((I.filter fun x => x.outer = u).card:ℝ) ≤ D := by
    have hc : (I.filter fun x => x.outer = u).card ≤ (diff u).divisors.card := by
      apply card_le_card_of_injOn q
      · intro x hx
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        rw [← he]
        exact (hi x hx).q_dvd hd
      · intro x hx y hy hq
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        obtain ⟨hy,he'⟩ := mem_filter.mp hy
        exact (hi x hx).unique (hi y hy) hd (he.trans he'.symm) hq
    simp only [mem_product] at hu
    exact (Nat.cast_le.mpr hc).trans (ht _ hu.1 _ hu.2.1)
  have h := sum_pull outer hm hf (g := fun _ => 1) (fun _ _ => zero_le_one)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul] at h
  exact h.trans_eq (by ring)
variable {X E A B L : ℝ} {I : Finset Row}
theorem initial_card {M : ℝ} (hm : 0 ≤ M) :
    ((Icc 1 ⌊M⌋₊).card:ℝ) ≤ M := by
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le hm
structure Flat (I : Finset Row) (d : ℕ) (A B L F : ℝ) : Prop where
  divisor : 0 < d
  numbers : 0 < A
  factors : 0 < B
  marks : 1 ≤ L
  freq : 1 ≤ F
  live : ∀ y ∈ I, y.Live d
  upper : ∀ y ∈ I, (y.n:ℝ) ≤ 2*A ∧ (y.m:ℝ) ≤ 2*A ∧ (y.r:ℝ) ≤ 2*B ∧
    (y.t:ℝ) ≤ 4*B*L ∧ y.z = 1
  product : ∀ y ∈ I, A*B*L ≤ y.c ∧ (y.c:ℝ) ≤ 8*(A*B*L)
  frequency : ∀ y ∈ I, (y.f.natAbs:ℝ) ≤ F
variable {F : ℝ}
theorem Flat.mono (h : Flat I d A B L F) {J : Finset Row} (hs : J ⊆ I) :
    Flat J d A B L F :=
  ⟨h.divisor,h.numbers,h.factors,h.marks,h.freq,fun _ hy => h.live _ (hs hy),
   fun _ hy => h.upper _ (hs hy),fun _ hy => h.product _ (hs hy),
   fun _ hy => h.frequency _ (hs hy)⟩
theorem Flat.b_le (h : Flat I d A B L F) {y : Row} (hy : y ∈ I) :
    (y.b:ℝ) ≤ 4*A*B := by
  obtain ⟨_,hm,hr,_⟩ := h.upper y hy
  rw [b,Nat.cast_mul]
  exact (mul_le_mul hm hr (Nat.cast_nonneg _) (by have := h.numbers; positivity)).trans_eq (by ring)
theorem Flat.count (h : Flat I d A B L F) (he : 0 ≤ E)
    (hdiv : ∀ n : ℕ, (n:ℝ) ≤ 2*A → (n.divisors.card:ℝ) ≤ E) :
    (I.card:ℝ) ≤ 32*E*(A^2*B^2*L) := by
  let U := Icc 1 ⌊2*A⌋₊
  let V := Icc 1 ⌊2*B⌋₊
  let J := Icc 1 ⌊4*B*L⌋₊
  have hx := h.numbers
  have hy := h.factors
  have hl := zero_lt_one.trans_le h.marks
  have hm (y : Row) (hy : y ∈ I) :
      y.outer ∈ U ×ˢ U ×ˢ V ×ˢ J ×ˢ ({1} : Finset ℕ) := by
    obtain ⟨hn,hm,hr,ht,hz⟩ := h.upper _ hy
    have hv := h.live _ hy
    simp only [outer,mem_product,U,V,J,mem_Icc,mem_singleton]
    exact ⟨⟨hv.n,Nat.le_floor hn⟩,⟨hv.m,Nat.le_floor hm⟩,
      ⟨hv.r,Nat.le_floor hr⟩,⟨hv.t,Nat.le_floor ht⟩,hz⟩
  have hu (n : ℕ) (hn : n ∈ U) : (n:ℝ) ≤ 2*A :=
    (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
  have hd (n : ℕ) (hn : n ∈ U) (m : ℕ) (hm : m ∈ U) :
      (((n:ℤ)-m).natAbs.divisors.card:ℝ) ≤ E := by
    apply hdiv
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_sub_le_iff]
    constructor <;> linarith only [hu n hn,hu m hm,Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m]
  have hc := independent_rows h.divisor h.live hm hd
  rw [card_singleton,Nat.cast_one,mul_one] at hc
  refine hc.trans ?_
  calc
    _ ≤ E*((2*A)^2*(2*B)*(4*B*L)) := by
      have hU : (U.card:ℝ) ≤ 2*A := initial_card (by positivity)
      have hV : (V.card:ℝ) ≤ 2*B := initial_card (by positivity)
      have hJ : (J.card:ℝ) ≤ 4*B*L := initial_card (by positivity)
      gcongr
    _ = _ := by ring
end Row
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Row
variable {d : ℕ} {a : ℤ} {N R L F E Z C W : ℝ}
variable {I : Finset Row} {m : WattReturn.Marks} {v : ℤ → ℂ}
theorem flat_root {X : ℝ} (hx : 0 ≤ X) (he : 0 ≤ E) (hz : 0 ≤ Z)
    (hl : 0 ≤ L) (hc : X ≤ 32*E*(N^2*R^2*L)) :
    √X*√((1:ℝ)^2*(E^3*(Z^2*(N^2*R^2*L^3)))) ≤ 6*E^2*Z*(N^2*R^2*L^2) := by
  rw [← sqrt_mul hx]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have hc' : X ≤ 36*E*(N^2*R^2*L) := hc.trans (by gcongr; norm_num)
  exact (mul_le_mul_of_nonneg_right hc' (by positivity :
    0 ≤ (1:ℝ)^2*(E^3*(Z^2*(N^2*R^2*L^3))))).trans_eq (by ring)
def partialSum (I : Finset Row) (m : WattReturn.Marks) (a : ℤ) (v : ℤ → ℂ)
    (P : Row → ℕ → Prop) (u : Row → ℂ) (w : ℕ → ℂ) :=
  sharpSum I m.S P w (fun y t => u y*column a m.H v y.point t)
theorem Flat.local_bound (h : Flat I d N R L F) (he : 0 ≤ E) (hz : 0 ≤ Z)
    (hdiv : ∀ n : ℕ, (n:ℝ) ≤ 8*(N*R*L) → (n.divisors.card:ℝ) ≤ E)
    (hn : 2*N ≤ 8*(N*R*L)) (hc : 0 < C) (hw : 0 < W)
    (hi : ∀ x ∈ I, C ≤ x.c ∧ (x.c:ℝ) ≤ 2*C ∧
      W ≤ x.f.natAbs ∧ (x.f.natAbs:ℝ) ≤ 5/4*W)
    (lim : Rectangles m a v (4*N*R) C W (Z^2*(N^2*R^2*L^3)))
    {u : Row → ℂ} (hu : ∀ y ∈ I, ‖u y‖ ≤ 1)
    {w : ℕ → ℂ} (hw' : ∀ t ∈ m.S, ‖w t‖ ≤ 1)
    {P : Row → ℕ → Prop} (hp : ChenNested I m.S P) :
    ‖partialSum I m a v P u w‖ ≤ (chenRankBits I:ℝ)*(6*E^2*Z*(N^2*R^2*L^2)) := by
  have hbt (t : ℤ) (ht : t ∈ bImage I) : |(t:ℝ)| ≤ 4*N*R := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    simpa only [Int.cast_natCast,Nat.abs_cast] using h.b_le hy
  have lim' := lim hbt (on_image hc hw hi)
  have hN := h.numbers
  have hR := h.factors
  have hl := zero_le_one.trans h.marks
  have hb : 4*N*R ≤ 8*(N*R*L) := by
    nlinarith only [mul_le_mul_of_nonneg_left h.marks (by positivity : 0 ≤ N*R),mul_pos hN hR]
  have hmem (y : Row) (hy : y ∈ I) : y.point ∈ rectangle (I.image c) (I.image f) (bImage I) :=
    mem_product.mpr ⟨mem_image_of_mem _ hy,mem_product.mpr
      ⟨mem_image_of_mem _ hy,mem_image_of_mem (fun t : Row => (t.b:ℤ)) hy⟩⟩
  have hcode (y : Cell) (hy : y ∈ rectangle (I.image c) (I.image f) (bImage I)) :
      ((I.filter fun z => z.point = y).card:ℝ) ≤ E^3 := by
    have ht := Nat.cast_le (α := ℝ) |>.mpr (code_bound h.divisor h.live y)
    rw [Nat.cast_mul,Nat.cast_mul] at ht
    simp only [rectangle,mem_product] at hy
    have hb' : (y.2.2.natAbs.divisors.card:ℝ) ≤ E := by
      apply hdiv
      rw [Nat.cast_natAbs,Int.cast_abs]
      exact (hbt _ hy.2.2).trans hb
    have hc' : (y.1.divisors.card:ℝ) ≤ E := by
      obtain ⟨t,ht,heq⟩ := mem_image.mp hy.1
      exact hdiv _ (heq ▸ (h.product t ht).2)
    exact ht.trans ((mul_le_mul hb' (mul_le_mul hc' hc' (Nat.cast_nonneg _) he)
      (by positivity) he).trans_eq (by ring))
  have hcard := h.count he (fun n ht => hdiv n (ht.trans hn))
  exact (pull_sharp (rectangular lim') point hmem (pow_nonneg he 3) hcode hu hw' hp).trans
    (mul_le_mul_of_nonneg_left (flat_root (Nat.cast_nonneg _) he hz hl hcard) (Nat.cast_nonneg _))
end Row
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Row
theorem fiber_partial {κ : Type*} [DecidableEq κ] (I : Finset Row) (J : Finset κ)
    (g : Row → κ) (hg : ∀ x ∈ I, g x ∈ J) (m : WattReturn.Marks) (a : ℤ)
    (v : ℤ → ℂ) (P : Row → ℕ → Prop) (u : Row → ℂ) (w : ℕ → ℂ) {Y : ℝ}
    (h : ∀ j ∈ J, ‖partialSum (I.filter fun x => g x = j) m a v P u w‖ ≤ Y) :
    ‖partialSum I m a v P u w‖ ≤ (J.card:ℝ)*Y := by
  unfold partialSum sharpSum at *
  rw [← sum_fiberwise_of_maps_to hg]
  exact (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))
theorem Flat.whole {d : ℕ} {a : ℤ} {N R L U E Z : ℝ} {I : Finset Row}
    {m : WattReturn.Marks} {v : ℤ → ℂ} (h : Flat I d N R L U)
    (he : 0 ≤ E) (hz : 0 ≤ Z)
    (hdiv : ∀ n : ℕ, (n:ℝ) ≤ 8*(N*R*L) → (n.divisors.card:ℝ) ≤ E)
    (hn : 2*N ≤ 8*(N*R*L))
    (hp : ∀ C ∈ Set.Icc (N*R*L) (8*(N*R*L)), ∀ W ∈ Set.Icc (1:ℝ) U,
      Rectangles m a v (4*N*R) C W (Z^2*(N^2*R^2*L^3)))
    {u : Row → ℂ} (hu' : ∀ x ∈ I, ‖u x‖ ≤ 1)
    {w : ℕ → ℂ} (hw : ∀ s ∈ m.S, ‖w s‖ ≤ 1)
    {P : Row → ℕ → Prop} (hP : ChenNested I m.S P) :
    ‖partialSum I m a v P u w‖ ≤ logBands U*((chenRankBits I:ℝ)*(6*E^2*Z*(N^2*R^2*L^2))) := by
  let A := N*R*L
  have ha : 0 < A := mul_pos (mul_pos h.numbers h.factors) (zero_lt_one.trans_le h.marks)
  have hu := h.freq
  have hc := h.product
  have hf := h.frequency
  have hcard := route_count ha hu hc (fun x hx => ⟨(h.live x hx).nz,hf x hx⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (by positivity))
  apply fiber_partial I (I.image (route A)) (route A) (fun _ hx => mem_image_of_mem _ hx)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  let C := A*width (route A x).1
  let W := width (route A x).2
  have hc' : 0 < C := mul_pos ha (width_pos _)
  have hw' : 0 < W := width_pos _
  have ht := route_box ha (hc x hx).1 (h.live x hx).nz
  have hC : C ∈ Set.Icc A (8*A) :=
    ⟨le_mul_of_one_le_right ha.le (width_one _),ht.1.trans (hc x hx).2⟩
  have hW : W ∈ Set.Icc (1:ℝ) U := ⟨width_one _,ht.2.2.1.trans (hf x hx)⟩
  let J := I.filter fun z => route A z = route A x
  have hJ : J ⊆ I := filter_subset _ _
  have hi : ∀ z ∈ J, C ≤ z.c ∧ (z.c:ℝ) ≤ 2*C ∧
      W ≤ z.f.natAbs ∧ (z.f.natAbs:ℝ) ≤ 5/4*W := by
    intro z hz
    have hb := route_box ha (hc z (hJ hz)).1 (h.live z (hJ hz)).nz
    rw [(mem_filter.mp hz).2] at hb
    exact hb
  refine ((h.mono hJ).local_bound he hz hdiv hn hc' hw' hi (hp C hC W hW)
    (fun z ht => hu' z (hJ ht)) hw (P := P)
    (fun z hz y hy => hP z (hJ hz) y (hJ hy))).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bits_mono hJ)) (by positivity)
end Row
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Row
open Scale
theorem Flat.rate {d : ℕ} {a : ℤ} {N R L F E x : ℝ} {I : Finset Row}
    {m : WattReturn.Marks} {v : ℤ → ℂ} (h : Flat I d N R L F)
    (o : Overhead E) (hx : 512 ≤ x) (hex : E ≤ x) (hnx : N ≤ x) (hrx : R ≤ x)
    (hlx : L ≤ x) (hr : 1/2 ≤ R) (hf : F ≤ N)
    (hlog : 1+log (x^12) ≤ E)
    (hdiv : ∀ n : ℕ, (n:ℝ) ≤ x^12 → (n.divisors.card:ℝ) ≤ E)
    (hp : ∀ C ∈ Set.Icc (N*R*L) (8*(N*R*L)), ∀ W ∈ Set.Icc (1:ℝ) F,
      Rectangles m a v (4*N*R) C W (((E^9)⁻¹)^2*(N^2*R^2*L^3)))
    {u : Row → ℂ} (hu : ∀ y ∈ I, ‖u y‖ ≤ 1)
    {w : ℕ → ℂ} (hw : ∀ t ∈ m.S, ‖w t‖ ≤ 1)
    {P : Row → ℕ → Prop} (hP : ChenNested I m.S P) :
    ‖partialSum I m a v P u w‖ ≤ 6*(N^2*R^2*L^2)/E^3 := by
  have hn := h.numbers
  have hr₀ := h.factors
  have hl := zero_lt_one.trans_le h.marks
  have he := o.pos
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  obtain ⟨h₁,h₂,_⟩ := row_limits hx hex hn hr₀ hl hnx hrx hlx
  have h₃ : 2*N ≤ 8*(N*R*L) := by
    nlinarith only [mul_le_mul_of_nonneg_left hr hn.le,
      mul_le_mul_of_nonneg_left h.marks (mul_pos hn hr₀).le,hn]
  have hc : (I.card:ℝ) ≤ x^12 := by
    refine (h.count he.le (fun n ht => hdiv n (ht.trans (h₃.trans h₁)))).trans ?_
    calc
      _ ≤ x*x*(x^2*x^2*x) := by gcongr; linarith only [hx]
      _ = x^7 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx₁ (by decide)
  have hb : (chenRankBits I:ℝ) ≤ E^2 := by
    refine le_trans ?_ (log_depth o hlog (one_le_pow₀ hx₁) le_rfl)
    exact Nat.cast_le.mpr (Nat.add_le_add_right (Nat.log_mono_right (Nat.le_floor hc)) _)
  have hb' := (bands_le o hlog h.freq
    ((mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 5/4)).trans h₂)).2
  refine (h.whole he.le (by positivity) (fun n ht => hdiv n (ht.trans h₁)) h₃ hp hu hw hP).trans ?_
  calc
    _ ≤ E^2*(E^2*(6*E^2*(E^9)⁻¹*(N^2*R^2*L^2))) :=
      mul_le_mul hb' (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity) (sq_nonneg _)
    _ = _ := by field_simp
end Row
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
open Scale AllBands Filter H1Head.Pascadi.WattReturn
def Operator (I : Finset Row) (S : Finset ℕ) (K : Row → ℕ → ℂ) (Y : ℝ) : Prop :=
  ∀ (u : Row → ℂ), (∀ y ∈ I, ‖u y‖ ≤ 1) → ∀ (w : ℕ → ℂ), (∀ s ∈ S, ‖w s‖ ≤ 1) →
    ∀ (P : Row → ℕ → Prop), ChenNested I S P →
    ‖sharpSum I S P w (fun y t => u y*K y t)‖ ≤ Y
def FlatSaving (x : ℝ) (n : ℕ) (Ψ : ℝ → ℂ) : Prop :=
  ∀ {s : Scale.Shape} {a : ℤ} {N R Q H θ c W : ℝ} {d : ℕ} {J : Finset Row},
    a.natAbs = 2 → Samples s Ψ H 6 → (|center θ| *s.I)^2 ≤ liftScale x n →
    Row.Flat J d N R s.L (N/Q) → 1/2 ≤ R → 1 ≤ Q → 16 ≤ 4*N*R → N ≤ x → R ≤ x →
    liftEnvelope x n ≤ s.L → (s.L:ℝ) ≤ x →
    PhysicalSize x (liftEnvelope x n) (liftEnvelope x n^96) c W s.L s.I (4*N*R) (N/Q) →
    Cone x (liftEnvelope x n) (liftEnvelope x n^96) c W s.L →
    Operator J s.S (fun y t => column a s.marks.H (heightTwist Ψ H θ) y.point t)
      (6*(N^2*R^2*s.L^2)/liftEnvelope x n^3)
section
theorem flat_saving (hEst : H1FourthEstimate) {n : ℕ} (hn : 0 < n) {Ψ : ℝ → ℂ} (pr : Profile Ψ) :
    ∀ᶠ x : ℝ in atTop, FlatSaving x n Ψ := by
  filter_upwards [(uniform_rectangles (hEst := hEst)) hn pr,
    eventually_global hn (max ((2:ℝ)^40) wattReferenceDiagonal)] with x hu h
  have ho : Overhead (liftEnvelope x n) :=
    ⟨(le_max_left _ _).trans h.fixed,(le_max_right _ _).trans h.fixed⟩
  intro s a N R Q H θ c W d J ha sm hph hJ hr hq hb hnx hrx hel hlx p r u hu' w hw P hP
  have hnq := (one_le_div (zero_lt_one.trans_le hq)).mp hJ.freq
  have hp := hu ha sm hph hJ.numbers hr hq hnq hb hnx hrx hel hlx p r
  exact hJ.rate ho h.base (hel.trans hlx) hnx hrx hlx hr
    (div_le_self hJ.numbers.le hq) h.logarithm h.divisors hp hu' hw hP
end
end H1Head.Pascadi.W5.Third
end
end
/- H1AddFlatStageReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open scoped FourierTransform
theorem cancel_common {k i j n m : ℕ} {a y f : ℤ} (hk : 0 < k)
    (hf : f*(k:ℤ) = (n:ℤ)-m)
    (hn : Int.ModEq (k*i:ℕ) (y*n) a) (hm : Int.ModEq (k*j:ℕ) (y*m) a) :
    ∃ u : ℤ, y*n = a+(k:ℤ)*i*u ∧ Int.ModEq (n*j:ℕ) ((m:ℤ)*i*u) (a*f) := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp hn.symm
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hm.symm
  rw [Nat.cast_mul] at hu hv
  refine ⟨u,by linarith only [hu],Int.modEq_iff_dvd.mpr ⟨-v,?_⟩⟩
  rw [Nat.cast_mul]
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hk.ne')
  linear_combination a*hf + (m:ℤ)*hu - (n:ℤ)*hv
theorem fraction {k i j n : ℕ} {a y u : ℤ} (hk : 0 < k) (hi : 0 < i)
    (hj : 0 < j) (hn : 0 < n) (hu : y*n = a+(k:ℤ)*i*u) :
    (y:ℝ)/(k*(i*j):ℕ) = (u:ℝ)/(n*j:ℕ) + (a:ℝ)/((n:ℝ)*(k*(i*j):ℕ)) := by
  have he : (y:ℝ)*n = a+(k:ℝ)*i*u := by exact_mod_cast hu
  push_cast
  field_simp
  linarith only [he]
theorem exact_split {k i j n m : ℕ} {a f : ℤ} (hk : 0 < k) (hi : 0 < i)
    (hj : 0 < j) (hn : 0 < n) (hij : i.Coprime j)
    (hf : f*(k:ℤ) = (n:ℤ)-m) (hp : WCompatible (k*i) (k*j) n m) :
    ∃ u : ℤ, let D := (k*i).lcm (k*j)
      (productCRTResidue (k*i) (k*j) n m a:ℝ)/D =
        (u:ℝ)/(n*j:ℕ) + (a:ℝ)/((n:ℝ)*D) ∧
      Int.ModEq (n*j:ℕ) ((m:ℤ)*i*u) (a*f) := by
  obtain ⟨ha,hb,_⟩ := productCRTResidue_spec a hp
  obtain ⟨u,hu,hv⟩ := cancel_common hk hf ha hb
  refine ⟨u,?_,hv⟩
  rw [Nat.lcm_mul_left,hij.lcm_eq_mul]
  exact fraction hk hi hj hn hu
theorem character {c : ℕ} [NeZero c] {b a f u : ℤ} {s : ℕ}
    (hu : Int.ModEq c (b*s*u) (a*f))
    (hb : IsUnit (b:ZMod c)) (hs : c.Coprime s) (h : ℤ) :
    fourier h (((u:ℝ)/c:ℝ):UnitAddCircle) =
      ZMod.stdAddChar ((a:ZMod c)*(h:ZMod c)*(f:ZMod c)*((b:ZMod c)*(s:ZMod c))⁻¹) := by
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hu
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_mul] at he
  have hi := hb.mul ((ZMod.isUnit_iff_coprime _ _).mpr hs.symm)
  have he' : (a:ZMod c)*(h:ZMod c)*(f:ZMod c)*((b:ZMod c)*(s:ZMod c))⁻¹ =
      ((h*u:ℤ):ZMod c) := by
    rw [mul_right_comm (a:ZMod c),← he,Int.cast_mul]
    calc
      _ = (h:ZMod c)*(u:ZMod c)*(((b:ZMod c)*(s:ZMod c))*((b:ZMod c)*(s:ZMod c))⁻¹) := by ring
      _ = _ := by rw [ZMod.mul_inv_of_unit _ hi,mul_one]
  rw [he',ZMod.stdAddChar_coe,fourier_coe_apply]
  push_cast
  apply congrArg Complex.exp
  ring
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
def shift (M : ℝ) (a : ℤ) (n : ℕ) := (a:ℝ)/((n:ℝ)*M)
def smooth (M A : ℝ) (a : ℤ) (n D : ℕ) (t : ℝ) := dyadicCutoff ((D:ℝ)/A*t+shift M a n)
def twist (M A t : ℝ) := -(M/A)*t
theorem linear_eq (x : ℝ) (h : ℤ) : fourier h (x:UnitAddCircle) = linear x h := by
  rw [fourier_coe_apply,linear,Additive.wave,fourierChar_apply]
  push_cast
  apply congrArg Complex.exp
  ring
theorem shift_le {M : ℝ} {a : ℤ} {n : ℕ} (hm : 4 ≤ M) (ha : a.natAbs = 2) (hn : 0 < n) :
    |shift M a n| ≤ 1/2 := by
  have hm' : 0 < M := by linarith
  rw [shift,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)*M),← Int.cast_abs,← Nat.cast_natAbs,
    ha,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hm,le_mul_of_one_le_left hm'.le hn']
theorem smooth_zero {M A : ℝ} {a : ℤ} {n D : ℕ} (hm : 4 ≤ M) (ha : a.natAbs = 2)
    (hn : 0 < n) (hA : 0 < A) (hD : A ≤ D) {t : ℝ} (ht : t ∉ Set.Icc (0:ℝ) 8) :
    smooth M A a n D t = 0 := by
  have hs := abs_le.mp (shift_le hm ha hn)
  have hq := (one_le_div hA).mpr hD
  have hq' := zero_lt_one.trans_le hq
  by_contra hne
  obtain ⟨h₁,h₂⟩ := dyadicCutoff_tsupport_subset
    (subset_closure (show (D:ℝ)/A*t+shift M a n ∈ Function.support dyadicCutoff from hne))
  have ht₀ := nonneg_of_mul_nonneg_right
    (by linarith only [h₁,hs.2] : 0 ≤ (D:ℝ)/A*t) hq'
  exact ht ⟨ht₀,by linarith only [h₂,hs.1,le_mul_of_one_le_left ht₀ hq]⟩
theorem affine {M A : ℝ} {a y u : ℤ} {n D c : ℕ} (hm : 4 ≤ M) (ha : a.natAbs = 2)
    (hn : 0 < n) (hA : 0 < A) (hD : A ≤ D)
    (he : (y:ℝ)/D = (u:ℝ)/c+(a:ℝ)/((n:ℝ)*D)) (i : ℤ) (hi : i ≠ 0) :
    dyadicCutoffPoissonRemainder (M/D) ((y:ℝ)/D) i =
    ((M/A:ℝ):ℂ) * ∫ t in Set.Icc (0:ℝ) 8, (smooth M A a n D t:ℂ) *
      (linear (twist M A t) i * fourier i (((u:ℝ)/c:ℝ):UnitAddCircle)) := by
  have hD₀ := hA.trans_le hD
  have hm' : 0 < M := by linarith
  have he' : M/D = (M/A)/((D:ℝ)/A) := by field_simp
  have hδ : (a:ℝ)/((n:ℝ)*D) = shift M a n*((M/A)/((D:ℝ)/A)) := by
    rw [← he',shift]
    field_simp
  rw [dyadicCutoffPoissonRemainder,if_neg hi,he,he',hδ,AddCircle.coe_add,
      chenFourier_affine (by positivity),Complex.real_smul]
  simp_rw [linear_eq]
  congr 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  rw [smooth_zero hm ha hn hA hD ht,Complex.ofReal_zero,zero_mul]
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
def left (d : ℕ) (y : Row) (s : ℕ) := d*y.q*(y.r*s)
def right (d : ℕ) (y : Row) := d*y.q*y.t
def stride (d : ℕ) (y : Row) := d*y.q*(y.r*y.t)
def size (d : ℕ) (y : Row) (s : ℕ) := stride d y*s
structure Valid (d : ℕ) (y : Row) : Prop extends y.Live d where
  common : 0 < d
  last : y.z = 1
  pair : y.n.Coprime y.m
  first : y.n.Coprime (d*y.q*y.r)
  second : y.m.Coprime (d*y.q*y.t)
  split : y.r.Coprime y.t
namespace Valid
variable {d : ℕ} {y : Row} (h : Valid d y)
theorem code (h : Valid d y) : y.c = y.n*y.t := by rw [Row.c,h.last,mul_one]
theorem units (h : Valid d y) : y.b.Coprime y.c := by
  rw [h.code,Row.b,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  exact ⟨⟨h.pair.symm,(Nat.coprime_mul_iff_right.mp h.second).2⟩,
    (Nat.coprime_mul_iff_right.mp h.first).2.symm,h.split⟩
theorem unit_cast (h : Valid d y) : IsUnit ((y.b:ℤ):ZMod y.c) := by
  rw [Int.cast_natCast]
  exact (ZMod.isUnit_iff_coprime _ _).mpr h.units
theorem compatible (h : Valid d y) {s : ℕ} (hs : y.c.Coprime s) :
    WCompatible (left d y s) (right d y) y.n y.m ∧
    (y.r*s).Coprime y.t ∧ (left d y s).lcm (right d y) = size d y s := by
  rw [h.code] at hs
  obtain ⟨hn,ht⟩ := Nat.coprime_mul_iff_left.mp hs
  have hrt := Nat.coprime_mul_iff_left.mpr (And.intro h.split ht.symm)
  have hm : Nat.ModEq (d*y.q) y.n y.m :=
    (Nat.modEq_iff_dvd.mpr (show ((d*y.q:ℕ):ℤ) ∣ (y.n:ℤ)-y.m from
      ⟨y.f,by rw [← h.relation,mul_comm]⟩) : Nat.ModEq (d*y.q) y.m y.n).symm
  refine ⟨⟨?_,h.second,?_⟩,hrt,?_⟩
  · rw [left,← mul_assoc]
    exact Nat.coprime_mul_iff_right.mpr ⟨h.first,hn⟩
  · rw [left,right,Nat.gcd_mul_left,hrt.gcd_eq_one,mul_one]
    exact hm
  · rw [left,right,Nat.lcm_mul_left,hrt.lcm_eq_mul,size,stride]
    ring
theorem translate (h : Valid d y) (a : ℤ) {s : ℕ} (hs : 0 < s) (hc : y.c.Coprime s) :
    ∃ u : ℤ, (productCRTResidue (left d y s) (right d y) y.n y.m a:ℝ)/size d y s =
      (u:ℝ)/y.c+(a:ℝ)/((y.n:ℝ)*size d y s) ∧
      Int.ModEq y.c ((y.b:ℤ)*s*u) (a*y.f) := by
  obtain ⟨hp,hij,hl⟩ := h.compatible hc
  obtain ⟨u,he,hu⟩ := exact_split (a := a) (Nat.mul_pos h.common h.q) (Nat.mul_pos h.r hs)
    h.t h.n hij h.relation hp
  refine ⟨u,?_,?_⟩
  · rw [h.code,← hl]
    exact he
  · rw [h.code,Row.b,Nat.cast_mul y.m y.r,mul_assoc (y.m:ℤ) (y.r:ℤ) (s:ℤ),← Nat.cast_mul y.r s]
    exact hu
end Valid
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
def raw (M : ℝ) (a : ℤ) (d : ℕ) (y : Row) (s : ℕ) (H : Finset ℤ) (v : ℤ → ℂ) :=
  if y.c.Coprime s then
    ∑ i ∈ H, v i * wPoissonFrequency M a (left d y s) (right d y) y.n y.m i
  else 0
def shifted (v : ℤ → ℂ) (M A t : ℝ) (i : ℤ) := v i * linear (twist M A t) i
def kernel (M A : ℝ) (a : ℤ) (d : ℕ) (y : Row) (s : ℕ) (H : Finset ℤ) (v : ℤ → ℂ) (t : ℝ) :=
  (smooth M A a y.n (size d y s) t:ℂ) * column a H (shifted v M A t) y.point s
theorem continuous_smooth (M A : ℝ) (a : ℤ) (n D : ℕ) :
    Continuous (smooth M A a n D) :=
  dyadicCutoff_contDiff.continuous.comp ((continuous_const.mul continuous_id').add continuous_const)
theorem continuous_shifted (v : ℤ → ℂ) (M A : ℝ) (i : ℤ) :
    Continuous fun t => shifted v M A t i := by
  simp only [shifted,linear,Additive.wave,fourierChar_apply,twist]
  fun_prop
theorem continuous_kernel (M A : ℝ) (a : ℤ) (d : ℕ) (y : Row) (s : ℕ)
    (H : Finset ℤ) (v : ℤ → ℂ) :
    Continuous (kernel M A a d y s H v) := by
  refine (Complex.continuous_ofReal.comp (continuous_smooth M A a y.n (size d y s))).mul ?_
  change Continuous fun t => column a H (shifted v M A t) y.point s
  by_cases hc : y.c = 0
  · simp [column,Row.point,hc]; exact continuous_const
  let _ : NeZero y.c := ⟨hc⟩
  conv =>
    arg 1
    ext t
    unfold column Row.point
    dsimp only
    rw [dif_neg hc]
  by_cases hb : IsUnit ((y.b:ℤ):ZMod y.c)
  · simp only [if_pos hb]
    apply continuous_finsetSum
    intro i _
    by_cases hs : s.Coprime a.natAbs ∧ y.c.Coprime s
    · simp only [if_pos hs]
      exact (continuous_shifted v M A i).mul continuous_const
    · simp only [if_neg hs]
      exact continuous_const
  · simp only [if_neg hb]
    exact continuous_const
theorem raw_eq {M A : ℝ} {a : ℤ} {d s : ℕ} {y : Row} {H : Finset ℤ} {v : ℤ → ℂ}
    (h : Valid d y) (hs : 0 < s) (hs' : s.Coprime a.natAbs)
    (hm : 4 ≤ M) (ha : a.natAbs = 2) (hA : 0 < A) (hD : A ≤ size d y s)
    (hv : v 0 = 0) :
    raw M a d y s H v =
      ((M/A:ℝ):ℂ) * ∫ t in Set.Icc (0:ℝ) 8, kernel M A a d y s H v t := by
  let _ : NeZero y.c := ⟨h.c_pos.ne'⟩
  by_cases hc : y.c.Coprime s
  swap
  · simp [raw,kernel,column,Row.point,h.c_pos.ne',hc]
  have hd := (h.compatible hc).2.2
  obtain ⟨u,he,hu⟩ := h.translate a hs hc
  let z := (((u:ℝ)/y.c:ℝ):UnitAddCircle)
  let F := fun i t => (smooth M A a y.n (size d y s) t:ℂ) *
    (shifted v M A t i * fourier i z)
  have hct (i : ℤ) : Continuous (F i) :=
    (Complex.continuous_ofReal.comp (continuous_smooth _ _ _ _ _)).mul
      ((continuous_shifted _ _ _ i).mul continuous_const)
  have hk (t : ℝ) : kernel M A a d y s H v t = ∑ i ∈ H, F i t := by
    unfold kernel column Row.point
    dsimp only
    rw [dif_neg h.c_pos.ne',if_pos h.unit_cast]
    simp only [if_pos (And.intro hs' hc),mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← character hu h.unit_cast hc i]
  simp_rw [hk]
  rw [integral_finsetSum H (fun i _ => (hct i).integrableOn_Icc),mul_sum,raw,if_pos hc]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · simp [F,shifted,hi,hv]
  rw [wPoissonFrequency,hd,affine hm ha h.n hA hD he i hi,mul_left_comm (v i),
    ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  unfold F shifted z
  ring
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Operator
variable {I : Finset Row} {S : Finset ℕ} {K : Row → ℕ → ℂ} {Y A : ℝ}
theorem bounded (h : Operator I S K Y) (ha : 0 < A) {u : Row → ℂ}
    (hu : ∀ y ∈ I, ‖u y‖ ≤ A) {w : ℕ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) :
    ‖∑ y ∈ I, ∑ s ∈ S, w s*(u y*K y s)‖ ≤ A*Y := by
  let z (y : Row) := u y/(A:ℂ)
  have hz (y : Row) (hy : y ∈ I) : ‖z y‖ ≤ 1 := by
    unfold z
    rw [norm_div,Complex.norm_of_nonneg ha.le,div_le_one ha]
    exact hu _ hy
  have hh := h z hz w hw (fun _ _ => True) (fun _ _ _ _ => Or.inl fun _ _ h => h)
  simp only [sharpSum,if_true] at hh
  have he : (∑ y ∈ I, ∑ s ∈ S, w s*(u y*K y s)) =
      (A:ℂ)*(∑ y ∈ I, ∑ s ∈ S, w s*(z y*K y s)) := by
    simp only [mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun s _ => ?_
    have hA : (A:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    unfold z
    field_simp
  rw [he,norm_mul,Complex.norm_of_nonneg ha.le]
  exact mul_le_mul_of_nonneg_left hh ha.le
theorem initial (g : ℕ → ℂ) {s B : ℕ} (hs : s ≤ B) :
    g s = g 0 + ∑ i ∈ range B, if i < s then g (i+1)-g i else 0 := by
  have hf : (range B).filter (fun i => i < s) = range s := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,hf,sum_range_sub,add_sub_cancel]
theorem telescope (h : Operator I S K Y) {L : ℕ} (hl : 0 < L) (hS : ∀ s ∈ S, s ≤ 2*L)
    {D : ℝ} (hd : 0 < D) {g : Row → ℕ → ℂ}
    (hg : ∀ y ∈ I, ‖g y 0‖ ≤ 1)
    (hg' : ∀ y ∈ I, ∀ i ∈ range (2*L), ‖g y (i+1)-g y i‖ ≤ D/L)
    {u : Row → ℂ} (hu : ∀ y ∈ I, ‖u y‖ ≤ 1)
    {w : ℕ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) :
    ‖∑ y ∈ I, ∑ s ∈ S, u y*w s*(g y s*K y s)‖ ≤ (1+2*D)*Y := by
  let b (y : Row) := u y*g y 0
  let v (i : ℕ) (s : ℕ) := if i < s then w s else 0
  let z (i : ℕ) (y : Row) := u y*(g y (i+1)-g y i)
  have hb (y : Row) (hy : y ∈ I) : ‖b y‖ ≤ 1 := by
    unfold b
    rw [norm_mul]
    exact mul_le_one₀ (hu y hy) (norm_nonneg _) (hg y hy)
  have hz (i : ℕ) (hi : i ∈ range (2*L)) (y : Row) (hy : y ∈ I) : ‖z i y‖ ≤ D/L := by
    unfold z
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu y hy)).trans (hg' y hy i hi)
  have hv (i s : ℕ) (hs : s ∈ S) : ‖v i s‖ ≤ 1 := by
    unfold v
    split_ifs
    · exact hw _ hs
    · simp
  have he : (∑ y ∈ I, ∑ s ∈ S, u y*w s*(g y s*K y s)) =
      (∑ y ∈ I, ∑ s ∈ S, w s*(b y*K y s)) +
      ∑ i ∈ range (2*L), ∑ y ∈ I, ∑ s ∈ S, v i s*(z i y*K y s) := by
    rw [sum_comm (s := range (2*L)) (t := I),← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_comm (s := range (2*L)) (t := S),← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [initial (g y) (hS _ hs),add_mul,mul_add,sum_mul,mul_sum]
    congr 1
    · unfold b; ring
    · refine sum_congr rfl fun i _ => ?_
      unfold v z
      split_ifs <;> ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (h.bounded zero_lt_one hb hw)
    ((norm_sum_le _ _).trans (sum_le_sum fun i hi => h.bounded (by positivity) (hz i hi) (hv i)))).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  <;> ring
end Operator
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
def Amplitude (D : ℝ) : Prop :=
  ∀ {M A t : ℝ} {a : ℤ} {d L : ℕ} {y : Row},
    Valid d y → 0 < L → 4 ≤ M → a.natAbs = 2 → 0 < A → t ∈ Set.Icc (0:ℝ) 8 →
    (stride d y:ℝ)*L ≤ 32*A → ∀ i ∈ range (2*L),
    ‖(smooth M A a y.n (size d y (i+1)) t:ℂ)-(smooth M A a y.n (size d y i) t:ℂ)‖ ≤ D/L
theorem amplitude : ∃ D > (0:ℝ), Amplitude D := by
  obtain ⟨K,hK⟩ := dyadicCutoff_contDiff.contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_Icc (-1:ℝ) 513) isCompact_Icc
  refine ⟨1+256*(K:ℝ),by positivity,?_⟩
  intro M A t a d L y hy hl hm ha hA ht he i hi
  let z (j : ℕ) := (size d y j:ℝ)/A*t+shift M a y.n
  have h₀ := abs_le.mp (shift_le hm ha hy.n)
  have ht₀ := ht.1
  have hL : 0 < (L:ℝ) := by exact_mod_cast hl
  have hsize (j : ℕ) (hj : j ≤ 2*L) : z j ∈ Set.Icc (-1:ℝ) 513 := by
    have hc : (j:ℝ) ≤ 2*L := by exact_mod_cast hj
    have hb : (size d y j:ℝ)/A ≤ 64 := by
      rw [div_le_iff₀ hA,size,Nat.cast_mul]
      linarith only [he,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (stride d y))]
    have hp : 0 ≤ (size d y j:ℝ)/A*t := by positivity
    have hu := mul_le_mul hb ht.2 ht₀ (by norm_num)
    unfold z
    constructor <;> linarith only [hp,hu,h₀.1,h₀.2]
  have hi' := mem_range.mp hi
  have hh := hK.dist_le_mul _ (hsize (i+1) hi') _ (hsize i hi'.le)
  rw [Real.dist_eq,Real.dist_eq,show z (i+1)-z i = (stride d y:ℝ)/A*t by
        unfold z size; push_cast; ring,abs_of_nonneg (show 0 ≤ (stride d y:ℝ)/A*t by positivity)] at hh
  have hb : (stride d y:ℝ)/A*t ≤ 256/L := by
    rw [le_div_iff₀ hL,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hA]
    linarith only [mul_le_mul he ht.2 ht₀ (by positivity)]
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine hh.trans ((mul_le_mul_of_nonneg_left hb K.coe_nonneg).trans ?_)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hL.le
theorem kernel_bound {M A Y D t : ℝ} {a : ℤ} {d L : ℕ}
    {J : Finset Row} {S : Finset ℕ} {H : Finset ℤ} {v : ℤ → ℂ}
    (hd : 0 < D) (hv : Amplitude D) (hl : 0 < L) (hm : 4 ≤ M) (ha : a.natAbs = 2)
    (hA : 0 < A) (ht : t ∈ Set.Icc (0:ℝ) 8)
    (hy : ∀ y ∈ J, Valid d y) (hc : ∀ y ∈ J, (stride d y:ℝ)*L ≤ 32*A)
    (hs : ∀ s ∈ S, s ≤ 2*L)
    (hp : Operator J S (fun y s => column a H (shifted v M A t) y.point s) Y)
    {u : Row → ℂ} (hu : ∀ y ∈ J, ‖u y‖ ≤ 1)
    {w : ℕ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) :
    ‖∑ y ∈ J, ∑ s ∈ S, u y*w s*kernel M A a d y s H v t‖ ≤ (1+2*D)*Y := by
  refine Operator.telescope hp hl hs hd (g := fun y s => (smooth M A a y.n (size d y s) t:ℂ))
    (fun y _ => ?_) (fun y h => hv (hy y h) hl hm ha hA ht (hc y h)) hu hw
  dsimp only [smooth]
  rw [Complex.norm_of_nonneg (dyadicCutoff_nonneg _)]
  exact dyadicCutoff_le_one _
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
theorem sum_integral {M A : ℝ} {a : ℤ} {d : ℕ} {J : Finset Row} {S : Finset ℕ}
    {H : Finset ℤ} {v : ℤ → ℂ} (hm : 4 ≤ M) (ha : a.natAbs = 2) (hA : 0 < A)
    (hy : ∀ y ∈ J, Valid d y) (hs : ∀ s ∈ S, 0 < s ∧ s.Coprime a.natAbs)
    (hD : ∀ y ∈ J, ∀ s ∈ S, A ≤ size d y s) (hv : v 0 = 0)
    (u : Row → ℂ) (w : ℕ → ℂ) :
    (∑ y ∈ J, ∑ s ∈ S, u y*w s*raw M a d y s H v) =
      ((M/A:ℝ):ℂ) * ∫ t in Set.Icc (0:ℝ) 8, ∑ y ∈ J, ∑ s ∈ S, u y*w s*kernel M A a d y s H v t := by
  have ht (y : Row) (s : ℕ) : Continuous (fun t => u y*w s*kernel M A a d y s H v t) :=
    continuous_const.mul (continuous_kernel M A a d y s H v)
  have hct (y : Row) : Continuous (fun t => ∑ s ∈ S, u y*w s*kernel M A a d y s H v t) :=
    continuous_finsetSum S (fun s _ => ht y s)
  rw [integral_finsetSum J (fun y _ => (hct y).integrableOn_Icc),mul_sum]
  refine sum_congr rfl fun y h => ?_
  rw [integral_finsetSum S (fun s _ => (ht y s).integrableOn_Icc),mul_sum]
  refine sum_congr rfl fun s h' => ?_
  rw [raw_eq (hy y h) (hs s h').1 (hs s h').2 hm ha hA (hD y h s h') hv,
    integral_const_mul,mul_left_comm]
theorem raw_bound {M A Y D : ℝ} {a : ℤ} {d L : ℕ}
    {J : Finset Row} {S : Finset ℕ} {H : Finset ℤ} {v : ℤ → ℂ}
    (hd : 0 < D) (hv : Amplitude D) (hl : 0 < L) (hm : 4 ≤ M) (ha : a.natAbs = 2)
    (hA : 0 < A) (hy : ∀ y ∈ J, Valid d y)
    (hc : ∀ y ∈ J, (stride d y:ℝ)*L ≤ 32*A)
    (hs : ∀ s ∈ S, 0 < s ∧ s.Coprime a.natAbs) (hs' : ∀ s ∈ S, s ≤ 2*L)
    (hD : ∀ y ∈ J, ∀ s ∈ S, A ≤ size d y s) (hv₀ : v 0 = 0)
    (hp : ∀ t ∈ Set.Icc (0:ℝ) 8, Operator J S
      (fun y s => column a H (shifted v M A t) y.point s) Y)
    {u : Row → ℂ} (hu : ∀ y ∈ J, ‖u y‖ ≤ 1)
    {w : ℕ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) :
    ‖∑ y ∈ J, ∑ s ∈ S, u y*w s*raw M a d y s H v‖ ≤ M/A*((1+2*D)*Y*8) := by
  have hm' : 0 < M := by linarith only [hm]
  rw [sum_integral hm ha hA hy hs hD hv₀,norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ M/A)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0:ℝ) 8)
    measure_Icc_lt_top (fun t ht => kernel_bound hd hv hl hm ha hA ht hy hc hs' (hp t ht) hu hw)
  norm_num only [Real.volume_real_Icc,sub_zero,max_eq_left (show (0:ℝ) ≤ 8 by norm_num)] at h
  exact h
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Scale
theorem Cone.shrink {x E D c w L d T : ℝ} (r : Cone x E D (2*c) (d*w) T)
    (hx : 0 < x) (he : 0 < E) (hd₀ : 0 < D) (hc : 0 < c) (hw : 0 < w)
    (hl : 0 < L) (hd : 1 ≤ d) (hlt : L ≤ T) (ht : T ≤ 2*d*L) :
    Cone x E D (c*d) w L := by
  have hd' := zero_lt_one.trans_le hd
  have h₁ : c*d*w ≤ (2*c)*(d*w) := by nlinarith only [mul_pos (mul_pos hc hd') hw]
  have h₂ (k : ℕ) (hk : k ≤ 23) : (c*d)^k*w^23 ≤ (2*c)^k*(d*w)^23 := by
    rw [mul_pow c d, mul_pow d w,← mul_assoc]
    have hcc : c ≤ 2*c := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hc.le hcc k)
      (pow_le_pow_right₀ hd hk) (by positivity) (by positivity)) (by positivity)
  constructor
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*d)
    calc
      _ = E^48*(2*c)*(d*w)^2 := by ring
      _ ≤ x*T := r.diagonal
      _ ≤ x*(2*d*L) := mul_le_mul_of_nonneg_left ht hx.le
      _ = _ := by ring
  · calc
      _ = E^196*(c*d*w)^2*L^3 := by ring
      _ ≤ E^196*((2*c)*(d*w))^2*T^3 := by gcongr
      _ = E^196*(2*c)^2*(d*w)^2*T^3 := by ring
      _ ≤ _ := r.step
  · rw [mul_assoc (E^197*D^7) ((c*d)^16) (w^23)]
    have hs := r.short
    rw [mul_assoc (E^197*D^7) ((2*c)^16) ((d*w)^23)] at hs
    exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (h₂ 16 (by decide)) (by positivity))
      (pow_le_pow_left₀ hl.le hlt _) (by positivity) (by positivity)) hs
  · rw [mul_assoc (E^781*D^5) ((c*d)^18) (w^23)]
    have hs := r.radial
    rw [mul_assoc (E^781*D^5) ((2*c)^18) ((d*w)^23)] at hs
    exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (h₂ 18 (by decide)) (by positivity))
      (pow_le_pow_left₀ hl.le hlt _) (by positivity) (by positivity)) hs
theorem mark_forced {x E c d w T S : ℝ} (hx : 0 < x) (he : 1 ≤ E) (hd : 1 ≤ d)
    (hS : T ≤ d*S) (hl : E^48*(2*c)*(d*w)^2 ≤ x*T) (hh : x ≤ c*d*w^2) :
    E^48 ≤ S := by
  have hd' := zero_lt_one.trans_le hd
  have he' := zero_lt_one.trans_le he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < x*d)
  calc
    _ = E^48*d*x := by ring
    _ ≤ E^48*d*(c*d*w^2) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ E^48*(2*c)*(d*w)^2 := by
      nlinarith only [mul_pos (by positivity : 0 < E^48*d) (hx.trans_le hh)]
    _ ≤ x*T := hl
    _ ≤ x*(d*S) := mul_le_mul_of_nonneg_left hS hx.le
    _ = _ := by ring
end Scale
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open Scale AllBands Filter H1Head.Pascadi.WattReturn
def freq (H : ℝ) : Finset ℤ := Icc (-(⌊2*H⌋₊:ℤ)) (⌊2*H⌋₊:ℤ)
theorem band_eq {S : Finset ℕ} {L : ℕ} (hl : 8 ≤ L) (dy : Dyad S L) (H : ℝ) :
    (block hl dy H).marks.H = freq H := by
  ext i
  rw [mem_block,freq,mem_Icc]
  omega
theorem stage {x M N R Q A H ξ c W D : ℝ} {n d L : ℕ} {a : ℤ}
    {J : Finset Row} {S : Finset ℕ} {Ψ : ℝ → ℂ}
    (hd : 0 < D) (hv : Amplitude D) (ha : a.natAbs = 2) (hm : 4 ≤ M)
    (hA : 0 < A) (hξ : (6*(8*ξ))^2 ≤ liftScale x n)
    (hh : 1/2 ≤ H) (hcut : H ≤ ξ*A/M) (hl : 8 ≤ L) (dy : Dyad S L)
    (hy : ∀ y ∈ J, Valid d y) (hC : ∀ y ∈ J, (stride d y:ℝ)*L ≤ 32*A)
    (hs : ∀ s ∈ S, s.Coprime a.natAbs) (hD : ∀ y ∈ J, ∀ s ∈ S, A ≤ size d y s)
    (hJ : Row.Flat J d N R L (N/Q)) (hr : 1/2 ≤ R) (hq : 1 ≤ Q)
    (hb : 16 ≤ 4*N*R) (hnx : N ≤ x) (hrx : R ≤ x)
    (hel : liftEnvelope x n ≤ L) (hlx : (L:ℝ) ≤ x)
    (p : PhysicalSize x (liftEnvelope x n) (liftEnvelope x n^96)
      c W L (block hl dy H).I (4*N*R) (N/Q))
    (r : Cone x (liftEnvelope x n) (liftEnvelope x n^96) c W L)
    (pr : Profile Ψ) (hOp : FlatSaving x n Ψ)
    {u : Row → ℂ} (hu : ∀ y ∈ J, ‖u y‖ ≤ 1)
    {w : ℕ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) :
    ‖∑ y ∈ J, ∑ s ∈ S, u y*w s*raw M a d y s (freq H) (heightSample Ψ H)‖ ≤
      M/A*((1+2*D)*(6*(N^2*R^2*L^2)/liftEnvelope x n^3)*8) := by
  have hm' : 0 < M := by linarith only [hm]
  have hlf : 0 < L := by omega
  have hs' (s : ℕ) (hs : s ∈ S) : s ≤ 2*L := by exact_mod_cast dy.upper _ hs
  have hv₀ : heightSample Ψ H 0 = 0 := by simp only [heightSample,Int.cast_zero,zero_div,pr.zero]
  refine raw_bound hd hv hlf hm ha hA hy hC (fun s h => ⟨dy.active h,hs s h⟩) hs' hD hv₀ ?_ hu hw
  intro t ht
  have ht' : |-t| ≤ 8 := by rw [abs_neg,abs_of_nonneg ht.1]; exact ht.2
  have hp := block_phase hl dy hh ht' hm' hA hcut hξ
  rw [show -t*M/A = twist M A t by unfold twist; ring] at hp
  rw [← band_eq hl dy H]
  exact hOp ha (pr.samples hl dy hh) hp hJ hr hq hb hnx hrx hel hlx p r
end Exact
end H1Head.Pascadi.W5.Third
end
end
/- H1AddFlatUniformReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
def window (t : ℝ) : ℝ := smoothTransition ((4-t^2)/3)
def annulus (t : ℝ) : ℂ := ((window t-window (2*t):ℝ):ℂ)
theorem window_one {t : ℝ} (ht : |t| ≤ 1) : window t = 1 := by
  apply smoothTransition.one_of_one_le
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hs
  linarith only [hs]
theorem window_zero {t : ℝ} (ht : 2 ≤ |t|) : window t = 0 := by
  apply smoothTransition.zero_of_nonpos
  have hs := pow_le_pow_left₀ (by norm_num) ht 2
  rw [sq_abs] at hs
  linarith only [hs]
theorem window_mono {t u : ℝ} (h : |t| ≤ |u|) : window u ≤ window t := by
  apply smoothTransition.monotone
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at hs
  linarith only [hs]
theorem annulus_profile : Scale.Profile annulus := by
  have hu (t : ℝ) : |t| ≤ |2*t| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith [abs_nonneg t]
  constructor
  · have hs : ContDiff ℝ ∞ window :=
      smoothTransition.contDiff.comp (((contDiff_const.sub (contDiff_id.pow 2))).div_const 3)
    exact Complex.ofRealCLM.contDiff.comp (hs.sub (hs.comp (contDiff_const.mul contDiff_id)))
  · simp [annulus]
  · intro t
    rw [annulus,Complex.norm_of_nonneg (sub_nonneg.mpr (window_mono (hu t)))]
    exact (sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)
  · intro t ht
    rw [annulus,window_zero ht.le,window_zero (ht.le.trans (hu t)),sub_zero,Complex.ofReal_zero]
def mask (B i : ℕ) : ℝ := window (2*i/(B:ℝ))
def portion (B i : ℕ) : ℝ := mask B i-mask B (i+1)
theorem mask_end {B : ℕ} (hB : 0 < B) : mask B B = 0 := by
  apply window_zero
  rw [mul_div_cancel_right₀ _ (by positivity : (B:ℝ) ≠ 0)]
  norm_num
theorem mask_start (B : ℕ) : mask B 0 = 1 := by
  apply window_one
  simp
theorem portion_nonneg (B i : ℕ) : 0 ≤ portion B i := by
  apply sub_nonneg.mpr
  apply window_mono
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*i/B),abs_of_nonneg (by positivity)]
  gcongr
  exact Nat.le_succ _
theorem portion_sum {B : ℕ} (hB : 0 < B) : ∑ i ∈ range B, portion B i = 1 := by
  unfold portion
  rw [sum_range_sub',mask_start,mask_end hB,sub_zero]
theorem portion_late {B i : ℕ} (hB : 0 < B) (h : portion B i ≠ 0) :
    (B:ℝ) ≤ 2*((i:ℝ)+1) := by
  by_contra! he
  have h₀ : 0 < (B:ℝ) := by positivity
  have one (j : ℕ) (hj : j ≤ i+1) : mask B j = 1 := by
    apply window_one
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*j/B),div_le_iff₀ h₀]
    have hj' : (j:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hj
    linarith only [hj',he]
  exact h (sub_eq_zero.mpr ((one i (by omega)).trans (one _ le_rfl).symm))
theorem portion_tail {B l : ℕ} (hB : 0 < B) (hl : l ≤ B) :
    (∑ i ∈ range B, if l ≤ i then portion B i else 0) = mask B l := by
  have he : (range B).filter (fun i => l ≤ i) = Ico l B := by
    ext i; simp only [mem_filter,mem_range,mem_Ico]; tauto
  rw [← sum_filter,he,sum_Ico_eq_sub _ hl,portion_sum hB]
  unfold portion
  rw [sum_range_sub',mask_start]
  ring
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
def symm (B : ℕ) : Finset ℤ := Icc (-(B:ℤ)) B
theorem mem_symm {i : ℤ} {B : ℕ} : i ∈ symm B ↔ i.natAbs ≤ B := by
  rw [symm,mem_Icc]; omega
def average (B : ℕ) (F : ℤ → ℂ) :=
  ∑ k ∈ range B, (portion B k:ℂ)*(∑ i ∈ symm k, F i)
theorem average_eq {B : ℕ} (hB : 0 < B) (F : ℤ → ℂ) :
    average B F = ∑ i ∈ symm B, (mask B i.natAbs:ℂ)*F i := by
  have he (k : ℕ) (hk : k ∈ range B) :
      ∑ i ∈ symm k, F i = ∑ i ∈ symm B, if i.natAbs ≤ k then F i else 0 := by
    rw [← sum_filter,show (symm B).filter (fun i => i.natAbs ≤ k) = symm k by
      ext i; rw [mem_filter,mem_symm,mem_symm]; have := mem_range.mp hk; omega]
  unfold average
  trans ∑ k ∈ range B, ∑ i ∈ symm B, ((if i.natAbs ≤ k then portion B k else 0 : ℝ):ℂ)*F i
  · refine sum_congr rfl fun k hk => ?_
    rw [he _ hk,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_mul,← Complex.ofReal_sum,portion_tail hB (mem_symm.mp hi)]
theorem average_price {B : ℕ} (hB : 0 < B) {F : ℤ → ℂ} {C : ℝ}
    (h : ∀ k ∈ range B, (B:ℝ) ≤ 2*((k:ℝ)+1) →
      ‖(∑' i, F i)-∑ i ∈ symm k, F i‖ ≤ C) :
    ‖(∑' i, F i)-average B F‖ ≤ C := by
  have ht := portion_sum hB
  have he : (∑' i, F i)-average B F =
      ∑ k ∈ range B, (portion B k:ℂ)*((∑' i, F i)-∑ i ∈ symm k, F i) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,← Complex.ofReal_sum,ht,Complex.ofReal_one,
      one_mul,average]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ range B, portion B k*C := by
      refine sum_le_sum fun k hk => ?_
      by_cases hz : portion B k = 0
      · simp [hz]
      rw [norm_mul,Complex.norm_of_nonneg (portion_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (h k hk (portion_late hB hz)) (portion_nonneg _ _)
    _ = _ := by rw [← sum_mul,ht,one_mul]
theorem mask_int (B : ℕ) (i : ℤ) :
    mask B i.natAbs = window (2*(i:ℝ)/B) := by
  have he : |2*(i.natAbs:ℝ)/B| = |2*(i:ℝ)/B| := by
    simp only [abs_div,abs_mul,Nat.abs_cast]
    rw [← Int.cast_abs,← Nat.cast_natAbs]
  exact le_antisymm (window_mono he.ge) (window_mono he.le)
theorem mask_succ (j : ℕ) (i : ℤ) :
    heightSample annulus (2^j) i = ((mask (2^(j+1)) i.natAbs-mask (2^j) i.natAbs:ℝ):ℂ) := by
  rw [heightSample,annulus,mask_int,mask_int,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  rw [show 2*(i:ℝ)/(2^j*2) = (i:ℝ)/2^j by ring,show 2*((i:ℝ)/2^j) = 2*i/2^j by ring]
theorem sample_sum (J : ℕ) {i : ℤ} (hi : i ≠ 0) :
    ∑ j ∈ range J, heightSample annulus (2^j) i = (mask (2^J) i.natAbs:ℂ) := by
  have hp : (1:ℝ) ≤ (i.natAbs:ℝ) := by exact_mod_cast (show 1 ≤ i.natAbs by omega)
  have he : mask (2^0) i.natAbs = 0 := by
    apply window_zero
    simp only [pow_zero,Nat.cast_one,div_one]
    exact le_trans (by linarith only [hp]) (le_abs_self _)
  simp_rw [mask_succ]
  rw [← Complex.ofReal_sum,sum_range_sub (fun j => mask (2^j) i.natAbs),he,sub_zero]
def layer (j : ℕ) (F : ℤ → ℂ) :=
  ∑ i ∈ freq (2^j), heightSample annulus (2^j) i * F i
theorem layer_sum {F : ℤ → ℂ} (hF : F 0 = 0) (J : ℕ) :
    ∑ j ∈ range J, layer j F = average (2^J) F := by
  rw [average_eq (by positivity)]
  trans ∑ j ∈ range J, ∑ i ∈ symm (2^J), heightSample annulus (2^j) i * F i
  · refine sum_congr rfl fun j hj => ?_
    have he : ⌊(2:ℝ)*2^j⌋₊ = 2^(j+1) := by
      rw [← pow_succ',show (2:ℝ)^(j+1) = ((2^(j+1):ℕ):ℝ) by push_cast; rfl,Nat.floor_natCast]
    have hs : freq (2^j) = symm (2^(j+1)) := by rw [freq,he]; rfl
    have hj' : j+1 ≤ J := mem_range.mp hj
    refine sum_subset (fun i hi => mem_symm.mpr ((mem_symm.mp (hs ▸ hi)).trans
      (Nat.pow_le_pow_right (by decide) hj'))) ?_
    intro i _ hi
    have ht := lt_of_not_ge (fun h => hi (hs.symm ▸ mem_symm.mpr h) : ¬i.natAbs ≤ 2^(j+1))
    have ht' : (2:ℝ)^(j+1) < (i.natAbs:ℝ) := by exact_mod_cast ht
    have hz : heightSample annulus (2^j) i = 0 := by
      apply annulus_profile.support
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^j),lt_div_iff₀ (by positivity),
        ← Int.cast_abs,← Nat.cast_natAbs,← pow_succ']
      exact ht'
    rw [hz,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul]
  by_cases hi : i = 0
  · rw [hi,hF,mul_zero,mul_zero]
  rw [sample_sum J hi]
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open H1LowTail
def series (M : ℝ) (a : ℤ) (d : ℕ) (y : Row) (s : ℕ) : ℂ :=
  if y.c.Coprime s then ∑' i : ℤ, wPoissonFrequency M a (left d y s) (right d y) y.n y.m i
  else 0
def piece (M : ℝ) (a : ℤ) (d : ℕ) (y : Row) (s j : ℕ) :=
  raw M a d y s (freq (2^j)) (heightSample annulus (2^j))
def PrefixRate (C : ℝ) (k : ℕ) : Prop :=
  ∀ (M : ℝ), 0 < M → ∀ (a : ℤ) (i j n m B : ℕ), 0 < i → 0 < j →
    ‖(∑' h : ℤ, wPoissonFrequency M a i j n m h) -
      ∑ h ∈ symm B, wPoissonFrequency M a i j n m h‖ ≤
      C/(1+M/((i.lcm j:ℕ):ℝ)*((B:ℝ)+1))^k
theorem prefix_rate (k : ℕ) : ∃ C > (0:ℝ), PrefixRate C k :=
  wPoissonFrequency_truncation_firstOmitted k
theorem residual {C M A ξ : ℝ} {a : ℤ} {k d s J : ℕ} {y : Row}
    (hc : 0 < C) (hr : PrefixRate C k) (hm : 0 < M)
    (hA : 0 < A) (hξ : 0 < ξ) (hy : Valid d y) (hs : 0 < s)
    (hD : (size d y s:ℝ) ≤ 32*A) (hj : ξ*A/M ≤ 2^J) :
    ‖series M a d y s-∑ j ∈ range J, piece M a d y s j‖ ≤ C/(ξ/64)^k := by
  by_cases he : y.c.Coprime s
  swap
  · simp only [series,piece,raw,if_neg he,sum_const_zero,sub_zero,norm_zero]
    positivity
  let F := wPoissonFrequency M a (left d y s) (right d y) y.n y.m
  have hf : F 0 = 0 := by simp [F,wPoissonFrequency,dyadicCutoffPoissonRemainder]
  simp only [series,piece,raw,if_pos he]
  change ‖(∑' i, F i)-∑ j ∈ range J, layer j F‖ ≤ _
  rw [layer_sum hf]
  have hp := hy.common
  have hq := hy.q
  have hR := hy.r
  have ht := hy.t
  have hD' : 0 < (size d y s:ℝ) := by unfold size stride; positivity
  refine average_price (by positivity) ?_
  intro B _ hb
  rw [Nat.cast_pow,Nat.cast_ofNat] at hb
  have h₁ := hr M hm a (left d y s) (right d y) y.n y.m B
    (by unfold left; positivity) (by unfold right; positivity)
  rw [(hy.compatible he).2.2] at h₁
  refine h₁.trans (div_le_div_of_nonneg_left hc.le (by positivity)
    (pow_le_pow_left₀ (by positivity) ?_ k))
  refine le_add_of_nonneg_of_le zero_le_one ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hD']
  have hb' := (div_le_iff₀ hm).mp (hj.trans hb)
  linarith only [hb',mul_le_mul_of_nonneg_left hD hξ.le]
theorem last_index {U : ℝ} {m : ℕ} (h : U < 2^m) :
    ∃ J : ℕ, J ≤ m ∧ U < 2^J ∧ ∀ j ∈ range J, (2:ℝ)^j ≤ U := by
  have he : ∃ J : ℕ, U < 2^J := ⟨m,h⟩
  exact ⟨Nat.find he,Nat.find_min' he h,Nat.find_spec he,fun _ hj =>
    not_lt.mp (Nat.find_min he (mem_range.mp hj))⟩
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open Scale AllBands
def base (Q R T : ℝ) (d : ℕ) := Q*d*(R*T)^2
structure Layout (N Q R T : ℝ) (a : ℤ) (d : ℕ) (J : Finset Row) (S : Finset ℕ) : Prop where
  divisor : 0 < d
  numbers : 8 ≤ N
  outer : 1 ≤ Q
  short : Q ≤ N
  factor : 1/2 ≤ R
  mark : 0 < T
  valid : ∀ y ∈ J, Valid d y
  points : ∀ y ∈ J, N ≤ y.n ∧ (y.n:ℝ) ≤ 2*N ∧ N ≤ y.m ∧ (y.m:ℝ) ≤ 2*N
  cuts : ∀ y ∈ J, Q ≤ y.q ∧ (y.q:ℝ) ≤ 2*Q ∧ R ≤ y.r ∧ (y.r:ℝ) ≤ 2*R ∧
    R*T ≤ y.t ∧ (y.t:ℝ) ≤ 3*(R*T)
  columns : ∀ s ∈ S, 0 < s ∧ s.Coprime a.natAbs ∧ T ≤ s ∧ (s:ℝ) ≤ 3/2*T
namespace Layout
variable {N Q R T : ℝ} {a : ℤ} {d : ℕ} {J : Finset Row} {S : Finset ℕ}
  (p : Layout N Q R T a d J S)
theorem pos (p : Layout N Q R T a d J S) : 0 < N ∧ 0 < Q ∧ 0 < R ∧ 0 < T ∧ 0 < (d:ℝ) := by
  refine ⟨by linarith only [p.numbers],zero_lt_one.trans_le p.outer,by linarith only [p.factor],
    p.mark,Nat.cast_pos.mpr p.divisor⟩
theorem base_pos (p : Layout N Q R T a d J S) : 0 < base Q R T d := by
  obtain ⟨_,hq,hr,ht,hd⟩ := p.pos
  unfold base
  positivity
theorem strides (p : Layout N Q R T a d J S) {y : Row} (hy : y ∈ J) :
    base Q R T d ≤ (stride d y:ℝ)*T ∧ (stride d y:ℝ)*T ≤ 12*base Q R T d := by
  obtain ⟨_,hq,hr,ht,hd⟩ := p.pos
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := p.cuts y hy
  simp only [stride,Nat.cast_mul]
  constructor
  · calc
      _ = d*Q*(R*(R*T))*T := by unfold base; ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ d*(2*Q)*(2*R*(3*(R*T)))*T := by gcongr
      _ = _ := by unfold base; ring
theorem sizes (p : Layout N Q R T a d J S) {y : Row} (hy : y ∈ J) {s : ℕ} (hs : s ∈ S) :
    base Q R T d ≤ size d y s ∧ (size d y s:ℝ) ≤ 32*base Q R T d := by
  obtain ⟨_,_,h₁,h₂⟩ := p.columns s hs
  obtain ⟨h₃,h₄⟩ := p.strides hy
  rw [size,Nat.cast_mul]
  have hp := p.base_pos
  constructor <;> linarith only [hp,h₃,h₄,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (stride d y)),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (stride d y))]
theorem signed (p : Layout N Q R T a d J S) {y : Row} (hy : y ∈ J) : (y.f.natAbs:ℝ) ≤ N/Q := by
  obtain ⟨hn,hq,_,_,_⟩ := p.pos
  obtain ⟨h₁,h₂,h₃,h₄⟩ := p.points y hy
  have he := congrArg (fun z : ℤ => |(z:ℝ)|) (p.valid y hy).relation
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Int.cast_sub,abs_mul,Nat.abs_cast] at he
  have hq' : Q ≤ (d:ℝ)*y.q := (p.cuts y hy).1.trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.divisor))
  rw [Nat.cast_natAbs,Int.cast_abs,le_div_iff₀ hq]
  refine (mul_le_mul_of_nonneg_left hq' (abs_nonneg (y.f:ℝ))).trans ?_
  rw [he,abs_sub_le_iff]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]
theorem flat (p : Layout N Q R T a d J S) {L : ℕ} (hl : 8 ≤ L) (hlo : (L:ℝ) ≤ T) (hhi : T ≤ 4/3*L) :
    Row.Flat J d N R L (N/Q) := by
  obtain ⟨hn,hq,hr,ht,hd⟩ := p.pos
  have hu (y : Row) (hy : y ∈ J) : (y.t:ℝ) ≤ 4*R*L := by
    calc
      _ ≤ 3*(R*T) := (p.cuts _ hy).2.2.2.2.2
      _ ≤ 3*(R*(4/3*L)) := by gcongr
      _ = _ := by ring
  refine ⟨p.divisor,hn,hr,by exact_mod_cast (show 1 ≤ L by omega),(one_le_div hq).mpr p.short,
    fun y h => (p.valid y h).toLive,?_,?_,fun y h => p.signed h⟩
  · intro y hy
    obtain ⟨_,h₁,_,h₂⟩ := p.points _ hy
    exact ⟨h₁,h₂,(p.cuts _ hy).2.2.2.1,hu y hy,(p.valid _ hy).last⟩
  · intro y hy
    rw [(p.valid _ hy).code,Nat.cast_mul]
    obtain ⟨h₁,h₂,_⟩ := p.points _ hy
    have h₃ := (p.cuts _ hy).2.2.2.2.1
    have h₄ := hu y hy
    constructor
    · rw [mul_assoc]
      exact mul_le_mul h₁ ((mul_le_mul_of_nonneg_left hlo hr.le).trans h₃)
        (by positivity) (by positivity)
    · calc
        _ ≤ (2*N)*(4*R*L) := by gcongr
        _ = _ := by ring
theorem dyad (p : Layout N Q R T a d J S) {L : ℕ} (hl : 8 ≤ L) (hlo : (L:ℝ) ≤ T) (hhi : T ≤ (L:ℝ)+1) :
    Dyad S L := by
  have hcol (s : ℕ) (hs : s ∈ S) : L ≤ s ∧ s < 2*L := by
    obtain ⟨_,_,h₁,h₂⟩ := p.columns s hs
    have hl' : (8:ℝ) ≤ L := by exact_mod_cast hl
    exact ⟨Nat.cast_le.mp (hlo.trans h₁),by exact_mod_cast
      (show (s:ℝ) < 2*L by linarith only [hl',hhi,h₂])⟩
  refine ⟨by exact_mod_cast (show 1 ≤ L by omega),fun _ hs => Nat.cast_le.mpr (hcol _ hs).1,
    fun _ hs => by exact_mod_cast (hcol _ hs).2.le,?_⟩
  have hh := card_le_card (show S ⊆ Ico L (2*L) from fun _ h => mem_Ico.mpr (hcol _ h))
  rw [Nat.card_Ico] at hh
  exact_mod_cast (show S.card ≤ L by omega)
end Layout
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open Scale AllBands
structure Geometry (x M N Q R T U ξ : ℝ) (d n : ℕ) : Prop where
  scale : x = M*N
  long : 4 ≤ M
  short : N ≤ x
  factor : R ≤ x
  marks : T ≤ U
  upper : U ≤ x
  common : U ≤ d*T
  large : 8 ≤ liftEnvelope x n
  positive : 0 < ξ
  small : (6*(8*ξ))^2 ≤ liftScale x n
  cone : Cone x (liftEnvelope x n) (liftEnvelope x n^96) (2*(6*ξ)) (d*(N*R*T)) U
namespace Layout
variable {x M N Q R T U ξ H : ℝ} {a : ℤ} {d n : ℕ} {J : Finset Row} {S : Finset ℕ}
  (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n)
theorem physical_cut (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n) (hh : 1/2 ≤ H) (hcut : H ≤ ξ*base Q R T d/M) :
    (6*H)*(N/Q)*x ≤ (6*ξ*d)*(N*R*T)^2 ∧ x ≤ (6*ξ*d)*(N*R*T)^2 := by
  obtain ⟨hn,hq,hr,ht,hd⟩ := p.pos
  have hm : 0 < M := by linarith only [g.long]
  have hx : 0 < x := g.scale.symm ▸ mul_pos hm hn
  have h : (6*H)*(N/Q)*x ≤ (6*ξ*d)*(N*R*T)^2 := by
    calc
      _ ≤ (6*(ξ*base Q R T d/M))*(N/Q)*x := by gcongr
      _ = _ := by rw [g.scale,base]; field_simp
  have hge : 1 ≤ 6*H*(N/Q) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hh]) ((one_le_div hq).mpr p.short)
  exact ⟨h,(le_mul_of_one_le_left hx.le hge).trans h⟩
theorem forced (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n) (hh : 1/2 ≤ H) (hcut : H ≤ ξ*base Q R T d/M) :
    8 ≤ ⌊T⌋₊ ∧ liftEnvelope x n ≤ (⌊T⌋₊:ℝ) ∧ T ≤ 4/3*(⌊T⌋₊:ℝ) := by
  obtain ⟨hn,hq,hr,ht,hd⟩ := p.pos
  have hx := hn.trans_le g.short
  have he : 1 ≤ liftEnvelope x n := by linarith only [g.large]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast p.divisor
  have ht' := mark_forced hx he hd' g.common g.cone.diagonal (p.physical_cut g hh hcut).2
  have he' := g.large
  have hsq : liftEnvelope x n^2 ≤ T := (pow_le_pow_right₀ he (by decide : 2 ≤ 48)).trans ht'
  have hfl := Nat.lt_floor_add_one T
  have h₀ : liftEnvelope x n ≤ (⌊T⌋₊:ℝ) := by nlinarith only [he',hsq,hfl]
  exact ⟨by exact_mod_cast he'.trans h₀,h₀,by linarith only [he',h₀,hfl]⟩
theorem physical (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n) {L : ℕ} (hl : 8 ≤ L) (dy : Dyad S L) (hlo : (L:ℝ) ≤ T)
    (hhi : T ≤ 4/3*L) (hh : 1/2 ≤ H) (hcut : H ≤ ξ*base Q R T d/M) :
    PhysicalSize x (liftEnvelope x n) (liftEnvelope x n^96)
      (6*ξ*d) (N*R*T) L (block hl dy H).I (4*N*R) (N/Q) ∧
    Cone x (liftEnvelope x n) (liftEnvelope x n^96) (6*ξ*d) (N*R*T) L := by
  obtain ⟨hn,hq,hr,ht,hd⟩ := p.pos
  have hx := hn.trans_le g.short
  have he : 0 < liftEnvelope x n := by linarith only [g.large]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast p.divisor
  have hp := g.positive
  have hl₀ := dy.pos
  have hi : 0 < ((block hl dy H).I:ℝ) := by simp only [block]; positivity
  have hw : N*R*T ≤ 4*N*R*L := by
    calc
      _ ≤ N*R*(4*L) := mul_le_mul_of_nonneg_left (by linarith only [hl₀,hhi]) (by positivity)
      _ = _ := by ring
  have hu : U ≤ 2*d*L := by
    refine g.common.trans ?_
    rw [mul_assoc,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [hl₀,hhi]) hd.le
  refine ⟨⟨hx,he,by positivity,by positivity,by positivity,hl₀,hi,by positivity,by positivity,hw,?_⟩,
    g.cone.shrink hx he (by positivity) (by positivity) (by positivity) hl₀ hd'
      (hlo.trans g.marks) hu⟩
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (block_height hl dy hh) (by positivity : 0 ≤ N/Q)) hx.le)
    (p.physical_cut g hh hcut).1
end Layout
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open Scale AllBands
def charge (D E Q M N : ℝ) (d : ℕ) := (1+2*D)*48*(M*N^2)/(Q*d*E^3)
namespace Layout
variable {x M N Q R T U ξ H D : ℝ} {a : ℤ} {d n : ℕ} {J : Finset Row} {S : Finset ℕ}
  (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n)
theorem price (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n) {L : ℕ} (hd : 0 < D) (hL : (L:ℝ) ≤ T) :
    M/base Q R T d*((1+2*D)*(6*(N^2*R^2*L^2)/liftEnvelope x n^3)*8) ≤
    charge D (liftEnvelope x n) Q M N d := by
  obtain ⟨hn,hq,hr,ht,hdiv⟩ := p.pos
  have he : 0 < liftEnvelope x n := by linarith only [g.large]
  have hm : 0 < M := by linarith only [g.long]
  have hb := p.base_pos
  calc
    _ ≤ M/base Q R T d*((1+2*D)*(6*(N^2*R^2*T^2)/liftEnvelope x n^3)*8) := by gcongr
    _ = _ := by unfold charge base; field_simp <;> ring
theorem cost (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n) (hd : 0 < D) (hv : Amplitude D) (ha : a.natAbs = 2)
    (hOp : FlatSaving x n annulus)
    {u : Row → ℂ} (hu : ∀ y ∈ J, ‖u y‖ ≤ 1)
    {w : ℕ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ 1)
    {j : ℕ} (hcut : (2:ℝ)^j ≤ ξ*base Q R T d/M) :
    ‖∑ y ∈ J, ∑ s ∈ S, u y*w s*piece M a d y s j‖ ≤ charge D (liftEnvelope x n) Q M N d := by
  have hh : (1:ℝ)/2 ≤ 2^j := le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  obtain ⟨hl,hel,hhi⟩ := p.forced g hh hcut
  have hlo := Nat.floor_le p.mark.le
  have dy := p.dyad hl hlo (Nat.lt_floor_add_one T).le
  obtain ⟨hP,hR⟩ := p.physical g hl dy hlo hhi hh hcut
  have hc (y : Row) (hy : y ∈ J) : (stride d y:ℝ)*⌊T⌋₊ ≤ 32*base Q R T d := by
    refine (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (stride d y))).trans ?_
    linarith only [(p.strides hy).2,p.base_pos]
  have hb : 16 ≤ 4*N*R := by
    nlinarith only [p.numbers,p.factor, mul_le_mul p.numbers p.factor
      (by norm_num : (0:ℝ) ≤ 1/2) p.pos.1.le]
  exact (stage hd hv ha g.long p.base_pos g.small hh hcut hl dy p.valid hc
    (fun s h => (p.columns _ h).2.1) (fun _ hy _ hs => (p.sizes hy hs).1)
    (p.flat hl hlo hhi) p.factor p.outer hb g.short g.factor hel
    (hlo.trans (g.marks.trans g.upper)) hP hR annulus_profile hOp hu hw).trans (p.price g hd hlo)
theorem full_price (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n) {C : ℝ} {k b : ℕ} (hc : 0 < C) (hr : PrefixRate C k)
    (hd : 0 < D) (hv : Amplitude D) (ha : a.natAbs = 2) (hOp : FlatSaving x n annulus)
    (hb : ξ*base Q R T d/M < 2^b)
    {u : Row → ℂ} (hu : ∀ y ∈ J, ‖u y‖ ≤ 1)
    {w : ℕ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) :
    ‖∑ y ∈ J, ∑ s ∈ S, u y*w s*series M a d y s‖ ≤
      b*charge D (liftEnvelope x n) Q M N d+(J.card:ℝ)*S.card*(C/(ξ/64)^k) := by
  obtain ⟨K,hK,hK',hh⟩ := last_index hb
  obtain ⟨hn,hq,hr',ht,hdiv⟩ := p.pos
  have he : 0 < liftEnvelope x n := by linarith only [g.large]
  have hm : 0 < M := by linarith only [g.long]
  have hξ := g.positive
  have hpos : 0 ≤ charge D (liftEnvelope x n) Q M N d := by unfold charge; positivity
  let V (j : ℕ) := ∑ y ∈ J, ∑ s ∈ S, u y*w s*piece M a d y s j
  let W (y : Row) (s : ℕ) := series M a d y s-∑ j ∈ range K, piece M a d y s j
  have heq : (∑ y ∈ J, ∑ s ∈ S, u y*w s*series M a d y s) =
      (∑ j ∈ range K, V j)+(∑ y ∈ J, ∑ s ∈ S, u y*w s*W y s) := by
    unfold V W
    rw [sum_comm (s := range K) (t := J),← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm (s := range K) (t := S),← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum,← mul_add,add_sub_cancel]
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj => p.cost g hd hv ha hOp hu hw
      (hh j hj)).trans ?_)
    rw [sum_const,nsmul_eq_mul,card_range]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) hpos
  · have hloc (y : Row) (hy : y ∈ J) (s : ℕ) (hs : s ∈ S) :
        ‖u y*w s*W y s‖ ≤ C/(ξ/64)^k := by
      rw [norm_mul,norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hu _ hy)
        (norm_nonneg _) (hw _ hs))).trans ?_
      exact residual hc hr hm p.base_pos g.positive (p.valid _ hy)
        (p.columns _ hs).1 (p.sizes hy hs).2 hK'.le
    refine (norm_sum_le _ _).trans ((sum_le_sum fun y hy =>
      (norm_sum_le _ _).trans (sum_le_sum (hloc y hy))).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,mul_assoc]
end Layout
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open Scale AllBands
def depth (x : ℝ) := Nat.log 2 ⌊x^12⌋₊+1
theorem depth_spec {x : ℝ} (hx : 1 ≤ x) :
    x^12 < (2:ℝ)^depth x ∧ (depth x:ℝ) ≤ 2*(1+log (x^12)) := by
  have hp := one_le_pow₀ hx (n := 12)
  have hp' := zero_lt_one.trans_le hp
  let b := Nat.log 2 ⌊x^12⌋₊
  have h₁ : 1 ≤ ⌊x^12⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hp)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) ⌊x^12⌋₊
  have h₃ : (2:ℝ)^b ≤ x^12 :=
    (show (2:ℝ)^b ≤ (⌊x^12⌋₊:ℝ) by exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt h₁)).trans
      (Nat.floor_le hp'.le)
  have h₄ := log_le_log (by positivity) h₃
  rw [log_pow] at h₄
  refine ⟨by simpa only [depth,Nat.cast_pow,Nat.cast_ofNat] using (Nat.floor_lt hp'.le).mp h₂,?_⟩
  change ((b+1:ℕ):ℝ) ≤ _
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [h₄,mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith only [log_two_gt_d9])
    (Nat.cast_nonneg b)]
namespace Layout
variable {x M N Q R T U ξ : ℝ} {a : ℤ} {d n : ℕ} {J : Finset Row} {S : Finset ℕ}
  (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n)
theorem index (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n) (hx : 4 ≤ x) (hd : (d:ℝ) ≤ x^2) (hξ : ξ ≤ x) :
    ξ*base Q R T d/M < (2:ℝ)^depth x := by
  have hx' : 1 ≤ x := by linarith
  obtain ⟨hn,hq,hr,ht,hdiv⟩ := p.pos
  have h₁ := p.short.trans g.short
  have h₂ := g.marks.trans g.upper
  have h₃ := g.factor
  have h₄ := g.positive
  have hb := p.base_pos
  refine lt_of_le_of_lt ?_ (depth_spec hx').1
  calc
    _ ≤ ξ*base Q R T d := div_le_self (by positivity) (by linarith only [g.long])
    _ ≤ x*(x*x^2*(x*x)^2) := by unfold base; gcongr
    _ = x^8 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx' (by decide)
theorem cardinal (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n) (hx : 4 ≤ x) : (J.card:ℝ)*S.card ≤ x^18 := by
  let V := Icc 1 ⌊x^3⌋₊
  let F (y : Row) := (y.outer,y.q)
  have hx' : 1 ≤ x := by linarith
  have hx₀ := zero_lt_one.trans_le hx'
  have hh : 2*x ≤ x^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ x^2 by nlinarith only [hx]) hx₀.le]
  have he : 3*(R*T) ≤ x^3 := by
    have hr := p.pos.2.2.1
    have ht := p.mark
    have h₁ := g.factor
    have h₂ := g.marks.trans g.upper
    calc
      _ ≤ x*(x*x) := by gcongr; linarith
      _ = _ := by ring
  have hm {y : Row} (hy : y ∈ J) :
      F y ∈ (V ×ˢ V ×ˢ V ×ˢ V ×ˢ ({1} : Finset ℕ)) ×ˢ V := by
    have h := p.valid _ hy
    obtain ⟨_,h₁,_,h₂⟩ := p.points _ hy
    obtain ⟨_,h₃,_,h₄,_,h₅⟩ := p.cuts _ hy
    have hN := g.short
    have hQ := p.short.trans hN
    have hR := g.factor
    simp only [F,Row.outer,V,mem_product,mem_Icc,mem_singleton]
    refine ⟨⟨⟨h.n,Nat.le_floor ?_⟩,⟨h.m,Nat.le_floor ?_⟩,⟨h.r,Nat.le_floor ?_⟩,
      ⟨h.t,Nat.le_floor (h₅.trans he)⟩,h.last⟩,h.q,Nat.le_floor ?_⟩ <;>
      linarith only [hh,h₁,h₂,h₃,h₄,hN,hQ,hR]
  have hinj : Set.InjOn F J := by
    intro y hy z hz he
    exact (p.valid _ hy).toLive.unique (p.valid _ hz).toLive p.divisor
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hc := card_le_card_of_injOn F (fun _ h => hm h) hinj
  simp only [card_product,card_singleton,mul_one] at hc
  have hs : S ⊆ V := by
    intro s hs
    obtain ⟨hs',_,_,hs''⟩ := p.columns s hs
    exact mem_Icc.mpr ⟨hs',Nat.le_floor (by linarith only [hs'',g.marks,g.upper,hh,hx])⟩
  have hv : (V.card:ℝ) ≤ x^3 := Row.initial_card (by positivity)
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  simp only [Nat.cast_mul] at hc'
  have hs' := (Nat.cast_le.mpr (card_le_card hs)).trans hv
  calc
    _ ≤ (x^3*(x^3*(x^3*x^3))*x^3)*x^3 := by
      refine mul_le_mul (hc'.trans ?_) hs' (by positivity) (by positivity)
      gcongr
    _ = _ := by ring
end Layout
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open Filter Scale AllBands
def slack (x : ℝ) (n : ℕ) := liftEnvelope x (8*n)
theorem slack_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    slack x n = x^(1/(2*(n:ℝ))) := by
  rw [slack,liftEnvelope_eq hx]
  push_cast
  congr 1
  ring
theorem slack_pow {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    slack x n^(64*n) = x^32 ∧ slack x n^8 = liftEnvelope x n ∧ slack x n^4 = liftScale x n := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [slack_eq hx.le,liftEnvelope_eq hx.le,liftScale,← rpow_mul_natCast hx.le,
    ← rpow_mul_natCast hx.le,← rpow_mul_natCast hx.le]
  push_cast
  refine ⟨?_,?_,?_⟩
  · rw [show 1/(2*(n:ℝ))*(64*n) = (↑(32:ℕ):ℝ) by push_cast; field_simp; norm_num, rpow_natCast]
  · congr 1; ring
  · congr 1; ring
structure Room (x ξ E C D : ℝ) (k : ℕ) : Prop where
  big : 512 ≤ x
  slack : 48 ≤ ξ
  envelope : E = ξ^8
  small : E ≤ x
  limit : ξ^k = x^32
  tail : C*64^k ≤ x
  price : (1+2*D)*48 ≤ ξ
  logs : 1+log (x^12) ≤ ξ
  divisors : ∀ j : ℕ, (j:ℝ) ≤ x^12 → (j.divisors.card:ℝ) ≤ ξ
theorem room {n : ℕ} (hn : 4 ≤ n) (C D : ℝ) :
    ∀ᶠ x : ℝ in atTop, Room x (slack x n) (liftEnvelope x n) C D (64*n) := by
  have hn' : 0 < n := by omega
  have hn₀ : 0 < (n:ℝ) := by positivity
  filter_upwards [eventually_global (show 0 < 8*n by positivity) (max 48 ((1+2*D)*48)),
    eventually_ge_atTop (C*64^(64*n))] with x h hx
  have hx₁ : 1 ≤ x := by linarith only [h.base]
  have hx₀ := zero_lt_one.trans_le hx₁
  have he := slack_pow hx₀ hn'
  have hh := max_le_iff.mp h.fixed
  refine ⟨h.base,hh.1,he.2.1.symm,?_,he.1,hx,hh.2,h.logarithm,h.divisors⟩
  rw [liftEnvelope_eq hx₀.le]
  exact (rpow_le_rpow_of_exponent_le hx₁ ((div_le_one hn₀).mpr
    (show (4:ℝ) ≤ n by exact_mod_cast hn))).trans_eq (rpow_one _)
namespace Room
variable {x ξ E C D : ℝ} {k : ℕ} (h : Room x ξ E C D k)
theorem lower (h : Room x ξ E C D k) : 8 ≤ E := by
  rw [h.envelope]
  have he : 8 ≤ ξ := by linarith only [h.slack]
  exact he.trans (le_self_pow₀ (by linarith only [he]) (by decide))
theorem cap (h : Room x ξ E C D k) : ξ ≤ x := by
  have ht : 1 ≤ ξ := by linarith only [h.slack]
  exact (le_self_pow₀ ht (by decide : (8:ℕ) ≠ 0)).trans (h.envelope.ge.trans h.small)
theorem negligible (h : Room x ξ E C D k) :
    x^18*(C/(ξ/64)^k) ≤ 1/x^13 := by
  have hx : 0 < x := by linarith only [h.big]
  rw [div_pow,div_div_eq_mul_div,h.limit,← mul_div_assoc]
  calc
    _ ≤ x^18*x/x^32 := by gcongr; exact h.tail
    _ = _ := by field_simp
theorem main (h : Room x ξ E C D k) (hd : 0 < D) :
    (depth x:ℝ)*((1+2*D)*48)+1 ≤ ξ^3 := by
  have hξ : 1 ≤ ξ := by linarith only [h.slack]
  have h₀ := zero_lt_one.trans_le hξ
  have hh := (depth_spec (show 1 ≤ x by linarith only [h.big])).2
  calc
    _ ≤ 2*ξ*ξ+1 := add_le_add (mul_le_mul
      (hh.trans (by linarith only [h.logs])) h.price (by positivity) (by positivity)) le_rfl
    _ ≤ 3*ξ^2 := by nlinarith only [hξ]
    _ ≤ ξ^3 := by
      rw [pow_succ' ξ 2]
      exact mul_le_mul_of_nonneg_right (by linarith only [h.slack]) (sq_nonneg _)
end Room
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open Filter Scale AllBands
namespace Layout
variable {x M N Q R T U ξ C D : ℝ} {a : ℤ} {d n k : ℕ} {J : Finset Row} {S : Finset ℕ}
  (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n)
  (r : Room x ξ (liftEnvelope x n) C D k)
theorem lower_price (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n) (r : Room x ξ (liftEnvelope x n) C D k) (hd : (d:ℝ) ≤ x^2) :
    1/x^13 ≤ M*N^2/(Q*d*liftEnvelope x n^3) := by
  obtain ⟨hn,hq,_,_,hdiv⟩ := p.pos
  have hx : 1 ≤ x := by linarith only [r.big]
  have he : 0 < liftEnvelope x n := by linarith only [r.lower]
  have h₀ := p.short.trans g.short
  have h₁ := r.small
  have hm : 1 ≤ M := by linarith only [g.long]
  have hN : 1 ≤ N := by linarith only [p.numbers]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hN)) (by positivity))
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  calc
    _ ≤ x*x^2*x^3 := by gcongr
    _ = x^6 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx (by decide)
theorem unit_price (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n) (r : Room x ξ (liftEnvelope x n) C D k) (hd : (d:ℝ) ≤ x^2) (hc : 0 < C) (hr : PrefixRate C k)
    (hd' : 0 < D) (hv : Amplitude D) (ha : a.natAbs = 2) (hOp : FlatSaving x n annulus)
    {u : Row → ℂ} (hu : ∀ y ∈ J, ‖u y‖ ≤ 1)
    {w : ℕ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) :
    ‖∑ y ∈ J, ∑ s ∈ S, u y*w s*series M a d y s‖ ≤
      ξ^3*(M*N^2/(Q*d*liftEnvelope x n^3)) := by
  have hx : 4 ≤ x := by linarith only [r.big]
  obtain ⟨hn,hq,_,_,hdiv⟩ := p.pos
  have hm : 0 < M := by linarith only [g.long]
  have he : 0 < liftEnvelope x n := by linarith only [r.lower]
  have hξ := g.positive
  refine (p.full_price g hc hr hd' hv ha hOp (p.index g hx hd r.cap) hu hw).trans ?_
  have h₁ := (mul_le_mul_of_nonneg_right (p.cardinal g hx)
    (show 0 ≤ C/(ξ/64)^k by positivity)).trans (r.negligible.trans (p.lower_price g r hd))
  refine (add_le_add (le_refl _) h₁).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (r.main hd') (by positivity :
    0 ≤ M*N^2/(Q*d*liftEnvelope x n^3)))
  exact le_of_eq (by unfold charge; ring)
theorem weighted_price (p : Layout N Q R T a d J S) (g : Geometry x M N Q R T U ξ d n) (r : Room x ξ (liftEnvelope x n) C D k) (hd : (d:ℝ) ≤ x^2) (hc : 0 < C) (hr : PrefixRate C k)
    (hd' : 0 < D) (hv : Amplitude D) (ha : a.natAbs = 2) (hOp : FlatSaving x n annulus)
    {u : Row → ℂ} (hu : ∀ y ∈ J, ‖u y‖ ≤ ξ)
    {w : ℕ → ℂ} (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) :
    ‖∑ y ∈ J, ∑ s ∈ S, u y*w s*series M a d y s‖ ≤
      (M*N^2/Q/liftEnvelope x n^2)/d := by
  obtain ⟨hn,hq,_,_,hdiv⟩ := p.pos
  have hm : 0 < M := by linarith only [g.long]
  have he : 0 < liftEnvelope x n := by linarith only [r.lower]
  have hξ := g.positive
  let v (y : Row) := u y/(ξ:ℂ)
  have hv' (y : Row) (hy : y ∈ J) : ‖v y‖ ≤ 1 := by
    rw [show v y = u y/(ξ:ℂ) from rfl,norm_div,Complex.norm_of_nonneg hξ.le,div_le_one hξ]
    exact hu y hy
  have heq : (∑ y ∈ J, ∑ s ∈ S, u y*w s*series M a d y s) =
      (ξ:ℂ)*(∑ y ∈ J, ∑ s ∈ S, v y*w s*series M a d y s) := by
    simp only [mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun s _ => ?_
    have hξ' : (ξ:ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
    unfold v
    field_simp
  rw [heq,norm_mul,Complex.norm_of_nonneg hξ.le]
  refine (mul_le_mul_of_nonneg_left (p.unit_price g r hd hc hr hd' hv ha hOp hv' hw) hξ.le).trans ?_
  rw [← mul_assoc,← pow_succ']
  have hpow : ξ^4 ≤ liftEnvelope x n := by
    rw [r.envelope]
    exact pow_le_pow_right₀ (by linarith only [r.slack]) (by decide)
  exact (mul_le_mul_of_nonneg_right hpow (by positivity :
    0 ≤ M*N^2/(Q*d*liftEnvelope x n^3))).trans_eq (by field_simp)
end Layout
structure Ready (x : ℝ) (n : ℕ) : Prop where
  size : 512 ≤ x
  large : 8 ≤ liftEnvelope x n
  margin : 48 ≤ slack x n
  small : (6*(8*slack x n))^2 ≤ liftScale x n
  save : slack x n^8 = liftEnvelope x n
  cap : liftEnvelope x n ≤ x
  log : 1+Real.log (x^12) ≤ slack x n
  div : ∀ j : ℕ, (j:ℝ) ≤ x^12 → (j.divisors.card:ℝ) ≤ slack x n
  rows : ∀ {M N Q R T U : ℝ} {a : ℤ} {d : ℕ} {J : Finset Row} {S : Finset ℕ},
    Layout N Q R T a d J S → Geometry x M N Q R T U (slack x n) d n → (d:ℝ) ≤ x^2 →
    a.natAbs = 2 → ∀ {u : Row → ℂ}, (∀ y ∈ J, ‖u y‖ ≤ slack x n) →
    ∀ {w : ℕ → ℂ}, (∀ s ∈ S, ‖w s‖ ≤ 1) →
    ‖∑ y ∈ J, ∑ s ∈ S, u y*w s*series M a d y s‖ ≤
      (M*N^2/Q/liftEnvelope x n^2)/d
section
theorem eventually_ready (hEst : H1FourthEstimate) {n : ℕ} (hn : 4 ≤ n) : ∀ᶠ x : ℝ in atTop, Ready x n := by
  obtain ⟨C,hc,hr⟩ := prefix_rate (64*n)
  obtain ⟨D,hd,hv⟩ := amplitude
  have hn' : 0 < n := by omega
  filter_upwards [room hn C D,(flat_saving (hEst := hEst)) hn' annulus_profile] with x h hop
  obtain ⟨_,h₁,h₂⟩ := slack_pow (show 0 < x by linarith only [h.big]) hn'
  refine ⟨h.big,h.lower,h.slack,?_,h₁,h.small,h.logs,h.divisors,?_⟩
  · rw [← h₂,show slack x n^4 = (slack x n^2)^2 by ring]
    have hp : 0 < slack x n := by linarith only [h.slack]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith only [h.slack]) _
  · intro M N Q R T U a d J S p g hdiv ha u hu w hw
    exact p.weighted_price g h hdiv hc hr hd hv ha hop hu hw
end
end Exact
end H1Head.Pascadi.W5.Third
end
end
/- H1AddFlatFibersReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
theorem split_dvd {r s d e : ℕ} (hd : 0 < d) (he : e = r.gcd d) (h : d ∣ r*s) :
    e ∣ r ∧ e ∣ d ∧ 0 < e ∧ 0 < d/e ∧ d/e ∣ s := by
  subst e
  have he := Nat.gcd_pos_of_pos_right r hd
  have he₁ := Nat.gcd_dvd_left r d
  have he₂ := Nat.gcd_dvd_right r d
  refine ⟨he₁,he₂,he,Nat.div_pos (Nat.le_of_dvd hd he₂) he,?_⟩
  have hc := (Nat.coprime_div_gcd_div_gcd he).symm
  apply hc.dvd_of_dvd_mul_left
  rw [← Nat.mul_dvd_mul_iff_left he,Nat.mul_div_cancel' he₂,← mul_assoc,Nat.mul_div_cancel' he₁]
  exact h
abbrev Source := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
namespace Source
def q (p : Source) := p.1
def r (p : Source) := p.2.1
def s (p : Source) := p.2.2.1
def j (p : Source) := p.2.2.2.1
def n (p : Source) := p.2.2.2.2.1
def m (p : Source) := p.2.2.2.2.2
def fstMod (p : Source) := p.q*(p.r*p.s)
def sndMod (p : Source) := p.q*p.j
def common (p : Source) := (p.r*p.s).gcd p.j
def part (p : Source) := p.r.gcd p.common
def row (d e : ℕ) (p : Source) : Row :=
  ⟨p.n,p.m,p.r/e,p.j/d,1,p.q,((p.n:ℤ)-p.m)/((d*p.q:ℕ):ℤ)⟩
def col (d e : ℕ) (p : Source) := p.s/(d/e)
def recover (d e : ℕ) (y : Row) (s : ℕ) : Source :=
  (y.q,e*y.r,d/e*s,d*y.t,y.n,y.m)
structure Eligible (p : Source) : Prop where
  outer : 0 < p.q
  factor : 0 < p.r
  mark : 0 < p.s
  second : 0 < p.j
  first : 1 < p.n
  other : 0 < p.m
  units : p.n.Coprime p.m
  compat : WCompatible p.fstMod p.sndMod p.n p.m
structure Selected (d e : ℕ) (p : Source) : Prop extends Eligible p where
  code : p.common = d
  label : p.part = e
variable {d e : ℕ} {p : Source}
theorem Eligible.common_pos (h : Eligible p) : 0 < p.common :=
  Nat.gcd_pos_of_pos_right _ h.second
theorem Eligible.different (h : Eligible p) : p.n ≠ p.m := by
  intro he
  have hh := h.units
  rw [← he,Nat.coprime_self] at hh
  exact h.first.ne hh.symm
namespace Selected
variable (h : Selected d e p)
theorem dpos (h : Selected d e p) : 0 < d := h.code ▸ h.common_pos
theorem dvd (h : Selected d e p) : d ∣ p.j := h.code ▸ Nat.gcd_dvd_right (p.r*p.s) p.j
theorem shares (h : Selected d e p) : e ∣ p.r ∧ e ∣ d ∧ 0 < e ∧ 0 < d/e ∧ d/e ∣ p.s := by
  apply split_dvd h.dpos
  · rw [← h.code]; exact h.label.symm
  rw [← h.code]
  exact Nat.gcd_dvd_left _ _
theorem restore (h : Selected d e p) : recover d e (row d e p) (col d e p) = p := by
  simp only [row,col,recover,Nat.mul_div_cancel' h.shares.1,
    Nat.mul_div_cancel' h.shares.2.2.2.2,Nat.mul_div_cancel' h.dvd]
  rfl
theorem reduced (h : Selected d e p) : ((p.r/e)*(p.s/(d/e))).Coprime (p.j/d) := by
  have hh : (p.r/e)*(p.s/(d/e)) = p.r*p.s/d := by
    apply Nat.eq_div_of_mul_eq_left h.dpos.ne'
    conv_lhs =>
      arg 2
      rw [← Nat.mul_div_cancel' h.shares.2.1]
    rw [show p.r/e*(p.s/(d/e))*(e*(d/e)) = e*(p.r/e)*(d/e*(p.s/(d/e))) by ring,
      Nat.mul_div_cancel' h.shares.1,Nat.mul_div_cancel' h.shares.2.2.2.2]
  rw [hh,← h.code]
  exact Nat.coprime_div_gcd_div_gcd h.common_pos
theorem left_eq (h : Selected d e p) : left d (row d e p) (col d e p) = p.fstMod := by
  have he : d*(p.r/e*(p.s/(d/e))) = p.r*p.s := by
    calc
      _ = (e*(d/e))*(p.r/e*(p.s/(d/e))) := by rw [Nat.mul_div_cancel' h.shares.2.1]
      _ = e*(p.r/e)*(d/e*(p.s/(d/e))) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' h.shares.1,Nat.mul_div_cancel' h.shares.2.2.2.2]
  change d*p.q*(p.r/e*(p.s/(d/e))) = p.q*(p.r*p.s)
  rw [mul_comm d p.q,mul_assoc,he]
theorem right_eq (h : Selected d e p) : right d (row d e p) = p.sndMod := by
  change d*p.q*(p.j/d) = p.q*p.j
  rw [mul_comm d p.q,mul_assoc,Nat.mul_div_cancel' h.dvd]
theorem relation (h : Selected d e p) : (row d e p).f*((d*p.q:ℕ):ℤ) = (p.n:ℤ)-p.m := by
  have hm := h.compat.2.2
  rw [fstMod,sndMod,Nat.gcd_mul_left,show (p.r*p.s).gcd p.j = d from h.code,mul_comm p.q] at hm
  exact Int.ediv_mul_cancel (Nat.modEq_iff_dvd.mp hm.symm)
theorem valid (h : Selected d e p) : Valid d (row d e p) ∧ (row d e p).c.Coprime (col d e p) := by
  have hn := h.compat.1
  have hm := h.compat.2.1
  rw [← h.left_eq,left,← mul_assoc,Nat.coprime_mul_iff_right] at hn
  rw [← h.right_eq] at hm
  have hr := Nat.coprime_mul_iff_left.mp h.reduced
  have hz : (row d e p).f ≠ 0 := by
    intro he
    have hh := h.relation
    rw [he,zero_mul] at hh
    exact h.different (by exact_mod_cast (sub_eq_zero.mp hh.symm))
  have hv : (row d e p).Live d :=
    ⟨Nat.lt_trans Nat.zero_lt_one h.first,h.other,
      Nat.div_pos (Nat.le_of_dvd h.factor h.shares.1) h.shares.2.2.1,
      Nat.div_pos (Nat.le_of_dvd h.second h.dvd) h.dpos,Nat.zero_lt_one,h.outer,hz,h.relation⟩
  have hu : Valid d (row d e p) := ⟨hv,h.dpos,rfl,h.units,hn.1,hm,hr.1⟩
  rw [hu.code]
  exact ⟨hu,Nat.coprime_mul_iff_left.mpr ⟨hn.2,hr.2.symm⟩⟩
end Selected
end Source
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
namespace Source
variable {d e : ℕ} {p z : Source}
def mix (p z : Source) : Source := (p.q,p.r,z.s,p.j,p.n,p.m)
namespace Selected
variable (hp : Selected d e p) (hz : Selected d e z)
theorem mixed_left (hp : Selected d e p) (hz : Selected d e z) : (mix p z).fstMod = left d (row d e p) (col d e z) := by
  change p.q*(p.r*z.s) = d*p.q*(p.r/e*(z.s/(d/e)))
  calc
    _ = p.q*(e*(p.r/e)*(d/e*(z.s/(d/e)))) := by
      rw [Nat.mul_div_cancel' hp.shares.1,Nat.mul_div_cancel' hz.shares.2.2.2.2]
    _ = (e*(d/e))*p.q*(p.r/e*(z.s/(d/e))) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' hp.shares.2.1]
theorem mixed_code (hp : Selected d e p) (hz : Selected d e z) (h : (row d e p).c.Coprime (col d e z)) : (mix p z).common = d := by
  have hr := (hp.valid.1.compatible h).2.1
  have hs : p.r*z.s = d*((row d e p).r*col d e z) := by
    apply mul_left_cancel₀ hp.outer.ne'
    rw [← mul_assoc p.q d,mul_comm p.q d]
    exact hp.mixed_left hz
  change (p.r*z.s).gcd p.j = d
  have ht : p.j = d*(row d e p).t := (Nat.mul_div_cancel' hp.dvd).symm
  conv_lhs => rw [hs]; arg 2; rw [ht]
  rw [Nat.gcd_mul_left,hr.gcd_eq_one,mul_one]
theorem mixed (hp : Selected d e p) (hz : Selected d e z) (h : (row d e p).c.Coprime (col d e z)) : Selected d e (mix p z) := by
  have hc := hp.mixed_code hz h
  have hv := (hp.valid.1.compatible h).1
  rw [← hp.mixed_left hz,hp.right_eq] at hv
  refine ⟨⟨hp.outer,hp.factor,hz.mark,hp.second,hp.first,hp.other,hp.units,hv⟩,hc,?_⟩
  rw [part,hc,show (mix p z).r = p.r from rfl,← hp.code]
  exact hp.label
end Selected
end Source
structure Bundle where
  outer : Finset ℕ
  factors : Finset ℕ
  marks : Finset ℕ
  inner : Finset ℕ
  points : Finset ℕ
namespace Bundle
open Source
def domain (B : Bundle) : Finset Source :=
  B.outer ×ˢ B.factors ×ˢ B.marks ×ˢ B.inner ×ˢ B.points ×ˢ B.points
def live (B : Bundle) := B.domain.filter Source.Eligible
def chunk (B : Bundle) (d e : ℕ) :=
  (B.live.filter (fun p => p.common = d)).filter (fun p => p.part = e)
def rows (B : Bundle) (d e : ℕ) := (B.chunk d e).image (Source.row d e)
def cols (B : Bundle) (d e : ℕ) := (B.chunk d e).image (Source.col d e)
def cells (B : Bundle) (d e : ℕ) :=
  (B.rows d e ×ˢ B.cols d e).filter fun c => c.1.c.Coprime c.2
variable {B : Bundle} {p z : Source} {d e : ℕ}
theorem mem_domain : p ∈ B.domain ↔ p.q ∈ B.outer ∧ p.r ∈ B.factors ∧ p.s ∈ B.marks ∧
    p.j ∈ B.inner ∧ p.n ∈ B.points ∧ p.m ∈ B.points := by
  simp only [domain,mem_product,q,r,s,j,n,m]
theorem mem_chunk : p ∈ B.chunk d e ↔ p ∈ B.domain ∧ Source.Selected d e p := by
  simp only [chunk,live,mem_filter]
  exact ⟨fun ⟨⟨⟨h,hp⟩,hd⟩,he⟩ => ⟨h,hp,hd,he⟩,
    fun ⟨h,hp⟩ => ⟨⟨⟨h,hp.toEligible⟩,hp.code⟩,hp.label⟩⟩
theorem cell (h : p ∈ B.chunk d e) : (Source.row d e p,Source.col d e p) ∈ B.cells d e := by
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩,
    (mem_chunk.mp h).2.valid.2⟩
theorem mix_mem (hp : p ∈ B.chunk d e) (hz : z ∈ B.chunk d e)
    (h : (Source.row d e p).c.Coprime (Source.col d e z)) : Source.mix p z ∈ B.chunk d e := by
  obtain ⟨hp,hp'⟩ := mem_chunk.mp hp
  obtain ⟨hz,hz'⟩ := mem_chunk.mp hz
  obtain ⟨h₁,h₂,_,h₃,h₄,h₅⟩ := mem_domain.mp hp
  exact mem_chunk.mpr ⟨mem_domain.mpr ⟨h₁,h₂,(mem_domain.mp hz).2.2.1,h₃,h₄,h₅⟩,
    hp'.mixed hz' h⟩
theorem permute (B : Bundle) (d e : ℕ) (F : Source → ℂ) (G : Row → ℕ → ℂ)
    (he : ∀ p ∈ B.chunk d e, F p = G (Source.row d e p) (Source.col d e p)) :
    ∑ p ∈ B.chunk d e, F p = ∑ y ∈ B.rows d e, ∑ s ∈ B.cols d e,
      if y.c.Coprime s then G y s else 0 := by
  rw [← sum_product' (B.rows d e) (B.cols d e)
    (fun y s => if y.c.Coprime s then G y s else 0),← sum_filter]
  change _ = ∑ c ∈ B.cells d e, G c.1 c.2
  refine sum_bij (fun p _ => (Source.row d e p,Source.col d e p)) (fun _ hp => cell hp) ?_ ?_ he
  · intro p hp z hz h
    have ht := congrArg (fun t : Row × ℕ => Source.recover d e t.1 t.2) h
    exact (mem_chunk.mp hp).2.restore.symm.trans (ht.trans (mem_chunk.mp hz).2.restore)
  · rintro ⟨y,s⟩ hc
    obtain ⟨h,hcop⟩ := mem_filter.mp hc
    obtain ⟨hy,hs⟩ := mem_product.mp h
    change y ∈ B.rows d e at hy
    change s ∈ B.cols d e at hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    exact ⟨Source.mix p z,mix_mem hp hz hcop,rfl⟩
end Bundle
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open Scale AllBands
namespace Bundle
structure Ranges (B : Bundle) (x M N Q R U : ℝ) (a : ℤ) (n : ℕ) : Prop where
  scale : x = M*N
  long : 4 ≤ M
  numbers : 8 ≤ N
  outer : 1 ≤ Q
  short : Q ≤ N
  factor : 0 < R
  mark : 0 < U
  first : R ≤ x
  last : U ≤ x
  points : ∀ m ∈ B.points, N ≤ m ∧ (m:ℝ) ≤ 2*N
  qs : ∀ q ∈ B.outer, Q ≤ q ∧ (q:ℝ) ≤ 2*Q
  rs : ∀ r ∈ B.factors, R ≤ r ∧ (r:ℝ) ≤ 2*R
  ss : ∀ s ∈ B.marks, s.Coprime a.natAbs ∧ U ≤ s ∧ (s:ℝ) ≤ 3/2*U
  js : ∀ j ∈ B.inner, R*U ≤ j ∧ (j:ℝ) ≤ 3*(R*U) ∧ (j:ℝ) ≤ x^2
  cone : Cone x (liftEnvelope x n) (liftEnvelope x n^96) (2*(6*slack x n)) (N*R*U) U
theorem divide_range {e r : ℕ} {A B : ℝ} (hp : 0 < e) (hd : e ∣ r)
    (h : A ≤ r ∧ (r:ℝ) ≤ B*A) :
    A/e ≤ ((r/e:ℕ):ℝ) ∧ ((r/e:ℕ):ℝ) ≤ B*(A/e) := by
  have he : 0 < (e:ℝ) := by exact_mod_cast hp
  have hh : ((r/e:ℕ):ℝ)*e = r := by exact_mod_cast Nat.div_mul_cancel hd
  rw [div_le_iff₀ he,← mul_div_assoc,le_div_iff₀ he,hh]
  exact h
theorem parts {d e : ℕ} (he : 0 < e) (hf : 0 < d/e) (hd : e ∣ d) (R U : ℝ) :
    R/e*(U/(d/e:ℕ)) = R*U/d := by
  rw [div_mul_div_comm,← Nat.cast_mul,Nat.mul_div_cancel' hd]
namespace Ranges
variable {B : Bundle} {x M N Q R U : ℝ} {a : ℤ} {n d e : ℕ}
  (g : Ranges B x M N Q R U a n)
theorem to_layout (g : Ranges B x M N Q R U a n) (h : (B.chunk d e).Nonempty) :
    Layout N Q (R/e) (U/(d/e:ℕ)) a d (B.rows d e) (B.cols d e) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨hpm,hp'⟩ := mem_chunk.mp hp
  obtain ⟨h₁,h₂,he,hf,_⟩ := hp'.shares
  have hr : 1/2 ≤ R/e := by
    rw [le_div_iff₀ (by positivity)]
    have hle : (e:ℝ) ≤ p.r := Nat.cast_le.mpr (Nat.le_of_dvd hp'.factor h₁)
    linarith only [hle,(g.rs _ (mem_domain.mp hpm).2.1).2]
  have ht : 0 < U/(d/e:ℕ) := div_pos g.mark (Nat.cast_pos.mpr hf)
  refine ⟨hp'.dpos,g.numbers,g.outer,g.short,hr,ht,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (mem_chunk.mp hz).2.valid.1
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨_,_,_,_,hn,hm⟩ := mem_domain.mp (mem_chunk.mp hz).1
    exact ⟨(g.points _ hn).1,(g.points _ hn).2,g.points _ hm⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hzm,hz'⟩ := mem_chunk.mp hz
    obtain ⟨hq,hr',_,hj,_⟩ := mem_domain.mp hzm
    obtain ⟨hq₀,hq₁⟩ := g.qs _ hq
    obtain ⟨hr₀,hr₁⟩ := divide_range he hz'.shares.1 (g.rs _ hr')
    have hj' := g.js _ hj
    refine ⟨hq₀,hq₁,hr₀,hr₁,?_⟩
    rw [parts he hf h₂]
    exact divide_range hp'.dpos hz'.dvd ⟨hj'.1,hj'.2.1⟩
  · intro s hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    obtain ⟨hzm,hz'⟩ := mem_chunk.mp hz
    obtain ⟨hc,hb⟩ := g.ss _ (mem_domain.mp hzm).2.2.1
    have hd := hz'.shares.2.2.2.2
    exact ⟨Nat.div_pos (Nat.le_of_dvd hz'.mark hd) hf,
      hc.of_dvd_left (Nat.div_dvd_of_dvd hd),divide_range hf hd hb⟩
theorem to_geometry (g : Ranges B x M N Q R U a n) (r : Ready x n) (h : (B.chunk d e).Nonempty) :
    Geometry x M N Q (R/e) (U/(d/e:ℕ)) U (slack x n) d n ∧ (d:ℝ) ≤ x^2 := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨hpm,hp'⟩ := mem_chunk.mp hp
  obtain ⟨_,h₂,he,hf,_⟩ := hp'.shares
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have hf' : (1:ℝ) ≤ (d/e:ℕ) := by exact_mod_cast hf
  have hd := hp'.dpos
  have hu := g.mark
  have hN : 0 < N := by linarith only [g.numbers]
  have hnx : N ≤ x := g.scale.symm ▸ le_mul_of_one_le_left hN.le (by linarith only [g.long])
  have hrel : U ≤ d*(U/(d/e:ℕ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self d e)) hu.le).trans_eq
      (mul_comm _ _)
  have hjs := g.js _ (mem_domain.mp hpm).2.2.2.1
  have hl : (d:ℝ) ≤ x^2 := (Nat.cast_le.mpr (Nat.le_of_dvd hp'.second hp'.dvd)).trans hjs.2.2
  refine ⟨⟨g.scale,g.long,hnx,(div_le_self g.factor.le he').trans g.first,
    div_le_self hu.le hf',g.last,hrel,r.large,by linarith only [r.margin],r.small,?_⟩,hl⟩
  have hw : (d:ℝ)*(N*(R/e)*(U/(d/e:ℕ))) = N*R*U := by
    rw [mul_assoc N,parts he hf h₂]
    field_simp
  rw [hw]
  exact g.cone
end Ranges
end Bundle
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open Scale AllBands
namespace Bundle
structure Weights (B : Bundle) (v g w b : ℕ → ℝ) : Prop where
  short : ∀ i ∈ B.points, |v i| ≤ 1
  factor : ∀ i ∈ B.factors, |g i| ≤ 1
  mark : ∀ i ∈ B.marks, |w i| ≤ 1
  inner : ∀ i ∈ B.inner, |b i| ≤ i.divisors.card
def value (M : ℝ) (a : ℤ) (v g w b : ℕ → ℝ) (p : Source) : ℂ :=
  ((v p.n*v p.m*g p.r*b p.j*w p.s:ℝ):ℂ)*
    ∑' i : ℤ, wPoissonFrequency M a p.fstMod p.sndMod p.n p.m i
def rowWeight (v g b : ℕ → ℝ) (d e : ℕ) (y : Row) : ℂ :=
  (v y.n*v y.m*g (e*y.r)*b (d*y.t):ℝ)
def colWeight (w : ℕ → ℝ) (d e s : ℕ) : ℂ := w (d/e*s)
theorem chunk_sum (B : Bundle) (d e : ℕ) (v g w b : ℕ → ℝ) (M : ℝ) (a : ℤ) :
    ∑ p ∈ B.chunk d e, value M a v g w b p =
    ∑ y ∈ B.rows d e, ∑ s ∈ B.cols d e,
      rowWeight v g b d e y*colWeight w d e s*series M a d y s := by
  let F (y : Row) (s : ℕ) := rowWeight v g b d e y*colWeight w d e s*
    ∑' i : ℤ, wPoissonFrequency M a (left d y s) (right d y) y.n y.m i
  trans ∑ y ∈ B.rows d e, ∑ s ∈ B.cols d e, if y.c.Coprime s then F y s else 0
  · apply permute
    intro p hp
    have h := (mem_chunk.mp hp).2
    unfold F value
    rw [h.left_eq,h.right_eq]
    simp only [rowWeight,colWeight,Source.row,Source.col,Nat.mul_div_cancel' h.shares.1,
      Nat.mul_div_cancel' h.dvd,Nat.mul_div_cancel' h.shares.2.2.2.2,Complex.ofReal_mul]
  · simp only [F,series,mul_ite,mul_zero]
namespace Ranges
variable {B : Bundle} {x M N Q R U : ℝ} {a : ℤ} {n d e : ℕ}
  {v g w b : ℕ → ℝ} (h : Ranges B x M N Q R U a n) (r : Ready x n)
  (hw : Weights B v g w b)
theorem row_bound (h : Ranges B x M N Q R U a n) (r : Ready x n) (hw : Weights B v g w b) {y : Row} (hy : y ∈ B.rows d e) :
    ‖rowWeight v g b d e y‖ ≤ slack x n := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨hp,hp'⟩ := mem_chunk.mp hp
  obtain ⟨_,hr,_,hj,hn,hm⟩ := mem_domain.mp hp
  have hx : 1 ≤ x := by linarith only [r.size]
  have ht := (hw.inner _ hj).trans (r.div _ ((h.js _ hj).2.2.trans
    (pow_le_pow_right₀ hx (by decide : 2 ≤ 12))))
  simp only [rowWeight,Source.row,Nat.mul_div_cancel' hp'.shares.1,
    Nat.mul_div_cancel' hp'.dvd,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (mul_le_one₀ (mul_le_one₀ (hw.short _ hn) (abs_nonneg _) (hw.short _ hm))
      (abs_nonneg _) (hw.factor _ hr))).trans ht
theorem col_bound (hw : Weights B v g w b) {s : ℕ} (hs : s ∈ B.cols d e) :
    ‖colWeight w d e s‖ ≤ 1 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
  obtain ⟨hp,hp'⟩ := mem_chunk.mp hp
  rw [colWeight,Source.col,Nat.mul_div_cancel' hp'.shares.2.2.2.2,Complex.norm_real,Real.norm_eq_abs]
  exact hw.mark _ (mem_domain.mp hp).2.2.1
theorem chunk_bound (h : Ranges B x M N Q R U a n) (r : Ready x n) (hw : Weights B v g w b) (ha : a.natAbs = 2) (d e : ℕ) :
    ‖∑ p ∈ B.chunk d e, value M a v g w b p‖ ≤ (M*N^2/Q/liftEnvelope x n^2)/d := by
  rcases (B.chunk d e).eq_empty_or_nonempty with h₀|h₀
  · rw [h₀,sum_empty,norm_zero]
    have hm : 0 < M := by linarith only [h.long]
    have hq := zero_lt_one.trans_le h.outer
    positivity
  obtain ⟨h₁,h₂⟩ := h.to_geometry r h₀
  rw [chunk_sum]
  exact r.rows (h.to_layout h₀) h₁ h₂ ha (fun _ hy => h.row_bound r hw hy)
    (fun _ hs => col_bound hw hs)
end Ranges
end Bundle
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open Scale AllBands
namespace Bundle
variable {B : Bundle} {x M N Q R U : ℝ} {a : ℤ} {n : ℕ}
theorem Ranges.sum_chunks (h : Ranges B x M N Q R U a n) (F : Source → ℂ) :
    ∑ p ∈ B.live, F p =
    ∑ d ∈ Ioc 0 ⌊x^2⌋₊, ∑ e ∈ d.divisors, ∑ p ∈ B.chunk d e, F p := by
  have ht (p : Source) (hp : p ∈ B.live) : p.common ∈ Ioc 0 ⌊x^2⌋₊ := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    have h₃ := h.js _ (mem_domain.mp h₁).2.2.2.1
    exact mem_Ioc.mpr ⟨h₂.common_pos,(Nat.le_of_dvd h₂.second
      (Nat.gcd_dvd_right (p.r*p.s) p.j)).trans (Nat.le_floor h₃.2.2)⟩
  rw [← sum_fiberwise_of_maps_to ht F]
  refine sum_congr rfl fun d hd => ?_
  have hc (p : Source) (hp : p ∈ B.live.filter (fun p => p.common = d)) : p.part ∈ d.divisors := by
    rw [← (mem_filter.mp hp).2]
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,
      (mem_filter.mp (mem_filter.mp hp).1).2.common_pos.ne'⟩
  exact (sum_fiberwise_of_maps_to hc F).symm
theorem Ready_cost (r : Ready x n) {Z : ℝ} (hz : 0 ≤ Z) :
    (∑ d ∈ Ioc 0 ⌊x^2⌋₊, ∑ _e ∈ d.divisors, (Z/liftEnvelope x n^2)/d) ≤
      Z/liftEnvelope x n := by
  have hx : 1 ≤ x := by linarith only [r.size]
  have he : 0 < liftEnvelope x n := by linarith only [r.large]
  have hx' := one_le_pow₀ hx (n := 2)
  have ht := sum_fouvryTau_div_le_real 2 hx'
  have he' : (1+log (x^2))^2 ≤ liftEnvelope x n := by
    have hl : 1+log (x^2) ≤ slack x n := (add_le_add le_rfl
      (log_le_log (zero_lt_one.trans_le hx') (pow_le_pow_right₀ hx (by decide : 2 ≤ 12)))).trans r.log
    rw [← r.save]
    exact (pow_le_pow_left₀ (by linarith only [log_nonneg hx']) hl 2).trans
      (pow_le_pow_right₀ (by linarith only [r.margin]) (by decide))
  calc
    _ = Z/liftEnvelope x n^2 * ∑ d ∈ Ioc 0 ⌊x^2⌋₊, (fouvryTau 2 d:ℝ)/d := by
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_const,nsmul_eq_mul,fouvryTau_two]; ring
    _ ≤ Z/liftEnvelope x n^2*liftEnvelope x n :=
      mul_le_mul_of_nonneg_left (ht.trans he') (by positivity)
    _ = _ := by field_simp
theorem Ranges.bound (h : Ranges B x M N Q R U a n) (r : Ready x n) (ha : a.natAbs = 2)
    {v g w b : ℕ → ℝ} (hw : Weights B v g w b) :
    ‖∑ p ∈ B.live, value M a v g w b p‖ ≤ M*N^2/Q/liftEnvelope x n := by
  have hm : 0 < M := by linarith only [h.long]
  have hq := zero_lt_one.trans_le h.outer
  rw [h.sum_chunks]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun d _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun e _ => h.chunk_bound r hw ha d e)).trans
    (Ready_cost r (by positivity)))
end Bundle
end Exact
end H1Head.Pascadi.W5.Third
end
end
/- H1SimpleFront -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate Interval
namespace H1Joint.Mark.Direct.Rebate
open H1ShellCounts TwinH2 TwinH2.PrimeConditions H1Head H1Head.Pascadi H1Tail.WuGrid.Fixed
open H1Tail.Flow.PrimeBox.Two.Sift
open H1Tail H1Tail.Flow H1Tail.Flow.Front
open H1Tail.Flow.Front.Tariff H1Tail.Sparse.Cost H1Tail.FiniteGain
structure Route (T ν δ L M R : ℝ) : Prop where
  lnn : 0 ≤ L
  mid : 1/9 ≤ M
  mhi : M ≤ 2/7
  rnn : 0 ≤ R
  outer : L+R ≤ 4/9
  left : L = ν-δ
  total : L+M+R = T
  diag : 2*(ν+R+M)-M ≤ 1-1/30000
  step : 2*(ν+R+M)+3*M ≤ 2-1/30000
  short : 23*(ν+R+M)+8*M ≤ 16-1/2500
  radial : 23*(ν+R+M)+16*M ≤ 18-1/2500
end H1Joint.Mark.Direct.Rebate
end
end
/- H1CommonShort -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate Interval
namespace H1Tail.TypeIII.CommonShort
open H1ShellCounts TwinH2 TwinH2.PrimeConditions H1Head H1Head.Pascadi H1Tail.WuGrid.Fixed
open H1Tail.Flow.PrimeBox.Two.Sift
open H1Tail H1Tail.Flow H1Tail.Flow.Front
open H1Tail.Flow.Front.Tariff H1Tail.Sparse.Cost H1Tail.FiniteGain
open H1Tail.Flow.PrimeBox.Two
open H1Tail.TypeIII.Unmarked H1Tail.Flow.PrimeBox
open H1Tail.TypeIII.FreePair
open TwinH2.CharacterBilinear TwinH2.Linnik
def separate (M : ℝ) (β f : ℕ → ℝ) : BoxKernel :=
  fun q i j n k => if n ≠ k ∧ n.Coprime k then lowTailPoissonBoxKernel M β f q i j n k else 0
end H1Tail.TypeIII.CommonShort
end
end
/- H1AddFlatSeparateReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
namespace Convolution
def index (z : ℕ × ℕ) := z.1*z.2
def indices (A S : Finset ℕ) := (A ×ˢ S).image index
def coeff (A S : Finset ℕ) (g w : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ z ∈ (A ×ˢ S).filter (fun z => index z = i), g z.1*w z.2
variable {A S : Finset ℕ} {g w : ℕ → ℝ} {i : ℕ}
theorem mem {A S : Finset ℕ} {i : ℕ} :
    i ∈ indices A S ↔ ∃ r ∈ A, ∃ s ∈ S, r*s = i := by
  simp only [indices,mem_image,Prod.exists,mem_product,index]
  constructor
  · rintro ⟨r,s,⟨hr,hs⟩,he⟩
    exact ⟨r,hr,s,hs,he⟩
  · rintro ⟨r,hr,s,hs,he⟩
    exact ⟨r,s,⟨hr,hs⟩,he⟩
theorem bound (hg : ∀ r ∈ A, |g r| ≤ 1) (hw : ∀ s ∈ S, |w s| ≤ 1)
    (hi : 0 < i) : |coeff A S g w i| ≤ i.divisors.card := by
  let T := (A ×ˢ S).filter (fun z => index z = i)
  have hc : T.card ≤ i.divisors.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro z hz
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hz).2 ▸ dvd_mul_right _ _,hi.ne'⟩
    · rintro ⟨r,s⟩ hz ⟨t,u⟩ hv he
      change r = t at he
      subst t
      have h₁ : r*s = i := (mem_filter.mp hz).2
      have h₂ : r*u = i := (mem_filter.mp hv).2
      have hr : r ≠ 0 := by intro h; rw [h,zero_mul] at h₁; exact hi.ne h₁
      rw [mul_left_cancel₀ hr (h₁.trans h₂.symm)]
  unfold coeff
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ T, (1:ℝ) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hz).1
      rw [abs_mul]
      exact (mul_le_mul (hg _ hr) (hw _ hs) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one]; exact Nat.cast_le.mpr hc
theorem expand (A S : Finset ℕ) (g w F : ℕ → ℝ) :
    ∑ i ∈ indices A S, coeff A S g w i*F i =
    ∑ r ∈ A, ∑ s ∈ S, g r*w s*F (r*s) := by
  let f (z : ℕ × ℕ) := g z.1*w z.2*F (index z)
  have h (z : ℕ × ℕ) (hz : z ∈ A ×ˢ S) : index z ∈ indices A S := mem_image_of_mem _ hz
  rw [← sum_product']
  change _ = ∑ z ∈ A ×ˢ S, f z
  rw [← sum_fiberwise_of_maps_to h f]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff,sum_mul]
  refine sum_congr rfl fun z hz => ?_
  unfold f
  rw [(mem_filter.mp hz).2]
theorem expand_complex (A S : Finset ℕ) (g w : ℕ → ℝ) (F : ℕ → ℂ) :
    ∑ i ∈ indices A S, (coeff A S g w i:ℂ)*F i =
    ∑ r ∈ A, ∑ s ∈ S, ((g r*w s:ℝ):ℂ)*F (r*s) := by
  apply Complex.ext
  · simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] using expand A S g w (fun i => (F i).re)
  · simpa only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero] using expand A S g w (fun i => (F i).im)
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
open Scale AllBands
namespace Convolution
def box (P V A S : Finset ℕ) : Bundle := ⟨V,A,S,indices A S,P⟩
def atom (M : ℝ) (v b : ℕ → ℝ) (q i j n m : ℕ) : ℂ :=
  if n ≠ m ∧ n.Coprime m ∧ WCompatible (q*i) (q*j) n m then
    ((v n*v m*b j:ℝ):ℂ)*(∑' z : ℤ, wPoissonFrequency M (-2) (q*i) (q*j) n m z)
  else 0
theorem separate_atom (M : ℝ) (v b : ℕ → ℝ) (q i j n m : ℕ) :
    CommonShort.separate M v b q i j n m = (b i:ℂ)*atom M v b q i j n m := by
  unfold CommonShort.separate atom lowTailPoissonBoxKernel
  by_cases h : n ≠ m ∧ n.Coprime m
  · rw [if_pos h]
    by_cases hc : WCompatible (q*i) (q*j) n m
    · rw [if_pos hc,if_pos ⟨h.1,h.2,hc⟩]
      simp only [Complex.conj_ofReal,Complex.ofReal_mul]
      ring
    rw [if_neg hc,if_neg (fun h => hc h.2.2),mul_zero]
  rw [if_neg h,if_neg (fun hh => h ⟨hh.1,hh.2.1⟩),mul_zero]
theorem expand_separate (P V A S : Finset ℕ) (M : ℝ) (v g w : ℕ → ℝ) :
    let I := indices A S
    let b := coeff A S g w
    bfiCellSum P I V (CommonShort.separate M v b) =
      ∑ q ∈ V, ∑ r ∈ A, ∑ s ∈ S, ∑ j ∈ I, ∑ n ∈ P, ∑ m ∈ P,
        ((g r*w s:ℝ):ℂ)*atom M v b q (r*s) j n m := by
  intro I b
  rw [bfiCellSum]
  refine sum_congr rfl fun q _ => ?_
  have h := expand_complex A S g w
    (fun i => ∑ j ∈ I, ∑ n ∈ P, ∑ m ∈ P, atom M v b q i j n m)
  simp only [mul_sum] at h
  simp only [separate_atom]
  exact h
variable {P V A S : Finset ℕ} {x M N Q R U : ℝ} {k : ℕ}
theorem eligible_iff (h : (box P V A S).Ranges x M N Q R U (-2) k)
    {p : Source} (hp : p ∈ (box P V A S).domain) :
    Source.Eligible p ↔ p.n ≠ p.m ∧ p.n.Coprime p.m ∧
      WCompatible p.fstMod p.sndMod p.n p.m := by
  refine ⟨fun e => ⟨e.different,e.units,e.compat⟩,?_⟩
  obtain ⟨hq,hr,hs,hj,hn,hm⟩ := Bundle.mem_domain.mp hp
  intro he
  have hn₁ : 1 < N := by linarith only [h.numbers]
  exact ⟨Nat.cast_pos.mp ((zero_lt_one.trans_le h.outer).trans_le (h.qs _ hq).1),
    Nat.cast_pos.mp (h.factor.trans_le (h.rs _ hr).1),
    Nat.cast_pos.mp (h.mark.trans_le (h.ss _ hs).2.1),
    Nat.cast_pos.mp ((mul_pos h.factor h.mark).trans_le (h.js _ hj).1),
    by exact_mod_cast hn₁.trans_le (h.points _ hn).1,
    Nat.cast_pos.mp ((zero_lt_one.trans hn₁).trans_le (h.points _ hm).1),he.2.1,he.2.2⟩
theorem cell_eq (h : (box P V A S).Ranges x M N Q R U (-2) k)
    (v g w : ℕ → ℝ) :
    let I := indices A S
    let b := coeff A S g w
    bfiCellSum P I V (CommonShort.separate M v b) =
      ∑ p ∈ (box P V A S).live, Bundle.value M (-2) v g w b p := by
  intro I b
  let B := box P V A S
  let F (p : Source) :=
    ((g p.r*w p.s:ℝ):ℂ)*atom M v b p.q (p.r*p.s) p.j p.n p.m
  rw [expand_separate]
  trans ∑ p ∈ B.domain, F p
  · simp only [B,Bundle.domain,box,sum_product,F,Source.q,Source.r,Source.s,Source.j,
      Source.n,Source.m,b]
  rw [Bundle.live,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  rw [eligible_iff h hp]
  unfold F atom Bundle.value Source.fstMod Source.sndMod
  split_ifs
  · simp only [Complex.ofReal_mul]; ring
  · rw [mul_zero]
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
open Scale AllBands
namespace Convolution
variable {P V A S : Finset ℕ} {x M N Q R U W : ℝ} {k : ℕ}
  {β g w : ℕ → ℝ}
theorem cell_bound (h : (box P V A S).Ranges x M N Q R U (-2) k)
    (hr : Ready x k) (hW : 0 < W) (hv : ∀ i ∈ P, |β i| ≤ W)
    (hg : ∀ i ∈ A, |g i| ≤ 1) (hw : ∀ i ∈ S, |w i| ≤ 1) :
    ‖bfiCellSum P (indices A S) V (CommonShort.separate M β (coeff A S g w))‖ ≤
      W^2*(M*N^2/Q/liftEnvelope x k) := by
  let v (i : ℕ) := β i/W
  let b := coeff A S g w
  let B := box P V A S
  have hw' : B.Weights v g w b := by
    refine ⟨?_,hg,hw,?_⟩
    · intro i hi
      rw [show v i = β i/W from rfl,abs_div,abs_of_pos hW,div_le_one hW]
      exact hv i hi
    intro i hi
    exact bound hg hw (Nat.cast_pos.mp ((mul_pos h.factor h.mark).trans_le (h.js i hi).1))
  have he : ∑ p ∈ B.live, Bundle.value M (-2) β g w b p =
      ((W^2:ℝ):ℂ) * ∑ p ∈ B.live, Bundle.value M (-2) v g w b p := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold Bundle.value
    rw [← mul_assoc,← Complex.ofReal_mul]
    congr 2
    unfold v
    field_simp
  rw [cell_eq h,he,norm_mul,Complex.norm_of_nonneg (sq_nonneg W)]
  exact mul_le_mul_of_nonneg_left (h.bound hr (by decide) hw') (sq_nonneg W)
theorem cell_log (h : (box P V A S).Ranges x M N Q R U (-2) k)
    (hr : Ready x k) (hW : 0 < W) (hv : ∀ i ∈ P, |β i| ≤ W)
    (hg : ∀ i ∈ A, |g i| ≤ 1) (hw : ∀ i ∈ S, |w i| ≤ 1)
    {D : ℕ} (hlog : (log x)^D ≤ liftEnvelope x k) :
    (bfiCellSum P (indices A S) V (CommonShort.separate M β (coeff A S g w))).re ≤
      W^2*(x*N/Q/(log x)^D) := by
  have hx : 1 < x := by linarith only [hr.size]
  have hh := log_pos hx
  have hm : 0 < M := by linarith only [h.long]
  have hq := zero_lt_one.trans_le h.outer
  refine (Complex.re_le_norm _).trans ((cell_bound h hr hW hv hg hw).trans ?_)
  rw [show M*N^2 = x*N by rw [h.scale]; ring]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by rw [← show M*N^2 = x*N by rw [h.scale]; ring]; positivity)
      (by positivity) hlog) (sq_nonneg _)
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
open Scale AllBands
namespace Convolution
open H1Joint.Mark.Direct.Rebate Filter
def depth : ℕ := 1000000000
theorem priced_powers {x y z a b : ℝ} (hx : 1 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : y ≤ x^a) (hb : z ≤ x^b) (i j k l : ℕ)
    (h : 4/(depth:ℝ)*i+a*j+b*k ≤ l) :
    liftEnvelope x depth^i*y^j*z^k ≤ x^l := by
  have hx₀ := zero_lt_one.trans_le hx
  rw [liftEnvelope_eq hx₀.le]
  calc
    _ ≤ (x^(4/(depth:ℝ)))^i*(x^a)^j*(x^b)^k := by gcongr
    _ = x^(4/(depth:ℝ)*i+a*j+b*k) := by
      rw [← rpow_mul_natCast hx₀.le,← rpow_mul_natCast hx₀.le,
        ← rpow_mul_natCast hx₀.le,← rpow_add hx₀,← rpow_add hx₀]
    _ ≤ _ := (rpow_le_rpow_of_exponent_le hx h).trans_eq (rpow_natCast x l)
theorem cone_general {x E c y z : ℝ} (he : 0 < E) (hc : 0 < c) (hc' : c ≤ E)
    (hy : 0 < y) (hz : 0 < z)
    (h₁ : E^49*y^2*z^1 ≤ x^1) (h₂ : E^198*(y*z)^2*z^3 ≤ x^2)
    (h₃ : E^885*(y*z)^23*z^8 ≤ x^16) (h₄ : E^1279*(y*z)^23*z^16 ≤ x^18) :
    Cone x E (E^96) c (y*z) z := by
  constructor
  · rw [pow_one,pow_one] at h₁
    calc
      _ ≤ E^48*E*(y*z)^2 := by gcongr
      _ = E^49*y^2*z*z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ hz.le
  · calc
      _ ≤ E^196*E^2*(y*z)^2*z^3 := by gcongr
      _ = E^198*(y*z)^2*z^3 := by ring
      _ ≤ _ := h₂
  · calc
      _ ≤ E^197*(E^96)^7*E^16*(y*z)^23*z^8 := by gcongr
      _ = E^885*(y*z)^23*z^8 := by ring
      _ ≤ _ := h₃
  · calc
      _ ≤ E^781*(E^96)^5*E^18*(y*z)^23*z^16 := by gcongr
      _ = E^1279*(y*z)^23*z^16 := by ring
      _ ≤ _ := h₄
theorem cone_of_route {x T ν δ l m r R U : ℝ} (h : Ready x depth)
    (p : Route T ν δ l m r) (hr : 0 < R) (hu : 0 < U)
    (hr' : R ≤ x^r) (hu' : U ≤ x^m) :
    Cone x (liftEnvelope x depth) (liftEnvelope x depth^96)
      (2*(6*slack x depth)) (x^ν*R*U) U := by
  have hx : 1 ≤ x := by linarith only [h.size]
  have hx₀ := zero_lt_one.trans_le hx
  have he : 0 < liftEnvelope x depth := by linarith only [h.large]
  have hs : 0 < slack x depth := by linarith only [h.margin]
  have hc : 2*(6*slack x depth) ≤ liftEnvelope x depth := by
    rw [← h.save]
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith only [h.margin] :
      1 ≤ slack x depth) (by decide : 2 ≤ 8))
    nlinarith only [h.margin]
  have ha : x^ν*R ≤ x^(ν+r) := by rw [rpow_add hx₀]; gcongr
  have hb : x^ν*R*U ≤ x^(ν+r+m) := by rw [rpow_add hx₀]; gcongr
  refine cone_general he (by positivity) hc (by positivity) hu ?_ ?_ ?_ ?_
  · apply priced_powers hx (by positivity) hu.le ha hu'
    norm_num [depth]
    linarith only [p.diag]
  · apply priced_powers hx (by positivity) hu.le hb hu'
    norm_num [depth]
    linarith only [p.step]
  · apply priced_powers hx (by positivity) hu.le hb hu'
    norm_num [depth]
    linarith only [p.short]
  · apply priced_powers hx (by positivity) hu.le hb hu'
    norm_num [depth]
    linarith only [p.radial]
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
open Scale AllBands
namespace Convolution
open H1Joint.Mark.Direct.Rebate Filter
open H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
structure Sized (x l m r : ℝ) (V A S : Finset ℕ) (Q : ℕ) (R U : ℝ) : Prop where
  outer : 1 ≤ Q
  factor : 0 < R
  mark : 0 < U
  qcap : (Q:ℝ) ≤ x^l
  rcap : R ≤ x^r
  ucap : U ≤ x^m
  qs : V ⊆ Icc Q (2*Q)
  odd : ∀ q ∈ V, q.Coprime 2
  rs : ∀ a ∈ A, a.Coprime 2 ∧ R ≤ a ∧ (a:ℝ) ≤ 2*R ∧ (a:ℝ) ≤ x^r
  ss : ∀ b ∈ S, b.Coprime 2 ∧ U ≤ b ∧ (b:ℝ) ≤ 3/2*U ∧ (b:ℝ) ≤ x^m
namespace Sized
variable {x T ν δ l m r R U W : ℝ} {V A S : Finset ℕ} {Q : ℕ}
  (h : Sized x l m r V A S Q R U)
theorem outer_range (h : Sized x l m r V A S Q R U) {q : ℕ} (hq : q ∈ V) : (Q:ℝ) ≤ q ∧ (q:ℝ) ≤ 2*Q := by
  exact_mod_cast mem_Icc.mp (h.qs hq)
theorem inner_range (h : Sized x l m r V A S Q R U) {i : ℕ} (hi : i ∈ indices A S) :
    i.Coprime 2 ∧ R*U ≤ (i:ℝ) ∧ (i:ℝ) ≤ 3*(R*U) ∧ (i:ℝ) ≤ x^r*x^m := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem.mp hi
  obtain ⟨ha₀,ha₁,ha₂,ha₃⟩ := h.rs a ha
  obtain ⟨hb₀,hb₁,hb₂,hb₃⟩ := h.ss b hb
  rw [Nat.cast_mul]
  refine ⟨Nat.coprime_mul_iff_left.mpr ⟨ha₀,hb₀⟩,mul_le_mul ha₁ hb₁ h.mark.le
    (Nat.cast_nonneg _),?_,mul_le_mul ha₃ hb₃ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha₃)⟩
  exact (mul_le_mul ha₂ hb₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha₂)).trans_eq (by ring)
theorem inner_pos (h : Sized x l m r V A S Q R U) {i : ℕ} (hi : i ∈ indices A S) : 0 < i :=
  Nat.cast_pos.mp ((mul_pos h.factor h.mark).trans_le (h.inner_range hi).2.1)
theorem inner_cap (h : Sized x l m r V A S Q R U) (hx : 1 ≤ x) (p : Route T ν δ l m r)
    {i : ℕ} (hi : i ∈ indices A S) : (i:ℝ) ≤ x := by
  refine (h.inner_range hi).2.2.2.trans ?_
  rw [← rpow_add (zero_lt_one.trans_le hx)]
  exact (rpow_le_rpow_of_exponent_le hx
    (by linarith only [p.lnn,p.outer,p.mhi] : r+m ≤ 1)).trans_eq (rpow_one _)
theorem ranges (h : Sized x l m r V A S Q R U) (hp : Ready x depth) (p : Route T ν δ l m r) (hd : 0 < δ)
    (hv : 1/1000 ≤ ν) (hv' : ν ≤ 1/2) (hx' : 8 ≤ x^(1/1000:ℝ))
    {P : Finset ℕ} (hP : (∀ i ∈ P, x^ν ≤ (i:ℝ) ∧ (i:ℝ) ≤ 2*x^ν)) :
    (box P V A S).Ranges x (x^(1-ν)) (x^ν) Q R U (-2) depth := by
  have hx : 1 ≤ x := by linarith only [hp.size]
  have hx₀ := zero_lt_one.trans_le hx
  have hh {y : ℝ} (hy : y ≤ 1) : x^y ≤ x :=
    (rpow_le_rpow_of_exponent_le hx hy).trans_eq (rpow_one x)
  refine ⟨by rw [← rpow_add hx₀,sub_add_cancel,rpow_one],?_,
    hx'.trans (rpow_le_rpow_of_exponent_le hx hv),by exact_mod_cast h.outer,
    h.qcap.trans (rpow_le_rpow_of_exponent_le hx (by linarith only [p.left,hd])),
    h.factor,h.mark,h.rcap.trans (hh (by linarith only [p.lnn,p.outer])),
    h.ucap.trans (hh (by linarith only [p.mhi])),?_,fun q hq => h.outer_range hq,?_,?_,?_,
    cone_of_route hp p h.factor h.mark h.rcap h.ucap⟩
  · exact (show (4:ℝ) ≤ 8 by norm_num).trans (hx'.trans (rpow_le_rpow_of_exponent_le hx
      (by linarith only [hv'])))
  · intro i hi
    exact hP i hi
  · intro i hi
    exact ⟨(h.rs _ hi).2.1,(h.rs _ hi).2.2.1⟩
  · intro i hi
    exact ⟨(h.ss _ hi).1,(h.ss _ hi).2.1,(h.ss _ hi).2.2.1⟩
  intro i hi
  exact ⟨(h.inner_range hi).2.1,(h.inner_range hi).2.2.1,
    (h.inner_cap hx p hi).trans (le_self_pow₀ hx (by decide))⟩
end Sized
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
open Scale AllBands
namespace Convolution
open H1Joint.Mark.Direct.Rebate Filter
open H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
section
theorem eventually_separate (hEst : H1FourthEstimate) (D : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ {T ν δ l m r R U W : ℝ} {P V A S : Finset ℕ} {Q : ℕ}
      {β g w : ℕ → ℝ}, Route T ν δ l m r → Sized x l m r V A S Q R U →
      0 < δ → 1/1000 ≤ ν → ν ≤ 1/2 → (∀ i ∈ P, x^ν ≤ (i:ℝ) ∧ (i:ℝ) ≤ 2*x^ν) →
      0 < W → (∀ i ∈ P, |β i| ≤ W) → (∀ i ∈ A, |g i| ≤ 1) → (∀ i ∈ S, |w i| ≤ 1) →
      (bfiCellSum P (indices A S) V
        (CommonShort.separate (x^(1-ν)) β (coeff A S g w))).re ≤
      W^2*(x*x^ν/Q/(log x)^D) := by
  have he : 0 < 4/(depth:ℝ) := by norm_num [depth]
  filter_upwards [(eventually_ready (hEst := hEst)) (show 4 ≤ depth by decide),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).eventually_ge_atTop 8,
    H1Tail.Flow.PrimeBox.Two.eventually_log_pow_le D he] with x h hx hl
  intro T ν δ l m r R U W P V A S Q β g w p b hd hv hv' hP hW hβ hg hw
  have h₀ : 0 ≤ x := by linarith only [h.size]
  rw [← liftEnvelope_eq h₀] at hl
  exact cell_log (b.ranges h p hd hv hv' hx hP) h hW hβ hg hw hl
end
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
end

open Filter Finset Real H1LowTail TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform ComplexConjugate
namespace H1FiniteRemainder
noncomputable section
open H1Tail.TypeIII.CommonShort

def error (M : ℝ) (d e n k : ℕ) : ℝ :=
  if (n ≠ k ∧ n.Coprime k) ∧ n.Coprime d ∧ k.Coprime e ∧ Nat.ModEq (d.gcd e) n k then
    (∑ m ∈ Icc 0 ⌈3*M⌉₊, if Int.ModEq d ((m:ℤ)*n) (-2) ∧ Int.ModEq e ((m:ℤ)*k) (-2)
     then dyadicBump (m/M) else 0) -
      M/(d.lcm e:ℝ)*(𝓕 (fun y : ℝ => (dyadicBump y:ℂ)) 0).re
  else 0

theorem mass :
    (𝓕 (fun y : ℝ => (dyadicBump y:ℂ)) 0).re = dyadicCutoffMass := by
  rw [dyadicCutoffMass,SchwartzMap.fourier_coe]
  rfl

theorem entry {M : ℝ} (hm : 0 < M) (β f : ℕ → ℝ) (q i j n k : ℕ)
    (hi : 0 < q*i) (hj : 0 < q*j) :
    (separate M β f q i j n k).re =
      β n*β k*f i*f j*error M (q*i) (q*j) n k := by
  by_cases hu : n ≠ k ∧ n.Coprime k
  · by_cases hv : WCompatible (q*i) (q*j) n k
    · have hv' := hv
      unfold WCompatible at hv'
      have ht := productProgressionWeight_eq_main_add_fourier hm (-2) hi.ne' hj.ne' hv
      rw [separate,if_pos hu,lowTailPoissonBoxKernel,if_pos hv,error,if_pos (And.intro hu hv'),mass]
      simp only [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact congrArg (β n*β k*f i*f j*·) (eq_sub_of_add_eq' ht.symm)
    · have hv' := hv
      unfold WCompatible at hv'
      rw [separate,if_pos hu,lowTailPoissonBoxKernel,if_neg hv,error,if_neg,Complex.zero_re,mul_zero]
      exact fun h => hv' h.2
  rw [separate,if_neg hu,error,if_neg,Complex.zero_re,mul_zero]
  exact fun h => hu h.1

set_option maxHeartbeats 1450000 in
theorem cell {M : ℝ} (hm : 0 < M) (β f : ℕ → ℝ) (N I V : Finset ℕ)
    (hi : ∀ i ∈ I, 0 < i) (hv : ∀ q ∈ V, 0 < q) :
    (bfiCellSum N I V (separate M β f)).re =
    ∑ q ∈ V, ∑ i ∈ I, ∑ j ∈ I, ∑ n ∈ N, ∑ k ∈ N,
      β n*β k*f i*f j*error M (q*i) (q*j) n k := by
  simp only [bfiCellSum,Complex.re_sum]
  exact sum_congr rfl fun q hq => sum_congr rfl fun i hi' => sum_congr rfl fun j hj =>
    sum_congr rfl fun n _ => sum_congr rfl fun k _ =>
      entry hm β f q i j n k (Nat.mul_pos (hv q hq) (hi i hi')) (Nat.mul_pos (hv q hq) (hi j hj))

end
end H1FiniteRemainder
open H1Tail.TypeIII.CommonShort

open H1Head.Pascadi.W5.Third.Exact.Convolution

open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff

set_option maxRecDepth 4500 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1.H2 := by
  intro h
  let ev_hEst : H1FourthEstimate := ⟨h⟩
  intro D
  filter_upwards [(eventually_separate (hEst := ev_hEst)) D,eventually_gt_atTop (1:ℝ)] with x he hx
  intro r ν m W hv hv' l v hm hmu hr hrl hd ht hs hu Q R U V A S hQ hR hU hq hr' hu' hV ho hA hS N hN β g w hW hβ hg hw
  have route : H1Joint.Mark.Direct.Rebate.Route (l+m+r) ν (1/1000000) l m r :=
    ⟨by unfold l; linarith only [hv],hm,hmu,hr,hrl,rfl,rfl,hd,ht,hs,hu⟩
  have sz : Sized x l m r V A S Q R U := ⟨hQ,hR,hU,hq,hr',hu',hV,ho,hA,hS⟩
  have hh := he route sz (by norm_num) hv hv' hN hW hβ hg hw
  have hx₀ := zero_lt_one.trans hx
  rw [H1FiniteRemainder.cell (by positivity) β (coeff A S g w) N (indices A S) V
      (fun _ hi => sz.inner_pos hi) (fun q hv => hQ.trans (mem_Icc.mp (hV hv)).1)] at hh
  exact hh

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
