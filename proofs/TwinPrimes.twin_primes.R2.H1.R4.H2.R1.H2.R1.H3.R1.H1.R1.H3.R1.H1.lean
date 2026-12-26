import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib
/-!
The crossing diagonal is bounded by a divisor count.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi.Additive
end H1Head.Pascadi.Additive
namespace H1Head.Pascadi.LevelTrace
end H1Head.Pascadi.LevelTrace
namespace H1Head.Pascadi.WattSeedInput.Iteration
end H1Head.Pascadi.WattSeedInput.Iteration
namespace H1Spectrum
end H1Spectrum
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
/- H1AddThinCapacityReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.WattSeedInput.Iteration
open H1Head.BFI
namespace AllBands
open H1Head.Pascadi.LevelTrace
def rho : ℝ := wattRadialRatio (5/4) (8/5) (4/5) (5/4)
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
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open H1Head.Pascadi.W5.AllBands


private theorem crossFiberCard
    (P : Finset (ℕ × ℤ)) (hp : ∀ p ∈ P, 0 < p.1 ∧ p.2 ≠ 0)
    (p : ℕ × ℤ) (hmem : p ∈ P) :
    (P.filter (fun v => p.2*(p.1:ℤ)=v.2*(v.1:ℤ))).card ≤
      (p.2.natAbs*p.1).divisors.card := by
  let V := P.filter (fun v => p.2*(p.1:ℤ)=v.2*(v.1:ℤ))
  have hinj : Set.InjOn Prod.fst (↑V : Set (ℕ × ℤ)) := by
    intro u hu v hv he
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    have e : (v.1:ℤ) ≠ 0 := by exact_mod_cast (hp v (mem_filter.mp hv).1).1.ne'
    apply Prod.ext he
    change u.1 = v.1 at he
    rw [he] at hu'
    exact mul_right_cancel₀ e (hu'.symm.trans hv')
  have hsub : V.image Prod.fst ⊆ (p.2.natAbs*p.1).divisors := by
    intro k hk
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
    have hv' := (mem_filter.mp hv).2
    have h₁ : p.2.natAbs * p.1 = v.2.natAbs * v.1 := by
      simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs hv'
    refine Nat.mem_divisors.mpr ⟨?_,mul_ne_zero (Int.natAbs_ne_zero.mpr (hp p hmem).2)
      (hp p hmem).1.ne'⟩
    rw [h₁]
    exact dvd_mul_left _ _
  exact (card_image_of_injOn hinj).symm.le.trans (card_le_card hsub)

private theorem card_integer_window (T : Finset ℤ) (b : ℝ) (hb : 1 ≤ b)
    (ht : ∀ t ∈ T, |(t:ℝ)| ≤ b) : (T.card:ℝ) ≤ 3*b := by
  let m := ⌊b⌋
  have hm : 0 ≤ m := Int.floor_nonneg.mpr (zero_le_one.trans hb)
  have hsub : T ⊆ Icc (-m) m := by
    intro t ht'
    have hp := abs_le.mp (ht t ht')
    refine mem_Icc.mpr ⟨?_,Int.le_floor.mpr hp.2⟩
    exact neg_le.mp (Int.le_floor.mpr (by push_cast; linarith only [hp.1]))
  have hcount : ((Icc (-m) m).card:ℝ) = 2*(m:ℝ)+1 := by
    rw [Int.card_Icc]
    have hs : 0 ≤ m+1- -m := by omega
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hs]
    push_cast
    ring
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (hcount.le.trans (by linarith only [Int.floor_le b,hb]))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro n hn
  filter_upwards [eventually_global hn 8] with x hx
  intro E L Z A a S Q T F N R q C W J B r
  intro hL hZ hA hA' hS hS' _ha hN hR hq _hqN hB _hNx _hRx hE hLx hp _hpow hC hW hT hQ hF
  intro P K d
  have hposL : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hposZ : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have he : 0 < E := zero_lt_one.trans_le hx.size
  have hE8 : 8 ≤ E := hx.fixed
  have hposR : 0 < R := by linarith only [hR]
  have hposW : 0 < W := zero_lt_one.trans_le hW.1
  have hNR : 4 ≤ N*R := by linarith only [hB]
  have hbig : 1 ≤ x := by linarith only [hx.base]
  have hc : 0 < C := lt_of_lt_of_le (by positivity) hC.1
  have hI (i : ℤ) (hi : i ∈ J) : |(i:ℝ)| ≤ Z := by
    have h := mem_Ico.mp hi
    have h₁ : (-(Z:ℤ)) ≤ i := le_trans hA h.1
    have h₂ : i ≤ (Z:ℤ) := by omega
    exact abs_le.mpr ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  have hxZ : (Z:ℝ) ≤ x := by
    have hr : 1 ≤ r := (one_le_div (zero_lt_one.trans_le hq)).mpr _hqN
    have hp' : (Z:ℝ) ≤ E^48*Z*r := by
      exact (le_mul_of_one_le_left hposZ.le (one_le_pow₀ hx.size)).trans
        (le_mul_of_one_le_right (by positivity) hr)
    exact hp'.trans (hp.trans hLx)
  have hmemP (p : ℕ × ℤ) (hp' : p ∈ P) : 0 < p.1 ∧ p.2 ≠ 0 := by
    have hh := mem_product.mp hp'
    exact ⟨(show 0 < L by omega).trans_le (hS' p.1 hh.1).1,(mem_erase.mp hh.2).1⟩
  have hdiv (p : ℕ × ℤ) (hp' : p ∈ P) : ((p.2.natAbs*p.1).divisors.card:ℝ) ≤ E := by
    have hh := mem_product.mp hp'
    have hi : (p.2.natAbs:ℝ) ≤ x := by
      rw [show (p.2.natAbs:ℝ) = |(p.2:ℝ)| by
        simpa only [Int.cast_natCast,Int.cast_abs] using
          congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs p.2)]
      exact (hI p.2 (mem_erase.mp hh.2).2).trans hxZ
    have hj : (p.1:ℝ) ≤ 2*x := by
      have hlocal : (p.1:ℝ) ≤ 2*L := by exact_mod_cast (hS' p.1 hh.1).2
      exact hlocal.trans (mul_le_mul_of_nonneg_left hLx (by norm_num))
    apply hx.divisors
    rw [Nat.cast_mul]
    have hlarge : 2*x^2 ≤ x^12 := by
      have hx2 : 2 ≤ x^2 := by nlinarith only [hx.base,sq_nonneg (x-512)]
      calc
        _ ≤ x^2*x^2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
        _ = x^4 := by ring
        _ ≤ _ := pow_le_pow_right₀ hbig (by decide)
    exact (mul_le_mul hi hj (Nat.cast_nonneg _) (zero_le_one.trans hbig)).trans
      ((le_of_eq (by ring : x*(2*x)=2*x^2)).trans hlarge)
  have hcardP : (P.card:ℝ) ≤ L*Z := by
    dsimp only [P]
    rw [card_product,Nat.cast_mul]
    have hcardJ : J.card = Z := by simp [J,Int.card_Ico]
    have hc' : ((J.erase 0).card:ℝ) ≤ Z := Nat.cast_le.mpr ((card_le_card (erase_subset _ _)).trans_eq hcardJ)
    exact mul_le_mul (Nat.cast_le.mpr hS) hc' (Nat.cast_nonneg _) hposL.le
  have hK : K ≤ L*Z*E := by
    unfold K
    simp_rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    refine (sum_le_sum (fun p h => (Nat.cast_le.mpr (crossFiberCard P hmemP p h)).trans (hdiv p h))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcardP he.le
  have hK0 : 0 ≤ K := by unfold K; exact sum_nonneg fun p hp => sum_nonneg fun v hv => by split <;> norm_num
  have hqCard : (Q.card:ℝ) ≤ 17*(N*R*L) := by
    let m := ⌊16*(N*R*L)⌋₊
    have hcap (d : ℕ) (hd : d ∈ Q) : (d:ℝ) ≤ 16*(N*R*L) := by
      have hh := (div_le_iff₀ hc).mp (hQ d hd).2
      nlinarith only [hh,hC.2]
    have hsubset : Q ⊆ range (m+1) := fun d hd => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hcap d hd)))
    have hb : 1 ≤ N*R*L := one_le_mul_of_one_le_of_one_le (by linarith only [hNR])
      (by exact_mod_cast (show 1 ≤ L by omega))
    have hm := Nat.floor_le (show 0 ≤ 16*(N*R*L) by positivity)
    refine (Nat.cast_le.mpr (card_le_card hsubset)).trans ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
    linarith only [hm,hb]
  have htCard : (T.card:ℝ) ≤ 3*B := card_integer_window T B (by linarith only [hB]) hT
  have hfCard : (F.card:ℝ) ≤ 4*W := by
    have hf' (f : ℤ) (hf : f ∈ F) : |(f:ℝ)| ≤ 5/4*W := by
      have hh := (hF f hf).2
      rwa [show (f.natAbs:ℝ) = |(f:ℝ)| by
        simpa only [Int.cast_natCast,Int.cast_abs] using
          congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs f)] at hh
    exact (card_integer_window F (5/4*W) (by linarith only [hW.1]) hf').trans
      (by linarith only [hW.1])
  have hf : E^48*Z*W ≤ L := (mul_le_mul_of_nonneg_left hW.2 (by positivity)).trans hp
  have hEpow : 1632 ≤ E^29 := by
    exact ((show (1632:ℝ) ≤ 8^4 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hE8 4)).trans (pow_le_pow_right₀ hx.size (by decide))
  change d ≤ ((E^9)⁻¹)^2*(N^2*R^2*L^3)/2
  dsimp only [d,B]
  calc
    _ ≤ (L*Z*E)*(17*(N*R*L))*(3*(4*N*R))*(4*W) := by gcongr
    _ = 816*(N^2*R^2*L^2)*(Z*W*E) := by ring
    _ ≤ ((E^9)⁻¹)^2*(N^2*R^2*L^3)/2 := by
      have hrhs : ((E^9)⁻¹)^2*(N^2*R^2*L^3)/2 = (N^2*R^2*L^3)/(2*E^18) := by
        field_simp [he.ne'] <;> ring
      rw [hrhs,le_div_iff₀ (by positivity : (0:ℝ) < 2*E^18)]
      have hprod := mul_le_mul (show (1632:ℝ) ≤ E^29 from hEpow) hf
        (by positivity : 0 ≤ E^48*Z*W) (by positivity : 0 ≤ E^29)
      -- Cancel the common power of E before multiplying the shape and base.
      have hz : 1632*Z*W*E^19 ≤ L := by
        apply le_of_mul_le_mul_left _ (show 0 < E^29 by positivity)
        calc
          _ = 1632*(E^48*Z*W) := by ring
          _ ≤ E^29*L := hprod
      have ht := mul_le_mul_of_nonneg_left hz (show 0 ≤ N^2*R^2*L^2 by positivity)
      calc
        _ = (N^2*R^2*L^2)*(1632*Z*W*E^19) := by ring
        _ ≤ _ := ht.trans_eq (by ring)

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
