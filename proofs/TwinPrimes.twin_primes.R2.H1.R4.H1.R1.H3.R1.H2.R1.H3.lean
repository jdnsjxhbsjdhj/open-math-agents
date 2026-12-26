import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
Dyadic summation of completed Poisson rectangles with a common finite cutoff.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
section
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
structure TranslatedRectangle : Prop where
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
     let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
     let f(C D:ℝ)(u s:ℕ)(j l:ℤ):=
     ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(let q:=r*s;
     if u.Coprime q then (v (r/C):ℂ)*(((D/q:ℝ) • (𝓕 (fun z:ℝ=>(v z:ℂ))) (D/q*j))*
     k q j (l*u.gcdA q)) else 0)
     ∀ e>(0:ℝ),
     ∃ V≥(0:ℝ),∀ (P N L μ S U C D:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ),
     let Y:=C*sqrt S/sqrt (P*N/L)
     boxes P N L μ Q A B I J→16≤C→0≤D→4*P*N≤S*L→
     (∀ q:Q,(q.1.1:ℝ)≤U∧(q.1.2:ℝ)∈Set.Icc S (2*S))→∀ d:Q→ℕ→ℂ,
     ‖∑ q∈Q.attach,∑ i∈range I,∑ j∈range J,d q j*f C D q.1.1 q.1.2 (A+i) (B+j)‖≤
     V*D*sqrt U*p e P N L μ Y Q.card (m Q J d)
end

namespace H1.ShortC2
end H1.ShortC2
namespace H1AWu
end H1AWu
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1Spectrum
end H1Spectrum
namespace H1Tail
end H1Tail
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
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
def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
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
/- H1AWuFourierSign -/
section
open Finset Real
namespace H1AWu
noncomputable def completionKloosterman (q : ℕ) [NeZero q] (a b : ZMod q) : ℂ :=
  ∑ d : (ZMod q)ˣ, ZMod.stdAddChar (a*(d : ZMod q) + b*(↑d⁻¹ : ZMod q))
theorem completionKloosterman_unit_change (q : ℕ) [NeZero q]
    (u : (ZMod q)ˣ) (a b : ZMod q) :
    completionKloosterman q a b =
      completionKloosterman q (a*(u : ZMod q)) (b*(↑u⁻¹ : ZMod q)) := by
  unfold completionKloosterman
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft u)
  intro v
  change ZMod.stdAddChar ((a*(u : ZMod q))*(v : ZMod q) +
      (b*(↑u⁻¹ : ZMod q))*(↑v⁻¹ : ZMod q)) =
    ZMod.stdAddChar (a*(↑(u*v) : ZMod q)+b*(↑(u*v)⁻¹ : ZMod q))
  rw [Units.val_mul,mul_inv_rev,Units.val_mul]
  congr 1
  ring
theorem completionKloosterman_neg_neg (q : ℕ) [NeZero q] (a b : ZMod q) :
    completionKloosterman q (-a) (-b) = completionKloosterman q a b := by
  let u : (ZMod q)ˣ := ⟨-1,-1,by simp,by simp⟩
  have h := (completionKloosterman_unit_change q u a b).symm
  change completionKloosterman q (a*(-1)) (b*(-1)) = _ at h
  simpa only [mul_neg_one] using h
end H1AWu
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
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPhase -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def wPhaseInverse (n m : ℕ) : ℤ := n.gcdA m
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1S1SignedDyadicPartition -/
section
open Finset
namespace H1.ShortC2
noncomputable section
def bfiNatDyad (U k : ℕ) : Finset ℕ := (Icc 1 U).filter (fun n => Nat.log 2 n = k)
theorem mem_bfiNatDyad {U k n : ℕ} : n ∈ bfiNatDyad U k ↔ 2^k ≤ n ∧ n < 2^(k+1) ∧ n ≤ U := by
  unfold bfiNatDyad
  rw [mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hn,hU⟩,hk⟩
    rw [← hk]
    exact ⟨Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by decide) _,hU⟩
  · rintro ⟨h₁,h₂,hU⟩
    exact ⟨⟨(pow_pos (show 0 < (2:ℕ) by decide) k).trans_le h₁,hU⟩,Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂⟩
theorem sum_bfiNatDyad {A : Type*} [AddCommMonoid A] (U : ℕ) (F : ℕ → A) :
    (∑ n ∈ Icc 1 U,F n) = ∑ k ∈ range (Nat.log 2 U+1),∑ n ∈ bfiNatDyad U k,F n := by
  have h (n : ℕ) (hn : n ∈ Icc 1 U) : Nat.log 2 n ∈ range (Nat.log 2 U+1) :=
    mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.1 hn).2))
  exact (sum_fiberwise_of_maps_to h F).symm
def bfiSignedFrequency (positive : Bool) : ℕ ↪ ℤ :=
  ⟨if positive then fun n => (n:ℤ) else fun n => -(n:ℤ),by
    cases positive
    · exact fun a b h => Int.ofNat_inj.1 (neg_injective h)
    · exact fun a b h => Int.ofNat_inj.1 h⟩
theorem bfiSignedFrequency_natAbs (positive : Bool) (m : ℕ) : (bfiSignedFrequency positive m).natAbs = m := by
  cases positive <;> simp [bfiSignedFrequency]
theorem sum_bfiSignedFrequencies {A : Type*} [AddCommMonoid A] (U : ℕ) (F : ℤ → A) :
    (∑ n ∈ (Icc (-(U:ℤ)) (U:ℤ)).erase 0,F n) =
      ∑ positive : Bool,∑ k ∈ range (Nat.log 2 U+1),∑ m ∈ bfiNatDyad U k,F (bfiSignedFrequency positive m) := by
  let S := Icc 1 U
  have hCoverage : ((Icc (-(U:ℤ)) (U:ℤ)).erase 0) =
      S.map (bfiSignedFrequency false) ∪ S.map (bfiSignedFrequency true) := by
    ext n
    constructor
    · intro h
      obtain ⟨hn,hu⟩ := mem_erase.1 h
      have hN : n.natAbs ∈ S := by
        apply mem_Icc.2
        refine ⟨Int.natAbs_pos.2 hn,?_⟩
        exact_mod_cast (show (n.natAbs:ℤ) ≤ U by rw [Int.natCast_natAbs]; exact abs_le.mpr (mem_Icc.1 hu))
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · have he : bfiSignedFrequency false n.natAbs = n := by
          change -(n.natAbs:ℤ) = n
          rw [Int.natCast_natAbs,abs_of_neg hneg,neg_neg]
        exact mem_union.2 (Or.inl (mem_map.2 ⟨_,hN,he⟩))
      · have he : bfiSignedFrequency true n.natAbs = n := (Int.natAbs_of_nonneg hpos.le)
        exact mem_union.2 (Or.inr (mem_map.2 ⟨_,hN,he⟩))
    · intro h
      obtain h | h := mem_union.1 h
      · obtain ⟨m,hm,he⟩ := mem_map.1 h
        rw [← he]
        change -(m:ℤ) ∈ (Icc (-(U:ℤ)) (U:ℤ)).erase 0
        have h := mem_Icc.1 hm
        have h' : (1:ℤ) ≤ m ∧ (m:ℤ) ≤ U := by exact_mod_cast h
        exact mem_erase.2 ⟨by omega,mem_Icc.2 ⟨by omega,by omega⟩⟩
      · obtain ⟨m,hm,he⟩ := mem_map.1 h
        rw [← he]
        change (m:ℤ) ∈ (Icc (-(U:ℤ)) (U:ℤ)).erase 0
        have h := mem_Icc.1 hm
        have h' : (1:ℤ) ≤ m ∧ (m:ℤ) ≤ U := by exact_mod_cast h
        exact mem_erase.2 ⟨by omega,mem_Icc.2 ⟨by omega,by omega⟩⟩
  have hDisj : Disjoint (S.map (bfiSignedFrequency false)) (S.map (bfiSignedFrequency true)) := by
    apply disjoint_left.2
    intro n hn hn'
    obtain ⟨a,ha,he⟩ := mem_map.1 hn
    obtain ⟨b,hb,hf⟩ := mem_map.1 hn'
    have h := he.trans hf.symm
    change -(a:ℤ) = (b:ℤ) at h
    have ha₀ := (mem_Icc.1 ha).1
    omega
  rw [hCoverage,sum_union hDisj,sum_map,sum_map,Fintype.sum_bool]
  rw [← sum_bfiNatDyad U (fun m => F (bfiSignedFrequency false m)),
    ← sum_bfiNatDyad U (fun m => F (bfiSignedFrequency true m))]
  ac_rfl
end
end H1.ShortC2
end
/- H1S1SignedDyadicCoordinates -/
section
open Finset
namespace H1.ShortC2
noncomputable section
def bfiDyadLength (U k : ℕ) : ℕ := min (2^k) (U+1-2^k)
def bfiSignedDyadBase (U k : ℕ) (positive : Bool) : ℤ :=
  if positive then ((2^k:ℕ):ℤ) else -((2^k:ℕ):ℤ) - (bfiDyadLength U k:ℤ) + 1
theorem bfiDyadLength_le (U k : ℕ) : bfiDyadLength U k ≤ 2^k := min_le_left _ _
theorem bfiNatDyad_eq_Ico (U k : ℕ) : bfiNatDyad U k = Ico (2^k) (2^k+bfiDyadLength U k) := by
  ext n
  rw [mem_bfiNatDyad,mem_Ico,pow_succ,mul_two,bfiDyadLength]
  omega
def bfiIntTranslation (B : ℤ) : ℕ ↪ ℤ :=
  ⟨fun j => B+(j:ℤ),fun _ _ h => Int.ofNat.inj (add_left_cancel h)⟩
theorem bfiSignedDyad_eq_translated_range (U k : ℕ) (positive : Bool) :
    (bfiNatDyad U k).map (bfiSignedFrequency positive) =
      (range (bfiDyadLength U k)).map (bfiIntTranslation (bfiSignedDyadBase U k positive)) := by
  have h (P J : ℕ) : (Ico P (P+J)).map (bfiSignedFrequency positive) =
      (range J).map (bfiIntTranslation (if positive then (P:ℤ) else -(P:ℤ)-(J:ℤ)+1)) := by
    ext z
    simp only [mem_map,mem_Ico,mem_range]
    cases positive
    · change (∃ n : ℕ, (P ≤ n ∧ n < P+J) ∧ -(n:ℤ) = z) ↔
        ∃ j : ℕ, j < J ∧ -(P:ℤ)-(J:ℤ)+1+(j:ℤ) = z
      constructor
      · rintro ⟨n,hn,rfl⟩
        exact ⟨P+J-1-n,by omega,by omega⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨P+J-1-j,⟨by omega,by omega⟩,by omega⟩
    · change (∃ n : ℕ, (P ≤ n ∧ n < P+J) ∧ (n:ℤ) = z) ↔
        ∃ j : ℕ, j < J ∧ (P:ℤ)+(j:ℤ) = z
      constructor
      · rintro ⟨n,hn,rfl⟩
        exact ⟨n-P,by omega,by omega⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨P+j,⟨by omega,by omega⟩,by omega⟩
  rw [bfiNatDyad_eq_Ico]
  exact h _ _
theorem sum_bfiSignedDyad {A : Type*} [AddCommMonoid A] (U k : ℕ) (positive : Bool) (F : ℤ → A) :
    (∑ n ∈ bfiNatDyad U k,F (bfiSignedFrequency positive n)) =
      ∑ j ∈ range (bfiDyadLength U k),F (bfiSignedDyadBase U k positive+(j:ℤ)) := by
  rw [← sum_map _ _ F,bfiSignedDyad_eq_translated_range,sum_map]
  rfl
theorem bfiSignedDyad_coordinate_spec {U k j : ℕ} (positive : Bool) (hj : j ∈ range (bfiDyadLength U k)) :
    ∃ n ∈ bfiNatDyad U k, bfiSignedFrequency positive n = bfiSignedDyadBase U k positive+(j:ℤ) := by
  apply mem_map.1
  rw [bfiSignedDyad_eq_translated_range]
  exact mem_map.2 ⟨j,hj,rfl⟩
theorem bfiSignedFrequency_not (positive : Bool) (m : ℕ) :
    bfiSignedFrequency (!positive) m = -(bfiSignedFrequency positive m) := by
  cases positive <;> simp [bfiSignedFrequency]
end
end H1.ShortC2
end
/- H1S1CompletedPoissonSigns -/
section
open Finset MeasureTheory
open H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ComplexConjugate FourierTransform
namespace H1.ShortC2
noncomputable section
theorem bfiPoissonWeight_neg (D c : ℝ) (j : ℤ) :
    bfiPoissonWeight D c (-j) = conj (bfiPoissonWeight D c j) := by
  have hFourier (x : ℝ) : (𝓕 dyadicCutoffSchwartz) (-x) = conj ((𝓕 dyadicCutoffSchwartz) x) := by
    simp only [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
    change _ = Complex.conjLIE.toLinearIsometry (∫ u : ℝ,
      Complex.exp (↑(-2*Real.pi*u*x)*Complex.I) • dyadicCutoffSchwartz u)
    rw [← Complex.conjLIE.toLinearIsometry.integral_comp_comm]
    apply integral_congr_ae
    filter_upwards with u
    change _ = conj (Complex.exp (↑(-2*Real.pi*u*x)*Complex.I) • dyadicCutoffSchwartz u)
    have hu : conj (dyadicCutoffSchwartz u) = dyadicCutoffSchwartz u :=
      Complex.conj_ofReal (dyadicCutoff u)
    simp only [smul_eq_mul,map_mul,hu,
      Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul,map_neg,neg_neg]
  simp only [bfiPoissonWeight,Int.cast_neg,mul_neg,hFourier,Complex.real_smul,map_mul,Complex.conj_ofReal]
private theorem stdAddChar_conj {c : ℕ} [NeZero c] (x : ZMod c) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply,← Circle.coe_inv_eq_conj,← AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply]
theorem completeKloosterman_conj {c : ℕ} [NeZero c] (m : ZMod c) (n : ℤ) :
    conj (completeKloosterman c m n) = completeKloosterman c m n := by
  simp only [completeKloosterman_eq_sum_units,map_sum,stdAddChar_conj,neg_add_rev]
  simpa only [H1AWu.completionKloosterman,neg_mul,add_comm,Int.cast_neg] using
    H1AWu.completionKloosterman_neg_neg c m (n:ZMod c)
end
end H1.ShortC2
end
/- H1BTypeIIFullLevelWuLiSmallFactorSquare -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical ComplexConjugate FourierTransform
namespace H1LowTail
def fouvrySmallFactorProductPhase (b r : ℕ) (key : (ℕ × ℕ) × ℤ) : ℂ :=
  if (b*key.1.1).Coprime (r*key.1.2) then
    fourier 1 (((key.2 : ℝ)*(wPhaseInverse (b*key.1.1) (r*key.1.2) : ℝ)/
      ((r : ℝ)*key.1.2) : ℝ) : UnitAddCircle)
  else 0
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
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorWeightedBox -/
section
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
/- H1BTypeIIFullLevelWuLiSmallFactorSignedReturn -/
section
section
noncomputable section
open Finset Real H1.ShortC2 H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate FourierTransform
namespace H1LowTail
theorem fouvrySmallFactorCompletedFrequency_neg (u q : ℕ) (D : ℝ) (j ℓ : ℤ) :
    fouvrySmallFactorCompletedFrequency u q D (-j) ℓ =
      conj (fouvrySmallFactorCompletedFrequency u q D j (-ℓ)) := by
  by_cases hq : 0 < q
  · haveI : NeZero q := ⟨hq.ne'⟩
    let k := ℓ*wPhaseInverse u q
    have hk : -ℓ*wPhaseInverse u q = -k := neg_mul _ _
    have hNeg : completeKloosterman q ((-j:ℤ):ZMod q) k =
        completeKloosterman q (j:ZMod q) (-k) := by
      simpa only [H1AWu.completionKloosterman,completeKloosterman_eq_sum_units,Int.cast_neg,
        neg_neg] using H1AWu.completionKloosterman_neg_neg q (j:ZMod q) (-(k:ZMod q))
    simp only [fouvrySmallFactorCompletedFrequency,dif_pos hq,hk]
    change bfiPoissonWeight D q (-j) * completeKloosterman q ((-j:ℤ):ZMod q) k =
      conj (bfiPoissonWeight D q j * completeKloosterman q (j:ZMod q) (-k))
    rw [map_mul,bfiPoissonWeight_neg,completeKloosterman_conj,hNeg]
  · simp only [fouvrySmallFactorCompletedFrequency,dif_neg hq,map_zero]
theorem fouvrySmallFactorPoissonRow_neg {u s : ℕ} (K : ℕ) (w : ℝ → ℝ)
    (C D : ℝ) (j ℓ : ℤ) :
    fouvrySmallFactorPoissonRow (u := u) (s := s) K (fun t => (w t:ℂ)) C D (-j) ℓ =
      conj (fouvrySmallFactorPoissonRow (u := u) (s := s) K (fun t => (w t:ℂ)) C D j (-ℓ)) := by
  simp only [fouvrySmallFactorPoissonRow,map_sum,map_mul,Complex.conj_ofReal,
    apply_ite (conj : ℂ → ℂ),map_zero,fouvrySmallFactorCompletedFrequency_neg]
end H1LowTail
end
end
section
noncomputable section
open Finset Real H1.ShortC2
open scoped ContDiff
namespace H1LowTail
def fouvrySmallFactorNonzero (M : ℕ) := (Icc (-(M:ℤ)) (M:ℤ)).erase 0
theorem fouvrySmallFactor_signedDyad_mass_le (T : Finset (ℕ × ℕ)) (M n : ℕ)
    (τ : Bool) (a : T → ℤ → ℂ) :
    (∑ q ∈ T.attach, ∑ m ∈ bfiNatDyad M n, ‖a q (bfiSignedFrequency τ m)‖^2) ≤
      ∑ q ∈ T.attach, ∑ ℓ ∈ fouvrySmallFactorNonzero M, ‖a q ℓ‖^2 := by
  have hs : (bfiNatDyad M n).map (bfiSignedFrequency τ) ⊆ fouvrySmallFactorNonzero M := by
    intro l hl
    obtain ⟨m,hm,rfl⟩ := mem_map.mp hl
    have hp := (pow_pos (show 0 < (2:ℕ) by decide) n).trans_le (mem_bfiNatDyad.mp hm).1
    have hM := (mem_bfiNatDyad.mp hm).2.2
    have he : (bfiSignedFrequency τ m).natAbs = m := bfiSignedFrequency_natAbs τ m
    exact mem_erase.mpr ⟨Int.natAbs_pos.mp (he.symm ▸ hp),mem_Icc.mpr (abs_le.mp (by
      rw [← Int.natCast_natAbs,he]; exact_mod_cast hM))⟩
  refine sum_le_sum (fun q _ => ?_)
  rw [← sum_map _ _ (fun l => ‖a q l‖^2)]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
end H1LowTail
end
end
section
noncomputable section
open Finset Real H1.ShortC2
namespace H1LowTail
theorem fouvrySmallFactor_height_log_le {P F C S L : ℝ}
    (hP : 1 ≤ P) (hF : 1 ≤ F) (hC : 0 < C) (hS : 0 < S) (hL : 0 < L)
    (hX : completedPoissonScale (C*sqrt S) P F L ≤ 1/16) :
    (1+log (completedPoissonScale (C*sqrt S) P F L)⁻¹)^2 ≤ (1+log (C^2*S*L))^2 := by
  let X := completedPoissonScale (C*sqrt S) P F L
  have hP₀ := zero_lt_one.trans_le hP
  have hF₀ := zero_lt_one.trans_le hF
  have hC' := mul_pos hC (sqrt_pos.mpr hS)
  have hx : 0 < X := completedPoissonScale_pos hC' hP₀ hF₀ hL
  have hY : 1 ≤ X⁻¹ := (one_le_inv₀ hx).mpr (hX.trans (by norm_num))
  have hY' : X⁻¹ ≤ C^2*S*L := calc
    _ ≤ (X⁻¹)^2 := by rw [pow_two]; exact le_mul_of_one_le_right (inv_pos.mpr hx).le hY
    _ = C^2*S*L/(P*F) := by
      rw [inv_pow,show X^2 = _ from completedPoissonScale_sq hC' hP₀ hF₀ hL,
        mul_pow,sq_sqrt hS.le,inv_div]
    _ ≤ _ := div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hP hF)
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hY))
    (add_le_add le_rfl (log_le_log (inv_pos.mpr hx) hY')) 2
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
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchTranslate -/
section
noncomputable section
open Finset Real H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1Tail
def chenTranslateSupport (M W : ℝ) := Finset.Icc 0 ⌈W+3*M⌉₊
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchTranslatedReturn -/
section
noncomputable section
open Finset H1Spectrum H1Head.Pascadi H1Head.BFI H1.ShortC2 H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1LowTail
def chenTranslatedInverseRow (u s a b : ℕ) (w : ℝ → ℂ) (C D α : ℝ) (ℓ : ℤ) : ℂ :=
  ∑ r ∈ Icc a b, w ((r:ℝ)/C) * ∑ k ∈ H1Tail.chenTranslateSupport D (α*r),
    (scaledDyadicCutoff D ((k:ℝ)-α*r):ℂ) * fouvrySmallFactorProductPhase (u*k) r ((1,s),ℓ)
end H1LowTail
end
end
/- H1DoubleLibrary -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open scoped FourierTransform ComplexConjugate
namespace Double
abbrev Pair := ℕ × ℕ
abbrev Wave := Pair × ℤ
end Double
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1DoubleTranslated -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Strip
variable {N D α W T : ℝ} {A : Finset Pair} {F : Finset ℤ} {c : ℤ}
  {w : Pair → ℤ → ℂ}
def outer (N D α : ℝ) (y : Pair × ℤ) :=
  chenTranslatedInverseRow y.1.1 y.1.2 (fouvrySmallFactorLeft N) (fouvrySmallFactorRight N)
    (fun v => (dyadicCutoff v:ℂ)) N D α y.2
end Strip
end H1Tail.Flow.PrimeBox.Two.Double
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
variable {ι : Type*} {T : Finset ι} {I : ℕ} {V K S α : ℝ}
theorem scaled {F : ι → ℂ} (h : ∀ b : ι → ℂ, (∀ q ∈ T, ‖b q‖ ≤ 1) →
    ‖∑ q ∈ T, b q * F q‖ ≤ K) (hV : 0 < V) (b : ι → ℂ) (hb : ∀ q ∈ T, ‖b q‖ ≤ V) :
    ‖∑ q ∈ T, b q * F q‖ ≤ V*K := by
  have h' := h (fun q => b q/(V:ℂ)) (fun q hq => by
    rw [norm_div,Complex.norm_of_nonneg hV.le]
    exact (div_le_one hV).mpr (hb q hq))
  have he : (∑ q ∈ T, b q/(V:ℂ)*F q) = (∑ q ∈ T, b q*F q)/(V:ℂ) := by
    rw [sum_div]
    exact sum_congr rfl fun q _ => by ring
  rw [he,norm_div,Complex.norm_of_nonneg hV.le,div_le_iff₀ hV,mul_comm] at h'
  exact h'
theorem abel (hK : 0 ≤ K) (hV : 0 < V) (w F : ι → ℕ → ℂ)
    (hw : ∀ q ∈ T, ∀ i : ℕ, ‖w q i‖ ≤ 1)
    (hv : ∀ q ∈ T, ∀ i : ℕ, ‖w q (i+1)-w q i‖ ≤ V)
    (h : ∀ m ≤ I, ∀ b : ι → ℂ, (∀ q ∈ T, ‖b q‖ ≤ 1) →
      ‖∑ q ∈ T, b q*(∑ i ∈ range m, F q i)‖ ≤ K) :
    ‖∑ q ∈ T, ∑ i ∈ range I, w q i * F q i‖ ≤ (1+(I:ℝ)*V)*K := by
  have he (q : ι) : (∑ i ∈ range I, w q i*F q i) =
      w q (I-1)*(∑ i ∈ range I, F q i) -
        ∑ j ∈ range (I-1), (w q (j+1)-w q j)*(∑ i ∈ range (j+1), F q i) := by
    simpa only [smul_eq_mul] using sum_range_by_parts (w q) (F q) I
  simp_rw [he]
  rw [sum_sub_distrib,sum_comm (s := T) (t := range (I-1))]
  refine (norm_sub_le _ _).trans (le_trans (b := K+∑ _j ∈ range (I-1), V*K) ?_ ?_)
  · refine add_le_add (h I le_rfl _ (fun q hq => hw q hq _)) ((norm_sum_le _ _).trans ?_)
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    exact scaled (h (j+1) (by omega)) hV _ (fun q hq => hv q hq _)
  rw [sum_const,nsmul_eq_mul,card_range,add_mul,one_mul,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
    (by positivity))
theorem small_exp (x : ℂ) (hx : ‖Complex.exp x‖ = 1) :
    ‖Complex.exp x-1‖ ≤ 2*‖x‖ := by
  rcases le_total ‖x‖ 1 with h|h
  · exact Complex.norm_exp_sub_one_le h
  refine (norm_sub_le _ _).trans ?_
  rw [hx,norm_one]
  linarith only [h]
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {S α C D B : ℝ} {Q : Finset Pair} {I J K : ℕ} {a b : ℤ} {w : ℝ → ℂ}
def phase (α : ℝ) (s : ℕ) (m : ℤ) := fourier m (((-α/(s:ℝ)):ℝ):UnitAddCircle)
theorem phase_norm (α : ℝ) (s : ℕ) (m : ℤ) : ‖phase α s m‖ = 1 := by
  simp only [phase,fourier_apply,Circle.norm_coe]
theorem difference (hS : 0 < S) (hα : |α| ≤ 1) {s : ℕ} (hs : S ≤ s) (m : ℤ) :
    ‖phase α s (m+1)-phase α s m‖ ≤ 16/S := by
  have hs' := hS.trans_le hs
  have he : phase α s (m+1)-phase α s m = phase α s m * (phase α s 1-1) := by
    rw [phase,fourier_add,mul_sub,mul_one]
    rfl
  rw [he,norm_mul,phase_norm,one_mul]
  have hh := phase_norm α s 1
  rw [phase,fourier_coe_apply] at hh ⊢
  refine (small_exp _ hh).trans ?_
  simp only [Complex.ofReal_one,Int.cast_one,mul_one,div_one,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,abs_div,abs_neg,abs_of_pos hs']
  calc
    _ ≤ 2*(2*4*(1/S)) := by
      have hh2 : ‖(2:ℂ)‖ ≤ (2:ℝ) := by norm_num
      have hp := pi_lt_four.le
      gcongr
    _ = _ := by ring
def twisted (Q : Finset Pair) (K : ℕ) (w : ℝ → ℂ) (C D α : ℝ) (a b : ℤ)
    (I J : ℕ) (d : Q → ℕ → ℂ) :=
  ∑ q ∈ Q.attach, ∑ i ∈ range I, phase α q.val.2 (a+i) *
    ∑ j ∈ range J, d q j * fouvrySmallFactorPoissonRow (u := q.val.1) (s := q.val.2)
      K w C D (a+i) (b+j)
def energy (Q : Finset Pair) (J : ℕ) (d : Q → ℕ → ℂ) :=
  ∑ q ∈ Q.attach, ∑ j ∈ range J, ‖d q j‖^2
theorem energy_mono (Q : Finset Pair) (J : ℕ) (d : Q → ℕ → ℂ)
    {v : Q → ℂ} (hv : ∀ q ∈ Q.attach, ‖v q‖ ≤ 1) :
    energy Q J (fun q j => v q*d q j) ≤ energy Q J d := by
  refine sum_le_sum fun q hq => sum_le_sum fun j _ => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_mul _ _).trans_le
    (mul_le_of_le_one_left (norm_nonneg _) (hv q hq))) 2
theorem twisted_le (hS : 0 < S) (hα : |α| ≤ 1) (hB : 0 ≤ B)
    (hs : ∀ q : Q, S ≤ (q.val.2:ℝ))
    (h : ∀ i ≤ I, ∀ d : Q → ℕ → ℂ,
      ‖fouvrySmallFactorCompletedRect Q K w C D a b i J d‖ ≤ B*sqrt (energy Q J d))
    (d : Q → ℕ → ℂ) :
    ‖twisted Q K w C D α a b I J d‖ ≤
      (1+(I:ℝ)*(16/S))*(B*sqrt (energy Q J d)) := by
  let F (q : Q) (i : ℕ) := ∑ j ∈ range J, d q j * fouvrySmallFactorPoissonRow
    (u := q.val.1) (s := q.val.2) K w C D (a+i) (b+j)
  refine abel (by positivity) (by positivity)
    (fun q : Q => fun i => phase α q.val.2 (a+i)) F
    (fun q _ i => (phase_norm _ _ _).le) ?_ ?_
  · intro q _ i
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    exact difference hS hα (hs q) _
  intro i hi v hv
  refine le_trans (le_of_eq ?_) ((h i hi (fun q j => v q*d q j)).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (energy_mono Q J d hv)) hB))
  simp only [F,fouvrySmallFactorCompletedRect,mul_sum,mul_assoc]
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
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
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
def length (E R : ℝ) := ⌊E^9*R^2⌋₊
def heightCut (E R : ℝ) := ⌊16*R^4/E^10⌋₊
variable {x ν R E N J L S P F : ℝ} {u : ℕ} {f : ℤ}
theorem available (hE : 4096 ≤ E) (hmin : E^12 ≤ R^2)
    (hS : R^2 ≤ 4*S) (hL : R^4 ≤ 16*L) (hp : 0 < P) (hf : 0 < F)
    (hp' : P ≤ (length E R:ℝ)) (hf' : F ≤ (heightCut E R:ℝ)) :
    P ≤ L ∧ F ≤ L ∧ 4*P*F ≤ S*L := by
  have hE' : 1 ≤ E := by linarith only [hE]
  have he := zero_lt_one.trans_le hE'
  have hs := (sq_nonneg R).trans hS
  have hl := (show 0 ≤ R^4 by positivity).trans hL
  have hu : P ≤ E^9*R^2 := hp'.trans (Nat.floor_le (by positivity))
  have hv : F ≤ 16*R^4/E^10 := hf'.trans (Nat.floor_le (by positivity))
  have he3 : 16 ≤ E^3 := le_trans (by linarith only [hE] : 16 ≤ E) (le_self_pow₀ hE' (by decide))
  have he10 : 256 ≤ E^10 := le_trans (by linarith only [hE] : 256 ≤ E) (le_self_pow₀ hE' (by decide))
  have hl' : 0 ≤ L := by linarith only [hl]
  refine ⟨?_,?_,?_⟩
  · have hu' : 16*P ≤ 16*L := calc
      _ ≤ E^3*(E^9*R^2) := mul_le_mul he3 hu hp.le (by positivity)
      _ = E^12*R^2 := by ring
      _ ≤ R^2*R^2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg R)
      _ = R^4 := by ring
      _ ≤ _ := hL
    linarith only [hu']
  · refine hv.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    exact (show 16*R^4 ≤ L*256 by linarith only [hL]).trans
      (mul_le_mul_of_nonneg_left he10 hl')
  · calc
      _ ≤ 4*(E^9*R^2)*(16*R^4/E^10) := by gcongr
      _ = (64/E)*(R^2*R^4) := by field_simp; ring
      _ ≤ (1/64)*(4*S*(16*L)) := by
        have he' : 64/E ≤ 1/64 := (div_le_iff₀ he).mpr (by linarith only [hE])
        exact mul_le_mul he' (mul_le_mul hS hL (by positivity) hs) (by positivity) (by norm_num)
      _ = _ := by ring
theorem available_axes (hE : 4096 ≤ E) (hmin : E^12 ≤ R^2) :
    0 < length E R ∧ 0 < heightCut E R ∧
      E^9*R^2 ≤ 2*(length E R:ℝ) ∧ (heightCut E R:ℝ) ≤ 16*R^4/E^10 := by
  have ho : 1 ≤ E := by linarith only [hE]
  have hp := zero_lt_one.trans_le ho
  have hr := (one_le_pow₀ ho (n := 12)).trans hmin
  have ha := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ho (n := 9)) hr
  have hc : 1 ≤ length E R := Nat.le_floor (by simpa only [Nat.cast_one] using ha)
  have hb : 1 ≤ 16*R^4/E^10 := by
    rw [one_le_div (by positivity)]
    calc
      _ ≤ E^12 := pow_le_pow_right₀ ho (by decide)
      _ ≤ R^2 := hmin
      _ ≤ R^2*R^2 := le_mul_of_one_le_right (sq_nonneg R) hr
      _ ≤ _ := by nlinarith only [show 0 ≤ R^4 by positivity]
  have hc' : (1:ℝ) ≤ length E R := by exact_mod_cast hc
  have hfloor : E^9*R^2 < (length E R:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨hc,Nat.le_floor (by simpa only [Nat.cast_one] using hb),
    by linarith only [hc',hfloor],Nat.floor_le (by positivity)⟩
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
def term (q : Pair) (K : ℕ) (C D α : ℝ) (j l : ℤ) :=
  phase α q.2 j * fouvrySmallFactorPoissonRow (u := q.1) (s := q.2) K weight C D j l
def chunk (Q : Finset Pair) (M J n j K : ℕ) (C D α : ℝ) (σ τ : Bool) (a : Q → ℤ → ℂ) :=
  ∑ q ∈ Q.attach, ∑ l ∈ bfiNatDyad M n, a q (bfiSignedFrequency τ l) *
    ∑ m ∈ bfiNatDyad J j, term q.val K C D α (bfiSignedFrequency σ m) (bfiSignedFrequency τ l)
def packet (Q : Finset Pair) (M J K : ℕ) (C D α : ℝ) (a : Q → ℤ → ℂ) :=
  ∑ q ∈ Q.attach, ∑ l ∈ fouvrySmallFactorNonzero M, a q l *
    ∑ m ∈ fouvrySmallFactorNonzero J, term q.val K C D α m l
theorem partition (Q : Finset Pair) (M J K : ℕ) (C D α : ℝ) (a : Q → ℤ → ℂ) :
    packet Q M J K C D α a =
      ∑ τ : Bool, ∑ n ∈ range (Nat.log 2 M+1), ∑ σ : Bool, ∑ j ∈ range (Nat.log 2 J+1),
        chunk Q M J n j K C D α σ τ a := by
  let U := range (Nat.log 2 M+1)
  let V := range (Nat.log 2 J+1)
  let f (q : Q) (l m : ℤ) := a q l * term q.val K C D α m l
  simp only [packet,fouvrySmallFactorNonzero,mul_sum,sum_bfiSignedFrequencies M,
    sum_bfiSignedFrequencies J,chunk]
  change (∑ q ∈ Q.attach, ∑ τ : Bool, ∑ n ∈ U, ∑ l ∈ bfiNatDyad M n, ∑ σ : Bool, ∑ j ∈ V,
      ∑ m ∈ bfiNatDyad J j, f q (bfiSignedFrequency τ l) (bfiSignedFrequency σ m)) =
    ∑ τ : Bool, ∑ n ∈ U, ∑ σ : Bool, ∑ j ∈ V, ∑ q ∈ Q.attach, ∑ l ∈ bfiNatDyad M n,
      ∑ m ∈ bfiNatDyad J j, f q (bfiSignedFrequency τ l) (bfiSignedFrequency σ m)
  rw [sum_comm (s := Q.attach) (t := (univ : Finset Bool))]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_comm (s := Q.attach) (t := U)]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [sum_comm (s := bfiNatDyad M n) (t := (univ : Finset Bool))]
  rw [sum_comm (s := Q.attach) (t := (univ : Finset Bool))]
  refine sum_congr rfl fun σ _ => ?_
  simp_rw [sum_comm (s := bfiNatDyad M n) (t := V)]
  exact sum_comm
theorem negative (Q : Finset Pair) (M J n j K : ℕ) (C D α : ℝ) (τ : Bool) (a : Q → ℤ → ℂ) :
    chunk Q M J n j K C D α false τ a =
      conj (chunk Q M J n j K C D α true (!τ) (fun q l => conj (a q (-l)))) := by
  have h (q : Q) (i l : ℕ) :
      term q.val K C D α (bfiSignedFrequency false i) (bfiSignedFrequency τ l) =
      conj (term q.val K C D α (bfiSignedFrequency true i) (bfiSignedFrequency (!τ) l)) := by
    rw [bfiSignedFrequency_not]
    change term q.val K C D α (-(i:ℤ)) _ = conj (term q.val K C D α (i:ℤ) _)
    simp only [term,phase,fourier_neg,map_mul]
    rw [show weight = (fun t => (dyadicCutoff t:ℂ)) from rfl,fouvrySmallFactorPoissonRow_neg]
  have h' (q : Q) (l : ℕ) :
      conj (conj (a q (-(bfiSignedFrequency (!τ) l)))) = a q (bfiSignedFrequency τ l) := by
    rw [bfiSignedFrequency_not,neg_neg]
    exact star_star _
  simp only [chunk,map_sum,map_mul,h,h']
theorem positive (Q : Finset Pair) (M J n j K : ℕ) (C D α : ℝ) (τ : Bool) (a : Q → ℤ → ℂ) :
    chunk Q M J n j K C D α true τ a =
    twisted Q K weight C D α ((2^j:ℕ):ℤ) (bfiSignedDyadBase M n τ)
      (bfiDyadLength J j) (bfiDyadLength M n)
      (fun q i => a q (bfiSignedDyadBase M n τ+(i:ℤ))) := by
  unfold chunk twisted
  refine sum_congr rfl fun q _ => ?_
  rw [sum_bfiSignedDyad M n τ (fun l => a q l * ∑ m ∈ bfiNatDyad J j,
    term q.val K C D α (bfiSignedFrequency true m) l)]
  simp only [mul_sum]
  rw [sum_comm (s := range (bfiDyadLength J j))]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,sum_bfiSignedDyad J j true (fun m =>
    term q.val K C D α m (bfiSignedDyadBase M n τ+(i:ℤ))),mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold term
  rw [show bfiSignedDyadBase J j true = ((2^j:ℕ):ℤ) from rfl]
  ring
def mass (Q : Finset Pair) (M : ℕ) (a : Q → ℤ → ℂ) :=
  ∑ q ∈ Q.attach, ∑ l ∈ fouvrySmallFactorNonzero M, ‖a q l‖^2
theorem reflection (Q : Finset Pair) (M : ℕ) (a : Q → ℤ → ℂ) :
    mass Q M (fun q l => conj (a q (-l))) = mass Q M a := by
  refine sum_congr rfl fun q _ => ?_
  have h (l : ℤ) (hl : l ∈ fouvrySmallFactorNonzero M) : -l ∈ fouvrySmallFactorNonzero M := by
    obtain ⟨hne,hh⟩ := mem_erase.mp hl
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hh
    exact mem_erase.mpr ⟨neg_ne_zero.mpr hne,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  refine sum_bij (fun l _ => -l) h (fun _ _ _ _ he => neg_injective he)
    (fun l hl => ⟨-l,h _ hl,neg_neg l⟩) (fun l _ => ?_)
  rw [Complex.norm_conj]
theorem coordinate_mass (Q : Finset Pair) (M n : ℕ) (τ : Bool) (a : Q → ℤ → ℂ) :
    energy Q (bfiDyadLength M n) (fun q i => a q (bfiSignedDyadBase M n τ+(i:ℤ))) ≤
      mass Q M a := by
  refine le_trans (le_of_eq ?_) (fouvrySmallFactor_signedDyad_mass_le Q M n τ a)
  exact sum_congr rfl fun q _ => (sum_bfiSignedDyad M n τ (fun v => ‖a q v‖^2)).symm
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
open scoped ContDiff
structure Tile (Q : Finset Pair) (E R L S : ℝ) : Prop where
  low : R^4 ≤ 16*L
  high : L ≤ R^4
  bottom : R^2 ≤ 4*S
  top : S ≤ R^2
  data : ∀ q : Q, 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
    ((q.val.1*q.val.2:ℕ):ℝ) ∈ Set.Icc L (2*L)
  first : ∀ q : Q, (q.val.1:ℝ) ≤ R^2
  second : ∀ q : Q, (q.val.2:ℝ) ∈ Set.Icc S (2*S)
  divisors : ∀ q : Q, ((q.val.1*q.val.2).divisors.card:ℝ) ≤ E
  count : (Q.card:ℝ) ≤ R^4
variable {Q : Finset Pair} {E R C D M ε L S P F α : ℝ} {n j K : ℕ}
theorem Tile.lower (b : Tile Q E R L S) (hr : 1 ≤ R) (he : 4096 ≤ E) :
    0 < S ∧ 0 < L ∧ (Q.card:ℝ) ≤ 2*E*L := by
  have hl : 0 < L := by linarith only [b.low,one_le_pow₀ hr (n := 4)]
  exact ⟨by linarith only [b.bottom,one_le_pow₀ hr (n := 2)],hl,
    b.count.trans (b.low.trans (mul_le_mul_of_nonneg_right (by linarith only [he]) hl.le))⟩
def dy (j : ℕ) : ℝ := ((2^j:ℕ):ℝ)
theorem coord (J j : ℕ) (τ : Bool) :
    1 ≤ dy j ∧ (bfiDyadLength J j:ℝ) ≤ 2*dy j ∧
    (∀ i ∈ range (bfiDyadLength J j), ((((2^j:ℕ):ℤ)+(i:ℤ)):ℝ) ≤ 2*dy j) ∧
    (∀ i ∈ range (bfiDyadLength J j), ((bfiSignedDyadBase J j τ+(i:ℤ)).natAbs:ℝ) ∈
       Set.Icc (dy j) (2*dy j)) ∧
    (∀ i ∈ range (bfiDyadLength J j), if τ then 0 < bfiSignedDyadBase J j τ+(i:ℤ)
       else bfiSignedDyadBase J j τ+(i:ℤ) < 0) := by
  have h : 1 ≤ dy j := by unfold dy; exact_mod_cast (show 1 ≤ (2:ℕ)^j from one_le_pow₀ (by decide))
  have hl : (bfiDyadLength J j:ℝ) ≤ dy j := Nat.cast_le.mpr (bfiDyadLength_le J j)
  refine ⟨h,by linarith only [hl,h],?_,?_,?_⟩
  · intro i hi
    have hi' := (Nat.cast_le (α := ℝ) |>.mpr (mem_range.mp hi).le).trans hl
    simp only [Int.cast_natCast]
    change dy j + (i:ℝ) ≤ 2*dy j
    linarith only [hi']
  · intro i hi
    obtain ⟨l,hl',he⟩ := bfiSignedDyad_coordinate_spec τ hi
    rw [← he,bfiSignedFrequency_natAbs]
    obtain ⟨hl₁,hl₂,_⟩ := mem_bfiNatDyad.mp hl'
    rw [pow_succ,mul_comm] at hl₂
    unfold dy
    exact ⟨Nat.cast_le.mpr hl₁,by exact_mod_cast hl₂.le⟩
  · intro i hi
    obtain ⟨l,hl',he⟩ := bfiSignedDyad_coordinate_spec τ hi
    rw [← he]
    have hpos := (pow_pos (show 0 < (2:ℕ) by decide) j).trans_le (mem_bfiNatDyad.mp hl').1
    cases τ
    · change -(l:ℤ) < 0
      omega
    · change 0 < (l:ℤ)
      omega
def cap (C S L : ℝ) (n j : ℕ) :=
  completedGramModulusLimit (dy j) (dy n) (completedPoissonScale (C*sqrt S) (dy j) (dy n) L)⁻¹
theorem dy_le {J : ℕ} (hJ : 0 < J) (hj : j ∈ range (Nat.log 2 J+1)) : dy j ≤ J :=
  Nat.cast_le.mpr ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (Nat.lt_succ_iff.mp (mem_range.mp hj))).trans (Nat.pow_log_le_self 2 hJ.ne'))
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {Q : Finset Pair} {E R C D M ε L S α : ℝ}
def bands (I : ℕ) := range (Nat.log 2 I+1)
theorem packet_charge {H J K : ℕ} {V g : ℝ} (hV : 0 ≤ V) (hg : 0 < g) (hd : 0 < D)
    (hm : 0 < M) (he : 0 < E) (ha : ((bands H).card:ℝ) ≤ g*E) (hb : ((bands J).card:ℝ) ≤ g*E)
    (hpos : ∀ τ : Bool, ∀ n ∈ bands H, ∀ j ∈ bands J, ∀ z : Q → ℤ → ℂ,
      ‖chunk Q H J n j K C D α true τ z‖ ≤ V*(D*M/E^88)*sqrt (mass Q H z))
    (a : Q → ℤ → ℂ) :
    ‖packet Q H J K C D α a‖ ≤ 4*g^2*V*(D*M/E^86)*sqrt (mass Q H a) := by
  let B := V*(D*M/E^88)*sqrt (mass Q H a)
  have hB : 0 ≤ B := by unfold B; positivity
  have hh (τ : Bool) (n : ℕ) (hn : n ∈ bands H) (σ : Bool) (j : ℕ) (hj : j ∈ bands J) :
      ‖chunk Q H J n j K C D α σ τ a‖ ≤ B := by
    cases σ
    · rw [negative,Complex.norm_conj]
      exact (hpos (!τ) n hn j hj (fun q l => conj (a q (-l)))).trans_eq
        (by rw [reflection])
    · exact hpos τ n hn j hj a
  rw [partition]
  refine le_trans (b := ∑ _τ : Bool, ∑ _n ∈ bands H, ∑ _σ : Bool, ∑ _j ∈ bands J, B) ?_ ?_
  · refine (norm_sum_le _ _).trans (sum_le_sum fun τ _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum (hh τ n hn σ))
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_bool,Nat.cast_ofNat]
  calc
    _ ≤ 2*(g*E*(2*(g*E*B))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ha (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hb hB) (by norm_num)) (by positivity) (by positivity))
          (by norm_num)
    _ = _ := by unfold B; field_simp; ring
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {Q : Finset Pair} {E R C D M ε L S α V : ℝ} {A K r s b : ℕ}
def firstMoment (Q : Finset Pair) (I : ℕ) (a : Q → ℤ → ℂ) :=
  ∑ q ∈ Q.attach, ∑ l ∈ fouvrySmallFactorNonzero I, ‖a q l‖
def original (Q : Finset Pair) (I : ℕ) (C D α : ℝ) (a : Q → ℤ → ℂ) :=
  ∑ q ∈ Q.attach, ∑ l ∈ fouvrySmallFactorNonzero I, a q l * Strip.outer C D α (q.val,l)
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate
open H1.ShortC2 H1Head.BFI H1Spectrum
variable {T : Finset Wave} {I : ℕ} {C D α : ℝ}
def projection (T : Finset Wave) := T.image Prod.fst
def extend (T : Finset Wave) (g : Wave → ℂ) (q : projection T) (l : ℤ) :=
  if (q.val,l) ∈ T then g (q.val,l) else 0
theorem project_sum {G : Type} [AddCommMonoid G] (g : Wave → G)
    (h : ∀ y ∈ T, y.2 ∈ fouvrySmallFactorNonzero I) :
    (∑ q ∈ (projection T).attach, ∑ l ∈ fouvrySmallFactorNonzero I,
      if (q.val,l) ∈ T then g (q.val,l) else 0) = ∑ y ∈ T, g y := by
  let Q := projection T
  let L := fouvrySmallFactorNonzero I
  let f (q : Pair) := ∑ l ∈ L, if (q,l) ∈ T then g (q,l) else 0
  let z (y : Wave) := if y ∈ T then g y else 0
  have hs : T ⊆ Q ×ˢ L := fun y hy => mem_product.mpr ⟨mem_image_of_mem Prod.fst hy,h y hy⟩
  calc
    _ = ∑ q ∈ Q, f q := sum_attach Q f
    _ = ∑ y ∈ Q ×ˢ L, z y := (sum_product _ _ z).symm
    _ = ∑ y ∈ T, z y := (sum_subset hs (fun y _ hy => if_neg hy)).symm
    _ = _ := sum_congr rfl fun y hy => if_pos hy
theorem project_three (g : Wave → ℂ) (h : ∀ y ∈ T, y.2 ∈ fouvrySmallFactorNonzero I) :
    original (projection T) I C D α (extend T g) = ∑ y ∈ T, g y*Strip.outer C D α y ∧
    firstMoment (projection T) I (extend T g) = ∑ y ∈ T, ‖g y‖ ∧
    mass (projection T) I (extend T g) = ∑ y ∈ T, ‖g y‖^2 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [original,extend,ite_mul,zero_mul] using
      project_sum (fun y => g y*Strip.outer C D α y) h
  · simpa only [firstMoment,extend,apply_ite norm,norm_zero] using project_sum (fun y => ‖g y‖) h
  · simp only [mass,extend,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0)]
    exact project_sum (fun y => ‖g y‖^2) h
end Translate
end H1Tail.Flow.PrimeBox.Two.Double
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchBudget -/
section
noncomputable section
open Real
namespace H1Tail
theorem chen_completed_exceptional_budget {C S P L F : ℝ} (hC : 0 < C) (hS : 0 < S)
    (hP : 0 < P) (hF : 0 < F) (hFL : F ≤ L) :
    let A := P*(L/P)^(2:ℝ)
    let Z := max 1 (C^2*S*L/(P*F*A))
    P*L*(1+sqrt (F*Z/L))*(1+sqrt (F/L)) ≤ 4*P*L+2*C*sqrt S*P := by
  intro A Z
  have hL := hF.trans_le hFL
  have hA : 0 < A := by unfold A; positivity
  have hZS : F*Z/L = max (F/L) (C^2*S/(P*A)) := by
    unfold Z
    rw [mul_max_of_nonneg _ _ hF.le,← max_div_div_right hL.le,mul_one]
    congr 1
    field_simp
  have hPA : P*A = L^2 := by unfold A; rw [rpow_two]; field_simp
  have hSQ : sqrt (C^2*S/(P*A)) = C*sqrt S/L := by
    rw [hPA,sqrt_div (by positivity),sqrt_mul (sq_nonneg C),sqrt_sq hC.le,sqrt_sq hL.le]
  have hF₁ : sqrt (F/L) ≤ 1 := by rw [← sqrt_one]; exact sqrt_le_sqrt ((div_le_one hL).2 hFL)
  have hB : 1+sqrt (F*Z/L) ≤ 2+C*sqrt S/L := by
    have hMono : Monotone sqrt := fun _ _ h => sqrt_le_sqrt h
    rw [hZS,hMono.map_max,hSQ]
    have h := max_le (hF₁.trans (le_add_of_nonneg_right (by positivity : 0 ≤ C*sqrt S/L)))
      (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num))
    linarith only [h]
  have hZ : 0 ≤ Z := zero_le_one.trans (le_max_left ..)
  calc
    _ ≤ P*L*(2+C*sqrt S/L)*2 := by gcongr; linarith only [hF₁]
    _ = _ := by field_simp <;> ring
end H1Tail
end
end
section

open Filter Finset Real H1LowTail
open H1Tail.Flow.PrimeBox.Two.Double H1Tail.Flow.PrimeBox.Two.Double.Translate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators FourierTransform ContDiff SchwartzMap
open H1.ShortC2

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

private theorem scale_weight {P L Y : ℝ} (hP : 0 < P) (hL : 0 < L) :
    Y*Y/(P*(L/P)^(2:ℝ)) = Y^2*P/L^2 := by
  rw [rpow_two]
  field_simp <;> ring


end
/- H1ChenRect -/
section
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate.EndPoint
open H1.ShortC2 H1Head.BFI H1Spectrum
open scoped ContDiff
variable {C D P L S F U : ℝ}
def budget (P F L S U C D μ ε : ℝ) (r : ℕ) :=
  let X := completedPoissonScale (C*sqrt S) P F L
  let Z := max 1 ((X⁻¹*X⁻¹)/(P*(L/P)^(2:ℝ)))
  (1+log X⁻¹)^2*(sqrt ((r:ℝ)*P)+
    sqrt (μ*(L*P)*(L*P)^ε*(1+sqrt (F*Z/L))*(1+sqrt (F/L))))*(D*sqrt U)
section
theorem rect (hFact : TranslatedRectangle) (positive : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ≥ 0, ∀ {P F L S U C D μ α : ℝ}, 1 ≤ P → P ≤ L → 1 ≤ F → F ≤ L →
      0 < S → 0 ≤ U → 16 ≤ C → 0 ≤ D → 0 ≤ μ → |α| ≤ 1 → 4*P*F ≤ S*L →
      ∀ Q : Finset Pair, (∀ q : Q, 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
        ((q.val.1*q.val.2:ℕ):ℝ) ∈ Set.Icc L (2*L)) →
      (∀ q : Q, (q.val.1:ℝ) ≤ U) → (∀ q : Q, (q.val.2:ℝ) ∈ Set.Icc S (2*S)) →
      (∀ q : Q, ((q.val.1*q.val.2).divisors.card:ℝ) ≤ μ) →
      ∀ (a b : ℤ) (I J : ℕ), P ≤ (a:ℝ) → (I:ℝ) ≤ 2*P → (J:ℝ) ≤ 2*F →
      (∀ i ∈ range I, ((a+(i:ℤ)):ℝ) ≤ 2*P) →
      (∀ j ∈ range J, ((b+(j:ℤ)).natAbs:ℝ) ∈ Set.Icc F (2*F)) →
      (∀ j ∈ range J, if positive then 0 < b+(j:ℤ) else b+(j:ℤ) < 0) →
      ∀ (d : Q → ℕ → ℂ) (K : ℕ),
      (∀ q : Q, fouvrySmallFactorRight C*q.val.2 ≤ K) →
      ‖twisted Q K weight C D α a b I J d‖ ≤
        (1+(I:ℝ)*(16/S))*(V*budget P F L S U C D μ ε Q.card*sqrt (energy Q J d)) :=
  by
    obtain ⟨V,hV,h⟩ := hFact.bound ε hε
    refine ⟨V,hV,?_⟩
    intro P F L S U C D μ t hP hPL hF hFL hS hU hC hD hμ ht hprod Q hQ hu hs hd
      A B I J hA hI hJ hAu hB hsgn d K hK
    have hC₁ : 1 ≤ C := by linarith only [hC]
    have hP₀ : 0 < P := zero_lt_one.trans_le hP
    have hL₀ : 0 < L := hP₀.trans_le hPL
    have hb : 0 ≤ budget P F L S U C D μ ε Q.card := by unfold budget; dsimp; positivity
    refine twisted_le hS ht (mul_nonneg hV hb) (fun q => (hs q).1) ?_ d
    intro m hm e
    have hsub := range_mono hm
    have h' := h P F L μ S U C D Q A B m J
      ⟨hP,hPL,hF,hFL,hA,(Nat.cast_le.mpr hm).trans hI,
        (fun i hi => by simpa only [Int.cast_add,Int.cast_natCast] using hAu i (hsub hi)),hB,
        (fun q => ⟨(hQ q).1,(hQ q).2.2.1,(hQ q).2.2.2,hd q⟩)⟩
      hC hD hprod (fun q => ⟨hu q,hs q⟩) e
    unfold fouvrySmallFactorCompletedRect
    have he (q : Q) (j l : ℤ) :=
      @poisson_one_explicit C D K q.val.1 q.val.2 j l hC₁ (hQ q).2.1 (hK q)
    simp_rw [he]
    unfold budget energy
    dsimp only [completedPoissonScale] at h' ⊢
    rw [inv_div,scale_weight hP₀ hL₀]
    convert h' using 1 <;> ring
end
end Translate.EndPoint
end H1Tail.Flow.PrimeBox.Two.Double
end
end
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate.EndPoint
open H1.ShortC2 H1Head.BFI H1Spectrum
open scoped ContDiff
variable {E R C M : ℝ}
theorem physical {P F Y S U : ℝ} (hE : 1 ≤ E) (hR : 1 ≤ R) (hC : 0 < C) (hM : 0 < M)
    (hP : 1 ≤ P) (hPY : P ≤ Y) (hF : 0 < F) (hFY : F ≤ Y) (hS : 0 < S)
    (hU : 0 ≤ U) (hU' : U ≤ R^2) (hS' : S ≤ R^2) (hY : Y ≤ R^4)
    (hP' : P ≤ E^9*R^2) (h₁ : R^4*E^256 ≤ M) (h₂ : R^5*C*E^256 ≤ M^2) :
    let A := P*(Y/P)^(2:ℝ)
    let Z := max 1 (C^2*S*Y/(P*F*A))
    U*(P*Y*(1+sqrt (F*Z/Y))*(1+sqrt (F/Y))) ≤ 6*M^2/E^200 := by
  intro A Z
  have hp := zero_lt_one.trans_le hP
  have hr := zero_lt_one.trans_le hR
  have he := zero_lt_one.trans_le hE
  have hy := hp.trans_le hPY
  have hb := H1Tail.chen_completed_exceptional_budget hC hS hp hF hFY
  have hsr := (sqrt_le_sqrt hS').trans_eq (sqrt_sq hr.le)
  have hd : R^8*E^209 ≤ M^2 := calc
    _ ≤ R^8*E^512 := by gcongr; norm_num
    _ = (R^4*E^256)^2 := by rw [mul_pow,← pow_mul,← pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h₁ _
  have hd' : R^5*C*E^209 ≤ M^2 := le_trans
    (show R^5*C*E^209 ≤ R^5*C*E^256 by gcongr; norm_num) h₂
  refine (mul_le_mul_of_nonneg_left hb hU).trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ R^2*(4*(E^9*R^2)*R^4+2*C*R*(E^9*R^2))*E^200 := by gcongr
    _ = 4*(R^8*E^209)+2*(R^5*C*E^209) := by ring
    _ ≤ _ := by linarith only [hd,hd']
end Translate.EndPoint
end H1Tail.Flow.PrimeBox.Two.Double
end
end
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate.EndPoint
open H1.ShortC2 H1Head.BFI H1Spectrum
open scoped ContDiff
variable {P F L S U C D μ ε E R M α : ℝ} {r I : ℕ}
def source (C S P L F : ℝ) :=
  let A := P*(L/P)^(2:ℝ)
  let Z := max 1 (C^2*S*L/(P*F*A))
  P*L*(1+sqrt (F*Z/L))*(1+sqrt (F/L))
theorem reduce (hP : 1 ≤ P) (hF : 1 ≤ F) (hL : 1 ≤ L) (hS : 0 < S) (hC : 0 < C)
    (hμ : 0 ≤ μ) (hU : 0 ≤ U) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hr : (r:ℝ) ≤ 2*μ*L) :
    budget P F L S U C D μ ε r ≤
    (1+log (completedPoissonScale (C*sqrt S) P F L)⁻¹)^2*
      (3*D*sqrt (μ*(L*P)^ε)*sqrt (U*source C S P L F)) := by
  have hp := zero_lt_one.trans_le hP
  have hf := zero_lt_one.trans_le hF
  have hl := zero_lt_one.trans_le hL
  let X := completedPoissonScale (C*sqrt S) P F L
  let W := μ*(L*P)^ε
  let B := source C S P L F
  have hW : 0 ≤ W := by unfold W; positivity
  have hB : P*L ≤ B := by
    unfold B source
    dsimp only
    exact (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sqrt_nonneg _))).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sqrt_nonneg _)))
  have hB₀ := (mul_pos hp hl).le.trans hB
  have hμW : μ ≤ W := le_mul_of_one_le_right hμ
    (one_le_rpow (one_le_mul_of_one_le_of_one_le hL hP) hε)
  have hr' : (r:ℝ)*P ≤ 4*(W*B) := by
    calc
      _ ≤ 2*μ*L*P := by gcongr
      _ = 2*(μ*(P*L)) := by ring
      _ ≤ _ := by gcongr; norm_num
  have hX : X^2 = P*F/(C^2*S*L) := by
    rw [show X^2 = _ from completedPoissonScale_sq (mul_pos hC (sqrt_pos.2 hS)) hp hf hl,
      mul_pow,sq_sqrt hS.le]
  let A := P*(L/P)^(2:ℝ)
  have hz : X⁻¹*X⁻¹/A = C^2*S*L/(P*F*A) := by
    rw [← mul_inv,← pow_two,hX,inv_div]
    ring
  let Z := max 1 (C^2*S*L/(P*F*A))
  have he : μ*(L*P)*(L*P)^ε*(1+sqrt (F*Z/L))*(1+sqrt (F/L)) = W*B := by
    unfold W B source
    dsimp only [Z,A]
    ring
  have ht : sqrt ((r:ℝ)*P)+sqrt (W*B) ≤ 3*sqrt (W*B) := by
    have hs := sqrt_le_sqrt hr'
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show sqrt 4 = 2 by norm_num] at hs
    linarith only [hs]
  unfold budget
  dsimp only
  rw [hz,he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ D*sqrt U)).trans_eq ?_
  rw [sqrt_mul hW,sqrt_mul hU]
  unfold W B
  ring
theorem cost (hE : 1 ≤ E) (hR : 1 ≤ R) (hC : 16 ≤ C) (hM : 0 < M)
    (hP : 1 ≤ P) (hPL : P ≤ L) (hF : 1 ≤ F) (hFL : F ≤ L) (hS : 0 < S)
    (hU : 0 ≤ U) (hU' : U ≤ R^2) (hS' : S ≤ R^2) (hL : L ≤ R^4)
    (hP' : P ≤ E^9*R^2) (h₁ : R^4*E^256 ≤ M) (h₂ : R^5*C*E^256 ≤ M^2)
    (hp : 4*P*F ≤ S*L) (hS₀ : R^2 ≤ 4*S)
    (hμ : 0 ≤ μ) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hr : (r:ℝ) ≤ 2*μ*L) (hi : (I:ℝ) ≤ 2*P)
    (hw : μ*(L*P)^ε ≤ E^2) (hlog : (1+log (C^2*S*L))^2 ≤ E^2) :
    (1+(I:ℝ)*(16/S))*budget P F L S U C D μ ε r ≤ 1161*D*M/E^88 := by
  have hC' : 0 < C := by linarith only [hC]
  have hP₀ := zero_lt_one.trans_le hP
  have hF₀ := zero_lt_one.trans_le hF
  have hL₀ := hP₀.trans_le hPL
  have he := zero_lt_one.trans_le hE
  have hc := EndPoint.physical hE hR hC' hM hP hPL hF₀ hFL hS hU hU' hS' hL hP' h₁ h₂
  have hcost : sqrt (U*source C S P L F) ≤ 3*M/E^100 := by
    apply (sqrt_le_left (by positivity)).mpr
    refine le_trans hc ?_
    rw [div_pow,← pow_mul]
    norm_num
    gcongr
    nlinarith only [sq_nonneg M]
  have hshift : 1+(I:ℝ)*(16/S) ≤ 129*E^9 := by
    have hy : (I:ℝ) ≤ 8*E^9*S :=
      hi.trans ((mul_le_mul_of_nonneg_left (hP'.trans
        (mul_le_mul_of_nonneg_left hS₀ (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
    calc
      _ ≤ E^9 + 8*E^9*S*(16/S) := add_le_add (one_le_pow₀ hE) (by gcongr)
      _ = _ := by field_simp; ring
  have hlog' := (fouvrySmallFactor_height_log_le hP hF hC' hS hL₀
    (scale_ok hP₀ hF₀ hS hL₀ hp hC)).trans hlog
  have hw' := (sqrt_le_sqrt hw).trans_eq (sqrt_sq he.le)
  have hb := EndPoint.reduce hP hF (hP.trans hPL) hS hC' hμ hU hD hε hr
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+(I:ℝ)*(16/S))).trans ?_
  calc
    _ ≤ (129*E^9)*(E^2*(3*D*E*(3*M/E^100))) := by gcongr
    _ = _ := by field_simp; ring
end Translate.EndPoint
end H1Tail.Flow.PrimeBox.Two.Double
end
end
end
/- H1ChenPacket -/
section
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate.EndPoint
open H1.ShortC2 H1Head.BFI H1Spectrum
open scoped ContDiff
structure Window (E R C D M ε : ℝ) : Prop where
  large : 4096 ≤ E
  base : 1 ≤ R
  room : E^12 ≤ R^2
  outer : 16 ≤ C
  inner : 0 < D
  size : 0 < M
  regular : R^4*E^256 ≤ M
  exceptional : R^5*C*E^256 ≤ M^2
  loss : (R^8)^ε ≤ E
  logs : 1+log (C^2*R^6) ≤ E
end Translate.EndPoint
end H1Tail.Flow.PrimeBox.Two.Double
end
end
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate.EndPoint
open H1.ShortC2 H1Head.BFI H1Spectrum
open scoped ContDiff
variable {Q : Finset Pair} {E R L S C D M ε P : ℝ}
theorem tile_loss (b : Tile Q E R L S) (w : Window E R C D M ε)
    (hε : 0 < ε) (hp : 1 ≤ P) (hpl : P ≤ L) :
    E*(L*P)^ε ≤ E^2 ∧ (1+log (C^2*S*L))^2 ≤ E^2 := by
  have he : 1 ≤ E := by linarith only [w.large]
  have hl := hp.trans hpl
  have hr := w.base
  have hc : 1 ≤ C := by linarith only [w.outer]
  have hs : 1 ≤ S := by
    have he' : 4 ≤ E^12 := le_trans (by linarith only [w.large] : 4 ≤ E)
      (le_self_pow₀ he (by decide))
    linarith only [b.bottom,w.room,he']
  have hu : L*P ≤ R^8 := by
    rw [show (8:ℕ) = 4+4 from rfl,pow_add]
    exact mul_le_mul b.high (hpl.trans b.high) (zero_le_one.trans hp) (by positivity)
  have h₁ : 1 ≤ C^2*S*L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) hs) hl
  have h₂ : C^2*S*L ≤ C^2*R^6 := by
    rw [show (6:ℕ) = 2+4 from rfl,pow_add,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left b.top (sq_nonneg _)) b.high
      (zero_le_one.trans hl) (by positivity)
  constructor
  · rw [sq E]
    exact mul_le_mul_of_nonneg_left ((rpow_le_rpow (by positivity) hu hε.le).trans w.loss)
      (zero_le_one.trans he)
  · exact pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg h₁))
      ((add_le_add le_rfl (log_le_log (zero_lt_one.trans_le h₁) h₂)).trans w.logs) _
end Translate.EndPoint
end H1Tail.Flow.PrimeBox.Two.Double
end
end
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate.EndPoint
open H1.ShortC2 H1Head.BFI H1Spectrum
open scoped ContDiff
variable {ε : ℝ}
section
theorem tile_positive (hFact : TranslatedRectangle) (τ : Bool) (hε : 0 < ε) :
    ∃ V ≥ 0, ∀ {E R C D M α L S : ℝ} {Q : Finset Pair}, Window E R C D M ε →
      Tile Q E R L S → |α| ≤ 1 → ∀ n j K : ℕ,
      n ∈ range (Nat.log 2 (heightCut E R)+1) → j ∈ range (Nat.log 2 (length E R)+1) →
      (∀ q : Q, fouvrySmallFactorRight C*q.val.2 ≤ K) → ∀ a : Q → ℤ → ℂ,
      ‖chunk Q (heightCut E R) (length E R) n j K C D α true τ a‖ ≤
        V*(D*M/E^88)*sqrt (mass Q (heightCut E R) a) := by
  obtain ⟨V,hV,h⟩ := EndPoint.rect hFact τ hε
  refine ⟨V*1161,by positivity,?_⟩
  intro E R C D M α L S Q w b hα n j K hn hj hK a
  have he : 1 ≤ E := by linarith only [w.large]
  have he₀ := zero_le_one.trans he
  have hd := w.inner
  have hm := w.size
  obtain ⟨hs,hl,hr⟩ := b.lower w.base w.large
  obtain ⟨hJ,hM,_,_⟩ := available_axes w.large w.room
  obtain ⟨hp,hi,hai,_,_⟩ := coord (length E R) j true
  obtain ⟨hf,hk,_,hbk,ht⟩ := coord (heightCut E R) n τ
  have hpu := dy_le hJ hj
  obtain ⟨hpl,hfl,hprod⟩ := available w.large w.room b.bottom b.low
    (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hf) hpu (dy_le hM hn)
  obtain ⟨hw,hlog⟩ := tile_loss b w hε hp hpl
  have hcost := EndPoint.cost he w.base w.outer hm hp hpl hf hfl hs (sq_nonneg R) le_rfl b.top b.high
    (hpu.trans (Nat.floor_le (by positivity))) w.regular w.exceptional hprod b.bottom he₀
    hd.le hε.le hr hi hw hlog
  rw [positive]
  have hbase : dy j ≤ (((2^j:ℕ):ℤ):ℝ) := by rw [Int.cast_natCast]; exact le_rfl
  refine (h hp hpl hf hfl hs (sq_nonneg R) w.outer hd.le he₀ hα hprod Q b.data b.first
    b.second b.divisors _ _ _ _ hbase hi hk hai hbk ht _ K hK).trans ?_
  rw [show ∀ x y z : ℝ, x*(V*y*z) = V*(x*y)*z from fun x y z => by ring]
  have hmass := sqrt_le_sqrt (coordinate_mass Q (heightCut E R) n τ a)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hcost hV) hmass (sqrt_nonneg _)
    (by positivity)).trans_eq (by ring)
end
end Translate.EndPoint
end H1Tail.Flow.PrimeBox.Two.Double
end
end
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate.EndPoint
open H1.ShortC2 H1Head.BFI H1Spectrum
open scoped ContDiff
variable {E R C D M ε : ℝ}
theorem Window.count (w : Window E R C D M ε) {I : ℕ} (hi : 0 < I) (hu : (I:ℝ) ≤ R^4) :
    ((bands I).card:ℝ) ≤ (1+1/log 2)*E := by
  have hE : 1 ≤ E := by linarith only [w.large]
  have hc : 1 ≤ C := by linarith only [w.outer]
  have hR := w.base
  have h := (pow_le_pow_right₀ hR (by decide : 4 ≤ 6)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc (n := 2)))
  have ht : (2:ℝ)^(Nat.log 2 I) ≤ (I:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hi.ne'
  have hl := log_le_log (by positivity) (ht.trans (hu.trans h))
  rw [log_pow] at hl
  have hx : (Nat.log 2 I:ℝ) ≤ E/log 2 := (le_div_iff₀ (log_pos (by norm_num))).mpr
    (by linarith only [hl,w.logs])
  rw [bands,card_range,Nat.cast_add,Nat.cast_one]
  linarith only [hE,hx,show 1/log 2*E = E/log 2 by ring]
theorem Window.counts (w : Window E R C D M ε) :
    ((bands (heightCut E R)).card:ℝ) ≤ (1+1/log 2)*E ∧
    ((bands (length E R)).card:ℝ) ≤ (1+1/log 2)*E := by
  obtain ⟨hj,hn,_,hh⟩ := available_axes w.large w.room
  have he : 1 ≤ E := by linarith only [w.large]
  refine ⟨w.count hn (hh.trans ((div_le_iff₀ (by positivity)).mpr ?_)),
    w.count hj ((Nat.floor_le (by positivity : 0 ≤ E^9*R^2)).trans ?_)⟩
  · rw [mul_comm (R^4)]
    exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [w.large] : 16 ≤ E)
      (le_self_pow₀ he (by decide))) (by positivity)
  · exact (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ he (by decide : 9 ≤ 12)).trans w.room)
      (sq_nonneg _)).trans_eq (by ring)
end Translate.EndPoint
end H1Tail.Flow.PrimeBox.Two.Double
end
end
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.PrimeBox.Two.Double
namespace Translate.EndPoint
open H1.ShortC2 H1Head.BFI H1Spectrum
open scoped ContDiff
variable {ε : ℝ}
section
theorem packet_le (hFact : TranslatedRectangle) (hε : 0 < ε) :
    ∃ V ≥ 0, ∀ {E R C D M α L S : ℝ} {Q : Finset Pair}, Window E R C D M ε →
      Tile Q E R L S → |α| ≤ 1 → ∀ K : ℕ, (∀ q : Q, fouvrySmallFactorRight C*q.val.2 ≤ K) →
      ∀ a : Q → ℤ → ℂ,
      ‖packet Q (heightCut E R) (length E R) K C D α a‖ ≤
        V*(D*M/E^86)*sqrt (mass Q (heightCut E R) a) := by
  obtain ⟨V₀,hV₀,h₀⟩ := EndPoint.tile_positive hFact false hε
  obtain ⟨V₁,hV₁,h₁⟩ := EndPoint.tile_positive hFact true hε
  let V := V₀+V₁
  have hv : 0 ≤ V := add_nonneg hV₀ hV₁
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  let g := 1+1/log 2
  have hg : 0 < g := by unfold g; positivity
  refine ⟨4*g^2*V,by positivity,?_⟩
  intro E R C D M α L S Q w b hα K hK a
  let H := heightCut E R
  let J := length E R
  have hd := w.inner
  have hm := w.size
  have he : 0 < E := by linarith only [w.large]
  have hpos (τ : Bool) (n : ℕ) (hn : n ∈ bands H) (j : ℕ) (hj : j ∈ bands J) (z : Q → ℤ → ℂ) :
      ‖chunk Q H J n j K C D α true τ z‖ ≤ V*(D*M/E^88)*sqrt (mass Q H z) := by
    cases τ
    · exact (h₀ w b hα n j K hn hj hK z).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hV₁) (by positivity)) (sqrt_nonneg _))
    · exact (h₁ w b hα n j K hn hj hK z).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hV₀) (by positivity)) (sqrt_nonneg _))
  obtain ⟨ha,hb⟩ := w.counts
  exact packet_charge (Q := Q) (H := H) (J := J) (K := K) (C := C) (α := α)
    (D := D) (M := M) (E := E) (V := V) (g := g) hv hg hd hm he ha hb hpos a
end
end Translate.EndPoint
end H1Tail.Flow.PrimeBox.Two.Double
end
end
end

open Filter Finset Real H1LowTail
open H1Tail.Flow.PrimeBox.Two.Double H1Tail.Flow.PrimeBox.Two.Double.Translate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators FourierTransform ContDiff SchwartzMap
open H1Tail.Flow.PrimeBox.Two.Double.Translate.EndPoint

open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1.H3 := by
  classical
  dsimp only [OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1.H3]
  intro h e he
  let hFact : TranslatedRectangle := ⟨h⟩
  obtain ⟨V,hV,hb⟩ := EndPoint.packet_le hFact he
  refine ⟨V,hV,?_⟩
  intro E R C D M L S t T hE hR hlim hC hD hM hreg hexc hLoss hLog
    hlo hhi hbot htop hq hcard ht hfreq g
  let Q := projection T
  let K := ⌊3*C⌋₊ * Q.sup Prod.snd
  have hK (q : Q) : fouvrySmallFactorRight C*q.val.2 ≤ K :=
    Nat.mul_le_mul_left _ (Finset.le_sup (f := Prod.snd) q.property)
  have hWin : EndPoint.Window E R C D M e := ⟨hE,hR,hlim,hC,hD,hM,hreg,hexc,hLoss,hLog⟩
  have hTile : Tile Q E R L S := ⟨hlo,hhi,hbot,htop,
    (fun q => ⟨(hq q).1,(hq q).2.1,(hq q).2.2.1,(hq q).2.2.2.1⟩),
    (fun q => (hq q).2.2.2.2.1),(fun q => (hq q).2.2.2.2.2.1),
    (fun q => (hq q).2.2.2.2.2.2),hcard⟩
  have ht' := hb hWin hTile ht K hK (extend T g)
  let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
    ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
     (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
  let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  let f(C D:ℝ)(u s:ℕ)(j l:ℤ):=
    ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(let q:=r*s;
      if u.Coprime q then (v (r/C):ℂ)*(((D/q:ℝ) • (𝓕 (fun z:ℝ=>(v z:ℂ))) (D/q*j))*
        k q j (l*u.gcdA q)) else 0)
  let F (y : Wave) : ℂ := (∑ j∈fouvrySmallFactorNonzero (length E R),
    phase t y.1.2 j*f C D y.1.1 y.1.2 j y.2)
  have heq (q : Q) (j l : ℤ) :
      fouvrySmallFactorPoissonRow (u := q.val.1) (s := q.val.2) K weight C D j l =
        f C D q.val.1 q.val.2 j l := @poisson_one_explicit C D K q.val.1 q.val.2 j l
          (by linarith only [hC]) (hTile.data q).2.1 (hK q)
  have hp : packet Q (heightCut E R) (length E R) K C D t (extend T g) = ∑ y∈T,g y*F y := by
    simp only [packet,term]
    simp_rw [heq,extend,ite_mul,zero_mul]
    exact project_sum (fun y => g y*F y) hfreq
  obtain ⟨_,_,hMass⟩ := project_three (C := C) (D := D) (α := t) g hfreq
  have hmass : mass Q (heightCut E R) (extend T g) = ∑ y ∈ T,‖g y‖^2 := hMass
  rw [hp,hmass] at ht'
  change ‖∑ y∈T,g y*F y‖ ≤ V*(D*M/E^86)*sqrt (∑ y∈T,‖g y‖^2)
  exact ht'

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
