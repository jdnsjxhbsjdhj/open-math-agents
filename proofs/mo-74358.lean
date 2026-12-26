import OMAStatements.S_mo_74358
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Disproof of MathOverflow 74358

We disprove Dmitry Kerner's question using the complete one-dimensional Cohen-Macaulay numerical
semigroup curve ring `R0 = ℂ[[t^7, t^8, t^12, t^13]]` (multiplicity `7`, embedding dimension `4`,
isolated singularity) and the flat multiplicity-preserving standard-graded deformation
`J0 = (X_1 X_2 - X_0 X_3, X_1 X_3, X_2^2, X_3^2 - s X_2 X_3, X_1^5 - X_0^4 X_2)` over `ℂ[s]`,
whose fibers all have Hilbert function `1, 4, 6, 6, 7, 7, ...` and Hilbert-Samuel polynomial
`7 N - 4`, yet cannot be induced by any filtered local deformation of `R0` over a Noetherian local
`ℂ`-algebra along a nonzero maximal-ideal parameter or by the nearby fiber local rings along a
section of any flat Noetherian family over `ℂ[s]` up to nonconstant polynomial base change.
-/

namespace OMA.P_mo_74358

open OMA.S_mo_74358

/-! ### Section 1: The numerical semigroup `S = ⟨7, 8, 12, 13⟩` and its `m`-adic order -/

private def aperyVal : ℕ → ℕ
  | 0 => 0
  | 1 => 8
  | 2 => 16
  | 3 => 24
  | 4 => 25
  | 5 => 12
  | _ => 13

private def inS (n : ℕ) : Prop :=
  aperyVal (n % 7) ≤ n

private lemma inS_iff (n : ℕ) :
    inS n ↔ n = 0 ∨ n = 7 ∨ n = 8 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n ≥ 19 := by
  unfold inS aperyVal
  have hm : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
      n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases hm with h | h | h | h | h | h | h <;> simp [h] <;> omega

private lemma inS_zero : inS 0 := by rw [inS_iff]; omega

private lemma inS_add {a b : ℕ} (ha : inS a) (hb : inS b) : inS (a + b) := by
  rw [inS_iff] at ha hb ⊢; omega

private lemma inS_apery_add (r k : ℕ) (hr : r < 7) : inS (aperyVal r + 7 * k) := by
  have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [inS_iff]; simp [aperyVal]; omega)

private lemma aperyVal_mod (r : ℕ) (hr : r < 7) : aperyVal r % 7 = r := by
  have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [aperyVal]

private def ordS (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 7 ∨ n = 8 ∨ n = 12 ∨ n = 13 then 1
  else if n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 19 ∨ n = 20 ∨ n = 25 then 2
  else if n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 26 ∨ n = 27 then 3
  else n / 7

private lemma ordS_pos_of_inS {n : ℕ} (hn : inS n) (h0 : n ≠ 0) : 1 ≤ ordS n := by
  rw [inS_iff] at hn
  unfold ordS
  split_ifs <;> omega

private lemma ordS_cases (n : ℕ) :
    (n = 25 ∧ ordS n = 2) ∨ (n ≠ 25 ∧ ordS n = n / 7) := by
  unfold ordS; split_ifs <;> omega

private lemma ordS_superadd {a b : ℕ} (ha : inS a) (hb : inS b) :
    ordS a + ordS b ≤ ordS (a + b) := by
  have ha' := ordS_cases a
  have hb' := ordS_cases b
  have hab' := ordS_cases (a + b)
  rcases ha' with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ <;>
    rcases hb' with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;>
    rcases hab' with ⟨hab0, hab1⟩ | ⟨hab0, hab1⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [ha1, hb1, hab1]; rw [inS_iff] at ha hb
    have h25 : a + b = 25 := hab0
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|ha <;>
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hb <;>
      omega
  · omega

private lemma seven_mul_le_of_ordS {n d : ℕ} (hd : d ≤ ordS n) : 7 * d ≤ n := by
  unfold ordS at hd
  split_ifs at hd <;> omega

private lemma le_ordS_of_ge {n d : ℕ} (h : 7 * (d + 4) ≤ n) : d ≤ ordS n := by
  unfold ordS
  split_ifs <;> omega

private lemma inS_decomp_gen {n : ℕ} (hn : inS n) (h2 : 2 ≤ ordS n) :
    ∃ g ∈ ({7, 8, 12, 13} : Set ℕ), ∃ m, inS m ∧ n = g + m ∧ ordS n = ordS m + 1 := by
  by_cases hbig : 35 ≤ n
  · refine ⟨7, by simp, n - 7, ?_, by omega, ?_⟩
    · rw [inS_iff]; omega
    · unfold ordS; split_ifs <;> omega
  · rw [inS_iff] at hn
    have hcases :
        n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 19 ∨ n = 20 ∨ n = 25 ∨
        n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 26 ∨ n = 27 ∨
        n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 := by
      unfold ordS at h2; split_ifs at h2 <;> omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨7, by simp, 7, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 8, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨8, by simp, 8, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 12, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 13, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨12, by simp, 13, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 14, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 15, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 16, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨8, by simp, 16, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 19, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 20, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 21, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 22, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 23, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 24, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨8, by simp, 24, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 26, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩
    · exact ⟨7, by simp, 27, by rw [inS_iff]; omega, by omega, by unfold ordS; simp⟩

/-! ### Section 2: The complete Cohen-Macaulay curve ring `R0 = ℂ[[t^7, t^8, t^12, t^13]]` -/

private noncomputable def R0Sub : Subalgebra ℂ (PowerSeries ℂ) where
  carrier := { f | ∀ n, ¬ inS n → PowerSeries.coeff n f = 0 }
  mul_mem' {f g} hf hg n hn := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : inS p.1
    · by_cases h2 : inS p.2
      · exact False.elim (hn (hp ▸ inS_add h1 h2))
      · simp [hg p.2 h2]
    · simp [hf p.1 h1]
  one_mem' n hn := by
    have h0 : n ≠ 0 := fun h => hn (h ▸ inS_zero)
    simp [PowerSeries.coeff_one, h0]
  add_mem' {f g} hf hg n hn := by simp [hf n hn, hg n hn]
  zero_mem' n _ := by simp
  algebraMap_mem' c n hn := by
    have h0 : n ≠ 0 := fun h => hn (h ▸ inS_zero)
    change PowerSeries.coeff n (PowerSeries.C c) = 0
    simp [PowerSeries.coeff_C, h0]

private abbrev R0 : Type := ↥R0Sub

private lemma R0_isDomain : IsDomain R0 :=
  inferInstance

private noncomputable def monS (n : ℕ) (hn : inS n) : R0 :=
  ⟨PowerSeries.X ^ n, fun k hk => by
    have hne : k ≠ n := fun h => hk (h ▸ hn)
    simp [PowerSeries.coeff_X_pow, hne]⟩

private lemma monS_mul {a b : ℕ} (ha : inS a) (hb : inS b) :
    monS a ha * monS b hb = monS (a + b) (inS_add ha hb) := by
  apply Subtype.ext
  change PowerSeries.X ^ a * PowerSeries.X ^ b = PowerSeries.X ^ (a + b)
  rw [pow_add]

private lemma monS_pow {a : ℕ} (ha : inS a) :
    ∀ k : ℕ, ∃ hak : inS (k * a), (monS a ha) ^ k = monS (k * a) hak
  | 0 => ⟨by simpa using inS_zero, by
      apply Subtype.ext; simp [monS]⟩
  | k + 1 => by
      rcases monS_pow ha k with ⟨hak, hk⟩
      refine ⟨by rw [Nat.succ_mul]; exact inS_add hak ha, ?_⟩
      rw [pow_succ, hk, monS_mul]
      apply Subtype.ext; simp [monS, Nat.succ_mul]

private lemma isUnit_R0_iff (f : R0) : IsUnit f ↔ PowerSeries.constantCoeff f.1 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hval : u.val.1 * u.inv.1 = 1 := congrArg Subtype.val u.val_inv
    have h1 : PowerSeries.constantCoeff u.val.1 * PowerSeries.constantCoeff u.inv.1 = 1 := by
      rw [← map_mul, hval, map_one]
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  · intro hc
    have hu : IsUnit f.1 := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc)
    rcases hu with ⟨u, huf⟩
    have hinv : ∀ n, ¬ inS n → PowerSeries.coeff n u.inv = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        have h0 : n ≠ 0 := fun h => hn (h ▸ inS_zero)
        have hmul : PowerSeries.coeff n (f.1 * u.inv) = 0 := by
          rw [← huf, u.val_inv]; simp [PowerSeries.coeff_one, h0]
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmul
        rw [Finset.sum_range_succ'] at hmul
        have hrest : Finset.sum (Finset.range n)
            (fun k => PowerSeries.coeff (k + 1) f.1 * PowerSeries.coeff (n - (k + 1)) u.inv) =
            0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_range] at hk
          by_cases h1 : inS (k + 1)
          · have h2 : ¬ inS (n - (k + 1)) := fun h2 => by
              have hsum : (k + 1) + (n - (k + 1)) = n := by omega
              exact hn (hsum ▸ inS_add h1 h2)
            rw [ih (n - (k + 1)) (by omega) h2, mul_zero]
          · rw [f.2 (k + 1) h1, zero_mul]
        rw [hrest, zero_add, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left hc
    refine ⟨⟨f, ⟨u.inv, hinv⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · change f.1 * u.inv = 1; rw [← huf]; exact u.val_inv
    · change u.inv * f.1 = 1; rw [← huf]; exact u.inv_val

private noncomputable instance instIsLocalRingR0 : IsLocalRing R0 :=
  IsLocalRing.of_nonunits_add fun {a b} ha hb => by
    rw [mem_nonunits_iff, isUnit_R0_iff, not_not] at ha hb ⊢
    change PowerSeries.constantCoeff (a.1 + b.1) = 0
    rw [map_add, ha, hb, add_zero]

private noncomputable abbrev mR0 : Ideal R0 := IsLocalRing.maximalIdeal R0

private lemma mem_mR0_iff (f : R0) : f ∈ mR0 ↔ PowerSeries.constantCoeff f.1 = 0 := by
  change ¬ IsUnit f ↔ _
  rw [isUnit_R0_iff, not_not]

private lemma R0_residue_surjective :
    Function.Surjective (algebraMap ℂ (IsLocalRing.ResidueField R0)) := by
  intro y
  rcases Ideal.Quotient.mk_surjective y with ⟨f, rfl⟩
  refine ⟨PowerSeries.constantCoeff f.1, ?_⟩
  change IsLocalRing.residue R0 (algebraMap ℂ R0 (PowerSeries.constantCoeff f.1)) =
    IsLocalRing.residue R0 f
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_mR0_iff]
  change PowerSeries.constantCoeff (PowerSeries.C (PowerSeries.constantCoeff f.1) - f.1) = 0
  simp

private lemma monS_mem_mR0_pow : ∀ {n : ℕ} (hn : inS n), monS n hn ∈ mR0 ^ ordS n := by
  intro n hn
  generalize hd : ordS n = d
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rcases d with _ | d
    · rw [pow_one, mem_mR0_iff]
      have h0 : n ≠ 0 := by intro h; subst h; unfold ordS at hd; simp at hd
      simp [monS, h0]
    · rcases inS_decomp_gen hn (by omega) with ⟨g, hg, m, hm, rfl, hord⟩
      have hgm : ordS m = d + 1 := by omega
      have hgs : inS g := by
        rcases hg with rfl | rfl | rfl | rfl <;> (rw [inS_iff]; omega)
      have hg1 : monS g hgs ∈ mR0 := by
        rw [mem_mR0_iff]
        have hg0 : g ≠ 0 := by rcases hg with rfl | rfl | rfl | rfl <;> omega
        simp [monS, hg0]
      have hmul : monS (g + m) hn = monS g hgs * monS m hm := (monS_mul hgs hm).symm
      rw [hmul, pow_succ']
      exact Ideal.mul_mem_mul hg1 (ih hm hgm)

private lemma coeff_zero_of_mem_mR0_pow {d : ℕ} :
    ∀ {f : R0}, f ∈ mR0 ^ d → ∀ n, PowerSeries.coeff n f.1 ≠ 0 → d ≤ ordS n := by
  induction d with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ d ih =>
    intro f hf
    rw [pow_succ'] at hf
    refine Submodule.smul_induction_on hf ?_ ?_
    · intro a ha b hb n hne
      rw [mem_mR0_iff] at ha
      change PowerSeries.coeff n (a.1 * b.1) ≠ 0 at hne
      rw [PowerSeries.coeff_mul] at hne
      rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨p, hp, hpne⟩
      rw [Finset.mem_antidiagonal] at hp
      have ha1 : PowerSeries.coeff p.1 a.1 ≠ 0 := left_ne_zero_of_mul hpne
      have hb2 : PowerSeries.coeff p.2 b.1 ≠ 0 := right_ne_zero_of_mul hpne
      have hs1 : inS p.1 := by_contra fun h => ha1 (a.2 p.1 h)
      have hs2 : inS p.2 := by_contra fun h => hb2 (b.2 p.2 h)
      have hp10 : p.1 ≠ 0 := by
        intro h; apply ha1; rw [h, PowerSeries.coeff_zero_eq_constantCoeff]; exact ha
      have h1 : 1 ≤ ordS p.1 := ordS_pos_of_inS hs1 hp10
      have h2 : d ≤ ordS p.2 := ih hb p.2 hb2
      have hsup := ordS_superadd hs1 hs2
      rw [hp] at hsup; omega
    · intro x y hx hy n hne
      change PowerSeries.coeff n (x.1 + y.1) ≠ 0 at hne
      rw [map_add] at hne
      by_cases hxn : PowerSeries.coeff n x.1 = 0
      · rw [hxn, zero_add] at hne; exact hy n hne
      · exact hx n hxn

private noncomputable def shift7 (g : PowerSeries ℂ) : R0 :=
  ⟨PowerSeries.mk fun n => if n % 7 = 0 then PowerSeries.coeff (n / 7) g else 0, by
    intro n hn
    rw [PowerSeries.coeff_mk]
    split_ifs with h
    · exfalso; apply hn
      have : n = aperyVal 0 + 7 * (n / 7) := by simp [aperyVal]; omega
      rw [this]; exact inS_apery_add 0 (n / 7) (by omega)
    · rfl⟩

private noncomputable def shift7Hom : PowerSeries ℂ →+* R0 where
  toFun := shift7
  map_one' := by
    apply Subtype.ext; ext n
    simp only [shift7, PowerSeries.coeff_mk, OneMemClass.coe_one, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, if_false]
      split_ifs with h1 h2
      · exfalso; omega
      · rfl
      · rfl
  map_zero' := by apply Subtype.ext; ext n; simp [shift7]
  map_add' a b := by
    apply Subtype.ext; ext n
    simp only [shift7, PowerSeries.coeff_mk, AddMemClass.coe_add, map_add]
    split_ifs <;> simp
  map_mul' a b := by
    apply Subtype.ext; ext n
    change PowerSeries.coeff n (shift7 (a * b)).1 =
      PowerSeries.coeff n ((shift7 a).1 * (shift7 b).1)
    simp only [shift7, PowerSeries.coeff_mk]
    rw [PowerSeries.coeff_mul]
    by_cases hn : n % 7 = 0
    · simp only [hn, if_true, PowerSeries.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsub_set : Finset.image (fun j => 7 * j) (Finset.range (n / 7 + 1)) ⊆
          Finset.range (n + 1) := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj ⊢; omega
      symm
      rw [← Finset.sum_subset hsub_set]
      · rw [Finset.sum_image (fun x _ y _ h => by omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : (7 * j) % 7 = 0 := by omega
        have h2 : (7 * j) / 7 = j := by omega
        have h3 : (n - 7 * j) % 7 = 0 := by omega
        have h4 : (n - 7 * j) / 7 = n / 7 - j := by omega
        simp [h1, h2, h3, h4]
      · intro i hi hni
        have hi7 : i % 7 ≠ 0 := fun h0 => hni (Finset.mem_image.mpr
          ⟨i / 7, Finset.mem_range.mpr (by
            have hlt : i < n + 1 := Finset.mem_range.mp hi; clear hsub_set; omega), by omega⟩)
        simp [hi7]
    · rw [if_neg hn]
      symm
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hile : i < n + 1 := Finset.mem_range.mp hi
      simp only [PowerSeries.coeff_mk]
      by_cases h1 : i % 7 = 0
      · have h2 : (n - i) % 7 ≠ 0 := by omega
        simp [h2]
      · simp [h1]

private lemma coeff_shift7_mul_monS (g : PowerSeries ℂ) {a : ℕ} (ha : inS a) (n : ℕ) :
    PowerSeries.coeff n ((shift7 g * monS a ha).1) =
      if a ≤ n ∧ (n - a) % 7 = 0 then PowerSeries.coeff ((n - a) / 7) g else 0 := by
  change PowerSeries.coeff n ((shift7 g).1 * PowerSeries.X ^ a) = _
  by_cases han : a ≤ n
  · have hsub : n = (n - a) + a := by omega
    conv_lhs => rw [hsub, mul_comm, PowerSeries.coeff_X_pow_mul]
    simp [shift7, han]
  · rw [PowerSeries.coeff_mul]
    simp only [han, false_and, if_false]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have hne : p.2 ≠ a := by omega
    simp [PowerSeries.coeff_X_pow, hne]

private lemma R0_apery_decomp (f : R0) :
    ∃ g : Fin 7 → PowerSeries ℂ,
      f = Finset.sum Finset.univ fun r : Fin 7 =>
        shift7 (g r) * monS (aperyVal r.1) (by simpa using inS_apery_add r.1 0 r.2) := by
  refine ⟨fun r => PowerSeries.mk fun k => PowerSeries.coeff (aperyVal r.1 + 7 * k) f.1, ?_⟩
  apply Subtype.ext; ext n
  change PowerSeries.coeff n f.1 = PowerSeries.coeff n
    (Finset.sum Finset.univ fun r : Fin 7 =>
      (shift7 (PowerSeries.mk fun k => PowerSeries.coeff (aperyVal r.1 + 7 * k) f.1) *
        monS (aperyVal r.1) (by simpa using inS_apery_add r.1 0 r.2)).1)
  rw [map_sum]
  by_cases hns : inS n
  · let r0 : Fin 7 := ⟨n % 7, Nat.mod_lt n (by omega)⟩
    rw [Finset.sum_eq_single r0]
    · rw [coeff_shift7_mul_monS]
      have hle : aperyVal r0.1 ≤ n := hns
      have hmr : aperyVal r0.1 % 7 = n % 7 := aperyVal_mod (n % 7) (Nat.mod_lt n (by omega))
      have hmod : (n - aperyVal r0.1) % 7 = 0 := by omega
      simp only [hle, hmod, and_self, if_true, PowerSeries.coeff_mk]
      exact congrArg (fun t => PowerSeries.coeff t f.1) (by omega)
    · intro r _ hne
      rw [coeff_shift7_mul_monS]
      have hnot : ¬ (aperyVal r.1 ≤ n ∧ (n - aperyVal r.1) % 7 = 0) := by
        rintro ⟨hle, hm⟩
        apply hne; apply Fin.ext
        have := aperyVal_mod r.1 r.2
        change r.1 = n % 7; omega
      simp [hnot]
    · intro h; exact False.elim (h (Finset.mem_univ r0))
  · rw [f.2 n hns]
    symm
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [coeff_shift7_mul_monS]
    have hnot : ¬ (aperyVal r.1 ≤ n ∧ (n - aperyVal r.1) % 7 = 0) := by
      rintro ⟨hle, hm⟩
      apply hns
      have := aperyVal_mod r.1 r.2
      have hr : n % 7 = r.1 := by omega
      unfold inS; rwa [hr]
    simp [hnot]

private lemma mem_mR0_pow_iff (d : ℕ) (f : R0) :
    f ∈ mR0 ^ d ↔ ∀ n, PowerSeries.coeff n f.1 ≠ 0 → d ≤ ordS n := by
  refine ⟨coeff_zero_of_mem_mR0_pow, fun hf => ?_⟩
  induction d generalizing f with
  | zero => simp
  | succ d _ =>
    rcases R0_apery_decomp f with ⟨g, rfl⟩
    refine Ideal.sum_mem _ fun r _ => ?_
    have har : inS (aperyVal r.1) := by simpa using inS_apery_add r.1 0 r.2
    have hterm : ∀ k, PowerSeries.coeff k (g r) ≠ 0 → d + 1 ≤ ordS (aperyVal r.1 + 7 * k) := by
      intro k hk
      apply hf (aperyVal r.1 + 7 * k)
      have hval : (Finset.sum Finset.univ fun s : Fin 7 =>
          shift7 (g s) * monS (aperyVal s.1) (by simpa using inS_apery_add s.1 0 s.2)).1 =
          Finset.sum Finset.univ fun s : Fin 7 =>
            (shift7 (g s) * monS (aperyVal s.1) (by simpa using inS_apery_add s.1 0 s.2)).1 := by
        simp
      rw [hval, map_sum, Finset.sum_eq_single r]
      · rw [coeff_shift7_mul_monS]
        have h1 : aperyVal r.1 ≤ aperyVal r.1 + 7 * k := by omega
        have h2 : (aperyVal r.1 + 7 * k - aperyVal r.1) % 7 = 0 := by omega
        have h3 : (aperyVal r.1 + 7 * k - aperyVal r.1) / 7 = k := by omega
        simpa [h1, h2, h3] using hk
      · intro s _ hne
        rw [coeff_shift7_mul_monS]
        have hnot : ¬ (aperyVal s.1 ≤ aperyVal r.1 + 7 * k ∧
            (aperyVal r.1 + 7 * k - aperyVal s.1) % 7 = 0) := by
          rintro ⟨hle, hm⟩
          apply hne; apply Fin.ext
          have hs := aperyVal_mod s.1 s.2
          have hr := aperyVal_mod r.1 r.2
          omega
        simp [hnot]
      · intro h; exact False.elim (h (Finset.mem_univ r))
    let M : ℕ := d + 1
    let gLow : PowerSeries ℂ :=
      Finset.sum (Finset.range M) fun k => PowerSeries.C (PowerSeries.coeff k (g r)) *
        PowerSeries.X ^ k
    let gHigh : PowerSeries ℂ := PowerSeries.mk fun k => PowerSeries.coeff (k + M) (g r)
    have hg_eq : g r = gLow + PowerSeries.X ^ M * gHigh := by
      ext k
      simp only [gLow, gHigh, map_add, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        mul_boole]
      by_cases hk : k < M
      · have h1 : (Finset.sum (Finset.range M) fun i =>
            if k = i then PowerSeries.coeff i (g r) else 0) = PowerSeries.coeff k (g r) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hne; simp [Ne.symm hne]
          · intro h; exact False.elim (h (Finset.mem_range.mpr hk))
        have h2 : PowerSeries.coeff k (PowerSeries.X ^ M * gHigh) = 0 := by
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          have : p.1 ≠ M := by omega
          simp [PowerSeries.coeff_X_pow, this]
        rw [h1, h2, add_zero]
      · have h1 : (Finset.sum (Finset.range M) fun i =>
            if k = i then PowerSeries.coeff i (g r) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          have : k ≠ i := by omega
          simp [this]
        have hksub : k = (k - M) + M := by omega
        have h2 : PowerSeries.coeff k (PowerSeries.X ^ M * gHigh) =
            PowerSeries.coeff k (g r) := by
          conv_lhs => rw [hksub, PowerSeries.coeff_X_pow_mul]
          simp only [gHigh, PowerSeries.coeff_mk]
          exact congrArg (fun t => PowerSeries.coeff t (g r)) (Nat.sub_add_cancel (by omega))
        rw [h1, zero_add, h2]
    change shift7Hom (g r) * monS (aperyVal r.1) har ∈ mR0 ^ (d + 1)
    rw [hg_eq, map_add, add_mul]
    refine Ideal.add_mem _ ?_ ?_
    · simp only [gLow, map_sum, Finset.sum_mul]
      refine Ideal.sum_mem _ fun k _ => ?_
      by_cases hck : PowerSeries.coeff k (g r) = 0
      · simp [hck]
      · have hord : d + 1 ≤ ordS (aperyVal r.1 + 7 * k) := hterm k hck
        have hnk : inS (aperyVal r.1 + 7 * k) := inS_apery_add r.1 k r.2
        have hX : shift7Hom PowerSeries.X = monS 7 (by rw [inS_iff]; omega) := by
          apply Subtype.ext; ext m
          simp only [shift7Hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, shift7,
            PowerSeries.coeff_mk, monS, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
          by_cases hm7 : m = 7
          · subst hm7; simp
          · simp only [hm7, if_false]
            split_ifs with h1 h2
            · exfalso; omega
            · rfl
            · rfl
        have hC : shift7Hom (PowerSeries.C (PowerSeries.coeff k (g r))) =
            algebraMap ℂ R0 (PowerSeries.coeff k (g r)) := by
          apply Subtype.ext; ext m
          change PowerSeries.coeff m (shift7 (PowerSeries.C (PowerSeries.coeff k (g r)))).1 =
            PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff k (g r)))
          simp only [shift7, PowerSeries.coeff_mk, PowerSeries.coeff_C]
          by_cases hm0 : m = 0
          · subst hm0; simp
          · simp only [hm0, if_false]
            split_ifs with h1 h2
            · exfalso; omega
            · rfl
            · rfl
        have hmon_eq : shift7Hom (PowerSeries.C (PowerSeries.coeff k (g r)) * PowerSeries.X ^ k) *
            monS (aperyVal r.1) har =
            algebraMap ℂ R0 (PowerSeries.coeff k (g r)) * monS (aperyVal r.1 + 7 * k) hnk := by
          rw [map_mul, map_pow, hC, hX]
          rcases monS_pow (by rw [inS_iff]; omega : inS 7) k with ⟨h7k, h7keq⟩
          rw [h7keq, mul_assoc, monS_mul]
          congr 1; apply Subtype.ext
          have hadd : k * 7 + aperyVal r.1 = aperyVal r.1 + 7 * k := by omega
          simp [monS, hadd]
        rw [hmon_eq]
        exact Ideal.mul_mem_left _ _
          (Ideal.pow_le_pow_right hord (monS_mem_mR0_pow hnk))
    · rw [map_mul, map_pow, mul_assoc, mul_comm (shift7Hom gHigh), ← mul_assoc]
      have hX7 : shift7Hom PowerSeries.X ∈ mR0 := by
        rw [mem_mR0_iff, ← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [shift7Hom, shift7]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hX7 M))

private lemma R0_isAdicComplete : IsAdicComplete mR0 R0 := by
  refine @IsAdicComplete.mk _ _ mR0 _ _ _ ⟨?_⟩ ⟨?_⟩
  · intro f hf
    apply Subtype.ext; ext n
    simp only [ZeroMemClass.coe_zero, map_zero]
    by_contra hne
    have hmem : f ∈ mR0 ^ (n + 1) := by simpa [SModEq.zero] using hf (n + 1)
    have := seven_mul_le_of_ordS (coeff_zero_of_mem_mR0_pow hmem n hne)
    omega
  · intro f hf
    let g : R0 := ⟨PowerSeries.mk fun n => PowerSeries.coeff n (f (n + 1)).1, fun n hn => by
      rw [PowerSeries.coeff_mk]; exact (f (n + 1)).2 n hn⟩
    refine ⟨g, fun d => ?_⟩
    have hsub : f d - g = (f d - f (d + 4)) + (f (d + 4) - g) := by ring
    rw [SModEq.sub_mem, hsub]
    refine Ideal.add_mem _ ?_ ?_
    · simpa [SModEq.sub_mem] using hf (Nat.le_add_right d 4)
    · change f (d + 4) - g ∈ mR0 ^ d • (⊤ : Submodule R0 R0)
      rw [Ideal.smul_eq_mul, Ideal.mul_top, mem_mR0_pow_iff]
      intro n hne
      by_cases hbig : 7 * (d + 4) ≤ n
      · exact le_ordS_of_ge hbig
      · exfalso; apply hne
        rcases le_total (d + 4) (n + 1) with h1 | h1
        · have hm : f (d + 4) - f (n + 1) ∈ mR0 ^ (d + 4) := by
            simpa [SModEq.sub_mem] using hf h1
          have hc : PowerSeries.coeff n (f (d + 4) - f (n + 1)).1 = 0 := by_contra fun h => by
            have := seven_mul_le_of_ordS (coeff_zero_of_mem_mR0_pow hm n h); omega
          simpa [g] using hc
        · have hm : f (n + 1) - f (d + 4) ∈ mR0 ^ (n + 1) := by
            simpa [SModEq.sub_mem] using hf h1
          have hc : PowerSeries.coeff n (f (n + 1) - f (d + 4)).1 = 0 := by_contra fun h => by
            have := seven_mul_le_of_ordS (coeff_zero_of_mem_mR0_pow hm n h); omega
          have hc' : PowerSeries.coeff n (f (n + 1)).1 = PowerSeries.coeff n (f (d + 4)).1 := by
            rw [← sub_eq_zero, ← map_sub]; exact hc
          simpa [g, sub_eq_zero] using hc'.symm

private lemma R0_isNoetherian : IsNoetherianRing R0 := by
  classical
  let _ : Algebra (PowerSeries ℂ) R0 := RingHom.toAlgebra shift7Hom
  have _ : Module.Finite (PowerSeries ℂ) R0 := by
    refine ⟨⟨Finset.image (fun r : Fin 7 =>
      monS (aperyVal r.1) (by simpa using inS_apery_add r.1 0 r.2)) Finset.univ, ?_⟩⟩
    rw [eq_top_iff]
    intro f _
    rcases R0_apery_decomp f with ⟨g, rfl⟩
    refine Submodule.sum_mem _ fun r _ => ?_
    exact Submodule.smul_mem _ (g r) (Submodule.subset_span
      (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))
  have hnoeth : IsNoetherian (PowerSeries ℂ) R0 := inferInstance
  refine (isNoetherianRing_iff_ideal_fg R0).mpr fun I => ?_
  rcases hnoeth.noetherian (I.restrictScalars (PowerSeries ℂ)) with ⟨S, hS⟩
  refine ⟨S, le_antisymm (Ideal.span_le.mpr fun x hx => ?_) fun x hx => ?_⟩
  · have : x ∈ I.restrictScalars (PowerSeries ℂ) := hS ▸ Submodule.subset_span hx
    exact this
  · have hxS : x ∈ Submodule.span (PowerSeries ℂ) (S : Set R0) := hS ▸ hx
    refine Submodule.span_induction (fun y hy => Ideal.subset_span hy)
      (Ideal.span (S : Set R0)).zero_mem
      (fun a b _ _ ha hb => (Ideal.span (S : Set R0)).add_mem ha hb)
      (fun r a _ ha => (Ideal.span (S : Set R0)).mul_mem_left (shift7Hom r) ha) hxS

private noncomputable def t7 : R0 := monS 7 (by rw [inS_iff]; omega)
private noncomputable def t8 : R0 := monS 8 (by rw [inS_iff]; omega)
private noncomputable def t12 : R0 := monS 12 (by rw [inS_iff]; omega)
private noncomputable def t13 : R0 := monS 13 (by rw [inS_iff]; omega)

private lemma t7_ne_zero : t7 ≠ 0 := by
  intro h
  have hc : PowerSeries.coeff 7 t7.1 = 0 := by rw [h]; simp
  simp [t7, monS, PowerSeries.coeff_X_pow] at hc

private lemma t7_mem_mR0 : t7 ∈ mR0 := by
  rw [mem_mR0_iff]; simp [t7, monS]

private lemma pow7_mem_span_t7 {f : R0} (hf : f ∈ mR0) :
    f ^ 7 ∈ Ideal.span ({t7} : Set R0) := by
  have hf7 : f ^ 7 ∈ mR0 ^ 7 := Ideal.pow_mem_pow hf 7
  let q : R0 := ⟨PowerSeries.mk fun n => PowerSeries.coeff (n + 7) (f ^ 7).1, by
    intro n hn
    rw [PowerSeries.coeff_mk]
    by_contra hne
    have hge := seven_mul_le_of_ordS (coeff_zero_of_mem_mR0_pow hf7 (n + 7) hne)
    apply hn; rw [inS_iff]; omega⟩
  rw [Ideal.mem_span_singleton]
  refine ⟨q, ?_⟩
  apply Subtype.ext; ext n
  change PowerSeries.coeff n (f ^ 7).1 = PowerSeries.coeff n (PowerSeries.X ^ 7 * q.1)
  by_cases hn7 : 7 ≤ n
  · have hsub : n = (n - 7) + 7 := by omega
    conv_rhs => rw [hsub, PowerSeries.coeff_X_pow_mul]
    simp only [q, PowerSeries.coeff_mk]
    exact congrArg (fun t => PowerSeries.coeff t (f ^ 7).1) (Nat.sub_add_cancel hn7).symm
  · have h1 : PowerSeries.coeff n (f ^ 7).1 = 0 := by_contra fun hne => by
      have := seven_mul_le_of_ordS (coeff_zero_of_mem_mR0_pow hf7 n hne)
      omega
    have h2 : PowerSeries.coeff n (PowerSeries.X ^ 7 * q.1) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      have : p.1 ≠ 7 := by omega
      simp [PowerSeries.coeff_X_pow, this]
    rw [h1, h2]

private lemma R0_prime_eq_bot_or_mR0 (P : Ideal R0) (hP : P.IsPrime) :
    P = ⊥ ∨ P = mR0 := by
  by_cases hbot : P = ⊥
  · exact Or.inl hbot
  · right
    refine le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) ?_
    classical
    let _ : Algebra (PowerSeries ℂ) R0 := RingHom.toAlgebra shift7Hom
    have _ : Module.Finite (PowerSeries ℂ) R0 := by
      refine ⟨⟨Finset.image (fun r : Fin 7 =>
        monS (aperyVal r.1) (by simpa using inS_apery_add r.1 0 r.2)) Finset.univ, ?_⟩⟩
      rw [eq_top_iff]; intro f _
      rcases R0_apery_decomp f with ⟨g, rfl⟩
      exact Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ (g r) (Submodule.subset_span
          (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))
    have hint : Algebra.IsIntegral (PowerSeries ℂ) R0 := Algebra.IsIntegral.of_finite _ _
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hbot with ⟨x, hxP, hx0⟩
    rcases hint.isIntegral x with ⟨p, hmonic, haeval⟩
    obtain ⟨g, hg0, hgP⟩ : ∃ g : PowerSeries ℂ, g ≠ 0 ∧ shift7Hom g ∈ P := by
      have h : ∀ q : Polynomial (PowerSeries ℂ), q ≠ 0 → Polynomial.eval₂ shift7Hom x q = 0 →
          ∃ g : PowerSeries ℂ, g ≠ 0 ∧ shift7Hom g ∈ P := by
        intro q
        induction hdeg : q.natDegree generalizing q with
        | zero =>
          intro hq0 hqx
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hq0 hqx
          refine ⟨q.coeff 0, fun hc => hq0 (by simp [hc]), ?_⟩
          have : shift7Hom (q.coeff 0) = 0 := by simpa using hqx
          rw [this]; exact P.zero_mem
        | succ m ih =>
          intro hq0 hqx
          by_cases hc0 : q.coeff 0 = 0
          · rcases Polynomial.X_dvd_iff.mpr hc0 with ⟨q', rfl⟩
            have hq'0 : q' ≠ 0 := right_ne_zero_of_mul hq0
            have hq'x : Polynomial.eval₂ shift7Hom x q' = 0 := by
              rw [Polynomial.eval₂_mul, Polynomial.eval₂_X] at hqx
              exact (mul_eq_zero.mp hqx).resolve_left hx0
            have hq'd : q'.natDegree = m := by
              rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq'0,
                Polynomial.natDegree_X] at hdeg
              omega
            exact ih q' hq'd hq'0 hq'x
          · refine ⟨q.coeff 0, hc0, ?_⟩
            have hsplit : q = Polynomial.C (q.coeff 0) +
                Polynomial.X * Polynomial.divX q := by
              conv_lhs => rw [← Polynomial.X_mul_divX_add q]
              ring
            have hev := congrArg (Polynomial.eval₂ shift7Hom x) hsplit
            rw [hqx, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
              Polynomial.eval₂_C] at hev
            rw [eq_neg_of_add_eq_zero_left hev.symm]
            exact P.neg_mem (P.mul_mem_right _ hxP)
      exact h p hmonic.ne_zero haeval
    have hex_coeff : ∃ k : ℕ, PowerSeries.coeff k g ≠ 0 := by
      by_contra hall; push Not at hall; exact hg0 (PowerSeries.ext hall)
    classical
    let k : ℕ := Nat.find hex_coeff
    have hk_ne : PowerSeries.coeff k g ≠ 0 := Nat.find_spec hex_coeff
    have hk_lt : ∀ j < k, PowerSeries.coeff j g = 0 := fun j hj =>
      by_contra fun h => Nat.find_min hex_coeff hj h
    let u0 : PowerSeries ℂ := PowerSeries.mk fun n => PowerSeries.coeff (n + k) g
    have hgu : g = PowerSeries.X ^ k * u0 := by
      ext n
      by_cases hnk : k ≤ n
      · have hsub : n = (n - k) + k := by omega
        conv_rhs => rw [hsub, PowerSeries.coeff_X_pow_mul]
        simp only [u0, PowerSeries.coeff_mk]
        exact congrArg (fun t => PowerSeries.coeff t g) (Nat.sub_add_cancel hnk).symm
      · rw [hk_lt n (by omega), PowerSeries.coeff_mul]
        symm
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        have : p.1 ≠ k := by omega
        simp [PowerSeries.coeff_X_pow, this]
    have hu0 : IsUnit u0 := PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simpa [u0] using hk_ne))
    have hgk : shift7Hom (PowerSeries.X ^ k * u0) ∈ P := hgu ▸ hgP
    rw [map_mul, map_pow] at hgk
    rcases hu0.map shift7Hom with ⟨v, hv⟩
    have hpow : (shift7Hom PowerSeries.X) ^ k ∈ P := by
      have := P.mul_mem_right v.inv hgk
      rwa [mul_assoc, ← hv, v.val_inv, mul_one] at this
    have hX_mem : shift7Hom PowerSeries.X ∈ P := hP.mem_of_pow_mem k hpow
    have hX_eq : shift7Hom PowerSeries.X = t7 := by
      apply Subtype.ext; ext m
      simp only [shift7Hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, shift7,
        PowerSeries.coeff_mk, t7, monS, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      by_cases hm : m = 7
      · subst hm; simp
      · simp only [hm, if_false]
        split_ifs with h1 h2
        · exfalso; omega
        · rfl
        · rfl
    rw [hX_eq] at hX_mem
    intro f hf
    rcases Ideal.mem_span_singleton.mp (pow7_mem_span_t7 hf) with ⟨w, hw⟩
    exact hP.mem_of_pow_mem 7 (hw ▸ P.mul_mem_right w hX_mem)

private lemma R0_ringKrullDim : ringKrullDim R0 = 1 := by
  let pBot : PrimeSpectrum R0 := ⟨⊥, Ideal.isPrime_bot⟩
  let pMax : PrimeSpectrum R0 := ⟨mR0, (IsLocalRing.maximalIdeal.isMaximal R0).isPrime⟩
  apply le_antisymm
  · rw [ringKrullDim, Order.krullDim, iSup_le_iff]
    intro s
    have hlen : s.length ≤ 1 := by
      by_contra hgt
      let i0 : Fin (s.length + 1) := (⟨0, by omega⟩ : Fin s.length).castSucc
      let i1 : Fin (s.length + 1) := (⟨0, by omega⟩ : Fin s.length).succ
      let i1' : Fin (s.length + 1) := (⟨1, by omega⟩ : Fin s.length).castSucc
      let i2 : Fin (s.length + 1) := (⟨1, by omega⟩ : Fin s.length).succ
      have hi1 : s i1' = s i1 := congrArg s (Fin.ext rfl)
      have h01 : s i0 < s i1 := s.step ⟨0, by omega⟩
      have h12 : s i1 < s i2 := by
        have h := s.step ⟨1, by omega⟩; change s i1' < s i2 at h; rwa [hi1] at h
      have hne01 : (s i0).asIdeal ≠ (s i1).asIdeal := fun h => h01.ne (PrimeSpectrum.ext h)
      have hne12 : (s i1).asIdeal ≠ (s i2).asIdeal := fun h => h12.ne (PrimeSpectrum.ext h)
      have hle01 : (s i0).asIdeal ≤ (s i1).asIdeal := h01.le
      rcases R0_prime_eq_bot_or_mR0 (s i0).asIdeal (s i0).isPrime with h0 | h0
      · have h1 : (s i1).asIdeal = mR0 :=
          (R0_prime_eq_bot_or_mR0 _ (s i1).isPrime).resolve_left fun h => hne01 (h0.trans h.symm)
        have h2 : (s i2).asIdeal = ⊥ :=
          (R0_prime_eq_bot_or_mR0 _ (s i2).isPrime).resolve_right fun h => hne12 (h1.trans h.symm)
        have hle12 : (s i1).asIdeal ≤ (s i2).asIdeal := h12.le
        rw [h1, h2] at hle12
        exact t7_ne_zero (Ideal.mem_bot.mp (hle12 t7_mem_mR0))
      · have h1 : (s i1).asIdeal = ⊥ :=
          (R0_prime_eq_bot_or_mR0 _ (s i1).isPrime).resolve_right fun h => hne01 (h0.trans h.symm)
        rw [h0, h1] at hle01
        exact t7_ne_zero (Ideal.mem_bot.mp (hle01 t7_mem_mR0))
    exact WithBot.coe_le_coe.mpr (by exact_mod_cast hlen)
  · have hlt : pBot < pMax := lt_of_le_of_ne bot_le fun h => by
      have : (⊥ : Ideal R0) = mR0 := congrArg PrimeSpectrum.asIdeal h
      have ht : t7 ∈ (⊥ : Ideal R0) := this.symm ▸ t7_mem_mR0
      exact t7_ne_zero (Ideal.mem_bot.mp ht)
    let s : LTSeries (PrimeSpectrum R0) :=
      { length := 1
        toFun := ![pBot, pMax]
        step := fun i => by fin_cases i; exact hlt }
    rw [ringKrullDim, Order.krullDim]
    exact le_iSup (fun t : LTSeries (PrimeSpectrum R0) => (t.length : WithBot ℕ∞)) s

private lemma R0_isCohenMacaulay : IsCohenMacaulayLocalRing R0 := by
  refine ⟨R0_isNoetherian, [t7], ?_, ?_, ?_⟩
  · intro r hr; simp at hr; subst hr; exact t7_mem_mR0
  · rw [RingTheory.Sequence.isRegular_cons_iff]
    refine ⟨fun a b h => mul_left_cancel₀ t7_ne_zero h, ?_⟩
    rw [RingTheory.Sequence.isRegular_iff]
    refine ⟨(RingTheory.Sequence.isWeaklyRegular_iff_Fin _ _).mpr fun i => Fin.elim0 i, ?_⟩
    have _ : Nontrivial (QuotSMulTop t7 R0) :=
      Submodule.Quotient.nontrivial_iff.mpr fun htop => by
        have h1 : (1 : R0) ∈ Ideal.span ({t7} : Set R0) := by
          have hmem : (1 : R0) ∈ (⊤ : Submodule R0 R0) := Submodule.mem_top
          rw [← htop] at hmem
          rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem with ⟨y, _, hy⟩
          exact Ideal.mem_span_singleton.mpr ⟨y, hy.symm⟩
        have h1m : (1 : R0) ∈ mR0 := ((Ideal.span_singleton_le_iff_mem mR0).mpr t7_mem_mR0) h1
        exact (IsLocalRing.maximalIdeal.isMaximal R0).ne_top
          (Ideal.eq_top_of_isUnit_mem mR0 h1m isUnit_one)
    intro htop
    rw [Ideal.ofList_nil, Submodule.bot_smul] at htop
    exact top_ne_bot htop
  · rw [R0_ringKrullDim]; rfl

private lemma R0_not_regular : ¬ IsRegularLocalRing R0 := by
  have _ : IsNoetherianRing R0 := R0_isNoetherian
  intro hreg
  have hsf : (mR0.spanFinrank : WithBot ℕ∞) = 1 := by
    rw [(isRegularLocalRing_iff R0).mp hreg, R0_ringKrullDim]
  have hsf1 : mR0.spanFinrank = 1 := by
    have : (mR0.spanFinrank : ℕ∞) = 1 := WithBot.coe_injective hsf
    exact_mod_cast this
  have hprin : mR0.IsPrincipal := ((Submodule.spanFinrank_eq_one_iff mR0).mp hsf1).1
  rcases hprin.principal with ⟨g, hSg⟩
  have hS : Ideal.span ({g} : Set R0) = mR0 := hSg.symm
  have hgm : g ∈ mR0 := hS ▸ Ideal.subset_span rfl
  have hg0 : PowerSeries.coeff 0 g.1 = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact (mem_mR0_iff g).mp hgm
  have ht7m : t7 ∈ Ideal.span ({g} : Set R0) := hS.symm ▸ t7_mem_mR0
  have ht8m : t8 ∈ Ideal.span ({g} : Set R0) :=
    hS.symm ▸ (by rw [mem_mR0_iff]; simp [t8, monS])
  rcases Ideal.mem_span_singleton.mp ht7m with ⟨a, ha⟩
  rcases Ideal.mem_span_singleton.mp ht8m with ⟨b, hb⟩
  have hmul7 : ∀ x : R0, PowerSeries.coeff 7 (g * x).1 =
      PowerSeries.coeff 7 g.1 * PowerSeries.coeff 0 x.1 := by
    intro x
    change PowerSeries.coeff 7 (g.1 * x.1) = _
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hg_low : ∀ k ∈ ({1, 2, 3, 4, 5, 6} : Set ℕ), PowerSeries.coeff k g.1 = 0 := by
      intro k hk; apply g.2 k; rw [inS_iff]; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    simp [hg0, hg_low 1 (by simp), hg_low 2 (by simp), hg_low 3 (by simp),
      hg_low 4 (by simp), hg_low 5 (by simp), hg_low 6 (by simp)]
  have hmul8 : ∀ x : R0, PowerSeries.coeff 8 (g * x).1 =
      PowerSeries.coeff 8 g.1 * PowerSeries.coeff 0 x.1 := by
    intro x
    change PowerSeries.coeff 8 (g.1 * x.1) = _
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hg_low : ∀ k ∈ ({1, 2, 3, 4, 5, 6} : Set ℕ), PowerSeries.coeff k g.1 = 0 := by
      intro k hk; apply g.2 k; rw [inS_iff]; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have hx1 : PowerSeries.coeff 1 x.1 = 0 := x.2 1 (by rw [inS_iff]; omega)
    simp [hg0, hx1, hg_low 1 (by simp), hg_low 2 (by simp), hg_low 3 (by simp),
      hg_low 4 (by simp), hg_low 5 (by simp), hg_low 6 (by simp)]
  have ha0 : PowerSeries.coeff 0 a.1 ≠ 0 := by
    have h1 : PowerSeries.coeff 7 (g * a).1 = 1 := by simp [← ha, t7, monS]
    rw [hmul7] at h1; exact right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
  have hg8 : PowerSeries.coeff 8 g.1 ≠ 0 := by
    have h1 : PowerSeries.coeff 8 (g * b).1 = 1 := by simp [← hb, t8, monS]
    rw [hmul8] at h1; exact left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
  have h0 : PowerSeries.coeff 8 (g * a).1 = 0 := by
    simp [← ha, t7, monS, PowerSeries.coeff_X_pow]
  rw [hmul8] at h0
  exact mul_ne_zero hg8 ha0 h0

private lemma R0_hasIsolatedSingularity : HasIsolatedSingularity R0 := by
  refine ⟨R0_not_regular, fun P hP hne => ?_⟩
  have hbot : P = ⊥ := (R0_prime_eq_bot_or_mR0 P hP).resolve_right hne
  have hisf : IsField (Localization.AtPrime P) := by
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx => ?_⟩
    rcases IsLocalization.mk'_surjective P.primeCompl x with ⟨⟨a, s⟩, rfl⟩
    have ha0 : a ≠ 0 := fun h => hx (by dsimp only; rw [h, IsLocalization.mk'_zero])
    have haS : a ∈ P.primeCompl := by
      change a ∉ P; rw [hbot, Ideal.mem_bot]; exact ha0
    refine ⟨IsLocalization.mk' (Localization.AtPrime P) s.1 ⟨a, haS⟩, ?_⟩
    exact IsLocalization.mk'_mul_mk'_eq_one' _ _ haS
  let _ : Field (Localization.AtPrime P) := hisf.toField
  exact inferInstance

/-! ### Section 3: The flat multiplicity-preserving graded deformation `J0` -/

private noncomputable def gRel0 (B : Type) [CommRing B] : MvPolynomial (Fin 4) B :=
  MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 3

private noncomputable def gRel1 (B : Type) [CommRing B] : MvPolynomial (Fin 4) B :=
  MvPolynomial.X 1 * MvPolynomial.X 3

private noncomputable def gRel2 (B : Type) [CommRing B] : MvPolynomial (Fin 4) B :=
  MvPolynomial.X 2 ^ 2

private noncomputable def gRel3 (B : Type) [CommRing B] (b : B) : MvPolynomial (Fin 4) B :=
  MvPolynomial.X 3 ^ 2 - MvPolynomial.C b * (MvPolynomial.X 2 * MvPolynomial.X 3)

private noncomputable def gRel4 (B : Type) [CommRing B] : MvPolynomial (Fin 4) B :=
  MvPolynomial.X 1 ^ 5 - MvPolynomial.X 0 ^ 4 * MvPolynomial.X 2

private noncomputable def defIdealB (B : Type) [CommRing B] (b : B) :
    Ideal (MvPolynomial (Fin 4) B) :=
  Ideal.span {gRel0 B, gRel1 B, gRel2 B, gRel3 B b, gRel4 B}

private noncomputable def J0 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ)) :=
  defIdealB (Polynomial ℂ) Polynomial.X

private lemma fiberIdeal_J0 {B : Type} [CommRing B] [Algebra ℂ B] (b : B) :
    fiberIdeal 4 J0 b = defIdealB B b := by
  unfold fiberIdeal J0 defIdealB
  rw [Ideal.map_span]
  congr 1
  simp [Set.image_insert_eq, gRel0, gRel1, gRel2, gRel3, gRel4]

private lemma gRel0_hom (B : Type) [CommRing B] : (gRel0 B).IsHomogeneous 2 :=
  ((MvPolynomial.isHomogeneous_X B (1 : Fin 4)).mul
    (MvPolynomial.isHomogeneous_X B (2 : Fin 4))).sub
  ((MvPolynomial.isHomogeneous_X B (0 : Fin 4)).mul
    (MvPolynomial.isHomogeneous_X B (3 : Fin 4)))

private lemma gRel1_hom (B : Type) [CommRing B] : (gRel1 B).IsHomogeneous 2 :=
  (MvPolynomial.isHomogeneous_X B (1 : Fin 4)).mul (MvPolynomial.isHomogeneous_X B (3 : Fin 4))

private lemma gRel2_hom (B : Type) [CommRing B] : (gRel2 B).IsHomogeneous 2 :=
  (MvPolynomial.isHomogeneous_X B (2 : Fin 4)).pow 2

private lemma gRel3_hom (B : Type) [CommRing B] (b : B) : (gRel3 B b).IsHomogeneous 2 := by
  have h1 : (MvPolynomial.X (3 : Fin 4) ^ 2 : MvPolynomial (Fin 4) B).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X B (3 : Fin 4)).pow 2
  have h2 :
      (MvPolynomial.C b * (MvPolynomial.X (2 : Fin 4) * MvPolynomial.X 3)).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 4) b).mul
      ((MvPolynomial.isHomogeneous_X B (2 : Fin 4)).mul
        (MvPolynomial.isHomogeneous_X B (3 : Fin 4)))
  exact h1.sub h2

private lemma gRel4_hom (B : Type) [CommRing B] : (gRel4 B).IsHomogeneous 5 :=
  ((MvPolynomial.isHomogeneous_X B (1 : Fin 4)).pow 5).sub
    (((MvPolynomial.isHomogeneous_X B (0 : Fin 4)).pow 4).mul
      (MvPolynomial.isHomogeneous_X B (2 : Fin 4)))

private lemma homComp_eq_zero {B : Type} [CommRing B] {e d : ℕ} {P : MvPolynomial (Fin 4) B}
    (hP : P.IsHomogeneous e) (hde : d ≠ e) :
    MvPolynomial.homogeneousComponent d P = 0 := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with h
  · refine by_contra fun hc => hde ?_
    have h1 : (Finsupp.weight (1 : Fin 4 → ℕ) m : ℕ) = e := hP hc
    have hw : (Finsupp.weight (1 : Fin 4 → ℕ) m : ℕ) = Finsupp.degree m := by
      change (Finsupp.sum m fun _ k => k • 1) = Finsupp.sum m fun _ k => k
      simp
    omega
  · rfl

private lemma defIdealB_isHomogeneous (B : Type) [CommRing B] (b : B) :
    IsHomogeneousIdeal 4 (defIdealB B b) := by
  have hgen : ∀ G ∈ ({gRel0 B, gRel1 B, gRel2 B, gRel3 B b, gRel4 B} :
      Set (MvPolynomial (Fin 4) B)), ∃ e, G.IsHomogeneous e := by
    intro G hG
    rcases hG with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, gRel0_hom B⟩
    · exact ⟨2, gRel1_hom B⟩
    · exact ⟨2, gRel2_hom B⟩
    · exact ⟨2, gRel3_hom B b⟩
    · exact ⟨5, gRel4_hom B⟩
  intro F hF
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · intro G hG d
    rcases hgen G hG with ⟨e, he⟩
    by_cases hde : d = e
    · subst hde; rw [MvPolynomial.homogeneousComponent_eq_self he]; exact Ideal.subset_span hG
    · rw [homComp_eq_zero he hde]
      exact (defIdealB B b).zero_mem
  · intro d; simp
  · intro x y _ _ hx hy d; rw [map_add]; exact (defIdealB B b).add_mem (hx d) (hy d)
  · intro H x _ hx d
    have hH : H = Finset.sum (Finset.range (H.totalDegree + 1))
        fun i => MvPolynomial.homogeneousComponent i H :=
      (MvPolynomial.sum_homogeneousComponent H).symm
    change MvPolynomial.homogeneousComponent d (H * x) ∈ defIdealB B b
    rw [hH, Finset.sum_mul, map_sum]
    refine (defIdealB B b).sum_mem fun i _ => ?_
    by_cases hid : i ≤ d
    · have hcomp : MvPolynomial.homogeneousComponent d
          (MvPolynomial.homogeneousComponent i H * x) =
          MvPolynomial.homogeneousComponent i H *
            MvPolynomial.homogeneousComponent (d - i) x := by
        have hxsum : x = Finset.sum (Finset.range (x.totalDegree + 1))
            fun j => MvPolynomial.homogeneousComponent j x :=
          (MvPolynomial.sum_homogeneousComponent x).symm
        conv_lhs => rw [hxsum, Finset.mul_sum, map_sum]
        by_cases hj : d - i < x.totalDegree + 1
        · rw [Finset.sum_eq_single (d - i)]
          · have hprod := (MvPolynomial.homogeneousComponent_isHomogeneous i H).mul
              (MvPolynomial.homogeneousComponent_isHomogeneous (d - i) x)
            have hij : i + (d - i) = d := by omega
            rw [hij] at hprod
            exact MvPolynomial.homogeneousComponent_eq_self hprod
          · intro j _ hjne
            have hprod := (MvPolynomial.homogeneousComponent_isHomogeneous i H).mul
              (MvPolynomial.homogeneousComponent_isHomogeneous j x)
            exact homComp_eq_zero hprod (by omega)
          · intro h; exact False.elim (h (Finset.mem_range.mpr hj))
        · have hzero : MvPolynomial.homogeneousComponent (d - i) x = 0 := by
            ext m; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
            split_ifs with hm
            · refine by_contra fun hc => ?_
              have hle : m.sum (fun _ e => e) ≤ x.totalDegree :=
                MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
              have hdm : m.sum (fun _ e => e) = d - i := hm
              omega
            · rfl
          rw [hzero, mul_zero]
          refine Finset.sum_eq_zero fun j hjr => ?_
          rw [Finset.mem_range] at hjr
          have hprod := (MvPolynomial.homogeneousComponent_isHomogeneous i H).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous j x)
          exact homComp_eq_zero hprod (by omega)
      rw [hcomp]
      exact (defIdealB B b).mul_mem_left _ (hx (d - i))
    · have hcomp : MvPolynomial.homogeneousComponent d
          (MvPolynomial.homogeneousComponent i H * x) = 0 := by
        have hxsum : x = Finset.sum (Finset.range (x.totalDegree + 1))
            fun j => MvPolynomial.homogeneousComponent j x :=
          (MvPolynomial.sum_homogeneousComponent x).symm
        rw [hxsum, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hprod := (MvPolynomial.homogeneousComponent_isHomogeneous i H).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous j x)
        exact homComp_eq_zero hprod (by omega)
      rw [hcomp]; exact (defIdealB B b).zero_mem

private inductive NMon : Type
  | x1pow (a0 : ℕ) (a1 : Fin 5)
  | x2 (a0 : ℕ)
  | x3 (a0 : ℕ)
  | x23

private instance instDecidableEqNMon : DecidableEq NMon
  | .x1pow a0 a1, .x1pow b0 b1 =>
      if h0 : a0 = b0 then
        if h1 : a1 = b1 then isTrue (by rw [h0, h1])
        else isFalse (fun h => by cases h; exact h1 rfl)
      else isFalse (fun h => by cases h; exact h0 rfl)
  | .x2 a0, .x2 b0 =>
      if h0 : a0 = b0 then isTrue (by rw [h0])
      else isFalse (fun h => by cases h; exact h0 rfl)
  | .x3 a0, .x3 b0 =>
      if h0 : a0 = b0 then isTrue (by rw [h0])
      else isFalse (fun h => by cases h; exact h0 rfl)
  | .x23, .x23 => isTrue rfl
  | .x1pow _ _, .x2 _ => isFalse NMon.noConfusion
  | .x1pow _ _, .x3 _ => isFalse NMon.noConfusion
  | .x1pow _ _, .x23 => isFalse NMon.noConfusion
  | .x2 _, .x1pow _ _ => isFalse NMon.noConfusion
  | .x2 _, .x3 _ => isFalse NMon.noConfusion
  | .x2 _, .x23 => isFalse NMon.noConfusion
  | .x3 _, .x1pow _ _ => isFalse NMon.noConfusion
  | .x3 _, .x2 _ => isFalse NMon.noConfusion
  | .x3 _, .x23 => isFalse NMon.noConfusion
  | .x23, .x1pow _ _ => isFalse NMon.noConfusion
  | .x23, .x2 _ => isFalse NMon.noConfusion
  | .x23, .x3 _ => isFalse NMon.noConfusion

private def NMon.deg : NMon → ℕ
  | .x1pow a0 a1 => a0 + a1.1
  | .x2 a0 => a0 + 1
  | .x3 a0 => a0 + 1
  | .x23 => 2

private noncomputable def NMon.toPoly (B : Type) [CommRing B] : NMon → MvPolynomial (Fin 4) B
  | .x1pow a0 a1 => MvPolynomial.X 0 ^ a0 * MvPolynomial.X 1 ^ a1.1
  | .x2 a0 => MvPolynomial.X 0 ^ a0 * MvPolynomial.X 2
  | .x3 a0 => MvPolynomial.X 0 ^ a0 * MvPolynomial.X 3
  | .x23 => MvPolynomial.X 2 * MvPolynomial.X 3

private lemma NMon.toPoly_hom (B : Type) [CommRing B] (u : NMon) :
    (u.toPoly B).IsHomogeneous u.deg := by
  cases u with
  | x1pow a0 a1 =>
    simpa [NMon.toPoly, NMon.deg] using ((MvPolynomial.isHomogeneous_X B (0 : Fin 4)).pow a0).mul
      ((MvPolynomial.isHomogeneous_X B (1 : Fin 4)).pow a1.1)
  | x2 a0 =>
    simpa [NMon.toPoly, NMon.deg] using
      ((MvPolynomial.isHomogeneous_X B (0 : Fin 4)).pow a0).mul
        (MvPolynomial.isHomogeneous_X B (2 : Fin 4))
  | x3 a0 =>
    simpa [NMon.toPoly, NMon.deg] using
      ((MvPolynomial.isHomogeneous_X B (0 : Fin 4)).pow a0).mul
        (MvPolynomial.isHomogeneous_X B (3 : Fin 4))
  | x23 =>
    exact (MvPolynomial.isHomogeneous_X B (2 : Fin 4)).mul
      (MvPolynomial.isHomogeneous_X B (3 : Fin 4))

private noncomputable def stepOp {B : Type} [CommRing B] (b : B) :
    Fin 4 → NMon → (NMon →₀ B)
  | 0, .x1pow a0 a1 => Finsupp.single (.x1pow (a0 + 1) a1) 1
  | 0, .x2 a0 => Finsupp.single (.x2 (a0 + 1)) 1
  | 0, .x3 a0 => Finsupp.single (.x3 (a0 + 1)) 1
  | 0, .x23 => 0
  | 1, .x1pow a0 a1 =>
      if h : a1.1 + 1 < 5 then Finsupp.single (.x1pow a0 ⟨a1.1 + 1, h⟩) 1
      else Finsupp.single (.x2 (a0 + 4)) 1
  | 1, .x2 a0 => Finsupp.single (.x3 (a0 + 1)) 1
  | 1, .x3 _ => 0
  | 1, .x23 => 0
  | 2, .x1pow a0 a1 =>
      if a1.1 = 0 then Finsupp.single (.x2 a0) 1
      else if a1.1 = 1 then Finsupp.single (.x3 (a0 + 1)) 1
      else 0
  | 2, .x2 _ => 0
  | 2, .x3 0 => Finsupp.single .x23 1
  | 2, .x3 (_ + 1) => 0
  | 2, .x23 => 0
  | 3, .x1pow a0 a1 =>
      if a1.1 = 0 then Finsupp.single (.x3 a0) 1 else 0
  | 3, .x2 0 => Finsupp.single .x23 1
  | 3, .x2 (_ + 1) => 0
  | 3, .x3 0 => Finsupp.single .x23 b
  | 3, .x3 (_ + 1) => 0
  | 3, .x23 => 0

private noncomputable def linOp {B : Type} [CommRing B] (b : B) (i : Fin 4) :
    Module.End B (NMon →₀ B) :=
  Finsupp.linearCombination B (stepOp b i)

private lemma linOp_single {B : Type} [CommRing B] (b : B) (i : Fin 4) (u : NMon) (r : B) :
    linOp b i (Finsupp.single u r) = r • stepOp b i u := by
  simp [linOp]

private lemma linOp_ext {B : Type} [CommRing B] {f g : Module.End B (NMon →₀ B)}
    (h : ∀ u : NMon, f (Finsupp.single u 1) = g (Finsupp.single u 1)) : f = g :=
  Finsupp.lhom_ext' fun u => LinearMap.ext_ring (h u)

private lemma linOp_comm {B : Type} [CommRing B] (b : B) (i j : Fin 4) :
    Commute (linOp b i) (linOp b j) := by
  change linOp b i * linOp b j = linOp b j * linOp b i
  refine linOp_ext fun u => ?_
  simp only [Module.End.mul_apply]
  fin_cases i <;> fin_cases j <;>
    (cases u with
    | x1pow a0 a1 =>
      rcases a0 with _ | a0 <;> fin_cases a1 <;>
        simp [linOp_single, stepOp, map_zero]
    | x2 a0 =>
      rcases a0 with _ | a0 <;> simp [linOp_single, stepOp, map_zero]
    | x3 a0 =>
      rcases a0 with _ | a0 <;> simp [linOp_single, stepOp, map_zero]
    | x23 => simp [linOp_single, stepOp, map_zero])

private noncomputable def monOp {B : Type} [CommRing B] (b : B) (m : Fin 4 →₀ ℕ) :
    Module.End B (NMon →₀ B) :=
  linOp b 0 ^ m 0 * linOp b 1 ^ m 1 * linOp b 2 ^ m 2 * linOp b 3 ^ m 3

private lemma monOp_zero {B : Type} [CommRing B] (b : B) : monOp b 0 = 1 := by
  simp [monOp]

private lemma monOp_add {B : Type} [CommRing B] (b : B) (m1 m2 : Fin 4 →₀ ℕ) :
    monOp b (m1 + m2) = monOp b m1 * monOp b m2 := by
  have c01 := linOp_comm b 0 1
  have c02 := linOp_comm b 0 2
  have c03 := linOp_comm b 0 3
  have c12 := linOp_comm b 1 2
  have c13 := linOp_comm b 1 3
  have c23 := linOp_comm b 2 3
  simp only [monOp, Finsupp.add_apply, pow_add]
  have h1 : linOp b 1 ^ m1 1 * linOp b 2 ^ m1 2 * linOp b 3 ^ m1 3 * linOp b 0 ^ m2 0 =
      linOp b 0 ^ m2 0 * (linOp b 1 ^ m1 1 * linOp b 2 ^ m1 2 * linOp b 3 ^ m1 3) :=
    ((((c01.symm.pow_left (m1 1)).pow_right (m2 0)).mul_left
      ((c02.symm.pow_left (m1 2)).pow_right (m2 0))).mul_left
      ((c03.symm.pow_left (m1 3)).pow_right (m2 0))).eq
  have h2 : linOp b 2 ^ m1 2 * linOp b 3 ^ m1 3 * linOp b 1 ^ m2 1 =
      linOp b 1 ^ m2 1 * (linOp b 2 ^ m1 2 * linOp b 3 ^ m1 3) :=
    (((c12.symm.pow_left (m1 2)).pow_right (m2 1)).mul_left
      ((c13.symm.pow_left (m1 3)).pow_right (m2 1))).eq
  have h3 : linOp b 3 ^ m1 3 * linOp b 2 ^ m2 2 = linOp b 2 ^ m2 2 * linOp b 3 ^ m1 3 :=
    ((c23.symm.pow_left (m1 3)).pow_right (m2 2)).eq
  calc
    linOp b 0 ^ m1 0 * linOp b 0 ^ m2 0 * (linOp b 1 ^ m1 1 * linOp b 1 ^ m2 1) *
        (linOp b 2 ^ m1 2 * linOp b 2 ^ m2 2) * (linOp b 3 ^ m1 3 * linOp b 3 ^ m2 3)
      = linOp b 0 ^ m1 0 * (linOp b 0 ^ m2 0 *
          (linOp b 1 ^ m1 1 * (linOp b 1 ^ m2 1 *
            (linOp b 2 ^ m1 2 * (linOp b 2 ^ m2 2 * linOp b 3 ^ m1 3))))) *
          linOp b 3 ^ m2 3 := by simp only [mul_assoc]
    _ = linOp b 0 ^ m1 0 * (linOp b 0 ^ m2 0 *
          (linOp b 1 ^ m1 1 * ((linOp b 2 ^ m1 2 * linOp b 3 ^ m1 3) * linOp b 1 ^ m2 1 *
            linOp b 2 ^ m2 2))) * linOp b 3 ^ m2 3 := by
        rw [← h3]
        have : linOp b 1 ^ m2 1 * (linOp b 2 ^ m1 2 * (linOp b 3 ^ m1 3 * linOp b 2 ^ m2 2)) =
            linOp b 1 ^ m2 1 * (linOp b 2 ^ m1 2 * linOp b 3 ^ m1 3) * linOp b 2 ^ m2 2 := by
          simp only [mul_assoc]
        rw [this, ← h2]
    _ = (linOp b 0 ^ m1 0 * linOp b 1 ^ m1 1 * linOp b 2 ^ m1 2 * linOp b 3 ^ m1 3) *
          (linOp b 0 ^ m2 0 * linOp b 1 ^ m2 1 * linOp b 2 ^ m2 2 * linOp b 3 ^ m2 3) := by
        have : linOp b 0 ^ m2 0 * (linOp b 1 ^ m1 1 *
            (linOp b 2 ^ m1 2 * linOp b 3 ^ m1 3 * linOp b 1 ^ m2 1 * linOp b 2 ^ m2 2)) =
            (linOp b 0 ^ m2 0 * (linOp b 1 ^ m1 1 * linOp b 2 ^ m1 2 * linOp b 3 ^ m1 3)) *
              (linOp b 1 ^ m2 1 * linOp b 2 ^ m2 2) := by
          simp only [mul_assoc]
        rw [this, ← h1]; simp only [mul_assoc]

private noncomputable def polyOpFun {B : Type} [CommRing B] (b : B)
    (F : MvPolynomial (Fin 4) B) : Module.End B (NMon →₀ B) :=
  Finset.sum F.support fun m => MvPolynomial.coeff m F • monOp b m

private lemma polyOpFun_add {B : Type} [CommRing B] (b : B)
    (F G : MvPolynomial (Fin 4) B) :
    polyOpFun b (F + G) = polyOpFun b F + polyOpFun b G := by
  classical
  let S := F.support ∪ G.support
  have h1 : polyOpFun b (F + G) = Finset.sum S fun m => MvPolynomial.coeff m (F + G) • monOp b m :=
    Finset.sum_subset MvPolynomial.support_add fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
  have h2 : polyOpFun b F = Finset.sum S fun m => MvPolynomial.coeff m F • monOp b m :=
    Finset.sum_subset Finset.subset_union_left fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
  have h3 : polyOpFun b G = Finset.sum S fun m => MvPolynomial.coeff m G • monOp b m :=
    Finset.sum_subset Finset.subset_union_right fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_add, add_smul]

private lemma polyOpFun_monomial {B : Type} [CommRing B] (b : B)
    (m : Fin 4 →₀ ℕ) (r : B) :
    polyOpFun b (MvPolynomial.monomial m r) = r • monOp b m := by
  classical
  unfold polyOpFun
  rw [Finset.sum_subset MvPolynomial.support_monomial_subset]
  · simp [MvPolynomial.coeff_monomial]
  · intro k _ hk; rw [MvPolynomial.notMem_support_iff.mp hk, zero_smul]

private noncomputable def polyOp {B : Type} [CommRing B] (b : B) :
    MvPolynomial (Fin 4) B →ₐ[B] Module.End B (NMon →₀ B) where
  toFun := polyOpFun b
  map_one' := by
    change polyOpFun b (MvPolynomial.monomial 0 1) = 1
    rw [polyOpFun_monomial, one_smul, monOp_zero]
  map_zero' := by simp [polyOpFun]
  map_add' := polyOpFun_add b
  map_mul' F G := by
    refine MvPolynomial.induction_on' F ?_ ?_
    · intro m1 r1
      refine MvPolynomial.induction_on' G ?_ ?_
      · intro m2 r2
        rw [MvPolynomial.monomial_mul, polyOpFun_monomial, polyOpFun_monomial, polyOpFun_monomial,
          monOp_add, smul_mul_smul_comm, mul_smul]
      · intro p q hp hq
        rw [mul_add, polyOpFun_add, polyOpFun_add, mul_add, hp, hq]
    · intro p q hp hq
      rw [add_mul, polyOpFun_add, polyOpFun_add, add_mul, hp, hq]
  commutes' r := by
    change polyOpFun b (MvPolynomial.monomial 0 r) = _
    rw [polyOpFun_monomial, monOp_zero, Algebra.algebraMap_eq_smul_one]

private lemma polyOp_X {B : Type} [CommRing B] (b : B) (i : Fin 4) :
    polyOp b (MvPolynomial.X i) = linOp b i := by
  change polyOpFun b (MvPolynomial.monomial (Finsupp.single i 1) 1) = _
  rw [polyOpFun_monomial, one_smul]
  fin_cases i <;> simp [monOp]

private lemma linOp_rel0 {B : Type} [CommRing B] (b : B) :
    linOp b 1 * linOp b 2 = linOp b 0 * linOp b 3 := by
  refine linOp_ext fun u => ?_
  cases u with
  | x1pow a0 a1 =>
    have ha : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 4 := by fin_cases a1 <;> simp
    rcases a0 with _ | a0 <;> rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      simp [linOp_single, stepOp]
  | x2 a0 => rcases a0 with _ | a0 <;> simp [linOp_single, stepOp]
  | x3 a0 => rcases a0 with _ | a0 <;> simp [linOp_single, stepOp]
  | x23 => simp [linOp_single, stepOp]

private lemma linOp_rel1 {B : Type} [CommRing B] (b : B) : linOp b 1 * linOp b 3 = 0 := by
  refine linOp_ext fun u => ?_
  cases u with
  | x1pow a0 a1 =>
    have ha : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 4 := by fin_cases a1 <;> simp
    rcases a0 with _ | a0 <;> rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      simp [linOp_single, stepOp]
  | x2 a0 => rcases a0 with _ | a0 <;> simp [linOp_single, stepOp]
  | x3 a0 => rcases a0 with _ | a0 <;> simp [linOp_single, stepOp]
  | x23 => simp [linOp_single, stepOp]

private lemma linOp_rel2 {B : Type} [CommRing B] (b : B) : linOp b 2 * linOp b 2 = 0 := by
  refine linOp_ext fun u => ?_
  cases u with
  | x1pow a0 a1 =>
    have ha : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 4 := by fin_cases a1 <;> simp
    rcases a0 with _ | a0 <;> rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      simp [linOp_single, stepOp]
  | x2 a0 => rcases a0 with _ | a0 <;> simp [linOp_single, stepOp]
  | x3 a0 => rcases a0 with _ | a0 <;> simp [linOp_single, stepOp]
  | x23 => simp [linOp_single, stepOp]

private lemma linOp_rel3 {B : Type} [CommRing B] (b : B) :
    linOp b 3 * linOp b 3 = b • (linOp b 2 * linOp b 3) := by
  refine linOp_ext fun u => ?_
  cases u with
  | x1pow a0 a1 =>
    have ha : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 4 := by fin_cases a1 <;> simp
    rcases a0 with _ | a0 <;> rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      simp [linOp_single, stepOp]
  | x2 a0 => rcases a0 with _ | a0 <;> simp [linOp_single, stepOp]
  | x3 a0 => rcases a0 with _ | a0 <;> simp [linOp_single, stepOp]
  | x23 => simp [linOp_single, stepOp]

private lemma linOp_rel4 {B : Type} [CommRing B] (b : B) :
    linOp b 1 ^ 5 = linOp b 0 ^ 4 * linOp b 2 := by
  refine linOp_ext fun u => ?_
  have h5 : ∀ x : NMon →₀ B, (linOp b 1 ^ 5) x =
      linOp b 1 (linOp b 1 (linOp b 1 (linOp b 1 (linOp b 1 x)))) := fun x => by
    simp [pow_succ, Module.End.mul_apply]
  have h4 : ∀ x : NMon →₀ B, (linOp b 0 ^ 4 * linOp b 2) x =
      linOp b 0 (linOp b 0 (linOp b 0 (linOp b 0 (linOp b 2 x)))) := fun x => by
    simp [pow_succ, Module.End.mul_apply]
  rw [h5, h4]
  cases u with
  | x1pow a0 a1 =>
    have ha : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 4 := by fin_cases a1 <;> simp
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      simp [linOp_single, stepOp, Nat.add_assoc]
  | x2 a0 => simp [linOp_single, stepOp]
  | x3 a0 => rcases a0 with _ | a0 <;> simp [linOp_single, stepOp]
  | x23 => simp [linOp_single, stepOp]

private lemma polyOp_defIdealB_eq_zero {B : Type} [CommRing B] (b : B)
    {F : MvPolynomial (Fin 4) B} (hF : F ∈ defIdealB B b) : polyOp b F = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun H x _ hx => by change polyOp b (H * x) = 0; rw [map_mul, hx, mul_zero]) hF
  intro G hG
  rcases hG with rfl | rfl | rfl | rfl | rfl
  · simp [gRel0, polyOp_X, linOp_rel0]
  · simp [gRel1, polyOp_X, linOp_rel1]
  · simp [gRel2, pow_two, polyOp_X, linOp_rel2]
  · rw [gRel3, pow_two, map_sub, map_mul, map_mul, map_mul, polyOp_X, polyOp_X]
    rw [show polyOp b (MvPolynomial.C b) = algebraMap B _ b from (polyOp b).commutes b,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, linOp_rel3, sub_self]
  · simp [gRel4, polyOp_X, linOp_rel4]

private noncomputable def evalModel {B : Type} [CommRing B] (b : B) :
    MvPolynomial (Fin 4) B →ₗ[B] (NMon →₀ B) where
  toFun F := polyOp b F (Finsupp.single (.x1pow 0 0) 1)
  map_add' F G := by simp
  map_smul' r F := by simp

private lemma evalModel_toPoly {B : Type} [CommRing B] (b : B) (u : NMon) :
    evalModel b (u.toPoly B) = Finsupp.single u 1 := by
  have h0pow : ∀ (k a0 : ℕ) (a1 : Fin 5),
      (linOp b 0 ^ k) (Finsupp.single (.x1pow a0 a1) 1) =
        Finsupp.single (.x1pow (a0 + k) a1) 1 := by
    intro k
    induction k with
    | zero => intro a0 a1; simp
    | succ k ih =>
      intro a0 a1
      rw [pow_succ', Module.End.mul_apply, ih, linOp_single, one_smul]
      simp [stepOp, Nat.add_assoc]
  have h0x2 : ∀ k : ℕ, (linOp b 0 ^ k) (Finsupp.single (.x2 0) 1) = Finsupp.single (.x2 k) 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, linOp_single]; simp [stepOp]
  have h0x3 : ∀ k : ℕ, (linOp b 0 ^ k) (Finsupp.single (.x3 0) 1) = Finsupp.single (.x3 k) 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, linOp_single]; simp [stepOp]
  cases u with
  | x1pow a0 a1 =>
    simp only [evalModel, NMon.toPoly, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_pow,
      polyOp_X, Module.End.mul_apply]
    have h1 : (linOp b 1 ^ a1.1) (Finsupp.single (.x1pow 0 0) 1) =
        Finsupp.single (.x1pow 0 a1) 1 := by
      fin_cases a1 <;> simp [pow_succ, linOp_single, stepOp]
    rw [h1, h0pow]; simp
  | x2 a0 =>
    simp only [evalModel, NMon.toPoly, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_pow,
      polyOp_X, Module.End.mul_apply]
    rw [linOp_single, one_smul]; simp only [stepOp]; exact h0x2 a0
  | x3 a0 =>
    simp only [evalModel, NMon.toPoly, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_pow,
      polyOp_X, Module.End.mul_apply]
    rw [linOp_single, one_smul]; simp only [stepOp]; exact h0x3 a0
  | x23 =>
    simp [evalModel, NMon.toPoly, polyOp_X, linOp_single, stepOp]

private noncomputable def realizeModel {B : Type} [CommRing B] :
    (NMon →₀ B) →ₗ[B] MvPolynomial (Fin 4) B :=
  Finsupp.linearCombination B (NMon.toPoly B)

private lemma mul_X_sub_stepOp_mem {B : Type} [CommRing B] (b : B) (i : Fin 4) (u : NMon) :
    MvPolynomial.X i * u.toPoly B - realizeModel (stepOp b i u) ∈ defIdealB B b := by
  have hg0 : gRel0 B ∈ defIdealB B b := Ideal.subset_span (by simp)
  have hg1 : gRel1 B ∈ defIdealB B b := Ideal.subset_span (by simp)
  have hg2 : gRel2 B ∈ defIdealB B b := Ideal.subset_span (by simp)
  have hg3 : gRel3 B b ∈ defIdealB B b := Ideal.subset_span (by simp)
  have hg4 : gRel4 B ∈ defIdealB B b := Ideal.subset_span (by simp)
  have hx023 : MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.X 3) ∈ defIdealB B b := by
    have : (MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.X 3) : MvPolynomial (Fin 4) B) =
        MvPolynomial.X 1 * gRel2 B - MvPolynomial.X 2 * gRel0 B := by
      simp only [gRel0, gRel2]; ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hg2) (Ideal.mul_mem_left _ _ hg0)
  have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hic with rfl | rfl | rfl | rfl
  · cases u with
    | x1pow a0 a1 =>
      have : MvPolynomial.X 0 * (NMon.x1pow a0 a1).toPoly B -
          realizeModel (stepOp b 0 (.x1pow a0 a1)) = 0 := by
        simp [NMon.toPoly, stepOp, realizeModel]; ring
      rw [this]; exact Ideal.zero_mem _
    | x2 a0 =>
      have : MvPolynomial.X 0 * (NMon.x2 a0).toPoly B - realizeModel (stepOp b 0 (.x2 a0)) = 0 := by
        simp [NMon.toPoly, stepOp, realizeModel]; ring
      rw [this]; exact Ideal.zero_mem _
    | x3 a0 =>
      have : MvPolynomial.X 0 * (NMon.x3 a0).toPoly B - realizeModel (stepOp b 0 (.x3 a0)) = 0 := by
        simp [NMon.toPoly, stepOp, realizeModel]; ring
      rw [this]; exact Ideal.zero_mem _
    | x23 => simpa [NMon.toPoly, stepOp, realizeModel] using hx023
  · cases u with
    | x1pow a0 a1 =>
      have ha : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 4 := by fin_cases a1 <;> simp
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · have : MvPolynomial.X 1 * (NMon.x1pow a0 0).toPoly B -
            realizeModel (stepOp b 1 (.x1pow a0 0)) = 0 := by
          simp [NMon.toPoly, stepOp, realizeModel]; ring
        rw [this]; exact Ideal.zero_mem _
      · have : MvPolynomial.X 1 * (NMon.x1pow a0 1).toPoly B -
            realizeModel (stepOp b 1 (.x1pow a0 1)) = 0 := by
          simp [NMon.toPoly, stepOp, realizeModel]; ring
        rw [this]; exact Ideal.zero_mem _
      · have : MvPolynomial.X 1 * (NMon.x1pow a0 2).toPoly B -
            realizeModel (stepOp b 1 (.x1pow a0 2)) = 0 := by
          simp [NMon.toPoly, stepOp, realizeModel]; ring
        rw [this]; exact Ideal.zero_mem _
      · have : MvPolynomial.X 1 * (NMon.x1pow a0 3).toPoly B -
            realizeModel (stepOp b 1 (.x1pow a0 3)) = 0 := by
          simp [NMon.toPoly, stepOp, realizeModel]; ring
        rw [this]; exact Ideal.zero_mem _
      · have : MvPolynomial.X 1 * (NMon.x1pow a0 4).toPoly B -
            realizeModel (stepOp b 1 (.x1pow a0 4)) = MvPolynomial.X 0 ^ a0 * gRel4 B := by
          simp [NMon.toPoly, stepOp, realizeModel, gRel4]; ring
        rw [this]; exact Ideal.mul_mem_left _ _ hg4
    | x2 a0 =>
      have : MvPolynomial.X 1 * (NMon.x2 a0).toPoly B - realizeModel (stepOp b 1 (.x2 a0)) =
          MvPolynomial.X 0 ^ a0 * gRel0 B := by
        simp [NMon.toPoly, stepOp, realizeModel, gRel0]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ hg0
    | x3 a0 =>
      have : MvPolynomial.X 1 * (NMon.x3 a0).toPoly B - realizeModel (stepOp b 1 (.x3 a0)) =
          MvPolynomial.X 0 ^ a0 * gRel1 B := by
        simp [NMon.toPoly, stepOp, realizeModel, gRel1]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ hg1
    | x23 =>
      have : MvPolynomial.X 1 * NMon.x23.toPoly B - realizeModel (stepOp b 1 .x23) =
          MvPolynomial.X 2 * gRel1 B := by
        simp [NMon.toPoly, stepOp, realizeModel, gRel1]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ hg1
  · cases u with
    | x1pow a0 a1 =>
      have ha : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 4 := by fin_cases a1 <;> simp
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · have : MvPolynomial.X 2 * (NMon.x1pow a0 0).toPoly B -
            realizeModel (stepOp b 2 (.x1pow a0 0)) = 0 := by
          simp [NMon.toPoly, stepOp, realizeModel]; ring
        rw [this]; exact Ideal.zero_mem _
      · have : MvPolynomial.X 2 * (NMon.x1pow a0 1).toPoly B -
            realizeModel (stepOp b 2 (.x1pow a0 1)) = MvPolynomial.X 0 ^ a0 * gRel0 B := by
          simp [NMon.toPoly, stepOp, realizeModel, gRel0]; ring
        rw [this]; exact Ideal.mul_mem_left _ _ hg0
      · have : MvPolynomial.X 2 * (NMon.x1pow a0 2).toPoly B -
            realizeModel (stepOp b 2 (.x1pow a0 2)) =
            MvPolynomial.X 0 ^ a0 * MvPolynomial.X 1 * gRel0 B +
              MvPolynomial.X 0 ^ (a0 + 1) * gRel1 B := by
          simp [NMon.toPoly, stepOp, realizeModel, gRel0, gRel1]; ring
        rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hg0) (Ideal.mul_mem_left _ _ hg1)
      · have : MvPolynomial.X 2 * (NMon.x1pow a0 3).toPoly B -
            realizeModel (stepOp b 2 (.x1pow a0 3)) =
            MvPolynomial.X 0 ^ a0 * MvPolynomial.X 1 ^ 2 * gRel0 B +
              MvPolynomial.X 0 ^ (a0 + 1) * MvPolynomial.X 1 * gRel1 B := by
          simp [NMon.toPoly, stepOp, realizeModel, gRel0, gRel1]; ring
        rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hg0) (Ideal.mul_mem_left _ _ hg1)
      · have : MvPolynomial.X 2 * (NMon.x1pow a0 4).toPoly B -
            realizeModel (stepOp b 2 (.x1pow a0 4)) =
            MvPolynomial.X 0 ^ a0 * MvPolynomial.X 1 ^ 3 * gRel0 B +
              MvPolynomial.X 0 ^ (a0 + 1) * MvPolynomial.X 1 ^ 2 * gRel1 B := by
          simp [NMon.toPoly, stepOp, realizeModel, gRel0, gRel1]; ring
        rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hg0) (Ideal.mul_mem_left _ _ hg1)
    | x2 a0 =>
      have : MvPolynomial.X 2 * (NMon.x2 a0).toPoly B - realizeModel (stepOp b 2 (.x2 a0)) =
          MvPolynomial.X 0 ^ a0 * gRel2 B := by
        simp [NMon.toPoly, stepOp, realizeModel, gRel2]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ hg2
    | x3 a0 =>
      rcases a0 with _ | a0
      · have : MvPolynomial.X 2 * (NMon.x3 0).toPoly B - realizeModel (stepOp b 2 (.x3 0)) = 0 := by
          simp [NMon.toPoly, stepOp, realizeModel]
        rw [this]; exact Ideal.zero_mem _
      · have : MvPolynomial.X 2 * (NMon.x3 (a0 + 1)).toPoly B -
            realizeModel (stepOp b 2 (.x3 (a0 + 1))) =
            MvPolynomial.X 0 ^ a0 * (MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.X 3)) := by
          simp [NMon.toPoly, stepOp, realizeModel]; ring
        rw [this]; exact Ideal.mul_mem_left _ _ hx023
    | x23 =>
      have : MvPolynomial.X 2 * NMon.x23.toPoly B - realizeModel (stepOp b 2 .x23) =
          MvPolynomial.X 3 * gRel2 B := by
        simp [NMon.toPoly, stepOp, realizeModel, gRel2]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ hg2
  · cases u with
    | x1pow a0 a1 =>
      have ha : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 4 := by fin_cases a1 <;> simp
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · have : MvPolynomial.X 3 * (NMon.x1pow a0 0).toPoly B -
            realizeModel (stepOp b 3 (.x1pow a0 0)) = 0 := by
          simp [NMon.toPoly, stepOp, realizeModel]; ring
        rw [this]; exact Ideal.zero_mem _
      · have : MvPolynomial.X 3 * (NMon.x1pow a0 1).toPoly B -
            realizeModel (stepOp b 3 (.x1pow a0 1)) = MvPolynomial.X 0 ^ a0 * gRel1 B := by
          simp [NMon.toPoly, stepOp, realizeModel, gRel1]; ring
        rw [this]; exact Ideal.mul_mem_left _ _ hg1
      · have : MvPolynomial.X 3 * (NMon.x1pow a0 2).toPoly B -
            realizeModel (stepOp b 3 (.x1pow a0 2)) =
            MvPolynomial.X 0 ^ a0 * MvPolynomial.X 1 * gRel1 B := by
          simp [NMon.toPoly, stepOp, realizeModel, gRel1]; ring
        rw [this]; exact Ideal.mul_mem_left _ _ hg1
      · have : MvPolynomial.X 3 * (NMon.x1pow a0 3).toPoly B -
            realizeModel (stepOp b 3 (.x1pow a0 3)) =
            MvPolynomial.X 0 ^ a0 * MvPolynomial.X 1 ^ 2 * gRel1 B := by
          simp [NMon.toPoly, stepOp, realizeModel, gRel1]; ring
        rw [this]; exact Ideal.mul_mem_left _ _ hg1
      · have : MvPolynomial.X 3 * (NMon.x1pow a0 4).toPoly B -
            realizeModel (stepOp b 3 (.x1pow a0 4)) =
            MvPolynomial.X 0 ^ a0 * MvPolynomial.X 1 ^ 3 * gRel1 B := by
          simp [NMon.toPoly, stepOp, realizeModel, gRel1]; ring
        rw [this]; exact Ideal.mul_mem_left _ _ hg1
    | x2 a0 =>
      rcases a0 with _ | a0
      · have : MvPolynomial.X 3 * (NMon.x2 0).toPoly B - realizeModel (stepOp b 3 (.x2 0)) = 0 := by
          simp [NMon.toPoly, stepOp, realizeModel]; ring
        rw [this]; exact Ideal.zero_mem _
      · have : MvPolynomial.X 3 * (NMon.x2 (a0 + 1)).toPoly B -
            realizeModel (stepOp b 3 (.x2 (a0 + 1))) =
            MvPolynomial.X 0 ^ a0 * (MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.X 3)) := by
          simp [NMon.toPoly, stepOp, realizeModel]; ring
        rw [this]; exact Ideal.mul_mem_left _ _ hx023
    | x3 a0 =>
      rcases a0 with _ | a0
      · have : MvPolynomial.X 3 * (NMon.x3 0).toPoly B - realizeModel (stepOp b 3 (.x3 0)) =
            gRel3 B b := by
          simp [NMon.toPoly, stepOp, realizeModel, gRel3, MvPolynomial.smul_eq_C_mul]; ring
        rw [this]; exact hg3
      · have : MvPolynomial.X 3 * (NMon.x3 (a0 + 1)).toPoly B -
            realizeModel (stepOp b 3 (.x3 (a0 + 1))) =
            MvPolynomial.X 0 ^ (a0 + 1) * gRel3 B b +
              MvPolynomial.C b * MvPolynomial.X 0 ^ a0 *
                (MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.X 3)) := by
          simp [NMon.toPoly, stepOp, realizeModel, gRel3]; ring
        rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hg3) (Ideal.mul_mem_left _ _ hx023)
    | x23 =>
      have : MvPolynomial.X 3 * NMon.x23.toPoly B - realizeModel (stepOp b 3 .x23) =
          MvPolynomial.X 2 * gRel3 B b + MvPolynomial.C b * MvPolynomial.X 3 * gRel2 B := by
        simp [NMon.toPoly, stepOp, realizeModel, gRel2, gRel3]; ring
      rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hg3) (Ideal.mul_mem_left _ _ hg2)

private lemma sub_realize_evalModel_mem {B : Type} [CommRing B] (b : B)
    (F : MvPolynomial (Fin 4) B) :
    F - realizeModel (evalModel b F) ∈ defIdealB B b := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    have : MvPolynomial.C r - realizeModel (evalModel b (MvPolynomial.C r)) = 0 := by
      change MvPolynomial.C r - realizeModel (polyOp b (algebraMap B _ r)
        (Finsupp.single (.x1pow 0 0) 1)) = 0
      simp [realizeModel, NMon.toPoly, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul]
    rw [this]; exact Ideal.zero_mem _
  | add p q hp hq =>
    have : p + q - realizeModel (evalModel b (p + q)) =
        (p - realizeModel (evalModel b p)) + (q - realizeModel (evalModel b q)) := by
      simp only [map_add]; ring
    rw [this]; exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hcomm : p * MvPolynomial.X i - realizeModel (evalModel b (p * MvPolynomial.X i)) =
        MvPolynomial.X i * (p - realizeModel (evalModel b p)) +
        (MvPolynomial.X i * realizeModel (evalModel b p) -
          realizeModel (linOp b i (evalModel b p))) := by
      rw [show evalModel b (p * MvPolynomial.X i) =
        linOp b i (evalModel b p) from by
          change polyOp b (p * MvPolynomial.X i) _ = _
          rw [map_mul]
          rw [polyOp_X]
          have hcm : polyOp b p * linOp b i = linOp b i * polyOp b p := by
            change (Finset.sum p.support fun m => MvPolynomial.coeff m p • monOp b m) *
                linOp b i =
              linOp b i * (Finset.sum p.support fun m => MvPolynomial.coeff m p • monOp b m)
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [smul_mul_assoc, mul_smul_comm]
            congr 1
            exact ((((linOp_comm b 0 i).pow_left (m 0)).mul_left
              ((linOp_comm b 1 i).pow_left (m 1))).mul_left
              ((linOp_comm b 2 i).pow_left (m 2))).mul_left
              ((linOp_comm b 3 i).pow_left (m 3))
          rw [hcm]; rfl]
      ring
    rw [hcomm]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp) ?_
    refine Finsupp.induction (evalModel b p) (by simp) ?_
    intro u r w _ _ hw
    simp only [map_add, mul_add]
    have : MvPolynomial.X i * realizeModel (Finsupp.single u r) +
        MvPolynomial.X i * realizeModel w -
        (realizeModel (linOp b i (Finsupp.single u r)) + realizeModel (linOp b i w)) =
        MvPolynomial.C r * (MvPolynomial.X i * u.toPoly B - realizeModel (stepOp b i u)) +
        (MvPolynomial.X i * realizeModel w - realizeModel (linOp b i w)) := by
      simp only [realizeModel, linOp_single, map_smul, Finsupp.linearCombination_single,
        MvPolynomial.smul_eq_C_mul]
      ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mul_X_sub_stepOp_mem b i u)) hw

private lemma mem_defIdealB_iff {B : Type} [CommRing B] (b : B) (F : MvPolynomial (Fin 4) B) :
    F ∈ defIdealB B b ↔ evalModel b F = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · change polyOp b F _ = 0
    rw [polyOp_defIdealB_eq_zero b h]; rfl
  · have := sub_realize_evalModel_mem b F
    rwa [h, map_zero, sub_zero] at this

private lemma evalModel_deg_support {B : Type} [CommRing B] (b : B) {d : ℕ}
    {F : MvPolynomial (Fin 4) B} (hF : F.IsHomogeneous d) (u : NMon)
    (hu : evalModel b F u ≠ 0) : u.deg = d := by
  have hstep : ∀ (i : Fin 4) (v w : NMon), stepOp b i v w ≠ 0 → w.deg = v.deg + 1 := by
    intro i v w hne
    have hsgl : ∀ (z : NMon) (r : B), (Finsupp.single z r) w ≠ 0 → z.deg = v.deg + 1 →
        w.deg = v.deg + 1 := fun z r h hz => by
      rw [Finsupp.single_apply] at h; split_ifs at h with heq
      · exact heq ▸ hz
      · exact False.elim (h rfl)
    have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hic with rfl | rfl | rfl | rfl <;>
      (cases v with
      | x1pow a0 a1 =>
        have ha : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 4 := by fin_cases a1 <;> simp
        rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [stepOp] at hne
           first
           | (exact False.elim (hne rfl))
           | (exact hsgl _ _ hne (by simp only [NMon.deg]; omega)))
      | x2 a0 =>
        rcases a0 with _ | a0 <;>
          (dsimp only [stepOp] at hne
           first
           | (exact False.elim (hne rfl))
           | (exact hsgl _ _ hne rfl))
      | x3 a0 =>
        rcases a0 with _ | a0 <;>
          (dsimp only [stepOp] at hne
           first
           | (exact False.elim (hne rfl))
           | (exact hsgl _ _ hne rfl))
      | x23 => simp [stepOp] at hne)
  have hlin : ∀ (i : Fin 4) (e : ℕ) (x : NMon →₀ B),
      (∀ v, x v ≠ 0 → v.deg = e) → ∀ w, linOp b i x w ≠ 0 → w.deg = e + 1 := by
    intro i e x hx w hw
    change (x.sum fun v r => r • stepOp b i v) w ≠ 0 at hw
    rw [Finsupp.sum_apply] at hw
    rcases Finset.exists_ne_zero_of_sum_ne_zero hw with ⟨v, hv, hvw⟩
    rw [Finsupp.mem_support_iff] at hv
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hvw
    rw [hstep i v w (right_ne_zero_of_mul hvw), hx v hv]
  have hpow : ∀ (i : Fin 4) (k e : ℕ) (x : NMon →₀ B),
      (∀ v, x v ≠ 0 → v.deg = e) → ∀ w, (linOp b i ^ k) x w ≠ 0 → w.deg = e + k := by
    intro i k
    induction k with
    | zero => intro e x hx w hw; simpa using hx w hw
    | succ k ih =>
      intro e x hx w hw
      rw [pow_succ', Module.End.mul_apply] at hw
      have := hlin i (e + k) ((linOp b i ^ k) x) (ih e x hx) w hw
      omega
  change (Finset.sum F.support fun m => MvPolynomial.coeff m F • monOp b m)
      (Finsupp.single (.x1pow 0 0) 1) u ≠ 0 at hu
  rw [LinearMap.sum_apply,
    show (Finset.sum F.support fun m =>
      (MvPolynomial.coeff m F • monOp b m) (Finsupp.single (.x1pow 0 0) 1)) u =
      Finset.sum F.support fun m =>
        ((MvPolynomial.coeff m F • monOp b m) (Finsupp.single (.x1pow 0 0) 1)) u from
      map_sum (Finsupp.lapply u : (NMon →₀ B) →ₗ[B] B) _ _] at hu
  rcases Finset.exists_ne_zero_of_sum_ne_zero hu with ⟨m, hm, hmu⟩
  simp only [LinearMap.smul_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hmu
  rw [MvPolynomial.mem_support_iff] at hm
  have hmd : (m.weight 1 : ℕ) = d := hF hm
  have hmdeg : m 0 + m 1 + m 2 + m 3 = d := by
    have hw : (Finsupp.weight (1 : Fin 4 → ℕ) m : ℕ) = m 0 + m 1 + m 2 + m 3 := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four, Nat.add_assoc]
    omega
  have h0 : ∀ v, (Finsupp.single (NMon.x1pow 0 0) (1 : B)) v ≠ 0 → v.deg = 0 := by
    intro v hv; rw [Finsupp.single_apply] at hv; split_ifs at hv with h
    · subst h; rfl
    · exact False.elim (hv rfl)
  have h3 := hpow 3 (m 3) 0 _ h0
  have h2 := hpow 2 (m 2) (0 + m 3) _ h3
  have h1 := hpow 1 (m 1) (0 + m 3 + m 2) _ h2
  have h0' := hpow 0 (m 0) (0 + m 3 + m 2 + m 1) _ h1 u (by
    simpa [monOp, mul_assoc] using right_ne_zero_of_mul hmu)
  omega

private lemma J0_flat :
    Module.Flat (Polynomial ℂ) (MvPolynomial (Fin 4) (Polynomial ℂ) ⧸ J0) := by
  let P := Polynomial ℂ
  let mkJ := Ideal.Quotient.mk J0
  let v : NMon → (MvPolynomial (Fin 4) P ⧸ J0) := fun u => mkJ (u.toPoly P)
  have hli : LinearIndependent P v := by
    rw [linearIndependent_iff]
    intro l hl
    have hmem : realizeModel l ∈ defIdealB P Polynomial.X := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have heq : mkJ (realizeModel l) = (Finsupp.linearCombination P v) l := by
        refine Finsupp.induction l (by simp) fun u r w _ _ hw => ?_
        rw [map_add, map_add, hw]
        have hs : mkJ (realizeModel (Finsupp.single u r)) = r • v u := by
          simp only [realizeModel, Finsupp.linearCombination_single]; rfl
        rw [hs, map_add, Finsupp.linearCombination_single]
      exact heq.trans hl
    have hev : evalModel Polynomial.X (realizeModel l) = 0 :=
      (mem_defIdealB_iff Polynomial.X _).mp hmem
    have hid : evalModel Polynomial.X (realizeModel l) = l := by
      refine Finsupp.induction l (by simp) fun u r w _ _ hw => ?_
      rw [map_add, map_add, hw]
      simp [realizeModel, evalModel_toPoly]
    exact hid.symm.trans hev
  have hsp : ⊤ ≤ Submodule.span P (Set.range v) := by
    intro z _
    rcases Ideal.Quotient.mk_surjective z with ⟨F, rfl⟩
    have hz : mkJ F = mkJ (realizeModel (evalModel Polynomial.X F)) :=
      Ideal.Quotient.eq.mpr (sub_realize_evalModel_mem Polynomial.X F)
    rw [hz]
    refine Finsupp.induction (evalModel Polynomial.X F) (by simp) fun u r w _ _ hw => ?_
    simp only [realizeModel, map_add, Finsupp.linearCombination_single]
    have hsm : mkJ (r • u.toPoly P) = r • v u := rfl
    rw [hsm]
    exact Submodule.add_mem _ (Submodule.smul_mem _ r (Submodule.subset_span ⟨u, rfl⟩)) hw
  let bas : Module.Basis NMon P (MvPolynomial (Fin 4) P ⧸ J0) := Module.Basis.mk hli hsp
  have _ : Module.Free (Polynomial ℂ) (MvPolynomial (Fin 4) (Polynomial ℂ) ⧸ J0) :=
    Module.Free.of_basis bas
  exact Module.Flat.of_free

private def nmonFinset (d : ℕ) : Finset NMon :=
  match d with
  | 0 => {.x1pow 0 0}
  | 1 => {.x1pow 1 0, .x1pow 0 1, .x2 0, .x3 0}
  | 2 => {.x1pow 2 0, .x1pow 1 1, .x1pow 0 2, .x2 1, .x3 1, .x23}
  | 3 => {.x1pow 3 0, .x1pow 2 1, .x1pow 1 2, .x1pow 0 3, .x2 2, .x3 2}
  | k + 4 => {.x1pow (k + 4) 0, .x1pow (k + 3) 1, .x1pow (k + 2) 2, .x1pow (k + 1) 3,
      .x1pow k 4, .x2 (k + 3), .x3 (k + 3)}

private lemma mem_nmonFinset_iff (d : ℕ) (u : NMon) : u ∈ nmonFinset d ↔ u.deg = d := by
  rcases d with _ | _ | _ | _ | k <;>
    (cases u with
    | x1pow a0 a1 => fin_cases a1 <;> (simp [nmonFinset, NMon.deg]; try omega)
    | x2 a0 => simp [nmonFinset, NMon.deg]; try omega
    | x3 a0 => simp [nmonFinset, NMon.deg]; try omega
    | x23 => simp [nmonFinset, NMon.deg])

private lemma card_nmonFinset (d : ℕ) :
    (nmonFinset d).card =
      if d = 0 then 1 else if d = 1 then 4 else if d = 2 ∨ d = 3 then 6 else 7 := by
  rcases d with _ | _ | _ | _ | k
  · simp [nmonFinset]
  · simp [nmonFinset]
  · simp [nmonFinset]
  · simp [nmonFinset]
  · simp [nmonFinset]

private lemma fiber_finrank (c : ℂ) (d : ℕ) :
    Module.finrank ℂ
      (↥(MvPolynomial.homogeneousSubmodule (Fin 4) ℂ d) ⧸
        Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin 4) ℂ d).subtype
          ((defIdealB ℂ c).restrictScalars ℂ)) =
      (nmonFinset d).card := by
  let S := MvPolynomial.homogeneousSubmodule (Fin 4) ℂ d
  let K := Submodule.comap S.subtype ((defIdealB ℂ c).restrictScalars ℂ)
  let fwd0 : ↥S →ₗ[ℂ] (↥(nmonFinset d) → ℂ) :=
    { toFun := fun x u => evalModel c x.1 u.1
      map_add' := fun x y => by ext u; simp
      map_smul' := fun r x => by ext u; simp }
  have hker : K ≤ LinearMap.ker fwd0 := by
    intro x hx
    ext u
    have h0 : evalModel c x.1 = 0 := (mem_defIdealB_iff c x.1).mp hx
    simp [fwd0, h0]
  let bwd0 : (↥(nmonFinset d) → ℂ) →ₗ[ℂ] ↥S :=
    { toFun := fun f =>
        ⟨Finset.sum Finset.univ fun u : ↥(nmonFinset d) => f u • u.1.toPoly ℂ,
          Submodule.sum_mem S fun u _ => Submodule.smul_mem S (f u)
            (by have h := u.1.toPoly_hom ℂ; rwa [(mem_nmonFinset_iff d u.1).mp u.2] at h)⟩
      map_add' := fun f g => by ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by ext; simp [mul_smul, Finset.smul_sum] }
  let eqv : (↥S ⧸ K) ≃ₗ[ℂ] (↥(nmonFinset d) → ℂ) :=
    LinearEquiv.ofBijective (Submodule.liftQ K fwd0 hker)
      ⟨fun x y hxy => by
        rcases Submodule.Quotient.mk_surjective K x with ⟨sx, rfl⟩
        rcases Submodule.Quotient.mk_surjective K y with ⟨sy, rfl⟩
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        change sx.1 - sy.1 ∈ defIdealB ℂ c
        rw [mem_defIdealB_iff, map_sub]
        ext w
        simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hw : w ∈ nmonFinset d
        · have := congrFun hxy ⟨w, hw⟩
          simpa [fwd0, sub_eq_zero] using this
        · have h0 : evalModel c (sx.1 - sy.1) w = 0 := by_contra fun hne =>
            hw ((mem_nmonFinset_iff d w).mpr
              (evalModel_deg_support c (S.sub_mem sx.2 sy.2) w hne))
          simpa using h0,
       fun f => ⟨Submodule.Quotient.mk (bwd0 f), by
        ext u
        change evalModel c (Finset.sum Finset.univ fun v : ↥(nmonFinset d) => f v • v.1.toPoly ℂ)
          u.1 = f u
        rw [map_sum, show (Finset.sum Finset.univ fun v : ↥(nmonFinset d) =>
            evalModel c (f v • v.1.toPoly ℂ)) u.1 =
            Finset.sum Finset.univ fun v : ↥(nmonFinset d) =>
              evalModel c (f v • v.1.toPoly ℂ) u.1 from
            map_sum (Finsupp.lapply u.1 : (NMon →₀ ℂ) →ₗ[ℂ] ℂ) _ _]
        rw [Finset.sum_eq_single u]
        · simp [evalModel_toPoly]
        · intro v _ hne
          have hvu : v.1 ≠ u.1 := fun h => hne (Subtype.ext h)
          simp [evalModel_toPoly, hvu]
        · intro h; exact False.elim (h (Finset.mem_univ u))⟩⟩
  rw [eqv.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma fiber_ringKrullDim (c : ℂ) :
    ringKrullDim (MvPolynomial (Fin 4) ℂ ⧸ defIdealB ℂ c) = 1 := by
  let G := MvPolynomial (Fin 4) ℂ ⧸ defIdealB ℂ c
  let mkG := Ideal.Quotient.mk (defIdealB ℂ c)
  let ev0 : MvPolynomial (Fin 4) ℂ →+* Polynomial ℂ :=
    (MvPolynomial.aeval (![Polynomial.X, 0, 0, 0] : Fin 4 → Polynomial ℂ)).toRingHom
  have hker : defIdealB ℂ c ≤ RingHom.ker ev0 := by
    rw [defIdealB, Ideal.span_le]
    intro F hF
    rcases hF with rfl | rfl | rfl | rfl | rfl <;>
      simp [ev0, gRel0, gRel1, gRel2, gRel3, gRel4]
  let piG : G →+* Polynomial ℂ := Ideal.Quotient.lift (defIdealB ℂ c) ev0 hker
  have hsurj : Function.Surjective piG := fun p =>
    ⟨mkG (Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) p), by
      change ev0 (Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) p) = p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial k r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X]
        change (MvPolynomial.aeval (![Polynomial.X, 0, 0, 0] : Fin 4 → Polynomial ℂ))
          (algebraMap ℂ _ r * MvPolynomial.X 0 ^ k) = _
        simp⟩
  have hnil : RingHom.ker piG ≤ nilradical G := by
    have hx2 : IsNilpotent (mkG (MvPolynomial.X 2)) :=
      ⟨2, by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp [gRel2])⟩
    have hx3 : IsNilpotent (mkG (MvPolynomial.X 3)) := by
      refine ⟨4, ?_⟩
      have h32 : mkG (MvPolynomial.X 3) ^ 2 =
          mkG (MvPolynomial.C c) * mkG (MvPolynomial.X 2) * mkG (MvPolynomial.X 3) := by
        rw [← map_pow, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
        have : MvPolynomial.X 3 ^ 2 - MvPolynomial.C c * MvPolynomial.X 2 * MvPolynomial.X 3 =
            gRel3 ℂ c := by simp [gRel3]; ring
        rw [this]; exact Ideal.subset_span (by simp)
      have h22 : mkG (MvPolynomial.X 2) ^ 2 = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp [gRel2])
      calc
        mkG (MvPolynomial.X 3) ^ 4 = (mkG (MvPolynomial.X 3) ^ 2) ^ 2 := by ring
        _ = mkG (MvPolynomial.C c) ^ 2 * mkG (MvPolynomial.X 2) ^ 2 *
              mkG (MvPolynomial.X 3) ^ 2 := by
            conv_lhs => rw [h32]
            ring
        _ = 0 := by rw [h22]; ring
    have hx1 : IsNilpotent (mkG (MvPolynomial.X 1)) := by
      refine ⟨10, ?_⟩
      have h15 : mkG (MvPolynomial.X 1) ^ 5 =
          mkG (MvPolynomial.X 0) ^ 4 * mkG (MvPolynomial.X 2) := by
        rw [← map_pow, ← map_pow, ← map_mul, ← sub_eq_zero, ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (by simp [gRel4])
      have h22 : mkG (MvPolynomial.X 2) ^ 2 = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp [gRel2])
      calc
        mkG (MvPolynomial.X 1) ^ 10 = (mkG (MvPolynomial.X 1) ^ 5) ^ 2 := by ring
        _ = mkG (MvPolynomial.X 0) ^ 8 * mkG (MvPolynomial.X 2) ^ 2 := by rw [h15]; ring
        _ = 0 := by rw [h22]; ring
    intro z hz
    rcases Ideal.Quotient.mk_surjective z with ⟨F, rfl⟩
    let F0 : MvPolynomial (Fin 4) ℂ :=
      Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (ev0 F)
    have hF0 : ev0 F = 0 := hz
    have hsub : mkG F - mkG F0 ∈ nilradical G := by
      clear hF0 hz
      induction F using MvPolynomial.induction_on with
      | C r => simp [F0, ev0]
      | add p q hp hq =>
        have : mkG (p + q) - mkG (Polynomial.aeval (MvPolynomial.X 0) (ev0 (p + q))) =
            (mkG p - mkG (Polynomial.aeval (MvPolynomial.X 0) (ev0 p))) +
            (mkG q - mkG (Polynomial.aeval (MvPolynomial.X 0) (ev0 q))) := by
          simp only [map_add]; ring
        rw [this]; exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
        rcases hic with rfl | rfl | rfl | rfl
        · have : mkG (p * MvPolynomial.X 0) -
              mkG (Polynomial.aeval (MvPolynomial.X 0) (ev0 (p * MvPolynomial.X 0))) =
              mkG (MvPolynomial.X 0) *
                (mkG p - mkG (Polynomial.aeval (MvPolynomial.X 0) (ev0 p))) := by
            have hevp : ev0 (p * MvPolynomial.X 0) = ev0 p * Polynomial.X := by simp [ev0]
            change mkG (p * MvPolynomial.X 0) -
              mkG (Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (ev0 (p * MvPolynomial.X 0))) = _
            rw [hevp, map_mul, map_mul, map_mul, Polynomial.aeval_X]
            ring
          rw [this]; exact Ideal.mul_mem_left _ _ hp
        · have hev : ev0 (p * MvPolynomial.X 1) = 0 := by simp [ev0]
          change mkG _ - mkG (Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (ev0 _)) ∈ _
          rw [hev, map_zero, map_zero, sub_zero, map_mul]
          exact Ideal.mul_mem_left _ _ hx1
        · have hev : ev0 (p * MvPolynomial.X 2) = 0 := by simp [ev0]
          change mkG _ - mkG (Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (ev0 _)) ∈ _
          rw [hev, map_zero, map_zero, sub_zero, map_mul]
          exact Ideal.mul_mem_left _ _ hx2
        · have hev : ev0 (p * MvPolynomial.X 3) = 0 := by simp [ev0]
          change mkG _ - mkG (Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (ev0 _)) ∈ _
          rw [hev, map_zero, map_zero, sub_zero, map_mul]
          exact Ideal.mul_mem_left _ _ hx3
    simpa [F0, hF0] using hsub
  have heq : ringKrullDim G = ringKrullDim (Polynomial ℂ) := by
    let orderIso : PrimeSpectrum (Polynomial ℂ) ≃o PrimeSpectrum G :=
      { toFun := PrimeSpectrum.comap piG
        invFun := fun P => ⟨Ideal.map piG P.asIdeal, by
          have hle : RingHom.ker piG ≤ P.asIdeal := hnil.trans (nilradical_le_prime P.asIdeal)
          refine ⟨fun htop => P.isPrime.ne_top ?_, fun {a b} hab => ?_⟩
          · have h1 : (1 : Polynomial ℂ) ∈ Ideal.map piG P.asIdeal := htop ▸ Submodule.mem_top
            rcases (Ideal.mem_map_iff_of_surjective piG hsurj).mp h1 with ⟨y, hyP, hy1⟩
            have : y - 1 ∈ P.asIdeal := hle (by simp [RingHom.mem_ker, hy1])
            have : (1 : G) ∈ P.asIdeal := by
              have := P.asIdeal.sub_mem hyP this; simpa using this
            exact Ideal.eq_top_of_isUnit_mem P.asIdeal this isUnit_one
          · rcases hsurj a with ⟨x, rfl⟩
            rcases hsurj b with ⟨y, rfl⟩
            rcases (Ideal.mem_map_iff_of_surjective piG hsurj).mp hab with ⟨w, hwP, hweq⟩
            have hdiff : x * y - w ∈ P.asIdeal := hle (by simp [RingHom.mem_ker, map_mul, hweq])
            have hxy : x * y ∈ P.asIdeal := by
              have := P.asIdeal.add_mem hdiff hwP; simpa using this
            rcases P.isPrime.mem_or_mem hxy with hx | hy
            · exact Or.inl (Ideal.mem_map_of_mem piG hx)
            · exact Or.inr (Ideal.mem_map_of_mem piG hy)⟩
        left_inv := fun Q => PrimeSpectrum.ext (Ideal.map_comap_of_surjective piG hsurj Q.asIdeal)
        right_inv := fun P => PrimeSpectrum.ext <| le_antisymm
          (fun x hx => by
            rcases (Ideal.mem_map_iff_of_surjective piG hsurj).mp hx with ⟨y, hyP, hyeq⟩
            have hdiff : x - y ∈ P.asIdeal :=
              (hnil.trans (nilradical_le_prime P.asIdeal)) (by simp [RingHom.mem_ker, hyeq])
            have := P.asIdeal.add_mem hdiff hyP; simpa using this)
          (fun x hx => Ideal.mem_map_of_mem piG hx)
        map_rel_iff' := fun {Q1 Q2} =>
          ⟨fun h x hx => by
            rcases hsurj x with ⟨y, rfl⟩; exact h hx,
           fun h y hy => h hy⟩ }
    exact (Order.krullDim_eq_of_orderIso orderIso).symm
  rw [heq, IsPrincipalIdealRing.ringKrullDim_eq_one (Polynomial ℂ) (Polynomial.not_isField ℂ)]

private lemma J0_multiplicity (c : ℂ) : HasGradedMultiplicity 4 (fiberIdeal 4 J0 c) 7 := by
  rw [fiberIdeal_J0]
  refine ⟨by omega, 1, 7 * Polynomial.X - 4, 3, ?_, ?_, ?_, ?_⟩
  · exact (fiber_ringKrullDim c).symm
  · compute_degree <;> norm_num
  · have hdeg : (7 * Polynomial.X - 4 : Polynomial ℚ).natDegree = 1 := by
      compute_degree; norm_num
    rw [Polynomial.leadingCoeff, hdeg]
    simp [Nat.factorial]
  · intro N hN
    have hsum : ∀ M : ℕ, 3 ≤ M →
        (Finset.sum (Finset.range (M + 1)) fun d => (nmonFinset d).card) = 7 * M - 4 := by
      intro M hM
      obtain ⟨k, rfl⟩ : ∃ k, M = k + 3 := ⟨M - 3, by omega⟩
      induction k with
      | zero => simp [Finset.sum_range_succ, card_nmonFinset]
      | succ k ih =>
        have hstep : k + 1 + 3 + 1 = (k + 4) + 1 := by omega
        have hc7 : (nmonFinset (k + 4)).card = 7 := by simp [card_nmonFinset]
        rw [hstep, Finset.sum_range_succ, ih (by omega), hc7]; omega
    simp_rw [fiber_finrank c]
    rw [← Nat.cast_sum, hsum N hN]
    have hle : 4 ≤ 7 * N := by omega
    simp [Nat.cast_sub hle, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]

private def NMon.expS : NMon → ℕ
  | .x1pow a0 a1 => 7 * a0 + 8 * a1.1
  | .x2 a0 => 7 * a0 + 12
  | .x3 a0 => 7 * a0 + 13
  | .x23 => 25

private lemma NMon.expS_inS (u : NMon) : inS u.expS := by
  cases u with
  | x1pow a0 a1 =>
    have ha : a1.1 = 0 ∨ a1.1 = 1 ∨ a1.1 = 2 ∨ a1.1 = 3 ∨ a1.1 = 4 := by omega
    rw [inS_iff]; dsimp only [NMon.expS]; omega
  | x2 a0 => rw [inS_iff]; simp [NMon.expS]; omega
  | x3 a0 => rw [inS_iff]; simp [NMon.expS]; omega
  | x23 => rw [inS_iff]; dsimp only [NMon.expS]; omega

private lemma NMon.expS_ordS (u : NMon) : ordS u.expS = u.deg := by
  cases u with
  | x1pow a0 a1 =>
    have ha1 : a1.1 = 0 ∨ a1.1 = 1 ∨ a1.1 = 2 ∨ a1.1 = 3 ∨ a1.1 = 4 := by omega
    dsimp only [NMon.expS, NMon.deg]; unfold ordS
    rcases ha1 with h | h | h | h | h <;> (rw [h]; split_ifs <;> omega)
  | x2 a0 => dsimp only [NMon.expS, NMon.deg]; unfold ordS; split_ifs <;> omega
  | x3 a0 => dsimp only [NMon.expS, NMon.deg]; unfold ordS; split_ifs <;> omega
  | x23 => unfold ordS NMon.expS NMon.deg; simp

private lemma NMon.expS_inj : Function.Injective NMon.expS := by
  intro u v h
  cases u <;> cases v <;> simp only [NMon.expS] at h
  · rename_i a0 a1 b0 b1
    have h1 : a1 = b1 := by fin_cases a1 <;> fin_cases b1 <;> first | rfl | omega
    subst h1; congr; omega
  · rename_i a0 a1 b0; fin_cases a1 <;> omega
  · rename_i a0 a1 b0; fin_cases a1 <;> omega
  · rename_i a0 a1; fin_cases a1 <;> omega
  · rename_i a0 b0 b1; fin_cases b1 <;> omega
  · congr; omega
  · omega
  · omega
  · rename_i a0 b0 b1; fin_cases b1 <;> omega
  · omega
  · congr; omega
  · omega
  · rename_i b0 b1; fin_cases b1 <;> omega
  · omega
  · omega
  · rfl

private lemma exists_nmon_of_ordS {n : ℕ} (hn : inS n) :
    ∃ u : NMon, u.expS = n ∧ u.deg = ordS n := by
  suffices h : ∃ u : NMon, u.expS = n by
    rcases h with ⟨u, rfl⟩; exact ⟨u, rfl, u.expS_ordS.symm⟩
  have hm : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
      n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  unfold inS aperyVal at hn
  rcases hm with h | h | h | h | h | h | h <;> simp only [h] at hn
  · exact ⟨.x1pow (n / 7) 0, by simp [NMon.expS]; omega⟩
  · exact ⟨.x1pow ((n - 8) / 7) 1, by simp [NMon.expS]; omega⟩
  · exact ⟨.x1pow ((n - 16) / 7) 2, by simp [NMon.expS]; omega⟩
  · exact ⟨.x1pow ((n - 24) / 7) 3, by simp [NMon.expS]; omega⟩
  · by_cases h25 : n = 25
    · exact ⟨.x23, by simp [NMon.expS, h25]⟩
    · exact ⟨.x1pow ((n - 32) / 7) 4, by simp [NMon.expS]; omega⟩
  · exact ⟨.x2 ((n - 12) / 7), by simp [NMon.expS]; omega⟩
  · exact ⟨.x3 ((n - 13) / 7), by simp [NMon.expS]; omega⟩

private noncomputable def genR0 : Fin 4 → R0 := ![t7, t8, t12, t13]

private lemma aeval_toPoly_R0 (u : NMon) :
    MvPolynomial.aeval genR0 (u.toPoly ℂ) = monS u.expS u.expS_inS := by
  have hg0 : (genR0 0).1 = PowerSeries.X ^ 7 := rfl
  have hg1 : (genR0 1).1 = PowerSeries.X ^ 8 := rfl
  have hg2 : (genR0 2).1 = PowerSeries.X ^ 12 := rfl
  have hg3 : (genR0 3).1 = PowerSeries.X ^ 13 := rfl
  apply Subtype.ext
  cases u with
  | x1pow a0 a1 =>
    simp only [NMon.toPoly, NMon.expS, map_mul, map_pow, MvPolynomial.aeval_X,
      MulMemClass.coe_mul, SubmonoidClass.coe_pow, hg0, hg1, monS, ← pow_mul, ← pow_add]
  | x2 a0 =>
    simp only [NMon.toPoly, NMon.expS, map_mul, map_pow, MvPolynomial.aeval_X,
      MulMemClass.coe_mul, SubmonoidClass.coe_pow, hg0, hg2, monS, ← pow_mul, ← pow_add]
  | x3 a0 =>
    simp only [NMon.toPoly, NMon.expS, map_mul, map_pow, MvPolynomial.aeval_X,
      MulMemClass.coe_mul, SubmonoidClass.coe_pow, hg0, hg3, monS, ← pow_mul, ← pow_add]
  | x23 =>
    simp only [NMon.toPoly, NMon.expS, map_mul, MvPolynomial.aeval_X,
      MulMemClass.coe_mul, hg2, hg3, monS, ← pow_add]

private lemma aeval_defIdealB_zero_mem {d : ℕ} {F : MvPolynomial (Fin 4) ℂ}
    (hF : F.IsHomogeneous d) (hmem : F ∈ defIdealB ℂ 0) :
    MvPolynomial.aeval genR0 F ∈ mR0 ^ (d + 1) := by
  have hg0v : (genR0 0).1 = PowerSeries.X ^ 7 := rfl
  have hg1v : (genR0 1).1 = PowerSeries.X ^ 8 := rfl
  have hg2v : (genR0 2).1 = PowerSeries.X ^ 12 := rfl
  have hg3v : (genR0 3).1 = PowerSeries.X ^ 13 := rfl
  have hgen_mem : ∀ G ∈ ({gRel0 ℂ, gRel1 ℂ, gRel2 ℂ, gRel3 ℂ 0, gRel4 ℂ} :
      Set (MvPolynomial (Fin 4) ℂ)),
      ∃ k, G.IsHomogeneous k ∧ MvPolynomial.aeval genR0 G ∈ mR0 ^ (k + 1) := by
    intro G hG
    rcases hG with rfl | rfl | rfl | rfl | rfl
    · refine ⟨2, gRel0_hom ℂ, ?_⟩
      have h0 : MvPolynomial.aeval genR0 (gRel0 ℂ) = 0 := by
        apply Subtype.ext
        simp only [gRel0, map_sub, map_mul, MvPolynomial.aeval_X, AddSubgroupClass.coe_sub,
          MulMemClass.coe_mul, hg0v, hg1v, hg2v, hg3v, ← pow_add, ZeroMemClass.coe_zero]
        norm_num
      rw [h0]; exact Ideal.zero_mem _
    · refine ⟨2, gRel1_hom ℂ, ?_⟩
      have h21 : MvPolynomial.aeval genR0 (gRel1 ℂ) = monS 21 (by rw [inS_iff]; omega) := by
        apply Subtype.ext
        simp only [gRel1, map_mul, MvPolynomial.aeval_X, MulMemClass.coe_mul, hg1v, hg3v,
          monS, ← pow_add]
      rw [h21]; exact Ideal.pow_le_pow_right (by unfold ordS; simp) (monS_mem_mR0_pow _)
    · refine ⟨2, gRel2_hom ℂ, ?_⟩
      have h24 : MvPolynomial.aeval genR0 (gRel2 ℂ) = monS 24 (by rw [inS_iff]; omega) := by
        apply Subtype.ext
        simp only [gRel2, map_pow, MvPolynomial.aeval_X, SubmonoidClass.coe_pow, hg2v,
          monS, ← pow_mul]
      rw [h24]; exact Ideal.pow_le_pow_right (by unfold ordS; simp) (monS_mem_mR0_pow _)
    · refine ⟨2, gRel3_hom ℂ 0, ?_⟩
      have h26 : MvPolynomial.aeval genR0 (gRel3 ℂ 0) = monS 26 (by rw [inS_iff]; omega) := by
        apply Subtype.ext
        simp only [gRel3, map_zero, zero_mul, sub_zero, map_pow, MvPolynomial.aeval_X,
          SubmonoidClass.coe_pow, hg3v, monS, ← pow_mul]
      rw [h26]; exact Ideal.pow_le_pow_right (by unfold ordS; simp) (monS_mem_mR0_pow _)
    · refine ⟨5, gRel4_hom ℂ, ?_⟩
      have h0 : MvPolynomial.aeval genR0 (gRel4 ℂ) = 0 := by
        apply Subtype.ext
        simp only [gRel4, map_sub, map_pow, map_mul, MvPolynomial.aeval_X,
          AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
          hg0v, hg1v, hg2v, ← pow_mul, ← pow_add, ZeroMemClass.coe_zero]
        norm_num
      rw [h0]; exact Ideal.zero_mem _
  have hall : ∀ P ∈ defIdealB ℂ 0, ∀ e : ℕ,
      MvPolynomial.aeval genR0 (MvPolynomial.homogeneousComponent e P) ∈ mR0 ^ (e + 1) := by
    intro P hP
    refine Submodule.span_induction ?_ (fun e => by simp)
      (fun x y _ _ hx hy e => by rw [map_add, map_add]; exact Ideal.add_mem _ (hx e) (hy e))
      ?_ hP
    · intro G hG e
      rcases hgen_mem G hG with ⟨k, hk, hkmem⟩
      by_cases hek : e = k
      · subst hek; rw [MvPolynomial.homogeneousComponent_eq_self hk]; exact hkmem
      · rw [homComp_eq_zero hk hek]
        simp
    · intro H G _ hG e
      have hH : H = Finset.sum (Finset.range (H.totalDegree + 1))
          fun i => MvPolynomial.homogeneousComponent i H :=
        (MvPolynomial.sum_homogeneousComponent H).symm
      have hGsum : G = Finset.sum (Finset.range (G.totalDegree + 1))
          fun j => MvPolynomial.homogeneousComponent j G :=
        (MvPolynomial.sum_homogeneousComponent G).symm
      change MvPolynomial.aeval genR0 (MvPolynomial.homogeneousComponent e (H * G)) ∈ _
      rw [hH, hGsum, Finset.sum_mul, map_sum, map_sum]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [Finset.mul_sum, map_sum, map_sum]
      refine Ideal.sum_mem _ fun j _ => ?_
      have hprod := (MvPolynomial.homogeneousComponent_isHomogeneous i H).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous j G)
      by_cases hij : i + j = e
      · subst hij
        rw [MvPolynomial.homogeneousComponent_eq_self hprod, map_mul,
          show i + j + 1 = i + (j + 1) by omega, pow_add]
        refine Ideal.mul_mem_mul ?_ (hG j)
        have hHom : (MvPolynomial.homogeneousComponent i H).IsHomogeneous i :=
          MvPolynomial.homogeneousComponent_isHomogeneous i H
        have hmon : ∀ (m : Fin 4 →₀ ℕ), (m.weight 1 : ℕ) = i →
            MvPolynomial.aeval genR0 (MvPolynomial.monomial m (MvPolynomial.coeff m
              (MvPolynomial.homogeneousComponent i H))) ∈ mR0 ^ i := by
          intro m hmi
          rw [MvPolynomial.aeval_monomial]
          refine Ideal.mul_mem_left _ _ ?_
          have hmi' : m 0 + m 1 + m 2 + m 3 = i := by
            have hw : (Finsupp.weight (1 : Fin 4 → ℕ) m : ℕ) = m 0 + m 1 + m 2 + m 3 := by
              simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four, Nat.add_assoc]
            omega
          rw [← hmi', Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
            pow_add, pow_add, pow_add]
          have hgm : ∀ idx : Fin 4, genR0 idx ∈ mR0 := by
            intro idx; fin_cases idx <;> (rw [mem_mR0_iff]; simp [genR0, t7, t8, t12, t13, monS])
          exact Ideal.mul_mem_mul
            (Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow (hgm 0) _)
              (Ideal.pow_mem_pow (hgm 1) _)) (Ideal.pow_mem_pow (hgm 2) _))
            (Ideal.pow_mem_pow (hgm 3) _)
        rw [(MvPolynomial.homogeneousComponent i H).as_sum, map_sum]
        exact Ideal.sum_mem _ fun m hm => hmon m (hHom (MvPolynomial.mem_support_iff.mp hm))
      · rw [homComp_eq_zero hprod (by omega)]
        simp
  simpa [MvPolynomial.homogeneousComponent_eq_self hF] using hall F hmem d

private lemma J0_special_fiber :
    IsAssocGradedPresentation ℂ R0 mR0 4 (fiberIdeal 4 J0 0) := by
  rw [fiberIdeal_J0]
  refine ⟨defIdealB_isHomogeneous ℂ 0, genR0, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> (rw [mem_mR0_iff]; simp [genR0, t7, t8, t12, t13, monS])
  · intro d F hF
    refine ⟨fun haev => ?_, fun hmem => aeval_defIdealB_zero_mem hF hmem⟩
    have hdiff : F - realizeModel (evalModel 0 F) ∈ defIdealB ℂ 0 :=
      sub_realize_evalModel_mem 0 F
    have hrhom : (realizeModel (evalModel 0 F)).IsHomogeneous d := by
      change ((evalModel 0 F).sum fun u r => r • u.toPoly ℂ).IsHomogeneous d
      rw [Finsupp.sum]
      refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin 4) ℂ d) fun u hu => ?_
      rw [Finsupp.mem_support_iff] at hu
      refine Submodule.smul_mem (MvPolynomial.homogeneousSubmodule (Fin 4) ℂ d) _ ?_
      have h := u.toPoly_hom ℂ; rwa [evalModel_deg_support 0 hF u hu] at h
    have hrem : MvPolynomial.aeval genR0 (realizeModel (evalModel 0 F)) ∈ mR0 ^ (d + 1) := by
      have h1 := aeval_defIdealB_zero_mem (hF.sub hrhom) hdiff
      have h2 := Ideal.sub_mem _ haev h1
      have heq : MvPolynomial.aeval genR0 F -
          MvPolynomial.aeval genR0 (F - realizeModel (evalModel 0 F)) =
          MvPolynomial.aeval genR0 (realizeModel (evalModel 0 F)) := by
        rw [map_sub]; ring
      rwa [heq] at h2
    rw [mem_defIdealB_iff]
    ext u
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hne
    have hud : u.deg = d := evalModel_deg_support 0 hF u hne
    have hcoeff : PowerSeries.coeff u.expS
        (MvPolynomial.aeval genR0 (realizeModel (evalModel 0 F))).1 = evalModel 0 F u := by
      change PowerSeries.coeff u.expS
        (MvPolynomial.aeval genR0 ((evalModel 0 F).sum fun v r => r • v.toPoly ℂ)).1 = _
      have hsmulc : ∀ (r : ℂ) (v : NMon) (k : ℕ),
          PowerSeries.coeff k (r • monS v.expS v.expS_inS).1 = if k = v.expS then r else 0 := by
        intro r v k
        change PowerSeries.coeff k (r • (PowerSeries.X ^ v.expS : PowerSeries ℂ)) = _
        simp [PowerSeries.coeff_X_pow]
      simp only [Finsupp.sum, map_sum, map_smul, aeval_toPoly_R0,
        AddSubmonoidClass.coe_finsetSum, map_sum, hsmulc]
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu
        exact if_neg fun h => hvu (NMon.expS_inj h).symm
      · intro hu; exact False.elim (hu (Finsupp.mem_support_iff.mpr hne))
    have hord := coeff_zero_of_mem_mR0_pow hrem u.expS (hcoeff ▸ hne)
    rw [u.expS_ordS, hud] at hord; omega
  · intro d x hx
    let F : MvPolynomial (Fin 4) ℂ :=
      Finset.sum (nmonFinset d) fun u =>
        PowerSeries.coeff u.expS x.1 • u.toPoly ℂ
    refine ⟨F, ?_, ?_⟩
    · refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ ?_
      have h := u.toPoly_hom ℂ; rwa [(mem_nmonFinset_iff d u).mp hu] at h
    · rw [mem_mR0_pow_iff]
      intro n hne
      have hns : inS n := by_contra fun h => hne ((x - MvPolynomial.aeval genR0 F).2 n h)
      have hge : d ≤ ordS n := by
        by_cases hxn : PowerSeries.coeff n x.1 = 0
        · have hfn : PowerSeries.coeff n (MvPolynomial.aeval genR0 F).1 ≠ 0 := by
            intro h0; apply hne
            change PowerSeries.coeff n x.1 - PowerSeries.coeff n (MvPolynomial.aeval genR0 F).1 = 0
            rw [hxn, h0, sub_zero]
          have hsmulc : ∀ (r : ℂ) (v : NMon) (k : ℕ),
              PowerSeries.coeff k (r • monS v.expS v.expS_inS).1 = if k = v.expS then r else 0 := by
            intro r v k
            change PowerSeries.coeff k (r • (PowerSeries.X ^ v.expS : PowerSeries ℂ)) = _
            simp [PowerSeries.coeff_X_pow]
          simp only [F, map_sum, map_smul, aeval_toPoly_R0,
            AddSubmonoidClass.coe_finsetSum, map_sum, hsmulc] at hfn
          rcases Finset.exists_ne_zero_of_sum_ne_zero hfn with ⟨u, hu, hun⟩
          split_ifs at hun with heq
          · subst heq; rw [u.expS_ordS, (mem_nmonFinset_iff d u).mp hu]
          · exact False.elim (hun rfl)
        · exact coeff_zero_of_mem_mR0_pow hx n hxn
      by_cases heq : ordS n = d
      · exfalso; apply hne
        rcases exists_nmon_of_ordS hns with ⟨u, rfl, hud⟩
        have hum : u ∈ nmonFinset d := (mem_nmonFinset_iff d u).mpr (hud.trans heq)
        have hcf : PowerSeries.coeff u.expS (MvPolynomial.aeval genR0 F).1 =
            PowerSeries.coeff u.expS x.1 := by
          have hsmulc : ∀ (r : ℂ) (v : NMon) (k : ℕ),
              PowerSeries.coeff k (r • monS v.expS v.expS_inS).1 = if k = v.expS then r else 0 := by
            intro r v k
            change PowerSeries.coeff k (r • (PowerSeries.X ^ v.expS : PowerSeries ℂ)) = _
            simp [PowerSeries.coeff_X_pow]
          simp only [F, map_sum, map_smul, aeval_toPoly_R0,
            AddSubmonoidClass.coe_finsetSum, map_sum, hsmulc]
          rw [Finset.sum_eq_single u]
          · simp
          · intro v _ hvu
            exact if_neg fun h => hvu (NMon.expS_inj h).symm
          · intro h; exact False.elim (h hum)
        change PowerSeries.coeff u.expS x.1 -
          PowerSeries.coeff u.expS (MvPolynomial.aeval genR0 F).1 = 0
        rw [hcf, sub_self]
      · omega

private lemma J0_isDeformation : IsMultiplicityPreservingGradedDeformation R0 4 J0 :=
  ⟨defIdealB_isHomogeneous (Polynomial ℂ) Polynomial.X, J0_flat, J0_special_fiber, 7,
    J0_multiplicity⟩

/-! ### Section 4: Unified algebraic obstruction to lifting `J0` -/

private lemma aeval_hom_mem_pow {B A : Type} [CommRing B] [CommRing A] [Algebra B A]
    {I : Ideal A} {a : Fin 4 → A} (ha : ∀ i, a i ∈ I) {d : ℕ} {F : MvPolynomial (Fin 4) B}
    (hF : F.IsHomogeneous d) : MvPolynomial.aeval a F ∈ I ^ d := by
  rw [F.as_sum, map_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hmd : m 0 + m 1 + m 2 + m 3 = d := by
    have h1 : (Finsupp.weight (1 : Fin 4 → ℕ) m : ℕ) = d := hF (MvPolynomial.mem_support_iff.mp hm)
    have hw : (Finsupp.weight (1 : Fin 4 → ℕ) m : ℕ) = m 0 + m 1 + m 2 + m 3 := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four, Nat.add_assoc]
    omega
  rw [MvPolynomial.aeval_monomial]
  refine Ideal.mul_mem_left _ _ ?_
  rw [← hmd, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
    pow_add, pow_add, pow_add]
  exact Ideal.mul_mem_mul
    (Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow (ha 0) _)
      (Ideal.pow_mem_pow (ha 1) _)) (Ideal.pow_mem_pow (ha 2) _))
    (Ideal.pow_mem_pow (ha 3) _)

private lemma graded_obstruction {B A : Type} [CommRing B] [CommRing A] [IsNoetherianRing A]
    [Algebra B A] {I : Ideal A} (hjac : I ≤ Ideal.jacobson ⊥) {b : B}
    (hpres : IsAssocGradedPresentation B A I 4 (defIdealB B b)) :
    ∃ a : Fin 4 → A, (∀ i, a i ∈ I) ∧
      I ^ 5 ≤ Ideal.span ({a 0} : Set A) * I ^ 4 ∧
      (IsSMulRegular A (a 0) → b = 0) := by
  rcases hpres with ⟨_, a, ha, hiff, hsurj⟩
  have hred : ∀ (d : ℕ) (x : A), x ∈ I ^ d →
      ∃ r : NMon → B,
        x - Finset.sum (nmonFinset d) (fun u => r u • MvPolynomial.aeval a (u.toPoly B)) ∈
          I ^ (d + 1) := by
    intro d x hx
    rcases hsurj d x hx with ⟨F, hF, hxF⟩
    refine ⟨fun u => evalModel b F u, ?_⟩
    let G : MvPolynomial (Fin 4) B :=
      Finset.sum (nmonFinset d) fun u => MvPolynomial.C (evalModel b F u) * u.toPoly B
    have hGeq : G = realizeModel (evalModel b F) := by
      change _ = (evalModel b F).sum fun u r => r • u.toPoly B
      simp only [Finsupp.sum, MvPolynomial.smul_eq_C_mul]
      symm
      refine Finset.sum_subset (fun u hu => ?_) (fun u _ hu => ?_)
      · rw [Finsupp.mem_support_iff] at hu
        exact (mem_nmonFinset_iff d u).mpr (evalModel_deg_support b hF u hu)
      · rw [Finsupp.notMem_support_iff.mp hu, map_zero, zero_mul]
    have hGhom : G.IsHomogeneous d := by
      refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin 4) B d) fun u hu => ?_
      rw [← MvPolynomial.smul_eq_C_mul]
      refine Submodule.smul_mem (MvPolynomial.homogeneousSubmodule (Fin 4) B d) _ ?_
      have h := u.toPoly_hom B; rwa [(mem_nmonFinset_iff d u).mp hu] at h
    have hFG : MvPolynomial.aeval a (F - G) ∈ I ^ (d + 1) :=
      (hiff d (F - G) (hF.sub hGhom)).mpr (hGeq ▸ sub_realize_evalModel_mem b F)
    have hsum : x - MvPolynomial.aeval a G =
        (x - MvPolynomial.aeval a F) + MvPolynomial.aeval a (F - G) := by
      rw [map_sub]; ring
    have hmem := Ideal.add_mem _ hxF hFG
    rw [← hsum] at hmem
    simpa [G, map_sum, Algebra.smul_def] using hmem
  have hI5 : I ^ 5 ≤ Ideal.span ({a 0} : Set A) * I ^ 4 := by
    let N : Ideal A := Ideal.span ({a 0} : Set A) * I ^ 4
    have hstep : I ^ 5 ≤ N + I • (I ^ 5) := by
      intro x hx
      rcases hred 5 x hx with ⟨r, hxr⟩
      have hterm : Finset.sum (nmonFinset 5)
          (fun u => r u • MvPolynomial.aeval a (u.toPoly B)) ∈ N := by
        refine Ideal.sum_mem _ fun u hu => ?_
        rw [Algebra.smul_def]
        refine Ideal.mul_mem_left _ _ ?_
        have ha0m : a 0 ∈ Ideal.span ({a 0} : Set A) := Ideal.subset_span rfl
        have hdiv : ∀ v ∈ nmonFinset 5, ∃ Q : MvPolynomial (Fin 4) B,
            Q.IsHomogeneous 4 ∧ v.toPoly B = MvPolynomial.X 0 * Q := by
          intro v hv
          simp only [nmonFinset, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨(NMon.x1pow 4 0).toPoly B, NMon.toPoly_hom B _, by simp [NMon.toPoly]; ring⟩
          · exact ⟨(NMon.x1pow 3 1).toPoly B, NMon.toPoly_hom B _, by simp [NMon.toPoly]; ring⟩
          · exact ⟨(NMon.x1pow 2 2).toPoly B, NMon.toPoly_hom B _, by simp [NMon.toPoly]; ring⟩
          · exact ⟨(NMon.x1pow 1 3).toPoly B, NMon.toPoly_hom B _, by simp [NMon.toPoly]; ring⟩
          · exact ⟨(NMon.x1pow 0 4).toPoly B, NMon.toPoly_hom B _, by simp [NMon.toPoly]⟩
          · exact ⟨(NMon.x2 3).toPoly B, NMon.toPoly_hom B _, by simp [NMon.toPoly]; ring⟩
          · exact ⟨(NMon.x3 3).toPoly B, NMon.toPoly_hom B _, by simp [NMon.toPoly]; ring⟩
        rcases hdiv u hu with ⟨Q, hQ, huQ⟩
        rw [huQ, map_mul, MvPolynomial.aeval_X]
        exact Ideal.mul_mem_mul ha0m (aeval_hom_mem_pow ha hQ)
      have h6 : x - Finset.sum (nmonFinset 5)
          (fun u => r u • MvPolynomial.aeval a (u.toPoly B)) ∈ I • (I ^ 5) := by
        rw [pow_succ'] at hxr; exact hxr
      have hxsum := Submodule.add_mem_sup hterm h6
      have : Finset.sum (nmonFinset 5) (fun u => r u • MvPolynomial.aeval a (u.toPoly B)) +
          (x - Finset.sum (nmonFinset 5) (fun u => r u • MvPolynomial.aeval a (u.toPoly B))) =
          x := add_sub_cancel _ _
      rwa [this] at hxsum
    have hsup : N ⊔ I ^ 5 ≤ N ⊔ I • (N ⊔ I ^ 5) := sup_le le_sup_left
      (hstep.trans (sup_le_sup_left (Submodule.smul_mono le_rfl le_sup_right) _))
    have hfg : (N ⊔ I ^ 5 : Submodule A A).FG := IsNoetherian.noetherian _
    exact le_sup_right.trans (Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac hsup)
  refine ⟨a, ha, hI5, fun hreg => ?_⟩
  let F0 : A := a 1 * a 2 - a 0 * a 3
  let F1 : A := a 1 * a 3
  let F3 : A := a 3 ^ 2 - b • (a 2 * a 3)
  have hF0 : F0 ∈ I ^ 3 := by
    have := (hiff 2 (gRel0 B) (gRel0_hom B)).mpr (Ideal.subset_span (by simp))
    simpa [F0, gRel0] using this
  have hF1 : F1 ∈ I ^ 3 := by
    have := (hiff 2 (gRel1 B) (gRel1_hom B)).mpr (Ideal.subset_span (by simp))
    simpa [F1, gRel1] using this
  have hF3 : F3 ∈ I ^ 3 := by
    have := (hiff 2 (gRel3 B b) (gRel3_hom B b)).mpr (Ideal.subset_span (by simp))
    simpa [F3, gRel3, Algebra.smul_def] using this
  have hmul23 : ∀ (i : Fin 4), i = 2 ∨ i = 3 →
      ∀ z ∈ I ^ 3, a i * z ∈ Ideal.span ({a 0} : Set A) * I ^ 3 := by
    intro i hi z hz
    have hI5_sub : I ^ 5 ≤ Ideal.span ({a 0} : Set A) * I ^ 3 :=
      hI5.trans (Ideal.mul_mono_right (Ideal.pow_le_pow_right (by omega)))
    rcases hred 3 z hz with ⟨r, hzr⟩
    have htail : a i * (z - Finset.sum (nmonFinset 3)
        (fun u => r u • MvPolynomial.aeval a (u.toPoly B))) ∈
        Ideal.span ({a 0} : Set A) * I ^ 3 :=
      hI5_sub (by rw [pow_succ']; exact Ideal.mul_mem_mul (ha i) hzr)
    have hmain : a i * Finset.sum (nmonFinset 3)
        (fun u => r u • MvPolynomial.aeval a (u.toPoly B)) ∈
        Ideal.span ({a 0} : Set A) * I ^ 3 := by
      rw [Finset.mul_sum]
      refine Ideal.sum_mem _ fun u hu => ?_
      rw [mul_smul_comm, Algebra.smul_def]
      refine Ideal.mul_mem_left _ _ ?_
      have ha0m : a 0 ∈ Ideal.span ({a 0} : Set A) := Ideal.subset_span rfl
      simp only [nmonFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · have : a i * MvPolynomial.aeval a ((NMon.x1pow 3 0).toPoly B) =
            a 0 * (a i * a 0 ^ 2) := by simp [NMon.toPoly]; ring
        rw [this]
        exact Ideal.mul_mem_mul ha0m (by
          rw [pow_succ']
          exact Ideal.mul_mem_mul (ha i) (Ideal.pow_mem_pow (ha 0) 2))
      · have : a i * MvPolynomial.aeval a ((NMon.x1pow 2 1).toPoly B) =
            a 0 * (a i * a 0 * a 1) := by simp [NMon.toPoly]; ring
        rw [this]
        exact Ideal.mul_mem_mul ha0m (by
          rw [pow_succ', pow_succ', pow_one, mul_assoc]
          exact Ideal.mul_mem_mul (ha i) (Ideal.mul_mem_mul (ha 0) (ha 1)))
      · have : a i * MvPolynomial.aeval a ((NMon.x1pow 1 2).toPoly B) =
            a 0 * (a i * a 1 ^ 2) := by simp [NMon.toPoly]; ring
        rw [this]
        exact Ideal.mul_mem_mul ha0m (by
          rw [pow_succ']
          exact Ideal.mul_mem_mul (ha i) (Ideal.pow_mem_pow (ha 1) 2))
      · apply hI5_sub
        let P : MvPolynomial (Fin 4) B := MvPolynomial.X i * MvPolynomial.X 1 ^ 3
        have hPh : P.IsHomogeneous 4 :=
          (MvPolynomial.isHomogeneous_X B i).mul ((MvPolynomial.isHomogeneous_X B 1).pow 3)
        have hPm : P ∈ defIdealB B b := by
          rcases hi with rfl | rfl
          · have : (MvPolynomial.X 2 * MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 4) B) =
                MvPolynomial.X 1 ^ 2 * gRel0 B + MvPolynomial.X 0 * MvPolynomial.X 1 * gRel1 B := by
              simp [gRel0, gRel1]; ring
            change MvPolynomial.X 2 * MvPolynomial.X 1 ^ 3 ∈ _
            rw [this]
            exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          · have : (MvPolynomial.X 3 * MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 4) B) =
                MvPolynomial.X 1 ^ 2 * gRel1 B := by simp [gRel1]; ring
            change MvPolynomial.X 3 * MvPolynomial.X 1 ^ 3 ∈ _
            rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        have := (hiff 4 P hPh).mpr hPm
        simpa [P, NMon.toPoly] using this
      · have : a i * MvPolynomial.aeval a ((NMon.x2 2).toPoly B) =
            a 0 * (a i * a 0 * a 2) := by simp [NMon.toPoly]; ring
        rw [this]
        exact Ideal.mul_mem_mul ha0m (by
          rw [pow_succ', pow_succ', pow_one, mul_assoc]
          exact Ideal.mul_mem_mul (ha i) (Ideal.mul_mem_mul (ha 0) (ha 2)))
      · have : a i * MvPolynomial.aeval a ((NMon.x3 2).toPoly B) =
            a 0 * (a i * a 0 * a 3) := by simp [NMon.toPoly]; ring
        rw [this]
        exact Ideal.mul_mem_mul ha0m (by
          rw [pow_succ', pow_succ', pow_one, mul_assoc]
          exact Ideal.mul_mem_mul (ha i) (Ideal.mul_mem_mul (ha 0) (ha 3)))
    have hsum := Ideal.add_mem _ hmain htail
    rwa [← mul_add, add_sub_cancel] at hsum
  have hid : a 0 * (b • (a 2 * a 3)) = a 2 * F1 - a 3 * F0 - a 0 * F3 := by
    simp only [F0, F1, F3, Algebra.smul_def]; ring
  have hmem : a 0 * (b • (a 2 * a 3)) ∈ Ideal.span ({a 0} : Set A) * I ^ 3 := by
    rw [hid]
    exact Ideal.sub_mem _
      (Ideal.sub_mem _ (hmul23 2 (Or.inl rfl) F1 hF1) (hmul23 3 (Or.inr rfl) F0 hF0))
      (Ideal.mul_mem_mul (Ideal.subset_span rfl) hF3)
  have hex : ∀ y ∈ Ideal.span ({a 0} : Set A) * I ^ 3, ∃ u ∈ I ^ 3, y = a 0 * u := by
    intro y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro p hp q hq
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨w, rfl⟩
      exact ⟨w * q, Ideal.mul_mem_left _ w hq, by change a 0 * w * q = a 0 * (w * q); ring⟩
    · rintro _ _ ⟨u1, hu1, rfl⟩ ⟨u2, hu2, rfl⟩
      exact ⟨u1 + u2, Ideal.add_mem _ hu1 hu2, (mul_add _ _ _).symm⟩
  rcases hex _ hmem with ⟨u, hu3, hueq⟩
  have hbu : b • (a 2 * a 3) = u := hreg hueq
  have hP : MvPolynomial.C b * (MvPolynomial.X 2 * MvPolynomial.X 3) ∈ defIdealB B b := by
    have hPh : (MvPolynomial.C b * (MvPolynomial.X (2 : Fin 4) * MvPolynomial.X 3)).IsHomogeneous
        2 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 4) b).mul
        ((MvPolynomial.isHomogeneous_X B 2).mul (MvPolynomial.isHomogeneous_X B 3))
    apply (hiff 2 _ hPh).mp
    simpa [Algebra.smul_def, hbu] using (by rwa [← Algebra.smul_def, hbu] :
      algebraMap B A b * (a 2 * a 3) ∈ I ^ 3)
  have hev : evalModel b (MvPolynomial.C b * (MvPolynomial.X 2 * MvPolynomial.X 3)) = 0 :=
    (mem_defIdealB_iff b _).mp hP
  have hval := congrArg (fun f : NMon →₀ B => f .x23) hev
  rw [← MvPolynomial.smul_eq_C_mul, map_smul] at hval
  change (b • evalModel b (NMon.x23.toPoly B)) .x23 = 0 at hval
  simpa [evalModel_toPoly] using hval

/-! ### Section 5: Refuting filtered local deformations -/

private lemma lTensor_quot_mul_injective {B A R : Type} [CommRing B] [CommRing A] [Algebra B A]
    [CommRing R] {mB : Ideal B} (π : A →+* R)
    (hker : RingHom.ker π = Ideal.map (algebraMap B A) mB) {x : A}
    (hx : IsSMulRegular R (π x)) :
    Function.Injective
      (LinearMap.lTensor (B ⧸ mB)
        ({ toFun := fun a : A => x * a
           map_add' := fun a1 a2 => mul_add x a1 a2
           map_smul' := fun r a => by simp [Algebra.smul_def]; ring } : A →ₗ[B] A)) := by
  let mBA : Ideal A := Ideal.map (algebraMap B A) mB
  let mulX : A →ₗ[B] A :=
    { toFun := fun a => x * a
      map_add' := fun a1 a2 => mul_add x a1 a2
      map_smul' := fun r a => by simp [Algebra.smul_def]; ring }
  let qEqv : TensorProduct B (B ⧸ mB) A ≃ₗ[B] (A ⧸ (mB • (⊤ : Submodule B A))) :=
    TensorProduct.quotTensorEquivQuotSMul A mB
  have hmem_mBA : ∀ a : A, a ∈ mB • (⊤ : Submodule B A) ↔ a ∈ mBA := by
    intro a
    refine ⟨fun ha => Submodule.smul_induction_on ha
      (fun r hr y _ => by
        rw [Algebra.smul_def]; exact Ideal.mul_mem_right y _ (Ideal.mem_map_of_mem _ hr))
      (fun u v hu hv => mBA.add_mem hu hv),
      fun ha => Submodule.span_induction
        (fun y hy => by
          rcases hy with ⟨r, hr, rfl⟩
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem_smul hr Submodule.mem_top)
        (Submodule.zero_mem _)
        (fun u v _ _ hu hv => Submodule.add_mem _ hu hv)
        (fun y u _ hu => Submodule.smul_induction_on hu
          (fun r hr w _ => by
            change y * (r • w) ∈ mB • (⊤ : Submodule B A)
            rw [mul_smul_comm]
            exact Submodule.smul_mem_smul hr Submodule.mem_top)
          (fun w1 w2 h1 h2 => by
            change y * (w1 + w2) ∈ _; rw [mul_add]; exact Submodule.add_mem _ h1 h2)) ha⟩
  let toQuot : (A ⧸ (mB • (⊤ : Submodule B A))) →ₗ[B] (A ⧸ mBA.restrictScalars B) :=
    Submodule.mapQ _ _ LinearMap.id fun a ha => (hmem_mBA a).mp ha
  have htoQ_inj : Function.Injective toQuot := fun z1 z2 hz => by
    rcases Submodule.Quotient.mk_surjective _ z1 with ⟨a1, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ z2 with ⟨a2, rfl⟩
    have hz' : Submodule.Quotient.mk (p := mBA.restrictScalars B) (a1 - a2) = 0 := by
      rw [Submodule.Quotient.mk_sub, sub_eq_zero]; exact hz
    have hm : a1 - a2 ∈ mBA := (Submodule.Quotient.mk_eq_zero _).mp hz'
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    exact (hmem_mBA (a1 - a2)).mpr hm
  let fwd : TensorProduct B (B ⧸ mB) A →ₗ[B] (A ⧸ mBA.restrictScalars B) :=
    toQuot.comp qEqv.toLinearMap
  have hfwd_inj : Function.Injective fwd := htoQ_inj.comp qEqv.injective
  have hcomm : ∀ v : TensorProduct B (B ⧸ mB) A,
      ∃ a : A, fwd v = Submodule.Quotient.mk a ∧
        fwd (LinearMap.lTensor (B ⧸ mB) mulX v) = Submodule.Quotient.mk (x * a) := by
    intro v
    refine TensorProduct.induction_on v ⟨0, by simp, by simp⟩ ?_ ?_
    · intro c a
      rcases Ideal.Quotient.mk_surjective c with ⟨r, rfl⟩
      refine ⟨algebraMap B A r * a, ?_, ?_⟩
      · change Submodule.Quotient.mk (r • a) = _; rw [Algebra.smul_def]
      · change Submodule.Quotient.mk (r • (x * a)) = _
        rw [Algebra.smul_def, mul_left_comm]
    · rintro v1 v2 ⟨a1, h1, h1'⟩ ⟨a2, h2, h2'⟩
      exact ⟨a1 + a2, by rw [map_add, h1, h2, Submodule.Quotient.mk_add],
        by rw [map_add, map_add, h1', h2', mul_add, Submodule.Quotient.mk_add]⟩
  intro u1 u2 hu
  rw [← sub_eq_zero, ← map_sub] at hu
  apply sub_eq_zero.mp
  apply hfwd_inj
  rw [map_zero]
  rcases hcomm (u1 - u2) with ⟨a, ha, hxa⟩
  rw [hu, map_zero] at hxa
  have hxam : x * a ∈ mBA := (Submodule.Quotient.mk_eq_zero _).mp hxa.symm
  have hmem : x * a ∈ RingHom.ker π := hker.symm ▸ hxam
  rw [RingHom.mem_ker, map_mul] at hmem
  have hpa : π a = 0 := hx (by change π x * π a = π x * 0; rw [mul_zero]; exact hmem)
  have ham : a ∈ mBA.restrictScalars B := by
    change a ∈ Ideal.map (algebraMap B A) mB
    rw [← hker]
    exact hpa
  rw [ha, (Submodule.Quotient.mk_eq_zero _).mpr ham]

private lemma isSMulRegular_of_flat_local {B A R : Type} [CommRing B] [IsLocalRing B]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra B A] [Module.Flat B A]
    [CommRing R] [Nontrivial R] (π : A →+* R)
    (hker : RingHom.ker π = Ideal.map (algebraMap B A) (IsLocalRing.maximalIdeal B))
    {x : A} (hx : IsSMulRegular R (π x)) : IsSMulRegular A x := by
  let mB : Ideal B := IsLocalRing.maximalIdeal B
  let mBA : Ideal A := Ideal.map (algebraMap B A) mB
  have hmBA_le : mBA ≤ IsLocalRing.maximalIdeal A := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change ¬ IsUnit (algebraMap B A r)
    intro hu
    have h0 : π (algebraMap B A r) = 0 :=
      RingHom.mem_ker.mp (hker.symm ▸ Ideal.mem_map_of_mem _ hr)
    exact not_isUnit_zero (h0 ▸ hu.map π)
  have hmulx : ∀ k : ℕ, ∀ z ∈ mBA ^ k, x * z = 0 → z ∈ mBA ^ (k + 1) := by
    intro k
    let Ik : Ideal B := mB ^ k
    let Ik1 : Ideal B := mB ^ (k + 1)
    have hmap : ∀ j : ℕ, mBA ^ j = Ideal.map (algebraMap B A) (mB ^ j) := fun j => by
      simp [mBA, Ideal.map_pow]
    let K : Submodule B ↥Ik := Submodule.comap Ik.subtype Ik1
    let Q : Type := ↥Ik ⧸ K
    let κ : Type := B ⧸ mB
    let _ : Field κ := Ideal.Quotient.field mB
    have hsmul_zero : ∀ r ∈ mB, ∀ q : Q, r • q = 0 := by
      intro r hr q
      rcases Submodule.Quotient.mk_surjective K q with ⟨⟨y, hy⟩, rfl⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      change r * y ∈ mB ^ (k + 1)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hr hy
    let _ : Module κ Q :=
      { smul := fun c q => Quotient.liftOn' c (fun r => r • q) fun r1 r2 hr => by
          rw [← sub_eq_zero, ← sub_smul]
          exact hsmul_zero (r1 - r2) ((Submodule.quotientRel_def mB).mp hr) q
        one_smul := fun q => one_smul B q
        mul_smul := fun c1 c2 q => Quotient.inductionOn₂' c1 c2 fun r1 r2 => mul_smul r1 r2 q
        smul_zero := fun c => Quotient.inductionOn' c fun r => smul_zero r
        smul_add := fun c q1 q2 => Quotient.inductionOn' c fun r => smul_add r q1 q2
        add_smul := fun c1 c2 q => Quotient.inductionOn₂' c1 c2 fun r1 r2 => add_smul r1 r2 q
        zero_smul := fun q => zero_smul B q }
    have _ : IsScalarTower B κ Q :=
      IsScalarTower.of_algebraMap_smul fun r q => rfl
    let bas := Module.Basis.ofVectorSpace κ Q
    let reprB : Q ≃ₗ[B] (Module.Basis.ofVectorSpaceIndex κ Q →₀ κ) :=
      bas.repr.restrictScalars B
    let mulX : A →ₗ[B] A :=
      { toFun := fun a => x * a
        map_add' := fun a1 a2 => mul_add x a1 a2
        map_smul' := fun r a => by simp [Algebra.smul_def]; ring }
    have hκ_inj : Function.Injective (LinearMap.lTensor κ mulX) :=
      lTensor_quot_mul_injective π hker hx
    have hQ_inj : Function.Injective (LinearMap.lTensor Q mulX) := by
      classical
      let eF : TensorProduct B Q A ≃ₗ[B]
          (Module.Basis.ofVectorSpaceIndex κ Q →₀ TensorProduct B κ A) :=
        (LinearEquiv.rTensor A reprB).trans (TensorProduct.finsuppLeft B B κ A _)
      intro u1 u2 hu
      apply eF.injective
      ext idx
      apply hκ_inj
      have hnat : ∀ v : TensorProduct B Q A,
          LinearMap.lTensor κ mulX (eF v idx) = eF (LinearMap.lTensor Q mulX v) idx := by
        intro v
        refine TensorProduct.induction_on v (by simp) ?_ (fun s t hs ht => by simp [hs, ht])
        intro q a
        simp only [eF, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
          TensorProduct.finsuppLeft_apply_tmul, LinearMap.lTensor_tmul]
        rw [Finsupp.sum_apply, Finsupp.sum, map_sum (LinearMap.lTensor κ mulX),
          Finsupp.sum_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = idx <;> simp [hi]
      rw [hnat, hnat, hu]
    let subIk : TensorProduct B Ik A →ₗ[B] A :=
      (TensorProduct.lid B A).toLinearMap.comp (LinearMap.rTensor A Ik.subtype)
    have hsub_inj : Function.Injective subIk :=
      (TensorProduct.lid B A).injective.comp
        (Module.Flat.rTensor_preserves_injective_linearMap Ik.subtype Subtype.val_injective)
    intro z hz hxz
    rw [hmap k] at hz
    have hrange : z ∈ LinearMap.range subIk := by
      refine Submodule.span_induction ?_ ⟨0, map_zero _⟩
        (fun a1 a2 _ _ ⟨t1, ht1⟩ ⟨t2, ht2⟩ => ⟨t1 + t2, by rw [map_add, ht1, ht2]⟩)
        (fun a1 a2 _ ⟨t2, ht2⟩ => ?_) hz
      · rintro _ ⟨r, hr, rfl⟩
        exact ⟨TensorProduct.tmul B (⟨r, hr⟩ : Ik) (1 : A),
          by simp [subIk, Algebra.algebraMap_eq_smul_one]⟩
      · have hmulA :
            ∀ t : TensorProduct B Ik A, ∃ t' : TensorProduct B Ik A, subIk t' = a1 * subIk t := by
          intro t
          refine TensorProduct.induction_on t ⟨0, by simp⟩ ?_ ?_
          · intro r a; exact ⟨TensorProduct.tmul B r (a1 * a), by simp [subIk]⟩
          · rintro s1 s2 ⟨s1', hs1⟩ ⟨s2', hs2⟩
            exact ⟨s1' + s2', by rw [map_add, hs1, hs2, map_add, mul_add]⟩
        rcases hmulA t2 with ⟨t', ht'⟩
        exact ⟨t', ht'.trans (by rw [ht2, smul_eq_mul])⟩
    rcases hrange with ⟨t, rfl⟩
    have hxt : LinearMap.lTensor Ik mulX t = 0 := by
      apply hsub_inj
      rw [map_zero]
      have : subIk (LinearMap.lTensor Ik mulX t) = x * subIk t := by
        refine TensorProduct.induction_on t (by simp)
          (fun r a => by simp [subIk, mulX])
          (fun s1 s2 hs1 hs2 => by simp [hs1, hs2, mul_add])
      exact this.trans hxz
    have hqt : LinearMap.rTensor A (Submodule.mkQ K) t = 0 := by
      apply hQ_inj
      have hnat_mk : LinearMap.lTensor Q mulX (LinearMap.rTensor A (Submodule.mkQ K) t) =
          LinearMap.rTensor A (Submodule.mkQ K) (LinearMap.lTensor Ik mulX t) := by
        refine TensorProduct.induction_on t (by simp) (fun _ _ => rfl)
          (fun _ _ h1 h2 => by simp [h1, h2])
      rw [map_zero, hnat_mk, hxt, map_zero]
    have hexact : Function.Exact (LinearMap.rTensor A K.subtype)
        (LinearMap.rTensor A (Submodule.mkQ K)) :=
      rTensor_exact A (LinearMap.exact_subtype_mkQ K) (Submodule.mkQ_surjective K)
    rcases (hexact t).mp hqt with ⟨w, rfl⟩
    rw [hmap (k + 1)]
    refine TensorProduct.induction_on w (Ideal.zero_mem _) ?_
      (fun s1 s2 hs1 hs2 => by rw [map_add, map_add]; exact Ideal.add_mem _ hs1 hs2)
    intro r a
    change r.1.1 • a ∈ Ideal.map (algebraMap B A) Ik1
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right a _ (Ideal.mem_map_of_mem _ r.2)
  intro a1 a2 h
  rw [← sub_eq_zero]
  have hxz : x * (a1 - a2) = 0 := by rw [mul_sub, sub_eq_zero]; exact h
  have hall : ∀ k : ℕ, a1 - a2 ∈ mBA ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact hmulx k (a1 - a2) ih hxz
  have hmem : a1 - a2 ∈ ⨅ k : ℕ, (IsLocalRing.maximalIdeal A) ^ k :=
    Ideal.mem_iInf.mpr fun k => Ideal.pow_right_mono hmBA_le k (hall k)
  have hbot : (⨅ k : ℕ, (IsLocalRing.maximalIdeal A) ^ k) = ⊥ := by
    have h := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := A) (IsLocalRing.maximalIdeal A)
      (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    simpa [Ideal.smul_eq_mul] using h
  rwa [hbot, Ideal.mem_bot] at hmem

private lemma not_filtered_deformation : ¬ IsInducedByFilteredDeformation R0 4 J0 := by
  rintro ⟨B, hCB, hLB, hNB, hAB, b, _, hb0, A, hCA, hLA, hNA, hACA, hABA, hST, hFlat,
    I, π, hItop, _, hker, hImap, hpres⟩
  let _ := hCB; let _ := hLB; let _ := hNB; let _ := hAB
  let _ := hCA; let _ := hLA; let _ := hNA; let _ := hACA
  let _ := hABA; let _ := hST; let _ := hFlat
  rw [fiberIdeal_J0] at hpres
  have hjac : I ≤ Ideal.jacobson ⊥ :=
    (IsLocalRing.le_maximalIdeal hItop).trans (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  rcases graded_obstruction hjac hpres with ⟨a, _, hI5, hkill⟩
  have hpa0_ne : π (a 0) ≠ 0 := by
    intro h0
    have hm5 : mR0 ^ 5 ≤ Ideal.span ({π (a 0)} : Set R0) := by
      calc
        mR0 ^ 5 = (Ideal.map π.toRingHom I) ^ 5 := by rw [hImap]
        _ = Ideal.map π.toRingHom (I ^ 5) := (Ideal.map_pow π.toRingHom I 5).symm
        _ ≤ Ideal.map π.toRingHom (Ideal.span ({a 0} : Set A)) :=
            Ideal.map_mono (hI5.trans Ideal.mul_le_left)
        _ = Ideal.span ({π (a 0)} : Set R0) := by rw [Ideal.map_span]; simp
    rw [h0, Ideal.span_singleton_zero] at hm5
    have ht75 : t7 ^ 5 = 0 := Ideal.mem_bot.mp (hm5 (Ideal.pow_mem_pow t7_mem_mR0 5))
    exact pow_ne_zero 5 t7_ne_zero ht75
  have hregR : IsSMulRegular R0 (π (a 0)) :=
    fun x y h => mul_left_cancel₀ hpa0_ne h
  have hregA : IsSMulRegular A (a 0) :=
    isSMulRegular_of_flat_local π.toRingHom hker hregR
  exact hb0 (hkill hregA)

/-! ### Section 6: Refuting generic-fiber deformations and main disproof -/

private lemma flat_poly_smulRegular {M : Type} [AddCommGroup M] [Module (Polynomial ℂ) M]
    [Module.Flat (Polynomial ℂ) M] {q : Polynomial ℂ} (hq : q ≠ 0) :
    IsSMulRegular M q := by
  let f : Polynomial ℂ →ₗ[Polynomial ℂ] Polynomial ℂ :=
    LinearMap.mulLeft (Polynomial ℂ) q
  have hfinj : Function.Injective f := fun p1 p2 h => mul_left_cancel₀ hq h
  have hrinj : Function.Injective (LinearMap.rTensor M f) :=
    Module.Flat.rTensor_preserves_injective_linearMap f hfinj
  let lid := TensorProduct.lid (Polynomial ℂ) M
  intro m1 m2 hm
  apply lid.symm.injective
  apply hrinj
  apply lid.injective
  have : ∀ m : M, lid (LinearMap.rTensor M f (lid.symm m)) = q • m := fun m => by
    change lid (TensorProduct.tmul (Polynomial ℂ) (q * 1) m) = q • m
    simp [lid]
  rw [this, this]; exact hm

private lemma sectionMaxIdeal_eq {T : Type} [CommRing T] [Algebra (Polynomial ℂ) T]
    (σ : T →ₐ[Polynomial ℂ] Polynomial ℂ) (c : ℂ) :
    RingHom.ker ((Polynomial.evalRingHom c).comp σ.toRingHom) =
      RingHom.ker σ.toRingHom ⊔
        Ideal.span ({algebraMap (Polynomial ℂ) T (Polynomial.X - Polynomial.C c)} : Set T) := by
  apply le_antisymm
  · intro t ht
    change (σ t).eval c = 0 at ht
    rcases Polynomial.dvd_iff_isRoot.mpr ht with ⟨q, hq⟩
    have hsplit : t = (t - algebraMap (Polynomial ℂ) T ((Polynomial.X - Polynomial.C c) * q)) +
        algebraMap (Polynomial ℂ) T (Polynomial.X - Polynomial.C c) *
          algebraMap (Polynomial ℂ) T q := by
      rw [map_mul]; ring
    rw [hsplit]
    refine Submodule.add_mem_sup ?_ (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)
    change σ _ = 0
    rw [map_sub, AlgHom.commutes, hq]; exact sub_self _
  · refine sup_le (fun t ht => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · change (σ t).eval c = 0
      have : σ t = 0 := ht; simp [this]
    · change (σ (algebraMap (Polynomial ℂ) T (Polynomial.X - Polynomial.C c))).eval c = 0
      rw [AlgHom.commutes]; simp

private lemma sectionMaxIdeal_isMaximal {T : Type} [CommRing T] [Algebra (Polynomial ℂ) T]
    (σ : T →ₐ[Polynomial ℂ] Polynomial ℂ) (c : ℂ) :
    (RingHom.ker ((Polynomial.evalRingHom c).comp σ.toRingHom)).IsMaximal := by
  have hsurj : Function.Surjective ((Polynomial.evalRingHom c).comp σ.toRingHom) := fun z =>
    ⟨algebraMap (Polynomial ℂ) T (Polynomial.C z), by
      change (σ (algebraMap (Polynomial ℂ) T (Polynomial.C z))).eval c = z
      rw [AlgHom.commutes]; simp⟩
  exact Ideal.Quotient.maximal_of_isField _
    ((RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField ℂ))

private lemma exists_regular_in_ker_sigma {T : Type} [CommRing T] [IsNoetherianRing T]
    [Algebra ℂ T] [Algebra (Polynomial ℂ) T] [IsScalarTower ℂ (Polynomial ℂ) T]
    (σ : T →ₐ[Polynomial ℂ] Polynomial ℂ) (hP0 : (sectionFiberIdeal T σ 0).IsPrime)
    (eR : AdicCompletion
      (IsLocalRing.maximalIdeal (Localization.AtPrime (sectionFiberIdeal T σ 0)))
      (Localization.AtPrime (sectionFiberIdeal T σ 0)) ≃ₐ[ℂ] R0) :
    ∃ f ∈ RingHom.ker σ.toRingHom,
      IsSMulRegular (Localization.AtPrime (sectionFiberIdeal T σ 0))
        (algebraMap
          (T ⧸ Ideal.span ({algebraMap (Polynomial ℂ) T (Polynomial.X - Polynomial.C 0)} : Set T))
          (Localization.AtPrime (sectionFiberIdeal T σ 0))
          (Ideal.Quotient.mk
            (Ideal.span ({algebraMap (Polynomial ℂ) T (Polynomial.X - Polynomial.C 0)} : Set T))
            f)) := by
  let J0T : Ideal T :=
    Ideal.span ({algebraMap (Polynomial ℂ) T (Polynomial.X - Polynomial.C 0)} : Set T)
  let T0 : Type := T ⧸ J0T
  let P0 : Ideal T0 := sectionFiberIdeal T σ 0
  let L0 : Type := Localization.AtPrime P0
  let mL : Ideal L0 := IsLocalRing.maximalIdeal L0
  have : IsNoetherianRing T0 := Ideal.Quotient.isNoetherianRing J0T
  have : IsNoetherianRing L0 := IsLocalization.isNoetherianRing P0.primeCompl L0 inferInstance
  let toComp : L0 →+* AdicCompletion mL L0 := algebraMap L0 (AdicCompletion mL L0)
  have hcomp_inj : Function.Injective toComp := by
    intro x y hxy
    rw [← sub_eq_zero]
    have h0 : toComp (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    have hall : ∀ k : ℕ, x - y ∈ mL ^ k := fun k => by
      have hk := congrArg (fun z : AdicCompletion mL L0 => z.val k) h0
      have hk' : Submodule.Quotient.mk (p := mL ^ k • (⊤ : Submodule L0 L0)) (x - y) = 0 := hk
      simpa [Ideal.smul_eq_mul] using (Submodule.Quotient.mk_eq_zero _).mp hk'
    have hbot : (⨅ k : ℕ, mL ^ k) = ⊥ := by
      have h := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := L0) mL
        (IsLocalRing.maximalIdeal.isMaximal L0).ne_top
      simpa [Ideal.smul_eq_mul] using h
    have hmem : x - y ∈ ⨅ k : ℕ, mL ^ k := Ideal.mem_iInf.mpr hall
    rwa [hbot, Ideal.mem_bot] at hmem
  have : IsDomain L0 :=
    Function.Injective.isDomain (eR.toRingHom.comp toComp) (eR.injective.comp hcomp_inj)
  have hmL_ne : mL ≠ ⊥ := by
    intro hmbot
    have hisfL : IsField L0 := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmbot)
    have hsurjC : Function.Surjective toComp := by
      intro z
      rcases Submodule.Quotient.mk_surjective _ (z.val 1) with ⟨a0, hspec⟩
      refine ⟨a0, ?_⟩
      apply Subtype.ext; ext k
      rcases k with _ | k
      · rcases Submodule.Quotient.mk_surjective _ (z.val 0) with ⟨w, hw⟩
        rw [← hw]
        change Submodule.Quotient.mk (p := mL ^ 0 • (⊤ : Submodule L0 L0)) a0 =
          Submodule.Quotient.mk (p := mL ^ 0 • (⊤ : Submodule L0 L0)) w
        rw [Submodule.Quotient.eq]; simp
      · have htr := z.prop (show 1 ≤ k + 1 by omega)
        rcases Submodule.Quotient.mk_surjective _ (z.val (k + 1)) with ⟨w, hw⟩
        have htr' : Submodule.Quotient.mk (p := mL ^ 1 • (⊤ : Submodule L0 L0)) w =
            Submodule.Quotient.mk (p := mL ^ 1 • (⊤ : Submodule L0 L0)) a0 := by
          have h1 : AdicCompletion.transitionMap mL L0 (show 1 ≤ k + 1 by omega)
              (Submodule.Quotient.mk w) = z.val 1 := by rw [hw]; exact htr
          exact h1.trans hspec.symm
        have hweq : w = a0 := by
          have hm := (Submodule.Quotient.eq _).mp htr'
          rw [pow_one, hmbot, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at hm
          exact hm
        rw [← hw, hweq]; rfl
    have heq : L0 ≃+* R0 :=
      (RingEquiv.ofBijective toComp ⟨hcomp_inj, hsurjC⟩).trans eR.toRingEquiv
    have ht7neL : heq.symm t7 ≠ 0 := fun h => t7_ne_zero (by simpa using congrArg heq h)
    rcases hisfL.mul_inv_cancel ht7neL with ⟨v, hv⟩
    have hu7 : IsUnit t7 := isUnit_iff_exists_inv.mpr ⟨heq v, by
      rw [← heq.apply_symm_apply t7, ← map_mul, hv, map_one]⟩
    exact ((isUnit_R0_iff t7).mp hu7) ((mem_mR0_iff t7).mp t7_mem_mR0)
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hmL_ne with ⟨z, hzm, hz0⟩
  rcases IsLocalization.mk'_surjective P0.primeCompl z with ⟨⟨y, s⟩, rfl⟩
  have hyP : y ∈ P0 := by
    by_contra hnot
    have hu : IsUnit (IsLocalization.mk' L0 y s) := by
      refine ⟨⟨IsLocalization.mk' L0 y s, IsLocalization.mk' L0 s.1 ⟨y, hnot⟩,
        IsLocalization.mk'_mul_mk'_eq_one' _ _ hnot, ?_⟩, rfl⟩
      rw [mul_comm]; exact IsLocalization.mk'_mul_mk'_eq_one' _ _ hnot
    exact IsLocalRing.notMem_maximalIdeal.mpr hu hzm
  have hy_ne : algebraMap T0 L0 y ≠ 0 := by
    intro h0; apply hz0
    dsimp only; rw [IsLocalization.mk'_eq_mul_mk'_one, h0, zero_mul]
  rcases (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk J0T)
    Ideal.Quotient.mk_surjective).mp hyP with ⟨t, ht, rfl⟩
  rw [sectionMaxIdeal_eq σ 0] at ht
  rcases Submodule.mem_sup.mp ht with ⟨f, hf, j, hj, rfl⟩
  have hj0 : Ideal.Quotient.mk J0T j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
  rw [map_add, hj0, add_zero] at hy_ne
  exact ⟨f, hf, fun x y h => mul_left_cancel₀ hy_ne h⟩

private lemma smulRegular_of_mod_regular {U : Type} [CommRing U] [IsLocalRing U]
    [IsNoetherianRing U] {sU fU : U} (hsM : sU ∈ IsLocalRing.maximalIdeal U)
    (hsR : IsSMulRegular U sU)
    (hmod : ∀ u : U, fU * u ∈ Ideal.span ({sU} : Set U) → u ∈ Ideal.span ({sU} : Set U)) :
    IsSMulRegular U fU := by
  intro u1 u2 hu
  rw [← sub_eq_zero]
  have hfu : fU * (u1 - u2) = 0 := by
    have hu' : fU * u1 = fU * u2 := hu
    rw [mul_sub, sub_eq_zero]; exact hu'
  have hpow : ∀ k : ℕ, ∃ w : U, u1 - u2 = sU ^ k * w := by
    intro k
    induction k with
    | zero => exact ⟨u1 - u2, by simp⟩
    | succ k ih =>
      rcases ih with ⟨w, hw⟩
      have hfw : fU * w = 0 := (hsR.pow k) (by
        change sU ^ k * (fU * w) = sU ^ k * 0
        rw [mul_zero, show sU ^ k * (fU * w) = fU * (sU ^ k * w) by ring, ← hw, hfu])
      rcases Ideal.mem_span_singleton.mp
        (hmod w (by rw [hfw]; exact Ideal.zero_mem _)) with ⟨w', rfl⟩
      exact ⟨w', by rw [hw, pow_succ]; ring⟩
  have hmem : u1 - u2 ∈ ⨅ k : ℕ, (IsLocalRing.maximalIdeal U) ^ k :=
    Ideal.mem_iInf.mpr fun k => by
      rcases hpow k with ⟨w, hw⟩
      rw [hw]; exact Ideal.mul_mem_right w _ (Ideal.pow_mem_pow hsM k)
  have hbot : (⨅ k : ℕ, (IsLocalRing.maximalIdeal U) ^ k) = ⊥ := by
    have h := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := U) (IsLocalRing.maximalIdeal U)
      (IsLocalRing.maximalIdeal.isMaximal U).ne_top
    simpa [Ideal.smul_eq_mul] using h
  rwa [hbot, Ideal.mem_bot] at hmem

private lemma exists_away_regular {T : Type} [CommRing T] [IsNoetherianRing T]
    {M0 : Ideal T} (hM0p : M0.IsPrime) {f : T}
    (hfU : IsSMulRegular (Localization.AtPrime M0) (algebraMap T (Localization.AtPrime M0) f)) :
    ∃ g : T, g ∉ M0 ∧ IsSMulRegular (Localization.Away g)
      (algebraMap T (Localization.Away g) f) := by
  classical
  let U : Type := Localization.AtPrime M0
  let annF : Ideal T :=
    { carrier := { t : T | f * t = 0 }
      add_mem' := fun {a b} ha hb => by change f * (a + b) = 0; rw [mul_add, ha, hb, add_zero]
      zero_mem' := mul_zero f
      smul_mem' := fun r {a} ha => by change f * (r * a) = 0; rw [mul_left_comm, ha, mul_zero] }
  rcases (IsNoetherian.noetherian annF : annF.FG) with ⟨Sann, hSann⟩
  have hkill_elem : ∀ y : T, y ∈ Sann → ∃ m : T, m ∉ M0 ∧ m * y = 0 := by
    intro y hy
    have hyA : f * y = 0 := by change y ∈ annF; rw [← hSann]; exact Ideal.subset_span hy
    have hyU : algebraMap T U y = 0 := hfU (by
      change algebraMap T U f * algebraMap T U y = algebraMap T U f * 0
      rw [mul_zero, ← map_mul, hyA, map_zero])
    rcases (IsLocalization.map_eq_zero_iff M0.primeCompl U y).mp hyU with ⟨m, hm⟩
    exact ⟨m.1, m.2, hm⟩
  choose gFn hgFn_not hgFn_mul using hkill_elem
  let g : T := Finset.prod Sann.attach fun y => gFn y.1 y.2
  have hg_not : g ∉ M0 := by
    have hall : ∀ s : Finset { y : T // y ∈ Sann },
        (Finset.prod s fun y => gFn y.1 y.2) ∉ M0 := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · rw [Finset.prod_empty]
        exact fun h1 => hM0p.ne_top (Ideal.eq_top_of_isUnit_mem M0 h1 isUnit_one)
      · intro a s has ih
        rw [Finset.prod_insert has]
        exact fun h => (hM0p.mem_or_mem h).elim (hgFn_not a.1 a.2) ih
    exact hall Sann.attach
  have hg_ann : ∀ t : T, f * t = 0 → g * t = 0 := by
    intro t ht
    have htA : t ∈ Ideal.span (Sann : Set T) := by change t ∈ annF at ht; rwa [← hSann] at ht
    refine Submodule.span_induction ?_ (mul_zero g)
      (fun a b _ _ ha hb => by rw [mul_add, ha, hb, add_zero])
      (fun r a _ ha => by change g * (r * a) = 0; rw [mul_left_comm, ha, mul_zero]) htA
    intro y hy
    rcases Finset.dvd_prod_of_mem (fun z : { z : T // z ∈ Sann } => gFn z.1 z.2)
      (Finset.mem_attach Sann ⟨y, hy⟩) with ⟨q, hq⟩
    change (∏ i ∈ Sann.attach, gFn i.1 i.2) * y = 0
    rw [hq, mul_comm (gFn y hy) q, mul_assoc, hgFn_mul y hy, mul_zero]
  refine ⟨g, hg_not, fun z1 z2 hz => ?_⟩
  let Tg : Type := Localization.Away g
  rw [← sub_eq_zero]
  have hfz : algebraMap T Tg f * (z1 - z2) = 0 := by
    have hz' : algebraMap T Tg f * z1 = algebraMap T Tg f * z2 := hz
    rw [mul_sub, sub_eq_zero]; exact hz'
  rcases IsLocalization.mk'_surjective (Submonoid.powers g) (z1 - z2) with ⟨⟨t, sg⟩, htsg⟩
  dsimp only at htsg
  rw [← htsg] at hfz ⊢
  have h0 : algebraMap T Tg (f * t) = 0 := by
    have h1 := congrArg (· * algebraMap T Tg sg.1) hfz
    rw [zero_mul, mul_assoc, IsLocalization.mk'_spec, ← map_mul] at h1
    exact h1
  rcases (IsLocalization.map_eq_zero_iff (Submonoid.powers g) Tg (f * t)).mp h0 with ⟨mg, hk⟩
  rcases mg.2 with ⟨k, hmgk⟩
  rw [← hmgk] at hk
  have hgk1 : g ^ (k + 1) * t = 0 := by
    rw [pow_succ', mul_assoc]; exact hg_ann _ (by rw [← mul_left_comm]; exact hk)
  rw [IsLocalization.mk'_eq_zero_iff]
  exact ⟨⟨g ^ (k + 1), k + 1, rfl⟩, hgk1⟩

private lemma regular_at_central_stalk {T : Type} [CommRing T] [IsNoetherianRing T]
    [Algebra ℂ T] [Algebra (Polynomial ℂ) T] [IsScalarTower ℂ (Polynomial ℂ) T]
    [Module.Flat (Polynomial ℂ) T] (σ : T →ₐ[Polynomial ℂ] Polynomial ℂ)
    (hP0 : (sectionFiberIdeal T σ 0).IsPrime)
    [hM0p : (RingHom.ker ((Polynomial.evalRingHom (0 : ℂ)).comp σ.toRingHom)).IsPrime]
    {f : T}
    (hfL0 : IsSMulRegular (Localization.AtPrime (sectionFiberIdeal T σ 0))
      (algebraMap _ (Localization.AtPrime (sectionFiberIdeal T σ 0))
        (Ideal.Quotient.mk
          (Ideal.span ({algebraMap (Polynomial ℂ) T
            (Polynomial.X - Polynomial.C (0 : ℂ))} : Set T)) f))) :
    IsSMulRegular
      (Localization.AtPrime (RingHom.ker ((Polynomial.evalRingHom (0 : ℂ)).comp σ.toRingHom)))
      (algebraMap T
        (Localization.AtPrime
          (RingHom.ker ((Polynomial.evalRingHom (0 : ℂ)).comp σ.toRingHom))) f) := by
  let _ := hP0
  let s0 : T := algebraMap (Polynomial ℂ) T (Polynomial.X - Polynomial.C 0)
  let M0 : Ideal T := RingHom.ker ((Polynomial.evalRingHom (0 : ℂ)).comp σ.toRingHom)
  let U : Type := Localization.AtPrime M0
  have _ : IsNoetherianRing U := IsLocalization.isNoetherianRing M0.primeCompl U inferInstance
  have _ : Module.Flat (Polynomial ℂ) U := Module.Flat.trans (Polynomial ℂ) T U
  have hs0_mem : s0 ∈ M0 := by
    change s0 ∈ RingHom.ker ((Polynomial.evalRingHom 0).comp σ.toRingHom)
    rw [sectionMaxIdeal_eq σ 0]; exact Submodule.mem_sup_right (Ideal.subset_span rfl)
  let sU : U := algebraMap T U s0
  let fU : U := algebraMap T U f
  have hsU_reg : IsSMulRegular U sU := by
    have hq : (Polynomial.X - Polynomial.C (0 : ℂ)) ≠ 0 := by simp
    intro u1 u2 h
    exact flat_poly_smulRegular hq (M := U) (by
      simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial ℂ) T U, sU, s0] using h)
  have hfU_mod : ∀ u : U, fU * u ∈ Ideal.span ({sU} : Set U) → u ∈ Ideal.span ({sU} : Set U) := by
    intro u hu
    rw [Ideal.mem_span_singleton] at hu ⊢
    rcases hu with ⟨w, hw⟩
    rcases IsLocalization.mk'_surjective M0.primeCompl u with ⟨⟨tu, mu⟩, htu⟩
    rcases IsLocalization.mk'_surjective M0.primeCompl w with ⟨⟨tw, mw⟩, htw⟩
    dsimp only at htu htw
    rw [← htu] at hw ⊢
    rw [← htw] at hw
    have heqU : IsLocalization.mk' U (f * tu) mu = IsLocalization.mk' U (s0 * tw) mw := by
      have h1 : fU * IsLocalization.mk' U tu mu = IsLocalization.mk' U (f * tu) mu :=
        IsLocalization.mul_mk'_eq_mk'_of_mul f tu mu
      have h2 : sU * IsLocalization.mk' U tw mw = IsLocalization.mk' U (s0 * tw) mw :=
        IsLocalization.mul_mk'_eq_mk'_of_mul s0 tw mw
      rwa [← h1, ← h2]
    rcases (IsLocalization.eq_iff_exists M0.primeCompl U).mp
      (IsLocalization.mk'_eq_iff_eq.mp heqU) with ⟨m1, hm1⟩
    let Q0 : Type := T ⧸ Ideal.span ({s0} : Set T)
    let mk0 : T →+* Q0 := Ideal.Quotient.mk (Ideal.span ({s0} : Set T))
    let P0 : Ideal Q0 := sectionFiberIdeal T σ 0
    let L0 : Type := Localization.AtPrime P0
    have hnotP : ∀ m : M0.primeCompl, mk0 m.1 ∈ P0.primeCompl := fun m hm => by
      rcases (Ideal.mem_map_iff_of_surjective mk0 Ideal.Quotient.mk_surjective).mp hm with
        ⟨t', ht', hteq⟩
      have hdiff : m.1 - t' ∈ M0 :=
        ((Ideal.span_singleton_le_iff_mem M0).mpr hs0_mem) (Ideal.Quotient.eq.mp hteq.symm)
      exact m.2 (by have := M0.add_mem hdiff ht'; simpa using this)
    have hzeroL : algebraMap Q0 L0 (mk0 f) * algebraMap Q0 L0 (mk0 tu) = 0 := by
      have hmk := congrArg (fun z => algebraMap Q0 L0 (mk0 z)) hm1
      have hs00 : mk0 s0 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simp only [map_mul, hs00, zero_mul, mul_zero] at hmk
      have hunit : IsUnit (algebraMap Q0 L0 (mk0 m1.1) * algebraMap Q0 L0 (mk0 mw.1)) :=
        (IsLocalization.map_units L0 ⟨mk0 m1.1, hnotP m1⟩).mul
          (IsLocalization.map_units L0 ⟨mk0 mw.1, hnotP mw⟩)
      rcases hunit with ⟨vu, hvu⟩
      have hreorder : (algebraMap Q0 L0 (mk0 m1.1) * algebraMap Q0 L0 (mk0 mw.1)) *
          (algebraMap Q0 L0 (mk0 f) * algebraMap Q0 L0 (mk0 tu)) = 0 := by
        calc _ = algebraMap Q0 L0 (mk0 m1.1) * (algebraMap Q0 L0 (mk0 mw.1) *
              (algebraMap Q0 L0 (mk0 f) * algebraMap Q0 L0 (mk0 tu))) := by ring
          _ = 0 := by simpa [mul_assoc] using hmk
      have hmulv := congrArg (vu.inv * ·) hreorder
      rw [mul_zero, ← mul_assoc, ← hvu, vu.inv_val, one_mul] at hmulv
      exact hmulv
    have htu0 : algebraMap Q0 L0 (mk0 tu) = 0 := hfL0 (by
      change algebraMap Q0 L0 (mk0 f) * algebraMap Q0 L0 (mk0 tu) =
        algebraMap Q0 L0 (mk0 f) * 0
      rw [mul_zero]; exact hzeroL)
    rcases (IsLocalization.map_eq_zero_iff P0.primeCompl L0 _).mp htu0 with ⟨sp, hsp⟩
    rcases Ideal.Quotient.mk_surjective sp.1 with ⟨m2, hm2⟩
    have hm2_not : m2 ∈ M0.primeCompl := fun hm2M =>
      sp.2 (hm2 ▸ Ideal.mem_map_of_mem mk0 hm2M)
    have hmem0 : m2 * tu ∈ Ideal.span ({s0} : Set T) :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul, hm2]; exact hsp)
    rcases Ideal.mem_span_singleton.mp hmem0 with ⟨q, hq⟩
    let m2mu : M0.primeCompl := ⟨m2, hm2_not⟩ * mu
    refine ⟨IsLocalization.mk' U q m2mu, ?_⟩
    have hsq : sU * IsLocalization.mk' U q m2mu = IsLocalization.mk' U (s0 * q) m2mu :=
      IsLocalization.mul_mk'_eq_mk'_of_mul s0 q m2mu
    rw [hsq, ← hq]
    apply IsLocalization.mk'_eq_of_eq
    change mu.1 * (m2 * tu) = (m2 * mu.1) * tu
    ring
  have hsU_max : sU ∈ IsLocalRing.maximalIdeal U :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff U M0 s0).mpr hs0_mem
  exact smulRegular_of_mod_regular hsU_max hsU_reg hfU_mod

private lemma regular_at_nearby_fiber {T : Type} [CommRing T]
    [Algebra ℂ T] [Algebra (Polynomial ℂ) T] [IsScalarTower ℂ (Polynomial ℂ) T]
    (σ : T →ₐ[Polynomial ℂ] Polynomial ℂ) {f g : T} {c : ℂ}
    (hPc : (sectionFiberIdeal T σ c).IsPrime)
    (hc_not2 : (σ g).eval c ≠ 0)
    (hfg_mod_qc : ∀ z : Localization.Away g,
      algebraMap T (Localization.Away g) f * z ∈
        Ideal.span ({algebraMap (Polynomial ℂ) (Localization.Away g)
          (Polynomial.X - Polynomial.C c)} : Set (Localization.Away g)) →
      z ∈ Ideal.span ({algebraMap (Polynomial ℂ) (Localization.Away g)
          (Polynomial.X - Polynomial.C c)} : Set (Localization.Away g))) :
    IsSMulRegular (Localization.AtPrime (sectionFiberIdeal T σ c))
      (algebraMap _ (Localization.AtPrime (sectionFiberIdeal T σ c))
        (Ideal.Quotient.mk
          (Ideal.span ({algebraMap (Polynomial ℂ) T
            (Polynomial.X - Polynomial.C c)} : Set T)) f)) := by
  let _ := hPc
  let Tg : Type := Localization.Away g
  let fg : Tg := algebraMap T Tg f
  let qTg : Tg := algebraMap (Polynomial ℂ) Tg (Polynomial.X - Polynomial.C c)
  let sc : T := algebraMap (Polynomial ℂ) T (Polynomial.X - Polynomial.C c)
  let Qc : Type := T ⧸ Ideal.span ({sc} : Set T)
  let mkc : T →+* Qc := Ideal.Quotient.mk (Ideal.span ({sc} : Set T))
  let Pc : Ideal Qc := sectionFiberIdeal T σ c
  let Lc : Type := Localization.AtPrime Pc
  let fc : Lc := algebraMap Qc Lc (mkc f)
  have hqeq : qTg = algebraMap T Tg sc :=
    IsScalarTower.algebraMap_apply (Polynomial ℂ) T Tg _
  have hg_in_compl : mkc g ∈ Pc.primeCompl := by
    intro hgP
    rcases (Ideal.mem_map_iff_of_surjective mkc Ideal.Quotient.mk_surjective).mp hgP with
      ⟨t', ht', hteq⟩
    have hdiff : g - t' ∈ Ideal.span ({sc} : Set T) := Ideal.Quotient.eq.mp hteq.symm
    have hscM : sc ∈ RingHom.ker ((Polynomial.evalRingHom c).comp σ.toRingHom) := by
      rw [sectionMaxIdeal_eq σ c]; exact Submodule.mem_sup_right (Ideal.subset_span rfl)
    have hgM : g ∈ RingHom.ker ((Polynomial.evalRingHom c).comp σ.toRingHom) := by
      have := (RingHom.ker ((Polynomial.evalRingHom c).comp σ.toRingHom)).add_mem
        (((Ideal.span_singleton_le_iff_mem _).mpr hscM) hdiff) ht'
      simpa using this
    exact hc_not2 hgM
  intro x1 x2 hx
  rw [← sub_eq_zero]
  have hfx : fc * (x1 - x2) = 0 := by
    have hx' : fc * x1 = fc * x2 := hx
    rw [mul_sub, sub_eq_zero]; exact hx'
  rcases IsLocalization.mk'_surjective Pc.primeCompl (x1 - x2) with ⟨⟨y, sy⟩, hysy⟩
  dsimp only at hysy
  rw [← hysy] at hfx ⊢
  rcases Ideal.Quotient.mk_surjective y with ⟨ty, rfl⟩
  have hmul0 : algebraMap Qc Lc (mkc (f * ty)) = 0 := by
    have h1 := congrArg (· * algebraMap Qc Lc sy.1) hfx
    rw [zero_mul, mul_assoc, IsLocalization.mk'_spec] at h1
    change algebraMap Qc Lc (mkc f) * algebraMap Qc Lc (mkc ty) = 0 at h1
    rw [← map_mul, ← map_mul] at h1
    exact h1
  rcases (IsLocalization.map_eq_zero_iff Pc.primeCompl Lc _).mp hmul0 with ⟨sp, hsp⟩
  rcases Ideal.Quotient.mk_surjective sp.1 with ⟨m, hm⟩
  have hmem_sc : m * (f * ty) ∈ Ideal.span ({sc} : Set T) :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul, hm]; exact hsp)
  rcases Ideal.mem_span_singleton.mp hmem_sc with ⟨w, hw⟩
  have hTg_mem : fg * algebraMap T Tg (m * ty) ∈ Ideal.span ({qTg} : Set Tg) := by
    refine Ideal.mem_span_singleton.mpr ⟨algebraMap T Tg w, ?_⟩
    change algebraMap T Tg f * algebraMap T Tg (m * ty) = qTg * algebraMap T Tg w
    rw [hqeq, ← map_mul, ← map_mul, ← hw]; congr 1; ring
  rcases Ideal.mem_span_singleton.mp (hfg_mod_qc _ hTg_mem) with ⟨ug, hug⟩
  rcases IsLocalization.mk'_surjective (Submonoid.powers g) ug with ⟨⟨tu, mgu⟩, htug⟩
  dsimp only at htug
  rcases mgu.2 with ⟨k, hmguk⟩
  let gkS : Submonoid.powers g := ⟨g ^ k, ⟨k, rfl⟩⟩
  have hmguk' : gkS = mgu := Subtype.ext hmguk
  rw [← htug, ← hmguk'] at hug
  have hgk_eq : algebraMap T Tg (g ^ k * (m * ty)) = algebraMap T Tg (sc * tu) := by
    have h1 := congrArg (· * algebraMap T Tg (g ^ k)) hug
    change algebraMap T Tg (m * ty) * algebraMap T Tg (g ^ k) =
      (qTg * IsLocalization.mk' Tg tu gkS) * algebraMap T Tg (g ^ k) at h1
    have hsp' : IsLocalization.mk' Tg tu gkS * algebraMap T Tg (g ^ k) = algebraMap T Tg tu :=
      IsLocalization.mk'_spec Tg tu gkS
    rw [hqeq, mul_assoc, hsp', ← map_mul, ← map_mul] at h1
    rw [← h1]; congr 1; ring
  rcases (IsLocalization.eq_iff_exists (Submonoid.powers g) Tg).mp hgk_eq with ⟨mgj, hj⟩
  rcases mgj.2 with ⟨j, hmgjj⟩
  rw [← hmgjj] at hj
  have hmk0 : mkc (g ^ (j + k)) * sp.1 * mkc ty = 0 := by
    rw [← hm, ← map_mul, ← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    refine Ideal.mem_span_singleton.mpr ⟨g ^ j * tu, ?_⟩
    calc g ^ (j + k) * m * ty = g ^ j * (g ^ k * (m * ty)) := by rw [pow_add]; ring
      _ = g ^ j * (sc * tu) := hj
      _ = sc * (g ^ j * tu) := by ring
  have hprod_compl : mkc (g ^ (j + k)) * sp.1 ∈ Pc.primeCompl := by
    rw [map_pow]
    exact Pc.primeCompl.mul_mem (Pc.primeCompl.pow_mem hg_in_compl (j + k)) sp.2
  rw [IsLocalization.mk'_eq_zero_iff]
  exact ⟨⟨mkc (g ^ (j + k)) * sp.1, hprod_compl⟩, hmk0⟩

private lemma not_fiber_deformation : ¬ IsInducedByFiberDeformation R0 4 J0 := by
  rintro ⟨T, hCT, hNT, hACT, hAPT, hST, hFlat, σ, p, δ, hP0, _, hpne, hδ, ⟨eR⟩, hfib⟩
  let _ := hCT; let _ := hNT; let _ := hACT; let _ := hAPT; let _ := hST; let _ := hFlat
  rcases exists_regular_in_ker_sigma σ hP0 eR with ⟨f, hfker, hfL0⟩
  have hM0p : (RingHom.ker ((Polynomial.evalRingHom (0 : ℂ)).comp σ.toRingHom)).IsPrime :=
    (sectionMaxIdeal_isMaximal σ 0).isPrime
  have hfU_reg := @regular_at_central_stalk T _ _ _ _ _ _ σ hP0 hM0p f hfL0
  rcases exists_away_regular hM0p hfU_reg with ⟨g, hg_not, hfg_reg⟩
  let Tg : Type := Localization.Away g
  have : IsNoetherianRing Tg :=
    IsLocalization.isNoetherianRing (Submonoid.powers g) Tg inferInstance
  let fg : Tg := algebraMap T Tg f
  let Qf : Type := Tg ⧸ Ideal.span ({fg} : Set Tg)
  let AP : Set (Ideal Tg) := associatedPrimes Tg Qf
  have hAP_fin : AP.Finite := associatedPrimes.finite Tg Qf
  let qTg : ℂ → Tg := fun c =>
    algebraMap (Polynomial ℂ) Tg (Polynomial.X - Polynomial.C c)
  have hbad1_fin : { c : ℂ | ∃ Q ∈ AP, qTg c ∈ Q }.Finite := by
    have hsub : ∀ Q ∈ AP, { c : ℂ | qTg c ∈ Q }.Subsingleton := by
      intro Q hQ c1 hc1 c2 hc2
      have hQp : Q.IsPrime := hQ.isPrime
      by_contra hne
      have hdiff : qTg c1 - qTg c2 ∈ Q := Q.sub_mem hc1 hc2
      have heq : qTg c1 - qTg c2 = algebraMap (Polynomial ℂ) Tg (Polynomial.C (c2 - c1)) := by
        simp [qTg, ← map_sub]
      rw [heq] at hdiff
      have hunit : IsUnit (algebraMap (Polynomial ℂ) Tg (Polynomial.C (c2 - c1))) :=
        ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))).map Polynomial.C).map _
      exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q hdiff hunit)
    have heq_set : { c : ℂ | ∃ Q ∈ AP, qTg c ∈ Q } = ⋃ Q ∈ AP, { c : ℂ | qTg c ∈ Q } := by
      ext c; simp
    rw [heq_set]
    exact hAP_fin.biUnion fun Q hQ => (hsub Q hQ).finite
  have hσg_ne : σ g ≠ 0 := fun h => hg_not (by change (σ g).eval 0 = 0; simp [h])
  have hbad2_fin : { c : ℂ | (σ g).eval c = 0 }.Finite :=
    (σ g).roots.toFinset.finite_toSet.subset fun c hc =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hσg_ne).mpr hc)
  have hbad3_fin : { c : ℂ | p.eval c = 0 }.Finite :=
    p.roots.toFinset.finite_toSet.subset fun c hc =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr hc)
  let Bad : Set ℂ := { c : ℂ | ∃ Q ∈ AP, qTg c ∈ Q } ∪
    { c : ℂ | (σ g).eval c = 0 } ∪ { c : ℂ | p.eval c = 0 }
  have hBad_fin : Bad.Finite := (hbad1_fin.union hbad2_fin).union hbad3_fin
  let seq : ℕ → ℂ := fun n => ((δ / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hseq_inj : Function.Injective seq := by
    intro n1 n2 h
    have hr : δ / ((n1 : ℝ) + 2) = δ / ((n2 : ℝ) + 2) := Complex.ofReal_injective h
    have hd1 : (0 : ℝ) < (n1 : ℝ) + 2 := by positivity
    have hd2 : (0 : ℝ) < (n2 : ℝ) + 2 := by positivity
    rw [div_eq_div_iff hd1.ne' hd2.ne'] at hr
    have hlin : (n1 : ℝ) = (n2 : ℝ) := by nlinarith
    exact_mod_cast hlin
  obtain ⟨n0, hn0⟩ : ∃ n : ℕ, seq n ∉ Bad := by
    by_contra hall
    push Not at hall
    exact Set.infinite_univ ((hBad_fin.preimage hseq_inj.injOn).subset fun n _ => hall n)
  let c : ℂ := seq n0
  have hc_ne : c ≠ 0 := by
    have : (0 : ℝ) < δ / ((n0 : ℝ) + 2) := by positivity
    exact Complex.ofReal_ne_zero.mpr this.ne'
  have hc_norm : ‖c‖ < δ := by
    have hpos : (0 : ℝ) < δ / ((n0 : ℝ) + 2) := by positivity
    change ‖((δ / ((n0 : ℝ) + 2) : ℝ) : ℂ)‖ < δ
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n0])
  have hc_not1 : ¬ ∃ Q ∈ AP, qTg c ∈ Q := fun h => hn0 (Or.inl (Or.inl h))
  have hc_not2 : (σ g).eval c ≠ 0 := fun h => hn0 (Or.inl (Or.inr h))
  have hc_not3 : p.eval c ≠ 0 := fun h => hn0 (Or.inr h)
  have hqc_reg_Qf : IsSMulRegular Qf (qTg c) := by
    have hnotU : qTg c ∉ ⋃ Q ∈ AP, (Q : Set Tg) := by
      simp only [Set.mem_iUnion]; exact fun ⟨Q, hQ, hm⟩ => hc_not1 ⟨Q, hQ, hm⟩
    rw [show AP = associatedPrimes Tg Qf from rfl,
      biUnion_associatedPrimes_eq_compl_regular Tg Qf] at hnotU
    exact Set.notMem_compl_iff.mp hnotU
  have hfg_mod_qc : ∀ z : Tg, fg * z ∈ Ideal.span ({qTg c} : Set Tg) →
      z ∈ Ideal.span ({qTg c} : Set Tg) := by
    intro z hz
    rcases Ideal.mem_span_singleton.mp hz with ⟨w, hw⟩
    have hwQ : Ideal.Quotient.mk (Ideal.span ({fg} : Set Tg)) w = 0 := by
      apply hqc_reg_Qf
      change qTg c • Ideal.Quotient.mk _ w = qTg c • 0
      rw [smul_zero]
      change Ideal.Quotient.mk (Ideal.span ({fg} : Set Tg)) (qTg c * w) = 0
      rw [← hw, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨z, rfl⟩
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hwQ) with ⟨w', rfl⟩
    have hzeq : z = qTg c * w' := hfg_reg (by
      calc fg * z = qTg c * (fg * w') := hw
        _ = fg * (qTg c * w') := by ring)
    exact Ideal.mem_span_singleton.mpr ⟨w', hzeq⟩
  rcases hfib c hc_ne hc_norm with ⟨hPc, hpres_c⟩
  rw [fiberIdeal_J0] at hpres_c
  let sc : T := algebraMap (Polynomial ℂ) T (Polynomial.X - Polynomial.C c)
  let mkc := Ideal.Quotient.mk (Ideal.span ({sc} : Set T))
  let Pc : Ideal (T ⧸ Ideal.span ({sc} : Set T)) := sectionFiberIdeal T σ c
  let Lc : Type := Localization.AtPrime Pc
  have : IsNoetherianRing (T ⧸ Ideal.span ({sc} : Set T)) := Ideal.Quotient.isNoetherianRing _
  have : IsNoetherianRing Lc := IsLocalization.isNoetherianRing Pc.primeCompl Lc inferInstance
  let fc : Lc := algebraMap _ Lc (mkc f)
  have hfc_mem : fc ∈ IsLocalRing.maximalIdeal Lc := by
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff Lc Pc (mkc f)).mpr
    refine Ideal.mem_map_of_mem mkc ?_
    rw [sectionMaxIdeal_eq σ c]; exact Submodule.mem_sup_left hfker
  have hfc_reg : IsSMulRegular Lc fc := regular_at_nearby_fiber σ hPc hc_not2 hfg_mod_qc
  have hjac_c : IsLocalRing.maximalIdeal Lc ≤ Ideal.jacobson ⊥ :=
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  rcases graded_obstruction hjac_c hpres_c with ⟨a, _, hI5, hkill⟩
  have ha0_reg : IsSMulRegular Lc (a 0) := by
    have hfc5 : fc ^ 5 ∈ Ideal.span ({a 0} : Set Lc) :=
      (hI5.trans Ideal.mul_le_left) (Ideal.pow_mem_pow hfc_mem 5)
    rcases Ideal.mem_span_singleton.mp hfc5 with ⟨w, hw⟩
    intro z1 z2 hz
    apply hfc_reg.pow 5
    change fc ^ 5 * z1 = fc ^ 5 * z2
    have hsub : fc ^ 5 * (z1 - z2) = 0 := by
      have hz' : a 0 * z1 = a 0 * z2 := hz
      rw [hw, show a 0 * w * (z1 - z2) = w * (a 0 * z1 - a 0 * z2) by ring, hz', sub_self,
        mul_zero]
    exact sub_eq_zero.mp (by rwa [← mul_sub])
  exact hc_not3 (hkill ha0_reg)

end OMA.P_mo_74358

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74358.main) := by
  intro hmain
  have hor := hmain OMA.P_mo_74358.R0
    OMA.P_mo_74358.R0_isDomain
    OMA.P_mo_74358.R0_isAdicComplete
    OMA.P_mo_74358.R0_residue_surjective
    OMA.P_mo_74358.R0_isCohenMacaulay
    OMA.P_mo_74358.R0_hasIsolatedSingularity
    4 OMA.P_mo_74358.J0
    OMA.P_mo_74358.J0_isDeformation
  exact hor.elim OMA.P_mo_74358.not_filtered_deformation OMA.P_mo_74358.not_fiber_deformation
