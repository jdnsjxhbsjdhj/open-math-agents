import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_Compat_Mathlib430.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_WeierstrassCurve_EDSEngine.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_card_torsion_of_isAlgClosed.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_addEquiv_point_variableChange.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/23823dd411f02df519f4264c9035d5069683ada7/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H3.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/6e4518cb921b0c4cdef1d97e7f9c66ca1f1d3318/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H2.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/9448319107f21c2f5b84063777122cf2c5f7f230/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H2.R1.H3.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/a056088e899ca5233f292363e59133607fa658f2/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H2.R1.H2.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/a9507475e20f1826c85bc4b96b424154c6ae142d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H4.lean
-- Source: https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/NumberTheory/EllipticDivisibilitySequence.lean

-- Adapted from Fermat's Last Theorem in Lean 4. Copyright 2026 Anthropic, PBC.
-- Divisibility sequence predicates from Mathlib. Copyright 2024 David Kurniadi Angdinata.
-- Both licensed under Apache-2.0.

/-!
# A splitting field for the torsion plane

Use division polynomials and a regular fibre of multiplication to
count the points over an algebraic closure. Only odd orders are needed.
Descend the finite set of coordinates together with a primitive root of
unity to one number field. Every further extension realises the same plane.
-/

section IsEllDivSequence430

universe u

variable {R : Type u} [CommRing R]

variable (W : ℤ → R)

def IsEllSequence' : Prop :=
  ∀ m n r : ℤ, W (m + n) * W (m - n) * W r ^ 2 =
    W (m + r) * W (m - r) * W n ^ 2 - W (n + r) * W (n - r) * W m ^ 2

def IsDivSequence' : Prop :=
  ∀ m n : ℕ, m ∣ n → W m ∣ W n

def IsEllDivSequence' : Prop :=
  IsEllSequence' W ∧ IsDivSequence' W

lemma isEllSequence'_id : IsEllSequence' id :=
  fun _ _ _ => by simp_rw [id_eq]; ring1

variable {W}

lemma IsEllSequence'.smul (h : IsEllSequence' W) (x : R) : IsEllSequence' (x • W) :=
  fun m n r => by
    linear_combination (norm := (simp_rw [Pi.smul_apply, smul_eq_mul]; ring1)) x ^ 4 * h m n r

lemma IsDivSequence'.smul (h : IsDivSequence' W) (x : R) : IsDivSequence' (x • W) :=
  fun m n r => mul_dvd_mul_left x <| h m n r

end IsEllDivSequence430

namespace WeierstrassCurve

instance instIsEllipticBaseChange {R : Type*} {A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (W : WeierstrassCurve R) [W.IsElliptic] : (W.baseChange A).IsElliptic :=
  inferInstanceAs <| (W.map (algebraMap R A)).IsElliptic

end WeierstrassCurve

section PortEllSequenceCore

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (W : ℤ → R)
variable {F} [FunLike F R S] [RingHomClass F R S] (f : F)

open scoped nonZeroDivisors

namespace EllSequence

def addMulSub (m n : ℤ) : R := W ((m + n).tdiv 2) * W ((m - n).tdiv 2)

def rel₄ (a b c d : ℤ) : R :=
  addMulSub W a b * addMulSub W c d
    - addMulSub W a c * addMulSub W b d + addMulSub W a d * addMulSub W b c

def net (p q r s : ℤ) : R :=
  W (p + q + s) * W (p - q) * W (r + s) * W r
    - W (p + r + s) * W (p - r) * W (q + s) * W q
    + W (q + r + s) * W (q - r) * W (p + s) * W p

variable {W} in
lemma net_eq_rel₄ {p q r s : ℤ} :
    net W p q r s = rel₄ W (2 * p + s) (2 * q + s) (2 * r + s) s := by
  simp_rw [net, rel₄, addMulSub, add_add_add_comm _ s, add_sub_add_comm, sub_self, add_zero,
    add_assoc, ← two_mul, add_sub_cancel_right, ← left_distrib, ← mul_sub_left_distrib,
    Int.mul_tdiv_cancel_left _ two_ne_zero]
  ring

def Rel₃ (m n r : ℤ) : Prop :=
  W (m + n) * W (m - n) * W r ^ 2 =
    W (m + r) * W (m - r) * W n ^ 2 - W (n + r) * W (n - r) * W m ^ 2

lemma _root_.isEllSequence_iff_rel₃ : IsEllSequence' W ↔ ∀ m n r : ℤ, Rel₃ W m n r :=
  Iff.rfl

def invarNum (s n : ℤ) : R :=
  (W (n + 2 * s) * W (n - s) ^ 2 + W (n + s) ^ 2 * W (n - 2 * s)) * W s ^ 2
    + W n ^ 3 * W (2 * s) ^ 2

def invarDenom (s n : ℤ) : R := W (n + s) * W n * W (n - s)

theorem invar_of_net (net_eq_zero : ∀ p q r s, net W p q r s = 0) (s m n : ℤ) :
    invarNum W s m * invarDenom W s n = invarNum W s n * invarDenom W s m := by
  simp_rw [invarNum, invarDenom]
  linear_combination (norm := (simp_rw [net]; ring_nf))
    net_eq_zero m n s 0 * W m * W n * W (2 * s) ^ 2
      - (net_eq_zero m n s s * W (m - s) * W (n - s)
        + net_eq_zero (m - s) (n - s) s s * W (m + s) * W (n + s)
        - net_eq_zero (n + s) n (n - s) (m - n) * W (m - n) * W (2 * s)) * W s ^ 2

lemma net_add_sub_iff (m n : ℤ) :
    net W (m + n) m (m - n) n = 0 ↔
      W (2 * (m + n)) * W (m - n) * W m * W n =
        (W (2 * m + n) * W (2 * n) * W m - W (m + 2 * n) * W (2 * m) * W n) * W (m + n) := by
  rw [net]; conv_rhs => rw [← sub_eq_zero]
  ring_nf

lemma addMulSub_even (m n : ℤ) : addMulSub W (2 * m) (2 * n) = W (m + n) * W (m - n) := by
  simp_rw [addMulSub, ← left_distrib, ← mul_sub_left_distrib, Int.mul_tdiv_cancel_left _ two_ne_zero]

lemma addMulSub_odd (m n : ℤ) :
    addMulSub W (2 * m + 1) (2 * n + 1) = W (m + n + 1) * W (m - n) := by
  have h k := Int.mul_tdiv_cancel_left k two_ne_zero
  rw [addMulSub, ← h (m + n + 1), ← h (m - n)]; congr <;> ring

lemma addMulSub_same (zero : W 0 = 0) (m : ℤ) : addMulSub W m m = 0 := by
  rw [addMulSub, sub_self, Int.zero_tdiv, zero, mul_zero]

lemma addMulSub_neg₀ (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W (-m) n = addMulSub W m n := by
  simp_rw [addMulSub, ← neg_add', neg_add_eq_sub, ← neg_sub m, Int.neg_tdiv, neg]; ring

lemma addMulSub_neg₁ (m n : ℤ) : addMulSub W m (-n) = addMulSub W m n := by
  rw [addMulSub, addMulSub, mul_comm]; abel_nf

lemma addMulSub_abs₀ (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W |m| n = addMulSub W m n := by
  obtain h | h := abs_choice m <;> simp only [h, addMulSub_neg₀ W neg]

lemma addMulSub_abs₁ (m n : ℤ) : addMulSub W m |n| = addMulSub W m n := by
  obtain h | h := abs_choice n <;> simp only [h, addMulSub_neg₁]

lemma addMulSub_swap (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W m n = - addMulSub W n m := by
  rw [addMulSub, addMulSub, ← neg_sub, Int.neg_tdiv, neg]; ring_nf

section transf

variable (a b c d : ℤ)

def StrictAnti₄ : Prop := 0 ≤ d ∧ d < c ∧ c < b ∧ b < a

def HaveSameParity₄ : Prop :=
  a.negOnePow = b.negOnePow ∧ b.negOnePow = c.negOnePow ∧ c.negOnePow = d.negOnePow

def avg₄ : ℤ := (a + b + c + d) / 2

namespace HaveSameParity₄
open Int Equiv

variable {W a b c d} (same : HaveSameParity₄ a b c d)

include same in
lemma even_sum : Even (a + b + c + d) := by
  simp_rw [← negOnePow_eq_one_iff, negOnePow_add,
    same.1, same.2.1, same.2.2, units_mul_self, one_mul, units_mul_self]

include same in
lemma avg₄_add_avg₄ : avg₄ a b c d + avg₄ a b c d = a + b + c + d := by
  rw [← two_mul]; exact Int.mul_ediv_cancel' same.even_sum.two_dvd

include same in
lemma same₀₃ : a.negOnePow = d.negOnePow := by rw [same.1, same.2.1, same.2.2]

include same in
protected lemma abs : HaveSameParity₄ |a| |b| |c| |d| := by
  simpa only [HaveSameParity₄, negOnePow_abs] using same

lemma perm (σ : Perm (Fin 4)) :
    ∀ t : Fin 4 → ℤ, HaveSameParity₄ (t 0) (t 1) (t 2) (t 3) →
      HaveSameParity₄ (t (σ 0)) (t (σ 1)) (t (σ 2)) (t (σ 3)) := by
  have := (Perm.mclosure_swap_castSucc_succ 3).symm ▸ Submonoid.mem_top σ
  refine Submonoid.closure_induction ?_ (fun _ ↦ id) (fun σ τ _ _ hσ hτ t same ↦ ?_) this
  on_goal 2 => simp_rw [Perm.mul_apply]; exact hτ (t ∘ σ) (hσ _ same)
  rintro _ ⟨i, rfl⟩ t ⟨h₀₁, h₁₂, h₂₃⟩; fin_cases i
  exacts [⟨h₀₁.symm, h₀₁ ▸ h₁₂, h₂₃⟩, ⟨h₀₁ ▸ h₁₂, h₁₂.symm, h₁₂ ▸ h₂₃⟩, ⟨h₀₁, h₁₂ ▸ h₂₃, h₂₃.symm⟩]
include same in
lemma six_le_of_strictAnti₄ (anti : StrictAnti₄ a b c d) : 6 ≤ a := by
  simp_rw [HaveSameParity₄, negOnePow_eq_iff] at same
  obtain ⟨hd, hdc, hcb, hba⟩ := anti
  rw [← add_two_le_iff_lt_of_even_sub] at hdc hcb hba
  · linarith
  exacts [same.1, same.2.1, same.2.2]

variable (W) in

def addMulSub₄ (a b c d : ℤ) : R := W ((a + b).tdiv 2) * W ((c - d).tdiv 2)

lemma addMulSub₄_mul_addMulSub₄ :
    addMulSub₄ W a b c d * addMulSub₄ W c d a b = addMulSub W a b * addMulSub W c d := by
  simp_rw [addMulSub₄, addMulSub]; ring

include same in
lemma addMulSub_transf :
    addMulSub W (avg₄ a b c d - d) (avg₄ a b c d - c) = addMulSub₄ W a b c d ∧
      addMulSub W (avg₄ a b c d - d) (avg₄ a b c d - b) = addMulSub₄ W a c b d ∧
      addMulSub W (avg₄ a b c d - d) |avg₄ a b c d - a| = addMulSub₄ W b c a d ∧
      addMulSub W (avg₄ a b c d - c) (avg₄ a b c d - b) = addMulSub₄ W a d b c ∧
      addMulSub W (avg₄ a b c d - c) |avg₄ a b c d - a| = addMulSub₄ W b d a c ∧
      addMulSub W (avg₄ a b c d - b) |avg₄ a b c d - a| = addMulSub₄ W c d a b := by
  simp_rw [addMulSub_abs₁, addMulSub, addMulSub₄, sub_add_sub_comm, same.avg₄_add_avg₄]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf

include same in
theorem rel₄_transf :
    rel₄ W (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| =
      rel₄ W a b c d := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := same.addMulSub_transf (W := W)
  simp_rw [rel₄, h₁, h₂, h₃, h₄, h₅, h₆, addMulSub₄_mul_addMulSub₄, mul_comm]

include same in
theorem transf : HaveSameParity₄
    (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| := by
  simp_rw [HaveSameParity₄, negOnePow_abs, negOnePow_sub, same.1, same.2.1, same.2.2, true_and]

include same in
theorem strictAnti₄_transf (anti : StrictAnti₄ a b c d) :
    StrictAnti₄ (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| := by
  obtain ⟨hd, hdc, hcb, hba⟩ := anti
  refine ⟨abs_nonneg _, abs_lt.mpr ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [← sub_pos]
  · rw [sub_neg_eq_add, sub_add_sub_comm, same.avg₄_add_avg₄]; linarith only [hd, hdc]
  all_goals linarith only [hdc, hcb, hba]

end HaveSameParity₄

end transf

def rel₆ (k l a b c d : ℤ) : R := addMulSub W k l * rel₄ W a b c d

lemma rel₃_iff₄ (m n r : ℤ) :
    Rel₃ W m n r ↔ rel₄ W (2 * m) (2 * n) (2 * r) 0 = 0 := by
  rw [rel₄, ← mul_zero 2, Rel₃]
  simp_rw [addMulSub_even, add_zero, sub_zero]
  convert sub_eq_zero.symm using 2; ring

lemma rel₆_eq₃ (c d m n r : ℤ) :
    rel₆ W c d m n r c = rel₆ W m c n r c d - rel₆ W n c m r c d + rel₆ W r c m n c d := by
  simp_rw [rel₆, rel₄]; ring

lemma rel₆_eq₃' (c d m n r : ℤ) :
    rel₆ W c d m n r d = rel₆ W m d n r c d - rel₆ W n d m r c d + rel₆ W r d m n c d := by
  simp_rw [rel₆, rel₄]; ring

theorem rel₆_eq₁₀ (c d m n r s : ℤ) :
    rel₆ W c d m n r s =
      rel₆ W n d m r s c - rel₆ W r d m n s c + rel₆ W s d m n r c
      + rel₆ W n c m r s d - rel₆ W r c m n s d + rel₆ W s c m n r d
      + rel₆ W n r m s c d - rel₆ W n s m r c d + rel₆ W r s m n c d
      - 2 * rel₆ W m d n r s c := by
  simp_rw [rel₆, rel₄]; ring

def OddRec (m : ℤ) : Prop :=
  W (2 * m + 1) * W 1 ^ 3 = W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3

def EvenRec (m : ℤ) : Prop :=
  W (2 * m) * W 2 * W 1 ^ 2 = W m * (W (m - 1) ^ 2 * W (m + 2) - W (m - 2) * W (m + 1) ^ 2)

lemma rel₃_iff_oddRec (m : ℤ) : Rel₃ W (m + 1) m 1 ↔ OddRec W m := by
  rw [Rel₃, OddRec]; ring_nf

lemma rel₃_iff_evenRec (m : ℤ) : Rel₃ W (m + 1) (m - 1) 1 ↔ EvenRec W m := by
  rw [Rel₃, EvenRec]; ring_nf

lemma rel₄_iff_evenRec (m : ℤ) : rel₄ W (2 * m + 1) (2 * m - 1) 3 1 = 0 ↔ EvenRec W m := by
  rw [iff_comm, EvenRec, ← sub_eq_zero, show 2 * m - 1 = 2 * (m - 1) + 1 by ring]
  change _ ↔ rel₄ W (2 * m + 1) (2 * (m - 1) + 1) (2 * 1 + 1) (2 * 0 + 1) = 0
  simp_rw [rel₄, addMulSub_odd]; ring_nf

def dMin (a : ℤ) : ℤ := if Even a then 0 else 1

def cMin (a : ℤ) : ℤ := dMin a + 2

lemma dMin_nonneg (a : ℤ) : 0 ≤ dMin a := by rw [dMin]; split_ifs <;> decide

lemma dMin_lt_cMin (a : ℤ) : dMin a < cMin a := lt_add_of_pos_right _ zero_lt_two

lemma negOnePow_cMin_eq_dMin (a : ℤ) : (cMin a).negOnePow = (dMin a).negOnePow := by
  rw [cMin, Int.negOnePow_add]; exact mul_one _

lemma negOnePow_dMin (a : ℤ) : (dMin a).negOnePow = a.negOnePow := by
  rw [dMin]; split_ifs with h
  · simp [Int.negOnePow_even a h]
  · simp [Int.negOnePow_odd a (Int.not_even_iff_odd.mp h)]
lemma negOnePow_cMin (a : ℤ) : (cMin a).negOnePow = a.negOnePow := by
  rw [negOnePow_cMin_eq_dMin, negOnePow_dMin]

variable {W}
lemma addMulSub_mem_nonZeroDivisors (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰) (a : ℤ) :
    addMulSub W (cMin a) (dMin a) ∈ R⁰ := by
  rw [cMin, dMin]; split_ifs; exacts [mul_mem one one, mul_mem two one]

lemma dMin_le {a b : ℤ} (same : a.negOnePow = b.negOnePow) (h : 0 ≤ b) : dMin a ≤ b := by
  rw [dMin]; split_ifs with odd
  exacts [h, h.lt_of_ne (by rintro rfl; exact odd (a.negOnePow_eq_one_iff.mp same))]

open Int

section Rel₄OfValid

variable (W) in

def Rel₄OfValid (a b c d : ℤ) : Prop :=
  HaveSameParity₄ a b c d → StrictAnti₄ a b c d → rel₄ W a b c d = 0

variable {a c₀ d₀ : ℤ} (par : c₀.negOnePow = d₀.negOnePow) (le : 0 ≤ d₀) (lt : d₀ < c₀)
  (rel : ∀ {a' b}, a' ≤ a → Rel₄OfValid W a' b c₀ d₀) (mem : addMulSub W c₀ d₀ ∈ R⁰)

include par le lt rel mem in

lemma rel₄_fix₁_of_fix₂ (b c : ℤ) :
    Rel₄OfValid W a b c c₀ ∧ (c₀ < c → Rel₄OfValid W a b c d₀) := by
  refine ⟨fun same anti ↦ (mem_nonZeroDivisors_iff.mp mem).2 _ ?_,
    fun _hc same anti ↦ (mem_nonZeroDivisors_iff.mp mem).2 _ ?_⟩ <;> rw [mul_comm, ← rel₆]
  on_goal 1 => rw [rel₆_eq₃]; have _hc := trivial
  on_goal 2 => rw [rel₆_eq₃']
  all_goals simp_rw [rel₆]; rw [rel le_rfl, rel le_rfl, rel anti.2.2.2.le]
  iterate 2
    simp_rw [mul_zero, add_zero, sub_zero]
    iterate 3
      simp only [HaveSameParity₄, par, same.1, same.2.1, same.2.2, true_and]
      refine ⟨le, lt, ?_, ?_⟩ <;> linarith only [_hc, anti.2.1, anti.2.2.1, anti.2.2.2]
include par le lt rel mem in

lemma rel₄_of_fix₂ (b c d : ℤ) (hc : c₀ < d) (par' : d.negOnePow = d₀.negOnePow) :
    Rel₄OfValid W a b c d := fun same ⟨_, hdc, hcb, hba⟩ ↦
      (mem_nonZeroDivisors_iff.mp mem).2 _ <| by
  rw [mul_comm, ← rel₆, rel₆_eq₁₀]; simp_rw [rel₆]
  have fix₁ b c := (rel₄_fix₁_of_fix₂ par le lt rel mem b c).1
  have fix₂ {b c} := (rel₄_fix₁_of_fix₂ par le lt rel mem b c).2
  rw [fix₁, fix₁, fix₁, fix₂ hc, fix₂ hc, fix₂ (hc.trans hdc), rel le_rfl, rel le_rfl,
    rel le_rfl, (rel₄_fix₁_of_fix₂ par le lt (fun h ↦ rel <| h.trans hba.le) mem _ _).1]
  · simp_rw [mul_zero, add_zero, sub_zero]
  iterate 10
    simp only [HaveSameParity₄, par, par', same.1, same.2.1, same.2.2, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hc, le, lt, hdc, hcb, hba]

theorem rel₄_of_min₂ (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (rel : ∀ {a' b}, a' ≤ a → Rel₄OfValid W a' b (cMin a) (dMin a)) (b c d : ℤ) :
    Rel₄OfValid W a b c d := fun same anti ↦ by
  obtain hc|hc := lt_or_ge (cMin a) d
  · refine rel₄_of_fix₂ (negOnePow_cMin_eq_dMin a) (dMin_nonneg a) (dMin_lt_cMin a) rel
      (addMulSub_mem_nonZeroDivisors one two a) _ _ _ hc ?_ same anti
    rw [negOnePow_dMin, same.1, same.2.1, same.2.2]
  have fix := rel₄_fix₁_of_fix₂ (negOnePow_cMin_eq_dMin a) (dMin_nonneg a) (dMin_lt_cMin a) rel
    (addMulSub_mem_nonZeroDivisors one two a) b c
  obtain rfl|hc := (show d ≤ cMin a from hc).eq_or_lt
  · exact fix.1 same anti
  obtain rfl : dMin a = d := (dMin_le same.same₀₃ anti.1).antisymm <| by
    rwa [← add_two_le_iff_lt_of_even_sub, cMin, add_le_add_iff_right] at hc
    rw [← negOnePow_eq_iff, negOnePow_cMin, same.same₀₃]
  obtain rfl|hc : cMin a = c ∨ _ := ((add_two_le_iff_lt_of_even_sub <| by
    rw [← negOnePow_eq_iff, negOnePow_dMin, same.1, same.2.1]).mpr anti.2.1).eq_or_lt
  exacts [rel le_rfl same anti, fix.2 hc same anti]
theorem rel₄_of_anti_oddRec_evenRec (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (oddRec : ∀ m ≥ 2, OddRec W m) (evenRec : ∀ m ≥ 3, EvenRec W m) :
    ∀ ⦃a b c d : ℤ⦄, Rel₄OfValid W a b c d :=
  Int.strongRec (m := 6)
    (fun a ha b c d same anti ↦
      absurd (ha.trans_le (same.six_le_of_strictAnti₄ anti)) (lt_irrefl a))
    fun a h6 ih ↦ rel₄_of_min₂ one two fun {a' b} haa same anti ↦ by
  obtain ha'|ha' := haa.lt_or_eq
  · exact ih _ ha' same anti
  obtain hba|rfl := lt_or_eq_of_le <| show b + 2 ≤ a' from
    (add_two_le_iff_lt_of_even_sub <| (negOnePow_eq_iff _ _).1 same.1).mpr anti.2.2.2
  · rw [← same.rel₄_transf]
    refine ih _ ?_ same.transf (same.strictAnti₄_transf anti)
    rw [avg₄, sub_lt_iff_lt_add, Int.ediv_lt_iff_lt_mul zero_lt_two, ← ha', cMin]
    linarith only [hba]
  obtain ⟨m, rfl|rfl⟩ := b.even_or_odd'
  · have ea : Even a := by rw [← ha']; exact (even_two_mul _).add even_two
    simp_rw [cMin, dMin, if_pos ea]
    have hm : m ≥ 2 := by linarith only [h6, ha']
    convert (rel₃_iff₄ W (m + 1) m 1).mp ((rel₃_iff_oddRec W m).mpr <| oddRec _ hm) using 2
    all_goals ring
  · have nea : ¬ Even a := by
      rw [← ha', Int.not_even_iff_odd]; convert odd_two_mul_add_one (m + 1) using 1; ring
    simp_rw [cMin, dMin, if_neg nea]
    have hm : m + 1 ≥ 3 := by linarith only [h6, ha']
    convert (rel₄_iff_evenRec W (m + 1)).mpr (evenRec _ hm) using 2
    all_goals ring
end Rel₄OfValid

section Perm

variable (neg : ∀ k, W (-k) = -W k)

include neg in
lemma rel₄_abs {m n r s : ℤ} : rel₄ W |m| |n| |r| |s| = rel₄ W m n r s := by
  simp_rw [rel₄, addMulSub_abs₀ W neg, addMulSub_abs₁]

include neg in
lemma rel₄_swap₀₁ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W n m r s := by
  simp_rw [rel₄, addMulSub_swap W neg n m]; ring

include neg in
lemma rel₄_swap₁₂ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W m r n s := by
  simp_rw [rel₄, addMulSub_swap W neg r n]; ring

include neg in
lemma rel₄_swap₂₃ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W m n s r := by
  simp_rw [rel₄, addMulSub_swap W neg s r]; ring

open Equiv

variable (W) in

def relFin4 (t : Fin 4 → ℤ) : R := rel₄ W (t 0) (t 1) (t 2) (t 3)

include neg in

theorem relFin4_perm (σ : Perm (Fin 4)) : ∀ t, relFin4 W (t ∘ σ) = Perm.sign σ • relFin4 W t := by
  have := (Perm.mclosure_swap_castSucc_succ 3).symm ▸ Submonoid.mem_top σ
  refine Submonoid.closure_induction ?_ (by simp) (fun σ τ _ _ hσ hτ t ↦ ?_) this
  · rintro _ ⟨i, rfl⟩ t; fin_cases i <;>
      rw [Perm.sign_swap (Fin.castSucc_lt_succ).ne, Units.neg_smul, one_smul]
    exacts [rel₄_swap₀₁ neg, rel₄_swap₁₂ neg, rel₄_swap₂₃ neg]
  rw [Perm.coe_mul, ← Function.comp_assoc, hτ, hσ, map_mul, mul_comm, mul_smul]
include neg in
lemma relFin4_perm' (σ : Perm (Fin 4)) (t) : Perm.sign σ • relFin4 W (t ∘ σ) = relFin4 W t := by
  rw [relFin4_perm neg, ← mul_smul, Int.units_mul_self, one_smul]
variable (zero : W 0 = 0)

include zero in
lemma rel₄_same₀₁ (m r s : ℤ) : rel₄ W m m r s = 0 := by
  simp_rw [rel₄, addMulSub_same W zero]; ring

include zero in
lemma rel₄_same₁₂ (m n s : ℤ) : rel₄ W m n n s = 0 := by
  simp_rw [rel₄, addMulSub_same W zero]; ring

include zero in
lemma rel₄_same₂₃ (m n r : ℤ) : rel₄ W m n r r = 0 := by
  simp_rw [rel₄, addMulSub_same W zero]; ring

variable (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
  (oddRec : ∀ m ≥ 2, OddRec W m) (evenRec : ∀ m ≥ 3, EvenRec W m)

include neg zero one two oddRec evenRec in

theorem rel₄_of_oddRec_evenRec {a b c d : ℤ} (same : HaveSameParity₄ a b c d) :
    rel₄ W a b c d = 0 := by
  let t := ![|a|, |b|, |c|, |d|]
  have nonneg i : 0 ≤ t i := by fin_cases i <;> exact abs_nonneg _
  let σ := Fin.revPerm.trans (Tuple.sort t)
  have anti : Antitone (t ∘ σ) := by
    simp_rw [σ, coe_trans, ← Function.comp_assoc]
    exact (Tuple.monotone_sort t).comp_antitone fun _ _ ↦ Fin.rev_le_rev.mpr
  clear_value σ
  rw [← rel₄_abs neg]; change relFin4 W t = 0
  rw [← relFin4_perm' neg σ, relFin4]; simp_rw [Function.comp]
  by_cases h₃₂ : t (σ 3) = t (σ 2); · rw [h₃₂, rel₄_same₂₃ zero, smul_zero]
  by_cases h₂₁ : t (σ 2) = t (σ 1); · rw [h₂₁, rel₄_same₁₂ zero, smul_zero]
  by_cases h₁₀ : t (σ 1) = t (σ 0); · rw [h₁₀, rel₄_same₀₁ zero, smul_zero]
  rw [rel₄_of_anti_oddRec_evenRec one two oddRec evenRec (same.abs.perm _ _), smul_zero]
  exact ⟨nonneg _, (anti <| by decide).lt_of_ne h₃₂,
    (anti <| by decide).lt_of_ne h₂₁, (anti <| by decide).lt_of_ne h₁₀⟩
include neg zero one two oddRec evenRec in

theorem _root_.IsEllSequence'.of_oddRec_evenRec : IsEllSequence' W := by
  rw [isEllSequence_iff_rel₃]
  intro m n r
  rw [rel₃_iff₄, rel₄_of_oddRec_evenRec neg zero one two oddRec evenRec]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [negOnePow_two_mul, negOnePow_zero]
end Perm

end EllSequence

open EllSequence

variable {W}

lemma IsEllSequence'.map (h : IsEllSequence' W) : IsEllSequence' (f ∘ W) :=
  fun m n r => by simpa using congr_arg f (h m n r)

lemma IsDivSequence'.map (h : IsDivSequence' W) : IsDivSequence' (f ∘ W) :=
  (map_dvd f <| h · · ·)

lemma IsEllDivSequence'.map (h : IsEllDivSequence' W) : IsEllDivSequence' (f ∘ W) :=
  ⟨h.1.map f, h.2.map f⟩

namespace IsEllSequence'

open EllSequence

variable (ell : IsEllSequence' W)

include ell in
lemma oddRec (m : ℤ) : OddRec W m := (rel₃_iff_oddRec W m).mp (ell _ _ _)
include ell in
lemma evenRec (m : ℤ) : EvenRec W m := (rel₃_iff_evenRec W m).mp (ell _ _ _)

include ell in
lemma zero' [IsReduced R] : W 0 = 0 := by
  have := ell 0 0 0
  simp_rw [add_zero, sub_self, mul_assoc, ← pow_succ'] at this
  exact IsReduced.eq_zero _ ⟨_, this⟩
include ell in

lemma zero (m : ℤ) (mem : W (2 * m) ∈ R⁰) : W 0 = 0 := by
  have := ell m m (2 * m)
  rw [add_comm, sub_self, sub_self, ← two_mul, mul_comm (W _)] at this
  exact (mem_nonZeroDivisors_iff.mp mem).2 _
    ((mem_nonZeroDivisors_iff.mp (pow_mem mem 2)).2 _ this)
include ell in
lemma sub_add_neg_sub_mul_eq_zero (m n r : ℤ) :
    (W (m - n) + W (-(m - n))) * W (m + n) * W r ^ 2 = 0 := by
  have := congr($(ell m n r) + $(ell n m r))
  rw [add_comm n, ← right_distrib, ← left_distrib, mul_comm (W _)] at this
  convert this using 4 <;> ring_nf

variable (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)

include ell one two in

lemma neg (m : ℤ) : W (-m) = - W m := by
  rw [eq_neg_iff_add_eq_zero]
  obtain ⟨m, rfl|rfl⟩ := m.even_or_odd'
  on_goal 1 => apply (mem_nonZeroDivisors_iff.mp two).2
  on_goal 2 => apply (mem_nonZeroDivisors_iff.mp one).2
  all_goals apply (mem_nonZeroDivisors_iff.mp (pow_mem one 2)).2
  · convert sub_add_neg_sub_mul_eq_zero ell (1 - m) (m + 1) 1 using 2; ring_nf
  · convert sub_add_neg_sub_mul_eq_zero ell (-m) (m + 1) 1 using 2; ring_nf
include ell one two in
protected lemma rel₄ {a b c d : ℤ} (same : HaveSameParity₄ a b c d) : rel₄ W a b c d = 0 :=
  rel₄_of_oddRec_evenRec (ell.neg one two) (ell.zero 1 two) one two
    (fun _ _ ↦ ell.oddRec _) (fun _ _ ↦ ell.evenRec _) same
include ell one two in
protected lemma net (p q r s : ℤ) : net W p q r s = 0 := by
  rw [net_eq_rel₄]
  refine ell.rel₄ one two ?_
  simp_rw [HaveSameParity₄, Int.negOnePow_add, Int.negOnePow_two_mul, one_mul, true_and]
include ell in
include one two in
lemma invar (s m n : ℤ) : invarNum W s m * invarDenom W s n = invarNum W s n * invarDenom W s m :=
  invar_of_net _ (ell.net one two) _ _ _
end IsEllSequence'

variable (b c d : R)

lemma invarNum_normEDS (n : ℤ) : letI W := normEDS b c d
    invarNum W 1 n = W (n + 2) * W (n - 1) ^ 2 + W (n + 1) ^ 2 * W (n - 2) + W n ^ 3 * b ^ 2 := by
  simp [invarNum]
lemma invarNum_normEDS_two : invarNum (normEDS b c d) 1 2 = (d + b ^ 4) * b := by
  simp [invarNum, right_distrib, ← pow_succ, ← pow_add]
lemma invarDenom_normEDS_two : invarDenom (normEDS b c d) 1 2 = c * b := by simp [invarDenom]

section Complement

variable (b c d : R) (m : ℤ)

def compl₂EDSAux : R :=
  preNormEDS (b ^ 4) c d (m - 2) * preNormEDS (b ^ 4) c d (m + 1) ^ 2 * if Even m then 1 else b

@[simp] lemma compl₂EDSAux_zero : compl₂EDSAux b c d 0 = -1 := by simp [compl₂EDSAux]
@[simp] lemma compl₂EDSAux_one : compl₂EDSAux b c d 1 = -b := by simp [compl₂EDSAux]
@[simp] lemma compl₂EDSAux_neg_one : compl₂EDSAux b c d (-1) = 0 := by simp [compl₂EDSAux]
@[simp] lemma compl₂EDSAux_two : compl₂EDSAux b c d 2 = 0 := by simp [compl₂EDSAux]
@[simp] lemma compl₂EDSAux_neg_two : compl₂EDSAux b c d (-2) = -d := by simp [compl₂EDSAux]

lemma compl₂EDSAux_mul_b :
    compl₂EDSAux b c d m * b = normEDS b c d (m - 2) * normEDS b c d (m + 1) ^ 2 := by
  simp_rw [compl₂EDSAux, normEDS, Int.even_add, Int.even_sub, Int.not_even_one, even_two,
    iff_false, iff_true]; split_ifs <;> ring

def compl₂EDS : R :=
  letI p := preNormEDS (b ^ 4) c d
  (p (m - 1) ^ 2 * p (m + 2) - p (m - 2) * p (m + 1) ^ 2) * if Even m then 1 else b

lemma compl₂EDSAux_neg : compl₂EDSAux b c d (-m) = -compl₂EDS b c d m - compl₂EDSAux b c d m := by
  simp_rw [compl₂EDSAux, compl₂EDS, neg_sub_left, neg_add_eq_sub, ← neg_sub m,
    preNormEDS_neg, even_neg]; ring_nf

@[simp] lemma compl₂EDS_zero : compl₂EDS b c d 0 = 2 := by simp [compl₂EDS, one_add_one_eq_two]
@[simp] lemma compl₂EDS_one : compl₂EDS b c d 1 = b := by simp [compl₂EDS]
@[simp] lemma compl₂EDS_two : compl₂EDS b c d 2 = d := by simp [compl₂EDS]

@[simp] lemma compl₂EDS_neg : compl₂EDS b c d (-m) = compl₂EDS b c d m := by
  simp_rw [compl₂EDS, neg_sub_left, neg_add_eq_sub, ← neg_sub m, preNormEDS_neg, even_neg]; ring_nf

lemma normEDS_mul_compl₂EDS :
    normEDS b c d m * compl₂EDS b c d m = normEDS b c d (2 * m) := by
  rw [show compl₂EDS b c d m = complEDS₂ b c d m from rfl]
  exact normEDS_mul_complEDS₂ b c d m

lemma compl₂EDS_mul_b : letI W := normEDS b c d
    compl₂EDS b c d m * b = W (m - 1) ^ 2 * W (m + 2) - W (m - 2) * W (m + 1) ^ 2 := by
  rw [show compl₂EDS b c d m = complEDS₂ b c d m from rfl]
  exact complEDS₂_mul_b b c d m

lemma normEDS_six_eq_mul : normEDS b c d 6 = (normEDS b c d 5 - d ^ 2) * b * c := by
  rw [show (6 : ℤ) = 2 * 3 by rfl, ← normEDS_mul_compl₂EDS, compl₂EDS, if_neg (by decide)]
  simp_rw [Int.reduceAdd, Int.reduceSub, normEDS_three, normEDS]
  rw [preNormEDS_one, preNormEDS_two, preNormEDS_four, if_neg (by decide)]
  ring

namespace EllSequence

variable (W₁ compl₂ : ℤ → R) (m : ℤ)

def compl' : ℕ → R
  | 0 => 0
  | 1 => 1
  | (n + 2) => letI k := n / 2 + 1
    have : k < n + 2 := by omega
    if hn : Even n
      then compl₂ ((k : ℤ) * m) * compl' k
      else
        have : k + 1 < n + 2 := by
          obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hn; omega
        W₁ (((k : ℤ) + 1) * m + 1) * W₁ (((k : ℤ) + 1) * m - 1) * compl' k ^ 2
      - W₁ ((k : ℤ) * m + 1) * W₁ ((k : ℤ) * m - 1) * compl' (k + 1) ^ 2

def compl (n : ℤ) : R := (n.sign : ℤ) * compl' W₁ compl₂ m n.natAbs

lemma compl_ofNat (n : ℕ) : compl W₁ compl₂ m n = compl' W₁ compl₂ m n := by
  by_cases hn : n = 0
  · simp [hn, compl, compl']
  · simp [compl, Int.sign_natCast_of_ne_zero hn]

lemma compl_neg (n : ℤ) : compl W₁ compl₂ m (-n) = -compl W₁ compl₂ m n := by
  simp [compl]

def complEDS := compl (normEDS b c d) (compl₂EDS b c d) m

end EllSequence

end Complement

section Map

variable {b c d}

lemma map_compl₂EDS (n : ℤ) : f (compl₂EDS b c d n) = compl₂EDS (f b) (f c) (f d) n :=
  map_complEDS₂ f b c d n

lemma EllSequence.map_compl' (W₁ compl₂ : ℤ → R) (m : ℤ) (n : ℕ) :
    f (compl' W₁ compl₂ m n) = compl' (f ∘ W₁) (f ∘ compl₂) m n := by
  refine n.strong_induction_on fun n ih ↦ ?_
  obtain _|_|n := n
  iterate 2 simp [compl']
  rw [compl']; conv_rhs => rw [compl']
  split_ifs with hn
  · rw [map_mul, ih _ (by omega)]; rfl
  simp_rw [map_sub, map_mul, map_pow]
  rw [ih _ (by omega), ih]; · rfl
  have := (Nat.not_even_iff_odd.mp hn).pos
  omega

lemma EllSequence.map_compl (W₁ compl₂ : ℤ → R) (m n : ℤ) :
    f (compl W₁ compl₂ m n) = compl (f ∘ W₁) (f ∘ compl₂) m n := by
  simp [compl, map_compl']

private lemma map_normEDS_fl (n : ℤ) : f (normEDS b c d n) = normEDS (f b) (f c) (f d) n :=
  map_normEDS f b c d n

lemma EllSequence.map_complEDS (m n : ℤ) :
    f (EllSequence.complEDS b c d m n) = EllSequence.complEDS (f b) (f c) (f d) m n := by
  simp_rw [EllSequence.complEDS, EllSequence.map_compl, Function.comp_def, map_normEDS_fl,
    map_compl₂EDS]

lemma map_addMulSub (m n : ℤ) : f (addMulSub W m n) = addMulSub (f ∘ W) m n := by
  simp_rw [addMulSub, map_mul, Function.comp]

lemma map_rel₄ (p q r s : ℤ) : f (rel₄ W p q r s) = rel₄ (f ∘ W) p q r s := by
  simp_rw [rel₄, map_add, map_sub, map_mul, map_addMulSub]

lemma map_net (p q r s : ℤ) : f (net W p q r s) = net (f ∘ W) p q r s := by
  simp_rw [net_eq_rel₄, map_rel₄]

lemma map_invarNum (s m : ℤ) : f (invarNum W s m) = invarNum (f ∘ W) s m := by
  simp only [invarNum, map_add, map_mul, map_pow, Function.comp]

lemma map_invarDenom (s m : ℤ) : f (invarDenom W s m) = invarDenom (f ∘ W) s m := by
  simp only [invarDenom, map_mul, Function.comp_apply]

inductive Param : Type | B : Param | C : Param | D : Param

open Param MvPolynomial

noncomputable def universalNormEDS : ℤ → MvPolynomial Param ℤ := normEDS (X B) (X C) (X D)

lemma normEDS_eq_aeval : normEDS b c d = (aeval (Param.rec b c d) <| universalNormEDS ·) := by
  simp_rw [universalNormEDS, map_normEDS_fl, aeval_X]

lemma complEDS_eq_aeval :
    EllSequence.complEDS b c d =
      (aeval (Param.rec b c d) <| EllSequence.complEDS (X (R := ℤ) B) (X C) (X D) · ·) := by
  simp_rw [EllSequence.map_complEDS, aeval_X]

end Map

section

variable {b c d} {U : ℤ → R} (ellW : IsEllSequence' W) (ellU : IsEllSequence' U)
open MvPolynomial

private lemma normEDS_of_mem_nonZeroDivisors (hb : b ∈ R⁰) : IsEllSequence' (normEDS b c d) :=
  IsEllSequence'.of_oddRec_evenRec (normEDS_neg b c d) (normEDS_zero b c d)
    (by rw [normEDS_one]; exact one_mem _) (by rwa [normEDS_two])
    (fun m _ => by simp only [OddRec, normEDS_one, one_pow, mul_one]; exact normEDS_odd b c d m)
    (fun m _ => by
      simp only [EvenRec, normEDS_one, normEDS_two, one_pow, mul_one]
      rw [normEDS_even]; ring)

protected lemma IsEllSequence'.normEDS : IsEllSequence' (normEDS b c d) := by
  rw [normEDS_eq_aeval]
  exact IsEllSequence'.map _
    (normEDS_of_mem_nonZeroDivisors <| mem_nonZeroDivisors_of_ne_zero <| X_ne_zero _)

include ellW ellU in

protected lemma IsEllSequence'.ext (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (h1 : W 1 = U 1) (h2 : W 2 = U 2) (h3 : W 3 = U 3) (h4 : W 4 = U 4) : W = U := by
  funext n
  induction n using Int.negInduction with
  | nat n =>
    refine normEDSRec ?_ h1 h2 h3 h4 (fun m h₁ h₂ h₃ h₄ h₅ ↦ ?_) (fun m h₁ h₂ h₃ h₄ ↦ ?_) n
    · rw [Nat.cast_zero, ellW.zero 1 two, ellU.zero 1 (h2 ▸ two)]
    · erw [← mul_cancel_right_mem_nonZeroDivisors (mul_mem two <| pow_mem one 2), ← mul_assoc,
        ← mul_assoc, Nat.cast_mul, Nat.cast_add, ellW.evenRec, h1, h2, ellU.evenRec]
      convert congr($h₃ * ($h₂ ^ 2 * $h₅ - $h₁ * $h₄ ^ 2)) <;> omega
    · rw [← mul_cancel_right_mem_nonZeroDivisors (pow_mem one 3)]
      erw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, ellW.oddRec, h1, ellU.oddRec]
      convert congr($h₄ * $h₂ ^ 3 - $h₁ * $h₃ ^ 3) <;> omega
  | neg ih n => rw [ellW.neg one two, ellU.neg (h1 ▸ one) (h2 ▸ two), ih]

lemma normEDS_two_three_two : normEDS 2 3 2 = id := by
  apply IsEllSequence'.normEDS.ext isEllSequence'_id <;>
    simp only [normEDS_one, normEDS_two, normEDS_three, normEDS_four]
  exacts [mem_nonZeroDivisors_of_ne_zero one_ne_zero,
    mem_nonZeroDivisors_of_ne_zero two_ne_zero, rfl, rfl, rfl, rfl]

lemma universalNormEDS_ne_zero {n : ℤ} (hn : n ≠ 0) : universalNormEDS n ≠ 0 := by
  intro h
  refine hn ?_
  apply_fun aeval (Param.rec (2 : ℤ) 3 2) at h
  simpa [universalNormEDS, map_normEDS_fl, normEDS_two_three_two] using h

lemma universalNormEDS_mem_nonZeroDivisors {n : ℤ} (hn : n ≠ 0) :
    universalNormEDS n ∈ (MvPolynomial Param ℤ)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (universalNormEDS_ne_zero hn)

section Divisibility

variable (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
  (dvd₁₂ : W 1 ∣ W 2) (dvd₁₃ : W 1 ∣ W 3) (dvd₂₄ : W 2 ∣ W 4)

include ellW one two dvd₁₂ dvd₁₃ dvd₂₄ in
theorem IsEllSequence'.eq_normEDS_of_dvd : ∃ b c d, W = (W 1 * normEDS b c d ·) := by
  obtain ⟨b, h₁₂⟩ := dvd₁₂
  obtain ⟨c, h₁₃⟩ := dvd₁₃
  obtain ⟨d, h₂₄⟩ := dvd₂₄
  exact ⟨b, c, d, ellW.ext (IsEllSequence'.normEDS.smul _) one two (by simp) (by simp [h₁₂])
    (by simp [h₁₃]) (by rw [h₂₄, h₁₂, normEDS_four]; ring)⟩

include one two in

theorem IsEllDivSequence'.eq_normEDS (h : IsEllDivSequence' W) :
    ∃ b c d, W = (W 1 * normEDS b c d ·) :=
  h.1.eq_normEDS_of_dvd one two (h.2 _ _ ⟨2, rfl⟩) (h.2 _ _ ⟨3, rfl⟩) (h.2 _ _ ⟨2, rfl⟩)

section Complement

variable (W₁ compl₂ : ℤ → R)
  (h₁ : ∀ m, W 1 * W₁ m = W m) (h₂ : ∀ m, W m * compl₂ m = W (2 * m)) (m n : ℤ)

include ellW one two h₁ h₂ in

lemma IsEllSequence'.mul_compl_eq_apply_mul_of_mem_nonZeroDivisors (mem : W m ∈ R⁰) :
    W m * compl W₁ compl₂ m n = W (n * m) := by
  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih ↦ ?_
    obtain _ | n := n
    · simp [EllSequence.compl, ellW.zero 1 two]
    obtain _ | n := n
    · simp [EllSequence.compl, compl']
    rw [EllSequence.compl, Int.sign_eq_one_of_pos (by omega),
      Int.natAbs_natCast, compl', Int.cast_one, one_mul]
    obtain ⟨k, rfl|rfl⟩ := n.even_or_odd'
    · rw [dif_pos (even_two_mul _), k.mul_div_cancel_left zero_lt_two, mul_comm (compl₂ _),
        ← mul_assoc, ← compl_ofNat, ih _ (by omega), h₂, ← mul_assoc, add_assoc, ← two_mul,
        ← left_distrib, Nat.cast_mul]; rfl
    simp_rw [dif_neg (Nat.not_even_two_mul_add_one _), show (2 * k + 1) / 2 = k by omega]
    rw [← mul_cancel_right_mem_nonZeroDivisors (mul_mem mem <| pow_mem one 2)]
    have := (ellW ((k + 1 + 1) * m) ((k + 1) * m) 1).symm
    simp_rw [← right_distrib, ← mul_sub_right_distrib, add_sub_cancel_left,
      ← h₁ (_ + 1), ← h₁ (_ - 1), ← Nat.cast_one (R := ℤ), ← Nat.cast_add] at this
    rw [← ih _ (by omega), ← ih _ (by omega)] at this
    simp_rw [compl_ofNat, Nat.cast_add] at this ⊢
    convert this using 1
    · ring_nf
    rw [Nat.cast_mul]; ring_nf
  | neg hn n => rw [neg_mul, ellW.neg one two, compl_neg, mul_neg, hn]

lemma normEDS_mul_complEDS (m n : ℤ) :
    normEDS b c d m * EllSequence.complEDS b c d m n = normEDS b c d (n * m) := by
  obtain rfl|hm := eq_or_ne m 0
  · simp
  rw [normEDS_eq_aeval, universalNormEDS, complEDS_eq_aeval, ← map_mul]; congr 1
  have := @universalNormEDS_mem_nonZeroDivisors
  exact IsEllSequence'.normEDS.mul_compl_eq_apply_mul_of_mem_nonZeroDivisors (this one_ne_zero)
    (this two_ne_zero) _ _ (fun _ ↦ by simp) (fun _ ↦ normEDS_mul_compl₂EDS _ _ _ _) _ _ (this hm)

lemma normEDS_mul_complEDS_div (hm : m ≠ 0) (n : ℤ) (dvd : m ∣ n) :
    normEDS b c d m * EllSequence.complEDS b c d m (n / m) = normEDS b c d n := by
  obtain ⟨n, rfl⟩ := dvd
  rw [Int.mul_ediv_cancel_left _ hm, normEDS_mul_complEDS, mul_comm]

namespace EllSequence

variable (b c d)

def redInvarNum : R :=
  compl₂EDS b c d m + normEDS b c d m ^ 3 * b + 2 * compl₂EDSAux b c d m

lemma compl₂EDS_eq_redInvarNum_sub :
    compl₂EDS b c d m =
      redInvarNum b c d m - normEDS b c d m ^ 3 * b - 2 * compl₂EDSAux b c d m := by
  rw [redInvarNum]; ring

lemma invarNum_eq_redInvarNum_mul : invarNum (normEDS b c d) 1 m = redInvarNum b c d m * b := by
  simp_rw [redInvarNum, right_distrib, compl₂EDS_mul_b, mul_assoc 2 _ b,
    compl₂EDSAux_mul_b, invarNum_normEDS]; ring

def redInvarDenom : R :=
  letI C := complEDS b c d
  letI W := normEDS b c d
  letI r₆ := normEDS b c d 5 - d ^ 2
  if m % 6 = 0 then r₆ * C 6 (m / 6) * W (m + 1) * W (m - 1) else
  if m % 6 = 1 then r₆ * C 6 ((m - 1) / 6) * W (m + 1) * W m else
  if m % 6 = 5 then r₆ * C 6 ((m + 1) / 6) * W m * W (m - 1) else
  if m % 6 = 2 then C 3 ((m + 1) / 3) * C 2 (m / 2) * W (m - 1) else
  if m % 6 = 4 then C 3 ((m - 1) / 3) * C 2 (m / 2) * W (m + 1) else
  if m % 6 = 3 then C 3 (m / 3) * C 2 ((m - 1) / 2) * W (m + 1) else 0

lemma invarDenom_eq_redInvarDenom_mul :
    invarDenom (normEDS b c d) 1 m = redInvarDenom b c d m * b * c := by
  have h6 : (6 : ℤ) ≠ 0 := by decide
  have h3 : (3 : ℤ) ≠ 0 := by decide
  have hd (k m : ℤ) (dvd : k ∣ 6) (eq : m % 6 % k = 0) : k ∣ m :=
    Int.dvd_iff_emod_eq_zero.mpr ((Int.emod_emod_of_dvd m dvd).symm.trans eq)
  have hd2 {m} := hd 2 m ⟨3, rfl⟩
  have hd3 {m} := hd 3 m ⟨2, rfl⟩

  have dvd_sub {a b c : ℤ} (h : a % b = c) : b ∣ a - c := by
    rw [← h, Int.emod_def, sub_sub_cancel]
    exact dvd_mul_right _ _
  have mul_eq := @normEDS_mul_complEDS_div _ _ b c d
  rw [invarDenom, redInvarDenom]; split_ifs with h h h h h h
  · rw [← mul_eq _ h6 _ (Int.dvd_of_emod_eq_zero h), normEDS_six_eq_mul]; ring
  · rw [← mul_eq _ h6 _ (dvd_sub h), normEDS_six_eq_mul]; ring
  · rw [show m + 1 = m + 6 - 5 by abel, ← mul_eq _ h6, normEDS_six_eq_mul]; ring
    exact dvd_sub (show (m + 6) % 6 = 5 by omega)
  on_goal 1 => rw [← mul_eq _ h3 _ (hd3 <| by simp [h, Int.add_emod]),
    ← mul_eq _ two_ne_zero m (hd2 <| by simp [h])]
  on_goal 2 => rw [← mul_eq _ h3 (m - 1) (hd3 <| by simp [h, Int.sub_emod]),
    ← mul_eq _ two_ne_zero m (hd2 <| by simp [h])]
  on_goal 3 => rw [← mul_eq _ h3 m (hd3 <| by simp [h]),
    ← mul_eq _ two_ne_zero (m - 1) (hd2 <| by simp [h, Int.sub_emod])]
  on_goal 4 =>
    have h0 := Int.emod_nonneg m h6
    have lt := Int.emod_lt_of_pos m (show 0 < 6 by decide)
    interval_cases m % 6 <;> contradiction
  all_goals rw [normEDS_three, normEDS_two]; ring

@[simp] lemma redInvarDenom_zero : redInvarDenom b c d 0 = 0 := by
  simp [redInvarDenom, complEDS, compl', compl]

@[simp] lemma redInvarDenom_one : redInvarDenom b c d 1 = 0 := by
  simp [redInvarDenom, complEDS, compl', compl]

@[simp] lemma redInvarDenom_two : redInvarDenom b c d 2 = 1 := by
  simp [redInvarDenom, complEDS, compl', compl]

lemma map_compl₂EDSAux : f (compl₂EDSAux b c d m) = compl₂EDSAux (f b) (f c) (f d) m := by
  have mp : ∀ n : ℤ, f (preNormEDS (b ^ 4) c d n) = preNormEDS (f b ^ 4) (f c) (f d) n :=
    fun n ↦ by
      rw [show f b ^ 4 = f (b ^ 4) from (map_pow f b 4).symm]
      exact map_preNormEDS f (b ^ 4) c d n
  simp [compl₂EDSAux, apply_ite f, mp]

lemma map_redInvarNum : f (redInvarNum b c d m) = redInvarNum (f b) (f c) (f d) m := by
  have mn : ∀ n : ℤ, f (normEDS b c d n) = normEDS (f b) (f c) (f d) n :=
    fun n ↦ map_normEDS f b c d n
  simp [redInvarNum, map_compl₂EDS, mn, map_compl₂EDSAux, map_ofNat]

lemma map_redInvarDenom : f (redInvarDenom b c d m) = redInvarDenom (f b) (f c) (f d) m := by
  have mn : ∀ n : ℤ, f (normEDS b c d n) = normEDS (f b) (f c) (f d) n :=
    fun n ↦ map_normEDS f b c d n
  simp [redInvarDenom, apply_ite f, mn, map_complEDS]

end EllSequence

end Complement

protected theorem IsDivSequence'.normEDS : IsDivSequence' (normEDS b c d) := by
  rintro m _ ⟨n, rfl⟩
  rw [Nat.cast_mul, mul_comm (m : ℤ), ← normEDS_mul_complEDS]
  exact dvd_mul_right _ _

protected theorem IsEllDivSequence'.normEDS : IsEllDivSequence' (normEDS b c d) :=
  ⟨IsEllSequence'.normEDS, IsDivSequence'.normEDS⟩

end Divisibility

section

lemma net_normEDS (p q r s : ℤ) : net (normEDS b c d) p q r s = 0 := by
  rw [normEDS_eq_aeval, ← Function.comp_def, ← map_net,
    universalNormEDS, IsEllSequence'.normEDS.net, map_zero] <;>
    apply mem_nonZeroDivisors_of_ne_zero <;>
    simp only [normEDS_one, normEDS_two] <;>
    first
      | exact one_ne_zero
      | exact MvPolynomial.X_ne_zero _

lemma invar_normEDS (s m n : ℤ) :
    invarNum (normEDS b c d) s m * invarDenom (normEDS b c d) s n =
      invarNum (normEDS b c d) s n * invarDenom (normEDS b c d) s m :=
  invar_of_net _ net_normEDS _ _ _

private lemma invar₂_normEDS_of_mem_nonZeroDivisors (hb : b ∈ R⁰) (m : ℤ) :
    invarNum (normEDS b c d) 1 m * c = invarDenom (normEDS b c d) 1 m * (d + b ^ 4) := by
  rw [← mul_cancel_right_mem_nonZeroDivisors hb, mul_assoc, mul_assoc, mul_comm (invarDenom _ _ _)]
  convert invar_normEDS 1 m 2 <;> simp only [invarNum_normEDS_two, invarDenom_normEDS_two]

open MvPolynomial Param in
lemma invar₂_normEDS {m : ℤ} :
    invarNum (normEDS b c d) 1 m * c = invarDenom (normEDS b c d) 1 m * (d + b ^ 4) := by
  have := congr(aeval (Param.rec b c d) $(invar₂_normEDS_of_mem_nonZeroDivisors
    (c := X Param.C) (d := X D) (mem_nonZeroDivisors_of_ne_zero <| X_ne_zero (R := ℤ) B) m))
  rw [← universalNormEDS] at this
  simpa only [map_mul, map_invarNum, map_invarDenom,
    Function.comp_def, ← normEDS_eq_aeval, map_add, map_pow, aeval_X] using this

private lemma redInvar_normEDS_of_mem_nonZeroDivisors (hb : b ∈ R⁰) (hc : c ∈ R⁰) (m : ℤ) :
    redInvarNum b c d m = redInvarDenom b c d m * (d + b ^ 4) := by
  rw [← mul_cancel_right_mem_nonZeroDivisors hb, ← mul_cancel_right_mem_nonZeroDivisors hc,
    ← invarNum_eq_redInvarNum_mul, invar₂_normEDS, invarDenom_eq_redInvarDenom_mul]
  ring

open MvPolynomial Param in
lemma redInvar_normEDS (m : ℤ) :
    redInvarNum b c d m = redInvarDenom b c d m * (d + b ^ 4) := by
  have := congr(aeval (Param.rec b c d) $(redInvar_normEDS_of_mem_nonZeroDivisors
    (b := X (R := ℤ) B) (c := X Param.C) (d := X D) ?_ ?_ m))
  · simpa only [map_redInvarNum, map_mul, map_add, map_pow, map_redInvarDenom, aeval_X] using this
  all_goals exact mem_nonZeroDivisors_of_ne_zero (X_ne_zero _)
end

end

end PortEllSequenceCore

section PortEllSequenceUniversal

noncomputable section

open scoped Polynomial.Bivariate

namespace WeierstrassCurve

inductive Coeff : Type | A₁ : Coeff | A₂ : Coeff | A₃ : Coeff | A₄ : Coeff | A₆ : Coeff

namespace Affine.CoordinateRing

lemma algebraMap_injective' {R : Type*} [CommRing R] (W : Affine R) :
    Function.Injective (algebraMap R W.CoordinateRing) := by
  have h : Function.Injective (algebraMap (Polynomial R) W.CoordinateRing) :=
    (injective_iff_map_eq_zero _).mpr fun p hp ↦ And.left <|
      smul_basis_eq_zero (W' := W) (q := 0) <| by
        rw [smul, smul, mul_one, Polynomial.C_0, map_zero, zero_mul, add_zero]
        exact hp
  exact h.comp Polynomial.C_injective

end Affine.CoordinateRing

namespace Univ

open scoped Polynomial Polynomial.Bivariate
open Coeff

open MvPolynomial (X) in

def curve : Affine (MvPolynomial Coeff ℤ) :=
  { a₁ := X A₁, a₂ := X A₂, a₃ := X A₃, a₄ := X A₄, a₆ := X A₆ }

lemma Δ_curve_ne_zero : curve.Δ ≠ 0 := fun h ↦ by
  simp_rw [Δ, b₂, b₄, b₆, b₈, curve] at h
  apply_fun MvPolynomial.eval (Coeff.rec 0 0 0 0 1) at h
  simp at h

abbrev Poly : Type := (MvPolynomial Coeff ℤ)[X][Y]

protected abbrev Ring : Type := curve.CoordinateRing

protected abbrev Field : Type := FractionRing Univ.Ring

instance : CommRing Poly := Polynomial.commRing

lemma Poly.two_ne_zero : (2 : Poly) ≠ 0 :=
  Polynomial.C_ne_zero.mpr <| Polynomial.C_ne_zero.mpr fun h ↦ two_ne_zero' (α := ℤ) <|
    MvPolynomial.C_injective _ _ <| by rwa [← MvPolynomial.C_0] at h

def polyToField : Poly →+* Univ.Field := (algebraMap Univ.Ring _).comp <| AdjoinRoot.mk _

lemma polyToField_apply (p : Poly) :
    polyToField p = algebraMap Univ.Ring _ (AdjoinRoot.mk _ p) := rfl

lemma algebraMap_field_eq_comp :
    algebraMap (MvPolynomial Coeff ℤ) Univ.Field = polyToField.comp (algebraMap _ _) := rfl

lemma algebraMap_ring_eq_comp :
    algebraMap (MvPolynomial Coeff ℤ) Univ.Ring = (AdjoinRoot.mk _).comp (algebraMap _ _) :=
  rfl

@[simp] lemma polyToField_polynomial : polyToField curve.polynomial = 0 := by
  rw [polyToField_apply, AdjoinRoot.mk_self, map_zero]

lemma algebraMap_field_injective :
    Function.Injective (algebraMap (MvPolynomial Coeff ℤ) Univ.Field) :=
  (IsFractionRing.injective Univ.Ring Univ.Field).comp
    (Affine.CoordinateRing.algebraMap_injective' _)

abbrev pointedCurve : WeierstrassCurve Univ.Field :=
  baseChange curve Univ.Field

instance : pointedCurve.IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr <| by

    simpa only [pointedCurve, baseChange, map_Δ, map_ne_zero_iff _ algebraMap_field_injective]
      using Δ_curve_ne_zero

open Polynomial in
lemma equation_point : pointedCurve.toAffine.Equation (polyToField (C X)) (polyToField Y) := by
  simp_rw [Affine.Equation, pointedCurve, baseChange, algebraMap_field_eq_comp, ← map_map,
    Affine.map_polynomial, map_mapRingHom_evalEval, evalEval, eval_map,
    eval_C_X_eval₂_map_C_X, polyToField_polynomial]

open Polynomial Affine in

def Affine.point : (WeierstrassCurve.Affine.baseChange curve Univ.Field).Point :=
  .some (polyToField (C X)) (polyToField Y)
    ((pointedCurve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero
      (by simpa only [pointedCurve, baseChange, map_Δ, map_ne_zero_iff _ algebraMap_field_injective]
        using Δ_curve_ne_zero)).mp equation_point)

def Jacobian.point : Jacobian.Point (WeierstrassCurve.baseChange curve Univ.Field) :=
  Jacobian.Point.fromAffine Affine.point

open Polynomial (CC)

@[simp] lemma pointedCurve_a₁ : pointedCurve.a₁ = polyToField (CC curve.a₁) := rfl
@[simp] lemma pointedCurve_a₂ : pointedCurve.a₂ = polyToField (CC curve.a₂) := rfl
@[simp] lemma pointedCurve_a₃ : pointedCurve.a₃ = polyToField (CC curve.a₃) := rfl
@[simp] lemma pointedCurve_a₄ : pointedCurve.a₄ = polyToField (CC curve.a₄) := rfl
@[simp] lemma pointedCurve_a₆ : pointedCurve.a₆ = polyToField (CC curve.a₆) := rfl

abbrev curvePoly : WeierstrassCurve Poly := WeierstrassCurve.baseChange curve Poly

abbrev curveRing : WeierstrassCurve Univ.Ring :=
  WeierstrassCurve.baseChange curve Univ.Ring

abbrev curveField : WeierstrassCurve Univ.Field :=
  WeierstrassCurve.baseChange curve Univ.Field

end Univ

def cusp : Affine ℤ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 0 }

lemma cusp_equation_one_one : cusp.Equation 1 1 := by
  simp [Affine.Equation, Affine.polynomial, cusp, Polynomial.evalEval]

open Univ
variable {R} [CommRing R] (W : WeierstrassCurve R)

def specialize : MvPolynomial Coeff ℤ →+* R :=
  (MvPolynomial.aeval <| Coeff.rec W.a₁ W.a₂ W.a₃ W.a₄ W.a₆).toRingHom

lemma map_specialize : WeierstrassCurve.map Univ.curve W.specialize = W := by
  simp [specialize, curve, map]

namespace Univ

variable (x y : R)

open Polynomial (eval₂RingHom) in

def polyEval : Poly →+* R := eval₂RingHom (eval₂RingHom W.specialize x) y

open Polynomial in
lemma polyEval_apply (p : Poly) :
    polyEval W x y p = (p.map <| mapRingHom W.specialize).evalEval x y :=
  eval₂_eval₂RingHom_apply _ _ _ _

variable {W x y} (eqn : Affine.Equation W x y)

open Polynomial in

def ringEval : Univ.Ring →+* R :=
  AdjoinRoot.lift (eval₂RingHom W.specialize x) y <| by
    simp_rw [← coe_eval₂RingHom, eval₂RingHom_eval₂RingHom, RingHom.comp_apply, coe_mapRingHom]

    rw [← Affine.map_polynomial]
    simpa only [Affine.map, map_specialize, Affine.Equation, evalEval, coe_evalRingHom] using eqn

lemma ringEval_mk (p : Poly) : ringEval eqn (AdjoinRoot.mk _ p) = polyEval W x y p :=
  AdjoinRoot.lift_mk _ p

lemma ringEval_comp_mk : (ringEval eqn).comp (AdjoinRoot.mk _) = polyEval W x y :=
  RingHom.ext (ringEval_mk eqn)

lemma polyEval_comp_eq_specialize : (polyEval W x y).comp (algebraMap _ _) = W.specialize := by
  ext <;> simp [polyEval]

lemma ringEval_comp_eq_specialize : (ringEval eqn).comp (algebraMap _ _) = W.specialize := by
  rw [algebraMap_ring_eq_comp, ← RingHom.comp_assoc, ringEval_comp_mk, polyEval_comp_eq_specialize]

protected lemma Field.two_ne_zero : (2 : Univ.Field) ≠ 0 := by
  rw [← map_ofNat (algebraMap Univ.Ring _), map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h; replace h := congr(ringEval cusp_equation_one_one $h)
  rw [map_ofNat, map_zero] at h; cases h

lemma curveRing_map_ringEval : curveRing.map (ringEval eqn) = W := by
  rw [curveRing, WeierstrassCurve.baseChange, map_map, ringEval_comp_eq_specialize, map_specialize]

end Univ

end WeierstrassCurve

end

end PortEllSequenceUniversal

section PortEllSequenceDivisionPolys

open Polynomial
open scoped Polynomial.Bivariate

namespace WeierstrassCurve

variable {R : Type*} {S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R)

noncomputable section

def invar : R[X] := 6 * X ^ 2 + C W.b₂ * X + C W.b₄

def ψc : ℤ → R[X][Y] := compl₂EDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄)

open Affine (polynomial polynomialX polynomialY negPolynomial)
open EllSequence

lemma C_Ψ₃_eq :
    C W.Ψ₃ = (3 * C X + CC W.a₂) * C W.Ψ₂Sq - polynomialX W ^ 2
      + CC W.a₁ * W.ψ₂ * polynomialX W - CC W.a₁ ^ 2 * polynomial W := by
  simp_rw [Ψ₃, Ψ₂Sq, polynomial, polynomialX, ψ₂, polynomialY, b₂, b₄, b₆, b₈, CC]; simp only [map_ofNat, C_0, C_1, C_neg, C_add, C_sub, C_mul, C_pow]; ring

lemma preΨ₄_add_Ψ₂Sq_sq : W.preΨ₄ + W.Ψ₂Sq ^ 2 = W.invar * W.Ψ₃ := by
  rw [preΨ₄, Ψ₂Sq, invar, Ψ₃]
  linear_combination (norm := (simp only [map_ofNat, C_0, C_1, C_neg, C_add, C_sub, C_mul, C_pow]; ring_nf)) congr(C $W.b_relation) * (@X R _) ^ 2

lemma preΨ₄_add_ψ₂_pow_four : C W.preΨ₄ + W.ψ₂ ^ 4 =
    C (W.invar * W.Ψ₃) + 8 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq) := by
  simp_rw [show 4 = 2 * 2 by rfl, pow_mul, ψ₂_sq, add_sq,
    ← add_assoc, ← C_pow, ← C_add, preΨ₄_add_Ψ₂Sq_sq]; simp only [map_ofNat, C_0, C_1, C_neg, C_add, C_sub, C_mul, C_pow]; ring

lemma φ_mul_ψ (n : ℤ) : W.φ n * W.ψ n = C X * W.ψ n ^ 3 - invarDenom W.ψ 1 n := by
  rw [WeierstrassCurve.φ, invarDenom]; ring

protected def ωe (n : ℤ) : R[X][Y] :=
  redInvarDenom W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n *
    ((CC W.a₁ * polynomialY W - polynomialX W) * C W.Ψ₃
      + 4 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq))
  - compl₂EDSAux W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n + negPolynomial W * W.ψ n ^ 3

lemma ωe_spec (n : ℤ) :
    2 * W.ωe n + CC W.a₁ * W.φ n * W.ψ n + CC W.a₃ * W.ψ n ^ 3 = W.ψc n := by
  have hψ : W.ψ = normEDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) := rfl
  rw [ψc, compl₂EDS_eq_redInvarNum_sub, redInvar_normEDS, preΨ₄_add_ψ₂_pow_four,
    mul_assoc (C _), φ_mul_ψ, hψ, invarDenom_eq_redInvarDenom_mul, WeierstrassCurve.ωe, ← hψ,
    invar, b₂, b₄, ψ₂, Affine.polynomialY, Affine.polynomialX, Affine.negPolynomial]
  simp only [map_ofNat, C_0, C_1, C_neg, C_add, C_sub, C_mul, C_pow]; ring

lemma two_mul_ωe (n : ℤ) :
    2 * W.ωe n = W.ψc n - CC W.a₁ * W.φ n * W.ψ n - CC W.a₃ * W.ψ n ^ 3 := by
  rw [← ωe_spec]; abel

lemma ψc_spec (n : ℤ) : W.ψ n * W.ψc n = W.ψ (2 * n) := normEDS_mul_compl₂EDS _ _ _ _

@[simp] lemma ωe_zero : W.ωe 0 = 1 := by simp [WeierstrassCurve.ωe]

@[simp] lemma ωe_one : W.ωe 1 = Y := by simp [WeierstrassCurve.ωe, ψ₂, ← Affine.Y_sub_polynomialY]

@[simp] lemma ψc_neg (n : ℤ) : W.ψc (-n) = W.ψc n := by simp [ψc]

end

section Map

variable (f : R →+* S)

lemma map_invar : (W.map f).invar = W.invar.map f := by
  simp only [invar, map_b₂, map_b₄]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    map_C, map_X]

open Affine EllSequence in
lemma map_ωe (n : ℤ) : (W.map f).ωe n = (W.ωe n).map (mapRingHom f) := by
  simp_rw [WeierstrassCurve.ωe, ← coe_mapRingHom, map_add, map_sub, map_mul, map_redInvarDenom,
    map_compl₂EDSAux, map_polynomial, map_polynomialX, map_polynomialY, map_negPolynomial,
    map_ψ₂, map_Ψ₃, map_preΨ₄, map_Ψ₂Sq, map_ψ]; simp

end Map

end WeierstrassCurve

end PortEllSequenceDivisionPolys

section PortEllSequenceZSMul

open scoped Polynomial.Bivariate

namespace WeierstrassCurve

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R) (f : R →+* S)

noncomputable section

variable {x y : R}

namespace Univ

lemma evalEval_ψ₂ : W.ψ₂.evalEval x y = polyEval W x y curve.ψ₂ := by
  simp_rw [polyEval_apply, ← map_ψ₂, map_specialize]

lemma evalEval_Ψ₃ : (C W.Ψ₃).evalEval x y = polyEval W x y (C curve.Ψ₃) := by
  simp_rw [polyEval_apply, map_C, coe_mapRingHom, ← map_Ψ₃, map_specialize]

lemma evalEval_preΨ₄ : (C W.preΨ₄).evalEval x y = polyEval W x y (C curve.preΨ₄) := by
  simp_rw [polyEval_apply, map_C, coe_mapRingHom, ← map_preΨ₄, map_specialize]

variable {m n : ℤ}

lemma evalEval_ψ : (W.ψ n).evalEval x y = polyEval W x y (curve.ψ n) := by
  simp_rw [polyEval_apply, ← map_ψ, map_specialize]

lemma evalEval_φ : (W.φ n).evalEval x y = polyEval W x y (curve.φ n) := by
  simp_rw [polyEval_apply, ← map_φ, map_specialize]

open WeierstrassCurve (ψ φ ωe)

lemma cusp_ψ₂ : cusp.ψ₂ = 2 * Y := by
  simp [cusp, ψ₂, Affine.polynomialY, map_ofNat]

lemma cusp_Ψ₃ : cusp.Ψ₃ = 3 * X ^ 4 := by simp [cusp, Ψ₃, b₂, b₄, b₆, b₈]
lemma cusp_preΨ₄ : cusp.preΨ₄ = 2 * X ^ 6 := by simp [cusp, preΨ₄, b₂, b₄, b₆, b₈]

lemma polyEval_cusp_ψ : polyEval cusp 1 1 (curve.ψ n) = n := by
  rw [ψ, map_normEDS, ← evalEval_ψ₂, ← evalEval_Ψ₃, ← evalEval_preΨ₄, cusp_ψ₂, cusp_Ψ₃, cusp_preΨ₄]
  simp [evalEval, normEDS_two_three_two]

lemma polyEval_cusp_φ : polyEval cusp 1 1 (curve.φ n) = 1 := by
  simp_rw [φ, map_sub, map_mul, map_pow, polyEval_cusp_ψ, polyEval]
  simp only [coe_eval₂RingHom, eval₂_C, eval₂_X]; ring

abbrev ψᵤ (n : ℤ) : Univ.Field := polyToField (curve.ψ n)

lemma ψᵤ_eq_normEDS :
    ψᵤ = normEDS
      (polyToField curve.ψ₂) (polyToField <| C curve.Ψ₃) (polyToField <| C curve.preΨ₄) := by
  ext; rw [← map_normEDS]; rfl

lemma isEllSequence_ψᵤ : IsEllSequence' ψᵤ := by rw [ψᵤ_eq_normEDS]; exact IsEllSequence'.normEDS
lemma net_ψᵤ (p q r s) : EllSequence.net ψᵤ p q r s = 0 := by rw [ψᵤ_eq_normEDS]; apply net_normEDS

lemma ψᵤ_ne_zero (h0 : n ≠ 0) : ψᵤ n ≠ 0 := fun h ↦ by
  rw [ψᵤ, polyToField_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  replace h := congr(ringEval cusp_equation_one_one $h)
  rw [ringEval_mk, polyEval_cusp_ψ, map_zero] at h
  exact h0 h

lemma polyToField_φ_ne_zero : polyToField (curve.φ n) ≠ 0 := fun h ↦ by
  rw [polyToField_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  replace h := congr(ringEval cusp_equation_one_one $h)
  rw [ringEval_mk, polyEval_cusp_φ, map_zero] at h
  exact one_ne_zero h

lemma polyToField_ψ₂Sq : polyToField (C curve.Ψ₂Sq) = ψᵤ 2 ^ 2 := by
  rw [← map_pow, ψ_two, ψ₂_sq, map_add, map_mul, polyToField_polynomial, mul_zero, add_zero]

namespace Affine

variable (n)

def smulX : Univ.Field := polyToField (curve.φ n) / (ψᵤ n) ^ 2

def smulY : Univ.Field := polyToField (curve.ωe n) / (ψᵤ n) ^ 3
variable {n}

@[simp] lemma smulX_zero : smulX 0 = 0 := by simp [smulX, ψᵤ]
@[simp] lemma smulY_zero : smulY 0 = 0 := by simp [smulY, ψᵤ]
@[simp] lemma smulX_one : smulX 1 = polyToField (C X) := by simp [smulX, ψᵤ]
@[simp] lemma smulY_one : smulY 1 = polyToField Y := by simp [smulY, ψᵤ]

lemma smulX_eq (hn : n ≠ 0) :
    smulX n = smulX 1 - ψᵤ (n + 1) * ψᵤ (n - 1) / (ψᵤ n) ^ 2 := by
  rw [smulX, smulX_one, φ, map_sub, sub_div, map_mul, map_pow, mul_div_cancel_right₀, map_mul]
  exact pow_ne_zero _ (ψᵤ_ne_zero hn)

lemma smulX_two : smulX 2 = smulX 1 - ψᵤ 3 / (ψᵤ 2) ^ 2 := by
  simp [smulX_eq two_ne_zero, ψᵤ]

lemma smulX_sub_smulX (hm : m ≠ 0) (hn : n ≠ 0) :
    smulX m - smulX n = (ψᵤ (n + m) * ψᵤ (n - m)) / (ψᵤ n * ψᵤ m) ^ 2 := by
  rw [smulX_eq hm, smulX_eq hn, sub_sub_sub_cancel_left, div_sub_div]
  · rw [mul_pow]; congr; convert (isEllSequence_ψᵤ n m 1).symm using 1
    · ring
    · simp [ψᵤ]
  all_goals exact pow_ne_zero _ (ψᵤ_ne_zero <| by assumption)

lemma smulX_sub_sub_smulX_add (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    smulX (n - m) - smulX (n + m) = (ψᵤ (2 * n) * ψᵤ (2 * m)) / (ψᵤ (n + m) * ψᵤ (n - m)) ^ 2 := by
  rw [smulX_sub_smulX sub_ne add_ne]; ring_nf

lemma smulX_neg : smulX (-n) = smulX n := by simp_rw [smulX, φ_neg, ψᵤ, ψ_neg, ← map_pow, neg_sq]

lemma smulX_ne_zero (h0 : n ≠ 0) : smulX n ≠ 0 :=
  div_ne_zero polyToField_φ_ne_zero (pow_ne_zero _ <| ψᵤ_ne_zero h0)

lemma smulX_ne_smulX (ne : m ≠ n) (ne_neg : m ≠ -n) : smulX m ≠ smulX n := by
  obtain rfl | hm := eq_or_ne m 0
  · rw [smulX_zero]; exact (smulX_ne_zero ne.symm).symm
  obtain rfl | hn := eq_or_ne n 0
  · rw [smulX_zero]; exact smulX_ne_zero ne
  rw [← sub_ne_zero, smulX_sub_smulX hm hn]
  rw [ne_comm, ← sub_ne_zero] at ne
  rw [Ne, ← add_eq_zero_iff_eq_neg, add_comm] at ne_neg
  refine div_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ <| mul_ne_zero ?_ ?_) <;>
    apply ψᵤ_ne_zero <;> assumption

private lemma smulY_sub_negY_aux {F} [Field F] {a₁ a₃ x y z : F} (h0 : z ≠ 0) :
    y / z ^ 3 - (-(y / z ^ 3) - a₁ * (x / z ^ 2) - a₃) =
      z * (2 * y + a₁ * x * z + a₃ * z ^ 3) / z ^ 4 := by
  field_simp; ring

lemma smulY_sub_negY (h0 : n ≠ 0) :
    smulY n - pointedCurve.toAffine.negY (smulX n) (smulY n) = ψᵤ (2 * n) / (ψᵤ n) ^ 4 := by
  simp_rw [Affine.negY, pointedCurve_a₁, pointedCurve_a₃, smulX, smulY, ψᵤ, ← ψc_spec, ← ωe_spec,
    map_mul, map_add, map_mul, map_pow, map_ofNat]
  exact smulY_sub_negY_aux (ψᵤ_ne_zero h0)

lemma smulY_one_sub_negY :
    smulY 1 - pointedCurve.toAffine.negY (smulX 1) (smulY 1) = ψᵤ 2 := by
  rw [smulY_sub_negY one_ne_zero, mul_one, ψᵤ, ψᵤ, ψ_one, map_one, one_pow, div_one]

lemma smulY_one_ne_negY : smulY 1 ≠ pointedCurve.toAffine.negY (smulX 1) (smulY 1) := by
  rw [← sub_ne_zero, smulY_one_sub_negY]; exact ψᵤ_ne_zero two_ne_zero

def slopeOne : Univ.Field :=
  pointedCurve.toAffine.slope (smulX 1) (smulX 1) (smulY 1) (smulY 1)

lemma slopeOne_eq_neg_div : slopeOne = -polyToField curve.polynomialX / ψᵤ 2 := by
  rw [slopeOne, Affine.slope_of_Y_ne rfl smulY_one_ne_negY, smulY_one_sub_negY, Affine.polynomialX]
  congr
  simp [algebraMap_field_eq_comp, Polynomial.algebraMap_apply, map_ofNat]

private lemma addX_smul_one_smul_one_aux {F} [Field F] {a₁ a₂ x dx dy : F} (h0 : dy ≠ 0) :
    (-dx / dy) ^ 2 + a₁ * (-dx / dy) - a₂ - x - x - x =
      (dx ^ 2 - a₁ * dx * dy - (3 * x + a₂) * dy ^ 2) / dy ^ 2 := by

  field_simp; ring

lemma addX_smul_one_smul_one :
    pointedCurve.toAffine.addX (smulX 1) (smulX 1) slopeOne = smulX 2 := .symm <| by
  rw [smulX_two, Affine.addX, sub_eq_neg_add, ← eq_sub_iff_add_eq, ← neg_div _ (polyToField _),
    slopeOne_eq_neg_div, addX_smul_one_smul_one_aux (ψᵤ_ne_zero two_ne_zero)]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, polyToField_ψ₂Sq, ψᵤ,
    ψ_two, ψ_three, C_Ψ₃_eq, polyToField_polynomial, pointedCurve_a₁, pointedCurve_a₂, smulX_one]
  ring

private lemma addY_smul_one_smul_one_aux {F} [Field F] {a₁ a₃ dx dy x y ψ₃ t : F} (h0 : dy ≠ 0) :
    ((a₁ * dy - dx) * ψ₃ + 0 * t + (-y - (a₁ * x + a₃)) * dy ^ 3) / dy ^ 3 =
      -(-dx / dy * (x - ψ₃ / dy ^ 2 - x) + y) - a₁ * (x - ψ₃ / dy ^ 2) - a₃ := by
  field_simp; ring

open EllSequence in
lemma addY_smul_one_smul_one :
    pointedCurve.toAffine.addY (smulX 1) (smulX 1) (smulY 1) slopeOne = smulY 2 := .symm <| by
  rw [smulY, ωe, redInvarDenom_two, one_mul, compl₂EDSAux_two, sub_zero, Affine.addY,
    Affine.negAddY, addX_smul_one_smul_one, smulX_two, Affine.negY, Affine.negPolynomial,
    slopeOne_eq_neg_div, ← ψ₂, ← ψ_two, smulX_one, smulY_one, ψᵤ, ψᵤ, ψ_three]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, polyToField_polynomial, mul_zero]
  exact addY_smul_one_smul_one_aux (ψᵤ_ne_zero two_ne_zero)

private lemma smulY_neg_aux {F} [Field F] {a₁ a₃ x y z : F} (hz : z ≠ 0) :
    (y + a₁ * x * z + a₃ * z ^ 3) / (-z) ^ 3 = -(y / z ^ 3) - a₁ * (x / z ^ 2) - a₃ := by
  rw [neg_pow]; field_simp; ring

open Polynomial (CC) in

lemma ωe_neg' : curve.ωe (-n) =
    curve.ωe n + CC curve.a₁ * curve.φ n * curve.ψ n + CC curve.a₃ * curve.ψ n ^ 3 := by
  rw [← mul_cancel_left_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero Poly.two_ne_zero)]
  simp_rw [left_distrib, two_mul_ωe, ψc_neg, ψ_neg, φ_neg]; ring

lemma smulY_neg (h0 : n ≠ 0) :
    smulY (-n) = pointedCurve.toAffine.negY (smulX n) (smulY n) := by
  simp only [Affine.negY, pointedCurve_a₁, pointedCurve_a₃, smulX, smulY, ψ_neg, ωe_neg',
    map_add, map_neg, map_mul, map_pow, ψᵤ]
  exact smulY_neg_aux (ψᵤ_ne_zero h0)

private lemma smulX_add_aux {F} [Field F] {m n m₂ n₂ a s : F}
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) (hs : s ≠ 0) :
    n₂ / n ^ 4 * (m₂ / m ^ 4) / (a * s / (n * m) ^ 2) ^ 2 = n₂ * m₂ / (a * s) ^ 2 := by
  field_simp

lemma smulX_add (hm : m ≠ 0) (hn : n ≠ 0) (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    let ψ₂ x y := y - pointedCurve.toAffine.negY x y
    smulX (n + m) = smulX (n - m) -
      ψ₂ (smulX n) (smulY n) * ψ₂ (smulX m) (smulY m) / (smulX m - smulX n) ^ 2 := by
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', smulX_sub_sub_smulX_add add_ne sub_ne]
  simp_rw [smulY_sub_negY hm, smulY_sub_negY hn, smulX_sub_smulX hm hn]
  apply smulX_add_aux <;> apply ψᵤ_ne_zero <;> assumption

private lemma smulY_add_sub_negY_aux {F} [Field F] {m n m₂ n₂ a s am an : F}
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) (hs : s ≠ 0) :
    (m₂ / m ^ 4 * (an * m / (a * n) ^ 2) - n₂ / n ^ 4 * (am * n / (a * m) ^ 2))
      / (a * s / (n * m) ^ 2)
      = (an * m₂ * n - am * n₂ * m) * a / (s * n * m) / a ^ 4 := by

  field_simp

lemma smulY_add_sub_negY (hm : m ≠ 0) (hn : n ≠ 0) (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    let ψ₂ x y := y - pointedCurve.toAffine.negY x y
    ψ₂ (smulX (n + m)) (smulY (n + m)) =
      (ψ₂ (smulX m) (smulY m) * (smulX n - smulX (n + m))
        - ψ₂ (smulX n) (smulY n) * (smulX m - smulX (n + m))) / (smulX m - smulX n) := by
  simp_rw [smulY_sub_negY add_ne, smulY_sub_negY hm, smulY_sub_negY hn, smulX_sub_smulX hn add_ne,
    smulX_sub_smulX hm add_ne, smulX_sub_smulX hm hn, add_sub_cancel_left, add_sub_cancel_right]
  rw [smulY_add_sub_negY_aux]
  · congr; rw [eq_div_iff]
    · linear_combination (norm := ring_nf) (EllSequence.net_add_sub_iff _ n m).mp (net_ψᵤ _ _ _ _)
    apply_rules [mul_ne_zero, ψᵤ_ne_zero]
  all_goals apply ψᵤ_ne_zero; assumption

open Affine.Point

open WeierstrassCurve.Affine in
instance : AddGroup ((WeierstrassCurve.Affine.baseChange curve Univ.Field).Point) := inferInstance

theorem zsmul_point_eq_smulX_smulY : n ≠ 0 →
    ∃ h : Affine.Nonsingular curveField (smulX n) (smulY n),
      n • Affine.point = .some (smulX n) (smulY n) h := by

  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih h0 ↦ ?_
    obtain _|_|_|n := n
    · exact (h0 rfl).elim
    · simp_rw [zero_add, Nat.cast_one, one_zsmul, smulX_one, smulY_one]
      exact ⟨(pointedCurve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero
        (by simpa only [pointedCurve, baseChange, map_Δ, map_ne_zero_iff _ algebraMap_field_injective]
          using Δ_curve_ne_zero)).mp equation_point, rfl⟩
    all_goals obtain ⟨ns, eq⟩ := ih 1 (by omega) one_ne_zero
    · erw [← addX_smul_one_smul_one, ← addY_smul_one_smul_one, zero_add, add_zsmul _ 1 1, eq]
      exact ⟨Affine.nonsingular_add ns ns fun h ↦ smulY_one_ne_negY h.2,
        dif_neg fun h ↦ smulY_one_ne_negY h.2⟩
    set n2 := n + 1 + 1
    obtain ⟨ns1, eq1⟩ := ih (n + 1) (by omega) (by omega)
    obtain ⟨ns2, eq2⟩ := ih n2 (by omega) (by omega)
    have ne : smulX n2 ≠ smulX 1 := smulX_ne_smulX (by omega) (by omega)
    simp_rw [show (n + 1 : ℕ) = n2 + (-1 : ℤ) by omega, add_zsmul, neg_smul] at eq1
    let _U := pointedCurve.toAffine
    erw [eq2, eq, add_of_X_ne ne, Affine.Point.some.injEq] at eq1
    let L := _U.slope (smulX n2) (smulX 1) (smulY n2) (smulY 1)
    have X_eq : smulX (n2 + 1 : ℕ) = _U.addX (smulX n2) (smulX 1) L := by
      rw [Nat.cast_add, Nat.cast_one, smulX_add one_ne_zero (by omega) (by omega) (by omega),
        Affine.addX_eq_addX_negY_sub _ _ ne, sub_eq_add_neg (n2 : ℤ), ← eq1.1]; rfl
    have Y_eq : smulY (n2 + 1 : ℕ) = _U.addY (smulX n2) (smulX 1) (smulY n2) L := by
      rw [← mul_cancel_left_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero Field.two_ne_zero),
        ← add_right_cancel_iff (a := _U.a₁ * smulX (n2 + 1 : ℕ) + _U.a₃)]
      convert smulY_add_sub_negY (n := n2) one_ne_zero (by omega) (by omega) (by omega) using 1
      · simp_rw [Affine.negY, Nat.cast_add]; simp only [_U]; ring_nf
      convert _U.addY_sub_negY_addY (smulY n2) (smulY 1) ne using 1
      · rw [Affine.negY, ← X_eq]; ring
      · rw [← X_eq]; rfl
    rw [X_eq, Y_eq, n2.cast_add, add_zsmul, eq, eq2]
    exact ⟨Affine.nonsingular_add ns2 ns fun h ↦ (ne h.1).elim, add_of_X_ne ne⟩
  | neg hn n =>
    rw [neg_ne_zero]; intro h0
    obtain ⟨ns, eq⟩ := hn n h0
    simp_rw [smulX_neg, smulY_neg h0, neg_smul, eq, neg_some]
    exact ⟨(Affine.nonsingular_neg ..).mpr ns, trivial⟩

lemma zsmul_point_ne_zero (h0 : n ≠ 0) : n • Affine.point ≠ 0 := by
  obtain ⟨ns, eq⟩ := zsmul_point_eq_smulX_smulY h0
  rw [eq]; exact Affine.Point.some_ne_zero ns

end Affine

namespace Jacobian

open WeierstrassCurve.Jacobian

open Point in
lemma zsmul_point_ne_zero (h0 : n ≠ 0) : n • Jacobian.point ≠ 0 := by
  rw [Jacobian.point, ← toAffineAddEquiv_symm_apply, ← map_zsmul (toAffineAddEquiv _).symm,
    Ne, map_eq_zero_iff _ (toAffineAddEquiv _).symm.injective]
  exact Affine.zsmul_point_ne_zero h0

lemma zsmul_point_ne (h : m ≠ n) : m • Jacobian.point ≠ n • Jacobian.point := by
  rw [← sub_ne_zero, sub_eq_add_neg, ← sub_zsmul]
  exact zsmul_point_ne_zero (sub_ne_zero.mpr h)

abbrev smulPoly (n : ℤ) : Fin 3 → Poly := ![curve.φ n, curve.ωe n, curve.ψ n]

abbrev smulRing (n : ℤ) : Fin 3 → Univ.Ring := AdjoinRoot.mk _ ∘ smulPoly n

abbrev smulField (n : ℤ) : Fin 3 → Univ.Field := polyToField ∘ smulPoly n

theorem zsmul_point_eq_smulField : (n • Jacobian.point).point = ⟦smulField n⟧ := by
  rw [← fin3_def (smulField n), smulField, smulPoly]
  simp_rw [Function.comp, fin3_def_ext]
  obtain rfl | hn := eq_or_ne n 0
  · simp_rw [zero_zsmul, φ_zero, ωe_zero, ψ_zero, map_zero, map_one]; rfl
  obtain ⟨ns, eq⟩ := Affine.zsmul_point_eq_smulX_smulY hn
  change (n • (Point.toAffineAddEquiv _).symm Affine.point).point = _
  rw [← map_zsmul, eq]
  have := ψᵤ_ne_zero hn
  refine Quotient.sound ⟨.mk0 _ (inv_ne_zero this), ?_⟩
  simp_rw [Units.smul_def, Jacobian.smul_fin3]
  ext i; fin_cases i <;>
    simp only [Units.val_mk0, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    field_simp [Affine.smulX, Affine.smulY, this] <;> rfl

lemma dblZ_smulPoly : dblZ curvePoly (smulPoly n) = curve.ψ (2 * n) := by
  simp_rw [dblZ, smulPoly, negY, fin3_def_ext, curvePoly, baseChange, map, coe_algebraMap_eq_CC]
  rw [← ψc_spec _ n]; congr; convert curve.ωe_spec n using 1; ring

lemma nonsingular_smulField : Nonsingular curveField (smulField n) := by
  simpa only [zsmul_point_eq_smulField, Jacobian.nonsingularLift_iff] using (n • Jacobian.point).nonsingular

lemma dblXYZ_smulField : dblXYZ curveField (smulField n) = smulField (2 * n) := by
  obtain rfl | hn := eq_or_ne n 0
  ·

    rw [mul_zero]
    have h0 : smulField (0 : ℤ) = ![1, 1, 0] := by
      ext i
      fin_cases i <;> simp [smulField, smulPoly, φ_zero, ωe_zero, ψ_zero]
    rw [h0, dblXYZ_of_Z_eq_zero equation_zero rfl]
    simp

  have h2 : ((2 : ℤ) • (n • Jacobian.point)).point =
      ⟦dblXYZ curveField (smulField n)⟧ := by
    rw [two_zsmul, Point.add_point, zsmul_point_eq_smulField, addMap_eq, add_self]
  refine (equiv_iff_eq_of_Z_eq ?_ (ψᵤ_ne_zero <| mul_ne_zero two_ne_zero hn)).mp
    (Quotient.exact ?_)
  · simp only [smulField, smulPoly, fin3_def_ext, Function.comp, ← dblZ_smulPoly, ← map_dblZ]
    rfl
  rw [← h2, ← mul_zsmul]
  exact zsmul_point_eq_smulField

lemma dblXYZ_smulRing : dblXYZ curveRing (smulRing n) = smulRing (2 * n) :=
  (IsFractionRing.injective _ Univ.Field).comp_left <| by
    simp_rw [← map_dblXYZ]; exact dblXYZ_smulField

lemma addZ_smulPoly : addZ (smulPoly m) (smulPoly n) = curve.ψ (n + m) * curve.ψ (n - m) := by
  have hES : IsEllSequence' (WeierstrassCurve.ψ curve) := IsEllSequence'.normEDS
  simp_rw [addZ, smulPoly, φ]; convert (hES n m 1).symm using 1
  · simp only [fin3_def_ext]; ring
  · rw [ψ_one]; ring

lemma ωe_neg_eq_neg_negY : curve.ωe (-n) = -negY curvePoly (smulPoly n) := by

  simp_rw [Affine.ωe_neg' (n := n), negY, smulPoly, fin3_def_ext, curvePoly, baseChange, map,
    coe_algebraMap_eq_CC]
  ring

lemma smulPoly_neg : smulPoly (-n) = (-1 : Poly) • neg curvePoly (smulPoly n) := by
  simp [smulPoly, ωe_neg_eq_neg_negY, neg, smul_fin3, (show Odd 3 by decide).neg_pow]

lemma smulRing_neg : smulRing (-n) = (-1 : Univ.Ring) • neg curveRing (smulRing n) := by
  simp_rw [smulRing, smulPoly_neg, Jacobian.comp_smul, ← Jacobian.map_neg, map_neg, map_one]; rfl

lemma smulField_neg : smulField (-n) = (-1 : Univ.Field) • neg curveField (smulField n) := by
  simp_rw [smulField, smulPoly_neg, Jacobian.comp_smul, ← Jacobian.map_neg, map_neg, map_one]; rfl

lemma smulPoly_zero : smulPoly 0 = ![1, 1, 0] := by simp [smulPoly]
lemma smulField_zero : smulField 0 = ![1, 1, 0] := by simp [smulField, smulPoly_zero, comp_fin3]

lemma addXYZ_smulField :
    addXYZ curveField (smulField m) (smulField n) =
      polyToField (curve.ψ (n - m)) • smulField (n + m) := by
  obtain rfl | h := eq_or_ne m n
  · rw [sub_self, ψ_zero, map_zero, smul_fin3,
      addXYZ_self nonsingular_smulField.1, zero_pow two_ne_zero, zero_pow (by decide)]
    simp_rw [zero_mul]
  obtain rfl | ne_neg := eq_or_ne n (-m)
  · rw [← one_smul (M := Univ.Field) (smulField m), smulField_neg, neg_add_cancel,
      addXYZ_smul, one_mul, neg_one_sq (R := Univ.Field), addXYZ_neg nonsingular_smulField.1,
      one_smul, ← neg_add', ← two_mul, ψ_neg, map_neg, ← dblZ_smulPoly, ← map_dblZ, smulField_zero]
    rfl
  have hne : ¬ smulField m ≈ smulField n := fun heq ↦ zsmul_point_ne h <| by
    rw [Point.ext_iff, zsmul_point_eq_smulField, zsmul_point_eq_smulField]
    exact Quotient.sound heq
  have key : (m • Jacobian.point + n • Jacobian.point).point =
      ⟦addXYZ curveField (smulField m) (smulField n)⟧ := by
    rw [Point.add_point, zsmul_point_eq_smulField, zsmul_point_eq_smulField, addMap_eq,
      add_of_not_equiv hne]
  erw [← equiv_iff_eq_of_Z_eq]
  · exact Quotient.exact (by
      rw [smul_eq _ (ψᵤ_ne_zero <| sub_ne_zero_of_ne h.symm).isUnit,
        ← zsmul_point_eq_smulField, add_comm, add_zsmul, key])
  · conv_rhs => rw [smulField, comp_fin3, smul_fin3, (fin3_def_ext _ _ _).2.2, mul_comm]
    simp_rw [addXYZ, fin3_def_ext, ← map_mul, ← addZ_smulPoly, ← map_addZ]
  · rw [(smul_fin3_ext _ _).2.2]
    apply mul_ne_zero <;> apply ψᵤ_ne_zero <;> omega

lemma addXYZ_smulRing :
    addXYZ curveRing (smulRing m) (smulRing n) =
      AdjoinRoot.mk curve.polynomial (curve.ψ (n - m)) • smulRing (n + m) :=
  (IsFractionRing.injective Univ.Ring Univ.Field).comp_left <| by
    simp_rw [← map_addXYZ, Jacobian.comp_smul]; exact addXYZ_smulField

lemma addXYZ_smulRing₁ :
    addXYZ curveRing (smulRing n) (smulRing (n + 1)) = smulRing (2 * n + 1) := by
  rw [addXYZ_smulRing, add_sub_cancel_left, ψ_one, map_one, one_smul, two_mul, add_comm, add_assoc]

end Jacobian

end Univ

variable (x y) in

abbrev smulEval (n : ℤ) : Fin 3 → R := evalEval x y ∘ ![W.φ n, W.ωe n, W.ψ n]

variable {W} (eqn : W.toAffine.Equation x y)

open Univ Jacobian

lemma ringEval_comp_smulRing (n : ℤ) : ringEval eqn ∘ smulRing n = smulEval W x y n := by

  conv_rhs => rw [smulEval, ← W.map_specialize, map_φ, map_ωe, map_ψ, ← coe_mapRingHom,
    ← Jacobian.comp_fin3, ← Function.comp_assoc, ← smulPoly, ← coe_evalEvalRingHom,
    ← RingHom.coe_comp, ← eval₂RingHom_eval₂RingHom]
  rw [smulRing, ← Function.comp_assoc, ← RingHom.coe_comp, ringEval_comp_mk, polyEval]

lemma ringEval_ψ (n : ℤ) :
    ringEval eqn (AdjoinRoot.mk _ <| curve.ψ n) = evalEval x y (W.ψ n) :=
  congr_fun (ringEval_comp_smulRing eqn n) 2

include eqn in
lemma dblXYZ_smulEval (n : ℤ) : dblXYZ W (smulEval W x y n) = smulEval W x y (2 * n) := by
  simp_rw [← ringEval_comp_smulRing eqn, ← dblXYZ_smulRing, ← map_dblXYZ, curveRing_map_ringEval]

include eqn in
lemma addXYZ_smulEval (m n : ℤ) :
    addXYZ W (smulEval W x y m) (smulEval W x y n) =
      evalEval x y (W.ψ (n - m)) • smulEval W x y (n + m) := by

  simp_rw [← ringEval_comp_smulRing eqn, ← ringEval_ψ eqn]
  rw [← Jacobian.comp_smul, ← addXYZ_smulRing, ← map_addXYZ]

  simp_rw [curveRing_map_ringEval]

include eqn in
lemma addXYZ_smulEval₁ (n : ℤ) :
    addXYZ W (smulEval W x y n) (smulEval W x y (n + 1)) = smulEval W x y (2 * n + 1) := by
  simp_rw [← ringEval_comp_smulRing eqn, ← addXYZ_smulRing₁, ← map_addXYZ, curveRing_map_ringEval]

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

open Univ

theorem zsmul_eq_smulEval {x y : F} (h : Affine.Nonsingular W x y) (n : ℤ) :
    (n • Point.fromAffine (Affine.Point.some x y h)).point = ⟦smulEval W x y n⟧ := by

  have add_point_eq : ∀ (P Q : Jacobian.Point W) (P' Q' : Fin 3 → F),
      P.point = ⟦P'⟧ → Q.point = ⟦Q'⟧ → (P + Q).point = ⟦Jacobian.add W P' Q'⟧ := by
    intro P Q P' Q' hP hQ
    rw [Point.add_point, hP, hQ, addMap_eq]
  have two_zsmul_point : ∀ (P : Jacobian.Point W) (P' : Fin 3 → F), P.point = ⟦P'⟧ →
      (2 • P).point = ⟦dblXYZ W P'⟧ := by
    intro P P' hP
    rw [two_smul, add_point_eq P P P' P' hP hP, Jacobian.add_self]
  have add_point_of_ne : ∀ (P Q : Jacobian.Point W) (P' Q' : Fin 3 → F), P.point = ⟦P'⟧ →
      Q.point = ⟦Q'⟧ → P ≠ Q → (P + Q).point = ⟦addXYZ W P' Q'⟧ := by
    intro P Q P' Q' hP hQ ne
    rw [add_point_eq P Q P' Q' hP hQ, Jacobian.add_of_not_equiv fun h' ↦
      ne (Point.ext <| hP.trans <| (Quotient.sound h').trans hQ.symm)]
  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih ↦ ?_
    obtain _|_|n := n
    · rw [Nat.cast_zero, zero_smul, smulEval, comp_fin3]; congrm(⟦?_⟧); simp [evalEval]
    · rw [Nat.cast_one, one_smul, smulEval, comp_fin3]; congrm(⟦?_⟧); simp [evalEval]
    obtain ⟨n, rfl|rfl⟩ := n.even_or_odd'
    · rw [add_assoc, ← two_mul, ← left_distrib, Nat.cast_mul, mul_smul, natCast_zsmul,
        two_zsmul_point _ _ (ih _ <| by omega), dblXYZ_smulEval h.1]; rfl
    · rw [show 2 * n + 1 + 1 + 1 = (n + 1) + (n + 1 + 1) by omega, Nat.cast_add, add_smul,
        add_point_of_ne _ _ _ _ (ih _ <| by omega) (ih _ <| by omega), Nat.cast_add (n + 1),
        Nat.cast_one, addXYZ_smulEval₁ h.1, ← add_assoc, two_mul]
      simp_rw [Nat.cast_add]
      rw [ne_comm, ← sub_ne_zero, ← sub_smul, add_sub_cancel_left, Nat.cast_one, one_smul]
      apply Point.fromAffine_some_ne_zero
  | neg hn n =>
    simp_rw [_root_.neg_smul, Point.neg_point, hn, eq_comm]
    refine Quotient.sound ⟨-1, ?_⟩
    simp_rw [← ringEval_comp_smulRing h.1, smulRing_neg, Jacobian.comp_smul, ← Jacobian.map_neg,
      curveRing_map_ringEval, map_neg, map_one]
    rfl

end

end WeierstrassCurve

end PortEllSequenceZSMul

section PortEllSequenceAffineBridge

open Polynomial
open scoped Polynomial.Bivariate

namespace WeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)

omit [DecidableEq F] in

theorem evalEval_ψ_sq {x y : F} (h : W.toAffine.Equation x y) (n : ℤ) :
    ((W.ψ n).evalEval x y) ^ 2 = (W.ΨSq n).eval x := by
  have h0 : W.toAffine.polynomial.eval₂ (evalRingHom x) y = 0 := by
    rw [eval₂_evalRingHom]; exact h
  let e : W.toAffine.CoordinateRing →+* F := AdjoinRoot.lift (evalRingHom x) y h0
  have he : ∀ p : F[X][Y], e (Affine.CoordinateRing.mk W p) = p.evalEval x y := fun p ↦ by
    show AdjoinRoot.lift (evalRingHom x) y h0 (AdjoinRoot.mk _ p) = _
    rw [AdjoinRoot.lift_mk, eval₂_evalRingHom]
  calc ((W.ψ n).evalEval x y) ^ 2
      = e (Affine.CoordinateRing.mk W (W.ψ n)) ^ 2 := by rw [he]
    _ = e (Affine.CoordinateRing.mk W (W.ψ n) ^ 2) := (map_pow e _ 2).symm
    _ = e (Affine.CoordinateRing.mk W (C (W.ΨSq n))) := by
        rw [Affine.CoordinateRing.mk_ψ, Affine.CoordinateRing.mk_Ψ_sq]
    _ = (C (W.ΨSq n)).evalEval x y := he _
    _ = (W.ΨSq n).eval x := evalEval_C x y _

omit [DecidableEq F] in

theorem evalEval_φ {x y : F} (h : W.toAffine.Equation x y) (n : ℤ) :
    (W.φ n).evalEval x y = (W.Φ n).eval x := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_eq_mk.mp (Affine.CoordinateRing.mk_φ W n)
  have h0 : (W.toAffine.polynomial).evalEval x y = 0 := h
  have h1 := congrArg (evalEval x y) hp
  rw [evalEval_sub, evalEval_mul, h0, zero_mul, sub_eq_zero, evalEval_C] at h1
  exact h1

theorem smul_eq_zero_iff_evalEval_ψ {x y : F} (h : W.toAffine.Nonsingular x y) (n : ℤ) :
    n • (Affine.Point.some x y h) = 0 ↔ (W.ψ n).evalEval x y = 0 := by
  have key := zsmul_eq_smulEval (W := W) h n
  have hQns := (n • Jacobian.Point.fromAffine (Affine.Point.some x y h)).nonsingular
  rw [key] at hQns
  calc n • (Affine.Point.some x y h) = 0
      ↔ (Jacobian.Point.toAffineAddEquiv W).symm (n • Affine.Point.some x y h) =
        (Jacobian.Point.toAffineAddEquiv W).symm 0 := (AddEquiv.injective _).eq_iff.symm
    _ ↔ n • Jacobian.Point.fromAffine (Affine.Point.some x y h) = 0 := by
        rw [map_zsmul, map_zero, Jacobian.Point.toAffineAddEquiv_symm_apply]
    _ ↔ (⟦smulEval W x y n⟧ : Jacobian.PointClass F) = ⟦![1, 1, 0]⟧ := by
        rw [Jacobian.Point.ext_iff, key, Jacobian.Point.zero_point]
    _ ↔ (W.ψ n).evalEval x y = 0 := by
        constructor
        · intro heq
          have hz := (Jacobian.Z_eq_zero_of_equiv (Quotient.eq.mp heq)).mpr rfl
          simpa only [smulEval, Function.comp_apply, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons] using hz
        · intro hz
          refine Quotient.eq.mpr (Jacobian.equiv_zero_of_Z_eq_zero
            ((Jacobian.nonsingularLift_iff _).mp hQns) ?_)
          simpa only [smulEval, Function.comp_apply, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons] using hz

end WeierstrassCurve

end PortEllSequenceAffineBridge

section PortTorsionSmulFormulaEngine

namespace Deep

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Engine

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)

omit [DecidableEq F] in

theorem sub_negY_sq_eq_Ψ₂Sq_eval {x y : F} (e : W.Equation x y) :
    (y - W.negY x y) ^ 2 = (WeierstrassCurve.Ψ₂Sq W).eval x := by
  rw [equation_iff] at e
  simp only [negY, WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  linear_combination 4 * e

end Engine

end Deep

end PortTorsionSmulFormulaEngine

section PortGenNetIdentities

namespace Deep
namespace Gen

open WeierstrassCurve Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable (W : WeierstrassCurve F)

theorem ΨSq_eval_eq_zero_of_preΨ {m : ℕ} {x₀ : K}
    (h : ((W.baseChange K).preΨ (m : ℤ)).eval x₀ = 0) :
    ((W.baseChange K).ΨSq m).eval x₀ = 0 := by
  rw [preΨ_ofNat] at h
  rw [ΨSq_ofNat, eval_mul, eval_pow, h, zero_pow two_ne_zero, zero_mul]

variable [IsAlgClosed K] [DecidableEq K]

theorem isCoprime_ΨSq_succ [W.IsElliptic] (n : ℕ) :
    IsCoprime ((W.baseChange K).ΨSq n) ((W.baseChange K).ΨSq (n + 1)) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) (K := K)]
  intro x₀
  by_contra hcon
  push Not at hcon
  obtain ⟨hn0, hn1⟩ := hcon
  rw [coe_aeval_eq_eval] at hn0 hn1

  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root
    (C (1 : K) * X ^ 2 + C ((W.baseChange K).a₁ * x₀ + (W.baseChange K).a₃) * X +
      C (-(x₀ ^ 3 + (W.baseChange K).a₂ * x₀ ^ 2 + (W.baseChange K).a₄ * x₀ +
        (W.baseChange K).a₆)))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
  have heq : (W.baseChange K).toAffine.Equation x₀ y₀ := by
    rw [Affine.equation_iff]
    simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hy₀
    linear_combination hy₀
  have hns : (W.baseChange K).toAffine.Nonsingular x₀ y₀ :=
    (Affine.equation_iff_nonsingular).mp heq

  have hψ0 : ((W.baseChange K).ψ (n : ℤ)).evalEval x₀ y₀ = 0 := by
    have h2 := evalEval_ψ_sq (W.baseChange K) heq (n : ℤ)
    rw [hn0] at h2
    exact (pow_eq_zero_iff two_ne_zero).mp h2
  have hψ1 : ((W.baseChange K).ψ ((n : ℤ) + 1)).evalEval x₀ y₀ = 0 := by
    have h2 := evalEval_ψ_sq (W.baseChange K) heq ((n : ℤ) + 1)
    rw [hn1] at h2
    exact (pow_eq_zero_iff two_ne_zero).mp h2

  have h0 : (n : ℤ) • (Affine.Point.some x₀ y₀ hns) = 0 :=
    (smul_eq_zero_iff_evalEval_ψ (W.baseChange K) hns (n : ℤ)).mpr hψ0
  have h1 : ((n : ℤ) + 1) • (Affine.Point.some x₀ y₀ hns) = 0 :=
    (smul_eq_zero_iff_evalEval_ψ (W.baseChange K) hns ((n : ℤ) + 1)).mpr hψ1
  have hP : (Affine.Point.some x₀ y₀ hns : (W.baseChange K).toAffine.Point) = 0 := by
    have hsub := sub_smul ((n : ℤ) + 1) (n : ℤ) (Affine.Point.some x₀ y₀ hns)
    rw [h1, h0, sub_zero, add_sub_cancel_left, one_smul] at hsub
    exact hsub
  exact Affine.Point.some_ne_zero hns hP

end Deep.Gen

end PortGenNetIdentities

section PortGenInduction

namespace Deep
namespace Gen

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W : WeierstrassCurve F)

theorem smul_formula_or_zero [W.IsElliptic] {n : ℕ} (_hn : 0 < n) {x₀ y₀ : K}
    (h : (W.baseChange K).toAffine.Nonsingular x₀ y₀) :
    (((W.baseChange K).ΨSq n).eval x₀ ≠ 0 →
      ∃ (x' y' : K) (h' : (W.baseChange K).toAffine.Nonsingular x' y'),
        n • (Point.some x₀ y₀ h : (W.baseChange K).toAffine.Point) = Point.some x' y' h' ∧
          x' * ((W.baseChange K).ΨSq n).eval x₀ = ((W.baseChange K).Φ n).eval x₀) ∧
    (((W.baseChange K).ΨSq n).eval x₀ = 0 →
      n • (Point.some x₀ y₀ h : (W.baseChange K).toAffine.Point) = 0) := by
  have heq : (W.baseChange K).toAffine.Equation x₀ y₀ := h.left
  have hψsq := (W.baseChange K).evalEval_ψ_sq heq (n : ℤ)
  constructor
  ·
    intro hΨ
    have hψ : ((W.baseChange K).ψ (n : ℤ)).evalEval x₀ y₀ ≠ 0 := by
      intro h0
      exact hΨ (by rw [← hψsq, h0]; exact zero_pow two_ne_zero)
    have key := zsmul_eq_smulEval (W.baseChange K) h (n : ℤ)
    have hVz : smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 2 ≠ 0 := hψ
    have hV := key ▸ ((n : ℤ) • Jacobian.Point.fromAffine (Point.some x₀ y₀ h)).nonsingular
    have hQeq : ((n : ℤ) • Jacobian.Point.fromAffine (Point.some x₀ y₀ h)) =
        Jacobian.Point.mk hV := Jacobian.Point.ext key
    refine ⟨smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 0 /
        smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 2 ^ 2,
      smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 1 /
        smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 2 ^ 3,
      (Jacobian.nonsingular_of_Z_ne_zero hVz).mp hV, ?_, ?_⟩
    · calc n • (Point.some x₀ y₀ h : (W.baseChange K).toAffine.Point)
          = Jacobian.Point.toAffineAddEquiv (W.baseChange K)
            ((n : ℤ) • Jacobian.Point.fromAffine (Point.some x₀ y₀ h)) := by
            rw [map_zsmul, ← Jacobian.Point.toAffineAddEquiv_symm_apply,
              AddEquiv.apply_symm_apply, natCast_zsmul]
        _ = _ := by
            rw [hQeq, Jacobian.Point.toAffineAddEquiv_apply]
            exact Jacobian.Point.toAffineLift_of_Z_ne_zero hVz
    · show ((W.baseChange K).φ (n : ℤ)).evalEval x₀ y₀ /
          ((W.baseChange K).ψ (n : ℤ)).evalEval x₀ y₀ ^ 2 *
          ((W.baseChange K).ΨSq (n : ℤ)).eval x₀ =
          ((W.baseChange K).Φ (n : ℤ)).eval x₀
      rw [← hψsq, div_mul_cancel₀ _ (pow_ne_zero 2 hψ),
        (W.baseChange K).evalEval_φ heq]
  ·
    intro hΨ
    have hψ0 : ((W.baseChange K).ψ (n : ℤ)).evalEval x₀ y₀ = 0 :=
      sq_eq_zero_iff.mp (hψsq.trans hΨ)
    rw [← natCast_zsmul]
    exact ((W.baseChange K).smul_eq_zero_iff_evalEval_ψ h (n : ℤ)).mpr hψ0

end Deep.Gen

end PortGenInduction

section PortGenSmulFormula

namespace Deep
namespace Gen

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W : WeierstrassCurve F)

theorem smul_x_eq [W.IsElliptic] {n : ℕ} (hn : 0 < n) {x₀ y₀ : K}
    (h : (W.baseChange K).toAffine.Nonsingular x₀ y₀)
    (hns : ((W.baseChange K).ΨSq n).eval x₀ ≠ 0) :
    ∃ (x' y' : K) (h' : (W.baseChange K).toAffine.Nonsingular x' y'),
      n • (Point.some x₀ y₀ h : (W.baseChange K).toAffine.Point) = Point.some x' y' h' ∧
        x' * ((W.baseChange K).ΨSq n).eval x₀ = ((W.baseChange K).Φ n).eval x₀ :=
  (smul_formula_or_zero W hn h).1 hns

omit [DecidableEq K] in

private lemma eval_ne_of_isCoprime {f g : Polynomial K} (h : IsCoprime f g) {x₀ : K}
    (hf : f.eval x₀ = 0) (hg : g.eval x₀ = 0) : False := by
  obtain ⟨a, b, hab⟩ := h
  have h1 := congrArg (Polynomial.eval x₀) hab
  simp only [eval_add, eval_mul, hf, hg, mul_zero, add_zero, eval_one] at h1
  exact zero_ne_one h1

theorem isCoprime_Φ_ΨSq [IsAlgClosed K] [W.IsElliptic] {n : ℕ} (hn : 0 < n) :
    IsCoprime ((W.baseChange K).Φ n) ((W.baseChange K).ΨSq n) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) (K := K)]
  intro x₀
  by_contra hcon
  push Not at hcon
  obtain ⟨hΦ0, hΨ0⟩ := hcon
  rw [coe_aeval_eq_eval] at hΦ0 hΨ0
  have hΦdef : (W.baseChange K).Φ (n : ℤ) =
      X * (W.baseChange K).ΨSq (n : ℤ) -
        (W.baseChange K).preΨ ((n : ℤ) + 1) * (W.baseChange K).preΨ ((n : ℤ) - 1) *
          (if Even (n : ℤ) then 1 else (W.baseChange K).Ψ₂Sq) := rfl
  have h0 : ((W.baseChange K).preΨ ((n : ℤ) + 1)).eval x₀ *
      ((W.baseChange K).preΨ ((n : ℤ) - 1)).eval x₀ *
      (if Even (n : ℤ) then (1 : K) else ((W.baseChange K).Ψ₂Sq).eval x₀) = 0 := by
    have h1 := congrArg (Polynomial.eval x₀) hΦdef
    rw [hΦ0] at h1
    simp only [eval_sub, eval_mul, eval_X, apply_ite (Polynomial.eval x₀), eval_one, hΨ0,
      mul_zero, zero_sub] at h1
    linear_combination h1
  rcases mul_eq_zero.mp h0 with h12 | hG
  · rcases mul_eq_zero.mp h12 with hE | hF
    ·
      have hb : ((W.baseChange K).ΨSq ((n : ℤ) + 1)).eval x₀ = 0 := by
        have h2 := ΨSq_eval_eq_zero_of_preΨ W (m := n + 1) (K := K)
          (by rwa [Nat.cast_add, Nat.cast_one])
        rwa [Nat.cast_add, Nat.cast_one] at h2
      exact eval_ne_of_isCoprime (isCoprime_ΨSq_succ W n) hΨ0 hb
    ·
      have hb : ((W.baseChange K).ΨSq ((n - 1 : ℕ) : ℤ)).eval x₀ = 0 :=
        ΨSq_eval_eq_zero_of_preΨ W (m := n - 1) (K := K)
          (by rwa [Nat.cast_sub hn, Nat.cast_one])
      have hA := isCoprime_ΨSq_succ W (K := K) (n - 1)
      have hc : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
      rw [hc] at hA
      exact eval_ne_of_isCoprime hA hb hΨ0
  ·
    by_cases hev : Even (n : ℤ)
    · rw [if_pos hev] at hG
      exact one_ne_zero hG
    · rw [if_neg hev] at hG
      have hnodd : ¬Even n := fun h => hev (by exact_mod_cast h)
      have hb : ((W.baseChange K).ΨSq ((n : ℤ) + 1)).eval x₀ = 0 := by
        have h2 : ((W.baseChange K).ΨSq ((n + 1 : ℕ) : ℤ)).eval x₀ = 0 := by
          rw [ΨSq_ofNat, if_pos (Nat.even_add_one.mpr hnodd), eval_mul, hG, mul_zero]
        rwa [Nat.cast_add, Nat.cast_one] at h2
      exact eval_ne_of_isCoprime (isCoprime_ΨSq_succ W n) hΨ0 hb

theorem smul_eq_zero_of_ΨSq_eval_eq_zero [W.IsElliptic] {n : ℕ} (hn : 0 < n)
    {x₀ y₀ : K} (h : (W.baseChange K).toAffine.Nonsingular x₀ y₀)
    (hz : ((W.baseChange K).ΨSq n).eval x₀ = 0) :
    n • (Point.some x₀ y₀ h : (W.baseChange K).toAffine.Point) = 0 :=
  (smul_formula_or_zero W hn h).2 hz

end Deep.Gen

end PortGenSmulFormula

section PortGenCardViaFibers

namespace Deep
namespace Gen

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W : WeierstrassCurve F)

def nTorsion (n : ℕ) : AddSubgroup (W.baseChange K).toAffine.Point where
  carrier := {P | n • P = 0}
  zero_mem' := smul_zero n
  add_mem' {P Q} hP hQ := by
    have hP' : n • P = 0 := hP
    have hQ' : n • Q = 0 := hQ
    show n • (P + Q) = 0
    calc n • (P + Q) = n • P + n • Q := smul_add n P Q
    _ = 0 := by rw [hP', hQ', add_zero]
  neg_mem' {P} hP := by
    have hP' : n • P = 0 := hP
    show n • (-P) = 0
    calc n • (-P) = -(n • P) := smul_neg n P
    _ = 0 := by rw [hP', neg_zero]

theorem squarefree_roots_nodup {R : Type*} [CommRing R] [IsDomain R] {p : R[X]}
    (hsq : Squarefree p) : p.roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra h
  push Not at h
  have h2 : (X - C a) * (X - C a) ∣ p := by
    calc (X - C a) * (X - C a) = (X - C a) ^ 2 := (sq _).symm
      _ ∣ (X - C a) ^ rootMultiplicity a p := pow_dvd_pow _ h
      _ ∣ p := pow_rootMultiplicity_dvd p a
  exact not_isUnit_X_sub_C a (hsq _ h2)

omit [DecidableEq K] in

theorem wronskian_Φ_ΨSq_ne_zero [W.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0) :
    derivative ((W.baseChange K).Φ n) * (W.baseChange K).ΨSq n -
      (W.baseChange K).Φ n * derivative ((W.baseChange K).ΨSq n) ≠ 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain rfl | h2 : n = 1 ∨ 2 ≤ n := by omega
  · simp [Φ_one, ΨSq_one]
  · set E := W.baseChange K with hE
    have hnQ : ((n : ℕ) : K) ≠ 0 := hn
    have hm4 : 4 ≤ n ^ 2 := by nlinarith

    have hFlc : (E.Φ n).coeff (n ^ 2) = 1 := by
      simpa using WeierstrassCurve.coeff_Φ E (n : ℤ)
    have hGlc : (E.ΨSq n).coeff (n ^ 2 - 1) = (n : K) ^ 2 := by
      simpa using WeierstrassCurve.coeff_ΨSq E (n : ℤ)
    have hF'c : (derivative (E.Φ n)).coeff (n ^ 2 - 1) =
        ((n ^ 2 - 1 : ℕ) : K) + 1 := by
      rw [coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n ^ 2), hFlc, one_mul]
    have hG'c : (derivative (E.ΨSq n)).coeff (n ^ 2 - 2) =
        (n : K) ^ 2 * (((n ^ 2 - 2 : ℕ) : K) + 1) := by
      rw [coeff_derivative, (by omega : n ^ 2 - 2 + 1 = n ^ 2 - 1), hGlc]

    have hFdegle : (E.Φ n).natDegree ≤ n ^ 2 := by
      have h := WeierstrassCurve.natDegree_Φ_le E (n : ℤ)
      rwa [Int.natAbs_natCast] at h
    have hGdegle : (E.ΨSq n).natDegree ≤ n ^ 2 - 1 := by
      have h := WeierstrassCurve.natDegree_ΨSq_le E (n : ℤ)
      rwa [Int.natAbs_natCast] at h
    have hF'le : (derivative (E.Φ n)).natDegree ≤ n ^ 2 - 1 := by
      have h := natDegree_derivative_le (E.Φ (n : ℤ))
      omega
    have hG'le : (derivative (E.ΨSq n)).natDegree ≤ n ^ 2 - 2 := by
      have h := natDegree_derivative_le (E.ΨSq (n : ℤ))
      omega
    intro hzero
    have hco : (derivative (E.Φ n) * E.ΨSq n - E.Φ n * derivative (E.ΨSq n)).coeff
        (2 * n ^ 2 - 2) = 0 := by rw [hzero, coeff_zero]
    have e1 : (derivative (E.Φ n) * E.ΨSq n).coeff (2 * n ^ 2 - 2) =
        (((n ^ 2 - 1 : ℕ) : K) + 1) * (n : K) ^ 2 := by
      rw [(by omega : 2 * n ^ 2 - 2 = (n ^ 2 - 1) + (n ^ 2 - 1)),
        coeff_mul_add_eq_of_natDegree_le hF'le hGdegle, hF'c, hGlc]
    have e2 : (E.Φ n * derivative (E.ΨSq n)).coeff (2 * n ^ 2 - 2) =
        1 * ((n : K) ^ 2 * (((n ^ 2 - 2 : ℕ) : K) + 1)) := by
      rw [(by omega : 2 * n ^ 2 - 2 = n ^ 2 + (n ^ 2 - 2)),
        coeff_mul_add_eq_of_natDegree_le hFdegle hG'le, hFlc, hG'c]
    rw [coeff_sub, e1, e2] at hco
    have c1 : ((n ^ 2 - 1 : ℕ) : K) = (n : K) ^ 2 - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ n ^ 2)]
      ring
    have c2 : ((n ^ 2 - 2 : ℕ) : K) = (n : K) ^ 2 - 2 := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ n ^ 2)]
      ring
    rw [c1, c2] at hco
    exact pow_ne_zero 2 hnQ (by linear_combination hco)

theorem finite_not_squarefree_fiber [IsAlgClosed K] [W.IsElliptic] {n : ℕ}
    (hn : (n : K) ≠ 0) :
    {c : K | ¬ Squarefree
      ((W.baseChange K).Φ n - C c * (W.baseChange K).ΨSq n)}.Finite := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  set F' := (W.baseChange K).Φ n with hFdef
  set G := (W.baseChange K).ΨSq n with hGdef
  have hWr : derivative F' * G - F' * derivative G ≠ 0 := wronskian_Φ_ΨSq_ne_zero W hn
  have hroots : {x : K | (derivative F' * G - F' * derivative G).IsRoot x}.Finite :=
    finite_setOf_isRoot hWr
  refine Set.Finite.subset (hroots.image (fun x => F'.eval x / G.eval x)) ?_
  intro c hc
  rw [Set.mem_setOf_eq] at hc
  unfold Squarefree at hc
  push Not at hc
  obtain ⟨q, hq2, hqu⟩ := hc
  have hqdeg : q.degree ≠ 0 := fun h => hqu (isUnit_iff_degree_eq_zero.mpr h)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hqdeg
  have hdvd : (X - C x) * (X - C x) ∣ F' - C c * G :=
    dvd_trans (mul_dvd_mul (dvd_iff_isRoot.mpr hx) (dvd_iff_isRoot.mpr hx)) hq2
  obtain ⟨r, hr⟩ := hdvd
  have hpx : (F' - C c * G).eval x = 0 := by rw [hr]; simp
  have hp'x : (derivative (F' - C c * G)).eval x = 0 := by
    rw [hr]
    simp [derivative_mul, derivative_sub, derivative_X, derivative_C]
  have hFx : F'.eval x = c * G.eval x := by
    have h := hpx
    simp only [eval_sub, eval_mul, eval_C] at h
    exact sub_eq_zero.mp h
  have hF'x : (derivative F').eval x = c * (derivative G).eval x := by
    have h := hp'x
    rw [derivative_sub, derivative_C_mul] at h
    simp only [eval_sub, eval_mul, eval_C] at h
    exact sub_eq_zero.mp h
  have hGx : G.eval x ≠ 0 := by
    intro hG0
    have hF0 : F'.eval x = 0 := by rw [hFx, hG0, mul_zero]
    obtain ⟨a, b, hab⟩ := isCoprime_Φ_ΨSq W (K := K) hpos
    rw [← hFdef, ← hGdef] at hab
    have h1 := congrArg (Polynomial.eval x) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, hF0, hG0, mul_zero, mul_zero,
      add_zero] at h1
    exact zero_ne_one h1
  refine ⟨x, ?_, ?_⟩
  · show (derivative F' * G - F' * derivative G).IsRoot x
    simp only [IsRoot, eval_sub, eval_mul]
    rw [hFx, hF'x]
    ring
  · show F'.eval x / G.eval x = c
    rw [hFx, mul_div_assoc, div_self hGx, mul_one]

section AlgClosed

variable [IsAlgClosed K]

theorem smul_surjective [W.IsElliptic] {n : ℕ} (hodd : Odd n) (hn : (n : K) ≠ 0) :
    Function.Surjective (fun P : (W.baseChange K).toAffine.Point => n • P) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  intro Q
  rcases Q with _ | ⟨xQ, yQ, hQ⟩
  · refine ⟨0, ?_⟩
    show n • (0 : (W.baseChange K).toAffine.Point) = Point.zero
    rw [nsmul_zero]
    exact Point.zero_def
  set F' := (W.baseChange K).Φ n with hFdef
  set G := (W.baseChange K).ΨSq n with hGdef
  have hnQ : ((n : ℕ) : K) ≠ 0 := hn
  have hnZ : (((n : ℕ) : ℤ) : K) ≠ 0 := by exact_mod_cast hnQ
  have hFdeg : F'.natDegree = n ^ 2 := by
    have h := WeierstrassCurve.natDegree_Φ (W.baseChange K) (n : ℤ)
    rw [Int.natAbs_natCast] at h
    rw [hFdef, h]
  have hGdeg : G.natDegree = n ^ 2 - 1 := by
    have h := WeierstrassCurve.natDegree_ΨSq (W.baseChange K) hnZ
    rw [Int.natAbs_natCast] at h
    rw [hGdef, h]
  have h1n : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
  set p : K[X] := F' - C xQ * G with hpdef
  have hpdeg : p.natDegree = n ^ 2 := by
    rw [hpdef]
    rw [natDegree_sub_eq_left_of_natDegree_lt, hFdeg]
    refine lt_of_le_of_lt (natDegree_C_mul_le xQ G) ?_
    rw [hFdeg, hGdeg]
    omega
  have hpdegne : p.degree ≠ 0 := by
    have hpos' : 0 < p.natDegree := by rw [hpdeg]; omega
    exact (natDegree_pos_iff_degree_pos.mp hpos').ne'
  obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root p hpdegne
  have hpx : p.eval x₀ = 0 := hx₀
  have hroot : F'.eval x₀ = xQ * G.eval x₀ := by
    rw [hpdef, eval_sub, eval_mul, eval_C, sub_eq_zero] at hpx
    exact hpx
  have hGx : G.eval x₀ ≠ 0 := by
    intro hG0
    have hF0 : F'.eval x₀ = 0 := by rw [hroot, hG0, mul_zero]
    obtain ⟨a, b, hab⟩ := isCoprime_Φ_ΨSq W (K := K) hpos
    rw [← hFdef, ← hGdef] at hab
    have h1 := congrArg (Polynomial.eval x₀) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, hF0, hG0, mul_zero, mul_zero,
      add_zero] at h1
    exact zero_ne_one h1

  obtain ⟨y₀, hy₀⟩ : ∃ y : K, (W.baseChange K).toAffine.Equation x₀ y := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
      (C 1 * X ^ 2 + C ((W.baseChange K).a₁ * x₀ + (W.baseChange K).a₃) * X
        + C (-(x₀ ^ 3 + (W.baseChange K).a₂ * x₀ ^ 2 + (W.baseChange K).a₄ * x₀ +
            (W.baseChange K).a₆)))
      (by rw [degree_quadratic one_ne_zero]; norm_num)
    refine ⟨y, ?_⟩
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X, one_mul] at hy
    linear_combination hy
  have h₀ : (W.baseChange K).toAffine.Nonsingular x₀ y₀ :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hy₀
  obtain ⟨x', y', h', hsmul, hx'⟩ := smul_x_eq W hpos h₀ hGx
  rw [← hFdef, ← hGdef] at hx'
  have hx'Q : x' = xQ := by
    rw [hroot] at hx'
    exact mul_right_cancel₀ hGx hx'
  subst hx'Q
  rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h'.1 hQ.1 rfl with rfl | rfl
  · exact ⟨Point.some x₀ y₀ h₀, hsmul⟩
  · have hnegQ : -(Point.some x' yQ hQ : (W.baseChange K).toAffine.Point) =
        Point.some x' ((W.baseChange K).toAffine.negY x' yQ)
          ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr hQ) := Point.neg_some hQ
    have hprev : n • (Point.some x₀ y₀ h₀ : (W.baseChange K).toAffine.Point) =
        -(Point.some x' yQ hQ) := by
      rw [hnegQ]
      exact hsmul
    have hsn : n • -(Point.some x₀ y₀ h₀ : (W.baseChange K).toAffine.Point) =
        -(n • (Point.some x₀ y₀ h₀ : (W.baseChange K).toAffine.Point)) :=
      neg_nsmul (Point.some x₀ y₀ h₀ : (W.baseChange K).toAffine.Point) n
    refine ⟨-(Point.some x₀ y₀ h₀), ?_⟩
    show n • -(Point.some x₀ y₀ h₀ : (W.baseChange K).toAffine.Point) = Point.some x' yQ hQ
    rw [hsn, hprev, neg_neg]

theorem card_smul_fiber [W.IsElliptic] {n : ℕ} (hodd : Odd n) (hn : (n : K) ≠ 0)
    (Q : (W.baseChange K).toAffine.Point) :
    Nat.card {P : (W.baseChange K).toAffine.Point // n • P = Q} = Nat.card (nTorsion W (K := K) n) := by
  obtain ⟨P₀, hP₀⟩ := smul_surjective W hodd hn Q
  have hP₀' : n • P₀ = Q := hP₀
  have e : nTorsion W (K := K) n ≃ {P : (W.baseChange K).toAffine.Point // n • P = Q} := by
    refine Equiv.subtypeEquiv (Equiv.addRight P₀) fun P => ?_
    show (P ∈ nTorsion W n) ↔ n • (P + P₀) = Q
    have hsa : n • (P + P₀) = n • P + n • P₀ := nsmul_add P P₀ n
    rw [hsa, hP₀']
    constructor
    · intro h
      have h' : n • P = 0 := h
      rw [h', zero_add]
    · intro h
      show n • P = 0
      exact add_right_cancel (h.trans (zero_add Q).symm)
  exact (Nat.card_congr e).symm

private noncomputable def qpoly (x : K) : K[X] :=
  X ^ 2 + (C ((W.baseChange K).a₁ * x + (W.baseChange K).a₃) * X +
    C (-(x ^ 3 + (W.baseChange K).a₂ * x ^ 2 + (W.baseChange K).a₄ * x +
      (W.baseChange K).a₆)))

omit [DecidableEq K] [IsAlgClosed K] in
private lemma degree_qpoly (x : K) : (qpoly W x).degree = 2 := by
  have hlt : (C ((W.baseChange K).a₁ * x + (W.baseChange K).a₃) * X +
      C (-(x ^ 3 + (W.baseChange K).a₂ * x ^ 2 + (W.baseChange K).a₄ * x +
        (W.baseChange K).a₆))).degree < ((X : K[X]) ^ 2).degree := by
    refine lt_of_le_of_lt degree_linear_le ?_
    rw [degree_X_pow]
    exact_mod_cast one_lt_two
  unfold qpoly
  rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
  exact Nat.cast_ofNat

omit [DecidableEq K] [IsAlgClosed K] in
private lemma qpoly_ne_zero (x : K) : qpoly W x ≠ 0 := by
  intro h
  have hd := degree_qpoly W x
  rw [h, degree_zero] at hd
  simp at hd

omit [DecidableEq K] [IsAlgClosed K] in
private lemma isRoot_qpoly_iff (x y : K) :
    (qpoly W x).IsRoot y ↔ (W.baseChange K).toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  unfold qpoly
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  constructor <;> intro h <;> linear_combination h

omit [DecidableEq K] in
private lemma exists_equation_y (x : K) :
    ∃ y : K, (W.baseChange K).toAffine.Equation x y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (qpoly W x)
    (by rw [degree_qpoly]; norm_num)
  exact ⟨y, (isRoot_qpoly_iff W x y).mp hy⟩

private noncomputable def coords : (W.baseChange K).toAffine.Point → K × K
  | .zero => (0, 0)
  | .some x y _ => (x, y)

omit [DecidableEq K] [IsAlgClosed K] in

theorem Ψ₂Sq_ne_zero_of_isElliptic [W.IsElliptic] : (W.baseChange K).Ψ₂Sq ≠ 0 := by
  intro h0
  set E := W.baseChange K with hE
  rw [Ψ₂Sq_eq, Cubic.toPoly_eq_zero_iff] at h0
  have h4 : (4 : K) = 0 := congrArg Cubic.a h0
  have hb₂ : E.b₂ = 0 := congrArg Cubic.b h0
  have hb₆ : E.b₆ = 0 := congrArg Cubic.d h0
  have h2 : (2 : K) = 0 := by
    have h22 : (2 : K) * 2 = 0 := by linear_combination h4
    rcases mul_eq_zero.mp h22 with h | h <;> exact h
  have hΔ : E.Δ = 0 := by
    rw [show E.Δ = -E.b₂ ^ 2 * E.b₈ - 8 * E.b₄ ^ 3 - 27 * E.b₆ ^ 2 +
        9 * E.b₂ * E.b₄ * E.b₆ from rfl]
    linear_combination (-E.b₂ * E.b₈ + 9 * E.b₄ * E.b₆) * hb₂ +
      (-27 * E.b₆) * hb₆ + (-4 * E.b₄ ^ 3) * h2
  exact E.isUnit_Δ.ne_zero hΔ

theorem exists_double_fiber_card [W.IsElliptic] {n : ℕ} (hodd : Odd n)
    (hn : (n : K) ≠ 0) :
    ∃ Q : (W.baseChange K).toAffine.Point,
      Nat.card {P : (W.baseChange K).toAffine.Point // n • P = Q ∨ n • P = -Q} = 2 * n ^ 2 := by
  classical
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  set F' := (W.baseChange K).Φ n with hFdef
  set G := (W.baseChange K).ΨSq n with hGdef
  have hnQ : ((n : ℕ) : K) ≠ 0 := hn
  have hnZ : (((n : ℕ) : ℤ) : K) ≠ 0 := by exact_mod_cast hnQ

  have hB : {c : K | ¬ Squarefree (F' - C c * G)}.Finite := finite_not_squarefree_fiber W hn
  have hΨ₂ne : (W.baseChange K).Ψ₂Sq ≠ 0 := Ψ₂Sq_ne_zero_of_isElliptic W
  have hB' : ((fun x => F'.eval x / G.eval x) ''
      {x : K | (W.baseChange K).Ψ₂Sq.IsRoot x}).Finite :=
    (finite_setOf_isRoot hΨ₂ne).image _
  obtain ⟨c, hc⟩ := (hB.union hB').infinite_compl.nonempty
  rw [Set.mem_compl_iff, Set.mem_union] at hc
  push Not at hc
  obtain ⟨hcB, hcB'⟩ := hc
  have hsqf : Squarefree (F' - C c * G) := not_not.mp hcB

  obtain ⟨yQ, hyQ⟩ := exists_equation_y W c
  have hQns : (W.baseChange K).toAffine.Nonsingular c yQ :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hyQ
  refine ⟨Point.some c yQ hQns, ?_⟩
  set p : K[X] := F' - C c * G with hpdef

  have hFdeg : F'.natDegree = n ^ 2 := by
    have h := WeierstrassCurve.natDegree_Φ (W.baseChange K) (n : ℤ)
    rw [Int.natAbs_natCast] at h
    rw [hFdef, h]
  have hGdeg : G.natDegree = n ^ 2 - 1 := by
    have h := WeierstrassCurve.natDegree_ΨSq (W.baseChange K) hnZ
    rw [Int.natAbs_natCast] at h
    rw [hGdef, h]
  have hpdeg : p.natDegree = n ^ 2 := by
    rw [hpdef]
    rw [natDegree_sub_eq_left_of_natDegree_lt, hFdeg]
    refine lt_of_le_of_lt (natDegree_C_mul_le c G) ?_
    rw [hFdeg, hGdeg]
    have : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
    omega
  have hpco : p.coeff (n ^ 2) = 1 := by
    have hF1 : F'.coeff (n ^ 2) = 1 := by
      have h := WeierstrassCurve.coeff_Φ (W.baseChange K) (n : ℤ)
      rw [Int.natAbs_natCast] at h
      rw [hFdef, h]
    have hG0 : G.coeff (n ^ 2) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [hGdeg]
      have : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
      omega
    rw [hpdef, coeff_sub, coeff_C_mul, hF1, hG0, mul_zero, sub_zero]
  have hpne : p ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hpco
    exact zero_ne_one hpco

  have hnodup : p.roots.Nodup := squarefree_roots_nodup hsqf
  have hroots_card : p.roots.toFinset.card = n ^ 2 := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hpdeg]

  have key_F : ∀ x : K, p.eval x = 0 → F'.eval x = c * G.eval x := by
    intro x hx
    rw [hpdef, eval_sub, eval_mul, eval_C, sub_eq_zero] at hx
    exact hx
  have key_G : ∀ x : K, p.eval x = 0 → G.eval x ≠ 0 := by
    intro x hx hG0
    have hF0 : F'.eval x = 0 := by rw [key_F x hx, hG0, mul_zero]
    obtain ⟨a, b, hab⟩ := isCoprime_Φ_ΨSq W (K := K) hpos
    rw [← hFdef, ← hGdef] at hab
    have h1 := congrArg (Polynomial.eval x) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, hF0, hG0, mul_zero, mul_zero,
      add_zero] at h1
    exact zero_ne_one h1
  have key_Ψ₂ : ∀ x : K, p.eval x = 0 → (W.baseChange K).Ψ₂Sq.eval x ≠ 0 := by
    intro x hx h2
    refine hcB' ⟨x, h2, ?_⟩
    show F'.eval x / G.eval x = c
    rw [key_F x hx, mul_div_assoc, div_self (key_G x hx), mul_one]

  set R2fin : Finset (K × K) := p.roots.toFinset.biUnion
    (fun x => (qpoly W x).roots.toFinset.image (fun y => (x, y))) with hR2def
  have hmemR2 : ∀ z : K × K, z ∈ R2fin ↔
      p.eval z.1 = 0 ∧ (W.baseChange K).toAffine.Equation z.1 z.2 := by
    intro z
    rw [hR2def, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, hx, hz⟩
      rw [Finset.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [Multiset.mem_toFinset, mem_roots hpne] at hx
      rw [Multiset.mem_toFinset, mem_roots (qpoly_ne_zero W x)] at hy
      exact ⟨hx, (isRoot_qpoly_iff W x y).mp hy⟩
    · rintro ⟨h1, h2⟩
      refine ⟨z.1, ?_, ?_⟩
      · rw [Multiset.mem_toFinset, mem_roots hpne]
        exact h1
      · rw [Finset.mem_image]
        exact ⟨z.2, by
          rw [Multiset.mem_toFinset, mem_roots (qpoly_ne_zero W z.1)]
          exact (isRoot_qpoly_iff W z.1 z.2).mpr h2, rfl⟩

  have hfiber2 : ∀ x ∈ p.roots.toFinset,
      ((qpoly W x).roots.toFinset.image (fun y => (x, y))).card = 2 := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hpne] at hx
    obtain ⟨y₀, hy₀⟩ := exists_equation_y W x
    have hny₀ : (W.baseChange K).toAffine.Equation x
        ((W.baseChange K).toAffine.negY x y₀) :=
      (WeierstrassCurve.Affine.equation_neg x y₀).mpr hy₀
    have hyne : y₀ ≠ (W.baseChange K).toAffine.negY x y₀ := by
      intro hy
      refine key_Ψ₂ x hx ?_
      have hsq := sub_negY_sq_eq_Ψ₂Sq_eval ((W.baseChange K).toAffine) hy₀
      rw [← hsq, ← hy, sub_self]
      ring
    rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.ext_iff.mp hab).2)]
    refine le_antisymm ?_ ?_
    · refine le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) ?_)
      rw [natDegree_eq_of_degree_eq_some (degree_qpoly W x)]
    · have hsub : ({y₀, (W.baseChange K).toAffine.negY x y₀} : Finset K) ⊆
          (qpoly W x).roots.toFinset := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Multiset.mem_toFinset, mem_roots (qpoly_ne_zero W x)]
        rcases hy with rfl | rfl
        · exact (isRoot_qpoly_iff W x y).mpr hy₀
        · exact (isRoot_qpoly_iff W x _).mpr hny₀
      calc 2 = ({y₀, (W.baseChange K).toAffine.negY x y₀} : Finset K).card :=
            (Finset.card_pair hyne).symm
        _ ≤ _ := Finset.card_le_card hsub

  have hR2card : R2fin.card = 2 * n ^ 2 := by
    rw [hR2def, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl hfiber2, Finset.sum_const, smul_eq_mul, hroots_card,
        mul_comm]
    · intro x₁ hx₁ x₂ hx₂ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro z hz₁ hz₂
      rw [Finset.mem_image] at hz₁ hz₂
      obtain ⟨y₁, -, rfl⟩ := hz₁
      obtain ⟨y₂, -, hz⟩ := hz₂
      exact hne ((Prod.ext_iff.mp hz).1.symm)

  set Q : (W.baseChange K).toAffine.Point := Point.some c yQ hQns with hQdef
  have hQ0 : Q ≠ 0 := Point.some_ne_zero hQns
  have hnegQ : -Q = Point.some c ((W.baseChange K).toAffine.negY c yQ)
      ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr hQns) := Point.neg_some hQns
  have hPne0 : ∀ P : (W.baseChange K).toAffine.Point, (n • P = Q ∨ n • P = -Q) → P ≠ 0 := by
    rintro P hP rfl
    rw [nsmul_zero] at hP
    rcases hP with h | h
    · exact hQ0 h.symm
    · exact hQ0 (neg_eq_zero.mp h.symm)

  have hmaps : Set.MapsTo (coords W) {P : (W.baseChange K).toAffine.Point | n • P = Q ∨ n • P = -Q}
      ↑R2fin := by
    rintro P hP
    have hP0 : P ≠ 0 := hPne0 P hP
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd Point.zero_def.symm hP0
    · have hP' : n • (Point.some x y h : (W.baseChange K).toAffine.Point) = Q ∨
          n • (Point.some x y h : (W.baseChange K).toAffine.Point) = -Q := hP
      have hGx : G.eval x ≠ 0 := by
        intro hG0
        have hz : n • (Point.some x y h : (W.baseChange K).toAffine.Point) = 0 :=
          smul_eq_zero_of_ΨSq_eval_eq_zero W hpos h hG0
        rw [hz] at hP'
        rcases hP' with h' | h'
        · exact hQ0 h'.symm
        · exact hQ0 (neg_eq_zero.mp h'.symm)
      obtain ⟨x', y', h', hsmul, hx'⟩ := smul_x_eq W hpos h hGx
      have hx'c : x' = c := by
        rw [hsmul] at hP'
        rcases hP' with h'' | h''
        · rw [hQdef] at h''
          exact (Point.some.inj h'').1
        · rw [hnegQ] at h''
          exact (Point.some.inj h'').1
      have hpx : p.eval x = 0 := by
        rw [hpdef, eval_sub, eval_mul, eval_C, sub_eq_zero, ← hx'c]
        exact hx'.symm
      rw [Finset.mem_coe, hmemR2]
      exact ⟨hpx, h.1⟩
  have hinj : Set.InjOn (coords W) {P : (W.baseChange K).toAffine.Point | n • P = Q ∨ n • P = -Q} := by
    rintro P₁ hP₁ P₂ hP₂ hco
    rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
    · exact absurd Point.zero_def.symm (hPne0 _ hP₁)
    · rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
      · exact absurd Point.zero_def.symm (hPne0 _ hP₂)
      · simp only [coords] at hco
        obtain ⟨hx, hy⟩ := Prod.ext_iff.mp hco
        subst hx
        subst hy
        rfl
  have hsurj : Set.SurjOn (coords W) {P : (W.baseChange K).toAffine.Point | n • P = Q ∨ n • P = -Q}
      ↑R2fin := by
    rintro z hz
    rw [Finset.mem_coe, hmemR2] at hz
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨x, y⟩ := z
    have h : (W.baseChange K).toAffine.Nonsingular x y :=
      WeierstrassCurve.Affine.equation_iff_nonsingular.mp hz2
    have hGx : G.eval x ≠ 0 := key_G x hz1
    obtain ⟨x', y', h', hsmul, hx'⟩ := smul_x_eq W hpos h hGx
    have hx'c : x' = c := by
      have hFc := key_F x hz1
      rw [hFc] at hx'
      exact mul_right_cancel₀ hGx hx'
    subst hx'c
    have hy' := WeierstrassCurve.Affine.Y_eq_of_X_eq h'.1 hQns.1 rfl
    refine ⟨Point.some x y h, ?_, rfl⟩
    rcases hy' with rfl | rfl
    · exact Or.inl hsmul
    · refine Or.inr ?_
      rw [hnegQ]
      exact hsmul

  have hbij : Set.BijOn (coords W) {P : (W.baseChange K).toAffine.Point | n • P = Q ∨ n • P = -Q}
      ↑R2fin := ⟨hmaps, hinj, hsurj⟩
  calc Nat.card {P : (W.baseChange K).toAffine.Point // n • P = Q ∨ n • P = -Q}
      = Set.ncard {P : (W.baseChange K).toAffine.Point | n • P = Q ∨ n • P = -Q} :=
        Nat.card_coe_set_eq _
    _ = (coords W '' {P : (W.baseChange K).toAffine.Point | n • P = Q ∨ n • P = -Q}).ncard :=
        (hbij.injOn.ncard_image).symm
    _ = (↑R2fin : Set (K × K)).ncard := by rw [hbij.image_eq]
    _ = R2fin.card := Set.ncard_coe_finset _
    _ = 2 * n ^ 2 := hR2card

theorem card_nTorsion_odd_fibers [W.IsElliptic] {n : ℕ} (hodd : Odd n)
    (hn : (n : K) ≠ 0) :
    Nat.card (nTorsion W (K := K) n) = n ^ 2 := by
  classical
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨Q, hQ⟩ := exists_double_fiber_card W hodd hn
  by_cases hQQ : Q = -Q
  ·
    exfalso
    simp only [← hQQ, or_self] at hQ
    rw [card_smul_fiber W hodd hn Q] at hQ
    have hfin : Finite (nTorsion W (K := K) n) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [hQ]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hn0)
    have hdvd : 2 ∣ Nat.card (nTorsion W (K := K) n) := by
      rw [hQ]; exact dvd_mul_right 2 _
    have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' 2 hdvd
    have hcoe : addOrderOf (g : (W.baseChange K).toAffine.Point) = 2 :=
      (AddSubgroup.addOrderOf_coe g).trans hg
    have hgn : n • (g : (W.baseChange K).toAffine.Point) = 0 := g.2
    have hdvdn : addOrderOf (g : (W.baseChange K).toAffine.Point) ∣ n :=
      addOrderOf_dvd_of_nsmul_eq_zero hgn
    rw [hcoe] at hdvdn
    have hodd' := Nat.odd_iff.mp hodd
    omega
  ·
    have hdisj : Disjoint (fun P : (W.baseChange K).toAffine.Point => n • P = Q)
        (fun P : (W.baseChange K).toAffine.Point => n • P = -Q) := by
      rw [Pi.disjoint_iff]
      intro P
      rw [Prop.disjoint_iff]
      rintro ⟨h1, h2⟩
      exact hQQ (h1 ▸ h2)
    have e := subtypeOrEquiv (fun P : (W.baseChange K).toAffine.Point => n • P = Q)
      (fun P : (W.baseChange K).toAffine.Point => n • P = -Q) hdisj
    rw [Nat.card_congr e] at hQ
    haveI hfinsum : Finite ({P : (W.baseChange K).toAffine.Point // n • P = Q} ⊕
        {P : (W.baseChange K).toAffine.Point // n • P = -Q}) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [hQ]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hn0)
    haveI : Finite {P : (W.baseChange K).toAffine.Point // n • P = Q} :=
      Finite.of_injective
        (Sum.inl : {P : (W.baseChange K).toAffine.Point // n • P = Q} →
          {P : (W.baseChange K).toAffine.Point // n • P = Q} ⊕ {P : (W.baseChange K).toAffine.Point // n • P = -Q})
        Sum.inl_injective
    haveI : Finite {P : (W.baseChange K).toAffine.Point // n • P = -Q} :=
      Finite.of_injective
        (Sum.inr : {P : (W.baseChange K).toAffine.Point // n • P = -Q} →
          {P : (W.baseChange K).toAffine.Point // n • P = Q} ⊕ {P : (W.baseChange K).toAffine.Point // n • P = -Q})
        Sum.inr_injective
    rw [Nat.card_sum, card_smul_fiber W hodd hn Q, card_smul_fiber W hodd hn (-Q),
      ← two_mul] at hQ
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hQ

end AlgClosed

end Deep.Gen

end PortGenCardViaFibers

namespace AllTorsion

open WeierstrassCurve

/-- An embedding over the field generated by S has every element of S in its image. -/
private theorem cover (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (S : Set K) (hs : S.Finite) :
    ∃ (D : Type) (_ : Field D) (_ : NumberField D),
      ∀ (L : Type) [Field L] [NumberField L] [Algebra D L],
        ∃ i : L →+* K, S ⊆ Set.range i := by
  letI : Finite S := hs.to_subtype
  let D := IntermediateField.adjoin ℚ S
  haveI : FiniteDimensional ℚ D :=
    IntermediateField.finiteDimensional_adjoin (S := S) fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  letI : NumberField D := NumberField.of_module_finite ℚ D
  refine ⟨D, inferInstance, inferInstance, ?_⟩
  intro L _ _ _
  let i : L →ₐ[D] K := IsAlgClosed.lift
  refine ⟨i.toRingHom, ?_⟩
  intro x hx
  let d : D := ⟨x, IntermediateField.subset_adjoin ℚ S hx⟩
  exact ⟨algebraMap D L d, i.commutes d⟩

theorem descend (E : WeierstrassCurve ℚ) (l : ℕ) [Fact l.Prime]
    [DecidableEq (AlgebraicClosure ℚ)]
    (ho : Odd l)
    (h : ∀ j : ℕ, Odd j → Nat.card
      (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point j) = j ^ 2) :
    ∃ (D : Type) (_ : Field D) (_ : NumberField D),
      ∀ (L : Type) [Field L] [NumberField L] [Algebra D L] [DecidableEq L],
        (∃ ζ : L, IsPrimitiveRoot ζ l) ∧
        ∀ j : ℕ, j = l ∨ j = 5 ∨ j = 7 →
          Nat.card (AddSubgroup.torsionBy (E.baseChange L).toAffine.Point j) = j ^ 2 := by
  let m := l * 35
  have hm : Odd m := ho.mul (by decide)
  let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point m
  have hl : l.Prime := Fact.out
  have hpos : 0 < Nat.card T := by
    rw [show Nat.card T = m ^ 2 from h m hm]
    exact pow_pos (Nat.mul_pos hl.pos (by decide : 0 < 35)) 2
  haveI : Finite T := (Nat.card_pos_iff.mp hpos).2
  letI : NeZero (l : ℚ) := ⟨Nat.cast_ne_zero.mpr hl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) l
  let X : T → AlgebraicClosure ℚ := fun t => match t.val with
    | .zero => 0
    | .some x _ _ => x
  let Y : T → AlgebraicClosure ℚ := fun t => match t.val with
    | .zero => 0
    | .some _ y _ => y
  let S := insert ζ (Set.range X ∪ Set.range Y)
  have hs : S.Finite := ((Set.finite_range X).union (Set.finite_range Y)).insert ζ
  obtain ⟨D, dF, dN, hD⟩ := @cover (AlgebraicClosure ℚ) inferInstance inferInstance _
    (AlgebraicClosure.isAlgebraic ℚ) S hs
  refine ⟨D, dF, dN, ?_⟩
  intro L _ _ _ _
  obtain ⟨i, hi⟩ := hD L
  constructor
  · obtain ⟨z, hz⟩ := hi (Set.mem_insert ζ _)
    refine ⟨z, IsPrimitiveRoot.of_map_of_injective (f := i) ?_ i.injective⟩
    rwa [hz]
  let j := i.toRatAlgHom
  let f := Affine.Point.map (W' := E.toAffine) j
  have hf : Function.Injective f := Affine.Point.map_injective (W' := E.toAffine) j
  have liftPoint (P : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point) (hp : P ∈ T) :
      ∃ Q, f Q = P := by
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y he =>
      let t : T := ⟨.some x y he, hp⟩
      have hx : x ∈ Set.range i := hi (Set.mem_insert_of_mem ζ (Or.inl ⟨t, rfl⟩))
      have hy : y ∈ Set.range i := hi (Set.mem_insert_of_mem ζ (Or.inr ⟨t, rfl⟩))
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨.some a b ((E.toAffine.baseChange_nonsingular j.injective a b).mp he), rfl⟩

  intro n hn
  have hno : Odd n := by rcases hn with rfl | rfl | rfl; exact ho; decide; decide
  have hd : n ∣ m := by
    rcases hn with rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (by decide : 5 ∣ 35) l
    · exact dvd_mul_of_dvd_right (by decide : 7 ∣ 35) l
  let A := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point n
  have ha : A ≤ T := by
    intro P hP
    apply (AddSubgroup.torsionBy.nsmul_iff (n := m)).mpr
    obtain ⟨k, hk⟩ := hd
    rw [hk, mul_comm, mul_smul, (AddSubgroup.torsionBy.nsmul_iff (n := n)).mp hP]
    exact nsmul_zero _
  let U := AddSubgroup.torsionBy (E.baseChange L).toAffine.Point n
  let F : U → A := fun p => ⟨f p.val, (AddSubgroup.torsionBy.nsmul_iff (n := n)).mpr (by
    rw [← map_nsmul, (AddSubgroup.torsionBy.nsmul_iff (n := n)).mp p.property, map_zero])⟩
  have bij : Function.Bijective F := by
    refine ⟨fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e)), ?_⟩
    intro p
    obtain ⟨q, hq⟩ := liftPoint p.val (ha p.property)
    have hq' : n • q = 0 := by
      apply hf
      rw [map_nsmul, hq, map_zero]
      exact (AddSubgroup.torsionBy.nsmul_iff (n := n)).mp p.property
    exact ⟨⟨q, (AddSubgroup.torsionBy.nsmul_iff (n := n)).mpr hq'⟩, Subtype.ext hq⟩
  exact (Nat.card_congr (Equiv.ofBijective F bij)).trans (h n hno)

end AllTorsion

open WeierstrassCurve

private theorem splitAll :
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∀ (l : ℕ) [Fact l.Prime], 2 < l →
    ∃ (D : Type) (_ : Field D) (_ : NumberField D),
    ∀ (L : Type) [Field L] [NumberField L] [Algebra D L] [DecidableEq L],
      (∃ ζ : L, IsPrimitiveRoot ζ l) ∧
      ∀ j : ℕ, j = l ∨ j = 5 ∨ j = 7 →
        Nat.card (AddSubgroup.torsionBy (E.baseChange L).toAffine.Point j) = j ^ 2 := by
  classical
  intro E he l hp hl
  haveI : E.IsElliptic := by rwa [isElliptic_iff, isUnit_iff_ne_zero]
  have ho : Odd l := hp.out.odd_of_ne_two (by omega)

  apply AllTorsion.descend E l ho
  intro j hj
  have hn : (j : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact Nat.not_odd_zero hj)
  rw [← Deep.Gen.card_nTorsion_odd_fibers E hj hn]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun P =>
    AddSubgroup.torsionBy.nsmul_iff (n := j))

/-!
# Ruling out a rational cyclic subgroup at large primes

On a stable line Galois acts by a character. Its inertia has bounded
exponent off the torsion prime. At that prime one obtains either the
trivial or the cyclotomic character. Minkowski's bound then determines
a fixed power of the character everywhere. A single good Frobenius
excludes both possibilities when the torsion prime is large.
-/

namespace NoIsogeny

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup IsDiscreteValuationRing Ideal
open scoped Classical WithZero

private lemma character {G V : Type} [Group G] [AddCommGroup V]
    (l : ℕ) [Fact l.Prime] (a : G → V →+ V) (hone : ∀ x, a 1 x = x)
    (hmul : ∀ g h x, a (g*h) x = a g (a h x))
    (P : V) (hp : P ≠ 0) (ht : l • P = 0)
    (hs : ∀ g, ∃ n : ℕ, a g P = n • P) :
    ∃ (T : ZMod l →+ V) (χ : G →* ZMod l), Function.Injective T ∧
      ∀ g x, a g (T x) = T (χ g * x) := by
  let b : {f : ℤ →+ V // f l = 0} :=
    ⟨zmultiplesHom V P, by rw [zmultiplesHom_apply, natCast_zsmul]; exact ht⟩
  let T := ZMod.lift l b
  have hnat (n : ℕ) : T (n : ZMod l) = n • P := by
    rw [← Int.cast_natCast, show T = ZMod.lift l b from rfl, ZMod.lift_coe]
    exact natCast_zsmul P n
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    have hx' : x.val • P = 0 := by rw [← hnat, ZMod.natCast_zmod_val, hx]
    have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx'
    rw [addOrderOf_eq_prime ht hp] at hdiv
    exact (ZMod.natCast_zmod_val x).symm.trans ((ZMod.natCast_eq_zero_iff _ l).mpr hdiv)
  choose n hn using hs
  let c : G → ZMod l := fun g => n g
  have hc (g : G) : a g P = T (c g) := (hn g).trans (hnat (n g)).symm
  have act (g : G) (x : ZMod l) : a g (T x) = T (c g * x) := by
    have e : x = (x.val : ZMod l) := (ZMod.natCast_zmod_val x).symm
    conv_lhs => rw [e, hnat, map_nsmul, hc]
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  let χ : G →* ZMod l :=
    { toFun := c
      map_one' := by
        apply hi
        rw [← hc, hone]
        simpa using (hnat 1).symm
      map_mul' := by
        intro g h
        apply hi
        rw [← hc, hmul, hc h, act] }
  exact ⟨T, χ, hi, act⟩

/-- One bound for the inertia characters at all primes away from l. -/
def H1 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ N : ℕ, 0 < N ∧
    ∀ (l : ℕ) [Fact l.Prime], 7 < l →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L],
    (∀ j : ℕ, j = 5 ∨ j = 7 →
       Nat.card (AddSubgroup.torsionBy (E.baseChange L).toAffine.Point j) = j ^ 2) →
    ∀ (T : ZMod l →+ (E.baseChange L).toAffine.Point)
      (χ : (L ≃ₐ[ℚ] L) →* ZMod l), Function.Injective T →
      (∀ (g : L ≃ₐ[ℚ] L) x, Affine.Point.map (W' := E.toAffine) g.toAlgHom (T x) =
         T (χ g * x)) →
      ∀ p : ℕ, p.Prime → p ≠ l →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(p : ℤ)})),
        ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), χ σ ^ N = 1

/-- Trivial or cyclotomic inertia on the rational line at l. -/
def H2 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ c : ℕ,
    ∀ (l : ℕ) [Fact l.Prime], c < l →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L] (ζ : L) (hζ : IsPrimitiveRoot ζ l),
    ∀ (T : ZMod l →+ (E.baseChange L).toAffine.Point)
      (χ : (L ≃ₐ[ℚ] L) →* ZMod l), Function.Injective T →
      (∀ (g : L ≃ₐ[ℚ] L) x, Affine.Point.map (W' := E.toAffine) g.toAlgHom (T x) =
         T (χ g * x)) →
      (∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(l : ℤ)})),
        ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), χ σ = 1) ∨
      (∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(l : ℤ)})),
        ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), χ σ = (hζ.autToPow ℚ σ : ZMod l))

/-- A character of the rationals trivial on all inertia groups is trivial. -/
def H3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (l : ℕ) [Fact l.Prime] (N : ℕ)
    (ζ : L) (hζ : IsPrimitiveRoot ζ l) (χ : (L ≃ₐ[ℚ] L) →* ZMod l),
    (∀ p : ℕ, p.Prime → p ≠ l →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(p : ℤ)})),
        ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), χ σ ^ N = 1) →
    ((∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(l : ℤ)})),
        ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), χ σ = 1) ∨
      (∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(l : ℤ)})),
        ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), χ σ = (hζ.autToPow ℚ σ : ZMod l))) →
    (∀ g, χ g ^ N = 1) ∨ (∀ g, χ g ^ N = (hζ.autToPow ℚ g : ZMod l) ^ N)

/-- The two possible powers contradict a fixed good prime. -/
def H4 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∀ N : ℕ, 0 < N → ∃ B : ℕ,
    ∀ (l : ℕ) [Fact l.Prime], B < l →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L] (ζ : L) (hζ : IsPrimitiveRoot ζ l),
    ∀ (T : ZMod l →+ (E.baseChange L).toAffine.Point)
      (χ : (L ≃ₐ[ℚ] L) →* ZMod l), Function.Injective T →
      (∀ (g : L ≃ₐ[ℚ] L) x, Affine.Point.map (W' := E.toAffine) g.toAlgHom (T x) =
         T (χ g * x)) →
      ((∀ g, χ g ^ N = 1) ∨ (∀ g, χ g ^ N = (hζ.autToPow ℚ g : ZMod l) ^ N)) → False

set_option maxHeartbeats 800000 in
private theorem combine : H1 → H2 → H3 → H4 → (
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 →
    ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L],
      (∃ ζ : L, IsPrimitiveRoot ζ l) →
      (∀ j : ℕ, j = 5 ∨ j = 7 →
        Nat.card (AddSubgroup.torsionBy (E.baseChange L).toAffine.Point j) = j ^ 2) →
      ∀ P : (E.baseChange L).toAffine.Point, P ≠ 0 → l • P = 0 →
      ∃ g : L ≃ₐ[ℚ] L, ∀ n : ℕ, Affine.Point.map (W' := E.toAffine) g.toAlgHom P ≠ n • P) := by
  intro off atPrime globalPower exclude E he
  obtain ⟨N,hN,hoff⟩ := off E he
  obtain ⟨B,hB⟩ := exclude E he N hN
  obtain ⟨c,hc⟩ := atPrime E he
  refine ⟨max 7 (max B c),?_⟩
  intro l _ hl L _ _ _ _ hz haux P hp ht
  obtain ⟨ζ,hζ⟩ := hz
  by_contra! stable
  let V := (E.baseChange L).toAffine.Point
  let a (g : L ≃ₐ[ℚ] L) : V →+ V := Affine.Point.map (W' := E.toAffine) g.toAlgHom
  have one (x : V) : a 1 x = x := by cases x <;> rfl
  have mul (g h : L ≃ₐ[ℚ] L) (x : V) : a (g*h) x = a g (a h x) := by cases x <;> rfl
  obtain ⟨T,χ,hi,ha⟩ := character l a one mul P hp ht stable
  exact hB l (by omega) L ζ hζ T χ hi ha
    (globalPower L l N ζ hζ χ (hoff l (by omega) L haux T χ hi ha)
      (hc l (by omega) L ζ hζ T χ hi ha))

end NoIsogeny

/-!
# The local character at the torsion prime

If reduction on the line is nontrivial, inertia fixes the line pointwise.
Otherwise scaling to a cusp identifies the inertia action on a formal
parameter. The leading coefficient of a division polynomial and the
rational product of all parameters give opposite valuation inequalities.
-/

namespace FormalLine

open NumberField IsDedekindDomain WeierstrassCurve
open scoped WithZero

def H1 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ b : ℕ,
    ∀ (l : ℕ) [Fact l.Prime], b < l →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L],
    ∀ (T : ZMod l →+ (E.baseChange L).toAffine.Point)
      (χ : (L ≃ₐ[ℚ] L) →* ZMod l), Function.Injective T →
      (∀ (g : L ≃ₐ[ℚ] L) x, Affine.Point.map (W' := E.toAffine) g.toAlgHom (T x) =
         T (χ g * x)) →
    ∃ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver (Ideal.span {(l : ℤ)})),
    (∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), χ σ = 1) ∨
    ∃ (A : WeierstrassCurve (w.valuation L).valuationSubring)
        (x u : (ZMod l)ˣ → L) (t : L),
      w.valuation L t < 1 ∧ (∀ i, w.valuation L t ^ 2 * w.valuation L (x i) = 1) ∧
      (∀ i j, x i = x j → i = j ∨ i = -j) ∧
      (∀ i, ∃ (y : L) (h : (A.baseChange L).toAffine.Nonsingular (x i) y),
        l • Affine.Point.some (x i) y h = 0) ∧
      (∀ i, w.valuation L (u i) = w.valuation L t) ∧
      (∀ σ : L ≃ₐ[ℚ] L, ∃ c : (ZMod l)ˣ, ∀ i, σ (u i) = u (c*i)) ∧
      (∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), w.valuation L (σ t / t - ((χ σ).val : L)) < 1)

def H2 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], 2 < l → ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L],
    ∀ (v : Valuation L ℤᵐ⁰) (A : WeierstrassCurve v.valuationSubring)
      (x : (ZMod l)ˣ → L) (t : L),
    v t < 1 → (∀ i, v t ^ 2 * v (x i) = 1) →
    (∀ i j, x i = x j → i = j ∨ i = -j) →
    (∀ i, ∃ (y : L) (h : (A.baseChange L).toAffine.Nonsingular (x i) y),
        l • Affine.Point.some (x i) y h = 0) →
    v (l : L) ≤ v t ^ (l-1)

def H3 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (Ideal.span {(l : ℤ)})] (u : (ZMod l)ˣ → L) (t : L),
    w.valuation L t < 1 → (∀ i, w.valuation L (u i) = w.valuation L t) →
    (∀ σ : L ≃ₐ[ℚ] L, ∃ c : (ZMod l)ˣ, ∀ i, σ (u i) = u (c*i)) →
    w.valuation L t ^ (l-1) ≤ w.valuation L (l : L)

def H4 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (Ideal.span {(l : ℤ)})]
      (ζ : L) (hζ : IsPrimitiveRoot ζ l) (χ : (L ≃ₐ[ℚ] L) →* ZMod l),
    ((∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), χ σ = 1) ∨
      ∃ t : L, w.valuation L t ^ (l-1) = w.valuation L (l : L) ∧
        (∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), w.valuation L (σ t / t - ((χ σ).val : L)) < 1)) →
    (∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(l : ℤ)})),
        ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), χ σ = 1) ∨
      (∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(l : ℤ)})),
        ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), χ σ = (hζ.autToPow ℚ σ : ZMod l))

private theorem combine : H1 → H2 → H3 → H4 → NoIsogeny.H2 := by
  intro scale lower upper identify E he
  obtain ⟨b,hb⟩ := scale E he
  refine ⟨max b 2, ?_⟩
  intro l _ hl L _ _ _ _ ζ hζ T χ ht ha
  obtain ⟨w,hw,h⟩ := hb l (by omega) L T χ ht ha
  apply identify l L w ζ hζ χ
  rcases h with h | ⟨A,x,u,t,hs,hx,hf,hkill,hu,hg,hact⟩
  · exact Or.inl h
  exact Or.inr ⟨t, le_antisymm (upper l L w u t hs hu hg)
    (lower l (by omega) L (w.valuation L) A x t hs hx hf hkill), hact⟩

end FormalLine

-- Point addition argument adapted from Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.
-- Specialised to dilations with zero translation and shear.

open WeierstrassCurve
open scoped WithZero

namespace NodeScale

section
variable {K : Type} [Field K]

private def model (E : WeierstrassCurve K) (a : K) : WeierstrassCurve K :=
  ⟨a * E.a₁, a ^ 2 * E.a₂, a ^ 3 * E.a₃, a ^ 4 * E.a₄, a ^ 6 * E.a₆⟩

private lemma on_model {E : WeierstrassCurve K} {a x y : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0)
    (h : E.toAffine.Nonsingular x y) :
    (model E a).toAffine.Nonsingular (a ^ 2 * x) (a ^ 3 * y) := by
  have hc : model E a = (⟨(Units.mk0 a ha)⁻¹, 0, 0, 0⟩ : VariableChange K) • E := by
    simp [model, variableChange_def]
  have hd' : (model E a).Δ ≠ 0 := by
    rw [hc, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hd
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd').mp
  have he := (Affine.equation_iff x y).mp h.1
  simp only [Affine.equation_iff, model, toAffine]
  linear_combination a ^ 6 * he

private lemma neg_y (E : WeierstrassCurve K) (a x y : K) :
    (model E a).toAffine.negY (a ^ 2 * x) (a ^ 3 * y) = a ^ 3 * E.toAffine.negY x y := by
  simp only [Affine.negY, model, toAffine]
  ring

private lemma ratio {u : K} (hu : u ≠ 0) (a x y : K) :
    u * (a * x) / (u * y) = a * (x / y) := by
  rw [mul_div_mul_left _ _ hu, mul_div_assoc]

variable [DecidableEq K]

private lemma slope (E : WeierstrassCurve K) {a : K} (ha : a ≠ 0) (x z y w : K) :
    (model E a).toAffine.slope (a ^ 2 * x) (a ^ 2 * z) (a ^ 3 * y) (a ^ 3 * w) =
      a * E.toAffine.slope x z y w := by
  simp only [Affine.slope, neg_y, mul_right_inj' (pow_ne_zero 2 ha),
    mul_right_inj' (pow_ne_zero 3 ha)]
  split_ifs
  · rw [mul_zero]
  · rw [← mul_sub, ← ratio (pow_ne_zero 3 ha) a]
    congr 1
    simp only [model, toAffine]
    ring
  · rw [← mul_sub, ← mul_sub, ← ratio (pow_ne_zero 2 ha) a]
    congr 1
    ring

private def liftPoint {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    E.toAffine.Point → (model E a).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ (on_model hd ha h)

private noncomputable def liftHom {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    E.toAffine.Point →+ (model E a).toAffine.Point where
  toFun := liftPoint hd ha
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, w, g⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x = z ∧ y = E.toAffine.negY z w
      · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [liftPoint, Affine.Point.zero_def]
        exact (Affine.Point.add_of_Y_eq (congrArg (a ^ 2 * ·) hxy.1)
          (by rw [neg_y, hxy.2])).symm
      · have hxy' : ¬(a ^ 2 * x = a ^ 2 * z ∧ a ^ 3 * y =
            (model E a).toAffine.negY (a ^ 2 * z) (a ^ 3 * w)) := by
          simpa only [neg_y, mul_right_inj' (pow_ne_zero 2 ha),
            mul_right_inj' (pow_ne_zero 3 ha)] using hxy
        rw [Affine.Point.add_some hxy]
        simp only [liftPoint]
        rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, slope E ha]
        simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, model, toAffine]
        constructor <;> ring

private lemma injective {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    Function.Injective (liftHom hd ha) := by
  change Function.Injective (liftPoint hd ha)
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, w, g⟩) he
  · rfl
  · cases he
  · cases he
  · simpa only [liftPoint, Affine.Point.some.injEq, mul_right_inj' (pow_ne_zero 2 ha),
      mul_right_inj' (pow_ne_zero 3 ha)] using he
end

section
variable {K : Type} [Field K]

-- Outside the integral chart the leading monomials must have equal value.
private lemma bounds (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (hl : ∀ t ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v t ≤ 1)
    {x y : K} (h : E.toAffine.Nonsingular x y) :
    (v x ≤ 1 ∧ v y ≤ 1) ∨ (1 < v x ∧ v x < v y ∧ v y ^ 2 = v x ^ 3) := by
  have h₁ : v (E.a₁ * x) ≤ v x := by
    rw [v.map_mul]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₂ : v (E.a₂ * x ^ 2) ≤ v x ^ 2 := by
    rw [v.map_mul, v.map_pow]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₄ : v (E.a₄ * x) ≤ v x := by
    rw [v.map_mul]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₆ : v E.a₆ ≤ 1 := hl _ (by simp)
  let m := E.a₁ * x + E.a₃
  let r := E.a₂ * x ^ 2 + E.a₄ * x + E.a₆
  have he : y ^ 2 + m * y = x ^ 3 + r := by
    unfold m r
    rw [add_mul, ← add_assoc, ← add_assoc (x ^ 3), ← add_assoc (x ^ 3)]
    exact (Affine.equation_iff x y).mp h.1
  have hm : v m ≤ max (v x) 1 :=
    v.map_add_le (h₁.trans (le_max_left _ _)) ((hl E.a₃ (by simp)).trans (le_max_right _ _))
  have hbig (hy : max (v x) 1 < v y) : v (x ^ 3 + r) = v y ^ 2 := by
    have ht : v (m * y) < v (y ^ 2) := by
      rw [v.map_mul, v.map_pow, pow_two]
      exact mul_lt_mul_of_pos_right (hm.trans_lt hy) (lt_of_le_of_lt zero_le hy)
    rw [← he, v.map_add_eq_of_lt_left ht, v.map_pow]
  rcases le_or_gt (v x) 1 with hx | hx
  · left
    refine ⟨hx, le_of_not_gt fun hy => ?_⟩
    have hr : v (x ^ 3 + r) ≤ 1 := by
      refine v.map_add_le ?_ (v.map_add_le
        (v.map_add_le (h₂.trans (pow_le_one₀ zero_le hx)) (h₄.trans hx)) h₆)
      rw [v.map_pow]
      exact pow_le_one₀ zero_le hx
    rw [hbig (by rwa [max_eq_right hx])] at hr
    exact (one_lt_pow₀ hy (by decide : (2 : ℕ) ≠ 0)).not_ge hr
  · have h2 : v x < v x ^ 2 := lt_self_pow₀ hx (by decide)
    have h3 : v x ^ 2 < v x ^ 3 := pow_lt_pow_right₀ hx (by decide)
    have hr : v (x ^ 3 + r) = v x ^ 3 := by
      have ht : v r < v (x ^ 3) := by
        rw [v.map_pow]
        exact v.map_add_lt (v.map_add_lt (h₂.trans_lt h3) (h₄.trans_lt (h2.trans h3)))
          (h₆.trans_lt (hx.trans (h2.trans h3)))
      rw [v.map_add_eq_of_lt_left ht, v.map_pow]
    rw [max_eq_left hx.le] at hm hbig
    have hy : v x < v y := by
      by_contra! hy
      have hw : v (y ^ 2 + m * y) ≤ v x ^ 2 := by
        apply v.map_add_le
        · rw [v.map_pow]
          exact pow_le_pow_left₀ zero_le hy _
        · rw [v.map_mul, pow_two]
          exact mul_le_mul hm hy zero_le zero_le
      rw [he, hr] at hw
      exact h3.not_ge hw
    exact .inr ⟨hx, hy, (hbig hy).symm.trans hr⟩

private def size (v : Valuation K ℤᵐ⁰) {E : Affine K} : E.Point → ℤᵐ⁰
  | .zero => 0
  | .some x _ _ => v x

private lemma small (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (hl : ∀ t ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v t ≤ 1)
    {a : K} (ha : v a < 1) :
    ∀ t ∈ ({(model E a).a₁, (model E a).a₂, (model E a).a₃,
             (model E a).a₄, (model E a).a₆} : Set K), v t < 1 := by
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · simp only [model, v.map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le ha (hl _ (by simp))
  all_goals
    simp only [model, v.map_mul, v.map_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (pow_lt_one₀ zero_le ha (by decide))
      (hl _ (by simp))
end

theorem scale (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K)
    (hl : ∀ x ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v x ≤ 1)
    (hd : E.Δ ≠ 0) (l : ℕ) [Fact l.Prime]
    (T : (ZMod l) →+ E.toAffine.Point)
    (hb : ¬ ∀ (i : ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) :

    ∃ (a : K) (ha : a ≠ 0), v a < 1 ∧
      (∀ (i : ZMod l) (x y : K) (h : (model E a).toAffine.Nonsingular x y),
        ((liftHom hd ha).comp T) i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) ∧
      ∃ (i : ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
        T i = .some x y h ∧ a = x / y ∧ v (a ^ 2 * x) = 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => size v (T j)) Finset.univ_nonempty
  have hmax : 1 < size v (T i) := by
    by_contra! hle
    apply hb
    intro j x y h he
    have hx := (hi j (Finset.mem_univ j)).trans hle
    rw [he] at hx
    exact (bounds v E hl h).resolve_right fun hh => hh.1.not_ge hx
  cases he : T i with
  | zero =>
    rw [he] at hmax
    exact False.elim (hmax.not_ge zero_le_one)
  | some x y h =>
    rw [he] at hmax
    change 1 < v x at hmax
    obtain ⟨_, hxy, hy⟩ := (bounds v E hl h).resolve_left fun hh => hmax.not_ge hh.1
    have hx0 := zero_lt_one.trans hmax
    have hy0 := hx0.trans hxy
    let a := x / y
    have ha : a ≠ 0 := div_ne_zero (v.ne_zero_iff.mp hx0.ne') (v.ne_zero_iff.mp hy0.ne')
    have hva : v a < 1 := by
      rw [show a = x / y from rfl, v.map_div]
      exact (div_lt_one₀ hy0).mpr hxy
    have hu : v a ^ 2 * v x = 1 := by
      rw [show a = x / y from rfl, v.map_div, div_pow, hy, div_mul_eq_mul_div₀, ← pow_succ]
      exact div_self_eq_one₀.mpr (pow_ne_zero 3 hx0.ne')
    have hs := small v E hl hva
    refine ⟨a,ha,hva,?_,?_⟩
    · intro j z w g hj
      apply (bounds v (model E a) (fun t ht' => (hs t ht').le) g).resolve_right
      intro hz
      apply hz.1.not_ge
      change liftPoint hd ha (T j) = .some z w g at hj
      have hj' := hi j (Finset.mem_univ j)
      rw [he] at hj'
      cases hp : T j with
      | zero =>
        rw [hp] at hj
        cases hj
      | some r s f =>
        rw [hp] at hj hj'
        simp only [liftPoint, Affine.Point.some.injEq] at hj
        rw [← hj.1, v.map_mul, v.map_pow]
        exact (mul_le_mul_of_nonneg_left hj' zero_le).trans hu.le
    · exact ⟨i,x,y,h,he,rfl,by rw [v.map_mul, v.map_pow, hu]⟩

end NodeScale

namespace NodeCusp

open WeierstrassCurve

private def cusp (k : Type) [Field k] : Affine k := ⟨0, 0, 0, 0, 0⟩

section
variable {k : Type} [Field k]

private lemma parametrise {x y : k} (h : (cusp k).Nonsingular x y) :
    ∃ r : k, r ≠ 0 ∧ x = r ^ 2 ∧ y = r ^ 3 := by
  have he : y ^ 2 = x ^ 3 := by
    simpa [cusp] using (Affine.equation_iff x y).mp h.1
  have hx : x ≠ 0 := by
    rintro rfl
    have hy : y = 0 := by simpa using he
    subst y
    simp [cusp] at h
  have hr : (y / x) ^ 2 = x := by
    rw [div_pow, he, show x ^ 3 = x * x ^ 2 by ring,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)]
  refine ⟨y / x, ?_, hr.symm, ?_⟩
  · intro e
    apply hx
    rw [← hr, e, zero_pow (by decide)]
  · rw [pow_succ, hr, mul_div_cancel₀ y hx]

private lemma power_ratio {r : k} (hr : r ≠ 0) : r ^ 2 / r ^ 3 = 1 / r := by
  rw [div_eq_div_iff (pow_ne_zero 3 hr) hr, one_mul, ← pow_succ]

-- If the line has slope m, its third intersection has parameter m - r - s.
private lemma sum_parameter {r s m : k} (hr : r ≠ 0) (hs : s ≠ 0)
    (hm : m * (r + s) = r ^ 2 + r * s + s ^ 2) :
    (cusp k).addX (r ^ 2) (s ^ 2) m / (cusp k).addY (r ^ 2) (s ^ 2) (r ^ 3) m =
      r ^ 2 / r ^ 3 + s ^ 2 / s ^ 3 := by
  let p := r + s - m
  have hps : p * (r + s) = r * s := by
    unfold p
    linear_combination -hm
  have hp : p ≠ 0 := by
    intro e
    rw [e, zero_mul] at hps
    exact mul_ne_zero hr hs hps.symm
  have hx : (cusp k).addX (r ^ 2) (s ^ 2) m = p ^ 2 := by
    simp only [p, cusp, Affine.addX]
    linear_combination 2 * hm
  have hy : (cusp k).addY (r ^ 2) (s ^ 2) (r ^ 3) m = p ^ 3 := by
    simp only [p, cusp, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX]
    linear_combination (2 * r + s - 3 * m) * hm
  rw [hx, hy, power_ratio hp, power_ratio hr, power_ratio hs, one_div_add_one_div hr hs,
    div_eq_div_iff hp (mul_ne_zero hr hs), one_mul, mul_comm (r + s), hps]

variable [DecidableEq k]

private lemma slope_relation {r s : k} (hr : r ≠ 0)
    (h : ¬ (r ^ 2 = s ^ 2 ∧ r ^ 3 = (cusp k).negY (s ^ 2) (s ^ 3))) :
    (cusp k).slope (r ^ 2) (s ^ 2) (r ^ 3) (s ^ 3) * (r + s) =
      r ^ 2 + r * s + s ^ 2 := by
  by_cases hx : r ^ 2 = s ^ 2
  · have hy : r ^ 3 ≠ (cusp k).negY (s ^ 2) (s ^ 3) := fun e => h ⟨hx, e⟩
    have hrs : r = s := by
      apply (sq_eq_sq_iff_eq_or_eq_neg.mp hx).resolve_right
      intro e
      apply hy
      rw [e]
      simp only [Affine.negY, cusp]
      ring
    subst s
    have ht : (cusp k).slope (r ^ 2) (r ^ 2) (r ^ 3) (r ^ 3) *
        (r ^ 3 - (cusp k).negY (r ^ 2) (r ^ 3)) = 3 * (r ^ 2) ^ 2 := by
      rw [Affine.slope_of_Y_ne rfl hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
      simp [cusp]
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    simp only [Affine.negY, cusp] at ht ⊢
    linear_combination ht
  · have hc : (cusp k).slope (r ^ 2) (s ^ 2) (r ^ 3) (s ^ 3) *
        (r ^ 2 - s ^ 2) = r ^ 3 - s ^ 3 := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    have hne : r ≠ s := fun e => hx (congrArg (· ^ 2) e)
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hc

private def coordinate : (cusp k).Point → k
  | .zero => 0
  | .some x y _ => x / y

end

private noncomputable def chart (k : Type) [Field k] [DecidableEq k] : (cusp k).Point →+ k where
  toFun := coordinate
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x, y, a⟩) (_ | ⟨z, w, b⟩)
    · exact (zero_add (0 : k)).symm
    · exact (zero_add (z / w)).symm
    · exact (add_zero (x / y)).symm
    · by_cases h : x = z ∧ y = (cusp k).negY z w
      · rw [Affine.Point.add_of_Y_eq h.1 h.2]
        change 0 = x / y + z / w
        rw [h.1, h.2]
        simp [cusp, div_neg]
      · obtain ⟨r, hr, rfl, rfl⟩ := parametrise a
        obtain ⟨s, hs, rfl, rfl⟩ := parametrise b
        rw [Affine.Point.add_some h]
        exact sum_parameter hr hs (slope_relation hr h)

theorem trivial_torsion (k : Type) [Field k] [DecidableEq k] (l : ℕ) (hl : (l : k) ≠ 0) :
    let E : WeierstrassCurve k := ⟨0, 0, 0, 0, 0⟩
    ∀ P : E.toAffine.Point, l • P = 0 → P = 0 := by
  change ∀ P : (cusp k).Point, l • P = 0 → P = 0
  intro P h
  have hm := congrArg (chart k) h
  rw [map_nsmul, map_zero, nsmul_eq_mul] at hm
  have hz := (mul_eq_zero.mp hm).resolve_left hl
  cases P with
  | zero => rfl
  | some x y a =>
    change x / y = 0 at hz
    obtain ⟨r, hr, rfl, rfl⟩ := parametrise a
    exact (div_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 3 hr) hz).elim

end NodeCusp

namespace IntegralSubgroup

open Polynomial WeierstrassCurve

private def Chord {F : Type} [CommRing F] (E : Affine F) (x z y w m : F) : Prop :=
  m * (x - z) = y - w ∧
  m * (y + w + E.a₁ * z + E.a₃) =
    x ^ 2 + x * z + z ^ 2 + E.a₂ * (x + z) + E.a₄ - E.a₁ * y

section Field
variable {F : Type} [Field F] [DecidableEq F] {E : Affine F} {x z y w : F}

private lemma chord_of_slope (a : E.Nonsingular x y) (b : E.Nonsingular z w)
    (h : ¬ (x = z ∧ y = E.negY z w)) : Chord E x z y w (E.slope x z y w) := by
  by_cases hx : x = z
  · have hy : y ≠ E.negY z w := fun e => h ⟨hx,e⟩
    have he := Affine.Y_eq_of_Y_ne a.1 b.1 hx hy
    subst z w
    rw [Affine.slope_of_Y_ne rfl hy]
    refine ⟨by ring, ?_⟩
    rw [show y + y + E.a₁ * x + E.a₃ = y - E.negY x y by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    ring
  · have hm : E.slope x z y w * (x - z) = y - w := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    refine ⟨hm, mul_left_cancel₀ (sub_ne_zero.mpr hx) ?_⟩
    have ha := (Affine.equation_iff ..).mp a.1
    have hb := (Affine.equation_iff ..).mp b.1
    linear_combination (y + w + E.a₁ * z + E.a₃) * hm + ha - hb

private lemma slope_of_chord (a : E.Nonsingular x y) {m : F} (h : Chord E x z y w m) :
    ¬ (x = z ∧ y = E.negY z w) ∧ E.slope x z y w = m := by
  obtain ⟨h₁,h₂⟩ := h
  by_cases hx : x = z
  · subst z
    rw [sub_self, mul_zero, eq_comm, sub_eq_zero] at h₁
    subst w
    have hy : y ≠ E.negY x y := by
      intro e
      have hx' := ((Affine.nonsingular_iff ..).mp a).2.resolve_right (not_not.mpr e)
      apply hx'
      rw [Affine.negY] at e
      linear_combination h₂ - m * e
    refine ⟨fun k => hy k.2, ?_⟩
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy), Affine.negY]
    linear_combination -h₂
  · exact ⟨fun k => hx k.1, by
      rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
      exact h₁.symm⟩

end Field

variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable {R : Subring K} {φ : R →+* L} {W : Affine R}

private lemma chord_specialises {x z y w m : R}
    (h : Chord (W.map R.subtype) x z y w m) :
    Chord (W.map φ) (φ x) (φ z) (φ y) (φ w) (φ m) := by
  have hr : Chord W x z y w m := by
    constructor
    · apply R.subtype_injective
      simp only [map_mul, map_sub]
      exact h.1
    · apply R.subtype_injective
      simp only [map_mul, map_add, map_sub, map_pow]
      exact h.2
  constructor
  · simpa only [map_mul, map_sub] using congrArg φ hr.1
  · have hφ := congrArg φ hr.2
    simp only [map_mul, map_sub, map_add, map_pow] at hφ
    exact hφ

private lemma slope_mem (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (x z : R) (m : K) (hs : (W.map R.subtype).addX x z m ∈ R) : m ∈ R := by
  let b : R := W.a₂ + x + z + ⟨_, hs⟩
  apply hi
  refine ⟨X ^ 2 + C W.a₁ * X - C b, by monicity!, ?_⟩
  change aeval m (X ^ 2 + C W.a₁ * X - C b) = 0
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  change m ^ 2 + (W.a₁ : K) * m - ((W.a₂ : K) + x + z +
    (m ^ 2 + (W.a₁ : K) * m - (W.a₂ : K) - x - z)) = 0
  ring

private def Red (W : Affine R) (φ : R →+* L)
    (P : (W.map R.subtype).Point) (Q : (W.map φ).Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨
    ∃ (x y : R) (a : (W.map R.subtype).Nonsingular x y) (b : (W.map φ).Nonsingular (φ x) (φ y)),
      P = Affine.Point.some _ _ a ∧ Q = Affine.Point.some _ _ b

private lemma red_unique {P : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P Q') : Q = Q' := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩ <;>
    rcases h' with ⟨e,rfl⟩ | ⟨x',y',a',b',e,rfl⟩
  · rfl
  · cases e
  · cases e
  · rw [Affine.Point.some.injEq] at e
    have hx : x = x' := Subtype.ext e.1
    have hy : y = y' := Subtype.ext e.2
    subst x' y'
    rfl

private lemma red_of_values {x y : K} {z w : L}
    {a : (W.map R.subtype).Nonsingular x y} {b : (W.map φ).Nonsingular z w}
    (r s : R) (hx : x = r) (hy : y = s) (hz : z = φ r) (hw : w = φ s) :
    Red W φ (Affine.Point.some _ _ a) (Affine.Point.some _ _ b) := by
  subst x y z w
  exact Or.inr ⟨r,s,a,b,rfl,rfl⟩

set_option maxHeartbeats 380000 in
private lemma red_add (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    {P P' : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P' Q')
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      P + P' = Affine.Point.some _ _ a → x ∈ R) :
    Red W φ (P + P') (Q + Q') := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩
  · simpa only [zero_add] using h'
  rcases h' with ⟨rfl,rfl⟩ | ⟨z,w,c,d,rfl,rfl⟩
  · rw [add_zero, add_zero]
    exact Or.inr ⟨x,y,a,b,rfl,rfl⟩
  by_cases hv : (x : K) = z ∧ (y : K) = (W.map R.subtype).negY z w
  · have hx : x = z := Subtype.ext hv.1
    have hy : y = W.negY z w := by
      apply R.subtype_injective
      rw [← Affine.map_negY]
      exact hv.2
    exact Or.inl ⟨Affine.Point.add_of_Y_eq hv.1 hv.2,
      Affine.Point.add_of_Y_eq (congrArg φ hx) (by rw [hy, Affine.map_negY])⟩
  let m : K := (W.map R.subtype).slope x z y w
  have hm : m ∈ R := slope_mem hi x z m (W := W) (hc _ _ _ (Affine.Point.add_some hv))
  let r : R := ⟨m,hm⟩
  have ht : Chord (W.map R.subtype) x z y w r := chord_of_slope a c hv
  obtain ⟨hv',he⟩ := slope_of_chord b (chord_specialises (φ := φ) (m := r) ht)
  rw [Affine.Point.add_some hv, Affine.Point.add_some hv']
  apply red_of_values (W.addX x z r) (W.addY x z y r)
  · exact Affine.map_addX (W' := W) R.subtype x z r
  · exact Affine.map_addY (W' := W) R.subtype x y z r
  · rw [he, Affine.map_addX]
  · rw [he, Affine.map_addY]

private lemma red_neg {P : (W.map R.subtype).Point} {Q : (W.map φ).Point}
    (h : Red W φ P Q) : Red W φ (-P) (-Q) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, y, a, b, rfl, rfl⟩
  · exact Or.inl ⟨neg_zero, neg_zero⟩
  rw [Affine.Point.neg_some, Affine.Point.neg_some]
  exact red_of_values x (W.negY x y) rfl (Affine.map_negY (W' := W) R.subtype x y)
    rfl (Affine.map_negY (W' := W) φ x y)

private theorem smooth_group {V : Type} [AddCommGroup V]
    (W : Affine R) (φ : R →+* L)
    (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (T : V →+ (W.map R.subtype).Point) (ht : Function.Injective T)
    (hc : ∀ i : V, ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      T i = Affine.Point.some _ _ a → x ∈ R ∧ y ∈ R) :
    ∃ (U : AddSubgroup V) (r : U →+ (W.map φ).Point), Function.Injective r ∧
      (∀ i : U, Red W φ (T i.val) (r i)) ∧
      ∀ i ∉ U, ∀ (x y : R) (a : (W.map R.subtype).Nonsingular x y),
        T i = Affine.Point.some _ _ a → ¬ (W.map φ).Nonsingular (φ x) (φ y) := by
  have hsum {i j : V} {P Q : (W.map φ).Point}
      (hp : Red W φ (T i) P) (hq : Red W φ (T j) Q) :
      Red W φ (T (i + j)) (P + Q) := by
    rw [map_add]
    refine red_add hi hp hq ?_
    intro x y a he
    exact (hc (i+j) x y a (by rw [map_add, he])).1
  let U : AddSubgroup V :=
    { carrier := {i | ∃ Q, Red W φ (T i) Q}
      zero_mem' := ⟨0,Or.inl ⟨map_zero T,rfl⟩⟩
      add_mem' := by
        rintro i j ⟨P,hp⟩ ⟨Q,hq⟩
        exact ⟨P+Q, hsum hp hq⟩
      neg_mem' := by
        rintro i ⟨P,hp⟩
        exact ⟨-P, by rw [map_neg]; exact red_neg hp⟩ }
  have hred (i : U) : ∃ Q, Red W φ (T i.val) Q := i.property
  choose f hf using hred
  let r : U →+ (W.map φ).Point :=
    { toFun := f
      map_zero' := red_unique (hf 0) (Or.inl ⟨map_zero T,rfl⟩)
      map_add' := fun i j => red_unique (hf (i+j)) (hsum (hf i) (hf j)) }
  refine ⟨U, r, ?_, hf, ?_⟩
  · apply (injective_iff_map_eq_zero r).mpr
    intro i e
    rcases hf i with ⟨h,_⟩ | ⟨_,_,_,_,_,h⟩
    · exact Subtype.ext (ht (h.trans (map_zero T).symm))
    · change f i = 0 at e
      rw [h] at e
      cases e
  · intro i hi x y a he b
    exact hi ⟨Affine.Point.some _ _ b, Or.inr ⟨x,y,a,b,he,rfl⟩⟩

end IntegralSubgroup

namespace TorsionReduction

open WeierstrassCurve
open scoped WithZero

private lemma killed {k : Type} [Field k] [DecidableEq k] {l : ℕ}
    {U : AddSubgroup (ZMod l)} {D : WeierstrassCurve k}
    (r : U →+ D.toAffine.Point) (i : U) : l • r i = 0 := by
  have hi : l • i = 0 := Subtype.ext (ZModModule.char_nsmul_eq_zero l i.val)
  rw [← map_nsmul, hi, map_zero]

/-- On the cuspidal equation a singular affine point has zero abscissa. -/
private lemma cusp_zero {k : Type} [Field k] (x y : k)
    (he : (⟨0,0,0,0,0⟩ : WeierstrassCurve k).toAffine.Equation x y)
    (hs : ¬ (⟨0,0,0,0,0⟩ : WeierstrassCurve k).toAffine.Nonsingular x y) :
    x = 0 := by
  have hy : 2*y = 0 := by
    by_contra h
    apply hs
    apply (Affine.nonsingular_iff' ..).mpr
    exact ⟨he, Or.inr (by simpa using h)⟩
  have hx : 3*x^2 = 0 := by
    by_contra h
    apply hs
    apply (Affine.nonsingular_iff' ..).mpr
    exact ⟨he, Or.inl (by simpa using h)⟩
  have h := (Affine.equation_iff ..).mp he
  simp at h
  apply (pow_eq_zero_iff three_ne_zero).mp
  linear_combination x * hx - y * hy + 2 * h

end TorsionReduction

open WeierstrassCurve IntegralSubgroup TorsionReduction
open scoped WithZero

set_option maxHeartbeats 1200000 in
private theorem cusp_vanish :
  ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K),
    (∀ x ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set K), v x ≤ 1) →
    ∀ (l : ℕ) [Fact l.Prime], v (l : K) = 1 →
    ∀ T : (ZMod l) →+ E.toAffine.Point, Function.Injective T →
    (∀ (i : ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) →
    (∀ x ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set K), v x < 1) →
      ∀ (i : ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
        T i = .some x y h → v x ≠ 1 := by
  intro K _ _ _ v E hE
  let O := v.valuationSubring
  let R := O.toSubring
  let k := IsLocalRing.ResidueField O
  let φ : R →+* k := IsLocalRing.residue O
  letI : DecidableEq k := Classical.decEq k
  have hz (x : R) : φ x = 0 ↔ v x < 1 :=
    (IsLocalRing.residue_eq_zero_iff (R := O) x).trans (Valuation.mem_maximalIdeal_iff (v := v))
  have hi (t : K) (ht : _root_.IsIntegral R t) : t ∈ R := by
    have h : _root_.IsIntegral O t := ht
    obtain ⟨x, he⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    rw [← he]
    exact x.property
  let W : WeierstrassCurve R :=
    ⟨⟨E.a₁, hE _ (by simp)⟩, ⟨E.a₂, hE _ (by simp)⟩, ⟨E.a₃, hE _ (by simp)⟩,
      ⟨E.a₄, hE _ (by simp)⟩, ⟨E.a₆, hE _ (by simp)⟩⟩
  have e : E = W.map R.subtype := rfl
  rw [e]
  intro l _ hl T ht hc
  have hl' : (l : k) ≠ 0 := by
    rw [← map_natCast φ, ne_eq, hz, Subring.coe_natCast]
    exact hl.not_lt
  let D := W.map φ
  obtain ⟨U,r,hr,_,ho⟩ := smooth_group W.toAffine φ hi T ht hc
  have eqn (x y : R) (h : (W.map R.subtype).toAffine.Nonsingular x y) :
      D.toAffine.Equation (φ x) (φ y) := by
    have hg : W.toAffine.Equation x y :=
      (W.toAffine.map_equation R.subtype_injective x y).mp h.1
    exact hg.map φ
  intro hsmall i x y h he hx
  have heD : D = (⟨0,0,0,0,0⟩ : WeierstrassCurve k) := by
    ext <;> apply (hz _).mpr <;> apply hsmall <;> simp
  have hnot : i ∉ U := by
    intro hmem
    let j : U := ⟨i,hmem⟩
    have htriv : ∀ P : D.toAffine.Point, l • P = 0 → P = 0 := by
      rw [heD]
      exact NodeCusp.trivial_torsion k l hl'
    have hj : j = 0 := hr ((htriv _ (killed r j)).trans (map_zero r).symm)
    have h0 : i = 0 := congrArg Subtype.val hj
    rw [h0, map_zero] at he
    cases he
  obtain ⟨a,b⟩ := hc i x y h he
  let X : R := ⟨x,a⟩
  let Y : R := ⟨y,b⟩
  have hn : ¬ D.toAffine.Nonsingular (φ X) (φ Y) := ho i hnot X Y h he
  have hEq := eqn X Y h
  rw [heD] at hn hEq
  exact hx.not_lt ((hz X).mp (cusp_zero _ _ hEq hn))

private theorem line_integral {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (hb : ∀ x ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set K), v x ≤ 1) (hd : E.Δ ≠ 0)
    (l : ℕ) [Fact l.Prime] (hl : v (l : K) = 1)
    (T : ZMod l →+ E.toAffine.Point) (ht : Function.Injective T) :
    ∀ (i : ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1 := by
  by_contra hx
  obtain ⟨t,ht',hs,hb',i,x,y,h,he,_,hz⟩ := NodeScale.scale K v E hb hd l T hx
  let U := (NodeScale.liftHom hd ht').comp T
  have small := NodeScale.small v E hb hs
  refine cusp_vanish K v (NodeScale.model E t) (fun z hz' => (small z hz').le) l hl U
    ((NodeScale.injective hd ht').comp ht) hb' small i _ _ (NodeScale.on_model hd ht' h) ?_ hz
  change NodeScale.liftPoint hd ht' (T i) = _
  simp only [he,NodeScale.liftPoint]

namespace InertiaUnit

open NumberField IsDedekindDomain

private lemma preserve_le_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L)
    (hσ : σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L)) (z : L)
    (hz : w.valuation L z ≤ 1) : w.valuation L (σ z) ≤ 1 := by
  let v := w.valuation L
  let ι := algebraMap (𝓞 L) L
  obtain ⟨a, ⟨d, hd⟩, ha⟩ := w.exists_primeCompl_mul_eq_of_integer z hz
  change z * ι d = ι a at ha
  have hd' : σ • d ∉ w.asIdeal := by
    intro h
    apply hd
    change d ∈ w.asIdeal
    simpa only [sub_sub_cancel] using w.asIdeal.sub_mem h (hσ d)
  have hunit : v (σ (ι d)) = 1 :=
    (w.valuation_eq_one_iff_notMem (K := L) (r := σ • d)).mpr hd'
  have h : v (σ (ι a)) ≤ 1 := w.valuation_le_one (K := L) (σ • a)
  rw [← ha, map_mul, v.map_mul, hunit, mul_one] at h
  exact h

/-- Inertia preserves the valuation ring and hence the order of values.
A maximal value in the finite inertia orbit forces every value to agree. -/
theorem preserve {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L)
    (hσ : σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L)) (z : L) :
    w.valuation L (σ z) = w.valuation L z := by
  classical
  let I := w.asIdeal.inertia (L ≃ₐ[ℚ] L)
  let v := w.valuation L
  have equiv (g : I) : v.IsEquiv (v.comap g.val.toAlgHom.toRingHom) := by
    apply Valuation.isEquiv_of_val_le_one
    intro x
    change v x ≤ 1 ↔ v (g.val x) ≤ 1
    refine ⟨preserve_le_one w g.val g.property x, ?_⟩
    intro hx
    have h := preserve_le_one w g.val⁻¹ (I.inv_mem g.property) (g.val x) hx
    rwa [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply] at h
  letI : Fintype I := Fintype.ofFinite I
  obtain ⟨τ, _, hτ⟩ := Finset.exists_max_image Finset.univ
    (fun g : I => v (g.val z)) Finset.univ_nonempty
  have upper (g : I) : v (g.val z) ≤ v z :=
    (equiv τ (g.val z) z).mpr (hτ (τ * g) (Finset.mem_univ _))
  refine le_antisymm (upper ⟨σ, hσ⟩) ?_
  have hi : v (σ.symm z) ≤ v z := upper ⟨σ⁻¹, I.inv_mem hσ⟩
  have he : v (σ (σ.symm z)) ≤ v (σ z) := (equiv ⟨σ, hσ⟩ (σ.symm z) z).mp hi
  rwa [AlgEquiv.apply_symm_apply] at he

/-- Extend the inertia congruence from global integers to fractions with unit denominator. -/
lemma inertia_lt_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L)
    (hσ : σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L)) (z : L)
    (hz : w.valuation L z ≤ 1) (hy : w.valuation L (σ z) ≤ 1) :
    w.valuation L (σ z - z) < 1 := by
  let v := w.valuation L
  let ι := algebraMap (𝓞 L) L
  obtain ⟨a, ⟨d, hd⟩, ha⟩ := w.exists_primeCompl_mul_eq_of_integer z hz
  change z * ι d = ι a at ha
  have hunit : v (ι d) = 1 := (w.valuation_eq_one_iff_notMem (K := L)).mpr hd
  have hc (u : 𝓞 L) : v (σ (ι u) - ι u) < 1 := by
    change v (ι (σ • u) - ι u) < 1
    rw [← map_sub]
    exact (w.valuation_lt_one_iff_mem (K := L) _).mpr (hσ u)
  have hsmall : v (σ z * (σ (ι d) - ι d)) < 1 := by
    rw [v.map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hy zero_le (hc d)
  have h := v.map_sub_lt (hc a) hsmall
  rw [← ha, map_mul, mul_sub, sub_sub_sub_cancel_left, ← sub_mul, v.map_mul,
    hunit, mul_one] at h
  exact h

end InertiaUnit

open NumberField IsDedekindDomain WeierstrassCurve
open scoped WithZero

namespace InertiaAction

set_option maxHeartbeats 950000 in
private lemma smooth_line {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L)
    (hs : σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L)) (E : WeierstrassCurve L)
    (hE : ∀ u ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set L), w.valuation L u ≤ 1)
    (l : ℕ) [Fact l.Prime] (c : ZMod l) (hc : c ≠ 1)
    (T : ZMod l →+ E.toAffine.Point) (ht : Function.Injective T)
    (hb : ∀ i x y (h : E.toAffine.Nonsingular x y), T i = .some x y h →
      w.valuation L x ≤ 1 ∧ w.valuation L y ≤ 1)
    (ha : ∀ i x y (h : E.toAffine.Nonsingular x y), T i = .some x y h →
      ∃ h' : E.toAffine.Nonsingular (σ x) (σ y), T (c * i) = .some _ _ h') :
    w.valuation L E.Δ < 1 ∧
      ∀ i : ZMod l, i ≠ 0 → ∀ (x y : L) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h →
        w.valuation L x ≤ 1 ∧ w.valuation L y ≤ 1 ∧
        w.valuation L (2*y + E.a₁*x + E.a₃) < 1 ∧
        w.valuation L (3*x^2 + 2*E.a₂*x + E.a₄ - E.a₁*y) < 1 := by
  let v := w.valuation L
  let O := v.valuationSubring
  let R := O.toSubring
  let k := IsLocalRing.ResidueField O
  let φ : R →+* k := IsLocalRing.residue O
  letI : DecidableEq k := Classical.decEq k
  have hz (x : R) : φ x = 0 ↔ v x < 1 :=
    (IsLocalRing.residue_eq_zero_iff (R := O) x).trans (Valuation.mem_maximalIdeal_iff (v := v))
  have hi (t : L) (ht : _root_.IsIntegral R t) : t ∈ R := by
    have h : _root_.IsIntegral O t := ht
    obtain ⟨x, he⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    rw [← he]
    exact x.property
  let W : WeierstrassCurve R :=
    ⟨⟨E.a₁, hE _ (by simp)⟩, ⟨E.a₂, hE _ (by simp)⟩, ⟨E.a₃, hE _ (by simp)⟩,
      ⟨E.a₄, hE _ (by simp)⟩, ⟨E.a₆, hE _ (by simp)⟩⟩

  let D := W.map φ
  obtain ⟨U,r,hr,hred,ho⟩ := smooth_group W.toAffine φ hi T ht hb
  have equal (x y : R) (he : σ (x : L) = y) : φ x = φ y := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub, hz]
    change v ((y : L) - (x : L)) < 1
    rw [← he]
    exact InertiaUnit.inertia_lt_one w σ hs x x.property (by rw [he]; exact y.property)
  have out (i : ZMod l) (hn : i ≠ 0) : i ∉ U := by
    intro hu
    let j : U := ⟨i,hu⟩
    let k' : U := ⟨c * i,ZMod.smul_mem (K := U) hu c⟩
    rcases hred j with ⟨hz',_⟩ | ⟨x,y,h,g,hp,hq⟩
    · exact hn (ht (hz'.trans (map_zero _).symm))
    obtain ⟨h',hp'⟩ := ha _ _ _ h hp
    obtain ⟨bx,by'⟩ := hb (c*i) _ _ h' hp'
    let x' : R := ⟨σ x,bx⟩
    let y' : R := ⟨σ y,by'⟩
    have hx : φ x = φ x' := equal _ _ rfl
    have hy : φ y = φ y' := equal _ _ rfl
    have g' : D.toAffine.Nonsingular (φ x') (φ y') := by rw [← hx, ← hy]; exact g
    have ht' : Red W.toAffine φ (T k'.val) (r j) := by
      exact Or.inr ⟨x',y',h',g',hp',by rw [hq, Affine.Point.some.injEq]; exact ⟨hx,hy⟩⟩
    have hmul : c * i = i := congrArg Subtype.val (hr (red_unique (hred k') ht'))
    exact hc (mul_right_cancel₀ hn (hmul.trans (one_mul i).symm))
  have eqn (x y : R) (h : (W.map R.subtype).toAffine.Nonsingular x y) :
      D.toAffine.Equation (φ x) (φ y) := by
    have hg : W.toAffine.Equation x y :=
      (W.toAffine.map_equation R.subtype_injective x y).mp h.1
    exact hg.map φ
  constructor
  · cases he : T 1 with
    | zero => exact (one_ne_zero (ht (he.trans (map_zero _).symm))).elim
    | some x y h =>
      obtain ⟨a,b⟩ := hb 1 _ _ h he
      let X : R := ⟨x,a⟩
      let Y : R := ⟨y,b⟩
      have hsing : ¬ D.toAffine.Nonsingular (φ X) (φ Y) := ho 1 (out 1 one_ne_zero) X Y h he
      have hz' : D.Δ = 0 := by
        by_contra hd
        exact hsing ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp (eqn X Y h))
      rw [show D = W.map φ from rfl, map_Δ, hz] at hz'
      change v (W.map R.subtype).Δ < 1
      rw [map_Δ]
      exact hz'
  · intro i hnz x y h he
    obtain ⟨a,b⟩ := hb i x y h he
    refine ⟨a,b,?_⟩
    let X : R := ⟨x,a⟩
    let Y : R := ⟨y,b⟩
    have hi := out i hnz
    have hn : ¬ D.toAffine.Nonsingular (φ X) (φ Y) := ho i hi X Y h he
    have hs := eqn X Y h
    constructor
    · apply (hz (2*Y + W.a₁*X + W.a₃)).mp
      by_contra h'
      simp only [map_add, map_mul, map_ofNat] at h'
      exact hn ((Affine.nonsingular_iff' ..).mpr ⟨hs, Or.inr h'⟩)
    · have eq : φ (3*X^2 + 2*W.a₂*X + W.a₄ - W.a₁*Y) = 0 := by
        by_contra h'
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h'
        exact hn ((Affine.nonsingular_iff' ..).mpr ⟨hs, Or.inl (sub_ne_zero.mpr
          (sub_ne_zero.mp h').symm)⟩)
      have small (z : R) (h : φ z = 0) : v (R.subtype z) < 1 := (hz z).mp h
      have hh := small _ eq
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hh
      exact hh

end InertiaAction

namespace SignPair

open WeierstrassCurve
open scoped WithZero

section

variable {K : Type} [Field K]

private def vert (E : WeierstrassCurve K) (x y : K) : K :=
  2 * y + E.a₁ * x + E.a₃

private def horiz (E : WeierstrassCurve K) (x y : K) : K :=
  3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y

private structure Near (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K) (x y : K) : Prop where
  eqn : E.toAffine.Equation x y
  ix : v x ≤ 1
  iy : v y ≤ 1
  cy : v (vert E x y) < 1
  bx : v (horiz E x y) < 1

variable {v : Valuation K ℤᵐ⁰} {E : WeierstrassCurve K} {x y z w : K}

private lemma small_mul {a b : K} (ha : v a ≤ 1) (hb : v b < 1) : v (a * b) < 1 := by
  rw [v.map_mul]
  exact mul_lt_of_le_one_of_lt ha hb

-- The partial derivatives at two points control the cube of their difference in x.
private lemma close_x (P : Near v E x y) (Q : Near v E z w) : v (x - z) < 1 := by
  have he : (x - z) ^ 3 = (x - z) * (horiz E x y + horiz E z w) -
      (y - w) * (vert E x y + vert E z w) := by
    have hp := (Affine.equation_iff' ..).mp P.eqn
    have hq := (Affine.equation_iff' ..).mp Q.eqn
    unfold horiz vert
    linear_combination 2 * hp - 2 * hq
  have h : v ((x - z) ^ 3) < 1 := by
    rw [he]
    exact v.map_sub_lt (small_mul (v.map_sub_le P.ix Q.ix) (v.map_add_lt P.bx Q.bx))
      (small_mul (v.map_sub_le P.iy Q.iy) (v.map_add_lt P.cy Q.cy))
  rw [v.map_pow] at h
  exact lt_of_not_ge fun hge => h.not_ge (one_le_pow₀ hge)

private lemma node (P : Near v E x y) (ha : v E.a₁ ≤ 1) (hu : v E.c₄ = 1) :
    ¬ v (E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x)) < 1 := by
  intro hb
  have he : E.c₄ = (E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x)) ^ 2 -
      24 * (2 * horiz E x y + E.a₁ * vert E x y) := by
    simp only [c₄, b₂, b₄, horiz, vert]
    ring
  have h : v E.c₄ < 1 := by
    rw [he]
    apply v.map_sub_lt
    · rw [v.map_pow]
      exact pow_lt_one₀ zero_le hb (by decide : (2 : ℕ) ≠ 0)
    · have h24 : v (24 : K) ≤ 1 := ofNat_mem v.integer 24
      have h2 : v (2 : K) ≤ 1 := ofNat_mem v.integer 2
      exact small_mul h24 (v.map_add_lt (small_mul h2 P.bx) (small_mul ha P.cy))
  exact h.ne hu

variable [DecidableEq K]

-- For an ordinary node the two secants through P and ±Q cannot have both
-- the sum of their slopes plus a₁ and the difference of their slopes small.
private lemma separate (P : Near v E x y) (Q : Near v E z w)
    (ha : v E.a₁ ≤ 1) (hu : v E.c₄ = 1) (hx : x ≠ z)
    (hp : v (E.toAffine.addX x z (E.toAffine.slope x z y w) - x) < 1)
    (hq : v (E.toAffine.addX x z (E.toAffine.slope x z y (E.toAffine.negY z w)) - x) < 1) :
    v (vert E x y) ≠ v (vert E z w) := by
  intro heq
  let m := E.toAffine.slope x z y w
  let n := E.toAffine.slope x z y (E.toAffine.negY z w)
  have hm : m * (x - z) = y - w := by
    unfold m
    rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  have hn : n * (x - z) = y - E.toAffine.negY z w := by
    unfold n
    rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  simp only [Affine.negY] at hn
  have hc : (x - z) * (m + n + E.a₁) = vert E x y := by
    unfold vert
    linear_combination hm + hn
  have hd : (x - z) * (n - m) = vert E z w := by
    unfold vert
    linear_combination hn - hm
  have hv : v (m + n + E.a₁) = v (n - m) := by
    apply mul_left_cancel₀ (v.ne_zero_iff.mpr (sub_ne_zero.mpr hx))
    rw [← v.map_mul, ← v.map_mul, hc, hd, heq]
  have hprod : (n - m) * (m + n + E.a₁) =
      (E.toAffine.addX x z n - x) - (E.toAffine.addX x z m - x) := by
    unfold Affine.addX
    ring
  have hlt : v ((n - m) * (m + n + E.a₁)) < 1 := by
    rw [hprod]
    exact v.map_sub_lt hq hp
  rw [v.map_mul, hv] at hlt
  have hdiff : v (n - m) < 1 :=
    lt_of_not_ge fun hge => hlt.not_ge (one_le_mul_of_one_le_of_one_le hge hge)
  have htan : v (2 * m + E.a₁) < 1 := by
    rw [show 2 * m + E.a₁ = (m + n + E.a₁) - (n - m) by ring]
    exact v.map_sub_lt (hv.trans_lt hdiff) hdiff
  apply node P ha hu
  have hb : E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x) =
      (2 * m + E.a₁) ^ 2 - 4 * ((E.toAffine.addX x z m - x) + (z - x)) := by
    unfold Affine.addX
    ring
  rw [hb]
  apply v.map_sub_lt
  · rw [v.map_pow]
    exact pow_lt_one₀ zero_le htan (by decide : (2 : ℕ) ≠ 0)
  · have h4 : v (4 : K) ≤ 1 := ofNat_mem v.integer 4
    exact small_mul h4 (v.map_add_lt hp (close_x Q P))

private lemma near_sum {l : ℕ} (T : ZMod l →+ E.toAffine.Point)
    (hall : ∀ i x y (h : E.toAffine.Nonsingular x y),
      T i = Affine.Point.some x y h → Near v E x y)
    {i j : ZMod l} {p : E.toAffine.Nonsingular x y} {q : E.toAffine.Nonsingular z w}
    (hp : T i = Affine.Point.some x y p) (hq : T j = Affine.Point.some z w q)
    (hne : ¬ (x = z ∧ y = E.toAffine.negY z w)) :
    Near v E (E.toAffine.addX x z (E.toAffine.slope x z y w))
      (E.toAffine.addY x z y (E.toAffine.slope x z y w)) := by
  apply hall (i + j) _ _ (Affine.nonsingular_add p q hne)
  rw [map_add, hp, hq, Affine.Point.add_some hne]

end

/-- Equal valuations of the vertical derivatives determine the point up to sign. -/
theorem pair {K : Type} [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K) (ha : v E.a₁ ≤ 1) (hu : v E.c₄ = 1)
    (l : ℕ) [Fact l.Prime] (T : ZMod l →+ E.toAffine.Point) (hi : Function.Injective T)
    (hs : ∀ i : ZMod l, i ≠ 0 → ∀ (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1 ∧ v (2 * y + E.a₁ * x + E.a₃) < 1 ∧
        v (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) < 1)
    (c : ZMod l) (hc : c ≠ 0)
    (he : ∀ (x y z w : K) (h : E.toAffine.Nonsingular x y) (h' : E.toAffine.Nonsingular z w),
      T 1 = .some x y h → T c = .some z w h' →
        v (2 * y + E.a₁ * x + E.a₃) = v (2 * w + E.a₁ * z + E.a₃)) :
    c = 1 ∨ c = -1 := by
  have hall (i : ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y)
      (e : T i = Affine.Point.some x y h) : Near v E x y := by
    have hn : i ≠ 0 := by
      intro h0
      rw [h0, map_zero] at e
      exact Affine.Point.some_ne_zero h e.symm
    obtain ⟨hx, hy, hv, hb⟩ := hs i hn x y h e
    exact ⟨h.1, hx, hy, hv, hb⟩
  have points (i : ZMod l) (hn : i ≠ 0) : ∃ (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = Affine.Point.some x y h := by
    cases e : T i with
    | zero => exact (hn (hi (e.trans (map_zero T).symm))).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  obtain ⟨x, y, p, ep⟩ := points 1 one_ne_zero
  obtain ⟨z, w, q, eq⟩ := points c hc
  have hsame : x = z := by
    by_contra hx
    have P := hall 1 x y p ep
    have Q := hall c z w q eq
    have hn : E.toAffine.Nonsingular z (E.toAffine.negY z w) :=
      (Affine.nonsingular_neg ..).mpr q
    have en : T (-c) = Affine.Point.some _ _ hn := by
      rw [map_neg, eq, Affine.Point.neg_some]
    have plus := near_sum T hall ep eq (fun H => hx H.1)
    have minus := near_sum T hall ep en (fun H => hx H.1)
    exact separate P Q ha hu hx (close_x plus P) (close_x minus P) (he x y z w p q ep eq)
  rcases (Affine.Point.X_eq_iff (h₁ := p) (h₂ := q)).mp hsame with hp | hn
  · left
    exact hi (eq.trans (hp.symm.trans ep.symm))
  · right
    apply hi
    rw [map_neg, ep, eq, hn, neg_neg]

end SignPair

namespace SmallFixed

-- A permutation action on at most m elements kills every m!-th power.
private lemma powers_ker {G D : Type} [Group G] [Finite D]
    (ρ : G →* Equiv.Perm D) (m : ℕ) (hc : Nat.card D ≤ m) (σ : G) :
    Subgroup.zpowers (σ ^ Nat.factorial m) ≤ ρ.ker := by
  rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow]
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply (orderOf_dvd_natCard (ρ σ)).trans
  rw [Nat.card_perm]
  exact Nat.factorial_dvd_factorial hc

theorem exists_fixed {G V : Type} [Group G] [AddCommGroup V]
    (a : G → V →+ V) (hone : ∀ x, a 1 x = x) (hmul : ∀ g h x, a (g * h) x = a g (a h x))
    (j : ℕ) [Fact j.Prime] (hj : j ≤ 7) (hc : Nat.card (AddSubgroup.torsionBy V j) = j ^ 2)
    (σ : G) :
    ∃ P : V, P ≠ 0 ∧ j • P = 0 ∧
      ∀ τ ∈ Subgroup.zpowers (σ ^ Nat.factorial 49), a τ P = P := by
  have hp : j.Prime := Fact.out
  let D := AddSubgroup.torsionBy V j
  change Nat.card D = j ^ 2 at hc
  letI : Finite D := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero 2 hp.ne_zero)
  letI : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hc]
    exact Nat.one_lt_pow two_ne_zero hp.one_lt)
  have hsize : Nat.card D ≤ 49 := by rw [hc]; exact Nat.pow_le_pow_left hj 2
  let f (g : G) (x : D) : D := ⟨a g x.val, by
    apply (AddSubgroup.torsionBy.nsmul_iff (n := j)).mpr
    have hx : j • x.val = 0 := (AddSubgroup.torsionBy.nsmul_iff (n := j)).mp x.property
    rw [← map_nsmul, hx, map_zero]⟩
  letI : MulAction G D :=
    { smul := f
      one_smul := fun x => Subtype.ext (hone x.val)
      mul_smul := fun g h x => Subtype.ext (hmul g h x.val) }
  let ρ := MulAction.toPermHom G D
  have hk := powers_ker ρ 49 hsize σ
  obtain ⟨P, hP⟩ := exists_ne (0 : D)
  refine ⟨P.val, fun e => hP (Subtype.ext e),
    (AddSubgroup.torsionBy.nsmul_iff (n := j)).mp P.property, ?_⟩
  intro τ hτ
  have he : ρ τ = 1 := MonoidHom.mem_ker.mp (hk hτ)
  exact congrArg (fun π : Equiv.Perm D => (π P).val) he

end SmallFixed

-- The point map is adapted from Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.

namespace TateNormal

open WeierstrassCurve

noncomputable section

section Transport

variable {K : Type} [Field K] (C : VariableChange K) (W : WeierstrassCurve K)

private def ptX (x : K) : K := (↑C.u⁻¹ : K) ^ 2 * (x - C.r)

private def ptY (x y : K) : K := (↑C.u⁻¹ : K) ^ 3 * (y - C.s * x + (C.s * C.r - C.t))

private lemma ptX_injective : Function.Injective (ptX C) := by
  intro x y he
  unfold ptX at he
  have h := mul_left_cancel₀ (pow_ne_zero 2 C.u⁻¹.ne_zero) he
  linear_combination h

private lemma ptY_injective (x : K) : Function.Injective (ptY C x) := by
  intro y z he
  unfold ptY at he
  have h := mul_left_cancel₀ (pow_ne_zero 3 C.u⁻¹.ne_zero) he
  linear_combination h

private lemma negY_pt (x y : K) :
    (C • W).toAffine.negY (ptX C x) (ptY C x y) = ptY C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, ptX, ptY, variableChange_a₁, variableChange_a₃]
  ring

private lemma addX_pt (x₁ x₂ ℓ : K) :
    (C • W).toAffine.addX (ptX C x₁) (ptX C x₂) (↑C.u⁻¹ * (ℓ - C.s)) =
      ptX C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, ptX, variableChange_a₁, variableChange_a₂]
  ring

private lemma addY_pt (x₁ x₂ y₁ ℓ : K) :
    (C • W).toAffine.addY (ptX C x₁) (ptX C x₂) (ptY C x₁ y₁) (↑C.u⁻¹ * (ℓ - C.s)) =
      ptY C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, ptX, ptY, variableChange_a₁,
    variableChange_a₂, variableChange_a₃]
  ring

private lemma evalEval_polynomial_pt (x y : K) :
    (C • W).toAffine.polynomial.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆]
  ring

private lemma evalEval_polynomialX_pt (x y : K) :
    (C • W).toAffine.polynomialX.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 4 * (W.toAffine.polynomialX.evalEval x y
        + C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₂, variableChange_a₄]
  ring

private lemma evalEval_polynomialY_pt (x y : K) :
    (C • W).toAffine.polynomialY.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₃]
  ring

private lemma equation_pt_iff (x y : K) :
    (C • W).toAffine.Equation (ptX C x) (ptY C x y) ↔ W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, evalEval_polynomial_pt,
    (C.u⁻¹.isUnit.pow 6).mul_right_eq_zero]

private lemma nonsingular_pt_iff (x y : K) :
    (C • W).toAffine.Nonsingular (ptX C x) (ptY C x y) ↔ W.toAffine.Nonsingular x y := by
  rw [Affine.Nonsingular, Affine.Nonsingular, equation_pt_iff, evalEval_polynomialX_pt,
    evalEval_polynomialY_pt]
  simp only [ne_eq, (C.u⁻¹.isUnit.pow 4).mul_right_eq_zero, (C.u⁻¹.isUnit.pow 3).mul_right_eq_zero]
  refine and_congr_right fun _ => ?_
  by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
  · simp only [hY, mul_zero, add_zero, not_true_eq_false, or_false]
  · simp only [hY, not_false_eq_true, or_true]

variable [DecidableEq K]

private lemma slope_pt {x₁ x₂ y₁ y₂ : K} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (ptX C x₁) (ptX C x₂) (ptY C x₁ y₁) (ptY C x₂ y₂) =
      ↑C.u⁻¹ * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hu : (↑C.u⁻¹ : K) ≠ 0 := C.u⁻¹.ne_zero
  have hu' : (↑C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    obtain rfl : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : ptY C x₁ y₁ ≠ (C • W).toAffine.negY (ptX C x₁) (ptY C x₁ y₁) := by
      rw [negY_pt]
      exact fun h => hy (ptY_injective C x₁ h)
    have hB : W.toAffine.polynomialY.evalEval x₁ y₁ ≠ 0 := by
      rw [Affine.evalEval_polynomialY]
      intro h
      apply hy
      simp only [Affine.negY]
      linear_combination h
    rw [Affine.slope_of_Y_ne_eq_evalEval rfl hy', Affine.slope_of_Y_ne_eq_evalEval rfl hy,
      evalEval_polynomialX_pt, evalEval_polynomialY_pt]
    field_simp <;> ring
  · have hx' : ptX C x₁ ≠ ptX C x₂ := fun h => hx (ptX_injective C h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hden : ptX C x₁ - ptX C x₂ = ↑C.u⁻¹ ^ 2 * (x₁ - x₂) := by simp only [ptX]; ring
    have hnum : ptY C x₁ y₁ - ptY C x₂ y₂ = ↑C.u⁻¹ ^ 3 * ((y₁ - y₂) - C.s * (x₁ - x₂)) := by
      simp only [ptY]; ring
    rw [hden, hnum]
    field_simp <;> ring

private def pointFun : W.toAffine.Point → (C • W).toAffine.Point
  | 0 => 0
  | .some x y h => .some (ptX C x) (ptY C x y) ((nonsingular_pt_iff C W x y).mpr h)

private def pointMap : W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := pointFun C W
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · rcases hxy with ⟨rfl, rfl⟩
        rw [Affine.Point.add_of_Y_eq rfl rfl]
        simp only [pointFun]
        exact (Affine.Point.add_of_Y_eq rfl (negY_pt C W x₁ y₂).symm).symm
      · have hxy' : ¬(ptX C x₁ = ptX C x₂ ∧ ptY C x₁ y₁ =
            (C • W).toAffine.negY (ptX C x₂) (ptY C x₂ y₂)) := by
          rintro ⟨hx, hy⟩
          obtain rfl := ptX_injective C hx
          rw [negY_pt] at hy
          exact hxy ⟨rfl, ptY_injective C x₁ hy⟩
        rw [Affine.Point.add_some hxy]
        simp only [pointFun]
        rw [Affine.Point.add_some hxy', Affine.Point.some.injEq,
          slope_pt C W h₁.1 h₂.1 hxy, addX_pt, addY_pt]
        exact ⟨rfl, rfl⟩

private lemma transport_origin {x y : K} (h : W.toAffine.Nonsingular x y)
    (hr : C.r = x) (ht : C.t = y) (l : ℕ) (hp : l • Affine.Point.some x y h = 0) :
    ∃ h' : (C • W).toAffine.Nonsingular 0 0, l • Affine.Point.some _ _ h' = 0 := by
  have hx : ptX C x = 0 := by rw [ptX, hr, sub_self, mul_zero]
  have hy : ptY C x y = 0 := by rw [ptY, hr, ht]; ring
  have he : l • pointMap C W (Affine.Point.some _ _ h) = 0 := by
    rw [← map_nsmul, hp, map_zero]
  have him : ∃ h' : (C • W).toAffine.Nonsingular (ptX C x) (ptY C x y),
      l • Affine.Point.some _ _ h' = 0 := ⟨(nonsingular_pt_iff C W x y).mpr h, he⟩
  rwa [hx, hy] at him

private lemma pointMap_injective : Function.Injective (pointMap C W) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro (_ | ⟨x, y, h⟩) he
  · rfl
  · exact (Affine.Point.some_ne_zero ((nonsingular_pt_iff C W x y).mpr h) he).elim

end Transport

-- The tangent at P is not vertical, and it meets the cubic again
-- at a point whose abscissa differs from that of P.
private lemma tangent_data {K : Type} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) {x y : K} (h : W.toAffine.Nonsingular x y)
    (h₂ : (2 : ℕ) • Affine.Point.some _ _ h ≠ 0)
    (h₃ : (3 : ℕ) • Affine.Point.some _ _ h ≠ 0) :
    let m := W.toAffine.slope x x y y
    let B := W.a₂ - m * W.a₁ + 3 * x - m ^ 2
    let D := W.a₃ + x * W.a₁ + 2 * y
    B ≠ 0 ∧ D ≠ 0 ∧ m * D = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
  intro m B D
  have hy : y ≠ W.toAffine.negY x y := by
    intro he
    apply h₂
    rw [two_smul]
    exact Affine.Point.add_self_of_Y_eq he
  have hD : D ≠ 0 := by
    intro he
    apply hy
    unfold D at he
    unfold Affine.negY
    linear_combination he
  have hB : B ≠ 0 := by
    intro he
    have hx : W.toAffine.addX x x m = x := by
      unfold B at he
      unfold Affine.addX
      linear_combination -he
    have hs := Affine.nonsingular_add h h (fun hxy => hy hxy.2)
    have htwo := Affine.Point.add_self_of_Y_ne (h₁ := h) hy
    rcases (Affine.Point.X_eq_iff (h₁ := hs) (h₂ := h)).mp hx with heq | heq
    · have hh := htwo.trans heq
      exact Affine.Point.some_ne_zero h (add_left_cancel (hh.trans (add_zero _).symm))
    · apply h₃
      rw [show (3 : ℕ) = 2 + 1 by decide, add_smul, one_smul, two_smul,
        htwo.trans heq, neg_add_cancel]
  refine ⟨hB, hD, ?_⟩
  have hd : D = y - W.toAffine.negY x y := by unfold D Affine.negY; ring
  unfold m
  rw [Affine.slope_of_Y_ne rfl hy, ← hd, div_mul_cancel₀ _ hD]

theorem normal (K : Type) [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve K) (l : ℕ) (hl : l = 5 ∨ l = 7)
    (P : W.toAffine.Point) (hne : P ≠ 0) (ht : l • P = 0) :
    ∃ (C : VariableChange K) (b c : K), b ≠ 0 ∧
      C • W = ⟨1 - c, -b, -b, 0, 0⟩ ∧
      ∃ h : (C • W).toAffine.Nonsingular 0 0, l • Affine.Point.some _ _ h = 0 := by
  letI : Fact l.Prime := ⟨by rcases hl with rfl | rfl <;> decide⟩
  have ho : addOrderOf P = l := addOrderOf_eq_prime ht hne
  have small (n : ℕ) (hn : 0 < n) (hnl : n < l) : n • P ≠ 0 := by
    intro he
    have hd : addOrderOf P ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
    rw [ho] at hd
    exact hnl.not_ge (Nat.le_of_dvd hn hd)
  have h₂ := small 2 (by decide) (by omega)
  have h₃ := small 3 (by decide) (by omega)
  cases P with
  | zero => exact (hne rfl).elim
  | some x y h =>
    let m := W.toAffine.slope x x y y
    let B := W.a₂ - m * W.a₁ + 3 * x - m ^ 2
    let D := W.a₃ + x * W.a₁ + 2 * y
    obtain ⟨hB, hD, hm⟩ : B ≠ 0 ∧ D ≠ 0 ∧
        m * D = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y :=
      tangent_data W h h₂ h₃
    let u := Units.mk0 (D / B) (div_ne_zero hD hB)
    let C : VariableChange K := ⟨u, x, m, y⟩
    have hu : (u : K) * B = D := div_mul_cancel₀ _ hB
    have ha₂ : (C • W).a₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 u⁻¹.ne_zero) hB
    have ha₃ : (C • W).a₃ = (C • W).a₂ := by
      change (↑u⁻¹ : K) ^ 3 * D = (↑u⁻¹ : K) ^ 2 * B
      rw [← hu]
      linear_combination (↑u⁻¹ : K) ^ 2 * B * u.inv_mul
    have ha₄ : (C • W).a₄ = 0 := by
      rw [variableChange_a₄]
      refine mul_eq_zero.mpr (Or.inr ?_)
      dsimp only [C]
      unfold D at hm
      linear_combination -hm
    have ha₆ : (C • W).a₆ = 0 := by
      rw [variableChange_a₆]
      refine mul_eq_zero.mpr (Or.inr ?_)
      dsimp only [C]
      have he := (Affine.equation_iff ..).mp h.1
      linear_combination -he
    refine ⟨C, -(C • W).a₂, 1 - (C • W).a₁, neg_ne_zero.mpr ha₂, ?_,
      transport_origin C W h rfl rfl l ht⟩
    ext <;> simp only [sub_sub_cancel, neg_neg, ha₃, ha₄, ha₆]

end
end TateNormal

open WeierstrassCurve

namespace TateOrder

private lemma add_coordinates {K : Type} [Field K] [DecidableEq K]
    {E : WeierstrassCurve.Affine K} {x₁ y₁ x₂ y₂ X Y : K}
    (h₁ : E.Nonsingular x₁ y₁) (h₂ : E.Nonsingular x₂ y₂) (m : K)
    (hn : ¬(x₁ = x₂ ∧ y₁ = E.negY x₂ y₂)) (hs : E.slope x₁ x₂ y₁ y₂ = m)
    (hx : E.addX x₁ x₂ m = X) (hy : E.addY x₁ x₂ y₁ m = Y) :
    ∃ h : E.Nonsingular X Y,
      Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂ = Affine.Point.some _ _ h := by
  subst X
  subst Y
  subst m
  exact ⟨Affine.nonsingular_add h₁ h₂ hn, Affine.Point.add_some hn⟩

/-- The order of the marked point determines the parameters in Tate normal form. -/
theorem parameter (K : Type) [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve K) (b c : K) (hb : b ≠ 0) (he : W = ⟨1-c, -b, -b, 0, 0⟩)
    (l : ℕ) (hl : l = 5 ∨ l = 7) (h : W.toAffine.Nonsingular 0 0)
    (ht : l • Affine.Point.some _ _ h = 0) :
    ∃ t : K, W = if l = 5 then (⟨1-t, -t, -t, 0, 0⟩ : WeierstrassCurve K)
      else ⟨1-(t^2-t), -(t^3-t^2), -(t^3-t^2), 0, 0⟩ := by
  let P := Affine.Point.some _ _ h
  change l • P = 0 at ht
  have two : ∃ h₂ : W.toAffine.Nonsingular b (b*c), (2 : ℕ) • P = Affine.Point.some _ _ h₂ := by
    have hy : (0 : K) ≠ W.toAffine.negY 0 0 := by
      simpa [Affine.negY, toAffine, he] using hb.symm
    rw [two_smul]
    refine add_coordinates h h 0 (fun u => hy u.2) ?_ ?_ ?_
    · rw [Affine.slope_of_Y_ne rfl hy]
      simp [toAffine, he]
    · simp [Affine.addX, toAffine, he]
    · simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, toAffine, he]
      ring
  obtain ⟨h₂, e₂⟩ := two
  have three : ∃ h₃ : W.toAffine.Nonsingular c (b-c), (3 : ℕ) • P = Affine.Point.some _ _ h₃ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_smul, one_smul, e₂]
    refine add_coordinates h₂ h c (fun u => hb u.1) ?_ ?_ ?_
    · rw [Affine.slope_of_X_ne hb, sub_zero, sub_zero]
      field_simp [hb] <;> ring
    · simp only [Affine.addX, toAffine, he]
      ring
    · simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, toAffine, he]
      ring
  obtain ⟨h₃, e₃⟩ := three
  rcases hl with rfl | rfl
  · rw [show (5 : ℕ) = 2 + 3 from rfl, add_smul, e₂, e₃] at ht
    have e := eq_neg_of_add_eq_zero_left ht
    rw [Affine.Point.neg_some, Affine.Point.some.injEq] at e
    exact ⟨b, by rw [if_pos rfl, he, e.1]⟩
  · rw [show (7 : ℕ) = 3 + 1 + 3 from rfl, add_smul, add_smul, one_smul, e₃] at ht
    have e := eq_neg_of_add_eq_zero_left ht
    change Affine.Point.some _ _ h₃ + Affine.Point.some _ _ h = -Affine.Point.some _ _ h₃ at e
    have hc : c ≠ 0 := by
      intro hc
      have hy : b - c = W.toAffine.negY 0 0 := by simp [Affine.negY, toAffine, he, hc]
      rw [Affine.Point.add_of_Y_eq hc hy] at e
      exact (neg_ne_zero.mpr (Affine.Point.some_ne_zero h₃)) e.symm
    have hn : ¬(c = 0 ∧ b - c = W.toAffine.negY 0 0) := fun u => hc u.1
    rw [Affine.Point.add_some hn, Affine.Point.neg_some, Affine.Point.some.injEq] at e
    have eq := e.1
    let t := b / c
    have ht' : t * c = b := div_mul_cancel₀ _ hc
    have hs : (b-c) / c = t - 1 := by rw [sub_div, div_self hc]
    rw [Affine.slope_of_X_ne hc, sub_zero, sub_zero, hs] at eq
    simp only [Affine.addX, toAffine, he] at eq
    have ec : t^2 - t = c := by linear_combination eq + ht'
    have eb : t^3 - t^2 = b := by linear_combination t * ec + ht'
    exact ⟨t, by rw [if_neg (by decide : (7 : ℕ) ≠ 5), ec, eb, he]⟩

end TateOrder

namespace IntegralTate

open WeierstrassCurve IsLocalRing

private def five {R : Type} [CommRing R] (t : R) : WeierstrassCurve R :=
  ⟨1-t,-t,-t,0,0⟩

private def seven {R : Type} [CommRing R] (t : R) : WeierstrassCurve R :=
  ⟨1-(t^2-t),-(t^3-t^2),-(t^3-t^2),0,0⟩

private def fiveInv {R : Type} [CommRing R] (s : R) : WeierstrassCurve R :=
  ⟨s-1,-s,-s^2,0,0⟩

private def sevenInv {R : Type} [CommRing R] (s : R) : WeierstrassCurve R :=
  ⟨s^2-1+s,-(1-s)*s,-(1-s)*s^3,0,0⟩

section Roots
variable {F : Type} [Field F]

private lemma five_no_common_root (h : (5 : F) ≠ 0) (t : F) (hc : (five t).c₄ = 0) :
    (five t).Δ ≠ 0 := by
  have hd : (five t).Δ = t ^ 5 * (t ^ 2 - 11*t - 1) := by
    simp only [five,Δ,b₂,b₄,b₆,b₈]
    ring
  rw [hd]
  apply mul_ne_zero
  · apply pow_ne_zero
    intro ht
    subst t
    simp [five,c₄,b₂,b₄] at hc
  · intro ht
    apply h
    simp only [five,c₄,b₂,b₄] at hc
    linear_combination (122 - 11*t) * hc + (11*t^3 - 133*t^2 + 166*t + 117) * ht

private lemma seven_no_common_root (h : (7 : F) ≠ 0) (t : F) (hc : (seven t).c₄ = 0) :
    (seven t).Δ ≠ 0 := by
  have hd : (seven t).Δ = t ^ 7 * (t-1) ^ 7 * (t^3 - 8*t^2 + 5*t + 1) := by
    simp only [seven,Δ,b₂,b₄,b₆,b₈]
    ring
  rw [hd]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)) ?_
  · intro ht
    subst t
    simp [seven,c₄,b₂,b₄] at hc
  · intro ht
    rw [sub_eq_zero.mp ht] at hc
    simp [seven,c₄,b₂,b₄] at hc
  · intro ht
    apply pow_ne_zero 2 h
    simp only [seven,c₄,b₂,b₄] at hc
    linear_combination (-444*t^2+3005*t+1710)*hc +
      (444*t^7-4781*t^6+12530*t^5-6853*t^4-693*t^3+6776*t^2-1540*t-1661)*ht

end Roots

variable {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]

private lemma coprime_of_units {a b : R} (h : IsUnit a ∨ IsUnit b) : IsCoprime a b := by
  rcases h with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · exact ⟨↑u⁻¹,0,by simp⟩
  · exact ⟨0,↑u⁻¹,by simp⟩

private lemma coprime_of_reduction (A : WeierstrassCurve R)
    (h : (A.map (residue R)).c₄ = 0 → (A.map (residue R)).Δ ≠ 0) : IsCoprime A.c₄ A.Δ := by
  rw [map_c₄,map_Δ] at h
  apply coprime_of_units
  rw [← residue_ne_zero_iff_isUnit,← residue_ne_zero_iff_isUnit]
  by_cases hc : residue R A.c₄ = 0
  · exact Or.inr (h hc)
  · exact Or.inl hc

private lemma parameters (R K : Type) [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (t : K) :
    (∃ r : R, algebraMap R K r = t) ∨
      ∃ s : R, algebraMap R K s = t⁻¹ ∧ residue R s = 0 ∧ t ≠ 0 := by
  by_cases ht : ∃ r : R, algebraMap R K r = t
  · exact Or.inl ht
  right
  have hn : t ≠ 0 := fun h => ht ⟨0, by rw [h,map_zero]⟩
  have h1 : ¬ ValuationRing.valuation R K t ≤ 1 := fun h =>
    ht ((ValuationRing.mem_integer_iff R K t).mp ((Valuation.mem_integer_iff _ _).mpr h))
  have h2 := ((ValuationRing.valuation R K).val_le_one_or_val_inv_le_one t).resolve_left h1
  obtain ⟨s,hs⟩ := (ValuationRing.mem_integer_iff R K t⁻¹).mp
    ((Valuation.mem_integer_iff _ _).mpr h2)
  refine ⟨s,hs,?_,hn⟩
  by_contra hu
  obtain ⟨u,hu'⟩ := (residue_ne_zero_iff_isUnit s).mp hu
  apply ht
  refine ⟨↑u⁻¹,?_⟩
  have he : algebraMap R K (↑u⁻¹ : R) * t⁻¹ = 1 := by
    rw [← hs,← hu',← map_mul,Units.inv_mul,map_one]
  exact mul_right_cancel₀ (inv_ne_zero hn) (he.trans (mul_inv_cancel₀ hn).symm)

private lemma chart_five (R K : Type) [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (t : K) (h : (5 : ResidueField R) ≠ 0) :
    ∃ (D : VariableChange K) (A : WeierstrassCurve R),
      D • five t = A.baseChange K ∧ IsCoprime A.c₄ A.Δ := by
  rcases parameters R K t with ⟨r,rfl⟩|⟨s,hs,hs₀,ht⟩
  · refine ⟨1,five r,?_,coprime_of_reduction _ ?_⟩
    · simp [five,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    · have hm : (five r).map (residue R) = five (residue R r) := by
        simp [five,WeierstrassCurve.map]
      rw [hm]
      exact five_no_common_root h _
  · let D : VariableChange K := ⟨Units.mk0 t ht,0,0,0⟩
    refine ⟨D,fiveInv s,?_,coprime_of_reduction _ ?_⟩
    · ext <;> simp [D,variableChange_def,Units.val_inv_eq_inv_val,five,fiveInv,
        WeierstrassCurve.baseChange,hs] <;> field_simp <;> ring
    · simp [fiveInv,c₄,b₂,b₄,hs₀]

private lemma chart_seven (R K : Type) [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (t : K) (h : (7 : ResidueField R) ≠ 0) :
    ∃ (D : VariableChange K) (A : WeierstrassCurve R),
      D • seven t = A.baseChange K ∧ IsCoprime A.c₄ A.Δ := by
  rcases parameters R K t with ⟨r,rfl⟩|⟨s,hs,hs₀,ht⟩
  · refine ⟨1,seven r,?_,coprime_of_reduction _ ?_⟩
    · simp [seven,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    · have hm : (seven r).map (residue R) = seven (residue R r) := by
        simp [seven,WeierstrassCurve.map]
      rw [hm]
      exact seven_no_common_root h _
  · let D : VariableChange K := ⟨Units.mk0 (t^2) (pow_ne_zero _ ht),0,0,0⟩
    refine ⟨D,sevenInv s,?_,coprime_of_reduction _ ?_⟩
    · ext <;> simp [D,variableChange_def,Units.val_inv_eq_inv_val,seven,sevenInv,
        WeierstrassCurve.baseChange,hs] <;> field_simp <;> ring
    · simp [sevenInv,c₄,b₂,b₄,hs₀]

end IntegralTate

namespace TateImprove

open NumberField IsDedekindDomain WeierstrassCurve
open scoped WithZero

private lemma fixed_preimage (E : WeierstrassCurve ℚ) {L : Type}
    [Field L] [CharZero L] [DecidableEq L] (H : Subgroup (L ≃ₐ[ℚ] L))
    (P : (E.baseChange L).toAffine.Point)
    (hf : ∀ σ ∈ H, Affine.Point.map (W' := E.toAffine) σ.toAlgHom P = P) :
    P ∈ (Affine.Point.map (W' := E.toAffine) (IntermediateField.fixedField H).val.toRingHom.toRatAlgHom).range := by
  rcases P with (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  · have hxy (σ : L ≃ₐ[ℚ] L) (hσ : σ ∈ H) : σ x = x ∧ σ y = y := by
      have he := hf σ hσ
      rw [Affine.Point.map_some, Affine.Point.some.injEq] at he
      exact he
    let D := IntermediateField.fixedField H
    let a : D := ⟨x, (IntermediateField.mem_fixedField_iff H x).mpr fun σ hs => (hxy σ hs).1⟩
    let b : D := ⟨y, (IntermediateField.mem_fixedField_iff H y).mpr fun σ hs => (hxy σ hs).2⟩
    have hd : (E.baseChange D).toAffine.Nonsingular a b :=
      (E.toAffine.baseChange_nonsingular D.val.toRingHom.toRatAlgHom.injective a b).mp h
    exact ⟨.some a b hd, rfl⟩

/-- The inclusion of the fixed field reflects the order of the marked point. -/
private lemma descend (W : WeierstrassCurve ℚ) {L : Type} [Field L] [CharZero L]
    [DecidableEq L] (H : Subgroup (L ≃ₐ[ℚ] L)) (l : ℕ)
    (P : (W.baseChange L).toAffine.Point) (hp : P ≠ 0) (ht : l • P = 0)
    (hf : ∀ σ ∈ H, Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = P) :
    let D := IntermediateField.fixedField H
    ∃ Q : (W.baseChange D).toAffine.Point, Q ≠ 0 ∧ l • Q = 0 := by
  intro D
  obtain ⟨Q, he⟩ := fixed_preimage W H P hf
  refine ⟨Q, ?_, ?_⟩
  · intro hQ
    apply hp
    rw [← he, hQ, map_zero]
  · apply Affine.Point.map_injective (W' := W.toAffine)
      D.val.toRingHom.toRatAlgHom
    rw [map_nsmul, he, ht, map_zero]

private lemma chart (K : Type) [Field K] [CharZero K] [DecidableEq K]
    (v : Valuation K ℤᵐ⁰) (W : WeierstrassCurve K) (l : ℕ) (hl : l = 5 ∨ l = 7)
    (hu : (l : IsLocalRing.ResidueField v.valuationSubring) ≠ 0)
    (P : W.toAffine.Point) (hp : P ≠ 0) (ht : l • P = 0) :
    ∃ (C : VariableChange K) (A : WeierstrassCurve v.valuationSubring),
      C • W = A.baseChange K ∧ IsCoprime A.c₄ A.Δ := by
  obtain ⟨C,b,c,hb,he,h,ho⟩ := TateNormal.normal K W l hl P hp ht
  obtain ⟨t,ht'⟩ := TateOrder.parameter K (C • W) b c hb he l hl h ho
  have aux : ∃ (U : VariableChange K) (A : WeierstrassCurve v.valuationSubring),
      U • (C • W) = A.baseChange K ∧ IsCoprime A.c₄ A.Δ := by
    rw [ht']
    rcases hl with rfl | rfl
    · rw [if_pos rfl]
      exact IntegralTate.chart_five v.valuationSubring K t
        (by simpa only [Nat.cast_ofNat] using hu)
    · rw [if_neg (by decide : (7 : ℕ) ≠ 5)]
      exact IntegralTate.chart_seven v.valuationSubring K t
        (by simpa only [Nat.cast_ofNat] using hu)
  obtain ⟨U,A,ha,hcop⟩ := aux
  exact ⟨U*C, A, (mul_smul U C W).trans ha, hcop⟩

end TateImprove

open WeierstrassCurve NumberField IsDedekindDomain TateImprove

private lemma c4_unit {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    (A : WeierstrassCurve v.valuationSubring) (hcop : IsCoprime A.c₄ A.Δ)
    (hd : v (A.baseChange K).Δ < 1) : v (A.baseChange K).c₄ = 1 := by
  let R := v.valuationSubring
  rw [WeierstrassCurve.baseChange, map_c₄]
  rw [WeierstrassCurve.baseChange, map_Δ] at hd
  refine le_antisymm A.c₄.property (le_of_not_gt ?_)
  intro hc
  have vanishes (x : R) (hx : v (algebraMap R K x) < 1) : IsLocalRing.residue R x = 0 :=
    (IsLocalRing.residue_eq_zero_iff (R := R) x).mpr
      ((Valuation.mem_maximalIdeal_iff (v := v)).mpr hx)
  have bad := hcop.map (IsLocalRing.residue R)
  rw [vanishes A.c₄ hc, vanishes A.Δ hd] at bad
  exact not_isCoprime_zero_zero bad

private lemma carry_action {L D : Type} [Field L] [CharZero L] [DecidableEq L]
    [Field D] [CharZero D] (ι : D →+* L) (σ : L ≃ₐ[ℚ] L) (hf : ∀ z, σ (ι z) = ι z)
    (E : WeierstrassCurve ℚ) (C : VariableChange D)
    (l : ℕ) (T : ZMod l →+ (E.baseChange L).toAffine.Point) (c : ZMod l)
    (ha : ∀ x, Affine.Point.map (W' := E.toAffine) σ.toAlgHom (T x) = T (c*x)) :
    let M := C.map ι • E.baseChange L
    let U := (TateNormal.pointMap (C.map ι) (E.baseChange L)).comp T
    ∀ i x y (h : M.toAffine.Nonsingular x y), U i = .some x y h →
      ∃ h' : M.toAffine.Nonsingular (σ x) (σ y), U (c * i) = .some _ _ h' := by
  intro M U i x y h he
  have e := ha i
  change TateNormal.pointMap _ _ (T i) = _ at he
  cases hx : T i with
  | zero =>
    rw [hx] at he
    exact (Affine.Point.some_ne_zero h he.symm).elim
  | some u v hu =>
    rw [hx] at he e
    rw [Affine.Point.map_some] at e
    change Affine.Point.some _ _ ((TateNormal.nonsingular_pt_iff (C.map ι) (E.baseChange L) u v).mpr hu) = _ at he
    rw [Affine.Point.some.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    have hx' : σ (TateNormal.ptX (C.map ι) u) = TateNormal.ptX (C.map ι) (σ u) := by
      simp [TateNormal.ptX, VariableChange.map, Units.val_inv_eq_inv_val, hf]
    have hy' : σ (TateNormal.ptY (C.map ι) u v) = TateNormal.ptY (C.map ι) (σ u) (σ v) := by
      simp [TateNormal.ptY, TateNormal.ptX, VariableChange.map, Units.val_inv_eq_inv_val, hf]
    rw [hx',hy']
    change ∃ h', TateNormal.pointMap _ _ (T (c * i)) = Affine.Point.some _ _ h'
    rw [← e]
    exact ⟨_,rfl⟩

private lemma fixed_generator {L : Type} [Field L] [CharZero L] (τ : L ≃ₐ[ℚ] L)
    (z : IntermediateField.fixedField (Subgroup.zpowers τ)) :
    τ z.val = z.val :=
  (IntermediateField.mem_fixedField_iff (Subgroup.zpowers τ) z.val).mp z.property
    τ (Subgroup.mem_zpowers τ)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
private theorem awayAction : NoIsogeny.H1 := by
  intro E hd
  refine ⟨Nat.factorial 49 * 2, Nat.mul_pos (Nat.factorial_pos _) (by decide), ?_⟩
  intro l _ _ L _ _ _ _ haux T χ hi ha p hp hpl Q hQ hqQ σ hs
  letI : Fact p.Prime := ⟨hp⟩
  have hne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℤ) ≠ 0)) Q
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q,hQ,hne⟩
  letI : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hqQ
  obtain ⟨τ,heτ⟩ : ∃ τ : L ≃ₐ[ℚ] L, σ ^ Nat.factorial 49 = τ := ⟨_,rfl⟩
  have hτ : τ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L) := by
    rw [← heτ]
    exact (Q.inertia _).pow_mem hs _
  let c := χ τ
  rw [pow_mul, ← map_pow, heτ]
  change c ^ 2 = 1
  by_cases hc : c = 1
  · rw [hc,one_pow]
  have hcz : c ≠ 0 := ((Group.isUnit τ).map χ).ne_zero
  let H := Subgroup.zpowers τ
  let D := IntermediateField.fixedField H
  let ι := D.val.toRingHom
  have hf (z : D) : τ (ι z) = ι z :=
    fixed_generator τ z
  let v := w.valuation L
  let q := v.comap ι
  let R := q.valuationSubring
  have hq : q (p : D) < 1 := by
    have hm := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast] at hm
    have h := (w.valuation_lt_one_iff_mem (K := L) (p : 𝓞 L)).mpr hm
    simpa only [q, v, Valuation.comap_apply, map_natCast] using h
  haveI : CharP (IsLocalRing.ResidueField R) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast (IsLocalRing.residue R), IsLocalRing.residue_eq_zero_iff]
    apply (Valuation.mem_maximalIdeal_iff (v := q)).mpr
    change q (algebraMap R D (p : R)) < 1
    rwa [map_natCast]

  obtain ⟨j,hj,hpj⟩ : ∃ j : ℕ, (j = 5 ∨ j = 7) ∧ p ≠ j := by
    by_cases h : p = 5
    · exact ⟨7,Or.inr rfl,by omega⟩
    exact ⟨5,Or.inl rfl,h⟩
  have hprime : j.Prime := by rcases hj with rfl | rfl <;> decide
  letI : Fact j.Prime := ⟨hprime⟩
  have hu := CharP.cast_ne_zero_of_ne_of_prime (IsLocalRing.ResidueField R) hprime hpj
  let V := (E.baseChange L).toAffine.Point
  let a (g : L ≃ₐ[ℚ] L) : V →+ V := Affine.Point.map (W' := E.toAffine) g.toAlgHom
  have one (x : V) : a 1 x = x := by cases x <;> rfl
  have mul (g h : L ≃ₐ[ℚ] L) (x : V) : a (g*h) x = a g (a h x) := by cases x <;> rfl
  obtain ⟨P,hP,ht,hfix⟩ := SmallFixed.exists_fixed a one mul j (by omega) (haux j hj) σ
  rw [heτ] at hfix
  obtain ⟨P',hP',ht'⟩ := descend E H j P hP ht hfix
  obtain ⟨C,A,hC,hcop⟩ := chart D q (E.baseChange D) j hj hu P' hP' ht'
  let M := C.map ι • E.baseChange L
  have hM : M = (A.baseChange D).map ι := by
    rw [← hC, ← map_variableChange]
    have h' : (E.baseChange D).map ι = E.baseChange L := by
      rw [WeierstrassCurve.baseChange, map_map, RingHom.ext_rat (ι.comp (algebraMap ℚ D)) (algebraMap ℚ L)]
      rfl
    rw [h']
  have hmd : M.Δ ≠ 0 := by simp [M,variableChange_Δ,WeierstrassCurve.baseChange,hd]
  have hcoe : ∀ u ∈ ({M.a₁,M.a₂,M.a₃,M.a₄,M.a₆} : Set L), v u ≤ 1 := by
    rw [hM]
    intro u h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact A.a₁.property
    · exact A.a₂.property
    · exact A.a₃.property
    · exact A.a₄.property
    · exact A.a₆.property

  have hl : w.valuation L (l : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), w.valuation_eq_one_iff_notMem]
    intro hm
    have e := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(p : ℤ)}) (l : ℤ)).mpr
      (by rw [map_natCast]; exact hm)
    have hp' : p ∣ l := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp e)
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : l.Prime)).mp hp')
  let U : ZMod l →+ M.toAffine.Point := (TateNormal.pointMap (C.map ι) (E.baseChange L)).comp T
  have hi' : Function.Injective U := (TateNormal.pointMap_injective _ _).comp hi
  have hint := line_integral v M hcoe hmd l hl U hi'
  have hact := carry_action ι τ hf E C l T c (ha τ)
  obtain ⟨hsmall,hsing⟩ := InertiaAction.smooth_line w τ hτ M hcoe l c hc U hi' hint hact
  have hc4 : v M.c₄ = 1 := by
    rw [hM,map_Δ] at hsmall
    rw [hM,map_c₄]
    exact c4_unit q A hcop hsmall
  have hpair : c = 1 ∨ c = -1 := by
    apply SignPair.pair v M (hcoe _ (by simp)) hc4 l U hi' hsing c hcz
    intro x y z u h h' h1 h2
    obtain ⟨h3,h4⟩ := hact 1 x y h h1
    rw [mul_one, h2, Affine.Point.some.injEq] at h4
    obtain ⟨rfl,rfl⟩ := h4
    have h₁ : τ M.a₁ = M.a₁ := by rw [hM]; exact hf _
    have h₃ : τ M.a₃ = M.a₃ := by rw [hM]; exact hf _
    have e := InertiaUnit.preserve w τ hτ (2*y + M.a₁*x + M.a₃)
    rw [map_add τ,map_add τ,map_mul τ,map_mul τ,map_ofNat τ,h₁,h₃] at e
    exact e.symm
  rw [hpair.resolve_left hc, neg_sq, one_pow]

set_option maxHeartbeats 1200000 in
private lemma cusp_units {L : Type} [Field L] [CharZero L] [DecidableEq L]
    (v : Valuation L ℤᵐ⁰) (E : WeierstrassCurve L)
    (hsmall : ∀ u ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set L), v u < 1)
    (l : ℕ) [Fact l.Prime] (T : ZMod l →+ E.toAffine.Point) (ht : Function.Injective T)
    (hb : ∀ i x y (h : E.toAffine.Nonsingular x y), T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1)
    (a : ZMod l) (z w : L) (h : E.toAffine.Nonsingular z w)
    (ha : T a = .some z w h) (hz' : v z = 1) (hw' : z = w) :
    ∀ i : ZMod l, i ≠ 0 → ∀ (x y : L) (hx : E.toAffine.Nonsingular x y),
    T i = .some x y hx → v x = 1 ∧ v y = 1 ∧
      ∀ n : ℕ, i = n • a → v (x / y - (n : L)) < 1 := by
  have hE (u : L) (hu : u ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set L)) := (hsmall u hu).le
  let O := v.valuationSubring
  let R := O.toSubring
  let k := IsLocalRing.ResidueField O
  let φ : R →+* k := IsLocalRing.residue O
  letI : DecidableEq k := Classical.decEq k
  have hz (x : R) : φ x = 0 ↔ v x < 1 :=
    (IsLocalRing.residue_eq_zero_iff (R := O) x).trans (Valuation.mem_maximalIdeal_iff (v := v))
  have hi (t : L) (ht : _root_.IsIntegral R t) : t ∈ R := by
    have h : _root_.IsIntegral O t := ht
    obtain ⟨x, he⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    rw [← he]
    exact x.property
  let W : WeierstrassCurve R :=
    ⟨⟨E.a₁, hE _ (by simp)⟩, ⟨E.a₂, hE _ (by simp)⟩, ⟨E.a₃, hE _ (by simp)⟩,
      ⟨E.a₄, hE _ (by simp)⟩, ⟨E.a₆, hE _ (by simp)⟩⟩

  let D := W.map φ
  obtain ⟨U,r,hr,hred,ho⟩ := smooth_group W.toAffine φ hi T ht hb
  have eqn (x y : R) (h : (W.map R.subtype).toAffine.Nonsingular x y) :
      D.toAffine.Equation (φ x) (φ y) := by
    have hg : W.toAffine.Equation x y :=
      (W.toAffine.map_equation R.subtype_injective x y).mp h.1
    exact hg.map φ

  have heD : D = (⟨0,0,0,0,0⟩ : WeierstrassCurve k) := by
    ext <;> apply (hz _).mpr <;> apply hsmall <;> simp [W]
  have haU : a ∈ U := by
    by_contra hn
    obtain ⟨az,aw⟩ := hb _ _ _ h ha
    let Z : R := ⟨z,az⟩
    let W' : R := ⟨w,aw⟩
    have hg : ¬ D.toAffine.Nonsingular (φ Z) (φ W') := ho a hn Z W' h ha
    have he := eqn Z W' h
    rw [heD] at hg he
    exact hz'.not_lt ((hz Z).mp (cusp_zero _ _ he hg))
  have hane : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact Affine.Point.some_ne_zero _ ha.symm
  have hU (i : ZMod l) : i ∈ U := by
    have hm : i / a * a ∈ U := ZMod.smul_mem (K := U) haU (i/a)
    rwa [div_mul_cancel₀ _ hane] at hm
  obtain ⟨f,hf⟩ : ∃ f : D.toAffine.Point →+ k, ∀ x y (h : D.toAffine.Nonsingular x y),
      f (.some _ _ h) = x/y := by
    rw [heD]
    exact ⟨NodeCusp.chart k, fun _ _ _ => rfl⟩
  let J : ZMod l →+ U := (AddMonoidHom.id (ZMod l)).codRestrict U hU
  let F := f.comp (r.comp J)
  have data (i : ZMod l) (x y : R) (g : E.toAffine.Nonsingular x y)
      (hi' : T i = Affine.Point.some _ _ g) :
      v x = 1 ∧ v y = 1 ∧ F i = φ x / φ y := by
    have hi'' := hred (J i)
    rcases hi'' with ⟨e,_⟩ | ⟨u,q,b,c,d,e⟩
    · exact (Affine.Point.some_ne_zero g (hi'.symm.trans e)).elim
    have he := hi'.symm.trans d
    erw [Affine.Point.some.injEq] at he
    have hx : x = u := Subtype.ext he.1
    have hy : y = q := Subtype.ext he.2
    subst u q
    have hu : D.toAffine.Nonsingular (φ x) (φ y) := c
    rw [heD] at hu
    obtain ⟨b',hb',hx',hy'⟩ := NodeCusp.parametrise hu
    refine ⟨le_antisymm x.property (le_of_not_gt ?_),
      le_antisymm y.property (le_of_not_gt ?_), ?_⟩
    · intro h
      exact pow_ne_zero 2 hb' (hx'.symm.trans ((hz x).mpr h))
    · intro h
      exact pow_ne_zero 3 hb' (hy'.symm.trans ((hz y).mpr h))
    · change f (r (J i)) = _
      rw [e,hf]
  have hFa : F a = 1 := by
    obtain ⟨az,aw⟩ := hb _ _ _ h ha
    let Z : R := ⟨z,az⟩
    let W' : R := ⟨w,aw⟩
    have h0 : φ Z ≠ 0 := fun he => hz'.not_lt ((hz Z).mp he)
    rw [(data a Z W' h ha).2.2, ← show Z = W' from Subtype.ext hw', div_self h0]
  intro i _ x y h' he
  obtain ⟨ax,ay⟩ := hb i _ _ h' he
  let X : R := ⟨x,ax⟩
  let Y : R := ⟨y,ay⟩
  obtain ⟨ux,uy,hF⟩ := data i X Y h' he
  refine ⟨ux,uy,?_⟩
  intro n hi'
  have h0 : φ Y ≠ 0 := fun e => uy.not_lt ((hz Y).mp e)
  rw [hi', map_nsmul, hFa, nsmul_eq_mul, mul_one] at hF
  have hs : v (x - (n : L) * y) < 1 := by
    have hh := (hz (X - n * Y)).mp (by
      rw [map_sub, map_mul, map_natCast, sub_eq_zero]
      exact (div_eq_iff h0).mp hF.symm)
    change v (R.subtype (X - n * Y)) < 1 at hh
    rw [map_sub,map_mul,map_natCast] at hh
    exact hh
  have hne : y ≠ 0 := v.ne_zero_iff.mp (by change v y ≠ 0; rw [show v y = 1 from uy]; exact one_ne_zero)
  rw [div_sub' hne, mul_comm y, v.map_div, show v y = 1 from uy, div_one]
  exact hs

open WeierstrassCurve NumberField IsDedekindDomain
open scoped WithZero

private lemma small_coeff {L : Type} [Field L] [NumberField L]
    (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(l : ℤ)})] (z : ℚ) (hz : z.den < l) :
    w.valuation L (algebraMap ℚ L z) ≤ 1 := by
  have hden : (z.den : 𝓞 L) ∉ w.asIdeal := by
    intro he
    have hdiv : (l : ℤ) ∣ (z.den : ℤ) := Ideal.mem_span_singleton.mp
      ((Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(l : ℤ)}) z.den).mpr (by simpa using he))
    exact hz.not_ge (Nat.le_of_dvd z.den_pos (Int.natCast_dvd_natCast.mp hdiv))
  have hd : w.valuation L (z.den : L) = 1 := by
    simpa only [map_natCast] using (w.valuation_eq_one_iff_notMem (K := L)).mpr hden
  rw [eq_ratCast,Rat.cast_def,Valuation.map_div,hd,div_one]
  simpa only [map_intCast] using w.valuation_le_one (K := L) (z.num : 𝓞 L)

private lemma coords {L : Type} [Field L] [DecidableEq L]
    (E : WeierstrassCurve L) (l : ℕ) [Fact l.Prime]
    (T : ZMod l →+ E.toAffine.Point) (hi : Function.Injective T) :
    ∃ (x y : (ZMod l)ˣ → L) (h : ∀ i, E.toAffine.Nonsingular (x i) (y i)),
      (∀ i, T i.val = .some _ _ (h i)) ∧
      ∀ i j, x i = x j → i = j ∨ i = -j := by
  have hex (i : (ZMod l)ˣ) : ∃ (x y : L) (h : E.toAffine.Nonsingular x y),
      T i.val = .some _ _ h := by
    cases he : T i.val with
    | zero => exact (i.ne_zero (hi (he.trans (map_zero _).symm))).elim
    | some x y h => exact ⟨x,y,h,rfl⟩
  choose x y h e using hex
  refine ⟨x,y,h,e,?_⟩
  intro i j hij
  rcases Affine.Y_eq_of_X_eq (h i).1 (h j).1 hij with hy | hy
  · left
    apply Units.ext
    apply hi
    rw [e,e,Affine.Point.some.injEq]
    exact ⟨hij,hy⟩
  · right
    apply Units.ext
    apply hi
    change T i.val = T (-j.val)
    rw [map_neg,e,e,Affine.Point.neg_some,Affine.Point.some.injEq]
    exact ⟨hij,hy⟩

private lemma ratio {L : Type} [Field L] (t z w : L) (ht : t ≠ 0) :
    t^2*z / (t^3*w) = z/w/t := by
  by_cases hw : w = 0
  · simp [hw]
  field_simp

private lemma act_coord {L : Type} [Field L] [CharZero L] [DecidableEq L]
    (E : WeierstrassCurve ℚ) (l : ℕ) [Fact l.Prime]
    (T : ZMod l →+ (E.baseChange L).toAffine.Point) (χ : (L ≃ₐ[ℚ] L) →* ZMod l)
    (ha : ∀ (g : L ≃ₐ[ℚ] L) x, Affine.Point.map (W' := E.toAffine) g.toAlgHom (T x) =
         T (χ g * x)) (σ : L ≃ₐ[ℚ] L) (i : ZMod l) (x y : L)
    (h : (E.baseChange L).toAffine.Nonsingular x y)
    (he : T i = .some _ _ h) :
    ∃ h' : (E.baseChange L).toAffine.Nonsingular (σ x) (σ y), T (χ σ * i) = .some _ _ h' := by
  erw [← ha, he, Affine.Point.map_some]
  exact ⟨_,rfl⟩

open NodeScale

set_option maxHeartbeats 2600000 in
private theorem cuspAction : FormalLine.H1 := by
  intro E hΔ
  refine ⟨max E.a₁.den (max E.a₂.den (max E.a₃.den
    (max E.a₄.den (max E.a₆.den (E.Δ⁻¹).den)))),?_⟩
  intro l hp hl L _ _ _ _ T χ hi ha
  have hp' : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  haveI : (Ideal.span {(l : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  obtain ⟨⟨Q,hQ,hq⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) (Ideal.span {(l : ℤ)})
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q,hQ,
    Ideal.ne_bot_of_liesOver_of_ne_bot (Ideal.span_singleton_eq_bot.not.mpr hp'.ne_zero) Q⟩
  letI hw : w.asIdeal.LiesOver (Ideal.span {(l : ℤ)}) := hq
  refine ⟨w,hw,?_⟩
  let v := w.valuation L
  let D := E.baseChange L
  have hE : ∀ u ∈ ({D.a₁,D.a₂,D.a₃,D.a₄,D.a₆} : Set L), v u ≤ 1 := by
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact small_coeff l w E.a₁ (by omega)
    · exact small_coeff l w E.a₂ (by omega)
    · exact small_coeff l w E.a₃ (by omega)
    · exact small_coeff l w E.a₄ (by omega)
    · exact small_coeff l w E.a₆ (by omega)
  have hd : D.Δ ≠ 0 := by simp [D,WeierstrassCurve.baseChange,hΔ]
  have hact := act_coord E l T χ ha
  by_cases hb : ∀ i x y (h : D.toAffine.Nonsingular x y),
    T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1
  · left
    intro σ hs
    by_contra hc
    have h := (InertiaAction.smooth_line w σ hs D hE l (χ σ) hc T hi hb (hact σ)).1
    have hu := small_coeff l w E.Δ⁻¹ (by omega)
    rw [map_inv₀] at hu
    rw [← show D.Δ = algebraMap ℚ L E.Δ by rw [show D = E.map (algebraMap ℚ L) from rfl,map_Δ]] at hu
    have hh : v (D.Δ * D.Δ⁻¹) < 1 := by
      rw [v.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hu) h
    rw [mul_inv_cancel₀ hd,map_one] at hh
    exact lt_irrefl _ hh
  right
  obtain ⟨t,ht,hs,hb',a,z,y,h,he,et,hz⟩ := NodeScale.scale L v D hE hd l T hb
  let M := NodeScale.model D t
  let U := (liftHom hd ht).comp T
  have hU (i : ZMod l) (x y : L) (g : D.toAffine.Nonsingular x y) (e : T i = .some x y g) :
      U i = .some _ _ (on_model hd ht g) := by
    change liftPoint hd ht (T i) = _
    simp only [e,liftPoint]
  have hzy : t ^ 2 * z = t ^ 3 * y := by
    have hy : y ≠ 0 := by rintro rfl; simp [et] at ht
    rw [pow_succ t 2, mul_assoc, show t * y = z by rw [et,div_mul_cancel₀ _ hy]]
  have hdata := cusp_units v M (NodeScale.small v D hE hs) l U
    ((NodeScale.injective hd ht).comp hi) hb' a _ _ (on_model hd ht h) (hU _ _ _ h he) hz hzy
  have ha0 : a ≠ 0 := by
    intro e
    rw [e,map_zero] at he
    exact Affine.Point.some_ne_zero h he.symm
  obtain ⟨x,Y,hxy,e,hf⟩ := coords D l T hi
  let u : (ZMod l)ˣ → L := fun i => x i / Y i
  let A : WeierstrassCurve v.valuationSubring :=
    ⟨⟨D.a₁,hE _ (by simp)⟩,⟨D.a₂,hE _ (by simp)⟩,⟨D.a₃,hE _ (by simp)⟩,
      ⟨D.a₄,hE _ (by simp)⟩,⟨D.a₆,hE _ (by simp)⟩⟩
  have hv (i : (ZMod l)ˣ) : v (t^2*x i) = 1 ∧ v (t^3*Y i) = 1 := by
    have g := hdata i.val i.ne_zero _ _ (on_model hd ht (hxy i)) (hU _ _ _ (hxy i) (e i))
    exact ⟨g.1,g.2.1⟩
  refine ⟨A,x,u,t,hs,?_,hf,?_,?_,?_,?_⟩
  · intro i
    rw [← v.map_pow, ← v.map_mul]
    exact (hv i).1
  · intro i
    refine ⟨Y i,hxy i,?_⟩
    change l • Affine.Point.some _ _ (hxy i) = 0
    rw [← e i, ← map_nsmul, ZModModule.char_nsmul_eq_zero l,map_zero]
  · intro i
    have e' : v (u i / t) = 1 := by
      change v (x i / Y i / t) = 1
      rw [← ratio t _ _ ht, v.map_div,(hv i).1,(hv i).2,div_one]
    rw [v.map_div] at e'
    exact (div_eq_one_iff_eq (v.ne_zero_iff.mpr ht)).mp e'
  · intro σ
    let c : (ZMod l)ˣ := Units.mk0 (χ σ) ((Group.isUnit σ).map χ).ne_zero
    refine ⟨c,?_⟩
    intro i
    obtain ⟨g,hg⟩ := hact σ _ _ _ (hxy i) (e i)
    have hc : T (χ σ * i.val) = .some _ _ (hxy (c*i)) := e (c*i)
    rw [hg,Affine.Point.some.injEq] at hc
    simp only [u,map_div₀,hc.1,hc.2]
  · intro σ _
    obtain ⟨g,hg⟩ := hact σ _ _ _ h he
    have hn : χ σ * a ≠ 0 := mul_ne_zero ((Group.isUnit σ).map χ).ne_zero ha0
    have hh := (hdata _ hn _ _ (on_model hd ht g) (hU _ _ _ g hg)).2.2 (χ σ).val
      (by rw [nsmul_eq_mul,ZMod.natCast_zmod_val])
    have ee : σ t = σ z / σ y := by rw [et,map_div₀]
    rw [ratio t _ _ ht,← ee] at hh
    exact hh

namespace GaussRoot

open Polynomial
open scoped WithZero

variable {K : Type} [Field K]

private lemma quotient_bound (v : Valuation K ℤᵐ⁰) (x : K) (hx : 1 < v x)
    (q : K[X]) (c : ℤᵐ⁰) (hc : ∀ n, v ((q * (X - C x)).coeff n) ≤ c) :
    ∀ n, v (q.coeff n) * v x ≤ c := by
  intro n
  induction n with
  | zero =>
    have h := hc 0
    rwa [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub, v.map_neg, v.map_mul] at h
  | succ n ih =>
    have hn : v (q.coeff n) ≤ c := (le_mul_of_one_le_right zero_le hx.le).trans ih
    have h := hc (n + 1)
    rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C] at h
    have h' := v.map_sub_le hn h
    rwa [sub_sub_cancel, v.map_mul] at h'

private lemma roots_bound (v : Valuation K ℤᵐ⁰) (s : Finset K) :
    ∀ (f : K[X]) (c : ℤᵐ⁰), (∀ x ∈ s, f.eval x = 0) → (∀ x ∈ s, 1 < v x) →
      (∀ n, v (f.coeff n) ≤ c) → v f.leadingCoeff * ∏ x ∈ s, v x ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro f c _ _ hc
    rw [Finset.prod_empty, mul_one]
    exact hc f.natDegree
  | insert x s hx ih =>
    intro f c h hbig hc
    have hv := hbig x (Finset.mem_insert_self x s)
    have hp : 0 < v x := zero_lt_one.trans hv
    have hr : f.IsRoot x := h x (Finset.mem_insert_self x s)
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr
    rw [mul_comm (X - C x) q] at hq
    subst f
    have hroots : ∀ y ∈ s, q.eval y = 0 := by
      intro y hy
      have hyx : y ≠ x := by rintro rfl; exact hx hy
      have he := h y (Finset.mem_insert_of_mem hy)
      rw [eval_mul, eval_sub, eval_X, eval_C] at he
      exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hyx)
    have hcoeff (n : ℕ) : v (q.coeff n) ≤ c / v x :=
      (le_div_iff₀ hp).mpr (quotient_bound v x hv q c hc n)
    have hb := ih q (c / v x) hroots (fun y hy => hbig y (Finset.mem_insert_of_mem hy)) hcoeff
    rw [leadingCoeff_mul, leadingCoeff_X_sub_C, mul_one, Finset.prod_insert hx,
      mul_comm (v x), ← mul_assoc]
    exact (le_div_iff₀ hp).mp hb

theorem bound (v : Valuation K ℤᵐ⁰) (f : Polynomial v.valuationSubring) (s : Finset K)
    (h : ∀ x ∈ s, (f.map v.valuationSubring.subtype).eval x = 0)
    (hbig : ∀ x ∈ s, 1 < v x) :
    v (algebraMap v.valuationSubring K f.leadingCoeff) * ∏ x ∈ s, v x ≤ 1 := by
  have hc (n : ℕ) : v ((f.map v.valuationSubring.subtype).coeff n) ≤ 1 := by
    rw [coeff_map]
    exact (f.coeff n).2
  have hb := roots_bound v s (f.map v.valuationSubring.subtype) 1 h hbig hc
  rw [leadingCoeff_map_of_injective v.valuationSubring.subtype_injective] at hb
  exact hb

end GaussRoot

namespace GaussLine

open scoped WithZero

theorem lower {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    (f : Polynomial v.valuationSubring) (l : ℕ) [Fact l.Prime]
    (hf : v (algebraMap v.valuationSubring K f.leadingCoeff) = v (l : K))
    (x : (ZMod l)ˣ → K)
    (hroot : ∀ i, (f.map v.valuationSubring.subtype).eval (x i) = 0)
    (hfibre : ∀ i j, x i = x j → i = j ∨ i = -j)
    (t : K) (ht : v t < 1) (hx : ∀ i, v t ^ 2 * v (x i) = 1) :
    v (l : K) ≤ v t ^ (l - 1) := by
  classical
  let s := Finset.univ.image x
  have hcard : l - 1 ≤ 2 * s.card := by
    calc
      _ = (Finset.univ : Finset (ZMod l)ˣ).card := by
        rw [Finset.card_univ, ZMod.card_units]
      _ = ∑ y ∈ s, (Finset.univ.filter fun i => x i = y).card :=
        Finset.card_eq_sum_card_image x Finset.univ
      _ ≤ ∑ _y ∈ s, 2 := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        refine (Finset.card_le_card (t := {j, -j}) ?_).trans Finset.card_le_two
        intro i hi
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact hfibre i j (Finset.mem_filter.mp hi).2
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hr (y : K) (hy : y ∈ s) : (f.map v.valuationSubring.subtype).eval y = 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hroot i
  have he (y : K) (hy : y ∈ s) : v t ^ 2 * v y = 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hx i
  have hbig (y : K) (hy : y ∈ s) : 1 < v y := by
    apply lt_of_not_ge
    intro h
    have hlt : v t ^ 2 < 1 := pow_lt_one₀ zero_le ht two_ne_zero
    have hle : v t ^ 2 * v y ≤ v t ^ 2 := mul_le_of_le_one_right zero_le h
    exact (hle.trans_lt hlt).ne (he y hy)
  have hb := GaussRoot.bound v f s hr hbig
  rw [hf] at hb
  have hprod : (∏ y ∈ s, v y) * v t ^ (2 * s.card) = 1 := by
    rw [pow_mul, Finset.prod_mul_pow_card]
    apply Finset.prod_eq_one
    intro y hy
    rw [mul_comm, he y hy]
  calc
    _ = (v (l : K) * ∏ y ∈ s, v y) * v t ^ (2 * s.card) := by
      rw [mul_assoc, hprod, mul_one]
    _ ≤ v t ^ (2 * s.card) := mul_le_of_le_one_left zero_le hb
    _ ≤ _ := pow_le_pow_of_le_one zero_le ht.le hcard

end GaussLine

open WeierstrassCurve Polynomial

private theorem lowerBound : FormalLine.H2 := by
  intro l hp hl L _ _ _ v A x t ht hx hf hkill
  have ho : ¬ Even l := Nat.not_even_iff_odd.mpr (hp.out.odd_of_ne_two (by omega))
  have hn : (l : v.valuationSubring) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have he : v (algebraMap v.valuationSubring L (A.preΨ' l).leadingCoeff) = v (l : L) := by
    rw [A.leadingCoeff_preΨ' hn, if_neg ho, map_natCast]
  refine GaussLine.lower v (A.preΨ' l) l he x ?_ hf t ht hx
  intro i
  obtain ⟨y,h,hn'⟩ := hkill i
  let E := A.baseChange L
  have hψ : (E.ψ (l : ℤ)).evalEval (x i) y = 0 := by
    apply (E.smul_eq_zero_iff_evalEval_ψ h (l : ℤ)).mp
    rwa [Nat.cast_smul_eq_nsmul]
  have hs := E.evalEval_ψ_sq h.1 (l : ℤ)
  rw [hψ, zero_pow (by decide : 2 ≠ 0), ΨSq_ofNat, if_neg ho, mul_one, eval_pow] at hs
  rw [← map_preΨ']
  exact sq_eq_zero_iff.mp hs.symm

namespace FixedVal

open NumberField IsDedekindDomain

theorem bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(l : ℤ)})] (z : L)
    (h : ∀ σ : L ≃ₐ[ℚ] L, σ z = z) (hz : w.valuation L z < 1) :
    w.valuation L z ≤ w.valuation L (l : L) := by
  obtain ⟨q, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) z).mpr h
  rw [eq_ratCast, Rat.cast_def] at hz ⊢
  have hd : (q.den : 𝓞 L) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hc : IsCoprime (q.num : 𝓞 L) (q.den : 𝓞 L) := by
    simpa only [Int.cast_natCast] using q.isCoprime_num_den.intCast (R := 𝓞 L)
  have hden : (q.den : 𝓞 L) ∉ w.asIdeal := by
    apply (w.valuation_div_le_one_iff L (q.num : 𝓞 L) hd
      (Ideal.IsPrime.notMem_of_isCoprime_of_mem hc.symm)).mp
    change w.valuation L (algebraMap (𝓞 L) L (q.num : 𝓞 L) / algebraMap (𝓞 L) L (q.den : 𝓞 L)) ≤ 1
    rw [map_intCast, map_natCast]
    exact hz.le
  have hv : w.valuation L (q.den : L) = 1 := by
    simpa only [map_natCast] using (w.valuation_eq_one_iff_notMem (K := L)).mpr hden
  rw [Valuation.map_div, hv, div_one] at hz ⊢
  have hn : (q.num : 𝓞 L) ∈ w.asIdeal := by
    apply (w.valuation_lt_one_iff_mem (K := L) _).mp
    change w.valuation L (algebraMap (𝓞 L) L (q.num : 𝓞 L)) < 1
    rw [map_intCast]
    exact hz
  have hdiv : (l : ℤ) ∣ q.num := Ideal.mem_span_singleton.mp
    ((Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(l : ℤ)}) q.num).mpr hn)
  obtain ⟨a, ha⟩ := hdiv
  rw [ha, Int.cast_mul, Int.cast_natCast, Valuation.map_mul]
  apply mul_le_of_le_one_right zero_le
  simpa only [map_intCast] using w.valuation_le_one (K := L) (a : 𝓞 L)

end FixedVal

namespace ProdParam

open NumberField IsDedekindDomain

/-- The product of the parameters descends to ℚ, so its positive order
at the chosen place is at least the order of the rational prime. -/
theorem upper {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(l : ℤ)})] (u : (ZMod l)ˣ → L) (t : L)
    (ht : w.valuation L t < 1) (hu : ∀ i, w.valuation L (u i) = w.valuation L t)
    (hg : ∀ σ : L ≃ₐ[ℚ] L, ∃ c : (ZMod l)ˣ, ∀ i, σ (u i) = u (c * i)) :
    w.valuation L t ^ (l - 1) ≤ w.valuation L (l : L) := by
  let z := ∏ i : (ZMod l)ˣ, u i
  have hfixed (σ : L ≃ₐ[ℚ] L) : σ z = z := by
    obtain ⟨c, hc⟩ := hg σ
    unfold z
    rw [map_prod]
    apply Fintype.prod_equiv (Equiv.mulLeft c)
    exact hc
  have hz : w.valuation L z = w.valuation L t ^ (l - 1) := by
    simp only [z, map_prod, hu, Finset.prod_const, Finset.card_univ, ZMod.card_units]
  have hsmall : w.valuation L z < 1 := by
    rw [hz]
    exact pow_lt_one₀ zero_le ht (Nat.sub_pos_of_lt (Fact.out : l.Prime).one_lt).ne'
  rw [← hz]
  exact FixedVal.bound l w z hfixed hsmall

end ProdParam

private theorem upperBound : FormalLine.H3 := by
  intro l _ L _ _ _ w hw u t ht hu hg
  exact ProdParam.upper l w u t ht hu hg

namespace InertConj

open NumberField IsDedekindDomain
open scoped Pointwise

theorem uniform {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(l : ℤ)})]
    (a b : (L ≃ₐ[ℚ] L) →* ZMod l)
    (h : ∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), a σ = b σ) :
    ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(l : ℤ)})),
      ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), a σ = b σ := by
  intro Q hQ hQl σ hσ
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Ideal.span {(l : ℤ)}) Q w.asIdeal (L ≃ₐ[ℚ] L)
  have hc : τ * σ * τ⁻¹ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L) := by
    intro x
    change (τ * σ * τ⁻¹) • x - x ∈ w.asIdeal
    have hx : σ • (τ⁻¹ • x) - τ⁻¹ • x ∈ Q := hσ _
    have hm := Ideal.smul_mem_pointwise_smul τ _ Q hx
    rw [hτ, smul_sub, smul_inv_smul] at hm
    rw [mul_smul, mul_smul]
    exact hm
  have invariant (f : (L ≃ₐ[ℚ] L) →* ZMod l) : f (τ * σ * τ⁻¹) = f σ := by
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  exact (invariant a).symm.trans ((h _ hc).trans (invariant b))

end InertConj

namespace CycloRatio

open NumberField IsDedekindDomain

/-- Inertia fixes the residue of a locally integral fraction. -/
private lemma inertia_lt_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L)
    (hσ : σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L)) (z : L)
    (hz : w.valuation L z ≤ 1) : w.valuation L (σ z - z) < 1 := by
  let v := w.valuation L
  let ι := algebraMap (𝓞 L) L
  obtain ⟨a, ⟨d, hd⟩, ha⟩ := w.exists_primeCompl_mul_eq_of_integer z hz
  change z * ι d = ι a at ha
  have hc (u : 𝓞 L) : v (σ (ι u) - ι u) < 1 := by
    change v (ι (σ • u) - ι u) < 1
    rw [← map_sub]
    exact (w.valuation_lt_one_iff_mem (K := L) _).mpr (hσ u)
  have hunit : v (ι d) = 1 := (w.valuation_eq_one_iff_notMem (K := L)).mpr hd
  have hunit' : v (σ (ι d)) = 1 := by
    have hd' : v (σ (ι d) - ι d) < v (ι d) := by rw [hunit]; exact hc d
    have h := v.map_add_eq_of_lt_right hd'
    rwa [sub_add_cancel, hunit] at h
  have hsmall : v (z * (σ (ι d) - ι d)) < 1 := by
    rw [v.map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hz zero_le (hc d)
  have h := v.map_sub_lt (hc a) hsmall
  rw [← ha, map_mul, mul_sub, sub_sub_sub_cancel_right, ← sub_mul, v.map_mul,
    hunit', mul_one] at h
  exact h

theorem compare (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(l : ℤ)})] (ζ : L) (hζ : IsPrimitiveRoot ζ l)
    (σ : L ≃ₐ[ℚ] L) (hσ : σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L))
    (t : L) (ht : w.valuation L t ^ (l - 1) = w.valuation L (l : L))
    (n : ℕ) (hn : w.valuation L (σ t / t - (n : L)) < 1) :
    (n : ZMod l) = (hζ.autToPow ℚ σ : ZMod l) := by
  let ι := algebraMap (𝓞 L) L
  let v := w.valuation L
  let u := ζ - 1
  have hl : l.Prime := Fact.out
  have hu : u ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hl.one_lt)
  have ha := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime l hζ
  have hpow : v u ^ (l - 1) = v (l : L) := by
    obtain ⟨d, hd⟩ := ha
    have hd' : v (ι d) = 1 :=
      (w.valuation_eq_one_iff_notMem (K := L)).mpr (w.asIdeal.notMem_of_isUnit d.isUnit)
    have he := congrArg ι hd
    rw [map_mul, map_pow, map_sub, map_one, map_natCast] at he
    have e := congrArg v he
    rw [v.map_mul, v.map_pow, hd', mul_one] at e
    exact e
  have htu : v t = v u :=
    (pow_left_inj₀ zero_le zero_le (Nat.sub_pos_of_lt hl.one_lt).ne').mp (ht.trans hpow.symm)
  let z := t / u
  have hz : v z = 1 := by
    rw [show z = t / u from rfl, v.map_div, htu, div_self (v.ne_zero_iff.mpr hu)]
  have hz0 : z ≠ 0 := v.ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  let m := (hζ.autToPow ℚ σ : ZMod l).val
  let s : 𝓞 L := ∑ i ∈ Finset.range m, hζ.toInteger ^ i
  have hσu : σ u = ι s * u := by
    have he := congrArg ι (geom_sum_mul hζ.toInteger m)
    rw [map_mul, map_sub, map_one, map_sub, map_pow, map_one] at he
    unfold u
    rw [map_sub, map_one, ← hζ.autToPow_spec ℚ σ]
    exact he.symm
  have hclose : v (σ t / t - ι s) < 1 := by
    have he : (σ t / t - ι s) * z = ι s * (σ z - z) := by
      have htz : t = z * u := (div_mul_cancel₀ t hu).symm
      rw [htz, map_mul, hσu]
      field_simp
    have hb : v ((σ t / t - ι s) * z) < 1 := by
      rw [he, v.map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (w.valuation_le_one (K := L) s)
        zero_le (inertia_lt_one w σ hσ z hz.le)
    rwa [v.map_mul, hz, mul_one] at hb
  let π := Ideal.Quotient.mk w.asIdeal
  have hns : π (n : 𝓞 L) = π s := by
    apply Ideal.Quotient.eq.mpr
    apply (w.valuation_lt_one_iff_mem (K := L) _).mp
    change v (ι ((n : 𝓞 L) - s)) < 1
    rw [map_sub, map_natCast]
    have he := v.map_sub_lt hclose hn
    rwa [sub_sub_sub_cancel_left] at he
  have hζπ : π hζ.toInteger = 1 := by
    have hm := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(l : ℤ)}) (l : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast] at hm
    rw [← map_one π]
    exact Ideal.Quotient.eq.mpr (w.isPrime.mem_of_pow_mem (l - 1)
      (w.asIdeal.mem_of_dvd ha.symm.dvd hm))
  have hsm : π s = π (m : 𝓞 L) := by
    unfold s
    rw [map_sum, map_natCast]
    simp [hζπ]
  have hdvd : (l : ℤ) ∣ (n : ℤ) - m := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(l : ℤ)}) _).mpr
    rw [map_sub, map_natCast, map_natCast]
    exact Ideal.Quotient.eq.mp (hns.trans hsm)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hdvd
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero] at he
  exact he.trans (ZMod.natCast_zmod_val _)

end CycloRatio

open NumberField IsDedekindDomain

private theorem cyclotomic : FormalLine.H4 := by
  intro l _ L _ _ _ w _ ζ hζ χ h
  rcases h with h | ⟨t,ht,ha⟩
  · left
    exact InertConj.uniform l w χ 1 h
  right
  let ε : (L ≃ₐ[ℚ] L) →* ZMod l := (Units.coeHom (ZMod l)).comp (hζ.autToPow ℚ)
  apply InertConj.uniform l w χ ε
  intro σ hs
  exact (ZMod.natCast_zmod_val (χ σ)).symm.trans
    (CycloRatio.compare l L w ζ hζ σ hs t ht (χ σ).val (ha σ hs))

namespace KillInertia

open NumberField

private lemma index_card {R S : Type} [CommRing R] [IsDomain R] [Ring.HasFiniteQuotients R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [Module.Flat R S]
    (A : Type) [Group A] [Finite A] [MulSemiringAction A S] [IsGaloisGroup A R S]
    {P : Ideal R} [P.IsPrime] (hp : P ≠ ⊥) (Q : Ideal S) [Q.IsPrime] [Q.LiesOver P] :
    Q.ramificationIdx R = Nat.card (Q.inertia A) := by
  haveI : Finite (R ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hp
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := A) P Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx P Q A]

/-- The fixed field of the kernel is unramified at every finite prime. Minkowski's
discriminant bound therefore forces the fixed field to be the rational field. -/
theorem trivial (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    {G : Type} [Monoid G] (χ : (L ≃ₐ[ℚ] L) →* G)
    (hi : ∀ (p : ℕ), p.Prime → ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime)
      (_ : Q.LiesOver (Ideal.span {(p : ℤ)})),
      ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), χ σ = 1) : ∀ σ, χ σ = 1 := by
  let H := χ.ker
  let D := IntermediateField.fixedField H
  haveI : IsGaloisGroup H D L := IsGaloisGroup.subgroup (L ≃ₐ[ℚ] L) ℚ L H
  haveI : IsGaloisGroup H (𝓞 D) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing H (𝓞 D) (𝓞 L) D L
  haveI : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  have hd : Module.finrank ℚ D = 1 := by
    by_contra h
    obtain ⟨p, hp, hram⟩ := NumberField.exists_not_isUnramifiedIn (𝒪 := 𝓞 D) h
    apply hram
    apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
    intro P hP hPp
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    haveI : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
    have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hp'.ne_zero
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    obtain ⟨⟨Q, hQ, hQP⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) P
    haveI hQp : Q.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans Q P _
    have hle : Q.inertia (L ≃ₐ[ℚ] L) ≤ H := fun σ hσ => hi p hp Q hQ hQp σ hσ
    have he : Q.ramificationIdx (𝓞 D) = Q.ramificationIdx ℤ := by
      rw [index_card H hP0 Q, index_card (L ≃ₐ[ℚ] L) hp0 Q]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
    have ht := Ideal.ramificationIdx_tower (R := ℤ) P Q
    rw [he] at ht
    exact mul_right_cancel₀ (Q.ramificationIdx_pos ℤ).ne' (ht.symm.trans (one_mul _).symm)
  have hb : D = ⊥ := IntermediateField.finrank_eq_one_iff.mp hd
  have htop : H = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField H]
    change IntermediateField.fixingSubgroup D = ⊤
    rw [hb, IntermediateField.fixingSubgroup_bot]
  intro σ
  change σ ∈ H
  rw [htop]
  exact Subgroup.mem_top σ

end KillInertia

open NumberField

private lemma inertia_root (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (l : ℕ) [Fact l.Prime] (ζ : L) (hζ : IsPrimitiveRoot ζ l) (p : ℕ)
    (hp : p.Prime) (hne : p ≠ l)
    (Q : Ideal (𝓞 L)) [hQ : Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : L ≃ₐ[ℚ] L) (hσ : σ ∈ Q.inertia (L ≃ₐ[ℚ] L)) :
    (hζ.autToPow ℚ σ : ZMod l) = 1 := by
  let a := hζ.toInteger
  let π := Ideal.Quotient.mk Q
  have hnorm : Q.absNorm ≠ 1 := fun e => hQ.ne_top (Ideal.absNorm_eq_one_iff.mp e)
  have hcop : Q.absNorm.Coprime l := by
    rw [← Ideal.pow_inertiaDeg p Q]
    exact ((Nat.coprime_primes hp (Fact.out : l.Prime)).mpr hne).pow_left _
  have hπ : IsPrimitiveRoot (π a) l :=
    hζ.toInteger_isPrimitiveRoot.idealQuotient_mk hnorm hcop
  have ha : a ^ (hζ.autToPow ℚ σ : ZMod l).val = σ • a := by
    apply IsFractionRing.injective (𝓞 L) L
    rw [map_pow]
    exact hζ.autToPow_spec ℚ σ
  have he : π (σ • a) = π a := Ideal.Quotient.eq.mpr (hσ a)
  apply ZMod.val_injective
  apply hπ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← map_pow, ha, he, ZMod.val_one, pow_one]

set_option maxHeartbeats 500000 in
private theorem globalPower : NoIsogeny.H3 := by
  intro L _ _ _ l _ N ζ hζ χ away atPrime
  let ε := (Units.coeHom (ZMod l)).comp (hζ.autToPow ℚ)
  rcases atPrime with h | h
  · left
    refine KillInertia.trivial L (χ ^ N) ?_
    intro p hp Q hQ hq σ hs
    change χ σ ^ N = 1
    by_cases he : p = l
    · subst p
      rw [h Q hQ hq σ hs, one_pow]
    exact away p hp he Q hQ hq σ hs
  · right
    let invε : (L ≃ₐ[ℚ] L) →* ZMod l :=
      { toFun := fun g => (ε g ^ N)⁻¹
        map_one' := by rw [map_one, one_pow, inv_one]
        map_mul' := fun g h => by rw [map_mul, mul_pow, mul_inv] }
    let ψ := χ ^ N * invε
    have hu : ∀ σ, ψ σ = 1 := by
      apply KillInertia.trivial L
      intro p hp Q hQ hq σ hs
      change χ σ ^ N * (ε σ ^ N)⁻¹ = 1
      by_cases he : p = l
      · subst p
        have e : χ σ = ε σ := h Q hQ hq σ hs
        rw [e, mul_inv_cancel₀ (pow_ne_zero _ (IsUnit.map ε (Group.isUnit σ)).ne_zero)]
      have e : ε σ = 1 := inertia_root L l ζ hζ p hp he Q σ hs
      rw [e, away p hp he Q hQ hq σ hs, one_pow, inv_one, mul_one]
    intro σ
    exact (mul_inv_eq_one₀ (pow_ne_zero N (IsUnit.map ε (Group.isUnit σ)).ne_zero)).mp (hu σ)

-- Point addition argument adapted from Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.
-- Specialised to dilations with zero translation and shear.

namespace ValRes

open NumberField IsDedekindDomain

theorem specialise (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] [Finite (𝓞 L ⧸ w.asIdeal)] :
    let R : Subring L := (w.valuation L).valuationSubring.toSubring
    let σ := arithFrobAt ℤ (L ≃ₐ[ℚ] L) w.asIdeal
    ∃ φ : R →+* AlgebraicClosure (ZMod p), (∀ x : L, IsIntegral R x → x ∈ R) ∧
      ∀ x y : R, (y : L) = σ (x : L) → φ y = φ x ^ p := by
  intro R σ
  have hi (x : L) (hx : IsIntegral R x) : x ∈ R :=
    (Valuation.integer.integers (w.valuation L)).mem_of_integral hx
  suffices h : ∃ φ : R →+* AlgebraicClosure (ZMod p),
      ∀ x y : R, (y : L) = σ (x : L) → φ y = φ x ^ p by
    obtain ⟨φ, hφ⟩ := h
    exact ⟨φ, hi, hφ⟩
  change ∃ φ : (w.valuation L).valuationSubring →+* AlgebraicClosure (ZMod p),
    ∀ x y : (w.valuation L).valuationSubring, (y : L) = σ (x : L) → φ y = φ x ^ p
  rw [← w.valuationSubringAtPrime_eq_valuationSubring (K := L)]
  let V := w.valuationSubringAtPrime L
  let k := 𝓞 L ⧸ w.asIdeal
  letI : Field k := Ideal.Quotient.field w.asIdeal
  let q : 𝓞 L →+* k := Ideal.Quotient.mk w.asIdeal
  have hpm : (p : 𝓞 L) ∈ w.asIdeal := by
    have h := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    simpa only [map_natCast] using h
  haveI : CharP k p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast q p]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpm
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let ι : k →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  let f : 𝓞 L →+* AlgebraicClosure (ZMod p) := ι.toRingHom.comp q
  have hd (d : w.asIdeal.primeCompl) : IsUnit (f d) := by
    apply isUnit_iff_ne_zero.mpr
    change ι (q d) ≠ 0
    intro h
    have hz : q d = 0 := ι.injective (h.trans (map_zero ι).symm)
    exact d.property (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hp : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = p := by
    rw [← Ideal.over_def w.asIdeal (Ideal.span {(p : ℤ)}),
      Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have hf (a : 𝓞 L) : f (σ • a) = f a ^ p := by
    have hσ : IsArithFrobAt ℤ σ w.asIdeal :=
      IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) w.asIdeal
    have ht := hσ a
    rw [hp] at ht
    change σ • a - a ^ p ∈ w.asIdeal at ht
    have he : q (σ • a) = q (a ^ p) := Ideal.Quotient.eq.mpr ht
    change ι (q (σ • a)) = ι (q a) ^ p
    rw [he, map_pow, map_pow]
  let φ : V →+* AlgebraicClosure (ZMod p) := IsLocalization.lift hd
  let j := algebraMap (𝓞 L) V
  have hj (a : 𝓞 L) : φ (j a) = f a := IsLocalization.lift_eq (S := V) hd a
  refine ⟨φ, ?_⟩
  intro x y hxy
  obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj w.asIdeal.primeCompl x
  change x * j d = j a at h
  have hy : y * j (σ • (d : 𝓞 L)) = j (σ • a) := by
    apply Subtype.ext
    have hL : (x : L) * ((d : 𝓞 L) : L) = (a : L) := congrArg (fun z : V => (z : L)) h
    change (y : L) * σ ((d : 𝓞 L) : L) = σ (a : L)
    rw [hxy, ← map_mul, hL]
  have e₁ := congrArg φ h
  have e₂ := congrArg φ hy
  rw [map_mul, hj, hj] at e₁
  rw [map_mul, hj, hj, hf, hf] at e₂
  apply mul_right_cancel₀ (pow_ne_zero p (hd d).ne_zero)
  rw [e₂, ← mul_pow, e₁]

end ValRes

namespace IntegralSubgroup

open Polynomial WeierstrassCurve
variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable {R : Subring K} {φ : R →+* L} {W : Affine R}

private lemma red_some (hd : (W.map φ).Δ ≠ 0) (x y : R)
    (a : (W.map R.subtype).Nonsingular x y) :
    (W.map φ).Nonsingular (φ x) (φ y) := by
  have he : W.Equation x y := (W.map_equation R.subtype_injective x y).mp a.1
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp (he.map φ)

private theorem lift_points (W : Affine R) (φ : R →+* L)
    (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R) (hd : (W.map φ).Δ ≠ 0)
    (T : AddSubgroup (W.map R.subtype).Point)
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      Affine.Point.some _ _ a ∈ T → x ∈ R ∧ y ∈ R) :
    ∃ r : T →+ (W.map φ).Point, Function.Injective r ∧
      ∀ (P : T) (x y : R) (a : (W.map R.subtype).Nonsingular x y),
        P.val = Affine.Point.some _ _ a →
          ∃ b : (W.map φ).Nonsingular (φ x) (φ y), r P = Affine.Point.some _ _ b := by
  have hred (P : T) : ∃ Q, Red W φ P.val Q := by
    cases he : P.val with
    | zero => exact ⟨0,Or.inl ⟨rfl,rfl⟩⟩
    | some x y a =>
      obtain ⟨hx,hy⟩ := hc x y a (he ▸ P.property)
      have b := red_some hd ⟨x,hx⟩ ⟨y,hy⟩ a
      exact ⟨Affine.Point.some _ _ b, Or.inr ⟨⟨x,hx⟩,⟨y,hy⟩,a,b,rfl,rfl⟩⟩
  choose f hf using hred
  let r : T →+ (W.map φ).Point :=
    { toFun := f
      map_zero' := red_unique (hf 0) (Or.inl ⟨rfl,rfl⟩)
      map_add' := by
        intro P Q
        apply red_unique (hf (P + Q))
        apply red_add hi (hf P) (hf Q)
        intro x y a he
        exact (hc x y a (he ▸ T.add_mem P.property Q.property)).1 }
  refine ⟨r, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero r).mpr
    intro P e
    rcases hf P with ⟨h,_⟩ | ⟨_,_,_,_,_,h⟩
    · exact Subtype.ext h
    · change f P = 0 at e
      rw [h] at e
      cases e
  · intro P x y a he
    have b := red_some hd x y a
    exact ⟨b, red_unique (hf P) (Or.inr ⟨x,y,a,b,he,rfl⟩)⟩

end IntegralSubgroup

open WeierstrassCurve

open IsDedekindDomain NumberField

private lemma reduce (K L : Type) [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (R : Subring K) (φ : R →+* L) (hi : ∀ x : K, _root_.IsIntegral R x → x ∈ R)
    (W : WeierstrassCurve ℤ) (U : WeierstrassCurve K) (V : WeierstrassCurve L)
    (hu : U = W.baseChange K) (hv : V = W.baseChange L) (hd : V.Δ ≠ 0)
    (T : AddSubgroup U.toAffine.Point)
    (coords : ∀ x y : K, ∀ h : U.toAffine.Nonsingular x y,
      Affine.Point.some x y h ∈ T → x ∈ R ∧ y ∈ R) :
    ∃ r : T →+ V.toAffine.Point, Function.Injective r ∧
      ∀ (P : T) (x y : R) (h : U.toAffine.Nonsingular (x : K) (y : K)),
        P.val = Affine.Point.some _ _ h →
          ∃ h' : V.toAffine.Nonsingular (φ x) (φ y), r P = Affine.Point.some _ _ h' := by
  subst U V
  have hK : (W.baseChange R).map R.subtype = W.baseChange K := by
    unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_map]
    congr 1
  have hL : (W.baseChange R).map φ = W.baseChange L := by
    unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_map]
    congr 1
    exact Subsingleton.elim _ _
  revert hd T coords
  rw [← hK, ← hL]
  intro S hh hD
  exact IntegralSubgroup.lift_points (W.baseChange R).toAffine φ hi hD S hh

open scoped Classical

set_option maxHeartbeats 1200000 in
private lemma specialise_cyclic (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
    (l : ℕ) [Fact l.Prime] (U : ZMod l →+ ((W.baseChange ℚ).baseChange L).toAffine.Point)
    (hu : Function.Injective U)
    (p : ℕ) [hp : Fact p.Prime] (hb : W.Δ.natAbs < p) (hpl : p < l)
    (Q : Ideal (𝓞 L)) [hQ : Q.IsPrime] [hqQ : Q.LiesOver (Ideal.span {(p : ℤ)})]
    [hfin : Finite (𝓞 L ⧸ Q)] :
    let E := W.baseChange ℚ
    let T := U.range
    let σ := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
    let V := W.map (Int.castRingHom (ZMod p))
    let K := AlgebraicClosure (ZMod p)
    let F := Affine.Point.map (W' := V.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) K)
    V.Δ ≠ 0 ∧ ∃ r : T →+ (V.baseChange K).toAffine.Point, Function.Injective r ∧
      ∀ P Q : T, Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val = Q.val → F (r P) = r Q := by
  classical
  intro E T σ V K F
  have hgood : ¬ (p : ℤ) ∣ W.Δ := by
    intro hd
    have hn : p ∣ W.Δ.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) hn).not_gt (by omega)
  have hne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)) Q
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q,hQ,hne⟩
  letI : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hqQ
  letI : Finite (𝓞 L ⧸ w.asIdeal) := hfin
  let R := (w.valuation L).valuationSubring.toSubring
  have hU : E.baseChange L = W.baseChange L := by
    unfold E WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_map]
    congr 1 <;> exact Subsingleton.elim _ _
  have hV : V.baseChange K = W.baseChange K := by
    unfold V WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_map]
    congr 1 <;> exact Subsingleton.elim _ _
  have hv : V.Δ ≠ 0 := by
    unfold V
    rw [map_Δ]
    exact fun h => hgood ((ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mp h)
  refine ⟨hv, ?_⟩
  have hd : (V.baseChange K).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) K).injective).mpr hv
  obtain ⟨φ,hi,hf⟩ := ValRes.specialise p L w

  have hl : w.valuation L (l : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), w.valuation_eq_one_iff_notMem]
    intro hm
    have e := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(p : ℤ)}) (l : ℤ)).mpr
      (by rw [map_natCast]; exact hm)
    have hp' : p ∣ l := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp e)
    exact hpl.ne ((Nat.prime_dvd_prime_iff_eq hp.out (Fact.out : l.Prime)).mp hp')
  have hdx : (E.baseChange L).Δ ≠ 0 := by
    simp [E,WeierstrassCurve.baseChange,hΔ]
  have hcoeff : ∀ u ∈ ({(E.baseChange L).a₁,(E.baseChange L).a₂,(E.baseChange L).a₃,
      (E.baseChange L).a₄,(E.baseChange L).a₆} : Set L), w.valuation L u ≤ 1 := by
    have ih (a : ℤ) : w.valuation L (a : L) ≤ 1 := by
      simpa only [map_intCast] using w.valuation_le_one (K := L) (a : 𝓞 L)
    intro u hu'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
    rcases hu' with rfl | rfl | rfl | rfl | rfl <;>
      simp [E, WeierstrassCurve.baseChange] <;> exact ih _
  have hc (x y : L) (h : (E.baseChange L).toAffine.Nonsingular x y)
      (hmem : Affine.Point.some _ _ h ∈ T) : x ∈ R ∧ y ∈ R := by
    obtain ⟨i,hi'⟩ := hmem
    exact line_integral (w.valuation L) _ hcoeff hdx l hl U hu i x y h hi'
  obtain ⟨r,hr,hr'⟩ := reduce L K R φ hi W (E.baseChange L) (V.baseChange K) hU hV hd T hc
  refine ⟨r, hr, ?_⟩
  intro P Y e
  cases eP : P.val with
  | zero =>
    have hP : P = 0 := Subtype.ext eP
    rw [hP] at e
    have hY : Y = 0 := Subtype.ext (e.symm.trans (map_zero _))
    rw [hP, hY, map_zero, map_zero]
  | some x y h =>
    obtain ⟨hx,hy⟩ := hc x y h (eP ▸ P.property)
    rw [eP, Affine.Point.map_some] at e
    have hxy := ((E.toAffine.baseChange_nonsingular σ.toAlgHom.injective ..).mpr h)
    obtain ⟨hx',hy'⟩ := hc (σ x) (σ y) hxy (e.symm ▸ Y.property)
    obtain ⟨a, ha⟩ := hr' P ⟨x,hx⟩ ⟨y,hy⟩ h eP
    obtain ⟨b, hb⟩ := hr' Y ⟨σ x,hx'⟩ ⟨σ y,hy'⟩ hxy e.symm
    unfold F
    erw [ha, hb, Affine.Point.map_some, Affine.Point.some.injEq]
    change (φ ⟨x,hx⟩) ^ Fintype.card (ZMod p) = _ ∧ (φ ⟨y,hy⟩) ^ Fintype.card (ZMod p) = _
    rw [ZMod.card]
    exact ⟨(hf _ _ rfl).symm, (hf _ _ rfl).symm⟩

/-!
# Recovering the Frobenius equation from two fibres

If all points were in the negative fibre, translating by any one of them
would exceed the bound on points sent to their negatives. Thus the positive
fibre is a translate of the fixed subgroup. Applying the endomorphism twice
to the combined sum gives twice the desired equation. The factor two is
invertible on a subgroup killed by any integer coprime to four.
-/

namespace PrimeFrob

variable {G : Type*} [AddCommGroup G]

private lemma positive_fibre_card (F : G →+ G) (R : G) (p : ℕ) (A B : Finset G)
    (hA : ∀ Q, Q ∈ A ↔ F Q = Q + R)
    (hB : ∀ Q ∈ B, F Q = -(Q + R))
    (hcount : A.card + B.card = 2 * p + 2)
    (hbound : ∀ S : Finset G, (∀ Q ∈ S, F Q = -Q) → S.card ≤ 2 * p + 1) :
    A.card = Nat.card {Q : G // F Q = Q} := by
  have hne : A.Nonempty := by
    by_contra h
    have hz : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hz, Finset.card_empty, zero_add] at hcount
    obtain ⟨Z, hZ⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
    have hle := hbound (B.map (Equiv.subRight Z).toEmbedding) (by
      intro T hT
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp hT
      change F (Q - Z) = -(Q - Z)
      rw [map_sub, hB Q hQ, hB Z hZ]
      abel)
    rw [Finset.card_map] at hle
    omega
  obtain ⟨Z, hZ⟩ := hne
  have hz := (hA Z).mp hZ
  let e : ↥A ≃ {Q : G // F Q = Q} :=
    { toFun := fun Q => ⟨Q.val - Z, by
        rw [map_sub, (hA Q.val).mp Q.property, hz]
        abel⟩
      invFun := fun Q => ⟨Q.val + Z, (hA _).mpr (by
        rw [map_add, Q.property, hz, add_assoc])⟩
      left_inv := fun Q => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun Q => Subtype.ext (add_sub_cancel_right _ _) }
  exact (Nat.card_eq_finsetCard A).symm.trans (Nat.card_congr e)

private lemma zero_of_double {l : ℕ} (hl : Nat.Coprime 4 l) {x : G}
    (hx : l • x = 0) (h2 : x + x = 0) : x = 0 := by
  have h4 : (4 : ℕ) • x = 0 := by
    calc
      (4 : ℕ) • x = (x + x) + (x + x) := by abel
      _ = 0 := by rw [h2, add_zero]
  have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
  rw [hl.gcd_eq_one, Nat.dvd_one] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.mp hd

private lemma twice_iterate (F : G →+ G) (R x y : G) (p N M : ℕ)
    {l : ℕ} (hl : Nat.Coprime 4 l) (hR : l • R = 0)
    (hcount : N + M = 2 * p + 2)
    (hsum : x + y = -(R + R))
    (hx : F x = x + (N : ℤ) • R)
    (hy : F y = -(y + (M : ℤ) • R)) :
    F (F R) + p • R = ((p : ℤ) + 1 - (N : ℤ)) • F R := by
  have hm : (M : ℤ) = 2 * (p : ℤ) + 2 - (N : ℤ) := by omega
  have h₂ := congrArg (fun z : G => F (F z)) hsum
  simp only [map_add, map_neg, map_zsmul, hx, hy, hm] at h₂
  let D := F (F R) + (p : ℤ) • R - ((p : ℤ) + 1 - (N : ℤ)) • F R
  have twice : D + D = 0 := by
    dsimp only [D]
    linear_combination (norm := module) h₂ - hsum
  have hFR : l • F R = 0 := by rw [← map_nsmul, hR, map_zero]
  have hFFR : l • F (F R) = 0 := by rw [← map_nsmul, hFR, map_zero]
  have hD : l • D = 0 := by
    dsimp only [D]
    rw [nsmul_sub, nsmul_add, hFFR, smul_comm l (p : ℤ) R, hR,
      smul_comm l ((p : ℤ) + 1 - (N : ℤ)) (F R), hFR]
    simp
  rw [← natCast_zsmul R p, ← sub_eq_zero]
  exact zero_of_double hl hD twice

private theorem equation_of_fibres (F : G →+ G) (R : G) (p N : ℕ) (A B : Finset G)
    {l : ℕ} (hl : Nat.Coprime 4 l) (hR : l • R = 0)
    (hA : ∀ Q, Q ∈ A ↔ F Q = Q + R)
    (hB : ∀ Q ∈ B, F Q = -(Q + R))
    (hcount : A.card + B.card = 2 * p + 2)
    (hsum : (∑ Q ∈ A, Q) + (∑ Q ∈ B, Q) = -(R + R))
    (hbound : ∀ S : Finset G, (∀ Q ∈ S, F Q = -Q) → S.card ≤ 2 * p + 1)
    (hfixed : Nat.card {Q : G // F Q = Q} = N) :
    F (F R) + p • R = ((p : ℤ) + 1 - (N : ℤ)) • F R := by
  have hN := (positive_fibre_card F R p A B hA hB hcount hbound).trans hfixed
  rw [hN] at hcount
  refine twice_iterate F R _ _ p N B.card hl hR hcount hsum ?_ ?_
  · calc
      F (∑ Q ∈ A, Q) = ∑ Q ∈ A, (Q + R) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun Q hQ => (hA Q).mp hQ
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, hN, natCast_zsmul]
  · calc
      F (∑ Q ∈ B, Q) = ∑ Q ∈ B, -(Q + R) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun Q hQ => hB Q hQ
      _ = _ := by
        rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, natCast_zsmul]

end PrimeFrob

/-!
Frobenius fixes a nonsingular affine point precisely when both coordinates
belong to the prime field. If it sends a point to its negative, only the
first coordinate needs to descend. Each such coordinate contributes at
most two points, and infinity contributes at most one.
-/

namespace PrimeFrob

open WeierstrassCurve
open scoped Classical

variable (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve (ZMod p))

private lemma fixed_coordinate {L : Type*} [Field L] [Algebra (ZMod p) L] {x : L}
    (hx : FiniteField.frobeniusAlgHom (ZMod p) L x = x) :
    ∃ a : ZMod p, algebraMap (ZMod p) L a = x := by
  haveI : CharP L p := charP_of_injective_algebraMap' (ZMod p) p
  change x ^ Fintype.card (ZMod p) = x at hx
  rw [ZMod.card] at hx
  have h := (Subfield.mem_bot_iff_pow_eq_self L p).mpr hx
  rw [Subfield.bot_eq_of_zMod_algebra p] at h
  exact RingHom.mem_fieldRange.mp h

private theorem fixed_card :
    let L := AlgebraicClosure (ZMod p)
    let F := Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)
    Nat.card {Q : (E.baseChange L).toAffine.Point // F Q = Q} = Nat.card E.toAffine.Point := by
  let L := AlgebraicClosure (ZMod p)
  let φ := FiniteField.frobeniusAlgHom (ZMod p) L
  let F := Affine.Point.map (W' := E.toAffine) φ
  let lift := Affine.Point.baseChange (W' := E.toAffine) (ZMod p) L
  let e : E.toAffine.Point → {Q : (E.baseChange L).toAffine.Point // F Q = Q} :=
    fun P => ⟨lift P, Affine.Point.map_baseChange (W' := E.toAffine) φ P⟩
  dsimp only
  symm
  refine Nat.card_eq_of_bijective e ⟨?_, ?_⟩
  · intro P Q h
    apply Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId (ZMod p) L)
    exact congrArg Subtype.val h
  · rintro ⟨Q, hQ⟩
    cases Q with
    | zero => exact ⟨0, Subtype.ext rfl⟩
    | some x y hxy =>
      change Affine.Point.map (W' := E.toAffine) φ (.some x y hxy) = .some x y hxy at hQ
      rw [Affine.Point.map_some, Affine.Point.some.injEq] at hQ
      obtain ⟨a, rfl⟩ := fixed_coordinate p hQ.1
      obtain ⟨b, rfl⟩ := fixed_coordinate p hQ.2
      have h : E.toAffine.Nonsingular a b :=
        (E.toAffine.map_nonsingular (algebraMap (ZMod p) L).injective a b).mp hxy
      exact ⟨.some a b h, Subtype.ext rfl⟩

private lemma x_fibre_le_two {L : Type*} [Field L] [DecidableEq L]
    {W : WeierstrassCurve.Affine L} (S : Finset W.Point) (v : Fin 2 → L) :
    (S.filter fun Q => Q.xRep = v).card ≤ 2 := by
  by_cases h : (S.filter fun Q => Q.xRep = v).Nonempty
  · obtain ⟨P, hP⟩ := h
    refine (Finset.card_le_card (t := {P, -P}) ?_).trans Finset.card_le_two
    intro Q hQ
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
      ((Finset.mem_filter.mp hQ).2.trans (Finset.mem_filter.mp hP).2.symm)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

private theorem negative_bound :
    let L := AlgebraicClosure (ZMod p)
    let F := Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)
    ∀ S : Finset (E.baseChange L).toAffine.Point, (∀ Q ∈ S, F Q = -Q) → S.card ≤ 2 * p + 1 := by
  let L := AlgebraicClosure (ZMod p)
  let φ := FiniteField.frobeniusAlgHom (ZMod p) L
  change ∀ S : Finset (E.baseChange L).toAffine.Point,
    (∀ Q ∈ S, Affine.Point.map (W' := E.toAffine) φ Q = -Q) → S.card ≤ 2 * p + 1
  intro S hS
  let U : Finset (Fin 2 → L) :=
    Finset.univ.image (fun a : ZMod p => ![algebraMap (ZMod p) L a, 1])
  have hU : U.card ≤ p := by
    unfold U
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, ZMod.card])
  have hm : Set.MapsTo (fun Q : (E.baseChange L).toAffine.Point => Q.xRep) (S.erase 0) U := by
    intro Q hQ
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hQ
    have e := hS Q hmem
    cases Q with
    | zero => exact (hne rfl).elim
    | some x y hxy =>
      rw [Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq] at e
      obtain ⟨a, ha⟩ := fixed_coordinate p e.1
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
      change ![algebraMap (ZMod p) L a, 1] = ![x, 1]
      rw [ha]
  have hs : (S.erase 0).card ≤ U.card * 2 := by
    calc
      _ = ∑ v ∈ U, ((S.erase 0).filter fun Q => Q.xRep = v).card :=
        Finset.card_eq_sum_card_fiberwise hm
      _ ≤ ∑ _v ∈ U, 2 := Finset.sum_le_sum fun v _ => x_fibre_le_two (S.erase 0) v
      _ = _ := by simp
  have he := Finset.pred_card_le_card_erase (s := S) (a := 0)
  omega

end PrimeFrob

/-!
# Sums of intersections with a polynomial graph

The product of the point ideals over any submultiset of the intersections
is generated by its polynomial in X and by Y - f. At a multiple intersection
the partial derivative with respect to Y is nonzero by nonsingularity.
This gives the same product formula there, without assuming distinct roots.
The full product is principal, so its class and the sum of the points vanish.
-/

namespace PrimeFrob

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open Polynomial
open scoped nonZeroDivisors Polynomial.Bivariate

noncomputable section

private lemma pair_mul {A : Type*} [CommRing A] (x v d k : A)
    (hd : x * v ∣ d * (d + k)) (hc : IsCoprime x v ∨ IsCoprime x k) :
    (Ideal.span {x, d} : Ideal A) * Ideal.span {v, d} = Ideal.span {x * v, d} := by
  let I : Ideal A := Ideal.span {x, d} * Ideal.span {v, d}
  let J : Ideal A := Ideal.span {x * v, d}
  have hx : x ∈ (Ideal.span {x, d} : Ideal A) := Ideal.subset_span (by simp)
  have hv : v ∈ (Ideal.span {v, d} : Ideal A) := Ideal.subset_span (by simp)
  have hdx : d ∈ (Ideal.span {x, d} : Ideal A) := Ideal.subset_span (by simp)
  have hdv : d ∈ (Ideal.span {v, d} : Ideal A) := Ideal.subset_span (by simp)
  have hxv : x * v ∈ I := Ideal.mul_mem_mul hx hv
  have hxd : x * d ∈ I := Ideal.mul_mem_mul hx hdv
  have hvd : v * d ∈ I := by rw [mul_comm]; exact Ideal.mul_mem_mul hdx hv
  have hdd : d * d ∈ I := Ideal.mul_mem_mul hdx hdv
  have hkd : k * d ∈ I := by
    obtain ⟨t, ht⟩ := hd
    have hsub := I.sub_mem (I.mul_mem_right t hxv) hdd
    rwa [← ht, mul_add, add_sub_cancel_left, mul_comm d k] at hsub
  have hbez : ∀ a, IsCoprime x a → a * d ∈ I → d ∈ I := by
    rintro a ⟨b, c, hbc⟩ ha
    have h := I.add_mem (I.mul_mem_left b hxd) (I.mul_mem_left c ha)
    rwa [← mul_assoc, ← mul_assoc, ← add_mul, hbc, one_mul] at h
  have hdi : d ∈ I := hc.elim (fun h => hbez v h hvd) (fun h => hbez k h hkd)
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
    have h0 : x * v ∈ J := Ideal.subset_span (by simp)
    have h1 : d ∈ J := Ideal.subset_span (by simp)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact h0
    · exact J.mul_mem_left x h1
    · exact J.mul_mem_right v h1
    · exact J.mul_mem_left d h1
  · rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hxv
    · exact hdi

variable {K : Type*} [Field K]

private abbrev embedX (W : Affine K) : K[X] →+* W.CoordinateRing :=
  (CoordinateRing.mk W).comp Polynomial.C

private def graphY (W : Affine K) (f : K[X]) : K[X] :=
  2 * f + C W.a₁ * X + C W.a₃

private lemma graph_relation (W : Affine K) (f : K[X]) :
    embedX W (W.polynomial.eval f) = -(YClass W f * (YClass W f + embedX W (graphY W f))) := by
  change CoordinateRing.mk W (C (W.polynomial.eval f)) =
    -(CoordinateRing.mk W (Y - C f) *
      (CoordinateRing.mk W (Y - C f) + CoordinateRing.mk W (C (graphY W f))))
  rw [← _root_.map_add, ← _root_.map_mul, ← _root_.map_neg]
  apply AdjoinRoot.mk_eq_mk.mpr
  refine ⟨1, ?_⟩
  simp only [Affine.polynomial, graphY, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    C_pow, C_add, C_sub, C_mul, C_ofNat]
  ring

private lemma graph_ideal (W : Affine K) (f : K[X]) (x : K) :
    XYIdeal W x (C (f.eval x)) = XYIdeal W x f := by
  obtain ⟨q, hq⟩ : X - C x ∣ f - C (f.eval x) := X_sub_C_dvd_sub_C_eval
  have he : YClass W (C (f.eval x)) = YClass W f + XClass W x * embedX W q := by
    change CoordinateRing.mk W (Y - C (C (f.eval x))) = CoordinateRing.mk W (Y - C f) +
      CoordinateRing.mk W (C (X - C x)) * CoordinateRing.mk W (C q)
    rw [← _root_.map_mul (CoordinateRing.mk W), ← _root_.map_add (CoordinateRing.mk W)]
    apply congrArg (CoordinateRing.mk W)
    rw [← C_mul, ← hq, C_sub]
    ring
  unfold XYIdeal
  rw [he, Ideal.span_pair_add_left_mul]

private lemma graphY_ne_zero (W : Affine K) (f : K[X]) (x : K)
    (h : W.Nonsingular x (f.eval x)) (hd : (X - C x) ^ 2 ∣ W.polynomial.eval f) :
    (graphY W f).eval x ≠ 0 := by
  obtain ⟨q, hq⟩ := hd
  have hz : (derivative (W.polynomial.eval f)).eval x = 0 := by
    rw [hq, derivative_mul, derivative_sq]
    simp
  intro hk
  simp only [graphY, eval_add, eval_mul, eval_X, eval_C, eval_ofNat] at hk
  apply ((Affine.nonsingular_iff' ..).mp h).2.resolve_right (fun hne => hne hk)
  simp only [Affine.polynomial, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_mul,
    derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_C, derivative_X,
    Nat.reduceSub, Nat.cast_ofNat, eval_ofNat, eval_zero, eval_one, pow_one, mul_one] at hz
  linear_combination hz - (derivative f).eval x * hk

private lemma graph_mul (W : Affine K) (f v : K[X]) (x : K)
    (h : W.Nonsingular x (f.eval x)) (hd : (X - C x) * v ∣ W.polynomial.eval f) :
    XYIdeal W x (C (f.eval x)) * Ideal.span {embedX W v, YClass W f} =
      Ideal.span {embedX W ((X - C x) * v), YClass W f} := by
  have hd' := _root_.map_dvd (embedX W) hd
  rw [_root_.map_mul, graph_relation, dvd_neg] at hd'
  rw [graph_ideal, _root_.map_mul (embedX W)]
  apply pair_mul (embedX W (X - C x)) (embedX W v) (YClass W f) (embedX W (graphY W f)) hd'
  have cop {z : K[X]} (hz : z.eval x ≠ 0) : IsCoprime (X - C x) z :=
    (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (fun hdiv => hz (dvd_iff_isRoot.mp hdiv))
  by_cases hv : v.eval x = 0
  · have hv' : X - C x ∣ v := dvd_iff_isRoot.mpr hv
    have hsq : (X - C x) ^ 2 ∣ W.polynomial.eval f := by
      rw [pow_two]
      exact (mul_dvd_mul_left (X - C x) hv').trans hd
    exact Or.inr ((cop (graphY_ne_zero W f x h hsq)).map (embedX W))
  · exact Or.inl ((cop hv).map (embedX W))

variable [DecidableEq K]

private lemma graph_divisor (W : Affine K) (f : K[X]) (Q : K → W.Point) (S : Multiset K)
    (hd : (S.map fun x => X - C x).prod ∣ W.polynomial.eval f)
    (hQ : ∀ x ∈ S, ∃ h : W.Nonsingular x (f.eval x), Q x = Point.some x (f.eval x) h) :
    ∃ J : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ,
      (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
        (Ideal.span {embedX W ((S.map fun x => X - C x).prod), YClass W f} :
          Ideal W.CoordinateRing) ∧
      Point.toClass (W := W) (S.map Q).sum = ClassGroup.mk W.FunctionField J := by
  induction S using Multiset.induction_on
  · refine ⟨1, ?_, ?_⟩
    · simp only [Multiset.map_zero, Multiset.prod_zero, _root_.map_one, Units.val_one]
      rw [show Ideal.span ({1, YClass W f} : Set W.CoordinateRing) = ⊤ from
        (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp)), FractionalIdeal.coeIdeal_top]
    · simp only [Multiset.map_zero, Multiset.sum_zero, _root_.map_zero, _root_.map_one] <;> rfl
  · rename_i x S ih
    rw [Multiset.map_cons, Multiset.prod_cons] at hd
    obtain ⟨h, hx⟩ := hQ x (Multiset.mem_cons_self ..)
    obtain ⟨J, hJ, hc⟩ := ih (dvd_of_mul_left_dvd hd)
      (fun y hy => hQ y (Multiset.mem_cons.mpr (Or.inr hy)))
    refine ⟨XYIdeal' (W := W) h * J, ?_, ?_⟩
    · rw [Units.val_mul, XYIdeal'_eq, hJ, ← FractionalIdeal.coeIdeal_mul]
      apply FractionalIdeal.coeIdeal_inj.mpr
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact graph_mul W f _ x h hd
    · rw [Multiset.map_cons, Multiset.sum_cons, _root_.map_add, hx, Point.toClass_some, hc]
      exact (_root_.map_mul (ClassGroup.mk W.FunctionField) (XYIdeal' (W := W) h) J).symm

/-- A factored graph polynomial gives a vanishing point sum, counting multiplicities. -/
private theorem graph_sum_zero (W : Affine K) (f : K[X]) (S : Multiset K) (Q : K → W.Point)
    (u : K) (hu : u ≠ 0)
    (hg : W.polynomial.eval f = C u * (S.map fun x => X - C x).prod)
    (hQ : ∀ x ∈ S, ∃ h : W.Nonsingular x (f.eval x), Q x = Point.some x (f.eval x) h) :
    (S.map Q).sum = 0 := by
  let b := (S.map fun x => X - C x).prod
  have hd : b ∣ W.polynomial.eval f := ⟨C u, hg.trans (mul_comm _ _)⟩
  obtain ⟨J, hJ, hc⟩ := graph_divisor W f Q S hd hQ
  apply (Point.toClass_eq_zero (W := W) _).mp
  rw [hc]
  refine (ClassGroup.mk_eq_one_of_coe_ideal hJ).mpr
    ⟨YClass W f, YClass_ne_zero (W' := W) f, ?_⟩
  apply Ideal.span_pair_eq_span_right_iff_dvd.mpr
  have hb : b = C u⁻¹ * W.polynomial.eval f := by
    rw [hg, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hu, C_1, one_mul]
  change YClass W f ∣ embedX W b
  rw [hb, _root_.map_mul, graph_relation]
  exact dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_right _ _)) _

/-- Remove a prescribed double intersection from a graph over an algebraically closed field. -/
private theorem graph_sum_double [IsAlgClosed K] (W : Affine K) (f P : K[X]) (r : K) (Q : K → W.Point)
    (u : K) (hu : u ≠ 0) (hm : P.Monic)
    (hg : W.polynomial.eval f = C u * (X - C r) ^ 2 * P)
    (hr : ∃ h : W.Nonsingular r (f.eval r), Q r = Point.some r (f.eval r) h)
    (hQ : ∀ x ∈ P.roots, ∃ h : W.Nonsingular x (f.eval x), Q x = Point.some x (f.eval x) h) :
    (P.roots.map Q).sum = -(2 • Q r) := by
  have hs := graph_sum_zero W f (r ::ₘ r ::ₘ P.roots) Q u hu (by
    rw [hg, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree]
    ring) (by
    intro x hx
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hr
    · exact hr
    · exact hQ x hx)
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
    ← add_assoc, ← two_nsmul, add_comm] at hs
  exact eq_neg_of_add_eq_zero_left hs

end

end PrimeFrob

/-!
# Intersecting the two Frobenius graphs

Fix R=(r,s) with R ≠ −R. At Q=(x,y) the condition that Q+R have
abscissa x^p forces the slope m of RQ, including the tangent case.
Its denominator is the nonzero vertical derivative at R. A monic
polynomial of degree 2p+2 cuts out exactly the required abscissae.
The derivative on this locus is the product of vertical derivatives
at R and Q+R. In particular the roots are simple, even in characteristic
two or three.
-/

namespace PrimeFrob

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable {K : Type} [Field K]
variable (W : Affine K) (p : ℕ) (r s : K)

private def dy : K := s - W.negY r s
private def dx : K := 3*r^2 + 2*W.a₂*r + W.a₄ - W.a₁*s
private def ell : K[X] := (X^p - C r)*(X-C r) - C (dx W r s)
private def curveY : K[X] :=
  C s - (X-C r) * ell W p r s * C (dy W r s)⁻¹
private def incid : K[X] :=
  ell W p r s ^ 2 - C (W.a₁ * dy W r s) * ell W p r s -
    C (dy W r s ^ 2) * (X^p + C W.a₂ + X + C r)

private lemma correct_degree (hp : 0 < p) : (incid W p r s).IsMonicOfDegree (2*p+2) := by
  have hm : (ell W p r s).IsMonicOfDegree (p+1) := by
    apply (((isMonicOfDegree_X_pow K p).sub (q := C r) (by simpa using hp)).mul
      (isMonicOfDegree_X_sub_one r)).sub
    simp
  have h₁ : (C (W.a₁ * dy W r s) * ell W p r s).natDegree ≤ p+1 :=
    natDegree_mul_le.trans (by rw [natDegree_C, zero_add, hm.natDegree_eq])
  have h₂ : (C (dy W r s ^ 2) * (X^p + C W.a₂ + X + C r)).natDegree ≤ p := by
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_ <;> simp <;> omega
  unfold incid
  rw [show 2*p+2 = (p+1)*2 by omega]
  exact ((hm.pow 2).sub (by omega)).sub (by omega)

private def tangentSlope (x : K) : K :=
  (dx W r s + (r - x ^ p)*(x-r)) / dy W r s

private lemma curveY_value (x : K) :
    (curveY W p r s).eval x = s + (x-r) * tangentSlope W p r s x := by
  simp only [curveY, ell, tangentSlope, eval_C, eval_X, eval_sub, eval_mul, eval_pow, div_eq_mul_inv]
  ring

private lemma incid_value (hn : dy W r s ≠ 0) (x : K) :
    (incid W p r s).eval x =
      dy W r s ^ 2 * (W.addX r x (tangentSlope W p r s x) - x ^ p) := by
  simp only [incid, ell, tangentSlope, eval_C, eval_X, eval_sub, eval_mul, eval_add, eval_pow, addX]
  field_simp
  ring

private lemma moving_line (x m : K) (hR : W.Equation r s) :
    let y := s + (x-r)*m
    y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) =
      (x-r) * (dy W r s*m - dx W r s + (x-r)*(W.addX r x m - r)) := by
  intro y
  unfold y dy negY dx addX
  linear_combination (W.equation_iff' r s).mp hR

private lemma graph_factor [Infinite K] (hR : W.Equation r s) (hn : dy W r s ≠ 0) :
    W.polynomial.eval (curveY W p r s) = C ((dy W r s)⁻¹ ^ 2) * (X - C r) ^ 2 * incid W p r s := by
  apply Polynomial.funext
  intro x
  simp only [Affine.polynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    curveY_value, incid_value W p r s hn]
  rw [add_mul, ← add_assoc, moving_line W r s x _ hR]
  have he : dy W r s * tangentSlope W p r s x = dx W r s + (r-x^p)*(x-r) :=
    mul_div_cancel₀ _ hn
  rw [he]
  field_simp
  ring

private lemma on_graph [Infinite K] (hΔ : W.Δ ≠ 0) (hR : W.Equation r s)
    (hn : dy W r s ≠ 0) (x : K) (hx : x = r ∨ (incid W p r s).eval x = 0) :
    W.Nonsingular x ((curveY W p r s).eval x) := by
  rw [← W.equation_iff_nonsingular_of_Δ_ne_zero hΔ, W.equation_iff']
  have hg := congrArg (eval x) (graph_factor W p r s hR hn)
  simp only [Affine.polynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hg
  rw [add_mul, ← add_assoc] at hg
  rw [hg]
  rcases hx with rfl | hx <;> simp_all only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]

private lemma point_ne_self_neg {x y : K} {h : W.Nonsingular x y}
    (hn : Point.some x y h ≠ -(Point.some x y h)) : y ≠ W.negY x y := by
  intro e
  apply hn
  rw [Point.neg_some]
  rw [Point.some.injEq]
  exact ⟨rfl,e⟩

private lemma negative_ne (F : W.Point →+ W.Point) (hf : Function.Injective F)
    (R Q : W.Point) (hR : R ≠ -R) (h : F Q = R + Q ∨ F Q = -(R + Q)) :
    R + Q ≠ -(R + Q) := by
  intro ha
  have hQ : Q = -Q := by
    apply hf
    rw [map_neg]
    rcases h with h|h
    · rw [h]; exact ha
    · rw [h, neg_neg]; exact ha.symm
  rw [neg_add, ← hQ] at ha
  exact hR (add_right_cancel ha)

private lemma slope_at (hn : dy W r s ≠ 0) (x : K) :
    let y := (curveY W p r s).eval x
    ¬(r = x ∧ s = W.negY x y) ∧ W.slope r x s y = tangentSlope W p r s x := by
  intro y
  have e : y = s + (x-r)*tangentSlope W p r s x := curveY_value W p r s x
  by_cases he : r = x
  · subst x
    have ey : y = s := by simpa only [sub_self, zero_mul, add_zero] using e
    rw [ey]
    have h : s ≠ W.negY r s := sub_ne_zero.mp hn
    refine ⟨fun a => h a.2, ?_⟩
    rw [slope_of_Y_ne rfl h]
    simp only [tangentSlope, sub_self, mul_zero, add_zero, dx, dy]
  · refine ⟨fun a => he a.1, ?_⟩
    rw [slope_of_X_ne he, e, div_eq_iff (sub_ne_zero.mpr he)]
    ring

private lemma derivative_at [CharP K p] (hn : dy W r s ≠ 0) (x : K)
    (hx : W.addX r x (tangentSlope W p r s x) = x ^ p) :
    (derivative (incid W p r s)).eval x = dy W r s *
      dy W (x^p) (W.addY r x s (tangentSlope W p r s x)) := by
  have ex : derivative (X ^ p : K[X]) = 0 := by
    rw [derivative_X_pow, CharP.cast_eq_zero K p, C_0, zero_mul]
  have el : derivative (ell W p r s) = X ^ p - C r := by
    simp only [ell, derivative_sub, derivative_mul, derivative_C, ex, derivative_X,
      sub_zero, zero_mul, mul_one, zero_add]
  simp only [incid, pow_two, derivative_sub, derivative_add, derivative_mul, derivative_C,
    ex, el, derivative_X, zero_add, add_zero, mul_one, zero_mul, eval_add, eval_sub,
    eval_mul, eval_pow, eval_X, eval_C]
  rw [addY, negAddY, hx]
  have hl : eval x (ell W p r s) = -(dy W r s * tangentSlope W p r s x) := by
    rw [tangentSlope, mul_div_cancel₀ _ hn]
    simp only [ell, eval_C, eval_mul, eval_sub, eval_X, eval_pow]
    ring
  rw [hl]
  unfold dy negY
  ring

private lemma root_sign (F : W.Point →+ W.Point)
    (hF : ∀ (x y : K) (h : W.Nonsingular x y), (F (Point.some x y h)).xRep = ![x^p,1])
    (hR : W.Nonsingular r s) (hn : dy W r s ≠ 0)
    (x : K) (hx : (incid W p r s).eval x = 0)
    (hQ : W.Nonsingular x ((curveY W p r s).eval x)) :
    let Q := Point.some x _ hQ
    let R := Point.some r s hR
    F Q = R + Q ∨ F Q = -(R + Q) := by
  intro Q R
  rw [incid_value W p r s hn] at hx
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 hn))
  obtain ⟨hxy, hs⟩ := slope_at W p r s hn x
  apply Point.eq_or_eq_neg_of_xRep_eq_xRep
  unfold Q R
  rw [hF, Point.add_some hxy, Point.xRep_some, hs, he]

private lemma distinct [CharP K p] [Infinite K] (hΔ : W.Δ ≠ 0) (F : W.Point →+ W.Point)
    (hf : Function.Injective F)
    (hF : ∀ (x y : K) (h : W.Nonsingular x y), (F (Point.some x y h)).xRep = ![x^p,1])
    (hR : W.Nonsingular r s) (h : Point.some r s hR ≠ -(Point.some r s hR))
    (x : K) (hx : (incid W p r s).eval x = 0) :
    (derivative (incid W p r s)).eval x ≠ 0 := by
  have hn : dy W r s ≠ 0 := sub_ne_zero.mpr (point_ne_self_neg W h)
  have hQ := on_graph W p r s hΔ hR.1 hn x (Or.inr hx)
  have hrs := root_sign W p r s F hF hR hn x hx hQ
  have hneg := negative_ne W F hf (Point.some _ _ hR) (Point.some _ _ hQ) h hrs
  obtain ⟨hxy, hs⟩ := slope_at W p r s hn x
  rw [Point.add_some hxy] at hneg
  have hv := point_ne_self_neg W hneg
  rw [incid_value W p r s hn] at hx
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 hn))
  rw [derivative_at W p r s hn x he]
  rw [hs, he] at hv
  exact mul_ne_zero hn (sub_ne_zero.mpr hv)

private lemma converse_slope (hn : dy W r s ≠ 0) {x y : K}
    (hR : W.Equation r s) (hQ : W.Equation x y) (hxy : ¬(r=x ∧ s=W.negY x y))
    (h : W.addX r x (W.slope r x s y) = x ^ p) :
    y = (curveY W p r s).eval x ∧ (incid W p r s).eval x = 0 := by
  let m := W.slope r x s y
  have e : y = s + (x-r) * m := by
    by_cases hr : r = x
    · have hh := Y_eq_of_Y_ne hR hQ hr (fun h => hxy ⟨hr,h⟩)
      rw [← hr, sub_self, zero_mul, add_zero]; exact hh.symm
    · have hm : m * (r-x) = s-y := (eq_div_iff (sub_ne_zero.mpr hr)).mp
        (slope_of_X_ne hr)
      linear_combination hm
  have em : m = tangentSlope W p r s x := by
    by_cases hr : r = x
    · subst x
      rw [show m = _ from slope_of_Y_ne rfl (fun e => hxy ⟨rfl,e⟩)]
      simp only [tangentSlope, dx, dy, sub_self, mul_zero, add_zero]
    · have he := (W.equation_iff' x y).mp hQ
      rw [e, moving_line W r s x m hR] at he
      have hl := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (Ne.symm hr))
      change W.addX r x m = _ at h
      rw [h] at hl
      apply (eq_div_iff hn).mpr
      linear_combination hl
  rw [curveY_value, incid_value W p r s hn, ← em, ← e]
  exact ⟨rfl, by rw [show W.addX r x m = _ from h, sub_self, mul_zero]⟩

private lemma positive_graph (F : W.Point →+ W.Point) (hf : Function.Injective F)
    (hF : ∀ (x y : K) (h : W.Nonsingular x y), (F (Point.some x y h)).xRep = ![x^p,1])
    (hR : W.Nonsingular r s) (hn : dy W r s ≠ 0)
    (Q : W.Point) (he : F Q = Point.some _ _ hR + Q) :
    ∃ x : K, (incid W p r s).eval x = 0 ∧
      ∃ hQ : W.Nonsingular x ((curveY W p r s).eval x), Point.some _ _ hQ = Q := by
  cases Q with
  | zero => rw [← Point.zero_def, map_zero, add_zero] at he; exact absurd he (by simp)
  | some x y hQ =>
    have hxy : ¬ (r=x ∧ s=W.negY x y) := by
      rintro ⟨rfl, hy⟩
      rw [Point.add_of_Y_eq rfl hy, ← map_zero F] at he
      have := hf he
      contradiction
    have hX : W.addX r x (W.slope r x s y) = x ^ p := by
      have h₀ := hF x y hQ
      rw [he, Point.add_some hxy, Point.xRep_some] at h₀
      exact congrFun h₀ 0
    obtain ⟨ey, ex⟩ := converse_slope W p r s hn hR.1 hQ.1 hxy hX
    subst y
    exact ⟨x, ex, hQ, rfl⟩

end
end PrimeFrob

namespace PrimeFrob

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private theorem trace_equation {K : Type} [Field K] [IsAlgClosed K]
    (W : Affine K) (p N : ℕ) [CharP K p] (hp : 0 < p) (hΔ : W.Δ ≠ 0)
    (F : W.Point →+ W.Point) (hf : Function.Injective F)
    (hF : ∀ (x y : K) (h : W.Nonsingular x y), (F (Point.some x y h)).xRep = ![x^p,1])
    (hfixed : Nat.card {Q : W.Point // F Q = Q} = N)
    (hbound : ∀ S : Finset W.Point, (∀ Q ∈ S, F Q = -Q) → S.card ≤ 2*p+1)
    (R : W.Point) {l : ℕ} (hl : Nat.Coprime 4 l) (ht : l • R = 0) :
    F (F R) + p • R = ((p : ℤ) + 1 - (N : ℤ)) • F R := by
  cases R with
  | zero => simp [← Point.zero_def]
  | some r s hR =>
    let R := Point.some r s hR
    have hneg : R ≠ -R := by
      intro e
      have h2 : R + R = 0 := neg_eq_iff_add_eq_zero.mp e.symm
      exact Point.some_ne_zero hR (zero_of_double hl ht h2)
    have hn : dy W r s ≠ 0 := sub_ne_zero.mpr (point_ne_self_neg W hneg)
    let P := incid W p r s
    let f := curveY W p r s
    let Q : K → W.Point := fun x =>
      if h : W.Nonsingular x (f.eval x) then Point.some _ _ h else 0
    have hm := correct_degree W p r s hp
    have hmem (x : K) (hx : x ∈ P.roots) : P.eval x = 0 := (mem_roots hm.ne_zero).mp hx
    have qx (x : K) (h : W.Nonsingular x (f.eval x)) : Q x = Point.some _ _ h := dif_pos h
    have hx (x : K) (he : x ∈ P.roots) : W.Nonsingular x (f.eval x) :=
      on_graph W p r s hΔ hR.1 hn x (Or.inr (hmem x he))
    have hQr : Q r = R := by
      have h := on_graph W p r s hΔ hR.1 hn r (Or.inl rfl)
      rw [qx r h]
      rw [Point.some.injEq]
      exact ⟨rfl, by simp [f, curveY]⟩
    have hsep : P.Separable := by
      apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K P P.derivative).mpr
      intro x
      simp only [coe_aeval_eq_eval]
      by_cases hz : P.eval x = 0
      · exact Or.inr (distinct W p r s hΔ F hf hF hR hneg x hz)
      exact Or.inl hz
    have nd := nodup_roots hsep
    let U := P.roots.toFinset
    let S := U.image Q
    have inj : Set.InjOn Q U := by
      intro x ex y ey e
      rw [qx x (hx x (Multiset.mem_toFinset.mp ex)), qx y (hx y (Multiset.mem_toFinset.mp ey)),
        Point.some.injEq] at e
      exact e.1
    have card : S.card = 2*p+2 := by
      rw [Finset.card_image_of_injOn inj, Multiset.toFinset_card_of_nodup nd,
        IsAlgClosed.card_roots_eq_natDegree]
      exact hm.natDegree_eq
    have hsum : ∑ z ∈ S, z = -(R+R) := by
      have he := graph_sum_double W f P r Q ((dy W r s)⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero hn)) hm.monic (graph_factor W p r s hR.1 hn)
        (by
          have h := on_graph W p r s hΔ hR.1 hn r (Or.inl rfl)
          exact ⟨h, qx _ h⟩) (fun x e => ⟨hx x e, qx x (hx x e)⟩)
      rw [hQr, two_nsmul] at he
      rw [Finset.sum_image inj]
      change (U.val.map Q).sum = _
      rw [show U.val = P.roots from (Multiset.toFinset_val P.roots).trans
        (Multiset.dedup_eq_self.mpr nd)]
      exact he
    have hs (z : W.Point) (hz : z ∈ S) : F z = R+z ∨ F z = -(R+z) := by
      obtain ⟨x, ex, rfl⟩ := Finset.mem_image.mp hz
      have he := Multiset.mem_toFinset.mp ex
      rw [qx x (hx x he)]
      exact root_sign W p r s F hF hR hn x (hmem x he) (hx x he)
    let test : W.Point → Prop := fun z => F z = z + R
    refine equation_of_fibres F R p N (S.filter test) (S.filter fun z => ¬ test z) hl ht
      ?_ ?_ ?_ ?_ hbound hfixed
    · intro z
      rw [Finset.mem_filter]
      refine ⟨fun he => he.2, fun he => ⟨?_, he⟩⟩
      rw [add_comm] at he
      obtain ⟨x, ex, hx', hQ⟩ := positive_graph W p r s F hf hF hR hn z he
      exact Finset.mem_image.mpr ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr ex),
        (qx x hx').trans hQ⟩
    · intro z hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      change F z ≠ z + R at he
      rw [add_comm] at he ⊢
      exact (hs z hz).resolve_left he
    · rw [Finset.card_filter_add_card_filter_not]; exact card
    · rw [Finset.sum_filter_add_sum_filter_not]; exact hsum

end PrimeFrob

open WeierstrassCurve
open scoped Classical

namespace PrimeFrob

theorem quadratic (p : ℕ) [Fact p.Prime] (hp : 7 < p) (l : ℕ) (hc : Nat.Coprime 4 l)
    (E : WeierstrassCurve (ZMod p)) (he : E.Δ ≠ 0) :
    let L := AlgebraicClosure (ZMod p)
    let F := Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)
    ∀ P : (E.baseChange L).toAffine.Point, l • P = 0 →
      F (F P) + p • P = ((p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ)) • F P := by
  intro L F P hP
  haveI : CharP L p := charP_of_injective_algebraMap' (ZMod p) p
  have hd : (E.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) L).injective).mpr he
  refine trace_equation (E.baseChange L).toAffine p (Nat.card E.toAffine.Point)
    (by omega) hd F (Affine.Point.map_injective (W' := E.toAffine) _) ?_
    (fixed_card p E) (negative_bound p E) P hc hP
  intro x y h
  change ![x ^ Fintype.card (ZMod p), (1 : L)] = _
  rw [ZMod.card]

end PrimeFrob

namespace PrimeFrob

open WeierstrassCurve
open scoped Classical

private lemma point_bound (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve (ZMod p)) :
    |(p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ)| < (p : ℤ) + 1 := by
  let j : E.toAffine.Point → Option (ZMod p × ZMod p)
    | .zero => none
    | .some x y _ => some (x,y)
  have hj : Function.Injective j := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨z,w,g⟩) he <;> simp_all only [j, Option.some.injEq,
      Prod.mk.injEq, Affine.Point.some.injEq, reduceCtorEq]
  letI : Finite E.toAffine.Point := Finite.of_injective j hj
  letI := Fintype.ofFinite E.toAffine.Point
  let S : Finset E.toAffine.Point := Finset.univ
  let U : Finset (Fin 2 → ZMod p) := Finset.univ.image (fun a : ZMod p => ![a, 1])
  have hU : U.card ≤ p := Finset.card_image_le.trans (by rw [Finset.card_univ, ZMod.card])
  have hm : Set.MapsTo (fun Q : E.toAffine.Point => Q.xRep) (S.erase 0) U := by
    intro Q hQ
    obtain ⟨hne, _⟩ := Finset.mem_erase.mp hQ
    cases Q with
    | zero => exact (hne rfl).elim
    | some x y h => exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hs : (S.erase 0).card ≤ U.card * 2 := by
    calc
      _ = ∑ v ∈ U, ((S.erase 0).filter fun Q => Q.xRep = v).card :=
        Finset.card_eq_sum_card_fiberwise hm
      _ ≤ ∑ _v ∈ U, 2 := Finset.sum_le_sum fun v _ => x_fibre_le_two (S.erase 0) v
      _ = _ := by simp
  have he := Finset.pred_card_le_card_erase (s := S) (a := 0)
  have hpos : S.card > 0 := Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩
  have hc : Nat.card E.toAffine.Point = S.card := by simp [S, Nat.card_eq_fintype_card]
  rw [hc, abs_lt]
  omega

end PrimeFrob

namespace PointDescend

open WeierstrassCurve TateNormal

private lemma scaled_coeff (x : ℚ) (d n : ℕ) (hn : n ≠ 0) (h : x.den ∣ d) :
    ∃ z : ℤ, algebraMap ℤ ℚ z = (d : ℚ) ^ n * x := by
  obtain ⟨k, hk⟩ := h.trans (dvd_pow_self d hn)
  refine ⟨(k : ℤ) * x.num, ?_⟩
  change (((k : ℤ) * x.num : ℤ) : ℚ) = _
  rw [Int.cast_mul, Int.cast_natCast, ← Nat.cast_pow, hk, Nat.cast_mul, ← x.den_mul_eq_num]
  ring

private lemma integral (X : WeierstrassCurve ℚ) :
    ∃ T : VariableChange ℚ, (T • X).IsIntegral ℤ := by
  let d := X.a₁.den * X.a₂.den * X.a₃.den * X.a₄.den * X.a₆.den
  have hn : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold d; positivity)
  let T : VariableChange ℚ := ⟨(Units.mk0 (d : ℚ) hn)⁻¹, 0, 0, 0⟩
  have ht : ((T.u⁻¹ : ℚˣ) : ℚ) = d := rfl
  have h₁ : X.a₁.den ∣ d :=
    (((dvd_mul_right X.a₁.den X.a₂.den).mul_right X.a₃.den).mul_right X.a₄.den).mul_right X.a₆.den
  have h₂ : X.a₂.den ∣ d :=
    (((dvd_mul_left X.a₂.den X.a₁.den).mul_right X.a₃.den).mul_right X.a₄.den).mul_right X.a₆.den
  have h₃ : X.a₃.den ∣ d :=
    ((dvd_mul_left X.a₃.den (X.a₁.den * X.a₂.den)).mul_right X.a₄.den).mul_right X.a₆.den
  have h₄ : X.a₄.den ∣ d :=
    (dvd_mul_left X.a₄.den (X.a₁.den * X.a₂.den * X.a₃.den)).mul_right X.a₆.den
  have h₆ : X.a₆.den ∣ d := dvd_mul_left _ _
  refine ⟨T, ?_⟩
  apply isIntegral_of_exists_lift ℤ
  all_goals
    simp only [variableChange_def, ht, show T.r = 0 from rfl, show T.s = 0 from rfl,
      show T.t = 0 from rfl, mul_zero, zero_mul, add_zero, sub_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  · simpa only [pow_one] using scaled_coeff X.a₁ d 1 one_ne_zero h₁
  · exact scaled_coeff X.a₂ d 2 (by decide) h₂
  · exact scaled_coeff X.a₃ d 3 (by decide) h₃
  · exact scaled_coeff X.a₄ d 4 (by decide) h₄
  · exact scaled_coeff X.a₆ d 6 (by decide) h₆

private lemma transfer (E D : WeierstrassCurve ℚ) (C : VariableChange ℚ)
    (h : C • E = D) (L : Type) [Field L] [NumberField L] [DecidableEq L] :
    ∃ j : (E.baseChange L).toAffine.Point →+ (D.baseChange L).toAffine.Point,
      Function.Injective j ∧ ∀ (σ : L ≃ₐ[ℚ] L) P,
      Affine.Point.map (W' := D.toAffine) σ.toAlgHom (j P) =
        j (Affine.Point.map (W' := E.toAffine) σ.toAlgHom P) := by
  let A := C.map (algebraMap ℚ L)
  let M := E.baseChange L
  have he : D.baseChange L = A • M := by
    unfold A M WeierstrassCurve.baseChange
    rw [map_variableChange, h]
  have hex : ∃ j : (E.baseChange L).toAffine.Point →+ (D.baseChange L).toAffine.Point,
      Function.Injective j ∧ ∀ (x y : L) (hx : M.toAffine.Nonsingular x y),
      ∃ hy : (D.baseChange L).toAffine.Nonsingular (ptX A x) (ptY A x y),
        j (.some x y hx) = .some _ _ hy := by
    rw [he]
    exact ⟨pointMap A M, pointMap_injective A M, fun x y hx =>
      ⟨(nonsingular_pt_iff A M x y).mpr hx, rfl⟩⟩
  obtain ⟨j, hi, hj⟩ := hex
  refine ⟨j, hi, ?_⟩
  rintro σ (_ | ⟨x,y,hx⟩)
  · change Affine.Point.map (W' := D.toAffine) σ.toAlgHom (j 0) = j 0
    rw [map_zero, map_zero]
  obtain ⟨hy,hy'⟩ := hj x y hx
  have hx' := ((E.toAffine.baseChange_nonsingular σ.toAlgHom.injective ..).mpr hx)
  obtain ⟨hy₂,hy₂'⟩ := hj (σ x) (σ y) hx'
  erw [hy', Affine.Point.map_some, Affine.Point.map_some, hy₂', Affine.Point.some.injEq]
  simp [ptX, ptY, A, VariableChange.map, Units.val_inv_eq_inv_val]

end PointDescend

namespace CycloChi

open NumberField

theorem value (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (ζ : L) (hζ : IsPrimitiveRoot ζ l) :
    ∀ (q : ℕ), q.Prime → q < l →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)),
      (hζ.autToPow ℚ (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) : ZMod l) = (q : ZMod l) := by
  let χ := (Units.coeHom (ZMod l)).comp (hζ.autToPow ℚ)
  intro q hq hlq Q hQ hQq hfin
  let σ := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
  let a := hζ.toInteger
  let π := Ideal.Quotient.mk Q
  have hnorm : Q.absNorm ≠ 1 := fun he => hQ.ne_top (Ideal.absNorm_eq_one_iff.mp he)
  have hcop : Q.absNorm.Coprime l := by
    rw [← Ideal.pow_inertiaDeg q Q]
    exact ((Nat.coprime_primes hq (Fact.out : l.Prime)).mpr hlq.ne).pow_left _
  have hπ : IsPrimitiveRoot (π a) l :=
    hζ.toInteger_isPrimitiveRoot.idealQuotient_mk hnorm hcop
  have ha : a ^ (χ σ).val = σ • a := by
    apply IsFractionRing.injective (𝓞 L) L
    rw [map_pow]
    exact hζ.autToPow_spec ℚ σ
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = q := by
    rw [← Ideal.over_def Q (Ideal.span {(q : ℤ)}),
      Nat.card_congr (Int.quotientSpanNatEquivZMod q).toEquiv, Nat.card_zmod]
  have hσ : IsArithFrobAt ℤ σ Q := IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
  have ht := hσ a
  rw [hcard] at ht
  change σ • a - a ^ q ∈ Q at ht
  have he : π (σ • a) = π (a ^ q) := Ideal.Quotient.eq.mpr ht
  apply ZMod.val_injective
  apply hπ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  change π a ^ (χ σ).val = π a ^ (q : ZMod l).val
  rw [← map_pow, ha, he, map_pow, ZMod.val_natCast]
  have hm := pow_mod_orderOf (π a) q
  rw [← hπ.eq_orderOf] at hm
  exact hm.symm

end CycloChi

namespace NoRootPower

open Polynomial
open scoped ComplexConjugate

-- The power sum of the two roots has an integral recurrence.
private def powerSum (q : ℕ) (a : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | n + 2 => a * powerSum q a (n + 1) - (q : ℤ) * powerSum q a n

private def obstruction (q : ℕ) (a : ℤ) (n : ℕ) : ℤ :=
  1 + (q : ℤ) ^ n - powerSum q a n

variable {q : ℕ} {a : ℤ} {R : Type} [CommRing R] {x y : R}

private lemma powerSum_eq (n : ℕ) (hs : x + y = (a : R)) (hp : x * y = (q : R)) :
    (powerSum q a n : R) = x ^ n + y ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [powerSum, pow_zero, pow_zero]; norm_num
  | one => rw [powerSum, pow_one, pow_one, hs]
  | more n ih ih' =>
    rw [powerSum, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      ih, ih', ← hs, ← hp, pow_add x n 2, pow_add y n 2, pow_succ x n, pow_succ y n]
    ring

private lemma obstruction_eq (n : ℕ) (hs : x + y = (a : R)) (hp : x * y = (q : R)) :
    (obstruction q a n : R) = (x ^ n - 1) * (y ^ n - 1) := by
  rw [obstruction, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_pow, Int.cast_natCast,
    powerSum_eq n hs hp, ← hp, mul_pow]
  ring

-- If x has unit norm then y = q * conj x. The real trace and q ≠ 1 force x to be real.
private lemma complex_ne_one {n : ℕ} (hq : 1 < q) (ha : |a| < (q : ℤ) + 1) (hn : 0 < n)
    {x y : ℂ} (hs : x + y = (a : ℂ)) (hp : x * y = (q : ℂ)) : x ^ n ≠ 1 := by
  intro hx
  have hu := Complex.norm_eq_one_of_pow_eq_one hx hn.ne'
  have hc : x * conj x = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  have hy : y = (q : ℂ) * conj x := by
    calc
      _ = y * (x * conj x) := by rw [hc, mul_one]
      _ = (x * y) * conj x := by ring
      _ = _ := by rw [hp]
  have h : x + (q : ℂ) * conj x = (a : ℂ) := by rw [← hy, hs]
  have h' : conj x + (q : ℂ) * x = (a : ℂ) := by
    simpa only [map_add, map_mul, map_natCast, map_intCast, starRingEnd_self_apply]
      using congrArg (starRingEnd ℂ) h
  have hq' : (q : ℂ) ≠ 1 := by exact_mod_cast hq.ne'
  have hr : conj x = x := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr hq')
    linear_combination h - h'
  have he : (a : ℂ) = ((q + 1 : ℕ) : ℂ) * x := by
    rw [← h, hr, Nat.cast_add, Nat.cast_one]
    ring
  have hlt : |(a : ℝ)| < (q : ℝ) + 1 := by exact_mod_cast ha
  apply hlt.ne
  rw [← Complex.norm_intCast, he, norm_mul, Complex.norm_natCast, hu, mul_one,
    Nat.cast_add, Nat.cast_one]

private lemma obstruction_ne_zero {n : ℕ} (hq : 1 < q) (ha : |a| < (q : ℤ) + 1)
    (hn : 0 < n) : obstruction q a n ≠ 0 := by
  let p : ℂ[X] := X ^ 2 + C (q : ℂ) - C (a : ℂ) * X
  have hd : p.degree = 2 := by unfold p; compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p (by rw [hd]; norm_num)
  let y := (a : ℂ) - x
  have hs : x + y = (a : ℂ) := by unfold y; ring
  have hp : x * y = (q : ℂ) := by
    simp only [p, IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
    unfold y
    linear_combination -hx
  have h : (obstruction q a n : ℂ) ≠ 0 := by
    rw [obstruction_eq n hs hp]
    exact mul_ne_zero (sub_ne_zero.mpr (complex_ne_one hq ha hn hs hp))
      (sub_ne_zero.mpr (complex_ne_one hq ha hn ((add_comm y x).trans hs) ((mul_comm y x).trans hp)))
  exact fun e => h (by rw [e, Int.cast_zero])

theorem bound (q : ℕ) (hq : 1 < q) (a : ℤ) (ha : |a| < (q : ℤ) + 1)
    (n : ℕ) (hn : 0 < n) :
    ∃ B : ℕ, ∀ (l : ℕ) [Fact l.Prime], B < l → ∀ x : ZMod l,
      x ^ 2 + (q : ZMod l) = (a : ZMod l) * x →
      x ^ n ≠ 1 ∧ x ^ n ≠ (q : ZMod l) ^ n := by
  have hne := obstruction_ne_zero hq ha hn
  refine ⟨max q (obstruction q a n).natAbs, ?_⟩
  intro l _ hB x hx
  have hq0 : (q : ZMod l) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_one.trans hq) ((le_max_left _ _).trans_lt hB)
      ((ZMod.natCast_eq_zero_iff q l).mp h)
  have hD : (obstruction q a n : ZMod l) ≠ 0 := by
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hne) ((le_max_right _ _).trans_lt hB)
      (Int.natCast_dvd.mp hd)
  let y := (a : ZMod l) - x
  have hs : x + y = (a : ZMod l) := by unfold y; ring
  have hp : x * y = (q : ZMod l) := by unfold y; linear_combination -hx
  rw [obstruction_eq n hs hp] at hD
  constructor
  · intro h
    exact hD (by rw [h, sub_self, zero_mul])
  · intro h
    have hy : y ^ n = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero n hq0)
      calc
        _ = x ^ n * y ^ n := by rw [h]
        _ = _ := by rw [← mul_pow, hp, mul_one]
    exact hD (by rw [hy, sub_self, mul_zero])

end NoRootPower

open NumberField WeierstrassCurve Ideal

set_option maxHeartbeats 1200000 in
private theorem excludePower : NoIsogeny.H4 := by
  intro E hd N hN
  obtain ⟨C, hC⟩ := PointDescend.integral E
  let W := (C • E).integralModel ℤ
  have hW : C • E = W.baseChange ℚ := (baseChange_integralModel_eq ℤ (C • E)).symm
  have hΔ : W.Δ ≠ 0 := by
    intro h
    have he := congrArg WeierstrassCurve.Δ hW
    rw [variableChange_Δ, WeierstrassCurve.baseChange, map_Δ, h, map_zero] at he
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hd he

  obtain ⟨q,hq₀,hq⟩ := Nat.exists_infinite_primes (W.Δ.natAbs + 8)
  letI : Fact q.Prime := ⟨hq⟩
  let V := W.map (Int.castRingHom (ZMod q))
  let a := (q : ℤ) + 1 - (Nat.card V.toAffine.Point : ℤ)
  obtain ⟨B,hB⟩ := NoRootPower.bound q hq.one_lt a (PrimeFrob.point_bound q V) N hN
  refine ⟨max (max q B) 2,?_⟩
  intro l hl hb L _ _ _ _ ζ hζ T χ hi hT hyp
  have hql : q < l := by omega
  obtain ⟨j,hj,action⟩ := PointDescend.transfer E (W.baseChange ℚ) C hW L
  let U := j.comp T
  have hu : Function.Injective U := hj.comp hi
  have hp' : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  haveI : (Ideal.span {(q : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  obtain ⟨⟨Q, hQ, hw⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) (Ideal.span {(q : ℤ)})
  haveI hf : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot (Ideal.span_singleton_eq_bot.not.mpr hp'.ne_zero) Q)
  let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
  let K := AlgebraicClosure (ZMod q)
  let F := Affine.Point.map (W' := V.toAffine) (FiniteField.frobeniusAlgHom (ZMod q) K)
  obtain ⟨hv, r, hr, fr⟩ := specialise_cyclic W hΔ L l U hu q (by omega) hql Q
  let f := r.comp U.rangeRestrict
  have he (x) : F (f x) = f (χ g * x) := by
    apply fr
    change Affine.Point.map (W' := (W.baseChange ℚ).toAffine) g.toAlgHom (j (T x)) =
      j (T (χ g * x))
    rw [action, hT]
  have hc2 : Nat.Coprime 2 l := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => (by omega : 2 ≠ l) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl.out).mp h))
  have hm : l • f 1 = 0 := by
    rw [← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]
  have law := PrimeFrob.quadratic q (by omega) l (hc2.mul_left hc2) V hv (f 1) hm
  change F (F (f 1)) + q • f 1 = a • F (f 1) at law
  rw [he, mul_one, he] at law
  have fi : Function.Injective f := hr.comp (fun _ _ h => hu (congrArg Subtype.val h))
  have hroot : χ g ^ 2 + (q : ZMod l) = (a : ZMod l) * χ g := by
    rw [pow_two, ← nsmul_one, ← zsmul_eq_mul]
    apply fi
    rw [map_add, map_nsmul, map_zsmul]
    exact law
  obtain ⟨h1,h2⟩ := hB l (by omega) (χ g) hroot
  rcases hyp with h | h
  · exact h1 (h g)
  · have heq : (hζ.autToPow ℚ g : ZMod l) = (q : ZMod l) :=
      CycloChi.value l L ζ hζ q hq hql Q hQ hw hf
    exact h2 ((h g).trans (congrArg (· ^ N) heq))

namespace ConjugateBasis

theorem build {G V : Type} [Group G] [AddCommGroup V] (l : ℕ) [Fact l.Prime]
    (a : G → V →+ V) (hone : ∀ v, a 1 v = v) (hmul : ∀ g h v, a (g * h) v = a g (a h v))
    (hc : Nat.card (AddSubgroup.torsionBy V l) = l ^ 2)
    (hirr : ∀ P : V, P ≠ 0 → l • P = 0 → ∃ g : G, ∀ n : ℕ, a g P ≠ n • P) :
    ∃ (ρ : G →* Matrix (Fin 2) (Fin 2) (ZMod l)) (T : (Fin 2 → ZMod l) →+ V),
      Function.Injective T ∧ (∀ (g : G) x, a g (T x) = T ((ρ g).mulVec x)) ∧
      (∀ W : Submodule (ZMod l) (Fin 2 → ZMod l),
        (∀ (g : G) x, x ∈ W → (ρ g).mulVec x ∈ W) → W = ⊥ ∨ W = ⊤) := by
  have hp : l.Prime := Fact.out
  let D := AddSubgroup.torsionBy V l
  change Nat.card D = l ^ 2 at hc
  letI : Finite D := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero 2 hp.ne_zero)
  letI : Module (ZMod l) D := AddSubgroup.torsionBy.zmodModule (A := V) (n := l)
  have hdim : Module.finrank (ZMod l) D = 2 := by
    apply Nat.pow_right_injective hp.two_le
    have h := Module.natCard_eq_pow_finrank (K := ZMod l) (V := D)
    rw [Nat.card_zmod] at h
    exact h.symm.trans hc
  let e : (Fin 2 → ZMod l) ≃ₗ[ZMod l] D :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, hdim])
  let T : (Fin 2 → ZMod l) →+ V := D.subtype.comp e.toLinearMap.toAddMonoidHom
  have hi : Function.Injective T := by
    intro x y h
    exact e.injective (Subtype.ext h)
  have ht (x : Fin 2 → ZMod l) : l • T x = 0 :=
    (AddSubgroup.torsionBy.nsmul_iff (n := l)).mp (e x).property
  -- Transport the action through the additive equivalence on the torsion subgroup.
  let b (g : G) : (Fin 2 → ZMod l) →+ D :=
    ((a g).comp T).codRestrict D fun x => by
      apply (AddSubgroup.torsionBy.nsmul_iff (n := l)).mpr
      change l • a g (T x) = 0
      rw [← map_nsmul, ht, map_zero]
  let M (g : G) : Matrix (Fin 2) (Fin 2) (ZMod l) :=
    LinearMap.toMatrix' ((e.symm.toLinearMap.toAddMonoidHom.comp (b g)).toZModLinearMap l)
  have hM (g : G) (x : Fin 2 → ZMod l) : a g (T x) = T ((M g).mulVec x) := by
    unfold M
    rw [LinearMap.toMatrix'_mulVec]
    change a g (T x) = D.subtype (e (e.symm (b g x)))
    rw [e.apply_symm_apply] <;> rfl
  let ρ : G →* Matrix (Fin 2) (Fin 2) (ZMod l) :=
    { toFun := M
      map_one' := by
        apply Matrix.ext_iff_mulVec.mpr
        intro x
        apply hi
        rw [← hM, hone, Matrix.one_mulVec]
      map_mul' := by
        intro g h
        apply Matrix.ext_iff_mulVec.mpr
        intro x
        apply hi
        rw [← Matrix.mulVec_mulVec, ← hM (g * h), ← hM g, ← hM h, hmul] }
  refine ⟨ρ, T, hi, hM, ?_⟩
  intro W hW
  by_cases hz : W = ⊥
  · exact Or.inl hz
  right
  by_contra htop
  -- A proper nonzero invariant subspace would be a line generated by any nonzero x in it.
  have hge : 1 ≤ Module.finrank (ZMod l) W := Submodule.one_le_finrank_iff.mpr hz
  have hlt := Submodule.finrank_lt htop
  rw [Module.finrank_pi, Fintype.card_fin] at hlt
  have hline : Module.finrank (ZMod l) W = 1 := le_antisymm (Nat.le_of_lt_succ hlt) hge
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  have hx' : T x ≠ 0 := fun h => hx0 (hi (h.trans (map_zero T).symm))
  obtain ⟨g, hg⟩ := hirr (T x) hx' (ht x)
  have hxg := hW g x hx
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hline hx hx0] at hxg
  obtain ⟨c, hcx⟩ := Submodule.mem_span_singleton.mp hxg
  apply hg c.val
  rw [hM, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod l), ZMod.natCast_zmod_val]
  exact congrArg T hcx.symm

end ConjugateBasis

open WeierstrassCurve

set_option maxHeartbeats 1100000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro E hΔ
  have atPrime : NoIsogeny.H2 := FormalLine.combine cuspAction lowerBound upperBound cyclotomic
  obtain ⟨c,hc⟩ := NoIsogeny.combine awayAction atPrime globalPower excludePower E hΔ
  refine ⟨max c 2, ?_⟩
  intro l _ hl
  obtain ⟨D,fD,nD,full⟩ := splitAll E hΔ l (by omega)
  refine ⟨D,fD,nD,?_⟩
  intro L _ _ _ _ _
  obtain ⟨hζ,hcard⟩ := full L
  let V := (E.baseChange L).toAffine.Point
  let a (g : L ≃ₐ[ℚ] L) : V →+ V := Affine.Point.map (W' := E.toAffine) g.toAlgHom
  have one (x : V) : a 1 x = x := by cases x <;> rfl
  have mul (g h : L ≃ₐ[ℚ] L) (x : V) : a (g*h) x = a g (a h x) := by cases x <;> rfl
  obtain ⟨ρ,T,hi,ht,hirr⟩ := ConjugateBasis.build l a one mul (hcard l (.inl rfl))
    (hc l (by omega) L hζ (fun j hj => hcard j (.inr hj)))
  exact ⟨hζ,ρ,T,hi,ht,hirr⟩
