import OMAStatements.S_mo_261335
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

-- Credit: @pankajarm

open OMA.S_mo_261335

namespace OMA.P_mo_261335

open Finset Filter Polynomial

abbrev Index (m : ℕ) := (Σ i : Fin (m / 2 + 1), Fin (m + 1 - 2 * i.val)) × Fin (m + 1)

def good (m : ℕ) (v : Exponent) : Prop := ∀ c, allowed m c v

lemma good_iff (m : ℕ) (v : Exponent) :
    good m v ↔ 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2 ∧
      2 * v.1 + v.2.1 ≤ (m : ℤ) ∧ v.2.2 ≤ (m : ℤ) := by
  constructor
  · intro hv
    have ⟨hx, hy, hz⟩ := hv (false, false, false)
    have ⟨_, hxy, hzm⟩ := hv (true, true, true)
    exact ⟨hx, hy, hz, hxy, hzm⟩
  · rintro ⟨hx, hy, hz, hxy, hzm⟩ ⟨a, b, c⟩
    have hxm : v.1 ≤ (m : ℤ) := by omega
    cases a <;> cases b <;> cases c <;> simp [allowed, hx, hy, hz, hxm, hxy, hzm]

def exponent {m : ℕ} (i : Index m) : Exponent := (i.1.1.val, i.1.2.val, i.2.val)

lemma good_exponent {m : ℕ} (i : Index m) : good m (exponent i) := by
  apply (good_iff _ _).2
  have hx := i.1.1.isLt
  have hy := i.1.2.isLt
  have hz := i.2.isLt
  simp only [exponent]
  omega

def index {m : ℕ} (v : Exponent) (hv : good m v) : Index m := by
  have hw := (good_iff _ _).1 hv
  have hx := hw.1
  have hy := hw.2.1
  have hz := hw.2.2.1
  have hxy := hw.2.2.2.1
  have hzm := hw.2.2.2.2
  refine (⟨⟨v.1.toNat, by omega⟩, ⟨v.2.1.toNat, ?_⟩⟩, ⟨v.2.2.toNat, by omega⟩)
  change v.2.1.toNat < m + 1 - 2 * v.1.toNat
  omega

lemma exponent_index {m : ℕ} (v : Exponent) (hv : good m v) :
    exponent (index v hv) = v := by
  obtain ⟨hx, hy, hz, _, _⟩ := (good_iff _ _).1 hv
  exact Prod.ext (Int.toNat_of_nonneg hx)
    (Prod.ext (Int.toNat_of_nonneg hy) (Int.toNat_of_nonneg hz))

lemma index_exponent {m : ℕ} (i : Index m) :
    index (exponent i) (good_exponent i) = i := by
  rcases i with ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ⟨z, hz⟩⟩
  rfl

noncomputable def coordinates (K : Type) [Field K] (m : ℕ) :
    sections K m ≃ₗ[K] (Index m → K) := by
  classical
  refine
    { toFun := fun f i => f.val (false, false, false) (exponent i)
      invFun := fun g => ⟨fun _ v => if hv : good m v then g (index v hv) else 0, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · refine ⟨?_, fun _ _ _ => rfl⟩
    intro c v hc
    exact dif_neg (fun hv => hc (hv c))
  · intro f
    have hf := f.property
    change (∀ c v, ¬ allowed m c v → f.val c v = 0) ∧
      (∀ c d v, f.val c v = f.val d v) at hf
    apply Subtype.ext
    funext c v
    change (if hv : good m v then f.val (false, false, false) (exponent (index v hv)) else 0)
      = f.val c v
    split_ifs with hv
    · rw [exponent_index]
      exact hf.2 _ _ _
    · obtain ⟨d, hd⟩ := not_forall.mp hv
      exact ((hf.2 c d v).trans (hf.1 d v hd)).symm
  · intro g
    funext i
    change (if hv : good m (exponent i) then g (index (exponent i) hv) else 0) = g i
    rw [dif_pos (good_exponent i), index_exponent]

lemma count (K : Type) [Field K] (m : ℕ) :
    4 * h K m = ((m + 2)^2 - m % 2) * (m + 1) := by
  have hsum : (∑ i ∈ range (m / 2 + 1), (m + 1 - 2 * i)) =
      (m / 2 + 1) * (m + 1 - m / 2) := by
    rw [sum_tsub_distrib _ (f := fun _ => m + 1) (g := fun i => 2 * i) (by
      intro i hi
      have := mem_range.mp hi
      omega)]
    rw [← mul_sum, mul_comm 2, sum_range_id_mul_two]
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.add_sub_cancel]
    rw [Nat.mul_sub_left_distrib]
    rfl
  unfold h
  rw [(coordinates K m).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp only [Index, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => m + 1 - 2 * i), hsum, ← mul_assoc]
  congr 1
  set q := m / 2
  apply Nat.eq_sub_of_add_eq
  obtain hr | hr : m % 2 = 0 ∨ m % 2 = 1 := by omega
  · have hm : m = 2 * q := by omega
    have hd : m + 1 - q = q + 1 := by omega
    rw [hr, hd, hm]
    ring
  · have hm : m = 2 * q + 1 := by omega
    have hd : m + 1 - q = q + 2 := by omega
    rw [hr, hd, hm]
    ring

lemma unbounded (K : Type) [Field K] (P : Polynomial ℝ) (B : ℝ) :
    ∃ m : ℕ, B < |(h K m : ℝ) - P.eval (m : ℝ)| := by
  let Q : Polynomial ℝ := (X + C 2)^2 * (X + C 1) - C 4 * P
  have he (m : ℕ) : Q.eval (m : ℝ) - (↑(m % 2) : ℝ) * (↑m + 1) =
      4 * ((h K m : ℝ) - P.eval (m : ℝ)) := by
    have hc := congrArg (fun n : ℕ => (n : ℝ)) (count K m)
    have hle : m % 2 ≤ (m + 2)^2 :=
      (show m % 2 ≤ 1 by omega).trans (Nat.pow_pos (by omega))
    change (↑(4 * h K m : ℕ) : ℝ) = (↑(((m + 2)^2 - m % 2) * (m + 1) : ℕ) : ℝ) at hc
    push_cast [Nat.cast_sub hle] at hc
    simp [Q]
    linear_combination -hc
  by_contra! hb
  have ha (m : ℕ) : |Q.eval (m : ℝ) - (↑(m % 2) : ℝ) * (↑m + 1)| ≤ 4 * B := by
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    gcongr
    exact hb m
  have hdeg : Q.degree ≤ 0 := by
    by_contra! hp
    obtain ⟨x, hx⟩ := eventually_atTop.1 ((Q.abs_tendsto_atTop hp).eventually_gt_atTop (4 * B))
    obtain ⟨n, hn⟩ := exists_nat_gt x
    have ha' := ha (2 * n)
    have hmod : (2 * n) % 2 = 0 := by omega
    simp only [hmod, Nat.cast_zero, zero_mul, sub_zero] at ha'
    apply (not_lt_of_ge ha') (hx _ ?_)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hC : Q = C (Q.coeff 0) := eq_C_of_degree_le_zero hdeg
  obtain ⟨n, hn⟩ := exists_nat_gt (Q.coeff 0 + 4 * B)
  have hu := ha (2 * n + 1)
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  rw [hmod, hC] at hu
  simp only [eval_C, Nat.cast_one, one_mul] at hu
  have hl := neg_abs_le (Q.coeff 0 - (↑(2 * n + 1 : ℕ) + 1))
  push_cast at hu hl
  linarith [Nat.cast_nonneg (α := ℝ) n]

end OMA.P_mo_261335

theorem OMA.solution : type_of% @OMA.S_mo_261335.main := by
  intro K _
  exact ⟨OMA.P_mo_261335.count K, OMA.P_mo_261335.unbounded K⟩
