import OMAStatements.S_mo_50022
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_50022 Polynomial

namespace OMA.R_mo_50022_R1

private def WitnessExists (a : List ℤ) : Prop :=
  ∃ exponents : Finset ℕ, exponents.Nonempty ∧ 0 ∉ exponents ∧
    polynomialOfCoefficients a ∣ 1 - ∑ n ∈ exponents, (X : Polynomial ℤ) ^ n

private def listLeading (a : List ℤ) : ℤ :=
  a.foldr (fun x lead => if lead = 0 then x else lead) 0

private theorem leading_coeff_list (a : List ℤ) :
    (polynomialOfCoefficients a).leadingCoeff = listLeading a := by
  induction a with
  | nil => simp [polynomialOfCoefficients, listLeading]
  | cons x a ih =>
    change (C x + X * polynomialOfCoefficients a).leadingCoeff =
      (if listLeading a = 0 then x else listLeading a)
    by_cases h : polynomialOfCoefficients a = 0
    · rw [← ih, h, leadingCoeff_zero, if_pos rfl, mul_zero, add_zero, leadingCoeff_C]
    · have hn : (polynomialOfCoefficients a).leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp h
      have hd : (C x).degree < (X * polynomialOfCoefficients a).degree := by
        have hbase : (0 : WithBot ℕ) ≤ (polynomialOfCoefficients a).degree := by
          rw [degree_eq_natDegree h]
          exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
        rw [mul_comm]
        exact (degree_C_le.trans hbase).trans_lt (degree_lt_degree_mul_X h)
      rw [← ih, if_neg hn, leadingCoeff_add_of_degree_lt hd, leadingCoeff_mul, leadingCoeff_X, one_mul]

private def unitSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private instance (x : ℤ) : Decidable (unitSign x) := by
  unfold unitSign
  infer_instance

private def UnitEnds (a : List ℤ) : Prop := unitSign (a.getD 0 0) ∧ unitSign (listLeading a)

private instance (a : List ℤ) : Decidable (UnitEnds a) := by
  unfold UnitEnds
  infer_instance

private theorem witness_leading (s : Finset ℕ) (hn : s.Nonempty) (hz : 0 ∉ s) :
    (1 - ∑ n ∈ s, (X : Polynomial ℤ) ^ n).leadingCoeff = -1 := by
  let q : Polynomial ℤ := 1 - ∑ n ∈ s, X ^ n
  let m := s.max' hn
  have hm : m ∈ s := s.max'_mem hn
  have hm0 : m ≠ 0 := fun h => hz (h ▸ hm)
  have hc (k : ℕ) :
      q.coeff k = (if k = 0 then 1 else 0) - (if k ∈ s then 1 else 0) := by
    simp [q, coeff_sub, coeff_one, finsetSum_coeff, coeff_X_pow]
  have hcm : q.coeff m = -1 := by simp [hc, hm, hm0]
  have hdeg : q.natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [hcm]; decide)
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    have hks : k ∉ s := fun h => (not_le_of_gt hk) (Finset.le_max' s k h)
    simp [hc, hks, show k ≠ 0 by omega]
  exact (show q.leadingCoeff = -1 by rw [leadingCoeff, hdeg, hcm])

private theorem witness_unit_ends {a : List ℤ} (h : WitnessExists a) :
    UnitEnds a := by
  obtain ⟨s, hne, hs, q, hq⟩ := h
  have hzero : (polynomialOfCoefficients a).coeff 0 = a.getD 0 0 := by
    cases a <;> simp [polynomialOfCoefficients]
  have hq0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) hq
  change (1 - ∑ n ∈ s, (X : Polynomial ℤ) ^ n).coeff 0 = _ at hq0
  have hsum : (∑ n ∈ s, (X : Polynomial ℤ) ^ n).coeff 0 = 0 := by
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro n hn
    have hne : (0 : ℕ) ≠ n := fun e => hs (e ▸ hn)
    simp [coeff_X_pow, hne]
  rw [coeff_sub, coeff_one_zero, hsum, sub_zero, mul_coeff_zero, hzero] at hq0
  have hu : IsUnit (a.getD 0 0) := isUnit_iff_dvd_one.mpr ⟨_, hq0⟩
  have hl := witness_leading s hne hs
  rw [hq, leadingCoeff_mul, leading_coeff_list] at hl
  have huv : IsUnit (listLeading a) := by
    apply isUnit_iff_dvd_one.mpr
    refine ⟨-q.leadingCoeff, ?_⟩
    rw [mul_neg, hl, neg_neg]
  exact ⟨(abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (Int.isUnit_iff_abs_eq.mp hu),
    (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (Int.isUnit_iff_abs_eq.mp huv)⟩

private theorem primrec_unit : PrimrecPred UnitEnds := by
  open Primrec in
  have h := (list_getD (0 : ℤ)).comp Primrec.id (Primrec.const 0)
  have hs : PrimrecPred unitSign :=
    (Primrec.eq.comp Primrec.id (Primrec.const 1)).or
      (Primrec.eq.comp Primrec.id (Primrec.const (-1)))
  have hl : Primrec listLeading := by
    open Primrec in
    exact list_foldr Primrec.id (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp (snd.comp snd) (Primrec.const 0))
        (fst.comp snd) (snd.comp snd)).to₂
  exact (hs.comp h).and (hs.comp hl)

def H1 : Prop :=
  REPred (fun a : List ℤ =>
    ∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧
      polynomialOfCoefficients a ∣ 1 - ∑ n ∈ s, (X : Polynomial ℤ) ^ n)

def H2 : Prop :=
  REPred (fun a : List ℤ =>
    let lead := a.foldr (fun x lead => if lead = 0 then x else lead) 0
    ((a.getD 0 0 = 1 ∨ a.getD 0 0 = -1) ∧ (lead = 1 ∨ lead = -1)) ∧
    ¬ ∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧
      polynomialOfCoefficients a ∣ 1 - ∑ n ∈ s, (X : Polynomial ℤ) ^ n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_50022.main := by
  intro hYes hNo
  change REPred WitnessExists at hYes
  change REPred (fun a => UnitEnds a ∧ ¬ WitnessExists a) at hNo
  have hp := Partrec.cond primrec_unit.decide.to_comp hNo (Decidable.Partrec.const' (Part.some ()))
  have hn : REPred (fun a => ¬ WitnessExists a) := by
    refine hp.dom_re.of_eq fun a => ?_
    by_cases h : UnitEnds a
    · simp [h, Part.assert]
    · simp [h, witness_unit_ends.mt h]
  exact ComputablePred.computable_iff_re_compl_re'.2 ⟨hYes, hn⟩

end OMA.R_mo_50022_R1
