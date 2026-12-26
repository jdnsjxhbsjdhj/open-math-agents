import OMAReductions.R_mo_50022_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial Encodable Primrec Filter

namespace OMA.R_mo_50022_R1_H2_R1

private def WitnessExists (a : List ℤ) : Prop :=
  ∃ exponents : Finset ℕ, exponents.Nonempty ∧ 0 ∉ exponents ∧
    polynomialOfCoefficients a ∣ 1 - ∑ n ∈ exponents, (X : Polynomial ℤ) ^ n

private def listLeading (a : List ℤ) : ℤ :=
  a.foldr (fun x lead => if lead = 0 then x else lead) 0

theorem leading_coeff_list (a : List ℤ) :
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

theorem primrec_unit : PrimrecPred UnitEnds := by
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

private theorem encode_int_nat (n : ℕ) : encode (Int.ofNat n) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  change Equiv.natSumNatEquivNat (Sum.inl n) = _
  simp

private theorem encode_int_neg (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  change Equiv.natSumNatEquivNat (Sum.inr n) = _
  simp

private theorem primrec_toNat : Primrec Int.toNat := by
  have half := nat_div.comp Primrec.id (Primrec.const 2)
  have test := Primrec.eq.comp (nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  exact ((Primrec.ite test half (Primrec.const 0)).comp Primrec.encode).of_eq fun z => by
    cases z with
    | ofNat n =>
      change (if encode (Int.ofNat n) % 2 = 0 then encode (Int.ofNat n) / 2 else 0) = n
      rw [encode_int_nat]
      split <;> omega
    | negSucc n =>
      change (if encode (Int.negSucc n) % 2 = 0 then encode (Int.negSucc n) / 2 else 0) = 0
      rw [encode_int_neg]
      split <;> omega

private theorem primrec_neg_toNat : Primrec (fun z : ℤ => (-z).toNat) := by
  have half := nat_div.comp Primrec.id (Primrec.const 2)
  have test := Primrec.eq.comp (nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  exact ((Primrec.ite test (Primrec.const 0) (Primrec.succ.comp half)).comp Primrec.encode).of_eq
    fun z => by
      cases z with
      | ofNat n =>
        change (if encode (Int.ofNat n) % 2 = 0 then 0 else encode (Int.ofNat n) / 2 + 1) =
          (-(n : ℤ)).toNat
        rw [encode_int_nat]
        split <;> omega
      | negSucc n =>
        change (if encode (Int.negSucc n) % 2 = 0 then 0 else encode (Int.negSucc n) / 2 + 1) =
          (-Int.negSucc n).toNat
        rw [encode_int_neg]
        split <;> omega

private theorem primrec_difference : Primrec₂ (fun a b : ℕ => (a : ℤ) - (b : ℤ)) := by
  apply Primrec₂.encode_iff.mp
  have twice := nat_mul.comp (Primrec.const 2) nat_sub
  refine (Primrec.ite (nat_le.comp snd fst) twice
    (Primrec.pred.comp (nat_mul.comp (Primrec.const 2) (nat_sub.comp snd fst)))).of_eq ?_
  rintro ⟨a, b⟩
  change (if b ≤ a then 2 * (a - b) else (2 * (b - a)).pred) = encode ((a : ℤ) - (b : ℤ))
  by_cases h : b ≤ a
  · have he : (a : ℤ) - (b : ℤ) = Int.ofNat (a - b) := by
      change (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ)
      omega
    rw [if_pos h, he, encode_int_nat]
  · have he : (a : ℤ) - (b : ℤ) = Int.negSucc (b - a - 1) := by omega
    rw [if_neg h, he, encode_int_neg, Nat.pred_eq_sub_one]
    omega

private theorem split_int (z : ℤ) : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega

theorem primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  refine (primrec_difference.comp
    (nat_add.comp (primrec_toNat.comp fst) (primrec_toNat.comp snd))
    (nat_add.comp (primrec_neg_toNat.comp fst) (primrec_neg_toNat.comp snd))).of_eq ?_
  rintro ⟨a, b⟩
  simp only [Int.natCast_add]
  omega

theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have ap := primrec_toNat.comp (fst : Primrec fun p : ℤ × ℤ => p.1)
  have an := primrec_neg_toNat.comp (fst : Primrec fun p : ℤ × ℤ => p.1)
  have bp := primrec_toNat.comp (snd : Primrec fun p : ℤ × ℤ => p.2)
  have bn := primrec_neg_toNat.comp (snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (primrec_difference.comp
    (nat_add.comp (nat_mul.comp ap bp) (nat_mul.comp an bn))
    (nat_add.comp (nat_mul.comp ap bn) (nat_mul.comp an bp))).of_eq ?_
  rintro ⟨a, b⟩
  simp only [Int.natCast_add, Int.natCast_mul]
  linear_combination
    ((b.toNat : ℤ) - ((-b).toNat : ℤ)) * split_int a + a * split_int b

theorem coeff_list (a : List ℤ) (k : ℕ) :
    (polynomialOfCoefficients a).coeff k = a.getD k 0 := by
  induction a generalizing k with
  | nil => simp [polynomialOfCoefficients]
  | cons x a ih =>
    change (C x + X * polynomialOfCoefficients a).coeff k = _
    cases k with
    | zero => simp
    | succ k => rw [coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih, List.getD_cons_succ]

theorem primrec_list_sum {α : Type} [Primcodable α] [Add α] [Zero α]
    (h : Primrec₂ ((· + ·) : α → α → α)) : Primrec (List.sum : List α → α) := by
  rw [show (List.sum : List α → α) = fun l => l.foldr (· + ·) 0 from rfl]
  exact list_foldr Primrec.id (Primrec.const 0) (h.comp (fst.comp snd) (snd.comp snd)).to₂

private def periodBound (d : ℕ) : ℕ := (2 * d + 1).factorial

private theorem primrec_factorial : Primrec Nat.factorial := by
  have hstep : Primrec₂ (fun i acc : ℕ => (i + 1) * acc) :=
    nat_mul.comp (Primrec.succ.comp fst) snd
  apply (Primrec.nat_rec₁ 1 hstep).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa [Nat.factorial_succ] using congrArg (fun v => (n + 1) * v) ih

private theorem primrec_periodBound : Primrec periodBound :=
  primrec_factorial.comp (Primrec.succ.comp (nat_mul.comp (Primrec.const 2) Primrec.id))

private theorem eval_one (a : List ℤ) : (polynomialOfCoefficients a).eval 1 = a.sum := by
  induction a with
  | nil => simp [polynomialOfCoefficients]
  | cons x a ih =>
    change (C x + X * polynomialOfCoefficients a).eval 1 = _
    simp [ih]

private theorem degree_le_length (a : List ℤ) :
    (polynomialOfCoefficients a).natDegree ≤ a.length := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_list, List.getD_eq_default _ _ hk.le]

private theorem witness_singleton {a : List ℤ} (ha : a.sum = 0) (h : WitnessExists a) :
    ∃ n : ℕ, 0 < n ∧ polynomialOfCoefficients a ∣ 1 - X ^ n := by
  obtain ⟨s, _, hz, q, hq⟩ := h
  have he := congrArg (fun p : Polynomial ℤ => p.eval 1) hq
  change (1 - ∑ i ∈ s, (X : Polynomial ℤ) ^ i).eval 1 =
    (polynomialOfCoefficients a * q).eval 1 at he
  have hsum : (∑ i ∈ s, (X : Polynomial ℤ) ^ i).eval 1 = (s.card : ℤ) := by
    rw [eval_finsetSum]
    simp
  rw [eval_sub, Polynomial.eval_one, hsum, eval_mul, eval_one, ha, zero_mul] at he
  have hc : s.card = 1 := by omega
  obtain ⟨n, rfl⟩ := Finset.card_eq_one.mp hc
  refine ⟨n, Nat.pos_of_ne_zero (fun e => hz (by simp [e])), ⟨q, ?_⟩⟩
  simpa using hq

private theorem has_root_above_one {p : Polynomial ℝ}
    (hp : 0 < p.leadingCoeff) (hneg : p.eval 1 < 0) : ∃ r : ℝ, 1 < r ∧ IsRoot p r := by
  have hdeg : 0 < p.degree := by
    by_contra! hd
    have he := eq_C_of_degree_le_zero hd
    rw [he, leadingCoeff_C] at hp
    rw [he, eval_C] at hneg
    exact (not_lt_of_ge hp.le) hneg
  have ht := p.tendsto_atTop_of_leadingCoeff_nonneg hdeg hp.le
  have h := (isPreconnected_Ici (a := (1 : ℝ))).intermediate_value_Ici
    (Set.mem_Ici.mpr (le_rfl : (1 : ℝ) ≤ 1))
    (Filter.le_principal_iff.mpr (Filter.eventually_ge_atTop (1 : ℝ)))
    p.continuous.continuousOn ht
  obtain ⟨r, hr, hz⟩ := h (Set.mem_Ici.mpr hneg.le)
  refine ⟨r, lt_of_le_of_ne hr ?_, hz⟩
  intro he
  exact hneg.ne (he.symm ▸ hz)

private theorem no_large_root {p : Polynomial ℤ} {r : ℝ} (hr : 1 < r)
    (hroot : (p.map (Int.castRingHom ℝ)).IsRoot r) {s : Finset ℕ}
    (hs : s.Nonempty) (hz : 0 ∉ s) :
    ¬ p ∣ 1 - ∑ n ∈ s, X ^ n := by
  intro hd
  have hm := Polynomial.map_dvd (Int.castRingHom ℝ) hd
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_pow,
    map_X] at hm
  have hq := hroot.dvd hm
  change (1 - ∑ n ∈ s, (X : Polynomial ℝ) ^ n).eval r = 0 at hq
  simp only [eval_sub, Polynomial.eval_one, eval_finsetSum, eval_pow, eval_X] at hq
  obtain ⟨n, hn⟩ := hs
  have hn0 : n ≠ 0 := fun he => hz (he ▸ hn)
  have hle : r ^ n ≤ ∑ j ∈ s, r ^ j :=
    Finset.single_le_sum (fun j _ => pow_nonneg (by linarith : 0 ≤ r) j) hn
  have hlt := one_lt_pow₀ hr hn0
  linarith

private theorem opposite_sign_no_witness {a : List ℤ}
    (h : a.sum * listLeading a < 0) : ¬ WitnessExists a := by
  let p := (polynomialOfCoefficients a).map (Int.castRingHom ℝ)
  have hv : p.eval 1 = (a.sum : ℝ) := by
    have he := eval_map_apply (p := polynomialOfCoefficients a) (Int.castRingHom ℝ) (1 : ℤ)
    rw [map_one, eval_one] at he
    exact he
  have hl : p.leadingCoeff = (listLeading a : ℝ) := by
    simp [p, leadingCoeff_map_of_injective (f := Int.castRingHom ℝ) Int.cast_injective,
      leading_coeff_list]
  have hop : p.eval 1 * p.leadingCoeff < 0 := by
    rw [hv, hl]
    exact_mod_cast h
  have hex : ∃ r : ℝ, 1 < r ∧ IsRoot p r := by
    rcases mul_neg_iff.mp hop with ⟨hv', hl'⟩ | ⟨hv', hl'⟩
    · obtain ⟨r, hr, hz⟩ := has_root_above_one (p := -p) (by simpa using hl') (by simpa using hv')
      exact ⟨r, hr, by simpa [IsRoot] using hz⟩
    · exact has_root_above_one hl' hv'
  obtain ⟨r, hr, hz⟩ := hex
  rintro ⟨s, hne, hzero, hd⟩
  exact no_large_root hr hz hne hzero hd

private def OppositeSign (a : List ℤ) : Prop := a.sum * listLeading a < 0

private instance (a : List ℤ) : Decidable (OppositeSign a) := by
  unfold OppositeSign
  infer_instance

private theorem primrec_opposite : PrimrecPred OppositeSign := by
  have hl : Primrec listLeading :=
    list_foldr Primrec.id (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp (snd.comp snd) (Primrec.const 0))
        (fst.comp snd) (snd.comp snd)).to₂
  have hm := primrec_int_mul.comp (primrec_list_sum primrec_int_add) hl
  refine (nat_lt.comp (Primrec.const 0) (primrec_neg_toNat.comp hm)).of_eq ?_
  intro a
  unfold OppositeSign
  omega

-- A single bound for all binomial multiples of a polynomial of a given degree.
def H1 : Prop :=
  ∀ (p : Polynomial ℤ) (n d : ℕ), 0 < n → p.natDegree ≤ d →
    p ∣ 1 - X ^ n → p ∣ 1 - X ^ periodBound d

-- A nonzero remainder certifies failure of divisibility by a unit-ended polynomial.
def H2 : Prop :=
  REPred (fun x : List ℤ × ℕ => UnitEnds x.1 ∧
    ¬ polynomialOfCoefficients x.1 ∣ 1 - X ^ x.2)

-- The remaining inputs have nonzero value at one and no sign change forced at infinity.
def H3 : Prop :=
  REPred (fun a : List ℤ => UnitEnds a ∧ a.sum ≠ 0 ∧ ¬ OppositeSign a ∧ ¬ WitnessExists a)

theorem main : H1 → H2 → H3 → OMA.R_mo_50022_R1.H2 := by
  intro hb hbin hother
  change REPred (fun a => UnitEnds a ∧ ¬ WitnessExists a)
  have hs : PrimrecPred (fun a : List ℤ => a.sum = 0) :=
    Primrec.eq.comp (primrec_list_sum primrec_int_add) (Primrec.const 0)
  have hpair : Primrec (fun a : List ℤ => (a, periodBound a.length)) :=
    Primrec.id.pair (primrec_periodBound.comp list_length)
  have hsign := Partrec.cond primrec_opposite.decide.to_comp
    primrec_unit.computablePred.to_re hother
  have hpart := Partrec.cond hs.decide.to_comp (Partrec.comp hbin hpair.to_comp) hsign
  refine hpart.dom_re.of_eq fun a => ?_
  by_cases h : a.sum = 0
  · have he : WitnessExists a ↔
        polynomialOfCoefficients a ∣ 1 - X ^ periodBound a.length := by
      constructor
      · intro hw
        obtain ⟨n, hn, hd⟩ := witness_singleton h hw
        exact hb _ _ _ hn (degree_le_length _) hd
      · intro hd
        refine ⟨{periodBound a.length}, Finset.singleton_nonempty _, ?_, ?_⟩
        · simpa [periodBound] using (Nat.factorial_ne_zero (2 * a.length + 1)).symm
        · simpa using hd
    simp [h, Part.assert, he]
  · by_cases ho : OppositeSign a
    · simp [h, ho, Part.assert, opposite_sign_no_witness ho]
    · simp [h, ho, Part.assert]

end OMA.R_mo_50022_R1_H2_R1
