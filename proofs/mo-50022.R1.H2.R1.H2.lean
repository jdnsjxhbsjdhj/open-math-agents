import OMAReductions.R_mo_50022_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 OMA.R_mo_50022_R1_H2_R1 Polynomial Encodable Primrec

namespace OMA.P_mo_50022_R1_H2_R1_H2

private theorem list_surj (p : Polynomial ℤ) : ∃ a, polynomialOfCoefficients a = p := by
  refine ⟨List.ofFn (n := p.natDegree + 1) (fun i => p.coeff i), ?_⟩
  ext k
  rw [coeff_list, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private def productCoeff (a b : List ℤ) (k : ℕ) : ℤ :=
  ((List.range (k + 1)).map (fun i => a.getD i 0 * b.getD (k - i) 0)).sum

private theorem sum_range_list (f : ℕ → ℤ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem coeff_product (a b : List ℤ) (k : ℕ) :
    (polynomialOfCoefficients a * polynomialOfCoefficients b).coeff k = productCoeff a b k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, productCoeff, sum_range_list]
  simp only [coeff_list]

private theorem primrec_product_coeff :
    Primrec₂ (fun (ab : List ℤ × List ℤ) (k : ℕ) => productCoeff ab.1 ab.2 k) := by
  apply (primrec_list_sum primrec_int_add).comp
  apply list_map (list_range.comp (Primrec.succ.comp snd))
  exact (primrec_int_mul.comp
    ((list_getD 0).comp (fst.comp (fst.comp fst)) snd)
    ((list_getD 0).comp (snd.comp (fst.comp fst)) (nat_sub.comp (snd.comp fst) snd))).to₂

private def UnitEnds (a : List ℤ) : Prop :=
  let lead := a.foldr (fun x lead => if lead = 0 then x else lead) 0
  (a.getD 0 0 = 1 ∨ a.getD 0 0 = -1) ∧ (lead = 1 ∨ lead = -1)

private instance (a : List ℤ) : Decidable (UnitEnds a) := by
  unfold UnitEnds
  infer_instance

private abbrev Input := List ℤ × ℕ

-- Quotient, remainder, an index in the divisor, and an index in the remainder.
private abbrev Certificate := List ℤ × List ℤ × ℕ × ℕ

private def binomialCoeff (n k : ℕ) : ℤ :=
  (if k = 0 then 1 else 0) + (if k = n then -1 else 0)

private theorem coeff_binomial (n k : ℕ) :
    (1 - (X : Polynomial ℤ) ^ n).coeff k = binomialCoeff n k := by
  rw [coeff_sub, coeff_one, coeff_X_pow]
  by_cases h : k = n <;> simp [binomialCoeff, h, sub_eq_add_neg]

private def remainderCert (a : Input) (w : Certificate) : Prop :=
  w.2.1.length ≤ w.2.2.1 ∧ a.1.getD w.2.2.1 0 ≠ 0 ∧ w.2.1.getD w.2.2.2 0 ≠ 0 ∧
    ∀ k ∈ List.range (a.1.length + w.1.length + w.2.1.length + a.2 + 1),
      productCoeff a.1 w.1 k + w.2.1.getD k 0 = binomialCoeff a.2 k

private theorem cert_eq (a : Input) (w : Certificate) (hw : remainderCert a w) :
    1 - (X : Polynomial ℤ) ^ a.2 =
      polynomialOfCoefficients a.1 * polynomialOfCoefficients w.1 +
        polynomialOfCoefficients w.2.1 := by
  ext k
  rw [coeff_add, coeff_binomial, coeff_product, coeff_list]
  by_cases hk : k < a.1.length + w.1.length + w.2.1.length + a.2 + 1
  · exact (hw.2.2.2 k (List.mem_range.mpr hk)).symm
  · have hzero : k ≠ 0 := by omega
    have hn : k ≠ a.2 := by omega
    rw [binomialCoeff, if_neg hzero, if_neg hn, List.getD_eq_default _ _ (by omega : w.2.1.length ≤ k)]
    simp only [add_zero, productCoeff, sum_range_list]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    by_cases ha : i < a.1.length
    · rw [List.getD_eq_default _ _ (by omega : w.1.length ≤ k - i), mul_zero]
    · rw [List.getD_eq_default _ _ (by omega : a.1.length ≤ i), zero_mul]

private theorem cert_not_dvd (a : Input) (w : Certificate) (hw : remainderCert a w) :
    ¬ polynomialOfCoefficients a.1 ∣ 1 - X ^ a.2 := by
  intro h
  have hr : polynomialOfCoefficients w.2.1 ≠ 0 := by
    intro hz
    exact hw.2.2.1 (by rw [← coeff_list, hz, coeff_zero])
  have hdvd : polynomialOfCoefficients a.1 ∣ polynomialOfCoefficients w.2.1 := by
    rw [cert_eq a w hw] at h
    exact (dvd_add_right (dvd_mul_right _ _)).mp h
  have hle := (le_natDegree_of_ne_zero (by rw [coeff_list]; exact hw.2.1)).trans
    (natDegree_le_of_dvd hdvd hr)
  have hlen : (polynomialOfCoefficients w.2.1).natDegree < w.2.1.length := by
    by_contra! hout
    exact (mt leadingCoeff_eq_zero.mp hr)
      (by rw [leadingCoeff, coeff_list, List.getD_eq_default _ _ hout])
  exact (not_le_of_gt hlen) (hw.1.trans hle)

private theorem cert_complete (a : Input) (hu : UnitEnds a.1)
    (h : ¬ polynomialOfCoefficients a.1 ∣ 1 - X ^ a.2) : ∃ w, remainderCert a w := by
  let p := polynomialOfCoefficients a.1
  let f : Polynomial ℤ := 1 - X ^ a.2
  have hm : p.Monic ∨ (-p).Monic := by
    rcases hu.2 with hpos | hneg
    · exact Or.inl ((leading_coeff_list a.1).trans hpos)
    · have hlead : p.leadingCoeff = -1 := (leading_coeff_list a.1).trans hneg
      exact Or.inr (by rw [Monic, leadingCoeff_neg, hlead]; norm_num)
  have divRem (m : Polynomial ℤ) (hm : m.Monic) (hn : ¬ m ∣ f) :
      ∃ q r : Polynomial ℤ, r ≠ 0 ∧ r.natDegree < m.natDegree ∧ f = m * q + r := by
    have hr : f %ₘ m ≠ 0 := fun hz => hn ((modByMonic_eq_zero_iff_dvd hm).mp hz)
    refine ⟨f /ₘ m, f %ₘ m, hr, ?_, ?_⟩
    · have hlt := degree_modByMonic_lt f hm
      rw [degree_eq_natDegree hr, degree_eq_natDegree hm.ne_zero] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    · simpa [add_comm] using (modByMonic_add_div f m).symm
  have hex : ∃ q r : Polynomial ℤ, r ≠ 0 ∧ r.natDegree < p.natDegree ∧ f = p * q + r := by
    rcases hm with hm | hm
    · exact divRem p hm h
    · have hn : ¬ (-p) ∣ f := by simpa using h
      obtain ⟨q, r, hr, hdeg, heq⟩ := divRem (-p) hm hn
      exact ⟨-q, r, hr, by simpa using hdeg, by simpa using heq⟩
  obtain ⟨q, r, hr, hdeg, heq⟩ := hex
  obtain ⟨b, rfl⟩ := list_surj q
  let c := List.ofFn (n := r.natDegree + 1) (fun i => r.coeff i)
  have hc : polynomialOfCoefficients c = r := by
    ext k
    rw [coeff_list, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hp : p ≠ 0 := by
    intro hz
    simp [hz] at hdeg
  refine ⟨(b, c, p.natDegree, r.natDegree), ?_, ?_, ?_, ?_⟩
  · simpa [c] using hdeg
  · rw [← coeff_list]
    exact mt leadingCoeff_eq_zero.mp hp
  · rw [← coeff_list, hc]
    exact mt leadingCoeff_eq_zero.mp hr
  · intro k _
    have hk := congrArg (fun t : Polynomial ℤ => t.coeff k) heq
    change (1 - (X : Polynomial ℤ) ^ a.2).coeff k =
      (polynomialOfCoefficients a.1 * polynomialOfCoefficients b + r).coeff k at hk
    rwa [coeff_binomial, ← hc, coeff_add, coeff_product, coeff_list, eq_comm] at hk

private theorem primrec_binomialCoeff : Primrec₂ binomialCoeff :=
  primrec_int_add.comp
    (Primrec.ite (Primrec.eq.comp snd (Primrec.const 0)) (Primrec.const 1) (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp snd fst) (Primrec.const (-1)) (Primrec.const 0))

private instance (a : Input) (w : Certificate) : Decidable (remainderCert a w) := by
  unfold remainderCert
  infer_instance

private theorem primrec_cert : PrimrecRel remainderCert := by
  let T := Input × Certificate
  have ha : Primrec (fun x : T => x.1.1) := fst.comp fst
  have hn : Primrec (fun x : T => x.1.2) := snd.comp fst
  have hb : Primrec (fun x : T => x.2.1) := fst.comp snd
  have hc : Primrec (fun x : T => x.2.2.1) := fst.comp (snd.comp snd)
  have hi : Primrec (fun x : T => x.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hj : Primrec (fun x : T => x.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hl := nat_le.comp (list_length.comp hc) hi
  have hna := (Primrec.eq.comp ((list_getD 0).comp ha hi) (Primrec.const 0)).not
  have hnc := (Primrec.eq.comp ((list_getD 0).comp hc hj) (Primrec.const 0)).not
  have hrel : PrimrecRel (fun (k : ℕ) (x : T) =>
      productCoeff x.1.1 x.2.1 k + x.2.2.1.getD k 0 = binomialCoeff x.1.2 k) := by
    exact Primrec.eq.comp
      (primrec_int_add.comp
        (primrec_product_coeff.comp ((ha.pair hb).comp snd) fst)
        ((list_getD 0).comp (hc.comp snd) fst))
      (primrec_binomialCoeff.comp (hn.comp snd) fst)
  have hlen := Primrec.succ.comp (nat_add.comp
    (nat_add.comp (nat_add.comp (list_length.comp ha) (list_length.comp hb))
      (list_length.comp hc)) hn)
  exact hl.and (hna.and (hnc.and (hrel.forall_mem_list.comp (list_range.comp hlen) Primrec.id)))

private theorem re_exists_cert : REPred (fun a => UnitEnds a.1 ∧ ∃ w, remainderCert a w) := by
  let test : Input → ℕ → Bool := fun a k =>
    Option.casesOn (decode (α := Certificate) k) false (fun w => decide (remainderCert a w))
  have hp : Primrec₂ test :=
    option_casesOn (Primrec.decode.comp snd) (Primrec.const false)
      (primrec_cert.decide.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)
  have hsearch : Partrec (fun a => Nat.rfind fun k => Part.some (test a k)) :=
    Partrec.rfind hp.to_comp.partrec.to₂
  have hr : REPred (fun a => ∃ w, remainderCert a w) := by
    apply hsearch.dom_re.of_eq
    intro a
    constructor
    · intro h
      obtain ⟨k, hk, _⟩ := Nat.rfind_dom.mp h
      have ht : true = test a k := Part.mem_some_iff.mp hk
      change true = Option.casesOn (decode (α := Certificate) k) false
        (fun w => decide (remainderCert a w)) at ht
      cases he : decode (α := Certificate) k with
      | none => rw [he] at ht; contradiction
      | some w =>
        rw [he] at ht
        exact ⟨w, of_decide_eq_true ht.symm⟩
    · rintro ⟨w, hw⟩
      refine Nat.rfind_dom.mpr ⟨encode w, Part.mem_some_iff.mpr ?_, fun {_} _ => Part.some_dom _⟩
      change true = Option.casesOn (decode (encode w)) false (fun v => decide (remainderCert a v))
      rw [encodek]
      exact (decide_eq_true hw).symm
  have hu : PrimrecPred (fun a : Input => UnitEnds a.1) := primrec_unit.comp fst
  refine (Partrec.cond hu.decide.to_comp hr Partrec.none).dom_re.of_eq fun a => ?_
  by_cases h : UnitEnds a.1 <;> simp [h, Part.assert]

theorem remainder_failure_re : OMA.R_mo_50022_R1_H2_R1.H2 := by
  change REPred (fun a : Input => UnitEnds a.1 ∧ ¬ polynomialOfCoefficients a.1 ∣ 1 - X ^ a.2)
  refine re_exists_cert.of_eq fun a => ?_
  exact and_congr_right fun hu => ⟨fun ⟨w, hw⟩ => cert_not_dvd a w hw, cert_complete a hu⟩

end OMA.P_mo_50022_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1.H2 :=
  OMA.P_mo_50022_R1_H2_R1_H2.remainder_failure_re
