import OMAReductions.R_mo_511288_R1

-- Credit: @Stewasev

/- Credit: @bigdegenenergy -/

open OMA.S_mo_511288 MvPolynomial

namespace OMA.FiveCharacter

private abbrev Exponents := Fin 5 → ℕ
private abbrev Term := Fin 5 × ℕ × ℤ
private abbrev Factor := List Term
private abbrev Poly := MvPolynomial (Fin 5) ℤ

private noncomputable def termPoly (t : Term) : Poly := monomial (Finsupp.single t.1 t.2.1) t.2.2
private noncomputable def factorPoly (f : Factor) : Poly := (f.map termPoly).sum
private def shift (a : Exponents) (t : Term) : Exponents :=
  fun i => a i - (if i = t.1 then t.2.1 else 0)

/-- Compute one coefficient by removing a monomial from the first factor,
    discarding branches requiring a negative exponent. -/
private def calcCoeff : List Factor → Exponents → ℤ
  | [], a => if ∀ i, a i = 0 then 1 else 0
  | f :: fs, a => (f.map fun t => if t.2.1 ≤ a t.1 then
      t.2.2 * calcCoeff fs (shift a t) else 0).sum

private noncomputable def exponent (a : Exponents) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

private theorem coeff_term (t : Term) (a : Exponents) (p : Poly) :
    coeff (exponent a) (termPoly t * p) =
      if t.2.1 ≤ a t.1 then t.2.2 * coeff (exponent (shift a t)) p else 0 := by
  have hs : exponent a - Finsupp.single t.1 t.2.1 = exponent (shift a t) := by
    ext i
    simp [exponent, shift, Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]
  simp only [termPoly, coeff_monomial_mul', Finsupp.single_le_iff, hs]
  rfl

private theorem coeff_factor (f : Factor) (a : Exponents) (p : Poly) :
    coeff (exponent a) (factorPoly f * p) =
      (f.map fun t => if t.2.1 ≤ a t.1 then
        t.2.2 * coeff (exponent (shift a t)) p else 0).sum := by
  induction f with
  | nil => simp [factorPoly]
  | cons t f ih =>
    simpa only [factorPoly, List.map_cons, List.sum_cons, add_mul, coeff_add, coeff_term]
      using congrArg ((if t.2.1 ≤ a t.1 then t.2.2 * coeff (exponent (shift a t)) p else 0) + ·) ih

private theorem calcCoeff_correct (fs : List Factor) (a : Exponents) :
    coeff (exponent a) (fs.map factorPoly).prod = calcCoeff fs a := by
  induction fs generalizing a with
  | nil =>
    have h : (0 = exponent a) ↔ ∀ i, a i = 0 := by
      constructor
      · intro he i
        exact (congrArg (fun e : Fin 5 →₀ ℕ => e i) he).symm
      · intro he
        ext i
        exact (he i).symm
    simp [calcCoeff, coeff_one, h]
  | cons f fs ih => simp only [List.map_cons, List.prod_cons, coeff_factor, ih, calcCoeff]

private def vandermondePairs : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
private def difference (ij : Fin 5 × Fin 5) : Factor := [(ij.1, 1, 1), (ij.2, 1, -1)]
private def power (k : ℕ) : Factor := List.ofFn fun i : Fin 5 => (i, k, 1)

private theorem factor_difference (ij : Fin 5 × Fin 5) :
    factorPoly (difference ij) = X ij.1 - X ij.2 := by
  simp [factorPoly, difference, termPoly, X, sub_eq_add_neg]

private theorem factor_power (k : ℕ) : factorPoly (power k) = ∑ i : Fin 5, (X i : Poly)^k := by
  simp only [factorPoly, power, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    termPoly, X_pow_eq_monomial]

private theorem vandermonde_eq :
    (vandermondePairs.map (factorPoly ∘ difference)).prod =
      ∏ i : Fin 5, ∏ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j), (X i - X j : Poly) := by
  simp only [Finset.prod_filter, Fin.prod_univ_succ, Fin.prod_univ_zero,
    vandermondePairs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Function.comp_apply, factor_difference, Fin.lt_def, Fin.val_zero, Fin.val_succ]
  norm_num only [Nat.reduceAdd, Nat.reduceLT, if_true, if_false, one_mul, mul_one, mul_assoc]
  all_goals rfl

private def factors (q : Nat.Partition 5) : List Factor :=
  vandermondePairs.map difference ++ (q.parts.sort (· ≥ ·)).map power

private def shapeExponent (p : Nat.Partition 5) : Exponents :=
  fun i => row p i.val + (5 - 1 - i.val)

private theorem chi_eq_calc (p q : Nat.Partition 5) :
    chi p q = calcCoeff (factors q) (shapeExponent p) := by
  rw [← calcCoeff_correct]
  suffices he : ((factors q).map factorPoly).prod =
      (∏ i : Fin 5, ∏ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j), (X i - X j : Poly)) *
      (q.parts.map fun k => ∑ i : Fin 5, (X i : Poly)^k).prod by
    rw [he]
    rfl
  simp only [factors, List.map_append, List.prod_append, List.map_map, vandermonde_eq]
  congr 1
  simp only [Function.comp_def, factor_power]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq]

private theorem stanley_bounded (p q : Nat.Partition 5) (h : stanley p q) :
    ∃ i : Fin 5, (i.val+1) * hookCount p (i.val+1) <
      (q.parts.filter fun k => (i.val+1) ∣ k).sum := by
  obtain ⟨t, ht, h⟩ := h
  have hb : t ≤ 5 := by
    by_contra! hh
    have he : q.parts.filter (fun k => t ∣ k) = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro k hk
      have hm := Multiset.mem_filter.mp hk
      exact (not_lt_of_ge (Nat.le_trans (Nat.le_of_dvd (q.parts_pos hm.1) hm.2)
        (Nat.Partition.le_of_mem_parts hm.1))) hh
    simp [he] at h
  exact ⟨⟨t-1, by omega⟩, by simpa [show t-1+1 = t by omega] using h⟩

private theorem sorted_five (l : List ℕ) (hs : l.sum = 5)
    (hp : ∀ x ∈ l, 0 < x) (hd : l.Pairwise (· ≥ ·)) :
    l = [5] ∨ l = [4,1] ∨ l = [3,2] ∨ l = [3,1,1] ∨
      l = [2,2,1] ∨ l = [2,1,1,1] ∨ l = [1,1,1,1,1] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩⟩ <;>
    simp [List.pairwise_cons] at * <;> omega

private def listedParts : Fin 7 → List ℕ := ![[5], [4,1], [3,2], [3,1,1],
  [2,2,1], [2,1,1,1], [1,1,1,1,1]]

private def listed (i : Fin 7) : Nat.Partition 5 :=
  Nat.Partition.ofSums 5 (listedParts i) (by fin_cases i <;> decide)

private theorem listed_surj (p : Nat.Partition 5) : ∃ i, listed i = p := by
  let l := p.parts.sort (· ≥ ·)
  have he : (l : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
  have hs : l.sum = 5 := by rw [← Multiset.sum_coe, he, p.parts_sum]
  have hp : ∀ x ∈ l, 0 < x := by
    intro x hx
    exact p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hd : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have heq : ∃ i, listedParts i = l := by
    rcases sorted_five l hs hp hd with h | h | h | h | h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
    · exact ⟨4, h.symm⟩
    · exact ⟨5, h.symm⟩
    · exact ⟨6, h.symm⟩
  obtain ⟨i, hi⟩ := heq
  refine ⟨i, Nat.Partition.ext ?_⟩
  change Multiset.filter (· ≠ 0) (listedParts i : Multiset ℕ) = p.parts
  rw [hi, he]
  exact Multiset.filter_eq_self.mpr fun x hx => (p.parts_pos hx).ne'

private theorem listed_sort (a : Fin 7) : (listed a).parts.sort (· ≥ ·) = listedParts a := by
  have he : (listed a).parts = (listedParts a : Multiset ℕ) := by fin_cases a <;> rfl
  rw [he, Multiset.coe_sort]
  apply List.mergeSort_eq_self (r := (· ≥ ·))
  fin_cases a <;> decide

private def rowOf (a : Fin 7) (i : ℕ) : ℕ := (listedParts a)[i]?.getD 0

private theorem row_listed (a : Fin 7) (i : ℕ) : row (listed a) i = rowOf a i := by
  unfold row rowOf
  rw [listed_sort]

private def hooks (a : Fin 7) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 5, ((Finset.range (rowOf a i)).filter fun j =>
    t ∣ (rowOf a i - (j + 1)) + (col (listed a) j - (i + 1)) + 1).card

private theorem hook_listed (a : Fin 7) (t : ℕ) : hookCount (listed a) t = hooks a t := by
  simp only [hookCount, row_listed, hooks]

private theorem factors_listed (b : Fin 7) :
    factors (listed b) = vandermondePairs.map difference ++ (listedParts b).map power := by
  simp only [factors, listed_sort]

private theorem exponent_listed (a : Fin 7) :
    shapeExponent (listed a) = fun i => rowOf a i.val + (5 - 1 - i.val) := by
  funext i
  change row (listed a) i.val + (5 - 1 - i.val) = rowOf a i.val + (5 - 1 - i.val)
  rw [row_listed]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem finite_check : ∀ a b : Fin 7,
    ((∃ i : Fin 5, (i.val+1) * hooks a (i.val+1) <
      ((listed b).parts.filter fun k => (i.val+1) ∣ k).sum) ∨
      ((∀ i : Fin 5, rowOf a i.val = col (listed a) i.val) ∧
        (5 - (listed b).parts.card) % 2 = 1)) →
    calcCoeff (vandermondePairs.map difference ++ (listedParts b).map power)
      (fun i => rowOf a i.val + (5 - 1 - i.val)) = 0 := by
  decide +kernel

end OMA.FiveCharacter

open OMA.FiveCharacter in
theorem OMA.solution : OMA.R_mo_511288_R1.H1 := by
  intro p q h
  obtain ⟨a, rfl⟩ := listed_surj p
  obtain ⟨b, rfl⟩ := listed_surj q
  rw [chi_eq_calc, factors_listed, exponent_listed]
  apply finite_check a b
  rcases h with hs | ⟨ht, ho⟩
  · exact Or.inl (by simpa only [hook_listed] using stanley_bounded _ _ hs)
  · exact Or.inr ⟨fun i => by simpa only [row_listed] using ht i,
      by obtain ⟨k, hk⟩ := ho; omega⟩
