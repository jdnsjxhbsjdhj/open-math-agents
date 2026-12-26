import OMAStatements.S_mo_269680

namespace OMA.S_mo_269680

open Polynomial

variable {R : Type} [CommRing R]

lemma coeff_reflect_le (Q : R[X]) (d i : ℕ) (hi : i ≤ d) : (Q.reflect d).coeff i = Q.coeff (d - i) := by
  rw [coeff_reflect, revAt_le hi]

lemma coeff_reflect_gt (Q : R[X]) (d i : ℕ) (hi : d < i) (hQ : Q.natDegree ≤ d) :
    (Q.reflect d).coeff i = 0 := by
  rw [coeff_reflect, revAt_eq_self_of_lt hi]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma coeff_P {F : PowerSeries R} {P Q : R[X]} (h : Rat F P Q) (n : ℕ) :
    P.coeff n = ∑ k ∈ Finset.range n, Q.coeff k * PowerSeries.coeff (n - k) F := by
  have h1 := congrArg (PowerSeries.coeff n) h.eq
  rw [Polynomial.coeff_coe, mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at h1
  simp only [Polynomial.coeff_coe, Nat.sub_self] at h1
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h.zero, mul_zero, add_zero] at h1
  exact h1.symm

lemma key {F : PowerSeries R} {P Q : R[X]} (h : Rat F P Q) (b : ℤ → R)
    (hb : ∀ n : ℕ, 1 ≤ n → b n = PowerSeries.coeff n F) (m : ℕ) :
    ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * b ((Q.natDegree : ℤ) - m - j) =
      PowerSeries.coeff m ((PowerSeries.mk (fun m : ℕ => b (-(m : ℤ)))) *
        (Q.reflect Q.natDegree : PowerSeries R)) +
      (P.reflect Q.natDegree).coeff m := by
  set d := Q.natDegree with hd
  have e1 : ∑ j ∈ Finset.range (d + 1), Q.coeff j * b ((d : ℤ) - m - j) =
      ∑ i ∈ Finset.range (d + 1), Q.coeff (d - i) * b ((i : ℤ) - m) := by
    rw [← Finset.sum_range_reflect (fun j => Q.coeff j * b ((d : ℤ) - m - j)) (d + 1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ d := by have := Finset.mem_range.1 hi; omega
    have e : d + 1 - 1 - i = d - i := by omega
    rw [e]
    congr 2
    omega
  have e2 : PowerSeries.coeff m ((PowerSeries.mk (fun m : ℕ => b (-(m : ℤ)))) *
        (Q.reflect d : PowerSeries R)) =
      ∑ i ∈ (Finset.range (d + 1)).filter (fun i => i ≤ m), Q.coeff (d - i) * b ((i : ℤ) - m) := by
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
    symm
    rw [← Finset.sum_subset (s₁ := (Finset.range (d + 1)).filter (fun i => i ≤ m))
      (s₂ := Finset.range (m + 1))]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [coeff_reflect_le Q d i (by omega)]
      congr 2
      omega
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_range.2 (by omega)
    · intro i hi hni
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_range] at hni
      rw [coeff_reflect_gt Q d i (by omega) hd.ge, zero_mul]
  have e3 : (P.reflect d).coeff m =
      ∑ i ∈ (Finset.range (d + 1)).filter (fun i => ¬ i ≤ m), Q.coeff (d - i) * b ((i : ℤ) - m) := by
    rcases le_or_gt m d with hm | hm
    · rw [coeff_reflect_le P d m hm, coeff_P h]
      refine Finset.sum_bij' (fun k _ => d - k) (fun i _ => d - i) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_filter, Finset.mem_range]; omega
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rw [Finset.mem_range]; omega
      · intro k hk
        rw [Finset.mem_range] at hk; omega
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        have e : d - (d - k) = k := by omega
        have e' : (((d - k : ℕ)) : ℤ) - m = ((d - m - k : ℕ) : ℤ) := by omega
        rw [e, e', hb _ (by omega)]
    · rw [coeff_reflect_gt P d m hm h.deg, Finset.sum_eq_zero]
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      omega
  rw [e1, e2, e3, Finset.sum_filter_add_sum_filter_not]

lemma isUnit_reflect {F : PowerSeries R} {P Q : R[X]} (h : Rat F P Q) :
    IsUnit (Q.reflect Q.natDegree : PowerSeries R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Polynomial.coeff_coe, coeff_reflect_le Q _ 0 (Nat.zero_le _), Nat.sub_zero]
  exact h.unit

lemma reciprocity {F : PowerSeries R} {P Q : R[X]} (h : Rat F P Q) (b : ℤ → R)
    (hb : Extends Q F b) :
    (PowerSeries.mk (fun m : ℕ => b (-(m : ℤ)))) * (Q.reflect Q.natDegree : PowerSeries R)
      = -(P.reflect Q.natDegree : PowerSeries R) := by
  ext m
  have h1 := key h b hb.1 m
  rw [hb.2] at h1
  rw [map_neg, Polynomial.coeff_coe]
  exact eq_neg_of_add_eq_zero_left h1.symm

lemma exists_ext {F : PowerSeries R} {P Q : R[X]} (h : Rat F P Q) : ∃ b, Extends Q F b := by
  obtain ⟨v, hv⟩ := (isUnit_reflect h).exists_left_inv
  set G : PowerSeries R := -(P.reflect Q.natDegree : PowerSeries R) * v with hG
  let b : ℤ → R := fun n => if 0 < n then PowerSeries.coeff n.toNat F
    else PowerSeries.coeff (-n).toNat G
  have hpos : ∀ n : ℕ, 1 ≤ n → b n = PowerSeries.coeff n F := by
    intro n hn
    have : (0 : ℤ) < n := by omega
    simp only [b, if_pos this, Int.toNat_natCast]
  have hmk : PowerSeries.mk (fun m : ℕ => b (-(m : ℤ))) = G := by
    ext m
    have : ¬ (0 : ℤ) < -(m : ℤ) := by omega
    rw [PowerSeries.coeff_mk]
    simp only [b, if_neg this, neg_neg, Int.toNat_natCast]
  refine ⟨b, hpos, fun n => ?_⟩
  rcases le_or_gt n (Q.natDegree : ℤ) with hn | hn
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (Q.natDegree : ℤ) - m :=
      ⟨((Q.natDegree : ℤ) - n).toNat, by omega⟩
    rw [hm, key h b hpos m, hmk, hG, mul_assoc, hv, mul_one, map_neg, Polynomial.coeff_coe,
      neg_add_cancel]
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by omega⟩
    have hN : Q.natDegree < N := by omega
    have hP : P.coeff N = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.deg hN)
    rw [coeff_P h] at hP
    rw [← hP, ← Finset.sum_subset (s₁ := Finset.range (Q.natDegree + 1)) (s₂ := Finset.range N)]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have e : (N : ℤ) - j = ((N - j : ℕ) : ℤ) := by omega
      rw [e, hpos _ (by omega)]
    · exact Finset.range_subset_range.2 (by omega)
    · intro j _ hj
      rw [Finset.mem_range] at hj
      rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

lemma unique_ext {F : PowerSeries R} {P Q : R[X]} (h : Rat F P Q) (b b' : ℤ → R)
    (hb : Extends Q F b) (hb' : Extends Q F b') : b = b' := by
  have hG := (isUnit_reflect h).mul_right_cancel
    ((reciprocity h b hb).trans (reciprocity h b' hb').symm)
  funext n
  rcases le_or_gt n 0 with hn | hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    simpa using congrArg (PowerSeries.coeff m) hG
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    rw [hb.1 m (by omega), hb'.1 m (by omega)]

lemma value {F : PowerSeries R} {P Q : R[X]} (h : Rat F P Q) (b : ℤ → R)
    (hb : Extends Q F b) : P.coeff Q.natDegree = -(b 0) * Q.leadingCoeff := by
  have h1 := congrArg (PowerSeries.coeff 0) (reciprocity h b hb)
  rw [map_neg, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
    Polynomial.coeff_coe, Polynomial.coeff_coe, coeff_reflect_le Q _ 0 (Nat.zero_le _),
    coeff_reflect_le P _ 0 (Nat.zero_le _), Nat.sub_zero, Nat.cast_zero, neg_zero] at h1
  rw [neg_mul, Polynomial.leadingCoeff, h1, neg_neg]

lemma functional {F : PowerSeries R} {P Q : R[X]} (h : Rat F P Q) (b : ℤ → R)
    (hb : Extends Q F b) :
    F * (Q.reflect Q.natDegree : PowerSeries R) = (P.reflect Q.natDegree : PowerSeries R) ↔
      b 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n → b (-(n : ℤ)) = -(b n) := by
  have hr := reciprocity h b hb
  have h0 : PowerSeries.coeff 0 F = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h.zero]
  constructor
  · intro hf
    have hG : PowerSeries.mk (fun m : ℕ => b (-(m : ℤ))) = -F := by
      apply (isUnit_reflect h).mul_right_cancel
      rw [hr, neg_mul, hf]
    constructor
    · have := congrArg (PowerSeries.coeff 0) hG
      rw [PowerSeries.coeff_mk, map_neg, h0, neg_zero] at this
      simpa using this
    · intro n hn
      have := congrArg (PowerSeries.coeff n) hG
      rw [PowerSeries.coeff_mk, map_neg] at this
      rw [this, hb.1 n hn]
  · rintro ⟨hb0, hodd⟩
    have hG : PowerSeries.mk (fun m : ℕ => b (-(m : ℤ))) = -F := by
      ext m
      rw [PowerSeries.coeff_mk, map_neg]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [h0, neg_zero, Nat.cast_zero, neg_zero, hb0]
      · rw [hodd m hm, hb.1 m hm]
    rw [hG, neg_mul, neg_inj] at hr
    exact hr

lemma independent {F : PowerSeries R} {P Q P' Q' : R[X]} (h : Rat F P Q) (h' : Rat F P' Q') :
    P.coeff Q.natDegree * Q'.leadingCoeff = P'.coeff Q'.natDegree * Q.leadingCoeff := by
  have e : P * Q' = Q * P' := by
    apply Polynomial.coe_injective R
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← h.eq, ← h'.eq]
    ring
  have h1 := congrArg (fun p : R[X] => p.coeff (Q.natDegree + Q'.natDegree)) e
  rw [coeff_mul_add_eq_of_natDegree_le h.deg le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl h'.deg] at h1
  rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, h1, mul_comm]

lemma denom (s : Finset ℕ) (u : ℕ → Rˣ) (N : ℕ → ℕ) (hN : ∀ i ∈ s, 1 ≤ N i) :
    (∏ i ∈ s, (1 - C (u i : R) * X ^ (N i))).coeff 0 = 1 ∧
    IsUnit (∏ i ∈ s, (1 - C (u i : R) * X ^ (N i))).leadingCoeff := by
  constructor
  · rw [coeff_zero_eq_eval_zero, eval_prod]
    apply Finset.prod_eq_one
    intro i hi
    have : N i ≠ 0 := by have := hN i hi; omega
    simp [this]
  · rcases subsingleton_or_nontrivial R with hR | hR
    · exact isUnit_of_subsingleton _
    have hf : ∀ i ∈ s, (1 - C (u i : R) * X ^ (N i)).leadingCoeff = -(u i : R) := by
      intro i hi
      have h1 : (C (u i : R) * X ^ (N i)).natDegree = N i :=
        natDegree_C_mul_X_pow _ _ (u i).ne_zero
      have h2 : (1 : R[X]).degree < (C (u i : R) * X ^ (N i)).degree := by
        rw [degree_one, degree_C_mul_X_pow _ (u i).ne_zero]
        exact_mod_cast hN i hi
      rw [leadingCoeff_sub_of_degree_lt' h2, leadingCoeff_C_mul_X_pow]
    have hprod : IsUnit (∏ i ∈ s, (1 - C (u i : R) * X ^ (N i)).leadingCoeff) := by
      rw [IsUnit.prod_iff]
      intro i hi
      rw [hf i hi]
      exact (u i).isUnit.neg
    rw [leadingCoeff_prod' _ _ hprod.ne_zero]
    exact hprod

end OMA.S_mo_269680

theorem OMA.solution : type_of% @OMA.S_mo_269680.main := by
  intro R _
  refine ⟨fun F P Q h => ⟨?_, fun b hb => ⟨OMA.S_mo_269680.value h b hb,
      OMA.S_mo_269680.reciprocity h b hb, OMA.S_mo_269680.functional h b hb⟩⟩,
    fun F P Q P' Q' h h' => OMA.S_mo_269680.independent h h',
    OMA.S_mo_269680.denom⟩
  obtain ⟨b, hb⟩ := OMA.S_mo_269680.exists_ext h
  exact ⟨b, hb, fun b' hb' => OMA.S_mo_269680.unique_ext h b' b hb' hb⟩
