import OMAStatements.S_mo_35771

open OMA.S_mo_35771

namespace P35771

open Polynomial

noncomputable def tw {n : ℕ} (a : Fin (n + 1) → ℕ) : ℚ[X] :=
  ∏ i, ∑ j ∈ Finset.range (a i), (X : ℚ[X]) ^ j

lemma koszul_eq {n : ℕ} (a : Fin (n + 1) → ℕ) :
    koszul a = (1 - X : ℚ[X]) ^ (n + 1) * tw a := by
  have h : (1 - X : ℚ[X]) ^ (n + 1) = ∏ _i : Fin (n + 1), (1 - X : ℚ[X]) := by simp
  rw [koszul, tw, h, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_neg_geom_sum X (a i)).symm

lemma geom_ne {m : ℕ} (hm : 0 < m) : (∑ j ∈ Finset.range m, (X : ℚ[X]) ^ j).eval 1 ≠ 0 := by
  simp [eval_finsetSum]; omega

lemma one_sub_ne : (1 - X : ℚ[X]) ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp at this

lemma deg_one_sub : (1 - X : ℚ[X]).natDegree = 1 := by
  have : (1 - X : ℚ[X]) = -(X - C 1) := by simp
  rw [this, natDegree_neg, natDegree_X_sub_C]

lemma tw_eval {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i) : (tw a).eval 1 ≠ 0 := by
  rw [tw, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun i _ => geom_ne (ha i)

lemma tw_ne {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i) : tw a ≠ 0 := by
  intro h
  exact tw_eval a ha (by rw [h]; simp)

lemma cop {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i) :
    IsCoprime ((1 - X : ℚ[X]) ^ (n + 1)) (tw a) := by
  apply IsCoprime.pow_left
  have : (1 - X : ℚ[X]) = -(X - C 1) := by simp
  rw [this, IsCoprime.neg_left_iff, (irreducible_X_sub_C (1 : ℚ)).coprime_iff_not_dvd,
    dvd_iff_isRoot]
  exact tw_eval a ha

lemma geom_deg {m : ℕ} (hm : 0 < m) :
    (∑ j ∈ Finset.range m, (X : ℚ[X]) ^ j).natDegree = m - 1 := by
  have h0 : (∑ j ∈ Finset.range m, (X : ℚ[X]) ^ j) ≠ 0 := by
    intro h; exact geom_ne hm (by rw [h]; simp)
  have h1 := mul_neg_geom_sum (X : ℚ[X]) m
  have h2 := congrArg natDegree h1
  rw [natDegree_mul one_sub_ne h0, deg_one_sub] at h2
  have h3 : (1 - X ^ m : ℚ[X]).natDegree = m := by
    have : (1 - X ^ m : ℚ[X]) = -(X ^ m - C 1) := by simp
    rw [this, natDegree_neg, natDegree_X_pow_sub_C]
  omega

lemma tw_deg {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i) :
    (tw a).natDegree = ∑ i, (a i - 1) := by
  rw [tw, natDegree_prod _ _ fun i _ h => geom_ne (ha i) (by rw [h]; simp)]
  exact Finset.sum_congr rfl fun i _ => geom_deg (ha i)

lemma coh_deg (n : ℕ) : ((1 - X : ℚ[X]) ^ (n + 1)).natDegree = n + 1 := by
  rw [natDegree_pow, deg_one_sub, mul_one]

lemma sum_eq {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i) :
    ∑ i, a i = n + 1 + ∑ i, (a i - 1) := by
  have : ∀ i, a i = 1 + (a i - 1) := fun i => by have := ha i; omega
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]
  simp

lemma ko_deg {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i) :
    (koszul a).natDegree = ∑ i, a i := by
  rw [koszul_eq, natDegree_mul (pow_ne_zero _ one_sub_ne) (tw_ne a ha), coh_deg, tw_deg a ha,
    sum_eq a ha]

lemma le_span {n : ℕ} (a : Fin (n + 1) → ℕ) :
    Ideal.span {koszul a} ≤ Ideal.span {(1 - X : ℚ[X]) ^ (n + 1)} := by
  rw [Ideal.span_singleton_le_span_singleton, koszul_eq]
  exact dvd_mul_right _ _

noncomputable def cmp {n : ℕ} (a : Fin (n + 1) → ℕ) : KTheory a →ₐ[ℚ] KCohomology n :=
  Ideal.Quotient.factorₐ ℚ (le_span a)

lemma cmp_mk {n : ℕ} (a : Fin (n + 1) → ℕ) (q : ℚ[X]) :
    cmp a (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ q := rfl

lemma cmp_surj {n : ℕ} (a : Fin (n + 1) → ℕ) : Function.Surjective (cmp a) := by
  intro x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk _ q, rfl⟩

lemma part1 (n : ℕ) (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i) :
      Module.finrank ℚ (KTheory a) = ∑ i, a i ∧
      Module.finrank ℚ (KCohomology n) = n + 1 ∧
      Module.finrank ℚ (Twisted a) = ∑ i, (a i - 1) ∧
      ∃ φ : KTheory a →ₐ[ℚ] KCohomology n,
        φ (Ideal.Quotient.mk _ X) = Ideal.Quotient.mk _ X ∧ Function.Surjective φ ∧
        (Function.Injective φ ↔ ∀ i, a i = 1) ∧
        ∃ e : KTheory a ≃+* KCohomology n × Twisted a, ∀ x, (e x).1 = φ x := by
  have h1 : Module.finrank ℚ (KTheory a) = ∑ i, a i :=
    finrank_quotient_span_eq_natDegree.trans (ko_deg a ha)
  have h2 : Module.finrank ℚ (KCohomology n) = n + 1 :=
    finrank_quotient_span_eq_natDegree.trans (coh_deg n)
  have h3 : Module.finrank ℚ (Twisted a) = ∑ i, (a i - 1) :=
    finrank_quotient_span_eq_natDegree.trans (tw_deg a ha)
  refine ⟨h1, h2, h3, cmp a, rfl, cmp_surj a, ⟨fun hi => ?_, fun h => ?_⟩, ?_⟩
  · have h4 := (LinearEquiv.ofBijective (cmp a).toLinearMap ⟨hi, cmp_surj a⟩).finrank_eq
    rw [h1, h2, sum_eq a ha] at h4
    have h5 : ∑ i, (a i - 1) = 0 := by omega
    intro i
    have h6 := Finset.sum_eq_zero_iff.1 h5 i (Finset.mem_univ i)
    have := ha i
    omega
  · have hk : koszul a = (1 - X : ℚ[X]) ^ (n + 1) := by
      simp [koszul, h]
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [cmp_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, hk]
    exact hx
  · have hc : IsCoprime (Ideal.span {(1 - X : ℚ[X]) ^ (n + 1)}) (Ideal.span {tw a}) :=
      (Ideal.isCoprime_span_singleton_iff _ _).2 (cop a ha)
    have hs : Ideal.span {koszul a} =
        Ideal.span {(1 - X : ℚ[X]) ^ (n + 1)} * Ideal.span {tw a} := by
      rw [Ideal.span_singleton_mul_span_singleton, koszul_eq]
    refine ⟨(Ideal.quotEquivOfEq hs).trans (Ideal.quotientMulEquivQuotientProd _ _ hc), ?_⟩
    intro x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

lemma k12 : koszul ![1, 2] = (1 - X : ℚ[X]) ^ 2 * (1 + X) := by
  simp [koszul, Fin.prod_univ_two]; ring

end P35771

open Polynomial P35771 in
theorem OMA.solution : type_of% @OMA.S_mo_35771.main := by
  refine ⟨part1, cmp ![1, 2], rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(part1 1 ![1, 2] (by intro i; fin_cases i <;> simp)).1]; simp [Fin.sum_univ_two]
  · exact (part1 1 ![1, 2] (by intro i; fin_cases i <;> simp)).2.1
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, k12] at h
    obtain ⟨c, hc⟩ := h
    have h1 := congrArg (eval (-1)) hc
    norm_num at h1
  · intro x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · intro h
      rw [cmp_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
      obtain ⟨c, rfl⟩ := h
      obtain ⟨d, hd⟩ : (X - C (-1 : ℚ)) ∣ c - C (c.eval (-1)) := by
        rw [dvd_iff_isRoot]; simp
      refine ⟨c.eval (-1), ?_⟩
      have h2 : (c.eval (-1)) • (Ideal.Quotient.mk (Ideal.span {koszul ![1, 2]}) ((1 - X) ^ 2)) =
          Ideal.Quotient.mk _ (C (c.eval (-1)) * (1 - X) ^ 2) := by
        rw [← smul_eq_C_mul]; rfl
      rw [h2, Ideal.Quotient.eq, Ideal.mem_span_singleton, k12]
      refine ⟨d, ?_⟩
      have h3 : c = C (c.eval (-1)) + (X + 1) * d := by
        rw [← sub_eq_iff_eq_add', hd]; simp
      have h4 : (1 - X : ℚ[X]) ^ (1 + 1) * c - C (c.eval (-1)) * (1 - X) ^ 2 =
        (1 - X) ^ 2 * (c - C (c.eval (-1))) := by ring
      rw [h4, hd]; simp; ring
    · rintro ⟨c, hc⟩
      rw [hc, map_smul, cmp_mk]
      have : (Ideal.Quotient.mk (Ideal.span {(1 - X : ℚ[X]) ^ (1 + 1)}) ((1 - X) ^ 2)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      rw [this, smul_zero]
  · rw [← map_neg, Ideal.Quotient.eq, Ideal.mem_span_singleton, k12]
    exact ⟨1, by ring⟩
