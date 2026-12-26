import OMAStatements.S_mo_402798

open OMA.S_mo_402798

open MvPolynomial LinearAlgebra.Projectivization

namespace OMA.P402798

variable {F : Type} [Field F]

lemma aeval_scale {B : Type} [CommRing B] [Algebra F B] {p : MvPolynomial (Fin 2) F} {n : ℕ}
    (hp : p.IsHomogeneous n) (c : Fin 2 → B) (t : B) :
    aeval (fun i => c i * t) p = aeval c p * t ^ n := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : m.degree = n := by
    by_contra h
    exact (mem_support_iff.1 hm) (hp.coeff_eq_zero h)
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h1
  rw [Fin.prod_univ_two, Fin.prod_univ_two, ← h1]
  ring

/-- The homomorphism that records the degree. -/
noncomputable def Φ : MvPolynomial (Fin 2) F →ₐ[F] Polynomial (MvPolynomial (Fin 2) F) :=
  aeval (fun i => Polynomial.C (X i) * Polynomial.X)

lemma aeval_CX (p : MvPolynomial (Fin 2) F) :
    aeval (fun i => (Polynomial.C (X i) : Polynomial (MvPolynomial (Fin 2) F))) p = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X]

lemma Φ_hom {p : MvPolynomial (Fin 2) F} {n : ℕ} (hp : p.IsHomogeneous n) :
    Φ p = Polynomial.C p * Polynomial.X ^ n := by
  unfold Φ
  rw [aeval_scale hp, aeval_CX]

lemma Φ_coeff (p : MvPolynomial (Fin 2) F) (n : ℕ) : (Φ p).coeff n = homogeneousComponent n p := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [Φ_hom (homogeneousComponent_isHomogeneous _ p), Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero]
    rw [Finset.mem_range] at h
    omega

lemma Φ_ne {p : MvPolynomial (Fin 2) F} (hp : p ≠ 0) : Φ p ≠ 0 := by
  intro h
  refine hp ?_
  rw [← sum_homogeneousComponent p]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Φ_coeff, h, Polynomial.coeff_zero]

/-- A factor of a form is a form. -/
lemma hom_factor {p q : MvPolynomial (Fin 2) F} {d : ℕ} (h : (p * q).IsHomogeneous d) (h0 : p * q ≠ 0) :
    ∃ n, p.IsHomogeneous n := by
  have hp := Φ_ne (left_ne_zero_of_mul h0)
  have hq := Φ_ne (right_ne_zero_of_mul h0)
  have h1 : Φ p * Φ q = Polynomial.C (p * q) * Polynomial.X ^ d := by rw [← map_mul, Φ_hom h]
  have h2 : (Φ p).natDegree + (Φ q).natDegree = d := by
    rw [← Polynomial.natDegree_mul hp hq, h1, Polynomial.natDegree_C_mul_X_pow _ _ h0]
  have h3 : (Φ p).natTrailingDegree + (Φ q).natTrailingDegree = d := by
    rw [← Polynomial.natTrailingDegree_mul hp hq, h1, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.natTrailingDegree_monomial h0]
  have h4 := Polynomial.natTrailingDegree_le_natDegree (Φ p)
  have h5 := Polynomial.natTrailingDegree_le_natDegree (Φ q)
  refine ⟨(Φ p).natDegree, ?_⟩
  have h6 : ∀ m, m ≠ (Φ p).natDegree → homogeneousComponent m p = 0 := by
    intro m hm
    rw [← Φ_coeff]
    rcases lt_or_gt_of_ne hm with h | h
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt h
  have h7 : p = homogeneousComponent (Φ p).natDegree p := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    by_cases h8 : (Φ p).natDegree ∈ Finset.range (p.totalDegree + 1)
    · rw [Finset.sum_eq_single_of_mem _ h8 fun m _ hm => h6 m hm]
    · rw [homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at h8; omega)]
      exact Finset.sum_eq_zero fun m hm => h6 m fun h => h8 (h ▸ hm)
  have h9 := homogeneousComponent_isHomogeneous (Φ p).natDegree p
  rwa [← h7] at h9

/-- The exponent of the `i`-th monomial. -/
noncomputable def ex (d i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (d - i) + Finsupp.single 1 i

lemma ex_zero (d i : ℕ) : ex d i 0 = d - i := by simp [ex]
lemma ex_one (d i : ℕ) : ex d i 1 = i := by simp [ex]

lemma form_eq {d : ℕ} (c : Fin (d + 1) → F) : form c = ∑ i : Fin (d + 1), monomial (ex d i) (c i) := by
  unfold form ex
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, C_mul_monomial, mul_one, mul_one]

lemma form_coeff {d : ℕ} (c : Fin (d + 1) → F) (j : Fin (d + 1)) : coeff (ex d j) (form c) = c j := by
  rw [form_eq, coeff_sum, Finset.sum_eq_single j]
  · rw [coeff_monomial, if_pos rfl]
  · intro i _ hi
    rw [coeff_monomial, if_neg]
    intro h
    have := congrArg (fun m => m 1) h
    simp only [ex_one] at this
    exact hi (Fin.ext this)
  · exact fun h => absurd (Finset.mem_univ j) h

lemma form_hom {d : ℕ} (c : Fin (d + 1) → F) : (form c).IsHomogeneous d := by
  rw [form_eq]
  refine IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, ex_zero, ex_one]
  have := i.2
  omega

lemma form_ne {d : ℕ} {c : Fin (d + 1) → F} (hc : c ≠ 0) : form c ≠ 0 := by
  intro h
  refine hc (funext fun i => ?_)
  rw [← form_coeff c i, h]
  exact coeff_zero _

lemma eq_form {d : ℕ} {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous d) :
    p = form (fun i : Fin (d + 1) => coeff (ex d i) p) := by
  ext m
  by_cases hm : m.degree = d
  · have h1 := hm
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h1
    have h2 : m = ex d ((⟨m 1, by omega⟩ : Fin (d + 1)) : ℕ) := by
      ext i
      fin_cases i
      · show m 0 = ex d (m 1) 0
        rw [ex_zero]; omega
      · exact (ex_one d (m 1)).symm
    rw [h2, form_coeff]
  · rw [hp.coeff_eq_zero hm, (form_hom _).coeff_eq_zero hm]

lemma form_smul {d : ℕ} (u : F) (c : Fin (d + 1) → F) : form (u • c) = C u * form c := by
  unfold form
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, C_mul, mul_assoc]

lemma assoc_iff {p q : MvPolynomial (Fin 2) F} : Associated p q ↔ ∃ u : F, u ≠ 0 ∧ q = C u * p := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨r, hr, h⟩ := isUnit_iff_eq_C_of_isReduced.1 v.isUnit
    exact ⟨r, hr.ne_zero, by rw [h, mul_comm]⟩
  · rintro ⟨u, hu, rfl⟩
    exact (associated_unit_mul_left p (C u) ((IsUnit.mk0 u hu).map C)).symm

lemma assoc_form {d : ℕ} {c c' : Fin (d + 1) → F} :
    Associated (form c) (form c') ↔ ∃ u : F, u ≠ 0 ∧ c' = u • c := by
  rw [assoc_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨u, hu, funext fun i => ?_⟩
    rw [← form_coeff c' i, h, ← form_smul, form_coeff]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, form_smul u c⟩

lemma part1 (F : Type) [Field F] : ∃ e : (Σ d : ℕ, ℙ F (Fin (d + 1) → F)) ≃ Cyc F,
      ∀ (d : ℕ) (c : Fin (d + 1) → F) (hc : c ≠ 0),
        (e ⟨d, Projectivization.mk F c hc⟩ : Associates (MvPolynomial (Fin 2) F)) = Associates.mk (form c) := by
  let f : (Σ d : ℕ, ℙ F (Fin (d + 1) → F)) → Cyc F := fun x =>
    ⟨Associates.mk (form x.2.rep), x.1, form x.2.rep, form_ne x.2.rep_nonzero, form_hom _, rfl⟩
  have hf : ∀ (d : ℕ) (c : Fin (d + 1) → F) (hc : c ≠ 0),
      (f ⟨d, Projectivization.mk F c hc⟩ : Associates (MvPolynomial (Fin 2) F)) = Associates.mk (form c) := by
    intro d c hc
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F c hc
    refine (Associates.mk_eq_mk_iff_associated.2 (assoc_form.2 ⟨a.1, a.ne_zero, ?_⟩)).symm
    exact ha.symm
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨d, P⟩ ⟨d', P'⟩ h
      have h1 : Associated (form P.rep) (form P'.rep) :=
        Associates.mk_eq_mk_iff_associated.1 (congrArg Subtype.val h)
      have h2 : d = d' := by
        obtain ⟨u, hu, h3⟩ := assoc_iff.1 h1
        have h4 : (form P'.rep).IsHomogeneous d := by
          rw [h3]; exact (form_hom _).C_mul u
        exact h4.inj_right (form_hom _) (form_ne P'.rep_nonzero)
      subst h2
      obtain ⟨u, hu, h3⟩ := assoc_form.1 h1
      congr 1
      rw [← P.mk_rep, ← P'.mk_rep, Projectivization.mk_eq_mk_iff']
      refine ⟨u⁻¹, ?_⟩
      rw [h3, smul_smul, inv_mul_cancel₀ hu, one_smul]
    · rintro ⟨a, d, p, hp, hd, rfl⟩
      have h1 := eq_form hd
      have h2 : (fun i : Fin (d + 1) => coeff (ex d i) p) ≠ 0 := by
        intro h
        refine hp ?_
        rw [h1, h]
        simp [form]
      refine ⟨⟨d, Projectivization.mk F _ h2⟩, Subtype.ext ?_⟩
      rw [hf, ← h1]
  exact ⟨Equiv.ofBijective f hb, hf⟩

/-- A factor of an element of `Cyc` is in `Cyc`. -/
lemma cyc_factor {a b : Associates (MvPolynomial (Fin 2) F)} (h : a * b ∈ Cyc F) : a ∈ Cyc F := by
  obtain ⟨p, rfl⟩ := Associates.mk_surjective a
  obtain ⟨q, rfl⟩ := Associates.mk_surjective b
  obtain ⟨d, r, hr, hd, h1⟩ := h
  rw [Associates.mk_mul_mk, Associates.mk_eq_mk_iff_associated, assoc_iff] at h1
  obtain ⟨u, hu, h2⟩ := h1
  have h3 : (p * q).IsHomogeneous d := by rw [h2]; exact hd.C_mul u
  have h4 : p * q ≠ 0 := by
    rw [h2]; exact mul_ne_zero (fun h => hu (C_eq_zero.1 h)) hr
  obtain ⟨n, hn⟩ := hom_factor h3 h4
  exact ⟨n, p, left_ne_zero_of_mul h4, hn, rfl⟩

lemma cyc_ne {a : Associates (MvPolynomial (Fin 2) F)} (h : a ∈ Cyc F) : a ≠ 0 := by
  obtain ⟨d, p, hp, -, rfl⟩ := h
  exact Associates.mk_ne_zero.2 hp

lemma cyc_factors {a : Associates (MvPolynomial (Fin 2) F)} (h : a ∈ Cyc F) :
    ∃ s : Multiset (ClosedPoint F), (s.map Subtype.val).prod = a := by
  obtain ⟨p, rfl⟩ := Associates.mk_surjective a
  obtain ⟨s, hs, h1⟩ := WfDvdMonoid.exists_factors p (Associates.mk_ne_zero.1 (cyc_ne h))
  have h2 : (s.map Associates.mk).prod = Associates.mk p := by
    rw [Associates.prod_mk, Associates.mk_eq_mk_iff_associated]; exact h1
  have h3 : ∀ a ∈ s.map Associates.mk, a ∈ Cyc F ∧ Irreducible a := by
    intro a ha
    constructor
    · obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
      rw [ht, Multiset.prod_cons] at h2
      exact cyc_factor (h2 ▸ h)
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 ha
      exact Associates.irreducible_mk.2 (hs q hq)
  refine ⟨(s.map Associates.mk).attach.map fun a => ⟨a.1, h3 a.1 a.2⟩, ?_⟩
  rw [Multiset.map_map]
  show ((s.map Associates.mk).attach.map Subtype.val).prod = _
  rw [Multiset.attach_map_val, h2]

lemma part2 (F : Type) [Field F] : Function.Bijective (fun s : Multiset (ClosedPoint F) =>
      (s.map (fun a => (⟨a.1, a.2.1⟩ : Cyc F))).prod) := by
  have key : ∀ s : Multiset (ClosedPoint F),
      (((s.map (fun a => (⟨a.1, a.2.1⟩ : Cyc F))).prod : Cyc F) : Associates (MvPolynomial (Fin 2) F)) =
        (s.map Subtype.val).prod := by
    intro s
    rw [Submonoid.coe_multiset_prod, Multiset.map_map]
    rfl
  constructor
  · intro s t h
    have h1 : (s.map Subtype.val).prod = (t.map Subtype.val).prod := by
      rw [← key, ← key]; exact congrArg Subtype.val h
    refine Multiset.map_injective Subtype.val_injective (Associates.unique' ?_ ?_ h1) <;>
    · intro a ha
      obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha
      exact b.2.2
  · rintro ⟨a, ha⟩
    obtain ⟨s, hs⟩ := cyc_factors ha
    exact ⟨s, Subtype.ext ((key s).trans hs)⟩

/-- The linear form that vanishes at `v`. -/
noncomputable def L (v : Fin 2 → F) : MvPolynomial (Fin 2) F := C (v 1) * X 0 - C (v 0) * X 1

lemma L_eq (v : Fin 2 → F) : L v = form (d := 1) ![v 1, -v 0] := by
  unfold L form
  rw [Fin.sum_univ_two]
  simp [sub_eq_add_neg]

lemma L_vec {v : Fin 2 → F} (hv : v ≠ 0) : (![v 1, -v 0] : Fin 2 → F) ≠ 0 := by
  intro h
  refine hv (funext fun i => ?_)
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i
  · exact neg_eq_zero.1 h1
  · exact h0

lemma L_irr {v : Fin 2 → F} (hv : v ≠ 0) : Irreducible (L v) := by
  have h0 : L v ≠ 0 := by rw [L_eq]; exact form_ne (L_vec hv)
  have h1 : (L v).IsHomogeneous 1 := by rw [L_eq]; exact form_hom _
  have unit0 : ∀ p : MvPolynomial (Fin 2) F, p ≠ 0 → p.IsHomogeneous 0 → IsUnit p := by
    intro p hp h
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
    rw [h]
    refine (IsUnit.mk0 _ fun h2 => hp ?_).map C
    rw [h, h2, C_0]
  constructor
  · intro h
    obtain ⟨r, hr, h2⟩ := isUnit_iff_eq_C_of_isReduced.1 h
    have h3 : (L v).IsHomogeneous 0 := by rw [h2]; exact isHomogeneous_C _ _
    exact absurd (h1.inj_right h3 h0) one_ne_zero
  · intro p q h
    rw [h] at h0 h1
    obtain ⟨n, hn⟩ := hom_factor h1 h0
    obtain ⟨m, hm⟩ := hom_factor (mul_comm p q ▸ h1) (mul_comm p q ▸ h0)
    have h2 := (hn.mul hm).inj_right h1 h0
    rcases (by omega : n = 0 ∨ m = 0) with rfl | rfl
    · exact Or.inl (unit0 p (left_ne_zero_of_mul h0) hn)
    · exact Or.inr (unit0 q (right_ne_zero_of_mul h0) hm)

lemma lin_eq (P : ℙ F (Fin 2 → F)) : lin P = Associates.mk (L P.rep) := rfl

lemma lin_irr (P : ℙ F (Fin 2 → F)) : Irreducible (lin P) :=
  Associates.irreducible_mk.2 (L_irr P.rep_nonzero)

lemma lin_inj : Function.Injective (lin (F := F)) := by
  intro P Q h
  rw [lin_eq, lin_eq, Associates.mk_eq_mk_iff_associated, L_eq, L_eq, assoc_form] at h
  obtain ⟨u, hu, h1⟩ := h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨u⁻¹, funext fun i => ?_⟩
  have h2 : Q.rep 1 = u * P.rep 1 := congrFun h1 0
  have h3 : -Q.rep 0 = u * -P.rep 0 := congrFun h1 1
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hu]
  fin_cases i
  · show Q.rep 0 = u * P.rep 0
    linear_combination -h3
  · exact h2

lemma lin_mem (P : ℙ F (Fin 2 → F)) : lin P ∈ Cyc F := by
  refine ⟨1, L P.rep, ?_, ?_, rfl⟩
  · rw [L_eq]; exact form_ne (L_vec P.rep_nonzero)
  · rw [L_eq]; exact form_hom _

lemma part3 : Function.Injective (fun s : Multiset (ℙ F (Fin 2 → F)) => (s.map lin).prod) := by
  intro s t h
  refine Multiset.map_injective lin_inj (Associates.unique' ?_ ?_ h) <;>
  · intro a ha
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha
    exact lin_irr b

/-- A form is divisible by the linear form of each of its zeros. -/
lemma dvd_of_zero {p : MvPolynomial (Fin 2) F} {d : ℕ} (hp : p.IsHomogeneous d) {v : Fin 2 → F}
    (hv : v ≠ 0) (h : aeval v p = 0) : L v ∣ p := by
  obtain ⟨a, b, hab⟩ : ∃ a b : F, a * v 0 + b * v 1 = 1 := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
      exact ⟨0, (v 1)⁻¹, by rw [zero_mul, zero_add, inv_mul_cancel₀ h1]⟩
    · exact ⟨(v 0)⁻¹, 0, by rw [zero_mul, add_zero, inv_mul_cancel₀ h0]⟩
  let I := Ideal.span {L v}
  let π := Ideal.Quotient.mkₐ F I
  let l : MvPolynomial (Fin 2) F := C a * X 0 + C b * X 1
  have hab' : (C a : MvPolynomial (Fin 2) F) * C (v 0) + C b * C (v 1) = 1 := by
    rw [← C_mul, ← C_mul, ← C_add, hab, C_1]
  have h1 : ∀ i, π (X i) = algebraMap F _ (v i) * π l := by
    intro i
    have e : algebraMap F (MvPolynomial (Fin 2) F ⧸ I) (v i) = π (C (v i)) := rfl
    rw [e, ← map_mul, ← sub_eq_zero, ← map_sub]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton'.2 ?_)
    fin_cases i
    · refine ⟨C b, ?_⟩
      show C b * L v = X 0 - C (v 0) * l
      simp only [L, l]
      linear_combination (X 0) * hab'
    · refine ⟨-C a, ?_⟩
      show -C a * L v = X 1 - C (v 1) * l
      simp only [L, l]
      linear_combination (X 1) * hab'
  have h2 : π p = 0 := by
    have h3 : π p = aeval (fun i => π (X i)) p := by
      conv_lhs => rw [← aeval_X_left_apply p]
      exact (comp_aeval_apply (φ := π) (f := X) p)
    rw [h3]
    simp only [h1]
    rw [aeval_scale hp]
    have h4 : aeval (fun i => algebraMap F (MvPolynomial (Fin 2) F ⧸ I) (v i)) p = 0 := by
      have := aeval_algebraMap_apply (MvPolynomial (Fin 2) F ⧸ I) v p
      rw [show (fun i => algebraMap F (MvPolynomial (Fin 2) F ⧸ I) (v i)) = algebraMap F _ ∘ v from rfl, this,
        h, map_zero]
    rw [h4, zero_mul]
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2)

lemma aeval_form {d : ℕ} (c : Fin (d + 1) → F) (v : Fin 2 → F) :
    aeval v (form c) = ∑ i : Fin (d + 1), c i * (v 0 ^ (d - i : ℕ) * v 1 ^ (i : ℕ)) := by
  unfold form
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, aeval_C]
  rfl

lemma exists_zero [IsAlgClosed F] {p : MvPolynomial (Fin 2) F} {d : ℕ} (hd : d ≠ 0)
    (hp : p.IsHomogeneous d) : ∃ v : Fin 2 → F, v ≠ 0 ∧ aeval v p = 0 := by
  set c := fun i : Fin (d + 1) => coeff (ex d i) p
  have hc : p = form c := eq_form hp
  by_cases h0 : c 0 = 0
  · refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
    rw [hc, aeval_form]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = 0
    · rw [hi, h0, zero_mul]
    · have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
  · let g : Polynomial F := ∑ i : Fin (d + 1), Polynomial.monomial (d - i : ℕ) (c i)
    have h1 : g.coeff d = c 0 := by
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        rw [if_neg]
        have := i.2
        omega
      · exact fun h => absurd (Finset.mem_univ _) h
    have h2 : g.degree ≠ 0 := by
      intro h
      have h3 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 h.le
      have h4 : g.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      exact h0 (h1 ▸ h4)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root g h2
    refine ⟨![x, 1], fun h => one_ne_zero (congrFun h 1), ?_⟩
    rw [hc, aeval_form]
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum] at hx
    rw [← hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp

lemma closed_of_algClosed [IsAlgClosed F] (a : ClosedPoint F) : ∃ P, lin P = a.1 := by
  obtain ⟨a, ⟨d, p, hp, hd, rfl⟩, hirr⟩ := a
  have hi := Associates.irreducible_mk.1 hirr
  have h0 : d ≠ 0 := by
    rintro rfl
    refine hi.not_isUnit ?_
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hd
    rw [hd]
    refine (IsUnit.mk0 _ fun h2 => hp ?_).map C
    rw [hd, h2, C_0]
  obtain ⟨v, hv, h1⟩ := exists_zero h0 hd
  refine ⟨Projectivization.mk F v hv, ?_⟩
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  rw [lin_eq, Associates.mk_eq_mk_iff_associated]
  refine Associated.trans (y := L v) ?_ ((L_irr hv).associated_of_dvd hi (dvd_of_zero hd hv h1))
  refine (assoc_iff.2 ⟨u.1, u.ne_zero, ?_⟩).symm
  rw [← hu]
  unfold L
  show C (u.1 * v 1) * X 0 - C (u.1 * v 0) * X 1 = _
  rw [C_mul, C_mul]
  ring

lemma part4 (F : Type) [Field F] :
    (∀ a ∈ Cyc F, ∃ s : Multiset (ℙ F (Fin 2 → F)), (s.map lin).prod = a) ↔ IsAlgClosed F := by
  constructor
  · intro H
    refine IsAlgClosed.of_exists_root F fun f hf hirr => ?_
    have hd : f.natDegree ≠ 0 := hirr.natDegree_pos.ne'
    let c : Fin (f.natDegree + 1) → F := fun i => f.coeff (f.natDegree - i)
    have hc0 : c 0 = 1 := by
      show f.coeff (f.natDegree - 0) = 1
      exact hf.coeff_natDegree
    have hc : c ≠ 0 := fun h => one_ne_zero (hc0.symm.trans (congrFun h 0))
    obtain ⟨s, hs⟩ := H _ ⟨_, form c, form_ne hc, form_hom c, rfl⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [Multiset.map_zero, Multiset.prod_zero] at hs
      have h1 : IsUnit (form c) := Associates.isUnit_mk.1 (hs ▸ isUnit_one)
      obtain ⟨r, hr, h2⟩ := isUnit_iff_eq_C_of_isReduced.1 h1
      have h3 : (form c).IsHomogeneous 0 := by rw [h2]; exact isHomogeneous_C _ _
      exact hd ((form_hom c).inj_right h3 (form_ne hc))
    obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero hs0
    have h1 : L P.rep ∣ form c := by
      rw [← Associates.mk_dvd_mk, ← hs, ← lin_eq]
      exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hP)
    have h2 : aeval P.rep (form c) = 0 := by
      obtain ⟨q, hq⟩ := h1
      rw [hq, map_mul]
      have : aeval P.rep (L P.rep) = 0 := by
        unfold L
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, aeval_C, aeval_C]
        show P.rep 1 * P.rep 0 - P.rep 0 * P.rep 1 = 0
        ring
      rw [this, zero_mul]
    rw [aeval_form] at h2
    have hb : P.rep 1 ≠ 0 := by
      intro hb
      rw [hb, Finset.sum_eq_single 0] at h2
      · rw [hc0] at h2
        have h3 : P.rep 0 = 0 := by simpa [hd] using h2
        exact P.rep_nonzero (funext fun i => by fin_cases i <;> assumption)
      · intro i _ hi
        have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp [this]
      · exact fun h => absurd (Finset.mem_univ _) h
    refine ⟨P.rep 0 / P.rep 1, ?_⟩
    have h3 : f.eval (P.rep 0 / P.rep 1) * P.rep 1 ^ f.natDegree = 0 := by
      rw [← h2, Polynomial.eval_eq_sum_range, Finset.sum_mul, ← Finset.sum_range_reflect, ← Fin.sum_univ_eq_sum_range
        (fun j => f.coeff (f.natDegree + 1 - 1 - j) * (P.rep 0 / P.rep 1) ^ (f.natDegree + 1 - 1 - j) *
          P.rep 1 ^ f.natDegree)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (i : ℕ) ≤ f.natDegree := Nat.lt_succ_iff.1 i.2
      show _ = f.coeff (f.natDegree - i) * _
      rw [Nat.add_sub_cancel]
      have h4 : P.rep 1 ^ f.natDegree = P.rep 1 ^ (f.natDegree - i) * P.rep 1 ^ (i : ℕ) := by
        rw [← pow_add]; congr 1; omega
      rw [h4, div_pow]
      field_simp
    exact (mul_eq_zero.1 h3).resolve_right (pow_ne_zero _ hb)
  · intro _ a ha
    obtain ⟨s, hs⟩ := cyc_factors ha
    choose g hg using closed_of_algClosed (F := F)
    refine ⟨s.map g, ?_⟩
    rw [Multiset.map_map, ← hs]
    congr 1
    exact Multiset.map_congr rfl fun a _ => hg a

lemma ratFunc_not_closed (k : Type) [Field k] : ¬ IsAlgClosed (RatFunc k) := by
  intro _
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (RatFunc.X : RatFunc k) (n := 2) (by norm_num)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hy
    exact RatFunc.X_ne_zero hy.symm
  have h1 := congrArg RatFunc.intDegree hy
  rw [pow_two, RatFunc.intDegree_mul hy0 hy0, RatFunc.intDegree_X] at h1
  omega

end OMA.P402798

open OMA.P402798 in
theorem OMA.solution : type_of% @OMA.S_mo_402798.main := by
  refine ⟨fun F _ => part1 F, fun F _ => part2 F, fun F _ => ⟨lin_mem, part3⟩, fun F _ => part4 F,
    fun k _ => ?_⟩
  by_contra h
  push Not at h
  exact ratFunc_not_closed k ((part4 _).1 h)
