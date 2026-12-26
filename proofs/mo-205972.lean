import OMAStatements.S_mo_205972

namespace OMA.P_mo_205972

open OMA.S_mo_205972 MvPolynomial

abbrev Q : Type := MvPolynomial (Fin 2) ℂ

/-! ### The multiplicity -/

/-- The expansion at P. -/
noncomputable def sh (P : Fin 2 → ℂ) : Q →ₐ[ℂ] Q := aeval (fun i => X i + C (P i))

lemma sh_X (P : Fin 2 → ℂ) (i : Fin 2) : sh P (X i) = X i + C (P i) := aeval_X _ _

lemma sh_C (P : Fin 2 → ℂ) (a : ℂ) : sh P (C a) = C a := by simp [sh]

lemma sh_inv (P : Fin 2 → ℂ) (f : Q) : sh (fun i => -P i) (sh P f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [sh_C, sh_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, sh_X, map_add, sh_X, sh_C]; simp

lemma sh_ne {f : Q} (hf : f ≠ 0) (P : Fin 2 → ℂ) : sh P f ≠ 0 := fun h => hf (by rw [← sh_inv P f, h, map_zero])

lemma sh_cc (P : Fin 2 → ℂ) (f : Q) : coeff 0 (sh P f) = eval P f := by
  rw [← constantCoeff_eq]
  induction f using MvPolynomial.induction_on with
  | C a => rw [sh_C]; simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, sh_X, map_mul]; simp

lemma sh_pd (P : Fin 2 → ℂ) (j : Fin 2) (f : Q) : pderiv j (sh P f) = sh P (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [sh_C]; simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, sh_X, map_add, map_add, pderiv_C, add_zero,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, sh_X, pderiv_X]
    congr 2
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_apply, h]

lemma sh_lin (P : Fin 2 → ℂ) (j : Fin 2) (f : Q) : coeff (Finsupp.single j 1) (sh P f) = eval P (pderiv j f) := by
  have h := coeff_pderiv (i := j) (sh P f) 0
  rw [sh_pd, sh_cc] at h
  simpa using h.symm

/-- The order as an element of ℕ∞. -/
noncomputable def od (f : Q) (P : Fin 2 → ℂ) : ℕ∞ := MvPowerSeries.order ((sh P f : Q) : MvPowerSeries (Fin 2) ℂ)

lemma mult_eq (f : Q) (P : Fin 2 → ℂ) : mult f P = (od f P).toNat := rfl

lemma od_ne {f : Q} (hf : f ≠ 0) (P : Fin 2 → ℂ) : od f P ≠ ⊤ := by
  intro h
  rw [od, MvPowerSeries.order_eq_top_iff] at h
  exact sh_ne hf P (MvPolynomial.coe_injective _ _ (by rw [h, MvPolynomial.coe_zero]))

lemma od_eq {f : Q} (hf : f ≠ 0) (P : Fin 2 → ℂ) : od f P = (mult f P : ℕ∞) := (ENat.coe_toNat (od_ne hf P)).symm

lemma mult_mul {f g : Q} (hf : f ≠ 0) (hg : g ≠ 0) (P : Fin 2 → ℂ) : mult (f * g) P = mult f P + mult g P := by
  have h : od (f * g) P = od f P + od g P := by
    rw [od, map_mul, MvPolynomial.coe_mul, MvPowerSeries.order_mul]; rfl
  rw [od_eq hf, od_eq hg, od_eq (mul_ne_zero hf hg)] at h
  exact_mod_cast h

lemma od_zero_iff {f : Q} (P : Fin 2 → ℂ) : od f P ≠ 0 ↔ eval P f = 0 := by
  rw [od, MvPowerSeries.order_ne_zero_iff_constCoeff_eq_zero, ← sh_cc, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPolynomial.coeff_coe]

lemma mult_zero_iff {f : Q} (hf : f ≠ 0) (P : Fin 2 → ℂ) : mult f P ≠ 0 ↔ eval P f = 0 := by
  rw [← od_zero_iff, od_eq hf]; simp

lemma mult_off {f : Q} (hf : f ≠ 0) {P : Fin 2 → ℂ} (h : eval P f ≠ 0) : mult f P = 0 := by
  by_contra h1
  exact h ((mult_zero_iff hf P).1 h1)

lemma mult_one' (P : Fin 2 → ℂ) : mult (1 : Q) P = 0 := mult_off one_ne_zero (by simp)

lemma mult_pow {f : Q} (hf : f ≠ 0) (P : Fin 2 → ℂ) (m : ℕ) : mult (f ^ m) P = m * mult f P := by
  induction m with
  | zero => rw [pow_zero, mult_one', zero_mul]
  | succ m ih => rw [pow_succ, mult_mul (pow_ne_zero _ hf) hf, ih]; ring

lemma mult_prod {ι : Type} (s : Finset ι) {f : ι → Q} (hf : ∀ i, f i ≠ 0) (m : ι → ℕ) (P : Fin 2 → ℂ) :
    mult (∏ i ∈ s, f i ^ m i) P = ∑ i ∈ s, m i * mult (f i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mult_one' P
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, mult_mul (pow_ne_zero _ (hf i))
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hf j)), mult_pow (hf i), ih]

lemma mult_eq_one {f : Q} (hf : f ≠ 0) {P : Fin 2 → ℂ} (h : eval P f = 0) :
    mult f P = 1 ↔ ∃ j, eval P (pderiv j f) ≠ 0 := by
  have h0 : mult f P ≠ 0 := (mult_zero_iff hf P).2 h
  constructor
  · intro h1
    have h2 : od f P = (1 : ℕ) := by rw [od_eq hf, h1]
    obtain ⟨d, hd, hdeg⟩ := MvPowerSeries.exists_coeff_ne_zero_and_order
      (f := ((sh P f : Q) : MvPowerSeries (Fin 2) ℂ)) (ENat.coe_toNat (od_ne hf P))
    have hdeg' : (d.degree : ℕ∞) = od f P := hdeg
    rw [h2] at hdeg'
    have hd1 : d.degree = 1 := by exact_mod_cast hdeg'
    rw [MvPolynomial.coeff_coe] at hd
    have hs' : d.degree = d 0 + d 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    have hs : d 0 + d 1 = 1 := hs'.symm.trans hd1
    rcases Nat.eq_zero_or_pos (d 0) with h3 | h3
    · refine ⟨1, ?_⟩
      have : d = Finsupp.single 1 1 := by
        ext i; fin_cases i
        · simpa using h3
        · simp; omega
      rwa [← sh_lin, ← this]
    · refine ⟨0, ?_⟩
      have : d = Finsupp.single 0 1 := by
        ext i; fin_cases i
        · simp; omega
        · simp; omega
      rwa [← sh_lin, ← this]
  · rintro ⟨j, hj⟩
    rw [← sh_lin, ← MvPolynomial.coeff_coe] at hj
    have h1 := MvPowerSeries.order_le hj
    rw [Finsupp.degree_single] at h1
    have h2 : od f P ≤ (1 : ℕ) := h1
    rw [od_eq hf] at h2
    have h3 : mult f P ≤ 1 := by exact_mod_cast h2
    omega

/-! ### Finiteness -/

lemma krull : ringKrullDim Q = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

lemma no_chain {a b c d : PrimeSpectrum Q} (h1 : a < b) (h2 : b < c) (h3 : c < d) : False := by
  let s : LTSeries (PrimeSpectrum Q) :=
    ⟨3, ![a, b, c, d], by intro i; fin_cases i; exacts [h1, h2, h3]⟩
  have h := Order.LTSeries.length_le_krullDim s
  have hs : s.length = 3 := rfl
  have hk : Order.krullDim (PrimeSpectrum Q) = 2 := krull
  rw [hs, hk] at h
  have : (3 : ℕ) ≤ 2 := by exact_mod_cast h
  omega

/-- The maximal ideal of a point. -/
noncomputable def mx (P : Fin 2 → ℂ) : Ideal Q := RingHom.ker (eval P)

lemma mem_mx {P : Fin 2 → ℂ} {f : Q} : f ∈ mx P ↔ eval P f = 0 := RingHom.mem_ker

lemma mx_prime (P : Fin 2 → ℂ) : (mx P).IsPrime := RingHom.ker_isPrime _

lemma mx_inj : Function.Injective mx := by
  intro P R h
  funext i
  have h1 : (X i - C (P i) : Q) ∈ mx P := mem_mx.2 (by simp)
  rw [h, mem_mx] at h1
  have h2 : R i - P i = 0 := by simpa using h1
  exact (sub_eq_zero.1 h2).symm

lemma fin_common {p q : Q} (hp : Irreducible p) (hq : ¬ p ∣ q) : {P : Fin 2 → ℂ | eval P p = 0 ∧ eval P q = 0}.Finite := by
  let I : Ideal Q := Ideal.span {p, q}
  refine Set.Finite.of_finite_image (f := mx) ((Ideal.finite_minimalPrimes_of_isNoetherianRing Q I).subset ?_)
    mx_inj.injOn
  rintro _ ⟨P, ⟨h1, h2⟩, rfl⟩
  have hI : I ≤ mx P := by
    refine Ideal.span_le.2 ?_
    rintro x (rfl | rfl)
    · exact mem_mx.2 h1
    · exact mem_mx.2 h2
  haveI := mx_prime P
  obtain ⟨J, hJ, hJP⟩ := Ideal.exists_minimalPrimes_le hI
  rcases hJP.eq_or_lt with h | h
  · rw [← h]; exact hJ
  · exfalso
    have hJp : J.IsPrime := hJ.1.1
    have hIJ : I ≤ J := hJ.1.2
    have hpp : (Ideal.span {p} : Ideal Q).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp.prime
    have hbp : (⊥ : Ideal Q) < Ideal.span {p} := bot_lt_iff_ne_bot.2 fun h => hp.ne_zero (Ideal.span_singleton_eq_bot.1 h)
    have hpJ : (Ideal.span {p} : Ideal Q) < J := by
      refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).2 (hIJ (Ideal.subset_span (by simp)))) fun h => hq ?_
      have : q ∈ J := hIJ (Ideal.subset_span (by simp))
      rw [← h] at this
      exact Ideal.mem_span_singleton.1 this
    exact no_chain (a := ⟨⊥, Ideal.isPrime_bot⟩) (b := ⟨_, hpp⟩) (c := ⟨J, hJp⟩) (d := ⟨mx P, mx_prime P⟩) hbp hpJ h

lemma not_const {p : Q} (hp : Irreducible p) (a : ℂ) : p ≠ C a := by
  rintro rfl
  rcases eq_or_ne a 0 with rfl | h
  · exact hp.ne_zero (map_zero _)
  · exact hp.not_isUnit ((isUnit_iff_ne_zero.2 h).map C)

lemma pd_deg {p : Q} {j : Fin 2} (h : pderiv j p ≠ 0) : (pderiv j p).totalDegree < p.totalDegree := by
  have hne : (pderiv j p).support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h1 => h (support_eq_empty.1 h1)
  obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup _ hne (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
  have h1 : coeff (m + Finsupp.single j 1) p ≠ 0 := by
    intro h2
    rw [mem_support_iff, coeff_pderiv, h2, zero_mul] at hm
    exact hm rfl
  have h2 := le_totalDegree (mem_support_iff.2 h1)
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl] at h2
  have h3 : (pderiv j p).totalDegree = m.sum fun _ e => e := hmd
  omega

lemma not_dvd_pd {p : Q} (hp : Irreducible p) : ∃ j, ¬ p ∣ pderiv j p := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ j, pderiv j p = 0 := by
    intro j
    by_contra h
    exact absurd (totalDegree_le_of_dvd_of_isDomain (hcon j) h) (not_le.2 (pd_deg h))
  refine not_const hp (coeff 0 p) ?_
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (Finsupp.ext fun i => (h i).symm)
    have h1 := coeff_pderiv (i := j) p (m - Finsupp.single j 1)
    have h2 : m - Finsupp.single j 1 + Finsupp.single j 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))
    rw [h0, h2, coeff_zero] at h1
    exact mul_ne_zero hne (Nat.cast_add_one_ne_zero _) h1.symm

lemma fin_sing {p : Q} (hp : Irreducible p) : {P : Fin 2 → ℂ | eval P p = 0 ∧ mult p P ≠ 1}.Finite := by
  obtain ⟨j, hj⟩ := not_dvd_pd hp
  refine (fin_common hp hj).subset fun P hP => ⟨hP.1, ?_⟩
  by_contra h
  exact hP.2 ((mult_eq_one hp.ne_zero hP.1).2 ⟨j, h⟩)

lemma infinite_zeros {p : Q} (hp : Irreducible p) : {P : Fin 2 → ℂ | eval P p = 0}.Infinite := by
  intro hfin
  have hpp : (Ideal.span {p} : Ideal Q).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp.prime
  have hd : ∀ i : Fin 2, ∃ a : ℂ, p ∣ X i - C a := by
    intro i
    have h1 : (∏ P ∈ hfin.toFinset, (X i - C (P i)) : Q) ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {p})) := by
      rw [mem_vanishingIdeal_iff]
      intro R hR
      have hR' : eval R p = 0 := by
        have := (mem_zeroLocus_iff.1 hR) p (Ideal.mem_span_singleton_self p)
        simpa [aeval_eq_eval] using this
      rw [map_prod]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hR') (by simp)
    rw [IsPrime.vanishingIdeal_zeroLocus, Ideal.mem_span_singleton] at h1
    obtain ⟨P, -, hP⟩ := (hp.prime.dvd_finsetProd_iff _).1 h1
    exact ⟨_, hP⟩
  obtain ⟨a, s, hs⟩ := hd 0
  obtain ⟨b, t, ht⟩ := hd 1
  have hne : (X 0 - C a : Q) ≠ 0 := by
    intro h
    have := congrArg (eval (fun _ => a + 1)) h
    simp at this
  have hs0 : s ≠ 0 := by rintro rfl; exact hne (by rw [hs, mul_zero])
  have hdeg : p.totalDegree + s.totalDegree ≤ 1 := by
    rw [← totalDegree_mul_of_isDomain hp.ne_zero hs0, ← hs]
    exact (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
  have hp1 : p.totalDegree ≠ 0 := fun h => not_const hp _ (totalDegree_eq_zero_iff_eq_C.1 h)
  have hsC := totalDegree_eq_zero_iff_eq_C.1 (show s.totalDegree = 0 by omega)
  have hc : coeff 0 s ≠ 0 := by
    intro h
    rw [h, map_zero] at hsC
    exact hs0 hsC
  have e1 := congrArg (eval ![a, b + 1]) hs
  have e2 := congrArg (eval ![a, b + 1]) ht
  rw [hsC] at e1
  simp only [map_sub, eval_X, eval_C, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self] at e1 e2
  have e3 : eval ![a, b + 1] p = 0 := (mul_eq_zero.1 e1.symm).resolve_right hc
  rw [e3, zero_mul] at e2
  simp at e2

/-! ### The Euler obstruction -/

section Curve
variable {r : ℕ} {f : Fin r → Q}

lemma fin_bad (hf : ∀ i, Irreducible (f i)) (ha : ∀ i j, i ≠ j → ¬ Associated (f i) (f j)) :
    {P : Curve f | (∃ i, eval P.1 (f i) = 0 ∧ mult (f i) P.1 ≠ 1) ∨
      ∃ i j, i ≠ j ∧ eval P.1 (f i) = 0 ∧ eval P.1 (f j) = 0}.Finite := by
  have h1 : {P : Fin 2 → ℂ | (∃ i, eval P (f i) = 0 ∧ mult (f i) P ≠ 1) ∨
      ∃ i j, i ≠ j ∧ eval P (f i) = 0 ∧ eval P (f j) = 0}.Finite := by
    have e : {P : Fin 2 → ℂ | (∃ i, eval P (f i) = 0 ∧ mult (f i) P ≠ 1) ∨
        ∃ i j, i ≠ j ∧ eval P (f i) = 0 ∧ eval P (f j) = 0} ⊆
        (⋃ i, {P | eval P (f i) = 0 ∧ mult (f i) P ≠ 1}) ∪
          ⋃ i, ⋃ j, {P | i ≠ j ∧ eval P (f i) = 0 ∧ eval P (f j) = 0} := by
      rintro P (⟨i, h⟩ | ⟨i, j, h⟩)
      · exact Or.inl (Set.mem_iUnion.2 ⟨i, h⟩)
      · exact Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h⟩⟩)
    refine Set.Finite.subset ((Set.finite_iUnion fun i => fin_sing (hf i)).union
      (Set.finite_iUnion fun i => Set.finite_iUnion fun j => ?_)) e
    by_cases hij : i = j
    · refine Set.finite_empty.subset fun P hP => (hP.1 hij).elim
    · refine (fin_common (hf i) fun h => ha i j hij ?_).subset fun P hP => hP.2
      exact (hf i).associated_of_dvd (hf j) h
  exact h1.preimage Subtype.val_injective.injOn

open Classical in
lemma ind_eq (hf : ∀ i, Irreducible (f i)) (n : Fin r → ℤ) {P : Curve f}
    (hP : ¬ ∃ i, eval P.1 (f i) = 0 ∧ mult (f i) P.1 ≠ 1) :
    ∑ i, (if eval P.1 (f i) = 0 then n i else 0) = ∑ i, n i * (mult (f i) P.1 : ℤ) := by
  push Not at hP
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [hP i h]; simp
  · rw [mult_off (hf i).ne_zero h]; simp

lemma eu_inj (hf : ∀ i, Irreducible (f i)) (ha : ∀ i j, i ≠ j → ¬ Associated (f i) (f j)) :
    Function.Injective (Eu f) := by
  classical
  intro c c' h
  have h1 : c.1 = c'.1 := by
    funext i
    have hbad := (fin_bad hf ha).union (c.2.support.finite_toSet.union c'.2.support.finite_toSet)
    obtain ⟨P, hP, hPn⟩ := ((infinite_zeros (hf i)).sdiff (hbad.image Subtype.val)).nonempty
    let R : Curve f := ⟨P, i, hP⟩
    have hR : R ∉ _ := fun hR => hPn ⟨R, hR, rfl⟩
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.notMem_support_iff] at hR
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hR
    push Not at h2 h3
    have h6 := congrFun h R
    have h7 : ∀ n : Fin r → ℤ, ∑ l, n l * (mult (f l) R.1 : ℤ) = n i := by
      intro n
      rw [Finset.sum_eq_single i]
      · rw [h2 i hP]; simp
      · intro l _ hl
        rw [mult_off (hf l).ne_zero (h3 i l hl.symm hP)]; simp
      · simp
    simp only [Eu, h7, h4, h5, add_zero] at h6
    exact h6
  refine Prod.ext h1 (Finsupp.ext fun P => ?_)
  have := congrFun h P
  simp only [Eu, h1] at this
  linarith

end Curve

open Classical in
theorem main : type_of% @OMA.S_mo_205972.main := by
  intro r f m hf ha hm
  have hf0 : ∀ i, f i ≠ 0 := fun i => (hf i).ne_zero
  have hbad := fin_bad hf ha
  have hEm : ∀ P : Curve f, Eu f (fun i => (m i : ℤ), 0) P = mult (∏ i, f i ^ m i) P.1 := by
    intro P
    rw [mult_prod _ hf0]
    simp [Eu]
  refine ⟨?_, ?_, hEm, ?_, ?_, ?_⟩
  · intro c
    refine ⟨c.1, (hbad.union c.2.support.finite_toSet).subset fun P hP => ?_⟩
    by_contra h
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.notMem_support_iff] at h
    refine hP ?_
    rw [ind_eq hf c.1 h.1.1, Eu, h.2, add_zero]
  · rintro g ⟨n, hn⟩
    let z : Curve f → ℤ := fun P => g P - ∑ i, n i * (mult (f i) P.1 : ℤ)
    have hz : (Function.support z).Finite := by
      refine (hbad.union hn).subset fun P hP => ?_
      by_contra h
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, ne_eq, not_not] at h
      refine hP ?_
      show g P - _ = 0
      rw [h.2, ← ind_eq hf n h.1.1, sub_self]
    refine ⟨(n, Finsupp.ofSupportFinite z hz), ?_, fun c hc => ?_⟩
    · funext P
      show ∑ i, n i * (mult (f i) P.1 : ℤ) + z P = g P
      simp only [z]; ring
    · refine eu_inj hf ha (hc.trans ?_)
      funext P
      show g P = ∑ i, n i * (mult (f i) P.1 : ℤ) + z P
      simp only [z]; ring
  · have hpr : ∀ P : Curve f, (mult (∏ i, f i) P.1 : ℤ) = ∑ i, (mult (f i) P.1 : ℤ) := by
      intro P
      have := mult_prod Finset.univ hf0 (fun _ => 1) P.1
      simp only [pow_one, one_mul] at this
      rw [this]; push_cast; rfl
    let z : Curve f → ℤ := fun P => (mult (∏ i, f i) P.1 : ℤ) - 1
    have hz : (Function.support z).Finite := by
      refine hbad.subset fun P hP => ?_
      by_contra h
      simp only [Set.mem_ofPred_eq, not_or] at h
      obtain ⟨h1, h2⟩ := h
      push Not at h1 h2
      obtain ⟨i, hi⟩ := P.2
      refine hP ?_
      show (mult (∏ i, f i) P.1 : ℤ) - 1 = 0
      rw [hpr, Finset.sum_eq_single i]
      · rw [h1 i hi]; simp
      · intro l _ hl
        rw [mult_off (hf0 l) (h2 i l hl.symm hi)]; simp
      · simp
    refine ⟨Finsupp.ofSupportFinite z hz, fun P => rfl, ?_⟩
    funext P
    show ∑ i, (1 : ℤ) * (mult (f i) P.1 : ℤ) + -(z P) = 1
    simp only [z, hpr, one_mul]; ring
  · have hF : (∏ i, f i ^ m i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hf0 i)
    have hev : ∀ P : Curve f, eval P.1 (∏ i, f i ^ m i) = 0 := by
      intro P
      obtain ⟨i, hi⟩ := P.2
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [map_pow, hi, zero_pow (by have := hm i; omega)]
    rw [funext_iff]
    refine forall_congr' fun P => ?_
    rw [hEm, ← mult_eq_one hF (hev P)]
    exact Nat.cast_eq_one
  · have hle : ∀ (P : Curve f) (i : Fin r), (if eval P.1 (f i) = 0 then (m i : ℤ) else 0) ≤ (m i : ℤ) * (mult (f i) P.1 : ℤ) := by
      intro P i
      split_ifs with h
      · have h1 : 1 ≤ mult (f i) P.1 := Nat.one_le_iff_ne_zero.2 ((mult_zero_iff (hf0 i) _).2 h)
        have h2 : m i * 1 ≤ m i * mult (f i) P.1 := Nat.mul_le_mul_left _ h1
        rw [mul_one] at h2
        exact_mod_cast h2
      · positivity
    have hs : ∀ P : Curve f, Eu f (fun i => (m i : ℤ), 0) P = ∑ i, (m i : ℤ) * (mult (f i) P.1 : ℤ) := by
      intro P; simp [Eu]
    constructor
    · intro h i P hP
      rw [← mult_eq_one (hf0 i) hP]
      have h1 := congrFun h ⟨P, i, hP⟩
      rw [hs] at h1
      have h2 := (Finset.sum_eq_sum_iff_of_le fun l _ => hle ⟨P, i, hP⟩ l).1 h1.symm i (Finset.mem_univ i)
      rw [if_pos hP] at h2
      have h3 : m i = m i * mult (f i) P := by exact_mod_cast h2
      have h4 := hm i
      exact Nat.eq_of_mul_eq_mul_left h4 (by rw [← h3, mul_one])
    · intro h
      funext P
      rw [hs]
      refine (ind_eq hf (fun i => (m i : ℤ)) ?_).symm
      rintro ⟨i, h1, h2⟩
      exact h2 ((mult_eq_one (hf0 i) h1).2 (h i P.1 h1))

end OMA.P_mo_205972

theorem OMA.solution : type_of% @OMA.S_mo_205972.main := by
  exact OMA.P_mo_205972.main
