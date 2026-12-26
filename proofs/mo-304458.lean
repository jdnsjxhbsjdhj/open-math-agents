import OMAStatements.S_mo_304458
import Mathlib

open OMA.S_mo_304458

private lemma xEl_ne_zero {k : Type*} [Field k] : xEl k ≠ 0 := by
  intro h
  have hv : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) k) = 0 := congrArg Subtype.val h
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single 0 2)) hv
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hc
  simp at hc

private lemma yEl_ne_zero {k : Type*} [Field k] : yEl k ≠ 0 := by
  intro h
  have hv : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) k) = 0 := congrArg Subtype.val h
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single 1 2)) hv
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hc
  simp at hc

private lemma mem_ruling_iff {k : Type*} [Field k] (a : veroneseSub k) :
    a ∈ rulingIdeal k ↔ ∀ d ∈ a.1.support, 1 ≤ d 0 := by
  constructor
  · intro ha
    refine Submodule.span_induction ?_ (by intro d hd; simp at hd) ?_ ?_ ha
    · rintro _ (rfl | rfl) d hd
      · change d ∈ (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) k).support at hd
        rw [MvPolynomial.X_pow_eq_monomial] at hd
        have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
        subst this; simp
      · have hmul : (zEl k).1 =
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
          change MvPolynomial.X 0 * MvPolynomial.X 1 = _
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
        rw [hmul] at hd
        have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
        subst this; simp
    · intro u v _ _ hu hv d hd
      rcases Finset.mem_union.mp (Finsupp.support_add hd) with h | h
      · exact hu d h
      · exact hv d h
    · intro r u _ hu d hd
      rw [smul_eq_mul] at hd
      have hc : MvPolynomial.coeff d (r.1 * u.1) ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      rw [MvPolynomial.coeff_mul] at hc
      obtain ⟨uv, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      have hu' := hu uv.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
      have h0 : d 0 = uv.1 0 + uv.2 0 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) huv.symm; simpa using this
      omega
  · intro ha
    have hterm : ∀ d ∈ a.1.support,
        ∃ b : veroneseSub k,
          b.1 = MvPolynomial.monomial d (MvPolynomial.coeff d a.1) ∧ b ∈ rulingIdeal k := by
      intro d hd
      have hd0 : 1 ≤ d 0 := ha d hd
      have hev : Even (d 0 + d 1) := a.2 d hd
      by_cases h2 : 2 ≤ d 0
      · let d' : Fin 2 →₀ ℕ := d - Finsupp.single 0 2
        have hd'_ev : Even (d' 0 + d' 1) := by
          have h0 : d' 0 = d 0 - 2 := by simp [d']
          have h1 : d' 1 = d 1 := by simp [d']
          rw [h0, h1]
          obtain ⟨m, hm⟩ := hev
          exact ⟨m - 1, by omega⟩
        let q : veroneseSub k := ⟨MvPolynomial.monomial d' (MvPolynomial.coeff d a.1), fun e he => by
          have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
          subst this; exact hd'_ev⟩
        refine ⟨q * xEl k, ?_, Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))⟩
        change MvPolynomial.monomial d' (MvPolynomial.coeff d a.1) * MvPolynomial.X 0 ^ 2 = _
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
        congr 1; congr 1; apply Finsupp.ext; intro i; fin_cases i <;> simp [d'] <;> omega
      · have hd0_eq : d 0 = 1 := by omega
        have hd1_pos : 1 ≤ d 1 := by obtain ⟨m, hm⟩ := hev; omega
        let d' : Fin 2 →₀ ℕ := d - (Finsupp.single 0 1 + Finsupp.single 1 1)
        have hd'_ev : Even (d' 0 + d' 1) := by
          have h0 : d' 0 = 0 := by simp [d']; omega
          have h1 : d' 1 = d 1 - 1 := by simp [d']
          rw [h0, h1]
          obtain ⟨m, hm⟩ := hev
          exact ⟨m - 1, by omega⟩
        let q : veroneseSub k := ⟨MvPolynomial.monomial d' (MvPolynomial.coeff d a.1), fun e he => by
          have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
          subst this; exact hd'_ev⟩
        refine ⟨q * zEl k, ?_, Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))⟩
        change MvPolynomial.monomial d' (MvPolynomial.coeff d a.1) *
            (MvPolynomial.X 0 * MvPolynomial.X 1) = _
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
          MvPolynomial.monomial_mul, mul_one]
        congr 1; congr 1; apply Finsupp.ext; intro i; fin_cases i <;> simp [d'] <;> omega
    -- Sum over a.1.support using Finset.induction_on
    have hmem_sum : ∀ s : Finset (Fin 2 →₀ ℕ), (∀ d ∈ s, d ∈ a.1.support) →
        ∃ b : veroneseSub k,
          b.1 = ∑ d ∈ s, MvPolynomial.monomial d (MvPolynomial.coeff d a.1) ∧ b ∈ rulingIdeal k := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp, Ideal.zero_mem _⟩
      | @insert d s hds ih =>
        intro hsub
        obtain ⟨b1, hb1_eq, hb1_mem⟩ := hterm d (hsub d (Finset.mem_insert_self d s))
        obtain ⟨b2, hb2_eq, hb2_mem⟩ := ih (fun x hx => hsub x (Finset.mem_insert_of_mem hx))
        exact ⟨b1 + b2, by rw [Finset.sum_insert hds]; exact congrArg₂ (· + ·) hb1_eq hb2_eq,
          Ideal.add_mem _ hb1_mem hb2_mem⟩
    obtain ⟨b, hb_eq, hb_mem⟩ := hmem_sum a.1.support (fun _ h => h)
    have : b = a := Subtype.ext (hb_eq.trans a.1.as_sum.symm)
    rwa [← this]

private lemma ruling_not_principal {k : Type*} [Field k] : ¬ (rulingIdeal k).IsPrincipal := by
  rintro ⟨⟨g, hg⟩⟩
  have hg' : rulingIdeal k = Ideal.span {g} := hg
  have hx : xEl k ∈ Ideal.span {g} := by rw [← hg']; exact Ideal.subset_span (by simp)
  have hz : zEl k ∈ Ideal.span {g} := by rw [← hg']; exact Ideal.subset_span (by simp)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hz
  have hux : g.1 * u.1 = MvPolynomial.X 0 ^ 2 := (congrArg Subtype.val hu).symm
  have hvz : g.1 * v.1 = MvPolynomial.X 0 * MvPolynomial.X 1 := (congrArg Subtype.val hv).symm
  have hge0 : ∀ d ∈ g.1.support, 1 ≤ d 0 := by
    have hgm : g ∈ rulingIdeal k := by rw [hg]; exact Ideal.subset_span (by simp)
    exact (mem_ruling_iff g).mp hgm
  have hdeg_bound : ∀ p q : MvPolynomial (Fin 2) k, p ≠ 0 → q ≠ 0 →
      (∀ d ∈ (p * q).support, d 0 + d 1 = 2) →
      ∀ d ∈ p.support, d 0 + d 1 ≤ 2 := by
    intro p q hp hq hpq
    by_contra hbad
    push Not at hbad
    let dp_max := p.support.sup (fun d => d 0 + d 1)
    let dq_max := q.support.sup (fun d => d 0 + d 1)
    obtain ⟨d0, hd0, hgt⟩ := hbad
    have hdp_ge : 3 ≤ dp_max := le_trans hgt (Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 0 + d 1) hd0)
    -- Pick lex-maximal monomial of maximal total degree in p and q!
    let Pmax := p.support.filter (fun d => d 0 + d 1 = dp_max)
    let Qmax := q.support.filter (fun d => d 0 + d 1 = dq_max)
    have hPne : Pmax.Nonempty := by
      obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup p.support (MvPolynomial.support_nonempty.mpr hp)
        (fun d => d 0 + d 1)
      exact ⟨d, Finset.mem_filter.mpr ⟨hd, hdeq.symm⟩⟩
    have hQne : Qmax.Nonempty := by
      obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup q.support (MvPolynomial.support_nonempty.mpr hq)
        (fun d => d 0 + d 1)
      exact ⟨d, Finset.mem_filter.mpr ⟨hd, hdeq.symm⟩⟩
    obtain ⟨a, ha, ha_max⟩ := Pmax.exists_mem_eq_sup hPne (fun d => d 0)
    obtain ⟨b, hb, hb_max⟩ := Qmax.exists_mem_eq_sup hQne (fun d => d 0)
    have hsum_coeff : MvPolynomial.coeff (a + b) (p * q) =
        MvPolynomial.coeff a p * MvPolynomial.coeff b q := by
      rw [MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single (a, b)]
      · intro uv huv hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        by_contra hnz
        have hu := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
        have hv := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
        have ht1 : uv.1 0 + uv.1 1 ≤ dp_max :=
          Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 0 + d 1) hu
        have ht2 : uv.2 0 + uv.2 1 ≤ dq_max :=
          Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 0 + d 1) hv
        have htot : (uv.1 0 + uv.1 1) + (uv.2 0 + uv.2 1) = dp_max + dq_max := by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have h0 : uv.1 0 + uv.2 0 = a 0 + b 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) huv; simpa using this
          have h1 : uv.1 1 + uv.2 1 = a 1 + b 1 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) huv; simpa using this
          omega
        have hu_max : uv.1 ∈ Pmax := Finset.mem_filter.mpr ⟨hu, by omega⟩
        have hv_max : uv.2 ∈ Qmax := Finset.mem_filter.mpr ⟨hv, by omega⟩
        have hu0 : uv.1 0 ≤ a 0 := by
          rw [← ha_max]; exact Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 0) hu_max
        have hv0 : uv.2 0 ≤ b 0 := by
          rw [← hb_max]; exact Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 0) hv_max
        have h0eq : uv.1 0 + uv.2 0 = a 0 + b 0 := by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) huv; simpa using this
        have h1eq : uv.1 1 + uv.2 1 = a 1 + b 1 := by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) huv; simpa using this
        have hu1 : uv.1 0 = a 0 := by omega
        have hv1 : uv.2 0 = b 0 := by omega
        have hu2 : uv.1 1 = a 1 := by
          have ha' := (Finset.mem_filter.mp ha).2
          have hu' := (Finset.mem_filter.mp hu_max).2
          omega
        have hv2 : uv.2 1 = b 1 := by omega
        apply hne
        exact Prod.ext (by ext i; fin_cases i <;> simp [hu1, hu2])
          (by ext i; fin_cases i <;> simp [hv1, hv2])
      · intro hnot
        exfalso; apply hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
    have hcoeff_ne : MvPolynomial.coeff (a + b) (p * q) ≠ 0 := by
      rw [hsum_coeff]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp ha).1)
        (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hb).1)
    have htot := hpq (a + b) (MvPolynomial.mem_support_iff.mpr hcoeff_ne)
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    simp only [Finsupp.add_apply] at htot
    omega
  -- Wait: even simpler! Show evS g has degree 2, no: g(s, t) = u(0)^{-1} s^2 and v(0) g(s, t) = st,
  -- Wait! u.1 has constant term c = coeff 0 u.1, v.1 has constant term c' = coeff 0 v.1!
  -- Compare coeff (0, 2) of g * u = s^2 -> c * coeff (2,0) g = 1, so c ≠ 0!
  -- Compare coeff (1, 1) of g * u = s^2 -> c * coeff (1,1) g = 0, so coeff (1,1) g = 0!
  -- Compare coeff (1, 1) of g * v = st  -> c' * coeff (1,1) g + c_g(0) * ... = 1, CONTRADICTION!
  -- OH MY GOD THAT'S A 6-LINE PROOF!!
  have hgu_deg : ∀ d ∈ g.1.support, d 0 + d 1 ≤ 2 := by
    apply hdeg_bound g.1 u.1
    · intro h0; rw [h0, zero_mul] at hux
      exact xEl_ne_zero (Subtype.ext hux.symm)
    · intro h0; rw [h0, mul_zero] at hux
      exact xEl_ne_zero (Subtype.ext hux.symm)
    · intro d hd
      rw [hux, MvPolynomial.X_pow_eq_monomial] at hd
      have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      subst this; simp
  have hg_supp : ∀ d ∈ g.1.support, d = Finsupp.single 0 2 ∨
      d = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro d hd
    have h0 := hge0 d hd
    have hle := hgu_deg d hd
    have hev := g.2 d hd
    obtain ⟨m, hm⟩ := hev
    have htot : d 0 + d 1 = 2 := by omega
    by_cases hd0 : d 0 = 2
    · left; ext i; fin_cases i <;> simp <;> omega
    · right; ext i; fin_cases i <;> simp <;> omega
  have hg_coeff_zero : ∀ d : Fin 2 →₀ ℕ,
      d ≠ Finsupp.single 0 2 → d ≠ Finsupp.single 0 1 + Finsupp.single 1 1 →
      MvPolynomial.coeff d g.1 = 0 := by
    intro d h1 h2
    by_contra hne
    rcases hg_supp d (MvPolynomial.mem_support_iff.mpr hne) with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  have hcoeff_mul2 : ∀ (w : MvPolynomial (Fin 2) k) (d : Fin 2 →₀ ℕ),
      d = Finsupp.single 0 2 ∨ d = Finsupp.single 0 1 + Finsupp.single 1 1 →
      MvPolynomial.coeff d (g.1 * w) = MvPolynomial.coeff d g.1 * MvPolynomial.coeff 0 w := by
    intro w d hd
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (d, 0)]
    · intro uv huv hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      by_contra hnz
      have hu := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
      have hu_ge := hge0 uv.1 hu
      have hu_tot : uv.1 0 + uv.1 1 = 2 := by
        rcases hg_supp uv.1 hu with h | h <;> rw [h] <;> simp
      have hd_tot : d 0 + d 1 = 2 := by
        rcases hd with rfl | rfl <;> simp
      have h0 : uv.1 0 + uv.2 0 = d 0 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) huv; simpa using this
      have h1 : uv.1 1 + uv.2 1 = d 1 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) huv; simpa using this
      have hv0 : uv.2 = 0 := by ext i; fin_cases i <;> simp <;> omega
      have hud : uv.1 = d := by rw [hv0, add_zero] at huv; exact huv
      exact hne (Prod.ext hud hv0)
    · intro hnot; exfalso; apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal, add_zero]
  have h20_u : MvPolynomial.coeff (Finsupp.single 0 2) g.1 * MvPolynomial.coeff 0 u.1 = 1 := by
    have := congrArg (MvPolynomial.coeff (Finsupp.single 0 2)) hux
    rw [hcoeff_mul2 u.1 _ (Or.inl rfl), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial] at this
    simpa using this
  have h11_u : MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) g.1 *
      MvPolynomial.coeff 0 u.1 = 0 := by
    have := congrArg (MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hux
    rw [hcoeff_mul2 u.1 _ (Or.inr rfl), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial] at this
    have hne : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
    simpa [hne] using this
  have h11_v : MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) g.1 *
      MvPolynomial.coeff 0 v.1 = 1 := by
    have := congrArg (MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hvz
    rw [hcoeff_mul2 v.1 _ (Or.inr rfl), MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul, mul_one, MvPolynomial.coeff_monomial] at this
    simpa using this
  have hu0_ne : MvPolynomial.coeff 0 u.1 ≠ 0 := right_ne_zero_of_mul (by rw [h20_u]; exact one_ne_zero)
  have hg11_zero : MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) g.1 = 0 :=
    (mul_eq_zero.mp h11_u).resolve_right hu0_ne
  rw [hg11_zero, zero_mul] at h11_v
  exact zero_ne_one h11_v

theorem OMA.solution : type_of% @OMA.S_mo_304458.main := by
  intro k _
  have hdom : IsDomain (veroneseSub k) :=
    Subalgebra.isDomain (veroneseSub k)
  have hrel : xEl k * yEl k = zEl k ^ 2 := by
    apply Subtype.ext
    change MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 = (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2
    ring
  have hmem := mem_ruling_iff (k := k)
  have hprime : (rulingIdeal k).IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : veroneseSub k) ∈ rulingIdeal k := by rw [htop]; trivial
      have := (hmem 1).mp h1 0 (by simp [MvPolynomial.support_one])
      simp at this
    · intro a b hab
      by_contra hneither
      push Not at hneither
      have hna : ∃ d ∈ a.1.support, d 0 = 0 := by
        by_contra hall; push Not at hall
        exact hneither.1 ((hmem a).mpr fun d hd => by have := hall d hd; omega)
      have hnb : ∃ d ∈ b.1.support, d 0 = 0 := by
        by_contra hall; push Not at hall
        exact hneither.2 ((hmem b).mpr fun d hd => by have := hall d hd; omega)
      let evT : MvPolynomial (Fin 2) k →+* Polynomial k :=
        MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then 0 else Polynomial.X)
      have hev_nz : ∀ p : MvPolynomial (Fin 2) k, (∃ d ∈ p.support, d 0 = 0) → evT p ≠ 0 := by
        intro p ⟨d, hd, hd0⟩ heq
        have hcd : (evT p).coeff (d 1) = MvPolynomial.coeff d p := by
          conv_lhs => rw [p.as_sum]
          rw [map_sum, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single d]
          · simp [evT, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, hd0]
          · intro e he hne
            simp only [evT, MvPolynomial.eval₂Hom_monomial]
            rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
            by_cases he0 : e 0 = 0
            · simp only [Fin.isValue, ↓reduceIte, he0, pow_zero, one_mul,
                one_ne_zero, Polynomial.coeff_C_mul_X_pow]
              have hne1 : e 1 ≠ d 1 := by
                intro h1eq; apply hne; apply Finsupp.ext; intro i
                fin_cases i <;> simp [he0, hd0, h1eq]
              simp [hne1.symm]
            · simp [zero_pow he0]
          · intro hnot; exact absurd hd hnot
        rw [heq, Polynomial.coeff_zero] at hcd
        exact MvPolynomial.mem_support_iff.mp hd hcd.symm
      have hev_zero : ∀ p ∈ rulingIdeal k, evT p.1 = 0 := by
        intro p hp
        conv_lhs => rw [p.1.as_sum]
        rw [map_sum]
        apply Finset.sum_eq_zero; intro d hd
        have hd0 : 1 ≤ d 0 := (hmem p).mp hp d hd
        simp [evT, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
          zero_pow (by omega : d 0 ≠ 0)]
      have hprod0 : evT a.1 * evT b.1 = 0 := by
        rw [← map_mul]; exact hev_zero (a * b) hab
      rcases mul_eq_zero.mp hprod0 with ha0 | hb0
      · exact hev_nz a.1 hna ha0
      · exact hev_nz b.1 hnb hb0
  have hne_bot : rulingIdeal k ≠ ⊥ := by
    intro hbot
    have hx : xEl k ∈ rulingIdeal k := Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at hx
    exact xEl_ne_zero hx
  have hnot_princ := ruling_not_principal (k := k)
  have hsym : symSquare k = Ideal.span {xEl k} := by
    apply le_antisymm
    · intro a ha
      have hdiv : ∃ q : veroneseSub k, q * xEl k = a := by
        let qval : MvPolynomial (Fin 2) k :=
          ∑ d ∈ a.1.support, MvPolynomial.monomial (d - Finsupp.single (0 : Fin 2) 2) (MvPolynomial.coeff d a.1)
        have hq_mem : qval ∈ veroneseSub k := by
          intro e he
          have hsupp : e ∈ a.1.support.biUnion (fun d =>
              (MvPolynomial.monomial (d - Finsupp.single (0 : Fin 2) 2) (MvPolynomial.coeff d a.1)).support) := by
            exact MvPolynomial.support_sum he
          rw [Finset.mem_biUnion] at hsupp
          obtain ⟨d, hd, hde⟩ := hsupp
          have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hde)
          subst heq
          have hd0 : 2 ≤ d 0 := ha d hd
          have hev := a.2 d hd
          have h0 : ((d - Finsupp.single (0 : Fin 2) 2) : Fin 2 →₀ ℕ) 0 = d 0 - 2 := by simp
          have h1 : ((d - Finsupp.single (0 : Fin 2) 2) : Fin 2 →₀ ℕ) 1 = d 1 := by simp
          rw [h0, h1]
          obtain ⟨m, hm⟩ := hev
          exact ⟨m - 1, by omega⟩
        refine ⟨⟨qval, hq_mem⟩, Subtype.ext ?_⟩
        change qval * MvPolynomial.X 0 ^ 2 = a.1
        rw [Finset.sum_mul, MvPolynomial.X_pow_eq_monomial]
        conv_rhs => rw [a.1.as_sum]
        apply Finset.sum_congr rfl; intro d hd
        have hd0 : 2 ≤ d 0 := ha d hd
        rw [MvPolynomial.monomial_mul, mul_one]
        congr 1; congr 1; apply Finsupp.ext; intro i; fin_cases i <;> simp <;> omega
      obtain ⟨q, rfl⟩ := hdiv
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · refine Ideal.span_le.mpr ?_
      rintro _ rfl d hd
      change d ∈ (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) k).support at hd
      rw [MvPolynomial.X_pow_eq_monomial] at hd
      have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      subst this; simp
  have hsq_eq : rulingIdeal k ^ 2 = Ideal.span {xEl k} * vertexIdeal k := by
    have hgen : rulingIdeal k ^ 2 = Ideal.span {xEl k * xEl k, xEl k * zEl k, zEl k * zEl k} := by
      rw [pow_two, rulingIdeal, Ideal.span_mul_span']
      congr 1; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
        · left; rfl
        · right; left; rfl
        · right; left; exact mul_comm _ _
        · right; right; rfl
      · rintro (rfl | rfl | rfl)
        · exact ⟨xEl k, Or.inl rfl, xEl k, Or.inl rfl, rfl⟩
        · exact ⟨xEl k, Or.inl rfl, zEl k, Or.inr rfl, rfl⟩
        · exact ⟨zEl k, Or.inr rfl, zEl k, Or.inr rfl, rfl⟩
    have hgen2 : Ideal.span {xEl k} * vertexIdeal k =
        Ideal.span {xEl k * xEl k, xEl k * yEl k, xEl k * zEl k} := by
      rw [vertexIdeal, Ideal.span_mul_span']
      congr 1; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl, b, rfl | rfl | rfl, rfl⟩
        · left; rfl
        · right; left; rfl
        · right; right; rfl
      · rintro (rfl | rfl | rfl)
        · exact ⟨xEl k, rfl, xEl k, Or.inl rfl, rfl⟩
        · exact ⟨xEl k, rfl, yEl k, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨xEl k, rfl, zEl k, Or.inr (Or.inr rfl), rfl⟩
    rw [hgen, hgen2]
    have hz2 : zEl k * zEl k = xEl k * yEl k := by rw [← sq, ← hrel]
    rw [hz2]
    congr 1; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hsq_le : rulingIdeal k ^ 2 ≤ Ideal.span {xEl k} := by
    rw [hsq_eq]; exact Ideal.mul_le_left
  have hy_princ : ∀ a ∈ rulingIdeal k, yEl k * a ∈ Ideal.span {zEl k} := by
    intro a ha
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ ha
    · rintro _ (rfl | rfl)
      · rw [mul_comm, hrel, pow_two]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · intro u v _ _ hu hv; rw [mul_add]; exact Ideal.add_mem _ hu hv
    · intro r u _ hu; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hu
  have hx_princ : ∀ a ∈ rulingIdeal k, xEl k * a ∈ Ideal.span {xEl k} :=
    fun a _ => Ideal.mul_mem_right a _ (Ideal.subset_span (by simp))
  exact ⟨hdom, hrel, hprime, hne_bot, hnot_princ, hsym, hsq_eq, hsq_le, hy_princ, hx_princ,
    fun g hg => hnot_princ ⟨g, hg⟩, hmem⟩
