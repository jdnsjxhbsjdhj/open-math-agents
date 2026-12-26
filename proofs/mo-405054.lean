import OMAStatements.S_mo_405054

open OMA.S_mo_405054
open LaurentPolynomial CategoryTheory CategoryTheory.Limits

private theorem factors_unique {a b i j : ℤ} (ha : a ≠ 0)
    (h : C a * T i = C b * T j) : b = a ∧ j = i := by
  have h' := congrArg (fun p : LaurentPolynomial ℤ => p.coeff i) h
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T] at h'
  change (Finsupp.single i a) i = (Finsupp.single j b) i at h'
  by_cases hij : i = j
  · subst j
    exact ⟨by simpa only [Finsupp.single_apply, if_true] using h'.symm, rfl⟩
  · exact (ha (by simpa only [Finsupp.single_apply, if_true, if_neg (Ne.symm hij)] using h')).elim

open Polynomial in
private theorem units_form (u : (LaurentPolynomial ℤ)ˣ) :
    ∃ a i : ℤ, (a = 1 ∨ a = -1) ∧ u.val = LaurentPolynomial.C a * T i := by
  obtain ⟨n, p, hp⟩ := exists_T_pow u.val
  obtain ⟨m, q, hq⟩ := exists_T_pow (u⁻¹).val
  have h : p * q = (X : Polynomial ℤ) ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, Nat.cast_add, T_add]
    calc
      _ = (u.val * (u⁻¹).val) * (T n * T m) := by ac_rfl
      _ = _ := by rw [u.mul_inv, one_mul]
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow Polynomial.prime_X (n + m)).mp ⟨q, h.symm⟩
  obtain ⟨v, hv⟩ := hi.symm
  obtain ⟨a, ha, hva⟩ := Polynomial.isUnit_iff.mp v.isUnit
  refine ⟨a, (i : ℤ) - n, Int.isUnit_iff.mp ha, ?_⟩
  rw [← IsUnit.mul_left_inj (isUnit_T n), mul_T_assoc, sub_add_cancel, ← hp, ← hv,
    ← hva, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C, mul_comm]

private theorem fixes_C (f : LaurentPolynomial ℤ ≃+* LaurentPolynomial ℤ) (a : ℤ) :
    f (C a) = C a := by
  rw [show C a = (a : LaurentPolynomial ℤ) from map_intCast C a]
  exact map_intCast f a

private theorem image_T (f : LaurentPolynomial ℤ ≃+* LaurentPolynomial ℤ)
    (a k : ℤ) (ha : a = 1 ∨ a = -1) (h : f (T 1) = C a * T k) :
    ∀ n : ℤ, f (T n) = C (a ^ n.natAbs) * T (k * n) := by
  have hpos (m : ℕ) : f (T (m : ℤ)) = C (a ^ m) * T (k * m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, T_add, map_mul, ih, h, pow_succ, map_mul, mul_add, mul_one, T_add]
      ac_rfl
  intro n
  cases n with
  | ofNat m => simpa using hpos m
  | negSucc m =>
    let d : ℕ := m + 1
    change f (T (-(d : ℤ))) = C (a ^ d) * T (k * -(d : ℤ))
    have hs : (a ^ d) * (a ^ d) = 1 := by
      rw [← mul_pow, show a * a = 1 by rcases ha with rfl | rfl <;> decide]
      simp
    have hp : f (T (d : ℤ)) * f (T (-(d : ℤ))) = 1 := by
      rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
    have hq : f (T (d : ℤ)) * (C (a ^ d) * T (k * -(d : ℤ))) = 1 := by
      rw [hpos]
      calc
        _ = (C (a ^ d) * C (a ^ d)) * (T (k * d) * T (k * -(d : ℤ))) := by ac_rfl
        _ = 1 := by rw [← map_mul, hs, ← T_add, mul_neg, add_neg_cancel, T_zero, map_one, one_mul]
    have hv : IsUnit (f (T (d : ℤ))) := by
      exact IsUnit.of_mul_eq_one _ hp
    exact hv.mul_left_cancel (hp.trans hq.symm)

theorem OMA.solution : type_of% @OMA.S_mo_405054.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨a, k, ha, hk⟩ := units_form u
    refine ⟨a, k, ha, hk, ?_⟩
    intro b j _ hj
    apply factors_unique _ (hk.symm.trans hj)
    rcases ha with rfl | rfl <;> decide
  · intro f
    have ut : IsUnit (T 1 : LaurentPolynomial ℤ) := isUnit_T 1
    obtain ⟨u, hu⟩ := ut.map f.toRingHom
    obtain ⟨a, k, ha, hk⟩ := units_form u
    have hf : f (T 1) = C a * T k := hu.symm.trans hk
    obtain ⟨w, hw⟩ := ut.map f.symm.toRingHom
    obtain ⟨b, j, hb, hj⟩ := units_form w
    have hg : f.symm (T 1) = C b * T j := hw.symm.trans hj
    have he : C (1 : ℤ) * T 1 = C (b * a ^ j.natAbs) * T (k * j) := by
      rw [map_one, one_mul, ← f.apply_symm_apply (T 1), hg, map_mul, fixes_C,
        image_T f a k ha hf, ← mul_assoc, ← map_mul]
    have hkj := (factors_unique (by decide) he).2
    have hk' : k = 1 ∨ k = -1 := by
      have hh : k ∣ (1 : ℤ) := ⟨j, hkj.symm⟩
      exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hh)
    refine ⟨⟨a, ha, ?_⟩, ?_⟩
    · rcases hk' with rfl | rfl
      · exact Or.inl hf
      · exact Or.inr hf
    intro h
    have hf' : f (T 1) = C (1 : ℤ) * T 1 := by simpa using h
    apply RingEquiv.ext
    intro x
    change f x = x
    induction x using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq]
    | C_mul_T n r =>
      rw [map_mul, fixes_C, image_T f 1 1 (Or.inl rfl) hf']
      simp
  · intro D _ _ _ R₁ R₂ S₁ S₂ α hadd hmul hneg hzero hone
    let e : R₁ ≅ R₂ := yoneda.preimageIso α
    have hh (X : D) (a : X ⟶ R₁) : α.hom.app (Opposite.op X) a = a ≫ e.hom := by
      have he : yoneda.map e.hom = α.hom := Functor.map_preimage _ _
      rw [← he]
      rfl
    have hl {X : D} (a b : X ⟶ R₁) :
        prod.lift a b ≫ prod.map e.hom e.hom = prod.lift (a ≫ e.hom) (b ≫ e.hom) := by
      ext <;> simp
    have hF : IsCommRingObjHom S₁ S₂ e.hom := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa only [hh, ← hl, ← Category.assoc, prod.lift_fst_snd, Category.id_comp] using
          hadd (R₁ ⨯ R₁) prod.fst prod.snd
      · simpa only [hh, ← hl, ← Category.assoc, prod.lift_fst_snd, Category.id_comp] using
          hmul (R₁ ⨯ R₁) prod.fst prod.snd
      · simpa [hh] using hneg R₁ (𝟙 R₁)
      · have ht : terminal.from (⊤_ D) = 𝟙 _ := Subsingleton.elim _ _
        simpa [hh, ht] using hzero (⊤_ D)
      · have ht : terminal.from (⊤_ D) = 𝟙 _ := Subsingleton.elim _ _
        simpa [hh, ht] using hone (⊤_ D)
    have hG : IsCommRingObjHom S₂ S₁ e.inv := by
      obtain ⟨ha, hm, hn, hz, ho⟩ := hF
      have hrev (p : R₁ ⨯ R₁ ⟶ R₁) (q : R₂ ⨯ R₂ ⟶ R₂)
          (h : p ≫ e.hom = prod.map e.hom e.hom ≫ q) :
          q ≫ e.inv = prod.map e.inv e.inv ≫ p := by
        have hc := congrArg (fun t => prod.map e.inv e.inv ≫ t ≫ e.inv) h
        change prod.map e.inv e.inv ≫ (p ≫ e.hom) ≫ e.inv =
          prod.map e.inv e.inv ≫ (prod.map e.hom e.hom ≫ q) ≫ e.inv at hc
        simpa [Category.assoc] using hc.symm
      refine ⟨hrev _ _ ha, hrev _ _ hm, ?_, ?_, ?_⟩
      · have hc := congrArg (fun t => e.inv ≫ t ≫ e.inv) hn
        change e.inv ≫ (S₁.neg ≫ e.hom) ≫ e.inv =
          e.inv ≫ (e.hom ≫ S₂.neg) ≫ e.inv at hc
        simpa [Category.assoc] using hc.symm
      · rw [← hz, Category.assoc, e.hom_inv_id, Category.comp_id]
      · rw [← ho, Category.assoc, e.hom_inv_id, Category.comp_id]
    refine ⟨e, ⟨hF, hG, hh⟩, ?_⟩
    intro e' he'
    apply Iso.ext
    simpa using (he'.2.2 R₁ (𝟙 R₁)).symm.trans (hh R₁ (𝟙 R₁))
  · intro D _ _ _ R S₁ S₂ ha hm hn hz ho
    have ha' : S₁.add = S₂.add := by simpa using ha (X := R ⨯ R) prod.fst prod.snd
    have hm' : S₁.mul = S₂.mul := by simpa using hm (X := R ⨯ R) prod.fst prod.snd
    have hn' : S₁.neg = S₂.neg := by simpa using hn (𝟙 R)
    cases S₁
    cases S₂
    congr
