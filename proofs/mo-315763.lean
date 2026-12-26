import OMAStatements.S_mo_315763

open MvPolynomial

namespace OMA.Proof_mo_315763

private lemma signInv_monomial {K : Type*} [CommRing K] (d : Fin 2 →₀ ℕ) (c : K) :
    OMA.S_mo_315763.signInv K (monomial d c) = monomial d ((-1 : K) ^ (d 0 + d 1) * c) := by
  rw [OMA.S_mo_315763.signInv, aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_two]
  simp only [algebraMap_eq, smul_eq_C_mul, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  have h1 : (-MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ d 0 =
      C ((-1 : K) ^ d 0) * MvPolynomial.X 0 ^ d 0 := by
    rw [show (-MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = C (-1) * MvPolynomial.X 0 by simp,
        mul_pow, map_pow]
  have h2 : (-MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ d 1 =
      C ((-1 : K) ^ d 1) * MvPolynomial.X 1 ^ d 1 := by
    rw [show (-MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = C (-1) * MvPolynomial.X 1 by simp,
        mul_pow, map_pow]
  rw [h1, h2]
  have hc : ((-1 : K) ^ (d 0 + d 1) * c) = c * (-1 : K) ^ d 0 * (-1 : K) ^ d 1 := by
    rw [pow_add]; ring
  rw [hc, map_mul, map_mul]
  ring

private lemma even_deg_of_mem_quadCone {K : Type*} [Field K] (hchar : (2 : K) ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : f ∈ OMA.S_mo_315763.quadCone K)
    {d : Fin 2 →₀ ℕ} (hd : coeff d f ≠ 0) :
    Even (d 0 + d 1) := by
  have heq : coeff d (OMA.S_mo_315763.signInv K f) = coeff d f := by
    exact congrArg (coeff d) hf
  rw [f.as_sum, map_sum, coeff_sum] at heq
  have hterm : ∀ e ∈ f.support, coeff d (OMA.S_mo_315763.signInv K (monomial e (coeff e f))) =
      if e = d then (-1 : K) ^ (d 0 + d 1) * coeff d f else 0 := by
    intro e _
    rw [signInv_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at heq
  have hmem : d ∈ f.support := mem_support_iff.mpr hd
  rw [if_pos hmem] at heq
  rw [← f.as_sum] at heq
  rcases Nat.even_or_odd (d 0 + d 1) with he | ho
  · exact he
  · rw [ho.neg_one_pow] at heq
    have : (2 : K) * coeff d f = 0 := by
      have h1 : -coeff d f = coeff d f := by simpa using heq
      linear_combination -h1
    rcases mul_eq_zero.mp this with h2 | hc
    · exact (hchar h2).elim
    · exact (hd hc).elim

private lemma totalDegree_eq_sum_fin2 (d : Fin 2 →₀ ℕ) : d.sum (fun _ n => n) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private lemma isUnit_of_totalDegree_zero {K : Type*} [Field K]
    (a : OMA.S_mo_315763.quadCone K) (ha : a.val ≠ 0) (hd : a.val.totalDegree = 0) :
    IsUnit a := by
  have hc : a.val = C (coeff 0 a.val) := by
    ext d
    by_cases h0 : d = 0
    · subst h0; simp
    · rw [coeff_C, if_neg (Ne.symm h0)]
      by_contra hne
      have hle : d.sum (fun _ n => n) ≤ a.val.totalDegree :=
        Finset.le_sup (f := fun s => s.sum fun _ e => e) (mem_support_iff.mpr hne)
      rw [hd] at hle
      have hsum : d.sum (fun _ n => n) = 0 := Nat.eq_zero_of_le_zero hle
      rw [totalDegree_eq_sum_fin2] at hsum
      apply h0
      ext i
      fin_cases i
      · change d 0 = 0; omega
      · change d 1 = 0; omega
  have hne : coeff 0 a.val ≠ 0 := by
    intro h0
    apply ha
    rw [hc, h0, map_zero]
  have hinv_mem : C (coeff 0 a.val)⁻¹ ∈ OMA.S_mo_315763.quadCone K := by
    change OMA.S_mo_315763.signInv K (C (coeff 0 a.val)⁻¹) = C (coeff 0 a.val)⁻¹
    simp [OMA.S_mo_315763.signInv]
  refine ⟨⟨a, ⟨C (coeff 0 a.val)⁻¹, hinv_mem⟩, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    change a.val * C (coeff 0 a.val)⁻¹ = 1
    calc a.val * C (coeff 0 a.val)⁻¹
        = C (coeff 0 a.val) * C (coeff 0 a.val)⁻¹ := by congr 1
      _ = C (coeff 0 a.val * (coeff 0 a.val)⁻¹) := (map_mul _ _ _).symm
      _ = 1 := by rw [mul_inv_cancel₀ hne, map_one]
  · apply Subtype.ext
    change C (coeff 0 a.val)⁻¹ * a.val = 1
    calc C (coeff 0 a.val)⁻¹ * a.val
        = C (coeff 0 a.val)⁻¹ * C (coeff 0 a.val) := by congr 1
      _ = C ((coeff 0 a.val)⁻¹ * coeff 0 a.val) := (map_mul _ _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

private lemma not_dvd_V {K : Type*} [Field K] :
    ¬ (OMA.S_mo_315763.elemU K ∣ OMA.S_mo_315763.elemV K) := by
  rintro ⟨q, hq⟩
  have hq' : (X 0 : MvPolynomial (Fin 2) K) * X 1 = X 0 ^ 2 * q.val :=
    congrArg Subtype.val hq
  let ev : MvPolynomial (Fin 2) K →+* Polynomial K :=
    eval₂Hom (Polynomial.C) (fun i => if i = 0 then Polynomial.X else 1)
  have hev := congrArg ev hq'
  simp only [ev, map_mul, map_pow, eval₂Hom_X', ↓reduceIte] at hev
  rw [if_neg (by decide : (1 : Fin 2) ≠ 0), mul_one] at hev
  have hcoeff := congrArg (fun p : Polynomial K => p.coeff 1) hev
  rw [Polynomial.coeff_X_one] at hcoeff
  have h2 : (Polynomial.X ^ 2 * ev q.val).coeff 1 = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    simp
  rw [h2] at hcoeff
  exact one_ne_zero hcoeff

private lemma elemU_totalDegree {K : Type*} [Field K] :
    (OMA.S_mo_315763.elemU K).val.totalDegree = 2 := by
  have h : (OMA.S_mo_315763.elemU K).val = X (0 : Fin 2) ^ 2 := rfl
  rw [h, totalDegree_X_pow]

end OMA.Proof_mo_315763

theorem OMA.solution : type_of% @OMA.S_mo_315763.main := by
  intro K _ hchar
  have hrel : OMA.S_mo_315763.elemU K * OMA.S_mo_315763.elemW K =
      OMA.S_mo_315763.elemV K * OMA.S_mo_315763.elemV K := by
    apply Subtype.ext
    change (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) K) *
        (MvPolynomial.X (1 : Fin 2) ^ 2) =
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) *
        (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))
    ring
  have hU_ne : (OMA.S_mo_315763.elemU K).val ≠ 0 := by
    have hdeg := OMA.Proof_mo_315763.elemU_totalDegree (K := K)
    intro h0
    rw [h0, MvPolynomial.totalDegree_zero] at hdeg
    omega
  have hnot_unit : ¬ IsUnit (OMA.S_mo_315763.elemU K) := by
    rintro ⟨u, hu⟩
    have hmul : (OMA.S_mo_315763.elemU K).val * (u⁻¹ : (OMA.S_mo_315763.quadCone K)ˣ).val.val = 1 := by
      have : OMA.S_mo_315763.elemU K * (u⁻¹ : (OMA.S_mo_315763.quadCone K)ˣ).val = 1 := by
        rw [← hu]; exact u.mul_inv
      exact congrArg Subtype.val this
    have hv_ne : (u⁻¹ : (OMA.S_mo_315763.quadCone K)ˣ).val.val ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
    have hdeg := congrArg MvPolynomial.totalDegree hmul
    rw [MvPolynomial.totalDegree_mul_of_isDomain hU_ne hv_ne,
        OMA.Proof_mo_315763.elemU_totalDegree, MvPolynomial.totalDegree_one] at hdeg
    omega
  have hirr : Irreducible (OMA.S_mo_315763.elemU K) := by
    refine ⟨hnot_unit, ?_⟩
    intro a b hab
    have hval : (OMA.S_mo_315763.elemU K).val = a.val * b.val := congrArg Subtype.val hab
    have ha_ne : a.val ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hval; exact hU_ne hval
    have hb_ne : b.val ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hval; exact hU_ne hval
    have hdeg : a.val.totalDegree + b.val.totalDegree = 2 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain ha_ne hb_ne, ← hval,
          OMA.Proof_mo_315763.elemU_totalDegree]
    have ha_even : Even a.val.totalDegree := by
      by_cases ha0 : a.val.totalDegree = 0
      · rw [ha0]; exact ⟨0, rfl⟩
      · have hex : ∃ d ∈ a.val.support, d.sum (fun _ e => e) = a.val.totalDegree := by
          obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup'
            (MvPolynomial.support_nonempty.mpr ha_ne) (fun s => s.sum fun _ e => e)
          refine ⟨d, hd, ?_⟩
          rw [MvPolynomial.totalDegree, ← Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr ha_ne)]
          exact hmax.symm
        obtain ⟨d, hd, hdeq⟩ := hex
        have he := OMA.Proof_mo_315763.even_deg_of_mem_quadCone hchar a.property
          (MvPolynomial.mem_support_iff.mp hd)
        rw [← OMA.Proof_mo_315763.totalDegree_eq_sum_fin2, hdeq] at he
        exact he
    rcases ha_even with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · left
      exact OMA.Proof_mo_315763.isUnit_of_totalDegree_zero a ha_ne (by omega)
    · right
      have hb0 : b.val.totalDegree = 0 := by omega
      exact OMA.Proof_mo_315763.isUnit_of_totalDegree_zero b hb_ne hb0
  have hnot_prime : ¬ Prime (OMA.S_mo_315763.elemU K) := by
    intro hp
    have hdvd : OMA.S_mo_315763.elemU K ∣ OMA.S_mo_315763.elemV K * OMA.S_mo_315763.elemV K :=
      ⟨OMA.S_mo_315763.elemW K, hrel.symm⟩
    rcases hp.2.2 _ _ hdvd with h | h
    · exact OMA.Proof_mo_315763.not_dvd_V h
    · exact OMA.Proof_mo_315763.not_dvd_V h
  have hnot_ufd : ¬ UniqueFactorizationMonoid (OMA.S_mo_315763.quadCone K) := by
    intro hufd
    exact hnot_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
  exact ⟨hrel, hirr, hnot_prime, hnot_ufd⟩
