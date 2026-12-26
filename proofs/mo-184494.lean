import OMAStatements.S_mo_184494
import Mathlib

namespace OMA.P_mo_184494

open OMA.S_mo_184494

lemma unit_laurent_iff {K : Type*} [CommRing K] [IsDomain K] (f : LaurentPolynomial K) :
    IsUnit f ↔ ∃ (c : Kˣ) (n : ℤ), f = LaurentPolynomial.C (c : K) * LaurentPolynomial.T n := by
  constructor
  · rintro ⟨⟨f', g, hfg, hgf⟩, rfl⟩
    have hf0 : f'.coeff.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
      have hz : f' = 0 := by ext a; simp [h]
      rw [hz, zero_mul] at hfg; exact zero_ne_one hfg
    have hg0 : g.coeff.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
      have hz : g = 0 := by ext a; simp [h]
      rw [hz, mul_zero] at hfg; exact zero_ne_one hfg
    set fmax := f'.coeff.support.max' hf0
    set fmin := f'.coeff.support.min' hf0
    set gmax := g.coeff.support.max' hg0
    set gmin := g.coeff.support.min' hg0
    have hcoeff_max : (f' * g).coeff (fmax + gmax) = f'.coeff fmax * g.coeff gmax := by
      rw [AddMonoidAlgebra.coeff_mul]
      simp only [Finsupp.sum]
      rw [Finset.sum_eq_single fmax]
      · rw [Finset.sum_eq_single gmax]
        · simp
        · intro b hb hne
          have hlt : b < gmax := lt_of_le_of_ne (Finset.le_max' _ b hb) hne
          have hsum_ne : fmax + b ≠ fmax + gmax := by omega
          simp [hsum_ne]
        · intro h; exact absurd (Finset.max'_mem _ hg0) h
      · intro a ha hne
        have hlt : a < fmax := lt_of_le_of_ne (Finset.le_max' _ a ha) hne
        refine Finset.sum_eq_zero fun b hb => ?_
        have hble : b ≤ gmax := Finset.le_max' _ b hb
        have hsum_ne : a + b ≠ fmax + gmax := by omega
        simp [hsum_ne]
      · intro h; exact absurd (Finset.max'_mem _ hf0) h
    have hcoeff_min : (f' * g).coeff (fmin + gmin) = f'.coeff fmin * g.coeff gmin := by
      rw [AddMonoidAlgebra.coeff_mul]
      simp only [Finsupp.sum]
      rw [Finset.sum_eq_single fmin]
      · rw [Finset.sum_eq_single gmin]
        · simp
        · intro b hb hne
          have hgt : gmin < b := lt_of_le_of_ne (Finset.min'_le _ b hb) (Ne.symm hne)
          have hsum_ne : fmin + b ≠ fmin + gmin := by omega
          simp [hsum_ne]
        · intro h; exact absurd (Finset.min'_mem _ hg0) h
      · intro a ha hne
        have hgt : fmin < a := lt_of_le_of_ne (Finset.min'_le _ a ha) (Ne.symm hne)
        refine Finset.sum_eq_zero fun b hb => ?_
        have hble : gmin ≤ b := Finset.min'_le _ b hb
        have hsum_ne : a + b ≠ fmin + gmin := by omega
        simp [hsum_ne]
      · intro h; exact absurd (Finset.min'_mem _ hf0) h
    have hmax_nz : (f' * g).coeff (fmax + gmax) ≠ 0 := by
      rw [hcoeff_max]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hf0))
        (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hg0))
    have hmin_nz : (f' * g).coeff (fmin + gmin) ≠ 0 := by
      rw [hcoeff_min]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hf0))
        (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hg0))
    have hmax_eq : fmax + gmax = 0 := by
      by_contra hne
      apply hmax_nz
      rw [hfg]
      change (AddMonoidAlgebra.single (0 : ℤ) (1 : K)).coeff (fmax + gmax) = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
    have hmin_eq : fmin + gmin = 0 := by
      by_contra hne
      apply hmin_nz
      rw [hfg]
      change (AddMonoidAlgebra.single (0 : ℤ) (1 : K)).coeff (fmin + gmin) = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
    have hf_le : fmin ≤ fmax := Finset.min'_le _ fmax (Finset.max'_mem _ hf0)
    have hg_le : gmin ≤ gmax := Finset.min'_le _ gmax (Finset.max'_mem _ hg0)
    have hf_eq : fmin = fmax := by omega
    have hsupp : f'.coeff.support = {fmax} := by
      ext a; simp only [Finset.mem_singleton]
      constructor
      · intro ha
        have h1 : fmin ≤ a := Finset.min'_le _ a ha
        have h2 : a ≤ fmax := Finset.le_max' _ a ha
        omega
      · intro ha; rw [ha]; exact Finset.max'_mem _ hf0
    have hprod1 : f'.coeff fmax * g.coeff gmax = 1 := by
      rw [← hcoeff_max, hmax_eq, hfg]
      change (AddMonoidAlgebra.single (0 : ℤ) (1 : K)).coeff 0 = 1
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    have hunit : IsUnit (f'.coeff fmax) := ⟨⟨f'.coeff fmax, g.coeff gmax, hprod1, by rw [mul_comm, hprod1]⟩, rfl⟩
    rcases hunit with ⟨c, hc⟩
    refine ⟨c, fmax, ?_⟩
    have hfeq : f' = AddMonoidAlgebra.single fmax (f'.coeff fmax) := by
      ext a
      rw [AddMonoidAlgebra.coeff_single]
      by_cases ha : a = fmax
      · subst ha; simp
      · have hnot : a ∉ f'.coeff.support := by rw [hsupp]; simp [ha]
        rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_eq_of_ne ha]
    change f' = LaurentPolynomial.C (c : K) * LaurentPolynomial.T fmax
    rw [hfeq, ← hc]
    change AddMonoidAlgebra.single fmax (c : K) =
      (AddMonoidAlgebra.single (0 : ℤ) (c : K)) * (AddMonoidAlgebra.single fmax (1 : K))
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  · rintro ⟨c, n, rfl⟩
    refine ⟨⟨LaurentPolynomial.C (c : K) * LaurentPolynomial.T n,
      LaurentPolynomial.C ((c⁻¹ : Kˣ) : K) * LaurentPolynomial.T (-n), ?_, ?_⟩, rfl⟩
    · calc (LaurentPolynomial.C (c : K) * LaurentPolynomial.T n) *
            (LaurentPolynomial.C ((c⁻¹ : Kˣ) : K) * LaurentPolynomial.T (-n))
          = LaurentPolynomial.C ((c : K) * ((c⁻¹ : Kˣ) : K)) * (LaurentPolynomial.T n * LaurentPolynomial.T (-n)) := by
            rw [map_mul]; ring
        _ = 1 := by rw [Units.mul_inv c, map_one, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
    · calc (LaurentPolynomial.C ((c⁻¹ : Kˣ) : K) * LaurentPolynomial.T (-n)) *
            (LaurentPolynomial.C (c : K) * LaurentPolynomial.T n)
          = LaurentPolynomial.C (((c⁻¹ : Kˣ) : K) * (c : K)) * (LaurentPolynomial.T (-n) * LaurentPolynomial.T n) := by
            rw [map_mul]; ring
        _ = 1 := by rw [Units.inv_mul c, map_one, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one]

end OMA.P_mo_184494

open OMA.P_mo_184494 OMA.S_mo_184494 in
theorem OMA.solution : type_of% @OMA.S_mo_184494.main := by
  intro K _ _ f p F _ a b
  refine ⟨unit_laurent_iff f, fun z => by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero],
    ?_, ?_, ?_, ?_⟩
  · intro c n h
    have h0 : Complex.exp (2 * Real.pi * Complex.I) = 1 := Complex.exp_two_pi_mul_I
    have h1 : Complex.exp (1 + 2 * Real.pi * Complex.I) = Complex.exp 1 := by
      rw [Complex.exp_add, h0, mul_one]
    have hc_ne : c ≠ 0 := by
      intro hc0
      have := h 1 one_ne_zero
      rw [hc0, zero_mul] at this
      exact Complex.exp_ne_zero 1 this
    have hz_ne : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 := fun k hk => by
      have hre := congrArg Complex.re hk
      simp at hre
    have hval : ∀ k : ℕ, ((1 : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I)) ^ n = 1 ^ n := fun k => by
      have hk := h (1 + (k : ℂ) * (2 * Real.pi * Complex.I)) (hz_ne k)
      have h1' := h 1 one_ne_zero
      have hexp : Complex.exp (1 + (k : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp 1 := by
        rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      rw [hexp, h1'] at hk
      exact mul_left_cancel₀ hc_ne hk.symm
    cases n with
    | ofNat m =>
      cases m with
      | zero =>
        have ha := h 1 one_ne_zero
        have hb := h 2 (by norm_num)
        simp only [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero, mul_one] at ha hb
        have hdiff : Complex.exp 2 = Complex.exp 1 := hb.trans ha.symm
        have hre : (Complex.exp 2).re = (Complex.exp 1).re := congrArg Complex.re hdiff
        have hexp_r : ∀ r : ℝ, (Complex.exp (r : ℂ)).re = Real.exp r := fun r => by
          rw [← Complex.ofReal_exp, Complex.ofReal_re]
        have hre2 : Real.exp 2 = Real.exp 1 := by
          simpa using (hexp_r 2).symm.trans (hre.trans (hexp_r 1))
        have := Real.exp_injective hre2
        norm_num at this
      | succ m =>
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hroot : ∀ k : ℕ, (1 + (k : ℂ) * (2 * Real.pi * Complex.I)) ^ (m + 1) - 1 = 0 := fun k => by
          have := hval k
          simp only [Int.ofNat_eq_natCast, zpow_natCast, one_pow] at this
          exact sub_eq_zero.mpr this
        let P : Polynomial ℂ := Polynomial.X ^ (m + 1) - 1
        have hPne : P ≠ 0 := by
          intro hP
          have hdeg := congrArg (fun q : Polynomial ℂ => q.coeff (m + 1)) hP
          simp [P, Polynomial.coeff_one] at hdeg
        have hinj : Function.Injective (fun k : ℕ => (1 : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I)) := by
          intro i j hij
          have him := congrArg Complex.im hij
          simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im,
            Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
            show (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi by simp,
            show (2 * (Real.pi : ℂ) * Complex.I).re = 0 by simp] at him
          have h2pir : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          have : (i : ℝ) = (j : ℝ) := mul_right_cancel₀ h2pir him
          exact_mod_cast this
        have hsub : (Finset.range (m + 2)).image (fun k : ℕ => (1 : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I)) ⊆
            P.roots.toFinset := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
          simp [P, hroot k]
        have hcard1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard1
        have hcard2 : P.roots.toFinset.card ≤ P.natDegree :=
          le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P)
        have hdeg : P.natDegree ≤ m + 1 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
          simp
        omega
    | negSucc m =>
      have hroot : ∀ k : ℕ, (1 + (k : ℂ) * (2 * Real.pi * Complex.I)) ^ (m + 1) - 1 = 0 := fun k => by
        have := hval k
        simp only [zpow_negSucc] at this
        exact sub_eq_zero.mpr (inv_injective (by simpa using this))
      let P : Polynomial ℂ := Polynomial.X ^ (m + 1) - 1
      have hPne : P ≠ 0 := by
        intro hP
        have hdeg := congrArg (fun q : Polynomial ℂ => q.coeff (m + 1)) hP
        simp [P, Polynomial.coeff_one] at hdeg
      have hinj : Function.Injective (fun k : ℕ => (1 : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I)) := by
        intro i j hij
        have him := congrArg Complex.im hij
        simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im,
          Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
          show (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi by simp,
          show (2 * (Real.pi : ℂ) * Complex.I).re = 0 by simp] at him
        have h2pir : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have : (i : ℝ) = (j : ℝ) := mul_right_cancel₀ h2pir him
        exact_mod_cast this
      have hsub : (Finset.range (m + 2)).image (fun k : ℕ => (1 : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I)) ⊆
          P.roots.toFinset := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        simp [P, hroot k]
      have hcard1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard1
      have hcard2 : P.roots.toFinset.card ≤ P.natDegree :=
        le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P)
      have hdeg : P.natDegree ≤ m + 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        simp
      omega
  · unfold popCrit
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases mul_eq_zero.mp h1 with hy | hz
      · rcases mul_eq_zero.mp h2 with hz' | hx
        · exact Or.inl ⟨hy, hz'⟩
        · exact Or.inr (Or.inr ⟨hx, hy⟩)
      · rcases mul_eq_zero.mp h3 with hx | hy
        · exact Or.inr (Or.inl ⟨hz, hx⟩)
        · exact Or.inl ⟨hy, hz⟩
    · rintro (⟨hy, hz⟩ | ⟨hz, hx⟩ | ⟨hx, hy⟩) <;> simp [*]
  · unfold popW
    constructor
    · intro h
      rcases mul_eq_zero.mp h with hxy | hz
      · rcases mul_eq_zero.mp hxy with hx | hy
        · exact Or.inl hx
        · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hz)
    · rintro (hx | hy | hz) <;> simp [*]
  · constructor
    · unfold popW; simp [mul_assoc]
    · intro ⟨x, y, z⟩ hxyz
      unfold popW at hxyz
      have hx : x ≠ 0 := by intro h0; subst h0; simp at hxyz
      have hy : y ≠ 0 := by intro h0; subst h0; simp at hxyz
      refine ⟨Units.mk0 x hx, Units.mk0 y hy, ?_⟩
      ext
      · rfl
      · rfl
      · change z = (x * y)⁻¹
        exact eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
