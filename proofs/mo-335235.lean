import OMAStatements.S_mo_335235

open OMA.S_mo_335235 MvPolynomial
open scoped BigOperators

universe u

namespace OMA
variable {k : Type u} [Field k] [CharZero k]

private theorem jac {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    jacIdeal (brieskornPoly (k := k) a) =
      Ideal.span (Set.range fun i : Fin n => X i ^ (a i - 1)) := by
  classical
  have h (i : Fin n) :
      pderiv i (brieskornPoly (k := k) a) =
        (a i : MvPolynomial (Fin n) k) * X i ^ (a i - 1) := by
    simp only [brieskornPoly, map_sum, pderiv_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [pderiv_X_of_ne hj, mul_zero]
    · simp
  apply le_antisymm
  · rw [jacIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change pderiv i (brieskornPoly a) ∈ _
    rw [h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · have hp (i : Fin n) : (a i : k) ≠ 0 := by
      exact_mod_cast (show a i ≠ 0 from by have := ha i; omega)
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hm := Ideal.mul_mem_left (jacIdeal (brieskornPoly (k := k) a))
      (C (a i : k)⁻¹) (Ideal.subset_span (Set.mem_range_self i))
    change C (a i : k)⁻¹ * pderiv i (brieskornPoly a) ∈ _ at hm
    have hc : C (a i : k) = (a i : MvPolynomial (Fin n) k) := map_natCast C _
    rw [h, ← hc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hp i), map_one, one_mul] at hm
    exact hm

private theorem diagonal {n : ℕ} (b : Fin n → ℕ) :
    Module.finrank k (MvPolynomial (Fin n) k ⧸
      (Ideal.span (Set.range fun i : Fin n => X i ^ b i) : Ideal (MvPolynomial (Fin n) k))) = ∏ i, b i := by
  classical
  let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span (Set.range fun i => (X i : MvPolynomial (Fin n) k) ^ b i)
  let e (v : ∀ i, Fin (b i)) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => v i
  let L : MvPolynomial (Fin n) k →ₗ[k] ((∀ i, Fin (b i)) → k) :=
    LinearMap.pi fun v => lcoeff k (e v)
  have he (v : ∀ i, Fin (b i)) (i : Fin n) : e v i = v i := by simp [e]
  have hker : LinearMap.ker L = I.restrictScalars k := by
    ext p
    have hm : p ∈ I ↔ ∀ t ∈ p.support, ∃ i, b i ≤ t i := by
      change p ∈ Ideal.span _ ↔ _
      simp only [X_pow_eq_monomial]
      rw [Set.range_comp' (fun t : Fin n →₀ ℕ => monomial t (1 : k)) (fun i => Finsupp.single i (b i))]
      simp [mem_ideal_span_monomial_image, Finsupp.single_le_iff]
    change L p = 0 ↔ p ∈ I
    rw [hm]
    constructor
    · intro hp t ht
      by_contra! hb
      let v : ∀ i, Fin (b i) := fun i => ⟨t i, hb i⟩
      have hv : e v = t := Finsupp.ext fun i => he v i
      have hz : coeff (e v) p = 0 := congrFun hp v
      exact (mem_support_iff.mp ht) (hv ▸ hz)
    · intro hp
      funext v
      change coeff (e v) p = 0
      by_contra hz
      obtain ⟨i, hi⟩ := hp _ (mem_support_iff.mpr hz)
      exact (not_le_of_gt (v i).isLt) (he v i ▸ hi)
  have hs : Function.Surjective L := by
    intro f
    refine ⟨∑ v, monomial (e v) (f v), ?_⟩
    funext w
    have hinj : Function.Injective e := by
      intro x y h
      funext i
      apply Fin.ext
      simpa only [he] using congrArg (fun t : Fin n →₀ ℕ => t i) h
    simp [L, coeff_monomial, hinj.eq_iff]
  let E := LinearMap.quotKerEquivOfSurjective L hs
  calc
    _ = Module.finrank k ((∀ i, Fin (b i)) → k) :=
      (Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ E).finrank_eq
    _ = _ := by simp [Module.finrank_fintype_fun_eq_card, Fintype.card_pi]

private theorem d4 :
    Module.finrank k (MvPolynomial (Fin 2) k ⧸ jacIdeal (d4Poly (k := k))) = 4 := by
  classical
  let d (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  have d0 (a b) : d a b 0 = a := by simp [d]
  have d1 (a b) : d a b 1 = b := by simp [d]
  have dle (a b : ℕ) (t : Fin 2 →₀ ℕ) : d a b ≤ t ↔ a ≤ t 0 ∧ b ≤ t 1 := by
    constructor
    · intro h
      exact ⟨d0 a b ▸ h 0, d1 a b ▸ h 1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · exact (d0 a b).symm ▸ h0
      · exact (d1 a b).symm ▸ h1
  have deq (a b c f : ℕ) : d a b = d c f ↔ a = c ∧ b = f := by
    constructor
    · intro h
      exact ⟨by simpa only [d0] using congrArg (fun t : Fin 2 →₀ ℕ => t 0) h,
        by simpa only [d1] using congrArg (fun t : Fin 2 →₀ ℕ => t 1) h⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  let x : MvPolynomial (Fin 2) k := X 0
  let y : MvPolynomial (Fin 2) k := X 1
  have dm (a b : ℕ) (c : k) : monomial (d a b) c = C c * (x ^ a * y ^ b) := by
    simp only [x, y, X_pow_eq_monomial, monomial_mul, one_mul, C_mul_monomial, mul_one, d]
  let r := monomial (d 2 0) (3 : k) + monomial (d 0 2) 1
  let s := monomial (d 1 1) (2 : k)
  have hr : r = 3 * x ^ 2 + y ^ 2 := by simp [r, dm, map_ofNat]
  have hs : s = 2 * (x * y) := by simp [s, dm, map_ofNat]
  have h0 : pderiv 0 (d4Poly (k := k)) = r := by
    rw [hr]
    norm_num [d4Poly, map_add, pderiv_mul, pderiv_pow, Pi.single_apply, x, y]
  have h1 : pderiv 1 (d4Poly (k := k)) = s := by
    rw [hs]
    norm_num [d4Poly, map_add, pderiv_mul, pderiv_pow, Pi.single_apply, x, y]
    <;> ring
  let I := jacIdeal (d4Poly (k := k))
  have ir : r ∈ I := h0 ▸ Ideal.subset_span (Set.mem_range_self 0)
  have is : s ∈ I := h1 ▸ Ideal.subset_span (Set.mem_range_self 1)
  have scale (c : k) (z : MvPolynomial (Fin 2) k) (hc : c ≠ 0)
      (hz : C c * z ∈ I) : z ∈ I := by
    simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] using
      I.mul_mem_left (C c⁻¹) hz
  have ixy : x * y ∈ I := scale 2 _ (by norm_num) (by simpa [map_ofNat, hs] using is)
  have ix3 : x ^ 3 ∈ I := by
    apply scale 3 _ (by norm_num)
    convert I.sub_mem (I.mul_mem_left x ir) (I.mul_mem_left y ixy) using 1
    rw [hr, map_ofNat]
    ring
  have iy3 : y ^ 3 ∈ I := by
    convert I.sub_mem (I.mul_mem_left y ir) (I.mul_mem_left (3 * x) ixy) using 1
    rw [hr]
    ring
  let J : Ideal (MvPolynomial (Fin 2) k) :=
    Ideal.span ((fun t => monomial t 1) '' {d 1 1, d 3 0, d 0 3})
  have ji : J ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · simpa [dm] using ixy
    · simpa [dm] using ix3
    · simpa [dm] using iy3
  let L : MvPolynomial (Fin 2) k →ₗ[k] (Fin 4 → k) :=
    LinearMap.pi ![lcoeff k (d 0 0), lcoeff k (d 1 0), lcoeff k (d 0 1),
      lcoeff k (d 0 2) - (3⁻¹ : k) • lcoeff k (d 2 0)]
  have lzero (p : MvPolynomial (Fin 2) k) :
      L p = 0 ↔ coeff (d 0 0) p = 0 ∧ coeff (d 1 0) p = 0 ∧
        coeff (d 0 1) p = 0 ∧ coeff (d 0 2) p = 3⁻¹ * coeff (d 2 0) p := by
    rw [_root_.funext_iff, Fin.forall_fin_succ]
    simp [L, LinearMap.pi_apply, lcoeff, Fin.forall_fin_succ, sub_eq_zero, smul_eq_mul]
  have hthree : (3 : k) ≠ 0 := by norm_num
  have mulr (q : MvPolynomial (Fin 2) k) : L (q * r) = 0 := by
    rw [lzero]
    simp [r, mul_add, coeff_add, coeff_mul_monomial', dle, d0, d1, ← mul_assoc,
      mul_comm (coeff 0 q) 3, inv_mul_cancel₀ hthree]
  have muls (q : MvPolynomial (Fin 2) k) : L (q * s) = 0 := by
    rw [lzero]
    simp [s, coeff_mul_monomial', dle, d0, d1]
  have hker : LinearMap.ker L = I.restrictScalars k := by
    ext p
    change L p = 0 ↔ p ∈ I
    constructor
    · intro hp
      obtain ⟨ha, hb, hc, hd⟩ := (lzero p).mp hp
      let q := p - C (3⁻¹ * coeff (d 2 0) p) * r
      have hq (a b : ℕ) (h : a + b ≤ 2) (h' : a * b = 0) : coeff (d a b) q = 0 := by
        have ha' : a ≤ 2 := by omega
        have hb' : b ≤ 2 := by omega
        interval_cases a <;> interval_cases b <;> (try omega) <;>
          simp only [q, coeff_sub, coeff_C_mul, r, coeff_add, coeff_monomial, deq] <;>
          norm_num [ha, hb, hc, hd] <;> field_simp <;> ring
      have hJ : q ∈ J := by
        apply mem_ideal_span_monomial_image.mpr
        intro t ht
        by_contra! hn
        have hxy := hn (d 1 1) (by simp)
        have hx := hn (d 3 0) (by simp)
        have hy := hn (d 0 3) (by simp)
        simp only [dle, zero_le, and_true, true_and] at hxy hx hy
        have hh : d (t 0) (t 1) = t := by
          ext i
          fin_cases i
          · exact d0 _ _
          · exact d1 _ _
        have hz : t 0 = 0 ∨ t 1 = 0 := by omega
        have H := hq (t 0) (t 1) (by omega) (by rcases hz with h | h <;> simp [h])
        exact mem_support_iff.mp ht (hh ▸ H)
      have H := I.add_mem (ji hJ) (I.mul_mem_left (C (3⁻¹ * coeff (d 2 0) p)) ir)
      dsimp only [q] at H
      rwa [sub_add_cancel] at H
    · intro hp
      have hh : ∀ q, L (q * p) = 0 := by
        change p ∈ Ideal.span _ at hp
        induction hp using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨i, rfl⟩ := hz
          fin_cases i
          · change ∀ q, L (q * pderiv 0 d4Poly) = 0
            rw [h0]
            exact mulr
          · change ∀ q, L (q * pderiv 1 d4Poly) = 0
            rw [h1]
            exact muls
        | zero => simp
        | add z w _ _ hz hw => intro q; simp [mul_add, hz, hw]
        | smul c z _ hz => intro q; simpa [smul_eq_mul, mul_assoc] using hz (q * c)
      simpa using hh 1
  have surj : Function.Surjective L := by
    intro f
    refine ⟨monomial (d 0 0) (f 0) + monomial (d 1 0) (f 1) +
      monomial (d 0 1) (f 2) + monomial (d 0 2) (f 3), ?_⟩
    funext i
    fin_cases i <;> norm_num [L, LinearMap.pi_apply, lcoeff, coeff_add, coeff_monomial, deq] <;> rfl
  rw [← Module.finrank_fin_fun k (n := 4)]
  exact (Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective L surj).finrank_eq

private theorem dim (k : Type u) [Field k] [CharZero k] (n : ℕ) (a : Fin n → ℕ)
    (ha : ∀ i, 1 ≤ a i) :
    Module.finrank k (MvPolynomial (Fin n) k ⧸ jacIdeal (brieskornPoly (k := k) a)) =
      ∏ i, (a i - 1) := by
  rw [jac (k := k) a ha]
  exact diagonal _

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_335235.main := by
  refine ⟨fun k _ _ _ a ha => jac (k := k) a ha, dim, ?_, fun k _ _ => d4 (k := k), ?_⟩
  · intro k _ _ m hm
    rw [dim k 2 ![m + 1, 2] (by intro i; fin_cases i <;> simp)]
    simp [Fin.prod_univ_two]
  · intro k _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [dim k 2 ![3, 4] (by intro i; fin_cases i <;> decide)]
      simp [Fin.prod_univ_succ]
    · rw [dim k 2 ![3, 5] (by intro i; fin_cases i <;> decide)]
      simp [Fin.prod_univ_succ]
    · rw [dim k 3 ![2, 3, 5] (by intro i; fin_cases i <;> decide)]
      simp [Fin.prod_univ_succ]
