import OMAStatements.S_mo_378105

open OMA.S_mo_378105

open MvPolynomial

namespace W

variable {k : Type} [Field k]

lemma deg_aeval (i j : Fin 2) (hij : j ≠ i) (p : Polynomial k) :
    degreeOf j (Polynomial.aeval (X i : A k) p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    have := degreeOf_add_le j (Polynomial.aeval (X i : A k) p) (Polynomial.aeval (X i : A k) q)
    omega
  | monomial n a =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    have h1 := degreeOf_mul_le j (C a : A k) ((X i : A k) ^ n)
    have h2 := degreeOf_pow_le j (X i : A k) n
    rw [degreeOf_C] at h1
    rw [degreeOf_X_of_ne hij] at h2
    omega

lemma aeval_ne (i : Fin 2) (p : Polynomial k) (hp : p ≠ 0) : Polynomial.aeval (X i : A k) p ≠ 0 := by
  intro h
  apply hp
  let φ : A k →ₐ[k] Polynomial k := MvPolynomial.aeval fun _ => Polynomial.X
  have hφ : φ.comp (Polynomial.aeval (X i : A k)) = AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext
    simp [φ]
  have := AlgHom.congr_fun hφ p
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this, h, map_zero]

lemma unit_of_le (I : Ideal (A k)) [FiniteDimensional k (A k ⧸ I)] (h : A k)
    (hI : I ≤ Ideal.span {h}) : IsUnit h := by
  have key : ∀ i : Fin 2, ∃ p : Polynomial k, p ≠ 0 ∧ h ∣ Polynomial.aeval (X i : A k) p := by
    intro i
    have hint : IsIntegral k (Ideal.Quotient.mkₐ k I (X i)) := IsIntegral.of_finite k _
    refine ⟨minpoly k (Ideal.Quotient.mkₐ k I (X i)), minpoly.ne_zero hint, ?_⟩
    have h0 := minpoly.aeval k (Ideal.Quotient.mkₐ k I (X i))
    rw [Polynomial.aeval_algHom_apply] at h0
    exact Ideal.mem_span_singleton.1 (hI (Ideal.Quotient.eq_zero_iff_mem.1 h0))
  have h0 : h ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp, hd⟩ := key 0
    exact aeval_ne 0 p hp (zero_dvd_iff.1 hd)
  have deg : ∀ j : Fin 2, degreeOf j h = 0 := by
    intro j
    obtain ⟨i, hij⟩ : ∃ i : Fin 2, j ≠ i := exists_ne j |>.imp fun _ e => e.symm
    obtain ⟨p, hp, q, hq⟩ := key i
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact aeval_ne i p hp hq
    have := deg_aeval i j hij p
    rw [hq, degreeOf_mul_eq h0 hq0] at this
    omega
  have hC : h = C (coeff 0 h) := by
    ext m
    rw [coeff_C]
    split
    · next e => rw [← e]
    · next e =>
      by_contra hm
      apply e
      ext j
      have hm' : m ∈ h.support := mem_support_iff.2 hm
      have := (degreeOf_le_iff.1 (le_of_eq (deg j))) m hm'
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
  have c0 : coeff 0 h ≠ 0 := by
    intro e
    rw [e, map_zero] at hC
    exact h0 hC
  rw [hC]
  exact (isUnit_iff_ne_zero.2 c0).map C

lemma X_not_unit (i : Fin 2) : ¬ IsUnit (X i : A k) := by
  intro h
  have := h.map (MvPolynomial.eval (fun _ => (0 : k)))
  simp at this

noncomputable def S : Set (Fin 2 →₀ ℕ) :=
  {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2}

lemma fat_eq : fat k = Ideal.span ((fun s => monomial s (1 : k)) '' S) := by
  unfold fat S
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  simp only [X_pow_eq_monomial]
  simp only [X, monomial_mul, one_mul]

lemma low (p : A k) (hp : p ∈ fat k) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 < 2) : coeff m p = 0 := by
  rw [fat_eq, mem_ideal_span_monomial_image] at hp
  by_contra h
  obtain ⟨s, hs, hle⟩ := hp m (mem_support_iff.2 h)
  have h0 := hle 0
  have h1 := hle 1
  simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;> simp at h0 h1 <;> omega

lemma top_coeff (u p : A k) (hp : p ∈ fat k) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = 2) :
    coeff m (u * p) = coeff 0 u * coeff m p := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, m)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hi : i ≠ 0 := by
      rintro rfl
      rw [zero_add] at hij
      exact hne (Prod.ext rfl hij)
    have : 0 < i 0 + i 1 := by
      rcases Nat.eq_zero_or_pos (i 0 + i 1) with h | h
      · refine absurd ?_ hi
        ext t
        fin_cases t <;> simp <;> omega
      · exact h
    have e0 := DFunLike.congr_fun hij 0
    have e1 := DFunLike.congr_fun hij 1
    simp only [Finsupp.add_apply] at e0 e1
    rw [low p hp j (by omega), mul_zero]
  · intro h
    exact absurd (by simp) h

lemma two_gen (a b : A k) : Ideal.span {a, b} ≠ fat k := by
  intro h
  have ha : a ∈ fat k := h ▸ Ideal.subset_span (by simp)
  have hb : b ∈ fat k := h ▸ Ideal.subset_span (by simp)
  let m : Fin 3 → (Fin 2 →₀ ℕ) :=
    ![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2]
  have hm : ∀ t, m t 0 + m t 1 = 2 := by
    intro t; fin_cases t <;> simp [m]
  have inj : Function.Injective m := by
    intro s t e
    have e0 := DFunLike.congr_fun e 0
    have e1 := DFunLike.congr_fun e 1
    fin_cases s <;> fin_cases t <;> simp [m] at e0 e1 ⊢
  let φ : A k → (Fin 3 → k) := fun p t => coeff (m t) p
  have gen : ∀ s : Fin 3, (Pi.single s 1 : Fin 3 → k) ∈ Submodule.span k {φ a, φ b} := by
    intro s
    have hs : monomial (m s) (1 : k) ∈ Ideal.span {a, b} := by
      rw [h, fat_eq]
      refine Ideal.subset_span ⟨m s, ?_, rfl⟩
      fin_cases s <;> simp [m, S]
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hs
    rw [Submodule.mem_span_pair]
    refine ⟨coeff 0 u, coeff 0 v, ?_⟩
    funext t
    have := congrArg (coeff (m t)) huv
    rw [coeff_add, top_coeff u a ha _ (hm t), top_coeff v b hb _ (hm t), coeff_monomial] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, φ]
    rw [this, Pi.single_apply]
    by_cases e : s = t
    · subst e; simp
    · rw [if_neg (fun c => e (inj c)), if_neg (Ne.symm e)]
  have top : Submodule.span k {φ a, φ b} = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun k (Fin 3)).span_eq, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    rw [Pi.basisFun_apply]
    exact gen s
  classical
  have le := finrank_span_finset_le_card (R := k) ({φ a, φ b} : Finset (Fin 3 → k))
  rw [Finset.coe_pair, Set.finrank, top, finrank_top, Module.finrank_fin_fun] at le
  have := (Finset.card_le_two : ({φ a, φ b} : Finset (Fin 3 → k)).card ≤ 2)
  omega

lemma fat_finite : FiniteDimensional k (A k ⧸ fat k) := by
  have sq : (X 0 : A k) ^ 2 ∈ fat k := Ideal.subset_span (by simp)
  have xy : (X 0 : A k) * X 1 ∈ fat k := Ideal.subset_span (by simp)
  have yy : (X 1 : A k) ^ 2 ∈ fat k := Ideal.subset_span (by simp)
  have rep : ∀ p : A k, ∃ c0 c1 c2 : k, p - (C c0 + C c1 * X 0 + C c2 * X 1) ∈ fat k := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨a, 0, 0, by simp⟩
    | add p q hp hq =>
      obtain ⟨a0, a1, a2, ha⟩ := hp
      obtain ⟨b0, b1, b2, hb⟩ := hq
      refine ⟨a0 + b0, a1 + b1, a2 + b2, ?_⟩
      have := add_mem ha hb
      convert this using 1
      simp only [map_add]; ring
    | mul_X p i hp =>
      obtain ⟨a0, a1, a2, ha⟩ := hp
      have h1 := Ideal.mul_mem_right (X i : A k) _ ha
      fin_cases i
      · refine ⟨0, a0, 0, ?_⟩
        have := add_mem h1 (add_mem (Ideal.mul_mem_left _ (C a1) sq) (Ideal.mul_mem_left _ (C a2) xy))
        convert this using 1
        simp only [map_zero, Fin.zero_eta]; ring
      · refine ⟨0, 0, a0, ?_⟩
        have := add_mem h1 (add_mem (Ideal.mul_mem_left _ (C a1) xy) (Ideal.mul_mem_left _ (C a2) yy))
        convert this using 1
        simp only [map_zero, Fin.mk_one]; ring
  let q := (Ideal.Quotient.mkₐ k (fat k)).toLinearMap
  let v : Fin 3 → A k ⧸ fat k := ![q 1, q (X 0), q (X 1)]
  refine Module.Finite.of_surjective (Fintype.linearCombination k v) fun z => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨c0, c1, c2, h⟩ := rep p
  refine ⟨![c0, c1, c2], ?_⟩
  have e : q p = q (C c0 + C c1 * X 0 + C c2 * X 1) := Ideal.Quotient.eq.2 h
  show _ = q p
  rw [e, Fintype.linearCombination_apply, Fin.sum_univ_three]
  have s : ∀ (c : k) (x : A k), c • q x = q (C c * x) := by
    intro c x
    rw [← map_smul, MvPolynomial.smul_eq_C_mul]
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [s, s, s, mul_one, ← map_add, ← map_add]

end W

theorem OMA.solution : type_of% @OMA.S_mo_378105.main := by
  intro k _
  refine ⟨?_, ?_, ?_, W.fat_finite, W.two_gen⟩
  · intro f g hfin
    have rp : IsRelPrime f g := by
      intro h hf hg
      refine W.unit_of_le (Ideal.span {f, g}) h ?_
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Ideal.mem_span_singleton.2 hf
      · exact Ideal.mem_span_singleton.2 hg
    refine ⟨fun a b e => ?_, fun c hg hf => ?_⟩
    · by_cases g0 : g = 0
      · have fu : IsUnit f := rp dvd_rfl (g0 ▸ dvd_zero f)
        have a0 : a = 0 := by
          rw [g0, mul_zero] at e
          exact fu.mul_left_eq_zero.1 e
        obtain ⟨u, rfl⟩ := fu
        refine ⟨b * (u⁻¹ : (A k)ˣ), by rw [a0, g0, mul_zero], ?_⟩
        rw [mul_assoc, Units.inv_mul, mul_one]
      · have : g ∣ a * f := ⟨b, by rw [e, mul_comm]⟩
        obtain ⟨c, hc⟩ := rp.symm.dvd_of_dvd_mul_right this
        refine ⟨c, by rw [hc, mul_comm], mul_right_cancel₀ g0 ?_⟩
        rw [← e, hc]; ring
    · by_contra c0
      have g0 : g = 0 := (mul_eq_zero.1 hg).resolve_left c0
      have f0 : f = 0 := (mul_eq_zero.1 hf).resolve_left c0
      exact W.X_not_unit 0 (rp (f0 ▸ dvd_zero _) (g0 ▸ dvd_zero _))
  · rintro f g h g0 ⟨f1, hf⟩ ⟨g1, hg⟩ hu hv
    obtain ⟨c, hc, -⟩ := hv g1 f1 (by rw [hf, hg]; ring)
    have g10 : g1 ≠ 0 := by
      rintro rfl
      exact g0 (by rw [hg, mul_zero])
    refine hu (IsUnit.of_mul_eq_one c (mul_right_cancel₀ g10 ?_))
    rw [one_mul]
    conv_rhs => rw [hc, hg]
    ring
  · intro hfin
    refine W.X_not_unit (k := k) 0 (W.unit_of_le (Ideal.span {(X 0 : A k), X 0}) (X 0) ?_)
    simp
