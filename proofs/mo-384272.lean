import OMAStatements.S_mo_384272

open MvPolynomial

private lemma hc_self {k : Type} [CommRing k] {σ : Type} {p : MvPolynomial σ k} {m : ℕ}
    (hp : p.IsHomogeneous m) : homogeneousComponent m p = p := by
  ext d
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · by_contra hne
    have := hp (Ne.symm hne)
    exact h (by simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply] using this)

private lemma hc_ne {k : Type} [CommRing k] {σ : Type} {p : MvPolynomial σ k} {r m : ℕ}
    (hp : p.IsHomogeneous r) (h : r ≠ m) : homogeneousComponent m p = 0 := by
  ext d
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with hd
  · by_contra hne
    have := hp hne
    have hw : d.degree = r := by
      simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply] using this
    exact h (hw.symm.trans hd)
  · rfl

private lemma aeval_isHomogeneous_of_linear {k : Type} [CommSemiring k] {σ τ : Type}
    (ℓ : σ → MvPolynomial τ k) (hℓ : ∀ i, (ℓ i).IsHomogeneous 1)
    {p : MvPolynomial σ k} {m : ℕ} (hp : p.IsHomogeneous m) :
    (aeval ℓ p).IsHomogeneous m := by
  simpa only [one_mul] using hp.aeval ℓ hℓ

private lemma aeval_homogeneousComponent_of_linear {k : Type} [CommRing k] {σ τ : Type}
    (ℓ : σ → MvPolynomial τ k) (hℓ : ∀ i, (ℓ i).IsHomogeneous 1)
    (p : MvPolynomial σ k) (m : ℕ) :
    homogeneousComponent m (aeval ℓ p) = aeval ℓ (homogeneousComponent m p) := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single m]
  · exact hc_self (aeval_isHomogeneous_of_linear ℓ hℓ (homogeneousComponent_isHomogeneous m p))
  · intro r _ hr
    exact hc_ne (aeval_isHomogeneous_of_linear ℓ hℓ (homogeneousComponent_isHomogeneous r p)) hr
  · intro hm
    have hlt : p.totalDegree < m := by
      rw [Finset.mem_range] at hm; omega
    have h0 : homogeneousComponent m p = 0 := by
      apply homogeneousComponent_eq_zero
      exact hlt
    simp [h0]

private lemma ker_isHomogeneous_of_linear {k : Type} [Field k] {n s : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : ∀ p ∈ I, ∀ m : ℕ, homogeneousComponent m p ∈ I)
    (ℓ : Fin s → MvPolynomial (Fin n) k) (hℓ : ∀ i, (ℓ i).IsHomogeneous 1) :
    ∀ p ∈ RingHom.ker ((Ideal.Quotient.mkₐ k I).comp (aeval ℓ)), ∀ m : ℕ,
      homogeneousComponent m p ∈ RingHom.ker ((Ideal.Quotient.mkₐ k I).comp (aeval ℓ)) := by
  intro p hp m
  rw [RingHom.mem_ker] at hp ⊢
  change Ideal.Quotient.mk I (aeval ℓ p) = 0 at hp
  change Ideal.Quotient.mk I (aeval ℓ (homogeneousComponent m p)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem] at hp ⊢
  rw [← aeval_homogeneousComponent_of_linear ℓ hℓ p m]
  exact hI _ hp m

private lemma exists_eval_ne_zero_of_infinite {k : Type} [Field k] [Infinite k] {n : ℕ}
    {f : MvPolynomial (Fin n) k} (hf : f ≠ 0) :
    ∃ a : Fin n → k, eval a f ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (MvPolynomial.funext fun a => by simp [h a])

private lemma isHomogeneous_eval_smul {k : Type} [CommRing k] {σ : Type}
    {f : MvPolynomial σ k} {m : ℕ} (hf : f.IsHomogeneous m) (t : k) (a : σ → k) :
    eval (fun i => t * a i) f = t ^ m * eval a f := by
  rw [← f.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [eval_monomial, eval_monomial]
  have hsum : s.sum (fun _ e => e) = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf (mem_support_iff.mp hs)
  have hprod : s.prod (fun i e => (t * a i) ^ e) = t ^ m * s.prod (fun i e => a i ^ e) := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [show ∑ i ∈ s.support, s i = m from hsum]
  rw [hprod]
  ring

private noncomputable def linShiftHom {k : Type} [Field k] {d : ℕ} (c : Fin (d + 1) → k) :
    MvPolynomial (Fin (d + 1)) k →ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  aeval fun i : Fin (d + 1) => if i = 0 then X 0 else X i + C (c i) * X 0

private lemma linShiftHom_comp {k : Type} [Field k] {d : ℕ} (c : Fin (d + 1) → k) :
    (linShiftHom c).comp (linShiftHom (-c)) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i using Fin.cases <;> simp [linShiftHom]

private noncomputable def linShiftEquiv {k : Type} [Field k] {d : ℕ} (c : Fin (d + 1) → k) :
    MvPolynomial (Fin (d + 1)) k ≃ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  AlgEquiv.ofAlgHom (linShiftHom c) (linShiftHom (-c))
    (linShiftHom_comp c) (by simpa using linShiftHom_comp (-c))

private lemma linShiftHom_linear {k : Type} [Field k] {d : ℕ} (c : Fin (d + 1) → k) :
    ∀ i : Fin (d + 1), (if i = 0 then X (R := k) 0 else X i + C (c i) * X 0).IsHomogeneous 1 := by
  intro i
  split_ifs
  · exact isHomogeneous_X k 0
  · exact (isHomogeneous_X k i).add ((isHomogeneous_X k 0).C_mul (c i))

private lemma linShiftEquiv_isHomogeneous {k : Type} [Field k] {d : ℕ} (c : Fin (d + 1) → k)
    {p : MvPolynomial (Fin (d + 1)) k} {m : ℕ} (hp : p.IsHomogeneous m) :
    (linShiftEquiv c p).IsHomogeneous m :=
  aeval_isHomogeneous_of_linear _ (linShiftHom_linear c) hp

private lemma linShiftEquiv_symm_isHomogeneous {k : Type} [Field k] {d : ℕ} (c : Fin (d + 1) → k)
    {p : MvPolynomial (Fin (d + 1)) k} {m : ℕ} (hp : p.IsHomogeneous m) :
    ((linShiftEquiv c).symm p).IsHomogeneous m :=
  aeval_isHomogeneous_of_linear _ (linShiftHom_linear (-c)) hp

private lemma finSuccEquiv_coeff_eq_eval {k : Type} [Field k] {d : ℕ}
    {F : MvPolynomial (Fin (d + 1)) k} {m : ℕ} (hF : F.IsHomogeneous m) :
    (finSuccEquiv k d F).coeff m = C (eval (Fin.cons (α := fun _ => k) 1 0) F) := by
  have heval : eval (Fin.cons (α := fun _ => k) 1 0) F = coeff (Finsupp.single 0 m) F := by
    rw [← F.support_sum_monomial_coeff, map_sum, coeff_sum]
    by_cases hmem : Finsupp.single (0 : Fin (d + 1)) m ∈ F.support
    · rw [Finset.sum_eq_single (Finsupp.single 0 m)]
      · simp [eval_monomial, Finsupp.prod_single_index]
      · intro s hs hne
        have hsum : s.sum (fun _ e => e) = m := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using hF (mem_support_iff.mp hs)
        have hpos : ∃ i : Fin d, s i.succ ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne
          ext j
          cases j using Fin.cases with
          | zero =>
            have : s 0 = s.sum (fun _ e => e) := by
              rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_succ]
              simp [hall]
            simpa [this] using hsum
          | succ i => simp [hall i]
        obtain ⟨i, hi⟩ := hpos
        rw [eval_monomial]
        have hz : s.prod (fun j e => (Fin.cons (α := fun _ => k) 1 0 j) ^ e) = 0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (by simp [zero_pow hi])
        simp [hz]
      · intro h; exact (h hmem).elim
    · have h0 : coeff (Finsupp.single 0 m) F = 0 := by
        simpa [mem_support_iff] using hmem
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro s hs
        rw [coeff_monomial, if_neg (fun h : s = Finsupp.single 0 m => hmem (h ▸ hs))]
      · intro s hs
        have hne : s ≠ Finsupp.single 0 m := fun h => hmem (h ▸ hs)
        have hsum : s.sum (fun _ e => e) = m := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using hF (mem_support_iff.mp hs)
        have hpos : ∃ i : Fin d, s i.succ ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne
          ext j
          cases j using Fin.cases with
          | zero =>
            have : s 0 = s.sum (fun _ e => e) := by
              rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_succ]
              simp [hall]
            simpa [this] using hsum
          | succ i => simp [hall i]
        obtain ⟨i, hi⟩ := hpos
        rw [eval_monomial]
        have hz : s.prod (fun j e => (Fin.cons (α := fun _ => k) 1 0 j) ^ e) = 0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (by simp [zero_pow hi])
        simp [hz]
  rw [heval]
  ext s
  rw [coeff_C, finSuccEquiv_coeff_coeff]
  obtain rfl | hs := eq_or_ne s 0
  · simp only [↓reduceIte]
    congr 1
    ext j
    cases j using Fin.cases <;> simp
  · rw [if_neg (Ne.symm hs)]
    by_contra hne
    have hh := hF.finSuccEquiv_coeff_isHomogeneous m 0 (add_zero m)
      (by rwa [finSuccEquiv_coeff_coeff])
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hh
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at hh
    apply hs
    ext i
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hi : i ∈ s.support
    · exact hh i hi
    · simpa using hi

private lemma algHom_isIntegral_of_surjective {k A B : Type} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (hf : Function.Surjective f) :
    f.IsIntegral := by
  intro b
  obtain ⟨a, rfl⟩ := hf b
  let : Algebra A B := f.toRingHom.toAlgebra
  exact isIntegral_algebraMap (x := a)

private lemma exists_homog_noether_integral : ∀ (k : Type) [Field k] [Infinite k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)), I ≠ ⊤ →
    (∀ p ∈ I, ∀ m : ℕ, homogeneousComponent m p ∈ I) →
    ∃ (s : ℕ) (_ : s ≤ n) (ℓ : Fin s → MvPolynomial (Fin n) k),
      (∀ i, (ℓ i).IsHomogeneous 1) ∧
      Function.Injective ((Ideal.Quotient.mkₐ k I).comp (aeval ℓ)) ∧
      ((Ideal.Quotient.mkₐ k I).comp (aeval ℓ)).IsIntegral := by
  intro k _ _ n
  induction n with
  | zero =>
    intro I hI _
    refine ⟨0, le_rfl, Fin.elim0, fun i => i.elim0, ?_, ?_⟩
    · intro a b hab
      change Ideal.Quotient.mk I (aeval Fin.elim0 a) = Ideal.Quotient.mk I (aeval Fin.elim0 b) at hab
      have ha : aeval (Fin.elim0 : Fin 0 → MvPolynomial (Fin 0) k) a = a := by
        simp [Subsingleton.elim Fin.elim0 X]
      have hb : aeval (Fin.elim0 : Fin 0 → MvPolynomial (Fin 0) k) b = b := by
        simp [Subsingleton.elim Fin.elim0 X]
      rw [ha, hb, Ideal.Quotient.eq] at hab
      by_contra hne
      have heq := eq_C_of_isEmpty (a - b)
      have hcne : coeff 0 (a - b) ≠ 0 := fun h => h ▸ heq ▸ sub_ne_zero_of_ne hne <| map_zero _
      obtain ⟨c, _, eqr⟩ := isUnit_iff_exists.mp hcne.isUnit
      have hone : c • (a - b) = 1 := by
        rw [MvPolynomial.smul_eq_C_mul, heq, ← map_mul, eqr, MvPolynomial.C_1]
      exact hI ((Ideal.eq_top_iff_one I).mpr (hone ▸ I.smul_of_tower_mem c hab))
    · apply algHom_isIntegral_of_surjective
      intro q
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨x, ?_⟩
      change Ideal.Quotient.mk I (aeval Fin.elim0 x) = Ideal.Quotient.mk I x
      simp [Subsingleton.elim Fin.elim0 X]
  | succ d ih =>
    intro I hI hIhom
    by_cases hIbot : I = ⊥
    · subst hIbot
      have hbij : Function.Bijective
          ((Ideal.Quotient.mkₐ k (⊥ : Ideal (MvPolynomial (Fin (d + 1)) k))).comp (aeval X)) := by
        rw [MvPolynomial.aeval_X_left]
        exact (Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr rfl
      exact ⟨d + 1, le_rfl, X, fun i => isHomogeneous_X k i, hbij.1,
        algHom_isIntegral_of_surjective _ hbij.2⟩
    · obtain ⟨f0, hf0I, hf0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIbot
      have hf0_sum : ∑ m ∈ Finset.range (f0.totalDegree + 1), homogeneousComponent m f0 = f0 :=
        sum_homogeneousComponent f0
      obtain ⟨m, _, hmne⟩ : ∃ m ∈ Finset.range (f0.totalDegree + 1), homogeneousComponent m f0 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hf0ne (hf0_sum.symm.trans (Finset.sum_eq_zero hall))
      set f := homogeneousComponent m f0
      have hfI : f ∈ I := hIhom f0 hf0I m
      have hfh : f.IsHomogeneous m := homogeneousComponent_isHomogeneous m f0
      have hmpos : 0 < m := by
        by_contra hm0
        push Not at hm0
        have hm' : m = 0 := Nat.eq_zero_of_le_zero hm0
        subst hm'
        have hfc : f = C (coeff 0 f) := by
          ext s
          rw [coeff_C]
          by_cases hs : s = 0
          · subst hs; simp
          · rw [if_neg (Ne.symm hs)]
            apply hfh.coeff_eq_zero
            intro hw
            simp only [Finsupp.degree_apply] at hw
            rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at hw
            apply hs
            ext i
            rw [Finsupp.coe_zero, Pi.zero_apply]
            by_cases hi : i ∈ s.support
            · exact hw i hi
            · exact Finsupp.notMem_support_iff.mp hi
        have hcne : coeff 0 f ≠ 0 := fun hc => hmne (by rw [hfc, hc, map_zero])
        have hone : C (σ := Fin (d + 1)) (coeff 0 f)⁻¹ * f = 1 := by
          have h1 : C (σ := Fin (d + 1)) (coeff 0 f)⁻¹ * C (coeff 0 f) = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hcne, map_one]
          rwa [← hfc] at h1
        exact hI ((Ideal.eq_top_iff_one I).mpr (hone ▸ I.mul_mem_left _ hfI))
      obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_infinite hmne
      obtain ⟨j, hj⟩ : ∃ j : Fin (d + 1), a j ≠ 0 := by
        by_contra hall
        push Not at hall
        have ha0 : a = 0 := funext hall
        rw [ha0, MvPolynomial.eval_zero] at ha
        exact ha (hfh.coeff_eq_zero (by simpa using Ne.symm hmpos.ne'))
      let b : Fin (d + 1) → k := fun i => (a j)⁻¹ * a i
      have hb_eval : eval b f ≠ 0 := by
        rw [isHomogeneous_eval_smul hfh (a j)⁻¹ a]
        exact mul_ne_zero (pow_ne_zero m (inv_ne_zero hj)) ha
      let sw := Equiv.swap (0 : Fin (d + 1)) j
      let c : Fin (d + 1) → k := fun i => b (sw i)
      let σ : MvPolynomial (Fin (d + 1)) k ≃ₐ[k] MvPolynomial (Fin (d + 1)) k :=
        (renameEquiv k sw).trans (linShiftEquiv c)
      let F : MvPolynomial (Fin (d + 1)) k := σ f
      have hFh : F.IsHomogeneous m :=
        linShiftEquiv_isHomogeneous c hfh.rename_isHomogeneous
      have hFne : F ≠ 0 := by
        intro h0; exact hmne (σ.injective (by simpa [F] using h0))
      have hFeval : eval (Fin.cons (α := fun _ => k) 1 0) F ≠ 0 := by
        have hcomp : ((aeval (Fin.cons (α := fun _ => k) 1 0)).comp σ.toAlgHom) = aeval b := by
          apply MvPolynomial.algHom_ext
          intro i
          simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, aeval_X]
          change aeval (Fin.cons (α := fun _ => k) 1 0) (linShiftHom c (rename sw (X i))) = b i
          rw [rename_X, linShiftHom, aeval_X]
          by_cases hi : sw i = 0
          · have hij : i = j := by
              have := congrArg sw hi
              simpa [sw] using this
            subst hij
            simp [hi, b, inv_mul_cancel₀ hj]
          · simp only [hi, ↓reduceIte, map_add, map_mul, aeval_X, aeval_C]
            have hcons0 : (Fin.cons (α := fun _ => k) 1 0) (sw i) = 0 := by
              cases hsw : sw i using Fin.cases with
              | zero => exact (hi hsw).elim
              | succ t => simp
            have hcons_fst : (Fin.cons (α := fun _ => k) 1 (0 : Fin d → k)) 0 = 1 := Fin.cons_zero _ _
            rw [hcons0, hcons_fst, mul_one, zero_add]
            simp [c, sw]
        have heq : eval (Fin.cons (α := fun _ => k) 1 0) F = eval b f := by
          have := congrArg (fun φ => φ f) hcomp
          simpa [F, aeval_eq_eval] using this
        rwa [heq]
      have hFcoeff : (finSuccEquiv k d F).coeff m = C (eval (Fin.cons (α := fun _ => k) 1 0) F) :=
        finSuccEquiv_coeff_eq_eval hFh
      have hFdeg : (finSuccEquiv k d F).natDegree = m := by
        apply le_antisymm
        · linarith [natDegree_finSuccEquiv F, degreeOf_le_totalDegree F 0, hFh.totalDegree hFne]
        · apply Polynomial.le_natDegree_of_ne_zero
          rw [hFcoeff]
          exact C_ne_zero.mpr hFeval
      let monicP : Polynomial (MvPolynomial (Fin d) k) :=
        Polynomial.C (C (eval (Fin.cons (α := fun _ => k) 1 0) F)⁻¹) * finSuccEquiv k d F
      have hmonic : monicP.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_C_mul]
        · rw [hFdeg, Polynomial.coeff_C_mul, hFcoeff, ← map_mul, inv_mul_cancel₀ hFeval, map_one]
        · exact C_ne_zero.mpr (inv_ne_zero hFeval)
      let ψ : Polynomial (MvPolynomial (Fin d) k) ≃ₐ[k] MvPolynomial (Fin (d + 1)) k :=
        (finSuccEquiv k d).symm.trans σ.symm
      let J : Ideal (Polynomial (MvPolynomial (Fin d) k)) := Ideal.comap ψ.toRingHom I
      have hmonicJ : monicP ∈ J := by
        change ψ monicP ∈ I
        change σ.symm ((finSuccEquiv k d).symm (Polynomial.C (C (eval (Fin.cons (α := fun _ => k) 1 0) F)⁻¹) *
          finSuccEquiv k d F)) ∈ I
        rw [map_mul, map_mul, AlgEquiv.symm_apply_apply]
        have hF_back : σ.symm F = f := σ.symm_apply_apply f
        rw [hF_back]
        exact I.mul_mem_left _ hfI
      let qmap : Polynomial (MvPolynomial (Fin d) k) →ₐ[k] (MvPolynomial (Fin (d + 1)) k ⧸ I) :=
        (Ideal.Quotient.mkₐ k I).comp ψ.toAlgHom
      let emb : Fin d → MvPolynomial (Fin (d + 1)) k := fun i => σ.symm (X i.succ)
      have hemb_lin : ∀ i : Fin d, (emb i).IsHomogeneous 1 := fun i => by
        have h1 : (X (R := k) i.succ).IsHomogeneous 1 := isHomogeneous_X k i.succ
        have h2 := linShiftEquiv_symm_isHomogeneous c h1
        exact h2.rename_isHomogeneous
      let hom2 : MvPolynomial (Fin d) k →ₐ[k] (MvPolynomial (Fin (d + 1)) k ⧸ I) :=
        (Ideal.Quotient.mkₐ k I).comp (aeval emb)
      have hhom2_C : ∀ a : MvPolynomial (Fin d) k, qmap (Polynomial.C a) = hom2 a := by
        intro a
        have hmap : hom2 = qmap.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k)
            (Polynomial (MvPolynomial (Fin d) k))) := by
          apply MvPolynomial.algHom_ext
          intro i
          simp only [hom2, qmap, AlgHom.coe_comp, Function.comp_apply, aeval_X,
            Ideal.Quotient.mkₐ_eq_mk, AlgEquiv.coe_toAlgHom, ψ, AlgEquiv.trans_apply, emb]
          congr 2
          change X i.succ = (finSuccEquiv k d).symm (Polynomial.C (X i))
          rw [← finSuccEquiv_X_succ (R := k) (n := d), AlgEquiv.symm_apply_apply]
        exact (congrArg (fun φ => φ a) hmap).symm
      have hhom2_int : hom2.IsIntegral := by
        intro q
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        let P0 : Polynomial (MvPolynomial (Fin d) k) := ψ.symm x
        have hP0_eq : qmap P0 = Ideal.Quotient.mk I x := by
          simp [qmap, P0]
        rw [← hP0_eq]
        let : Algebra (MvPolynomial (Fin d) k) (MvPolynomial (Fin (d + 1)) k ⧸ I) :=
          hom2.toRingHom.toAlgebra
        have hx_int : IsIntegral (MvPolynomial (Fin d) k) (qmap Polynomial.X) := by
          refine ⟨monicP, hmonic, ?_⟩
          have heval : ∀ P : Polynomial (MvPolynomial (Fin d) k),
              Polynomial.eval₂ hom2.toRingHom (qmap Polynomial.X) P = qmap P := by
            intro P
            induction P using Polynomial.induction_on' with
            | add p1 p2 hp1 hp2 => rw [Polynomial.eval₂_add, map_add, hp1, hp2]
            | monomial r a =>
              rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
                map_mul, map_pow, hhom2_C a]
              rfl
          change Polynomial.eval₂ hom2.toRingHom (qmap Polynomial.X) monicP = 0
          rw [heval monicP]
          change Ideal.Quotient.mk I (ψ monicP) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hmonicJ
        have hP0_ind : ∀ P : Polynomial (MvPolynomial (Fin d) k),
            IsIntegral (MvPolynomial (Fin d) k) (qmap P) := by
          intro P
          induction P using Polynomial.induction_on' with
          | add p1 p2 hp1 hp2 =>
            rw [map_add]; exact hp1.add hp2
          | monomial r a =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hhom2_C a]
            exact (isIntegral_algebraMap (x := a)).mul (hx_int.pow r)
        exact hP0_ind P0
      have hker_hom : ∀ p ∈ RingHom.ker hom2, ∀ m : ℕ,
          homogeneousComponent m p ∈ RingHom.ker hom2 :=
        ker_isHomogeneous_of_linear hIhom emb hemb_lin
      have hker_ne_top : RingHom.ker hom2 ≠ ⊤ := by
        have : Nontrivial (MvPolynomial (Fin (d + 1)) k ⧸ I) :=
          Ideal.Quotient.nontrivial_iff.mpr hI
        exact RingHom.ker_ne_top hom2.toRingHom
      obtain ⟨s, hs, ℓ', hℓ'lin, hinj', hint'⟩ := ih (RingHom.ker hom2) hker_ne_top hker_hom
      let ℓ : Fin s → MvPolynomial (Fin (d + 1)) k := fun i => aeval emb (ℓ' i)
      have hℓ_lin : ∀ i, (ℓ i).IsHomogeneous 1 := fun i =>
        aeval_isHomogeneous_of_linear emb hemb_lin (hℓ'lin i)
      let g : MvPolynomial (Fin s) k →ₐ[k] (MvPolynomial (Fin (d + 1)) k ⧸ I) :=
        (Ideal.Quotient.mkₐ k I).comp (aeval ℓ)
      let g' : MvPolynomial (Fin s) k →ₐ[k] (MvPolynomial (Fin d) k ⧸ RingHom.ker hom2) :=
        (Ideal.Quotient.mkₐ k (RingHom.ker hom2)).comp (aeval ℓ')
      let φ : (MvPolynomial (Fin d) k ⧸ RingHom.ker hom2) →ₐ[k] (MvPolynomial (Fin (d + 1)) k ⧸ I) :=
        Ideal.Quotient.liftₐ (RingHom.ker hom2) hom2 (fun _ h => h)
      have hfactor : g = φ.comp g' := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [g, g', φ, ℓ, AlgHom.coe_comp, Function.comp_apply, aeval_X,
          Ideal.Quotient.mkₐ_eq_mk]
        rfl
      have hφ_inj : Function.Injective φ := by
        intro u v huv
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
        rw [Ideal.Quotient.eq]
        change hom2 (p - q) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr huv
      have hginj : Function.Injective g := by
        rw [hfactor]
        exact hφ_inj.comp hinj'
      have hφ_comp_mk : φ.comp (Ideal.Quotient.mkₐ k (RingHom.ker hom2)) = hom2 := by
        ext p; rfl
      have hφ_int : φ.IsIntegral :=
        (hφ_comp_mk ▸ hhom2_int).tower_top _ _
      have hgint : g.IsIntegral := by
        rw [hfactor]
        exact hint'.trans _ _ hφ_int
      exact ⟨s, Nat.le_succ_of_le hs, ℓ, hℓ_lin, hginj, hgint⟩

private lemma radical_contains_irrelevant {k : Type} [Field k] {n s : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hIhom : ∀ p ∈ I, ∀ m : ℕ, homogeneousComponent m p ∈ I)
    (ℓ : Fin s → MvPolynomial (Fin n) k) (hℓ : ∀ i, (ℓ i).IsHomogeneous 1)
    (hint : ((Ideal.Quotient.mkₐ k I).comp (aeval ℓ)).IsIntegral) :
    ∀ x : MvPolynomial (Fin n) k, constantCoeff x = 0 →
      Ideal.Quotient.mk I x ∈ Ideal.radical (Ideal.span (Set.range (fun i => Ideal.Quotient.mk I (ℓ i)))) := by
  set J : Ideal (MvPolynomial (Fin n) k ⧸ I) :=
    Ideal.span (Set.range (fun i => Ideal.Quotient.mk I (ℓ i)))
  let g : MvPolynomial (Fin s) k →ₐ[k] (MvPolynomial (Fin n) k ⧸ I) :=
    (Ideal.Quotient.mkₐ k I).comp (aeval ℓ)
  have hmem_pos : ∀ {p : MvPolynomial (Fin s) k} {r : ℕ}, 0 < r → p.IsHomogeneous r →
      Ideal.Quotient.mk I (aeval ℓ p) ∈ J := by
    intro p r hr hp
    have hconst : constantCoeff p = 0 := hp.coeff_eq_zero (by simpa using Ne.symm hr.ne')
    have hp_mem : p ∈ Ideal.span (Set.range (X : Fin s → MvPolynomial (Fin s) k)) := by
      rw [← p.support_sum_monomial_coeff]
      apply Submodule.sum_mem
      intro d hd
      have hd_ne : d ≠ 0 := by
        intro h0
        subst h0
        exact (mem_support_iff.mp hd) hconst
      obtain ⟨i, hi⟩ : ∃ i : Fin s, d i ≠ 0 := by
        by_contra hall; push Not at hall; exact hd_ne (Finsupp.ext hall)
      have hfac : monomial d (coeff d p) = X i * monomial (d - Finsupp.single i 1) (coeff d p) := by
        rw [X, monomial_mul, one_mul]
        have hdeq : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
          ext j
          by_cases hj : j = i
          · subst hj; simp; lia
          · simp [hj]
        rw [hdeq]
      rw [hfac]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hmap_mem : aeval ℓ p ∈ Ideal.span (Set.range ℓ) := by
      have h := Ideal.mem_map_of_mem (aeval ℓ).toRingHom hp_mem
      rw [Ideal.map_span] at h
      refine Ideal.span_mono ?_ h
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by simp⟩
    have hq_mem := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hmap_mem
    rw [Ideal.map_span] at hq_mem
    refine Ideal.span_mono ?_ hq_mem
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  have hhom_rad : ∀ (e : ℕ) (y : MvPolynomial (Fin n) k), 0 < e → y.IsHomogeneous e →
      Ideal.Quotient.mk I y ∈ Ideal.radical J := by
    intro e y he hy
    obtain ⟨P, hPmonic, hPeval⟩ := hint (Ideal.Quotient.mk I y)
    set M := P.natDegree
    have hsum_mem : ∑ t ∈ Finset.range (M + 1), aeval ℓ (P.coeff t) * y ^ t ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have heq : ∑ t ∈ Finset.range (M + 1),
          Ideal.Quotient.mk I (aeval ℓ (P.coeff t) * y ^ t) =
          Polynomial.eval₂ g.toRingHom (Ideal.Quotient.mk I y) P := by
        rw [Polynomial.eval₂_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [g, map_mul, map_pow]
      exact heq.trans hPeval
    have hcomp_mem : homogeneousComponent (M * e)
        (∑ t ∈ Finset.range (M + 1), aeval ℓ (P.coeff t) * y ^ t) ∈ I :=
      hIhom _ hsum_mem (M * e)
    have hcomp_eq : homogeneousComponent (M * e)
        (∑ t ∈ Finset.range (M + 1), aeval ℓ (P.coeff t) * y ^ t) =
        y ^ M + ∑ t ∈ Finset.range M,
          aeval ℓ (homogeneousComponent ((M - t) * e) (P.coeff t)) * y ^ t := by
      rw [map_sum, Finset.sum_range_succ, add_comm]
      congr 1
      · have hPM : P.coeff M = 1 := hPmonic.coeff_natDegree
        rw [hPM, map_one, one_mul]
        exact hc_self (by simpa [mul_comm] using hy.pow M)
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_range] at ht
        have hsplit : M * e = (M - t) * e + t * e := by
          rw [← Nat.add_mul, Nat.sub_add_cancel ht.le]
        rw [hsplit]
        have hyt : (y ^ t).IsHomogeneous (t * e) := by simpa [mul_comm] using hy.pow t
        have hmul_comp : ∀ (a b : MvPolynomial (Fin n) k) (r1 r2 : ℕ),
            b.IsHomogeneous r2 → homogeneousComponent (r1 + r2) (a * b) =
            homogeneousComponent r1 a * b := by
          intro a b r1 r2 hb
          conv_lhs => rw [← sum_homogeneousComponent a]
          rw [Finset.sum_mul, map_sum]
          rw [Finset.sum_eq_single r1]
          · exact hc_self ((homogeneousComponent_isHomogeneous r1 a).mul hb)
          · intro u _ hu
            exact hc_ne ((homogeneousComponent_isHomogeneous u a).mul hb) (by omega)
          · intro hr1
            have hlt : a.totalDegree < r1 := by
              rw [Finset.mem_range] at hr1; omega
            have h0 : homogeneousComponent r1 a = 0 := homogeneousComponent_eq_zero r1 a hlt
            simp [h0]
        rw [hmul_comp _ _ _ _ hyt, aeval_homogeneousComponent_of_linear ℓ hℓ]
    rw [hcomp_eq] at hcomp_mem
    refine ⟨M, ?_⟩
    have hlow_mem : ∑ t ∈ Finset.range M,
        Ideal.Quotient.mk I (aeval ℓ (homogeneousComponent ((M - t) * e) (P.coeff t)) * y ^ t) ∈ J := by
      apply Submodule.sum_mem
      intro t ht
      rw [Finset.mem_range] at ht
      rw [map_mul]
      exact Ideal.mul_mem_right _ _
        (hmem_pos (Nat.mul_pos (Nat.sub_pos_of_lt ht) he) (homogeneousComponent_isHomogeneous _ _))
    have hsum0 : Ideal.Quotient.mk I y ^ M +
        ∑ t ∈ Finset.range M,
          Ideal.Quotient.mk I (aeval ℓ (homogeneousComponent ((M - t) * e) (P.coeff t)) * y ^ t) = 0 := by
      rw [← map_pow, ← map_sum, ← map_add]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hcomp_mem
    have heq_neg : Ideal.Quotient.mk I y ^ M = -(∑ t ∈ Finset.range M,
        Ideal.Quotient.mk I (aeval ℓ (homogeneousComponent ((M - t) * e) (P.coeff t)) * y ^ t)) :=
      eq_neg_of_add_eq_zero_left hsum0
    rw [heq_neg]
    exact J.neg_mem hlow_mem
  intro x hx
  rw [← sum_homogeneousComponent x, map_sum]
  apply Submodule.sum_mem
  intro e _
  by_cases he : e = 0
  · subst he
    have h0 : homogeneousComponent 0 x = 0 := by
      ext s
      rw [coeff_homogeneousComponent, coeff_zero]
      split_ifs with hs
      · have hs0 : s = 0 := by
          ext i
          rw [Finsupp.coe_zero, Pi.zero_apply]
          by_contra hi
          have hmem : i ∈ s.support := Finsupp.mem_support_iff.mpr hi
          have hle : s i ≤ ∑ j ∈ s.support, s j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          have : ∑ j ∈ s.support, s j = 0 := by
            simpa [Finsupp.degree_apply, Finsupp.sum] using hs
          omega
        subst hs0
        simpa [constantCoeff_eq] using hx
      · rfl
    simp [h0]
  · exact hhom_rad e _ (Nat.pos_of_ne_zero he) (homogeneousComponent_isHomogeneous e x)

theorem OMA.solution : type_of% @OMA.S_mo_384272.main := by
  intro k _ _ n I hI hIhom
  obtain ⟨s, hs, ℓ, hℓ, hinj, hint⟩ := exists_homog_noether_integral k n I hI hIhom
  let g : MvPolynomial (Fin s) k →ₐ[k] (MvPolynomial (Fin n) k ⧸ I) :=
    (Ideal.Quotient.mkₐ k I).comp (aeval ℓ)
  have hfin : g.Finite := by
    have hft : Algebra.FiniteType k (MvPolynomial (Fin n) k ⧸ I) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
    have hcomp : algebraMap k (MvPolynomial (Fin n) k ⧸ I) =
        g.toRingHom.comp (algebraMap k (MvPolynomial (Fin s) k)) := by
      ext x
      simp [g, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k ⧸ I),
        MvPolynomial.algebraMap_eq]
    exact hint.to_finite (hcomp ▸ RingHom.finiteType_algebraMap.mpr hft).of_comp_finiteType
  exact ⟨s, hs, ℓ, hℓ, hinj, hfin, hint, radical_contains_irrelevant hIhom ℓ hℓ hint⟩
