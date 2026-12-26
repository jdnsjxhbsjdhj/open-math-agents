import OMAStatements.S_mo_461310
import Mathlib

open MvPolynomial OMA.S_mo_461310

namespace Aux461310

section general
variable {L : Type} [Field L] {n : ℕ}

def dot (a u : Fin n → L) : L := ∑ i, a i * u i

/-- a generic direction separates finitely many points -/
lemma sep {S : Set L} (hS : S.Infinite) (A : Finset (Fin n → L)) :
    ∃ u : Fin n → L, (∀ i, u i ∈ S) ∧ ∀ a ∈ A, ∀ b ∈ A, dot a u = dot b u → a = b := by
  classical
  let l : (Fin n → L) → MvPolynomial (Fin n) L := fun a => ∑ i, C (a i) * X i
  have hl : ∀ a u, eval u (l a) = dot a u := fun a u => by simp [l, dot]
  let P : MvPolynomial (Fin n) L := ∏ ab ∈ (A ×ˢ A).filter (fun ab => ab.1 ≠ ab.2), (l ab.1 - l ab.2)
  have hP : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun ab hab => ?_
    rw [Finset.mem_filter] at hab
    intro h
    apply hab.2
    ext i
    have := congrArg (eval (Pi.single i 1)) h
    rw [map_sub, hl, hl, map_zero, sub_eq_zero] at this
    simpa [dot, Pi.single_apply] using this
  by_contra hne
  push Not at hne
  apply hP
  refine funext_set (fun _ => S) (fun _ => hS) fun u hu => ?_
  obtain ⟨a, ha, b, hb, h, hab⟩ := hne u fun i => hu i trivial
  rw [map_zero, map_prod]
  refine Finset.prod_eq_zero (i := (a, b)) (by simp [ha, hb, hab]) ?_
  rw [map_sub, hl, hl, h, sub_self]

/-- restriction of a form to the line in direction u -/
noncomputable def spec (u : Fin n → L) : MvPolynomial (Option (Fin n)) L →ₐ[L] Polynomial L :=
  aeval fun o => o.elim Polynomial.X fun i => Polynomial.C (u i)

lemma spec_chow (u : Fin n → L) (W : (Fin n → L) →₀ ℕ) : spec u (chow W) = W.prod fun a m => (Polynomial.X - Polynomial.C (-dot a u)) ^ m := by
  rw [chow, Finsupp.prod, map_prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_pow, map_add, map_sum, map_neg, sub_neg_eq_add, dot, map_sum]
  simp [spec, Polynomial.C_eq_algebraMap, map_mul]

lemma spec_ne (u : Fin n → L) (W : (Fin n → L) →₀ ℕ) : spec u (chow W) ≠ 0 := by
  rw [spec_chow]
  exact Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)

lemma spec_mult (u : Fin n → L) (W : (Fin n → L) →₀ ℕ) (a : Fin n → L) (h : ∀ b ∈ W.support, dot a u = dot b u → a = b) :
    (spec u (chow W)).rootMultiplicity (-dot a u) = W a := by
  classical
  have hne := spec_ne u W
  rw [← Polynomial.count_roots]
  rw [spec_chow] at hne ⊢
  rw [Finsupp.prod, Polynomial.roots_prod _ _ hne, Multiset.count_bind]
  have : ∀ b ∈ W.support, Multiset.count (-dot a u) ((Polynomial.X - Polynomial.C (-dot b u)) ^ W b).roots = if a = b then W b else 0 := by
    intro b hb
    rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.count_nsmul, Multiset.count_singleton]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab, if_neg fun he => hab (h b hb (neg_injective he)), mul_zero]
  show (∑ b ∈ W.support, _) = _
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  split_ifs with hs
  · rfl
  · exact (Finsupp.notMem_support_iff.1 hs).symm

lemma chow_inj [Infinite L] {W W' : (Fin n → L) →₀ ℕ} (h : chow W = chow W') : W = W' := by
  classical
  ext a
  obtain ⟨u, -, hu⟩ := sep (Set.infinite_univ (α := L)) (insert a (W.support ∪ W'.support))
  rw [← spec_mult u W a fun b hb => hu a (by simp) b (by simp only [Finset.mem_insert, Finset.mem_union]; exact Or.inr (Or.inl hb)),
    ← spec_mult u W' a fun b hb => hu a (by simp) b (by simp only [Finset.mem_insert, Finset.mem_union]; exact Or.inr (Or.inr hb)), h]

lemma map_chow (σ : L ≃+* L) (W : (Fin n → L) →₀ ℕ) : map σ.toRingHom (chow W) = chow (W.mapDomain fun a i => σ (a i)) := by
  have hinj : Function.Injective (fun (a : Fin n → L) i => σ (a i)) := fun a b h => funext fun i => σ.injective (congrFun h i)
  rw [chow, chow, Finsupp.prod_mapDomain_index_inj hinj, Finsupp.prod, map_prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp

end general

variable {K : Type} [Field K] {n : ℕ}


lemma inv_of_chow {W : (Fin n → (AlgebraicClosure K)) →₀ ℕ} (h : ChowOver K W) (σ : (AlgebraicClosure K) ≃ₐ[K] (AlgebraicClosure K)) (a : Fin n → (AlgebraicClosure K)) : W (fun i => σ (a i)) = W a := by
  obtain ⟨G, hG⟩ := h
  have hinj : Function.Injective (fun (a : Fin n → (AlgebraicClosure K)) i => σ (a i)) := fun a b h => funext fun i => σ.injective (congrFun h i)
  have h1 : map σ.toRingEquiv.toRingHom (chow W) = chow W := by
    have e : σ.toRingEquiv.toRingHom.comp (algebraMap K (AlgebraicClosure K)) = algebraMap K (AlgebraicClosure K) := RingHom.ext fun c => σ.commutes c
    rw [← hG, MvPolynomial.map_map, e]
  rw [map_chow] at h1
  have h2 := chow_inj h1
  have h3 := DFunLike.congr_fun h2 (fun i => σ (a i))
  rw [← h3]
  exact Finsupp.mapDomain_apply hinj W a

lemma conj {a b : Fin n → (AlgebraicClosure K)} (h : pt K a = pt K b) : ∃ σ : (AlgebraicClosure K) ≃ₐ[K] (AlgebraicClosure K), ∀ i, σ (a i) = b i := by
  let E := IntermediateField.adjoin K (Set.range a)
  let f : MvPolynomial (Fin n) K →ₐ[K] E := aeval fun i => ⟨a i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hf : E.val.comp f = aeval a := by ext i; simp [f]
  have hs : Function.Surjective f := by
    rintro ⟨x, hx⟩
    have : x ∈ Algebra.adjoin K (Set.range a) := by
      rw [← IntermediateField.adjoin_toSubalgebra]; exact hx
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, Subtype.ext ((DFunLike.congr_fun hf P).trans hP)⟩
  have hk : RingHom.ker f.toRingHom ≤ RingHom.ker (aeval b : MvPolynomial (Fin n) K →ₐ[K] (AlgebraicClosure K)).toRingHom := by
    intro P hP
    have h1 : (pt K a).asIdeal = (pt K b).asIdeal := by rw [h]
    show P ∈ (pt K b).asIdeal
    rw [← h1]
    show aeval a P = 0
    rw [← hf]
    show ((f P : E) : (AlgebraicClosure K)) = 0
    have : f P = 0 := hP
    rw [this]; rfl
  let τ : E →ₐ[K] (AlgebraicClosure K) := AlgHom.liftOfSurjective f hs (aeval b) hk
  obtain ⟨φ, hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := K) (L := E) (M := (AlgebraicClosure K)) (E := (AlgebraicClosure K)) τ
  have hb := Algebra.IsAlgebraic.algHom_bijective φ
  refine ⟨AlgEquiv.ofBijective φ hb, fun i => ?_⟩
  show φ (a i) = b i
  have h1 : φ (a i) = τ (f (X i)) := by
    rw [← hφ]
    show _ = φ ((f (X i) : E) : (AlgebraicClosure K))
    simp [f]
  rw [h1]
  show AlgHom.liftOfSurjective f hs (aeval b) hk (f (X i)) = _
  rw [AlgHom.liftOfSurjective_apply, aeval_X]

/-- a Galois invariant cycle supported at points with separable residue fields descends -/
lemma descend (W : (Fin n → (AlgebraicClosure K)) →₀ ℕ) (hσ : ∀ (σ : (AlgebraicClosure K) ≃ₐ[K] (AlgebraicClosure K)) a, W (fun i => σ (a i)) = W a)
    (hsep : ∀ a, W a ≠ 0 → Field.finInsepDegree K (IntermediateField.adjoin K (Set.range a)) = 1) : CycleOver K W := by
  classical
  let g : MaximalSpectrum (MvPolynomial (Fin n) K) → ℕ := fun m => if h : ∃ a, pt K a = m then W h.choose else 0
  have hg : ∀ a, g (pt K a) = W a := by
    intro a
    have h : ∃ b, pt K b = pt K a := ⟨a, rfl⟩
    simp only [g, dif_pos h]
    obtain ⟨σ, hs⟩ := conj h.choose_spec
    rw [← hσ σ h.choose]
    congr 1; ext i; exact hs i
  refine ⟨Finsupp.onFinset (W.support.image (pt K)) g fun m hm => ?_, fun a => ?_⟩
  · by_cases h : ∃ a, pt K a = m
    · obtain ⟨a, rfl⟩ := h
      rw [hg] at hm
      exact Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hm)
    · simp [g, dif_neg h] at hm
  · rw [mult, Finsupp.onFinset_apply, hg]
    by_cases h : W a = 0
    · rw [h, zero_mul]
    · rw [hsep a h, mul_one]

lemma ks_inf : (separableClosure K (AlgebraicClosure K) : Set (AlgebraicClosure K)).Infinite := by
  rcases finite_or_infinite K with hK | hK
  · have h : separableClosure K (AlgebraicClosure K) = ⊤ := by
      rw [separableClosure.eq_top_iff]; infer_instance
    rw [h]
    haveI : Infinite (AlgebraicClosure K) := IsAlgClosed.instInfinite
    exact Set.infinite_univ
  · refine Set.infinite_of_injective_forall_mem (f := algebraMap K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective fun x => ?_
    exact (separableClosure K (AlgebraicClosure K)).algebraMap_mem x

/-- a simple root of a polynomial over the separable closure lies in it -/
lemma simple_root (f : Polynomial (separableClosure K (AlgebraicClosure K))) (x : (AlgebraicClosure K)) (h0 : f.map (algebraMap _ (AlgebraicClosure K)) ≠ 0)
    (h : (f.map (algebraMap _ (AlgebraicClosure K))).rootMultiplicity x = 1) : x ∈ separableClosure K (AlgebraicClosure K) := by
  have hr : (f.map (algebraMap _ (AlgebraicClosure K))).IsRoot x := (Polynomial.rootMultiplicity_pos h0).1 (by omega)
  have hd : ¬ (Polynomial.derivative (f.map (algebraMap _ (AlgebraicClosure K)))).IsRoot x := fun hd => by
    have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot h0).2 ⟨hr, hd⟩
    omega
  have hint : IsIntegral (separableClosure K (AlgebraicClosure K)) x := Algebra.IsIntegral.isIntegral x
  have hm : minpoly (separableClosure K (AlgebraicClosure K)) x ∣ f := minpoly.dvd _ _ (by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hr)
  obtain ⟨g, rfl⟩ := hm
  have hs : IsSeparable (separableClosure K (AlgebraicClosure K)) x := by
    rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro hz
    apply hd
    rw [Polynomial.derivative_map, Polynomial.derivative_mul, hz, zero_mul, zero_add, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul,
      Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval, zero_mul]
  have h1 : x ∈ separableClosure (separableClosure K (AlgebraicClosure K)) (AlgebraicClosure K) := mem_separableClosure_iff.2 hs
  rw [separableClosure.separableClosure_eq_bot, IntermediateField.mem_bot] at h1
  obtain ⟨y, rfl⟩ := h1
  exact y.2

lemma dot_mem {W : (Fin n → (AlgebraicClosure K)) →₀ ℕ} (h : ChowOver K W) (a : Fin n → (AlgebraicClosure K)) (ha : W a = 1) (u : Fin n → (AlgebraicClosure K)) (hu : ∀ i, u i ∈ separableClosure K (AlgebraicClosure K))
    (hs : ∀ b ∈ W.support, dot a u = dot b u → a = b) : dot a u ∈ separableClosure K (AlgebraicClosure K) := by
  obtain ⟨G, hG⟩ := h
  let f : Polynomial (separableClosure K (AlgebraicClosure K)) := aeval (fun o : Option (Fin n) => o.elim Polynomial.X fun i => Polynomial.C ⟨u i, hu i⟩) G
  have hf : f.map (algebraMap _ (AlgebraicClosure K)) = spec u (chow W) := by
    rw [← hG]
    have : ((Polynomial.mapRingHom (algebraMap (separableClosure K (AlgebraicClosure K)) (AlgebraicClosure K))).comp
        (aeval (R := K) (fun o : Option (Fin n) => o.elim Polynomial.X fun i => Polynomial.C (⟨u i, hu i⟩ : separableClosure K (AlgebraicClosure K)))).toRingHom) =
        (spec u).toRingHom.comp (map (algebraMap K (AlgebraicClosure K))) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [spec, IsScalarTower.algebraMap_apply K (separableClosure K (AlgebraicClosure K)) (Polynomial (separableClosure K (AlgebraicClosure K))), Polynomial.algebraMap_eq,
          IsScalarTower.algebraMap_apply K (AlgebraicClosure K) (Polynomial (AlgebraicClosure K))]
        try rfl
      · rintro (_ | i)
        · simp [spec]
        · simp [spec]; try rfl
    exact DFunLike.congr_fun this G
  have h1 := simple_root f (-dot a u) (by rw [hf]; exact spec_ne u W) (by rw [hf, spec_mult u W a hs, ha])
  simpa using (separableClosure K (AlgebraicClosure K)).neg_mem h1

lemma coord_mem {W : (Fin n → (AlgebraicClosure K)) →₀ ℕ} (h : ChowOver K W) (a : Fin n → (AlgebraicClosure K)) (ha : W a = 1) (i : Fin n) : a i ∈ separableClosure K (AlgebraicClosure K) := by
  classical
  obtain ⟨u, hu, hs⟩ := sep (ks_inf (K := K)) (insert a W.support)
  -- move u in direction i
  let B : Finset (AlgebraicClosure K) := insert 0 (W.support.image fun b => -(dot a u - dot b u) / (a i - b i))
  obtain ⟨ε, he, hB⟩ := (ks_inf (K := K)).exists_notMem_finset B
  have hB0 : ε ≠ 0 := fun h0 => hB (by simp [B, h0])
  have hdot : ∀ b : Fin n → (AlgebraicClosure K), dot b (u + Pi.single i ε) = dot b u + b i * ε := by
    intro b
    simp [dot, mul_add, Finset.sum_add_distrib, Pi.single_apply]
  have h1 := dot_mem h a ha u hu fun b hb => hs a (by simp) b (by simp [hb])
  have h2 := dot_mem h a ha (u + Pi.single i ε) (fun j => by
      by_cases hj : j = i
      · subst hj; simpa using add_mem (hu j) he
      · simpa [Pi.single_apply, hj] using hu j) fun b hb hd => by
    rw [hdot, hdot] at hd
    by_cases hab : a i = b i
    · rw [hab] at hd
      exact hs a (by simp) b (by simp [hb]) (add_right_cancel hd)
    · exfalso
      apply hB
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨b, hb, ?_⟩)
      rw [div_eq_iff (sub_ne_zero.2 hab)]
      linear_combination -hd
  rw [hdot] at h2
  have h3 : a i * ε ∈ separableClosure K (AlgebraicClosure K) := by simpa using sub_mem h2 h1
  have := mul_mem h3 (inv_mem he)
  rwa [mul_assoc, mul_inv_cancel₀ hB0, mul_one] at this

lemma insep_one (a : Fin n → (AlgebraicClosure K)) (h : ∀ i, a i ∈ separableClosure K (AlgebraicClosure K)) : Field.finInsepDegree K (IntermediateField.adjoin K (Set.range a)) = 1 := by
  have h1 : IntermediateField.adjoin K (Set.range a) ≤ separableClosure K (AlgebraicClosure K) := by
    rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact h i
  haveI := (le_separableClosure_iff K (AlgebraicClosure K) _).1 h1
  exact Algebra.IsSeparable.finInsepDegree_eq _ _

lemma part1 (W : (Fin n → (AlgebraicClosure K)) →₀ ℕ) (h1 : ∀ a, W a ≤ 1) (h : ChowOver K W) : CycleOver K W :=
  descend W (fun σ a => inv_of_chow h σ a) fun a ha => insep_one a (coord_mem h a (by have := h1 a; omega))

lemma perfect_insep [PerfectField K] (a : Fin n → (AlgebraicClosure K)) : Field.finInsepDegree K (IntermediateField.adjoin K (Set.range a)) = 1 :=
  insep_one a fun i => by
    rw [mem_separableClosure_iff]; exact Algebra.IsSeparable.isSeparable K (a i)

lemma pt_conj (σ : (AlgebraicClosure K) ≃ₐ[K] (AlgebraicClosure K)) (a : Fin n → (AlgebraicClosure K)) : pt K (fun i => σ (a i)) = pt K a := by
  have h : (aeval (fun i => σ (a i)) : MvPolynomial (Fin n) K →ₐ[K] (AlgebraicClosure K)) = σ.toAlgHom.comp (aeval a) := by ext i; simp
  apply MaximalSpectrum.ext
  ext P
  show aeval (fun i => σ (a i)) P = 0 ↔ aeval a P = 0
  rw [h]
  show σ (aeval a P) = 0 ↔ _
  exact map_eq_zero_iff σ σ.injective

lemma part2 [PerfectField K] (W : (Fin n → (AlgebraicClosure K)) →₀ ℕ) : ChowOver K W ↔ CycleOver K W := by
  refine ⟨fun h => descend W (fun σ a => inv_of_chow h σ a) fun a _ => perfect_insep a, ?_⟩
  rintro ⟨Z, hZ⟩
  have hσ : ∀ (σ : (AlgebraicClosure K) ≃ₐ[K] (AlgebraicClosure K)), map σ.toRingEquiv.toRingHom (chow W) = chow W := by
    intro σ
    have hinj : Function.Injective (fun (a : Fin n → (AlgebraicClosure K)) i => σ (a i)) := fun a b h => funext fun i => σ.injective (congrFun h i)
    rw [map_chow]
    congr 1
    ext a
    have ha : a = fun i => σ ((σ.symm : (AlgebraicClosure K) ≃ₐ[K] (AlgebraicClosure K)) (a i)) := by ext i; simp
    conv_lhs => rw [ha]
    refine (Finsupp.mapDomain_apply hinj W (fun i => σ.symm (a i))).trans ?_
    rw [hZ, hZ, mult, mult, perfect_insep, perfect_insep, pt_conj]
  have : chow W ∈ Set.range (map (σ := Option (Fin n)) (algebraMap K (AlgebraicClosure K))) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    haveI : IsGalois K (AlgebraicClosure K) := {}
    have h1 : coeff m (chow W) ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
      rw [InfiniteGalois.mem_bot_iff_fixed]
      intro σ
      conv_rhs => rw [← hσ σ]
      rw [coeff_map]; rfl
    exact IntermediateField.mem_bot.1 h1
  exact this

end Aux461310

open OMA.S_mo_461310

namespace Aux461310

section bad
variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [CharP F p]

/-- t is not a sum of p-th powers with coefficients c_i^p s^i, by taking the derivative -/
lemma t_indep (s : F) (P : Polynomial (RatFunc F)) (h : (P.map (frobenius (RatFunc F) p)).eval (RatFunc.C s) = RatFunc.X) : False := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (Polynomial F)) (Finset.image P.coeff P.support)
  have hd' : ∀ i ∈ P.support, ∃ q : Polynomial F, algebraMap _ (RatFunc F) q = algebraMap _ (RatFunc F) (d : Polynomial F) * P.coeff i := by
    intro i hi
    obtain ⟨q, hq⟩ := hd _ (Finset.mem_image_of_mem _ hi)
    exact ⟨q, by rw [hq, Algebra.smul_def]⟩
  choose! q hq using hd'
  have e : (d : Polynomial F) ^ p * Polynomial.X = ∑ i ∈ P.support, q i ^ p * Polynomial.C (s ^ i) := by
    apply IsFractionRing.injective (Polynomial F) (RatFunc F)
    rw [map_mul, map_pow, RatFunc.algebraMap_X, ← h, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_pow, hq i hi, frobenius_def, RatFunc.algebraMap_C, map_pow]
    ring
  have h1 := congrArg Polynomial.derivative e
  have hp : (p : Polynomial F) = 0 := CharP.cast_eq_zero _ p
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sum, Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C, mul_one, mul_zero,
    add_zero, map_natCast, hp, zero_mul, zero_add, Finset.sum_const_zero] at h1
  exact nonZeroDivisors.ne_zero d.2 (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 h1)

end bad

lemma s_not_pow (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] (c : RatFunc (RatFunc k)) (h : c ^ p = RatFunc.C (RatFunc.X : RatFunc k)) : False := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- the leading coefficient of c would be a p-th root of s
  have key : ∀ (f g : Polynomial (RatFunc k)), g ≠ 0 → f ^ p = Polynomial.C (RatFunc.X : RatFunc k) * g ^ p → False := by
    intro f g hg e
    have h1 := congrArg Polynomial.leadingCoeff e
    rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow] at h1
    have hb : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hg
    generalize g.leadingCoeff = b at *
    generalize f.leadingCoeff = a at *
    have h2 : (a / b) ^ p = RatFunc.X := by
      rw [div_pow, h1, mul_div_assoc, div_self (pow_ne_zero _ hb), mul_one]
    have := t_indep p (F := k) 0 (Polynomial.C (a / b)) (by rw [Polynomial.map_C, Polynomial.eval_C, frobenius_def, h2])
    exact this
  refine key c.num c.denom c.denom_ne_zero ?_
  apply IsFractionRing.injective (Polynomial (RatFunc k)) (RatFunc (RatFunc k))
  have h1 := RatFunc.num_div_denom c
  have h2 : algebraMap (Polynomial (RatFunc k)) (RatFunc (RatFunc k)) c.denom ≠ 0 := RatFunc.algebraMap_ne_zero c.denom_ne_zero
  rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_C, ← h]
  rw [div_eq_iff h2] at h1
  rw [h1]
  ring

open MvPolynomial in
lemma bad (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p] :
      ∃ a : Fin 2 → AlgebraicClosure (RatFunc (RatFunc k)),
        a 0 ^ p = algebraMap _ _ (RatFunc.C (RatFunc.X : RatFunc k)) ∧ a 1 ^ p = algebraMap _ _ (RatFunc.X : RatFunc (RatFunc k)) ∧
        ChowOver (RatFunc (RatFunc k)) (Finsupp.single a p) ∧ ¬ CycleOver (RatFunc (RatFunc k)) (Finsupp.single a p) := by
  let K := RatFunc (RatFunc k)
  let Lb := AlgebraicClosure K
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc k) K).injective p
  haveI : CharP Lb p := charP_of_injective_algebraMap (algebraMap K Lb).injective p
  have hp0 : p ≠ 0 := hp.out.ne_zero
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Lb (RatFunc.C (RatFunc.X : RatFunc k))) (n := p) hp.out.pos
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Lb (RatFunc.X : K)) (n := p) hp.out.pos
  refine ⟨![α, β], hα, hβ, ?_, ?_⟩
  · refine ⟨X none ^ p + C (RatFunc.C (RatFunc.X : RatFunc k)) * X (some 0) ^ p + C (RatFunc.X : K) * X (some 1) ^ p, ?_⟩
    haveI : CharP (MvPolynomial (Option (Fin 2)) Lb) p := inferInstance
    unfold chow
    rw [Finsupp.prod_single_index (by rw [pow_zero]), Fin.sum_univ_two, ← add_assoc, add_pow_char, add_pow_char, mul_pow, mul_pow, ← map_pow, ← map_pow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hα, hβ]
    simp
    rfl
  · rintro ⟨Z, hZ⟩
    have h1 := hZ ![α, β]
    rw [Finsupp.single_eq_same, mult] at h1
    set E := IntermediateField.adjoin K (Set.range ![α, β]) with hE
    have hαE : α ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
    have hβE : β ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
    haveI : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    haveI : IsPurelyInseparable K E := by
      rw [hE, IntermediateField.isPurelyInseparable_adjoin_iff_pow_mem K Lb p]
      rintro _ ⟨i, rfl⟩
      refine ⟨1, ?_⟩
      fin_cases i
      · exact ⟨_, by simpa using hα.symm⟩
      · exact ⟨_, by simpa using hβ.symm⟩
    rw [IsPurelyInseparable.finInsepDegree_eq] at h1
    have hd : Module.finrank K E ∣ p := Dvd.intro_left _ h1.symm
    -- the subfield generated by α
    have hle : IntermediateField.adjoin K {α} ≤ E := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]; exact hαE
    have hdv : Module.finrank K (IntermediateField.adjoin K {α}) ∣ Module.finrank K E := IntermediateField.finrank_dvd_of_le_right hle
    have hn1 : Module.finrank K (IntermediateField.adjoin K {α}) ≠ 1 := by
      intro h
      rw [IntermediateField.finrank_eq_one_iff, IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot] at h
      obtain ⟨c, hc⟩ := h
      refine s_not_pow p c ((algebraMap K Lb).injective ?_)
      rw [map_pow, hc, hα]
    have h2 : Module.finrank K (IntermediateField.adjoin K {α}) = p := ((Nat.dvd_prime hp.out).1 (hdv.trans hd)).resolve_left hn1
    have h3 : Module.finrank K E = p := Nat.dvd_antisymm hd (h2 ▸ hdv)
    have h4 : IntermediateField.adjoin K {α} = E := IntermediateField.eq_of_le_of_finrank_eq hle (h2.trans h3.symm)
    have h5 : β ∈ Algebra.adjoin K {α} := by
      rw [← IntermediateField.adjoin_toSubalgebra, h4]; exact hβE
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h5
    obtain ⟨P, hP⟩ := h5
    have hP' : Polynomial.aeval α P = β := hP
    refine t_indep p (F := RatFunc k) (RatFunc.X : RatFunc k) P ((algebraMap K Lb).injective ?_)
    rw [← hβ, ← hP', Polynomial.aeval_eq_sum_range, sum_pow_char, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_pow, ← pow_mul, mul_comm i p, pow_mul, hα, map_mul, map_pow, frobenius_def, map_pow]

end Aux461310

theorem OMA.solution : type_of% @OMA.S_mo_461310.main :=
  ⟨fun _ _ _ W h1 h => Aux461310.part1 W h1 h, fun _ _ _ _ W => Aux461310.part2 W, fun p _ k _ _ => Aux461310.bad p k⟩
