import OMAStatements.S_mo_334338

namespace OMA.P_mo_334338

open OMA.S_mo_334338 MvPolynomial

variable {k : Type} [Field k]

/-! ### Fewer equations than unknowns -/

section Height
variable {σ : Type} [Finite σ]

lemma aeval_eq_eval (a : σ → k) (f : MvPolynomial σ k) : aeval a f = eval a f := by
  rw [← coe_aeval_eq_eval]
  rfl

/-- Translation by a. -/
noncomputable def trans (a : σ → k) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := aeval fun i => X i + C (a i)

lemma trans_trans (a : σ → k) (f : MvPolynomial σ k) : trans a (trans (-a) f) = f := by
  have : (trans a).comp (trans (-a)) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [trans]
  exact AlgHom.congr_fun this f

noncomputable def transE (a : σ → k) : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k :=
  AlgEquiv.ofAlgHom (trans a) (trans (-a)) (AlgHom.ext fun f => trans_trans a f)
    (AlgHom.ext fun f => by
      have := trans_trans (-a) f
      rw [neg_neg] at this
      exact this)

lemma aeval_trans (a : σ → k) (f : MvPolynomial σ k) : aeval a (transE (-a) f) = aeval (0 : σ → k) f := by
  have : (aeval a).comp (trans (-a)) = aeval (0 : σ → k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [trans]
  exact AlgHom.congr_fun this f

lemma height_eq (a : σ → k) : (vanishingIdeal k {a}).height = (vanishingIdeal k {(0 : σ → k)}).height := by
  rw [← RingEquiv.height_comap (transE (-a)).toRingEquiv]
  congr 1
  ext f
  rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff]
  exact Eq.congr_left (aeval_trans a f)

lemma le_height [IsAlgClosed k] : (Nat.card σ : ℕ∞) ≤ (vanishingIdeal k {(0 : σ → k)}).height := by
  have h1 : ringKrullDim (MvPolynomial σ k) = Nat.card σ := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  have h2 : ringKrullDim (MvPolynomial σ k) ≤ ((vanishingIdeal k {(0 : σ → k)}).height : WithBot ℕ∞) := by
    rw [ringKrullDim_le_iff_isMaximal_height_le]
    intro m hm
    obtain ⟨a, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hm
    rw [height_eq a]
  rw [h1] at h2
  exact_mod_cast h2

lemma exists_zero [IsAlgClosed k] (s : Finset (MvPolynomial σ k)) (hs : s.card < Nat.card σ)
    (h0 : ∀ f ∈ s, eval (0 : σ → k) f = 0) : ∃ a : σ → k, a ≠ 0 ∧ ∀ f ∈ s, eval a f = 0 := by
  by_contra hcon
  push Not at hcon
  let I : Ideal (MvPolynomial σ k) := Ideal.span s
  let M : Ideal (MvPolynomial σ k) := vanishingIdeal k {(0 : σ → k)}
  have hIM : I ≤ M := Ideal.span_le.2 fun f hf =>
    (mem_vanishingIdeal_singleton_iff _ _).2 (by rw [aeval_eq_eval]; exact h0 f hf)
  have hzero : ∀ a ∈ zeroLocus k I, a = 0 := by
    intro a ha
    by_contra hne
    obtain ⟨f, hf, hfa⟩ := hcon a hne
    apply hfa
    rw [← aeval_eq_eval]
    exact ha f (Ideal.subset_span hf)
  have hMI : M ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    exact vanishingIdeal_anti_mono fun a ha => hzero a ha
  have hMp : M.IsPrime := inferInstanceAs (vanishingIdeal k {(0 : σ → k)}).IsPrime
  have hmin : M ∈ I.minimalPrimes := by
    refine ⟨⟨hMp, hIM⟩, fun P hP _ => ?_⟩
    exact hMI.trans ((Ideal.IsPrime.radical_le_iff hP.1).2 hP.2)
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h2 := (le_height (k := k) (σ := σ)).trans h1
  have h3 : Nat.card σ ≤ s.card := by exact_mod_cast h2
  omega

end Height

/-! ### Zeros in polynomials -/

/-- The vector of polynomials with coefficients a. -/
noncomputable def vec {R : Type} [CommRing R] {n N : ℕ} (a : Fin n × Fin N → R) (i : Fin n) : Polynomial R :=
  ∑ j : Fin N, Polynomial.C (a (i, j)) * Polynomial.X ^ (j : ℕ)

lemma vec_natDegree {R : Type} [CommRing R] {n N : ℕ} (a : Fin n × Fin (N + 1) → R) (i : Fin n) :
    (vec a i).natDegree ≤ N := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

lemma vec_coeff {R : Type} [CommRing R] {n N : ℕ} (a : Fin n × Fin N → R) (i : Fin n) (j : Fin N) :
    (vec a i).coeff j = a (i, j) := by
  rw [vec, Polynomial.finset_sum_coeff, Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro l _ hl
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro h
    exact hl (Fin.ext h).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma sum_exp {R : Type} [CommRing R] {n d : ℕ} {F : MvPolynomial (Fin n) R} (hF : F.IsHomogeneous d) {m : Fin n →₀ ℕ}
    (hm : m ∈ F.support) : ∑ i, m i = d := by
  have h : Finsupp.weight (fun _ => 1) m = d := hF (mem_support_iff.1 hm)
  rw [← Finsupp.degree_eq_weight_one] at h
  rw [← h, Finsupp.degree_eq_sum]

lemma eval_natDegree {n d e N : ℕ} (F : MvPolynomial (Fin n) (Polynomial k)) (hF : F.IsHomogeneous d)
    (he : ∀ m ∈ F.support, (F.coeff m).natDegree ≤ e) (s : Fin n → Polynomial k) (hs : ∀ i, (s i).natDegree ≤ N) :
    (eval s F).natDegree ≤ e + d * N := by
  rw [eval_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add (he m hm) ?_)
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (s i ^ m i).natDegree ≤ ∑ i, m i * N :=
        Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hs i))
    _ = d * N := by rw [← Finset.sum_mul, sum_exp hF hm]

lemma eval_zero_hom {R : Type} [CommRing R] {n d : ℕ} (F : MvPolynomial (Fin n) R) (hF : F.IsHomogeneous d) (hd : 0 < d) :
    eval (0 : Fin n → R) F = 0 := by
  rw [eval_eq']
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := sum_exp hF hm
  have : ∃ i, m i ≠ 0 := by
    by_contra hh
    push Not at hh
    simp [hh] at h
    omega
  obtain ⟨i, hi⟩ := this
  rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
  rw [Pi.zero_apply, zero_pow hi]

lemma core [IsAlgClosed k] {n d : ℕ} (F : MvPolynomial (Fin n) (Polynomial k)) (hF : F.IsHomogeneous d) (hd : 0 < d)
    (hn : d < n) : ∃ s : Fin n → Polynomial k, s ≠ 0 ∧ eval s F = 0 := by
  classical
  let e : ℕ := F.support.sup fun m => (F.coeff m).natDegree
  have he : ∀ m ∈ F.support, (F.coeff m).natDegree ≤ e := fun m hm =>
    Finset.le_sup (f := fun m => (F.coeff m).natDegree) hm
  let A := MvPolynomial (Fin n × Fin (e + 1)) k
  let S : Fin n → Polynomial A := vec fun t => (X t : A)
  let G : Polynomial A := eval₂ (Polynomial.mapRingHom (C : k →+* A)) S F
  have hsp : ∀ a : Fin n × Fin (e + 1) → k, Polynomial.map (eval a) G = eval (vec a) F := by
    intro a
    have h1 := eval₂_comp_left (Polynomial.mapRingHom (eval a)) (Polynomial.mapRingHom (C : k →+* A)) S F
    have h2 : (Polynomial.mapRingHom (eval a)).comp (Polynomial.mapRingHom (C : k →+* A)) = RingHom.id _ := by
      ext <;> simp
    have h3 : (Polynomial.mapRingHom (eval a)) ∘ S = vec a := by
      funext i
      simp [S, vec, Polynomial.map_sum]
    rw [h2, h3] at h1
    exact h1
  have hco : ∀ (a : Fin n × Fin (e + 1) → k) (l : ℕ), eval a (G.coeff l) = (eval (vec a) F).coeff l := by
    intro a l
    rw [← hsp, Polynomial.coeff_map]
  let s : Finset A := (Finset.range (e + d * e + 1)).image fun l => G.coeff l
  have hcard : s.card < Nat.card (Fin n × Fin (e + 1)) := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_range, Nat.card_prod, Nat.card_fin, Nat.card_fin]
    have : (d + 1) * (e + 1) ≤ n * (e + 1) := Nat.mul_le_mul_right _ hn
    nlinarith
  have hvec0 : vec (0 : Fin n × Fin (e + 1) → k) = 0 := by
    funext i
    simp [vec]
  obtain ⟨a, ha, hz⟩ := exists_zero s hcard (by
    intro f hf
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hf
    rw [hco, hvec0, eval_zero_hom F hF hd, Polynomial.coeff_zero])
  refine ⟨vec a, ?_, ?_⟩
  · intro h
    apply ha
    funext ⟨i, j⟩
    rw [← vec_coeff a i j, h]
    simp
  · ext l
    rw [Polynomial.coeff_zero]
    by_cases hl : l < e + d * e + 1
    · rw [← hco]
      exact hz _ (Finset.mem_image.2 ⟨l, Finset.mem_range.2 hl, rfl⟩)
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have := eval_natDegree F hF he (vec a) (vec_natDegree a)
      omega

lemma eval_smul {R : Type} [CommRing R] {n d : ℕ} (F : MvPolynomial (Fin n) R) (hF : F.IsHomogeneous d) (g : R)
    (s : Fin n → R) : eval (fun i => g * s i) F = g ^ d * eval s F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∏ i, (g * s i) ^ m i = g ^ d * ∏ i, s i ^ m i := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_exp hF hm]
  rw [this]
  ring

lemma family [IsAlgClosed k] {n d : ℕ} (F : MvPolynomial (Fin n) (Polynomial k)) (hF : F.IsHomogeneous d) (hd : 0 < d)
    (hn : d < n) : ∃ s : Fin n → Polynomial k, eval s F = 0 ∧ ∀ t : k, (fun i => (s i).eval t) ≠ 0 ∧
      eval (fun i => (s i).eval t) (map (Polynomial.evalRingHom t) F) = 0 := by
  classical
  letI : NormalizedGCDMonoid (Polynomial k) := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  obtain ⟨s, hs, hsF⟩ := core F hF hd hn
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨g, hg, hg1⟩ := Finset.extract_gcd s hne
  have hc : Finset.univ.gcd s ≠ 0 := by
    intro h
    apply hs
    funext i
    rw [hg i (Finset.mem_univ i), h, zero_mul]
    rfl
  have hs' : s = fun i => Finset.univ.gcd s * g i := funext fun i => hg i (Finset.mem_univ i)
  have hgF : eval g F = 0 := by
    rw [hs', eval_smul F hF] at hsF
    rcases mul_eq_zero.1 hsF with h | h
    · exact absurd h (pow_ne_zero _ hc)
    · exact h
  refine ⟨g, hgF, fun t => ⟨fun h => ?_, ?_⟩⟩
  · have h1 : (Polynomial.X - Polynomial.C t) ∣ Finset.univ.gcd g :=
      Finset.dvd_gcd fun i _ => Polynomial.dvd_iff_isRoot.2 (congrFun h i)
    rw [hg1] at h1
    exact Polynomial.not_isUnit_X_sub_C t (isUnit_of_dvd_one h1)
  · have h1 := eval₂_comp_left (Polynomial.evalRingHom t) (RingHom.id _) g F
    have h2 : eval₂ (RingHom.id _) g F = eval g F := rfl
    rw [h2, hgF, map_zero, RingHom.comp_id] at h1
    rw [eval_map]
    exact h1.symm

lemma tsen [IsAlgClosed k] {n d : ℕ} (F : MvPolynomial (Fin n) (RatFunc k)) (hF : F.IsHomogeneous d) (hd : 0 < d)
    (hn : d < n) : ∃ x : Fin n → RatFunc k, x ≠ 0 ∧ eval x F = 0 := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial k)) F.support fun m => F.coeff m
  choose! c hc using hb
  let F' : MvPolynomial (Fin n) (Polynomial k) := ∑ m ∈ F.support, monomial m (c m)
  have hF' : F'.IsHomogeneous d := by
    refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
    rw [Finsupp.degree_eq_sum]
    exact sum_exp hF hm
  obtain ⟨s, hs, hsF⟩ := core F' hF' hd hn
  have hinj : Function.Injective (algebraMap (Polynomial k) (RatFunc k)) := IsFractionRing.injective _ _
  refine ⟨fun i => algebraMap _ _ (s i), ?_, ?_⟩
  · intro h
    apply hs
    funext i
    exact hinj (by rw [congrFun h i, Pi.zero_apply, Pi.zero_apply, map_zero])
  · have h1 : algebraMap (Polynomial k) (RatFunc k) (eval s F') =
        algebraMap (Polynomial k) (RatFunc k) b * eval (fun i => algebraMap _ _ (s i)) F := by
      rw [eval_eq' _ F, Finset.mul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have h2 : eval s (monomial m (c m)) = c m * ∏ i, s i ^ m i := by
        rw [eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
      rw [h2, map_mul, hc m hm, map_prod, Algebra.smul_def, mul_assoc]
      simp_rw [map_pow]
    rw [hsF, map_zero] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact absurd (hinj (h.trans (map_zero _).symm)) (nonZeroDivisors.ne_zero b.2)
    · exact h

/-! ### The example -/

lemma twist_eval {R : Type} [CommRing R] (f : Polynomial k →+* R) (x : Fin 2 → R) :
    eval x (map f (twist k)) = x 0 ^ 2 - f Polynomial.X * x 1 ^ 2 := by
  simp [twist]

lemma twist_hom : (twist k).IsHomogeneous 2 := by
  unfold twist
  refine IsHomogeneous.sub ?_ ?_
  · exact isHomogeneous_X_pow _ _
  · have h := (isHomogeneous_C (Fin 2) (Polynomial.X : Polynomial k)).mul (isHomogeneous_X_pow (R := Polynomial k) (1 : Fin 2) 2)
    rwa [zero_add] at h

lemma twist_generic (x : Fin 2 → RatFunc k)
    (h : eval x (map (algebraMap (Polynomial k) (RatFunc k)) (twist k)) = 0) : x = 0 := by
  rw [twist_eval, RatFunc.algebraMap_X, sub_eq_zero] at h
  have h1 : x 1 = 0 := by
    by_contra h1
    have h0 : x 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at h
      exact mul_ne_zero RatFunc.X_ne_zero (pow_ne_zero 2 h1) h.symm
    have h2 := congrArg RatFunc.intDegree h
    rw [pow_two, pow_two, RatFunc.intDegree_mul h0 h0, RatFunc.intDegree_mul RatFunc.X_ne_zero (mul_ne_zero h1 h1),
      RatFunc.intDegree_mul h1 h1, RatFunc.intDegree_X] at h2
    omega
  have h0 : x 0 = 0 := by
    rw [h1, zero_pow two_ne_zero, mul_zero] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 h
  funext i
  fin_cases i
  · exact h0
  · exact h1

lemma twist_point {L : Type} [Field L] [IsAlgClosed L] (f : Polynomial k →+* L) :
    ∃ x : Fin 2 → L, x ≠ 0 ∧ eval x (map f (twist k)) = 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (f Polynomial.X) (n := 2) (by norm_num)
  refine ⟨![r, 1], fun h => ?_, ?_⟩
  · have := congrFun h 1
    simp at this
  · rw [twist_eval]
    simp [hr]

end OMA.P_mo_334338

open OMA.S_mo_334338 OMA.P_mo_334338 in
theorem OMA.solution : type_of% @OMA.S_mo_334338.main := by
  intro k _ _
  exact ⟨fun n d F hF hd hn => tsen F hF hd hn, fun n d F hF hd hn => family F hF hd hn,
    twist_hom, fun t => twist_point _, twist_generic, twist_point _⟩
