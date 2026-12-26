import OMAStatements.S_mo_343828

/-!
Source: https://mathoverflow.net/questions/343828
Credit: @Kay0k1

A valuation with finite residue field is the spectral norm. For the unit disc the Gauss point specializes to a point of
rank two.
-/

namespace OMA.P_mo_343828

open OMA.S_mo_343828 Filter Topology Polynomial

/-! ### Valuations with finite residue field -/

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

section core
variable {A L Γ : Type} [CommRing A] [Algebra K A] [Field L] [Algebra K L] [FiniteDimensional K L]
  [LinearOrderedCommGroupWithZero Γ] (φ : A →ₐ[K] L) (v : Valuation A Γ) (h0 : ∀ f, v f = 0 ↔ φ f = 0)

include h0 in
lemma val_congr (x y : A) (h : φ x = φ y) : v x = v y := by
  have h1 : v (x - y) = 0 := (h0 _).2 (by rw [map_sub, h, sub_self])
  have h2 : x = y + (x - y) := by ring
  have h3 : y = x - (x - y) := by ring
  apply le_antisymm
  · rw [h2]
    refine (v.map_add _ _).trans ?_
    rw [h1]; simp
  · conv_lhs => rw [h3]
    refine (v.map_sub _ _).trans ?_
    rw [h1]; simp

include h0 in
/-- The relation given by the minimal polynomial. -/
lemma val_pow (h : A) : v (h ^ (minpoly K (φ h)).natDegree) =
    v (∑ i ∈ Finset.range (minpoly K (φ h)).natDegree, algebraMap K A ((minpoly K (φ h)).coeff i) * h ^ i) := by
  set P := minpoly K (φ h) with hP
  have hm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (φ h))
  rw [← v.map_neg (∑ i ∈ Finset.range P.natDegree, _)]
  refine val_congr φ v h0 _ _ ?_
  have h1 : aeval (φ h) P = 0 := minpoly.aeval K (φ h)
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at h1
  rw [map_neg, map_sum, map_pow, eq_neg_iff_add_eq_zero, add_comm, ← h1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, AlgHom.commutes, Algebra.smul_def]

variable (h1 : ∀ c : K, ‖c‖ ≤ 1 → v (algebraMap K A c) ≤ 1) (h2 : ∀ c : K, ‖c‖ < 1 → v (algebraMap K A c) < 1)

lemma natDegree_pos' (x : L) : 0 < (minpoly K x).natDegree :=
  minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)

include h0 h1 in
lemma val_le_one (h : A) (hs : spectralNorm K L (φ h) ≤ 1) : v h ≤ 1 := by
  have hc := (spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral (φ h)))).1 hs
  by_contra hlt
  push Not at hlt
  have key := val_pow φ v h0 h
  have : v (∑ i ∈ Finset.range (minpoly K (φ h)).natDegree, algebraMap K A ((minpoly K (φ h)).coeff i) * h ^ i) <
      v h ^ (minpoly K (φ h)).natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hlt))) fun i hi => ?_
    rw [map_mul, map_pow]
    calc v (algebraMap K A ((minpoly K (φ h)).coeff i)) * v h ^ i ≤ 1 * v h ^ i := by gcongr; exact h1 _ (hc i)
      _ = v h ^ i := one_mul _
      _ < _ := pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)
  rw [← key, map_pow] at this
  exact lt_irrefl _ this

lemma coeff_lt (x : L) (hs : spectralNorm K L x < 1) (i : ℕ) (hi : i < (minpoly K x).natDegree) :
    ‖(minpoly K x).coeff i‖ < 1 := by
  by_contra h
  push Not at h
  have h3 : spectralValueTerms (minpoly K x) i ≤ spectralValue (minpoly K x) :=
    le_ciSup (spectralValueTerms_bddAbove _) i
  rw [spectralValueTerms_of_lt_natDegree _ hi] at h3
  have h4 : (1 : ℝ) ≤ ‖(minpoly K x).coeff i‖ ^ (1 / ((minpoly K x).natDegree - i : ℝ)) := by
    refine Real.one_le_rpow h ?_
    have : (i : ℝ) < (minpoly K x).natDegree := by exact_mod_cast hi
    exact div_nonneg zero_le_one (by linarith)
  exact absurd (h4.trans h3) (not_le.2 hs)

include h0 h1 h2 in
lemma val_lt_one (h : A) (hs : spectralNorm K L (φ h) < 1) : v h < 1 := by
  have hle := val_le_one φ v h0 h1 h hs.le
  have key := val_pow φ v h0 h
  have : v (∑ i ∈ Finset.range (minpoly K (φ h)).natDegree, algebraMap K A ((minpoly K (φ h)).coeff i) * h ^ i) < 1 := by
    refine v.map_sum_lt one_ne_zero fun i hi => ?_
    rw [map_mul, map_pow]
    calc v (algebraMap K A ((minpoly K (φ h)).coeff i)) * v h ^ i ≤ v (algebraMap K A ((minpoly K (φ h)).coeff i)) * 1 := by
          gcongr; exact pow_le_one₀ zero_le hle
      _ = v (algebraMap K A ((minpoly K (φ h)).coeff i)) := mul_one _
      _ < 1 := h2 _ (coeff_lt _ hs i (Finset.mem_range.1 hi))
  rw [← key, map_pow] at this
  by_contra hcon
  push Not at hcon
  exact absurd this (not_lt.2 (one_le_pow₀ hcon))

include h0 h1 h2 in
lemma val_le_one_iff (hφ : Function.Surjective φ) (h : A) : v h ≤ 1 ↔ spectralNorm K L (φ h) ≤ 1 := by
  refine ⟨fun hv => ?_, val_le_one φ v h0 h1 h⟩
  by_contra hs
  push Not at hs
  have hne : φ h ≠ 0 := by
    intro h3
    rw [h3, spectralNorm_zero] at hs
    exact absurd hs (by norm_num)
  obtain ⟨k, hk⟩ := hφ (φ h)⁻¹
  have hmul : spectralNorm K L (φ k) * spectralNorm K L (φ h) = 1 := by
    have h3 := spectralAlgNorm_mul (K := K) (φ k) (φ h)
    rw [hk, inv_mul_cancel₀ hne, spectralAlgNorm_one] at h3
    rw [hk]
    exact h3.symm
  have hk1 : spectralNorm K L (φ k) < 1 := by
    by_contra h3
    push Not at h3
    nlinarith
  have hvk := val_lt_one φ v h0 h1 h2 k hk1
  have hprod : v k * v h = 1 := by
    rw [← map_mul, ← map_one v]
    refine val_congr φ v h0 _ _ ?_
    rw [map_mul, hk, inv_mul_cancel₀ hne, map_one]
  have : v k * v h < 1 := lt_of_le_of_lt (mul_le_of_le_one_right zero_le hv) hvk
  exact absurd hprod this.ne

include h0 h1 h2 in
lemma val_le_iff (hφ : Function.Surjective φ) (f g : A) :
    v f ≤ v g ↔ (φ g = 0 → φ f = 0) ∧ (φ g ≠ 0 → spectralNorm K L (φ f / φ g) ≤ 1) := by
  by_cases hg : φ g = 0
  · have : v g = 0 := (h0 g).2 hg
    rw [this, le_zero_iff, h0]
    simp [hg]
  · have hg' : 0 < v g := zero_lt_iff.2 fun h => hg ((h0 g).1 h)
    obtain ⟨h, hh⟩ := hφ (φ f / φ g)
    have h3 : v f = v h * v g := by
      rw [← map_mul]
      refine val_congr φ v h0 _ _ ?_
      rw [map_mul, hh, div_mul_cancel₀ _ hg]
    rw [h3, mul_le_iff_le_one_left hg', val_le_one_iff φ v h0 h1 h2 hφ, hh]
    simp [hg]

end core

variable {A : Type} [CommRing A] [TopologicalSpace A] [Algebra K A] {Ap : Set A}

lemma exists_val (v : Spa A Ap) : ∃ (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (w : Valuation A Γ),
    ∀ x y, v.rel.vle x y ↔ w x ≤ w y := by
  let _ := v.rel
  exact ⟨ValuativeRel.ValueGroupWithZero A, inferInstance, ValuativeRel.valuation A,
    fun x y => Valuation.Compatible.vle_iff_le x y⟩

lemma rel_iff (hc : Continuous (algebraMap K A)) (hAp : ∀ c : K, ‖c‖ ≤ 1 → algebraMap K A c ∈ Ap) (v : Spa A Ap)
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] (φ : A →ₐ[K] L) (hφ : Function.Surjective φ)
    (h0 : ∀ f, v.rel.vle f 0 ↔ φ f = 0) (f g : A) :
    v.rel.vle f g ↔ (φ g = 0 → φ f = 0) ∧ (φ g ≠ 0 → spectralNorm K L (φ f / φ g) ≤ 1) := by
  obtain ⟨Γ, _, w, hw⟩ := exists_val v
  rw [hw]
  refine val_le_iff φ w (fun f => ?_) (fun c hc' => ?_) (fun c hc' => ?_) hφ f g
  · rw [← h0, hw, map_zero, le_zero_iff]
  · have := v.bound _ (hAp c hc')
    rwa [hw, map_one] at this
  · have h1 : ¬ v.rel.vle 1 0 := v.rel.not_vle_one_zero
    have h2 := v.cont 1 h1
    have h3 : Tendsto (fun n : ℕ => algebraMap K A (c ^ n)) atTop (𝓝 0) := by
      have := (hc.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc')
      rwa [map_zero] at this
    obtain ⟨n, hn⟩ := (h3.eventually (h2.mem_nhds h1)).exists
    have hn' : ¬ v.rel.vle 1 (algebraMap K A (c ^ n)) := hn
    rw [hw, map_one, map_pow, map_pow] at hn'
    by_contra hcon
    push Not at hcon
    exact hn' (one_le_pow₀ hcon)

lemma spa_ext (v w : Spa A Ap) (h : ∀ f g, v.rel.vle f g ↔ w.rel.vle f g) : v = w := by
  obtain ⟨r, _, _⟩ := v
  obtain ⟨r', _, _⟩ := w
  have : r = r' := ValuativeRel.ext (funext fun f => funext fun g => propext (h f g))
  subst this
  rfl

lemma classical_unique (hc : Continuous (algebraMap K A)) (hAp : ∀ c : K, ‖c‖ ≤ 1 → algebraMap K A c ∈ Ap)
    (v w : Spa A Ap) (m : Ideal A) (hv : ClassicalAt K v m) (hw : ClassicalAt K w m) : v = w := by
  obtain ⟨hm, hf, hv⟩ := hv
  obtain ⟨-, -, hw⟩ := hw
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have hs : Function.Surjective (Ideal.Quotient.mkₐ K m) := Ideal.Quotient.mkₐ_surjective K m
  have e : ∀ f, Ideal.Quotient.mkₐ K m f = 0 ↔ f ∈ m := fun f => Ideal.Quotient.eq_zero_iff_mem
  refine spa_ext v w fun f g => ?_
  rw [rel_iff hc hAp v (Ideal.Quotient.mkₐ K m) hs (fun f => by rw [e, hv]),
    rel_iff hc hAp w (Ideal.Quotient.mkₐ K m) hs (fun f => by rw [e, hw])]

lemma classical_closed (hc : Continuous (algebraMap K A)) (hAp : ∀ c : K, ‖c‖ ≤ 1 → algebraMap K A c ∈ Ap)
    (v : Spa A Ap) (m : Ideal A) (hv : ClassicalAt K v m) : IsClosed {v} := by
  refine isClosed_of_closure_subset fun w hw => ?_
  rw [mem_closure_iff] at hw
  have key : ∀ f g, w.rel.vle f g → ¬ w.rel.vle g 0 → v.rel.vle f g ∧ ¬ v.rel.vle g 0 := by
    intro f g h1 h2
    obtain ⟨x, hx, rfl⟩ := hw _ (TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, g, rfl⟩) ⟨h1, h2⟩
    exact hx
  have h1 : ∀ f, f ∈ m → w.rel.vle f 0 := by
    intro f hf
    by_contra h
    have h2 := (key f f ((w.rel.vle_total f f).elim id id) h).2
    exact h2 ((hv.2.2 f).1 hf)
  refine Set.mem_singleton_iff.2 (classical_unique hc hAp w v m ⟨hv.1, hv.2.1, fun f => ⟨h1 f, fun hf => ?_⟩⟩ hv)
  by_contra hfm
  obtain ⟨g, i, hi, hg⟩ := hv.1.exists_inv hfm
  refine w.rel.not_vle_one_zero ?_
  rw [← hg]
  refine w.rel.vle_add ?_ (h1 i hi)
  have := w.rel.mul_vle_mul_left hf g
  rwa [zero_mul, mul_comm] at this

end

/-! ### The Gauss point and a specialization -/

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- The coefficients. -/
noncomputable def co (f : Tate K) (n : ℕ) : K := PowerSeries.coeff n f.1

/-- The first coefficient of maximal norm has index `i`. -/
def Lead (f : Tate K) (i : ℕ) : Prop := (∀ k, ‖co f k‖ ≤ ‖co f i‖) ∧ (∀ k < i, ‖co f k‖ < ‖co f i‖)

lemma exists_lead (f : Tate K) : ∃ i, Lead f i := by
  classical
  have h : ∃ i, ∀ k, ‖co f k‖ ≤ ‖co f i‖ := by
    by_cases h0 : ∀ k, co f k = 0
    · exact ⟨0, fun k => by rw [h0, h0]⟩
    · push Not at h0
      obtain ⟨j, hj⟩ := h0
      have ht : Tendsto (fun n => ‖co f n‖) atTop (𝓝 0) := f.2
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (norm_pos_iff.2 hj)))
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.range (N + j + 1)) (fun n => ‖co f n‖) ⟨j, by simp⟩
      refine ⟨i, fun k => ?_⟩
      by_cases hk : k < N + j + 1
      · exact hi k (Finset.mem_range.2 hk)
      · exact (hN k (by omega)).le.trans (hi j (Finset.mem_range.2 (by omega)))
  refine ⟨Nat.find h, Nat.find_spec h, fun k hk => ?_⟩
  by_contra hcon
  push Not at hcon
  exact Nat.find_min h hk fun l => (Nat.find_spec h l).trans hcon

noncomputable def n0 (f : Tate K) : ℕ := (exists_lead f).choose
noncomputable def M (f : Tate K) : ℝ := ‖co f (n0 f)‖

lemma lead (f : Tate K) : Lead f (n0 f) := (exists_lead f).choose_spec
lemma le_M (f : Tate K) (k : ℕ) : ‖co f k‖ ≤ M f := (lead f).1 k
lemma lt_M (f : Tate K) (k : ℕ) (h : k < n0 f) : ‖co f k‖ < M f := (lead f).2 k h
lemma M_nonneg (f : Tate K) : 0 ≤ M f := norm_nonneg _

lemma lead_unique (f : Tate K) (i : ℕ) (h : Lead f i) : n0 f = i ∧ M f = ‖co f i‖ := by
  have h1 : n0 f = i := by
    rcases lt_trichotomy (n0 f) i with h2 | h2 | h2
    · exact absurd (h.2 _ h2) (not_lt.2 ((lead f).1 i))
    · exact h2
    · exact absurd ((lead f).2 _ h2) (not_lt.2 (h.1 _))
  exact ⟨h1, by rw [M, h1]⟩

lemma co_ext (f g : Tate K) (h : ∀ k, co f k = co g k) : f = g :=
  Subtype.ext (PowerSeries.ext h)

lemma co_add (f g : Tate K) (k : ℕ) : co (f + g) k = co f k + co g k := map_add _ _ _
lemma co_zero (k : ℕ) : co (0 : Tate K) k = 0 := map_zero _
lemma co_mul (f g : Tate K) (k : ℕ) : co (f * g) k = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, co f p.1 * co g p.2 :=
  PowerSeries.coeff_mul _ _ _

lemma M_eq_zero (f : Tate K) (h : M f = 0) : f = 0 := by
  refine co_ext _ _ fun k => ?_
  rw [co_zero]
  exact norm_le_zero_iff.1 (h ▸ le_M f k)

lemma M_zero : M (0 : Tate K) = 0 := by rw [M, co_zero, norm_zero]

lemma sum_lt {ι : Type} (s : Finset ι) (F : ι → K) (B : ℝ) (hB : 0 < B) (h : ∀ i ∈ s, ‖F i‖ < B) : ‖∑ i ∈ s, F i‖ < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma sum_le {ι : Type} (s : Finset ι) (F : ι → K) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, ‖F i‖ ≤ B) : ‖∑ i ∈ s, F i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_add_big (x y : K) (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl h.le)
  · by_contra hcon
    push Not at hcon
    have h1 : ‖x + y + -y‖ ≤ max ‖x + y‖ ‖-y‖ := IsUltrametricDist.norm_add_le_max _ _
    rw [add_neg_cancel_right, norm_neg] at h1
    exact absurd (h1.trans_lt (max_lt hcon h)) (lt_irrefl _)

lemma mul_facts (f g : Tate K) (hf : 0 < M f) (hg : 0 < M g) : n0 (f * g) = n0 f + n0 g ∧ M (f * g) = M f * M g := by
  classical
  have hsmall : ∀ a b, a < n0 f ∨ b < n0 g → ‖co f a * co g b‖ < M f * M g := by
    intro a b h
    rw [norm_mul]
    rcases h with h | h
    · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (lt_M f a h) (le_M g b) (norm_nonneg _) hg
    · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (le_M f a) (lt_M g b h) (norm_nonneg _) hf
  have hpos := mul_pos hf hg
  have h1 : ‖co (f * g) (n0 f + n0 g)‖ = M f * M g := by
    rw [co_mul, ← Finset.add_sum_erase _ _ (Finset.HasAntidiagonal.mem_antidiagonal.2 (rfl : (n0 f, n0 g).1 + (n0 f, n0 g).2 = _))]
    have h2 : ‖co f (n0 f) * co g (n0 g)‖ = M f * M g := norm_mul _ _
    rw [norm_add_big _ _ ?_, h2]
    rw [h2]
    refine sum_lt _ _ _ hpos fun p hp => hsmall _ _ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_erase.1 hp
    have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp2
    by_contra hcon
    push Not at hcon
    simp only at h3
    exact hp1 (Prod.ext (by simp only; omega) (by simp only; omega))
  have h2 : Lead (f * g) (n0 f + n0 g) := by
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · rw [h1, co_mul]
      refine sum_le _ _ _ hpos.le fun p _ => ?_
      rw [norm_mul]
      exact mul_le_mul (le_M f _) (le_M g _) (norm_nonneg _) hf.le
    · rw [h1, co_mul]
      refine sum_lt _ _ _ hpos fun p hp => hsmall _ _ ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      omega
  obtain ⟨h3, h4⟩ := lead_unique _ _ h2
  exact ⟨h3, h4.trans h1⟩

lemma M_mul (f g : Tate K) : M (f * g) = M f * M g := by
  rcases (M_nonneg f).eq_or_lt with hf | hf
  · rw [M_eq_zero f hf.symm, zero_mul, M_zero, zero_mul]
  · rcases (M_nonneg g).eq_or_lt with hg | hg
    · rw [M_eq_zero g hg.symm, mul_zero, M_zero, mul_zero]
    · exact (mul_facts f g hf hg).2

lemma M_le (f : Tate K) (B : ℝ) (h : ∀ k, ‖co f k‖ ≤ B) : M f ≤ B := h _

lemma M_add (f g : Tate K) (B : ℝ) (hf : M f ≤ B) (hg : M g ≤ B) : M (f + g) ≤ B := by
  refine M_le _ _ fun k => ?_
  rw [co_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((le_M f k).trans hf) ((le_M g k).trans hg))

lemma co_one (k : ℕ) : co (1 : Tate K) k = if k = 0 then 1 else 0 := PowerSeries.coeff_one k

lemma one_facts : n0 (1 : Tate K) = 0 ∧ M (1 : Tate K) = 1 := by
  have : Lead (1 : Tate K) 0 := by
    refine ⟨fun k => ?_, fun k hk => absurd hk (by omega)⟩
    rw [co_one, co_one, if_pos rfl]
    split_ifs <;> simp
  obtain ⟨h1, h2⟩ := lead_unique _ _ this
  exact ⟨h1, by rw [h2, co_one]; simp⟩

/-- The variable. -/
noncomputable def TT : Tate K := ⟨PowerSeries.X, by
  change Tendsto (fun n => ‖PowerSeries.coeff n (PowerSeries.X : PowerSeries K)‖) atTop (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [PowerSeries.coeff_X, if_neg (by omega), norm_zero]⟩

lemma co_T (k : ℕ) : co (TT : Tate K) k = if k = 1 then 1 else 0 := PowerSeries.coeff_X k

lemma T_facts : n0 (TT : Tate K) = 1 ∧ M (TT : Tate K) = 1 := by
  have : Lead (TT : Tate K) 1 := by
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · rw [co_T, co_T, if_pos rfl]
      split_ifs <;> simp
    · rw [co_T, co_T, if_neg (by omega)]
      simp
  obtain ⟨h1, h2⟩ := lead_unique _ _ this
  exact ⟨h1, by rw [h2, co_T]; simp⟩

/-- The Gauss valuation. -/
noncomputable def relG : ValuativeRel (Tate K) where
  vle f g := M f ≤ M g
  vle_total f g := le_total _ _
  vle_trans h h' := le_trans h h'
  vle_add h h' := M_add _ _ _ h h'
  mul_vle_mul_left h z := by
    rw [M_mul, M_mul]
    exact mul_le_mul_of_nonneg_right h (M_nonneg z)
  vle_mul_cancel {x y z} hz h := by
    rw [M_zero, not_le] at hz
    rw [M_mul, M_mul] at h
    exact le_of_mul_le_mul_right h hz
  not_vle_one_zero := by
    rw [M_zero, one_facts.2]; norm_num
  vle_mul_comm {x y} := by rw [mul_comm]

/-- The relation of the valuation of rank two. -/
def leR (f g : Tate K) : Prop := M f < M g ∨ (M f = M g ∧ (M f = 0 ∨ n0 g ≤ n0 f))

lemma leR_zero (f : Tate K) : leR f 0 ↔ M f = 0 := by
  unfold leR
  rw [M_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (not_lt.2 (M_nonneg f))
    · exact h.1
  · exact fun h => Or.inr ⟨h, Or.inl h⟩

lemma leR_mul (x y z : Tate K) (hz : 0 < M z) : leR (x * z) (y * z) ↔ leR x y := by
  unfold leR
  rw [M_mul, M_mul, mul_lt_mul_iff_left₀ hz, mul_left_inj' hz.ne']
  refine or_congr_right (and_congr_right fun hxy => ?_)
  rcases (M_nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · rw [(mul_facts x z hx hz).1, (mul_facts y z (hxy ▸ hx) hz).1]
    have h1 : M x * M z ≠ 0 := (mul_pos hx hz).ne'
    have h2 : M x ≠ 0 := hx.ne'
    simp [h2, hz.ne']

noncomputable def relR : ValuativeRel (Tate K) where
  vle := leR
  vle_total f g := by
    unfold leR
    rcases lt_trichotomy (M f) (M g) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (n0 g) (n0 f) with h' | h'
      · exact Or.inl (Or.inr ⟨h, Or.inr h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr h'⟩)
    · exact Or.inr (Or.inl h)
  vle_trans {z y x} h h' := by
    unfold leR at *
    rcases h with h | ⟨h, h1⟩
    · rcases h' with h' | ⟨h', -⟩
      · exact Or.inl (h.trans h')
      · exact Or.inl (h' ▸ h)
    · rcases h' with h' | ⟨h', h2⟩
      · exact Or.inl (h ▸ h')
      · refine Or.inr ⟨h.trans h', ?_⟩
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · rcases h2 with h2 | h2
          · exact Or.inl (h.trans h2)
          · exact Or.inr (h2.trans h1)
  vle_add {x y z} h h' := by
    have hx : M x ≤ M z := h.elim le_of_lt fun h => h.1.le
    have hy : M y ≤ M z := h'.elim le_of_lt fun h => h.1.le
    rcases (M_add x y _ hx hy).lt_or_eq with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      by_cases h0 : M z = 0
      · exact Or.inl (h1.trans h0)
      · right
        by_contra hcon
        push Not at hcon
        have small : ∀ w : Tate K, leR w z → ‖co w (n0 (x + y))‖ < M z := by
          intro w hw
          rcases hw with hw | ⟨hw, hw'⟩
          · exact (le_M _ _).trans_lt hw
          · have := hw'.resolve_left (hw ▸ h0)
            exact hw ▸ lt_M w _ (hcon.trans_le this)
        have h2 : M (x + y) < M z := by
          change ‖co (x + y) (n0 (x + y))‖ < _
          rw [co_add]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (small x h) (small y h'))
        exact absurd h1 h2.ne
  mul_vle_mul_left {x y} h z := by
    rcases (M_nonneg z).eq_or_lt with hz | hz
    · rw [M_eq_zero z hz.symm, mul_zero, mul_zero, leR_zero, M_zero]
    · exact (leR_mul x y z hz).2 h
  vle_mul_cancel {x y z} hz h := by
    rw [leR_zero] at hz
    exact (leR_mul x y z (lt_of_le_of_ne (M_nonneg z) (Ne.symm hz))).1 h
  not_vle_one_zero := by
    rw [leR_zero, one_facts.2]; norm_num
  vle_mul_comm {x y} := by
    rw [mul_comm]
    exact Or.inr ⟨rfl, Or.inr le_rfl⟩

lemma co_near (f f' : Tate K) (B : ℝ) (k : ℕ) (h : ‖PowerSeries.coeff k f'.1 - PowerSeries.coeff k f.1‖ < B)
    (hf : ‖co f k‖ < B) : ‖co f' k‖ < B := by
  have : co f' k = (co f' k - co f k) + co f k := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h hf)

lemma co_near' (f f' : Tate K) (B : ℝ) (k : ℕ) (h : ‖PowerSeries.coeff k f'.1 - PowerSeries.coeff k f.1‖ < B)
    (hf : ‖co f k‖ ≤ B) : ‖co f' k‖ ≤ B := by
  have : co f' k = (co f' k - co f k) + co f k := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le hf)

/-- The Gauss point. -/
noncomputable def ptG : Spa (Tate K) (unitBall K) where
  rel := relG
  cont g hg := by
    have hg' : 0 < M g := by
      have : ¬ M g ≤ M (0 : Tate K) := hg
      rwa [M_zero, not_le] at this
    intro f hf
    have hf' : M f < M g := not_le.1 hf
    refine ⟨M g, hg', fun f' h => ?_⟩
    change ¬ M g ≤ M f'
    exact not_le.2 (co_near f f' _ _ (h _) ((le_M f _).trans_lt hf'))
  bound f hf := by
    change M f ≤ M 1
    rw [one_facts.2]
    exact M_le _ _ hf

/-- Its specialization. -/
noncomputable def ptR : Spa (Tate K) (unitBall K) where
  rel := relR
  cont g hg := by
    have hg' : 0 < M g := by
      have h : ¬ leR g 0 := hg
      rw [leR_zero] at h
      exact lt_of_le_of_ne (M_nonneg g) (Ne.symm h)
    intro f hf
    have hf' : ¬ leR g f := hf
    unfold leR at hf'
    push Not at hf'
    obtain ⟨h1, h2⟩ := hf'
    refine ⟨M g, hg', fun f' h => ?_⟩
    change ¬ leR g f'
    unfold leR
    push Not
    have h3 : M f' ≤ M g := M_le _ _ fun k => co_near' f f' _ k (h k) ((le_M f k).trans h1)
    refine ⟨h3, fun h4 => ⟨hg'.ne', ?_⟩⟩
    by_contra hcon
    push Not at hcon
    have h5 : ‖co f (n0 f')‖ < M g := by
      rcases h1.lt_or_eq with h6 | h6
      · exact (le_M f _).trans_lt h6
      · exact h6 ▸ lt_M f _ (hcon.trans_lt (h2 h6.symm).2)
    exact absurd (co_near f f' _ _ (h _) h5) (not_lt.2 h4.le)
  bound f hf := by
    change leR f 1
    unfold leR
    rw [one_facts.2, one_facts.1]
    rcases (M_le f 1 hf).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inr (Nat.zero_le _)⟩

lemma not_closed : ¬ IsClosed {(ptG : Spa (Tate K) (unitBall K))} := by
  intro h
  have h1 : (ptR : Spa (Tate K) (unitBall K)) ∈ closure {(ptG : Spa (Tate K) (unitBall K))} := by
    rw [mem_closure_iff]
    intro U hU hR
    refine ⟨ptG, ?_, rfl⟩
    induction hU with
    | basic U hU =>
      obtain ⟨f, g, rfl⟩ := hU
      obtain ⟨h2, h3⟩ := hR
      have h2' : leR f g := h2
      have h3' : ¬ leR g 0 := h3
      rw [leR_zero] at h3'
      refine ⟨h2'.elim le_of_lt fun h => h.1.le, ?_⟩
      change ¬ M g ≤ M 0
      rw [M_zero, not_le]
      exact lt_of_le_of_ne (M_nonneg g) (Ne.symm h3')
    | univ => trivial
    | inter U V _ _ hU hV => exact ⟨hU hR.1, hV hR.2⟩
    | sUnion S _ ih =>
      obtain ⟨U, hU, hR⟩ := hR
      exact ⟨U, hU, ih U hU hR⟩
  rw [h.closure_eq, Set.mem_singleton_iff] at h1
  have h2 : (ptG : Spa (Tate K) (unitBall K)).rel.vle 1 TT := by
    change M 1 ≤ M TT
    rw [one_facts.2, T_facts.2]
  rw [← h1] at h2
  have h3 : leR (1 : Tate K) TT := h2
  unfold leR at h3
  rw [one_facts.2, T_facts.2, one_facts.1, T_facts.1] at h3
  norm_num at h3

/-! ### The origin of the disc -/

lemma co_mul_zero (f g : Tate K) : co (f * g) 0 = co f 0 * co g 0 := by
  rw [co_mul]; simp

noncomputable def ptO : Spa (Tate K) (unitBall K) where
  rel :=
    { vle := fun f g => ‖co f 0‖ ≤ ‖co g 0‖
      vle_total := fun f g => le_total _ _
      vle_trans := fun h h' => le_trans h h'
      vle_add := fun h h' => by
        rw [co_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')
      mul_vle_mul_left := fun h z => by
        rw [co_mul_zero, co_mul_zero, norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
      vle_mul_cancel := fun {x y z} hz h => by
        rw [co_zero, norm_zero, not_le] at hz
        rw [co_mul_zero, co_mul_zero, norm_mul, norm_mul] at h
        exact le_of_mul_le_mul_right h hz
      not_vle_one_zero := by
        rw [co_zero, co_one]; norm_num
      vle_mul_comm := fun {x y} => by rw [mul_comm] }
  cont g hg := by
    have hg' : 0 < ‖co g 0‖ := by
      have : ¬ ‖co g 0‖ ≤ ‖co (0 : Tate K) 0‖ := hg
      rwa [co_zero, norm_zero, not_le] at this
    intro f hf
    refine ⟨_, hg', fun f' h => ?_⟩
    exact not_le.2 (co_near f f' _ 0 (h 0) (not_le.1 hf))
  bound f hf := by
    change ‖co f 0‖ ≤ ‖co 1 0‖
    rw [co_one, if_pos rfl, norm_one]
    exact hf 0

/-- Evaluation at the origin. -/
noncomputable def ev : Tate K →ₐ[K] K where
  toFun f := co f 0
  map_one' := by rw [co_one]; simp
  map_mul' := co_mul_zero
  map_zero' := co_zero 0
  map_add' f g := co_add f g 0
  commutes' c := by
    change PowerSeries.coeff 0 (algebraMap K (PowerSeries K) c) = c
    rw [PowerSeries.algebraMap_eq]; simp

lemma ev_surj : Function.Surjective (ev : Tate K →ₐ[K] K) := fun c => ⟨algebraMap K _ c, ev.commutes c⟩

lemma ptO_classical : ClassicalAt K (ptO : Spa (Tate K) (unitBall K)) (RingHom.ker (ev : Tate K →ₐ[K] K)) := by
  refine ⟨RingHom.ker_isMaximal_of_surjective _ ev_surj, ?_, fun f => ?_⟩
  · exact Module.Finite.equiv (Ideal.quotientKerAlgEquivOfSurjective (ev_surj (K := K))).symm.toLinearEquiv
  · rw [RingHom.mem_ker]
    change co f 0 = 0 ↔ ‖co f 0‖ ≤ ‖co 0 0‖
    rw [co_zero, norm_zero, norm_le_zero_iff]

lemma co_alg (c : K) (n : ℕ) : co (algebraMap K (Tate K) c) n = if n = 0 then c else 0 := by
  change PowerSeries.coeff n (algebraMap K (PowerSeries K) c) = _
  rw [PowerSeries.algebraMap_eq, PowerSeries.coeff_C]

lemma continuous_alg : Continuous (algebraMap K (Tate K)) := by
  refine ⟨fun U hU => ?_⟩
  rw [Metric.isOpen_iff]
  intro c hc
  obtain ⟨ε, hε, h⟩ := hU _ hc
  refine ⟨ε, hε, fun d hd => h _ fun n => ?_⟩
  change ‖co (algebraMap K (Tate K) d) n - co (algebraMap K (Tate K) c) n‖ < ε
  rw [co_alg, co_alg]
  split_ifs
  · rwa [← dist_eq_norm]
  · simpa using hε

end

theorem mainT : type_of% @OMA.S_mo_343828.main := by
  intro K _ _ _
  refine ⟨fun A _ _ _ Ap hc hAp => ⟨classical_closed hc hAp, classical_unique hc hAp⟩, continuous_alg, fun c hc n => ?_,
    ⟨ptO, _, ptO_classical⟩, ⟨ptG, not_closed⟩⟩
  change ‖co (algebraMap K (Tate K) c) n‖ ≤ 1
  rw [co_alg]
  split_ifs
  · exact hc
  · simp

end OMA.P_mo_343828

theorem OMA.solution : type_of% @OMA.S_mo_343828.main :=
  OMA.P_mo_343828.mainT
