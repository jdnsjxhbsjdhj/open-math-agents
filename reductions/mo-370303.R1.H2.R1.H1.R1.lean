import OMAReductions.R_mo_370303_R1_H2_R1

/-!
Substantive reduction of `mo-370303.R1.H2.R1.H1` (`d ≤ 2`).

We prove directly inside this reduction:
- `d = 0`: impossible under `NegativeKodaira I 0` (the constant `1` is a nonzero 1-pluriform).
- `n ≤ d + 1`: `SmoothProjective I d` forces `d + 1 ≤ n`, and `n = d + 1` forces `I = ⊥`
  (via `ringKrullDim`), giving the full projective space `ℙ^d`, which contains a line for `d ≥ 1`.
- Hypersurfaces `n = d + 2`: `I = Ideal.span {f}` for a homogeneous irreducible `f` of degree `k ≥ 1`
  (via `UniqueFactorizationMonoid` and `ringKrullDim`). Degrees `k ≥ n` contradict `NegativeKodaira`
  via an explicit Poincare residue 1-pluriform; degree `k = 1` is a hyperplane containing a line.
- Smooth plane conics (`d = 1, n = 3, k = 2`): explicit Veronese-type parametrization valid in
  every characteristic (including characteristic 2).

This leaves three clean independent subgoals:
- `H1`: smooth projective curves (`d = 1`) in `ℙ^{n-1}` (`n ≥ 4`) with `NegativeKodaira`.
- `H2`: smooth cubic surfaces (`d = 2, n = 4, deg = 3`) in `ℙ³`.
- `H3`: smooth projective surfaces (`d = 2`) in `ℙ^{n-1}` (`n ≥ 5`) with `NegativeKodaira`.
-/

namespace OMA.R_mo_370303_R1_H2_R1_H1_R1

open OMA.S_mo_370303 MvPolynomial
open scoped BigOperators nonZeroDivisors Matrix

private lemma weight_one_eq_degree {ι : Type*} (m : ι →₀ ℕ) :
    Finsupp.weight (1 : ι → ℕ) m = m.degree := by
  rw [Finsupp.degree_eq_weight_one]
  rfl

/-! ### Part 1: Dimension 0 contradiction -/

private lemma dim_zero_false {K : Type} [Field K] {n : ℕ} {I : Ideal (Forms K n)}
    (hs : SmoothProjective I 0) (hk : NegativeKodaira I 0) : False := by
  obtain ⟨_, _, ⟨x, hx⟩, _, _⟩ := hs
  let v : Lift K n 0 := fun _ => x
  have hv : Frame I v := by
    refine ⟨hx, ?_, fun j => Fin.elim0 j⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 • x = 0 := by simpa [v] using hg
    have hg0 : g 0 = 0 := (smul_eq_zero.mp h0).resolve_right hx.1
    rw [Fin.eq_zero i]
    exact hg0
  have hp : Pluriform I 1 (fun _ : Lift K n 0 => (1 : K)) := by
    refine ⟨fun _ _ => ⟨1, 1, by simp, fun _ _ _ => by simp⟩, ?_⟩
    intro _ _ _ _ _ A _ _ _ _ _
    simp [Matrix.det_isEmpty]
  exact one_ne_zero (hk 1 Nat.one_pos (fun _ => 1) hp v hv)

/-! ### Part 2: Ambient dimension bounds and `I = ⊥` -/

private lemma dim_le_ambient {K : Type} [Field K] {n d : ℕ} {I : Ideal (Forms K n)}
    (hs : SmoothProjective I d) : d + 1 ≤ n := by
  obtain ⟨_, _, ⟨x, hx⟩, _, hsm⟩ := hs
  have h := hsm x hx
  omega

private lemma ringKrullDim_forms (K : Type) [Field K] (n : ℕ) :
    ringKrullDim (Forms K n) = (n : WithBot ℕ∞) := by
  change ringKrullDim (MvPolynomial (Fin n) K) = (n : WithBot ℕ∞)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  simp [Nat.card_eq_fintype_card]

private lemma ringKrullDim_quotient_add_one_le_of_ne_bot {K : Type} [Field K] {n : ℕ}
    {I : Ideal (Forms K n)} (hne : I ≠ ⊥) :
    ringKrullDim (Forms K n ⧸ I) + 1 ≤ ringKrullDim (Forms K n) := by
  obtain ⟨g, hgI, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_of_ne_zero hg0) (Ideal.Quotient.eq_zero_iff_mem.mpr hgI)

private lemma ideal_eq_bot_of_ambient_eq {K : Type} [Field K] {n d : ℕ} {I : Ideal (Forms K n)}
    (hs : SmoothProjective I d) (hn : n = d + 1) : I = ⊥ := by
  by_contra hne
  have h1 := ringKrullDim_quotient_add_one_le_of_ne_bot hne
  rw [hs.2.2.2.1, ringKrullDim_forms, hn] at h1
  have h2 : ((d + 1 + 1 : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have h3 : d + 1 + 1 ≤ d + 1 := by exact_mod_cast h2
  omega

private lemma containsProjectiveLine_bot {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    ContainsProjectiveLine (⊥ : Ideal (Forms K n)) := by
  refine ⟨1, Nat.one_pos, fun i => if h : i.val < 2 then X ⟨i.val, h⟩ else 0, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact isHomogeneous_X K _
    · exact isHomogeneous_zero (Fin 2) K 1
  · intro x hx
    refine ⟨?_, fun f hf => by rw [Ideal.mem_bot.mp hf, map_zero]⟩
    intro h0
    apply hx
    ext j
    have hj := congrFun h0 ⟨j.val, by omega⟩
    dsimp only at hj
    simpa [j.isLt] using hj
  · intro x y _ _ a hya
    refine ⟨a, ?_⟩
    ext j
    have hj := congrFun hya ⟨j.val, by omega⟩
    dsimp only at hj
    simp only [j.isLt, ↓reduceDIte, eval_X, Pi.smul_apply, smul_eq_mul] at hj
    exact hj
  · intro x v _ a hva
    refine ⟨a, ?_⟩
    ext j
    have hj := congrFun hva ⟨j.val, by omega⟩
    dsimp only at hj
    have hderiv : derivAt (if h : j.val < 2 then (X ⟨j.val, h⟩ : Forms K 2) else 0) x v = v j := by
      simp only [j.isLt, ↓reduceDIte, derivAt, pderiv_X]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj.symm]
      · intro hjmem
        exact (hjmem (Finset.mem_univ j)).elim
    simp only [j.isLt, ↓reduceDIte, eval_X, Pi.smul_apply, smul_eq_mul] at hj
    rw [show derivAt (X j : Forms K 2) x v = v j from by simpa [j.isLt] using hderiv] at hj
    exact hj

/-! ### Part 3: Homogeneity, derivatives, and Euler identity -/

private lemma eval_smul_of_isHomogeneous {K : Type} [Field K] {n k : ℕ} {f : Forms K n}
    (hf : f.IsHomogeneous k) (a : K) (x : Vec K n) :
    eval (a • x) f = a ^ k * eval x f := by
  conv_lhs => rw [f.as_sum, map_sum]
  conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul]
  have hprod : m.prod (fun i e => (a * x i) ^ e) = a ^ m.degree * m.prod (fun i e => x i ^ e) := by
    simp only [mul_pow, Finsupp.prod]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod, hdeg]
  ring

private lemma pderiv_isHomogeneous {K : Type} [Field K] {n k : ℕ} {f : Forms K n}
    (hf : f.IsHomogeneous k) (i : Fin n) :
    (pderiv i f).IsHomogeneous (k - 1) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have hne : coeff (m + Finsupp.single i 1) f ≠ 0 := by
    intro h0
    apply hm
    simp [h0]
  have hdeg := hf hne
  rw [weight_one_eq_degree] at hdeg ⊢
  rw [map_add, Finsupp.degree_single] at hdeg
  omega

private lemma derivAt_add_left {K : Type} [Field K] {n : ℕ} (f g : Forms K n) (x v : Vec K n) :
    derivAt (f + g) x v = derivAt f x v + derivAt g x v := by
  simp only [derivAt, map_add, add_mul, Finset.sum_add_distrib]

private lemma derivAt_C_mul {K : Type} [Field K] {n : ℕ} (c : K) (f : Forms K n) (x v : Vec K n) :
    derivAt (C c * f) x v = c * derivAt f x v := by
  simp only [derivAt, pderiv_C_mul, map_mul, eval_C, mul_assoc, Finset.mul_sum]

private lemma derivAt_mul {K : Type} [Field K] {n : ℕ} (f g : Forms K n) (x v : Vec K n) :
    derivAt (f * g) x v = eval x f * derivAt g x v + eval x g * derivAt f x v := by
  simp only [derivAt, pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

private lemma derivAt_smul_right {K : Type} [Field K] {n : ℕ} (f : Forms K n) (x v : Vec K n) (c : K) :
    derivAt f x (c • v) = c * derivAt f x v := by
  simp only [derivAt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma derivAt_add_right {K : Type} [Field K] {n : ℕ} (f : Forms K n) (x v w : Vec K n) :
    derivAt f x (v + w) = derivAt f x v + derivAt f x w := by
  simp only [derivAt, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma euler_identity {K : Type} [Field K] {n k : ℕ} {f : Forms K n}
    (hf : f.IsHomogeneous k) (x : Vec K n) :
    derivAt f x x = (k : K) * eval x f := by
  have hsum : ∀ (s : Finset (Fin n →₀ ℕ)),
      (∀ m ∈ s, m.degree = k) →
      derivAt (∑ m ∈ s, monomial m (coeff m f)) x x =
        (k : K) * eval x (∑ m ∈ s, monomial m (coeff m f)) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp [derivAt]
    | insert m s hm ih =>
      rw [Finset.sum_insert hm, derivAt_add_left, map_add, mul_add,
        ih (fun m' hm' => hs m' (Finset.mem_insert_of_mem hm'))]
      congr 1
      have hdeg : m.degree = k := hs m (Finset.mem_insert_self m s)
      have hterm : ∀ i : Fin n,
          eval x (pderiv i (monomial m (coeff m f))) * x i =
            (m i : K) * eval x (monomial m (coeff m f)) := by
        intro i
        have hX := congrArg (eval x) (X_mul_pderiv_monomial (i := i) (m := m) (r := coeff m f))
        simp only [map_mul, eval_X, nsmul_eq_mul, map_natCast] at hX
        rw [mul_comm]
        exact hX
      simp only [derivAt, hterm, ← Finset.sum_mul]
      have hsum_deg : (∑ i : Fin n, (m i : K)) = (k : K) := by
        rw [← Nat.cast_sum]
        congr 1
        rw [← hdeg, Finsupp.degree_apply]
        exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
          Finsupp.notMem_support_iff.mp hi).symm
      rw [hsum_deg]
  rw [f.as_sum]
  exact hsum f.support fun m hm => by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)

private lemma grad_ne_zero_of_smooth_hypersurface {K : Type} [Field K] {d : ℕ}
    {I : Ideal (Forms K (d + 2))} {f : Forms K (d + 2)}
    (hs : SmoothProjective I d) (hI : I = Ideal.span {f})
    {x : Vec K (d + 2)} (hx : Cone I x) :
    ∃ i : Fin (d + 2), eval x (pderiv i f) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hfx : eval x f = 0 := hx.2 f (hI ▸ Ideal.subset_span (Set.mem_singleton f))
  have hnorm : ((fun g : Forms K (d + 2) => fun i => eval x (pderiv i g)) '' (I : Set (Forms K (d + 2)))) ⊆
      ({0} : Set (Vec K (d + 2))) := by
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, hI, Ideal.mem_span_singleton] at hg
    obtain ⟨h, rfl⟩ := hg
    rw [Set.mem_singleton_iff]
    ext i
    simp [hfx, hall i]
  have hspan : Submodule.span K
      ((fun g : Forms K (d + 2) => fun i => eval x (pderiv i g)) '' (I : Set (Forms K (d + 2)))) = ⊥ :=
    le_antisymm ((Submodule.span_mono hnorm).trans (by simp)) bot_le
  have hsm := hs.2.2.2.2 x hx
  dsimp only at hsm
  rw [hspan, finrank_bot, zero_add] at hsm
  omega

/-! ### Part 4: Hypersurfaces (`n = d + 2`) have principal homogeneous prime ideals -/

private lemma homogeneousComponent_mul_of_le {K : Type} [Field K] {n : ℕ}
    {a b : Forms K n} {da db : ℕ}
    (ha : ∀ m ∈ a.support, m.degree ≤ da) (hb : ∀ m ∈ b.support, m.degree ≤ db) :
    homogeneousComponent (da + db) (a * b) =
      homogeneousComponent da a * homogeneousComponent db b := by
  ext μ
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hμ
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : p.1 ∈ a.support
    · by_cases h2 : p.2 ∈ b.support
      · have hle1 : p.1.degree ≤ da := ha p.1 h1
        have hle2 : p.2.degree ≤ db := hb p.2 h2
        have hsum : p.1.degree + p.2.degree = da + db := by
          rw [← map_add, hp, hμ]
        have heq1 : p.1.degree = da := by omega
        have heq2 : p.2.degree = db := by omega
        simp [heq1, heq2]
      · have hc : coeff p.2 b = 0 := not_not.mp (mt mem_support_iff.mpr h2)
        simp [hc]
    · have hc : coeff p.1 a = 0 := not_not.mp (mt mem_support_iff.mpr h1)
      simp [hc]
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso
      apply hμ
      rw [← hp, map_add, h1, h2]
    · simp
    · simp
    · simp

private lemma homogeneousComponent_mul_of_ge {K : Type} [Field K] {n : ℕ}
    {a b : Forms K n} {la lb : ℕ}
    (ha : ∀ m ∈ a.support, la ≤ m.degree) (hb : ∀ m ∈ b.support, lb ≤ m.degree) :
    homogeneousComponent (la + lb) (a * b) =
      homogeneousComponent la a * homogeneousComponent lb b := by
  ext μ
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hμ
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : p.1 ∈ a.support
    · by_cases h2 : p.2 ∈ b.support
      · have hge1 : la ≤ p.1.degree := ha p.1 h1
        have hge2 : lb ≤ p.2.degree := hb p.2 h2
        have hsum : p.1.degree + p.2.degree = la + lb := by
          rw [← map_add, hp, hμ]
        have heq1 : p.1.degree = la := by omega
        have heq2 : p.2.degree = lb := by omega
        simp [heq1, heq2]
      · have hc : coeff p.2 b = 0 := not_not.mp (mt mem_support_iff.mpr h2)
        simp [hc]
    · have hc : coeff p.1 a = 0 := not_not.mp (mt mem_support_iff.mpr h1)
      simp [hc]
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso
      apply hμ
      rw [← hp, map_add, h1, h2]
    · simp
    · simp
    · simp

private lemma isHomogeneous_factors {K : Type} [Field K] {n m : ℕ}
    {a b : Forms K n} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : (a * b).IsHomogeneous m) :
    ∃ ka kb : ℕ, ka + kb = m ∧ a.IsHomogeneous ka ∧ b.IsHomogeneous kb := by
  classical
  have hsa : a.support.Nonempty := MvPolynomial.support_nonempty.mpr ha0
  have hsb : b.support.Nonempty := MvPolynomial.support_nonempty.mpr hb0
  let Sa := a.support.image Finsupp.degree
  let Sb := b.support.image Finsupp.degree
  have hSa : Sa.Nonempty := hsa.image _
  have hSb : Sb.Nonempty := hsb.image _
  let da := Sa.max' hSa
  let db := Sb.max' hSb
  let la := Sa.min' hSa
  let lb := Sb.min' hSb
  have hle_a : ∀ μ ∈ a.support, μ.degree ≤ da := fun μ hμ =>
    Finset.le_max' Sa μ.degree (Finset.mem_image_of_mem _ hμ)
  have hle_b : ∀ μ ∈ b.support, μ.degree ≤ db := fun μ hμ =>
    Finset.le_max' Sb μ.degree (Finset.mem_image_of_mem _ hμ)
  have hge_a : ∀ μ ∈ a.support, la ≤ μ.degree := fun μ hμ =>
    Finset.min'_le Sa μ.degree (Finset.mem_image_of_mem _ hμ)
  have hge_b : ∀ μ ∈ b.support, lb ≤ μ.degree := fun μ hμ =>
    Finset.min'_le Sb μ.degree (Finset.mem_image_of_mem _ hμ)
  have hcomp_ne : ∀ (p : Forms K n) (k : ℕ), k ∈ p.support.image Finsupp.degree →
      homogeneousComponent k p ≠ 0 := by
    intro p k hk h0
    obtain ⟨μ, hμ, hμk⟩ := Finset.mem_image.mp hk
    have hc := congrArg (coeff μ) h0
    rw [coeff_homogeneousComponent, if_pos hμk, coeff_zero] at hc
    exact mem_support_iff.mp hμ hc
  have hmax_ne : homogeneousComponent (da + db) (a * b) ≠ 0 := by
    rw [homogeneousComponent_mul_of_le hle_a hle_b]
    exact mul_ne_zero (hcomp_ne a da (Finset.max'_mem Sa hSa))
      (hcomp_ne b db (Finset.max'_mem Sb hSb))
  have hmin_ne : homogeneousComponent (la + lb) (a * b) ≠ 0 := by
    rw [homogeneousComponent_mul_of_ge hge_a hge_b]
    exact mul_ne_zero (hcomp_ne a la (Finset.min'_mem Sa hSa))
      (hcomp_ne b lb (Finset.min'_mem Sb hSb))
  have hmax_eq : da + db = m := by
    by_contra hne
    have := homogeneousComponent_of_mem hab (m := da + db)
    rw [if_neg hne] at this
    exact hmax_ne this
  have hmin_eq : la + lb = m := by
    by_contra hne
    have := homogeneousComponent_of_mem hab (m := la + lb)
    rw [if_neg hne] at this
    exact hmin_ne this
  have hlda : la ≤ da := Finset.min'_le Sa da (Finset.max'_mem Sa hSa)
  have hldb : lb ≤ db := Finset.min'_le Sb db (Finset.max'_mem Sb hSb)
  have ha_eq : la = da := by omega
  have hb_eq : lb = db := by omega
  refine ⟨da, db, hmax_eq, ?_, ?_⟩
  · intro μ hμ
    rw [weight_one_eq_degree]
    have h1 := hle_a μ (mem_support_iff.mpr hμ)
    have h2 := hge_a μ (mem_support_iff.mpr hμ)
    omega
  · intro μ hμ
    rw [weight_one_eq_degree]
    have h1 := hle_b μ (mem_support_iff.mpr hμ)
    have h2 := hge_b μ (mem_support_iff.mpr hμ)
    omega

private lemma isUnit_of_isHomogeneous_zero {K : Type} [Field K] {n : ℕ} {f : Forms K n}
    (hf0 : f ≠ 0) (hf : f.IsHomogeneous 0) : IsUnit f := by
  have heq : f = C (coeff 0 f) := by
    conv_lhs => rw [← homogeneousComponent_eq_self hf, homogeneousComponent_zero]
  have hc0 : coeff 0 f ≠ 0 := by
    intro h0
    apply hf0
    rw [heq, h0, map_zero]
  rw [heq]
  exact (isUnit_iff_ne_zero.mpr hc0).map C

private lemma exists_irreducible_homogeneous_mem {K : Type} [Field K] {n : ℕ}
    {I : Ideal (Forms K n)} (hprime : I.IsPrime)
    (hhom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) (hne : I ≠ ⊥) :
    ∃ k : ℕ, 0 < k ∧ ∃ f ∈ I, Irreducible f ∧ f.IsHomogeneous k := by
  obtain ⟨g, hgI, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hex : ∃ k : ℕ, ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous k := by
    by_contra hall
    push Not at hall
    apply hg0
    rw [← sum_homogeneousComponent g]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_contra h0
    exact hall k (homogeneousComponent k g) (hhom g hgI k) h0 (homogeneousComponent_isHomogeneous k g)
  suffices ∀ k : ℕ, ∀ f ∈ I, f ≠ 0 → f.IsHomogeneous k →
      ∃ k' : ℕ, 0 < k' ∧ ∃ p ∈ I, Irreducible p ∧ p.IsHomogeneous k' by
    obtain ⟨k, f, hfI, hf0, hfk⟩ := hex
    exact this k f hfI hf0 hfk
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro f hfI hf0 hfk
    have hnotu : ¬ IsUnit f := fun hu => hprime.ne_top (Ideal.eq_top_of_isUnit_mem I hfI hu)
    have hkpos : 0 < k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      subst hkz
      exact hnotu (isUnit_of_isHomogeneous_zero hf0 hfk)
    by_cases hirr : Irreducible f
    · exact ⟨k, hkpos, f, hfI, hirr, hfk⟩
    · rw [irreducible_iff] at hirr
      push Not at hirr
      obtain ⟨a, b, hab, hna, hnb⟩ := hirr hnotu
      have ha0 : a ≠ 0 := by intro h; apply hf0; rw [hab, h, zero_mul]
      have hb0 : b ≠ 0 := by intro h; apply hf0; rw [hab, h, mul_zero]
      obtain ⟨ka, kb, hkab, hfa, hfb⟩ := isHomogeneous_factors ha0 hb0 (hab ▸ hfk)
      have hkapos : 0 < ka := by
        by_contra h0
        have : ka = 0 := by omega
        subst this
        exact hna (isUnit_of_isHomogeneous_zero ha0 hfa)
      have hkbpos : 0 < kb := by
        by_contra h0
        have : kb = 0 := by omega
        subst this
        exact hnb (isUnit_of_isHomogeneous_zero hb0 hfb)
      rcases hprime.mem_or_mem (hab ▸ hfI) with haI | hbI
      · exact ih ka (by omega) a haI ha0 hfa
      · exact ih kb (by omega) b hbI hb0 hfb

private lemma hypersurface_principal {K : Type} [Field K] {d : ℕ}
    {I : Ideal (Forms K (d + 2))} (hs : SmoothProjective I d) :
    ∃ k : ℕ, 0 < k ∧ ∃ f : Forms K (d + 2), f.IsHomogeneous k ∧ I = Ideal.span {f} := by
  have hne : I ≠ ⊥ := by
    intro hbot
    obtain ⟨_, _, ⟨x, hx⟩, _, hsm⟩ := hs
    have hnorm : ((fun g : Forms K (d + 2) => fun i => eval x (pderiv i g)) '' (I : Set (Forms K (d + 2)))) ⊆
        ({0} : Set (Vec K (d + 2))) := by
      rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, hbot, Ideal.mem_bot] at hg
      rw [Set.mem_singleton_iff]
      ext i
      simp [hg]
    have hspan : Submodule.span K
        ((fun g : Forms K (d + 2) => fun i => eval x (pderiv i g)) '' (I : Set (Forms K (d + 2)))) = ⊥ :=
      le_antisymm ((Submodule.span_mono hnorm).trans (by simp)) bot_le
    have h := hsm x hx
    dsimp only at h
    rw [hspan, finrank_bot, zero_add] at h
    omega
  obtain ⟨k, hkpos, f, hfI, hfirr, hfk⟩ :=
    exists_irreducible_homogeneous_mem hs.1 hs.2.1 hne
  refine ⟨k, hkpos, f, hfk, ?_⟩
  have hfprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hfirr
  have hspan_prime : (Ideal.span {f}).IsPrime :=
    (Ideal.span_singleton_prime hfprime.ne_zero).mpr hfprime
  have hle : Ideal.span {f} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hfI
  by_contra hneq
  have hlt : Ideal.span {f} < I := lt_of_le_of_ne hle (Ne.symm hneq)
  have hnotle : ¬ (I ≤ Ideal.span {f}) := not_le_of_gt hlt
  rw [SetLike.not_le_iff_exists] at hnotle
  obtain ⟨g, hgI, hgnot⟩ := hnotle
  have : (Ideal.span {f}).IsPrime := hspan_prime
  have hdim1 : ringKrullDim (Forms K (d + 2) ⧸ Ideal.span {f}) + 1 ≤
      ringKrullDim (Forms K (d + 2)) :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hfprime.ne_zero)
  let r : Forms K (d + 2) ⧸ Ideal.span {f} := Ideal.Quotient.mk (Ideal.span {f}) g
  have hr0 : r ≠ 0 := by
    intro h0
    exact hgnot (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hdim2 : ringKrullDim (Forms K (d + 2) ⧸ I) + 1 ≤
      ringKrullDim (Forms K (d + 2) ⧸ Ideal.span {f}) :=
    ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
      (Ideal.Quotient.factor_surjective hle) (mem_nonZeroDivisors_of_ne_zero hr0)
      (by simp [r, Ideal.Quotient.eq_zero_iff_mem.mpr hgI])
  have hdim : ringKrullDim (Forms K (d + 2) ⧸ I) + 1 + 1 ≤ ringKrullDim (Forms K (d + 2)) :=
    le_trans (by gcongr) hdim1
  rw [hs.2.2.2.1, ringKrullDim_forms] at hdim
  have h2 : ((d + 1 + 1 + 1 : ℕ) : WithBot ℕ∞) ≤ ((d + 2 : ℕ) : WithBot ℕ∞) := by
    simpa [Nat.cast_add, Nat.cast_one] using hdim
  have h3 : d + 1 + 1 + 1 ≤ d + 2 := by exact_mod_cast h2
  omega

/-! ### Part 5: Poincare residue excludes hypersurfaces of degree `k ≥ d + 2` -/

private lemma det_fin_cons_eq_sum {K : Type} [Field K] {d : ℕ}
    (u : Vec K (d + 2)) (v : Lift K (d + 2) d) :
    (Matrix.of (Fin.cons u v)).det =
      ∑ i : Fin (d + 2), u i * (Matrix.of (Fin.cons (Pi.single i (1 : K)) v)).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (Matrix.of (Fin.cons (Pi.single i (1 : K)) v)).det =
      (-1 : K) ^ (i : ℕ) *
        ((Matrix.of (Fin.cons u v)).submatrix Fin.succ i.succAbove).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single i]
    · simp only [Matrix.of_apply, Fin.cons_zero, Pi.single_eq_same, mul_one]
      congr 2
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hmem
      exact (hmem (Finset.mem_univ i)).elim
  rw [hi]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

private lemma det_ne_zero_of_linearIndependent {K : Type} [Field K] {m : ℕ}
    {M : Matrix (Fin m) (Fin m) K} (hlin : LinearIndependent K M) :
    M.det ≠ 0 := by
  intro hdet
  have hdetT : Mᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨c, hc0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  apply hc0
  change LinearIndependent K (fun r => M r) at hlin
  rw [Fintype.linearIndependent_iff] at hlin
  exact funext (hlin c (by
    ext j
    have hj := congrFun hmul j
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm] using hj))

private lemma exists_frame_at {K : Type} [Field K] {d : ℕ}
    {I : Ideal (Forms K (d + 2))} {f : Forms K (d + 2)} {k : ℕ}
    (hs : SmoothProjective I d) (hI : I = Ideal.span {f}) (hf : f.IsHomogeneous k)
    {x : Vec K (d + 2)} (hx : Cone I x) :
    ∃ v : Lift K (d + 2) d, v 0 = x ∧ Frame I v := by
  classical
  let G : Vec K (d + 2) →ₗ[K] K :=
    { toFun := fun u => derivAt f x u
      map_add' := fun u w => derivAt_add_right f x u w
      map_smul' := fun c u => by simpa [smul_eq_mul] using derivAt_smul_right f x u c }
  obtain ⟨i0, hi0⟩ := grad_ne_zero_of_smooth_hypersurface hs hI hx
  have hGne : G (Pi.single i0 1) ≠ 0 := by
    change derivAt f x (Pi.single i0 1) ≠ 0
    simpa [derivAt, Pi.single_apply] using hi0
  have hker_dim : Module.finrank K (LinearMap.ker G) = d + 1 := by
    have hsum := G.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hsum
    have hrg_le : Module.finrank K (LinearMap.range G) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range G)
    have hrg_pos : 0 < Module.finrank K (LinearMap.range G) := by
      rw [Module.finrank_pos_iff]
      exact ⟨⟨G (Pi.single i0 1), ⟨Pi.single i0 1, rfl⟩⟩, 0, by
        intro heq
        exact hGne (congrArg Subtype.val heq)⟩
    omega
  have hfx : eval x f = 0 := hx.2 f (hI ▸ Ideal.subset_span (Set.mem_singleton f))
  have hxker : x ∈ LinearMap.ker G := by
    change derivAt f x x = 0
    rw [euler_identity hf x, hfx, mul_zero]
  let x' : LinearMap.ker G := ⟨x, hxker⟩
  let S0 : Submodule K (LinearMap.ker G) := Submodule.span K {x'}
  obtain ⟨T, hcompl⟩ := Submodule.exists_isCompl S0
  have hS0dim : Module.finrank K S0 = 1 := by
    rw [finrank_span_singleton]
    intro h0
    exact hx.1 (congrArg Subtype.val h0)
  have hTdim : Module.finrank K T = d := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    omega
  have : Module.Free K T := Module.Free.of_divisionRing K T
  obtain ⟨bT⟩ : Nonempty (Module.Basis (Fin d) K T) := ⟨Module.finBasisOfFinrankEq K T hTdim⟩
  let v : Lift K (d + 2) d := Fin.cons x (fun j => ((bT j : LinearMap.ker G) : Vec K (d + 2)))
  refine ⟨v, rfl, hx, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_ker : c 0 • x' + ∑ j : Fin d, c j.succ • (bT j : LinearMap.ker G) = 0 := by
      apply Subtype.ext
      simpa [v, Fin.sum_univ_succ, x'] using hc
    have h1 : c 0 • x' ∈ S0 := Submodule.smul_mem S0 _ (Submodule.subset_span (Set.mem_singleton x'))
    have h2 : ∑ j : Fin d, c j.succ • (bT j : LinearMap.ker G) ∈ T :=
      Submodule.sum_mem T fun j _ => Submodule.smul_mem T _ (bT j).property
    have h1eq : c 0 • x' = - (∑ j : Fin d, c j.succ • (bT j : LinearMap.ker G)) :=
      eq_neg_of_add_eq_zero_left hsum_ker
    have hmem_inf : c 0 • x' ∈ S0 ⊓ T := ⟨h1, h1eq ▸ T.neg_mem h2⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem_inf
    have hc0 : c 0 = 0 := by
      have hval : c 0 • x = 0 := congrArg Subtype.val hmem_inf
      exact (smul_eq_zero.mp hval).resolve_right hx.1
    have hsumT : ∑ j : Fin d, c j.succ • bT j = 0 := by
      apply Subtype.ext
      have h0 : ∑ j : Fin d, c j.succ • (bT j : LinearMap.ker G) = 0 := by
        simpa [hc0] using hsum_ker
      simpa using h0
    have hcsucc : ∀ j : Fin d, c j.succ = 0 := by
      intro j
      have hrepr := congrArg (fun z => bT.repr z j) hsumT
      simpa [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] using hrepr
    intro i
    refine Fin.cases hc0 hcsucc i
  · intro j g hg
    rw [hI, Ideal.mem_span_singleton] at hg
    obtain ⟨h, rfl⟩ := hg
    rw [derivAt_mul, show v 0 = x from rfl, hfx, zero_mul, zero_add]
    have hGj : derivAt f x (v j.succ) = 0 := by
      change derivAt f x ((bT j : LinearMap.ker G) : Vec K (d + 2)) = 0
      exact (bT j : LinearMap.ker G).property
    rw [hGj, mul_zero]

private lemma eta_proportional_grad {K : Type} [Field K] {d k : ℕ}
    {I : Ideal (Forms K (d + 2))} {f : Forms K (d + 2)}
    (hs : SmoothProjective I d) (hI : I = Ideal.span {f}) (hf : f.IsHomogeneous k)
    {v : Lift K (d + 2) d} (hv : Frame I v) :
    ∃ l : K, l ≠ 0 ∧
      ∀ i : Fin (d + 2),
        (Matrix.of (Fin.cons (Pi.single i (1 : K)) v)).det =
          l * eval (v 0) (pderiv i f) := by
  classical
  let G : Vec K (d + 2) →ₗ[K] K :=
    { toFun := fun u => derivAt f (v 0) u
      map_add' := fun u w => derivAt_add_right f (v 0) u w
      map_smul' := fun c u => by simpa [smul_eq_mul] using derivAt_smul_right f (v 0) u c }
  let L : Vec K (d + 2) →ₗ[K] K :=
    { toFun := fun u => (Matrix.of (Fin.cons u v)).det
      map_add' := fun u w => by
        rw [det_fin_cons_eq_sum u v, det_fin_cons_eq_sum w v, det_fin_cons_eq_sum (u + w) v]
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        rw [det_fin_cons_eq_sum (c • u) v, det_fin_cons_eq_sum u v]
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  obtain ⟨i0, hi0⟩ := grad_ne_zero_of_smooth_hypersurface hs hI hv.1
  have hGi0 : G (Pi.single i0 1) = eval (v 0) (pderiv i0 f) := by
    change derivAt f (v 0) (Pi.single i0 1) = _
    simp [derivAt, Pi.single_apply]
  have hker_dim : Module.finrank K (LinearMap.ker G) = d + 1 := by
    have hsum := G.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hsum
    have hrg_le : Module.finrank K (LinearMap.range G) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range G)
    have hrg_pos : 0 < Module.finrank K (LinearMap.range G) := by
      rw [Module.finrank_pos_iff]
      exact ⟨⟨G (Pi.single i0 1), ⟨Pi.single i0 1, rfl⟩⟩, 0, by
        intro heq
        exact hi0 (hGi0 ▸ congrArg Subtype.val heq)⟩
    omega
  let W : Submodule K (Vec K (d + 2)) := Submodule.span K (Set.range v)
  have hW_le : W ≤ LinearMap.ker G := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    change derivAt f (v 0) (v r) = 0
    refine Fin.cases ?_ ?_ r
    · have hfv : eval (v 0) f = 0 := hv.1.2 f (hI ▸ Ideal.subset_span (Set.mem_singleton f))
      rw [euler_identity hf (v 0), hfv, mul_zero]
    · intro j
      exact hv.2.2 j f (hI ▸ Ideal.subset_span (Set.mem_singleton f))
  have hW_dim : Module.finrank K W = d + 1 := by
    rw [finrank_span_eq_card hv.2.1, Fintype.card_fin]
  have hW_eq : W = LinearMap.ker G :=
    Submodule.eq_of_le_of_finrank_eq hW_le (by omega)
  have hW_kerL : W ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    change (Matrix.of (Fin.cons (v r) v)).det = 0
    exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero r).symm (by ext c; simp)
  let l : K := L (Pi.single i0 1) / G (Pi.single i0 1)
  have hL_eq : ∀ u : Vec K (d + 2), L u = l * G u := by
    intro u
    have hmem : u - (G u / G (Pi.single i0 1)) • Pi.single i0 1 ∈ LinearMap.ker G := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hGi0 ▸ hi0), sub_self]
    rw [← hW_eq] at hmem
    have hL0 : L (u - (G u / G (Pi.single i0 1)) • Pi.single i0 1) = 0 := hW_kerL hmem
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hL0
    rw [hL0]
    dsimp [l]
    ring
  have hl0 : l ≠ 0 := by
    intro hlz
    have hG_not : Pi.single i0 (1 : K) ∉ W := by
      rw [hW_eq, LinearMap.mem_ker, hGi0]
      exact hi0
    have hlin : LinearIndependent K (Fin.cons (Pi.single i0 (1 : K)) v) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 = 0 := by
        by_contra hc0
        apply hG_not
        have hcomb : Pi.single i0 (1 : K) =
            ∑ j : Fin (d + 1), (-(c j.succ / c 0)) • v j := by
          have h1 : c 0 • Pi.single i0 (1 : K) = - ∑ j : Fin (d + 1), c j.succ • v j := by
            have := hc
            rw [Fin.sum_univ_succ] at this
            exact eq_neg_of_add_eq_zero_left this
          calc Pi.single i0 (1 : K)
              = (c 0)⁻¹ • (c 0 • Pi.single i0 (1 : K)) := by rw [inv_smul_smul₀ hc0]
            _ = (c 0)⁻¹ • (- ∑ j : Fin (d + 1), c j.succ • v j) := by rw [h1]
            _ = ∑ j : Fin (d + 1), (-(c j.succ / c 0)) • v j := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [smul_smul, ← neg_smul]
                congr 1
                ring
        rw [hcomb]
        exact Submodule.sum_mem W fun j _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨j, rfl⟩)
      have hrest : ∀ j : Fin (d + 1), c j.succ = 0 := by
        rw [Fin.sum_univ_succ, h0, zero_smul, zero_add] at hc
        exact (Fintype.linearIndependent_iff.mp hv.2.1) (fun j => c j.succ) hc
      intro r
      exact Fin.cases h0 hrest r
    have hdet : L (Pi.single i0 1) ≠ 0 := det_ne_zero_of_linearIndependent hlin
    have hLz : L (Pi.single i0 1) = 0 := by rw [hL_eq, hlz, zero_mul]
    exact hdet hLz
  refine ⟨l, hl0, fun i => ?_⟩
  have h := hL_eq (Pi.single i 1)
  have hGi : G (Pi.single i 1) = eval (v 0) (pderiv i f) := by
    change derivAt f (v 0) (Pi.single i 1) = _
    simp [derivAt, Pi.single_apply]
  simpa [L, hGi] using h

private lemma det_fin_cons_transform {K : Type} [Field K] {d : ℕ}
    (u : Vec K (d + 2)) (v w : Lift K (d + 2) d)
    (a : K) (A : Matrix (Fin d) (Fin d) K) (b : Vec K d)
    (hw0 : w 0 = a • v 0)
    (hws : ∀ j : Fin d, w j.succ = a • (∑ i : Fin d, A i j • v i.succ) + b j • v 0) :
    (Matrix.of (Fin.cons u w)).det = a ^ (d + 1) * A.det * (Matrix.of (Fin.cons u v)).det := by
  let T : Matrix (Fin (d + 2)) (Fin (d + 2)) K :=
    Matrix.of (Fin.cons (Pi.single 0 (1 : K))
      (Fin.cons (Pi.single (0 : Fin (d + 1)).succ a)
        (fun j : Fin d => Fin.cons (0 : K) (Fin.cons (b j) (fun i : Fin d => a * A i j)))))
  have hmul : Matrix.of (Fin.cons u w) = T * Matrix.of (Fin.cons u v) := by
    ext r c
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun r1 => Fin.cases ?_ (fun j => ?_) r1) r
    · simp only [Matrix.of_apply, Fin.cons_zero, T]
      rw [Finset.sum_eq_single (0 : Fin (d + 2))]
      · simp
      · intro k _ hk0
        simp [Pi.single_eq_of_ne hk0]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · simp only [Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, T, hw0, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ((0 : Fin (d + 1)).succ)]
      · simp
      · intro k _ hk
        rw [Pi.single_eq_of_ne hk, zero_mul]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · simp only [Matrix.of_apply, Fin.cons_succ, T, hws j, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
  have hdetT : T.det = a ^ (d + 1) * A.det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (d + 2))]
    · simp only [T, Matrix.of_apply, Fin.cons_zero, Fin.val_zero, pow_zero, Pi.single_eq_same,
        one_mul, Fin.succAbove_zero]
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero,
          Fin.val_zero, pow_zero, one_mul, Pi.single_eq_same, Fin.succAbove_zero]
        have hsub : ((T.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ) = a • Aᵀ := by
          ext j i
          simp [T, Matrix.submatrix_apply, Matrix.transpose_apply]
        rw [hsub, Matrix.det_smul, Matrix.det_transpose, Fintype.card_fin]
        ring
      · intro k _ hk0
        have hk' : k.succ ≠ (0 : Fin (d + 1)).succ := fun h => hk0 (Fin.succ_injective _ h)
        simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero]
        rw [Pi.single_eq_of_ne hk', mul_zero, zero_mul]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro k _ hk0
      simp [T, Matrix.of_apply, Fin.cons_zero, Pi.single_eq_of_ne hk0]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hmul, Matrix.det_mul, hdetT]

private lemma hypersurface_deg_lt_ambient {K : Type} [Field K] {d k : ℕ}
    {I : Ideal (Forms K (d + 2))} {f : Forms K (d + 2)}
    (hs : SmoothProjective I d) (hk : NegativeKodaira I d)
    (hI : I = Ideal.span {f}) (hf : f.IsHomogeneous k) :
    k < d + 2 := by
  by_contra hge
  push Not at hge
  classical
  obtain ⟨x0, hx0⟩ := hs.2.2.1
  have hx0_coord : ∃ r0 : Fin (d + 2), x0 r0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx0.1 (funext hall)
  obtain ⟨r0, hr0⟩ := hx0_coord
  let s : Lift K (d + 2) d → K := fun v =>
    if hv : Frame I v then
      (v 0 r0) ^ (k - (d + 2)) *
        Classical.choose (eta_proportional_grad hs hI hf hv)
    else 0
  have hs_eq : ∀ (v : Lift K (d + 2) d) (hv : Frame I v) (i : Fin (d + 2)),
      s v * eval (v 0) (pderiv i f) =
        (v 0 r0) ^ (k - (d + 2)) * (Matrix.of (Fin.cons (Pi.single i (1 : K)) v)).det := by
    intro v hv i
    have hspec := (Classical.choose_spec (eta_proportional_grad hs hI hf hv)).2 i
    simp only [s, dif_pos hv, hspec]
    ring
  have hpluri : Pluriform I 1 s := by
    refine ⟨?_, ?_⟩
    · intro v hv
      obtain ⟨i0, hi0⟩ := grad_ne_zero_of_smooth_hypersurface hs hI hv.1
      let Q : MvPolynomial (Fin (d + 1) × Fin (d + 2)) K :=
        rename (fun j : Fin (d + 2) => ((0 : Fin (d + 1)), j)) (pderiv i0 f)
      let P : MvPolynomial (Fin (d + 1) × Fin (d + 2)) K :=
        X ((0 : Fin (d + 1)), r0) ^ (k - (d + 2)) *
          (Matrix.of (Fin.cons (Pi.single i0 (1 : MvPolynomial (Fin (d + 1) × Fin (d + 2)) K))
            (fun r c => X (r, c)))).det
      have hevalQ : ∀ w : Lift K (d + 2) d,
          eval (Function.uncurry w) Q = eval (w 0) (pderiv i0 f) := by
        intro w
        dsimp [Q]
        rw [eval_rename]
        rfl
      have hevalP : ∀ w : Lift K (d + 2) d,
          eval (Function.uncurry w) P =
            (w 0 r0) ^ (k - (d + 2)) * (Matrix.of (Fin.cons (Pi.single i0 (1 : K)) w)).det := by
        intro w
        dsimp [P]
        rw [map_mul, map_pow, eval_X, Function.uncurry_apply_pair, RingHom.map_det]
        congr 2
        ext r c
        refine Fin.cases ?_ (fun r' => ?_) r
        · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.cons_zero]
          by_cases hc : c = i0
          · subst hc; simp
          · simp [Pi.single_eq_of_ne hc]
        · simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.cons_succ]
      refine ⟨P, Q, by rwa [hevalQ], fun w hw _ => ?_⟩
      rw [hevalQ, hevalP]
      exact hs_eq w hw i0
    · intro v w hv hw a A b ha0 _ hw0 hws
      obtain ⟨i0, hi0⟩ := grad_ne_zero_of_smooth_hypersurface hs hI hv.1
      have hgrad_w : eval (w 0) (pderiv i0 f) = a ^ (k - 1) * eval (v 0) (pderiv i0 f) := by
        rw [hw0]
        exact eval_smul_of_isHomogeneous (pderiv_isHomogeneous hf i0) a (v 0)
      have heta_w :
          (Matrix.of (Fin.cons (Pi.single i0 (1 : K)) w)).det =
            a ^ (d + 1) * A.det * (Matrix.of (Fin.cons (Pi.single i0 (1 : K)) v)).det :=
        det_fin_cons_transform (Pi.single i0 1) v w a A b hw0 hws
      have h1 := hs_eq w hw i0
      rw [hgrad_w, heta_w, hw0, Pi.smul_apply, smul_eq_mul, mul_pow] at h1
      have h2 := hs_eq v hv i0
      have hexp : a ^ (k - (d + 2)) * a ^ (d + 1) = a ^ (k - 1) := by
        rw [← pow_add]
        congr 1
        omega
      have h3 : (s w - A.det * s v) * (a ^ (k - 1) * eval (v 0) (pderiv i0 f)) = 0 := by
        calc (s w - A.det * s v) * (a ^ (k - 1) * eval (v 0) (pderiv i0 f))
            = s w * (a ^ (k - 1) * eval (v 0) (pderiv i0 f)) -
                a ^ (k - 1) * A.det * (s v * eval (v 0) (pderiv i0 f)) := by ring
          _ = a ^ (k - (d + 2)) * (v 0 r0) ^ (k - (d + 2)) *
                (a ^ (d + 1) * A.det * (Matrix.of (Fin.cons (Pi.single i0 (1 : K)) v)).det) -
                a ^ (k - 1) * A.det *
                  ((v 0 r0) ^ (k - (d + 2)) * (Matrix.of (Fin.cons (Pi.single i0 (1 : K)) v)).det) := by
              rw [h1, h2]
          _ = (a ^ (k - (d + 2)) * a ^ (d + 1) - a ^ (k - 1)) *
                A.det * (v 0 r0) ^ (k - (d + 2)) *
                (Matrix.of (Fin.cons (Pi.single i0 (1 : K)) v)).det := by ring
          _ = 0 := by rw [hexp, sub_self, zero_mul, zero_mul, zero_mul]
      have hfac : a ^ (k - 1) * eval (v 0) (pderiv i0 f) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ ha0) hi0
      have hsub : s w - A.det * s v = 0 := (mul_eq_zero.mp h3).resolve_right hfac
      rw [pow_one]
      exact sub_eq_zero.mp hsub
  obtain ⟨v0, hv0_eq, hv0⟩ := exists_frame_at hs hI hf hx0
  have hsv0 : s v0 = 0 := hk 1 Nat.one_pos s hpluri v0 hv0
  have hlne : Classical.choose (eta_proportional_grad hs hI hf hv0) ≠ 0 :=
    (Classical.choose_spec (eta_proportional_grad hs hI hf hv0)).1
  have hsv0' : (v0 0 r0) ^ (k - (d + 2)) *
      Classical.choose (eta_proportional_grad hs hI hf hv0) = 0 := by
    dsimp only [s] at hsv0
    rwa [dif_pos hv0] at hsv0
  have hr0' : v0 0 r0 ≠ 0 := by rwa [hv0_eq]
  exact mul_ne_zero (pow_ne_zero (k - (d + 2)) hr0') hlne hsv0'

/-! ### Part 6: Linear hyperplanes (`deg = 1`) and smooth plane conics (`d = 1, n = 3, deg = 2`) -/

private lemma eval_linear_of_isHomogeneous_one {K : Type} [Field K] {n : ℕ} {f : Forms K n}
    (hf : f.IsHomogeneous 1) :
    (∀ x y : Vec K n, eval (x + y) f = eval x f + eval y f) ∧
    (∀ (c : K) (x : Vec K n), eval (c • x) f = c * eval x f) := by
  refine ⟨?_, fun c x => by simpa using eval_smul_of_isHomogeneous hf c x⟩
  intro x y
  conv_lhs => rw [f.as_sum, map_sum]
  conv_rhs => rw [f.as_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree = 1 := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  have hmem : m ∈ Set.range (fun i : Fin n => Finsupp.single i (1 : ℕ)) := by
    rw [Finsupp.range_single_one]
    exact hdeg
  obtain ⟨i, rfl⟩ := hmem
  simp only [eval_monomial, Finsupp.prod_single_index, pow_zero, pow_one, Pi.add_apply]
  ring

private lemma hypersurface_deg_one {K : Type} [Field K] {n : ℕ}
    {I : Ideal (Forms K n)} {f : Forms K n}
    (hn : 3 ≤ n) (hI : I = Ideal.span {f}) (hf : f.IsHomogeneous 1) :
    ContainsProjectiveLine I := by
  classical
  have hlin := eval_linear_of_isHomogeneous_one hf
  let L : Vec K n →ₗ[K] K :=
    { toFun := fun x => eval x f
      map_add' := hlin.1
      map_smul' := fun c x => by simpa [smul_eq_mul] using hlin.2 c x }
  have hker_dim : 2 ≤ Module.finrank K (LinearMap.ker L) := by
    have hsum := L.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hsum
    have hrg : Module.finrank K (LinearMap.range L) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range L)
    omega
  obtain ⟨u', hu'⟩ := (⊥ : Submodule K (LinearMap.ker L)).exists_of_finrank_lt (by simp; omega)
  have hu0 : u' ≠ 0 := fun h => hu' 1 one_ne_zero (by simp [h])
  have hspan_le : Module.finrank K (Submodule.span K ({u'} : Set (LinearMap.ker L))) ≤ 1 := by
    simpa using finrank_span_le_card (R := K) ({u'} : Set (LinearMap.ker L))
  obtain ⟨w', hw'⟩ := (Submodule.span K ({u'} : Set (LinearMap.ker L))).exists_of_finrank_lt (by omega)
  let u : Vec K n := u'.1
  let w : Vec K n := w'.1
  have huw_lin : ∀ a b : K, a • u + b • w = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hab' : a • u' + b • w' = 0 := Subtype.ext hab
    have hb0 : b = 0 := by
      by_contra hb
      apply hw' b hb
      have heq : b • w' = (-a) • u' :=
        (eq_neg_of_add_eq_zero_right hab').trans (neg_smul a u').symm
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u'))
    have ha0 : a = 0 := by
      rw [hb0, zero_smul, add_zero] at hab'
      exact (smul_eq_zero.mp hab').resolve_right hu0
    exact ⟨ha0, hb0⟩
  let F : Fin n → Forms K 2 := fun i => C (u i) * X 0 + C (w i) * X 1
  have himg : ∀ x : Vec K 2, (fun i => eval x (F i)) = x 0 • u + x 1 • w := by
    intro x
    ext i
    simp [F, mul_comm]
  have hderivF : ∀ x v : Vec K 2, (fun i => derivAt (F i) x v) = v 0 • u + v 1 • w := by
    intro x v
    ext i
    simp only [F, derivAt, map_add, pderiv_C_mul, pderiv_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    simp [mul_comm]
  refine ⟨1, Nat.one_pos, F, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (IsHomogeneous.C_mul (isHomogeneous_X K 0) (u i)).add
      (IsHomogeneous.C_mul (isHomogeneous_X K 1) (w i))
  · intro x hx
    dsimp only
    rw [himg x]
    refine ⟨?_, fun g hg => ?_⟩
    · intro h0
      obtain ⟨h00, h01⟩ := huw_lin (x 0) (x 1) h0
      exact hx (funext fun j => Fin.cases h00 (fun j' => by rw [Fin.eq_zero j']; exact h01) j)
    · rw [hI, Ideal.mem_span_singleton] at hg
      obtain ⟨q, rfl⟩ := hg
      have hf0 : eval (x 0 • u + x 1 • w) f = 0 := by
        change L (x 0 • u + x 1 • w) = 0
        rw [map_add, map_smul, map_smul, u'.2, w'.2, smul_zero, smul_zero, add_zero]
      simp [hf0]
  · intro x y _ _ a hya
    dsimp only at hya
    rw [himg x, himg y] at hya
    have hsub : (y 0 - a * x 0) • u + (y 1 - a * x 1) • w = 0 := by
      ext i
      have hi := congrFun hya i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linear_combination hi
    obtain ⟨h0, h1⟩ := huw_lin _ _ hsub
    refine ⟨a, ?_⟩
    ext j
    exact Fin.cases (sub_eq_zero.mp h0) (fun j' => by rw [Fin.eq_zero j']; exact sub_eq_zero.mp h1) j
  · intro x v _ a hva
    dsimp only at hva
    rw [himg x, hderivF x v] at hva
    have hsub : (v 0 - a * x 0) • u + (v 1 - a * x 1) • w = 0 := by
      ext i
      have hi := congrFun hva i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linear_combination hi
    obtain ⟨h0, h1⟩ := huw_lin _ _ hsub
    refine ⟨a, ?_⟩
    ext j
    exact Fin.cases (sub_eq_zero.mp h0) (fun j' => by rw [Fin.eq_zero j']; exact sub_eq_zero.mp h1) j

private lemma eval_add_of_isHomogeneous_two {K : Type} [Field K] {n : ℕ} {f : Forms K n}
    (hf : f.IsHomogeneous 2) (x y : Vec K n) :
    eval (x + y) f = eval x f + derivAt f x y + eval y f := by
  classical
  have hsum : ∀ (s : Finset (Fin n →₀ ℕ)),
      (∀ m ∈ s, m.degree = 2) →
      eval (x + y) (∑ m ∈ s, monomial m (coeff m f)) =
        eval x (∑ m ∈ s, monomial m (coeff m f)) +
        derivAt (∑ m ∈ s, monomial m (coeff m f)) x y +
        eval y (∑ m ∈ s, monomial m (coeff m f)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [derivAt]
    | insert m s hm ih =>
      rw [Finset.sum_insert hm, map_add, map_add, map_add, derivAt_add_left,
        ih (fun m' hm' => hs m' (Finset.mem_insert_of_mem hm'))]
      suffices hsingle : eval (x + y) (monomial m (coeff m f)) =
          eval x (monomial m (coeff m f)) + derivAt (monomial m (coeff m f)) x y +
          eval y (monomial m (coeff m f)) by
        rw [hsingle]
        ring
      have hdeg : m.degree = 2 := hs m (Finset.mem_insert_self m s)
      obtain ⟨g, hgm, hg⟩ := Finsupp.exists_le_degree_eq m 1 (by omega)
      have hsum_m : g + (m - g) = m := by
        ext i
        simpa only [Finsupp.add_apply, Finsupp.tsub_apply] using Nat.add_sub_of_le (hgm i)
      have hr : (m - g).degree = 1 := by
        have he := congrArg Finsupp.degree hsum_m
        rw [map_add, hg, hdeg] at he
        omega
      have hg' : g ∈ Set.range (fun i : Fin n => Finsupp.single i (1 : ℕ)) := by
        rw [Finsupp.range_single_one]
        exact hg
      have hr' : m - g ∈ Set.range (fun i : Fin n => Finsupp.single i (1 : ℕ)) := by
        rw [Finsupp.range_single_one]
        exact hr
      obtain ⟨i, hi⟩ := hg'
      obtain ⟨j, hj⟩ := hr'
      have hm_eq : m = Finsupp.single i 1 + Finsupp.single j 1 :=
        hsum_m.symm.trans (congrArg₂ (· + ·) hi.symm hj.symm)
      have hmon : monomial m (coeff m f) = C (coeff m f) * X i * X j := by
        conv_lhs => arg 1; rw [hm_eq]
        rw [monomial_add_single, ← C_mul_X_pow_eq_monomial, pow_one, pow_one]
      rw [hmon, derivAt_mul, derivAt_C_mul]
      have hdX : ∀ (t : Fin n), derivAt (X t : Forms K n) x y = y t := by
        intro t
        simp only [derivAt, pderiv_X]
        rw [Finset.sum_eq_single t]
        · simp
        · intro k _ hkt
          simp [Pi.single_eq_of_ne hkt.symm]
        · intro hmem
          exact (hmem (Finset.mem_univ t)).elim
      simp only [map_mul, eval_C, eval_X, hdX, Pi.add_apply]
      ring
  rw [f.as_sum]
  exact hsum f.support fun m hm => by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)

private lemma derivAt_smul_left_of_isHomogeneous_two {K : Type} [Field K] {n : ℕ}
    {f : Forms K n} (hf : f.IsHomogeneous 2) (c : K) (x v : Vec K n) :
    derivAt f (c • x) v = c * derivAt f x v := by
  simp only [derivAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := eval_smul_of_isHomogeneous (pderiv_isHomogeneous hf i) c x
  simp only [Nat.reduceSub, pow_one] at h1
  rw [h1]
  ring

private lemma plane_conic_contains_line {K : Type} [Field K]
    {I : Ideal (Forms K 3)} {f : Forms K 3}
    (hs : SmoothProjective I 1) (hI : I = Ideal.span {f}) (hf : f.IsHomogeneous 2) :
    ContainsProjectiveLine I := by
  classical
  obtain ⟨p, hp⟩ := hs.2.2.1
  obtain ⟨v0, hv0_eq, hv0⟩ := exists_frame_at hs hI hf hp
  let q : Vec K 3 := v0 1
  have hfp : eval p f = 0 := hp.2 f (hI ▸ Ideal.subset_span (Set.mem_singleton f))
  have hdpq : derivAt f p q = 0 := by
    have := hv0.2.2 0 f (hI ▸ Ideal.subset_span (Set.mem_singleton f))
    simpa [hv0_eq, q] using this
  have hpq_lin : ∀ a b : K, a • p + b • q = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hlin := Fintype.linearIndependent_iff.mp hv0.2.1 ![a, b] (by
      simpa [Fin.sum_univ_two, hv0_eq, q] using hab)
    exact ⟨hlin 0, hlin 1⟩
  by_cases hd0 : eval q f = 0
  · let F : Fin 3 → Forms K 2 := fun i => C (p i) * X 0 + C (q i) * X 1
    have himg : ∀ x : Vec K 2, (fun i => eval x (F i)) = x 0 • p + x 1 • q := by
      intro x; ext i; simp [F, mul_comm]
    have hderivF : ∀ x v : Vec K 2, (fun i => derivAt (F i) x v) = v 0 • p + v 1 • q := by
      intro x v; ext i
      simp only [F, derivAt, map_add, pderiv_C_mul, pderiv_X, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Fin.sum_univ_two]
      simp [mul_comm]
    refine ⟨1, Nat.one_pos, F, ?_, ?_, ?_, ?_⟩
    · intro i
      exact (IsHomogeneous.C_mul (isHomogeneous_X K 0) (p i)).add
        (IsHomogeneous.C_mul (isHomogeneous_X K 1) (q i))
    · intro x hx
      dsimp only
      rw [himg x]
      refine ⟨?_, fun g hg => ?_⟩
      · intro h0
        obtain ⟨h00, h01⟩ := hpq_lin (x 0) (x 1) h0
        exact hx (funext fun j => Fin.cases h00 (fun j' => by rw [Fin.eq_zero j']; exact h01) j)
      · rw [hI, Ideal.mem_span_singleton] at hg
        obtain ⟨h, rfl⟩ := hg
        have hfval : eval (x 0 • p + x 1 • q) f = 0 := by
          rw [eval_add_of_isHomogeneous_two hf,
            eval_smul_of_isHomogeneous hf, eval_smul_of_isHomogeneous hf,
            derivAt_smul_left_of_isHomogeneous_two hf, derivAt_smul_right,
            hfp, hdpq, hd0]
          ring
        simp [hfval]
    · intro x y _ _ a hya
      dsimp only at hya
      rw [himg x, himg y] at hya
      have hsub : (y 0 - a * x 0) • p + (y 1 - a * x 1) • q = 0 := by
        ext i
        have hi := congrFun hya i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linear_combination hi
      obtain ⟨h0, h1⟩ := hpq_lin _ _ hsub
      refine ⟨a, ?_⟩
      ext j
      exact Fin.cases (sub_eq_zero.mp h0) (fun j' => by rw [Fin.eq_zero j']; exact sub_eq_zero.mp h1) j
    · intro x v _ a hva
      dsimp only at hva
      rw [himg x, hderivF x v] at hva
      have hsub : (v 0 - a * x 0) • p + (v 1 - a * x 1) • q = 0 := by
        ext i
        have hi := congrFun hva i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linear_combination hi
      obtain ⟨h0, h1⟩ := hpq_lin _ _ hsub
      refine ⟨a, ?_⟩
      ext j
      exact Fin.cases (sub_eq_zero.mp h0) (fun j' => by rw [Fin.eq_zero j']; exact sub_eq_zero.mp h1) j
  · obtain ⟨i0, hi0⟩ := grad_ne_zero_of_smooth_hypersurface hs hI hp
    let r : Vec K 3 := Pi.single i0 1
    let c : K := derivAt f p r
    have hc0 : c ≠ 0 := by
      dsimp [c, r]
      simpa [derivAt, Pi.single_apply] using hi0
    let dq : K := eval q f
    let eqr : K := derivAt f q r
    let gr : K := eval r f
    have hdpp : derivAt f p p = 0 := by
      rw [euler_identity hf p, hfp, mul_zero]
    have hpqr_lin : ∀ s t u : K, s • p + t • q + u • r = 0 → s = 0 ∧ t = 0 ∧ u = 0 := by
      intro s t u hstu
      have hG : derivAt f p (s • p + t • q + u • r) = 0 := by rw [hstu]; simp [derivAt]
      rw [derivAt_add_right, derivAt_add_right, derivAt_smul_right, derivAt_smul_right,
        derivAt_smul_right, hdpp, hdpq] at hG
      have hu0 : u = 0 := by
        have : u * c = 0 := by simpa [c] using hG
        exact (mul_eq_zero.mp this).resolve_right hc0
      rw [hu0, zero_smul, add_zero] at hstu
      obtain ⟨hs0, ht0⟩ := hpq_lin s t hstu
      exact ⟨hs0, ht0, hu0⟩
    have heval_comb : ∀ s t u : K,
        eval (s • p + t • q + u • r) f =
          c * s * u + dq * t ^ 2 + eqr * t * u + gr * u ^ 2 := by
      intro s t u
      rw [add_assoc, eval_add_of_isHomogeneous_two hf, eval_smul_of_isHomogeneous hf,
        derivAt_smul_left_of_isHomogeneous_two hf, derivAt_add_right,
        derivAt_smul_right, derivAt_smul_right,
        eval_add_of_isHomogeneous_two hf, eval_smul_of_isHomogeneous hf,
        eval_smul_of_isHomogeneous hf, derivAt_smul_left_of_isHomogeneous_two hf,
        derivAt_smul_right, hfp, hdpq]
      dsimp [c, dq, eqr, gr]
      ring
    let S : Forms K 2 := -(C dq * X 0 ^ 2 + C eqr * X 0 * X 1 + C gr * X 1 ^ 2)
    let T : Forms K 2 := C c * X 0 * X 1
    let U : Forms K 2 := C c * X 1 ^ 2
    let F : Fin 3 → Forms K 2 := fun i => C (p i) * S + C (q i) * T + C (r i) * U
    have hS_hom : S.IsHomogeneous 2 := by
      refine IsHomogeneous.neg (IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_)
      · exact IsHomogeneous.C_mul (by simpa using (isHomogeneous_X K 0).pow 2) dq
      · rw [mul_assoc]
        exact IsHomogeneous.C_mul ((isHomogeneous_X K 0).mul (isHomogeneous_X K 1)) eqr
      · exact IsHomogeneous.C_mul (by simpa using (isHomogeneous_X K 1).pow 2) gr
    have hT_hom : T.IsHomogeneous 2 := by
      dsimp [T]
      rw [mul_assoc]
      exact IsHomogeneous.C_mul ((isHomogeneous_X K 0).mul (isHomogeneous_X K 1)) c
    have hU_hom : U.IsHomogeneous 2 :=
      IsHomogeneous.C_mul (by simpa using (isHomogeneous_X K 1).pow 2) c
    have himg : ∀ x : Vec K 2,
        (fun i => eval x (F i)) = eval x S • p + eval x T • q + eval x U • r := by
      intro x; ext i; simp [F, mul_comm]
    have hderivF : ∀ x v : Vec K 2,
        (fun i => derivAt (F i) x v) = derivAt S x v • p + derivAt T x v • q + derivAt U x v • r := by
      intro x v; ext i
      simp only [F, derivAt_add_left, derivAt_C_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hevalS : ∀ x : Vec K 2,
        eval x S = -(dq * x 0 ^ 2 + eqr * x 0 * x 1 + gr * x 1 ^ 2) := by
      intro x; simp [S]
    have hevalT : ∀ x : Vec K 2, eval x T = c * x 0 * x 1 := by
      intro x; simp [T]
    have hevalU : ∀ x : Vec K 2, eval x U = c * x 1 ^ 2 := by
      intro x; simp [U]
    have hdX0 : ∀ x v : Vec K 2, derivAt (X 0 : Forms K 2) x v = v 0 := by
      intro x v; simp [derivAt, pderiv_X, Fin.sum_univ_two]
    have hdX1 : ∀ x v : Vec K 2, derivAt (X 1 : Forms K 2) x v = v 1 := by
      intro x v; simp [derivAt, pderiv_X, Fin.sum_univ_two]
    have hderivT : ∀ x v : Vec K 2, derivAt T x v = c * (x 1 * v 0 + x 0 * v 1) := by
      intro x v
      dsimp [T]
      rw [mul_assoc, derivAt_C_mul, derivAt_mul, hdX0, hdX1]
      simp only [eval_X]
      ring
    have hderivU : ∀ x v : Vec K 2, derivAt U x v = c * (2 * x 1 * v 1) := by
      intro x v
      dsimp [U]
      rw [pow_two, mul_assoc, derivAt_C_mul, derivAt_mul, hdX1]
      simp only [eval_X]
      ring
    have hderivS : ∀ x v : Vec K 2,
        derivAt S x v = -(dq * (2 * x 0 * v 0) + eqr * (x 1 * v 0 + x 0 * v 1) + gr * (2 * x 1 * v 1)) := by
      intro x v
      have hneg : ∀ g : Forms K 2, derivAt (-g) x v = -derivAt g x v := by
        intro g
        simp [derivAt]
      dsimp [S]
      rw [hneg, derivAt_add_left, derivAt_add_left,
        pow_two, pow_two, mul_assoc (C eqr),
        derivAt_C_mul, derivAt_C_mul, derivAt_C_mul,
        derivAt_mul, derivAt_mul, derivAt_mul, hdX0, hdX1]
      simp only [eval_X]
      ring
    have hprop2 : ∀ x y : Vec K 2, x ≠ 0 → x 0 * y 1 = x 1 * y 0 → ∃ b : K, y = b • x := by
      intro x y hx hcross
      by_cases hx0 : x 0 ≠ 0
      · refine ⟨y 0 / x 0, ?_⟩
        ext j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp [div_mul_cancel₀ _ hx0]
        · rw [Fin.eq_zero j', Fin.succ_zero_eq_one]
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, eq_div_iff hx0]
          linear_combination hcross
      · push Not at hx0
        have hx1 : x 1 ≠ 0 := by
          intro hx1
          exact hx (funext fun j => Fin.cases hx0 (fun j' => by rw [Fin.eq_zero j']; exact hx1) j)
        have hy0 : y 0 = 0 := by
          rw [hx0, zero_mul] at hcross
          exact (mul_eq_zero.mp hcross.symm).resolve_left hx1
        refine ⟨y 1 / x 1, ?_⟩
        ext j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp [hx0, hy0]
        · rw [Fin.eq_zero j']
          simp [div_mul_cancel₀ _ hx1]
    refine ⟨2, by omega, F, ?_, ?_, ?_, ?_⟩
    · intro i
      exact ((hS_hom.C_mul (p i)).add (hT_hom.C_mul (q i))).add (hU_hom.C_mul (r i))
    · intro x hx
      dsimp only
      rw [himg x]
      refine ⟨?_, fun g hg => ?_⟩
      · intro h0
        obtain ⟨hS0, _, hU0⟩ := hpqr_lin _ _ _ h0
        rw [hevalU] at hU0
        have hx1 : x 1 = 0 := by
          have : x 1 ^ 2 = 0 := (mul_eq_zero.mp hU0).resolve_left hc0
          exact eq_zero_of_pow_eq_zero this
        rw [hevalS, hx1] at hS0
        have hx0 : x 0 = 0 := by
          have : dq * x 0 ^ 2 = 0 := by
            have : -(dq * x 0 ^ 2) = 0 := by simpa using hS0
            exact neg_eq_zero.mp this
          exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left hd0)
        exact hx (funext fun j => Fin.cases hx0 (fun j' => by rw [Fin.eq_zero j']; exact hx1) j)
      · rw [hI, Ideal.mem_span_singleton] at hg
        obtain ⟨h, rfl⟩ := hg
        have hfval : eval (eval x S • p + eval x T • q + eval x U • r) f = 0 := by
          rw [heval_comb, hevalS, hevalT, hevalU]
          ring
        simp [hfval]
    · intro x y hx hy a hya
      dsimp only at hya
      rw [himg x, himg y] at hya
      have hsub : (eval y S - a * eval x S) • p + (eval y T - a * eval x T) • q +
          (eval y U - a * eval x U) • r = 0 := by
        ext i
        have hi := congrFun hya i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linear_combination hi
      obtain ⟨hS, hT, hU⟩ := hpqr_lin _ _ _ hsub
      have hS' : eval y S = a * eval x S := sub_eq_zero.mp hS
      have hT' : y 0 * y 1 = a * (x 0 * x 1) := by
        have h1 : c * (y 0 * y 1 - a * (x 0 * x 1)) = 0 := by
          rw [hevalT, hevalT] at hT
          linear_combination hT
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc0)
      have hU' : y 1 ^ 2 = a * x 1 ^ 2 := by
        have h1 : c * (y 1 ^ 2 - a * x 1 ^ 2) = 0 := by
          rw [hevalU, hevalU] at hU
          linear_combination hU
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc0)
      have hS0' : y 0 ^ 2 = a * x 0 ^ 2 := by
        rw [hevalS, hevalS] at hS'
        have h1 : dq * (y 0 ^ 2 - a * x 0 ^ 2) = 0 := by
          linear_combination -hS' - eqr * hT' - gr * hU'
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hd0)
      have hc1 : y 0 * (x 0 * y 1 - x 1 * y 0) = 0 := by
        linear_combination x 0 * hT' - x 1 * hS0'
      have hc2 : y 1 * (x 0 * y 1 - x 1 * y 0) = 0 := by
        linear_combination x 0 * hU' - x 1 * hT'
      have hcross : x 0 * y 1 = x 1 * y 0 := by
        by_cases hy0 : y 0 ≠ 0
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_left hy0)
        · push Not at hy0
          have hy1 : y 1 ≠ 0 := by
            intro hy1
            exact hy (funext fun j => Fin.cases hy0 (fun j' => by rw [Fin.eq_zero j']; exact hy1) j)
          exact sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_left hy1)
      exact hprop2 x y hx hcross
    · intro x v hx a hva
      dsimp only at hva
      rw [himg x, hderivF x v] at hva
      have hsub : (derivAt S x v - a * eval x S) • p + (derivAt T x v - a * eval x T) • q +
          (derivAt U x v - a * eval x U) • r = 0 := by
        ext i
        have hi := congrFun hva i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linear_combination hi
      obtain ⟨hS, hT, hU⟩ := hpqr_lin _ _ _ hsub
      have hS' : derivAt S x v = a * eval x S := sub_eq_zero.mp hS
      have hT' : x 1 * v 0 + x 0 * v 1 = a * (x 0 * x 1) := by
        have h1 : c * ((x 1 * v 0 + x 0 * v 1) - a * (x 0 * x 1)) = 0 := by
          rw [hderivT, hevalT] at hT
          linear_combination hT
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc0)
      have hU' : 2 * x 1 * v 1 = a * x 1 ^ 2 := by
        have h1 : c * (2 * x 1 * v 1 - a * x 1 ^ 2) = 0 := by
          rw [hderivU, hevalU] at hU
          linear_combination hU
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc0)
      have hS0' : 2 * x 0 * v 0 = a * x 0 ^ 2 := by
        rw [hderivS, hevalS] at hS'
        have h1 : dq * (2 * x 0 * v 0 - a * x 0 ^ 2) = 0 := by
          linear_combination -hS' - eqr * hT' - gr * hU'
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hd0)
      have hc1 : x 0 * (x 0 * v 1 - x 1 * v 0) = 0 := by
        linear_combination x 0 * hT' - x 1 * hS0'
      have hc2 : x 1 * (x 0 * v 1 - x 1 * v 0) = 0 := by
        linear_combination x 0 * hU' - x 1 * hT'
      have hcross : x 0 * v 1 = x 1 * v 0 := by
        by_cases hx0 : x 0 ≠ 0
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_left hx0)
        · push Not at hx0
          have hx1 : x 1 ≠ 0 := by
            intro hx1
            exact hx (funext fun j => Fin.cases hx0 (fun j' => by rw [Fin.eq_zero j']; exact hx1) j)
          exact sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_left hx1)
      exact hprop2 x v hx hcross

/-- Smooth projective curves in `ℙ^{n-1}` (`n ≥ 4`) of negative Kodaira dimension contain `ℙ¹`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (I : Ideal (Forms K n)),
    4 ≤ n → SmoothProjective I 1 → NegativeKodaira I 1 → ContainsProjectiveLine I

/-- Smooth cubic surfaces in `ℙ³` contain a projective line. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (I : Ideal (Forms K 4)),
    SmoothProjective I 2 →
    (∃ f : Forms K 4, f.IsHomogeneous 3 ∧ I = Ideal.span {f}) →
    ContainsProjectiveLine I

/-- Smooth projective surfaces in `ℙ^{n-1}` (`n ≥ 5`) of negative Kodaira dimension contain `ℙ¹`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (I : Ideal (Forms K n)),
    5 ≤ n → SmoothProjective I 2 → NegativeKodaira I 2 → ContainsProjectiveLine I

theorem main : H1 → H2 → H3 → OMA.R_mo_370303_R1_H2_R1.H1 := by
  intro h1 h2 h3 K _ _ n d I hd hs hk hnot
  have hle : d + 1 ≤ n := dim_le_ambient hs
  interval_cases d
  · exact (dim_zero_false hs hk).elim
  · by_cases hn2 : n = 2
    · subst hn2
      rw [ideal_eq_bot_of_ambient_eq hs rfl]
      exact containsProjectiveLine_bot (by omega)
    · by_cases hn3 : n = 3
      · subst hn3
        obtain ⟨k, hkpos, f, hf, hI⟩ := hypersurface_principal hs
        have hlt : k < 3 := hypersurface_deg_lt_ambient hs hk hI hf
        interval_cases k
        · exact hypersurface_deg_one (by omega) hI hf
        · exact plane_conic_contains_line hs hI hf
      · exact h1 K n I (by omega) hs hk
  · by_cases hn3 : n = 3
    · subst hn3
      rw [ideal_eq_bot_of_ambient_eq hs rfl]
      exact containsProjectiveLine_bot (by omega)
    · by_cases hn4 : n = 4
      · subst hn4
        obtain ⟨k, hkpos, f, hf, hI⟩ := hypersurface_principal hs
        have hlt : k < 4 := hypersurface_deg_lt_ambient hs hk hI hf
        interval_cases k
        · exact hypersurface_deg_one (by omega) hI hf
        · exact (hnot ⟨by omega, f, hf, hI⟩).elim
        · exact h2 K I hs ⟨f, hf, hI⟩
      · exact h3 K n I (by omega) hs hk

end OMA.R_mo_370303_R1_H2_R1_H1_R1
