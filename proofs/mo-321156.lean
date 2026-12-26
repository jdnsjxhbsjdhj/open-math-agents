import OMAStatements.S_mo_321156

open Polynomial

namespace W321156

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

lemma sqrt_ex {x : R} (hx : 0 ≤ x) : ∃ r : R, r * r = x := by
  obtain ⟨r, hr⟩ := IsSquare.of_nonneg hx
  exact ⟨r, hr.symm⟩

lemma no_sq_neg_one (x : R) : x * x ≠ -1 := by
  intro h
  nlinarith [mul_self_nonneg x]

lemma irr : Irreducible (X ^ 2 + 1 : R[X]) := by
  have hd : (X ^ 2 + 1 : R[X]).natDegree = 2 := by
    rw [← C_1, natDegree_X_pow_add_C]
  have hm : (X ^ 2 + 1 : R[X]).Monic := by
    rw [← C_1]; exact monic_X_pow_add_C _ (by norm_num)
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have h := (mem_roots'.1 hx).2
  simp [IsRoot.def] at h
  exact no_sq_neg_one x (by linear_combination h)

variable {K : Type*} [Field K] [Algebra R K]

lemma exists_i (h2 : Module.finrank R K = 2) : ∃ i : K, i * i = -1 := by
  haveI : FiniteDimensional R K := Module.finite_of_finrank_eq_succ h2
  have : ∃ b : K, b ∉ (algebraMap R K).range := by
    by_contra h
    push Not at h
    have hs : Function.Surjective (Algebra.linearMap R K) := fun x => h x
    have := LinearMap.finrank_le_finrank_of_surjective hs
    rw [h2, Module.finrank_self] at this
    omega
  obtain ⟨b, hb⟩ := this
  have hint : IsIntegral R b := IsIntegral.of_finite R b
  have hdeg : (minpoly R b).natDegree = 2 := by
    have h1 : (minpoly R b).natDegree ≤ Module.finrank R K := minpoly.natDegree_le b
    have h3 := (minpoly.two_le_natDegree_iff hint).2 hb
    omega
  have haev := minpoly.aeval R b
  have hm := minpoly.monic hint
  rw [aeval_eq_sum_range, hdeg] at haev
  have hc : (minpoly R b).coeff 2 = 1 := by rw [← hdeg]; exact hm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc, zero_add, one_smul, pow_zero, pow_one, map_one,
    Algebra.smul_def, mul_one, one_mul] at haev
  set c := (minpoly R b).coeff 1
  set d := (minpoly R b).coeff 0
  set g : K := b + algebraMap R K (c / 2) with hg
  set e : R := (c / 2) ^ 2 - d with he
  have h2K : (algebraMap R K) c = 2 * algebraMap R K (c / 2) := by
    rw [← map_ofNat (algebraMap R K) 2, ← map_mul]; congr 1; ring
  have hge : g * g = algebraMap R K e := by
    rw [hg, he, map_sub, map_pow]
    rw [h2K] at haev
    linear_combination haev
  have hne : e < 0 := by
    by_contra hcon
    obtain ⟨s, hs⟩ := sqrt_ex (not_lt.1 hcon)
    have : (g - algebraMap R K s) * (g + algebraMap R K s) = 0 := by
      have : g * g = algebraMap R K s * algebraMap R K s := by rw [hge, ← hs, map_mul]
      linear_combination this
    apply hb
    rcases mul_eq_zero.1 this with h | h
    · refine ⟨s - c / 2, ?_⟩
      rw [map_sub]; rw [hg] at h; linear_combination -h
    · refine ⟨-s - c / 2, ?_⟩
      rw [map_sub, map_neg]; rw [hg] at h; linear_combination -h
  obtain ⟨t, ht⟩ := sqrt_ex (x := -e) (by linarith)
  have ht0 : t ≠ 0 := by
    rintro rfl; simp at ht; linarith
  have htK : algebraMap R K t ≠ 0 := by simpa using ht0
  refine ⟨g / algebraMap R K t, ?_⟩
  rw [div_mul_div_comm, hge, ← map_mul, ht, map_neg]
  have : algebraMap R K e ≠ 0 := by simpa using hne.ne
  field_simp

lemma decomp (h2 : Module.finrank R K = 2) (i : K) (hi : i * i = -1) (z : K) :
    ∃ a b : R, z = algebraMap R K a + algebraMap R K b * i := by
  haveI : FiniteDimensional R K := Module.finite_of_finrank_eq_succ h2
  have hli : LinearIndependent R ![(1 : K), i] := by
    rw [LinearIndependent.pair_iff' one_ne_zero]
    intro a ha
    rw [Algebra.smul_def, mul_one] at ha
    rw [← ha, ← map_mul, ← map_one (algebraMap R K), ← map_neg] at hi
    exact no_sq_neg_one a ((algebraMap R K).injective hi)
  have hsp := hli.span_eq_top_of_card_eq_finrank (by simp [h2])
  have hz : z ∈ Submodule.span R ({1, i} : Set K) := by
    have : Set.range ![(1 : K), i] = {1, i} := by
      simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
    rw [← this, hsp]; trivial
  obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.1 hz
  exact ⟨a, b, by rw [← h]; simp [Algebra.smul_def]⟩

lemma all_square (h2 : Module.finrank R K = 2) (i : K) (hi : i * i = -1) (z : K) :
    ∃ w : K, w * w = z := by
  obtain ⟨a, b, rfl⟩ := decomp h2 i hi z
  obtain ⟨r, hr0, hr⟩ : ∃ r : R, 0 ≤ r ∧ r * r = a ^ 2 + b ^ 2 := by
    obtain ⟨r, hr⟩ := sqrt_ex (x := a ^ 2 + b ^ 2) (by positivity)
    exact ⟨|r|, abs_nonneg r, by rw [abs_mul_abs_self, hr]⟩
  have har : |a| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) hr0
  have h1 := abs_le.1 har
  obtain ⟨x, hx⟩ := sqrt_ex (x := (r + a) / 2) (by linarith [h1.1])
  obtain ⟨y, hy⟩ := sqrt_ex (x := (r - a) / 2) (by linarith [h1.2])
  have hxy : (2 * x * y) ^ 2 = b ^ 2 := by
    have : (2 * x * y) ^ 2 = 4 * (x * x) * (y * y) := by ring
    rw [this, hx, hy]; linear_combination hr
  obtain ⟨y', hy', hb⟩ : ∃ y' : R, y' * y' = (r - a) / 2 ∧ 2 * x * y' = b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hxy with h | h
    · exact ⟨y, hy, h⟩
    · exact ⟨-y, by rw [neg_mul_neg, hy], by linear_combination -h⟩
  have ha : x * x - y' * y' = a := by rw [hx, hy']; ring
  refine ⟨algebraMap R K x + algebraMap R K y' * i, ?_⟩
  rw [← ha, ← hb]
  simp only [map_sub, map_mul, map_ofNat]
  linear_combination (algebraMap R K y' * algebraMap R K y') * hi

lemma odd_trivial (F : Type*) [Field F] [Algebra R F] [FiniteDimensional R F]
    (h : Odd (Module.finrank R F)) : Module.finrank R F = 1 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap R F).injective
  obtain ⟨α, hα⟩ := Field.exists_primitive_element R F
  have hint : IsIntegral R α := IsIntegral.of_finite R α
  have hd := (Field.primitive_element_iff_minpoly_natDegree_eq R α).1 hα
  obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := minpoly R α) (hd ▸ h)
  rw [← hd]
  exact natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root (minpoly.irreducible hint) hx)

lemma closed (h2 : Module.finrank R K = 2) : IsAlgClosed K := by
  haveI : FiniteDimensional R K := Module.finite_of_finrank_eq_succ h2
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap R K).injective
  obtain ⟨i, hi⟩ := exists_i (R := R) h2
  apply IsAlgClosed.of_exists_root
  intro p hpm hp
  let Ω := AlgebraicClosure K
  haveI : Algebra.IsAlgebraic R Ω := Algebra.IsAlgebraic.trans R K Ω
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero Ω p (degree_pos_of_irreducible hp).ne'
  have hαR : IsIntegral R α := (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
  set q : R[X] := minpoly R α * (X ^ 2 + 1) with hq
  have hq0 : q ≠ 0 := mul_ne_zero (minpoly.ne_zero hαR) (irr (R := R)).ne_zero
  let L : IntermediateField R Ω := IntermediateField.adjoin R (q.rootSet Ω)
  haveI : q.IsSplittingField R L :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : FiniteDimensional R L := Polynomial.IsSplittingField.finiteDimensional L q
  haveI : Normal R L := Normal.of_isSplittingField q
  haveI : IsGalois R L := ⟨⟩
  have hroot : ∀ y : Ω, aeval y q = 0 → y ∈ L := fun y hy =>
    IntermediateField.subset_adjoin _ _ (mem_rootSet.2 ⟨hq0, hy⟩)
  have hKL : ∀ z : K, algebraMap K Ω z ∈ L := by
    intro z
    obtain ⟨a, b, rfl⟩ := decomp h2 i hi z
    have hiL : algebraMap K Ω i ∈ L := by
      apply hroot
      have : (algebraMap K Ω i) ^ 2 + 1 = 0 := by
        rw [← map_pow, pow_two, hi, map_neg, map_one]; ring
      simp [hq, this]
    rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact add_mem (L.algebraMap_mem a) (mul_mem (L.algebraMap_mem b) hiL)
  have hαL : α ∈ L := hroot α (by simp [hq])
  let ι : K →ₐ[R] L :=
    { toFun := fun z => ⟨algebraMap K Ω z, hKL z⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      commutes' := fun r => Subtype.ext (IsScalarTower.algebraMap_apply R K Ω r).symm }
  letI : Algebra K L := ι.toRingHom.toAlgebra
  haveI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r => (ι.commutes r).symm
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite R K L
  haveI : IsGalois K L := IsGalois.tower_top_of_isGalois R K L
  have hG : ∃ n, Nat.card Gal(L/R) = 2 ^ n := by
    let P : Sylow 2 Gal(L/R) := default
    let F := IntermediateField.fixedField (P : Subgroup Gal(L/R))
    have hF : Module.finrank R F = (P : Subgroup Gal(L/R)).index := by
      have h1 := Module.finrank_mul_finrank R F L
      rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank R L,
        ← (P : Subgroup Gal(L/R)).index_mul_card] at h1
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
    have hodd : Odd (Module.finrank R F) := by
      rw [hF, ← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact P.not_dvd_index
    have h1 := odd_trivial (R := R) F hodd
    rw [hF, Subgroup.index_eq_one] at h1
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 P.isPGroup'
    refine ⟨n, ?_⟩
    rw [h1, Subgroup.card_top] at hn
    exact hn
  have hKLn : ∃ m, Module.finrank K L = 2 ^ m := by
    obtain ⟨n, hn⟩ := hG
    rw [IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank R K L, h2] at hn
    have : Module.finrank K L ∣ 2 ^ n := ⟨2, by rw [← hn, mul_comm]⟩
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 this
    exact ⟨m, hm⟩
  have h1 : Module.finrank K L = 1 := by
    obtain ⟨m, hm⟩ := hKLn
    rcases m with _ | m
    · simpa using hm
    exfalso
    have hc : Nat.card Gal(L/K) = 2 ^ (m + 1) := by rw [IsGalois.card_aut_eq_finrank, hm]
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := Gal(L/K)) 2 (n := m)
      (by rw [hc]; exact pow_dvd_pow 2 (Nat.le_succ m))
    let E := IntermediateField.fixedField H
    have hE : Module.finrank K E = 2 := by
      have h3 := Module.finrank_mul_finrank K E L
      rw [IntermediateField.finrank_fixedField_eq_card, hH, hm, pow_succ'] at h3
      exact Nat.eq_of_mul_eq_mul_right (by positivity) h3
    have : ∃ β : E, β ∉ (algebraMap K E).range := by
      by_contra h
      push Not at h
      have hs : Function.Surjective (Algebra.linearMap K E) := fun x => h x
      have := LinearMap.finrank_le_finrank_of_surjective hs
      rw [hE, Module.finrank_self] at this
      omega
    obtain ⟨β, hβ⟩ := this
    have hint : IsIntegral K β := IsIntegral.of_finite K β
    have hdeg : (minpoly K β).natDegree = 2 := by
      have h4 : (minpoly K β).natDegree ≤ Module.finrank K E := minpoly.natDegree_le β
      have h3 := (minpoly.two_le_natDegree_iff hint).2 hβ
      omega
    have haev := minpoly.aeval K β
    have hmon := minpoly.monic hint
    rw [aeval_eq_sum_range, hdeg] at haev
    have hc2 : (minpoly K β).coeff 2 = 1 := by rw [← hdeg]; exact hmon
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc2, zero_add, one_smul, pow_zero, pow_one, map_one,
      Algebra.smul_def, mul_one, one_mul] at haev
    set c := (minpoly K β).coeff 1
    set d := (minpoly K β).coeff 0
    obtain ⟨s, hs⟩ := all_square (R := R) h2 i hi ((c / 2) ^ 2 - d)
    have h2E : (algebraMap K E) c = 2 * algebraMap K E (c / 2) := by
      rw [← map_ofNat (algebraMap K E) 2, ← map_mul]; congr 1; ring
    have : (β + algebraMap K E (c / 2) - algebraMap K E s) *
        (β + algebraMap K E (c / 2) + algebraMap K E s) = 0 := by
      have hsE := congrArg (algebraMap K E) hs
      rw [map_mul, map_sub, map_pow] at hsE
      rw [h2E] at haev
      linear_combination haev - hsE
    apply hβ
    rcases mul_eq_zero.1 this with h | h
    · refine ⟨s - c / 2, ?_⟩
      rw [map_sub]; linear_combination -h
    · refine ⟨-s - c / 2, ?_⟩
      rw [map_sub, map_neg]; linear_combination -h
  have : ∃ x : K, algebraMap K Ω x = α := by
    have hsurj : Function.Surjective (algebraMap K L) := by
      intro y
      have hfin := (finrank_eq_one_iff_of_nonzero' (1 : L) one_ne_zero).1 h1 y
      obtain ⟨c, hc⟩ := hfin
      exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]⟩
    obtain ⟨x, hx⟩ := hsurj ⟨α, hαL⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  obtain ⟨x, hx⟩ := this
  refine ⟨x, (algebraMap K Ω).injective ?_⟩
  rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval, hx, hα]

end W321156

theorem OMA.solution : type_of% @OMA.S_mo_321156.main := by
  intro R _ _ _ _
  constructor
  · haveI : Fact (Irreducible (X ^ 2 + 1 : R[X])) := ⟨W321156.irr⟩
    refine ⟨AdjoinRoot (X ^ 2 + 1 : R[X]), inferInstance, inferInstance, ?_⟩
    rw [(AdjoinRoot.powerBasis (W321156.irr (R := R)).ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      ← C_1, natDegree_X_pow_add_C]
  · intro K _ _ h2
    haveI := W321156.closed (R := R) h2
    exact ⟨this, fun σ _ I => MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I⟩
