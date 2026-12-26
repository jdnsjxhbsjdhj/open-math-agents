import OMAStatements.S_mo_244374
open OMA.S_mo_244374
open scoped NumberField
open NumberField IsCyclotomicExtension WeierstrassCurve WeierstrassCurve.Affine

namespace GaussianCounterexample

noncomputable section
abbrev Gaussian := CyclotomicField 4 ℚ

def curve : WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 0⟩

theorem elliptic : curve.IsElliptic := by
  constructor
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem degree (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K] :
    Module.finrank ℚ K = 2 := by
  rw [IsCyclotomicExtension.finrank (n := 4) K (Polynomial.cyclotomic.irreducible_rat (by decide))]
  decide

theorem class_one (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K] :
    NumberField.classNumber K = 1 := by
  apply NumberField.classNumber_eq_one_iff.mpr
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  have hd : discr K = -4 := by
    rw [IsCyclotomicExtension.Rat.discr_prime_pow_succ 2 1 K]
    norm_num
  rw [hd, degree K, IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4]
  rw [show Nat.totient 4 = 2 by decide]
  norm_num
  nlinarith [Real.pi_gt_three]


theorem no_rat_four (a b : ℚ) (ha : a ≠ 0) (h : a ^ 4 + 1 = b ^ 2) : False := by
  have hn : a.num ≠ 0 := by simpa using ha
  have hd : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_nz
  have hs : IsSquare ((↑(a.num ^ 4 + (a.den : ℤ) ^ 4) : ℚ)) := by
    refine ⟨b * a.den ^ 2, ?_⟩
    push_cast
    rw [← Rat.mul_den_eq_num]
    linear_combination (a.den : ℚ) ^ 4 * h
  obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp hs
  exact not_fermat_42 hn hd (c := z) (by rw [hz, sq])

theorem rat_y_zero (x y : ℚ) (he : y ^ 2 = x ^ 3 + x) : y = 0 := by
  by_contra hy
  have hne : x ^ 2 - 1 ≠ 0 := by
    intro hx
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp hx) with hx | hx
    · subst x
      apply (irrational_sqrt_natCast_iff.mp Nat.prime_two.irrational_sqrt)
      exact Rat.isSquare_natCast_iff.mp ⟨y, by norm_num at he ⊢; linarith⟩
    · subst x
      nlinarith [sq_nonneg y]
  apply no_rat_four ((x ^ 2 - 1) / (2*y)) ((x^4 + 6*x^2 + 1) / (2*y)^2)
    (div_ne_zero hne (mul_ne_zero (by norm_num) hy))
  field_simp
  linear_combination 16 * (y ^ 2 + (x ^ 3 + x)) * he

abbrev model (F : Type) [Field F] [CharZero F] : WeierstrassCurve.Affine F :=
  (curve.map (algebraMap ℚ F)).toAffine

theorem model_equation {F : Type} [Field F] [CharZero F] {x y : F} :
    (model F).Equation x y ↔ y ^ 2 = x ^ 3 + x := by
  simp [equation_iff, model, curve, WeierstrassCurve.map]

theorem model_negY {F : Type} [Field F] [CharZero F] (x y : F) :
    (model F).negY x y = -y := by
  simp [negY, model, curve, WeierstrassCurve.map]

theorem rat_rank : pointRank curve = 0 := by
  classical
  let : DecidableEq ℚ := Classical.typeDecidableEq _
  unfold pointRank
  apply (rank_eq_zero_iff (R := ℤ) (M := curve.toAffine.Point)).mpr
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨1, by decide, by rw [one_smul]; rfl⟩
  refine ⟨2, by decide, ?_⟩
  rw [two_smul]
  apply Point.add_self_of_Y_eq
  have hy := rat_y_zero x y (by simpa [equation_iff, curve] using h.1)
  simp [negY, curve, hy]

theorem gaussian_cyclotomic : IsCyclotomicExtension {4} ℚ Gaussian := by
  exact CyclotomicField.isCyclotomicExtension 4 ℚ

theorem root_four {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K] :
    ∃ i : 𝓞 K, i ^ 2 = -1 := by
  have h := (zeta_spec 4 ℚ K).toInteger_isPrimitiveRoot
  exact ⟨_, IsPrimitiveRoot.eq_neg_one_of_two_right (h.pow (by decide) (by decide))⟩


section Base

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

theorem conjugation (i : K) (hi : i ^ 2 = -1) :
    ∃ σ : K ≃ₐ[ℚ] K, (∀ x, σ (σ x) = x) ∧ σ i = -i ∧
      ∀ x, σ x = x → ∃ a : ℚ, algebraMap ℚ K a = x := by
  let : Algebra.IsQuadraticExtension ℚ K := ⟨degree K⟩
  have hc := (IsGalois.card_aut_eq_finrank ℚ K).trans (degree K)
  obtain ⟨σ, hσ, hu⟩ := (Nat.card_eq_two_iff' (1 : K ≃ₐ[ℚ] K)).mp hc
  have fixed (x : K) (h : σ x = x) : ∃ a : ℚ, algebraMap ℚ K a = x := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) x).mpr
    intro f
    by_cases h1 : f = 1
    · rw [h1]; rfl
    rwa [hu f h1]
  refine ⟨σ, ?_, ?_, fixed⟩
  · have hss : σ * σ = 1 := by
      by_contra h
      exact hσ (mul_left_cancel (show σ * σ = σ * 1 by rw [mul_one]; exact hu _ h))
    intro x
    exact DFunLike.congr_fun hss x
  · have h : σ i ^ 2 = i ^ 2 := by rw [← map_pow, hi, map_neg, map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
    · obtain ⟨a, ha⟩ := fixed i he
      have : a ^ 2 = -1 := (algebraMap ℚ K).injective (by rw [map_pow, ha, hi, map_neg, map_one])
      nlinarith [sq_nonneg a]
    exact he

theorem gaussian_rank (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K] :
    pointRank (curve.map (algebraMap ℚ K)) = 0 := by
  classical
  obtain ⟨i, hi⟩ := root_four (K := K)
  have hi' : (i : K) ^ 2 = -1 := by exact_mod_cast hi
  obtain ⟨σ, hss, hsi, fixed⟩ := conjugation (i : K) hi'
  let f : (model K).Point →+ (model K).Point :=
    Point.map (W' := curve.toAffine) σ.toAlgHom
  have invol (P : (model K).Point) : f (f P) = P := by
    cases P with
    | zero => rfl
    | some x y h =>
      have eqpt {u v : K} {h₀ : (model K).Nonsingular u v} (hu : u = x) (hv : v = y) :
          Point.some u v h₀ = Point.some x y h := by subst u v; rfl
      exact eqpt (hss x) (hss y)
  have kill (P : (model K).Point) (hP : f P = P ∨ f P = -P) : P + P = 0 := by
    cases P with
    | zero => exact zero_add _
    | some x y h =>
      have he := model_equation.mp h.1
      have hx : σ x = x := by
        rcases hP with hp | hp <;> exact (Point.some.inj hp).1
      obtain ⟨a, ha⟩ := fixed x hx
      have hy : y = 0 := by
        rcases hP with hp | hp
        · obtain ⟨b, hb⟩ := fixed y (Point.some.inj hp).2
          have hb0 := rat_y_zero a b ((algebraMap ℚ K).injective (by
            rw [map_pow, map_add, map_pow, ha, hb, he]))
          rw [← hb, hb0, map_zero]
        · have hsy : σ y = -y := (Point.some.inj hp).2.trans (model_negY _ _)
          obtain ⟨b, hb⟩ := fixed (i * y : K) (by rw [map_mul, hsi, hsy, neg_mul_neg])
          have hb0 := rat_y_zero (-a) b ((algebraMap ℚ K).injective (by
            rw [map_pow, map_add, map_pow, map_neg, ha, hb, mul_pow, hi', he]
            ring))
          rw [hb0, map_zero] at hb
          rcases mul_eq_zero.mp hb.symm with h' | h'
          · rw [h'] at hi'
            norm_num at hi'
          exact h'
      exact Point.add_self_of_Y_eq (by rw [model_negY, hy, neg_zero])
  apply (rank_eq_zero_iff (R := ℤ) (M := (model K).Point)).mpr
  intro P
  refine ⟨4, by decide, ?_⟩
  have h1 := kill (P + f P) (.inl (by rw [map_add, invol, add_comm]))
  have h2 := kill (P - f P) (.inr (by rw [map_sub, invol, neg_sub]))
  calc
    (4 : ℤ) • P = (P + f P + (P + f P)) + (P - f P + (P - f P)) := by abel
    _ = 0 := by rw [h1, h2, add_zero]

end Base


theorem inert_mod {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hI : (primeOver K p).IsPrime) :
    p % 4 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i, hi⟩ := root_four (K := K)
  have hi' : (i : K) ^ 2 = -1 := by exact_mod_cast hi
  obtain ⟨σ, -, hsi, -⟩ := conjugation (i : K) hi'
  let s := MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) (𝓞 K) σ
  have hs : s i = -i := by
    apply RingOfIntegers.ext
    change σ (i : K) = _
    simpa using hsi
  let I := primeOver K p
  let f := Ideal.Quotient.mk I
  have : I.IsPrime := hI
  have : CharP (𝓞 K ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  by_contra hm
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr hm
  have hx : (f i) ^ 2 = (a.val : 𝓞 K ⧸ I) ^ 2 := by
    rw [← map_pow, hi, map_neg, map_one]
    simpa only [map_neg, map_one, map_pow, map_natCast] using
      congrArg (ZMod.castHom (dvd_refl p) (𝓞 K ⧸ I))
        (show (-1 : ZMod p) = (a.val : ZMod p) ^ 2 by rw [ZMod.natCast_zmod_val, sq, ← ha])
  have hfix : ∃ b : 𝓞 K, s b = b ∧ f i = f b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with hh | hh
    · exact ⟨a.val, map_natCast s _, by rwa [map_natCast]⟩
    exact ⟨-(a.val : 𝓞 K), by rw [map_neg, map_natCast], by rwa [map_neg, map_natCast]⟩
  obtain ⟨b, hb, hib⟩ := hfix
  have hd : (p : 𝓞 K) ∣ i - b := Ideal.mem_span_singleton.mp
    ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mp (by rw [map_sub, hib, sub_self]))
  have hd' := map_dvd s hd
  rw [map_natCast, map_sub, hs, hb] at hd'
  have hneg : f (-i - b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr hd')
  rw [map_sub, map_neg, ← hib, show -f i - f i = -(2 * f i) by ring, neg_eq_zero, mul_eq_zero] at hneg
  rcases hneg with h2 | h0
  · exact hp2.not_ge (Nat.le_of_dvd (by decide : 0 < 2)
      ((CharP.cast_eq_zero_iff (𝓞 K ⧸ I) p 2).mp (by simpa using h2)))
  have hj : f i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  simp [h0] at hj

section Layer
open IntermediateField Polynomial

theorem index_eq_card {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (Q : Ideal (𝓞 M)) [Q.IsPrime] (hne : Q ≠ ⊥) :
    Q.ramificationIdx (𝓞 K) = Nat.card (Q.inertia (M ≃ₐ[K] M)) := by
  let P := Q.under (𝓞 K)
  have hP : P.IsPrime := Ideal.comap_isPrime _ Q
  have : P.IsMaximal := hP.isMaximal (Ideal.under_ne_bot (𝓞 K) hne)
  rw [Ideal.card_inertia_eq_ramificationIdxIn P Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx P Q (M ≃ₐ[K] M)]

theorem half_integral {M : Type} [Field M] [CharZero M] {p : ℕ} (hp : p % 4 = 3)
    {s : M} (hs : s ^ 2 = -(p : M)) : _root_.IsIntegral ℤ ((1 + s) / 2) := by
  let n := (p + 1) / 4
  have hn : 4 * n = p + 1 := by unfold n; omega
  have hn' : 4 * (n : M) = (p : M) + 1 := by exact_mod_cast hn
  refine ⟨X ^ 2 - (X - C (n : ℤ)), monic_X_pow_sub ?_, ?_⟩
  · apply lt_of_le_of_lt (degree_sub_le _ _)
    exact max_lt (by simp) (lt_of_le_of_lt degree_C_le (by simp))
  · simp
    linear_combination (hs + hn') / 4

theorem ramified_only_at {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hI : (primeOver K p).IsPrime) (s : M) (hs : s ^ 2 = -(p : M))
    (hgen : ∀ σ : M ≃ₐ[K] M, σ s = s → σ = 1)
    (Q : Ideal (𝓞 M)) [Q.IsPrime] (hne : Q ≠ ⊥)
    (hq : Q.under (𝓞 K) ≠ primeOver K p) : Q.ramificationIdx (𝓞 K) = 1 := by
  rw [index_eq_card Q hne]
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨1, ?_⟩
  rintro ⟨σ, hσ⟩
  apply Subtype.ext
  apply hgen σ
  have hsq : σ s ^ 2 = s ^ 2 := by rw [← map_pow, hs, map_neg, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  let t : 𝓞 M := ⟨(1 + s) / 2, half_integral hp4 hs⟩
  have ht : σ • t - t ∈ Q := hσ t
  have ht2 : (σ • t - t) ^ 2 = -(p : 𝓞 M) := by
    apply RingOfIntegers.ext
    simp only [map_pow, map_sub, map_neg, map_natCast]
    change (σ ((1 + s) / 2) - (1 + s) / 2) ^ 2 = -(p : M)
    rw [map_div₀, map_add, map_one, map_ofNat, h]
    linear_combination hs
  have hpQ := Q.pow_mem_of_mem ht 2 (by decide)
  rw [ht2, Q.neg_mem_iff] at hpQ
  exfalso
  apply hq
  have hne' : primeOver K p ≠ ⊥ := by
    rw [primeOver, Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  symm
  apply (hI.isMaximal hne').eq_of_le (Ideal.IsPrime.ne_top (inferInstance : (Q.under (𝓞 K)).IsPrime))
  rw [primeOver, Ideal.span_singleton_le_iff_mem]
  change algebraMap (𝓞 K) (𝓞 M) (p : 𝓞 K) ∈ Q
  rwa [map_natCast]

theorem sqrt_neg_mem {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (hlarge : 2 < p) (hp4 : p % 4 = 3)
    (hI : (primeOver K p).IsPrime) {L : IntermediateField K (AlgebraicClosure K)}
    (hray : IsRayClassField K p L) : ∃ s : L, s ^ 2 = -(p : L) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : AlgebraicClosure K)) (by decide : 0 < 2)
  suffices hrL : r ∈ L by
    refine ⟨⟨r, hrL⟩, ?_⟩
    apply Subtype.ext
    simpa using hr
  by_contra hn
  let M := K⟮r⟯
  have hint := Algebra.IsIntegral.isIntegral (R := K) r
  have hdeg : Module.finrank K M = 2 := by
    rw [show M = K⟮r⟯ from rfl, IntermediateField.adjoin.finrank hint]
    apply le_antisymm
    · have hmon : (X ^ 2 + C (p : K)).Monic := monic_X_pow_add_C _ (by decide)
      have hroot : aeval r (X ^ 2 + C (p : K)) = 0 := by simp [hr]
      have hmin := natDegree_le_natDegree (minpoly.min K r hmon hroot)
      simpa only [natDegree_X_pow_add_C] using hmin
    · apply (minpoly.two_le_natDegree_iff hint).mpr
      rintro ⟨a, ha⟩
      exact hn (ha ▸ L.algebraMap_mem a)
  have : Algebra.IsQuadraticExtension K M := ⟨hdeg⟩
  have : NumberField M := NumberField.of_module_finite K M
  let s : M := ⟨r, IntermediateField.mem_adjoin_simple_self K r⟩
  have hs : s ^ 2 = -(p : M) := by
    apply Subtype.ext
    simpa [s] using hr
  have hgen (σ : M ≃ₐ[K] M) (he : σ s = s) : σ = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply IntermediateField.adjoin_algHom_ext K
    rintro a (rfl : a = r)
    exact he
  apply hn
  refine hray.2 M ?_ s.property
  refine ⟨inferInstance, inferInstance, fun _ _ => mul_comm' _ _, ?_⟩
  intro Q hQ hne
  dsimp only
  split_ifs with he
  · rw [index_eq_card Q hne]
    have hle := (Q.inertia (M ≃ₐ[K] M)).card_le_card_group
    rw [IsGalois.card_aut_eq_finrank K M, hdeg] at hle
    exact Nat.not_dvd_of_pos_of_lt Nat.card_pos (lt_of_le_of_lt hle hlarge)
  · exact ramified_only_at hp hp4 hI s hs hgen Q hne he

theorem sqrt_mem {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    {p : ℕ} (hp : p.Prime) (hlarge : 2 < p) (hp4 : p % 4 = 3)
    (hI : (primeOver K p).IsPrime) {L : IntermediateField K (AlgebraicClosure K)}
    (hray : IsRayClassField K p L) : ∃ s : L, s ^ 2 = (p : L) := by
  obtain ⟨i, hi⟩ := root_four (K := K)
  have hi' : (i : K) ^ 2 = -1 := by exact_mod_cast hi
  obtain ⟨s, hs⟩ := sqrt_neg_mem hp hlarge hp4 hI hray
  exact ⟨algebraMap K L i * s, by rw [mul_pow, ← map_pow, hi', hs, map_neg, map_one]; ring⟩

end Layer

section Doubling

def twiceX (x : ℚ) : ℚ := (x ^ 2 - 1) ^ 2 / (4 * x * (x ^ 2 + 1))

theorem val_two : padicValRat 2 2 = 1 := by
  simpa using (padicValRat.self (p := 2) (by decide))

theorem val_four : padicValRat 2 4 = 2 := by
  rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, val_two]
  norm_num

theorem val_twiceX {x : ℚ} (hv : padicValRat 2 x < 0) :
    padicValRat 2 (twiceX x) = padicValRat 2 x - 2 := by
  have hx : x ≠ 0 := by rintro rfl; simp at hv
  have hx2 := pow_ne_zero 2 hx
  have hlt : padicValRat 2 (x ^ 2) < 0 := by rw [padicValRat.pow]; norm_num; omega
  have h1 : x ^ 2 - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hlt
    simp at hlt
  have h2 : x ^ 2 + 1 ≠ 0 := by positivity
  have hm : padicValRat 2 (x ^ 2 - 1) = 2 * padicValRat 2 x := by
    rw [sub_eq_add_neg] at h1 ⊢
    rw [padicValRat.add_eq_of_lt h1 hx2 (by norm_num) (by simpa using hlt)]
    simp
  have hp : padicValRat 2 (x ^ 2 + 1) = 2 * padicValRat 2 x := by
    rw [padicValRat.add_eq_of_lt h2 hx2 one_ne_zero (by simpa using hlt)]
    simp
  have h4 : (4 : ℚ) ≠ 0 := by norm_num
  have hd := mul_ne_zero h4 hx
  rw [twiceX, padicValRat.div (pow_ne_zero _ h1) (mul_ne_zero hd h2), padicValRat.pow,
    padicValRat.mul hd h2, padicValRat.mul h4 hx, val_four, hp, hm]
  norm_num
  ring


variable {F : Type} [Field F] [CharZero F]

def xCoord : (model F).Point → F
  | .zero => 0
  | .some x _ _ => x

theorem x_double [DecidableEq F] {x : ℚ} (hv : padicValRat 2 x < 0)
    {P : (model F).Point} (he : xCoord P = (x : F)) :
    xCoord (P + P) = (twiceX x : F) := by
  have hx : x ≠ 0 := by rintro rfl; simp at hv
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  cases P with
  | zero =>
    exact (hxF he.symm).elim
  | some a b h =>
    change a = (x : F) at he
    subst a
    have hP := model_equation.mp h.1
    have hp : (x : F) ^ 2 + 1 ≠ 0 := by exact_mod_cast (show x ^ 2 + 1 ≠ 0 by positivity)
    have hy : b ≠ 0 := by
      intro hb
      apply (mul_ne_zero hxF hp)
      rw [hb] at hP
      linear_combination -hP
    have hny : b ≠ (model F).negY x b := by
      rw [model_negY]
      intro hn
      apply hy
      linear_combination hn / 2
    rw [Point.add_self_of_Y_ne hny, xCoord, addX, slope_of_Y_ne rfl hny, model_negY]
    have hden : b - -b = 2 * b := by ring
    have hpow : (x : F) ^ 3 + x = x * ((x : F) ^ 2 + 1) := by ring
    rw [hden]
    simp only [model, curve, WeierstrassCurve.map, map_zero, map_one,
      zero_mul, mul_zero, add_zero, sub_zero, twiceX]
    push_cast
    rw [show 4 * (x : F) * ((x : F) ^ 2 + 1) = 4 * b ^ 2 by rw [hP, hpow]; ring]
    field_simp
    linear_combination -32 * (x : F) * hP

theorem rank_ne_zero_of_val {x : ℚ} (hv : padicValRat 2 x < 0)
    (y : F) (hy : y ^ 2 = (x : F) ^ 3 + x) :
    pointRank (curve.map (algebraMap ℚ F)) ≠ 0 := by
  classical
  have : curve.IsElliptic := elliptic
  have hP : (model F).Nonsingular x y :=
    equation_iff_nonsingular.mp (model_equation.mpr hy)
  let P : (model F).Point := Point.some _ _ hP
  intro hzero
  have htor : IsOfFinAddOrder P :=
    isOfFinAddOrder_iff_zsmul_eq_zero.mpr
      ((rank_eq_zero_iff (R := ℤ) (M := (model F).Point)).mp hzero P)
  let S := AddSubgroup.zmultiples P
  let T : Set ℚ := (fun t : ℚ => (t : F)) ⁻¹' (xCoord '' (S : Set (model F).Point))
  have hfin : T.Finite :=
    (htor.finite_zmultiples.image xCoord).preimage (Rat.cast_injective (α := F)).injOn
  have hx : x ∈ T := ⟨P, AddSubgroup.mem_zmultiples P, rfl⟩
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image T (padicValRat 2) hfin ⟨x, hx⟩
  obtain ⟨Q, hQ, hQa⟩ := ha
  have hneg := (hmin _ hx).trans_lt hv
  have h2 : twiceX a ∈ T := ⟨Q + Q, S.add_mem hQ hQ, x_double hneg hQa⟩
  have hle := hmin _ h2
  rw [val_twiceX hneg] at hle
  omega

end Doubling

def quartic (p : ℕ) : Prop := ∃ v u : ℚ, v ^ 4 + (p : ℚ) * u ^ 2 = 64

theorem val_sixtyfour : padicValRat 2 64 = 6 := by
  rw [show (64 : ℚ) = 2 ^ 6 by norm_num, padicValRat.pow, val_two]
  norm_num

theorem x_of_quartic {v : ℚ} (hv : v ≠ 0) :
    padicValRat 2 ((64 - v ^ 4) / (16 * v ^ 2)) < 0 := by
  have hval : padicValRat 2 64 ≠ padicValRat 2 (-(v ^ 4)) := by
    rw [val_sixtyfour, padicValRat.neg, padicValRat.pow]
    norm_num
    omega
  have hn : 64 + -(v ^ 4) ≠ 0 := by
    intro h
    rw [← sub_eq_add_neg] at h
    apply hval
    rw [padicValRat.neg, sub_eq_zero.mp h]
  have h16 : padicValRat 2 16 = 4 := by
    rw [show (16 : ℚ) = 2 ^ 4 by norm_num, padicValRat.pow, val_two]
    norm_num
  have hc : (16 : ℚ) ≠ 0 := by norm_num
  rw [sub_eq_add_neg, padicValRat.div hn (mul_ne_zero hc (pow_ne_zero _ hv)),
    padicValRat.add_eq_min hn (by norm_num) (neg_ne_zero.mpr (pow_ne_zero _ hv)) hval,
    padicValRat.mul hc (pow_ne_zero _ hv), h16, val_sixtyfour, padicValRat.neg,
    padicValRat.pow, padicValRat.pow]
  norm_num
  omega

theorem quartic_rank {p : ℕ} (hp : p.Prime) (ht : quartic p)
    {F : Type} [Field F] [CharZero F] (s : F) (hs : s ^ 2 = p) :
    pointRank (curve.map (algebraMap ℚ F)) ≠ 0 := by
  obtain ⟨v, u, h⟩ := ht
  have hv : v ≠ 0 := by
    rintro rfl
    norm_num at h
    have hu : u ≠ 0 := by intro hu; rw [hu] at h; norm_num at h
    apply (irrational_sqrt_natCast_iff.mp hp.irrational_sqrt)
    apply Rat.isSquare_natCast_iff.mp
    exact ⟨8 / u, by field_simp; linarith⟩
  have hF : (v : F) ^ 4 + (p : F) * u ^ 2 = 64 := by exact_mod_cast h
  have hvF : (v : F) ≠ 0 := by exact_mod_cast hv
  apply rank_ne_zero_of_val (x_of_quartic hv) (s * u * (64 + (v : F) ^ 4) / (64 * v ^ 3))
  push_cast
  field_simp
  rw [hs]
  linear_combination 4096 * (64 + (v : F) ^ 4) ^ 2 * hF

theorem reduction (heegner : ∀ p : ℕ, p.Prime → p % 4 = 3 → quartic p) :
    ¬ (type_of% @OMA.S_mo_244374.main) := by
  intro hyp
  have : IsCyclotomicExtension {4} ℚ Gaussian := gaussian_cyclotomic
  have hcomplex := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) Gaussian (by decide)
  have hK := gaussian_rank Gaussian
  have hinf := hyp Gaussian (degree Gaussian) hcomplex (class_one Gaussian) curve elliptic
    (hK.trans rat_rank.symm)
  obtain ⟨p, ⟨hp, hi, L, hray, hrank⟩, hlarge⟩ := hinf.exists_gt 2
  have hmod := inert_mod hp hlarge hi
  obtain ⟨s, hs⟩ := sqrt_mem hp hlarge hmod hi hray
  apply quartic_rank hp (heegner p hp hmod) s hs
  rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq ℚ Gaussian L] at hrank
  exact hrank.trans hK

section Descent
open Polynomial

def residual (p : ℕ) (h : ℚ[X]) : ℚ[X] := X ^ 4 + C (p : ℚ) * h ^ 2 - C 64

theorem residual_degree {p : ℕ} (hp : p.Prime) (h : ℚ[X]) :
    (residual p h).natDegree = max 4 (2 * h.natDegree) := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlead : leadingCoeff (X ^ 4 : ℚ[X]) + leadingCoeff (C (p : ℚ) * h ^ 2) ≠ 0 := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, leadingCoeff_pow]
    positivity
  have he := degree_add_eq_of_leadingCoeff_add_ne_zero hlead
  rw [residual, natDegree_sub_C]
  conv_rhs =>
    rw [← natDegree_X_pow (R := ℚ) 4, ← natDegree_pow h 2, ← natDegree_C_mul (p := h ^ 2) hp']
  rcases le_total (Polynomial.degree (X ^ 4 : ℚ[X])) (Polynomial.degree (C (p : ℚ) * h ^ 2)) with hl | hl
  · rw [max_eq_right hl] at he
    rw [max_eq_right (natDegree_le_natDegree hl)]
    exact natDegree_eq_of_degree_eq he
  · rw [max_eq_left hl] at he
    rw [max_eq_left (natDegree_le_natDegree hl)]
    exact natDegree_eq_of_degree_eq he

theorem residual_mod {p : ℕ} {g h : ℚ[X]} (hd : g ∣ residual p h) :
    g ∣ residual p (h % g) := by
  obtain ⟨q, hq⟩ := hd
  refine ⟨q + C (p : ℚ) * (h / g) * (g * (h / g) - 2 * h), ?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div]
  unfold residual at *
  linear_combination hq

theorem odd_descent {p : ℕ} (hp : p.Prime) (g h : ℚ[X]) (ho : g.natDegree % 2 = 1)
    (hd : g ∣ residual p h) : quartic p := by
  generalize hgn : g.natDegree = n at ho
  induction n using Nat.strong_induction_on generalizing g h with
  | h n ih =>
    by_cases hn : n = 1
    · have hdg : g.degree = 1 := by
        rw [← Nat.cast_one, degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 1)]
        exact hgn.trans hn
      obtain ⟨v, hv⟩ := exists_root_of_degree_eq_one hdg
      refine ⟨v, h.eval v, ?_⟩
      have he := hv.dvd hd
      simpa only [IsRoot.def, residual, eval_sub, eval_add, eval_pow, eval_X, eval_mul,
        eval_C, sub_eq_zero] using he
    have hg : g.natDegree ≠ 0 := by omega
    have hr := Polynomial.natDegree_mod_lt h hg
    obtain ⟨k, hk⟩ := residual_mod hd
    have hdeg := residual_degree hp (h % g)
    rw [hk] at hdeg
    have hk0 : k ≠ 0 := by
      intro hz
      rw [hz, mul_zero, natDegree_zero] at hdeg
      omega
    rw [natDegree_mul (by intro he; simp [he] at hg) hk0] at hdeg
    have hd' : k ∣ residual p (h % g) := ⟨g, by rw [hk, mul_comm]⟩
    have hlt : k.natDegree < n := by omega
    have hodd : k.natDegree % 2 = 1 := by
      rcases le_total 4 (2 * (h % g).natDegree) with hle | hle
      · rw [max_eq_right hle] at hdeg
        omega
      · rw [max_eq_left hle] at hdeg
        omega
    apply ih k.natDegree hlt k (h % g) <;> first | assumption | rfl


open IntermediateField

theorem odd_factor {m n : ℕ} (hd : m ∣ n) (hn : n % 2 = 1) : m % 2 = 1 := by
  by_contra h
  have hm : 2 ∣ m := by omega
  exact (Nat.odd_iff.mpr hn).not_two_dvd_nat (hm.trans hd)

theorem quartic_of_odd_extension {p : ℕ} (hp : p.Prime)
    {F : Type} [Field F] [NumberField F] (ho : Module.finrank ℚ F % 2 = 1)
    (v u : F) (he : v ^ 4 + (p : F) * u ^ 2 = 64) : quartic p := by
  let L := ℚ⟮v⟯
  let t : L := AdjoinSimple.gen ℚ v
  have hv := Algebra.IsIntegral.isIntegral (R := ℚ) v
  have hu := Algebra.IsIntegral.isIntegral (R := L) u
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ho' := odd_factor (minpoly.degree_dvd hu)
    (odd_factor (Module.finrank_dvd_finrank_left ℚ L F) ho)
  have hl : (minpoly L u).natDegree ≤ 2 := by
    let a : L := (64 - t ^ 4) / p
    have ha : aeval u (X ^ 2 - C a) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C, a, map_div₀, map_ofNat, map_natCast]
      change u ^ 2 - (64 - v ^ 4) / (p : F) = 0
      field_simp
      linear_combination he
    have hm := minpoly.min L u (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)) ha
    simpa only [natDegree_X_pow_sub_C] using natDegree_le_natDegree hm
  have hm : (minpoly L u).natDegree = 1 := by omega
  obtain ⟨b, hb⟩ := minpoly.natDegree_eq_one_iff.mp hm
  have hub : u ∈ L.toSubalgebra := hb ▸ b.property
  rw [show L = ℚ⟮v⟯ from rfl, adjoin_simple_toSubalgebra_of_isAlgebraic hv.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hub
  obtain ⟨h, hh⟩ := hub
  apply odd_descent hp (minpoly ℚ v) h (odd_factor (minpoly.degree_dvd hv) ho)
  apply minpoly.dvd
  simp only [residual, map_sub, map_add, map_pow, aeval_X, map_mul,
    map_natCast, map_ofNat]
  rw [show aeval v h = u from hh]
  exact sub_eq_zero.mpr he

end Descent

section Triangles

def twice_congruent (p : ℕ) : Prop :=
  ∃ a b c : ℚ, a * b = 4 * (p : ℚ) ∧ a ^ 2 + b ^ 2 = c ^ 2

theorem uneven_ratio {x z : ℚ} (hx : x ≠ 0) (he : x ^ 2 + 1 = z ^ 2) :
    padicValRat 2 x ≠ 0 := by
  have hs : IsSquare ((↑(x.num ^ 2 + (x.den : ℤ) ^ 2) : ℚ)) := by
    refine ⟨z * x.den, ?_⟩
    push_cast
    rw [← Rat.mul_den_eq_num]
    linear_combination (x.den : ℚ) ^ 2 * he
  obtain ⟨w, hw⟩ := Rat.isSquare_intCast_iff.mp hs
  have ht : PythagoreanTriple x.num x.den w := by simpa [PythagoreanTriple, sq] using hw
  have hcop : Int.gcd x.num x.den = 1 := x.reduced
  have hpar := ht.even_odd_of_coprime hcop
  have hn := padicValInt.eq_zero_iff (p := 2) (z := x.num)
  have hd := padicValInt.eq_zero_iff (p := 2) (z := (x.den : ℤ))
  rw [padicValInt.of_nat] at hd
  have hnz := Rat.num_ne_zero.mpr hx
  have hdz := x.den_nz
  rw [Nat.cast_ofNat] at hn hd
  rw [padicValRat_def]
  omega

theorem triangle_order {p : ℕ} (hp : p.Prime) (hc : twice_congruent p) :
    ∃ a b c : ℚ, a * b = 4 * (p : ℚ) ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ padicValRat 2 (a / b) < 0 := by
  obtain ⟨a, b, c, hab, h⟩ := hc
  have hn : a * b ≠ 0 := hab.symm ▸ mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hb := right_ne_zero_of_mul hn
  have ha := left_ne_zero_of_mul hn
  have hrat : (a / b) ^ 2 + 1 = (c / b) ^ 2 := by field_simp; linarith
  rcases (uneven_ratio (div_ne_zero ha hb) hrat).lt_or_gt with hlt | hgt
  · exact ⟨a, b, c, hab, h, hlt⟩
  refine ⟨b, a, c, by rw [mul_comm, hab], by rwa [add_comm], ?_⟩
  rwa [← inv_div, padicValRat.inv, neg_lt_zero]

theorem triangle_rank {p : ℕ} (hp : p.Prime) (hc : twice_congruent p)
    {F : Type} [Field F] [CharZero F] (s : F) (hs : s ^ 2 = p) :
    pointRank (curve.map (algebraMap ℚ F)) ≠ 0 := by
  obtain ⟨a, b, c, hab, h, hv⟩ := triangle_order hp hc
  have hb : b ≠ 0 := by intro hz; simp [hz] at hv
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have habF : (a : F) * b = 4 * p := by exact_mod_cast hab
  have hF : (a : F) ^ 2 + b ^ 2 = (c : F) ^ 2 := by exact_mod_cast h
  apply rank_ne_zero_of_val hv (2 * (c : F) * s / b ^ 2)
  push_cast
  field_simp
  rw [hs]
  linear_combination -(c : F) ^ 2 * habF - (a : F) * b * hF

theorem reduction_congruent
    (heegner_birch : ∀ p : ℕ, p.Prime → p % 4 = 3 → twice_congruent p) :
    ¬ (type_of% @OMA.S_mo_244374.main) := by
  intro hyp
  have : IsCyclotomicExtension {4} ℚ Gaussian := gaussian_cyclotomic
  have hcomplex := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) Gaussian (by decide)
  have hK := gaussian_rank Gaussian
  have hinf := hyp Gaussian (degree Gaussian) hcomplex (class_one Gaussian) curve elliptic
    (hK.trans rat_rank.symm)
  obtain ⟨p, ⟨hp, hi, L, hray, hrank⟩, hlarge⟩ := hinf.exists_gt 2
  have hmod := inert_mod hp hlarge hi
  obtain ⟨s, hs⟩ := sqrt_mem hp hlarge hmod hi hray
  apply triangle_rank hp (heegner_birch p hp hmod) s hs
  rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq ℚ Gaussian L] at hrank
  exact hrank.trans hK

end Triangles
end
end GaussianCounterexample
noncomputable section
namespace GaussianCounterexample

open Cardinal IntermediateField NumberField

theorem extend_countable {K : Type} [Field K] [Countable K] (f : K →+* ℝ) (g : K →+* ℂ) :
    ∃ σ : ℝ →+* ℂ, ∀ a, σ (f a) = g a := by
  let : Algebra K ℝ := f.toAlgebra
  let : Algebra K ℂ := g.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℝ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K ℂ
  have hcard : #s ≤ #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
      mk_le_aleph0 (by rw [mk_complex]; exact aleph0_lt_continuum), mk_complex, ← mk_real]
    exact Cardinal.mk_le_of_injective (Subtype.val_injective (p := fun x => x ∈ s))
  obtain ⟨e⟩ : Nonempty (s ↪ t) := hcard
  let A := Algebra.adjoin K (Set.range (fun x : s => (x : ℝ)))
  let B := Algebra.adjoin K (Set.range (fun x : t => (x : ℂ)))
  let h : A →ₐ[K] B := ht.1.aevalEquiv.toAlgHom.comp
    ((MvPolynomial.rename e).comp hs.1.aevalEquiv.symm.toAlgHom)
  let : Algebra A ℂ := (B.val.comp h).toRingHom.toAlgebra
  have hinj : Function.Injective h := ht.1.aevalEquiv.injective.comp
    ((MvPolynomial.rename_injective _ e.injective).comp hs.1.aevalEquiv.symm.injective)
  have hi : Function.Injective (algebraMap A ℂ) := by
    intro x y he
    exact hinj (Subtype.ext he)
  have := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have : Algebra.IsAlgebraic A ℝ := hs.isAlgebraic
  let σ := IsAlgClosed.lift (R := A) (S := ℝ) (M := ℂ)
  refine ⟨σ.toRingHom, fun a => ?_⟩
  change σ (algebraMap K ℝ a) = algebraMap K ℂ a
  rw [IsScalarTower.algebraMap_apply K A ℝ, σ.commutes]
  change B.val (h (algebraMap K A a)) = _
  rw [h.commutes, B.val.commutes]

def rigid (u v : ℝ) : Prop :=
  ∀ σ : ℝ →+* ℂ, ∀ a : ℝ, σ u = a → σ u = u ∧ σ v = v

theorem alg_of_rigid {u v : ℝ} (hr : rigid u v) : IsAlgebraic ℚ u := by
  by_contra ht
  have ht' : Transcendental ℚ (-u) := fun h => ht (by simpa using h.neg)
  let : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  let f : RatFunc ℚ →+* ℝ :=
    ℚ⟮u⟯.val.toRingHom.comp (RatFunc.algEquivOfTranscendental u ht).toRingEquiv.toRingHom
  let g : RatFunc ℚ →+* ℝ :=
    ℚ⟮-u⟯.val.toRingHom.comp (RatFunc.algEquivOfTranscendental (-u) ht').toRingEquiv.toRingHom
  have : Countable (Polynomial ℚ) := by
    apply Function.Injective.countable (f := fun a : Polynomial ℚ => a.toFinsupp.coeff)
    intro x y h
    apply Polynomial.toFinsupp_injective
    exact AddMonoidAlgebra.coeff_injective h
  have : Countable (RatFunc ℚ) := by
    apply Function.Injective.countable (f := fun x : RatFunc ℚ => (x.num, x.denom))
    intro x y h
    have hn := congrArg Prod.fst h
    have hd := congrArg Prod.snd h
    change x.num = y.num at hn
    change x.denom = y.denom at hd
    simpa only [RatFunc.num_div_denom] using congrArg₂
      (fun a b : Polynomial ℚ => algebraMap (Polynomial ℚ) (RatFunc ℚ) a /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) b) hn hd
  obtain ⟨σ, hσ⟩ := extend_countable f (Complex.ofRealHom.comp g)
  have he := hσ RatFunc.X
  rw [show f RatFunc.X = u from RatFunc.algEquivOfTranscendental_X u ht,
    RingHom.comp_apply, show g RatFunc.X = -u from RatFunc.algEquivOfTranscendental_X _ ht'] at he
  have hh := (hr σ (-u) he).1
  have h' : -u = u := Complex.ofReal_injective (he.symm.trans hh)
  apply ht
  rw [show u = 0 by linarith]
  exact isAlgebraic_zero

open NumberField.InfinitePlace

theorem odd_of_rigid {u v : ℝ} (hr : rigid u v) (hu : IsIntegral ℚ u) (hv : IsIntegral ℚ v) :
    Module.finrank ℚ ℚ⟮u, v⟯ % 2 = 1 := by
  classical
  let F := ℚ⟮u, v⟯
  have : FiniteDimensional ℚ F := finiteDimensional_adjoin_pair hu hv
  have : NumberField F := NumberField.of_module_finite ℚ F
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let iu : F := ⟨u, subset_adjoin _ _ (by simp)⟩
  let iv : F := ⟨v, subset_adjoin _ _ (by simp)⟩
  let ι := Complex.ofRealHom.comp F.val.toRingHom
  have hι : ComplexEmbedding.IsReal ι := by
    apply ComplexEmbedding.isReal_iff.mpr
    ext1 x
    simp [ι]
  have h1 : nrRealPlaces F = 1 := by
    rw [← card_real_embeddings, Fintype.card_eq_one_iff]
    refine ⟨⟨ι,hι⟩, ?_⟩
    rintro ⟨φ,hφ⟩
    obtain ⟨σ, hσ⟩ := extend_countable F.val.toRingHom φ
    have he := hr σ (hφ.embedding iu) ((hσ iu).trans (hφ.coe_embedding_apply iu).symm)
    apply Subtype.ext
    suffices h : φ.toRatAlgHom = ι.toRatAlgHom from congrArg AlgHom.toRingHom h
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact (hσ iu).symm.trans he.1
    · exact (hσ iv).symm.trans he.2
  change Module.finrank ℚ F % 2 = 1
  rw [← card_add_two_mul_card_eq_rank, h1]
  omega
open Real Set
open scoped Interval

def density (t z : ℝ) : ℝ := (√(1 - t * sin z ^ 2))⁻¹

theorem density_arg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (z : ℝ) :
    0 < 1 - t * sin z ^ 2 := by
  have h := Real.sin_sq_add_cos_sq z
  nlinarith [mul_nonneg ht.1.le (sq_nonneg (Real.cos z)), ht.2]

theorem density_cont {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : Continuous (density t) := by
  unfold density
  exact Continuous.inv₀ (by fun_prop) (fun z => (Real.sqrt_pos.2 (density_arg ht z)).ne')

def height (t x : ℝ) : ℝ := ∫ z in (0:ℝ)..arcsin (√(x / t)), density t z

def period (t : ℝ) : ℝ := ∫ z in (0:ℝ)..(π / 2), density t z

theorem height_zero (t : ℝ) : height t 0 = 0 := by simp [height]

theorem height_self {t : ℝ} (ht : 0 < t) : height t t = period t := by
  simp [height, period, div_self ht.ne']

theorem period_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < period t := by
  have h (x : ℝ) : 0 < density t x := inv_pos.mpr (Real.sqrt_pos.mpr (density_arg ht x))
  exact intervalIntegral.integral_pos Real.pi_div_two_pos (density_cont ht).continuousOn
    (fun x _ => (h x).le) ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩, h 0⟩

theorem period_strict : StrictMonoOn period (Ioo (0:ℝ) 1) := by
  intro t ht l hl hlt
  have hn (x : ℝ) : density t x ≤ density l x := by
    apply inv_anti₀ (Real.sqrt_pos.mpr (density_arg hl x))
    exact Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)) _)
  have he : density t (π / 2) < density l (π / 2) := by
    simp only [density, Real.sin_pi_div_two, one_pow, mul_one]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by linarith [hl.2]))
      (Real.sqrt_lt_sqrt (by linarith [hl.2]) (by linarith))
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
  · exact Real.pi_div_two_pos
  · exact (density_cont ht).continuousOn
  · exact (density_cont hl).continuousOn
  · exact fun x _ => hn x
  · exact ⟨π / 2, ⟨Real.pi_div_two_pos.le, le_rfl⟩, he⟩

theorem height_cont {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : Continuous (height t) :=
  (intervalIntegral.differentiable_integral_of_continuous (a := (0:ℝ))
    (density_cont ht)).continuous.comp (show Continuous (fun x => arcsin (√(x / t))) by fun_prop)

def cubic (t x : ℝ) : ℝ := x * (1-x) * (t-x)

theorem height_diff {t x : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) t) :
    ∃ d : ℝ, HasDerivAt (height t) d x ∧ 0 < d ∧ d ^ 2 * (4 * cubic t x) = 1 := by
  have hx0 := hx.1
  have hxt := hx.2
  have ht0 := ht.1
  have hx1 := hxt.trans ht.2
  have hpos := div_pos hx0 ht0
  have hlt := (div_lt_one ht0).mpr hxt
  have hr := Real.sqrt_pos.mpr hpos
  have hr1 : √(x / t) < 1 := by nlinarith [Real.sq_sqrt hpos.le]
  have hr' := Real.sq_sqrt hpos.le
  have hi : 0 < 1 - x / t := by linarith
  have hi' : 0 < 1 - x := by linarith
  have hh := density_cont ht
  have hder := (intervalIntegral.integral_hasDerivAt_right
    (hh.intervalIntegrable 0 (arcsin (√(x / t)))) hh.aestronglyMeasurable.stronglyMeasurableAtFilter
    hh.continuousAt).comp x ((Real.hasDerivAt_arcsin (by linarith : √(x / t) ≠ -1) hr1.ne).comp x
      (((hasDerivAt_id' x).div_const t).sqrt hpos.ne'))
  refine ⟨_, hder, ?_, ?_⟩
  all_goals
    simp only [density, Real.sin_arcsin (by linarith : -1 ≤ √(x / t)) hr1.le, hr',
      mul_div_cancel₀ _ ht0.ne']
  · positivity
  · unfold cubic
    simp only [mul_pow, div_pow, inv_pow, Real.sq_sqrt hpos.le, Real.sq_sqrt hi.le,
      Real.sq_sqrt hi'.le]
    field_simp
    ring

theorem height_inc {t a b : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : b ≤ t) (hab : a < b) :
    height t a < height t b := by
  have hd (x : ℝ) (hx : x ∈ Ioo a b) : 0 < deriv (height t) x ∧
      HasDerivAt (height t) (deriv (height t) x) x := by
    obtain ⟨d,h,hp,-⟩ := height_diff ht ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩
    rw [h.deriv]
    exact ⟨hp,h⟩
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (height t) _ hab
    (height_cont ht).continuousOn (fun x hx => (hd x hx).2)
  have hp := (hd x hx).1
  rw [h] at hp
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hp)

def stretch (t s q : ℝ) (H : ℝ → ℝ) : Prop :=
  ContinuousOn H (Icc 0 t) ∧ ∀ x ∈ Ioo 0 t, ∃ d, HasDerivAt H d x ∧
    d ^ 2 * cubic t x = q * cubic s (H x)

theorem segment_eq {t s q a b : ℝ} {H : ℝ → ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) (hq : 0 < q) (hH : stretch t s q H)
    (ha : 0 ≤ a) (hb : b ≤ t) (hab : a < b)
    (h0 : H a = 0 ∨ H a = s) (h1 : H b = 0 ∨ H b = s)
    (hf : ∀ x ∈ Ioo a b, H x ∈ Ioo 0 s) :
    √q * (height t b - height t a) = period s := by
  let f := height t
  let g := height s ∘ H
  have hd (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt f (deriv f x) x ∧ HasDerivAt g (deriv g x) x ∧
      deriv f x ≠ 0 ∧ (deriv g x) ^ 2 = q * (deriv f x) ^ 2 := by
    have hxt : x ∈ Ioo 0 t := ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩
    obtain ⟨r,hr,hr0,hr2⟩ := height_diff ht hxt
    obtain ⟨d,hd,hd2⟩ := hH.2 x hxt
    obtain ⟨e,he,_,he2⟩ := height_diff hs (hf x hx)
    have hg : HasDerivAt g (e * d) x := he.comp x hd
    change HasDerivAt f r x at hr
    rw [hr.deriv, hg.deriv]
    refine ⟨hr,hg,hr0.ne',?_⟩
    linear_combination 4 * e ^ 2 * r ^ 2 * hd2 - e ^ 2 * d ^ 2 * hr2 + q * r ^ 2 * he2
  have hgc : ContinuousOn g (Icc a b) :=
    (height_cont hs).comp_continuousOn (hH.1.mono (Icc_subset_Icc ha hb))
  obtain ⟨x,hx,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f) hab
    (height_cont ht).continuousOn (fun x hx => (hd x hx).1) g (deriv g) hgc
    (fun x hx => (hd x hx).2.1)
  have hsq := congrArg (fun z : ℝ => z ^ 2) he
  rw [mul_pow, mul_pow, (hd x hx).2.2.2, ← mul_assoc] at hsq
  have hsq' := mul_right_cancel₀ (pow_ne_zero 2 (hd x hx).2.2.1) hsq
  have hp := mul_pos (Real.sqrt_pos.mpr hq) (sub_pos.mpr (height_inc ht ha hb hab))
  have hsq'' : (g b - g a) ^ 2 = (√q * (height t b - height t a)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq.le, mul_comm q]
    exact hsq'
  simp only [g, Function.comp_apply] at hsq''
  have he' := period_pos hs
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;>
    rw [h0,h1] at hsq'' <;> simp only [height_zero, height_self hs.1] at hsq'' <;>
    nlinarith [sq_pos_of_pos hp]

theorem total_stretch {t s q : ℝ} {H : ℝ → ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) (hq : 0 < q) (hH : stretch t s q H)
    (h0 : H 0 = 0) (h1 : H t = s)
    (S : Finset ℝ)
    (hsides : ∀ x ∈ S, x ∈ Ioo 0 t ∧ (H x = 0 ∨ H x = s))
    (hmid : ∀ x ∈ Ioo 0 t, x ∉ S → H x ∈ Ioo 0 s) :
    √q * period t = (S.card + 1 : ℝ) * period s := by
  suffices hh : ∀ (T : Finset ℝ) (a : ℝ), a ∈ Ico 0 t → (H a = 0 ∨ H a = s) →
      (∀ x ∈ T, x ∈ Ioo a t ∧ (H x = 0 ∨ H x = s)) →
      (∀ x ∈ Ioo a t, x ∉ T → H x ∈ Ioo 0 s) →
      √q * (height t t - height t a) = (T.card + 1 : ℝ) * period s by
    simpa only [height_self ht.1,height_zero,sub_zero] using
      hh S 0 ⟨le_rfl,ht.1⟩ (.inl h0) hsides hmid
  intro T
  induction T using Finset.induction_on_min with
  | empty =>
    intro a ha hea _ hm
    simpa using segment_eq ht hs hq hH ha.1 le_rfl ha.2 hea (.inr h1)
      (fun x hx => hm x hx (by simp))
  | insert c T hc ih =>
    intro a ha hea hT hm
    obtain ⟨⟨hac,hct⟩,hec⟩ := hT c (Finset.mem_insert_self _ _)
    have hcn : c ∉ T := fun h => lt_irrefl _ (hc _ h)
    have hseg := segment_eq ht hs hq hH ha.1 hct.le hac hea hec (by
      intro x hx
      apply hm x ⟨hx.1,hx.2.trans hct⟩
      rw [Finset.mem_insert]
      exact not_or_intro hx.2.ne (fun h => hx.2.not_ge (hc x h).le))
    have htail := ih c ⟨ha.1.trans hac.le,hct⟩ hec (by
      intro x hx
      obtain ⟨hx1,hx2⟩ := hT x (Finset.mem_insert_of_mem hx)
      exact ⟨⟨hc x hx,hx1.2⟩,hx2⟩) (by
      intro x hx hn
      apply hm x ⟨hac.trans hx.1,hx.2⟩
      rw [Finset.mem_insert]
      exact not_or_intro hx.1.ne' hn)
    rw [Finset.card_insert_of_notMem hcn, Nat.cast_add, Nat.cast_one]
    linear_combination hseg + htail
open Polynomial

section PolynomialIdentity

variable {k : Type} [Field k] [CharZero k]

theorem ode_vanish {M N : k[X]} (hm : M.eval 0 = 2 * N.eval 0)
    (hn : N.eval 0 ≠ 0) {W : k[X]} (he : X * derivative W * M = W * N) : W = 0 := by
  suffices h : ∀ (r : ℕ) (F : k[X]) (n : ℕ), F.natDegree < r →
      X * derivative F * M = F * (N - (n : k[X]) * M) → F = 0 by
    exact h (W.natDegree+1) W 0 (Nat.lt_succ_self _) (by simpa using he)
  intro r
  induction r with
  | zero => intro F n h; omega
  | succ r ih =>
    intro F n hd heq
    have hz := congrArg (Polynomial.eval 0) heq
    simp only [eval_mul, eval_X, zero_mul, eval_sub, eval_natCast, hm] at hz
    have hne : (1 : k) - n * 2 ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast (show 1 ≠ n * 2 by omega)
    have h0 : F.eval 0 = 0 := (mul_eq_zero.mp hz.symm).resolve_right (by
      rw [show N.eval 0 - (n : k) * (2 * N.eval 0) = (1 - (n : k)*2) * N.eval 0 by ring]
      exact mul_ne_zero hne hn)
    obtain ⟨P,hP⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero F).trans h0)
    rw [hP] at hd heq ⊢
    by_cases hP0 : P = 0
    · simp [hP0]
    rw [natDegree_X_mul hP0] at hd
    rw [derivative_mul, derivative_X, one_mul] at heq
    have hrec : X * derivative P * M = P * (N - ((n+1:ℕ) : k[X]) * M) := by
      apply mul_left_cancel₀ (show (X : k[X]) ≠ 0 from X_ne_zero)
      rw [Nat.cast_succ]
      linear_combination heq
    rw [ih P (n+1) (by omega) hrec, mul_zero]

def wr (P T : k[X]) := derivative P * T - P * derivative T

def ode (t q : k) (P T : k[X]) : Prop :=
  wr P T ^ 2 * (X * (1-X) * (C t-X)) =
    C q * P * (T - P) * (C (1-t) * T - P) * T

omit [CharZero k] in
theorem ode_mul {t q : k} {P T : k[X]} (h : ode t q P T) (U : k[X]) :
    ode t q (P*U) (T*U) := by
  have hw : wr (P*U) (T*U) = wr P T * U ^ 2 := by
    simp only [wr, derivative_mul]; ring
  unfold ode at *
  rw [hw]
  linear_combination U ^ 4 * h

theorem ode_unique {t q : k} (ht : 1-t ≠ 0) (hq : q ≠ 0)
    {P Q T : k[X]} (hP : ode t q P T) (hQ : ode t q Q T)
    (ht0 : T.eval 0 ≠ 0) (hp0 : P.eval 0 = 0) (hq0 : Q.eval 0 = 0)
    (hp' : t * (derivative P).eval 0 = q * (1-t) * T.eval 0)
    (hq' : t * (derivative Q).eval 0 = q * (1-t) * T.eval 0) : P = Q := by
  let J := (wr P T + wr Q T) * (1-X) * (C t-X)
  let M := T * J
  let N := X * derivative T * J + C q * T * ((T-P) * (C (1-t) * T - P) -
    Q * (C (1-t) * T - P) - Q * (T-Q))
  have hn : N.eval 0 = q * (1-t) * T.eval 0 ^ 3 := by simp [N,hp0,hq0]; ring
  have hm : M.eval 0 = 2 * N.eval 0 := by
    rw [hn]
    simp only [M,J,wr,eval_add,eval_mul,eval_sub,eval_one,eval_X,eval_C,hp0,hq0]
    linear_combination (T.eval 0) ^ 2 * (hp' + hq')
  apply sub_eq_zero.mp
  apply ode_vanish hm (by rw [hn]; exact mul_ne_zero (mul_ne_zero hq ht) (pow_ne_zero 3 ht0))
  unfold M N J
  unfold ode wr at *
  rw [map_sub]
  linear_combination hP - hQ

end PolynomialIdentity
open Polynomial

section Shape

variable {k L : Type} [Field k] [CharZero k] [Field L] [CharZero L]

structure Form (t q : k) (a b c d : k[X]) : Prop where
  ma : a.Monic
  mb : b.Monic
  mc : c.Monic
  md : d.Monic
  cp : IsCoprime (b ^ 2) (X * a ^ 2)
  b0 : b.eval 0 ≠ 0
  unit : X * a ^ 2 + (1-X) * c ^ 2 = C q * b ^ 2
  mid : X * a ^ 2 - C (1-t) * (C q * b ^ 2) = (X-C t) * d ^ 2
  dif : ode t q (X * a ^ 2) (C q * b ^ 2)
  slope : t * a.eval 0 ^ 2 = q * (1-t) * (q * b.eval 0 ^ 2)

variable {t q : k} {a b c d a' b' c' d' : k[X]}

set_option maxHeartbeats 650000 in
theorem form_map (f : k →+* L) :
    Form (f t) (f q) (a.map f) (b.map f) (c.map f) (d.map f) ↔ Form t q a b c d := by
  have hm (u v : k[X]) : u.map f = v.map f ↔ u = v :=
    (Polynomial.map_injective f f.injective).eq_iff
  have hu := hm (X * a ^ 2 + (1-X) * c ^ 2) (C q * b ^ 2)
  have hmid := hm (X * a ^ 2 - C (1-t) * (C q * b ^ 2)) ((X-C t) * d ^ 2)
  have hcp := Polynomial.isCoprime_map (p := b ^ 2) (q := X * a ^ 2) f
  have ho : ode (f t) (f q) (X * a.map f ^ 2) (C (f q) * b.map f ^ 2) ↔
      ode t q (X * a ^ 2) (C q * b ^ 2) := by
    unfold ode wr
    conv_rhs => rw [← hm]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, map_sub, map_one, ← derivative_map]
  have h0 (P : k[X]) : (P.map f).eval 0 = f (P.eval 0) := by
    exact Polynomial.eval_zero_map f P
  have hn : (b.map f).eval 0 ≠ 0 ↔ b.eval 0 ≠ 0 := by rw [h0,map_ne_zero_iff f f.injective]
  have hs : f (t * a.eval 0 ^ 2) = f (q * (1-t) * (q * b.eval 0 ^ 2)) ↔
      t * a.eval 0 ^ 2 = q * (1-t) * (q * b.eval 0 ^ 2) := f.injective.eq_iff
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, map_mul, map_pow, map_sub, map_one] at hu hmid hcp hs
  rw [← h0, ← h0] at hs
  constructor
  · intro H
    exact ⟨monic_map_iff.mp H.ma,monic_map_iff.mp H.mb,monic_map_iff.mp H.mc,monic_map_iff.mp H.md,
      hcp.mp H.cp,hn.mp H.b0,hu.mp H.unit,by simpa only [map_sub,map_one] using hmid.mp (by simpa only [map_sub,map_one] using H.mid),ho.mp H.dif,hs.mp H.slope⟩
  · intro H
    exact ⟨H.ma.map f,H.mb.map f,H.mc.map f,H.md.map f,hcp.mpr H.cp,hn.mpr H.b0,
      hu.mpr H.unit,by simpa only [map_sub,map_one] using hmid.mpr (by simpa only [map_sub,map_one] using H.mid),ho.mpr H.dif,hs.mpr H.slope⟩

theorem monic_sq_eq {A B : k[X]} (ha : A.Monic) (hb : B.Monic) (h : A ^ 2 = B ^ 2) :
    A = B := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact h
  have hz := congrArg leadingCoeff h
  rw [leadingCoeff_neg, ha.leadingCoeff, hb.leadingCoeff] at hz
  norm_num at hz

theorem form_unique (ht : 1-t ≠ 0) (hq : q ≠ 0) (h : Form t q a b c d)
    (h' : Form t q a' b' c' d') : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h1 := ode_mul h.dif (C q * b' ^ 2)
  have h2 := ode_mul h'.dif (C q * b ^ 2)
  rw [mul_comm (C q * b' ^ 2) (C q * b ^ 2)] at h2
  have e := ode_unique ht hq h1 h2 (by simp [hq, h.b0, h'.b0]) (by simp) (by simp)
    (by simp [derivative_mul]; linear_combination q * b'.eval 0 ^ 2 * h.slope)
    (by simp [derivative_mul]; linear_combination q * b.eval 0 ^ 2 * h'.slope)
  have eq : X * a ^ 2 * b' ^ 2 = X * a' ^ 2 * b ^ 2 := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hq)
    linear_combination e
  have hd : b ^ 2 ∣ b' ^ 2 := h.cp.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_left _ _)
  have hd' : b' ^ 2 ∣ b ^ 2 := h'.cp.dvd_of_dvd_mul_left (by rw [← eq]; exact dvd_mul_left _ _)
  have hb := monic_sq_eq h.mb h'.mb (eq_of_dvd_of_natDegree_le_of_leadingCoeff hd
    (natDegree_le_of_dvd hd' (pow_ne_zero _ h.mb.ne_zero))
    ((h.mb.pow 2).leadingCoeff.trans (h'.mb.pow 2).leadingCoeff.symm))
  subst b'
  have ha := monic_sq_eq h.ma h'.ma (mul_left_cancel₀ X_ne_zero
    (mul_right_cancel₀ (pow_ne_zero _ h.mb.ne_zero) eq))
  subst a'
  refine ⟨rfl,rfl,monic_sq_eq h.mc h'.mc ?_,monic_sq_eq h.md h'.md ?_⟩
  · exact mul_left_cancel₀ (show (1-X : k[X]) ≠ 0 by
      intro he; have h0 := congrArg (Polynomial.eval 0) he; simp at h0)
      (add_left_cancel (h.unit.trans h'.unit.symm))
  · exact mul_left_cancel₀ (X_sub_C_ne_zero _) (h.mid.symm.trans h'.mid)

end Shape
open Real Set Polynomial

section RealForm

variable {t q : ℝ} {a b c d : ℝ[X]}

theorem Form.bounds (h : Form t q a b c d) (ht : 1-t ≠ 0) (hq : 0 < q) :
    t ∈ Ioo (0:ℝ) 1 := by
  constructor
  · by_contra! hh
    have hpos : 0 < q * (1-t) * (q * b.eval 0 ^ 2) :=
      mul_pos (mul_pos hq (by linarith)) (mul_pos hq (sq_pos_of_ne_zero h.b0))
    rw [← h.slope] at hpos
    exact hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg hh (sq_nonneg _))
  · by_contra! hh
    have hneg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq (lt_of_le_of_ne (sub_nonpos.mpr hh) ht))
      (mul_pos hq (sq_pos_of_ne_zero h.b0))
    rw [← h.slope] at hneg
    exact hneg.not_ge (mul_nonneg (by linarith) (sq_nonneg _))

theorem Form.bne (h : Form t q a b c d) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    b.eval x ≠ 0 := by
  intro hz
  have hu := congrArg (Polynomial.eval x) h.unit
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_sub,eval_one,eval_C,hz] at hu
  have h0 : x * a.eval x ^ 2 = 0 := by
    nlinarith [mul_nonneg hx.1 (sq_nonneg (a.eval x)),
      mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (c.eval x))]
  obtain ⟨u,v,he⟩ := h.cp
  have he' := congrArg (Polynomial.eval x) he
  simp [hz,h0] at he'

def ratioMap (q : ℝ) (a b : ℝ[X]) (x : ℝ) :=
  (X*a^2).eval x / (C q*b^2).eval x

theorem Form.ratio_stretch (h : Form t q a b c d) (ht : t ∈ Ioo (0:ℝ) 1) (hq : 0 < q) :
    stretch t (1-t) q (ratioMap q a b) := by
  let P := X*a^2
  let T := C q*b^2
  have hn (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) : T.eval x ≠ 0 := by
    simp [T,hq.ne',h.bne ⟨hx.1,hx.2.trans ht.2.le⟩]
  refine ⟨P.continuous.continuousOn.div T.continuous.continuousOn hn,?_⟩
  intro x hx
  have hne := hn x (Ioo_subset_Icc_self hx)
  refine ⟨_,(P.hasDerivAt x).div (T.hasDerivAt x) hne,?_⟩
  have he : ode t q P T := h.dif
  unfold ode wr at he
  have he' := congrArg (Polynomial.eval x) he
  simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_one,eval_C] at he'
  change (((derivative P).eval x * T.eval x - P.eval x * (derivative T).eval x) /
    (T.eval x) ^ 2) ^ 2 * cubic t x = q * cubic (1-t) (P.eval x / T.eval x)
  unfold cubic
  field_simp
  linear_combination he'

def stops (t : ℝ) (a d : ℝ[X]) := ((a*d).roots.toFinset).filter (fun x => x ∈ Ioo (0:ℝ) t)

theorem Form.period (h : Form t q a b c d) (ht : t ∈ Ioo (0:ℝ) 1) (hq : 0 < q) :
    √q * GaussianCounterexample.period t =
      ((stops t a d).card + 1 : ℝ) * GaussianCounterexample.period (1-t) := by
  let H := ratioMap q a b
  have hs : 1 - t ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have he (x : ℝ) : x * a.eval x ^ 2 - (1-t) * (q * b.eval x ^ 2) =
      (x-t) * d.eval x ^ 2 := by
    simpa only [eval_sub,eval_mul,eval_X,eval_pow,eval_C] using congrArg (Polynomial.eval x) h.mid
  have hh (x : ℝ) : H x = (x * a.eval x ^ 2) / (q * b.eval x ^ 2) := by
    simp [H,ratioMap]
  have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) : 0 < q * b.eval x ^ 2 :=
    mul_pos hq (sq_pos_of_ne_zero (h.bne ⟨hx.1,hx.2.trans ht.2.le⟩))
  have hm (x : ℝ) : x ∈ stops t a d ↔ (a.eval x = 0 ∨ d.eval x = 0) ∧ x ∈ Ioo (0:ℝ) t := by
    simp only [stops, Finset.mem_filter, Multiset.mem_toFinset,
      mem_roots (mul_ne_zero h.ma.ne_zero h.md.ne_zero), IsRoot.def,eval_mul,mul_eq_zero]
  apply total_stretch ht hs hq (h.ratio_stretch ht hq)
  · simp [ratioMap]
  · change H t = _
    rw [hh,div_eq_iff (hb t ⟨ht.1.le,le_rfl⟩).ne']
    simpa only [sub_self,zero_mul,sub_eq_zero] using he t
  · intro x hx
    obtain ⟨ha,hx⟩ := (hm x).mp hx
    refine ⟨hx,?_⟩
    change H x = 0 ∨ H x = _
    rw [hh]
    rcases ha with ha|hd
    · left; simp [ha]
    right
    rw [div_eq_iff (hb x (Ioo_subset_Icc_self hx)).ne']
    simpa [hd,sub_eq_zero] using he x
  · intro x hx hn
    have ha : a.eval x ≠ 0 := fun hz => hn ((hm x).mpr ⟨.inl hz,hx⟩)
    have hd : d.eval x ≠ 0 := fun hz => hn ((hm x).mpr ⟨.inr hz,hx⟩)
    have hbx := hb x (Ioo_subset_Icc_self hx)
    change H x ∈ Ioo (0:ℝ) (1-t)
    rw [hh]
    refine ⟨div_pos (mul_pos hx.1 (sq_pos_of_ne_zero ha)) hbx,(div_lt_iff₀ hbx).mpr ?_⟩
    exact sub_neg.mp ((he x).trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hx.2)
      (sq_pos_of_ne_zero hd)))

end RealForm
open Real Set Polynomial
open scoped ComplexConjugate

theorem Form.first {k : Type} [Field k] [CharZero k] {t q : k} {a b c d : k[X]}
    (h : Form t q a b c d) : c.eval 0 ^ 2 = q * b.eval 0 ^ 2 := by
  simpa using congrArg (Polynomial.eval 0) h.unit

theorem conj_fixed_poly (p : ℂ[X]) (h : p.map (starRingEnd ℂ) = p) :
    ∃ q : ℝ[X], q.map Complex.ofRealHom = p := by
  change p ∈ (mapRingHom Complex.ofRealHom).range
  apply (mem_map_range Complex.ofRealHom).mpr
  intro n
  have he := congrArg (fun P : ℂ[X] => P.coeff n) h
  change (p.map (starRingEnd ℂ)).coeff n = _ at he
  rw [coeff_map] at he
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp he
  exact ⟨r,hr.symm⟩

theorem form_real {t q : ℝ} (ht : 1-t ≠ 0) (hq : q ≠ 0)
    {a b c d : ℂ[X]} (h : Form (t : ℂ) (q : ℂ) a b c d) :
    ∃ A B C D : ℝ[X], Form t q A B C D := by
  have hc := (form_map (starRingEnd ℂ)).mpr h
  rw [Complex.conj_ofReal,Complex.conj_ofReal] at hc
  obtain ⟨ha,hb,hcc,hd⟩ := form_unique (by exact_mod_cast ht) (by exact_mod_cast hq) hc h
  obtain ⟨A,rfl⟩ := conj_fixed_poly a ha
  obtain ⟨B,rfl⟩ := conj_fixed_poly b hb
  obtain ⟨C,rfl⟩ := conj_fixed_poly c hcc
  obtain ⟨D,rfl⟩ := conj_fixed_poly d hd
  exact ⟨A,B,C,D,(form_map Complex.ofRealHom).mp h⟩

def forms (t q : ℝ) : Prop := ∃ a b c d : ℝ[X], Form t q a b c d

theorem forms_map {t q r : ℝ} (ht : 1-t ≠ 0) (hq : q ≠ 0) (h : forms t q)
    (σ : ℝ →+* ℂ) (he : σ t = r) (hp : σ q = q) : forms r q := by
  obtain ⟨a,b,c,d,h⟩ := h
  have hh := (form_map σ).mpr h
  have hr : (1:ℝ)-r ≠ 0 := by
    intro h0
    apply ht
    apply σ.injective
    rw [map_sub,map_one,he,map_zero]
    exact_mod_cast h0
  rw [he,hp] at hh
  exact form_real hr hq hh

theorem period_eq_unique {t r q : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1)
    (hq : 0 < q) (htq : √q * period t = period (1-t))
    (hrq : √q * period r = period (1-r)) : t = r := by
  have hs : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hk : 1-r ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rcases lt_trichotomy t r with h|h|h
  · have he := mul_lt_mul_of_pos_left (period_strict ht hr h) (Real.sqrt_pos.mpr hq)
    rw [htq,hrq] at he
    exact (he.not_ge (period_strict hk hs (by linarith)).le).elim
  · exact h
  · have he := mul_lt_mul_of_pos_left (period_strict hr ht h) (Real.sqrt_pos.mpr hq)
    rw [htq,hrq] at he
    exact (he.not_ge (period_strict hs hk (by linarith)).le).elim

theorem period_prime {t : ℝ} {p : ℕ} (hp : p.Prime) (ht : t ∈ Ioo (0:ℝ) 1)
    (h1 : forms t p) (h2 : forms (1-t) p) :
    √(p:ℝ) * period t = period (1-t) ∨ √(p:ℝ) * period (1-t) = period t := by
  obtain ⟨a,b,c,d,h⟩ := h1
  obtain ⟨A,B,C,D,g⟩ := h2
  have hq : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hs : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let m := (stops t a d).card + 1
  let n := (stops (1-t) A D).card + 1
  have hm : √(p:ℝ) * period t = m * period (1-t) := by simpa [m] using h.period ht hq
  have hn : √(p:ℝ) * period (1-t) = n * period t := by simpa [n] using g.period hs hq
  have he : (p:ℝ) = (m:ℝ)*n := by
    apply mul_right_cancel₀ (period_pos ht).ne'
    linear_combination (√(p:ℝ)) * hm + (m:ℝ) * hn - period t * Real.sq_sqrt hq.le
  have he' : p = m*n := by exact_mod_cast he
  rcases hp.eq_one_or_self_of_dvd m ⟨n,he'⟩ with h|h
  · left; simpa [h] using hm
  · right
    have : n = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one]; rw [h] at he'; exact he'.symm)
    simpa [this] using hn

theorem conjugate_t {t : ℝ} {p : ℕ} (hp : p.Prime) (ht : t ∈ Ioo (0:ℝ) 1)
    (h1 : forms t p) (h2 : forms (1-t) p)
    (htq : √(p:ℝ) * period t = period (1-t))
    (σ : ℝ →+* ℂ) {r : ℝ} (he : σ t = r) : r = t ∨ r = 1-t := by
  have hq : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hm : σ (p : ℝ) = ((p : ℝ) : ℂ) := by simp
  have hr0 : 1-r ≠ 0 := by
    intro h
    apply (sub_pos.mpr ht.2).ne'
    apply σ.injective
    rw [map_sub,map_one,he,map_zero]
    exact_mod_cast h
  have h1' := forms_map (sub_pos.mpr ht.2).ne' hq.ne' h1 σ he hm
  have h2' := forms_map (by linarith [ht.1]) hq.ne' h2 σ
    (show σ (1-t) = ((1-r : ℝ) : ℂ) by rw [map_sub,map_one,he]; simp) hm
  have hr : r ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨_,_,_,_,h⟩ := h1'
    exact h.bounds hr0 hq
  rcases period_prime hp hr h1' h2' with h|h
  · exact .inl (period_eq_unique hr ht hq h htq)
  · have hr' : 1-r ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hr.2],by linarith [hr.1]⟩
    have hh := period_eq_unique hr' ht hq (by simpa using h) htq
    right; linarith

theorem form_coeff_zero {t r : ℝ} {p : ℕ} (hp : p.Prime) (hr : r ∈ Ioo (0:ℝ) 1)
    {a b c d A B C D : ℝ[X]} (h : Form t p a b c d) (g : Form r p A B C D)
    (σ : ℝ →+* ℂ) (he : σ t = r) :
    σ (b.eval 0) = B.eval 0 ∧ σ (c.eval 0) = C.eval 0 := by
  have h' := (form_map σ).mpr h
  have g' := (form_map Complex.ofRealHom).mpr g
  rw [he,map_natCast] at h'
  rw [map_natCast] at g'
  have hne : 1 - (r : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hr.2).ne'
  have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨_,hb,hc,_⟩ := form_unique hne hn h' g'
  rw [← eval_zero_map σ b, ← eval_zero_map σ c,hb,hc,eval_zero_map,eval_zero_map]
  exact ⟨rfl,rfl⟩

theorem rigid_from_forms {t : ℝ} {p k : ℕ} (hp : p.Prime) (hk : p+1 = 4*k)
    (ht : t ∈ Ioo (0:ℝ) 1) {a b c d A B C D : ℝ[X]}
    (h : Form t p a b c d) (g : Form (1-t) p A B C D)
    (htq : √(p:ℝ) * period (1-t) = period t)
    (hb : b.eval 0 < 0) (hB : 0 < B.eval 0) (hc : c.eval 0 < 0) (hC : C.eval 0 < 0)
    (h4 : t ^ p = (1-t) * c.eval 0 ^ 4) :
    ∃ v u : ℝ, v ^ 4 + p * u ^ 2 = 64 ∧ rigid u v := by
  let v := 4 * t ^ k / c.eval 0
  let u := 8 * (1-2*t) * b.eval 0 / c.eval 0
  have hn := hc.ne
  have hv : v ^ 4 = 256 * t * (1-t) := by
    unfold v
    rw [div_pow,mul_pow,← pow_mul,mul_comm k,← hk,pow_succ t p,h4]
    field_simp
    ring
  have hu : p * u ^ 2 = 64 * (1-2*t)^2 := by
    unfold u
    field_simp
    linear_combination -64 * (1-2*t)^2 * h.first
  refine ⟨v,u,by rw [hv,hu]; ring,?_⟩
  have hs : 1-t ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hq : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsign : B.eval 0 / C.eval 0 = -(b.eval 0 / c.eval 0) := by
    have hsq : (B.eval 0 * c.eval 0)^2 = (b.eval 0 * C.eval 0)^2 := by
      rw [mul_pow,mul_pow,h.first,g.first]; ring
    rw [← neg_div, div_eq_div_iff hC.ne hc.ne]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he|he
    · linarith [mul_neg_of_pos_of_neg hB hc,mul_pos_of_neg_of_neg hb hC]
    rw [neg_mul]
    exact he
  intro σ w hw
  have hrq : (σ (c.eval 0 / b.eval 0))^2 = (↑(√(p:ℝ)) : ℂ)^2 := by
    rw [← map_pow,div_pow,h.first,mul_div_cancel_right₀ _ (pow_ne_zero 2 hb.ne),
      ← Complex.ofReal_pow,Real.sq_sqrt hq.le,map_natCast,Complex.ofReal_natCast]
  obtain ⟨z,hz⟩ : ∃ z : ℝ, σ (c.eval 0 / b.eval 0) = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrq with hh|hh
    · exact ⟨_,hh⟩
    exact ⟨-√(p:ℝ),by rw [Complex.ofReal_neg,hh]⟩
  have he : σ t = (↑((1-w*z/8)/2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,
      Complex.ofReal_mul,← hw,← hz,Complex.ofReal_ofNat,Complex.ofReal_ofNat]
    have hev : t = (1-u*(c.eval 0/b.eval 0)/8)/2 := by
      unfold u
      field_simp [hb.ne]
      ring
    calc
      σ t = σ ((1-u*(c.eval 0 / b.eval 0)/8)/2) := congrArg σ hev
      _ = _ := by simp only [map_div₀,map_sub,map_one,map_mul,map_ofNat]
  let r := (1-w*z/8)/2
  have hrt := conjugate_t hp hs ⟨_,_,_,_,g⟩
    (by rw [sub_sub_cancel]; exact ⟨_,_,_,_,h⟩)
    (by simpa using htq) σ (r := 1-r) (by rw [map_sub,map_one,he]; simp [r])
  have hor : σ t = (t:ℂ) ∨ σ t = ((1-t:ℝ):ℂ) := by
    change σ t = (r:ℂ) at he
    rcases hrt with hrt|hrt
    · left; rwa [show r = t by linarith] at he
    · right; rwa [show r = 1-t by linarith] at he
  rcases hor with he|he
  · obtain ⟨hb0,hc0⟩ := form_coeff_zero hp ht h h σ he
    simp only [u,v,map_div₀,map_mul,map_sub,map_pow,map_one,map_ofNat,hb0,hc0,he,
      Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,
      Complex.ofReal_one,Complex.ofReal_ofNat,and_self]
  obtain ⟨hb0,hc0⟩ := form_coeff_zero hp hs h g σ he
  constructor
  · have huu : 8 * (1-2*(1-t)) * B.eval 0 / C.eval 0 = u := by
      rw [mul_div_assoc,hsign]
      unfold u
      ring
    rw [show σ u = (↑(8 * (1-2*(1-t)) * B.eval 0 / C.eval 0 : ℝ) : ℂ) by
      unfold u
      simp only [map_div₀,map_mul,map_sub,map_one,map_ofNat,he,hb0,hc0]
      push_cast; rfl,huu]
  let V := 4*(1-t)^k/C.eval 0
  have heV : σ v = V := by
    unfold v V
    simp only [map_div₀,map_mul,map_pow,map_ofNat,he,hc0]
    push_cast; rfl
  have hpow : V ^ 4 = v ^ 4 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,← heV,← map_pow,hv,map_mul,map_mul,map_sub,map_one,map_ofNat,he]
    push_cast
    ring
  have hvn : v < 0 := div_neg_of_pos_of_neg (by have := ht.1; positivity) hc
  have hVn : V < 0 := div_neg_of_pos_of_neg (by have := hs.1; positivity) hC
  have hsq : V ^ 2 = v ^ 2 := by nlinarith [sq_nonneg V,sq_nonneg v]
  have hEq : V = v := by nlinarith
  rw [heV,hEq]
open Real Set Filter
open scoped Topology

section Maximum
variable {m : ℕ}

def limitVal (t : ℝ) := √(t * (1-t))

def mob (t a x : ℝ) := (x-a)/(1-t*a*x)

def wave (t : ℝ) (r : Fin m → ℝ) (x : ℝ) :=
  t*x * ∏ i, t * mob t (r i) x ^ 2

def box (r : Fin m → ℝ) : Prop := ∀ i, r i ∈ Icc (0:ℝ) 1

def feasible (t : ℝ) (r : Fin m → ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, wave t r x ≤ limitVal t

def extremal (t : ℝ) (r : Fin m → ℝ) : Prop :=
  feasible t r ∧ ∀ s : Fin m → ℝ, box s → ∃ x ∈ Icc (0:ℝ) 1, limitVal t ≤ wave t s x

theorem mob_pos {t a x : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) : 0 < 1-t*a*x := by
  have h1 : t*a ≤ t := mul_le_of_le_one_right ht.1.le ha.2
  have h2 : t*a*x ≤ t*a := mul_le_of_le_one_right (mul_nonneg ht.1.le ha.1) hx.2
  linarith [ht.2]

theorem wave_cont {Y : Type} [TopologicalSpace Y] {y : Y} {t : Y → ℝ}
    {r : Y → Fin m → ℝ} {x : Y → ℝ}
    (ct : ContinuousAt t y) (cr : ContinuousAt r y) (cx : ContinuousAt x y)
    (ht : t y ∈ Ioo (0:ℝ) 1) (hr : box (r y)) (hx : x y ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fun z => wave (t z) (r z) (x z)) y := by
  apply (ct.mul cx).mul
  refine tendsto_finsetProd _ (f := fun i z => t z * mob (t z) (r z i) (x z) ^ 2) ?_
  intro i _
  have hi := (continuous_apply i).continuousAt.comp cr
  exact ct.mul (((cx.sub hi).div (continuousAt_const.sub ((ct.mul hi).mul cx))
    (mob_pos ht (hr i) hx).ne').pow 2)

theorem max_exists (m : ℕ) :
    ∃ (t : ℝ) (r : Fin m → ℝ), t ∈ Ioo (0:ℝ) 1 ∧ box r ∧ extremal t r := by
  let K : Set (ℝ × (Fin m → ℝ)) := Icc (1/2) 1 ×ˢ Icc 0 1
  let P (y : ℝ × (Fin m → ℝ)) (x : ℝ) :=
    y.1*x * ∏ i, y.1 * (x-y.2 i)^2 ≤ limitVal y.1 * ∏ i, (1-y.1*y.2 i*x)^2
  let S := K ∩ ⋂ x ∈ Icc (0:ℝ) 1, {y | P y x}
  have hS : IsCompact S := by
    apply (isCompact_Icc.prod isCompact_Icc).inter_right
    exact isClosed_biInter fun x _ => isClosed_le (by fun_prop) (by unfold limitVal; fun_prop)
  have hiff {y : ℝ × (Fin m → ℝ)} (hy : y ∈ K) (h : y.1 < 1) :
      y ∈ S ↔ feasible y.1 y.2 := by
    have ht : y.1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hy.1.1],h⟩
    have hr : box y.2 := fun i => ⟨hy.2.1 i,hy.2.2 i⟩
    simp only [S,mem_inter_iff,hy,true_and,mem_iInter,mem_ofPred_eq,P,feasible]
    refine forall_congr' (fun x => forall_congr' fun hx => ?_)
    have hden := Finset.prod_pos (s := Finset.univ) (fun i _ => sq_pos_of_pos (mob_pos ht (hr i) hx))
    simp only [wave,mob,div_pow,← mul_div_assoc,Finset.prod_div_distrib,
      div_le_iff₀ hden]
  have hne : S.Nonempty := by
    have h0 : ((1/2:ℝ),(0:Fin m → ℝ)) ∈ K := ⟨⟨le_rfl,by norm_num⟩,le_rfl,zero_le_one⟩
    refine ⟨_,(hiff h0 (by norm_num)).mpr ?_⟩
    intro x hx
    have hs : limitVal (1/2) = 1/2 := by norm_num [limitVal, Real.sqrt_eq_iff_mul_self_eq]
    rw [hs]
    change (1/2:ℝ)*x * (∏ i : Fin m, (1/2:ℝ) * mob (1/2) ((0 : Fin m → ℝ) i) x ^ 2) ≤ 1/2
    refine le_trans (mul_le_of_le_one_right (by have := hx.1; positivity) ?_) ?_
    swap
    · exact mul_le_of_le_one_right (by norm_num) hx.2
    apply Finset.prod_le_one
    · intro i _
      positivity
    intro i _
    simp only [Pi.zero_apply,mob,sub_zero,mul_zero,zero_mul,div_one]
    nlinarith [hx.1,hx.2]
  obtain ⟨⟨t,r⟩,htr,hmax⟩ := hS.exists_isMaxOn hne continuous_fst.continuousOn
  have hk : (t,r) ∈ K := htr.1
  have hr : box r := fun i => ⟨hk.2.1 i,hk.2.2 i⟩
  have ht : t ∈ Ioo (0:ℝ) 1 := by
    have ht' : (1/2:ℝ) ≤ t := hk.1.1
    refine ⟨by linarith,lt_of_le_of_ne hk.1.2 ?_⟩
    intro he
    change t = 1 at he
    obtain ⟨x,hx,hxn⟩ := (Set.Ioo_infinite (show (0:ℝ) < 1 by norm_num)).exists_notMem_finite
      (Set.finite_range r)
    have hpos : 0 < ∏ i, (x-r i)^2 := Finset.prod_pos fun i _ =>
      sq_pos_of_ne_zero (sub_ne_zero.mpr (fun hh => hxn ⟨i,hh.symm⟩))
    have hp : P (t,r) x := mem_iInter₂.mp htr.2 x (Ioo_subset_Icc_self hx)
    simp [P,he,limitVal] at hp
    exact (mul_pos hx.1 hpos).not_ge hp
  refine ⟨t,r,ht,hr,(hiff hk ht.2).mp htr,?_⟩
  intro s hs
  by_contra! hsl
  have hnh : ∀ᶠ u in 𝓝 t, ∀ x ∈ Icc (0:ℝ) 1, wave u s x < limitVal u := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have hcon : ContinuousAt (fun z : ℝ × ℝ => wave z.1 s z.2) (t,x) :=
      wave_cont continuousAt_fst continuousAt_const continuousAt_snd ht hs hx
    exact hcon.eventually_lt (show ContinuousAt (fun z : ℝ × ℝ => limitVal z.1) (t,x) by
      unfold limitVal; fun_prop) (hsl x hx)
  have hnu : ∀ᶠ u in 𝓝[>] t, u < 1 := (eventually_lt_nhds ht.2).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,hl,hr'⟩ := ((hnh.filter_mono nhdsWithin_le_nhds).and
    ((eventually_mem_nhdsWithin).and hnu)).exists
  have huk : (u,s) ∈ K := ⟨⟨le_trans hk.1.1 (le_of_lt hl),le_of_lt hr'⟩,
    (fun i => (hs i).1),(fun i => (hs i).2)⟩
  exact (show t < u from hl).not_ge (hmax ((hiff huk hr').mpr (fun x hx => (hu x hx).le)))

variable {t : ℝ} {r : Fin m → ℝ}

theorem limit_pos (ht : t ∈ Ioo (0:ℝ) 1) : 0 < limitVal t :=
  Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))

theorem perturb (ht : t ∈ Ioo (0:ℝ) 1) (hr : box r) (h : extremal t r)
    (R : ℝ → Fin m → ℝ) (hc : Continuous R) (h0 : R 0 = r)
    (hb : ∀ᶠ e in 𝓝[>] (0:ℝ), box (R e))
    (hi : ∀ x ∈ Icc (0:ℝ) 1, wave t r x = limitVal t →
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0, x), 0 < z.1 → box (R z.1) → z.2 ∈ Icc (0:ℝ) 1 →
        wave t (R z.1) z.2 < limitVal t) : False := by
  have he : ∀ᶠ e in 𝓝 (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, 0 < e → box (R e) →
      x ∈ Icc (0:ℝ) 1 → wave t (R e) x < limitVal t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    rcases (h.1 x hx).eq_or_lt with hh|hh
    · exact hi x hx hh
    have hcont : ContinuousAt (fun z : ℝ × ℝ => wave t (R z.1) z.2) (0,x) :=
      wave_cont continuousAt_const (hc.comp continuous_fst).continuousAt continuousAt_snd ht
        (by simpa [h0]) hx
    have hlt : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,x), wave t (R z.1) z.2 < limitVal t :=
      hcont.eventually_lt continuousAt_const (by simpa [h0] using hh)
    exact hlt.mono fun z hz _ _ _ => hz
  obtain ⟨e,hbe,he0,he'⟩ := (hb.and (eventually_mem_nhdsWithin.and
    (he.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨x,hx,hxx⟩ := h.2 _ hbe
  exact hxx.not_gt (he' x hx he0 hbe hx)

theorem wave_drop {s : Fin m → ℝ} {x : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (h : feasible t r) (hx : x ∈ Icc (0:ℝ) 1) (T : Finset (Fin m))
    (he : ∀ i ∉ T, s i = r i)
    (hl : (∏ i ∈ T, t * mob t (s i) x ^ 2) < ∏ i ∈ T, t * mob t (r i) x ^ 2) :
    wave t s x < limitVal t := by
  have hs := h x hx
  unfold wave at hs ⊢
  rw [← Finset.prod_mul_prod_compl T] at hs ⊢
  have eq : (∏ i ∈ Tᶜ, t * mob t (s i) x ^ 2) = ∏ i ∈ Tᶜ, t * mob t (r i) x ^ 2 :=
    Finset.prod_congr rfl fun i hi => by rw [he i (Finset.mem_compl.mp hi)]
  rw [eq, mul_left_comm] 
  rw [mul_left_comm] at hs
  let Z := t*x * ∏ i ∈ Tᶜ, t * mob t (r i) x ^ 2
  have hn : 0 ≤ Z := mul_nonneg (mul_nonneg ht.1.le hx.1)
    (Finset.prod_nonneg fun _ _ => mul_nonneg ht.1.le (sq_nonneg _))
  rw [mul_comm (∏ i ∈ T, t * mob t (s i) x ^ 2)]
  rw [mul_comm (∏ i ∈ T, t * mob t (r i) x ^ 2)] at hs
  rcases hn.eq_or_lt with hz|hp
  · change Z * _ < _
    rw [← hz,zero_mul]
    exact limit_pos ht
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hl hp) hs

theorem mob_mono {a b x : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) (hab : a < b) :
    mob t b x < mob t a x := by
  rw [mob,mob, div_lt_div_iff₀ (mob_pos ht hb hx) (mob_pos ht ha hx)]
  nlinarith [mul_pos (sub_pos.mpr hab) (mob_pos ht hx hx)]

theorem no_peak_at (ht : t ∈ Ioo (0:ℝ) 1) (i : Fin m) :
    wave t r (r i) ≠ limitVal t := by
  have hz : (∏ j, t * mob t (r j) (r i) ^ 2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mob])
  rw [wave,hz,mul_zero]
  exact (limit_pos ht).ne

theorem single_peaks (ht : t ∈ Ioo (0:ℝ) 1) (hr : box r) (h : extremal t r) (i : Fin m) :
    (∃ x ∈ Ioo 0 (r i), wave t r x = limitVal t) ∧
    (∃ x ∈ Ioc (r i) 1, wave t r x = limitVal t) := by
  have h0 : wave t r 0 ≠ limitVal t := by rw [wave,mul_zero,zero_mul]; exact (limit_pos ht).ne
  obtain ⟨y,hy,hy'⟩ := h.2 r hr
  have hye := le_antisymm (h.1 y hy) hy'
  have hupdate (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : box (Function.update r i a) := by
    intro j
    by_cases hj : j = i
    · simpa [hj] using ha
    simpa [Function.update_of_ne hj] using hr j
  have hdrop (a x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hl : mob t a x ^ 2 < mob t (r i) x ^ 2) :
      wave t (Function.update r i a) x < limitVal t := by
    apply wave_drop ht h.1 hx {i}
    · intro j hj; exact Function.update_of_ne (by simpa using hj) _ _
    · simpa using mul_lt_mul_of_pos_left hl ht.1
  constructor
  · by_contra hn
    have hright (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (he : wave t r x = limitVal t) : r i < x := by
      have hx0 : x ≠ 0 := fun hz => h0 (hz ▸ he)
      have hxi : x ≠ r i := fun hz => no_peak_at ht i (hz ▸ he)
      exact lt_of_not_ge fun hx' => hn ⟨x,⟨lt_of_le_of_ne hx.1 hx0.symm,
        lt_of_le_of_ne hx' hxi⟩,he⟩
    have hi := (hright y hy hye).trans_le hy.2
    apply perturb ht hr h (fun e => Function.update r i (r i + e))
    · apply continuous_pi
      intro j
      by_cases he : j = i <;> simp [he,Function.update_of_ne] <;> fun_prop
    · simp
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < 1-r i by linarith)] with e hmem
      obtain ⟨he,hel⟩ := hmem
      exact hupdate _ ⟨add_nonneg (hr i).1 (le_of_lt he),by linarith [show e < 1-r i from hel]⟩
    · intro x hx he
      have hg : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,x), r i + z.1 < z.2 :=
        (continuousAt_const.add continuousAt_fst).eventually_lt continuousAt_snd (by simpa using hright x hx he)
      filter_upwards [hg] with z hz
      intro he' hb hz'
      have ha : r i + z.1 ∈ Icc (0:ℝ) 1 := by simpa using hb i
      have hp := mob_mono ht (hr i) ha hz' (by linarith)
      exact hdrop _ _ hz' (pow_lt_pow_left₀ hp
        (div_nonneg (sub_nonneg.mpr hz.le) (mob_pos ht ha hz').le) (by decide))
  · by_contra hn
    have hleft (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (he : wave t r x = limitVal t) : x < r i := by
      have hxi : x ≠ r i := fun hz => no_peak_at ht i (hz ▸ he)
      exact lt_of_not_ge fun hx' => hn ⟨x,⟨lt_of_le_of_ne hx' hxi.symm,hx.2⟩,he⟩
    have hi := hy.1.trans_lt (hleft y hy hye)
    apply perturb ht hr h (fun e => Function.update r i (r i - e))
    · apply continuous_pi
      intro j
      by_cases he : j = i <;> simp [he,Function.update_of_ne] <;> fun_prop
    · simp
    · filter_upwards [Ioo_mem_nhdsGT hi] with e hmem
      obtain ⟨he,hel⟩ := hmem
      exact hupdate _ ⟨sub_nonneg.mpr (le_of_lt hel),
        (sub_le_self _ (le_of_lt he)).trans (hr i).2⟩
    · intro x hx he
      have hg : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,x), z.2 < r i - z.1 :=
        continuousAt_snd.eventually_lt (continuousAt_const.sub continuousAt_fst) (by simpa using hleft x hx he)
      filter_upwards [hg] with z hz
      intro he' hb hz'
      have ha : r i - z.1 ∈ Icc (0:ℝ) 1 := by simpa using hb i
      have hp := mob_mono ht ha (hr i) hz' (by linarith)
      have hn' : mob t (r i - z.1) z.2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.le) (mob_pos ht ha hz').le
      apply hdrop _ _ hz'
      nlinarith

theorem pair_drop {a b x e : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (ha' : a-e ∈ Icc (0:ℝ) 1) (hb' : b+e ∈ Icc (0:ℝ) 1)
    (he : 0 < e) (hab : a ≤ b) (hx' : x < a-e ∨ b+e < x) :
    t * mob t (a-e) x ^ 2 * (t * mob t (b+e) x ^ 2) <
    t * mob t a x ^ 2 * (t * mob t b x ^ 2) := by
  have hh : mob t (a-e) x * mob t (b+e) x < mob t a x * mob t b x := by
    unfold mob
    rw [div_mul_div_comm,div_mul_div_comm,
      div_lt_div_iff₀ (mul_pos (mob_pos ht ha' hx) (mob_pos ht hb' hx))
        (mul_pos (mob_pos ht ha hx) (mob_pos ht hb hx))]
    have hs : 0 < 1+t*x^2-t*(a+b)*x := by
      have hf : 0 < 1-t+t*(x-1)^2 := add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2)
        (mul_nonneg ht.1.le (sq_nonneg _))
      nlinarith [mul_nonneg (mul_nonneg ht.1.le hx.1) (by linarith [ha.2,hb.2] : 0 ≤ 2-(a+b))]
    have hn := mul_pos (mul_pos (mul_pos he (show 0 < b-a+e by linarith)) (mob_pos ht hx hx)) hs
    linarith only [hn]
  have hn : 0 ≤ mob t (a-e) x * mob t (b+e) x := by
    unfold mob
    rw [div_mul_div_comm]
    apply div_nonneg _ (mul_pos (mob_pos ht ha' hx) (mob_pos ht hb' hx)).le
    rcases hx' with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    exact mul_nonneg (by linarith) (by linarith)
  have hsq := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hh hn (by decide : 2 ≠ 0))
    (sq_pos_of_pos ht.1)
  linarith only [hsq]

theorem pair_peak (ht : t ∈ Ioo (0:ℝ) 1) (hr : box r) (h : extremal t r)
    {i j : Fin m} (hij : i ≠ j) (hle : r i ≤ r j) :
    ∃ x ∈ Ioo (r i) (r j), wave t r x = limitVal t := by
  by_contra hn
  obtain ⟨_,⟨ha,hb⟩,_⟩ := (single_peaks ht hr h i).1
  obtain ⟨_,⟨hc,hd⟩,_⟩ := (single_peaks ht hr h j).2
  have hri := ha.trans hb
  have hrj := hc.trans_le hd
  let R (e : ℝ) := Function.update (Function.update r i (r i-e)) j (r j+e)
  have hRi (e : ℝ) : R e i = r i - e := by simp [R,hij]
  have hRj (e : ℝ) : R e j = r j + e := by simp [R]
  have hR (e : ℝ) (k : Fin m) (hi : k ≠ i) (hj : k ≠ j) : R e k = r k := by simp [R,hi,hj]
  apply perturb ht hr h R
  · apply continuous_pi
    intro k
    by_cases hi : k = i
    · simp only [hi,hRi]; fun_prop
    by_cases hj : k = j
    · simp only [hj,hRj]; fun_prop
    simp only [hR _ _ hi hj]; fun_prop
  · simp [R]
  · filter_upwards [Ioo_mem_nhdsGT (lt_min hri (sub_pos.mpr hrj))] with e he
    obtain ⟨he,he1,he2⟩ := (show 0 < e ∧ e < r i ∧ e < 1-r j from ⟨he.1,lt_min_iff.mp he.2⟩)
    intro k
    by_cases hi : k = i
    · rw [hi,hRi]; exact ⟨by linarith,by linarith [(hr i).2]⟩
    by_cases hj : k = j
    · rw [hj,hRj]; exact ⟨by linarith [(hr j).1],by linarith⟩
    rw [hR _ _ hi hj]
    exact hr k
  · intro x hx he
    have hi : x ≠ r i := fun heq => no_peak_at ht i (heq ▸ he)
    have hj : x ≠ r j := fun heq => no_peak_at ht j (heq ▸ he)
    have ho : x < r i ∨ r j < x := by
      by_contra! h'
      exact hn ⟨x,⟨lt_of_le_of_ne h'.1 hi.symm,lt_of_le_of_ne h'.2 hj⟩,he⟩
    have hg : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,x), z.2 < r i - z.1 ∨ r j + z.1 < z.2 := by
      rcases ho with h|h
      · exact (continuousAt_snd.eventually_lt (continuousAt_const.sub continuousAt_fst)
          (show x < r i - (0:ℝ) by simpa using h)).mono fun _ hz => .inl hz
      exact ((continuousAt_const.add continuousAt_fst).eventually_lt continuousAt_snd
        (show r j + (0:ℝ) < x by simpa using h)).mono fun _ hz => .inr hz
    filter_upwards [hg] with z hz
    intro hz0 hbox hzx
    apply wave_drop ht h.1 hzx {i,j}
    · intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
      exact hR _ _ hk.1 hk.2
    · simp only [Finset.prod_insert (show i ∉ ({j} : Finset (Fin m)) by simpa using hij),
        Finset.prod_singleton,hRi,hRj]
      exact pair_drop ht (hr i) (hr j) hzx (by simpa [hRi] using hbox i)
        (by simpa [hRj] using hbox j) hz0 hle hz

end Maximum
open Real Set Filter Polynomial
open scoped Topology

section Peaks
variable {m : ℕ} {t : ℝ} {r : Fin m → ℝ}

structure Peaks (t : ℝ) (r z : Fin m → ℝ) : Prop where
  ht : t ∈ Ioo (0:ℝ) 1
  hr : ∀ i, r i ∈ Ioo (0:ℝ) 1
  hz : ∀ i, z i ∈ Ioo (0:ℝ) 1
  injr : Function.Injective r
  injz : Function.Injective z
  sep : ∀ i j, r i ≠ z j
  small : feasible t r
  edge : wave t r 1 = limitVal t
  high : ∀ i, wave t r (z i) = limitVal t

theorem peaks_exist (hm : 0 < m) : ∃ (t : ℝ) (r z : Fin m → ℝ), Peaks t r z := by
  obtain ⟨t,r,ht,hr,h⟩ := max_exists m
  have hri (i : Fin m) : r i ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨⟨_,⟨ha,hb⟩,_⟩,⟨_,⟨hc,hd⟩,_⟩⟩ := single_peaks ht hr h i
    exact ⟨ha.trans hb,hc.trans_le hd⟩
  have hinj : Function.Injective r := by
    intro i j he
    by_contra hn
    obtain ⟨x,⟨hi,hj⟩,_⟩ := pair_peak ht hr h hn he.le
    linarith
  have hgap (i : Fin m) : ∃ x ∈ Ioo 0 (r i), wave t r x = limitVal t ∧
      ∀ j, r j < r i → r j < x := by
    let T := Finset.univ.filter (fun j => r j < r i)
    by_cases hT : T.Nonempty
    · obtain ⟨k,hk,hk'⟩ := T.exists_max_image r hT
      have hki := (Finset.mem_filter.mp hk).2
      obtain ⟨x,⟨h1,h2⟩,he⟩ := pair_peak ht hr h (ne_of_apply_ne r hki.ne) hki.le
      exact ⟨x,⟨(hri k).1.trans h1,h2⟩,he,fun j hj =>
        (hk' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)).trans_lt h1⟩
    obtain ⟨x,hx,he⟩ := (single_peaks ht hr h i).1
    exact ⟨x,hx,he,fun j hj => (hT ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩).elim⟩
  choose z hz using hgap
  have hzi (i : Fin m) : z i ∈ Ioo (0:ℝ) 1 :=
    ⟨(hz i).1.1,(hz i).1.2.trans (hri i).2⟩
  refine ⟨t,r,z,ht,hri,hzi,hinj,?_,?_,h.1,?_,fun i => (hz i).2.1⟩
  · intro i j he
    apply hinj
    rcases lt_trichotomy (r i) (r j) with hl|hl|hl
    · linarith [(hz j).2.2 i hl,(hz i).1.2]
    · exact hl
    · linarith [(hz i).2.2 j hl,(hz j).1.2]
  · intro i j he
    apply no_peak_at (r := r) ht i
    rw [he]
    exact (hz j).2.1
  · obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image r (Finset.univ_nonempty_iff.mpr
      ⟨⟨0,hm⟩⟩)
    obtain ⟨y,hy,he⟩ := (single_peaks ht hr h i).2
    have hy' : y ∈ Icc (0:ℝ) 1 := ⟨(hr i).1.trans hy.1.le,hy.2⟩
    apply le_antisymm (h.1 _ (by simp))
    rw [← he]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hy.2 ht.1.le) ?_
      (Finset.prod_nonneg fun _ _ => mul_nonneg ht.1.le (sq_nonneg _)) (by simpa using ht.1.le)
    apply Finset.prod_le_prod (fun _ _ => mul_nonneg ht.1.le (sq_nonneg _))
    intro j hj
    have hjy := (hi j hj).trans_lt hy.1
    have hmob : mob t (r j) y ≤ mob t (r j) 1 := by
      unfold mob
      rw [div_le_div_iff₀ (mob_pos ht (hr j) hy') (mob_pos ht (hr j) (by simp))]
      nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (mob_pos ht (hr j) (hr j)).le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hjy.le)
      (mob_pos ht (hr j) hy').le) hmob 2) ht.1.le

def polyOf (r : Fin m → ℝ) : ℝ[X] := ∏ i, (X-C (r i))

theorem polyOf_monic (r : Fin m → ℝ) : (polyOf r).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem polyOf_deg (r : Fin m → ℝ) : (polyOf r).natDegree = m := by
  rw [polyOf, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

theorem polyOf_eval (r : Fin m → ℝ) (x : ℝ) :
    (polyOf r).eval x = ∏ i, (x - r i) := by
  simp [polyOf,eval_prod]

theorem polyOf_zero (r : Fin m → ℝ) (x : ℝ) :
    (polyOf r).eval x = 0 ↔ ∃ i, x = r i := by
  simp [polyOf_eval,Finset.prod_eq_zero_iff,sub_eq_zero]

theorem cp_linear {x y : ℝ} (h : x ≠ y) : IsCoprime (X-C x) (X-C y) :=
  isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))

theorem cp_poly {r z : Fin m → ℝ} (h : ∀ i j, r i ≠ z j) : IsCoprime (polyOf r) (polyOf z) :=
  IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun j _ => cp_linear (h i j)

theorem cp_X {r : Fin m → ℝ} (h : ∀ i, r i ≠ 0) : IsCoprime (polyOf r) X := by
  apply IsCoprime.prod_left
  intro i _
  simpa using cp_linear (h i)

theorem peak_dvd {P : ℝ[X]} {x : ℝ} (he : P.eval x = 0)
    (hmax : IsLocalMax (fun y => P.eval y) x) : (X-C x)^2 ∣ P := by
  have hd := hmax.hasDerivAt_eq_zero (P.hasDerivAt x)
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot x from he)
  have hq : Q.eval x = 0 := by simpa [hQ,derivative_mul] using hd
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot x from hq)
  exact ⟨R,by rw [hQ,hR,sq,mul_assoc]⟩

end Peaks

section Product
variable {m : ℕ} {t : ℝ} {r z : Fin m → ℝ}

def smallPoly (t : ℝ) (r : Fin m → ℝ) := polyOf (fun i => t * r i)
def largePoly (r : Fin m → ℝ) := polyOf (fun i => (r i)⁻¹)
def scale (t : ℝ) (r : Fin m → ℝ) := ∏ i, t * (r i)^2
def multiplier (t : ℝ) (r : Fin m → ℝ) := scale t r * t / limitVal t

theorem scale_pos (ht : 0 < t) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) : 0 < scale t r :=
  Finset.prod_pos fun i _ => mul_pos ht (sq_pos_of_pos (hr i).1)

theorem scale_zero (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    scale t r * (largePoly r).eval 0 = (smallPoly t r).eval 0 := by
  rw [largePoly,smallPoly,polyOf_eval,polyOf_eval,scale,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hi := (hr i).1.ne'
  field_simp
  ring

theorem small_large (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    (smallPoly t r).eval 0 * (largePoly r).eval 0 = t ^ m := by
  rw [largePoly,smallPoly,polyOf_eval,polyOf_eval,← Finset.prod_mul_distrib]
  refine (Finset.prod_congr rfl (g := fun _ : Fin m => t) ?_).trans (by simp)
  intro i _
  have hi := (hr i).1.ne'
  field_simp
  ring

theorem large_ne_zero (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) :
    (largePoly r).eval 0 ≠ 0 := by
  rw [Ne,largePoly,polyOf_zero]
  rintro ⟨i,hi⟩
  exact (inv_pos.mpr (hr i).1).ne hi

theorem wave_eq (ht : t ∈ Ioo (0:ℝ) 1) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    wave t r x * (scale t r * (largePoly r).eval (t*x)^2) =
    t*x * (smallPoly t r).eval (t*x)^2 := by
  rw [largePoly,smallPoly,polyOf_eval,polyOf_eval,wave,scale,mul_assoc,
    ← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hn := (mob_pos ht (Ioo_subset_Icc_self (hr i)) hx).ne'
  have hi := (hr i).1.ne'
  have hh : mob t (r i) x * (r i * (t*x - (r i)⁻¹)) = -(x - r i) := by
    have hu : r i * (t*x - (r i)⁻¹) = -(1-t*r i*x) := by rw [mul_sub, mul_inv_cancel₀ hi]; ring
    rw [hu,mob,mul_neg,div_mul_cancel₀ _ hn]
  have he := congrArg (fun z : ℝ => z^2) hh
  linear_combination t^2 * he

def difference (t q : ℝ) (a b : ℝ[X]) :=
  X*a^2 - C (1-t) * (C q * b^2)

theorem difference_wave (ht : t ∈ Ioo (0:ℝ) 1) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (difference t (multiplier t r) (smallPoly t r) (largePoly r)).eval (t*x) =
    (wave t r x - limitVal t) * (scale t r * (largePoly r).eval (t*x)^2) := by
  have hq : (1-t) * multiplier t r = limitVal t * scale t r := by
    unfold multiplier
    field_simp [(limit_pos ht).ne']
    rw [show limitVal t ^ 2 = t * (1-t) from Real.sq_sqrt (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le))]
    ring
  simp only [difference,eval_sub,eval_mul,eval_X,eval_pow,eval_C]
  linear_combination -wave_eq ht hr hx - (largePoly r).eval (t*x)^2 * hq

theorem Peaks.diff_le (h : Peaks t r z) {x : ℝ} (hx : x ∈ Icc (0:ℝ) t) :
    (difference t (multiplier t r) (smallPoly t r) (largePoly r)).eval x ≤ 0 := by
  have hi : x/t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hx.1 h.ht.1.le,(div_le_one h.ht.1).mpr hx.2⟩
  have he := difference_wave h.ht h.hr hi
  rw [mul_div_cancel₀ _ h.ht.1.ne'] at he
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.small _ hi))
    (mul_nonneg (scale_pos h.ht.1 h.hr).le (sq_nonneg _))

set_option maxHeartbeats 800000 in
theorem Peaks.diff_dvd (h : Peaks t r z) :
    (X-C t) * smallPoly t z ^ 2 ∣ difference t (multiplier t r) (smallPoly t r) (largePoly r) := by
  have hc : IsCoprime (X-C t) (smallPoly t z) := by
    unfold smallPoly polyOf
    apply IsCoprime.prod_right
    intro i _
    exact cp_linear (mul_lt_of_lt_one_right h.ht.1 (h.hz i).2).ne'
  apply (hc.pow_right (n := 2)).mul_dvd
  · apply dvd_iff_isRoot.mpr
    have he := difference_wave h.ht h.hr (show (1:ℝ) ∈ Icc 0 1 by simp)
    simpa [IsRoot.def,h.edge] using he
  rw [smallPoly,polyOf,← Finset.prod_pow]
  apply Fintype.prod_dvd_of_coprime
  · intro i j hij
    exact (cp_linear (mul_right_injective₀ h.ht.1.ne' |>.ne (h.injz.ne hij))).pow
  intro i
  have he := difference_wave h.ht h.hr (Ioo_subset_Icc_self (h.hz i))
  rw [h.high i,sub_self,zero_mul] at he
  apply peak_dvd he
  have hmem : t*z i ∈ Ioo (0:ℝ) t :=
    ⟨mul_pos h.ht.1 (h.hz i).1,mul_lt_of_lt_one_right h.ht.1 (h.hz i).2⟩
  filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with y hy
  exact (h.diff_le (Ioo_subset_Icc_self hy)).trans_eq he.symm

end Product

section Factors
variable {m : ℕ} {t : ℝ} {r z : Fin m → ℝ}

theorem Peaks.mid (h : Peaks t r z) :
    difference t (multiplier t r) (smallPoly t r) (largePoly r) =
      (X-C t) * smallPoly t z ^ 2 := by
  let a := smallPoly t r
  let b := largePoly r
  let d := smallPoly t z
  have ha : a.Monic := polyOf_monic _
  have hd : d.Monic := polyOf_monic _
  have hna : a.natDegree = m := polyOf_deg _
  have hnb : b.natDegree = m := polyOf_deg _
  have hnd : d.natDegree = m := polyOf_deg _
  have hlt : (C (1-t) * (C (multiplier t r) * b^2)).natDegree < (X*a^2).natDegree := by
    refine lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_C_mul_le _ _)) ?_
    rw [natDegree_X_mul (pow_ne_zero _ ha.ne_zero),natDegree_pow,natDegree_pow,hna,hnb]
    omega
  have hm := (monic_X.mul (ha.pow 2)).sub_of_left (degree_lt_degree hlt)
  symm
  refine eq_of_dvd_of_natDegree_le_of_leadingCoeff h.diff_dvd ?_
    (((monic_X_sub_C t).mul (hd.pow 2)).leadingCoeff.trans hm.leadingCoeff.symm)
  change (X*a^2-C (1-t)*(C (multiplier t r)*b^2)).natDegree ≤ ((X-C t)*d^2).natDegree
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_mul (pow_ne_zero _ ha.ne_zero),
    natDegree_mul (X_sub_C_ne_zero _) (pow_ne_zero _ hd.ne_zero),natDegree_X_sub_C,natDegree_pow,
    natDegree_pow,hna,hnd]
  omega

theorem small_recip (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    x ^ m * (smallPoly t r).eval (t/x) =
      (smallPoly t r).eval 0 * (largePoly r).eval x := by
  rw [smallPoly,largePoly,polyOf_eval,polyOf_eval,polyOf_eval,
    show x ^ m = ∏ _ : Fin m, x by simp,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hi := (hr i).1.ne'
  field_simp
  ring

theorem large_recip (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    x ^ m * (largePoly r).eval (t/x) =
      (largePoly r).eval 0 * (smallPoly t r).eval x := by
  rw [smallPoly,largePoly,polyOf_eval,polyOf_eval,polyOf_eval,
    show x ^ m = ∏ _ : Fin m, x by simp,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hi := (hr i).1.ne'
  field_simp
  ring

theorem Peaks.qpos (h : Peaks t r z) : 0 < multiplier t r :=
  div_pos (mul_pos (scale_pos h.ht.1 h.hr) h.ht.1) (limit_pos h.ht)

theorem Peaks.slope (h : Peaks t r z) :
    t * (smallPoly t r).eval 0 ^ 2 =
      multiplier t r * (1-t) * (multiplier t r * (largePoly r).eval 0 ^ 2) := by
  have hn := (limit_pos h.ht).ne'
  have hl : limitVal t ^ 2 = t*(1-t) := Real.sq_sqrt
    (mul_nonneg h.ht.1.le (sub_nonneg.mpr h.ht.2.le))
  rw [← scale_zero h.hr t,multiplier]
  field_simp
  rw [hl]
  ring

theorem reciprocal_identity {a b c d : ℝ[X]} {q : ℝ}
    (ht : 0 < t) (_hq : 0 < q) (hd : d.eval 0 ≠ 0)
    (he : difference t q a b = (X-C t)*d^2)
    (hs : t * a.eval 0 ^ 2 = q * (1-t) * (q * b.eval 0 ^ 2))
    (ha : ∀ x : ℝ, x ≠ 0 → x ^ m * a.eval (t/x) = a.eval 0 * b.eval x)
    (hb : ∀ x : ℝ, x ≠ 0 → x ^ m * b.eval (t/x) = b.eval 0 * a.eval x)
    (hc : ∀ x : ℝ, x ≠ 0 → x ^ m * d.eval (t/x) = d.eval 0 * c.eval x) :
    X * a^2 + (1-X) * c^2 = C q * b^2 := by
  have hzero : (1-t) * (q * b.eval 0 ^ 2) = t * d.eval 0 ^ 2 := by
    have hz := congrArg (Polynomial.eval 0) he
    simp [difference] at hz
    linarith
  have h0 : t*a.eval 0 ^ 2 = q*t*d.eval 0 ^ 2 := by
    linear_combination hs + q*hzero
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℝ)).mono
  intro x hx
  have hn : x ≠ 0 := (show 0 < x from hx).ne'
  have he' := congrArg (Polynomial.eval (t/x)) he
  simp only [difference,eval_mul,eval_sub,eval_pow,eval_X,eval_C] at he'
  have hi : t*(a.eval 0*b.eval x)^2 - x*(1-t)*q*(b.eval 0*a.eval x)^2 =
      t*(1-x)*(d.eval 0*c.eval x)^2 := by
    rw [← ha x hn,← hb x hn,← hc x hn]
    field_simp at he'
    linear_combination (x^m)^2 * he'
  change (X*a^2+(1-X)*c^2).eval x = (C q * b^2).eval x
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_sub,eval_one,eval_C]
  apply mul_left_cancel₀ (mul_ne_zero ht.ne' (pow_ne_zero 2 hd))
  linear_combination -hi + (b.eval x)^2 * h0 - x * (a.eval x)^2 * hzero

theorem Peaks.unit (h : Peaks t r z) : X * smallPoly t r ^ 2 + (1-X) * largePoly z ^ 2 =
    C (multiplier t r) * largePoly r ^ 2 := by
  have hd : (smallPoly t z).eval 0 ≠ 0 := by
    rw [← scale_zero h.hz t]
    exact mul_ne_zero (scale_pos h.ht.1 h.hz).ne' (large_ne_zero h.hz)
  exact reciprocal_identity h.ht.1 h.qpos hd h.mid h.slope
    (fun _ hx => small_recip h.hr hx t) (fun _ hx => large_recip h.hr hx t)
    (fun _ hx => small_recip h.hz hx t)

end Factors
open Real Set Polynomial

section Wronskian

theorem wr_factor {P T R F : ℝ[X]} {s : ℝ} (h : P - C s * T = R * F^2) :
    F ∣ wr P T := by
  refine ⟨(derivative R * F + 2*R*derivative F)*T - R*F*derivative T, ?_⟩
  rw [wr,sub_eq_iff_eq_add.mp h]
  simp only [map_add,derivative_mul,derivative_C, sq]
  ring

theorem wr_degree {P T : ℝ[X]} {n : ℕ} (hn : 0 < n) (hp : P.natDegree ≤ 2*n+1)
    (ht : T.natDegree ≤ 2*n) : (wr P T).natDegree ≤ 4*n := by
  apply le_trans (natDegree_sub_le _ _)
  have h1 := natDegree_derivative_le P
  have h2 := natDegree_derivative_le T
  apply max_le <;> exact le_trans natDegree_mul_le (by omega)

theorem factor_equal {R W : ℝ[X]} (hd : R ∣ W) (hl : W.natDegree ≤ R.natDegree)
    {q : ℝ} (hz : R.eval 0 ≠ 0) (he : W.eval 0 = q * R.eval 0) : W = C q * R := by
  obtain ⟨U,hU⟩ := hd
  have hR : R ≠ 0 := by intro h; simp [h] at hz
  have hu : U.natDegree = 0 := by
    by_cases h : U = 0
    · simp [h]
    rw [hU,natDegree_mul hR h] at hl
    omega
  have hev : U.eval 0 = q := by
    rw [hU,eval_mul,mul_comm] at he
    exact mul_right_cancel₀ hz he
  rw [hU,eq_C_of_natDegree_eq_zero hu,coeff_zero_eq_eval_zero,hev,mul_comm]

theorem wr_eq {a b c d : ℝ[X]} {t q : ℝ} {m : ℕ} (hm : 0 < m)
    (ha : a.natDegree = m) (hb : b.natDegree = m)
    (hc : c.natDegree = m) (hd : d.natDegree = m)
    (ha0 : a.eval 0 ≠ 0) (hb0 : b.eval 0 ≠ 0)
    (hz : a.eval 0 * b.eval 0 = d.eval 0 * c.eval 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (had : IsCoprime a d)
    (hbc : IsCoprime b c) (hbd : IsCoprime b d) (hcd : IsCoprime c d)
    (h1 : X*a^2+(1-X)*c^2=C q*b^2)
    (ht : difference t q a b = (X-C t)*d^2) :
    wr (X*a^2) (C q*b^2) = C q * ((a*b)*(c*d)) := by
  have hda : a ∣ wr (X*a^2) (C q*b^2) := wr_factor (R := X) (s := 0) (by simp)
  have hdc : c ∣ wr (X*a^2) (C q*b^2) := wr_factor (R := X-1) (s := 1) (by
    rw [map_one,one_mul]; linear_combination h1)
  have hdd : d ∣ wr (X*a^2) (C q*b^2) := wr_factor ht
  have hdb : b ∣ wr (X*a^2) (C q*b^2) := by
    refine ⟨derivative (X*a^2)*C q*b-X*a^2*C q*2*derivative b,?_⟩
    rw [wr,derivative_C_mul]
    simp only [sq,derivative_mul]
    ring
  have hn (P : ℝ[X]) (h : P.natDegree = m) : P ≠ 0 := by
    rintro rfl
    simp at h; omega
  apply factor_equal (((hac.mul_right had).mul_left (hbc.mul_right hbd)).mul_dvd
    (hab.mul_dvd hda hdb) (hcd.mul_dvd hdc hdd))
  · rw [natDegree_mul (mul_ne_zero (hn _ ha) (hn _ hb)) (mul_ne_zero (hn _ hc) (hn _ hd)),
      natDegree_mul (hn _ ha) (hn _ hb),natDegree_mul (hn _ hc) (hn _ hd),ha,hb,hc,hd]
    rw [show m+m+(m+m) = 4*m by omega]
    apply wr_degree hm
    · rw [natDegree_X_mul (pow_ne_zero _ (hn _ ha)),natDegree_pow,ha]
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow,hb])
  · simp only [eval_mul, mul_comm (c.eval 0), ← hz]
    exact mul_ne_zero (mul_ne_zero ha0 hb0) (mul_ne_zero ha0 hb0)
  · simp only [wr,derivative_mul,derivative_X,eval_sub,eval_mul,eval_X,
      eval_pow,eval_C,eval_add,zero_mul,add_zero,sub_zero,one_mul]
    rw [mul_comm (c.eval 0),← hz]
    ring

theorem ode_of_wr {a b c d : ℝ[X]} {t q : ℝ}
    (hw : wr (X*a^2) (C q*b^2) = C q * ((a*b)*(c*d)))
    (h1 : X*a^2+(1-X)*c^2=C q*b^2)
    (ht : difference t q a b = (X-C t)*d^2) : ode t q (X*a^2) (C q*b^2) := by
  have hh : C q*b^2 - X*a^2 = (1-X)*c^2 := by linear_combination -h1
  have hh' : C (1-t)*(C q*b^2) - X*a^2 = (C t-X)*d^2 := by
    unfold difference at ht
    linear_combination -ht
  unfold ode
  rw [hw,hh,hh']
  ring

end Wronskian

section Reflection

def mirror (P : ℝ[X]) := -(P.comp (1-X))

theorem mirror_eval (P : ℝ[X]) (x : ℝ) : (mirror P).eval x = -P.eval (1-x) := by
  simp [mirror,eval_comp]

theorem mirror_monic {P : ℝ[X]} (hP : P.Monic) (ho : Odd P.natDegree) :
    (mirror P).Monic := by
  have e : (1-X:ℝ[X]) = -(X-C 1) := by simp
  have h1 : (1-X:ℝ[X]).natDegree ≠ 0 := by rw [e,natDegree_neg,natDegree_X_sub_C]; decide
  have h2 : (1-X:ℝ[X]).leadingCoeff = -1 := by
    rw [e,leadingCoeff_neg,(monic_X_sub_C _).leadingCoeff]
  rw [Monic,mirror,leadingCoeff_neg,leadingCoeff_comp h1,h2,hP.leadingCoeff,ho.neg_one_pow]
  ring

theorem wr_mirror {t q : ℝ} {a b c d : ℝ[X]}
    (h : Form t q a b c d) (hw : wr (X*a^2) (C q*b^2) = C q * ((a*b)*(c*d))) :
    wr (X*mirror c^2) (C q*mirror b^2) =
      C q * ((mirror c * mirror b) * (mirror a * mirror d)) := by
  let J : ℝ[X] := 1-X
  have hJ : derivative J = -1 := by simp [J]
  have h1 (P T : ℝ[X]) :
      wr (T.comp J - P.comp J) (T.comp J) = (wr P T).comp J := by
    simp only [wr,map_sub,derivative_comp,hJ,sub_comp,mul_comp]
    ring
  have h2 : (C q*b^2).comp J - (X*a^2).comp J = X*mirror c^2 := by
    rw [← sub_comp,show C q*b^2-X*a^2 = (1-X)*c^2 by linear_combination -h.unit]
    simp [mirror,J,mul_comp,pow_comp]
  have h3 : (C q*b^2).comp J = C q*mirror b^2 := by
    simp [mirror,J,mul_comp,pow_comp]
  rw [← h2,← h3,h1,hw]
  simp only [mirror,J,mul_comp,C_comp]
  ring

theorem slope_of_ode {t q : ℝ} {a b : ℝ[X]}
    (hq : 0 < q) (ha : a.eval 0 ≠ 0) (hb : b.eval 0 ≠ 0)
    (ho : ode t q (X*a^2) (C q*b^2)) :
    t * a.eval 0 ^ 2 = q * (1-t) * (q * b.eval 0 ^ 2) := by
  let T := C q * b^2
  let P := X*a^2
  have he : wr P T ^ 2 * ((1-X) * (C t-X)) =
      C q * a^2 * (T-P) * (C (1-t)*T-P) * T := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
    unfold ode at ho
    unfold P T
    linear_combination ho
  have he' := congrArg (Polynomial.eval 0) he
  simp [P,T,wr,derivative_mul] at he'
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha)
    (pow_ne_zero 2 (mul_ne_zero hq.ne' (pow_ne_zero 2 hb))))
  linear_combination he'

set_option maxHeartbeats 500000 in
theorem form_mirror {t q : ℝ} {a b c d : ℝ[X]} (_ht : t ∈ Ioo (0:ℝ) 1) (hq : 0 < q)
    (h : Form t q a b c d) (hw : wr (X*a^2) (C q*b^2) = C q * ((a*b)*(c*d)))
    (hoa : Odd a.natDegree) (hob : Odd b.natDegree) (hoc : Odd c.natDegree) (hod : Odd d.natDegree)
    (hc : c.eval 1 ≠ 0) :
    Form (1-t) q (mirror c) (mirror b) (mirror a) (mirror d) := by
  have hu : X * mirror c ^ 2 + (1-X) * mirror a ^ 2 = C q * mirror b ^ 2 := by
    have hu := congrArg (fun P : ℝ[X] => P.comp (1-X)) h.unit
    simp only [add_comp,mul_comp,pow_comp,X_comp,sub_comp,one_comp,C_comp] at hu
    unfold mirror
    linear_combination hu
  have hm : difference (1-t) q (mirror c) (mirror b) = (X-C (1-t)) * mirror d ^ 2 := by
    have hm := congrArg (fun P : ℝ[X] => P.comp (1-X)) h.mid
    simp only [mul_comp,pow_comp,X_comp,sub_comp,one_comp,C_comp,map_sub,map_one] at hm
    unfold difference
    rw [map_sub,map_sub,map_one]
    unfold mirror at hu ⊢
    linear_combination hu - hm
  have hode := ode_of_wr (wr_mirror h hw) hu hm
  have hb0 : (mirror b).eval 0 ≠ 0 := by
    simpa only [mirror_eval,sub_zero,neg_ne_zero] using h.bne (show (1:ℝ) ∈ Icc 0 1 by simp)
  have hc0 : (mirror c).eval 0 ≠ 0 := by simpa only [mirror_eval,sub_zero,neg_ne_zero] using hc
  refine ⟨mirror_monic h.mc hoc,mirror_monic h.mb hob,mirror_monic h.ma hoa,mirror_monic h.md hod,
    ?_,hb0,hu,hm,hode,slope_of_ode hq hc0 hb0 hode⟩
  obtain ⟨u,v,he⟩ := h.cp
  have he' := congrArg (fun P : ℝ[X] => P.comp (1-X)) he
  simp only [add_comp,mul_comp,pow_comp,X_comp,one_comp] at he'
  refine ⟨u.comp (1-X) + v.comp (1-X)*C q,-v.comp (1-X),?_⟩
  unfold mirror at hu ⊢
  linear_combination he' - v.comp (1-X) * hu

end Reflection

section Assemble
variable {m : ℕ} {t : ℝ} {r z : Fin m → ℝ}

theorem small_range (ht : t ∈ Ioo (0:ℝ) 1) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1)
    (i : Fin m) : t * r i ∈ Ioo (0:ℝ) t :=
  ⟨mul_pos ht.1 (hr i).1,mul_lt_of_lt_one_right ht.1 (hr i).2⟩

theorem large_range (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1)
    (i : Fin m) : 1 < (r i)⁻¹ := one_lt_inv₀ (hr i).1 |>.mpr (hr i).2

theorem cp_sizes (ht : t ∈ Ioo (0:ℝ) 1) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1)
    (hz : ∀ i, z i ∈ Ioo (0:ℝ) 1) : IsCoprime (smallPoly t r) (largePoly z) := by
  unfold smallPoly largePoly
  exact cp_poly fun i j => (((small_range ht hr i).2.trans ht.2).trans (large_range hz j)).ne

theorem small_at_one (ht : t ∈ Ioo (0:ℝ) 1) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) :
    0 < (smallPoly t r).eval 1 := by
  rw [smallPoly,polyOf_eval]
  exact Finset.prod_pos fun i _ => sub_pos.mpr ((small_range ht hr i).2.trans ht.2)

theorem large_neg (hm : Odd m) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) {x : ℝ} (hx : x ≤ 1) :
    (largePoly r).eval x < 0 := by
  rw [largePoly,polyOf_eval]
  have hp : 0 < ∏ i, ((r i)⁻¹ - x) :=
    Finset.prod_pos fun i _ => sub_pos.mpr (hx.trans_lt (large_range hr i))
  have he : (∏ i, (x - (r i)⁻¹)) = (-1:ℝ)^m * ∏ i, ((r i)⁻¹ - x) := by
    rw [show (-1:ℝ)^m = ∏ _ : Fin m, (-1:ℝ) by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [he,hm.neg_one_pow,neg_one_mul]
  exact neg_lt_zero.mpr hp

theorem Peaks.wr (h : Peaks t r z) (hm : 0 < m) :
    GaussianCounterexample.wr (X*smallPoly t r^2) (C (multiplier t r)*largePoly r^2) =
      C (multiplier t r) * ((smallPoly t r*largePoly r)*(largePoly z*smallPoly t z)) := by
  have hne : (smallPoly t r).eval 0 ≠ 0 := by
    rw [← scale_zero h.hr t]
    exact mul_ne_zero (scale_pos h.ht.1 h.hr).ne' (large_ne_zero h.hr)
  refine wr_eq hm (polyOf_deg _) (polyOf_deg _) (polyOf_deg _) (polyOf_deg _)
    hne (large_ne_zero h.hr) ((small_large h.hr t).trans (small_large h.hz t).symm)
    (cp_sizes h.ht h.hr h.hr) (cp_sizes h.ht h.hr h.hz) ?_ ?_
    (cp_sizes h.ht h.hz h.hr).symm (cp_sizes h.ht h.hz h.hz).symm h.unit h.mid
  · unfold smallPoly
    exact cp_poly fun i j => fun he => h.sep i j (mul_left_cancel₀ h.ht.1.ne' he)
  · unfold largePoly
    exact cp_poly fun i j => fun he => h.sep i j (inv_injective he)

theorem Peaks.form (h : Peaks t r z) (hm : 0 < m) :
    Form t (multiplier t r) (smallPoly t r) (largePoly r) (largePoly z) (smallPoly t z) := by
  refine ⟨polyOf_monic _,polyOf_monic _,polyOf_monic _,polyOf_monic _,
    ?_,large_ne_zero h.hr,h.unit,h.mid,ode_of_wr (h.wr hm) h.unit h.mid,h.slope⟩
  have hcp : IsCoprime (largePoly r) X :=
    cp_X (fun i => (lt_trans zero_lt_one (large_range h.hr i)).ne')
  exact hcp.pow_left.mul_right (cp_sizes h.ht h.hr h.hr).symm.pow

theorem Peaks.reflected (h : Peaks t r z) (hm : 0 < m) (ho : Odd m) :
    Form (1-t) (multiplier t r) (mirror (largePoly z)) (mirror (largePoly r))
      (mirror (smallPoly t r)) (mirror (smallPoly t z)) := by
  apply form_mirror h.ht h.qpos (h.form hm) (h.wr hm)
  · rwa [smallPoly,polyOf_deg]
  · rwa [largePoly,polyOf_deg]
  · rwa [largePoly,polyOf_deg]
  · rwa [smallPoly,polyOf_deg]
  · exact (large_neg ho h.hz le_rfl).ne

theorem stops_iff {a d : ℝ[X]} (ha : a.Monic) (hd : d.Monic) (x : ℝ) :
    x ∈ stops t a d ↔ (a.eval x = 0 ∨ d.eval x = 0) ∧ x ∈ Ioo (0:ℝ) t := by
  simp only [stops, Finset.mem_filter, Multiset.mem_toFinset,
    mem_roots (mul_ne_zero ha.ne_zero hd.ne_zero), IsRoot.def,eval_mul,mul_eq_zero]

theorem Peaks.count (h : Peaks t r z) :
    (stops t (smallPoly t r) (smallPoly t z)).card = 2*m := by
  let A := fun i => t * r i
  let B := fun i => t * z i
  have hA : Function.Injective A := fun i j he => h.injr (mul_left_cancel₀ h.ht.1.ne' he)
  have hB : Function.Injective B := fun i j he => h.injz (mul_left_cancel₀ h.ht.1.ne' he)
  have hdis : Disjoint (Finset.univ.image A) (Finset.univ.image B) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,hij⟩ := Finset.mem_image.mp hy
    exact h.sep i j (mul_left_cancel₀ h.ht.1.ne' hij.symm)
  have he : stops t (smallPoly t r) (smallPoly t z) =
      Finset.univ.image A ∪ Finset.univ.image B := by
    apply Finset.ext
    intro x
    rw [smallPoly,smallPoly,stops_iff (polyOf_monic _) (polyOf_monic _),polyOf_zero,polyOf_zero,
      Finset.mem_union]
    constructor
    · rintro ⟨hx,_⟩
      rcases hx with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact .inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩)
      exact .inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩)
    · rintro (hx|hx)
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact ⟨.inl ⟨i,rfl⟩,small_range h.ht h.hr i⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨.inr ⟨i,rfl⟩,small_range h.ht h.hz i⟩
  rw [he, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hA,
    Finset.card_image_of_injective _ hB,Finset.card_univ,Fintype.card_fin,two_mul]

theorem Peaks.count_reflected (h : Peaks t r z) (hm : 0 < m) (ho : Odd m) :
    (stops (1-t) (mirror (largePoly z)) (mirror (smallPoly t z))).card = 0 := by
  have g := h.reflected hm ho
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨he,hx⟩ := (stops_iff g.ma g.md x).mp hx
  rcases he with he|he
  · rw [mirror_eval,neg_eq_zero] at he
    exact (large_neg ho h.hz (by linarith [hx.1] : 1-x ≤ 1)).ne he
  rw [mirror_eval,neg_eq_zero,smallPoly,polyOf_zero] at he
  obtain ⟨i,hi⟩ := he
  linarith [hx.2,(small_range h.ht h.hz i).2]

end Assemble

theorem find_scale {m p : ℕ} {t q : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hq : 0 < q)
    (he : 2*m+1 = p) {a b c d : ℝ[X]}
    (h : Form t q a b c d) (h' : Form (1-t) q (mirror c) (mirror b) (mirror a) (mirror d))
    (hc : (stops t a d).card = 2*m)
    (hc' : (stops (1-t) (mirror c) (mirror d)).card = 0) :
    q = (p:ℝ) ∧ √q * period (1-t) = period t := by
  have hs : 1-t ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have h1 : √q * period t = p * period (1-t) := by
    rw [h.period ht hq, hc, ← he]
    push_cast
    rfl
  have h2 : √q * period (1-t) = period t := by
    simpa only [hc',Nat.cast_zero,zero_add,one_mul,sub_sub_cancel] using h'.period hs hq
  refine ⟨?_,h2⟩
  apply mul_right_cancel₀ (period_pos hs).ne'
  linear_combination h1 + √q * h2 - period (1-t) * Real.sq_sqrt hq.le

theorem extract_fourth {m p : ℕ} {t q : ℝ} {a b c d : ℝ[X]}
    (he : 2*m+1 = p) (h : Form t q a b c d) (hzero : a.eval 0 * b.eval 0 = t ^ m) :
    t ^ p = (1-t) * c.eval 0 ^ 4 := by
  rw [← he,pow_succ, mul_comm 2 m, pow_mul, ← hzero,
    show c.eval 0 ^ 4 = (c.eval 0 ^ 2)^2 by ring, h.first]
  linear_combination b.eval 0 ^ 2 * h.slope

theorem real_quartic (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) :
    ∃ v u : ℝ, v ^ 4 + p * u ^ 2 = 64 ∧ rigid u v := by
  let m := (p-1)/2
  have hm : 0 < m := by unfold m; omega
  have ho : Odd m := by rw [Nat.odd_iff]; unfold m; omega
  have he : 2*m+1 = p := by unfold m; omega
  have hk : p+1 = 4*((p+1)/4) := by omega
  obtain ⟨t,r,z,h⟩ := peaks_exist hm
  have hf := h.form hm
  have hg := h.reflected hm ho
  have h4 := extract_fourth he hf (small_large h.hr t)
  obtain ⟨hq,htq⟩ := find_scale h.ht h.qpos he hf hg h.count (h.count_reflected hm ho)
  rw [hq] at hf hg htq
  apply rigid_from_forms hp hk h.ht hf hg htq (large_neg ho h.hr (by norm_num)) ?_
    (large_neg ho h.hz (by norm_num)) ?_ h4
  · rw [mirror_eval,sub_zero,neg_pos]
    exact large_neg ho h.hr le_rfl
  · rw [mirror_eval,sub_zero,neg_lt_zero]
    exact small_at_one h.ht h.hr

theorem quartic_of_rigid {p : ℕ} (hp : p.Prime) {u v : ℝ}
    (he : v ^ 4 + p * u ^ 2 = 64) (hr : rigid u v) : quartic p := by
  have hu : IsIntegral ℚ u := (alg_of_rigid hr).isIntegral
  have hv : IsIntegral ℚ v := by
    apply IsIntegral.of_pow (by decide : 0 < 4)
    rw [eq_sub_of_add_eq he]
    have h64 : IsIntegral ℚ (64:ℝ) := by
      exact_mod_cast (isIntegral_natCast (R := ℚ) (B := ℝ) 64)
    exact h64.sub ((isIntegral_natCast p).mul (hu.pow 2))
  let F := ℚ⟮u, v⟯
  have : FiniteDimensional ℚ F := finiteDimensional_adjoin_pair hu hv
  have : NumberField F := NumberField.of_module_finite ℚ F
  let iu : F := ⟨u,subset_adjoin _ _ (by simp)⟩
  let iv : F := ⟨v,subset_adjoin _ _ (by simp)⟩
  apply quartic_of_odd_extension hp (odd_of_rigid hr hu hv) iv iu
  apply F.val.injective
  rw [map_add,map_pow,map_mul,map_natCast,map_pow,map_ofNat]
  exact he

theorem heegner (p : ℕ) (hp : p.Prime) (hm : p % 4 = 3) : quartic p := by
  obtain ⟨v,u,he,hr⟩ := real_quartic p hp hm
  exact quartic_of_rigid hp he hr

end GaussianCounterexample
end

open OMA.S_mo_244374 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244374.main) := by
  exact GaussianCounterexample.reduction GaussianCounterexample.heegner
