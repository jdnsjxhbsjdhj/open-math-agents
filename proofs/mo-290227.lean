import OMAStatements.S_mo_290227
import Mathlib

open IsLocalRing Polynomial

namespace OMA_Helpers
open OMA.S_mo_290227

section one
variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

variable (A) in
noncomputable def L (x : K) : ℤ := WithZero.log (Ring.ordFrac A x)

lemma ne0 {x : K} (hx : x ≠ 0) : Ring.ordFrac A x ≠ 0 := by simpa using hx

lemma L_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : L A (x * y) = L A x + L A y := by
  rw [L, map_mul, WithZero.log_mul (ne0 hx) (ne0 hy)]; rfl

lemma L_pow (x : K) (n : ℕ) : L A (x ^ n) = n * L A x := by
  rw [L, map_pow, WithZero.log_pow]; simp [L]

lemma L_iff {x : K} (hx : x ≠ 0) (n : ℤ) : Ring.ordFrac A x = WithZero.exp n ↔ L A x = n := by
  constructor
  · intro h; rw [L, h, WithZero.log_exp]
  · intro h; rw [← h, L, WithZero.exp_log (ne0 hx)]

lemma L_unit {a : A} (ha : IsUnit a) : L A (algebraMap A K a) = 0 := by
  rw [L, Ring.ordFrac_of_isUnit ha]; simp

lemma L_nonneg {a : A} (ha : a ≠ 0) : 0 ≤ L A (algebraMap A K a) := by
  have h := Ring.ordFrac_ge_one_of_ne_zero (K := K) ha
  have h2 : algebraMap A K a ≠ 0 := by simpa using ha
  rw [(L_iff h2 _).2 rfl] at h
  rw [← WithZero.exp_zero, WithZero.exp_le_exp] at h
  exact h

lemma L_ord {a : A} (ha : a ≠ 0) {n : ℕ} (h : Ring.ord A a = n) : L A (algebraMap A K a) = n := by
  rw [L, Ring.ordFrac_eq_ord A ha, Ring.ordMonoidWithZeroHom_eq_coe A (by simpa using ha) h]
  rfl

lemma ex_unit (h : ExactAtFunctionField A K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (e : L A x = L A y) : ∃ w : Aˣ, x = algebraMap A K w * y := by
  obtain ⟨w, hw⟩ := h (x / y) (div_ne_zero hx hy) (by
    rw [L_iff (div_ne_zero hx hy)]
    have := L_mul (A := A) (div_ne_zero hx hy) hy
    rw [div_mul_cancel₀ _ hy] at this
    omega)
  exact ⟨w, by rw [hw, div_mul_cancel₀ _ hy]⟩

lemma dvr_exact [IsLocalRing A] [IsDiscreteValuationRing A] : ExactAtFunctionField A K := by
  intro x hx h
  have key : ∀ (a : A), Ring.ordFrac A (algebraMap A K a) = WithZero.exp (0:ℤ) → IsUnit a := by
    intro a ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at ha
    have hK : algebraMap A K a ≠ 0 := by simpa using ha0
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top (a := a) (by simpa))
    have := L_ord (K := K) ha0 hn.symm
    rw [(L_iff hK _).1 ha] at this
    have h0 : n = 0 := by omega
    subst h0
    have h1 : Ring.ord A a = Ring.ord A 1 := by rw [← hn]; simp
    rw [Ring.ord_eq_iff_associated] at h1
    exact h1.symm.isUnit isUnit_one
  rcases ValuationRing.isInteger_or_isInteger A x with ⟨a, ha⟩ | ⟨a, ha⟩
  · rw [← ha] at h
    exact ⟨(key a h).unit, ha⟩
  · have : IsUnit a := key a (by rw [ha, map_inv₀, h]; simp)
    refine ⟨this.unit⁻¹, ?_⟩
    rw [← inv_inj, ← ha, ← map_units_inv]
    simp

lemma dvr_image [IsLocalRing A] [IsDiscreteValuationRing A] (n : ℤ) : InImage A K n := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible A
  have h0 : algebraMap A K p ≠ 0 := by simpa using hp.ne_zero
  refine ⟨algebraMap A K p ^ n, zpow_ne_zero _ h0, ?_⟩
  rw [map_zpow₀, Ring.ordFrac_irreducible hp, ← WithZero.exp_zsmul]
  simp

lemma pow_clear [IsLocalRing A] {c : A} (hc : c ∈ maximalIdeal A) (y : K) :
    ∃ k : ℕ, ∃ a : A, algebraMap A K a = algebraMap A K c ^ k * y := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) y
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have : c ∈ (Ideal.span {b}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro J ⟨hJ, hJ'⟩
    have hJ0 : J ≠ ⊥ := by
      rintro rfl
      exact hb0 (by simpa using hJ)
    have := hJ'.isMaximal_of_ne_bot hJ0
    rw [IsLocalRing.eq_maximalIdeal this]; exact hc
  obtain ⟨k, hk⟩ := this
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hk
  have hbK : algebraMap A K b ≠ 0 := by simpa using hb0
  refine ⟨k, d * a, ?_⟩
  rw [← map_pow, ← hd]
  simp only [map_mul]
  field_simp

lemma val [IsLocalRing A] (hA : ¬ IsField A) (hinf : Infinite (ResidueField A))
    (h : ExactAtFunctionField A K) (x : K) (hx : ∀ a, algebraMap A K a ≠ x)
    (hx' : ∀ a, algebraMap A K a ≠ x⁻¹) : False := by
  have hinj := FaithfulSMul.algebraMap_injective A K
  have hx0 : x ≠ 0 := by rintro rfl; exact hx 0 (by simp)
  obtain ⟨c, hc, hc0⟩ : ∃ c ∈ maximalIdeal A, c ≠ 0 := by
    have : maximalIdeal A ≠ ⊥ := isField_iff_maximalIdeal_eq.not.mp hA
    exact (Submodule.ne_bot_iff _).1 this
  have hcK : algebraMap A K c ≠ 0 := by simpa using hc0
  have he : 0 < L A (algebraMap A K c) := by
    rcases (L_nonneg (K := K) hc0).lt_or_eq with h1 | h1
    · exact h1
    obtain ⟨w, hw⟩ := h _ hcK ((L_iff hcK _).2 h1.symm)
    exact absurd (hinj hw ▸ w.isUnit) ((mem_maximalIdeal _).1 hc)
  set e := L A (algebraMap A K c) with hedef
  choose s hs using residue_surjective (R := A)
  let y : ResidueField A → K := fun t => 1 + algebraMap A K (s t) * x
  have hy : ∀ t, y t ≠ 0 := by
    intro t ht
    apply hx' (-(s t))
    rw [map_neg, ← mul_eq_one_iff_eq_inv₀ hx0]
    linear_combination -ht
  let n : ResidueField A → ℤ := fun t => L A (y t)
  have hn : Function.Injective n := by
    intro t t' htt
    obtain ⟨w, hw⟩ := ex_unit h (hy t) (hy t') htt
    have e1 : algebraMap A K (s t - w * s t') * x = algebraMap A K (w - 1) := by
      simp only [map_sub, map_mul, map_one]
      linear_combination hw
    by_cases h1 : IsUnit (s t - w * s t')
    · obtain ⟨v, hv⟩ := h1
      exfalso
      apply hx (↑v⁻¹ * (w - 1))
      rw [map_mul, ← e1, ← hv, ← mul_assoc, ← map_mul]; simp
    by_cases h2 : IsUnit ((w : A) - 1)
    · obtain ⟨v, hv⟩ := h2
      exfalso
      apply hx' (↑v⁻¹ * (s t - w * s t'))
      rw [← mul_eq_one_iff_eq_inv₀ hx0, map_mul, mul_assoc, e1, ← hv, ← map_mul]; simp
    have r1 : residue A (s t - w * s t') = 0 := (residue_eq_zero_iff _).2 h1
    have r2 : residue A ((w : A) - 1) = 0 := (residue_eq_zero_iff _).2 h2
    simp only [map_sub, map_mul, hs, map_one] at r1 r2
    linear_combination r1 + t' * r2
  obtain ⟨k0, a0, ha0⟩ := pow_clear hc x
  have hlow : ∀ t, -(k0 * e) ≤ n t := by
    intro t
    have e1 : algebraMap A K (c ^ k0 + s t * a0) = algebraMap A K c ^ k0 * y t := by
      simp only [map_add, map_pow, map_mul, ha0, y]; ring
    have hne : algebraMap A K c ^ k0 * y t ≠ 0 := mul_ne_zero (pow_ne_zero _ hcK) (hy t)
    have h3 := L_nonneg (K := K) (a := c ^ k0 + s t * a0) (by
      intro h0; rw [h0, map_zero] at e1; exact hne e1.symm)
    rw [e1, L_mul (pow_ne_zero _ hcK) (hy t), L_pow] at h3
    change 0 ≤ _ + n t at h3
    linarith
  let f : ResidueField A → Set.Ico (0:ℤ) e :=
    fun t => ⟨n t % e, Int.emod_nonneg _ he.ne', Int.emod_lt_of_pos _ he⟩
  obtain ⟨r, hr⟩ := Finite.exists_infinite_fiber f
  rw [Set.infinite_coe_iff] at hr
  obtain ⟨t0, ht0⟩ := hr.nonempty
  obtain ⟨K1, a1, ha1⟩ := pow_clear hc (y t0)
  have hfin : (n ⁻¹' (Set.Ico (-(k0 * e)) (n t0 + K1 * e)) ∪ {0}).Finite :=
    ((Set.finite_Ico _ _).preimage hn.injOn).union (Set.finite_singleton _)
  obtain ⟨t, ht, ht'⟩ := (hr.diff hfin).nonempty
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_Ico, Set.mem_singleton_iff, not_or,
    not_and, not_lt] at ht'
  have hge := ht'.1 (hlow t)
  have hmod : n t0 % e = n t % e := by
    have := ht0.trans ht.symm
    exact congrArg Subtype.val this
  obtain ⟨q, hq⟩ := Int.ModEq.dvd hmod
  have hqK : (K1 : ℤ) ≤ q := by
    by_contra hlt
    push Not at hlt
    nlinarith
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hqK)
  obtain ⟨w, hw⟩ := ex_unit h (hy t)
    (mul_ne_zero (pow_ne_zero (m + K1) hcK) (hy t0)) (by
      rw [L_mul (pow_ne_zero _ hcK) (hy t0), L_pow]
      change n t = _ * e + n t0
      push_cast
      have : q = m + K1 := by omega
      rw [this] at hq
      linarith)
  have hu : IsUnit (s t) := by
    by_contra hnu
    exact ht'.2 (by rw [← hs t]; exact (residue_eq_zero_iff _).2 hnu)
  obtain ⟨v, hv⟩ := hu
  apply hx (↑v⁻¹ * (w * c ^ m * a1 - 1))
  have e2 : algebraMap A K (w * c ^ m * a1 - 1) = algebraMap A K v * x := by
    simp only [map_sub, map_mul, map_pow, ha1, map_one, hv]
    simp only [y] at hw ⊢
    linear_combination -hw
  rw [map_mul, e2, ← mul_assoc, ← map_mul]; simp

lemma ord_two [IsLocalRing A] {x y : A} (hx : x ∈ maximalIdeal A)
    (h1 : ∀ a ∈ maximalIdeal A, ∃ u v, a = u * x + v * y)
    (h2 : y ∉ Ideal.span {x}) (h3 : y * y ∈ Ideal.span {x}) : Ring.ord A x = 2 := by
  have hle : maximalIdeal A ≤ LinearMap.ker
      (LinearMap.toSpanSingleton A (A ⧸ Ideal.span {x}) (Ideal.Quotient.mk _ y)) := by
    intro a ha
    obtain ⟨u, v, rfl⟩ := h1 a ha
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    change Ideal.Quotient.mk (Ideal.span {x}) ((u * x + v * y) * y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have : (u * x + v * y) * y = (u * y) * x + v * (y * y) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x))
      (Ideal.mul_mem_left _ _ h3)
  let f := Submodule.liftQ (maximalIdeal A) _ hle
  have hxm : Ideal.span {x} ≤ maximalIdeal A := by
    rwa [Ideal.span_le, Set.singleton_subset_iff]
  let g : (A ⧸ Ideal.span {x}) →ₗ[A] (A ⧸ maximalIdeal A) := Submodule.factor hxm
  have hsimp : IsSimpleModule A (A ⧸ maximalIdeal A) :=
    isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 inferInstance)
  have hf1 : f (Submodule.Quotient.mk 1) = Ideal.Quotient.mk _ y := by
    change (LinearMap.toSpanSingleton A (A ⧸ Ideal.span {x}) (Ideal.Quotient.mk _ y)) 1 = _
    simp
  have hf : Function.Injective f := by
    rcases LinearMap.injective_or_eq_zero f with h | h
    · exact h
    · rw [h] at hf1
      exact absurd (Ideal.Quotient.eq_zero_iff_mem.1 hf1.symm) h2
  have hex : Function.Exact f g := by
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    constructor
    · intro hz
      have hz' : z ∈ maximalIdeal A := (Submodule.Quotient.mk_eq_zero _).1 hz
      obtain ⟨u, v, rfl⟩ := h1 z hz'
      refine ⟨Submodule.Quotient.mk v, ?_⟩
      change Ideal.Quotient.mk (Ideal.span {x}) (v * y) = _
      rw [Ideal.Quotient.eq, ← Ideal.neg_mem_iff]
      exact Ideal.mem_span_singleton'.2 ⟨u, by ring⟩
    · rintro ⟨w, hw⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [← hw]
      change (Submodule.Quotient.mk (w * y) : A ⧸ maximalIdeal A) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine Ideal.mul_mem_left _ _ ?_
      by_contra hy
      exact absurd h3 (fun h => by
        have := (mem_maximalIdeal _).not.1 hy
        have hu : IsUnit y := by simpa using this
        exact (mem_maximalIdeal _).1 (hxm h) (hu.mul hu))
  have := Module.length_eq_add_of_exact f g hf (Submodule.factor_surjective hxm) hex
  rw [Ring.ord, this, Module.length_eq_one A (A ⧸ maximalIdeal A)]
  norm_num
end one

noncomputable def S : Subalgebra ℝ ℂ[X] where
  carrier := {p | (p.coeff 0).im = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    simp [mul_coeff_zero, Complex.mul_im, ha, hb]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    simp [ha, hb]
  algebraMap_mem' := by
    intro r
    simp [Polynomial.algebraMap_apply]

lemma mem_S {p : ℂ[X]} : p ∈ S ↔ (p.coeff 0).im = 0 := Iff.rfl

lemma X_mul_mem (q : ℂ[X]) : X * q ∈ S := by rw [mem_S]; simp

lemma S_eq : S = Algebra.adjoin ℝ {X, C Complex.I * X} := by
  apply le_antisymm
  · have hX : (X : ℂ[X]) ∈ Algebra.adjoin ℝ {X, C Complex.I * X} :=
      Algebra.subset_adjoin (by simp)
    have hY : (C Complex.I * X : ℂ[X]) ∈ Algebra.adjoin ℝ {X, C Complex.I * X} :=
      Algebra.subset_adjoin (by simp)
    have key : ∀ q : ℂ[X], X * q ∈ Algebra.adjoin ℝ {X, C Complex.I * X} := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq => rw [mul_add]; exact add_mem hp hq
      | monomial n z =>
        have : X * monomial n z = algebraMap ℝ ℂ[X] z.re * X ^ (n+1) +
            algebraMap ℝ ℂ[X] z.im * ((C Complex.I * X) * X ^ n) := by
          rw [← C_mul_X_pow_eq_monomial]
          conv_lhs => rw [← Complex.re_add_im z]
          simp only [Polynomial.algebraMap_apply, Complex.coe_algebraMap, map_add, map_mul]
          ring
        rw [this]
        exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem hX _))
          (mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem hY (pow_mem hX _)))
    intro p hp
    rw [mem_S] at hp
    have : p = X * divX p + algebraMap ℝ ℂ[X] (p.coeff 0).re := by
      conv_lhs => rw [← X_mul_divX_add p]
      congr 1
      rw [Polynomial.algebraMap_apply]
      congr 1
      apply Complex.ext <;> simp [hp]
    rw [this]
    exact add_mem (key _) (Subalgebra.algebraMap_mem _ _)
  · rw [Algebra.adjoin_le_iff]
    rintro p (rfl | rfl)
    · exact (by simpa using X_mul_mem 1)
    · rw [mul_comm]; exact X_mul_mem _

instance : Algebra.FiniteType ℝ S := by
  rw [← Subalgebra.fg_iff_finiteType, S_eq]
  exact ⟨{X, C Complex.I * X}, by simp⟩

noncomputable def φ : S →+* ℂ := (constantCoeff (R := ℂ)).comp S.val.toRingHom

lemma φ_apply (s : S) : φ s = (s : ℂ[X]).coeff 0 := by
  simp [φ, constantCoeff_apply]

noncomputable abbrev P : Ideal S := RingHom.ker φ

instance : P.IsPrime := RingHom.ker_isPrime φ

lemma mem_P {s : S} : s ∈ P ↔ (s : ℂ[X]).coeff 0 = 0 := by
  rw [RingHom.mem_ker, φ_apply]

abbrev B := Localization.AtPrime P

noncomputable def mX (q : ℂ[X]) : S := ⟨X * q, X_mul_mem q⟩

lemma mX_mem (q : ℂ[X]) : mX q ∈ P := by rw [mem_P]; simp [mX]

lemma of_P {s : S} (hs : s ∈ P) : ∃ q, s = mX q := by
  rw [mem_P, ← X_dvd_iff] at hs
  obtain ⟨q, hq⟩ := hs
  exact ⟨q, Subtype.ext hq⟩

/-- factorisation of nonzero elements -/
lemma fac (s : S) (hs : s ≠ 0) : ∃ (n : ℕ) (z : ℂ) (t : S), z ≠ 0 ∧ t ∉ P ∧
    (s : ℂ[X]) = C z * X ^ n * (t : ℂ[X]) := by
  have hs' : (s : ℂ[X]) ≠ 0 := by simpa using hs
  obtain ⟨q, hq, hq'⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hs' 0
  rw [C_0, sub_zero] at hq hq'
  rw [X_dvd_iff] at hq'
  have hm : C (q.coeff 0)⁻¹ * q ∈ S := by rw [mem_S]; simp [hq']
  refine ⟨rootMultiplicity 0 (s : ℂ[X]), q.coeff 0, ⟨C (q.coeff 0)⁻¹ * q, hm⟩, hq', ?_, ?_⟩
  · rw [mem_P]; simp [hq']
  · have : C (q.coeff 0) * C (q.coeff 0)⁻¹ = (1 : ℂ[X]) := by
      rw [← C_mul, mul_inv_cancel₀ hq', C_1]
    dsimp only
    linear_combination hq - (X ^ rootMultiplicity 0 (s : ℂ[X]) * q) * this

instance : IsDomain B := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors

instance : Algebra.EssFiniteType ℝ B :=
  have : Algebra.EssFiniteType S B := Algebra.EssFiniteType.of_isLocalization B P.primeCompl
  Algebra.EssFiniteType.comp ℝ S B

instance : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing ℝ B

lemma unit_iff (s : S) : IsUnit (algebraMap S B s) ↔ s ∉ P :=
  IsLocalization.AtPrime.isUnit_to_map_iff B P s

lemma mem_max (s : S) : algebraMap S B s ∈ maximalIdeal B ↔ s ∈ P :=
  IsLocalization.AtPrime.to_map_mem_maximal_iff B P s

lemma inj : Function.Injective (algebraMap S B) :=
  IsLocalization.injective B P.primeCompl_le_nonZeroDivisors

instance : Ring.KrullDimLE 1 B := by
  apply Ring.KrullDimLE.mk₁'
  intro Q hQ0 hQ
  suffices h : maximalIdeal B ≤ Q by
    rw [← (IsLocalRing.maximalIdeal.isMaximal B).eq_of_le hQ.ne_top h]; infer_instance
  obtain ⟨a, haQ, ha0⟩ := (Submodule.ne_bot_iff _).1 hQ0
  obtain ⟨s, d, hs⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
  have hsa : algebraMap S B s = a * algebraMap S B d := by
    rw [← hs, IsLocalization.mk'_spec]
  have hsQ : algebraMap S B s ∈ Q := by rw [hsa]; exact Q.mul_mem_right _ haQ
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hsa
    rcases mul_eq_zero.1 hsa.symm with h | h
    · exact ha0 h
    · have := (unit_iff d).2 d.2
      exact this.ne_zero h
  obtain ⟨n, z, t, hz, ht, hst⟩ := fac s hs0
  intro b hb
  obtain ⟨p, d, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl b
  have hp : p ∈ P := (IsLocalization.AtPrime.mk'_mem_maximal_iff B P p d).1 hb
  obtain ⟨r, rfl⟩ := of_P hp
  have e : t * mX r ^ (n+1) = s * mX (C z⁻¹ * r ^ (n+1)) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, mX, hst]
    have : C z * C z⁻¹ = (1 : ℂ[X]) := by rw [← C_mul, mul_inv_cancel₀ hz, C_1]
    linear_combination (-(X ^ (n+1) * r^(n+1) * (t : ℂ[X]))) * this
  have h1 : algebraMap S B t * algebraMap S B (mX r) ^ (n+1) ∈ Q := by
    rw [← map_pow, ← map_mul, e, map_mul]; exact Q.mul_mem_right _ hsQ
  have h2 : algebraMap S B (mX r) ∈ Q := by
    rcases hQ.mem_or_mem h1 with h | h
    · exact absurd (Q.eq_top_of_isUnit_mem h ((unit_iff t).2 ht)) hQ.ne_top
    · exact hQ.mem_of_pow_mem _ h
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  exact Q.mul_mem_right _ h2

lemma notField : ¬ IsField B := by
  rw [isField_iff_maximalIdeal_eq]
  intro h
  have := (mem_max _).2 (mX_mem 1)
  rw [h, Ideal.mem_bot, map_eq_zero_iff _ inj] at this
  have := congrArg Subtype.val this
  simp [mX] at this

lemma gen (a : B) (ha : a ∈ maximalIdeal B) : ∃ u v, a = u * algebraMap S B (mX 1) +
    v * algebraMap S B (mX (C Complex.I)) := by
  obtain ⟨p, d, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
  have hp : p ∈ P := (IsLocalization.AtPrime.mk'_mem_maximal_iff B P p d).1 ha
  obtain ⟨r, rfl⟩ := of_P hp
  have e : mX r = (algebraMap ℝ S (r.coeff 0).re + mX (divX r)) * mX 1 +
      algebraMap ℝ S (r.coeff 0).im * mX (C Complex.I) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, mX, Subalgebra.coe_algebraMap,
      Polynomial.algebraMap_apply, Complex.coe_algebraMap]
    conv_lhs => rw [← X_mul_divX_add r, ← Complex.re_add_im (r.coeff 0)]
    simp only [map_add, map_mul]
    ring
  rw [IsLocalization.mk'_eq_mul_mk'_one, e, map_add, map_mul, map_mul]
  exact ⟨algebraMap S B (algebraMap ℝ S (r.coeff 0).re + mX (divX r)) * IsLocalization.mk' B 1 d,
    algebraMap S B (algebraMap ℝ S (r.coeff 0).im) * IsLocalization.mk' B 1 d, by ring⟩

lemma notdvd : algebraMap S B (mX (C Complex.I)) ∉ Ideal.span {algebraMap S B (mX 1)} := by
  intro h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h
  obtain ⟨p, d, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
  have h1 : algebraMap S B (p * mX 1) = algebraMap S B (d * mX (C Complex.I)) := by
    rw [map_mul, map_mul, ← ha, ← IsLocalization.mk'_spec B p d]; ring
  have h2 := congrArg Subtype.val (inj h1)
  simp only [Subalgebra.coe_mul, mX] at h2
  have h3 : (p : ℂ[X]) = ((d : S) : ℂ[X]) * C Complex.I := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℂ))
    linear_combination h2
  have h4 := congrArg (fun q => (Polynomial.coeff q 0)) h3
  simp only [mul_coeff_zero, coeff_C_zero] at h4
  have h5 := mem_S.1 p.2
  have h6 := mem_S.1 (d : S).2
  have h7 : (d : S) ∉ P := d.2
  rw [mem_P] at h7
  apply h7
  rw [h4] at h5
  apply Complex.ext
  · simpa using h5
  · simpa using h6

lemma sq_mem : algebraMap S B (mX (C Complex.I)) * algebraMap S B (mX (C Complex.I)) ∈
    Ideal.span {algebraMap S B (mX 1)} := by
  refine Ideal.mem_span_singleton'.2 ⟨-algebraMap S B (mX 1), ?_⟩
  rw [← map_mul, ← map_neg, ← map_mul]
  congr 1
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_neg, mX]
  have : C Complex.I * C Complex.I = (-1 : ℂ[X]) := by
    rw [← C_mul, Complex.I_mul_I]; simp
  linear_combination -(X ^ 2) * this

lemma exF (R : Type) [CommRing R] [IsDomain R] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra R K), IsFractionRing R K :=
  ⟨FractionRing R, inferInstance, inferInstance, inferInstance⟩

section two
variable {F : Type} [Field F] [Algebra B F] [IsFractionRing B F]

variable (F) in
noncomputable def j (s : S) : F := algebraMap B F (algebraMap S B s)

lemma j_ne {s : S} (hs : s ≠ 0) : j F s ≠ 0 := by
  have h : algebraMap S B s ≠ 0 := by rwa [Ne, map_eq_zero_iff _ inj]
  exact (map_ne_zero_iff _ (IsFractionRing.injective B F)).2 h

omit [IsFractionRing B F] in
lemma j_mul (s t : S) : j F (s * t) = j F s * j F t := by
  rw [j, map_mul, map_mul]; rfl
omit [IsFractionRing B F] in
lemma j_pow (s : S) (n : ℕ) : j F (s ^ n) = j F s ^ n := by
  rw [j, map_pow, map_pow]; rfl

lemma mX_ne {q : ℂ[X]} (hq : q ≠ 0) : mX q ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  simp [mX, hq] at this

lemma L_x : L B (j F (mX 1)) = 2 := by
  have h : algebraMap S B (mX 1) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ inj]; exact mX_ne one_ne_zero
  exact L_ord (n := 2) h (ord_two ((mem_max _).2 (mX_mem 1)) gen notdvd sq_mem)

lemma L_z {z : ℂ} (hz : z ≠ 0) : Even (L B (j F (mX (C z)))) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
  have e : mX (C w) ^ 2 = mX (C z) * mX 1 := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, mX, ← hw, C_pow]
    ring
  have h := congrArg (fun s => L B (j F s)) e
  simp only [j_mul, j_pow] at h
  rw [L_pow, L_mul (j_ne (mX_ne (by simpa using hz))) (j_ne (mX_ne one_ne_zero)), L_x] at h
  push_cast at h
  exact ⟨L B (j F (mX (C w))) - 1, by omega⟩

lemma L_S {s : S} (hs : s ≠ 0) : Even (L B (j F s)) := by
  obtain ⟨n, z, t, hz, ht, hst⟩ := fac s hs
  have ht0 : t ≠ 0 := by rintro rfl; exact ht P.zero_mem
  have e : s * mX 1 = mX (C z) * mX 1 ^ n * t := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, mX, hst]
    ring
  have h1 := j_ne (F := F) (mX_ne (one_ne_zero (α := ℂ[X])))
  have h2 := j_ne (F := F) (mX_ne (q := C z) (by simpa using hz))
  have h := congrArg (fun s => L B (j F s)) e
  simp only [j_mul, j_pow] at h
  have hu : L B (j F t) = 0 := L_unit ((unit_iff t).2 ht)
  rw [L_mul (j_ne hs) h1, L_mul (mul_ne_zero h2 (pow_ne_zero _ h1)) (j_ne ht0),
    L_mul h2 (pow_ne_zero _ h1), L_pow, L_x, hu] at h
  obtain ⟨k, hk⟩ := L_z (F := F) hz
  exact ⟨k + n - 1, by omega⟩

lemma L_B {b : B} (hb : b ≠ 0) : Even (L B (algebraMap B F b)) := by
  have hi := IsFractionRing.injective B F
  obtain ⟨s, d, hs⟩ := IsLocalization.exists_mk'_eq P.primeCompl b
  have hsa : algebraMap S B s = b * algebraMap S B d := by
    rw [← hs, IsLocalization.mk'_spec]
  have hd := (unit_iff d).2 d.2
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hsa
    exact mul_ne_zero hb hd.ne_zero hsa.symm
  have h := L_S (F := F) hs0
  have hu : L B (algebraMap B F (algebraMap S B d)) = 0 := L_unit hd
  have hm : L B (algebraMap B F b * algebraMap B F (algebraMap S B d)) =
      L B (algebraMap B F b) + L B (algebraMap B F (algebraMap S B d)) :=
    L_mul ((map_ne_zero_iff _ hi).2 hb) ((map_ne_zero_iff _ hi).2 hd.ne_zero)
  rw [j, hsa, map_mul, hm, hu, add_zero] at h
  exact h

lemma image_iff (n : ℤ) : InImage B F n ↔ Even n := by
  constructor
  · rintro ⟨x, hx, h⟩
    rw [L_iff hx] at h
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbF : algebraMap B F b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B F)).2 hb0
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hx (by rw [map_zero, zero_div])
    have h1 := L_mul (A := B) hx hbF
    rw [div_mul_cancel₀ _ hbF, h] at h1
    obtain ⟨k, hk⟩ := L_B (F := F) ha0
    obtain ⟨l, hl⟩ := L_B (F := F) hb0
    exact ⟨k - l, by omega⟩
  · rintro ⟨k, rfl⟩
    have h1 := j_ne (F := F) (mX_ne (one_ne_zero (α := ℂ[X])))
    refine ⟨j F (mX 1) ^ k, zpow_ne_zero _ h1, ?_⟩
    rw [map_zpow₀, (L_iff h1 2).2 L_x, ← WithZero.exp_zsmul]
    congr 1
    rw [smul_eq_mul]; ring
end two

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_290227.main := by
  refine ⟨?_, ?_⟩
  · intro A _ _ _ _ _ K _ _ _ hA
    refine ⟨fun h => ⟨OMA_Helpers.dvr_exact, OMA_Helpers.dvr_image⟩, fun hinf h => ?_⟩
    have hv : ValuationRing A := by
      rw [ValuationRing.iff_isInteger_or_isInteger A K]
      intro x
      by_contra hcon
      rw [not_or] at hcon
      exact OMA_Helpers.val hA hinf h x (fun a ha => hcon.1 ⟨a, ha⟩) (fun a ha => hcon.2 ⟨a, ha⟩)
    exact ((IsDiscreteValuationRing.TFAE A hA).out 0 1).2 hv
  · obtain ⟨F, i1, i2, i3⟩ := OMA_Helpers.exF OMA_Helpers.B
    exact ⟨OMA_Helpers.B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, F, i1, i2, i3, OMA_Helpers.notField, inferInstance, OMA_Helpers.image_iff⟩
