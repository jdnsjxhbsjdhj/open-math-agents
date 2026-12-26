import OMAStatements.S_mo_423043
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_mo_423043

lemma lb_val (K : Type) [CommRing K] : ((lineBundle K : (PowerSeries K)ˣ) : PowerSeries K) = 1 + PowerSeries.X := rfl

lemma toBorel_inj : Function.Injective (toBorel ℤ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  have h1 : toBorel ℤ (toLaurent p) = 0 := by rw [hp, map_mul, hf, zero_mul]
  have h2 : ((p.comp (1 + X) : ℤ[X]) : PowerSeries ℤ) = 0 := by
    rw [← h1, toBorel, LaurentPolynomial.eval₂_toLaurent, lb_val]
    have := Polynomial.hom_eval₂ p (C : ℤ →+* ℤ[X]) (coeToPowerSeries.ringHom) (1 + X)
    simp only [coeToPowerSeries.ringHom_apply] at this
    rw [Polynomial.comp, this]
    congr 1
    · ext; simp
    · simp
  have h3 : p.comp (1 + X) = 0 := by exact_mod_cast h2
  have h4 : p = 0 := by
    have := congrArg (fun q : ℤ[X] => q.comp (X - 1)) h3
    simpa [Polynomial.comp_assoc] using this
  rw [h4, map_zero] at hp
  exact ((LaurentPolynomial.isUnit_T (R := ℤ) n).mul_left_eq_zero).1 hp.symm

lemma toBorel_not_surj : ¬ Function.Surjective (toBorel ℤ) := by
  intro hs
  have hu : IsUnit (1 + 2 * PowerSeries.X : PowerSeries ℤ) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  obtain ⟨g, rfl⟩ := hs u
  have h1 : (2 * LaurentPolynomial.T 1 - 1) * g = 1 := by
    apply toBorel_inj
    rw [map_mul, map_one, ← hu]
    congr 1
    rw [map_sub, map_mul, map_one, map_ofNat]
    have : toBorel ℤ (LaurentPolynomial.T 1) = 1 + PowerSeries.X := by
      rw [toBorel, LaurentPolynomial.eval₂_T, zpow_one, lb_val]
    rw [this]; ring
  have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) h1
  rw [map_mul, map_one, map_sub, map_mul, map_one, map_ofNat, LaurentPolynomial.eval₂_T] at h2
  simp at h2
  omega

lemma toBorel_C (a : ℤ) : toBorel ℤ (LaurentPolynomial.C a) = PowerSeries.C a := by
  simp [toBorel]

lemma assoc_nat (n : ℕ) (hn : n ≠ 0) :
    Associated ((1 + PowerSeries.X : PowerSeries ℂ) ^ n - 1) PowerSeries.X := by
  have h := mul_geom_sum (1 + PowerSeries.X : PowerSeries ℂ) n
  have hu : IsUnit (∑ i ∈ Finset.range n, (1 + PowerSeries.X : PowerSeries ℂ) ^ i) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hn]
  rw [← h, add_sub_cancel_left]
  exact (associated_mul_unit_left _ _ hu)

lemma euler_neg (n : ℤ) : Associated (euler ℂ n) (euler ℂ (-n)) := by
  have hu : IsUnit (-LaurentPolynomial.T (-n) : LaurentPolynomial ℂ) :=
    (LaurentPolynomial.isUnit_T _).neg
  have : euler ℂ (-n) = euler ℂ n * (-LaurentPolynomial.T (-n)) := by
    unfold euler
    have : (LaurentPolynomial.T n * LaurentPolynomial.T (-n) : LaurentPolynomial ℂ) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    linear_combination this
  rw [this]
  exact (associated_mul_unit_left _ _ hu).symm

lemma euler_nat (n : ℕ) (hn : n ≠ 0) :
    Associated (toBorel ℂ (euler ℂ n)) PowerSeries.X := by
  have : toBorel ℂ (euler ℂ n) = (1 + PowerSeries.X : PowerSeries ℂ) ^ n - 1 := by
    rw [euler, map_sub, map_one, toBorel, LaurentPolynomial.eval₂_T_n, lb_val]
  rw [this]; exact assoc_nat n hn

lemma euler_borel (n : ℤ) (hn : n ≠ 0) :
    Associated (toBorel ℂ (euler ℂ n)) PowerSeries.X := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact euler_nat k (by simpa using hn)
  · exact ((euler_neg k).symm.map (toBorel ℂ)).trans (euler_nat k (by simpa using hn))

lemma dvd_of_dvd (m n : ℤ) (h : euler ℂ m ∣ euler ℂ n) : m ∣ n := by
  have key : ∃ z : ℂˣ, ∀ l : ℤ, z ^ l = 1 ↔ m ∣ l := by
    by_cases hm : m = 0
    · subst hm
      refine ⟨Units.mk0 2 two_ne_zero, fun l => ?_⟩
      rw [zero_dvd_iff]
      constructor
      · intro hl
        have h1 : ((2:ℂ)) ^ l = 1 := by simpa using congrArg Units.val hl
        have h2 : ((2:ℝ)) ^ l = 1 := by
          have := congrArg norm h1
          simpa using this
        exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h2
      · rintro rfl; simp
    · have hz := Complex.isPrimitiveRoot_exp m.natAbs (by simpa using hm)
      obtain ⟨u, hu⟩ := hz.isUnit (by simpa using hm)
      rw [← hu, IsPrimitiveRoot.coe_units_iff] at hz
      refine ⟨u, fun l => ?_⟩
      rw [hz.zpow_eq_one_iff_dvd, Int.natAbs_dvd]
  obtain ⟨z, hz⟩ := key
  have h2 := map_dvd (LaurentPolynomial.eval₂ (RingHom.id ℂ) z) h
  simp only [euler, map_sub, map_one, LaurentPolynomial.eval₂_T] at h2
  rw [(hz m).2 dvd_rfl, Units.val_one, sub_self, zero_dvd_iff, sub_eq_zero] at h2
  exact (hz n).1 (Units.ext h2)

lemma root_pow (n : ℕ) : (AdjoinRoot.root (X ^ n - 1 : ℤ[X])) ^ n = 1 := by
  have := AdjoinRoot.mk_self (f := (X ^ n - 1 : ℤ[X]))
  rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at this
  exact this

lemma haus (p k : ℕ) (hp : p.Prime) :
    IsHausdorff (augmentation (p ^ k)) (RepCyclic (p ^ k)) := by
  constructor
  intro x hx
  have hn : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  obtain ⟨r, hr⟩ : ∃ r, (AdjoinRoot.root (X ^ (p ^ k) - 1 : ℤ[X]) - 1) ^ (p ^ k) = (p : RepCyclic (p ^ k)) * r := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp
      (AdjoinRoot.root (X ^ (p ^ k) - 1 : ℤ[X]) - 1) 1 k
    rw [sub_add_cancel, root_pow, one_pow] at hr
    refine ⟨-((AdjoinRoot.root (X ^ (p ^ k) - 1 : ℤ[X]) - 1) * 1 * r), ?_⟩
    linear_combination -hr
  have hd : ∀ j : ℕ, ∃ y : RepCyclic (p ^ k), x = ((p:ℤ) ^ j) • y := by
    intro j
    have h := hx (p ^ k * j)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, augmentation, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, pow_mul, hr, mul_pow] at h
    obtain ⟨c, rfl⟩ := h
    exact ⟨r ^ j * c, by rw [zsmul_eq_mul]; push_cast; ring⟩
  have hm : (X ^ (p ^ k) - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 hn
  let b := (AdjoinRoot.powerBasis' hm).basis
  apply b.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  obtain ⟨y, hy⟩ := hd (b.repr x i).natAbs
  have h1 : (p:ℤ) ^ (b.repr x i).natAbs ∣ b.repr x i := by
    refine ⟨b.repr y i, ?_⟩
    conv_lhs => rw [hy]
    rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  apply Int.eq_zero_of_abs_lt_dvd h1
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_pow_self hp.one_lt

lemma not_haus (n : ℕ) (hn : 0 < n) (h : IsHausdorff (augmentation n) (RepCyclic n))
    (hc : (cyclotomic n ℤ).eval 1 = 1) : False := by
  obtain ⟨q, hq⟩ : (X - 1 : ℤ[X]) ∣ cyclotomic n ℤ - 1 := by
    have := (dvd_iff_isRoot (p := cyclotomic n ℤ - 1) (a := 1)).2 (by simp [hc])
    simpa using this
  obtain ⟨g, hg⟩ := cyclotomic.dvd_X_pow_sub_one n ℤ
  have hm : (X ^ n - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 hn.ne'
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hm.ne_zero (by rw [hg, mul_zero])
  set φ := AdjoinRoot.mk (X ^ n - 1 : ℤ[X]) with hφ
  have e1 : φ g = (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) - 1) * (- φ q) * φ g := by
    have h1 : φ (cyclotomic n ℤ * g) = 0 := by rw [← hg]; exact AdjoinRoot.mk_self
    have h2 : cyclotomic n ℤ = 1 + (X - 1) * q := by rw [← hq]; ring
    rw [h2, map_mul, map_add, map_mul, map_sub, map_one, hφ, AdjoinRoot.mk_X, ← hφ] at h1
    linear_combination h1
  have e2 : ∀ j : ℕ, φ g ∈ augmentation n ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [e1, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)) ih
  have e3 : φ g = 0 := by
    apply h.haus
    intro j
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact e2 j
  rw [hφ, AdjoinRoot.mk_eq_zero] at e3
  have h3 := natDegree_le_of_dvd e3 hg0
  have h4 := congrArg natDegree hg
  rw [natDegree_mul (cyclotomic_ne_zero n ℤ) hg0, natDegree_cyclotomic] at h4
  have := Nat.totient_pos.2 hn
  omega

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_423043.main := by
  refine ⟨⟨toBorel_inj, toBorel_not_surj, fun f => ?_⟩, ⟨euler_borel, fun m n => ?_⟩, fun n hn => ?_⟩
  · exact exists_congr fun a => by rw [← toBorel_C, toBorel_inj.eq_iff]
  · constructor
    · intro h
      exact Int.natAbs_eq_natAbs_iff.1
        (Int.natAbs_eq_of_dvd_dvd (dvd_of_dvd _ _ h.dvd) (dvd_of_dvd _ _ h.symm.dvd))
    · rintro (rfl | rfl)
      · exact Associated.refl _
      · exact (euler_neg n).symm
  · rw [AdicCompletion.of_injective_iff]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      refine not_haus n hn h (Polynomial.eval_one_cyclotomic_not_prime_pow ?_)
      intro p hp k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact hc.1 (by simpa using hk.symm)
      · exact hc.2 ((isPrimePow_nat_iff n).2 ⟨p, k, hp, hk0, hk⟩)
    · rintro (rfl | h)
      · exact haus 2 0 Nat.prime_two
      · obtain ⟨p, k, hp, -, rfl⟩ := (isPrimePow_nat_iff n).1 h
        exact haus p k hp
