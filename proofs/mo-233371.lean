import OMAStatements.S_mo_233371
import Mathlib

namespace OMA.P_mo_233371

open OMA.S_mo_233371

private lemma kummerPoly_monic {A : Type u} [CommRing A] (a : A) {e : ℕ} (he : 1 ≤ e) :
    (Polynomial.X ^ e - Polynomial.C a : Polynomial A).Monic :=
  Polynomial.monic_X_pow_sub_C a (by omega)

private lemma kummerPoly_natDegree {A : Type u} [CommRing A] [Nontrivial A] (a : A)
    {e : ℕ} (_he : 1 ≤ e) :
    (Polynomial.X ^ e - Polynomial.C a : Polynomial A).natDegree = e :=
  Polynomial.natDegree_X_pow_sub_C (n := e) (r := a)

private noncomputable def kummerPB {A : Type u} [CommRing A] [Nontrivial A] (a : A)
    {e : ℕ} (he : 1 ≤ e) : PowerBasis A (KummerExt A a e) :=
  (AdjoinRoot.powerBasis' (kummerPoly_monic a he)).map
    (AlgEquiv.refl : AdjoinRoot (Polynomial.X ^ e - Polynomial.C a) ≃ₐ[A] KummerExt A a e)

private lemma kummerGen_pow {A : Type u} [CommRing A] (a : A) (e : ℕ) :
    kummerGen A a e ^ e = algebraMap A (KummerExt A a e) a := by
  change Ideal.Quotient.mk _ (Polynomial.X ^ e) = Ideal.Quotient.mk _ (Polynomial.C a)
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span (Set.mem_singleton _)

private noncomputable def kummerQuotEquiv {A : Type u} [CommRing A] (a : A)
    {e : ℕ} (he : 1 ≤ e) :
    (KummerExt A a e ⧸ Ideal.span ({kummerGen A a e} : Set (KummerExt A a e))) ≃+*
      (A ⧸ Ideal.span ({a} : Set A)) := by
  let I : Ideal (Polynomial A) := Ideal.span {Polynomial.X ^ e - Polynomial.C a}
  let J : Ideal (Polynomial A) := Ideal.span {Polynomial.X, Polynomial.C a}
  have hmap : Ideal.map (Ideal.Quotient.mk I) J =
      Ideal.span ({kummerGen A a e} : Set (KummerExt A a e)) := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨p, hp, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact Ideal.subset_span (Set.mem_singleton _)
      · have hCa : Ideal.Quotient.mk I (Polynomial.C a) = kummerGen A a e ^ e :=
          (kummerGen_pow a e).symm
        rw [hCa]
        exact Ideal.mem_span_singleton.mpr (dvd_pow_self _ (by omega))
    · rw [Ideal.span_le]
      rintro _ rfl
      exact Ideal.subset_span ⟨Polynomial.X, by simp, rfl⟩
  have hIJ : I ≤ J := by
    rw [Ideal.span_le]
    rintro _ rfl
    have hXe : (Polynomial.X : Polynomial A) ^ e ∈ J :=
      Ideal.pow_mem_of_mem J (Ideal.subset_span (by simp)) e (by omega)
    exact J.sub_mem hXe (Ideal.subset_span (by simp))
  let e1 : (KummerExt A a e ⧸ Ideal.span ({kummerGen A a e} : Set (KummerExt A a e))) ≃+*
      (Polynomial A ⧸ J) :=
    (Ideal.quotEquivOfEq hmap.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hIJ)
  let ev : Polynomial A →+* A ⧸ Ideal.span ({a} : Set A) :=
    (Ideal.Quotient.mk _).comp (Polynomial.evalRingHom 0)
  have hsurj : Function.Surjective ev := fun x => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Polynomial.C r, by simp [ev]⟩
  have hker : RingHom.ker ev = J := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have h0 : p.eval 0 ∈ Ideal.span ({a} : Set A) := Ideal.Quotient.eq_zero_iff_mem.mp hp
      have hsplit : p = Polynomial.X * p.divX + Polynomial.C (p.eval 0) := by
        rw [← Polynomial.coeff_zero_eq_eval_zero]; exact (Polynomial.X_mul_divX_add p).symm
      rw [hsplit]
      refine J.add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))) ?_
      rw [Ideal.mem_span_singleton] at h0
      obtain ⟨r, hr⟩ := h0
      rw [hr, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · change Ideal.Quotient.mk _ (Polynomial.eval 0 Polynomial.X) = 0; simp
      · change Ideal.Quotient.mk _ (Polynomial.eval 0 (Polynomial.C a)) = 0
        simp
  let e2 : (Polynomial A ⧸ J) ≃+* (A ⧸ Ideal.span ({a} : Set A)) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  exact e1.trans e2

private lemma kummer_domain_and_prime {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (a : A) {e : ℕ} (he : 1 ≤ e) (hp : Prime a) :
    IsDomain (KummerExt A a e) ∧ Prime (kummerGen A a e) := by
  let C := KummerExt A a e
  let t := kummerGen A a e
  let pb := kummerPB a he
  have hdim : pb.dim = e := by
    change (Polynomial.X ^ e - Polynomial.C a : Polynomial A).natDegree = e
    exact kummerPoly_natDegree a he
  have ha_ne : a ≠ 0 := hp.ne_zero
  have hsmul : ∀ (r : A) (x : C), r • x = algebraMap A C r * x := fun r x => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (r • p) = Ideal.Quotient.mk _ (Polynomial.C r) * Ideal.Quotient.mk _ p
    rw [← map_mul, Polynomial.smul_eq_C_mul]
  have ha_nzd : ∀ x : C, algebraMap A C a * x = 0 → x = 0 := by
    intro x hx
    apply pb.basis.repr.injective
    ext i
    have hmul : pb.basis.repr (a • x) i = 0 := by
      have : a • x = 0 := by rw [hsmul]; exact hx
      rw [this, map_zero, Finsupp.zero_apply]
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hmul
    rw [map_zero, Finsupp.zero_apply]
    exact (mul_eq_zero.mp hmul).resolve_left ha_ne
  have ht_nzd : ∀ x : C, t * x = 0 → x = 0 := by
    intro x hx
    apply ha_nzd x
    have hpow_eq : t ^ e = algebraMap A C a := kummerGen_pow a e
    have hpe : t ^ (e - 1) * t = t ^ e := by
      calc t ^ (e - 1) * t = t ^ ((e - 1) + 1) := (pow_succ t (e - 1)).symm
        _ = t ^ e := congrArg (fun k => t ^ k) (Nat.sub_add_cancel he)
    calc algebraMap A C a * x = t ^ e * x := by rw [hpow_eq]
      _ = (t ^ (e - 1) * t) * x := by rw [hpe]
      _ = t ^ (e - 1) * (t * x) := by ring
      _ = 0 := by rw [hx, mul_zero]
  have hquot_dom : IsDomain (C ⧸ Ideal.span ({t} : Set C)) := by
    haveI : (Ideal.span ({a} : Set A)).IsPrime :=
      (Ideal.span_singleton_prime ha_ne).mpr hp
    haveI : IsDomain (A ⧸ Ideal.span ({a} : Set A)) := Ideal.Quotient.isDomain _
    exact (kummerQuotEquiv a he).toMulEquiv.isDomain _
  have ht_prime_ideal : (Ideal.span ({t} : Set C)).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp hquot_dom
  have ht_ne : t ≠ 0 := fun h0 => by
    have hpow_eq : t ^ e = algebraMap A C a := kummerGen_pow a e
    have ha0 : algebraMap A C a = 0 := by
      calc algebraMap A C a = t ^ e := hpow_eq.symm
        _ = 0 ^ e := by rw [h0]
        _ = 0 := zero_pow (by omega)
    have h1 : (1 : C) = 0 := ha_nzd 1 (by rw [ha0, zero_mul])
    have h10 : (1 : C ⧸ Ideal.span ({t} : Set C)) = 0 := by
      have := congrArg (Ideal.Quotient.mk (Ideal.span ({t} : Set C))) h1
      simpa using this
    exact not_nontrivial_iff_subsingleton.mpr (subsingleton_of_zero_eq_one h10.symm)
      hquot_dom.toNontrivial
  have ht_prime : Prime t := (Ideal.span_singleton_prime ht_ne).mp ht_prime_ideal
  have hinter : ∀ x : C, (∀ n : ℕ, x ∈ Ideal.span ({t} : Set C) ^ n) → x = 0 := by
    intro x hx
    apply pb.basis.repr.injective
    ext i
    have hi_pow : ∀ k : ℕ, pb.basis.repr x i ∈ Ideal.span ({a} : Set A) ^ k := by
      intro k
      have hk := hx (e * k)
      have hpow_eq : t ^ e = algebraMap A C a := kummerGen_pow a e
      rw [Ideal.span_singleton_pow, pow_mul, hpow_eq, Ideal.mem_span_singleton] at hk
      obtain ⟨y, hy⟩ := hk
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      refine ⟨pb.basis.repr y i, ?_⟩
      have hsm : x = (a ^ k) • y := by rw [hsmul, map_pow]; exact hy
      rw [hsm, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hbot : Ideal.span ({a} : Set A) ≠ ⊤ := fun htop =>
      hp.not_isUnit (Ideal.span_singleton_eq_top.mp htop)
    have hinf : (⨅ k : ℕ, Ideal.span ({a} : Set A) ^ k) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isDomain _ hbot
    have hmem : pb.basis.repr x i ∈ (⨅ k : ℕ, Ideal.span ({a} : Set A) ^ k) :=
      Ideal.mem_iInf.mpr hi_pow
    rw [hinf] at hmem
    rw [map_zero, Finsupp.zero_apply]
    exact Ideal.mem_bot.mp hmem
  have hmax_pow : ∀ x : C, x ≠ 0 → ∃ m : ℕ, ∃ x' : C, x = t ^ m * x' ∧ ¬ t ∣ x' := by
    intro x hx
    have hex : ∃ n : ℕ, x ∉ Ideal.span ({t} : Set C) ^ n := by
      by_contra hall; push Not at hall; exact hx (hinter x hall)
    classical
    let n := Nat.find hex
    have hn_not : x ∉ Ideal.span ({t} : Set C) ^ n := Nat.find_spec hex
    have hn_pos : 1 ≤ n := by
      by_contra h0; push Not at h0
      have hn0 : n = 0 := by omega
      have htop : Ideal.span ({t} : Set C) ^ n = ⊤ := by
        rw [hn0]; exact Ideal.one_eq_top
      exact hn_not (htop ▸ Submodule.mem_top)
    have hm_in : x ∈ Ideal.span ({t} : Set C) ^ (n - 1) := by
      by_contra hnot
      have hle : n ≤ n - 1 := Nat.find_min' hex hnot
      omega
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm_in
    obtain ⟨x', hx'⟩ := hm_in
    refine ⟨n - 1, x', hx', fun ⟨y, hy⟩ => hn_not ?_⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨y, ?_⟩
    calc x = t ^ (n - 1) * x' := hx'
      _ = t ^ (n - 1) * (t * y) := by rw [hy]
      _ = (t ^ (n - 1) * t) * y := by ring
      _ = t ^ n * y := by conv_rhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
  have hno_zd : ∀ x y : C, x * y = 0 → x = 0 ∨ y = 0 := by
    intro x y hxy
    by_contra hne; push Not at hne
    obtain ⟨m, x', hx', hnd1⟩ := hmax_pow x hne.1
    obtain ⟨n, y', hy', hnd2⟩ := hmax_pow y hne.2
    have hpow_mul : t ^ (m + n) * (x' * y') = 0 := by
      rw [pow_add]
      have : t ^ m * x' * (t ^ n * y') = 0 := by rw [← hx', ← hy', hxy]
      linear_combination this
    have hcancel : ∀ k : ℕ, ∀ z : C, t ^ k * z = 0 → z = 0 := by
      intro k
      induction k with
      | zero => intro z hz; simpa using hz
      | succ k ih =>
        intro z hz
        apply ih
        apply ht_nzd
        rw [← mul_assoc, mul_comm t (t ^ k), ← pow_succ]; exact hz
    have h0 : x' * y' = 0 := hcancel (m + n) (x' * y') hpow_mul
    rcases ht_prime.dvd_or_dvd (h0 ▸ dvd_zero t) with h1 | h2
    · exact hnd1 h1
    · exact hnd2 h2
  haveI : Nontrivial C := by
    refine ⟨1, 0, fun h1 => ?_⟩
    have h10 : (1 : C ⧸ Ideal.span ({t} : Set C)) = 0 := by
      have := congrArg (Ideal.Quotient.mk (Ideal.span ({t} : Set C))) h1
      simpa using this
    exact not_nontrivial_iff_subsingleton.mpr (subsingleton_of_zero_eq_one h10.symm)
      hquot_dom.toNontrivial
  haveI : NoZeroDivisors C := ⟨fun {x y} => hno_zd x y⟩
  exact ⟨NoZeroDivisors.to_isDomain C, ht_prime⟩

set_option maxHeartbeats 800000 in
private lemma kummer_isIntegrallyClosed {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (a : A) {e : ℕ} (he : 1 ≤ e) (hu : IsUnit (e : A)) (hp : Prime a) :
    IsIntegrallyClosed (KummerExt A a e) := by
  let C := KummerExt A a e
  let t := kummerGen A a e
  haveI : IsDomain C := (kummer_domain_and_prime a he hp).1
  have ht_prime : Prime t := (kummer_domain_and_prime a he hp).2
  let K := FractionRing A
  let L := FractionRing C
  have hAC_inj : Function.Injective (algebraMap A C) := by
    let pb := kummerPB a he
    have hdim : pb.dim = e := kummerPoly_natDegree a he
    intro r s hrs
    have := congrArg (fun x => pb.basis.repr x ⟨0, by omega⟩) hrs
    have hsmul : ∀ (u : A) (x : C), u • x = algebraMap A C u * x := fun u x => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ (u • p) = Ideal.Quotient.mk _ (Polynomial.C u) * Ideal.Quotient.mk _ p
      rw [← map_mul, Polynomial.smul_eq_C_mul]
    have h1 : ∀ u : A, pb.basis.repr (algebraMap A C u) ⟨0, by omega⟩ = u := fun u => by
      have : algebraMap A C u = u • pb.basis ⟨0, by omega⟩ := by
        rw [PowerBasis.basis_eq_pow, pow_zero, hsmul, mul_one]
      rw [this, map_smul, pb.basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    rwa [h1, h1] at this
  let φKL : K →+* L := IsLocalization.lift (M := nonZeroDivisors A)
    (g := (algebraMap C L).comp (algebraMap A C))
    (fun ⟨r, hr⟩ => by
      apply IsUnit.mk0
      have hr0 : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
      exact fun h => hr0 (hAC_inj (IsFractionRing.injective C L (by
        rw [map_zero]; simpa [RingHom.comp_apply] using h))))
  letI : Algebra K L := φKL.toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.lift_eq (M := nonZeroDivisors A) _ r).symm
  let pb := kummerPB a he
  have hdim : pb.dim = e := kummerPoly_natDegree a he
  let bFun : Fin e → L := fun i => algebraMap C L (t ^ i.1)
  have hpb_gen : pb.gen = t := rfl
  have hlin_ind : LinearIndependent K bFun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨d, hd, hclear⟩ : ∃ d : A, d ≠ 0 ∧ ∀ i : Fin e, ∃ r : A, algebraMap A K r = algebraMap A K d * c i := by
      have hrep : ∀ i : Fin e, ∃ p q : A, q ≠ 0 ∧ c i = algebraMap A K p * (algebraMap A K q)⁻¹ := fun i => by
        obtain ⟨⟨p, ⟨q, hq⟩⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) (c i)
        have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
        refine ⟨p, q, hq0, ?_⟩
        have hqK : algebraMap A K q ≠ 0 := fun h0 => hq0 (IsFractionRing.injective A K (by rwa [map_zero]))
        exact (eq_mul_inv_iff_mul_eq₀ hqK).mpr h
      let qs : Fin e → A := fun i => (hrep i).choose_spec.choose
      let d : A := Finset.univ.prod qs
      refine ⟨d, Finset.prod_ne_zero_iff.mpr fun i _ => (hrep i).choose_spec.choose_spec.1, fun i => ?_⟩
      let p := (hrep i).choose
      have hqeq := (hrep i).choose_spec.choose_spec.2
      have hqi_ne : qs i ≠ 0 := (hrep i).choose_spec.choose_spec.1
      have hdvd : qs i ∣ d := Finset.dvd_prod_of_mem qs (Finset.mem_univ i)
      obtain ⟨w, hw⟩ := hdvd
      refine ⟨w * p, ?_⟩
      have hqK : algebraMap A K (qs i) ≠ 0 := fun h0 => hqi_ne (IsFractionRing.injective A K (by rwa [map_zero]))
      calc algebraMap A K (w * p)
          = algebraMap A K w * algebraMap A K p := map_mul _ _ _
        _ = algebraMap A K w * ((algebraMap A K p * (algebraMap A K (qs i))⁻¹) * algebraMap A K (qs i)) := by
            rw [inv_mul_cancel_right₀ hqK]
        _ = (algebraMap A K (qs i) * algebraMap A K w) * (algebraMap A K p * (algebraMap A K (qs i))⁻¹) := by ring
        _ = algebraMap A K d * c i := by rw [← map_mul, ← hw, ← hqeq]
    let rs : Fin e → A := fun i => (hclear i).choose
    have hrs : ∀ i, algebraMap A K (rs i) = algebraMap A K d * c i := fun i => (hclear i).choose_spec
    have hsmul : ∀ (u : A) (x : C), u • x = algebraMap A C u * x := fun u x => by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ (u • q) = Ideal.Quotient.mk _ (Polynomial.C u) * Ideal.Quotient.mk _ q
      rw [← map_mul, Polynomial.smul_eq_C_mul]
    have hsum0 : ∑ i : Fin e, rs i • pb.basis ⟨i.1, by omega⟩ = 0 := by
      apply IsFractionRing.injective C L
      rw [map_zero, map_sum]
      have : ∑ i : Fin e, algebraMap C L (rs i • pb.basis ⟨i.1, by omega⟩) =
          algebraMap A K d • ∑ i : Fin e, c i • bFun i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [PowerBasis.basis_eq_pow, hpb_gen, hsmul, map_mul,
          ← IsScalarTower.algebraMap_apply A C L, IsScalarTower.algebraMap_apply A K L,
          hrs i, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      rw [this, hc, smul_zero]
    have hrs0 : ∀ i : Fin e, rs i = 0 := fun i => by
      have := congrArg (fun x => pb.basis.repr x ⟨i.1, by omega⟩) hsum0
      rw [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply] at this
      rw [Finset.sum_eq_single i] at this
      · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, pb.basis.repr_self,
          Finsupp.single_eq_same, mul_one] at this
        exact this
      · intro j _ hji
        have hne : (⟨j.1, by omega⟩ : Fin pb.dim) ≠ ⟨i.1, by omega⟩ :=
          fun H => hji (Fin.ext (congrArg (fun z : Fin pb.dim => z.val) H))
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, pb.basis.repr_self,
          Finsupp.single_eq_of_ne hne.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hdK : algebraMap A K d ≠ 0 := fun h0 => hd (IsFractionRing.injective A K (by rwa [map_zero]))
    intro i
    have := hrs i
    rw [hrs0 i, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hdK
  have hspan_top : Submodule.span K (Set.range bFun) = ⊤ := by
    let S : Subalgebra K L :=
      { carrier := (Submodule.span K (Set.range bFun) : Set L)
        add_mem' := fun ha hb => Submodule.add_mem _ ha hb
        zero_mem' := Submodule.zero_mem _
        algebraMap_mem' := fun r => by
          have : algebraMap K L r = r • bFun ⟨0, by omega⟩ := by simp [bFun, Algebra.smul_def]
          rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
        mul_mem' := fun {x y} hx hy => by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨i, rfl⟩
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨j, rfl⟩
              change algebraMap C L (t ^ i.1) * algebraMap C L (t ^ j.1) ∈ _
              rw [← map_mul, ← pow_add]
              by_cases hlt : i.1 + j.1 < e
              · exact Submodule.subset_span ⟨⟨i.1 + j.1, hlt⟩, rfl⟩
              · rw [show i.1 + j.1 = e + (i.1 + j.1 - e) by omega, pow_add,
                  kummerGen_pow a e, map_mul, ← IsScalarTower.algebraMap_apply A C L,
                  IsScalarTower.algebraMap_apply A K L, ← Algebra.smul_def]
                exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1 + j.1 - e, by omega⟩, rfl⟩)
            · rw [mul_zero]; exact Submodule.zero_mem _
            · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
            · intro r u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
          · rw [zero_mul]; exact Submodule.zero_mem _
          · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
          · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu }
    have hC_in : ∀ c : C, algebraMap C L c ∈ S := fun c => by
      have hc := pb.basis.sum_repr c
      rw [← hc, map_sum]
      refine S.sum_mem fun i _ => ?_
      rw [PowerBasis.basis_eq_pow, hpb_gen, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply A C L, IsScalarTower.algebraMap_apply A K L,
        ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1, by omega⟩, rfl⟩)
    apply top_unique
    intro x _
    obtain ⟨⟨c, ⟨d, hd⟩⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors C) x
    have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
    haveI : FiniteDimensional K S :=
      Module.Finite.span_of_finite K (Set.finite_range bFun)
    have hdS_mem : (⟨algebraMap C L d, hC_in d⟩ : S) ≠ 0 := fun h0 =>
      hd0 (IsFractionRing.injective C L (by rw [map_zero]; exact congrArg Subtype.val h0))
    have hmul_inj : Function.Injective (LinearMap.mulLeft K (⟨algebraMap C L d, hC_in d⟩ : S)) :=
      fun u v huv => Subtype.ext (mul_left_cancel₀ (fun h0 => hdS_mem (Subtype.ext h0)) (congrArg Subtype.val huv))
    have hmul_surj : Function.Surjective (LinearMap.mulLeft K (⟨algebraMap C L d, hC_in d⟩ : S)) :=
      LinearMap.injective_iff_surjective.mp hmul_inj
    obtain ⟨⟨z, hz⟩, hz_eq⟩ := hmul_surj ⟨algebraMap C L c, hC_in c⟩
    have hxz : x = z := by
      have hdL : algebraMap C L d ≠ 0 := fun h0 => hdS_mem (Subtype.ext h0)
      apply mul_right_cancel₀ hdL
      calc x * algebraMap C L d = algebraMap C L c := hx
        _ = algebraMap C L d * z := (congrArg Subtype.val hz_eq).symm
        _ = z * algebraMap C L d := mul_comm _ _
    rw [hxz]; exact hz
  let bL : Module.Basis (Fin e) K L := Module.Basis.mk hlin_ind (by rw [hspan_top])
  have hbL_apply : ∀ i : Fin e, bL i = algebraMap C L (t ^ i.1) := fun i => by
    simp [bL, bFun]
  haveI : FiniteDimensional K L := Module.Finite.of_basis bL
  have htrace_pow : ∀ j : ℕ, j < 2 * e →
      Algebra.trace K L (algebraMap C L (t ^ j)) =
        if j = 0 then (e : K) else if j = e then (e : K) * algebraMap A K a else 0 := by
    intro j hj
    rw [Algebra.trace_eq_matrix_trace bL, Matrix.trace]
    by_cases hj0 : j = 0
    · rw [if_pos hj0, hj0, pow_zero, map_one]
      have h1 : ∀ i : Fin e,
          Algebra.leftMulMatrix bL (1 : L) i i = 1 := fun i => by
        rw [Algebra.leftMulMatrix_eq_repr_mul, one_mul, bL.repr_self, Finsupp.single_eq_same]
      simp [Matrix.diag, h1]
    · by_cases hje : j = e
      · rw [if_neg hj0, if_pos hje, hje, kummerGen_pow a e,
          ← IsScalarTower.algebraMap_apply A C L, IsScalarTower.algebraMap_apply A K L]
        have hent : ∀ i : Fin e,
            Algebra.leftMulMatrix bL (algebraMap K L (algebraMap A K a)) i i = algebraMap A K a := fun i => by
          rw [Algebra.leftMulMatrix_eq_repr_mul, ← Algebra.smul_def, map_smul,
            bL.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        simp [Matrix.diag, hent]
      · rw [if_neg hj0, if_neg hje]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, hbL_apply, ← map_mul, ← pow_add]
        by_cases hlt : j + i.1 < e
        · have hne : (⟨j + i.1, hlt⟩ : Fin e) ≠ i := fun H => hj0 (by have := congrArg Fin.val H; dsimp at this; omega)
          rw [← hbL_apply ⟨j + i.1, hlt⟩, bL.repr_self, Finsupp.single_eq_of_ne hne.symm]
        · by_cases hlt2 : j + i.1 - e < e
          · rw [show j + i.1 = e + (j + i.1 - e) by omega, pow_add, kummerGen_pow a e,
              map_mul, ← IsScalarTower.algebraMap_apply A C L, IsScalarTower.algebraMap_apply A K L,
              ← Algebra.smul_def, ← hbL_apply ⟨j + i.1 - e, hlt2⟩, map_smul,
              bL.repr_self, Finsupp.smul_apply]
            have hne : (⟨j + i.1 - e, hlt2⟩ : Fin e) ≠ i := fun H =>
              hje (by have := congrArg Fin.val H; dsimp at this; omega)
            rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
          · rw [show j + i.1 = 2 * e + (j + i.1 - 2 * e) by omega, pow_add,
              show 2 * e = e + e by omega, pow_add, kummerGen_pow a e,
              ← map_mul (algebraMap A C), map_mul, ← IsScalarTower.algebraMap_apply A C L,
              IsScalarTower.algebraMap_apply A K L, ← Algebra.smul_def,
              show j + i.1 - (e + e) = j + i.1 - 2 * e by omega,
              ← hbL_apply ⟨j + i.1 - 2 * e, by omega⟩, map_smul,
              bL.repr_self, Finsupp.smul_apply]
            have hne : (⟨j + i.1 - 2 * e, by omega⟩ : Fin e) ≠ i := fun H => by
              have := congrArg Fin.val H; dsimp at this; omega
            rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
  rw [isIntegrallyClosed_iff L]
  intro x hx
  haveI : Module.Finite A C := Module.Finite.of_basis pb.basis
  have hC_int : Algebra.IsIntegral A C := Algebra.IsIntegral.of_finite A C
  have hxA : IsIntegral A x :=
    isIntegral_trans (R := A) (A := C) x (show IsIntegral C x from hx)
  let bs : Fin e → K := fun i => bL.repr x i
  have hx_sum : x = ∑ i : Fin e, bs i • bL i := (bL.sum_repr x).symm
  have htrace_int : ∀ y : L, IsIntegral A y → ∃ r : A, algebraMap A K r = Algebra.trace K L y := by
    intro y hy
    have hti : IsIntegral A (Algebra.trace K L y) := Algebra.isIntegral_trace hy
    exact (isIntegrallyClosed_iff K).mp inferInstance hti
  obtain ⟨u, hu_eq⟩ := hu
  have huK : algebraMap A K (e : A) = (e : K) := by simp
  have he_ne : (e : K) ≠ 0 := by
    rw [← huK]
    intro h0
    have he0 : (e : A) = 0 := IsFractionRing.injective A K (by rwa [map_zero])
    exact absurd (by rw [← hu_eq] at he0; exact Units.ne_zero u he0) (by tauto)
  have hax_mem : algebraMap C L (t ^ e) * x ∈ Set.range (algebraMap C L) := by
    have hcoef : ∀ i : Fin e, ∃ c : A, algebraMap A K c = algebraMap A K a * bs i := by
      intro i
      by_cases hi0 : i.1 = 0
      · obtain ⟨r, hr⟩ := htrace_int x hxA
        have htr : Algebra.trace K L x = (e : K) * bs i := by
          rw [hx_sum, map_sum, Finset.sum_eq_single i]
          · rw [map_smul, hbL_apply, htrace_pow i.1 (by omega), if_pos hi0, smul_eq_mul, mul_comm]
          · intro j _ hji
            rw [map_smul, hbL_apply, htrace_pow j.1 (by omega),
              if_neg (fun h0 => hji (Fin.ext (by omega))),
              if_neg (by omega), smul_zero]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        refine ⟨a * ((u⁻¹ : Aˣ) : A) * r, ?_⟩
        have hbi : bs i = algebraMap A K ((u⁻¹ : Aˣ) : A) * algebraMap A K r := by
          have : algebraMap A K ((u⁻¹ : Aˣ) : A) * (e : K) = 1 := by
            rw [← huK, ← hu_eq, ← map_mul, Units.inv_mul, map_one]
          calc bs i = (algebraMap A K ((u⁻¹ : Aˣ) : A) * (e : K)) * bs i := by rw [this, one_mul]
            _ = algebraMap A K ((u⁻¹ : Aˣ) : A) * ((e : K) * bs i) := by ring
            _ = algebraMap A K ((u⁻¹ : Aˣ) : A) * Algebra.trace K L x := by rw [htr]
            _ = algebraMap A K ((u⁻¹ : Aˣ) : A) * algebraMap A K r := by rw [hr]
        rw [hbi, map_mul, map_mul]; ring
      · have hyt : IsIntegral A (x * algebraMap C L (t ^ (e - i.1))) :=
          hxA.mul (IsIntegral.map (IsScalarTower.toAlgHom A C L) (hC_int.isIntegral _))
        obtain ⟨r, hr⟩ := htrace_int _ hyt
        have htr : Algebra.trace K L (x * algebraMap C L (t ^ (e - i.1))) =
            (e : K) * algebraMap A K a * bs i := by
          rw [hx_sum, Finset.sum_mul, map_sum, Finset.sum_eq_single i]
          · rw [smul_mul_assoc, map_smul, hbL_apply, ← map_mul, ← pow_add,
              show i.1 + (e - i.1) = e by omega, htrace_pow e (by omega),
              if_neg (by omega), if_pos rfl, smul_eq_mul, mul_comm]
          · intro j _ hji
            rw [smul_mul_assoc, map_smul, hbL_apply, ← map_mul, ← pow_add,
              htrace_pow (j.1 + (e - i.1)) (by omega),
              if_neg (by omega), if_neg (by
                intro heq; apply hji; apply Fin.ext; omega), smul_zero]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        refine ⟨((u⁻¹ : Aˣ) : A) * r, ?_⟩
        have : algebraMap A K ((u⁻¹ : Aˣ) : A) * (e : K) = 1 := by
          rw [← huK, ← hu_eq, ← map_mul, Units.inv_mul, map_one]
        calc algebraMap A K (((u⁻¹ : Aˣ) : A) * r)
            = algebraMap A K ((u⁻¹ : Aˣ) : A) * Algebra.trace K L (x * algebraMap C L (t ^ (e - i.1))) := by
              rw [map_mul, hr]
          _ = (algebraMap A K ((u⁻¹ : Aˣ) : A) * (e : K)) * (algebraMap A K a * bs i) := by
              rw [htr]; ring
          _ = algebraMap A K a * bs i := by rw [this, one_mul]
    let cs : Fin e → A := fun i => (hcoef i).choose
    refine ⟨∑ i : Fin e, algebraMap A C (cs i) * t ^ i.1, ?_⟩
    rw [map_sum, kummerGen_pow a e, ← IsScalarTower.algebraMap_apply A C L,
      IsScalarTower.algebraMap_apply A K L, hx_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply A C L, IsScalarTower.algebraMap_apply A K L,
      (hcoef i).choose_spec, hbL_apply, Algebra.smul_def, map_mul]; ring
  have hex_k : ∃ k : ℕ, algebraMap C L (t ^ k) * x ∈ Set.range (algebraMap C L) := ⟨e, hax_mem⟩
  classical
  let k := Nat.find hex_k
  have hk_mem : algebraMap C L (t ^ k) * x ∈ Set.range (algebraMap C L) := Nat.find_spec hex_k
  by_cases hk0 : k = 0
  · rw [hk0, pow_zero, map_one, one_mul] at hk_mem
    exact hk_mem
  · exfalso
    obtain ⟨z, hz⟩ := hk_mem
    obtain ⟨p, hpm, hpeval⟩ := hx
    have hdeg_pos : 1 ≤ p.natDegree := by
      by_contra h0; push Not at h0
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpm (by omega)
      have := hpeval; rw [hp1, Polynomial.eval₂_one] at this
      exact one_ne_zero this
    let n := p.natDegree
    have hz_eq : z ^ n = -∑ j ∈ Finset.range n,
        (t ^ (k * (n - j)) * p.coeff j) * z ^ j := by
      apply IsFractionRing.injective C L
      rw [map_pow, hz, mul_pow, ← map_pow, map_neg, map_sum]
      have hp0 : x ^ n + ∑ j ∈ Finset.range n, algebraMap C L (p.coeff j) * x ^ j = 0 := by
        have := hpeval
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
          show p.coeff n = 1 from hpm.leadingCoeff, map_one, one_mul, add_comm] at this
        exact this
      have hmul := congrArg (fun w => algebraMap C L (t ^ (k * n)) * w) hp0
      rw [mul_zero, mul_add, Finset.mul_sum] at hmul
      have hterm : ∀ j ∈ Finset.range n,
          algebraMap C L (t ^ (k * n)) * (algebraMap C L (p.coeff j) * x ^ j) =
          algebraMap C L ((t ^ (k * (n - j)) * p.coeff j) * z ^ j) := fun j hj => by
        have hjlt : j < n := Finset.mem_range.mp hj
        calc algebraMap C L (t ^ (k * n)) * (algebraMap C L (p.coeff j) * x ^ j)
            = algebraMap C L (t ^ (k * (n - j)) * t ^ (k * j)) * (algebraMap C L (p.coeff j) * x ^ j) := by
              congr 2; rw [← pow_add, ← mul_add, Nat.sub_add_cancel hjlt.le]
          _ = algebraMap C L (t ^ (k * (n - j))) * algebraMap C L (p.coeff j) *
                ((algebraMap C L (t ^ k) * x) ^ j) := by
              rw [map_mul, mul_pow, ← map_pow (algebraMap C L) (t ^ k) j, ← pow_mul]; ring
          _ = algebraMap C L ((t ^ (k * (n - j)) * p.coeff j) * z ^ j) := by
              rw [← hz, map_mul, map_mul, map_pow (algebraMap C L) z j]
      rw [Finset.sum_congr rfl hterm] at hmul
      have hpow_kn : algebraMap C L (t ^ (k * n)) * x ^ n = algebraMap C L ((t ^ k) ^ n) * x ^ n := by
        rw [← pow_mul]
      rw [hpow_kn] at hmul
      exact eq_neg_of_add_eq_zero_left hmul
    have hdvd_zn : t ∣ z ^ n := by
      rw [hz_eq]
      exact dvd_neg.mpr (Finset.dvd_sum fun j hj => by
        have hjlt : j < n := Finset.mem_range.mp hj
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self t (by
          exact Nat.mul_ne_zero hk0 (by omega))) _) _)
    have hdvd_z : t ∣ z := ht_prime.dvd_of_dvd_pow hdvd_zn
    obtain ⟨z', hz'⟩ := hdvd_z
    have hprev : algebraMap C L (t ^ (k - 1)) * x = algebraMap C L z' := by
      have htL : algebraMap C L t ≠ 0 := fun h0 =>
        ht_prime.ne_zero (IsFractionRing.injective C L (by rwa [map_zero]))
      apply mul_left_cancel₀ htL
      calc algebraMap C L t * (algebraMap C L (t ^ (k - 1)) * x)
          = algebraMap C L (t ^ k) * x := by
            have htk : t * t ^ (k - 1) = t ^ k := by
              calc t * t ^ (k - 1) = t ^ (k - 1) * t := mul_comm _ _
                _ = t ^ ((k - 1) + 1) := (pow_succ t (k - 1)).symm
                _ = t ^ k := congrArg (fun m => t ^ m) (by omega)
            rw [← mul_assoc, ← map_mul, htk]
        _ = algebraMap C L z := hz.symm
        _ = algebraMap C L t * algebraMap C L z' := by rw [hz', map_mul]
    have := Nat.find_min' hex_k ⟨z', hprev.symm⟩
    omega

end OMA.P_mo_233371

theorem OMA.solution : type_of% @OMA.S_mo_233371.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ _ _ a e he hu hp
    let pb := OMA.P_mo_233371.kummerPB a he
    have hdim : pb.dim = e := OMA.P_mo_233371.kummerPoly_natDegree a he
    haveI : Module.Free A (OMA.S_mo_233371.KummerExt A a e) := Module.Free.of_basis pb.basis
    haveI : Module.Finite A (OMA.S_mo_233371.KummerExt A a e) := Module.Finite.of_basis pb.basis
    have hflat : Module.Flat A (OMA.S_mo_233371.KummerExt A a e) := inferInstance
    have hfinr : Module.finrank A (OMA.S_mo_233371.KummerExt A a e) = e := by
      rw [Module.finrank_eq_card_basis pb.basis, Fintype.card_fin, hdim]
    obtain ⟨hdom, hpr⟩ := OMA.P_mo_233371.kummer_domain_and_prime a he hp
    have hic := OMA.P_mo_233371.kummer_isIntegrallyClosed a he hu hp
    exact ⟨inferInstance, inferInstance, hflat, hfinr, hdom, hpr,
      ⟨OMA.P_mo_233371.kummerQuotEquiv a he⟩, hic⟩
  · intro R _ _ _ a e he hu hirr
    have hp : Prime a := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    haveI : IsIntegrallyClosed R := inferInstance
    obtain ⟨hdom, hpr⟩ := OMA.P_mo_233371.kummer_domain_and_prime a he hp
    have hic := OMA.P_mo_233371.kummer_isIntegrallyClosed a he hu hp
    let C := OMA.S_mo_233371.KummerExt R a e
    let t := OMA.S_mo_233371.kummerGen R a e
    haveI : IsDomain C := hdom
    haveI : IsNoetherianRing C := by
      let pb := OMA.P_mo_233371.kummerPB a he
      haveI : Module.Finite R C := Module.Finite.of_basis pb.basis
      exact isNoetherian_of_tower R (isNoetherian_of_isNoetherianRing_of_finite R C)
    have hmax_a : (Ideal.span ({a} : Set R)).IsMaximal :=
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer a).mp hirr) ▸
        IsLocalRing.maximalIdeal.isMaximal R
    have hmax_t : (Ideal.span ({t} : Set C)).IsMaximal := by
      have hfa : IsField (R ⧸ Ideal.span ({a} : Set R)) :=
        (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax_a
      have hfq : IsField (C ⧸ Ideal.span ({t} : Set C)) :=
        (OMA.P_mo_233371.kummerQuotEquiv a he).toMulEquiv.isField hfa
      exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr hfq
    have hloc : IsLocalRing C := by
      refine IsLocalRing.of_unique_max_ideal ⟨Ideal.span {t}, hmax_t, fun m hm => ?_⟩
      have hcomap_max : (Ideal.comap (algebraMap R C) m).IsMaximal := by
        let pb := OMA.P_mo_233371.kummerPB a he
        haveI : Module.Finite R C := Module.Finite.of_basis pb.basis
        haveI : Algebra.IsIntegral R C := Algebra.IsIntegral.of_finite R C
        exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m
      have hcomap_eq : Ideal.comap (algebraMap R C) m = Ideal.span {a} := by
        rw [IsLocalRing.eq_maximalIdeal hcomap_max, IsLocalRing.eq_maximalIdeal hmax_a]
      have ha_in : algebraMap R C a ∈ m := by
        have : a ∈ Ideal.comap (algebraMap R C) m := by
          rw [hcomap_eq]; exact Ideal.subset_span (Set.mem_singleton a)
        exact this
      have ht_in : t ∈ m := by
        rw [← OMA.P_mo_233371.kummerGen_pow a e] at ha_in
        exact hm.isPrime.mem_of_pow_mem e ha_in
      exact (hmax_t.eq_of_le hm.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht_in))).symm
    have hdvr : IsDiscreteValuationRing C := by
      haveI : IsLocalRing C := hloc
      have hnt_max : IsLocalRing.maximalIdeal C ≠ ⊥ := by
        rw [← IsLocalRing.eq_maximalIdeal hmax_t]
        intro hbot
        have : t ∈ (⊥ : Ideal C) := by rw [← hbot]; exact Ideal.subset_span (Set.mem_singleton t)
        exact hpr.ne_zero (Ideal.mem_bot.mp this)
      have huniq_p : IsIntegrallyClosed C ∧ ∃! P : Ideal C, P ≠ ⊥ ∧ P.IsPrime := by
        refine ⟨hic, Ideal.span {t}, ⟨by
          intro hbot
          have : t ∈ (⊥ : Ideal C) := by rw [← hbot]; exact Ideal.subset_span (Set.mem_singleton t)
          exact hpr.ne_zero (Ideal.mem_bot.mp this), hmax_t.isPrime⟩, fun P ⟨hPne, hPpr⟩ => ?_⟩
        obtain ⟨x, hxP, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPne
        let pb := OMA.P_mo_233371.kummerPB a he
        haveI : Module.Finite R C := Module.Finite.of_basis pb.basis
        haveI : Algebra.IsIntegral R C := Algebra.IsIntegral.of_finite R C
        have hcomap_ne : Ideal.comap (algebraMap R C) P ≠ ⊥ := by
          intro hbot
          letI := hdom
          have hex : ∃ n : ℕ, ∃ q : Polynomial R, q.Monic ∧ q.natDegree = n ∧
              Polynomial.eval₂ (algebraMap R C) x q = 0 := by
            obtain ⟨q, hqm, hqe⟩ := Algebra.IsIntegral.isIntegral (R := R) x
            exact ⟨q.natDegree, q, hqm, rfl, hqe⟩
          classical
          let n := Nat.find hex
          obtain ⟨q, hqm, hqd, hqe⟩ := Nat.find_spec hex
          have hq_ne : q ≠ 0 := hqm.ne_zero
          have hc0 : q.coeff 0 ≠ 0 := fun hc => by
            obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc
            have hrm : r.Monic := by
              have hl := congrArg Polynomial.leadingCoeff hr
              rw [hqm.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at hl
              exact hl.symm
            have hre : Polynomial.eval₂ (algebraMap R C) x r = 0 := by
              have := hqe
              rw [hr, Polynomial.eval₂_mul, Polynomial.eval₂_X] at this
              exact (mul_eq_zero.mp this).resolve_left hxne
            have hdeg_lt : r.natDegree < n := by
              have := congrArg Polynomial.natDegree hr
              rw [hqd, Polynomial.natDegree_mul Polynomial.X_ne_zero hrm.ne_zero,
                Polynomial.natDegree_X] at this
              omega
            exact absurd (Nat.find_min' hex ⟨r, hrm, rfl, hre⟩) hdeg_lt.not_ge
          have hrP : q.coeff 0 ∈ Ideal.comap (algebraMap R C) P := by
            rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one] at hqe
            have : algebraMap R C (q.coeff 0) =
                -(∑ k ∈ Finset.range q.natDegree, algebraMap R C (q.coeff (k + 1)) * x ^ (k + 1)) := by
              linear_combination hqe
            change algebraMap R C (q.coeff 0) ∈ P
            rw [this, neg_mem_iff]
            exact P.sum_mem fun k _ => Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem P hxP _ (by omega))
          exact hc0 (Ideal.mem_bot.mp (hbot ▸ hrP))
        have hcomap_max : Ideal.comap (algebraMap R C) P = Ideal.span {a} := by
          have hP' := hPpr.comap (algebraMap R C)
          have hmax := hP'.isMaximal_of_ne_bot hcomap_ne
          rw [IsLocalRing.eq_maximalIdeal hmax, IsLocalRing.eq_maximalIdeal hmax_a]
        have ha_in : algebraMap R C a ∈ P := by
          have hmem : a ∈ Ideal.comap (algebraMap R C) P := by
            rw [hcomap_max]; exact Ideal.subset_span (Set.mem_singleton a)
          exact hmem
        have ht_in : t ∈ P := by
          rw [← OMA.P_mo_233371.kummerGen_pow a e] at ha_in
          exact hPpr.mem_of_pow_mem e ha_in
        exact (hmax_t.eq_of_le hPpr.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht_in))).symm
      have hnf : ¬ IsField C := fun hf =>
        let ⟨u, hu⟩ := hf.mul_inv_cancel hpr.ne_zero
        hpr.not_isUnit (IsUnit.of_mul_eq_one u hu)
      exact (IsDiscreteValuationRing.TFAE C hnf).out 0 3 |>.mpr huniq_p
    exact ⟨hdom, hdvr, hic⟩
  · intro K _ a e he ha heK
    let f : Polynomial K := Polynomial.X ^ e - Polynomial.C a
    have hsep : f.Separable := by
      refine ⟨-Polynomial.C a⁻¹, Polynomial.C (a⁻¹ * (e : K)⁻¹) * Polynomial.X, ?_⟩
      have hder : f.derivative = Polynomial.C (e : K) * Polynomial.X ^ (e - 1) := by
        simp [f, Polynomial.derivative_sub, Polynomial.derivative_X_pow]
      rw [hder]
      have hpow : Polynomial.X * Polynomial.X ^ (e - 1) = (Polynomial.X : Polynomial K) ^ e := by
        conv_rhs => rw [← Nat.sub_add_cancel he, pow_succ]
        rw [mul_comm]
      calc -Polynomial.C a⁻¹ * (Polynomial.X ^ e - Polynomial.C a) +
              Polynomial.C (a⁻¹ * (e : K)⁻¹) * Polynomial.X * (Polynomial.C (e : K) * Polynomial.X ^ (e - 1))
          = -Polynomial.C a⁻¹ * Polynomial.X ^ e + Polynomial.C (a⁻¹ * a) +
              Polynomial.C (a⁻¹ * ((e : K)⁻¹ * (e : K))) * (Polynomial.X * Polynomial.X ^ (e - 1)) := by
            simp only [map_mul]; ring
        _ = -Polynomial.C a⁻¹ * Polynomial.X ^ e + 1 + Polynomial.C a⁻¹ * Polynomial.X ^ e := by
            rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ heK, mul_one, map_one, hpow]
        _ = 1 := by ring
    have hred : IsReduced (OMA.S_mo_233371.KummerExt K a e) := by
      refine ⟨fun x ⟨n, hn⟩ => ?_⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ (p ^ n) = 0 at hn
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hn
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      by_cases hn0 : n = 0
      · rw [hn0, pow_zero] at hn; exact dvd_trans hn (one_dvd p)
      · exact (hsep.squarefree.dvd_pow_iff_dvd hn0).mp hn
    exact ⟨hred, hsep⟩
