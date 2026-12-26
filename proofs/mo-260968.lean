import OMAStatements.S_mo_260968
import Mathlib

namespace OMA.P_mo_260968

open OMA.S_mo_260968

private lemma degree_eq_sum {m : ℕ} (d : Fin m →₀ ℕ) :
    d.degree = d.sum (fun _ k => k) := rfl

private lemma deg_add (a b : Fin m →₀ ℕ) :
    (a + b).sum (fun _ k => k) = a.sum (fun _ k => k) + b.sum (fun _ k => k) := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]

private lemma deg_eq_zero_iff (d : Fin m →₀ ℕ) :
    d.sum (fun _ k => k) = 0 ↔ d = 0 := by
  constructor
  · intro h
    ext i
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hi
    have hpos : 0 < d i := Nat.pos_of_ne_zero hi
    have hle : d i ≤ d.sum (fun _ k => k) :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
    omega
  · rintro rfl; simp

private lemma map_augIdeal {R : Type u} [CommRing R] {m : ℕ} {M : Type u}
    [AddCommGroup M] [Module R M] (b : Module.Basis (Fin m) R M) :
    Ideal.map (SymmetricAlgebra.equivMvPolynomial b).toRingHom (augIdeal R M) =
      coordIdeal R m := by
  unfold augIdeal coordIdeal
  rw [Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    change SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι R M v) ∈ _
    rw [← b.sum_repr v, map_sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, map_smul, SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (s := Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) R)) ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine Ideal.subset_span ⟨SymmetricAlgebra.ι R M (b i), ⟨b i, rfl⟩, ?_⟩
    exact SymmetricAlgebra.equivMvPolynomial_ι_apply b i

private lemma augIdeal_eq_ker {R : Type u} [CommRing R] {m : ℕ} {M : Type u}
    [AddCommGroup M] [Module R M] (b : Module.Basis (Fin m) R M) :
    augIdeal R M =
      RingHom.ker (SymmetricAlgebra.algebraMapInv (R := R) (M := M)).toRingHom := by
  apply le_antisymm
  · unfold augIdeal
    rw [Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    exact SymmetricAlgebra.algebraMapInv_ι v
  · intro x hx
    rw [RingHom.mem_ker] at hx
    let e := SymmetricAlgebra.equivMvPolynomial b
    let ev0 : MvPolynomial (Fin m) R →ₐ[R] R := MvPolynomial.aeval (0 : Fin m → R)
    have hcomp : ev0.comp e.toAlgHom = SymmetricAlgebra.algebraMapInv (R := R) (M := M) := by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro v
      change ev0 (e (SymmetricAlgebra.ι R M v)) = SymmetricAlgebra.algebraMapInv (SymmetricAlgebra.ι R M v)
      rw [SymmetricAlgebra.algebraMapInv_ι, ← b.sum_repr v, map_sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, map_smul, map_smul, SymmetricAlgebra.equivMvPolynomial_ι_apply]
      simp [ev0]
    have h0 : ev0 (e x) = 0 := by
      have := DFunLike.congr_fun hcomp x
      simpa using this.trans hx
    have hconst : MvPolynomial.coeff 0 (e x) = 0 := by
      have hev : ev0 (e x) = MvPolynomial.coeff 0 (e x) := by
        change MvPolynomial.eval₂ (algebraMap R R) 0 (e x) = _
        rw [MvPolynomial.eval₂_eq']
        rw [Finset.sum_eq_single 0]
        · simp
        · intro d _ hd
          have hne : ∃ i, d i ≠ 0 := by
            by_contra h
            push Not at h
            exact hd (Finsupp.ext h)
          obtain ⟨i, hi⟩ := hne
          have hprod : ∏ j : Fin m, (0 : R) ^ d j = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
          simp [hprod]
        · intro h0s
          have hcz : MvPolynomial.coeff 0 (e x) = 0 :=
            not_not.mp (mt MvPolynomial.mem_support_iff.mpr h0s)
          simp [hcz]
      exact hev.symm.trans h0
    have he_mem : e x ∈ coordIdeal R m := by
      rw [MvPolynomial.as_sum (e x)]
      refine sum_mem fun d hd => ?_
      have hne0 : d ≠ 0 := by
        intro h; subst h
        exact (MvPolynomial.mem_support_iff.mp hd) hconst
      have hpos : ∃ i, d i ≠ 0 := by
        by_contra h; push Not at h; exact hne0 (Finsupp.ext h)
      obtain ⟨i, hi⟩ := hpos
      rw [MvPolynomial.monomial_eq]
      refine Ideal.mul_mem_left _ _ ?_
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hfac : ∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) R) ^ d j =
          MvPolynomial.X i ^ d i * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j ^ d j :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      rw [hfac]
      refine Ideal.mul_mem_right _ _ ?_
      have : (MvPolynomial.X i : MvPolynomial (Fin m) R) ^ d i =
          MvPolynomial.X i * MvPolynomial.X i ^ (d i - 1) := by
        conv_lhs => rw [show d i = 1 + (d i - 1) by omega, pow_add, pow_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (s := Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) R)) ⟨i, rfl⟩)
    have hmap' : Ideal.map e.toRingEquiv.toRingHom (augIdeal R M) = coordIdeal R m :=
      map_augIdeal b
    rw [← hmap'] at he_mem
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective e.toRingEquiv.toRingHom e.surjective).mp he_mem
    rwa [← e.injective hyx]

private lemma mem_coordIdeal_pow_iff {R : Type u} [CommRing R] {m n : ℕ}
    (p : MvPolynomial (Fin m) R) :
    p ∈ coordIdeal R m ^ n ↔ ∀ d ∈ p.support, n ≤ d.sum (fun _ k => k) := by
  constructor
  · intro hp
    induction n generalizing p with
    | zero => intro _ _; exact Nat.zero_le _
    | succ n ih =>
      rw [pow_succ] at hp
      refine Submodule.mul_induction_on hp ?_ ?_
      · intro a ha b hb d hd
        have hcoeff := MvPolynomial.coeff_mul a b d
        have hne : MvPolynomial.coeff d (a * b) ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        rw [hcoeff] at hne
        obtain ⟨⟨d₁, d₂⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have hsum : d₁ + d₂ = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
        have ha1 : MvPolynomial.coeff d₁ a ≠ 0 := left_ne_zero_of_mul hterm
        have hb1 : MvPolynomial.coeff d₂ b ≠ 0 := right_ne_zero_of_mul hterm
        have hd₁ : n ≤ d₁.sum (fun _ k => k) := ih a ha d₁ (MvPolynomial.mem_support_iff.mpr ha1)
        have hd₂ : 1 ≤ d₂.sum (fun _ k => k) := by
          by_contra hlt
          push Not at hlt
          have h0 : d₂ = 0 := (deg_eq_zero_iff d₂).mp (by omega)
          subst h0
          have hc0 : MvPolynomial.coeff 0 b = 0 := by
            let ev0 : MvPolynomial (Fin m) R →+* R := MvPolynomial.eval₂Hom (RingHom.id R) 0
            have hev_coeff : ∀ q : MvPolynomial (Fin m) R, ev0 q = MvPolynomial.coeff 0 q := by
              intro q
              change MvPolynomial.eval₂ (RingHom.id R) 0 q = MvPolynomial.coeff 0 q
              rw [MvPolynomial.eval₂_eq']
              rw [Finset.sum_eq_single 0]
              · simp
              · intro d' _ hd'
                have hne' : ∃ i, d' i ≠ 0 := by
                  by_contra h; push Not at h; exact hd' (Finsupp.ext h)
                obtain ⟨i, hi⟩ := hne'
                have hprod : ∏ j : Fin m, (0 : R) ^ d' j = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
                simp [hprod]
              · intro h0s
                have hcz : MvPolynomial.coeff 0 q = 0 :=
                  not_not.mp (mt MvPolynomial.mem_support_iff.mpr h0s)
                simp [hcz]
            rw [← hev_coeff]
            refine Submodule.span_induction ?_ (map_zero ev0)
              (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
              (fun r x _ hx => by change ev0 (r * x) = 0; rw [map_mul, hx, mul_zero]) hb
            rintro _ ⟨i, rfl⟩
            simp [ev0]
          exact hb1 hc0
        rw [← hsum, deg_add]
        omega
      · intro x y hx hy d hd
        have hsub := MvPolynomial.support_add hd
        rcases Finset.mem_union.mp hsub with hx' | hy'
        · exact hx d hx'
        · exact hy d hy'
  · intro hp
    rw [MvPolynomial.as_sum p]
    refine sum_mem fun d hd => ?_
    have hdeg : n ≤ d.sum (fun _ k => k) := hp d hd
    rw [MvPolynomial.monomial_eq]
    refine Ideal.mul_mem_left _ _ ?_
    have hprod_mem : ∀ s : Finset (Fin m),
        ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin m) R) ^ d i ∈
          coordIdeal R m ^ (∑ i ∈ s, d i) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (s := Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) R)) ⟨a, rfl⟩) (d a)) ih
    have hfull := hprod_mem Finset.univ
    have heq : ∑ i : Fin m, d i = d.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rw [heq] at hfull
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have heq2 : ∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) R) ^ d i ∈
        coordIdeal R m ^ (d.sum fun _ k => k) := hfull
    exact Ideal.pow_le_pow_right hdeg heq2

private lemma evalₐ_factor {S : Type u} [CommRing S] (I : Ideal S) {k n : ℕ} (h : k ≤ n)
    (x : AdicCompletion I S) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I k x := by
  have hx := x.2 h
  have hle_n : I ^ n • ⊤ ≤ I ^ n := (Ideal.mul_top _).le
  have hle_k : I ^ k • ⊤ ≤ I ^ k := (Ideal.mul_top _).le
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have hxk : Ideal.Quotient.mk (I ^ k • ⊤) r = x.val k := by
    rw [← hx, ← hr]; rfl
  have hn := AdicCompletion.factor_eval_eq_evalₐ I x hle_n
  have hk := AdicCompletion.factor_eval_eq_evalₐ I x hle_k
  rw [← hn, ← hk]
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (Ideal.Quotient.factor hle_n (x.val n)) =
    Ideal.Quotient.factor hle_k (x.val k)
  rw [← hr, ← hxk]
  rfl

private lemma truncTotal_sub_mem {R : Type u} [CommRing R] {m n : ℕ}
    (f : MvPowerSeries (Fin m) R) (p : MvPolynomial (Fin m) R)
    (h : ∀ d : Fin m →₀ ℕ, d.sum (fun _ k => k) < n →
      MvPowerSeries.coeff d f = MvPolynomial.coeff d p) :
    MvPowerSeries.truncTotal n f - p ∈ coordIdeal R m ^ n := by
  rw [mem_coordIdeal_pow_iff]
  intro d hd
  by_contra hlt
  push Not at hlt
  apply MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_sub,
    MvPowerSeries.coeff_truncTotal (p := f) (show d.degree < n from hlt),
    h d hlt, sub_self]

private lemma coeff_truncTotal_mul {R : Type u} [CommRing R] {m n : ℕ}
    (f g : MvPowerSeries (Fin m) R) {d : Fin m →₀ ℕ} (hd : d.sum (fun _ k => k) < n) :
    MvPolynomial.coeff d (MvPowerSeries.truncTotal n f * MvPowerSeries.truncTotal n g) =
      MvPowerSeries.coeff d (f * g) := by
  rw [MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  have hsum : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have hdeg : ab.1.sum (fun _ k => k) + ab.2.sum (fun _ k => k) = d.sum (fun _ k => k) := by
    rw [← deg_add, hsum]
  rw [MvPowerSeries.coeff_truncTotal (p := f) (by rw [degree_eq_sum]; omega),
    MvPowerSeries.coeff_truncTotal (p := g) (by rw [degree_eq_sum]; omega)]

private noncomputable def truncAlgHom (R : Type u) [CommRing R] (m n : ℕ) :
    MvPowerSeries (Fin m) R →ₐ[R] MvPolynomial (Fin m) R ⧸ coordIdeal R m ^ n where
  toFun f := Ideal.Quotient.mk (coordIdeal R m ^ n) (MvPowerSeries.truncTotal n f)
  map_one' := by
    cases n with
    | zero =>
      change Ideal.Quotient.mk (coordIdeal R m ^ 0) _ = Ideal.Quotient.mk (coordIdeal R m ^ 0) _
      rw [Ideal.Quotient.eq, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n =>
      change Ideal.Quotient.mk (coordIdeal R m ^ (n + 1)) (MvPowerSeries.truncTotal (n + 1) 1) =
        Ideal.Quotient.mk (coordIdeal R m ^ (n + 1)) 1
      rw [Ideal.Quotient.eq]
      refine truncTotal_sub_mem 1 1 fun d _ => ?_
      rw [MvPowerSeries.coeff_one, MvPolynomial.coeff_one]
      by_cases hd0 : d = 0 <;> simp [hd0, eq_comm]
  map_mul' f g := by
    rw [← map_mul, Ideal.Quotient.eq]
    refine truncTotal_sub_mem (f * g) _ fun d hd => (coeff_truncTotal_mul f g hd).symm
  map_zero' := by simp
  map_add' f g := by simp
  commutes' r := by
    cases n with
    | zero =>
      change Ideal.Quotient.mk (coordIdeal R m ^ 0) _ = Ideal.Quotient.mk (coordIdeal R m ^ 0) _
      rw [Ideal.Quotient.eq, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n =>
      change Ideal.Quotient.mk _ (MvPowerSeries.truncTotal (n + 1) (MvPowerSeries.C r)) =
        Ideal.Quotient.mk _ (MvPolynomial.C r)
      rw [Ideal.Quotient.eq]
      refine truncTotal_sub_mem (MvPowerSeries.C r) (MvPolynomial.C r) fun d _ => ?_
      rw [MvPowerSeries.coeff_C, MvPolynomial.coeff_C]
      by_cases hd0 : d = 0 <;> simp [hd0, eq_comm]

private lemma truncAlgHom_hf (R : Type u) [CommRing R] (m : ℕ) {k n : ℕ} (hmn : k ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hmn)).comp (truncAlgHom R m n) =
      truncAlgHom R m k := by
  ext f
  change Ideal.Quotient.mk (coordIdeal R m ^ _) (MvPowerSeries.truncTotal _ f) =
    Ideal.Quotient.mk (coordIdeal R m ^ _) (MvPowerSeries.truncTotal _ f)
  symm
  rw [Ideal.Quotient.eq]
  refine truncTotal_sub_mem f _ fun d hd => ?_
  exact (MvPowerSeries.coeff_truncTotal (p := f)
    (show d.degree < _ from lt_of_lt_of_le hd hmn)).symm

private noncomputable def powerSeriesEquivCompletion (R : Type u) [CommRing R] (m : ℕ) :
    MvPowerSeries (Fin m) R ≃ₐ[R] AdicCompletion (coordIdeal R m) (MvPolynomial (Fin m) R) := by
  let I := coordIdeal R m
  let Φ : MvPowerSeries (Fin m) R →ₐ[R] AdicCompletion I (MvPolynomial (Fin m) R) :=
    AdicCompletion.liftAlgHom I (truncAlgHom R m) (truncAlgHom_hf R m)
  have hbij : Function.Bijective Φ := by
    constructor
    · intro f g hfg
      ext d
      let n := d.sum (fun _ k => k) + 1
      have hev := congrArg (AdicCompletion.evalₐ I n) hfg
      rw [AdicCompletion.evalₐ_liftAlgHom, AdicCompletion.evalₐ_liftAlgHom] at hev
      have hdiff : MvPowerSeries.truncTotal n f - MvPowerSeries.truncTotal n g ∈ I ^ n :=
        Ideal.Quotient.eq.mp hev
      have h0 : MvPolynomial.coeff d (MvPowerSeries.truncTotal n f - MvPowerSeries.truncTotal n g) = 0 := by
        by_contra hne
        have hle := (mem_coordIdeal_pow_iff _).mp hdiff d (MvPolynomial.mem_support_iff.mpr hne)
        omega
      rw [MvPolynomial.coeff_sub,
        MvPowerSeries.coeff_truncTotal (p := f) (by rw [degree_eq_sum]; omega),
        MvPowerSeries.coeff_truncTotal (p := g) (by rw [degree_eq_sum]; omega),
        sub_eq_zero] at h0
      exact h0
    · intro x
      let f : MvPowerSeries (Fin m) R := fun d =>
        let n := d.sum (fun _ k => k) + 1
        MvPolynomial.coeff d (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)).choose
      refine ⟨f, AdicCompletion.ext_evalₐ fun n => ?_⟩
      rw [AdicCompletion.evalₐ_liftAlgHom]
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
      rw [← hp]
      change Ideal.Quotient.mk (I ^ n) (MvPowerSeries.truncTotal n f) = Ideal.Quotient.mk (I ^ n) p
      rw [Ideal.Quotient.eq]
      refine truncTotal_sub_mem f p fun d hd => ?_
      let k := d.sum (fun _ k => k) + 1
      have hkn : k ≤ n := by omega
      let q := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I k x)).choose
      have hq : Ideal.Quotient.mk (I ^ k) q = AdicCompletion.evalₐ I k x :=
        (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I k x)).choose_spec
      have hfac := evalₐ_factor I hkn x
      have hmk : Ideal.Quotient.mk (I ^ k) q = Ideal.Quotient.mk (I ^ k) p := by
        rw [hq, ← hfac, ← hp]; rfl
      have hqp : q - p ∈ I ^ k := Ideal.Quotient.eq.mp hmk
      have h0 : MvPolynomial.coeff d (q - p) = 0 := by
        by_contra hne
        have hle := (mem_coordIdeal_pow_iff _).mp hqp d (MvPolynomial.mem_support_iff.mpr hne)
        omega
      rw [MvPolynomial.coeff_sub, sub_eq_zero] at h0
      exact h0
  exact AlgEquiv.ofBijective Φ hbij

private lemma adicCompletionAlgHom_hf {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] (e : S →ₐ[R] T) (I : Ideal S) (J : Ideal T)
    (hIJ : ∀ n : ℕ, ∀ a ∈ I ^ n, e a ∈ J ^ n) {k n : ℕ} (hmn : k ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hmn)).comp
      ((Ideal.Quotient.liftₐ (I ^ n) ((Ideal.Quotient.mkₐ R (J ^ n)).comp e)
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ n a ha))).comp
        ((AdicCompletion.evalₐ I n).restrictScalars R)) =
      (Ideal.Quotient.liftₐ (I ^ k) ((Ideal.Quotient.mkₐ R (J ^ k)).comp e)
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ k a ha))).comp
        ((AdicCompletion.evalₐ I k).restrictScalars R) := by
  apply AlgHom.ext; intro x
  have hrel := evalₐ_factor I hmn x
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)
    (Ideal.Quotient.liftₐ (I ^ n) ((Ideal.Quotient.mkₐ R (J ^ n)).comp e)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ n a ha))
      (AdicCompletion.evalₐ I n x)) =
    Ideal.Quotient.liftₐ (I ^ k) ((Ideal.Quotient.mkₐ R (J ^ k)).comp e)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ k a ha))
      (AdicCompletion.evalₐ I k x)
  rw [← hrel, ← hs]
  rfl

private noncomputable def adicCompletionAlgHom {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] (e : S →ₐ[R] T) (I : Ideal S) (J : Ideal T)
    (hIJ : ∀ n : ℕ, ∀ a ∈ I ^ n, e a ∈ J ^ n) :
    AdicCompletion I S →ₐ[R] AdicCompletion J T :=
  AdicCompletion.liftAlgHom J (fun n =>
    ((Ideal.Quotient.liftₐ (I ^ n)
      ((Ideal.Quotient.mkₐ R (J ^ n)).comp e)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ n a ha))).comp
      ((AdicCompletion.evalₐ I n).restrictScalars R)))
    (adicCompletionAlgHom_hf e I J hIJ)

private lemma evalₐ_adicCompletionAlgHom {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] (e : S →ₐ[R] T) (I : Ideal S) (J : Ideal T)
    (hIJ : ∀ n : ℕ, ∀ a ∈ I ^ n, e a ∈ J ^ n) (n : ℕ) (x : AdicCompletion I S) (s : S)
    (hs : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) s) :
    AdicCompletion.evalₐ J n (adicCompletionAlgHom e I J hIJ x) =
      Ideal.Quotient.mk (J ^ n) (e s) := by
  unfold adicCompletionAlgHom
  rw [AdicCompletion.evalₐ_liftAlgHom J _ (adicCompletionAlgHom_hf e I J hIJ) n x]
  change Ideal.Quotient.liftₐ (I ^ n) ((Ideal.Quotient.mkₐ R (J ^ n)).comp e)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ n a ha))
    (AdicCompletion.evalₐ I n x) = _
  rw [hs]; rfl

private noncomputable def adicCompletionAlgEquiv {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] (e : S ≃ₐ[R] T) (I : Ideal S) (J : Ideal T)
    (hIJ : Ideal.map e.toRingHom I = J) :
    AdicCompletion I S ≃ₐ[R] AdicCompletion J T := by
  have hpow : ∀ n : ℕ, Ideal.map e.toRingHom (I ^ n) = J ^ n := fun n => by
    rw [Ideal.map_pow, hIJ]
  have hpow_symm : ∀ n : ℕ, Ideal.map e.symm.toRingHom (J ^ n) = I ^ n := fun n => by
    rw [← hpow n, Ideal.map_map]
    have : e.symm.toRingHom.comp e.toRingHom = RingHom.id S := by ext x; simp
    rw [this, Ideal.map_id]
  have hf_mem : ∀ n a, a ∈ I ^ n → e.toAlgHom a ∈ J ^ n := fun n a ha => by
    rw [← hpow n]; exact Ideal.mem_map_of_mem e.toRingHom ha
  have hg_mem : ∀ n a, a ∈ J ^ n → e.symm.toAlgHom a ∈ I ^ n := fun n a ha => by
    rw [← hpow_symm n]; exact Ideal.mem_map_of_mem e.symm.toRingHom ha
  refine AlgEquiv.ofAlgHom
    (adicCompletionAlgHom e.toAlgHom I J hf_mem)
    (adicCompletionAlgHom e.symm.toAlgHom J I hg_mem) ?_ ?_
  · apply AlgHom.ext; intro y
    apply AdicCompletion.ext_evalₐ; intro n
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n y)
    have h1 := evalₐ_adicCompletionAlgHom e.symm.toAlgHom J I hg_mem n y t ht.symm
    have h2 := evalₐ_adicCompletionAlgHom e.toAlgHom I J hf_mem n _ (e.symm t) h1
    change AdicCompletion.evalₐ J n (adicCompletionAlgHom e.toAlgHom I J hf_mem
      (adicCompletionAlgHom e.symm.toAlgHom J I hg_mem y)) = AdicCompletion.evalₐ J n y
    rw [h2, ← ht]; simp
  · apply AlgHom.ext; intro x
    apply AdicCompletion.ext_evalₐ; intro n
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
    have h1 := evalₐ_adicCompletionAlgHom e.toAlgHom I J hf_mem n x s hs.symm
    have h2 := evalₐ_adicCompletionAlgHom e.symm.toAlgHom J I hg_mem n _ (e s) h1
    change AdicCompletion.evalₐ I n (adicCompletionAlgHom e.symm.toAlgHom J I hg_mem
      (adicCompletionAlgHom e.toAlgHom I J hf_mem x)) = AdicCompletion.evalₐ I n x
    rw [h2, ← hs]; simp

private noncomputable def gradedLinearEquiv (R : Type u) [CommRing R] (m : ℕ) :
    MvPowerSeries (Fin m) R ≃ₗ[R]
      (∀ l : ℕ, MvPolynomial.homogeneousSubmodule (Fin m) R l) := by
  let homPart : ℕ → MvPowerSeries (Fin m) R → MvPolynomial (Fin m) R := fun l f =>
    MvPowerSeries.truncTotal (l + 1) f - MvPowerSeries.truncTotal l f
  have hcoeff : ∀ l (f : MvPowerSeries (Fin m) R) d,
      MvPolynomial.coeff d (homPart l f) =
        if d.sum (fun _ k => k) = l then MvPowerSeries.coeff d f else 0 := by
    intro l f d
    change MvPolynomial.coeff d (MvPowerSeries.truncTotal (l + 1) f - MvPowerSeries.truncTotal l f) = _
    rw [MvPolynomial.coeff_sub]
    by_cases hlt : d.sum (fun _ k => k) < l
    · rw [MvPowerSeries.coeff_truncTotal (p := f) (by rw [degree_eq_sum]; omega),
        MvPowerSeries.coeff_truncTotal (p := f) (by rw [degree_eq_sum]; exact hlt),
        sub_self, if_neg (by omega)]
    · by_cases heq : d.sum (fun _ k => k) = l
      · rw [MvPowerSeries.coeff_truncTotal (p := f) (by rw [degree_eq_sum]; omega),
          MvPowerSeries.coeff_truncTotal_eq_zero (p := f) (by rw [degree_eq_sum]; omega),
          sub_zero, if_pos heq]
      · rw [MvPowerSeries.coeff_truncTotal_eq_zero (p := f) (by rw [degree_eq_sum]; omega),
          MvPowerSeries.coeff_truncTotal_eq_zero (p := f) (by rw [degree_eq_sum]; omega),
          sub_self, if_neg heq]
  have hmem : ∀ l f, homPart l f ∈ MvPolynomial.homogeneousSubmodule (Fin m) R l := by
    intro l f
    rw [MvPolynomial.mem_homogeneousSubmodule]
    intro d hd
    have hc := hcoeff l f d
    by_contra hne
    rw [if_neg (by
      intro heq
      apply hne
      rw [Finsupp.weight_apply, Finsupp.sum]
      rw [← heq, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ => by simp)] at hc
    exact hd hc
  refine {
    toFun := fun f l => ⟨homPart l f, hmem l f⟩
    map_add' := fun f g => by
      funext l; apply Subtype.ext; ext d
      change MvPolynomial.coeff d (homPart l (f + g)) =
        MvPolynomial.coeff d (homPart l f) + MvPolynomial.coeff d (homPart l g)
      rw [hcoeff, hcoeff, hcoeff, map_add]
      split_ifs <;> simp
    map_smul' := fun r f => by
      funext l; apply Subtype.ext; ext d
      change MvPolynomial.coeff d (homPart l (r • f)) = r * MvPolynomial.coeff d (homPart l f)
      rw [hcoeff, hcoeff, map_smul, smul_eq_mul]
      split_ifs <;> simp
    invFun := fun g => (fun d => MvPolynomial.coeff d (g (d.sum (fun _ k => k))).1 : MvPowerSeries (Fin m) R)
    left_inv := fun f => by
      ext d
      change MvPolynomial.coeff d (homPart (d.sum (fun _ k => k)) f) = MvPowerSeries.coeff d f
      rw [hcoeff, if_pos rfl]
    right_inv := fun g => by
      funext l; apply Subtype.ext; ext d
      let fg : MvPowerSeries (Fin m) R := fun d' => MvPolynomial.coeff d' (g (d'.sum (fun _ k => k))).1
      change MvPolynomial.coeff d (homPart l fg) = MvPolynomial.coeff d (g l).1
      rw [hcoeff l fg d]
      by_cases heq : d.sum (fun _ k => k) = l
      · rw [if_pos heq]
        change MvPolynomial.coeff d (g (d.sum (fun _ k => k))).1 = MvPolynomial.coeff d (g l).1
        rw [heq]
      · rw [if_neg heq]
        symm
        by_contra hne
        have hdeg : (Finsupp.weight 1) d = l := (g l).2 hne
        apply heq
        rw [← hdeg, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
        refine Finset.sum_congr rfl fun i _ => by simp }

private lemma evalₐ_adicCompletionAlgEquiv {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] (e : S ≃ₐ[R] T) (I : Ideal S) (J : Ideal T)
    (hIJ : Ideal.map e.toRingHom I = J) (n : ℕ) (x : AdicCompletion I S) (s : S)
    (hs : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) s) :
    AdicCompletion.evalₐ J n (adicCompletionAlgEquiv e I J hIJ x) =
      Ideal.Quotient.mk (J ^ n) (e s) :=
  evalₐ_adicCompletionAlgHom e.toAlgHom I J
    (fun m a ha => by rw [← hIJ, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem e.toRingHom ha)
    n x s hs

end OMA.P_mo_260968

theorem OMA.solution : type_of% @OMA.S_mo_260968.main := by
  intro R _ m M _ _ b
  let e := SymmetricAlgebra.equivMvPolynomial b
  have hmap : Ideal.map e.toRingHom (OMA.S_mo_260968.augIdeal R M) =
      OMA.S_mo_260968.coordIdeal R m := OMA.P_mo_260968.map_augIdeal b
  let ψ : AdicCompletion (OMA.S_mo_260968.augIdeal R M) (SymmetricAlgebra R M) ≃ₐ[R]
      MvPowerSeries (Fin m) R :=
    (OMA.P_mo_260968.adicCompletionAlgEquiv e (OMA.S_mo_260968.augIdeal R M)
      (OMA.S_mo_260968.coordIdeal R m) hmap).trans
      (OMA.P_mo_260968.powerSeriesEquivCompletion R m).symm
  refine ⟨OMA.P_mo_260968.augIdeal_eq_ker b, ?_, ψ, ?_, ?_, ?_⟩
  · intro n
    have hpow : Ideal.map e.toRingHom (OMA.S_mo_260968.augIdeal R M ^ n) =
        OMA.S_mo_260968.coordIdeal R m ^ n := by rw [Ideal.map_pow, hmap]
    have hpow_symm : Ideal.map e.symm.toRingHom (OMA.S_mo_260968.coordIdeal R m ^ n) =
        OMA.S_mo_260968.augIdeal R M ^ n := by
      rw [← hpow, Ideal.map_map]
      have : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := by ext x; simp
      rw [this, Ideal.map_id]
    refine ⟨hpow, ⟨AlgEquiv.ofAlgHom
      (Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ R _).comp e.toAlgHom) fun x hx => by
        change Ideal.Quotient.mk _ (e x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, ← hpow]
        exact Ideal.mem_map_of_mem e.toRingHom hx)
      (Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ R _).comp e.symm.toAlgHom) fun x hx => by
        change Ideal.Quotient.mk _ (e.symm x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, ← hpow_symm]
        exact Ideal.mem_map_of_mem e.symm.toRingHom hx)
      (by apply AlgHom.ext; intro x; obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk _ (e (e.symm t)) = Ideal.Quotient.mk _ t; simp)
      (by apply AlgHom.ext; intro x; obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk _ (e.symm (e s)) = Ideal.Quotient.mk _ s; simp)⟩,
      OMA.P_mo_260968.mem_coordIdeal_pow_iff⟩
  · intro i
    apply (OMA.P_mo_260968.powerSeriesEquivCompletion R m).injective
    apply AdicCompletion.ext_evalₐ; intro n
    change AdicCompletion.evalₐ (OMA.S_mo_260968.coordIdeal R m) n
        ((OMA.P_mo_260968.powerSeriesEquivCompletion R m) (ψ _)) = _
    have hlhs := OMA.P_mo_260968.evalₐ_adicCompletionAlgEquiv e
      (OMA.S_mo_260968.augIdeal R M) (OMA.S_mo_260968.coordIdeal R m) hmap n
      (AdicCompletion.of (OMA.S_mo_260968.augIdeal R M) (SymmetricAlgebra R M)
        (SymmetricAlgebra.ι R M (b i)))
      (SymmetricAlgebra.ι R M (b i)) (AdicCompletion.evalₐ_of _ n _)
    dsimp only [ψ]
    rw [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, hlhs]
    change Ideal.Quotient.mk (OMA.S_mo_260968.coordIdeal R m ^ n) (e (SymmetricAlgebra.ι R M (b i))) =
      AdicCompletion.evalₐ _ n (OMA.P_mo_260968.powerSeriesEquivCompletion R m (MvPowerSeries.X i))
    rw [SymmetricAlgebra.equivMvPolynomial_ι_apply]
    change Ideal.Quotient.mk _ (MvPolynomial.X i) =
      Ideal.Quotient.mk _ (MvPowerSeries.truncTotal n (MvPowerSeries.X i))
    rw [Ideal.Quotient.eq, ← neg_mem_iff, neg_sub]
    exact OMA.P_mo_260968.truncTotal_sub_mem (MvPowerSeries.X i) (MvPolynomial.X i) fun d _ => by
      rw [MvPowerSeries.coeff_X, MvPolynomial.coeff_X]
      by_cases h : d = Finsupp.single i 1 <;> simp [h, eq_comm]
  · intro n x s hs
    have h1 := congrArg (AdicCompletion.evalₐ (OMA.S_mo_260968.coordIdeal R m) n)
      ((OMA.P_mo_260968.powerSeriesEquivCompletion R m).apply_symm_apply
        (OMA.P_mo_260968.adicCompletionAlgEquiv e (OMA.S_mo_260968.augIdeal R M)
          (OMA.S_mo_260968.coordIdeal R m) hmap x))
    have h2 : AdicCompletion.evalₐ (OMA.S_mo_260968.coordIdeal R m) n
        (OMA.P_mo_260968.powerSeriesEquivCompletion R m (ψ x)) =
        Ideal.Quotient.mk (OMA.S_mo_260968.coordIdeal R m ^ n) (MvPowerSeries.truncTotal n (ψ x)) :=
      AdicCompletion.evalₐ_liftAlgHom _ (OMA.P_mo_260968.truncAlgHom R m)
        (OMA.P_mo_260968.truncAlgHom_hf R m) n (ψ x)
    have h3 : AdicCompletion.evalₐ (OMA.S_mo_260968.coordIdeal R m) n
        (OMA.P_mo_260968.adicCompletionAlgEquiv e (OMA.S_mo_260968.augIdeal R M)
          (OMA.S_mo_260968.coordIdeal R m) hmap x) =
        Ideal.Quotient.mk (OMA.S_mo_260968.coordIdeal R m ^ n) (e s) :=
      OMA.P_mo_260968.evalₐ_adicCompletionAlgEquiv e _ _ hmap n x s hs
    exact Ideal.Quotient.eq.mp (h2.symm.trans (h1.trans h3))
  · let γ : AdicCompletion (OMA.S_mo_260968.augIdeal R M) (SymmetricAlgebra R M) ≃ₗ[R]
        (∀ l : ℕ, MvPolynomial.homogeneousSubmodule (Fin m) R l) :=
      ψ.toLinearEquiv.trans (OMA.P_mo_260968.gradedLinearEquiv R m)
    have hγc : ∀ x l d, MvPolynomial.coeff d (γ x l).1 =
        if d.sum (fun _ k => k) = l then MvPowerSeries.coeff d (ψ x) else 0 := by
      intro x l d
      change MvPolynomial.coeff d (MvPowerSeries.truncTotal (l + 1) (ψ x) -
        MvPowerSeries.truncTotal l (ψ x)) = _
      rw [MvPolynomial.coeff_sub]
      by_cases hlt : d.sum (fun _ k => k) < l
      · rw [MvPowerSeries.coeff_truncTotal (p := ψ x) (by rw [OMA.P_mo_260968.degree_eq_sum]; omega),
          MvPowerSeries.coeff_truncTotal (p := ψ x) (by rw [OMA.P_mo_260968.degree_eq_sum]; exact hlt),
          sub_self, if_neg (by omega)]
      · by_cases heq : d.sum (fun _ k => k) = l
        · rw [MvPowerSeries.coeff_truncTotal (p := ψ x) (by rw [OMA.P_mo_260968.degree_eq_sum]; omega),
            MvPowerSeries.coeff_truncTotal_eq_zero (p := ψ x) (by rw [OMA.P_mo_260968.degree_eq_sum]; omega),
            sub_zero, if_pos heq]
        · rw [MvPowerSeries.coeff_truncTotal_eq_zero (p := ψ x) (by rw [OMA.P_mo_260968.degree_eq_sum]; omega),
            MvPowerSeries.coeff_truncTotal_eq_zero (p := ψ x) (by rw [OMA.P_mo_260968.degree_eq_sum]; omega),
            sub_self, if_neg heq]
    refine ⟨γ, hγc, fun x y l => ?_⟩
    ext d
    rw [hγc, map_mul, MvPolynomial.coeff_sum]
    by_cases hdeg : d.sum (fun _ k => k) = l
    · rw [if_pos hdeg, MvPowerSeries.coeff_mul]
      simp_rw [MvPolynomial.coeff_mul, hγc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hsum : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hdegs : ab.1.sum (fun _ k => k) + ab.2.sum (fun _ k => k) = l := by
        rw [← OMA.P_mo_260968.deg_add, hsum, hdeg]
      rw [Finset.sum_eq_single (ab.1.sum (fun _ k => k))]
      · have h2 : l - ab.1.sum (fun _ k => k) = ab.2.sum (fun _ k => k) := by omega
        simp [h2]
      · intro i _ hi
        simp [hi.symm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg hdeg]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hdegs : ab.1.sum (fun _ k => k) + ab.2.sum (fun _ k => k) ≠ l := by
        rw [← OMA.P_mo_260968.deg_add, hsum]; exact hdeg
      rw [hγc, hγc]
      by_cases h1 : ab.1.sum (fun _ k => k) = i
      · have h2 : ab.2.sum (fun _ k => k) ≠ l - i := by omega
        simp [h1, h2]
      · simp [h1]
