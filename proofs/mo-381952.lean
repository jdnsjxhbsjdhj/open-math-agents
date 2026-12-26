import OMAStatements.S_mo_381952
import Mathlib

open CategoryTheory AlgebraicGeometry Polynomial

namespace OMA.P_mo_381952

private lemma add_pow_eq_add_of_natCast_eq_zero {A : Type*} [CommRing A] {p : ℕ}
    [Fact p.Prime] (hp : (p : A) = 0) (a b : A) : (a + b) ^ p = a ^ p + b ^ p := by
  rw [add_pow]
  have hsum : ∑ m ∈ Finset.range (p + 1), a ^ m * b ^ (p - m) * (p.choose m : A) =
      a ^ 0 * b ^ (p - 0) * (p.choose 0 : A) + a ^ p * b ^ (p - p) * (p.choose p : A) := by
    refine Finset.sum_eq_add 0 p (Fact.out : p.Prime).ne_zero.symm ?_ (by simp) (by simp)
    intro m hm ⟨h0, hmp⟩
    rw [Finset.mem_range] at hm
    have hdvd : p ∣ p.choose m := (Fact.out : p.Prime).dvd_choose_self h0 (by omega)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.cast_mul, hp, zero_mul, mul_zero]
  rw [hsum]
  simp [add_comm]

private lemma add_pow_pow_eq_add {A : Type*} [CommRing A] {p : ℕ}
    [Fact p.Prime] (hp : (p : A) = 0) (k : ℕ) (a b : A) :
    (a + b) ^ (p ^ k) = a ^ (p ^ k) + b ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_pow_eq_add_of_natCast_eq_zero hp, ← pow_mul, ← pow_mul]

private lemma neg_pow_pow_eq_neg {A : Type*} [CommRing A] {p : ℕ}
    [Fact p.Prime] (hp : (p : A) = 0) (k : ℕ) (a : A) :
    (-a) ^ (p ^ k) = -(a ^ (p ^ k)) := by
  have h0 : a ^ (p ^ k) + (-a) ^ (p ^ k) = 0 := by
    rw [← add_pow_pow_eq_add hp, add_neg_cancel, zero_pow (pow_pos (Fact.out : p.Prime).pos k).ne']
  exact eq_neg_of_add_eq_zero_right h0

private lemma asPoly_monic (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) {R : Type*} [CommRing R] (c : R) :
    (X ^ (p ^ k) - X - C c : Polynomial R).Monic := by
  have hp2 : 2 ≤ p ^ k :=
    le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  by_cases hR : Nontrivial R
  · have h1 : (X + C c : Polynomial R).degree < (X ^ (p ^ k) : Polynomial R).degree := by
      calc (X + C c : Polynomial R).degree
        _ ≤ max (X : Polynomial R).degree (C c : Polynomial R).degree := degree_add_le _ _
        _ ≤ max (1 : WithBot ℕ) 0 := max_le_max degree_X_le degree_C_le
        _ = 1 := rfl
        _ < (p ^ k : WithBot ℕ) := by exact_mod_cast (show 1 < p ^ k by omega)
        _ = (X ^ (p ^ k) : Polynomial R).degree := (degree_X_pow (p ^ k)).symm
    rw [show X ^ (p ^ k) - X - C c = X ^ (p ^ k) - (X + C c) by ring]
    exact (monic_X_pow (p ^ k)).sub_of_left h1
  · rw [not_nontrivial_iff_subsingleton] at hR
    exact Subsingleton.elim _ _

private lemma asPoly_natDegree (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) {R : Type*} [CommRing R]
    [Nontrivial R] (c : R) :
    (X ^ (p ^ k) - X - C c : Polynomial R).natDegree = p ^ k := by
  have hp2 : 2 ≤ p ^ k :=
    le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  rw [show X ^ (p ^ k) - X - C c = X ^ (p ^ k) - (X + C c) by ring,
    natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow (p ^ k)
  · rw [natDegree_X_pow]
    have hd : (X + C c : Polynomial R).natDegree ≤ 1 := by
      refine le_trans (natDegree_add_le _ _) ?_
      simp [natDegree_C]
    omega

private lemma asPoly_derivative_eq_neg_one (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) {R : Type*}
    [CommRing R] [CharP R p] (c : R) :
    Polynomial.derivative (X ^ (p ^ k) - X - C c : Polynomial R) = -1 := by
  have hpk : ((p ^ k : ℕ) : R) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero R p, zero_pow (by omega)]
  simp only [derivative_sub, derivative_X_pow, derivative_X, derivative_C, sub_zero]
  rw [hpk, C_0, zero_mul, zero_sub]

private lemma pderiv_pUnit_symm {R : Type*} [CommRing R] (q : Polynomial R) :
    MvPolynomial.pderiv PUnit.unit ((MvPolynomial.uniqueAlgEquiv R PUnit).symm q) =
      (MvPolynomial.uniqueAlgEquiv R PUnit).symm (Polynomial.derivative q) := by
  let φ := (MvPolynomial.uniqueAlgEquiv R PUnit).symm
  have hx : φ X = MvPolynomial.X PUnit.unit := by
    apply (MvPolynomial.uniqueAlgEquiv R PUnit).injective; simp [φ]
  have hc : ∀ r : R, φ (C r) = MvPolynomial.C r := fun r => AlgEquiv.commutes φ r
  induction q using Polynomial.induction_on with
  | C r =>
    change MvPolynomial.pderiv PUnit.unit (φ (C r)) = φ (derivative (C r))
    rw [hc, MvPolynomial.pderiv_C, derivative_C, map_zero]
  | add a b ha hb =>
    change MvPolynomial.pderiv PUnit.unit (φ (a + b)) = φ (derivative (a + b))
    rw [map_add φ, map_add (MvPolynomial.pderiv PUnit.unit), map_add derivative, map_add φ]
    exact congrArg₂ (· + ·) ha hb
  | monomial n r ih =>
    change MvPolynomial.pderiv PUnit.unit (φ (C r * X ^ (n + 1))) = φ (derivative (C r * X ^ (n + 1)))
    rw [pow_succ, ← mul_assoc, map_mul φ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [derivative_mul, derivative_X, map_add φ, map_mul φ, map_mul φ, hx,
      MvPolynomial.pderiv_X_self, mul_one, mul_one, ← map_mul φ, ih]
    change φ (C r * X ^ n) + MvPolynomial.X PUnit.unit * φ (derivative (C r * X ^ n)) =
      φ (derivative (C r * X ^ n)) * MvPolynomial.X PUnit.unit + φ (C r * X ^ n)
    ring

private lemma aeval_pUnit_symm {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (b : B) (q : Polynomial R) :
    MvPolynomial.aeval (fun _ : PUnit => b) ((MvPolynomial.uniqueAlgEquiv R PUnit).symm q) =
      Polynomial.aeval b q := by
  let φ := (MvPolynomial.uniqueAlgEquiv R PUnit).symm
  let ev := MvPolynomial.aeval (R := R) (fun _ : PUnit => b)
  have hx : φ X = MvPolynomial.X PUnit.unit := by
    apply (MvPolynomial.uniqueAlgEquiv R PUnit).injective; simp [φ]
  have hc : ∀ r : R, φ (C r) = MvPolynomial.C r := fun r => AlgEquiv.commutes φ r
  induction q using Polynomial.induction_on with
  | C r =>
    change ev (φ (C r)) = aeval b (C r)
    rw [hc]; simp [ev]
  | add a c ha hc' =>
    change ev (φ (a + c)) = aeval b (a + c)
    rw [map_add φ, map_add ev, map_add (aeval b)]
    exact congrArg₂ (· + ·) ha hc'
  | monomial n r ih =>
    change ev (φ (C r * X ^ (n + 1))) = aeval b (C r * X ^ (n + 1))
    rw [pow_succ, ← mul_assoc, map_mul φ, map_mul ev, map_mul (aeval b), hx,
      aeval_X, show ev (MvPolynomial.X PUnit.unit) = b from MvPolynomial.aeval_X _ _]
    exact congrArg (· * b) ih

private lemma as_local_props (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (R : Type*) [CommRing R]
    [CharP R p] (c : R) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot (X ^ (p ^ k) - X - C c))))) ∧
    Etale (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot (X ^ (p ^ k) - X - C c))))) ∧
    Function.Surjective
      (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot (X ^ (p ^ k) - X - C c))))).base ∧
    Module.Free R (AdjoinRoot (X ^ (p ^ k) - X - C c)) ∧
    Module.Finite R (AdjoinRoot (X ^ (p ^ k) - X - C c)) ∧
    (Nontrivial R → Module.finrank R (AdjoinRoot (X ^ (p ^ k) - X - C c)) = p ^ k) := by
  set f : Polynomial R := X ^ (p ^ k) - X - C c
  set B := AdjoinRoot f
  have hmon : f.Monic := asPoly_monic p k hk c
  let hpb : PowerBasis R B := AdjoinRoot.powerBasis' hmon
  have hfree : Module.Free R B := Module.Free.of_basis hpb.basis
  have hfin : Module.Finite R B := hpb.finite
  have hrank : Nontrivial R → Module.finrank R B = p ^ k := fun _ => by
    rw [hpb.finrank]
    change (AdjoinRoot.powerBasis' hmon).dim = p ^ k
    rw [AdjoinRoot.powerBasis'_dim, asPoly_natDegree p k hk c]
  have hfinHom : (algebraMap R B).Finite := by
    rw [RingHom.Finite, toAlgebra_algebraMap]
    exact hfin
  have hIsFin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mpr hfinHom
  let e : Polynomial R ≃ₐ[R] MvPolynomial Unit R := (MvPolynomial.uniqueAlgEquiv R Unit).symm
  let g : MvPolynomial Unit R := e f
  have hEtaleAlg : Algebra.Etale R B := by
    have haev : ∀ q : Polynomial R,
        MvPolynomial.aeval (fun _ : Unit => AdjoinRoot.root f) (e q) = AdjoinRoot.mk f q := by
      intro q
      rw [aeval_pUnit_symm]
      exact AdjoinRoot.aeval_eq q
    let Pgen : Algebra.Generators R B Unit :=
      { val := fun _ => AdjoinRoot.root f
        σ' := fun x => e (Quotient.out x)
        aeval_val_σ' := fun x => by
          change MvPolynomial.aeval (fun _ : Unit => AdjoinRoot.root f) (e (Quotient.out x)) = x
          rw [haev]
          exact Quotient.out_eq x }
    have hker : Ideal.span (Set.range (fun _ : Unit => g)) = Pgen.ker := by
      rw [Pgen.ker_eq_ker_aeval_val]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨_, rfl⟩
        change MvPolynomial.aeval (fun _ : Unit => AdjoinRoot.root f) (e f) = 0
        rw [haev, AdjoinRoot.mk_self]
      · intro q hq
        let q₀ := e.symm q
        have hq₀ : AdjoinRoot.mk f q₀ = 0 := by
          rw [← haev q₀, e.apply_symm_apply]; exact hq
        obtain ⟨r, hr⟩ := AdjoinRoot.mk_eq_zero.mp hq₀
        have hqe : q = g * e r := by
          calc q = e q₀ := (e.apply_symm_apply q).symm
            _ = e (f * r) := by rw [hr]
            _ = g * e r := map_mul e f r
        rw [hqe]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨PUnit.unit, rfl⟩)
    let Ppre : Algebra.PreSubmersivePresentation R B Unit Unit :=
      { toGenerators := Pgen
        relation := fun _ => g
        span_range_relation_eq_ker := hker
        map := id
        map_inj := Function.injective_id }
    let P : Algebra.SubmersivePresentation R B Unit Unit :=
      { toPreSubmersivePresentation := Ppre
        jacobian_isUnit := by
          rw [Algebra.PreSubmersivePresentation.jacobian_eq_det_aevalDifferential]
          have hdet : LinearMap.det Ppre.aevalDifferential = -1 := by
            rw [← LinearMap.det_toMatrix (Pi.basisFun B Unit), Matrix.det_unique,
              LinearMap.toMatrix_apply, Pi.basisFun_apply]
            simp only [Pi.basisFun_repr]
            rw [Algebra.PreSubmersivePresentation.aevalDifferential_single]
            change MvPolynomial.aeval (fun _ : Unit => AdjoinRoot.root f)
              (MvPolynomial.pderiv PUnit.unit (e f)) = -1
            rw [pderiv_pUnit_symm, asPoly_derivative_eq_neg_one p k hk c, haev, map_neg, map_one]
          rw [hdet]
          exact isUnit_one.neg }
    have hdim : P.dimension = 0 := by simp [Algebra.Presentation.dimension]
    have : Algebra.IsStandardSmoothOfRelativeDimension 0 R B :=
      P.isStandardSmoothOfRelativeDimension hdim
    exact inferInstance
  have hEtaleSpec : Etale (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr hEtaleAlg
  have hSurj : Function.Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B))).base := by
    by_cases hnt : Nontrivial R
    · have hpos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
      have hpos_dim : 0 < hpb.dim := by
        have : hpb.dim = p ^ k := by
          change (AdjoinRoot.powerBasis' hmon).dim = p ^ k
          rw [AdjoinRoot.powerBasis'_dim, asPoly_natDegree p k hk c]
        omega
      have hinj : Function.Injective (algebraMap R B) := by
        rw [injective_iff_map_eq_zero]
        intro r hr
        have h1 : (hpb.basis ⟨0, hpos_dim⟩ : B) = 1 := by
          rw [PowerBasis.basis_eq_pow]; simp
        have h0 : hpb.basis.repr (r • (1 : B)) ⟨0, hpos_dim⟩ = 0 := by
          have : r • (1 : B) = 0 := by rw [Algebra.smul_def, mul_one, hr]
          rw [this, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        rw [← h1, map_smul, hpb.basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one] at h0
        exact h0
      haveI : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
      intro P
      haveI : P.asIdeal.IsPrime := P.isPrime
      obtain ⟨Q, -, hQ, hcomap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal
        (⊥ : Ideal B) (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
      exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hcomap⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      intro y
      exact absurd (Subsingleton.elim y.asIdeal ⊤) y.isPrime.ne_top
  exact ⟨hIsFin, hEtaleSpec, hSurj, hfree, hfin, hrank⟩

private lemma as_equiv_of_shift (p k : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] (c₁ c₂ β : R) (hβ : β ^ (p ^ k) - β = c₂ - c₁) :
    ∃ φ : AdjoinRoot (X ^ (p ^ k) - X - C c₂) ≃ₐ[R] AdjoinRoot (X ^ (p ^ k) - X - C c₁),
      φ (AdjoinRoot.root _) = AdjoinRoot.root _ + algebraMap R _ β := by
  have hp1 : (p : AdjoinRoot (X ^ (p ^ k) - X - C c₁)) = 0 := by
    rw [← map_natCast (algebraMap R _), CharP.cast_eq_zero R p, map_zero]
  have hp2 : (p : AdjoinRoot (X ^ (p ^ k) - X - C c₂)) = 0 := by
    rw [← map_natCast (algebraMap R _), CharP.cast_eq_zero R p, map_zero]
  have hpR : (p : R) = 0 := CharP.cast_eq_zero R p
  let t₁ : AdjoinRoot (X ^ (p ^ k) - X - C c₁) := AdjoinRoot.root _
  have ht₁ : t₁ ^ (p ^ k) - t₁ - algebraMap R _ c₁ = 0 := by
    have h0 := AdjoinRoot.eval₂_root (X ^ (p ^ k) - X - C c₁)
    rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at h0
    exact h0
  let t₂ : AdjoinRoot (X ^ (p ^ k) - X - C c₂) := AdjoinRoot.root _
  have ht₂ : t₂ ^ (p ^ k) - t₂ - algebraMap R _ c₂ = 0 := by
    have h0 := AdjoinRoot.eval₂_root (X ^ (p ^ k) - X - C c₂)
    rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at h0
    exact h0
  let fwd : AdjoinRoot (X ^ (p ^ k) - X - C c₂) →ₐ[R] AdjoinRoot (X ^ (p ^ k) - X - C c₁) :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (t₁ + algebraMap R _ β) (by
      rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
      rw [add_pow_pow_eq_add hp1, ← map_pow]
      have : (t₁ ^ (p ^ k) + algebraMap R _ (β ^ (p ^ k))) - (t₁ + algebraMap R _ β) -
          algebraMap R _ c₂ =
          (t₁ ^ (p ^ k) - t₁ - algebraMap R _ c₁) +
          algebraMap R _ ((β ^ (p ^ k) - β) - (c₂ - c₁)) := by
        simp [map_sub]; ring
      change (t₁ ^ (p ^ k) + algebraMap R _ (β ^ (p ^ k))) - (t₁ + algebraMap R _ β) -
          algebraMap R _ c₂ = 0
      rw [this, ht₁, hβ, sub_self, map_zero, add_zero])
  have hneg : (-β) ^ (p ^ k) - (-β) = c₁ - c₂ := by
    rw [neg_pow_pow_eq_neg hpR]
    calc -(β ^ (p ^ k)) - -β = -(β ^ (p ^ k) - β) := by ring
      _ = -(c₂ - c₁) := by rw [hβ]
      _ = c₁ - c₂ := by ring
  let bwd : AdjoinRoot (X ^ (p ^ k) - X - C c₁) →ₐ[R] AdjoinRoot (X ^ (p ^ k) - X - C c₂) :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (t₂ + algebraMap R _ (-β)) (by
      rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
      rw [add_pow_pow_eq_add hp2, ← map_pow]
      have : (t₂ ^ (p ^ k) + algebraMap R _ ((-β) ^ (p ^ k))) - (t₂ + algebraMap R _ (-β)) -
          algebraMap R _ c₁ =
          (t₂ ^ (p ^ k) - t₂ - algebraMap R _ c₂) +
          algebraMap R _ (((-β) ^ (p ^ k) - (-β)) - (c₁ - c₂)) := by
        simp [map_sub]; ring
      change (t₂ ^ (p ^ k) + algebraMap R _ ((-β) ^ (p ^ k))) - (t₂ + algebraMap R _ (-β)) -
          algebraMap R _ c₁ = 0
      rw [this, ht₂, hneg, sub_self, map_zero, add_zero])
  let φ : AdjoinRoot (X ^ (p ^ k) - X - C c₂) ≃ₐ[R] AdjoinRoot (X ^ (p ^ k) - X - C c₁) :=
    AlgEquiv.ofAlgHom fwd bwd
      (AdjoinRoot.algHom_ext (by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, fwd,
          AdjoinRoot.liftAlgHom_root, map_add, map_neg, AlgHom.commutes, t₁, t₂]
        ring))
      (AdjoinRoot.algHom_ext (by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, fwd,
          AdjoinRoot.liftAlgHom_root, map_add, map_neg, AlgHom.commutes, t₁, t₂]
        ring))
  exact ⟨φ, by simp [φ, fwd, t₁]⟩

end OMA.P_mo_381952

theorem OMA.solution : type_of% @OMA.S_mo_381952.main := by
  intro p hp
  refine ⟨fun R _ _ k hk c => OMA.P_mo_381952.as_local_props p k hk R c, ?_, ?_⟩
  · intro X I U hchar α hα hfin
    let r : { β : ∀ i j : I, Γ(X, U i ⊓ U j) // OMA.S_mo_381952.IsCocycle U β } →
        { β : ∀ i j : I, Γ(X, U i ⊓ U j) // OMA.S_mo_381952.IsCocycle U β } → Prop :=
      fun x y => ∃ c : ∀ i : I, Γ(X, U i),
        ∀ i j : I, x.1 i j - y.1 i j =
          OMA.S_mo_381952.resR U i j (c j) - OMA.S_mo_381952.resL U i j (c i)
    have hrel_equiv : ∀ x y, Relation.EqvGen r x y → r x y := by
      intro x y h
      induction h with
      | rel x y hxy => exact hxy
      | refl x => exact ⟨0, fun i j => by simp⟩
      | symm x y _ ih =>
        obtain ⟨c, hc⟩ := ih
        refine ⟨-c, fun i j => ?_⟩
        calc y.1 i j - x.1 i j = -(x.1 i j - y.1 i j) := by ring
          _ = -(OMA.S_mo_381952.resR U i j (c j) - OMA.S_mo_381952.resL U i j (c i)) := by
            rw [hc]
          _ = OMA.S_mo_381952.resR U i j ((-c) j) - OMA.S_mo_381952.resL U i j ((-c) i) := by
            simp [map_neg]; ring
      | trans x y z _ _ ih₁ ih₂ =>
        obtain ⟨c₁, hc₁⟩ := ih₁
        obtain ⟨c₂, hc₂⟩ := ih₂
        refine ⟨c₁ + c₂, fun i j => ?_⟩
        calc x.1 i j - z.1 i j = (x.1 i j - y.1 i j) + (y.1 i j - z.1 i j) := by ring
          _ = (OMA.S_mo_381952.resR U i j (c₁ j) - OMA.S_mo_381952.resL U i j (c₁ i)) +
              (OMA.S_mo_381952.resR U i j (c₂ j) - OMA.S_mo_381952.resL U i j (c₂ i)) := by
            rw [hc₁, hc₂]
          _ = OMA.S_mo_381952.resR U i j ((c₁ + c₂) j) -
              OMA.S_mo_381952.resL U i j ((c₁ + c₂) i) := by
            simp [map_add]; ring
    let F_pow : ℕ → { β : ∀ i j : I, Γ(X, U i ⊓ U j) // OMA.S_mo_381952.IsCocycle U β } :=
      fun n => ⟨fun i j => (α i j) ^ (p ^ n), fun i j l => by
        haveI := hchar (U i ⊓ U j ⊓ U l)
        have h0 : (p : Γ(X, U i ⊓ U j ⊓ U l)) = 0 := CharP.cast_eq_zero _ p
        rw [map_pow, map_pow, map_pow, ← OMA.P_mo_381952.add_pow_pow_eq_add h0, hα i j l]⟩
    haveI : Finite (Quot r) := hfin
    obtain ⟨m₁, m₂, hne, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => Quot.mk r (F_pow n))
    have ⟨n, k, hk, hnk⟩ : ∃ n k : ℕ, 1 ≤ k ∧ Quot.mk r (F_pow (n + k)) = Quot.mk r (F_pow n) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨m₁, m₂ - m₁, by omega, ?_⟩
        rw [show m₁ + (m₂ - m₁) = m₂ by omega]; exact heq.symm
      · refine ⟨m₂, m₁ - m₂, by omega, ?_⟩
        rw [show m₂ + (m₁ - m₂) = m₁ by omega]; exact heq
    obtain ⟨c, hc⟩ := hrel_equiv _ _ (Quot.eqvGen_exact heq.symm |> fun _ => Quot.eqvGen_exact hnk)
    have hβ_coc : ∀ i j l : I,
        OMA.S_mo_381952.res13 U i j l ((α i l) ^ (p ^ n)) =
        OMA.S_mo_381952.res12 U i j l ((α i j) ^ (p ^ n)) +
        OMA.S_mo_381952.res23 U i j l ((α j l) ^ (p ^ n)) :=
      fun i j l => ((F_pow n).2 i j l).symm
    have hφ_ex : ∀ i j : I,
        ∃ φ : OMA.S_mo_381952.AS p k (OMA.S_mo_381952.resR U i j (c j)) ≃ₐ[Γ(X, U i ⊓ U j)]
          OMA.S_mo_381952.AS p k (OMA.S_mo_381952.resL U i j (c i)),
          φ (AdjoinRoot.root _) = AdjoinRoot.root _ +
            algebraMap Γ(X, U i ⊓ U j) _ ((α i j) ^ (p ^ n)) := fun i j => by
      haveI := hchar (U i ⊓ U j)
      refine OMA.P_mo_381952.as_equiv_of_shift p k _ _ _ (by
        have hpow_eq : ((α i j) ^ (p ^ n)) ^ (p ^ k) = (α i j) ^ (p ^ (n + k)) := by
          rw [← pow_mul, ← pow_add]
        rw [hpow_eq]
        exact hc i j)
    let φ : ∀ i j : I,
        OMA.S_mo_381952.AS p k (OMA.S_mo_381952.resR U i j (c j)) ≃ₐ[Γ(X, U i ⊓ U j)]
          OMA.S_mo_381952.AS p k (OMA.S_mo_381952.resL U i j (c i)) :=
      fun i j => (hφ_ex i j).choose
    have hφ : ∀ i j : I, φ i j (AdjoinRoot.root _) =
        AdjoinRoot.root _ + algebraMap Γ(X, U i ⊓ U j) _ ((α i j) ^ (p ^ n)) :=
      fun i j => (hφ_ex i j).choose_spec
    have hdiag : ∀ i : I, (α i i) ^ (p ^ n) = 0 := fun i => by
      have h3 := hβ_coc i i i
      have h12 : OMA.S_mo_381952.res12 U i i i =
          X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U i ⊓ U i ≤ U i ⊓ U i)).op := rfl
      have h23 : OMA.S_mo_381952.res23 U i i i =
          X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U i ⊓ U i ≤ U i ⊓ U i)).op := by
        congr 1
      have h13 : OMA.S_mo_381952.res13 U i i i =
          X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U i ⊓ U i ≤ U i ⊓ U i)).op := by
        congr 1
      have hsub : (U i ⊓ U i) ≤ U i ⊓ U i ⊓ U i := le_inf le_rfl inf_le_left
      have h0 : X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U i ⊓ U i ≤ U i ⊓ U i)).op
          ((α i i) ^ (p ^ n)) = 0 := by
        rw [h12, h23, h13] at h3
        exact add_right_cancel (by rw [zero_add]; exact h3.symm)
      have hback := congrArg (X.presheaf.map (homOfLE hsub).op) h0
      simp only [map_zero] at hback
      have hid : X.presheaf.map (homOfLE hsub).op
          (X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U i ⊓ U i ≤ U i ⊓ U i)).op
            ((α i i) ^ (p ^ n))) = (α i i) ^ (p ^ n) := by
        change (X.presheaf.map _ ≫ X.presheaf.map _) _ = _
        rw [← X.presheaf.map_comp]
        have : (homOfLE (inf_le_left : U i ⊓ U i ⊓ U i ≤ U i ⊓ U i)).op ≫
            (homOfLE hsub).op = 𝟙 _ := Subsingleton.elim _ _
        rw [this, X.presheaf.map_id]; rfl
      exact hid.symm.trans hback
    refine ⟨n, k, hk, c, fun i => ?_, hc, φ, hφ,
      fun i j => by rw [hφ, add_sub_cancel_left],
      fun i => by rw [hφ, hdiag, map_zero, add_zero],
      hβ_coc⟩
    haveI := hchar (U i)
    have hloc := OMA.P_mo_381952.as_local_props p k hk Γ(X, U i) (c i)
    exact ⟨hloc.1, hloc.2.1, hloc.2.2.1⟩
  · intro V f z hf hz v hv n
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro h0
      exact ih (hf.1 (h0.trans hz.symm))
