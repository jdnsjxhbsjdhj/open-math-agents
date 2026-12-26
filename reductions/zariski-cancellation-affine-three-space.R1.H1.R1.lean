import OMAReductions.R_zariski_cancellation_affine_three_space_R1

-- Reduction zariski-cancellation-affine-three-space.R1.H1.R1 of step zariski-cancellation-affine-three-space.R1.H1
-- Credit: @ywb10150011

namespace OMA.R_zariski_cancellation_affine_three_space_R1_H1_R1

/-- H1 (Fujita 1979 / Miyanishi–Sugie 1980; 𝔸¹-ruling / existence of a nonzero LND):
if `B` is a `ℂ`-algebra such that `B[T₁, T₂] ≃ₐ[ℂ] ℂ[x₁, x₂, x₃, x₄]`, then `B` admits a
nonzero locally nilpotent `ℂ`-derivation. -/
def H1 : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B],
    Nonempty (MvPolynomial (Fin 2) B ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
    ∃ (D : Derivation ℂ B B) (b₀ : B), (∀ b : B, ∃ m : ℕ, (⇑D)^[m] b = 0) ∧ D b₀ ≠ 0

/-- H2 (Miyanishi's characterization of 𝔸²_ℂ, 1975; Freudenburg Ch. 2):
any smooth factorial `ℂ`-domain `B` of transcendence degree `2` with only constant units
that admits a nonzero locally nilpotent `ℂ`-derivation is isomorphic to `ℂ[x₁, x₂]`. -/
def H2 : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsDomain B] [Algebra.Smooth ℂ B]
    [UniqueFactorizationMonoid B],
    (∀ u : B, IsUnit u → ∃ c : ℂ, algebraMap ℂ B c = u) →
    Algebra.trdeg ℂ B = 2 →
    (∃ (D : Derivation ℂ B B) (b₀ : B), (∀ b : B, ∃ m : ℕ, (⇑D)^[m] b = 0) ∧ D b₀ ≠ 0) →
    Nonempty (B ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)

end OMA.R_zariski_cancellation_affine_three_space_R1_H1_R1

namespace OMA.R_zariski_cancellation_affine_three_space_R1_H1_R1

-- ============================================================
-- Part 1: Freudenburg's Slice Theorem (A ≃ₐ[ℂ] Polynomial (ker D))
-- ============================================================

private def lndKer {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) : Subalgebra ℂ A where
  carrier := {a : A | D a = 0}
  mul_mem' := by
    intro a b ha hb
    change D (a * b) = 0
    rw [D.leibniz a b, ha, hb]
    simp
  one_mem' := by change D 1 = 0; simp
  add_mem' := by
    intro a b ha hb
    change D (a + b) = 0
    rw [D.map_add, ha, hb, add_zero]
  zero_mem' := by change D 0 = 0; simp
  algebraMap_mem' c := by change D (algebraMap ℂ A c) = 0; exact D.map_algebraMap c

private lemma deriv_mul_ker {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    {b : A} (hb : D b = 0) (a : A) : D (b * a) = b * D a := by
  rw [D.leibniz b a, hb]
  simp

private lemma deriv_iter_mul_ker {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    {b : A} (hb : D b = 0) (n : ℕ) (a : A) : (⇑D)^[n] (b * a) = b * (⇑D)^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, deriv_mul_ker D hb]

private lemma deriv_pow_slice {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    {s : A} (hs : D s = 1) (k : ℕ) : D (s ^ k) = (k : ℂ) • s ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, D.leibniz (s ^ k) s, hs, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, smul_eq_mul]
      have h2 : s * (((m + 1 : ℕ) : ℂ) • s ^ m) =
          algebraMap ℂ A ((m + 1 : ℕ) : ℂ) * s ^ (m + 1) := by
        rw [Algebra.smul_def, ← mul_assoc, mul_comm s, mul_assoc, ← pow_succ']
      rw [h2, Algebra.smul_def]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

private lemma deriv_iter_pow_slice {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    {s : A} (hs : D s = 1) (n k : ℕ) :
    (⇑D)^[n] (s ^ k) = (k.descFactorial n : ℂ) • s ^ (k - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, D.map_smul, deriv_pow_slice D hs, smul_smul]
    rw [Nat.descFactorial_succ, Nat.sub_sub, Nat.cast_mul, mul_comm]

private lemma deriv_iter_sum {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    {ι : Type*} (S : Finset ι) (f : ι → A) (n : ℕ) :
    (⇑D)^[n] (∑ i ∈ S, f i) = ∑ i ∈ S, (⇑D)^[n] (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun i _ => (Function.iterate_succ_apply' _ _ _).symm

private lemma deriv_iter_sub {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (n : ℕ) (a b : A) : (⇑D)^[n] (a - b) = (⇑D)^[n] a - (⇑D)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_sub]

private lemma deriv_iter_zero {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (n : ℕ) : (⇑D)^[n] (0 : A) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma deriv_iter_smul {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (n : ℕ) (c : ℂ) (a : A) : (⇑D)^[n] (c • a) = c • (⇑D)^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, D.map_smul]

private noncomputable def slice_equiv {A : Type} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (s : A)
    (hnil : ∀ a : A, ∃ m : ℕ, (⇑D)^[m] a = 0) (hs : D s = 1) :
    Polynomial (lndKer D) ≃ₐ[ℂ] A := by
  let B := lndKer D
  let φ : Polynomial B →ₐ[ℂ] A :=
    (Polynomial.aeval (R := B) s).restrictScalars ℂ
  have hφ_apply : ∀ p : Polynomial B, φ p = ∑ k ∈ p.support, (p.coeff k : A) * s ^ k := by
    intro p
    change Polynomial.aeval (R := B) s p = _
    rw [Polynomial.aeval_eq_sum_range]
    symm
    refine Finset.sum_subset (fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))) ?_
    intro k _ hk
    have h0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    simp [h0]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hne
    set d := p.natDegree
    have hD := congrArg (fun x => (⇑D)^[d] x) hp
    rw [hφ_apply, deriv_iter_sum, deriv_iter_zero] at hD
    have hsum : ∑ k ∈ p.support, (⇑D)^[d] ((p.coeff k : A) * s ^ k) =
        (d.factorial : ℂ) • (p.leadingCoeff : A) := by
      rw [Finset.sum_eq_single d]
      · have hker : D (p.coeff d : A) = 0 := (p.coeff d).2
        rw [deriv_iter_mul_ker D hker, deriv_iter_pow_slice D hs d d,
          Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_smul_comm, mul_one]
        rfl
      · intro k hk hkd
        have hklt : k < d := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp k hk) hkd
        have hker : D (p.coeff k : A) = 0 := (p.coeff k).2
        rw [deriv_iter_mul_ker D hker, deriv_iter_pow_slice D hs d k,
          Nat.descFactorial_eq_zero_iff_lt.mpr hklt]
        simp
      · intro hd
        exfalso
        exact hd (Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne))
    rw [hsum] at hD
    have hfac_ne : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hlc : (p.leadingCoeff : A) = 0 := by
      have := congrArg (fun x => (d.factorial : ℂ)⁻¹ • x) hD
      simpa [smul_smul, inv_mul_cancel₀ hfac_ne] using this
    exact Polynomial.leadingCoeff_ne_zero.mpr hne (Subtype.ext hlc)
  have hsurj : Function.Surjective φ := by
    intro a
    obtain ⟨m, hm⟩ := hnil a
    suffices ∀ m : ℕ, ∀ a : A, (⇑D)^[m] a = 0 → ∃ p : Polynomial B, φ p = a from this m a hm
    intro m
    induction m with
    | zero =>
      intro a ha
      exact ⟨0, by simpa using ha.symm⟩
    | succ k ih =>
      intro a ha
      have hker : D ((⇑D)^[k] a) = 0 := by
        rw [← Function.iterate_succ_apply' (⇑D) k a]; exact ha
      let b : B := ⟨((k.factorial : ℂ)⁻¹ • (⇑D)^[k] a), by
        change D ((k.factorial : ℂ)⁻¹ • (⇑D)^[k] a) = 0
        rw [D.map_smul, hker, smul_zero]⟩
      let a' : A := a - (b : A) * s ^ k
      have hD' : (⇑D)^[k] a' = 0 := by
        dsimp only [a']
        rw [deriv_iter_sub, deriv_iter_mul_ker D b.2, deriv_iter_pow_slice D hs k k,
          Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_smul_comm, mul_one]
        have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        dsimp only [b]
        rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ hfac_ne, map_one, one_mul, sub_self]
      obtain ⟨p, hp⟩ := ih a' hD'
      refine ⟨p + Polynomial.C b * Polynomial.X ^ k, ?_⟩
      rw [map_add, hp, map_mul, map_pow]
      have hC : φ (Polynomial.C b) = (b : A) := by
        change Polynomial.aeval (R := B) s (Polynomial.C b) = (b : A)
        simp
      have hX : φ Polynomial.X = s := by
        change Polynomial.aeval (R := B) s Polynomial.X = s
        simp
      rw [hC, hX]
      dsimp only [a']
      ring
  exact AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩

-- ============================================================
-- Part 2: Polynomial Ring Equivalences
-- ============================================================

private noncomputable def poly2_equiv_mv2 {B : Type} [CommRing B] [Algebra ℂ B] :
    Polynomial (Polynomial B) ≃ₐ[ℂ] MvPolynomial (Fin 2) B := by
  let e1 : MvPolynomial (Fin 2) B ≃ₐ[B] Polynomial (MvPolynomial (Fin 1) B) :=
    MvPolynomial.finSuccEquiv B 1
  let e2 : MvPolynomial (Fin 1) B ≃ₐ[B] Polynomial B :=
    (MvPolynomial.finSuccEquiv B 0).trans (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv B (Fin 0)))
  let e3 : Polynomial (MvPolynomial (Fin 1) B) ≃ₐ[B] Polynomial (Polynomial B) :=
    Polynomial.mapAlgEquiv e2
  exact ((e1.trans e3).symm).restrictScalars ℂ

private noncomputable def poly_mv2_equiv_mv3 {B : Type} [CommRing B] [Algebra ℂ B]
    (eB : B ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    Polynomial B ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  (Polynomial.mapAlgEquiv eB).trans (MvPolynomial.finSuccEquiv ℂ 2).symm

-- ============================================================
-- Part 3: Full Algebraic Descent on B
-- ============================================================

private lemma retract_surjective {B : Type} [CommRing B] [Algebra ℂ B] :
    let r : MvPolynomial (Fin 2) B →ₐ[ℂ] B :=
      (MvPolynomial.aeval (R := B) (fun _ : Fin 2 => (0 : B))).restrictScalars ℂ
    ∀ b : B, r (MvPolynomial.C b) = b := by
  intro r b
  change MvPolynomial.aeval (R := B) (fun _ : Fin 2 => (0 : B)) (MvPolynomial.C b) = b
  simp

private lemma finiteType_of_mv2_equiv {B : Type} [CommRing B] [Algebra ℂ B]
    (eMv : MvPolynomial (Fin 2) B ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) :
    Algebra.FiniteType ℂ B := by
  let r : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] B :=
    ((MvPolynomial.aeval (R := B) (fun _ : Fin 2 => (0 : B))).restrictScalars ℂ).comp
      eMv.symm.toAlgHom
  have hsurj : Function.Surjective r := fun b =>
    ⟨eMv (MvPolynomial.C b), by simp [r]⟩
  exact Algebra.FiniteType.of_surjective r hsurj

private lemma formallySmooth_of_mv2_equiv {B : Type} [CommRing B] [Algebra ℂ B]
    (eMv : MvPolynomial (Fin 2) B ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) :
    Algebra.FormallySmooth ℂ B := by
  let i : B →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    eMv.toAlgHom.comp (IsScalarTower.toAlgHom ℂ B (MvPolynomial (Fin 2) B))
  let r : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] B :=
    ((MvPolynomial.aeval (R := B) (fun _ : Fin 2 => (0 : B))).restrictScalars ℂ).comp
      eMv.symm.toAlgHom
  have hri : r.comp i = AlgHom.id ℂ B := by
    ext b; simp [i, r]
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI f => ?_
  have hnil : IsNilpotent I := ⟨2, hI⟩
  let g : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] C :=
    Algebra.FormallySmooth.lift I hnil (f.comp r)
  refine ⟨g.comp i, ?_⟩
  ext b
  have h1 : (Ideal.Quotient.mkₐ ℂ I) (g (i b)) = f (r (i b)) := by
    have := Algebra.FormallySmooth.mk_lift I hnil (f.comp r) (i b)
    simp [g, this]
  change (Ideal.Quotient.mkₐ ℂ I) (g (i b)) = f b
  rw [h1, show r (i b) = b from AlgHom.congr_fun hri b]

private lemma smooth_of_mv2_equiv {B : Type} [CommRing B] [Algebra ℂ B]
    (eMv : MvPolynomial (Fin 2) B ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) :
    Algebra.Smooth ℂ B := by
  have : Algebra.FormallySmooth ℂ B := formallySmooth_of_mv2_equiv eMv
  have : Algebra.FiniteType ℂ B := finiteType_of_mv2_equiv eMv
  have : Algebra.FinitePresentation ℂ B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Smooth.mk ‹Algebra.FormallySmooth ℂ B› ‹Algebra.FinitePresentation ℂ B›

private lemma isDomain_of_mv2_equiv {B : Type} [CommRing B] [Algebra ℂ B]
    (eMv : MvPolynomial (Fin 2) B ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) :
    IsDomain B := by
  let i : B →+* MvPolynomial (Fin 4) ℂ :=
    eMv.toRingHom.comp MvPolynomial.C
  have hinj : Function.Injective i := eMv.injective.comp (MvPolynomial.C_injective (Fin 2) B)
  exact Function.Injective.isDomain i hinj

private lemma ufd_of_polynomial_ufd {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid (Polynomial R)] : UniqueFactorizationMonoid R := by
  refine UniqueFactorizationMonoid.iff_exists_prime_factors.mpr fun a ha => ?_
  have hCa : Polynomial.C a ≠ 0 := by simpa using ha
  obtain ⟨S, hSp, hSass⟩ := UniqueFactorizationMonoid.exists_prime_factors (Polynomial.C a) hCa
  have hdeg_zero : ∀ p ∈ S, p.natDegree = 0 := by
    intro p hp
    have hdvd : p ∣ Polynomial.C a := by
      have h1 : p ∣ S.prod := Multiset.dvd_prod hp
      exact h1.trans hSass.dvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hCa
    simpa [Polynomial.natDegree_C] using hle
  let T : Multiset R := S.map fun p => p.coeff 0
  refine ⟨T, ?_, ?_⟩
  · intro r hr
    rcases Multiset.mem_map.mp hr with ⟨p, hp, rfl⟩
    have hprime := hSp p hp
    have hp_eq : Polynomial.C (p.coeff 0) = p := (Polynomial.eq_C_of_natDegree_eq_zero (hdeg_zero p hp)).symm
    refine ⟨?_, ?_, ?_⟩
    · intro h0; apply hprime.ne_zero; rw [← hp_eq, h0, map_zero]
    · intro hu; apply hprime.not_isUnit; rw [← hp_eq]; exact hu.map Polynomial.C
    · intro b c hbc
      have hd : p ∣ Polynomial.C b * Polynomial.C c := by
        rw [← hp_eq, ← map_mul]
        exact map_dvd Polynomial.C hbc
      rcases hprime.dvd_or_dvd hd with h | h
      · left; rw [← hp_eq] at h
        obtain ⟨q, hq⟩ := h
        refine ⟨q.coeff 0, ?_⟩
        have := congrArg (Polynomial.eval 0) hq
        simpa [Polynomial.coeff_zero_eq_eval_zero] using this
      · right; rw [← hp_eq] at h
        obtain ⟨q, hq⟩ := h
        refine ⟨q.coeff 0, ?_⟩
        have := congrArg (Polynomial.eval 0) hq
        simpa [Polynomial.coeff_zero_eq_eval_zero] using this
  · have hprod_eq : ∀ M : Multiset (Polynomial R), (∀ p ∈ M, p.natDegree = 0) →
        Polynomial.C (M.map fun p => p.coeff 0).prod = M.prod := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | cons p s ih =>
        intro hM
        have hp_eq : Polynomial.C (p.coeff 0) = p :=
          (Polynomial.eq_C_of_natDegree_eq_zero (hM p (Multiset.mem_cons_self p s))).symm
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, map_mul, hp_eq,
          ih (fun q hq => hM q (Multiset.mem_cons_of_mem hq))]
    have hTprod : Polynomial.C T.prod = S.prod := hprod_eq S hdeg_zero
    have hunit : ∃ u : (Polynomial R)ˣ, Polynomial.C T.prod * (u : Polynomial R) = Polynomial.C a := by
      rw [hTprod]; exact hSass
    obtain ⟨u, hu⟩ := hunit
    let uR : Rˣ :=
      { val := Polynomial.eval 0 (u : Polynomial R)
        inv := Polynomial.eval 0 ((u⁻¹ : (Polynomial R)ˣ) : Polynomial R)
        val_inv := by
          change Polynomial.eval 0 (u : Polynomial R) *
            Polynomial.eval 0 ((u⁻¹ : (Polynomial R)ˣ) : Polynomial R) = 1
          rw [← Polynomial.eval_mul, u.mul_inv, Polynomial.eval_one]
        inv_val := by
          change Polynomial.eval 0 ((u⁻¹ : (Polynomial R)ˣ) : Polynomial R) *
            Polynomial.eval 0 (u : Polynomial R) = 1
          rw [← Polynomial.eval_mul, u.inv_mul, Polynomial.eval_one] }
    refine ⟨uR, ?_⟩
    have := congrArg (Polynomial.eval 0) hu
    simpa [uR, map_mul] using this

private lemma ufd_of_poly2_equiv {B : Type} [CommRing B] [Algebra ℂ B] [IsDomain B]
    (e2 : Polynomial (Polynomial B) ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) :
    UniqueFactorizationMonoid B := by
  have : UniqueFactorizationMonoid (Polynomial (Polynomial B)) :=
    e2.toMulEquiv.uniqueFactorizationMonoid_iff.mpr inferInstance
  have : UniqueFactorizationMonoid (Polynomial B) := ufd_of_polynomial_ufd
  exact ufd_of_polynomial_ufd

private lemma trivial_units_of_mv2_equiv {B : Type} [CommRing B] [Algebra ℂ B]
    (eMv : MvPolynomial (Fin 2) B ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ)
    (u : B) (hu : IsUnit u) : ∃ c : ℂ, algebraMap ℂ B c = u := by
  have hu' : IsUnit (eMv (MvPolynomial.C u)) := (hu.map MvPolynomial.C).map eMv.toRingHom
  obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu'
  refine ⟨c, ?_⟩
  have h1 : eMv (MvPolynomial.C u) = eMv (MvPolynomial.C (algebraMap ℂ B c)) := by
    have : MvPolynomial.C (algebraMap ℂ B c) = algebraMap ℂ (MvPolynomial (Fin 2) B) c := rfl
    rw [this, eMv.commutes]
    simpa [MvPolynomial.algebraMap_eq] using hc
  exact MvPolynomial.C_injective (Fin 2) B (eMv.injective h1.symm)

open scoped Cardinal in
private lemma trdeg_eq_two_of_mv2_equiv {B : Type} [CommRing B] [Algebra ℂ B] [IsDomain B]
    (eMv : MvPolynomial (Fin 2) B ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) :
    Algebra.trdeg ℂ B = 2 := by
  have : Algebra.FiniteType ℂ B := finiteType_of_mv2_equiv eMv
  have hfin : Algebra.trdeg ℂ B < ℵ₀ := trdeg_lt_aleph0_of_finiteType
  have hadd : Algebra.trdeg ℂ B + Algebra.trdeg B (MvPolynomial (Fin 2) B) =
      Algebra.trdeg ℂ (MvPolynomial (Fin 2) B) := trdeg_add_eq (R := ℂ) (S := B)
  have h2 : Algebra.trdeg B (MvPolynomial (Fin 2) B) = 2 := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  have h4 : Algebra.trdeg ℂ (MvPolynomial (Fin 2) B) = 4 := by
    rw [eMv.trdeg_eq, MvPolynomial.trdeg_of_isDomain]
    simp
  rw [h2, h4] at hadd
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
  rw [hn] at hadd ⊢
  have hn4 : (n + 2 : ℕ) = 4 := by
    exact_mod_cast (by simpa [Nat.cast_add] using hadd : ((n + 2 : ℕ) : Cardinal) = (4 : Cardinal))
  have : n = 2 := by omega
  simp [this]

-- ============================================================
-- Part 4: Main Combination Proof
-- ============================================================

theorem main : H1 → H2 → OMA.R_zariski_cancellation_affine_three_space_R1.H1 := by
  intro h1 h2 A _ _ ⟨eA⟩ ⟨D, s, hnil, hs⟩
  let B := lndKer D
  let eSlice : Polynomial B ≃ₐ[ℂ] A := slice_equiv D s hnil hs
  let e2 : Polynomial (Polynomial B) ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    (Polynomial.mapAlgEquiv eSlice).trans eA
  let eMv : MvPolynomial (Fin 2) B ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    poly2_equiv_mv2.symm.trans e2
  have : IsDomain B := isDomain_of_mv2_equiv eMv
  have : Algebra.Smooth ℂ B := smooth_of_mv2_equiv eMv
  have : UniqueFactorizationMonoid B := ufd_of_poly2_equiv e2
  have hunits : ∀ u : B, IsUnit u → ∃ c : ℂ, algebraMap ℂ B c = u :=
    trivial_units_of_mv2_equiv eMv
  have htrdeg : Algebra.trdeg ℂ B = 2 := trdeg_eq_two_of_mv2_equiv eMv
  have hlnd : ∃ (DB : Derivation ℂ B B) (b₀ : B), (∀ b : B, ∃ m : ℕ, (⇑DB)^[m] b = 0) ∧ DB b₀ ≠ 0 :=
    h1 B ⟨eMv⟩
  obtain ⟨eB⟩ := h2 B hunits htrdeg hlnd
  exact ⟨eSlice.symm.trans (poly_mv2_equiv_mv3 eB)⟩

end OMA.R_zariski_cancellation_affine_three_space_R1_H1_R1
