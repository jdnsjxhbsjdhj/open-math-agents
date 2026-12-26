import OMAStatements.S_mo_475326

open OMA.S_mo_475326
open MvPolynomial

namespace OMA.P475326

variable {K : Type} [Field K] {n : ℕ}

abbrev Der (K : Type) [Field K] (n : ℕ) : Type :=
  Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)

theorem der_sum (f : Fin n → Der K n) (p : MvPolynomial (Fin n) K) : (∑ i, f i) p = ∑ i, f i p := by
  classical
  have : ∀ s : Finset (Fin n), (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]
  exact this _

/-- A derivation is determined by the partial derivatives and its values on the variables. -/
theorem der_apply (E : Der K n) (p : MvPolynomial (Fin n) K) : E p = ∑ k, pderiv k p * E (X k) := by
  have h : E = ∑ k, E (X k) • pderiv k := by
    apply derivation_ext
    intro i
    rw [der_sum]
    simp only [Derivation.smul_apply, pderiv_X, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne (Ne.symm hj), mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  conv_lhs => rw [h]
  rw [der_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul, mul_comm]

theorem unit_of_dual {F : Fin n → MvPolynomial (Fin n) K} {D : Fin n → Der K n} (h : IsDual F D) :
    IsUnit (jacobian F).det := by
  have e : jacobian F * Matrix.of (fun k i => D i (X k)) = 1 := by
    ext j i
    have h1 := h i j
    rw [der_apply] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [jacobian, Matrix.of_apply]
    rw [h1]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij.symm]
    · rw [if_neg hij, if_neg (Ne.symm hij)]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ e)

theorem exists_dual {F : Fin n → MvPolynomial (Fin n) K} (h : IsUnit (jacobian F).det) :
    ∃ D : Fin n → Der K n, IsDual F D := by
  refine ⟨fun i => mkDerivation K (fun k => (jacobian F)⁻¹ k i), fun i j => ?_⟩
  rw [der_apply]
  simp only [mkDerivation_X]
  have e := congrFun (congrFun (Matrix.mul_nonsing_inv _ h) j) i
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  simp only [jacobian, Matrix.of_apply] at e ⊢
  rw [e]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij.symm]
  · rw [if_neg hij, if_neg (Ne.symm hij)]

/-- A derivation that kills all the `F j` is zero when the Jacobian matrix is invertible. -/
theorem der_zero {F : Fin n → MvPolynomial (Fin n) K} (h : IsUnit (jacobian F).det) (E : Der K n)
    (hE : ∀ j, E (F j) = 0) : E = 0 := by
  have hv : (jacobian F).mulVec (fun k => E (X k)) = 0 := by
    funext j
    have := hE j
    rw [der_apply] at this
    exact this
  have hz : (fun k => E (X k)) = 0 := by
    have : ((jacobian F)⁻¹ * jacobian F).mulVec (fun k => E (X k)) = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rwa [Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec] at this
  apply derivation_ext
  intro i
  exact congrFun hz i

theorem dual_unique {F : Fin n → MvPolynomial (Fin n) K} {D D' : Fin n → Der K n} (h : IsDual F D)
    (h' : IsDual F D') : D' = D := by
  funext i
  have : D' i - D i = 0 := by
    apply der_zero (unit_of_dual h)
    intro j
    rw [Derivation.sub_apply, h i j, h' i j, sub_self]
  exact sub_eq_zero.1 this

theorem dual_comm {F : Fin n → MvPolynomial (Fin n) K} {D : Fin n → Der K n} (h : IsDual F D) (i j : Fin n)
    (p : MvPolynomial (Fin n) K) : D i (D j p) = D j (D i p) := by
  have h0 : ⁅D i, D j⁆ = 0 := by
    apply der_zero (unit_of_dual h)
    intro k
    rw [Derivation.commutator_apply, h i k, h j k]
    split_ifs <;> simp
  have := congrArg (fun E : Der K n => E p) h0
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
  exact sub_eq_zero.1 this

theorem const_of_pderiv [CharZero K] (p : MvPolynomial (Fin n) K) (h : ∀ i, pderiv i p = 0) : ∃ c, p = C c := by
  refine ⟨coeff 0 p, ?_⟩
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm (Finsupp.ext hcon).symm
    have h1 := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
    have h2 : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
        omega
      · simp [Finsupp.single_eq_of_ne hj]
    rw [h i, coeff_zero, h2] at h1
    have h3 : (((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) : K) + 1 ≠ 0 :=
      Nat.cast_add_one_ne_zero _
    exact (mul_eq_zero.1 h1.symm).resolve_right h3

/-- An element killed by all the dual derivations is a constant. -/
theorem const_of_dual [CharZero K] {F : Fin n → MvPolynomial (Fin n) K} {D : Fin n → Der K n} (h : IsDual F D)
    (p : MvPolynomial (Fin n) K) (hp : ∀ i, D i p = 0) : ∃ c, p = C c := by
  apply const_of_pderiv
  intro k
  have h0 : pderiv k - ∑ i, pderiv k (F i) • D i = 0 := by
    apply der_zero (unit_of_dual h)
    intro j
    rw [Derivation.sub_apply, der_sum]
    simp only [Derivation.smul_apply, smul_eq_mul, h _ j, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, sub_self]
  have := congrArg (fun E : Der K n => E p) h0
  simp only [Derivation.sub_apply, der_sum, Derivation.smul_apply, hp, smul_zero,
    Finset.sum_const_zero, sub_zero, Derivation.zero_apply] at this
  exact this

theorem iter_zero (D : Der K n) (m : ℕ) : (fun q => D q)^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, map_zero, ih]

theorem iter_add (D : Der K n) (m : ℕ) (p q : MvPolynomial (Fin n) K) :
    (fun q => D q)^[m] (p + q) = (fun q => D q)^[m] p + (fun q => D q)^[m] q := by
  induction m generalizing p q with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, map_add, ih]; rfl

theorem iter_comm (D E : Der K n) (h : ∀ p, D (E p) = E (D p)) (m : ℕ) (p : MvPolynomial (Fin n) K) :
    E ((fun q => D q)^[m] p) = (fun q => D q)^[m] (E p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h]

/-- The `m`-th iterate on the `m`-th power of a slice times a constant. -/
theorem iter_pow (D : Der K n) (f : MvPolynomial (Fin n) K) (hf : D f = 1) (m : ℕ) :
    ∀ c : MvPolynomial (Fin n) K, D c = 0 → (fun q => D q)^[m] (f ^ m * c) = (m.factorial : MvPolynomial (Fin n) K) * c := by
  induction m with
  | zero => intro c _; simp
  | succ m ih =>
    intro c hc
    have e : D (f ^ (m + 1) * c) = f ^ m * (((m + 1 : ℕ) : MvPolynomial (Fin n) K) * c) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, hc, hf]
      simp only [smul_eq_mul, mul_zero, zero_add, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
      ring
    have hc' : D (((m + 1 : ℕ) : MvPolynomial (Fin n) K) * c) = 0 := by
      rw [Derivation.leibniz, hc, Derivation.map_natCast]
      simp
    rw [Function.iterate_succ_apply, e, ih _ hc', Nat.factorial_succ]
    push_cast
    ring

/-- Polynomials killed by the derivations outside `s` are polynomials in the `F i`. -/
theorem mem_range [CharZero K] {F : Fin n → MvPolynomial (Fin n) K} {D : Fin n → Der K n} (h : IsDual F D)
    (hn : ∀ i, LocallyNilpotent (D i)) (s : Finset (Fin n)) :
    ∀ p, (∀ i, i ∉ s → D i p = 0) → p ∈ (aeval F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K).range := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro p hp
    obtain ⟨c, rfl⟩ := const_of_dual h p fun i => hp i (Finset.notMem_empty i)
    exact ⟨C c, by simp [algebraMap_eq]⟩
  | insert a s ha ih =>
    have key : ∀ m : ℕ, ∀ p, (fun q => D a q)^[m] p = 0 → (∀ i, i ∉ insert a s → D i p = 0) →
        p ∈ (aeval F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K).range := by
      intro m
      induction m with
      | zero =>
        intro p hp _
        have : p = 0 := hp
        rw [this]
        exact Subalgebra.zero_mem _
      | succ m ihm =>
        intro p hp hs
        set c := (fun q => D a q)^[m] p with hc
        have hac : D a c = 0 := by
          rw [Function.iterate_succ_apply'] at hp
          exact hp
        have hic : ∀ i, i ∉ insert a s → D i c = 0 := by
          intro i hi
          rw [hc, iter_comm (D a) (D i) (fun p => dual_comm h a i p), hs i hi, iter_zero]
        have hcB := ih c (by
          intro i hi
          by_cases hia : i = a
          · rw [hia]; exact hac
          · exact hic i (by simp [hia, hi]))
        have hfac : (m.factorial : K) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
        set c' := C ((m.factorial : K)⁻¹) * c with hc'
        have hac' : D a c' = 0 := by
          rw [hc', ← algebraMap_eq, ← Algebra.smul_def, Derivation.map_smul, hac, smul_zero]
        have hFa : F a ∈ (aeval F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K).range :=
          ⟨X a, by simp⟩
        have hC : ∀ x : K, C x ∈ (aeval F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K).range :=
          fun x => ⟨C x, by simp [algebraMap_eq]⟩
        have ht : F a ^ m * c' ∈ (aeval F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K).range :=
          Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hFa m) (Subalgebra.mul_mem _ (hC _) hcB)
        have hit : (fun q => D a q)^[m] (F a ^ m * c') = c := by
          rw [iter_pow (D a) (F a) (by rw [h a a, if_pos rfl]) m c' hac', hc', ← mul_assoc]
          have : (m.factorial : MvPolynomial (Fin n) K) * C ((m.factorial : K)⁻¹) = 1 := by
            rw [← map_natCast (C : K →+* MvPolynomial (Fin n) K), ← C_mul, mul_inv_cancel₀ hfac, C_1]
          rw [this, one_mul]
        have hq : p - F a ^ m * c' ∈ (aeval F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K).range := by
          apply ihm
          · have e := iter_add (D a) m (p - F a ^ m * c') (F a ^ m * c')
            rw [sub_add_cancel, hit, ← hc] at e
            exact (left_eq_add.1 (by rw [add_comm]; exact e)) 
          · intro i hi
            have hia : i ≠ a := fun hh => hi (by simp [hh])
            have h1 : D i (F a) = 0 := by rw [h i a, if_neg hia]
            have h2 : D i c' = 0 := by
              rw [hc', ← algebraMap_eq, ← Algebra.smul_def, Derivation.map_smul, hic i hi, smul_zero]
            rw [map_sub, hs i hi, Derivation.leibniz, Derivation.leibniz_pow, h1, h2]
            simp
        have := Subalgebra.add_mem _ hq ht
        rwa [sub_add_cancel] at this
    intro p hp
    obtain ⟨m, hm⟩ := hn a p
    exact key m p hm hp

/-- A surjective endomorphism of a Noetherian ring is injective. -/
theorem inj_of_surj {A : Type} [CommRing A] [IsNoetherianRing A] (φ : A →+* A) (hs : Function.Surjective φ) :
    Function.Injective φ := by
  have hsucc : ∀ (k : ℕ) (y : A), (φ ^ (k + 1)) y = φ ((φ ^ k) y) := by
    intro k y
    rw [pow_succ']
    rfl
  have hsurj : ∀ k : ℕ, Function.Surjective (φ ^ k) := by
    intro k
    induction k with
    | zero => intro x; exact ⟨x, rfl⟩
    | succ k ih =>
      intro x
      obtain ⟨y, hy⟩ := hs x
      obtain ⟨z, hz⟩ := ih y
      exact ⟨z, by rw [hsucc, hz, hy]⟩
  let f : ℕ →o Ideal A := ⟨fun k => RingHom.ker (φ ^ k), monotone_nat_of_le_succ (by
    intro k y hy
    rw [RingHom.mem_ker] at hy ⊢
    rw [hsucc, hy, map_zero])⟩
  obtain ⟨k, hk⟩ := (monotone_stabilizes_iff_noetherian (R := A) (M := A)).2 inferInstance f
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := hsurj k x
  have h1 : y ∈ f (k + 1) := by
    change y ∈ RingHom.ker (φ ^ (k + 1))
    rw [RingHom.mem_ker, hsucc]
    exact hx
  rw [← hk (k + 1) (Nat.le_succ k)] at h1
  exact (RingHom.mem_ker).1 h1

theorem auto_of_nil [CharZero K] {F : Fin n → MvPolynomial (Fin n) K} {D : Fin n → Der K n} (h : IsDual F D)
    (hn : ∀ i, LocallyNilpotent (D i)) : IsAutomorphism F := by
  have hs : Function.Surjective (aeval F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K) := by
    intro p
    exact mem_range h hn Finset.univ p fun i hi => absurd (Finset.mem_univ i) hi
  exact ⟨inj_of_surj
    (aeval F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K).toRingHom hs, hs⟩

/-- The partial derivatives are locally nilpotent. -/
theorem pderiv_nil (i : Fin n) : LocallyNilpotent (pderiv i : Der K n) := by
  have mon : ∀ (k : ℕ) (s : Fin n →₀ ℕ) (a : K), s i = k →
      (fun q => (pderiv i : Der K n) q)^[k + 1] (monomial s a) = 0 := by
    intro k
    induction k with
    | zero =>
      intro s a hs
      rw [Function.iterate_succ_apply, pderiv_monomial, hs, Nat.cast_zero, mul_zero, monomial_zero, iter_zero]
    | succ k ih =>
      intro s a hs
      rw [Function.iterate_succ_apply, pderiv_monomial]
      apply ih
      simp [hs]
  have up : ∀ (m k : ℕ) (p : MvPolynomial (Fin n) K), (fun q => (pderiv i : Der K n) q)^[m] p = 0 →
      (fun q => (pderiv i : Der K n) q)^[k + m] p = 0 := by
    intro m k p hp
    rw [Function.iterate_add_apply, hp, iter_zero]
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial s a => exact ⟨_, mon _ s a rfl⟩
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨k, hk⟩ := hq
    refine ⟨k + m, ?_⟩
    rw [iter_add, up m k p hm, zero_add, add_comm k m, up k m q hk]

/-- The chain rule. -/
theorem chain {F : Fin n → MvPolynomial (Fin n) K} {D : Fin n → Der K n} (h : IsDual F D) (i : Fin n)
    (p : MvPolynomial (Fin n) K) : D i (aeval F p) = aeval F (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, h i j, Derivation.leibniz, pderiv_X]
    by_cases hij : i = j
    · subst hij
      simp [mul_comm]
    · rw [if_neg hij, Pi.single_eq_of_ne (Ne.symm hij)]
      simp [mul_comm]

theorem nil_of_auto {F : Fin n → MvPolynomial (Fin n) K} {D : Fin n → Der K n} (h : IsDual F D)
    (ha : IsAutomorphism F) (i : Fin n) : LocallyNilpotent (D i) := by
  have it : ∀ (m : ℕ) (q : MvPolynomial (Fin n) K), (fun q => D i q)^[m] (aeval F q) =
      aeval F ((fun q => (pderiv i : Der K n) q)^[m] q) := by
    intro m
    induction m with
    | zero => intro q; rfl
    | succ m ih => intro q; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, chain h, ih]
  intro p
  obtain ⟨q, rfl⟩ := ha.2 p
  obtain ⟨m, hm⟩ := pderiv_nil i q
  exact ⟨m, by rw [it, hm, map_zero]⟩

end OMA.P475326

open OMA.P475326 in
theorem OMA.solution : type_of% @OMA.S_mo_475326.main := by
  intro K _ _ n
  refine ⟨fun F => ⟨⟨exists_dual, fun ⟨D, hD⟩ => unit_of_dual hD⟩, fun D hD => ⟨fun D' hD' => dual_unique hD hD',
    dual_comm hD, fun ha i => nil_of_auto hD ha i, auto_of_nil hD⟩⟩, ?_, ?_⟩
  · intro hJ F D hD i
    exact nil_of_auto hD (hJ F (unit_of_dual hD)) i
  · intro hL F hF
    obtain ⟨D, hD⟩ := exists_dual hF
    exact auto_of_nil hD (hL F D hD)
