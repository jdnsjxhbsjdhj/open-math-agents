import OMAStatements.S_mo_373777

/-!
Source: https://mathoverflow.net/questions/373777
Credit: @Kay0k1

A lift of δ to K[z] is given by the image f of z, and it is logarithmic when f takes the value δ(σ i) at
σ i. Lifts on both charts agree on the overlap exactly when f is a polynomial of degree at most 2.
-/

open Polynomial LaurentPolynomial

namespace OMA.S_mo_373777

/-! ### Derivations from dual numbers -/

section dual

variable {S : Type*} [CommRing S]

lemma IsDer.zero {D : S → S} (h : IsDer D) : D 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero] at h1
  exact left_eq_add.1 h1

lemma IsDer.one {D : S → S} (h : IsDer D) : D 1 = 0 := by
  have h1 := h.mul 1 1
  rw [mul_one, one_mul] at h1
  exact left_eq_add.1 h1

lemma IsDer.neg {D : S → S} (h : IsDer D) (a : S) : D (-a) = -D a := by
  have h1 := h.add (-a) a
  rw [neg_add_cancel, h.zero] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

lemma IsDer.sub {D : S → S} (h : IsDer D) (a b : S) : D (a - b) = D a - D b := by
  rw [sub_eq_add_neg, h.add, h.neg, sub_eq_add_neg]

lemma IsDer.diff {D D' : S → S} (h : IsDer D) (h' : IsDer D') : IsDer fun x => D x - D' x :=
  ⟨fun a b => by rw [h.add, h'.add]; ring, fun a b => by rw [h.mul, h'.mul]; ring⟩

lemma IsDer.lin {D D' : S → S} (h : IsDer D) (h' : IsDer D') (c : S) :
    IsDer fun x => c * D x + D' x :=
  ⟨fun a b => by rw [h.add, h'.add]; ring, fun a b => by rw [h.mul, h'.mul]; ring⟩

/-- Dual numbers. -/
def dn (x y : S) : TrivSqZeroExt S S := TrivSqZeroExt.inl x + TrivSqZeroExt.inr y

lemma dn_fst (x y : S) : (dn x y).fst = x := by simp [dn]

lemma dn_snd (x y : S) : (dn x y).snd = y := by simp [dn]

lemma dual_mul_snd (x y : TrivSqZeroExt S S) : (x * y).snd = x.fst * y.snd + y.fst * x.snd := by
  rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul]

/-- The derivation given by a section of the dual numbers. -/
lemma der_of_hom (F : S →+* TrivSqZeroExt S S) (hF : ∀ s, (F s).fst = s) :
    IsDer fun s => (F s).snd := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [map_add, TrivSqZeroExt.snd_add]
  · rw [map_mul, dual_mul_snd, hF, hF]

variable {K : Type*} [Field K]

/-- The coefficients of the section. -/
noncomputable def coefHom (δ : Derivation ℤ K K) (S : Type*) [CommRing S] [Algebra K S] :
    K →+* TrivSqZeroExt S S where
  toFun a := dn (algebraMap K S a) (algebraMap K S (δ a))
  map_one' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [dn_fst, map_one, TrivSqZeroExt.fst_one]
    · rw [dn_snd, δ.map_one_eq_zero, map_zero, TrivSqZeroExt.snd_one]
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [dn_fst, map_zero, TrivSqZeroExt.fst_zero]
    · rw [dn_snd, map_zero, map_zero, TrivSqZeroExt.snd_zero]
  map_add' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_add, dn_fst, dn_fst, dn_fst, map_add]
    · rw [TrivSqZeroExt.snd_add, dn_snd, dn_snd, dn_snd, map_add, map_add]
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_mul, dn_fst, dn_fst, dn_fst, map_mul]
    · rw [dual_mul_snd, dn_snd, dn_snd, dn_snd, dn_fst, dn_fst, δ.leibniz, map_add, smul_eq_mul,
        smul_eq_mul, map_mul, map_mul]

lemma coefHom_apply (δ : Derivation ℤ K K) [Algebra K S] (a : K) :
    coefHom δ S a = dn (algebraMap K S a) (algebraMap K S (δ a)) := rfl

/-- A derivation that kills the constants is linear. -/
def toRel [Algebra K S] (D : S → S) (h : IsDer D) (hD : ∀ a, D (algebraMap K S a) = 0) :
    S →ₗ[K] S where
  toFun := D
  map_add' := h.add
  map_smul' a x := by
    rw [Algebra.smul_def, h.mul, hD, mul_zero, add_zero, RingHom.id_apply, Algebra.smul_def]

lemma rel_const [Algebra K S] (u : S →ₗ[K] S) (hu : ∀ a b, u (a * b) = a * u b + b * u a) (a : K) :
    u (algebraMap K S a) = 0 := by
  have h1 : u 1 = 0 := by
    have h2 := hu 1 1
    rw [mul_one, one_mul] at h2
    exact left_eq_add.1 h2
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

lemma rel_der [Algebra K S] {u : S →ₗ[K] S} (hu : ∀ a b, u (a * b) = a * u b + b * u a) :
    IsDer fun x => u x := ⟨fun a b => map_add u a b, hu⟩

lemma preserves {D : S → S} (hD : IsDer D) {g : S} (h : D g ∈ Ideal.span {g}) :
    ∀ x ∈ Ideal.span {g}, D x ∈ Ideal.span {g} := by
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [hD.mul]
  exact add_mem (Ideal.mul_mem_left _ _ h)
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g))

end dual

variable {K : Type*} [Field K]

/-- The derivation of `K[z]` that extends `δ` and maps `z` to `f`. -/
lemma exists_pder (δ : Derivation ℤ K K) (f : K[X]) : ∃ D : K[X] → K[X], IsDer D ∧
    (∀ a, D (algebraMap K K[X] a) = algebraMap K K[X] (δ a)) ∧ D X = f := by
  let F : K[X] →+* TrivSqZeroExt K[X] K[X] := Polynomial.eval₂RingHom (coefHom δ K[X]) (dn X f)
  have hC : ∀ a, F (Polynomial.C a) = coefHom δ K[X] a := fun a => Polynomial.eval₂_C _ _
  have hX : F X = dn X f := Polynomial.eval₂_X _ _
  have hF : ∀ s, (F s).fst = s := by
    have h : ((TrivSqZeroExt.fstHom K[X] K[X] K[X]).toRingHom.comp F) = RingHom.id K[X] := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · change (F (Polynomial.C a)).fst = _
        rw [hC, coefHom_apply, dn_fst]
        rfl
      · change (F X).fst = _
        rw [hX, dn_fst]
        rfl
    exact fun s => RingHom.congr_fun h s
  refine ⟨fun s => (F s).snd, der_of_hom F hF, fun a => ?_, ?_⟩
  · change (F (Polynomial.C a)).snd = _
    rw [hC, coefHom_apply, dn_snd]
  · change (F X).snd = _
    rw [hX, dn_snd]

/-- The derivation of `K[z, 1/z]` that extends `δ` and maps `z` to `h`. -/
lemma exists_lder (δ : Derivation ℤ K K) (h : K[T;T⁻¹]) :
    ∃ D : K[T;T⁻¹] → K[T;T⁻¹], IsDer D ∧
      (∀ a, D (algebraMap K K[T;T⁻¹] a) = algebraMap K K[T;T⁻¹] (δ a)) ∧ D (T 1) = h := by
  have hT : (T 1 : K[T;T⁻¹]) * T (-1) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  have hval : dn (T 1) h * dn (T (-1)) (-(T (-1) * T (-1) * h)) = 1 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_mul, dn_fst, dn_fst, hT, TrivSqZeroExt.fst_one]
    · rw [dual_mul_snd, dn_fst, dn_fst, dn_snd, dn_snd, TrivSqZeroExt.snd_one]
      linear_combination (-(T (-1) * h)) * hT
  let x : (TrivSqZeroExt K[T;T⁻¹] K[T;T⁻¹])ˣ :=
    ⟨_, _, hval, (mul_comm _ _).trans hval⟩
  let F : K[T;T⁻¹] →+* TrivSqZeroExt K[T;T⁻¹] K[T;T⁻¹] :=
    LaurentPolynomial.eval₂ (coefHom δ K[T;T⁻¹]) x
  have hC : ∀ a, F (LaurentPolynomial.C a) = coefHom δ K[T;T⁻¹] a := fun a =>
    LaurentPolynomial.eval₂_C _ _ a
  have hX : F (T 1) = dn (T 1) h := by
    have h1 := LaurentPolynomial.eval₂_T_n (coefHom δ K[T;T⁻¹]) x 1
    rw [pow_one, Nat.cast_one] at h1
    exact h1
  have hF : ∀ s, (F s).fst = s := by
    have h : ((TrivSqZeroExt.fstHom K[T;T⁻¹] K[T;T⁻¹] K[T;T⁻¹]).toRingHom.comp F) =
        RingHom.id K[T;T⁻¹] := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (X : K[X])) ?_
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · change (F (toLaurent (Polynomial.C a))).fst = toLaurent (Polynomial.C a)
        rw [toLaurent_C, hC, coefHom_apply, dn_fst]
        rfl
      · change (F (toLaurent X)).fst = toLaurent X
        rw [toLaurent_X, hX, dn_fst]
    exact fun s => RingHom.congr_fun h s
  refine ⟨fun s => (F s).snd, der_of_hom F hF, fun a => ?_, ?_⟩
  · change (F (LaurentPolynomial.C a)).snd = _
    rw [hC, coefHom_apply, dn_snd]
  · change (F (T 1)).snd = _
    rw [hX, dn_snd]

/-- Restrictions can be checked on constants and on the coordinate. -/
lemma restricts_of {φ : K[X] →ₐ[K] K[T;T⁻¹]} {δ : Derivation ℤ K K} {D : K[X] → K[X]}
    {D' : K[T;T⁻¹] → K[T;T⁻¹]} (hD : IsDer D) (hD' : IsDer D')
    (h1 : ∀ a, D (algebraMap K K[X] a) = algebraMap K K[X] (δ a))
    (h2 : ∀ a, D' (algebraMap K K[T;T⁻¹] a) = algebraMap K K[T;T⁻¹] (δ a))
    (h3 : D' (φ X) = φ (D X)) : Restricts φ D D' := by
  intro p
  have hC : ∀ a, D' (φ (Polynomial.C a)) = φ (D (Polynomial.C a)) := by
    intro a
    have e1 : φ (Polynomial.C a) = algebraMap K K[T;T⁻¹] a := φ.commutes a
    have e2 : D (Polynomial.C a) = algebraMap K K[X] (δ a) := h1 a
    rw [e1, e2, h2, φ.commutes]
  have hmul : ∀ p q, D' (φ p) = φ (D p) → D' (φ q) = φ (D q) → D' (φ (p * q)) = φ (D (p * q)) := by
    intro p q hp hq
    rw [map_mul, hD'.mul, hD.mul, hp, hq, map_add, map_mul, map_mul]
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add, hD'.add, hD.add, map_add, hp, hq]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    exact hmul _ _ h h3

lemma res₀_X : res₀ K X = T 1 := toLaurent_X

lemma resInf_X : resInf K X = T (-1) := by
  change LaurentPolynomial.invert (toLaurent X) = _
  rw [toLaurent_X, invert_T]

lemma res₀_C (a : K) : res₀ K (Polynomial.C a) = LaurentPolynomial.C a := toLaurent_C a

lemma resInf_C (a : K) : resInf K (Polynomial.C a) = LaurentPolynomial.C a := by
  change LaurentPolynomial.invert (toLaurent (Polynomial.C a)) = _
  rw [toLaurent_C, invert_C]

lemma T_mul_inv : (T 1 : K[T;T⁻¹]) * T (-1) = 1 := by
  rw [← T_add, add_neg_cancel, T_zero]

section lifts

variable {n : ℕ} {σ : Fin n → K} {δ : Derivation ℤ K K}

lemma lift₀_iff {D : K[X] → K[X]} (hD : IsDer D)
    (h : ∀ a, D (algebraMap K K[X] a) = algebraMap K K[X] (δ a)) :
    LogLift (I₀ σ) δ D ↔ ∀ i, (D X).eval (σ i) = δ (σ i) := by
  have h1 : ∀ i, D (X - Polynomial.C (σ i)) ∈ I₀ σ i ↔ (D X).eval (σ i) = δ (σ i) := by
    intro i
    have e : D (Polynomial.C (σ i)) = Polynomial.C (δ (σ i)) := h (σ i)
    rw [I₀, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hD.sub, e,
      Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
  constructor
  · intro h2 i
    exact (h1 i).1 (h2.2.2 i _ (Ideal.mem_span_singleton_self _))
  · intro h2
    exact ⟨hD, h, fun i => preserves hD ((h1 i).2 (h2 i))⟩

lemma liftInf_of {D : K[X] → K[X]} (hD : IsDer D)
    (h : ∀ a, D (algebraMap K K[X] a) = algebraMap K K[X] (δ a))
    (h2 : ∀ i, σ i ≠ 0 → (D X).eval (σ i)⁻¹ = -(δ (σ i) * ((σ i)⁻¹) ^ 2)) :
    LogLift (IInf σ) δ D := by
  refine ⟨hD, h, fun i => preserves hD ?_⟩
  by_cases h0 : σ i = 0
  · rw [h0, map_zero, zero_mul, sub_zero, Ideal.span_singleton_one]
    trivial
  · have e : D (Polynomial.C (σ i)) = Polynomial.C (δ (σ i)) := h (σ i)
    have e1 : D (1 - Polynomial.C (σ i) * X) =
        -(Polynomial.C (σ i) * D X + X * Polynomial.C (δ (σ i))) := by
      rw [hD.sub, hD.one, hD.mul, e, zero_sub]
    have e2 : (X - Polynomial.C (σ i)⁻¹) ∣ D (1 - Polynomial.C (σ i) * X) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, e1]
      simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, h2 i h0]
      field_simp
      ring
    obtain ⟨r, hr⟩ := e2
    rw [Ideal.mem_span_singleton]
    refine ⟨-(Polynomial.C (σ i)⁻¹) * r, ?_⟩
    have e3 : Polynomial.C (σ i) * Polynomial.C (σ i)⁻¹ = 1 := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ h0, Polynomial.C_1]
    rw [hr]
    linear_combination (-(X * r)) * e3

/-- The restriction of a logarithmic lift from the first chart is logarithmic. -/
lemma log₀ {D : K[X] → K[X]} {D' : K[T;T⁻¹] → K[T;T⁻¹]} (hD' : IsDer D')
    (h : ∀ i, ∀ x ∈ I₀ σ i, D x ∈ I₀ σ i) (hr : Restricts (res₀ K) D D') :
    ∀ i, ∀ x ∈ I₀₁ σ i, D' x ∈ I₀₁ σ i := by
  intro i
  refine preserves hD' ?_
  have e : T 1 - LaurentPolynomial.C (σ i) = res₀ K (X - Polynomial.C (σ i)) := by
    rw [map_sub, res₀_X, res₀_C]
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (h i _ (Ideal.mem_span_singleton_self _))
  rw [e, hr, ← ha, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

lemma logInf {D : K[X] → K[X]} {D' : K[T;T⁻¹] → K[T;T⁻¹]} (hD' : IsDer D')
    (h : ∀ i, ∀ x ∈ IInf σ i, D x ∈ IInf σ i) (hr : Restricts (resInf K) D D') :
    ∀ i, ∀ x ∈ I₀₁ σ i, D' x ∈ I₀₁ σ i := by
  intro i
  refine preserves hD' ?_
  have e0 : resInf K (1 - Polynomial.C (σ i) * X) = 1 - LaurentPolynomial.C (σ i) * T (-1) := by
    rw [map_sub, map_one, map_mul, resInf_X, resInf_C]
  have e : T 1 - LaurentPolynomial.C (σ i) = T 1 * resInf K (1 - Polynomial.C (σ i) * X) := by
    rw [e0]
    linear_combination (LaurentPolynomial.C (σ i)) * (T_mul_inv (K := K))
  have e' : resInf K (1 - Polynomial.C (σ i) * X) =
      T (-1) * (T 1 - LaurentPolynomial.C (σ i)) := by
    rw [e0]
    linear_combination -(T_mul_inv (K := K))
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (h i _ (Ideal.mem_span_singleton_self _))
  rw [Ideal.mem_span_singleton']
  refine ⟨(T 1 * resInf K a + D' (T 1)) * T (-1), ?_⟩
  have e2 : D' (T 1 - LaurentPolynomial.C (σ i)) =
      (T 1 * resInf K a + D' (T 1)) * resInf K (1 - Polynomial.C (σ i) * X) := by
    rw [e, hD'.mul, hr, ← ha, map_mul]
    ring
  rw [e2, e']
  ring

end lifts

/-! ### Interpolation -/

lemma interp {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.card ≤ 3) {v : ι → K}
    (hv : Set.InjOn v s) (r : ι → K) : ∃ a b c : K, ∀ i ∈ s, r i = a + b * v i + c * v i ^ 2 := by
  let p := Lagrange.interpolate s v r
  have h1 : p.degree < (3 : ℕ) :=
    (Lagrange.degree_interpolate_lt r hv).trans_le (by exact_mod_cast hs)
  have h2 : p.degree ≤ 2 := by
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    refine Polynomial.coeff_eq_zero_of_degree_lt (h1.trans_le ?_)
    have : 2 < m := by exact_mod_cast hm
    exact_mod_cast this
  have h3 := Polynomial.eq_quadratic_of_degree_le_two h2
  refine ⟨p.coeff 0, p.coeff 1, p.coeff 2, fun i hi => ?_⟩
  have h4 : p.eval (v i) = r i := Lagrange.eval_interpolate_at_node r hv hi
  rw [← h4]
  conv_lhs => rw [h3]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  ring

lemma cls_eq_zero {M : Type*} [AddCommGroup M] [Module K M] {L : Submodule K M}
    (N : Submodule K L) (θ : L) : cls N θ = 0 ↔ θ ∈ N :=
  Submodule.Quotient.mk_eq_zero N

section cocycles

variable {n : ℕ} {σ : Fin n → K}

lemma exists_cocycle (hσ : Function.Injective σ) (δ : Derivation ℤ K K) : ∃ θ, KSCocycle σ δ θ := by
  classical
  let f := Lagrange.interpolate Finset.univ σ fun i => δ (σ i)
  have hf : ∀ i, f.eval (σ i) = δ (σ i) := fun i =>
    Lagrange.eval_interpolate_at_node (fun i => δ (σ i)) hσ.injOn (Finset.mem_univ i)
  let s : Finset (Fin n) := Finset.univ.filter fun i => σ i ≠ 0
  let g := Lagrange.interpolate s (fun i => (σ i)⁻¹) fun i => -(δ (σ i) * ((σ i)⁻¹) ^ 2)
  have hg : ∀ i, σ i ≠ 0 → g.eval (σ i)⁻¹ = -(δ (σ i) * ((σ i)⁻¹) ^ 2) := fun i hi =>
    Lagrange.eval_interpolate_at_node (v := fun i => (σ i)⁻¹)
      (fun i => -(δ (σ i) * ((σ i)⁻¹) ^ 2)) (fun i _ j _ hij => hσ (inv_injective hij))
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
  obtain ⟨D₀, d1, h1, h2⟩ := exists_pder δ f
  obtain ⟨DInf, d2, h3, h4⟩ := exists_pder δ g
  obtain ⟨D₀', d3, h5, h6⟩ := exists_lder δ (res₀ K f)
  obtain ⟨DInf', d4, h7, h8⟩ := exists_lder δ (-(T 1 * T 1 * resInf K g))
  have r1 : Restricts (res₀ K) D₀ D₀' := restricts_of d1 d3 h1 h5 (by rw [res₀_X, h6, h2])
  have r2 : Restricts (resInf K) DInf DInf' := by
    refine restricts_of d2 d4 h3 h7 ?_
    have h9 := congrArg DInf' (T_mul_inv (K := K))
    rw [d4.mul, d4.one, h8] at h9
    rw [resInf_X, h4]
    linear_combination (T (-1)) * h9 +
      (T 1 * T (-1) * resInf K g + resInf K g - DInf' (T (-1))) * (T_mul_inv (K := K))
  have l1 : LogLift (I₀ σ) δ D₀ := (lift₀_iff d1 h1).2 fun i => by rw [h2, hf]
  have l2 : LogLift (IInf σ) δ DInf := liftInf_of d2 h3 fun i hi => by rw [h4, hg i hi]
  have l3 := log₀ d3 l1.2.2 r1
  have l4 := logInf d4 l2.2.2 r2
  let θ := toRel (K := K) (fun x => D₀' x - DInf' x) (d3.diff d4) fun a => by
    rw [h5, h7, sub_self]
  exact ⟨⟨θ, (d3.diff d4).mul, fun i x hx => sub_mem (l3 i x hx) (l4 i x hx)⟩, D₀, DInf, D₀', DInf',
    l1, l2, d3, d4, r1, r2, fun x => rfl⟩

lemma lift_comb {R : Type*} [CommRing R] [Algebra K R] {I : Fin n → Ideal R} {δ δ' : Derivation ℤ K K}
    {D D₁ : R → R} (d1 : LogLift I δ D) (d2 : LogLift I δ' D₁) (c : K) :
    LogLift I (c • δ + δ') fun x => algebraMap K R c * D x + D₁ x := by
  refine ⟨d1.1.lin d2.1 _, fun a => ?_, fun i x hx => ?_⟩
  · change algebraMap K R c * D (algebraMap K R a) + D₁ (algebraMap K R a) = _
    rw [Derivation.add_apply, Derivation.smul_apply, d1.2.1, d2.2.1, map_add, smul_eq_mul, map_mul]
  · exact add_mem (Ideal.mul_mem_left _ _ (d1.2.2 i x hx)) (d2.2.2 i x hx)

lemma KSCocycle.comb {δ δ' : Derivation ℤ K K} {θ θ' : LogTangent K (I₀₁ σ)} (h : KSCocycle σ δ θ)
    (h' : KSCocycle σ δ' θ') (c : K) : KSCocycle σ (c • δ + δ') (c • θ + θ') := by
  obtain ⟨A, B, A', B', a1, a2, a6, a7, a3, a4, a5⟩ := h
  obtain ⟨E, F, E', F', b1, b2, b6, b7, b3, b4, b5⟩ := h'
  refine ⟨_, _, fun x => algebraMap K K[T;T⁻¹] c * A' x + E' x,
    fun x => algebraMap K K[T;T⁻¹] c * B' x + F' x, lift_comb a1 b1 c, lift_comb a2 b2 c,
    a6.lin b6 _, a7.lin b7 _, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · change _ * A' (res₀ K x) + E' (res₀ K x) = res₀ K (_ * A x + E x)
    rw [a3 x, b3 x, map_add, map_mul, (res₀ K).commutes]
  · change _ * B' (resInf K x) + F' (resInf K x) = resInf K (_ * B x + F x)
    rw [a4 x, b4 x, map_add, map_mul, (resInf K).commutes]
  · change c • θ.1 x + θ'.1 x = _
    rw [a5, b5, Algebra.smul_def]
    ring

lemma KSCocycle.zero {θ : LogTangent K (I₀₁ σ)} (h : KSCocycle σ 0 θ) : θ ∈ Coboundary σ := by
  obtain ⟨A, B, A', B', a1, a2, a6, a7, a3, a4, a5⟩ := h
  have hA : ∀ a, A (algebraMap K K[X] a) = 0 := fun a => by
    rw [a1.2.1, Derivation.zero_apply, map_zero]
  have hB : ∀ a, B (algebraMap K K[X] a) = 0 := fun a => by
    rw [a2.2.1, Derivation.zero_apply, map_zero]
  have hA' : ∀ a, A' (algebraMap K K[T;T⁻¹] a) = 0 := fun a => by
    rw [← (res₀ K).commutes a, a3, hA, map_zero]
  have hB' : ∀ a, B' (algebraMap K K[T;T⁻¹] a) = 0 := fun a => by
    rw [← (resInf K).commutes a, a4, hB, map_zero]
  exact ⟨toRel A a1.1 hA, ⟨a1.1.mul, a1.2.2⟩, toRel B a2.1 hB, ⟨a2.1.mul, a2.2.2⟩, toRel A' a6 hA',
    ⟨a6.mul, log₀ a6 a1.2.2 a3⟩, toRel B' a7 hB', ⟨a7.mul, logInf a7 a2.2.2 a4⟩, a3, a4,
    LinearMap.ext a5⟩

lemma KSCocycle.unique {δ : Derivation ℤ K K} {θ θ' : LogTangent K (I₀₁ σ)} (h : KSCocycle σ δ θ)
    (h' : KSCocycle σ δ θ') :
    cls (Coboundary σ) θ = cls (Coboundary σ) θ' := by
  have h1 := h.comb h' (-1)
  have e1 : (-1 : K) • δ + δ = 0 := by rw [neg_one_smul, neg_add_cancel]
  rw [e1] at h1
  have h2 := h1.zero
  have e2 : θ - θ' = (-1 : K) • ((-1 : K) • θ + θ') := by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    change θ.1 x - θ'.1 x = (-1 : K) • ((-1 : K) • θ.1 x + θ'.1 x)
    rw [neg_smul, one_smul, neg_smul, one_smul]
    ring
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero]
  rw [e2]
  exact Submodule.smul_mem _ _ h2

/-- The Kodaira-Spencer map. -/
lemma exists_ks (hσ : Function.Injective σ) : ∃ κ, IsKodairaSpencer σ κ := by
  choose c hc using exists_cocycle hσ
  have h1 : ∀ (a : K) δ δ', cls (Coboundary σ) (c (a • δ + δ')) =
      a • cls (Coboundary σ) (c δ) + cls (Coboundary σ) (c δ') := by
    intro a δ δ'
    rw [← map_smul, ← map_add]
    exact (hc _).unique ((hc δ).comb (hc δ') a)
  have h0 : cls (Coboundary σ) (c 0) = 0 := (cls_eq_zero _ _).2 (hc 0).zero
  refine ⟨{ toFun := fun δ => cls (Coboundary σ) (c δ), map_add' := ?_, map_smul' := ?_ },
    fun δ θ h => (hc δ).unique h⟩
  · intro δ δ'
    have := h1 1 δ δ'
    rwa [one_smul, one_smul] at this
  · intro a δ
    have := h1 a δ 0
    rwa [add_zero, h0, add_zero] at this

/-! ### Vanishing -/

lemma global_of_zero (hσ : Function.Injective σ) {κ : Derivation ℤ K K →ₗ[K] H1 σ}
    (hκ : IsKodairaSpencer σ κ) {δ : Derivation ℤ K K} (h : κ δ = 0) : GlobalLift σ δ := by
  obtain ⟨θ, hθ⟩ := exists_cocycle hσ δ
  rw [hκ δ θ hθ, cls_eq_zero] at h
  obtain ⟨u, hu, v, hv, u', hu', v', hv', h1, h2, h3⟩ := h
  obtain ⟨A, B, A', B', a1, a2, a6, a7, a3, a4, a5⟩ := hθ
  refine ⟨fun x => A x - u x, fun x => B x - v x, fun x => A' x - u' x,
    ⟨a1.1.diff (rel_der hu.1), fun a => ?_, fun i x hx => sub_mem (a1.2.2 i x hx) (hu.2 i x hx)⟩,
    ⟨a2.1.diff (rel_der hv.1), fun a => ?_, fun i x hx => sub_mem (a2.2.2 i x hx) (hv.2 i x hx)⟩,
    a6.diff (rel_der hu'.1), fun x => ?_, fun x => ?_⟩
  · change A _ - u _ = _
    rw [rel_const u hu.1, sub_zero, a1.2.1]
  · change B _ - v _ = _
    rw [rel_const v hv.1, sub_zero, a2.2.1]
  · change A' (res₀ K x) - u' (res₀ K x) = res₀ K (A x - u x)
    rw [a3 x, h1 x, map_sub]
  · have h4 := a5 (resInf K x)
    rw [h3, LinearMap.sub_apply] at h4
    change A' (resInf K x) - u' (resInf K x) = resInf K (B x - v x)
    rw [map_sub, ← a4 x, ← h2 x]
    linear_combination -h4

lemma riccati_of_global {δ : Derivation ℤ K K} (h : GlobalLift σ δ) :
    ∃ a b c : K, ∀ i, δ (σ i) = a + b * σ i + c * σ i ^ 2 := by
  obtain ⟨A, B, D, a1, a2, a6, a3, a4⟩ := h
  have h1 := (lift₀_iff a1.1 a1.2.1).1 a1
  have e1 : D (T 1) = res₀ K (A X) := by rw [← res₀_X, a3]
  have e2 : D (T (-1)) = resInf K (B X) := by rw [← resInf_X, a4]
  have e3 := congrArg D (T_mul_inv (K := K))
  rw [a6.mul, a6.one, e1, e2] at e3
  have e4 : res₀ K (A X) = -(T 1 * T 1 * resInf K (B X)) := by
    linear_combination (T 1) * e3 - (res₀ K (A X)) * (T_mul_inv (K := K))
  have e5 : A X * X ^ (B X).natDegree = -(X ^ 2 * (B X).reverse) := by
    refine Polynomial.toLaurent_injective ?_
    rw [map_mul, map_neg, map_mul, toLaurent_reverse, toLaurent_X_pow, toLaurent_X_pow]
    have e6 : toLaurent (A X) = -(T 1 * T 1 * LaurentPolynomial.invert (toLaurent (B X))) := e4
    have e7 : (T ((2 : ℕ) : ℤ) : K[T;T⁻¹]) = T 1 * T 1 := by
      rw [← T_add]
      rfl
    rw [e6, e7]
    ring
  have h2 : (A X).natDegree ≤ 2 := by
    by_cases h0 : A X = 0
    · rw [h0, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have e6 := congrArg Polynomial.natDegree e5
      rw [Polynomial.natDegree_mul_X_pow _ h0, Polynomial.natDegree_neg] at e6
      have e7 : (X ^ 2 * (B X).reverse : K[X]).natDegree ≤ 2 + (B X).natDegree :=
        Polynomial.natDegree_mul_le.trans
          (add_le_add (Polynomial.natDegree_X_pow_le 2) (Polynomial.reverse_natDegree_le _))
      omega
  have h3 := Polynomial.eq_quadratic_of_degree_le_two (Polynomial.natDegree_le_iff_degree_le.1 h2)
  refine ⟨(A X).coeff 0, (A X).coeff 1, (A X).coeff 2, fun i => ?_⟩
  rw [← h1 i]
  conv_lhs => rw [h3]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  ring

lemma global_of_riccati {δ : Derivation ℤ K K}
    (h : ∃ a b c : K, ∀ i, δ (σ i) = a + b * σ i + c * σ i ^ 2) : GlobalLift σ δ := by
  obtain ⟨a, b, c, h⟩ := h
  let f : K[X] := Polynomial.C a + Polynomial.C b * X + Polynomial.C c * (X * X)
  let g : K[X] := -(Polynomial.C a * (X * X) + Polynomial.C b * X + Polynomial.C c)
  obtain ⟨A, d1, h1, h2⟩ := exists_pder δ f
  obtain ⟨B, d2, h3, h4⟩ := exists_pder δ g
  obtain ⟨D, d3, h5, h6⟩ := exists_lder δ (res₀ K f)
  refine ⟨A, B, D, (lift₀_iff d1 h1).2 fun i => ?_, liftInf_of d2 h3 fun i hi => ?_, d3,
    restricts_of d1 d3 h1 h5 (by rw [res₀_X, h6, h2]), restricts_of d2 d3 h3 h5 ?_⟩
  · rw [h2, h i]
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  · rw [h4, h i]
    simp only [g, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    field_simp
  · have e3 := congrArg D (T_mul_inv (K := K))
    rw [d3.mul, d3.one, h6] at e3
    have hT := T_mul_inv (K := K)
    have e4 : D (T (-1)) = -(T (-1) * T (-1) * res₀ K f) := by
      linear_combination (T (-1)) * e3 - (D (T (-1))) * hT
    rw [resInf_X, h4, e4]
    simp only [f, g, map_add, map_mul, map_neg, res₀_X, res₀_C, resInf_X, resInf_C]
    linear_combination (-(LaurentPolynomial.C b * T (-1)) -
      LaurentPolynomial.C c * (T 1 * T (-1) + 1)) * hT

lemma zero_of_global {κ : Derivation ℤ K K →ₗ[K] H1 σ} (hκ : IsKodairaSpencer σ κ)
    {δ : Derivation ℤ K K} (h : GlobalLift σ δ) : κ δ = 0 := by
  obtain ⟨A, B, D, a1, a2, a6, a3, a4⟩ := h
  rw [hκ δ 0 ⟨A, B, D, D, a1, a2, a6, a6, a3, a4, fun x => by
    rw [sub_self]
    rfl⟩, map_zero]

lemma zero_iff_riccati (hσ : Function.Injective σ) {κ : Derivation ℤ K K →ₗ[K] H1 σ}
    (hκ : IsKodairaSpencer σ κ) (δ : Derivation ℤ K K) :
    κ δ = 0 ↔ ∃ a b c : K, ∀ i, δ (σ i) = a + b * σ i + c * σ i ^ 2 :=
  ⟨fun h => riccati_of_global (global_of_zero hσ hκ h),
    fun h => zero_of_global hκ (global_of_riccati h)⟩

end cocycles

lemma cross {σ : Fin 4 → K} (hσ : Function.Injective σ) (δ : Derivation ℤ K K) :
    δ (crossRatio σ) = 0 ↔ ∃ a b c : K, ∀ i, δ (σ i) = a + b * σ i + c * σ i ^ 2 := by
  have ne : ∀ i j, i ≠ j → σ i - σ j ≠ 0 := fun i j hij => sub_ne_zero.2 (hσ.ne hij)
  have h02 := ne 0 2 (by decide)
  have h03 := ne 0 3 (by decide)
  have h12 := ne 1 2 (by decide)
  have h10 := ne 1 0 (by decide)
  have key : ∀ a b c : K, δ (σ 0) = a + b * σ 0 + c * σ 0 ^ 2 → δ (σ 1) = a + b * σ 1 + c * σ 1 ^ 2 →
      δ (σ 2) = a + b * σ 2 + c * σ 2 ^ 2 →
      (δ (crossRatio σ) = 0 ↔ δ (σ 3) = a + b * σ 3 + c * σ 3 ^ 2) := by
    intro a b c e0 e1 e2
    have hb : (σ 0 - σ 3) * (σ 1 - σ 2) ≠ 0 := mul_ne_zero h03 h12
    rw [crossRatio, Derivation.leibniz_div, smul_eq_mul,
      mul_eq_zero, or_iff_right (pow_ne_zero 2 (inv_ne_zero hb))]
    have e : ((σ 0 - σ 3) * (σ 1 - σ 2)) • δ ((σ 0 - σ 2) * (σ 1 - σ 3)) -
        ((σ 0 - σ 2) * (σ 1 - σ 3)) • δ ((σ 0 - σ 3) * (σ 1 - σ 2)) =
        (δ (σ 3) - (a + b * σ 3 + c * σ 3 ^ 2)) * ((σ 0 - σ 2) * (σ 1 - σ 2) * (σ 1 - σ 0)) := by
      simp only [Derivation.leibniz, map_sub, smul_eq_mul, e0, e1, e2]
      ring
    rw [e, mul_eq_zero, or_iff_left (mul_ne_zero (mul_ne_zero h02 h12) h10), sub_eq_zero]
  constructor
  · intro h
    obtain ⟨a, b, c, habc⟩ := interp ({0, 1, 2} : Finset (Fin 4)) (by decide) (v := σ) hσ.injOn
      fun i => δ (σ i)
    have e0 := habc 0 (by decide)
    have e1 := habc 1 (by decide)
    have e2 := habc 2 (by decide)
    have e3 := (key a b c e0 e1 e2).1 h
    refine ⟨a, b, c, fun i => ?_⟩
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  · rintro ⟨a, b, c, h⟩
    exact (key a b c (h 0) (h 1) (h 2)).2 (h 3)

end OMA.S_mo_373777

open OMA.S_mo_373777

theorem OMA.solution : type_of% @OMA.S_mo_373777.main := by
  intro K _
  refine ⟨fun n σ hσ => ⟨exists_cocycle hσ, ?_⟩, fun n σ hσ κ hκ =>
    ⟨fun δ => ⟨global_of_zero hσ hκ, zero_of_global hκ⟩, zero_iff_riccati hσ hκ, fun hn => ?_⟩,
    fun σ hσ κ hκ δ => (zero_iff_riccati hσ hκ δ).trans (cross hσ δ).symm⟩
  · obtain ⟨κ, hκ⟩ := exists_ks hσ
    refine ⟨κ, hκ, fun κ' hκ' => LinearMap.ext fun δ => ?_⟩
    obtain ⟨θ, hθ⟩ := exists_cocycle hσ δ
    rw [hκ δ θ hθ, hκ' δ θ hθ]
  · refine LinearMap.ext fun δ => (zero_iff_riccati hσ hκ δ).2 ?_
    obtain ⟨a, b, c, h⟩ := interp (Finset.univ : Finset (Fin n)) (by simpa using hn) (v := σ) hσ.injOn
      fun i => δ (σ i)
    exact ⟨a, b, c, fun i => h i (Finset.mem_univ i)⟩
