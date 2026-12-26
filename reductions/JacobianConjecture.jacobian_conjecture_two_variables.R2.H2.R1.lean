import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R2

/-!
# The plane Jacobian conjecture via bidegree and cubic descent

Over a finitely generated extension of the rationals, let A be the image
of a determinant-one substitution in B = k[x,y].
H1 asks for one rectangle of monomials in which the dimension of the
intersection with A exceeds a quarter of that of a slightly wider rectangle.
H2 asks for descent of existence of a root of a monic cubic from B to A.

Four translates of this intersection by 1, x, x², x³ give a cubic relation.
After clearing its leading coefficient, H2 splits off one linear factor.
The quadratic case needs no hypothesis. We prove squarefree pullback and
power closure using contraction of prime curves and use the discriminant.
Finally x in A gives y in A by differentiation and denominator cancellation.
-/

-- Credit: @PythonProgrammer77

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R2_H2_R1

open MvPolynomial RegularFunction

/-- Count all elements of the image of bidegree at most (m,n) by vector-space
dimension. Cancellations between large monomials in the generators are allowed. -/
def H1 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k], (⊤ : IntermediateField ℚ k).FG →
    ∀ (φ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k),
    (Jacobian ![φ (X 0), φ (X 1)]).det = 1 →
    ∃ m n : ℕ, (m + 4) * (n + 1) < 4 * Module.finrank k
      ((φ.range.toSubmodule ⊓ restrictSupport k
        {e : Fin 2 →₀ ℕ | e 0 ≤ m ∧ e 1 ≤ n}) : Submodule k _)

/-- A monic cubic over the image with a polynomial root has a root in the
image. The two roots are allowed to differ. -/
def H2 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k], (⊤ : IntermediateField ℚ k).FG →
    ∀ (φ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k),
    (Jacobian ![φ (X 0), φ (X 1)]).det = 1 →
    ∀ a ∈ φ.range, ∀ b ∈ φ.range, ∀ c ∈ φ.range,
      (∃ z : MvPolynomial (Fin 2) k, z ^ 3 + a * z ^ 2 + b * z + c = 0) →
      ∃ t ∈ φ.range, t ^ 3 + a * t ^ 2 + b * t + c = 0

variable {K : Type} [Field K]

theorem axes (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

theorem br (p q : MvPolynomial (Fin 2) K) : (Jacobian ![p, q]).det =
    pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q := by
  simp [Jacobian, Matrix.det_fin_two, mul_comm]

theorem mixed (i j : Fin 2) (f : MvPolynomial (Fin 2) K) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  by_cases hij : i = j
  · subst i
    rfl
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
    Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
  rw [add_right_comm m]
  ring

theorem degree_drop {f : MvPolynomial (Fin 2) K} {i : Fin 2} (hi : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hi)
    (fun s => s.sum fun _ e => e)
  have h : m + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hl := le_totalDegree h
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hl
  exact he.trans_lt (Nat.lt_of_succ_le hl)

variable [CharZero K]

theorem constant_of_zero (f : MvPolynomial (Fin 2) K) (h : ∀ i, pderiv i f = 0) : f = C (coeff 0 f) := by
  classical
  ext m
  by_cases hm : m = 0
  · subst m
    simp
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! e
    exact hm (Finsupp.ext e)
  have a := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [h, coeff_zero, Finsupp.sub_add_single_one_cancel hi] at a
  have nz (k : ℕ) : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [coeff_C, if_neg (Ne.symm hm)]
  exact (mul_eq_zero.mp a.symm).resolve_right (nz _)

theorem integrate (f : Polynomial K) : ∃ g, Polynomial.derivative g = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨u, rfl⟩ := hf
    obtain ⟨v, rfl⟩ := hg
    exact ⟨u + v, map_add _ _ _⟩
  | monomial m a =>
    have hn : (↑(m + 1) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    refine ⟨Polynomial.C (a / ↑(m + 1)) * Polynomial.X ^ (m + 1), ?_⟩
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
      ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hn, Polynomial.C_mul_X_pow_eq_monomial]

omit [CharZero K] in
/-- The gradient identity behind the kernel argument. -/
theorem gradient {p q f : MvPolynomial (Fin 2) K} (hpq : (Jacobian ![p, q]).det = 1)
    (hf : (Jacobian ![p, f]).det = 0) (i : Fin 2) :
    pderiv i f = (Jacobian ![f, q]).det * pderiv i p := by
  rw [br] at hpq hf ⊢
  rcases axes i with rfl | rfl
  · linear_combination -(pderiv 0 f) * hpq + (pderiv 0 q) * hf
  · linear_combination -(pderiv 1 f) * hpq + (pderiv 1 q) * hf

/-- If p has a polynomial mate q, the centralizer of p is exactly K[p]. -/
theorem centralizer {p q : MvPolynomial (Fin 2) K} (hpq : (Jacobian ![p, q]).det = 1)
    (f : MvPolynomial (Fin 2) K) (hf : (Jacobian ![p, f]).det = 0) :
    ∃ u : Polynomial K, Polynomial.aeval p u = f := by
  induction f using WellFounded.induction (measure (fun z : MvPolynomial (Fin 2) K => z.totalDegree)).wf with
  | h f ih =>
    by_cases hc : ∀ i, pderiv i f = 0
    · exact ⟨Polynomial.C (coeff 0 f), (Polynomial.aeval_C _ _).trans
        (constant_of_zero f hc).symm⟩
    push Not at hc
    obtain ⟨i, hi⟩ := hc
    let g := (Jacobian ![f, q]).det
    have grad : ∀ j, pderiv j f = g * pderiv j p := gradient hpq hf
    have smaller : g.totalDegree < f.totalDegree := by
      have lt := degree_drop hi
      rw [grad i] at hi lt
      rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hi) (right_ne_zero_of_mul hi)] at lt
      exact lt_of_le_of_lt (Nat.le_add_right _ _) lt
    have hg : (Jacobian ![p, g]).det = 0 := by
      have h := mixed (1 : Fin 2) (0 : Fin 2) f
      rw [grad (0 : Fin 2), grad (1 : Fin 2), pderiv_mul, pderiv_mul, mixed (1 : Fin 2) (0 : Fin 2) p] at h
      rw [br]
      linear_combination h
    obtain ⟨u, hu⟩ := ih g smaller hg
    obtain ⟨v, hv⟩ := integrate u
    have h0 : ∀ j, pderiv j (f - Polynomial.aeval p v) = 0 := by
      intro j
      rw [map_sub, Derivation.map_aeval, hv, hu, smul_eq_mul, grad j, sub_self]
    refine ⟨Polynomial.C (coeff 0 (f - Polynomial.aeval p v)) + v, ?_⟩
    rw [map_add, Polynomial.aeval_C, algebraMap_eq, ← constant_of_zero _ h0, sub_add_cancel]

variable (φ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K)

section
omit [CharZero K]

theorem poisson (hp : (Jacobian ![φ (X 0), φ (X 1)]).det = 1) (f g : MvPolynomial (Fin 2) K) :
    (Jacobian ![φ f, φ g]).det = φ ((Jacobian ![f, g]).det) := by
  have onX (i : Fin 2) (z : MvPolynomial (Fin 2) K) :
      (Jacobian ![φ (X i), φ z]).det = φ ((Jacobian ![X i, z]).det) := by
    induction z using MvPolynomial.induction_on with
    | C c => simp [br, algHom_C, algebraMap_eq]
    | add a b ha hb =>
      simp only [br, map_add, map_sub, map_mul] at ha hb ⊢
      linear_combination ha + hb
    | mul_X a j ha =>
      have hj : (Jacobian ![φ (X i), φ (X j)]).det = φ ((Jacobian ![X i, X j]).det) := by
        rw [br] at hp
        rcases axes i with rfl | rfl <;> rcases axes j with rfl | rfl <;> simp [br]
        all_goals first | exact hp | linear_combination -hp | ring
      simp only [br, pderiv_mul, map_sub, map_add, map_mul] at ha hj ⊢
      linear_combination φ (X j) * ha + φ a * hj
  induction f using MvPolynomial.induction_on with
  | C c => simp [br, algHom_C, algebraMap_eq]
  | add a b ha hb =>
    simp only [br, map_add, map_sub, map_mul] at ha hb ⊢
    linear_combination ha + hb
  | mul_X a j ha =>
    have hj := onX j g
    simp only [br, pderiv_mul, map_sub, map_add, map_mul] at ha hj ⊢
    linear_combination φ (X j) * ha + φ a * hj

end

theorem injective (hp : (Jacobian ![φ (X 0), φ (X 1)]).det = 1) : Function.Injective φ := by
  suffices inj : ∀ f, φ f = 0 → f = 0 by
    intro f g h
    exact sub_eq_zero.mp (inj (f - g) (by rw [map_sub, h, sub_self]))
  intro f
  induction f using WellFounded.induction (measure (fun z : MvPolynomial (Fin 2) K => z.totalDegree)).wf with
  | h f ih =>
    intro hf
    have all : ∀ i, pderiv i f = 0 := by
      intro i
      by_contra hi
      apply hi
      apply ih (pderiv i f) (degree_drop hi)
      rcases axes i with rfl | rfl
      · have e := poisson φ hp f (X 1)
        rw [hf, br, br, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ (0 : Fin 2))] at e
        simpa using e.symm
      · have e := poisson φ hp (X 0) f
        rw [hf, br, br, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ (1 : Fin 2))] at e
        simpa using e.symm
    have hc := constant_of_zero f all
    rw [hc, algHom_C, algebraMap_eq] at hf
    exact hc.trans hf

section
omit [CharZero K]

theorem y_stable (hp : (Jacobian ![φ (X 0), φ (X 1)]).det = 1) (hx : X 0 ∈ φ.range)
    (f : MvPolynomial (Fin 2) K) (hf : f ∈ φ.range) : pderiv 1 f ∈ φ.range := by
  have h : (Jacobian ![X 0, f]).det = pderiv 1 f := by
    rw [br, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ (1 : Fin 2)), one_mul, zero_mul, sub_zero]
  rw [← h]
  obtain ⟨a, ha⟩ := hx
  change φ a = X 0 at ha
  obtain ⟨b, hb⟩ := hf
  change φ b = f at hb
  exact ⟨(Jacobian ![a, b]).det, by change φ _ = _; rw [← poisson φ hp, ha, hb]⟩

theorem unit_reflect (hi : Function.Injective φ) (f : MvPolynomial (Fin 2) K) (hu : IsUnit (φ f)) :
    IsUnit f := by
  obtain ⟨c, hc, he⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have hf : f = C c := hi (he.trans (algHom_C φ c).symm)
  exact hf.symm ▸ hc.map (C : K →+* MvPolynomial (Fin 2) K)

theorem height_two {u : MvPolynomial (Fin 2) K} (hu : Irreducible u) {J : Ideal (MvPolynomial (Fin 2) K)} [J.IsPrime]
    (hJ : ¬ J.IsMaximal) (huJ : u ∈ J) : Ideal.span {u} = J := by
  have hdim : ringKrullDim (MvPolynomial (Fin 2) K) = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField K), Nat.card_eq_fintype_card]
    norm_num
  have : FiniteRingKrullDim (MvPolynomial (Fin 2) K) := by
    rw [finiteRingKrullDim_iff_ne_bot_and_top, hdim]
    norm_num
    exact fun e => ENat.ofNat_ne_top 2 (WithBot.coe_injective e)
  have : (Ideal.span {u}).IsPrime := (Ideal.span_singleton_prime hu.ne_zero).mpr hu.prime
  by_contra hn
  have lt : Ideal.span {u} < J := lt_of_le_of_ne
    ((Ideal.span_singleton_le_iff_mem J).mpr huJ) hn
  have h0 : (⊥ : Ideal (MvPolynomial (Fin 2) K)) < Ideal.span {u} :=
    bot_lt_iff_ne_bot.mpr (mt Ideal.span_singleton_eq_bot.mp hu.ne_zero)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime h0
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime lt
  apply hJ
  apply Ideal.isMaximal_of_height_eq_ringKrullDim
  refine le_antisymm Ideal.height_le_ringKrullDim_of_isPrime ?_
  rw [hdim, ← WithBot.coe_ofNat]
  apply WithBot.coe_le_coe.mpr
  rw [Ideal.height_bot, zero_add] at h1
  simpa only [one_add_one_eq_two] using (add_le_add_left h1 1).trans h2

theorem y_witness (hp : (Jacobian ![φ (X 0), φ (X 1)]).det = 1) (d : MvPolynomial (Fin 2) K) (hd : ¬ IsUnit d) :
    ∃ f ∈ φ.range, ¬ d ∣ pderiv 1 f := by
  by_contra! h
  have h1 := hp
  apply hd
  rw [isUnit_iff_dvd_one, ← h1, br]
  exact dvd_sub (dvd_mul_of_dvd_right (h (φ (X 1)) ⟨X 1, rfl⟩) _)
    (dvd_mul_of_dvd_left (h (φ (X 0)) ⟨X 0, rfl⟩) _)

end

theorem horizontal {a : MvPolynomial (Fin 2) K} (ha : pderiv 1 a = 0) :
    ∃ u : Polynomial K, Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) u = a := by
  apply centralizer (q := X 1)
  · simp [br]
  · rw [br, ha, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ (1 : Fin 2)), mul_zero, zero_mul, sub_self]

theorem horizontal_mem (hx : X 0 ∈ φ.range) {a : MvPolynomial (Fin 2) K} (ha : pderiv 1 a = 0) :
    a ∈ φ.range := by
  obtain ⟨u, hu⟩ := horizontal ha
  obtain ⟨b, hb⟩ := hx
  change φ b = X 0 at hb
  exact ⟨Polynomial.aeval b u, by
    change φ _ = _
    rw [← Polynomial.aeval_algHom_apply, hb, hu]⟩

/-- On a maximal residue field every element is algebraic and separable.
A derivative tangent to the prime divisor must therefore vanish on the
substitution image modulo that divisor. -/
theorem nonmaximal (hp : (Jacobian ![φ (X 0), φ (X 1)]).det = 1) {d : MvPolynomial (Fin 2) K} (hd : Irreducible d) :
    ¬ (Ideal.comap φ (Ideal.span {d})).IsMaximal := by
  intro hm
  let J := Ideal.comap φ (Ideal.span {d})
  let _ := Ideal.Quotient.field J
  have : Module.Finite K (MvPolynomial (Fin 2) K ⧸ J) := finite_of_finite_type_of_isJacobsonRing _ _
  have tangent (f : MvPolynomial (Fin 2) K) : d ∣ (Jacobian ![d, φ f]).det := by
    let z := Ideal.Quotient.mkₐ K J f
    let μ := minpoly K z
    have hz : IsIntegral K z := Algebra.IsIntegral.isIntegral z
    have sep : μ.Separable := (minpoly.irreducible hz).separable
    have test (q : Polynomial K) : Polynomial.aeval z q = 0 ↔ d ∣ Polynomial.aeval (φ f) q := by
      unfold z
      rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, Polynomial.aeval_algHom_apply φ,
        Ideal.mem_span_singleton]
    have hμ : Polynomial.aeval z μ = 0 := minpoly.aeval _ _
    have nd : ¬ d ∣ Polynomial.aeval (φ f) (Polynomial.derivative μ) :=
      mt (test _).mpr (sep.aeval_derivative_ne_zero hμ)
    obtain ⟨b, hb⟩ := (test _).mp hμ
    have he : Polynomial.aeval (φ f) (Polynomial.derivative μ) * (Jacobian ![d, φ f]).det =
        d * (Jacobian ![d, b]).det := by
      have h := congrArg (fun z => (Jacobian ![d, z]).det) hb
      simp only [br, Derivation.map_aeval, smul_eq_mul, pderiv_mul] at h
      rw [br, br]
      linear_combination h
    exact (hd.prime.dvd_or_dvd (show d ∣ _ from ⟨_, he⟩)).resolve_left nd
  have dv (i : Fin 2) : d ∣ pderiv i d := by
    have t₁ := tangent (X 0)
    have t₂ := tangent (X 1)
    have det := hp
    have h : pderiv i d = (Jacobian ![d, φ (X 1)]).det * pderiv i (φ (X 0)) -
        (Jacobian ![d, φ (X 0)]).det * pderiv i (φ (X 1)) := by
      rw [br, br]
      rw [br] at det
      rcases axes i with rfl | rfl
      · linear_combination -(pderiv 0 d) * det
      · linear_combination -(pderiv 1 d) * det
    rw [h]
    exact dvd_sub (dvd_mul_of_dvd_left t₂ _) (dvd_mul_of_dvd_left t₁ _)
  have zero (i : Fin 2) : pderiv i d = 0 := by
    by_contra hi
    obtain ⟨b, hb⟩ := dv i
    have lt := degree_drop hi
    have hn : b ≠ 0 := right_ne_zero_of_mul (hb ▸ hi : d * b ≠ 0)
    rw [hb, totalDegree_mul_of_isDomain hd.ne_zero hn] at lt
    omega
  have eq := constant_of_zero d zero
  have hn : coeff 0 d ≠ 0 := by
    intro hz
    exact hd.ne_zero (eq.trans (by rw [hz, map_zero]))
  exact hd.not_isUnit (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr hn, eq⟩)

/-- A common ambient prime divisor of two image elements lifts to a
nonunit common factor that can be removed inside the image. -/
theorem common (hp : (Jacobian ![φ (X 0), φ (X 1)]).det = 1) {a b d : MvPolynomial (Fin 2) K} (hd : Irreducible d)
    (ha : a ∈ φ.range) (hb : b ∈ φ.range) (nda : d ∣ a) (ndb : d ∣ b)
    (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ u ∈ φ.range, ¬ IsUnit u ∧ ∃ s ∈ φ.range, ∃ t ∈ φ.range, a = u * s ∧ b = u * t := by
  obtain ⟨v, hv⟩ := ha
  obtain ⟨w, hw⟩ := hb
  change φ v = a at hv
  change φ w = b at hw
  let J := Ideal.comap φ (Ideal.span {d})
  have : (Ideal.span {d}).IsPrime := (Ideal.span_singleton_prime hd.ne_zero).mpr hd.prime
  have hj : J.IsPrime := Ideal.comap_isPrime _ _
  have hvj : v ∈ J := by rw [Ideal.mem_comap, hv, Ideal.mem_span_singleton]; exact nda
  have hwj : w ∈ J := by rw [Ideal.mem_comap, hw, Ideal.mem_span_singleton]; exact ndb
  have hh : J ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at hvj hwj
    rw [hvj, map_zero] at hv
    rw [hwj, map_zero] at hw
    exact hne.elim (fun h => h hv.symm) (fun h => h hw.symm)
  obtain ⟨u, hu, pu⟩ := hj.exists_mem_prime_of_ne_bot hh
  have he : Ideal.span {u} = J := height_two pu.irreducible (nonmaximal φ hp hd) hu
  rw [← he, Ideal.mem_span_singleton] at hvj hwj
  obtain ⟨s, rfl⟩ := hvj
  obtain ⟨t, rfl⟩ := hwj
  rw [map_mul] at hv hw
  exact ⟨φ u, ⟨u, rfl⟩, mt (unit_reflect φ (injective φ hp) u) pu.not_isUnit,
    φ s, ⟨s, rfl⟩, φ t, ⟨t, rfl⟩, hv.symm, hw.symm⟩

omit [CharZero K] in
theorem proper_factor_lt {a b : MvPolynomial (Fin 2) K} (hn : a * b ≠ 0) (hu : ¬ IsUnit a) :
    b.totalDegree < (a * b).totalDegree := by
  have hpos : a.totalDegree ≠ 0 := by
    intro h
    have eq := totalDegree_eq_zero_iff_eq_C.mp h
    have nz : coeff 0 a ≠ 0 := by
      intro hz
      exact left_ne_zero_of_mul hn (eq.trans (by rw [hz, map_zero]))
    exact hu (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr nz, eq⟩)
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  omega

omit [CharZero K] in
theorem unit_mem {a : MvPolynomial (Fin 2) K} (hu : IsUnit a) : a ∈ φ.range := by
  obtain ⟨c, _, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  exact ⟨C c, algHom_C φ c⟩

/-- A polynomial which is rational in the pair is polynomial in the pair. -/
theorem remove_denominator (hp : (Jacobian ![φ (X 0), φ (X 1)]).det = 1)
    {f : MvPolynomial (Fin 2) K} (a : MvPolynomial (Fin 2) K) (ha : a ≠ 0) (ma : a ∈ φ.range) (haf : a * f ∈ φ.range) :
    f ∈ φ.range := by
  induction a using WellFounded.induction (measure (fun z : MvPolynomial (Fin 2) K => z.totalDegree)).wf with
  | h a ih =>
    by_cases hu : IsUnit a
    · obtain ⟨c, hc, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
      have hn := hc.ne_zero
      have hv : (C c⁻¹ : MvPolynomial (Fin 2) K) ∈ φ.range := ⟨C c⁻¹, algHom_C φ _⟩
      have h := φ.range.mul_mem hv haf
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul] at h
    obtain ⟨d, hd, hdv⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
    obtain ⟨u, _, nu, s, hs, t, ht, rfl, he⟩ := common φ hp hd ma haf hdv
      (dvd_mul_of_dvd_left hdv f) (.inl ha)
    rw [mul_assoc] at he
    rw [← mul_left_cancel₀ (left_ne_zero_of_mul ha) he] at ht
    exact ih s (proper_factor_lt ha nu) (right_ne_zero_of_mul ha) hs ht

/-- The last two nontrivial stages of ordinary differentiation in y supply a
nonzero horizontal denominator and its multiple by y. -/
theorem denominator (hp : (Jacobian ![φ (X 0), φ (X 1)]).det = 1) (hx : X 0 ∈ φ.range)
    (f : MvPolynomial (Fin 2) K) (hf : f ∈ φ.range) (hn : pderiv 1 f ≠ 0) :
    ∃ a : MvPolynomial (Fin 2) K, a ≠ 0 ∧ pderiv 1 a = 0 ∧ a * X 1 ∈ φ.range := by
  induction f using WellFounded.induction (measure (fun z : MvPolynomial (Fin 2) K => z.totalDegree)).wf with
  | h f ih =>
    by_cases hh : pderiv 1 (pderiv 1 f) = 0
    · refine ⟨pderiv 1 f, hn, hh, ?_⟩
      have hz : pderiv 1 (f - pderiv 1 f * X 1) = 0 := by
        rw [map_sub, pderiv_mul, hh, zero_mul, pderiv_X_self, mul_one, zero_add, sub_self]
      have h := φ.range.sub_mem hf (horizontal_mem φ hx hz)
      rwa [sub_sub_cancel] at h
    · exact ih _ (degree_drop hn) (y_stable φ hp hx f hf) hh

theorem bijective_of_x (hp : (Jacobian ![φ (X 0), φ (X 1)]).det = 1) (hx : X 0 ∈ φ.range) :
    Function.Bijective φ := by
  obtain ⟨f, hf, hn⟩ := y_witness φ hp 0 (by simp)
  rw [zero_dvd_iff] at hn
  obtain ⟨a, ha, da, hay⟩ := denominator φ hp hx f hf hn
  have hy : X 1 ∈ φ.range := remove_denominator φ hp a ha (horizontal_mem φ hx da) hay
  refine ⟨injective φ hp, ?_⟩
  intro g
  change g ∈ φ.range
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨C c, algHom_C φ c⟩
  | add a b ha hb => exact φ.range.add_mem ha hb
  | mul_X a i h =>
    apply φ.range.mul_mem h
    rcases axes i with rfl | rfl
    · exact hx
    · exact hy

omit [CharZero K] in
theorem partial_dvd {a : MvPolynomial (Fin 2) K} {i : Fin 2} (h : a ∣ pderiv i a) : pderiv i a = 0 := by
  by_contra hi
  obtain ⟨b, hb⟩ := h
  have lt := degree_drop hi
  have hn : a * b ≠ 0 := hb ▸ hi
  rw [hb, totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at lt
  omega

/-- Pulling back an irreducible equation never creates a repeated component. -/
theorem squarefree_pullback (hp : (Jacobian ![φ (X 0), φ (X 1)]).det = 1)
    {u : MvPolynomial (Fin 2) K} (hu : Irreducible u) : Squarefree (φ u) := by
  have hn : φ u ≠ 0 := (map_ne_zero_iff φ (injective φ hp)).mpr hu.ne_zero
  apply (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hn).mpr
  intro d hd he
  have hdu := dvd_trans (dvd_mul_right d d) he
  let J := Ideal.comap φ (Ideal.span {d})
  have : (Ideal.span {d}).IsPrime := (Ideal.span_singleton_prime hd.ne_zero).mpr hd.prime
  have hj : J.IsPrime := Ideal.comap_isPrime _ _
  have huj : u ∈ J := by rw [Ideal.mem_comap, Ideal.mem_span_singleton]; exact hdu
  have ej : Ideal.span {u} = J := height_two hu (nonmaximal φ hp hd) huj
  obtain ⟨g, hg⟩ := he
  have dv (i : Fin 2) : d ∣ pderiv i (φ u) := by
    rw [hg, pderiv_mul, pderiv_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have zero (i : Fin 2) : pderiv i u = 0 := by
    apply partial_dvd
    rw [← Ideal.mem_span_singleton, ej, Ideal.mem_comap, Ideal.mem_span_singleton]
    rcases axes i with rfl | rfl
    · have h := poisson φ hp u (X 1)
      rw [br, br, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_one, mul_zero, sub_zero] at h
      rw [← h]
      exact dvd_sub (dvd_mul_of_dvd_left (dv _) _) (dvd_mul_of_dvd_left (dv _) _)
    · have h := poisson φ hp (X 0) u
      rw [br, br, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        one_mul, zero_mul, sub_zero] at h
      rw [← h]
      exact dvd_sub (dvd_mul_of_dvd_right (dv _) _) (dvd_mul_of_dvd_right (dv _) _)
  have eq := constant_of_zero u zero
  have hc : coeff 0 u ≠ 0 := by
    intro hz
    exact hu.ne_zero (eq.trans (by rw [hz, map_zero]))
  exact hu.not_isUnit (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr hc, eq⟩)

/-- If a positive power of a polynomial is in the image, so is the polynomial. -/
theorem power_mem (hp : (Jacobian ![φ (X 0), φ (X 1)]).det = 1)
    {n : ℕ} (hn : n ≠ 0) (r : MvPolynomial (Fin 2) K)
    (hr : r ^ n ∈ φ.range) : r ∈ φ.range := by
  induction r using WellFounded.induction (measure (fun z : MvPolynomial (Fin 2) K => z.totalDegree)).wf with
  | h r ih =>
    by_cases hz : r = 0
    · rw [hz]; exact φ.range.zero_mem
    by_cases hu : IsUnit r
    · exact unit_mem φ hu
    obtain ⟨f, hf⟩ := hr
    change φ f = r ^ n at hf
    have nz : f ≠ 0 := by
      rintro rfl
      rw [map_zero] at hf
      exact pow_ne_zero n hz hf.symm
    have nu : ¬ IsUnit f := by
      intro h
      have hv := h.map φ
      rw [hf] at hv
      exact hu (isUnit_of_dvd_unit (dvd_pow_self r hn) hv)
    obtain ⟨u, h, t, ht⟩ := WfDvdMonoid.exists_irreducible_factor nu nz
    have hu' : ¬ IsUnit (φ u) := mt (unit_reflect φ (injective φ hp) u) h.not_isUnit
    obtain ⟨s, hs⟩ : φ u ∣ r := by
      apply ((squarefree_pullback φ hp h).dvd_pow_iff_dvd hn).mp
      rw [← hf, ht, map_mul]
      exact dvd_mul_right _ _
    rw [hs] at hz hf ⊢
    rw [mul_pow] at hf
    have hm : φ u ∈ φ.range := ⟨u, rfl⟩
    apply φ.range.mul_mem hm
    apply ih s
    · change s.totalDegree < r.totalDegree
      rw [hs]
      exact proper_factor_lt hz hu'
    exact remove_denominator φ hp _ (pow_ne_zero n (left_ne_zero_of_mul hz))
      (φ.range.pow_mem hm n) ⟨f, hf⟩

/-- Quadratic descent holds even for a nonmonic equation. -/
theorem quadratic_mem (hp : (Jacobian ![φ (X 0), φ (X 1)]).det = 1)
    {a b c z : MvPolynomial (Fin 2) K}
    (ha : a ∈ φ.range) (hb : b ∈ φ.range) (hc : c ∈ φ.range)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (h : a * z ^ 2 + b * z + c = 0) :
    z ∈ φ.range := by
  by_cases h0 : a = 0
  · subst a
    simp only [zero_mul, zero_add] at h
    have nb : b ≠ 0 := by
      intro e
      rw [e, zero_mul, zero_add] at h
      simp [e, h] at hne
    apply remove_denominator φ hp b nb hb
    rw [eq_neg_of_add_eq_zero_left h]
    exact φ.range.neg_mem hc
  have e : (2 * a * z + b) ^ 2 = b ^ 2 - 4 * a * c := by
    linear_combination 4 * a * h
  have hm : 2 * a * z + b ∈ φ.range := by
    apply power_mem φ hp (by decide : 2 ≠ 0)
    rw [e]
    exact φ.range.sub_mem (φ.range.pow_mem hb 2)
      (φ.range.mul_mem (φ.range.mul_mem (φ.range.natCast_mem 4) ha) hc)
  apply remove_denominator φ hp (2 * a) (mul_ne_zero (by norm_num) h0)
    (φ.range.mul_mem (φ.range.natCast_mem 2) ha)
  simpa only [add_sub_cancel_right] using φ.range.sub_mem hm hb

/-- The monic cubic hypothesis also handles a relation with arbitrary
leading coefficient, even when the root it gives is a different one. -/
theorem cubic_mem (hp : (Jacobian ![φ (X 0), φ (X 1)]).det = 1)
    (fg : (⊤ : IntermediateField ℚ K).FG) (split : H2)
    {a b c d z : MvPolynomial (Fin 2) K}
    (ha : a ∈ φ.range) (hb : b ∈ φ.range) (hc : c ∈ φ.range) (hd : d ∈ φ.range)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (h : a * z ^ 3 + b * z ^ 2 + c * z + d = 0) : z ∈ φ.range := by
  by_cases na : a = 0
  · subst a
    simp only [zero_mul, zero_add] at h
    exact quadratic_mem φ hp hb hc hd (hne.resolve_left (not_not.mpr rfl)) h
  let w := a * z
  have hw : w ^ 3 + b * w ^ 2 + a * c * w + a ^ 2 * d = 0 := by
    unfold w
    linear_combination a ^ 2 * h
  obtain ⟨t, mt, ht⟩ := split fg φ hp b hb _ (φ.range.mul_mem ha hc)
    _ (φ.range.mul_mem (φ.range.pow_mem ha 2) hd) ⟨w, hw⟩
  apply remove_denominator φ hp a na ha
  change w ∈ φ.range
  by_cases e : w = t
  · exact e.symm ▸ mt
  have fac : (w - t) * (1 * w ^ 2 + (b + t) * w + (t ^ 2 + b * t + a * c)) = 0 := by
    linear_combination hw - ht
  exact quadratic_mem φ hp φ.range.one_mem (φ.range.add_mem hb mt)
    (φ.range.add_mem (φ.range.add_mem (φ.range.pow_mem mt 2) (φ.range.mul_mem hb mt))
      (φ.range.mul_mem ha hc)) (.inl one_ne_zero)
    ((mul_eq_zero.mp fac).resolve_left (sub_ne_zero.mpr e))

omit [CharZero K] in
/-- Scaling the second generator does not affect invertibility. -/
theorem undo_scaling (F : RegularFunction K (Fin 2) (Fin 2)) (c : K) (hc : c ≠ 0)
    (h : Function.Bijective (bind₁ ![F 0, C c⁻¹ * F 1])) :
    Function.Bijective (bind₁ F) := by
  let S : RegularFunction K (Fin 2) (Fin 2) := ![X 0, C c⁻¹ * X 1]
  let T : RegularFunction K (Fin 2) (Fin 2) := ![X 0, C c * X 1]
  have e : (fun i => bind₁ F (S i)) = ![F 0, C c⁻¹ * F 1] := by
    funext i
    fin_cases i <;> simp [S]
  have sur : Function.Surjective (bind₁ S) := by
    intro f
    refine ⟨bind₁ T f, ?_⟩
    have eg : (fun i => bind₁ S (T i)) = X := by
      funext i
      fin_cases i <;> simp [S, T]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [bind₁_bind₁, eg, bind₁_X_left]
    rfl
  constructor
  · intro a b he
    obtain ⟨r, rfl⟩ := sur a
    obtain ⟨t, rfl⟩ := sur b
    rw [bind₁_bind₁, bind₁_bind₁, e] at he
    exact congrArg _ (h.1 he)
  · intro a
    obtain ⟨b, hb⟩ := h.2 a
    exact ⟨bind₁ S b, by rw [bind₁_bind₁, e, hb]⟩

section
omit [CharZero K]

/-- Count the monomials in a rectangle with two independent side lengths. -/
theorem rectangle_rank (k : Type) [Field k] (m n : ℕ) :
    Module.finrank k (restrictSupport k {e : Fin 2 →₀ ℕ | e 0 ≤ m ∧ e 1 ≤ n}) =
      (m + 1) * (n + 1) := by
  let S := {e : Fin 2 →₀ ℕ | e 0 ≤ m ∧ e 1 ≤ n}
  let E : S ≃ Fin (m+1) × Fin (n+1) :=
    { toFun := fun f => (⟨f.val 0, Nat.lt_succ_of_le f.property.1⟩,
                         ⟨f.val 1, Nat.lt_succ_of_le f.property.2⟩)
      invFun := fun p => ⟨Finsupp.equivFunOnFinite.symm ![p.1.val, p.2.val], by
        change _ ≤ m ∧ _ ≤ n
        simpa using And.intro (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)⟩
      left_inv := by
        intro f
        apply Subtype.ext
        ext i
        fin_cases i <;> simp
      right_inv := by
        intro p
        apply Prod.ext <;> apply Fin.ext <;> simp }
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport k S), Nat.card_congr E]
  simp

theorem rectangle_bounds {m n : ℕ} (f : MvPolynomial (Fin 2) K) :
    f ∈ restrictSupport K {e : Fin 2 →₀ ℕ | e 0 ≤ m ∧ e 1 ≤ n} ↔
      f.degreeOf 0 ≤ m ∧ f.degreeOf 1 ≤ n := by
  rw [mem_restrictSupport_iff, degreeOf_le_iff, degreeOf_le_iff]
  exact ⟨fun h => ⟨fun _ he => (h he).1, fun _ he => (h he).2⟩,
    fun h e he => ⟨h.1 e he, h.2 e he⟩⟩

theorem rectangle_finite (k : Type) [Field k] (m n : ℕ) :
    Module.Finite k (restrictSupport k {e : Fin 2 →₀ ℕ | e 0 ≤ m ∧ e 1 ≤ n}) := by
  refine Submodule.finiteDimensional_of_le (S₂ := restrictDegree (Fin 2) k (max m n)) ?_
  intro f h
  rw [mem_restrictDegree]
  intro e he i
  rw [mem_restrictSupport_iff] at h
  have p : e 0 ≤ m ∧ e 1 ≤ n := h he
  rcases axes i with rfl | rfl
  · exact p.1.trans (le_max_left _ _)
  · exact p.2.trans (le_max_right _ _)

/-- Four copies of the bounded space map into a rectangle with just three
additional columns. A nonzero kernel vector gives a relation in x. -/
theorem cubic_from_rank (m n : ℕ) (V : Submodule K (MvPolynomial (Fin 2) K))
    (le : V ≤ restrictSupport K {e : Fin 2 →₀ ℕ | e 0 ≤ m ∧ e 1 ≤ n})
    (big : (m + 4) * (n + 1) < 4 * Module.finrank K V) :
    ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, ∃ d ∈ V, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧
      a * (X 0) ^ 3 + b * (X 0) ^ 2 + c * X 0 + d = 0 := by
  let W := restrictSupport K {e : Fin 2 →₀ ℕ | e 0 ≤ m + 3 ∧ e 1 ≤ n}
  let : Module.Finite K W := rectangle_finite K (m + 3) n
  let := rectangle_finite K m n
  let : Module.Finite K V := Submodule.finiteDimensional_of_le le
  let L : (V × V × V × V) →ₗ[K] MvPolynomial (Fin 2) K :=
    { toFun := fun v =>
        v.1.val * X 0 ^ 3 + v.2.1.val * X 0 ^ 2 + v.2.2.1.val * X 0 + v.2.2.2.val
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; ring
      map_smul' := by intros; simp [smul_add] }
  have shifts (f : V) (i : ℕ) (hi : i ≤ 3) : f.val * X 0 ^ i ∈ W := by
    have hf := (rectangle_bounds _).mp (le f.property)
    apply (rectangle_bounds _).mpr
    constructor
    · apply le_trans (degreeOf_mul_le _ _ _)
      rw [degreeOf_X_self_pow]
      exact Nat.add_le_add hf.1 hi
    · apply le_trans (degreeOf_mul_le _ _ _)
      rw [degreeOf_X_pow_of_ne _ (by decide : (1 : Fin 2) ≠ 0), add_zero]
      exact hf.2
  have lands (v : V × V × V × V) : L v ∈ W := by
    have a := shifts v.1 3 le_rfl
    have b := shifts v.2.1 2 (by decide)
    have c := shifts v.2.2.1 1 (by decide)
    have d := shifts v.2.2.2 0 (by decide)
    rw [pow_one] at c
    rw [pow_zero, mul_one] at d
    exact W.add_mem (W.add_mem (W.add_mem a b) c) d
  let M := L.codRestrict W lands
  have less : Module.finrank K W < Module.finrank K (V × V × V × V) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod]
    have w : Module.finrank K W = (m + 4) * (n + 1) := rectangle_rank K (m + 3) n
    rw [w]
    omega
  obtain ⟨v, hv, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M) less)
  have he := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
  refine ⟨_, v.1.property, _, v.2.1.property, _, v.2.2.1.property, _, v.2.2.2.property, ?_, he⟩
  by_contra! hz
  exact ne (Prod.ext (Subtype.ext hz.1) (Prod.ext (Subtype.ext hz.2.1)
    (Prod.ext (Subtype.ext hz.2.2.1) (Subtype.ext hz.2.2.2))))

end

theorem main : H1 → H2 → OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R2.H2 := by
  intro size split k _ _ fg F d hd det i
  rw [Jacobian, Matrix.det_fin_two, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
    Matrix.of_apply] at det
  let G : RegularFunction k (Fin 2) (Fin 2) := ![F 0, C d⁻¹ * F 1]
  let ψ := bind₁ G
  have hd' : (C d⁻¹ : MvPolynomial (Fin 2) k) * C d = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  have hp : (Jacobian ![ψ (X 0), ψ (X 1)]).det = 1 := by
    simp [br, ψ, G]
    linear_combination C d⁻¹ * det + hd'
  obtain ⟨m, n, big⟩ := size fg ψ hp
  obtain ⟨a, ha, b, hb, c, hc, r, hr, ne, eq⟩ := cubic_from_rank m n
    (ψ.range.toSubmodule ⊓ restrictSupport k {e : Fin 2 →₀ ℕ | e 0 ≤ m ∧ e 1 ≤ n})
    inf_le_right big
  have hx : X 0 ∈ ψ.range := cubic_mem ψ hp fg split ha.1 hb.1 hc.1 hr.1 ne eq
  exact (undo_scaling F d hd (bijective_of_x ψ hp hx)).2 (X i)

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R2_H2_R1
