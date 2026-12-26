import OMAStatements.S_wp_general_elephant_problem

open OMA.S_wp_general_elephant_problem
open Filter Topology Set

namespace OMA.PElephant

variable {ζ : ℂ} {a r : ℕ}

lemma gen_pow (k : ℕ) (p : Fin 3 → ℂ) :
    (gen ζ a ^ k).mulVec p = ![ζ ^ k * p 0, (ζ⁻¹) ^ k * p 1, (ζ ^ a) ^ k * p 2] := by
  unfold gen
  rw [Matrix.diagonal_pow]
  ext i
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> simp

lemma gen_one (p : Fin 3 → ℂ) : (gen ζ a).mulVec p = ![ζ * p 0, ζ⁻¹ * p 1, ζ ^ a * p 2] := by
  have := gen_pow (ζ := ζ) (a := a) 1 p
  simpa using this

lemma gen_det (h : ζ ≠ 0) : (gen ζ a).det = ζ ^ a := by
  unfold gen
  rw [Matrix.det_diagonal, Fin.prod_univ_three]
  simp [h]

lemma gen_r (hζ : IsPrimitiveRoot ζ r) : gen ζ a ^ r = 1 := by
  unfold gen
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_one]
  congr 1
  ext i
  have h := hζ.pow_eq_one
  fin_cases i
  · simp [h]
  · simp [h]
  · have h2 : (ζ ^ a) ^ r = 1 := by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
    simp [h2]

/-- The quotient map on the plane. -/
def tau (r : ℕ) (q : ℂ × ℂ) : ℂ × ℂ × ℂ := (q.1 ^ r, q.2 ^ r, q.1 * q.2)

lemma tau_cont : Continuous (tau r) := by unfold tau; fun_prop

lemma tau_mem (q : ℂ × ℂ) : tau r q ∈ duValA r := by simp [tau, duValA, mul_pow]

lemma tau_surj (hr : r ≠ 0) {s : ℂ × ℂ × ℂ} (hs : s ∈ duValA r) : ∃ q, tau r q = s := by
  obtain ⟨u, v, w⟩ := s
  have hs' : u * v = w ^ r := hs
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero hr)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq v (Nat.pos_of_ne_zero hr)
  rcases eq_or_ne x 0 with h | h
  · have hu : u = 0 := by rw [← hx, h, zero_pow hr]
    have hw : w = 0 := by
      rw [hu, zero_mul] at hs'; exact pow_eq_zero_iff hr |>.1 hs'.symm
    exact ⟨(x, y), by simp [tau, hy, hu, hw, h, hr]⟩
  · refine ⟨(x, w / x), ?_⟩
    have hu : u ≠ 0 := by rw [← hx]; exact pow_ne_zero _ h
    have : (w / x) ^ r = v := by rw [div_pow, hx, ← hs']; field_simp
    simp only [tau, hx, this]
    rw [mul_div_cancel₀ _ h]

/-- The fibres are the orbits. -/
lemma tau_fib (hr : r ≠ 0) (hζ : IsPrimitiveRoot ζ r) {p q : ℂ × ℂ} (h : tau r p = tau r q) :
    ∃ k : ℕ, q = (ζ ^ k * p.1, (ζ⁻¹) ^ k * p.2) := by
  haveI : NeZero r := ⟨hr⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hr
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [tau, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rcases eq_or_ne x 0 with hx | hx
  · have hx' : x' = 0 := by
      rw [hx, zero_pow hr] at h1; exact pow_eq_zero_iff hr |>.1 h1.symm
    rcases eq_or_ne y 0 with hy | hy
    · have hy' : y' = 0 := by
        rw [hy, zero_pow hr] at h2; exact pow_eq_zero_iff hr |>.1 h2.symm
      exact ⟨0, by simp [hx, hx', hy, hy']⟩
    · have hy' : y' ≠ 0 := by
        rintro rfl; rw [zero_pow hr] at h2; exact hy (pow_eq_zero_iff hr |>.1 h2)
      obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one (ξ := y / y') (by rw [div_pow, h2]; field_simp)
      refine ⟨k, ?_⟩
      have e : y = ζ ^ k * y' := by rw [hk]; field_simp
      simp only [hx, hx', mul_zero, Prod.mk.injEq, true_and]
      rw [e, inv_pow]; field_simp
  · obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one (ξ := x' / x) (by rw [div_pow, ← h1]; field_simp)
    have e : x' = ζ ^ k * x := by rw [hk]; field_simp
    refine ⟨k, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨e, ?_⟩
    rw [e] at h3
    have h4 : y = ζ ^ k * y' := mul_left_cancel₀ hx (by linear_combination h3)
    rw [h4, inv_pow]; field_simp

lemma tau_closed (hr : r ≠ 0) : IsClosedMap (tau r) := by
  have : IsProperMap (tau r) := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨tau_cont, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have h1 : Tendsto (fun q : ℂ × ℂ => ‖q‖ ^ r) (Bornology.cobounded (ℂ × ℂ)) atTop :=
      (tendsto_pow_atTop hr).comp tendsto_norm_cobounded_atTop
    refine tendsto_atTop_mono (fun q => ?_) h1
    rcases le_total ‖q.1‖ ‖q.2‖ with h | h
    · rw [Prod.norm_def, max_eq_right h, ← norm_pow]
      exact (norm_fst_le (tau r q).2).trans (norm_snd_le (tau r q))
    · rw [Prod.norm_def, max_eq_left h, ← norm_pow]
      exact norm_fst_le (tau r q)
  exact this.isClosedMap

/-- `tau` is open onto the surface. -/
lemma tau_open (hr : r ≠ 0) (hζ : IsPrimitiveRoot ζ r) {D : Set (ℂ × ℂ)} (hD : IsOpen D) :
    ∃ W, IsOpen W ∧ tau r '' D = duValA r ∩ W := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hr
  let D' : Set (ℂ × ℂ) := ⋃ k : ℕ, {p | ((ζ ^ k * p.1, (ζ⁻¹) ^ k * p.2) : ℂ × ℂ) ∈ D}
  have hD' : IsOpen D' := isOpen_iUnion fun k => hD.preimage (by fun_prop)
  refine ⟨(tau r '' D'ᶜ)ᶜ, (tau_closed hr _ hD'.isClosed_compl).isOpen_compl, ?_⟩
  ext s
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨tau_mem q, ?_⟩
    rintro ⟨p, hp, hpq⟩
    obtain ⟨k, hk⟩ := tau_fib hr hζ hpq
    exact hp (mem_iUnion.2 ⟨k, by rw [mem_setOf_eq, ← hk]; exact hq⟩)
  · rintro ⟨hs, hs2⟩
    obtain ⟨p, rfl⟩ := tau_surj hr hs
    have hp : p ∈ D' := by
      by_contra hc
      exact hs2 ⟨p, hc, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    refine ⟨_, hk, ?_⟩
    have h1 : (ζ ^ k) ^ r = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    simp only [tau, mul_pow, inv_pow, Prod.mk.injEq]
    refine ⟨by rw [h1, one_mul], by rw [h1]; simp, by field_simp⟩

lemma quot_eq (p : Fin 3 → ℂ) : quot r p = tau r (p 0, p 1) := rfl

lemma part1 (hr : 2 ≤ r) (ha : Nat.Coprime a r) (hζ : IsPrimitiveRoot ζ r) (f : (Fin 3 → ℂ) → ℂ)
    (hf : IsElephant ζ a f) (hz : zCoeff f ≠ 0) :
      f 0 = 0 ∧
      ∃ U : Set (Fin 3 → ℂ), IsOpen U ∧ 0 ∈ U ∧ (∀ p ∈ U, (gen ζ a).mulVec p ∈ U) ∧
        (∀ p ∈ U, f p = 0 → f ((gen ζ a).mulVec p) = 0 ∧ DifferentiableAt ℂ f p ∧ fderiv ℂ f p ≠ 0) ∧
        (∀ p ∈ U, ∀ q ∈ U, f p = 0 → f q = 0 →
          (quot r p = quot r q ↔ ∃ k : ℕ, q = (gen ζ a ^ k).mulVec p)) ∧
        Continuous (quot r) ∧
        ∀ O ⊆ U, IsOpen O → ∃ W : Set (ℂ × ℂ × ℂ), IsOpen W ∧ quot r '' {p ∈ O | f p = 0} = duValA r ∩ W := by
  have hr0 : r ≠ 0 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hr0
  obtain ⟨hfa, hfe⟩ := hf
  have hf0 : f 0 = 0 := by
    have h1 := hfe.self_of_nhds
    rw [Matrix.mulVec_zero, gen_det hζ0] at h1
    have h2 : ζ ^ a ≠ 1 := by
      intro h
      have h3 := (hζ.pow_eq_one_iff_dvd a).1 h
      have h4 := Nat.Coprime.eq_one_of_dvd ha.symm h3
      omega
    have h3 : (ζ ^ a - 1) * f 0 = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2)
  refine ⟨hf0, ?_⟩
  -- the local coordinates `(x, y, f)`
  let F : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun p => ![p 0, p 1, f p]
  let L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, fderiv ℂ f 0]
  have hL : HasStrictFDerivAt F L 0 := by
    rw [hasStrictFDerivAt_pi']
    intro i
    fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).hasStrictFDerivAt
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 1).hasStrictFDerivAt
    · exact hfa.hasStrictFDerivAt
  have hinj : Function.Injective (L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : v 0 = 0 := congrFun hv 0
    have h1 : v 1 = 0 := congrFun hv 1
    have h2 : fderiv ℂ f 0 v = 0 := congrFun hv 2
    have e : v = v 2 • (Pi.single 2 1 : Fin 3 → ℂ) := by
      ext i; fin_cases i <;> simp [h0, h1]
    rw [e, map_smul, smul_eq_mul] at h2
    have h3 : v 2 = 0 := (mul_eq_zero.1 h2).resolve_right hz
    rw [e, h3, zero_smul]
  let L' : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) :=
    (LinearEquiv.ofInjectiveEndo (L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) hinj).toContinuousLinearEquiv
  have hL' : HasStrictFDerivAt F (L' : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) 0 := by
    have hLL : (L' : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) = L := by ext v i; rfl
    rw [hLL]; exact hL
  let e := hL'.toOpenPartialHomeomorph F
  have he : ∀ p, e p = F p := fun p => rfl
  have he0 : (0 : Fin 3 → ℂ) ∈ e.source := hL'.mem_toOpenPartialHomeomorph_source
  -- the good neighbourhood
  have hd : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℂ), DifferentiableAt ℂ f p ∧ fderiv ℂ f p ≠ 0 := by
    have h1 : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℂ), DifferentiableAt ℂ f p := by
      filter_upwards [hfa.eventually_analyticAt] with p hp using hp.differentiableAt
    have h2 : fderiv ℂ f 0 ≠ 0 := by
      intro h; apply hz; unfold zCoeff; rw [h]; rfl
    exact h1.and (hfa.fderiv.continuousAt.eventually_ne h2)
  have hall : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℂ), p ∈ e.source ∧ f ((gen ζ a).mulVec p) = (gen ζ a).det * f p ∧
      DifferentiableAt ℂ f p ∧ fderiv ℂ f p ≠ 0 := 
    (e.open_source.eventually_mem he0).and (hfe.and hd)
  obtain ⟨E, hE1, hE2, hE3⟩ := mem_nhds_iff.1 hall
  let U : Set (Fin 3 → ℂ) := ⋂ k ∈ Finset.range r, {p | (gen ζ a ^ k).mulVec p ∈ E}
  have hmc : ∀ k : ℕ, Continuous fun p : Fin 3 → ℂ => (gen ζ a ^ k).mulVec p := fun k =>
    Continuous.matrix_mulVec continuous_const continuous_id
  have hUall : ∀ p ∈ U, ∀ k : ℕ, (gen ζ a ^ k).mulVec p ∈ E := by
    intro p hp k
    have h1 : gen ζ a ^ k = gen ζ a ^ (k % r) := by
      conv_lhs => rw [← Nat.div_add_mod k r, pow_add, pow_mul, gen_r hζ, one_pow, one_mul]
    rw [h1]
    exact mem_iInter₂.1 hp _ (Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
  have hUE : ∀ p ∈ U, p ∈ E := fun p hp => by simpa using hUall p hp 0
  have hUinv : ∀ p ∈ U, ∀ k : ℕ, (gen ζ a ^ k).mulVec p ∈ U := by
    intro p hp k
    refine mem_iInter₂.2 fun j _ => ?_
    rw [mem_setOf_eq, Matrix.mulVec_mulVec, ← pow_add]
    exact hUall p hp _
  have hUo : IsOpen U := isOpen_biInter_finset fun k _ => hE2.preimage (hmc k)
  have hstep : ∀ p ∈ U, f p = 0 → f ((gen ζ a).mulVec p) = 0 := by
    intro p hp h
    rw [(hE1 (hUE p hp)).2.1, h, mul_zero]
  have hpow : ∀ (k : ℕ), ∀ p ∈ U, f p = 0 → f ((gen ζ a ^ k).mulVec p) = 0 := by
    intro k
    induction k with
    | zero => intro p _ h; simpa using h
    | succ k ih =>
      intro p hp h
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hstep _ (hUinv p hp k) (ih p hp h)
  have hFinj : ∀ p ∈ U, ∀ q ∈ U, f p = 0 → f q = 0 → p 0 = q 0 → p 1 = q 1 → p = q := by
    intro p hp q hq h1 h2 h3 h4
    refine e.injOn (hE1 (hUE p hp)).1 (hE1 (hUE q hq)).1 ?_
    rw [he, he]
    simp only [F, h1, h2, h3, h4]
  refine ⟨U, hUo, mem_iInter₂.2 fun k _ => by rw [mem_setOf_eq, Matrix.mulVec_zero]; exact hE3,
    fun p hp => by simpa using hUinv p hp 1, fun p hp h => ⟨hstep p hp h, (hE1 (hUE p hp)).2.2⟩, ?_, ?_, ?_⟩
  · intro p hp q hq h1 h2
    constructor
    · intro h
      obtain ⟨k, hk⟩ := tau_fib hr0 hζ (p := (p 0, p 1)) (q := (q 0, q 1)) h
      simp only [Prod.mk.injEq] at hk
      refine ⟨k, hFinj q hq _ (hUinv p hp k) h2 (hpow k p hp h1) ?_ ?_⟩
      · rw [gen_pow]; exact hk.1
      · rw [gen_pow]; exact hk.2
    · rintro ⟨k, rfl⟩
      rw [gen_pow]
      have h3 : (ζ ^ k) ^ r = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      simp only [quot, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, inv_pow, Prod.mk.injEq]
      refine ⟨by rw [h3, one_mul], by rw [h3]; simp, by field_simp⟩
  · unfold quot; fun_prop
  · intro O hO hOo
    have hOs : O ⊆ e.source := fun p hp => (hE1 (hUE p (hO hp))).1
    have h1 : IsOpen (e '' O) := e.isOpen_image_of_subset_source hOo hOs
    let D : Set (ℂ × ℂ) := {q | (![q.1, q.2, 0] : Fin 3 → ℂ) ∈ e '' O}
    have hD : IsOpen D := by
      refine h1.preimage (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
      · exact continuous_const
    obtain ⟨W, hW, hW2⟩ := tau_open hr0 hζ hD
    refine ⟨W, hW, ?_⟩
    rw [← hW2]
    ext s
    constructor
    · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
      refine ⟨(p 0, p 1), ⟨p, hp, ?_⟩, rfl⟩
      rw [he]; simp only [F, hp0]
    · rintro ⟨q, ⟨p, hp, hpq⟩, rfl⟩
      rw [he] at hpq
      have c0 : p 0 = q.1 := congrFun hpq 0
      have c1 : p 1 = q.2 := congrFun hpq 1
      have c2 : f p = 0 := congrFun hpq 2
      exact ⟨p, ⟨hp, c2⟩, by rw [quot_eq, c0, c1]⟩

lemma part2 (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ r) (f : (Fin 3 → ℂ) → ℂ) (hf : IsElephant ζ a f) (t : ℂ) :
    IsElephant ζ a (fun p => f p + t * p 2) ∧ (t ≠ -zCoeff f → zCoeff (fun p => f p + t * p 2) ≠ 0) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  let P : (Fin 3 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 2
  refine ⟨⟨hf.1.add (analyticAt_const.mul (P.analyticAt 0)), ?_⟩, fun ht h => ht ?_⟩
  · filter_upwards [hf.2] with p hp
    rw [hp, gen_det hζ0, gen_one]
    simp
    ring
  · have h1 : HasFDerivAt (fun p : Fin 3 → ℂ => f p + t * p 2) (fderiv ℂ f 0 + t • P) 0 :=
      hf.1.differentiableAt.hasFDerivAt.add ((P.hasFDerivAt (x := 0)).const_mul t)
    unfold zCoeff at h ⊢
    rw [h1.fderiv] at h
    simp [P] at h
    linear_combination h

end OMA.PElephant

theorem OMA.solution : type_of% @OMA.S_wp_general_elephant_problem.main := by
  intro r a hr ha ζ hζ
  exact ⟨fun f hf hz => OMA.PElephant.part1 hr ha hζ f hf hz, fun f hf t => OMA.PElephant.part2 hr hζ f hf t⟩
