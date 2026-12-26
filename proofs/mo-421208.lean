import OMAStatements.S_mo_421208

/-!
P_t denotes the projection onto F^1 along conj F^2.  For real x the vector P_t (conj (P_t x)) is real
and lies in F^1; this gives a smooth family of real projections onto the spaces of (1,1)-classes.
The rank is found from the surjection of R^N onto the conj F^2 coordinates.
-/

open OMA.S_mo_421208

namespace P421208

abbrev Y (N : ℕ) := Fin N → ℂ
abbrev X (a b : ℕ) := (Fin a → ℂ) × (Fin b → ℂ)

variable {N a b : ℕ}

lemma conj_add (v w : Y N) : conjV (v + w) = conjV v + conjV w := by ext i; simp [conjV]
lemma conj_sub (v w : Y N) : conjV (v - w) = conjV v - conjV w := by ext i; simp [conjV]
lemma conj_conj (v : Y N) : conjV (conjV v) = v := by ext i; simp [conjV]
lemma conj_smul (c : ℂ) (v : Y N) : conjV (c • v) = (starRingEnd ℂ) c • conjV v := by
  ext i; simp [conjV]
lemma conj_sum {ι : Type*} (s : Finset ι) (v : ι → Y N) :
    conjV (∑ i ∈ s, v i) = ∑ i ∈ s, conjV (v i) := by
  ext i; simp [conjV, Finset.sum_apply]
lemma conj_toC (v : Fin N → ℝ) : conjV (toC v) = toC v := by ext i; simp [conjV, toC]
lemma toC_re {w : Y N} (h : conjV w = w) : toC (fun i => (w i).re) = w := by
  ext i
  have := congrFun h i
  simp only [conjV] at this
  simpa [toC] using Complex.conj_eq_iff_re.mp this

/-- The frame map. -/
noncomputable def Phi (f : Fin a → Y N) (g : Fin b → Y N) : X a b →ₗ[ℂ] Y N :=
  (Fintype.linearCombination ℂ f).coprod (Fintype.linearCombination ℂ fun j => conjV (g j))

lemma Phi_apply (f : Fin a → Y N) (g : Fin b → Y N) (x : X a b) :
    Phi f g x = ∑ i, x.1 i • f i + ∑ j, x.2 j • conjV (g j) := by
  simp [Phi, Fintype.linearCombination_apply]

/-- The Hodge decomposition at one point. -/
structure Pt (f : Fin a → Y N) (g : Fin b → Y N) : Prop where
  hf : LinearIndependent ℂ f
  hg : LinearIndependent ℂ g
  le : ∀ j, g j ∈ Submodule.span ℂ (Set.range f)
  hodge : IsCompl (Submodule.span ℂ (Set.range f)) (Submodule.span ℂ (Set.range fun j => conjV (g j)))

variable {f : Fin a → Y N} {g : Fin b → Y N}

lemma sum_mem1 (c : Fin a → ℂ) : ∑ i, c i • f i ∈ Submodule.span ℂ (Set.range f) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma bij (h : Pt f g) : Function.Bijective (Phi f g) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [Phi_apply] at hx
    have m1 : ∑ i, x.1 i • f i ∈ Submodule.span ℂ (Set.range f) := sum_mem1 _
    have m2 : ∑ j, x.2 j • conjV (g j) ∈ Submodule.span ℂ (Set.range fun j => conjV (g j)) :=
      sum_mem1 (f := fun j => conjV (g j)) _
    have e1 : ∑ i, x.1 i • f i = 0 := by
      refine Submodule.disjoint_def.mp h.hodge.disjoint _ m1 ?_
      rw [eq_neg_of_add_eq_zero_left hx]
      exact Submodule.neg_mem _ m2
    have e2 : ∑ j, x.2 j • conjV (g j) = 0 := by rw [e1, zero_add] at hx; exact hx
    have e3 : ∑ j, (starRingEnd ℂ) (x.2 j) • g j = 0 := by
      have := congrArg conjV e2
      simp only [conj_sum, conj_smul, conj_conj] at this
      rw [this]; ext i; simp [conjV]
    have z1 := Fintype.linearIndependent_iff.mp h.hf _ e1
    have z2 := Fintype.linearIndependent_iff.mp h.hg _ e3
    refine Prod.ext (funext z1) (funext fun j => ?_)
    simpa using z2 j
  · intro y
    have : y ∈ Submodule.span ℂ (Set.range f) ⊔
        Submodule.span ℂ (Set.range fun j => conjV (g j)) := by
      rw [h.hodge.sup_eq_top]; trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp this
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
    exact ⟨(c, d), Phi_apply _ _ _⟩

/-- Coordinates in the frame. -/
noncomputable def Qe (h : Pt f g) : X a b ≃ₗ[ℂ] Y N := LinearEquiv.ofBijective (Phi f g) (bij h)

lemma Qe_apply (h : Pt f g) (x : X a b) :
    Qe h x = ∑ i, x.1 i • f i + ∑ j, x.2 j • conjV (g j) := Phi_apply f g x

/-- Projection to F^1 along conj F^2. -/
noncomputable def Pr (h : Pt f g) (v : Y N) : Y N := ∑ i, ((Qe h).symm v).1 i • f i

lemma decomp (h : Pt f g) (v : Y N) : v = Pr h v + ∑ j, ((Qe h).symm v).2 j • conjV (g j) := by
  conv_lhs => rw [← (Qe h).apply_symm_apply v, Qe_apply]
  rfl

lemma coords_of_mem (h : Pt f g) {v : Y N} (hv : v ∈ Submodule.span ℂ (Set.range f)) :
    ((Qe h).symm v).2 = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  have : ∑ i, c i • f i = Qe h (c, 0) := by rw [Qe_apply]; simp
  rw [this, LinearEquiv.symm_apply_apply]

lemma Pr_of_mem (h : Pt f g) {v : Y N} (hv : v ∈ Submodule.span ℂ (Set.range f)) :
    Pr h v = v := by
  have := decomp h v
  rw [coords_of_mem h hv] at this
  simpa using this.symm

lemma Pr_mem (h : Pt f g) (v : Y N) : Pr h v ∈ Submodule.span ℂ (Set.range f) := sum_mem1 _

lemma Pr_sub (h : Pt f g) (v w : Y N) : Pr h (v - w) = Pr h v - Pr h w := by
  simp [Pr, sub_smul, Finset.sum_sub_distrib]

lemma span_g_le (h : Pt f g) (c : Fin b → ℂ) :
    ∑ j, c j • g j ∈ Submodule.span ℂ (Set.range f) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h.le j)

lemma real_key (h : Pt f g) (v : Fin N → ℝ) :
    conjV (Pr h (conjV (Pr h (toC v)))) = Pr h (conjV (Pr h (toC v))) := by
  set y := ((Qe h).symm (toC v)).2
  set be : Y N := ∑ j, (starRingEnd ℂ) (y j) • g j with hbe
  have hcb : conjV be = ∑ j, y j • conjV (g j) := by
    simp [hbe, conj_sum, conj_smul]
  have h1 : toC v = Pr h (toC v) + conjV be := by rw [hcb]; exact decomp h _
  have h2 : conjV (Pr h (toC v)) = toC v - be := by
    have := congrArg conjV h1
    rw [conj_toC, conj_add, conj_conj] at this
    rw [eq_sub_iff_add_eq]; exact this.symm
  have h3 : Pr h (conjV (Pr h (toC v))) = Pr h (toC v) - be := by
    rw [h2, Pr_sub, Pr_of_mem h (span_g_le h _)]
  rw [h3, conj_sub, h2]
  nth_rewrite 1 [h1]
  abel

/-- The real projection onto the (1,1)-classes. -/
noncomputable def rp (h : Pt f g) (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i => (Pr h (conjV (Pr h (toC v))) i).re

lemma rp_mem (h : Pt f g) (v : Fin N → ℝ) :
    rp h v ∈ Real11 (Submodule.span ℂ (Set.range f)) := by
  change toC (rp h v) ∈ Submodule.span ℂ (Set.range f)
  have e : toC (rp h v) = Pr h (conjV (Pr h (toC v))) := toC_re (real_key h v)
  rw [e]
  exact Pr_mem h _

lemma rp_fix (h : Pt f g) {v : Fin N → ℝ} (hv : v ∈ Real11 (Submodule.span ℂ (Set.range f))) :
    rp h v = v := by
  have hv' : toC v ∈ Submodule.span ℂ (Set.range f) := hv
  funext i
  rw [rp, Pr_of_mem h hv', conj_toC, Pr_of_mem h hv']
  simp [toC]

lemma toC_add (v w : Fin N → ℝ) : toC (v + w) = toC v + toC w := by ext i; simp [toC]
lemma toC_smul (c : ℝ) (v : Fin N → ℝ) : toC (c • v) = (c : ℂ) • toC v := by ext i; simp [toC]

/-- The conj F^2 coordinates of real vectors. -/
noncomputable def th (h : Pt f g) : (Fin N → ℝ) →ₗ[ℝ] (Fin b → ℂ) where
  toFun v := ((Qe h).symm (toC v)).2
  map_add' v w := by rw [toC_add, map_add]; rfl
  map_smul' c v := by rw [toC_smul, map_smul]; ext i; simp

lemma rank_eq (h : Pt f g) :
    Module.finrank ℝ (Real11 (Submodule.span ℂ (Set.range f))) + b = a := by
  have hN : a + b = N := by
    have := (Qe h).finrank_eq
    simpa using this
  have hker : LinearMap.ker (th h) = Real11 (Submodule.span ℂ (Set.range f)) := by
    ext v
    rw [LinearMap.mem_ker]
    constructor
    · intro hv
      change toC v ∈ Submodule.span ℂ (Set.range f)
      have hv' : ((Qe h).symm (toC v)).2 = 0 := hv
      rw [decomp h (toC v), hv']
      simpa using Pr_mem h _
    · intro hv
      exact coords_of_mem h hv
  have hsurj : Function.Surjective (th h) := by
    intro y
    set be : Y N := ∑ j, (starRingEnd ℂ) (y j) • g j with hbe
    have hcb : conjV be = ∑ j, y j • conjV (g j) := by
      simp [hbe, conj_sum, conj_smul]
    have hreal : conjV (be + conjV be) = be + conjV be := by
      rw [conj_add, conj_conj, add_comm]
    refine ⟨fun i => ((be + conjV be) i).re, ?_⟩
    change ((Qe h).symm (toC _)).2 = y
    rw [toC_re hreal, map_add, Prod.snd_add, coords_of_mem h (span_g_le h _), zero_add, hcb]
    have : ∑ j, y j • conjV (g j) = Qe h (0, y) := by rw [Qe_apply]; simp
    rw [this, LinearEquiv.symm_apply_apply]
  have h1 := LinearMap.finrank_range_add_finrank_ker (th h)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, finrank_real_of_complex] at h1
  simp at h1
  omega

section smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
  {F : Fin a → E → Fin N → ℂ} {G : Fin b → E → Fin N → ℂ}

lemma pt (H : HodgeFamily U N a b F G) {t : E} (ht : t ∈ U) :
    Pt (fun i => F i t) (fun j => G j t) :=
  ⟨H.indep_f t ht, H.indep_g t ht, H.le t ht, H.hodge t ht⟩

lemma conj_smooth {v : E → Fin N → ℂ} (hv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => conjV (v t)) U := by
  rw [contDiffOn_pi] at hv ⊢
  intro i
  exact Complex.conjCLE.contDiff.comp_contDiffOn (hv i)

/-- The frame map as a real continuous linear map. -/
noncomputable def Psi (F : Fin a → E → Fin N → ℂ) (G : Fin b → E → Fin N → ℂ) (t : E) :
    X a b →L[ℝ] Y N :=
  LinearMap.toContinuousLinearMap ((Phi (fun i => F i t) (fun j => G j t)).restrictScalars ℝ)

lemma Psi_smooth (H : HodgeFamily U N a b F G) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Psi F G) U := by
  rw [contDiffOn_clm_apply]
  intro x
  have : (fun t => Psi F G t x) =
      fun t => ∑ i, x.1 i • F i t + ∑ j, x.2 j • conjV (G j t) := by
    funext t; exact Phi_apply _ _ _
  rw [this]
  refine ContDiffOn.add (ContDiffOn.sum fun i _ => ?_) (ContDiffOn.sum fun j _ => ?_)
  · exact (H.smooth_f i).const_smul (x.1 i)
  · exact (conj_smooth (H.smooth_g j)).const_smul (x.2 j)

lemma inv_smooth (H : HodgeFamily U N a b F G) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (Psi F G t).inverse) U := by
  intro t ht
  let e : X a b ≃L[ℝ] Y N := ((Qe (pt H ht)).restrictScalars ℝ).toContinuousLinearEquiv
  have he : (e : X a b →L[ℝ] Y N) = Psi F G t := ContinuousLinearMap.ext fun _ => rfl
  have h1 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) e
  rw [he] at h1
  exact h1.comp_contDiffWithinAt t (Psi_smooth H t ht)

lemma inv_eq (H : HodgeFamily U N a b F G) {t : E} (ht : t ∈ U) (v : Y N) :
    (Psi F G t).inverse v = (Qe (pt H ht)).symm v := by
  let e : X a b ≃L[ℝ] Y N := ((Qe (pt H ht)).restrictScalars ℝ).toContinuousLinearEquiv
  have he : (e : X a b →L[ℝ] Y N) = Psi F G t := ContinuousLinearMap.ext fun _ => rfl
  rw [← he, ContinuousLinearMap.inverse_equiv]
  rfl

/-- The projection as a function of t. -/
noncomputable def Prt (F : Fin a → E → Fin N → ℂ) (G : Fin b → E → Fin N → ℂ) (t : E) (v : Y N) :
    Y N := ∑ i, ((Psi F G t).inverse v).1 i • F i t

lemma Prt_smooth (H : HodgeFamily U N a b F G) {v : E → Y N}
    (hv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => Prt F G t (v t)) U := by
  have h1 := (inv_smooth H).clm_apply hv
  refine ContDiffOn.sum fun i _ => ?_
  change ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    ((fun t => ((Psi F G t).inverse (v t)).1 i) • F i) U
  refine ContDiffOn.smul ?_ (H.smooth_f i)
  exact (contDiffOn_pi.mp (contDiff_fst.comp_contDiffOn h1)) i

lemma Prt_eq (H : HodgeFamily U N a b F G) {t : E} (ht : t ∈ U) (v : Y N) :
    Prt F G t v = Pr (pt H ht) v := by
  simp only [Prt, Pr, inv_eq H ht]

lemma frame (hU : IsOpen U) (H : HodgeFamily U N a b F G) (t₀ : E) (ht₀ : t₀ ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ t₀ ∈ V ∧ ∃ e : Fin (a - b) → E → Fin N → ℝ,
      (∀ i, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (e i) V) ∧
      ∀ t ∈ V, LinearIndependent ℝ (fun i => e i t) ∧
        Submodule.span ℝ (Set.range fun i => e i t) =
          Real11 (Submodule.span ℂ (Set.range fun i => F i t)) := by
  have hrk : ∀ t ∈ U, Module.finrank ℝ
      (Real11 (Submodule.span ℂ (Set.range fun i => F i t))) = a - b := by
    intro t ht
    have := rank_eq (pt H ht)
    omega
  let B := Module.finBasisOfFinrankEq ℝ _ (hrk t₀ ht₀)
  let e : Fin (a - b) → E → Fin N → ℝ := fun i t k =>
    (Prt F G t (conjV (Prt F G t (toC (B i : Fin N → ℝ)))) k).re
  have he : ∀ t (ht : t ∈ U) i, e i t = rp (pt H ht) (B i : Fin N → ℝ) := by
    intro t ht i
    funext k
    simp only [e, rp, Prt_eq H ht]
  have hsm : ∀ i, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (e i) U := by
    intro i
    rw [contDiffOn_pi]
    intro k
    have h1 := Prt_smooth H (conj_smooth (Prt_smooth H (v := fun _ => toC (B i : Fin N → ℝ))
      contDiffOn_const))
    exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp h1 k)
  have hcont : ContinuousOn (fun t => fun i => e i t) U :=
    continuousOn_pi.mpr fun i => (hsm i).continuousOn
  have h0 : LinearIndependent ℝ (fun i => e i t₀) := by
    have : (fun i => e i t₀) = fun i => (B i : Fin N → ℝ) := by
      funext i
      rw [he t₀ ht₀ i, rp_fix (pt H ht₀) (B i).2]
    rw [this]
    exact B.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  refine ⟨U ∩ (fun t => fun i => e i t) ⁻¹' {v | LinearIndependent ℝ v}, Set.inter_subset_left,
    hcont.isOpen_inter_preimage hU isOpen_setOfPred_linearIndependent, ⟨ht₀, h0⟩, e,
    fun i => (hsm i).mono Set.inter_subset_left, ?_⟩
  rintro t ⟨ht, hli⟩
  refine ⟨hli, ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change e i t ∈ Real11 (Submodule.span ℂ (Set.range fun i => F i t))
    rw [he t ht i]
    exact rp_mem _ _
  · rw [finrank_span_eq_card hli, hrk t ht, Fintype.card_fin]

end smooth

lemma mem_line (t : ℂ) (v : Fin 2 → ℝ) :
    v ∈ Real11 (Submodule.span ℂ {(![1, t] : Fin 2 → ℂ)}) ↔ (v 0 : ℂ) * t = v 1 := by
  change toC v ∈ Submodule.span ℂ {(![1, t] : Fin 2 → ℂ)} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [toC] at h0 h1
    rw [← h0, h1]
  · intro h
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i
    · simp [toC]
    · simpa [toC] using h

lemma line (t : ℂ) : Module.finrank ℂ (Submodule.span ℂ {(![1, t] : Fin 2 → ℂ)}) = 1 ∧
    Module.finrank ℝ (Real11 (Submodule.span ℂ {(![1, t] : Fin 2 → ℂ)})) =
      if t.im = 0 then 1 else 0 := by
  refine ⟨finrank_span_singleton (by intro h; simpa using congrFun h 0), ?_⟩
  split_ifs with ht
  · have : Real11 (Submodule.span ℂ {(![1, t] : Fin 2 → ℂ)}) =
        Submodule.span ℝ {(![1, t.re] : Fin 2 → ℝ)} := by
      ext v
      rw [mem_line, Submodule.mem_span_singleton]
      constructor
      · intro h
        have h1 := congrArg Complex.re h
        simp at h1
        refine ⟨v 0, ?_⟩
        ext i
        fin_cases i
        · simp
        · simpa using h1
      · rintro ⟨c, rfl⟩
        apply Complex.ext <;> simp [ht]
    rw [this]
    exact finrank_span_singleton (by intro h; simpa using congrFun h 0)
  · have : Real11 (Submodule.span ℂ {(![1, t] : Fin 2 → ℂ)}) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [mem_line] at hv
      have h1 := congrArg Complex.im hv
      have h2 := congrArg Complex.re hv
      simp [ht] at h1 h2
      rw [h1] at h2
      rw [Submodule.mem_bot]
      ext i
      fin_cases i
      · exact h1
      · simpa using h2.symm
    rw [this]
    exact finrank_bot ℝ _

end P421208

open P421208 in
theorem OMA.solution : type_of% @OMA.S_mo_421208.main :=
  ⟨fun _ _ _ _ _ _ _ _ _ hU H => ⟨fun _ ht => rank_eq (pt H ht), fun t₀ ht₀ => frame hU H t₀ ht₀⟩,
    line⟩
