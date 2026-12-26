import OMAStatements.S_mo_473825

namespace OMA.Proof_mo_473825


open Filter Topology OMA.S_mo_473825

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

lemma mem_disc {r : ℝ} (f : PowerSeries K) :
    f ∈ PowerSeries.IsRestricted.subring (R := K) r ↔
      Tendsto (fun t : ℕ => ‖PowerSeries.coeff t f‖ * r ^ t) atTop (𝓝 0) :=
  PowerSeries.isRestricted_iff' _ _

lemma summ [CompleteSpace K] {r : ℝ} {f : PowerSeries K}
    (hf : f ∈ PowerSeries.IsRestricted.subring (R := K) r) {x : K} (hx : ‖x‖ ≤ r) :
    Summable (fun k : ℕ => PowerSeries.coeff k f * x ^ k) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) ((mem_disc f).1 hf)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx t) (norm_nonneg _)

lemma tsum_bound {f : ℕ → K} (hf : Summable f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) :
    ‖∑' i, f i‖ ≤ C := by
  have h1 := (continuous_norm.tendsto _).comp hf.hasSum
  refine le_of_tendsto h1 (Eventually.of_forall fun s => ?_)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC (fun i _ => h i)

lemma nonarch : NonarchimedeanRing K :=
  { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }

lemma cauchy [CompleteSpace K] {F G : ℕ → K} (h1 : Summable F) (h2 : Summable G) :
    (∑' n, F n) * ∑' n, G n =
      ∑' n, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, F q.1 * G q.2 :=
  have := nonarch (K := K)
  h1.tsum_mul_tsum_eq_tsum_sum_antidiagonal h2 (h1.mul_of_nonarchimedean h2)

lemma ev_mul [CompleteSpace K] {r : ℝ} {f g : PowerSeries K}
    (hf : f ∈ PowerSeries.IsRestricted.subring (R := K) r)
    (hg : g ∈ PowerSeries.IsRestricted.subring (R := K) r) {x : K} (hx : ‖x‖ ≤ r) :
    ∑' k : ℕ, PowerSeries.coeff k (f * g) * x ^ k =
      (∑' k : ℕ, PowerSeries.coeff k f * x ^ k) * ∑' k : ℕ, PowerSeries.coeff k g * x ^ k := by
  refine Eq.trans (tsum_congr fun k => ?_) (cauchy (summ hf hx) (summ hg hx)).symm
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hk : x ^ k = x ^ q.1 * x ^ q.2 := by
    rw [← pow_add]
    first
      | rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
      | rw [Finset.mem_antidiagonal.1 hq]
  rw [hk]
  exact mul_mul_mul_comm _ _ _ _

lemma ev_add [CompleteSpace K] {r : ℝ} {f g : PowerSeries K}
    (hf : f ∈ PowerSeries.IsRestricted.subring (R := K) r)
    (hg : g ∈ PowerSeries.IsRestricted.subring (R := K) r) {x : K} (hx : ‖x‖ ≤ r) :
    ∑' k : ℕ, PowerSeries.coeff k (f + g) * x ^ k =
      (∑' k : ℕ, PowerSeries.coeff k f * x ^ k) + ∑' k : ℕ, PowerSeries.coeff k g * x ^ k := by
  rw [← (summ hf hx).tsum_add (summ hg hx)]
  refine tsum_congr fun k => ?_
  rw [map_add, add_mul]

omit [IsUltrametricDist K] in
lemma ev_one (x : K) : ∑' k : ℕ, PowerSeries.coeff k (1 : PowerSeries K) * x ^ k = 1 := by
  rw [tsum_eq_single 0]
  · simp
  · intro b hb
    simp [PowerSeries.coeff_one, hb]

omit [IsUltrametricDist K] in
lemma ev_zero (x : K) : ∑' k : ℕ, PowerSeries.coeff k (0 : PowerSeries K) * x ^ k = 0 := by
  simp

lemma ev_exists [CompleteSpace K] (r : ℝ) (x : K) (hx : ‖x‖ ≤ r) :
    ∃ e : PowerSeries.IsRestricted.subring (R := K) r →+* K,
      ∀ f, e f = ∑' k : ℕ, PowerSeries.coeff k f.1 * x ^ k :=
  ⟨{ toFun := fun f => ∑' k : ℕ, PowerSeries.coeff k f.1 * x ^ k
     map_zero' := ev_zero x
     map_one' := ev_one x
     map_add' := fun f g => ev_add f.2 g.2 hx
     map_mul' := fun f g => ev_mul f.2 g.2 hx }, fun _ => rfl⟩

/-- Evaluation at a point of the closed disc. -/
noncomputable def ev [CompleteSpace K] (r : ℝ) (x : K) (hx : ‖x‖ ≤ r) :
    PowerSeries.IsRestricted.subring (R := K) r →+* K := (ev_exists r x hx).choose

lemma ev_def [CompleteSpace K] (r : ℝ) (x : K) (hx : ‖x‖ ≤ r)
    (f : PowerSeries.IsRestricted.subring (R := K) r) :
    ev r x hx f = ∑' k : ℕ, PowerSeries.coeff k f.1 * x ^ k := (ev_exists r x hx).choose_spec f

/-- Constants. -/
noncomputable def cst (r : ℝ) (a : K) : PowerSeries.IsRestricted.subring (R := K) r :=
  ⟨PowerSeries.C a, PowerSeries.isRestricted_C _ a⟩

/-- The function T - x. -/
noncomputable def lin (r : ℝ) (x : K) : PowerSeries.IsRestricted.subring (R := K) r :=
  ⟨PowerSeries.X - PowerSeries.C x, by
    apply Subring.sub_mem
    · have := PowerSeries.isRestricted_monomial (R := K) r 1 1
      rw [PowerSeries.X_eq]
      exact this
    · exact PowerSeries.isRestricted_C _ x⟩

lemma ev_cst [CompleteSpace K] (r : ℝ) (x : K) (hx : ‖x‖ ≤ r) (a : K) :
    ev r x hx (cst r a) = a := by
  rw [ev_def]
  show ∑' k : ℕ, PowerSeries.coeff k (PowerSeries.C a) * x ^ k = a
  rw [tsum_eq_single 0]
  · simp
  · intro b hb
    simp [PowerSeries.coeff_C, hb]

lemma ev_lin [CompleteSpace K] (r : ℝ) (x : K) (hx : ‖x‖ ≤ r) :
    ev r x hx (lin r x) = 0 := by
  have h := summ (lin r x).2 hx
  rw [ev_def]
  show ∑' k : ℕ, PowerSeries.coeff k (PowerSeries.X - PowerSeries.C x) * x ^ k = 0
  have h2 : ∀ k ∉ Finset.range 2,
      PowerSeries.coeff k (PowerSeries.X - PowerSeries.C x) * x ^ k = 0 := by
    intro k hk
    have hk' : 2 ≤ k := not_lt.1 fun h => hk (Finset.mem_range.2 h)
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    simp [PowerSeries.coeff_X, PowerSeries.coeff_C, h0, h1]
  rw [tsum_eq_sum h2]
  simp [Finset.sum_range_succ, PowerSeries.coeff_X, PowerSeries.coeff_C]

lemma coeff_lin_mul_zero (x : K) (b : PowerSeries K) :
    PowerSeries.coeff 0 ((PowerSeries.X - PowerSeries.C x) * b) = - (x * PowerSeries.coeff 0 b) := by
  rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, zero_sub]

lemma coeff_lin_mul_succ (x : K) (b : PowerSeries K) (k : ℕ) :
    PowerSeries.coeff (k + 1) ((PowerSeries.X - PowerSeries.C x) * b) =
      PowerSeries.coeff k b - x * PowerSeries.coeff (k + 1) b := by
  rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

/-- Division with remainder by T - x on a closed disc containing x. -/
lemma division [CompleteSpace K] (r : ℝ) (hr : 0 < r) (x : K) (hx : ‖x‖ ≤ r)
    (f : PowerSeries.IsRestricted.subring (R := K) r) :
    ∃ b, f = cst r (ev r x hx f) + b * lin r x := by
  have hs := summ f.2 hx
  have hsk : ∀ k : ℕ, Summable (fun j : ℕ => PowerSeries.coeff (k + j) f.1 * x ^ j) := by
    intro k
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
      have h1 := ((tendsto_add_atTop_iff_nat (k + 1)).2 ((mem_disc f.1).1 f.2)).mul_const
        ((r ^ (k + 1))⁻¹)
      rw [zero_mul] at h1
      refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) h1
      rw [norm_mul, norm_pow, pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ (by positivity),
        mul_one, add_comm (k + 1) t]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx t) (norm_nonneg _)
  let g : PowerSeries K :=
    PowerSeries.mk fun k => ∑' j : ℕ, PowerSeries.coeff (k + 1 + j) f.1 * x ^ j
  have hrec : ∀ k : ℕ, ∑' j : ℕ, PowerSeries.coeff (k + j) f.1 * x ^ j =
      PowerSeries.coeff k f.1 + x * PowerSeries.coeff k g := by
    intro k
    rw [(hsk k).tsum_eq_zero_add]
    congr 1
    · simp
    · rw [PowerSeries.coeff_mk, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [show k + (j + 1) = k + 1 + j by omega]
      ring
  have hg : g ∈ PowerSeries.IsRestricted.subring (R := K) r := by
    rw [mem_disc, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ((mem_disc f.1).1 f.2)) (ε / 2 * r) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hb : ‖PowerSeries.coeff n g‖ ≤ ε / 2 / r ^ n := by
      rw [PowerSeries.coeff_mk]
      refine tsum_bound (hsk (n + 1)) (by positivity) fun j => ?_
      have h1 := hN (n + 1 + j) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      rw [norm_mul, norm_pow, le_div_iff₀ (by positivity)]
      have h2 : ‖x‖ ^ j ≤ r ^ j := pow_le_pow_left₀ (norm_nonneg _) hx j
      have h3 : ‖PowerSeries.coeff (n + 1 + j) f.1‖ * ‖x‖ ^ j * r ^ n ≤
          ‖PowerSeries.coeff (n + 1 + j) f.1‖ * r ^ j * r ^ n := by gcongr
      have h4 : ‖PowerSeries.coeff (n + 1 + j) f.1‖ * r ^ (n + 1 + j) =
          (‖PowerSeries.coeff (n + 1 + j) f.1‖ * r ^ j * r ^ n) * r := by ring
      rw [h4] at h1
      exact h3.trans (lt_of_mul_lt_mul_right h1 hr.le).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have : ‖PowerSeries.coeff n g‖ * r ^ n ≤ ε / 2 := by
      rwa [le_div_iff₀ (by positivity)] at hb
    linarith
  refine ⟨⟨g, hg⟩, ?_⟩
  apply Subtype.ext
  show f.1 = PowerSeries.C (ev r x hx f) + g * (PowerSeries.X - PowerSeries.C x)
  have he : ev r x hx f = ∑' j : ℕ, PowerSeries.coeff (0 + j) f.1 * x ^ j := by
    simp only [Nat.zero_add]
    exact ev_def r x hx f
  rw [mul_comm g]
  ext k
  cases k with
  | zero =>
    rw [map_add, coeff_lin_mul_zero, PowerSeries.coeff_zero_C, he, hrec 0]
    ring
  | succ k =>
    rw [map_add, coeff_lin_mul_succ, PowerSeries.coeff_succ_C]
    have h1 := hrec (k + 1)
    have h2 : PowerSeries.coeff k g = ∑' j : ℕ, PowerSeries.coeff (k + 1 + j) f.1 * x ^ j :=
      PowerSeries.coeff_mk _ _
    rw [h2, h1]
    ring

/-- T - x is invertible on a closed disc that does not contain x. -/
lemma unit_lin (r : ℝ) (hr : 0 < r) (x : K) (hx : r < ‖x‖) :
    ∃ u, u * lin r x = 1 := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    linarith
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  let g : PowerSeries K := PowerSeries.mk fun k => - (x⁻¹) ^ (k + 1)
  have hg : g ∈ PowerSeries.IsRestricted.subring (R := K) r := by
    rw [mem_disc]
    have h1 : Tendsto (fun n : ℕ => (r / ‖x‖) ^ n * ‖x‖⁻¹) atTop (𝓝 (0 * ‖x‖⁻¹)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hxn).2 hx)).mul_const _
    rw [zero_mul] at h1
    refine h1.congr fun n => ?_
    rw [PowerSeries.coeff_mk, norm_neg, norm_pow, norm_inv, div_pow, pow_succ, inv_pow]
    ring
  refine ⟨⟨g, hg⟩, ?_⟩
  apply Subtype.ext
  show g * (PowerSeries.X - PowerSeries.C x) = 1
  rw [mul_comm g]
  ext k
  cases k with
  | zero =>
    rw [coeff_lin_mul_zero, PowerSeries.coeff_mk]
    simp [hx0]
  | succ k =>
    rw [coeff_lin_mul_succ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      if_neg (Nat.succ_ne_zero k), pow_succ (x⁻¹) (k + 1)]
    field_simp
    ring

/-! The skyscraper sheaf. -/

variable [CompleteSpace K]

/-- Points c^i of the disc number n, the i-th one with multiplicity i. -/
abbrev Idx (U : Exhaustion) (c : K) (n : ℕ) : Type :=
  {p : Σ i : ℕ, Fin i // ‖c ^ p.1‖ ≤ U.r n}

lemma idx_finite (U : Exhaustion) (c : K) (hc : 1 < ‖c‖) (n : ℕ) : Finite (Idx U c n) := by
  obtain ⟨N, hN⟩ := (tendsto_pow_atTop_atTop_of_one_lt hc).eventually_gt_atTop (U.r n)
    |>.exists_forall_of_atTop
  have h : ∀ p : Idx U c n, p.1.1 < N := by
    intro p
    by_contra h
    have h1 := hN p.1.1 (not_lt.1 h)
    have h2 := p.2
    rw [norm_pow] at h2
    linarith
  let f : Idx U c n → Σ i : Fin N, Fin i.1 := fun p => ⟨⟨p.1.1, h p⟩, p.1.2⟩
  apply Finite.of_injective f
  rintro ⟨⟨i, a⟩, hp⟩ ⟨⟨j, b⟩, hq⟩ hpq
  apply Subtype.ext
  simp only [f, Sigma.mk.injEq, Fin.mk.injEq] at hpq
  obtain ⟨h1, h2⟩ := hpq
  subst h1
  simpa using h2

/-- The fibre at one point. -/
def Fib (U : Exhaustion) (c : K) (n : ℕ) (_ : Idx U c n) : Type := K

instance (U : Exhaustion) (c : K) (n : ℕ) (p : Idx U c n) : AddCommGroup (Fib U c n p) :=
  inferInstanceAs (AddCommGroup K)

noncomputable instance (U : Exhaustion) (c : K) (n : ℕ) (p : Idx U c n) :
    Module (Sec K U n) (Fib U c n p) :=
  Module.compHom K (ev (U.r n) (c ^ p.1.1) p.2)

/-- The underlying scalar. -/
def un {U : Exhaustion} {c : K} {n : ℕ} {p : Idx U c n} (t : Fib U c n p) : K := t

/-- A scalar as an element of the fibre. -/
def mk {U : Exhaustion} {c : K} {n : ℕ} {p : Idx U c n} (t : K) : Fib U c n p := t

lemma fib_smul (U : Exhaustion) (c : K) (n : ℕ) (p : Idx U c n) (a : Sec K U n)
    (t : Fib U c n p) : a • t = mk (ev (U.r n) (c ^ p.1.1) p.2 a * un t) := rfl

instance (U : Exhaustion) (c : K) (n : ℕ) (p : Idx U c n) :
    Module.Finite (Sec K U n) (Fib U c n p) := by
  refine Module.Finite.of_surjective
    (LinearMap.toSpanSingleton (Sec K U n) (Fib U c n p) (mk 1)) ?_
  intro t
  refine ⟨cst _ (un t), ?_⟩
  rw [LinearMap.toSpanSingleton_apply, fib_smul, ev_cst]
  exact mul_one (un t)

lemma incl_val {R : Type} [Ring R] {S T : Subring R} (h : S ≤ T) (f : S) :
    (Subring.inclusion h f).1 = f.1 := rfl

lemma restr_val (U : Exhaustion) (n : ℕ) (f : Sec K U (n + 1)) : (restr K U n f).1 = f.1 := by
  unfold restr
  exact incl_val _ f

lemma lin_val (r : ℝ) (x : K) : (lin r x).1 = PowerSeries.X - PowerSeries.C x := rfl

lemma cst_val (r : ℝ) (a : K) : (cst r a).1 = PowerSeries.C a := rfl

lemma restr_lin (U : Exhaustion) (n : ℕ) (x : K) :
    lin (U.r n) x = restr K U n (lin (U.r (n + 1)) x) := by
  apply Subtype.ext
  rw [restr_val, lin_val, lin_val]

lemma restr_cst (U : Exhaustion) (n : ℕ) (a : K) :
    cst (U.r n) a = restr K U n (cst (U.r (n + 1)) a) := by
  apply Subtype.ext
  rw [restr_val, cst_val, cst_val]

lemma ev_restr (U : Exhaustion) (n : ℕ) (x : K) (h : ‖x‖ ≤ U.r n) (h' : ‖x‖ ≤ U.r (n + 1))
    (f : Sec K U (n + 1)) : ev (U.r n) x h (restr K U n f) = ev (U.r (n + 1)) x h' f := by
  rw [ev_def, ev_def, restr_val]

/-- Restriction to the smaller disc. -/
noncomputable def skyRes (U : Exhaustion) (c : K) (n : ℕ) :
    (∀ p : Idx U c (n + 1), Fib U c (n + 1) p) →ₛₗ[restr K U n] (∀ p : Idx U c n, Fib U c n p) where
  toFun v := fun p => v ⟨p.1, p.2.trans (U.mono n)⟩
  map_add' _ _ := rfl
  map_smul' a v := by
    funext p
    show (mk (ev (U.r (n + 1)) (c ^ p.1.1) (p.2.trans (U.mono n)) a *
        un (v ⟨p.1, p.2.trans (U.mono n)⟩)) : Fib U c n p) =
      mk (ev (U.r n) (c ^ p.1.1) p.2 (restr K U n a) * un (v ⟨p.1, p.2.trans (U.mono n)⟩))
    rw [ev_restr U n _ p.2 (p.2.trans (U.mono n))]

lemma sky_glue (U : Exhaustion) (c : K) (hc : 1 < ‖c‖) (n : ℕ) :
    IsRestrictionOf (restr K U n) (skyRes U c n) := by
  classical
  let : Algebra (Sec K U (n + 1)) (Sec K U n) := (restr K U n).toAlgebra
  let : Module (Sec K U (n + 1)) (∀ p : Idx U c n, Fib U c n p) :=
    Module.compHom _ (restr K U n)
  have : IsScalarTower (Sec K U (n + 1)) (Sec K U n) (∀ p : Idx U c n, Fib U c n p) :=
    ⟨fun a b m => mul_smul (restr K U n a) b m⟩
  have := idx_finite U c hc (n + 1)
  let : Fintype (Idx U c (n + 1)) := Fintype.ofFinite _
  refine IsBaseChange.of_lift_unique _ ?_
  intro Q _ _ _ _ g
  have hq : ∀ (a : Sec K U (n + 1)) (y : Q), restr K U n a • y = a • y := fun a y =>
    algebraMap_smul (Sec K U n) a y
  have hs : ∀ (a : Sec K U (n + 1)) (p : Idx U c (n + 1)) (t : Fib U c (n + 1) p),
      a • g (Pi.single p t) = g (Pi.single p (a • t)) := by
    intro a p t
    rw [← map_smul, Pi.single_smul]
  have hlin : ∀ (p : Idx U c (n + 1)) (t : Fib U c (n + 1) p),
      lin (U.r n) (c ^ p.1.1) • g (Pi.single p t) = 0 := by
    intro p t
    have h1 : lin (U.r n) (c ^ p.1.1) = restr K U n (lin (U.r (n + 1)) (c ^ p.1.1)) :=
      restr_lin U n _
    have h2 : lin (U.r (n + 1)) (c ^ p.1.1) • t = 0 := by
      rw [fib_smul, ev_lin, zero_mul]
      rfl
    rw [h1, hq, hs, h2, Pi.single_zero, map_zero]
  have hout : ∀ (p : Idx U c (n + 1)) (t : Fib U c (n + 1) p), ¬ ‖c ^ p.1.1‖ ≤ U.r n →
      g (Pi.single p t) = 0 := by
    intro p t hp
    obtain ⟨u, hu⟩ := unit_lin (U.r n) (U.pos n) (c ^ p.1.1) (not_le.1 hp)
    rw [← one_smul (Sec K U n) (g (Pi.single p t)), ← hu, mul_smul, hlin, smul_zero]
  have hin : ∀ (p : Idx U c (n + 1)) (t : Fib U c (n + 1) p) (h : ‖c ^ p.1.1‖ ≤ U.r n)
      (b : Sec K U n), b • g (Pi.single p t) =
        g (Pi.single p (mk (ev (U.r n) (c ^ p.1.1) h b * un t))) := by
    intro p t h b
    obtain ⟨b', hb⟩ := division (U.r n) (U.pos n) (c ^ p.1.1) h b
    have h1 : cst (U.r n) (ev (U.r n) (c ^ p.1.1) h b) =
        restr K U n (cst (U.r (n + 1)) (ev (U.r n) (c ^ p.1.1) h b)) :=
      restr_cst U n _
    have h2 : b • g (Pi.single p t) = cst (U.r n) (ev (U.r n) (c ^ p.1.1) h b) •
        g (Pi.single p t) := by
      conv_lhs => rw [hb]
      rw [add_smul, mul_smul, hlin, smul_zero, add_zero]
    rw [h2, h1, hq, hs, fib_smul, ev_cst]
  let ext : (∀ p : Idx U c n, Fib U c n p) → (∀ p : Idx U c (n + 1), Fib U c (n + 1) p) :=
    fun v p => if h : ‖c ^ p.1.1‖ ≤ U.r n then mk (un (v ⟨p.1, h⟩)) else 0
  have hsum : ∀ w : (∀ p : Idx U c (n + 1), Fib U c (n + 1) p),
      g w = ∑ p, g (Pi.single p (w p)) := by
    intro w
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
  have hextin : ∀ v p (h : ‖c ^ p.1.1‖ ≤ U.r n), ext v p = mk (un (v ⟨p.1, h⟩)) :=
    fun v p h => dif_pos h
  have hextadd : ∀ v w, ext (v + w) = ext v + ext w := by
    intro v w
    funext p
    by_cases h : ‖c ^ p.1.1‖ ≤ U.r n
    · rw [Pi.add_apply, hextin _ _ h, hextin _ _ h, hextin _ _ h]
      rfl
    · have h0 : ∀ v, ext v p = 0 := fun v => dif_neg h
      rw [Pi.add_apply, h0, h0, h0]
      exact (add_zero _).symm
  have hextsmul : ∀ (b : Sec K U n) v, g (ext (b • v)) = b • g (ext v) := by
    intro b v
    rw [hsum, hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : ‖c ^ p.1.1‖ ≤ U.r n
    · rw [hin p _ h, hextin _ _ h, hextin _ _ h]
      rfl
    · rw [hout p _ h, hout p _ h, smul_zero]
  have hresext : ∀ v, skyRes U c n (ext v) = v := by
    intro v
    funext p
    exact hextin v ⟨p.1, p.2.trans (U.mono n)⟩ p.2
  have hext : ∀ w, g (ext (skyRes U c n w)) = g w := by
    intro w
    rw [hsum, hsum w]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : ‖c ^ p.1.1‖ ≤ U.r n
    · rw [hextin _ _ h]
      rfl
    · rw [hout p _ h, hout p _ h]
  refine ⟨{ toFun := fun v => g (ext v)
            map_add' := fun v w => by rw [hextadd, map_add]
            map_smul' := fun b v => hextsmul b v }, ?_, ?_⟩
  · apply LinearMap.ext
    intro w
    exact hext w
  · intro g2 hg2
    apply LinearMap.ext
    intro v
    have h1 := LinearMap.congr_fun hg2 (ext v)
    have h2 : g2 (skyRes U c n (ext v)) = g (ext v) := h1
    rw [hresext] at h2
    exact h2

/-- The direct sum of skyscrapers of rank i at the points c^i. -/
noncomputable def sky (U : Exhaustion) (c : K) (hc : 1 < ‖c‖) : CoherentSheaf K U where
  M n := ∀ p : Idx U c n, Fib U c n p
  fin n := by
    have := idx_finite U c hc n
    infer_instance
  res := skyRes U c
  glue := sky_glue U c hc

omit [CompleteSpace K] in
lemma rank_const (U : Exhaustion) (E : CoherentSheaf K U) (hE : LocallyFree E) (n : ℕ)
    (p q : PrimeSpectrum (Sec K U n)) :
    Module.rankAtStalk (E.M n) p = Module.rankAtStalk (E.M n) q := by
  have := hE n
  have := E.fin n
  have : Module.FinitePresentation (Sec K U n) (E.M n) :=
    Module.finitePresentation_of_projective _ _
  exact Module.isLocallyConstant_rankAtStalk.apply_eq_of_preconnectedSpace p q

omit [CompleteSpace K] in
lemma rank_step (U : Exhaustion) (E : CoherentSheaf K U) (hE : LocallyFree E) (n : ℕ)
    (p : PrimeSpectrum (Sec K U n)) :
    Module.rankAtStalk (E.M n) p =
      Module.rankAtStalk (E.M (n + 1)) (PrimeSpectrum.comap (restr K U n) p) := by
  have := hE (n + 1)
  have := E.fin (n + 1)
  let : Algebra (Sec K U (n + 1)) (Sec K U n) := (restr K U n).toAlgebra
  let : Module (Sec K U (n + 1)) (E.M n) := Module.compHom _ (restr K U n)
  have : IsScalarTower (Sec K U (n + 1)) (Sec K U n) (E.M n) :=
    ⟨fun a b m => mul_smul (restr K U n a) b m⟩
  exact Module.rankAtStalk_isBaseChange (E.glue n) p

omit [CompleteSpace K] in
lemma rank_all (U : Exhaustion) (E : CoherentSheaf K U) (hE : LocallyFree E) (n : ℕ) :
    ∀ p : PrimeSpectrum (Sec K U n),
      Module.rankAtStalk (E.M n) p = Module.rankAtStalk (E.M 0) (⊥ : PrimeSpectrum (Sec K U 0)) := by
  induction n with
  | zero => exact fun p => rank_const U E hE 0 _ _
  | succ n ih =>
    intro p
    rw [← ih ⊥, rank_step U E hE n ⊥]
    exact rank_const U E hE (n + 1) _ _

lemma fibre_bound (U : Exhaustion) (c : K) (hc : 1 < ‖c‖) (E : CoherentSheaf K U)
    (f : Mor E (sky U c hc)) (hE : LocallyFree E) (hf : f.Surj) (n i : ℕ)
    (hi : ‖c ^ i‖ ≤ U.r n) :
    i ≤ Module.rankAtStalk (E.M 0) (⊥ : PrimeSpectrum (Sec K U 0)) := by
  have := hE n
  have := E.fin n
  let : Algebra (Sec K U n) K := (ev (U.r n) (c ^ i) hi).toAlgebra
  let L : E.M n →ₗ[Sec K U n] (Fin i → K) :=
    { toFun := fun e j => un (f.app n e ⟨⟨i, j⟩, hi⟩)
      map_add' := fun a b => by
        funext j
        show un (f.app n (a + b) ⟨⟨i, j⟩, hi⟩) = _
        rw [map_add]
        rfl
      map_smul' := fun a b => by
        funext j
        show un (f.app n (a • b) ⟨⟨i, j⟩, hi⟩) = _
        rw [map_smul]
        rfl }
  have hL : Function.Surjective L := by
    intro v
    classical
    obtain ⟨e, he⟩ := hf n (fun p => if h : p.1.1 = i then mk (v (Fin.cast h p.1.2)) else 0)
    refine ⟨e, ?_⟩
    funext j
    show un (f.app n e ⟨⟨i, j⟩, hi⟩) = v j
    rw [he]
    exact dif_pos rfl
  have hLK : Function.Surjective (LinearMap.liftBaseChange K L) := by
    intro v
    obtain ⟨e, he⟩ := hL v
    refine ⟨TensorProduct.tmul _ 1 e, ?_⟩
    rw [LinearMap.liftBaseChange_tmul, one_smul, he]
  have h1 : Module.finrank K (Fin i → K) ≤
      Module.finrank K (TensorProduct (Sec K U n) K (E.M n)) := by
    have h := LinearMap.finrank_range_le (LinearMap.liftBaseChange K L)
    rwa [LinearMap.range_eq_top.2 hLK, finrank_top] at h
  have h2 := Module.rankAtStalk_baseChange (R := Sec K U n) (M := E.M n) (S := K) ⊥
  have h3 := congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K)
    (M := TensorProduct (Sec K U n) K (E.M n))) ⊥
  rw [Pi.natCast_apply, h2, rank_all U E hE n] at h3
  rw [Module.finrank_fin_fun] at h1
  rw [h3]
  exact h1

end OMA.Proof_mo_473825

open OMA.S_mo_473825 OMA.Proof_mo_473825 in
theorem OMA.solution : type_of% @OMA.S_mo_473825.main := by
  intro K _ _ _ U
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  refine ⟨sky U c hc, fun E f hE hf => ?_⟩
  obtain ⟨n, hn⟩ := (U.unbounded.eventually_ge_atTop
    ‖c ^ (Module.rankAtStalk (E.M 0) (⊥ : PrimeSpectrum (Sec K U 0)) + 1)‖).exists
  have := fibre_bound U c hc E f hE hf n _ hn
  omega
