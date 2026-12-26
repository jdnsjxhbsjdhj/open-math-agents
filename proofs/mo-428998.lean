import OMAStatements.S_mo_428998
-- Earlier partial proof by: gemini-4-neon-xhigh, gpt-6.3-astra
namespace OMA.S_mo_428998.ModRiemann
open Set Filter Metric Complex Topology
open scoped Real ComplexConjugate OnePoint
lemma zc6 {U : Set ℂ} (v4 : IsOpen U) {M r : ℝ} (hr : 0 < r)
  {c : ℂ} (v3 : closedBall c (2 * r) ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
  (hM : ∀ z ∈ U, ‖f z‖ ≤ M) {x y : ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
  ‖f x - f y‖ ≤ (max M 0 / r) * ‖x - y‖ := by
 have w4 : 0 ≤ max M 0 := le_max_right M 0
 have v2 : ∀ z ∈ closedBall c r, ‖deriv f z‖ ≤ max M 0 / r := by
  intro z hz
  have q4 : closedBall z r ⊆ U := by
   intro w hw
   apply v3
   rw [mem_closedBall] at hz hw ⊢
   calc
    dist w c ≤ dist w z + dist z c := dist_triangle w z c
    _ ≤ r + r := add_le_add hw hz
    _ = 2 * r := by ring
  rw [← Complex.cderiv_eq_deriv v4 hf hr q4]
  refine Complex.norm_cderiv_le hr fun w hw => ?_
  exact (hM w (q4 (sphere_subset_closedBall hw))).trans (le_max_left M 0)
 have w3 : ∀ z ∈ closedBall c r, DifferentiableAt ℂ f z := fun z hz =>
  hf.differentiableAt (v4.mem_nhds (v3 (closedBall_subset_closedBall (by linarith) hz)))
 simpa [dist_eq_norm] using
  (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le w3 v2 hy hx
lemma zb11 {M : ℝ} {F : ℕ → ℂ → ℂ} (q : ℕ → ℂ)
  (v6 : ∀ n k, ‖F n (q k)‖ ≤ M) :
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ L : ℂ, Tendsto (fun n => F (φ n) (q k)) atTop (𝓝 L) := by
 have v2 : ∀ (ψ : ℕ → ℕ) (k : ℕ),
   ∃ (σ : ℕ → ℕ) (L : ℂ), StrictMono σ ∧ Tendsto (fun n => F (ψ (σ n)) (q k)) atTop (𝓝 L) := by
  intro ψ k
  have w5 : ∀ n, F (ψ n) (q k) ∈ closedBall (0 : ℂ) M := fun n => by
   simpa [mem_closedBall_zero_iff] using v6 (ψ n) k
  obtain ⟨L, _, σ, v7, hL⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq w5
  exact ⟨σ, L, v7, hL⟩
 let next : ℕ → (ℕ → ℕ) → ℕ → ℕ := fun k ψ => ψ ∘ (v2 ψ k).choose
 let ψ : ℕ → ℕ → ℕ := fun k => Nat.rec id next k
 have w3 : ∀ k, ψ (k + 1) = ψ k ∘ (v2 (ψ k) k).choose := fun k => rfl
 have v3 : ∀ k, StrictMono (v2 (ψ k) k).choose := fun k =>
  (v2 (ψ k) k).choose_spec.choose_spec.1
 have v4 : ∀ k, StrictMono (ψ k) := by
  intro k
  induction k with
  | zero => exact strictMono_id
  | succ k ih =>
   rw [w3]
   exact ih.comp (v3 k)
 have w4 : ∀ j d a, ∃ b, a ≤ b ∧ ψ (j + d) a = ψ j b := by
  intro j d
  induction d with
  | zero => intro a; exact ⟨a, le_rfl, rfl⟩
  | succ d ih =>
   intro a
   have h1 : ψ (j + (d + 1)) a = ψ (j + d) ((v2 (ψ (j + d)) (j + d)).choose a) := rfl
   obtain ⟨b, hb, q5⟩ := ih ((v2 (ψ (j + d)) (j + d)).choose a)
   exact ⟨b, le_trans ((v3 (j + d)).id_le a) hb, h1.trans q5⟩
 let φ : ℕ → ℕ := fun k => ψ k k
 have q4 : StrictMono φ := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  change ψ k k < ψ (k + 1) (k + 1)
  rw [w3, Function.comp_apply]
  have q8 : k < (v2 (ψ k) k).choose (k + 1) :=
   lt_of_lt_of_le (Nat.lt_succ_self k) ((v3 k).id_le (k + 1))
  exact v4 k q8
 refine ⟨φ, q4, fun k => ?_⟩
 let L := (v2 (ψ k) k).choose_spec.choose
 have hL : Tendsto (fun n => F (ψ (k + 1) n) (q k)) atTop (𝓝 L) :=
  (v2 (ψ k) k).choose_spec.choose_spec.2
 refine ⟨L, ?_⟩
 rw [Metric.tendsto_atTop] at hL ⊢
 intro ε q7
 obtain ⟨N, hN⟩ := hL ε q7
 refine ⟨max N (k + 1), fun m hm => ?_⟩
 have w6 : N ≤ m := le_trans (le_max_left _ _) hm
 have q6 : k + 1 ≤ m := le_trans (le_max_right _ _) hm
 obtain ⟨b, w7, q5⟩ := w4 (k + 1) (m - (k + 1)) m
 have v5 : k + 1 + (m - (k + 1)) = m := Nat.add_sub_cancel' q6
 rw [v5] at q5
 change dist (F (ψ m m) (q k)) L < ε
 rw [q5]
 exact hN b (le_trans w6 w7)
theorem ze15 {U : Set ℂ} (w14 : IsOpen U) {M : ℝ}
  {F : ℕ → ℂ → ℂ} (q19 : ∀ n, DifferentiableOn ℂ (F n) U)
  (v19 : ∀ n z, z ∈ U → ‖F n z‖ ≤ M) :
  ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ),
   StrictMono φ ∧
   DifferentiableOn ℂ f U ∧
   TendstoLocallyUniformlyOn (F ∘ φ) f atTop U := by
 by_cases hU : U.Nonempty
 ·obtain ⟨D, q8, v4⟩ := TopologicalSpace.exists_countable_dense U
  let D' : Set ℂ := Subtype.val '' D
  have v10 : D' ⊆ U := Subtype.coe_image_subset U D
  have v6 : D'.Countable := q8.image _
  have q4 : D'.Nonempty := by
   have : Nonempty U := hU.to_subtype
   exact (v4.nonempty).image _
  obtain ⟨q, w4⟩ := v6.exists_eq_range q4
  have q12 : ∀ k, q k ∈ U := fun k => v10 (w4 ▸ mem_range_self k)
  obtain ⟨φ, q7, w6⟩ :=
   zb11 q (fun n k => v19 n (q k) (q12 k))
  have v7 : ∀ z ∈ U, ∀ δ > 0, ∃ k, q k ∈ ball z δ := by
   intro z hz δ v23
   have w5 : IsOpen (Subtype.val ⁻¹' (ball z δ) : Set U) :=
    isOpen_ball.preimage continuous_subtype_val
   have q9 : (Subtype.val ⁻¹' (ball z δ) : Set U).Nonempty :=
    ⟨⟨z, hz⟩, mem_ball_self v23⟩
   obtain ⟨⟨w, q21⟩, v9, w20⟩ := v4.inter_open_nonempty _ w5 q9
   have w7 : w ∈ range q := w4 ▸ ⟨⟨w, q21⟩, w20, rfl⟩
   obtain ⟨k, rfl⟩ := w7
   exact ⟨k, v9⟩
  have w3 : ∀ c r, 0 < r → closedBall c (3 * r) ⊆ U →
    UniformCauchySeqOn (F ∘ φ) atTop (closedBall c r) := by
   intro c r hr v14
   rw [Metric.uniformCauchySeqOn_iff]
   intro ε v15
   let C : ℝ := max M 0 / (3 * r / 2) + 1
   have v3 : 0 < C := by positivity
   have q13 : ∀ n x y, x ∈ closedBall c (3 * r / 2) → y ∈ closedBall c (3 * r / 2) →
     dist (F (φ n) x) (F (φ n) y) ≤ C * dist x y := by
    intro n x y hx hy
    have w13 : closedBall c (2 * (3 * r / 2)) ⊆ U := by
     convert v14 using 2; ring
    have h1 := zc6 w14 (by linarith : 0 < 3 * r / 2)
     w13 (q19 (φ n)) (v19 (φ n)) hx hy
    rw [dist_eq_norm, dist_eq_norm]
    calc
     ‖F (φ n) x - F (φ n) y‖ ≤ (max M 0 / (3 * r / 2)) * ‖x - y‖ := h1
     _ ≤ C * ‖x - y‖ := by
      gcongr
      dsimp only [C]
      linarith
   let δ : ℝ := min (ε / (3 * C)) (r / 2)
   have q10 : 0 < δ := lt_min (by positivity) (by linarith)
   let v13 : Set ℕ := {k : ℕ | q k ∈ closedBall c (3 * r / 2)}
   have w10 : closedBall c r ⊆ ⋃ k ∈ v13, ball (q k) δ := by
    intro x hx
    have w24 : x ∈ U := v14 (closedBall_subset_closedBall (by linarith) hx)
    obtain ⟨k, hk⟩ := v7 x w24 δ q10
    refine mem_biUnion ?_ (by simpa [mem_ball, dist_comm] using hk)
    show q k ∈ closedBall c (3 * r / 2)
    rw [mem_closedBall] at hx ⊢
    rw [mem_ball] at hk
    have w21 : δ ≤ r / 2 := min_le_right _ _
    calc
     dist (q k) c ≤ dist (q k) x + dist x c := dist_triangle _ _ _
     _ ≤ δ + r := by linarith
     _ ≤ 3 * r / 2 := by linarith
   obtain ⟨S, v5, v2, v8⟩ := (isCompact_closedBall c r).elim_finite_subcover_image
    (fun k _ => isOpen_ball) w10
   classical
   let Sf : Finset ℕ := v2.toFinset
   have q6 : ∀ k ∈ Sf, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
     dist (F (φ m) (q k)) (F (φ n) (q k)) < ε / 3 := by
    intro k _
    obtain ⟨L, hL⟩ := w6 k
    have hc := hL.cauchySeq
    rw [Metric.cauchySeq_iff] at hc
    exact hc (ε / 3) (by positivity)
   choose N_of hN_of using q6
   let N : ℕ := Sf.sup (fun k => if hk : k ∈ Sf then N_of k hk else 0)
   refine ⟨N, fun m hm n hn z hz => ?_⟩
   obtain ⟨k, w18, v21⟩ := mem_iUnion₂.mp (v8 hz)
   have w8 : k ∈ Sf := v2.mem_toFinset.mpr w18
   have w17 : q k ∈ closedBall c (3 * r / 2) := v5 w18
   have v17 : z ∈ closedBall c (3 * r / 2) := closedBall_subset_closedBall (by linarith) hz
   have q20 : N_of k w8 ≤ N := by
    have q24 := Finset.le_sup (f := fun k => if hk : k ∈ Sf then N_of k hk else 0) w8
    simpa [w8] using q24
   have v20 : dist (F (φ m) (q k)) (F (φ n) (q k)) < ε / 3 :=
    hN_of k w8 m (le_trans q20 hm) n (le_trans q20 hn)
   have w19 : dist z (q k) < δ := mem_ball.mp v21
   have v12 : C * δ ≤ ε / 3 := by
    calc
     C * δ ≤ C * (ε / (3 * C)) := mul_le_mul_of_nonneg_left (min_le_left _ _) v3.le
     _ = ε / 3 := by field_simp [v3.ne']
   have h1 : dist (F (φ m) z) (F (φ m) (q k)) < ε / 3 :=
    lt_of_le_of_lt (q13 m z (q k) v17 w17)
     (lt_of_lt_of_le (mul_lt_mul_of_pos_left w19 v3) v12)
   have h2 : dist (F (φ n) (q k)) (F (φ n) z) < ε / 3 := by
    rw [dist_comm]
    exact lt_of_le_of_lt (q13 n z (q k) v17 w17)
     (lt_of_lt_of_le (mul_lt_mul_of_pos_left w19 v3) v12)
   calc
    dist (F (φ m) z) (F (φ n) z)
     ≤ dist (F (φ m) z) (F (φ m) (q k)) + dist (F (φ m) (q k)) (F (φ n) z) :=
      dist_triangle _ _ _
    _ ≤ dist (F (φ m) z) (F (φ m) (q k)) +
      (dist (F (φ m) (q k)) (F (φ n) (q k)) + dist (F (φ n) (q k)) (F (φ n) z)) := by
      gcongr; exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring
  let f : ℂ → ℂ := fun z => limUnder atTop (fun n => F (φ n) z)
  have w12 : TendstoLocallyUniformlyOn (F ∘ φ) f atTop U := by
   rw [tendstoLocallyUniformlyOn_iff_forall_isCompact w14]
   intro K q15 hK
   have q5 : ∀ c ∈ U, ∃ r > 0, closedBall c (3 * r) ⊆ U ∧
     TendstoUniformlyOn (F ∘ φ) f atTop (closedBall c r) := by
    intro c hc
    obtain ⟨R, hR, q14⟩ := Metric.isOpen_iff.mp w14 c hc
    let r := R / 4
    have hr : 0 < r := by positivity
    have v18 : closedBall c (3 * r) ⊆ U :=
     (closedBall_subset_ball (by dsimp only [r]; linarith : 3 * r < R)).trans q14
    have q17 := w3 c r hr v18
    have v24 : ∀ z ∈ closedBall c r, Tendsto (fun n => F (φ n) z) atTop (𝓝 (f z)) := by
     intro z hz
     have w23 : CauchySeq (fun n => F (φ n) z) := q17.cauchySeq hz
     obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete w23
     have v16 : f z = L := hL.limUnder_eq
     rwa [v16]
    exact ⟨r, hr, v18, q17.tendstoUniformlyOn_of_tendsto v24⟩
   choose r_of hr_pos _ hr_unif using q5
   classical
   have w11 : K ⊆ ⋃ c ∈ K, ball c (if hc : c ∈ U then r_of c hc else 1) := by
    intro x hx
    refine mem_biUnion hx ?_
    simp only [q15 hx, dite_true]
    exact mem_ball_self (hr_pos x (q15 hx))
   obtain ⟨S, v5, v2, q11⟩ := hK.elim_finite_subcover_image
    (fun c _ => isOpen_ball) w11
   let Sf : Finset ℂ := v2.toFinset
   have v11 : ∀ {s t : Set ℂ}, TendstoUniformlyOn (F ∘ φ) f atTop s →
     TendstoUniformlyOn (F ∘ φ) f atTop t → TendstoUniformlyOn (F ∘ φ) f atTop (s ∪ t) := by
    intro s t hs ht
    rw [Metric.tendstoUniformlyOn_iff] at hs ht ⊢
    intro ε v15
    filter_upwards [hs ε v15, ht ε v15] with n hns hnt x hx
    exact hx.elim (hns x) (hnt x)
   have w9 : TendstoUniformlyOn (F ∘ φ) f atTop
     (⋃ c ∈ Sf, closedBall c (if hc : c ∈ U then r_of c hc else 1)) := by
    have w16 : ∀ (T : Finset ℂ), (∀ c ∈ T, c ∈ U) →
      TendstoUniformlyOn (F ∘ φ) f atTop
       (⋃ c ∈ T, closedBall c (if hc : c ∈ U then r_of c hc else 1)) := by
     intro T
     induction T using Finset.induction with
     | empty =>
      intro _
      simp [TendstoUniformlyOn]
     | @insert a T ha ih =>
      intro q18
      have q16 : a ∈ U := q18 a (Finset.mem_insert_self a T)
      have w15 : ∀ c ∈ T, c ∈ U := fun c hc => q18 c (Finset.mem_insert_of_mem hc)
      have q23 : (⋃ c ∈ insert a T, closedBall c (if hc : c ∈ U then r_of c hc else 1)) =
        closedBall a (r_of a q16) ∪
        (⋃ c ∈ T, closedBall c (if hc : c ∈ U then r_of c hc else 1)) := by
       ext x
       simp [q16]
      rw [q23]
      exact v11 (hr_unif a q16) (ih w15)
    exact w16 Sf fun c hc => q15 (v5 (v2.mem_toFinset.mp hc))
   refine w9.mono (q11.trans ?_)
   intro x hx
   obtain ⟨c, w22, q22⟩ := mem_iUnion₂.mp hx
   exact mem_iUnion₂.mpr ⟨c, v2.mem_toFinset.mpr w22, ball_subset_closedBall q22⟩
  have v22 : DifferentiableOn ℂ f U :=
   w12.differentiableOn (Eventually.of_forall fun n => q19 (φ n)) w14
  exact ⟨φ, f, q7, v22, w12⟩
 ·rw [not_nonempty_iff_eq_empty] at hU
  subst hU
  refine ⟨id, fun _ => 0, strictMono_id, differentiableOn_empty, ?_⟩
  simp [TendstoLocallyUniformlyOn]
lemma zd2 {U : Set ℂ} (q12 : IsOpen U)
  {v2 : ℂ} (w8 : v2 ∈ U) {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
  (q11 : ∀ n, DifferentiableOn ℂ (G n) U)
  (q9 : TendstoLocallyUniformlyOn G g atTop U)
  (v14 : g v2 = 0) (w6 : ¬ ∀ᶠ z in 𝓝 v2, g z = 0)
  {R : ℝ} (hR : 0 < R) :
  ∀ᶠ n in atTop, ∃ z ∈ ball v2 R ∩ U, G n z = 0 := by
 have v13 : DifferentiableOn ℂ g U := q9.differentiableOn (Eventually.of_forall q11) q12
 have q15 : AnalyticAt ℂ g v2 := v13.analyticAt (q12.mem_nhds w8)
 have w15 : ∀ᶠ z in 𝓝[≠] v2, g z ≠ 0 :=
  q15.eventually_eq_zero_or_eventually_ne_zero.resolve_left w6
 obtain ⟨w11, w13, v6⟩ := Metric.isOpen_iff.mp q12 v2 w8
 obtain ⟨v10, q13, q7⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp w15)
 let r : ℝ := min (min (w11 / 2) (v10 / 2)) (R / 2)
 have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
 have v3 : closedBall v2 r ⊆ U :=
  (closedBall_subset_ball (by
   have : r ≤ w11 / 2 := (min_le_left _ _).trans (min_le_left _ _)
   linarith)).trans v6
 have q5 : ball v2 r ⊆ ball v2 R :=
  ball_subset_ball (by
   have : r ≤ R / 2 := min_le_right _ _
   linarith)
 have q8 : ∀ z ∈ sphere v2 r, g z ≠ 0 := by
  intro z hz
  have v12 : dist z v2 < v10 := by
   rw [mem_sphere.mp hz]
   have : r ≤ v10 / 2 := (min_le_left _ _).trans (min_le_right _ _)
   linarith
  exact q7 v12 (ne_of_mem_sphere hz hr.ne')
 have w5 : (sphere v2 r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
 have v8 : ContinuousOn (fun z => ‖g z‖) (sphere v2 r) :=
  continuous_norm.comp_continuousOn (v13.continuousOn.mono (sphere_subset_closedBall.trans v3))
 obtain ⟨q6, w3, w10⟩ := (isCompact_sphere v2 r).exists_isMinOn w5 v8
 set ε : ℝ := ‖g q6‖
 have q16 : 0 < ε := norm_pos_iff.mpr (q8 q6 w3)
 have v9 : TendstoUniformlyOn G g atTop (closedBall v2 r) :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact q12).mp q9 _ v3 (isCompact_closedBall v2 r)
 rw [Metric.tendstoUniformlyOn_iff] at v9
 filter_upwards [v9 (ε / 3) (by positivity)] with n hn
 have q14 : ‖G n v2‖ < ε / 3 := by
  have h0 := hn v2 (mem_closedBall_self hr.le)
  simpa [v14, dist_eq_norm, norm_sub_rev] using h0
 have v7 : ∀ z ∈ sphere v2 r, ‖G n v2‖ < ‖G n z‖ := by
  intro z hz
  have h1 := hn z (sphere_subset_closedBall hz)
  rw [dist_eq_norm] at h1
  have h2 : ε ≤ ‖g z‖ := w10 hz
  have h3 : ‖g z‖ - ‖G n z‖ ≤ ‖g z - G n z‖ := norm_sub_norm_le _ _
  linarith
 have w7 : ContinuousOn (fun z => ‖G n z‖) (closedBall v2 r) :=
  continuous_norm.comp_continuousOn ((q11 n).continuousOn.mono v3)
 obtain ⟨z, q4, q10⟩ :=
  Metric.exists_isLocalMin_mem_ball w7 (mem_closedBall_self hr.le) v7
 have v4 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (G n) w :=
  ((q11 n).mono (ball_subset_closedBall.trans v3)).eventually_differentiableAt
   (isOpen_ball.mem_nhds q4)
 rcases eventually_eq_or_eq_zero_of_isLocalMin_norm v4 q10 with hloc | hzero
 ·exfalso
  have w9 : AnalyticOnNhd ℂ (G n) (ball v2 r) :=
   ((q11 n).mono (ball_subset_closedBall.trans v3)).analyticOnNhd isOpen_ball
  have v5 : EqOn (G n) (fun _ => G n z) (ball v2 r) :=
   w9.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball v2 r).isPreconnected q4 hloc
  have w4 : EqOn (G n) (fun _ => G n z) (closedBall v2 r) := by
   intro w hw
   have v11 : w ∈ closure (ball v2 r) := by rwa [closure_ball v2 hr.ne']
   have w12 : (𝓝[ball v2 r] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp v11
   have w14 : Tendsto (G n) (𝓝[ball v2 r] w) (𝓝 (G n w)) :=
    (((q11 n).continuousOn.mono v3) w hw).mono_left
     (nhdsWithin_mono w ball_subset_closedBall)
   have v15 : Tendsto (G n) (𝓝[ball v2 r] w) (𝓝 (G n z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (v5 hx).symm
   exact tendsto_nhds_unique w14 v15
  have h1 : G n q6 = G n z := w4 (sphere_subset_closedBall w3)
  have h2 : G n v2 = G n z := w4 (mem_closedBall_self hr.le)
  have v12 := v7 q6 w3
  rw [h1, h2] at v12
  exact lt_irrefl _ v12
 ·exact ⟨z, ⟨q5 q4, v3 (ball_subset_closedBall q4)⟩, hzero⟩
theorem zb14 {U : Set ℂ} (v9 : IsOpen U) (q7 : IsPreconnected U)
  {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
  (q12 : ∀ n, DifferentiableOn ℂ (F n) U)
  (w9 : ∀ n, InjOn (F n) U)
  (v4 : TendstoLocallyUniformlyOn F f atTop U) :
  (∃ c, ∀ z ∈ U, f z = c) ∨ InjOn f U := by
 by_cases hconst : ∃ c, ∀ z ∈ U, f z = c
 ·exact Or.inl hconst
 ·right
  have w13 : DifferentiableOn ℂ f U := v4.differentiableOn (Eventually.of_forall q12) v9
  have q15 : AnalyticOnNhd ℂ f U := w13.analyticOnNhd v9
  intro v3 v5 q5 w5 v11
  by_contra hne
  let w : ℂ := f v3
  let g : ℂ → ℂ := fun z => f z - w
  let G : ℕ → ℂ → ℂ := fun n z => F n z - w
  have w11 : ∀ n, DifferentiableOn ℂ (G n) U := fun n => (q12 n).sub_const w
  have w4 : TendstoLocallyUniformlyOn G g atTop U := by
   rw [tendstoLocallyUniformlyOn_iff_forall_isCompact v9] at v4 ⊢
   intro K v13 hK
   have q4 := v4 K v13 hK
   rw [Metric.tendstoUniformlyOn_iff] at q4 ⊢
   intro ε v14
   filter_upwards [q4 ε v14] with n hn z hz
   simpa [G, g, dist_eq_norm] using hn z hz
  have v2 : ∀ v8 ∈ U, ¬ ∀ᶠ z in 𝓝 v8, g z = 0 := by
   intro v8 w8 w10
   have q10 : ∀ᶠ z in 𝓝 v8, f z = w := by
    filter_upwards [w10] with z hz
    exact sub_eq_zero.mp hz
   have q14 : EqOn f (fun _ => w) U :=
    q15.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const q7 w8 q10
   exact hconst ⟨w, q14⟩
  let R : ℝ := dist v3 q5 / 2
  have hR : 0 < R := half_pos (dist_pos.mpr hne)
  have w12 := zd2 v9 v5 w11 w4
   (sub_self w) (v2 v3 v5) hR
  have v12 := zd2 v9 w5 w11 w4
   (by simp [g, w, v11]) (v2 q5 w5) hR
  obtain ⟨n, ⟨w3, ⟨q8, w6⟩, w7⟩, ⟨v10, ⟨v6, q6⟩, v7⟩⟩ := (w12.and v12).exists
  have w14 : F n w3 = w := sub_eq_zero.mp w7
  have q13 : F n v10 = w := sub_eq_zero.mp v7
  have q9 : w3 = v10 := w9 n w6 q6 (w14.trans q13.symm)
  subst q9
  have q11 := dist_triangle v3 w3 q5
  rw [dist_comm v3 w3] at q11
  have h1 : dist w3 v3 < R := mem_ball.mp q8
  have h2 : dist w3 q5 < R := mem_ball.mp v6
  linarith [show 2 * R = dist v3 q5 by dsimp only [R]; ring]
noncomputable def mobius (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)
lemma mobius_denom_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
  1 - conj a * z ≠ 0 := by
 intro h
 have h1 : conj a * z = 1 := sub_eq_zero.mp h |>.symm
 have v2 : ‖conj a * z‖ = 1 := by rw [h1, norm_one]
 rw [norm_mul, Complex.norm_conj] at v2
 have v3 : ‖a‖ * ‖z‖ < 1 := by
  nlinarith [norm_nonneg a, norm_nonneg z]
 linarith
lemma mobius_norm_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
  ‖mobius a z‖ < 1 := by
 have hd : 1 - conj a * z ≠ 0 := mobius_denom_ne_zero ha hz
 rw [mobius, norm_div, div_lt_one (norm_pos_iff.mpr hd)]
 have q4 : ‖z - a‖ ^ 2 < ‖1 - conj a * z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have v2 : Complex.normSq (1 - conj a * z) - Complex.normSq (z - a) =
    (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
   simp only [Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
    conj_re, conj_im, one_re, one_im, ← Complex.normSq_eq_norm_sq]
   ring
  have v3 : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
   have v4 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
   have w3 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
   nlinarith
  linarith
 nlinarith [norm_nonneg (z - a), norm_nonneg (1 - conj a * z)]
lemma mobius_mapsTo_ball {a : ℂ} (ha : ‖a‖ < 1) :
  MapsTo (mobius a) (ball 0 1) (ball 0 1) := fun _ hz =>
 mem_ball_zero_iff.mpr (mobius_norm_lt_one ha (mem_ball_zero_iff.mp hz))
lemma mobius_neg_comp {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
  mobius (-a) (mobius a z) = z := by
 have v3 : 1 - conj a * z ≠ 0 := mobius_denom_ne_zero ha hz
 have q4 : (1 : ℂ) - conj a * a ≠ 0 := mobius_denom_ne_zero ha ha
 simp only [mobius, map_neg, neg_mul, sub_neg_eq_add]
 have v2 : (z - a) / (1 - conj a * z) + a = z * (1 - conj a * a) / (1 - conj a * z) := by
  rw [div_add' _ _ _ v3]
  congr 1
  ring
 have w3 : 1 + conj a * ((z - a) / (1 - conj a * z)) =
   (1 - conj a * a) / (1 - conj a * z) := by
  rw [mul_div_assoc', one_add_div v3]
  congr 1
  ring
 rw [v2, w3, div_div_div_cancel_right₀ v3, mul_div_cancel_right₀ z q4]
lemma zd14 {a : ℂ} (ha : ‖a‖ < 1) : InjOn (mobius a) (ball 0 1) := by
 intro z hz w hw v2
 have h1 := congrArg (mobius (-a)) v2
 rw [mobius_neg_comp ha (mem_ball_zero_iff.mp hz),
   mobius_neg_comp ha (mem_ball_zero_iff.mp hw)] at h1
 exact h1
lemma zb19 {a : ℂ} : mobius a a = 0 := by
 simp [mobius]
lemma za24 {a : ℂ} : mobius a 0 = -a := by
 simp [mobius]
lemma za4 {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
  HasDerivAt (mobius a) ((1 - conj a * a) / (1 - conj a * z) ^ 2) z := by
 have hd : 1 - conj a * z ≠ 0 := mobius_denom_ne_zero ha hz
 have v2 : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
 have v3 : HasDerivAt (fun w : ℂ => 1 - conj a * w) (-conj a) z := by
  simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).const_mul (conj a))
 have w3 : HasDerivAt (mobius a)
   ((1 * (1 - conj a * z) - (z - a) * (-conj a)) / (1 - conj a * z) ^ 2) z :=
  v2.fun_div v3 hd
 have q4 : (1 * (1 - conj a * z) - (z - a) * (-conj a)) / (1 - conj a * z) ^ 2 =
   (1 - conj a * a) / (1 - conj a * z) ^ 2 := by ring
 rwa [q4] at w3
lemma ze5 {a : ℂ} (ha : ‖a‖ < 1) :
  DifferentiableOn ℂ (mobius a) (ball 0 1) := fun _ hz =>
 (za4 ha (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt
lemma zd17 {a : ℂ} (ha : ‖a‖ < 1) :
  deriv (mobius a) 0 = 1 - (‖a‖ ^ 2 : ℝ) := by
 rw [(za4 ha (by simp)).deriv]
 have v2 : conj a * a = (‖a‖ ^ 2 : ℝ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
 simp [v2]
lemma ze17 {a : ℂ} (ha : ‖a‖ < 1) :
  deriv (mobius a) a = ((1 - (‖a‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
 rw [(za4 ha ha).deriv]
 have v2 : conj a * a = (‖a‖ ^ 2 : ℝ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
 have v3 : (1 : ℂ) - (‖a‖ ^ 2 : ℝ) ≠ 0 := by
  rw [← v2]
  exact mobius_denom_ne_zero ha ha
 rw [v2]
 field_simp [v3]
theorem zf8 {U : Set ℂ} (q18 : IsOpen U) {f : ℂ → ℂ}
  (hf : DifferentiableOn ℂ f U) (w15 : InjOn f U) {v2 : ℂ} (q5 : v2 ∈ U) :
  deriv f v2 ≠ 0 := by
 intro w22
 let g : ℂ → ℂ := fun z => f z - f v2
 have q22 : DifferentiableOn ℂ g U := hf.sub_const (f v2)
 have v22 : AnalyticAt ℂ g v2 := q22.analyticAt (q18.mem_nhds q5)
 have w18 : ¬ ∀ᶠ z in 𝓝 v2, g z = 0 := by
  intro v20
  obtain ⟨r, hr, q15⟩ := Metric.eventually_nhds_iff.mp (v20.and (q18.mem_nhds q5))
  let w : ℂ := v2 + (r / 2 : ℝ)
  have q10 : dist w v2 < r := by
   simp [w, dist_eq_norm, abs_of_pos hr]
   linarith
  have ⟨hgw, hwU⟩ := q15 q10
  have q20 : f w = f v2 := sub_eq_zero.mp hgw
  have q19 : w = v2 := w15 hwU q5 q20
  have : ((r / 2 : ℝ) : ℂ) = 0 := by simpa [w] using q19
  have : r / 2 = 0 := Complex.ofReal_eq_zero.mp this
  linarith
 obtain ⟨k, h, v19, q14, q11⟩ :=
  (AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff v22).mpr w18
 have v18 : k ≠ 0 := by
  rintro rfl
  have v21 := q11.self_of_nhds
  simp [g] at v21
  exact q14 v21.symm
 have q24 : k ≠ 1 := by
  rintro rfl
  have v17 : g =ᶠ[𝓝 v2] fun z => (z - v2) * h z := by
   filter_upwards [q11] with z hz
   simpa [pow_one] using hz
  have q4 : deriv g v2 = deriv (fun z => (z - v2) * h z) v2 := v17.deriv_eq
  have q12 : HasDerivAt (fun z => (z - v2) * h z) (h v2) v2 := by
   have h1 : HasDerivAt (fun z => z - v2) 1 v2 := (hasDerivAt_id v2).sub_const v2
   have h2 := h1.fun_mul v19.differentiableAt.hasDerivAt
   simpa using h2
  have q21 : deriv g v2 = 0 := by
   have : HasDerivAt g (deriv f v2) v2 :=
    (hf.differentiableAt (q18.mem_nhds q5)).hasDerivAt.sub_const (f v2)
   rw [this.deriv, w22]
  rw [q21, q12.deriv] at q4
  exact q14 q4.symm
 have w23 : 2 ≤ k := by omega
 let c : ℂ := Complex.exp (Complex.log (h v2) / (k : ℂ))
 have w16 : c ≠ 0 := Complex.exp_ne_zero _
 have w10 : c ^ k = h v2 := by
  rw [← Complex.exp_nat_mul]
  have v11 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr v18
  rw [mul_div_cancel₀ _ v11, Complex.exp_log q14]
 let u : ℂ → ℂ := fun z => (z - v2) * (c * Complex.exp (Complex.log (h z / h v2) / (k : ℂ)))
 have w7 : ContinuousAt (fun z => h z / h v2) v2 :=
  v19.continuousAt.div continuousAt_const q14
 have v3 : h v2 / h v2 = 1 := div_self q14
 have w11 : ∀ w ∈ ball (1 : ℂ) (1 / 2), w ∈ Complex.slitPlane := by
  intro w hw
  rw [Complex.mem_slitPlane_iff]
  left
  rw [mem_ball, dist_eq_norm] at hw
  have w20 : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
  have w19 : (w - 1).re = w.re - 1 := by simp
  rw [w19, abs_le] at w20
  linarith
 have q9 : ∀ᶠ z in 𝓝 v2, h z / h v2 ∈ ball (1 : ℂ) (1 / 2) :=
  w7.eventually (by dsimp only; rw [v3]; exact ball_mem_nhds 1 (by norm_num))
 have v8 : HasStrictDerivAt h (deriv h v2) v2 :=
  (v19.contDiffAt (n := 1)).hasStrictDerivAt (by simp)
 have v7 : HasStrictDerivAt u c v2 := by
  have h1 : HasStrictDerivAt (fun z => z - v2) 1 v2 := (hasStrictDerivAt_id v2).sub_const v2
  have h2 : HasStrictDerivAt (fun z => h z / h v2) (deriv h v2 / h v2) v2 :=
   v8.div_const (h v2)
  have h3 : HasStrictDerivAt (fun z => Complex.log (h z / h v2))
    ((h v2 / h v2)⁻¹ * (deriv h v2 / h v2)) v2 := by
   have v16 : h v2 / h v2 ∈ Complex.slitPlane := by rw [v3]; exact Complex.one_mem_slitPlane
   exact (Complex.hasStrictDerivAt_log v16).comp v2 h2
  have h4 : HasStrictDerivAt (fun z => Complex.log (h z / h v2) / (k : ℂ))
    (((h v2 / h v2)⁻¹ * (deriv h v2 / h v2)) / (k : ℂ)) v2 := h3.div_const (k : ℂ)
  have h5 : HasStrictDerivAt (fun z => c * Complex.exp (Complex.log (h z / h v2) / (k : ℂ)))
    (c * (Complex.exp (Complex.log (h v2 / h v2) / (k : ℂ)) *
     (((h v2 / h v2)⁻¹ * (deriv h v2 / h v2)) / (k : ℂ)))) v2 :=
   (h4.cexp).const_mul c
  have w17 := h1.fun_mul h5
  simpa [u, v3, Complex.log_one] using w17
 have v13 : ∀ᶠ z in 𝓝 v2, u z ^ k = g z := by
  filter_upwards [q11, q9] with z hfz hzb
  have v12 : h z / h v2 ≠ 0 := by
   intro h0
   rw [mem_ball, h0, dist_zero_left, norm_one] at hzb
   norm_num at hzb
  have v11 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr v18
  calc
   u z ^ k
    = (z - v2) ^ k * (c ^ k * (Complex.exp (Complex.log (h z / h v2) / (k : ℂ))) ^ k) := by
     simp only [u, mul_pow]
   _ = (z - v2) ^ k * (h v2 * Complex.exp ((k : ℂ) * (Complex.log (h z / h v2) / (k : ℂ)))) := by
     rw [w10, ← Complex.exp_nat_mul]
   _ = (z - v2) ^ k * (h v2 * (h z / h v2)) := by
     rw [mul_div_cancel₀ _ v11, Complex.exp_log v12]
   _ = (z - v2) ^ k * h z := by
     rw [mul_div_cancel₀ _ q14]
   _ = g z := by simpa [smul_eq_mul] using hfz.symm
 obtain ⟨r, hr, w8⟩ := Metric.eventually_nhds_iff.mp (v13.and (q18.mem_nhds q5))
 have v4 : u '' ball v2 r ∈ 𝓝 (u v2) := by
  rw [← v7.map_nhds_eq w16]
  exact Filter.image_mem_map (ball_mem_nhds v2 hr)
 have w21 : u v2 = 0 := by simp [u]
 rw [w21] at v4
 obtain ⟨δ, q23, q7⟩ := Metric.mem_nhds_iff.mp v4
 let w9 : ℂ := ((δ / 2 : ℝ) : ℂ)
 let ζ : ℂ := Complex.exp (2 * π * I / (k : ℂ))
 let q13 : ℂ := w9 * ζ
 have w4 : w9 ∈ ball (0 : ℂ) δ := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith
 have v9 : ‖ζ‖ = 1 := by
  have w20 : (2 * π * I / (k : ℂ)).re = 0 := by
   have : 2 * π * I / (k : ℂ) = ((2 * π / (k : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
   rw [this]; simp
  simp [ζ, Complex.norm_exp, w20]
 have q8 : q13 ∈ ball (0 : ℂ) δ := by
  rw [mem_ball_zero_iff, norm_mul, v9, mul_one]
  exact mem_ball_zero_iff.mp w4
 obtain ⟨w12, v6, w5⟩ := q7 w4
 obtain ⟨w13, q6, v5⟩ := q7 q8
 have w6 : ζ ≠ 1 := by
  rw [ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have v11 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr v18
  have h1 : (1 : ℂ) = (k : ℂ) * (n : ℂ) := by
   have v23 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
   have v14 := congrArg (· * (k : ℂ)) hn
   field_simp [v11, v23] at v14
   exact v14
  have h3 : (1 : ℤ) = (k : ℤ) * n := by exact_mod_cast h1
  have h4 : (k : ℤ) ∣ 1 := ⟨n, h3⟩
  have h5 : k ∣ 1 := Int.ofNat_dvd.mp h4
  have h6 : k ≤ 1 := Nat.le_of_dvd Nat.one_pos h5
  omega
 have w3 : w9 ≠ 0 := by
  simp [w9, q23.ne']
 have q17 : w9 ≠ q13 := by
  intro h
  have : 1 = ζ := by
   apply mul_left_cancel₀ w3
   simpa [q13] using h
  exact w6 this.symm
 have w14 : w12 ≠ w13 := fun h => q17 (w5.symm.trans ((congrArg u h).trans v5))
 have ⟨hx₁_pow, hx₁U⟩ := w8 (mem_ball.mp v6)
 have ⟨hx₂_pow, hx₂U⟩ := w8 (mem_ball.mp q6)
 have v10 : ζ ^ k = 1 := by
  rw [← Complex.exp_nat_mul]
  have v11 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr v18
  rw [mul_div_cancel₀ _ v11, Complex.exp_two_pi_mul_I]
 have v15 : g w12 = g w13 := by
  rw [← hx₁_pow, ← hx₂_pow, w5, v5, mul_pow, v10, mul_one]
 have q16 : f w12 = f w13 := sub_left_inj.mp v15
 exact w14 (w15 hx₁U hx₂U q16)
lemma zf7 {U V : Set ℂ} (v7 : IsOpen U)
  {ψ : ℂ → ℂ} (v6 : DifferentiableOn ℂ ψ U) (v4 : InjOn ψ U) (w5 : ψ '' U = V) :
  DifferentiableOn ℂ (Function.invFunOn ψ U) V := by
 intro q5 q6
 have w4 : q5 ∈ ψ '' U := w5.symm ▸ q6
 let w3 : ℂ := Function.invFunOn ψ U q5
 have q4 : w3 ∈ U := Function.invFunOn_mem w4
 have v5 : ψ w3 = q5 := Function.invFunOn_eq w4
 have v3 : HasStrictDerivAt ψ (deriv ψ w3) w3 := by
  have w7 : ContDiffOn ℂ 1 ψ U := v6.contDiffOn v7
  exact (w7.contDiffAt (v7.mem_nhds q4)).hasStrictDerivAt (by simp)
 have q7 : deriv ψ w3 ≠ 0 := zf8 v7 v6 v4 q4
 have w6 : ∀ᶠ z in 𝓝 w3, Function.invFunOn ψ U (ψ z) = z := by
  filter_upwards [v7.mem_nhds q4] with z hz
  exact v4.leftInvOn_invFunOn hz
 have v2 : HasStrictDerivAt (Function.invFunOn ψ U) (deriv ψ w3)⁻¹ q5 := by
  rw [← v5]
  exact v3.to_local_left_inverse q7 w6
 exact v2.hasDerivAt.differentiableAt.differentiableWithinAt
lemma zc3 {U : Set ℂ} {Y : Type*} [TopologicalSpace Y]
  (v2 : IsOpen U) {f : ℂ → Y} (hf : ContinuousOn f U) {V : Set Y} (w3 : IsOpen V) :
  IsOpen {z : ℂ | z ∈ U ∧ f z ∈ V} := by
 rw [isOpen_iff_mem_nhds]
 intro z ⟨hzU, hzV⟩
 have v3 : ContinuousAt f z := hf.continuousAt (v2.mem_nhds hzU)
 filter_upwards [v2.mem_nhds hzU, v3.eventually (w3.mem_nhds hzV)] with w hwU hwV
 exact ⟨hwU, hwV⟩
lemma za10 {s : ℂ → ℂ} {γ : ℝ → ℂ} {s' v2 : ℂ} {t : ℝ}
  (hs : HasDerivAt s s' (γ t)) (v3 : HasDerivAt γ v2 t) :
  HasDerivAt (fun x : ℝ => s (γ x)) (s' * v2) t := by
 have h := (hs.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t v3
 simpa [Function.comp_def, smul_eq_mul, mul_comm] using h
lemma zg12 (a b : ℂ) : IsCompact (segment ℝ a b) := by
 have v2 : segment ℝ a b = (fun t : ℝ => a + (t : ℂ) * (b - a)) '' Icc (0 : ℝ) 1 := by
  ext z
  constructor
  ·rintro ⟨r, s, hr, hs, w3, rfl⟩
   refine ⟨s, ⟨hs, by linarith⟩, ?_⟩
   simp only [Complex.real_smul]
   have v3 : r = 1 - s := by linarith
   rw [v3]
   push_cast
   ring
  ·rintro ⟨t, ht, rfl⟩
   refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, ?_⟩
   simp only [Complex.real_smul]
   push_cast
   ring
 rw [v2]
 exact isCompact_Icc.image (by fun_prop)
noncomputable def segInt (f : ℂ → ℂ) (a b : ℂ) : ℂ :=
 ∫ t in (0 : ℝ)..1, f (a + (t : ℂ) * (b - a)) * (b - a)
lemma zd3 (a b : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
  a + (t : ℂ) * (b - a) ∈ segment ℝ a b := by
 refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, ?_⟩
 simp only [Complex.real_smul]
 push_cast
 ring
lemma zc18 {f g : ℂ → ℂ} {a b : ℂ} (h : EqOn f g (segment ℝ a b)) :
  segInt f a b = segInt g a b := by
 refine intervalIntegral.integral_congr fun t ht => ?_
 rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
 rw [h (zd3 a b ht)]
lemma zf12 {f : ℂ → ℂ} {a b : ℂ} (hf : ContinuousOn f (segment ℝ a b)) :
  IntervalIntegrable (fun t : ℝ => f (a + (t : ℂ) * (b - a)) * (b - a)) MeasureTheory.volume 0 1 := by
 have v2 : ContinuousOn (fun t : ℝ => f (a + (t : ℂ) * (b - a)) * (b - a)) (Icc 0 1) := by
  refine ContinuousOn.mul ?_ continuousOn_const
  exact hf.comp (by fun_prop) fun t ht => zd3 a b ht
 exact v2.intervalIntegrable_of_Icc zero_le_one
lemma zd15 {f g : ℂ → ℂ} {a b : ℂ} (hf : ContinuousOn f (segment ℝ a b))
  (hg : ContinuousOn g (segment ℝ a b)) :
  segInt (fun w => f w - g w) a b = segInt f a b - segInt g a b := by
 simp only [segInt, sub_mul]
 exact intervalIntegral.integral_sub (zf12 hf) (zf12 hg)
lemma ze13 (c : ℂ) (f : ℂ → ℂ) (a b : ℂ) :
  segInt (fun w => c * f w) a b = c * segInt f a b := by
 simp only [segInt, mul_assoc]
 exact intervalIntegral.integral_const_mul c _
lemma zb24 (f : ℂ → ℂ) (a b : ℂ) : segInt f b a = -segInt f a b := by
 unfold segInt
 have v2 := intervalIntegral.integral_comp_sub_left
  (f := fun t : ℝ => f (b + (t : ℂ) * (a - b)) * (a - b)) (a := 0) (b := 1) 1
 simp only [sub_self, sub_zero] at v2
 rw [← v2, ← intervalIntegral.integral_neg]
 refine intervalIntegral.integral_congr fun t _ => ?_
 have v3 : b + ((1 - t : ℝ) : ℂ) * (a - b) = a + (t : ℂ) * (b - a) := by
  push_cast
  ring
 rw [v3]
 ring
lemma za12 {f : ℂ → ℂ} {a b : ℂ} {C : ℝ}
  (hf : ∀ z ∈ segment ℝ a b, ‖f z‖ ≤ C) :
  ‖segInt f a b‖ ≤ C * ‖b - a‖ := by
 unfold segInt
 have v2 : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖f (a + (t : ℂ) * (b - a)) * (b - a)‖ ≤ C * ‖b - a‖ := by
  intro t ht
  rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hf _ (zd3 a b ⟨ht.1.le, ht.2⟩)) (norm_nonneg _)
 have h := intervalIntegral.norm_integral_le_of_norm_le_const v2
 simpa [abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) - 0)] using h
lemma zc16 {U : Set ℂ} (w9 : IsOpen U) {s : ℂ → ℂ}
  (hs : DifferentiableOn ℂ s U) {a b : ℂ} (v9 : segment ℝ a b ⊆ U)
  (q7 : ∀ z ∈ segment ℝ a b, s z ≠ 0) :
  Complex.exp (segInt (fun w => deriv s w / s w) a b) = s b / s a := by
 let γ : ℝ → ℂ := fun t => a + (t : ℂ) * (b - a)
 let g : ℝ → ℂ := fun t => (deriv s (γ t) / s (γ t)) * (b - a)
 have w6 : IsOpen {z : ℂ | z ∈ U ∧ s z ≠ 0} :=
  zc3 w9 hs.continuousOn isOpen_ne
 have v2 : Continuous γ := by fun_prop
 let W : Set ℝ := γ ⁻¹' {z : ℂ | z ∈ U ∧ s z ≠ 0}
 have v4 : IsOpen W := w6.preimage v2
 have q6 : Icc (0 : ℝ) 1 ⊆ W := fun t ht =>
  ⟨v9 (zd3 a b ht), q7 _ (zd3 a b ht)⟩
 have v3 : ContinuousOn g W := by
  have v10 : ContinuousOn (deriv s) U := (hs.deriv w9).continuousOn
  refine ContinuousOn.mul (ContinuousOn.div ?_ ?_ ?_) continuousOn_const
  ·exact v10.comp v2.continuousOn fun t ht => ht.1
  ·exact hs.continuousOn.comp v2.continuousOn fun t ht => ht.1
  ·exact fun t ht => ht.2
 have w4 : ∀ t : ℝ, HasDerivAt γ (b - a) t := by
  intro t
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) * (b - a)) (b - a) t := by
   simpa using h1.mul_const (b - a)
  exact h2.const_add a
 let F : ℝ → ℂ := fun t => s (γ t) * Complex.exp (- ∫ τ in (0 : ℝ)..t, g τ)
 have w5 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F 0 t := by
  intro t ht
  rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
  have w8 : t ∈ W := q6 ht
  have w10 : HasDerivAt s (deriv s (γ t)) (γ t) :=
   (hs.differentiableAt (w9.mem_nhds w8.1)).hasDerivAt
  have q10 : HasDerivAt (fun x => s (γ x)) (deriv s (γ t) * (b - a)) t :=
   za10 w10 (w4 t)
  have v5 : IntervalIntegrable g MeasureTheory.volume 0 t := by
   refine (v3.mono ?_).intervalIntegrable_of_Icc ht.1
   exact (Icc_subset_Icc_right ht.2).trans q6
  have q5 := v3.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) v4 t w8
  have v6 : ContinuousAt g t := v3.continuousAt (v4.mem_nhds w8)
  have w3 : HasDerivAt (fun u => ∫ τ in (0 : ℝ)..u, g τ) (g t) t :=
   intervalIntegral.integral_hasDerivAt_right v5 q5 v6
  have q4 : HasDerivAt (fun u => Complex.exp (- ∫ τ in (0 : ℝ)..u, g τ))
    (Complex.exp (- ∫ τ in (0 : ℝ)..t, g τ) * (-g t)) t :=
   (w3.neg).cexp
  have v8 := q10.fun_mul q4
  have h0 : deriv s (γ t) * (b - a) * Complex.exp (- ∫ τ in (0 : ℝ)..t, g τ) +
    s (γ t) * (Complex.exp (- ∫ τ in (0 : ℝ)..t, g τ) * (-g t)) = 0 := by
   have q12 : s (γ t) ≠ 0 := w8.2
   simp only [g]
   field_simp [q12]
   ring
  rwa [h0] at v8
 have q8 : F 1 - F 0 = 0 := by
  have q9 := intervalIntegral.integral_eq_sub_of_hasDerivAt w5 intervalIntegrable_const
  simpa using q9.symm
 have w7 : F 1 = F 0 := sub_eq_zero.mp q8
 have v11 : F 0 = s a := by simp [F, γ]
 have w11 : F 1 = s b * Complex.exp (- segInt (fun w => deriv s w / s w) a b) := by
  simp [F, γ, segInt, g]
 rw [w11, v11] at w7
 have q11 : s a ≠ 0 := q7 a (left_mem_segment ℝ a b)
 have v7 := congrArg (· * Complex.exp (segInt (fun w => deriv s w / s w) a b)) w7
 simp only [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at v7
 exact (eq_div_iff q11).mpr (by linear_combination -v7)
lemma zg19 {a b w : ℂ} (hw : w ∉ segment ℝ a b) :
  Complex.exp (segInt (fun ζ => (ζ - w)⁻¹) a b) = (b - w) / (a - w) := by
 have h := zc16 (U := {w}ᶜ) isOpen_compl_singleton
  (s := fun ζ => ζ - w) ((differentiable_id.sub_const w).differentiableOn)
  (fun z hz => by intro v3; exact hw (v3 ▸ hz))
  (fun z hz => sub_ne_zero.mpr (fun v3 => hw (v3 ▸ hz)))
 have v2 : segInt (fun ζ => deriv (fun z => z - w) ζ / (ζ - w)) a b =
   segInt (fun ζ => (ζ - w)⁻¹) a b := by
  refine zc18 fun ζ _ => ?_
  have hd : deriv (fun z : ℂ => z - w) ζ = 1 := ((hasDerivAt_id ζ).sub_const w).deriv
  rw [hd, one_div]
 rwa [v2] at h
noncomputable def zb1 (f : ℂ → ℂ) : ℂ → List ℂ → ℂ
 | _, [] => 0
 | a, b :: rest => segInt f a b + zb1 f b rest
def za1 : ℂ → List ℂ → Set ℂ
 | a, [] => {a}
 | a, b :: rest => segment ℝ a b ∪ za1 b rest
def zf1 : ℂ → List ℂ → ℂ
 | a, [] => a
 | _, b :: rest => zf1 b rest
noncomputable def zc4 : ℂ → List ℂ → ℝ
 | _, [] => 0
 | a, b :: rest => ‖b - a‖ + zc4 b rest
def zb9 : ℂ → List ℂ → List ℂ
 | _, [] => []
 | a, b :: rest => zb9 b rest ++ [a]
lemma zg7 (a : ℂ) (L : List ℂ) : 0 ≤ zc4 a L := by
 induction L generalizing a with
 | nil => simp [zc4]
 | cons b rest ih =>
  simp only [zc4]
  exact add_nonneg (norm_nonneg _) (ih b)
lemma ze3 (a : ℂ) (L : List ℂ) : IsCompact (za1 a L) := by
 induction L generalizing a with
 | nil => exact isCompact_singleton
 | cons b rest ih => exact (zg12 a b).union (ih b)
lemma ze11 (a : ℂ) (L : List ℂ) : a ∈ za1 a L := by
 cases L with
 | nil => simp [za1]
 | cons b rest => exact Or.inl (left_mem_segment ℝ a b)
lemma zb5 (a : ℂ) (v2 v3 : List ℂ) :
  zf1 a (v2 ++ v3) = zf1 (zf1 a v2) v3 := by
 induction v2 generalizing a with
 | nil => rfl
 | cons b rest ih => exact ih b
lemma za8 (a : ℂ) (v2 v3 : List ℂ) :
  za1 a (v2 ++ v3) = za1 a v2 ∪ za1 (zf1 a v2) v3 := by
 induction v2 generalizing a with
 | nil =>
  simp only [List.nil_append, za1, zf1]
  exact (Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (ze11 a v3))).symm
 | cons b rest ih =>
  simp only [List.cons_append, za1, zf1, ih b, Set.union_assoc]
lemma ze14 (f : ℂ → ℂ) (a : ℂ) (v2 v3 : List ℂ) :
  zb1 f a (v2 ++ v3) = zb1 f a v2 + zb1 f (zf1 a v2) v3 := by
 induction v2 generalizing a with
 | nil => simp [zb1, zf1]
 | cons b rest ih =>
  simp only [List.cons_append, zb1, zf1, ih b, add_assoc]
lemma zg8 (a : ℂ) (L : List ℂ) : zf1 (zf1 a L) (zb9 a L) = a := by
 induction L generalizing a with
 | nil => rfl
 | cons b rest _ =>
  simp only [zf1, zb9, zb5]
lemma zf17 (a : ℂ) (L : List ℂ) :
  za1 (zf1 a L) (zb9 a L) = za1 a L := by
 induction L generalizing a with
 | nil => rfl
 | cons b rest ih =>
  simp only [zf1, zb9, za8, ih b, zg8 b rest, za1]
  rw [segment_symm ℝ a b]
  have ha : a ∈ segment ℝ b a := right_mem_segment ℝ b a
  ext z
  simp only [Set.mem_union, Set.mem_singleton_iff]
  constructor
  ·rintro (h | h | rfl)
   ·exact Or.inr h
   ·exact Or.inl h
   ·exact Or.inl ha
  ·rintro (h | h)
   ·exact Or.inr (Or.inl h)
   ·exact Or.inl h
lemma zg17 (f : ℂ → ℂ) (a : ℂ) (L : List ℂ) :
  zb1 f (zf1 a L) (zb9 a L) = -zb1 f a L := by
 induction L generalizing a with
 | nil => simp [zb1, zb9]
 | cons b rest ih =>
  simp only [zf1, zb9, ze14, ih b, zg8 b rest, zb1,
   add_zero]
  rw [zb24]
  ring
lemma zb12 {f g : ℂ → ℂ} {a : ℂ} {L : List ℂ} (h : EqOn f g (za1 a L)) :
  zb1 f a L = zb1 g a L := by
 induction L generalizing a with
 | nil => rfl
 | cons b rest ih =>
  simp only [zb1]
  rw [zc18 (h.mono Set.subset_union_left), ih (h.mono Set.subset_union_right)]
lemma zb22 {f g : ℂ → ℂ} {a : ℂ} {L : List ℂ}
  (hf : ContinuousOn f (za1 a L)) (hg : ContinuousOn g (za1 a L)) :
  zb1 (fun w => f w - g w) a L = zb1 f a L - zb1 g a L := by
 induction L generalizing a with
 | nil => simp [zb1]
 | cons b rest ih =>
  simp only [zb1]
  rw [zd15 (hf.mono Set.subset_union_left) (hg.mono Set.subset_union_left),
   ih (hf.mono Set.subset_union_right) (hg.mono Set.subset_union_right)]
  ring
lemma ze16 (c : ℂ) (f : ℂ → ℂ) (a : ℂ) (L : List ℂ) :
  zb1 (fun w => c * f w) a L = c * zb1 f a L := by
 induction L generalizing a with
 | nil => simp [zb1]
 | cons b rest ih =>
  simp only [zb1, ze13, ih b, mul_add]
lemma zf13 {f : ℂ → ℂ} {a : ℂ} {L : List ℂ} {C : ℝ}
  (hf : ∀ z ∈ za1 a L, ‖f z‖ ≤ C) :
  ‖zb1 f a L‖ ≤ C * zc4 a L := by
 induction L generalizing a with
 | nil => simp [zb1, zc4]
 | cons b rest ih =>
  simp only [zb1, zc4, mul_add]
  have h1 := za12 fun z hz => hf z (Or.inl hz)
  have h2 := ih fun z hz => hf z (Or.inr hz)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)
lemma zf18 {a w : ℂ} {L : List ℂ} (hw : w ∉ za1 a L) :
  Complex.exp (zb1 (fun ζ => (ζ - w)⁻¹) a L) = (zf1 a L - w) / (a - w) := by
 induction L generalizing a with
 | nil =>
  have q4 : a - w ≠ 0 := sub_ne_zero.mpr (fun h => hw (by simp [za1, h]))
  simp [zb1, zf1, div_self q4]
 | cons b rest ih =>
  have v2 : w ∉ segment ℝ a b := fun h => hw (Or.inl h)
  have v3 : w ∉ za1 b rest := fun h => hw (Or.inr h)
  have w3 : b - w ≠ 0 := sub_ne_zero.mpr (fun h => v2 (h ▸ right_mem_segment ℝ a b))
  simp only [zb1, zf1, Complex.exp_add, zg19 v2, ih v3]
  field_simp [w3]
noncomputable def winding (a : ℂ) (L : List ℂ) (w : ℂ) : ℂ :=
 (2 * π * I : ℂ)⁻¹ * zb1 (fun ζ => (ζ - w)⁻¹) a L
lemma zc9 {a : ℂ} {L : List ℂ} (v2 : zf1 a L = a) {w : ℂ}
  (hw : w ∉ za1 a L) : ∃ n : ℤ, winding a L w = (n : ℂ) := by
 have v3 := zf18 hw
 rw [v2] at v3
 have q4 : a - w ≠ 0 := sub_ne_zero.mpr (fun h => hw (h ▸ ze11 a L))
 rw [div_self q4] at v3
 obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp v3
 refine ⟨n, ?_⟩
 have w3 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
 simp only [winding, hn]
 field_simp [w3]
lemma zc12 {f : ℂ → ℂ} {p q v2 : ℂ}
  (hf : ContinuousOn f (segment ℝ p q)) (w3 : v2 ∉ segment ℝ p q) :
  HasDerivAt (fun z => segInt (fun w => f w / (w - z)) p q)
   (segInt (fun w => f w / (w - v2) ^ 2) p q) v2 := by
 have q7 : IsOpen (segment ℝ p q)ᶜ := (zg12 p q).isClosed.isOpen_compl
 obtain ⟨r, hr, w5⟩ := Metric.isOpen_iff.mp q7 v2 w3
 obtain ⟨M, hM⟩ := (zg12 p q).exists_bound_of_continuousOn hf
 have q11 : 0 ≤ max M 0 := le_max_right _ _
 let C : ℝ := (max M 0 / ((r / 2) * r ^ 2)) * ‖q - p‖
 rw [hasDerivAt_iff_isLittleO]
 have w6 : ∀ z ∈ ball v2 (r / 2),
   ‖segInt (fun w => f w / (w - z)) p q - segInt (fun w => f w / (w - v2)) p q -
    (z - v2) * segInt (fun w => f w / (w - v2) ^ 2) p q‖ ≤ C * ‖z - v2‖ ^ 2 := by
  intro z hz
  have q5 : ContinuousOn (fun w => f w / (w - z)) (segment ℝ p q) := by
   refine hf.div (continuousOn_id.sub continuousOn_const) fun w hw h0 => ?_
   have q10 : w = z := sub_eq_zero.mp h0
   have : z ∈ ball v2 r := ball_subset_ball (by linarith) hz
   exact w5 this (q10 ▸ hw)
  have w4 : ContinuousOn (fun w => f w / (w - v2)) (segment ℝ p q) := by
   refine hf.div (continuousOn_id.sub continuousOn_const) fun w hw h0 => ?_
   exact w3 (sub_eq_zero.mp h0 ▸ hw)
  have v6 : ContinuousOn (fun w => (z - v2) * (f w / (w - v2) ^ 2)) (segment ℝ p q) := by
   refine continuousOn_const.mul (hf.div ((continuousOn_id.sub continuousOn_const).pow 2) ?_)
   intro w hw h0
   exact w3 (sub_eq_zero.mp (sq_eq_zero_iff.mp h0) ▸ hw)
  rw [← ze13, ← zd15 q5 w4, ← zd15 (q5.fun_sub w4) v6]
  have v9 : ∀ w ∈ segment ℝ p q,
    ‖f w / (w - z) - f w / (w - v2) - (z - v2) * (f w / (w - v2) ^ 2)‖ ≤
     (max M 0 / ((r / 2) * r ^ 2)) * ‖z - v2‖ ^ 2 := by
   intro w hw
   have v3 : r ≤ ‖w - v2‖ := by
    by_contra v7
    push Not at v7
    exact w5 (mem_ball.mpr (by simpa [dist_eq_norm] using v7)) hw
   have w9 : ‖z - v2‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hz
   have v4 : r / 2 ≤ ‖w - z‖ := by
    have w10 : ‖w - v2‖ ≤ ‖w - z‖ + ‖z - v2‖ := by
     simpa [sub_add_sub_cancel] using norm_add_le (w - z) (z - v2)
    linarith
   have v5 : w - v2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr v3)
   have q6 : w - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hr) v4)
   have w8 : f w / (w - z) - f w / (w - v2) - (z - v2) * (f w / (w - v2) ^ 2) =
     (z - v2) ^ 2 * f w / ((w - z) * (w - v2) ^ 2) := by
    field_simp [q6, v5]
    ring
   rw [w8, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
   have q8 : ‖z - v2‖ ^ 2 * ‖f w‖ ≤ ‖z - v2‖ ^ 2 * max M 0 :=
    mul_le_mul_of_nonneg_left ((hM w hw).trans (le_max_left _ _)) (sq_nonneg _)
   have q4 : 0 < (r / 2) * r ^ 2 := by positivity
   have w7 : (r / 2) * r ^ 2 ≤ ‖w - z‖ * ‖w - v2‖ ^ 2 := by
    refine mul_le_mul v4 ?_ (sq_nonneg r) (norm_nonneg _)
    exact pow_le_pow_left₀ hr.le v3 2
   calc
    ‖z - v2‖ ^ 2 * ‖f w‖ / (‖w - z‖ * ‖w - v2‖ ^ 2)
     ≤ ‖z - v2‖ ^ 2 * max M 0 / ((r / 2) * r ^ 2) :=
      div_le_div₀ (by positivity) q8 q4 w7
    _ = (max M 0 / ((r / 2) * r ^ 2)) * ‖z - v2‖ ^ 2 := by ring
  calc
   ‖segInt (fun w => f w / (w - z) - f w / (w - v2) - (z - v2) * (f w / (w - v2) ^ 2)) p q‖
    ≤ ((max M 0 / ((r / 2) * r ^ 2)) * ‖z - v2‖ ^ 2) * ‖q - p‖ :=
     za12 v9
   _ = C * ‖z - v2‖ ^ 2 := by ring
 rw [Asymptotics.isLittleO_iff]
 intro c hc
 let δ : ℝ := min (r / 2) (c / (C + 1))
 have v11 : 0 ≤ C := by positivity
 have v10 : 0 < δ := lt_min (half_pos hr) (by positivity)
 filter_upwards [ball_mem_nhds v2 v10] with z hz
 have q9 : z ∈ ball v2 (r / 2) := ball_subset_ball (min_le_left _ _) hz
 have v8 : ‖z - v2‖ < c / (C + 1) := by
  have := mem_ball.mp (ball_subset_ball (min_le_right _ _) hz)
  rwa [dist_eq_norm] at this
 have h1 := w6 z q9
 have h2 : C * ‖z - v2‖ ≤ c := by
  have v7 : C * ‖z - v2‖ ≤ (C + 1) * (c / (C + 1)) := by
   calc
    C * ‖z - v2‖ ≤ (C + 1) * ‖z - v2‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ (C + 1) * (c / (C + 1)) :=
      mul_le_mul_of_nonneg_left v8.le (by positivity)
  rwa [mul_div_cancel₀ _ (by positivity : C + 1 ≠ 0)] at v7
 calc
  ‖segInt (fun w => f w / (w - z)) p q - segInt (fun w => f w / (w - v2)) p q -
     (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (segInt (fun w => f w / (w - v2) ^ 2) p q)) (z - v2)‖
   = ‖segInt (fun w => f w / (w - z)) p q - segInt (fun w => f w / (w - v2)) p q -
     (z - v2) * segInt (fun w => f w / (w - v2) ^ 2) p q‖ := by simp [smul_eq_mul]
  _ ≤ C * ‖z - v2‖ ^ 2 := h1
  _ = (C * ‖z - v2‖) * ‖z - v2‖ := by ring
  _ ≤ c * ‖z - v2‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
lemma zd4 {f : ℂ → ℂ} {a : ℂ} {L : List ℂ}
  (hf : ContinuousOn f (za1 a L)) :
  DifferentiableOn ℂ (fun z => zb1 (fun w => f w / (w - z)) a L) (za1 a L)ᶜ := by
 induction L generalizing a with
 | nil =>
  simp [zb1, differentiableOn_const]
 | cons b rest ih =>
  have h1 : DifferentiableOn ℂ (fun z => segInt (fun w => f w / (w - z)) a b) (segment ℝ a b)ᶜ :=
   fun z hz => (zc12 (hf.mono Set.subset_union_left) hz).differentiableAt.differentiableWithinAt
  have h2 : DifferentiableOn ℂ (fun z => zb1 (fun w => f w / (w - z)) b rest) (za1 b rest)ᶜ :=
   ih (hf.mono Set.subset_union_right)
  have v3 : (za1 a (b :: rest))ᶜ ⊆ (segment ℝ a b)ᶜ := fun z hz h => hz (Or.inl h)
  have v2 : (za1 a (b :: rest))ᶜ ⊆ (za1 b rest)ᶜ := fun z hz h => hz (Or.inr h)
  exact (h1.mono v3).add (h2.mono v2)
lemma zb10 (a : ℂ) (L : List ℂ) : ContinuousOn (winding a L) (za1 a L)ᶜ := by
 have hd := zd4 (f := fun _ => (1 : ℂ)) (a := a) (L := L) continuousOn_const
 have v2 : EqOn (winding a L) (fun z => (2 * π * I : ℂ)⁻¹ * zb1 (fun w => 1 / (w - z)) a L)
   (za1 a L)ᶜ := by
  intro z _
  simp only [winding, one_div]
 exact (continuousOn_const.mul hd.continuousOn).congr v2
lemma zc5 {a : ℂ} {L : List ℂ} (v4 : zf1 a L = a) :
  ∃ R > 0, ∀ w, R < ‖w‖ → w ∉ za1 a L ∧ winding a L w = 0 := by
 obtain ⟨v2, w4⟩ := (ze3 a L).isBounded.subset_closedBall (0 : ℂ)
 let R : ℝ := max v2 0 + zc4 a L + 1
 have hR : 0 < R := by
  have := zg7 a L
  linarith [le_max_right v2 0]
 refine ⟨R, hR, fun w hw => ?_⟩
 have w3 : w ∉ za1 a L := by
  intro w5
  have q10 : ‖w‖ ≤ v2 := by simpa [mem_closedBall_zero_iff] using w4 w5
  have := zg7 a L
  linarith [le_max_left v2 0, le_max_right v2 0]
 refine ⟨w3, ?_⟩
 obtain ⟨n, hn⟩ := zc9 v4 w3
 have v3 : ‖winding a L w‖ < 1 := by
  have q8 : 1 < ‖w‖ - max v2 0 := by
   have := zg7 a L
   linarith
  have v7 : ∀ ζ ∈ za1 a L, ‖(ζ - w)⁻¹‖ ≤ (‖w‖ - max v2 0)⁻¹ := by
   intro ζ w8
   have q6 : ‖ζ‖ ≤ max v2 0 :=
    (by simpa [mem_closedBall_zero_iff] using w4 w8 : ‖ζ‖ ≤ v2).trans (le_max_left _ _)
   have v6 : ‖w‖ - max v2 0 ≤ ‖ζ - w‖ := by
    have h1 : ‖w‖ - ‖ζ‖ ≤ ‖w - ζ‖ := norm_sub_norm_le w ζ
    rw [norm_sub_rev] at h1
    linarith
   rw [norm_inv]
   exact inv_anti₀ (by linarith) v6
  have w7 := zf13 v7
  have v9 : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
  have q4 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
   simp [abs_of_pos Real.pi_pos]
  rw [winding, norm_mul, norm_inv, q4]
  have q5 : (‖w‖ - max v2 0)⁻¹ * zc4 a L < 1 := by
   rw [inv_mul_lt_iff₀ (by linarith)]
   linarith
  calc
   (2 * π)⁻¹ * ‖zb1 (fun ζ => (ζ - w)⁻¹) a L‖
    ≤ (2 * π)⁻¹ * ((‖w‖ - max v2 0)⁻¹ * zc4 a L) :=
     mul_le_mul_of_nonneg_left w7 (by positivity)
   _ < (2 * π)⁻¹ * 1 := mul_lt_mul_of_pos_left q5 (by positivity)
   _ ≤ 1 := by rw [mul_one]; exact inv_le_one_of_one_le₀ v9
 rw [hn] at v3 ⊢
 have v5 : |(n : ℝ)| < 1 := by simpa using v3
 have q7 : n = 0 := by
  have w9 : (n : ℝ) < 1 := (abs_lt.mp v5).2
  have w6 : (-1 : ℝ) < (n : ℝ) := (abs_lt.mp v5).1
  have q9 : n < 1 := by exact_mod_cast w9
  have v8 : -1 < n := by exact_mod_cast w6
  omega
 simp [q7]
def za5 (U : Set ℂ) : Prop :=
 ¬ ∃ K F : Set ℂ, IsCompact K ∧ K.Nonempty ∧ IsClosed F ∧ Disjoint K F ∧ Uᶜ = K ∪ F
lemma zd6 {U : Set ℂ} (w10 : IsOpen U)
  (v12 : za5 U) {a : ℂ} {L : List ℂ}
  (v3 : zf1 a L = a) (w9 : za1 a L ⊆ U) :
  ∀ w ∉ U, winding a L w = 0 := by
 let K : Set ℂ := {w ∈ Uᶜ | winding a L w ≠ 0}
 let F : Set ℂ := {w ∈ Uᶜ | winding a L w = 0}
 have v2 : Uᶜ ⊆ (za1 a L)ᶜ := Set.compl_subset_compl.mpr w9
 have q6 := zb10 a L
 have v5 : IsOpen (za1 a L)ᶜ := (ze3 a L).isClosed.isOpen_compl
 have q8 : K = Uᶜ ∩ {w ∈ (za1 a L)ᶜ | (1 / 2 : ℝ) ≤ ‖winding a L w‖} := by
  ext w
  simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  ·rintro ⟨w4, v7⟩
   refine ⟨w4, v2 w4, ?_⟩
   obtain ⟨n, hn⟩ := zc9 v3 (v2 w4)
   rw [hn] at v7 ⊢
   have v9 : n ≠ 0 := by intro h; exact v7 (by simp [h])
   have v11 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs v9
    exact_mod_cast this
   simpa using (by linarith : (1 / 2 : ℝ) ≤ |(n : ℝ)|)
  ·rintro ⟨w4, _, q10⟩
   refine ⟨w4, fun h0 => ?_⟩
   rw [h0, norm_zero] at q10
   norm_num at q10
 have v8 : F = Uᶜ ∩ {w ∈ (za1 a L)ᶜ | ‖winding a L w‖ ≤ (1 / 2 : ℝ)} := by
  ext w
  simp only [F, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  ·rintro ⟨w4, h0⟩
   refine ⟨w4, v2 w4, ?_⟩
   rw [h0, norm_zero]
   norm_num
  ·rintro ⟨w4, q11, v10⟩
   refine ⟨w4, ?_⟩
   obtain ⟨n, hn⟩ := zc9 v3 q11
   rw [hn] at v10 ⊢
   have w8 : |(n : ℝ)| ≤ 1 / 2 := by simpa using v10
   have v9 : n = 0 := by
    have v13 : (n : ℝ) < 1 := by linarith [(abs_le.mp w8).2]
    have q9 : (-1 : ℝ) < (n : ℝ) := by linarith [(abs_le.mp w8).1]
    have w12 : n < 1 := by exact_mod_cast v13
    have q12 : -1 < n := by exact_mod_cast q9
    omega
   simp [v9]
 have v4 : IsClosed F := by
  rw [v8]
  have q5 : IsOpen {w ∈ (za1 a L)ᶜ | (1 / 2 : ℝ) < ‖winding a L w‖} :=
   zc3 v5 (continuous_norm.comp_continuousOn q6) isOpen_Ioi
  have v6 : Uᶜ ∩ {w ∈ (za1 a L)ᶜ | ‖winding a L w‖ ≤ (1 / 2 : ℝ)} =
    Uᶜ ∩ {w ∈ (za1 a L)ᶜ | (1 / 2 : ℝ) < ‖winding a L w‖}ᶜ := by
   ext w
   simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt]
   constructor
   ·rintro ⟨h1, _, h3⟩; exact ⟨h1, fun _ => h3⟩
   ·rintro ⟨h1, h2⟩; exact ⟨h1, v2 h1, h2 (v2 h1)⟩
  rw [v6]
  exact w10.isClosed_compl.inter q5.isClosed_compl
 have q4 : IsClosed K := by
  rw [q8]
  have w5 : IsOpen {w ∈ (za1 a L)ᶜ | ‖winding a L w‖ < (1 / 2 : ℝ)} :=
   zc3 v5 (continuous_norm.comp_continuousOn q6) isOpen_Iio
  have v6 : Uᶜ ∩ {w ∈ (za1 a L)ᶜ | (1 / 2 : ℝ) ≤ ‖winding a L w‖} =
    Uᶜ ∩ {w ∈ (za1 a L)ᶜ | ‖winding a L w‖ < (1 / 2 : ℝ)}ᶜ := by
   ext w
   simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt]
   constructor
   ·rintro ⟨h1, _, h3⟩; exact ⟨h1, fun _ => h3⟩
   ·rintro ⟨h1, h2⟩; exact ⟨h1, v2 h1, h2 (v2 h1)⟩
  rw [v6]
  exact w10.isClosed_compl.inter w5.isClosed_compl
 obtain ⟨R, _, hR⟩ := zc5 v3
 have q7 : K ⊆ closedBall (0 : ℂ) R := by
  intro w ⟨_, v7⟩
  rw [mem_closedBall_zero_iff]
  by_contra q9
  push Not at q9
  exact v7 (hR w q9).2
 have w3 : IsCompact K := (isCompact_closedBall 0 R).of_isClosed_subset q4 q7
 have w7 : Disjoint K F := Set.disjoint_left.mpr fun w w11 q13 => w11.2 q13.2
 have w6 : Uᶜ = K ∪ F := by
  ext w
  simp only [K, F, Set.mem_union, Set.mem_ofPred_eq]
  by_cases h : winding a L w = 0 <;> simp [h]
 intro w w4
 by_contra v7
 exact v12 ⟨K, F, w3, ⟨w, w4, v7⟩, v4, w7, w6⟩
lemma zd28 {U : Set ℂ} (v2 : IsOpen U) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) :
  ContinuousOn (fun p : ℂ × ℂ => dslope F p.1 p.2) (U ×ˢ U) := by
 rintro ⟨a, b⟩ ⟨ha, hb⟩
 apply ContinuousAt.continuousWithinAt
 by_cases e : b = a
 ·subst e
  have st : HasStrictDerivAt F (deriv F b) b :=
   (hF.analyticAt (v2.mem_nhds hb)).hasStrictDerivAt
  have cd : ContinuousAt (deriv F) b :=
   (hF.deriv v2).continuousOn.continuousAt (v2.mem_nhds hb)
  change Tendsto _ _ (𝓝 (dslope F b b))
  rw [dslope_same, Metric.tendsto_nhds]
  intro ε v3
  have h1 := st.hasStrictFDerivAt.isLittleO.def (half_pos v3)
  simp only [ContinuousLinearMap.toSpanSingleton_apply] at h1
  have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (b, b), dist (deriv F p.1) (deriv F b) < ε :=
   (continuousAt_fst (p := (b, b))).eventually (Metric.tendsto_nhds.mp cd ε v3)
  filter_upwards [h1, h2] with p h1 h2
  by_cases e : p.2 = p.1
  ·rw [e, dslope_same]; exact h2
  ·have n : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm e)
   have n' : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr e
   have h3 : (F p.2 - F p.1) / (p.2 - p.1) - deriv F b =
     (F p.1 - F p.2 - (p.1 - p.2) • deriv F b) / (p.1 - p.2) := by
    rw [smul_eq_mul]; field_simp; ring
   rw [dslope_of_ne _ e, slope_def_field, dist_eq_norm, h3, norm_div,
    div_lt_iff₀ (norm_pos_iff.mpr n)]
   nlinarith [norm_pos_iff.mpr n]
 ·have h : (fun p : ℂ × ℂ => (F p.2 - F p.1) / (p.2 - p.1)) =ᶠ[𝓝 (a, b)]
    fun p : ℂ × ℂ => dslope F p.1 p.2 := by
   filter_upwards [(isOpen_ne_fun continuous_snd continuous_fst).mem_nhds
    (show ((a, b) : ℂ × ℂ).2 ≠ ((a, b) : ℂ × ℂ).1 from e)] with p hp
   rw [dslope_of_ne _ hp, slope_def_field]
  refine ContinuousAt.congr ?_ h
  have ca := (hF.differentiableAt (v2.mem_nhds ha)).continuousAt
  have cb := (hF.differentiableAt (v2.mem_nhds hb)).continuousAt
  exact ((cb.comp (f := Prod.snd) (x := (a, b)) continuousAt_snd).sub
   (ca.comp (f := Prod.fst) (x := (a, b)) continuousAt_fst)).div
   (continuousAt_snd.sub continuousAt_fst) (sub_ne_zero.mpr e)
lemma za27 {h : ℂ → ℝ → ℂ} {v2 : ℂ} {r : ℝ} (hr : 0 < r)
  (hc : ContinuousOn (fun p : ℂ × ℝ => h p.1 p.2) (closedBall v2 (2 * r) ×ˢ Icc 0 1))
  (hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ (fun z => h z t) (closedBall v2 (2 * r))) :
  DifferentiableAt ℂ (fun z => ∫ t in (0:ℝ)..1, h z t) v2 := by
 obtain ⟨M, hM⟩ := ((isCompact_closedBall v2 (2 * r)).prod isCompact_Icc).exists_bound_of_continuousOn hc
 have ct : ∀ z ∈ closedBall v2 (2 * r), ContinuousOn (h z) (Icc 0 1) := fun z hz =>
  hc.comp (f := fun t => (z, t)) (by fun_prop) (fun t ht => ⟨hz, ht⟩)
 have v3 : ∀ t ∈ uIoc (0:ℝ) 1, t ∈ Icc (0:ℝ) 1 := fun t ht => by
  rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
 have me : ∀ z ∈ closedBall v2 (2 * r),
   MeasureTheory.AEStronglyMeasurable (h z) (MeasureTheory.volume.restrict (uIoc (0:ℝ) 1)) := fun z hz => by
  rw [uIoc_of_le zero_le_one]
  exact ((ct z hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
 have dv : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ ball v2 (2 * r), HasDerivAt (fun z => h z t)
   (deriv (fun z => h z t) z) z := fun t ht z hz =>
  ((hd t ht).differentiableAt (mem_of_superset (isOpen_ball.mem_nhds hz)
   ball_subset_closedBall)).hasDerivAt
 have z0 : v2 ∈ ball v2 (2 * r) := mem_ball_self (by positivity)
 let u : ℕ → ℂ := fun n => v2 + ((r / (n + 1) : ℝ) : ℂ)
 have un : ∀ n, u n ≠ v2 := fun n e => by
  have : ((r / (n + 1) : ℝ) : ℂ) = 0 := by simpa [u] using e
  exact (by positivity : (r / ((n:ℝ) + 1)) ≠ 0) (Complex.ofReal_eq_zero.mp this)
 have ub : ∀ n, u n ∈ closedBall v2 (2 * r) := fun n => by
  rw [mem_closedBall, dist_eq_norm, show u n - v2 = ((r / (n + 1) : ℝ) : ℂ) by simp [u],
   Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (div_le_self hr.le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])).trans (by linarith)
 have ul : Tendsto u atTop (𝓝[≠] v2) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall un⟩
  have h1 : Tendsto (fun n : ℕ => r / ((n:ℝ) + 1)) atTop (𝓝 0) :=
   tendsto_const_div_atTop_nhds_zero_nat r |>.comp (tendsto_add_atTop_nat 1) |>.congr
    fun n => by simp
  simpa [u] using ((Complex.continuous_ofReal.tendsto 0).comp h1).const_add v2
 have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (F := h) (F' := fun z t => deriv (fun z => h z t) z) (x₀ := v2) (s := ball v2 r)
  (bound := fun _ => M / r) (a := 0) (b := 1) (μ := MeasureTheory.volume) (ball_mem_nhds v2 hr)
  (by filter_upwards [closedBall_mem_nhds v2 (by positivity : 0 < 2 * r)] with z hz using me z hz)
  ((ct v2 (ball_subset_closedBall z0)).intervalIntegrable_of_Icc zero_le_one)
  (aestronglyMeasurable_of_tendsto_ae atTop (f := fun n t => slope (fun z => h z t) v2 (u n))
   (fun n => by
    simp only [slope_def_field]
    exact ((me _ (ub n)).sub (me _ (ball_subset_closedBall z0))).mul_const _)
   ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun t ht =>
    (hasDerivAt_iff_tendsto_slope.mp (dv t (v3 t ht) v2 z0)).comp ul)))
  (.of_forall fun t ht z hz => by
   have cb : closedBall z r ⊆ closedBall v2 (2 * r) :=
    closedBall_subset_closedBall' (by linarith [mem_ball.mp hz])
   exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (((hd t (v3 t ht)).mono cb).diffContOnCl_ball subset_rfl)
    fun w hw => hM (w, t) ⟨cb (sphere_subset_closedBall hw), v3 t ht⟩)
  intervalIntegrable_const
  (.of_forall fun t ht z hz => dv t (v3 t ht) z (ball_subset_ball (by linarith) hz))
 exact key.2.differentiableAt
lemma zd9 {U : Set ℂ} (q4 : IsOpen U) {F : ℂ → ℂ}
  (hF : DifferentiableOn ℂ F U) {p q v2 : ℂ} (w3 : segment ℝ p q ⊆ U) (v3 : v2 ∈ U) :
  DifferentiableAt ℂ (fun z => segInt (fun w => dslope F z w) p q) v2 := by
 obtain ⟨R, hR, hs⟩ := Metric.isOpen_iff.mp q4 v2 v3
 have cb : closedBall v2 (2 * (R / 3)) ⊆ U :=
  (closedBall_subset_ball (by linarith)).trans hs
 have sg : ∀ t ∈ Icc (0:ℝ) 1, p + (t : ℂ) * (q - p) ∈ U := fun t ht =>
  w3 (zd3 p q ht)
 refine za27 (h := fun z t => dslope F z (p + (t : ℂ) * (q - p)) * (q - p))
  (by positivity : 0 < R / 3) ?_ ?_
 ·refine ContinuousOn.mul ?_ continuousOn_const
  exact (zd28 q4 hF).comp (f := fun x : ℂ × ℝ => (x.1, p + (x.2 : ℂ) * (q - p)))
   (by fun_prop) (fun x hx => ⟨cb hx.1, sg _ hx.2⟩)
 ·intro t ht
  refine DifferentiableOn.mul_const ?_ _
  have h1 : (fun z => dslope F z (p + (t : ℂ) * (q - p))) = dslope F (p + (t : ℂ) * (q - p)) := by
   funext z
   by_cases e : z = p + (t : ℂ) * (q - p)
   ·rw [e]
   ·rw [dslope_of_ne _ e, dslope_of_ne _ (Ne.symm e), slope_comm]
  rw [h1]
  exact ((Complex.differentiableOn_dslope (q4.mem_nhds (sg t ht))).mpr hF).mono cb
lemma ze8 {U : Set ℂ} (q4 : IsOpen U) {F : ℂ → ℂ}
  (hF : DifferentiableOn ℂ F U) {a v3 : ℂ} {L : List ℂ}
  (v2 : za1 a L ⊆ U) (w3 : v3 ∈ U) :
  DifferentiableAt ℂ (fun z => zb1 (fun w => dslope F z w) a L) v3 := by
 induction L generalizing a with
 | nil =>
  simp [zb1, differentiableAt_const]
 | cons b rest ih =>
  have h1 := zd9 q4 hF (Set.subset_union_left.trans v2) w3
  have h2 := ih (Set.subset_union_right.trans v2)
  exact h1.add h2
theorem zc14 {U : Set ℂ} (v15 : IsOpen U) {F : ℂ → ℂ}
  (hF : DifferentiableOn ℂ F U) {a : ℂ} {L : List ℂ}
  (q5 : zf1 a L = a) (v8 : za1 a L ⊆ U)
  (q13 : ∀ w ∉ U, winding a L w = 0) :
  zb1 F a L = 0 := by
 classical
 have v13 : ∀ (G : ℂ → ℂ), DifferentiableOn ℂ G U →
   ∀ z : ℂ, (if z ∈ U then zb1 (fun w => dslope G z w) a L
    else zb1 (fun w => G w / (w - z)) a L) = 0 := by
  intro G hG
  let h : ℂ → ℂ := fun z =>
   if z ∈ U then zb1 (fun w => dslope G z w) a L
   else zb1 (fun w => G w / (w - z)) a L
  let w4 : Set ℂ := {z ∈ (za1 a L)ᶜ | winding a L z = 0}
  have w5 : IsOpen w4 := by
   have w10 : IsOpen (za1 a L)ᶜ := (ze3 a L).isClosed.isOpen_compl
   have hc : ContinuousOn (fun w => ‖winding a L w‖) (za1 a L)ᶜ :=
    continuous_norm.comp_continuousOn (zb10 a L)
   have v19 : w4 = {z ∈ (za1 a L)ᶜ | ‖winding a L z‖ < (1 / 2 : ℝ)} := by
    ext z
    simp only [w4, Set.mem_ofPred_eq]
    constructor
    ·rintro ⟨q10, h0⟩
     refine ⟨q10, ?_⟩
     rw [h0, norm_zero]
     norm_num
    ·rintro ⟨q10, w15⟩
     refine ⟨q10, ?_⟩
     obtain ⟨n, hn⟩ := zc9 q5 q10
     rw [hn] at w15 ⊢
     have q12 : |(n : ℝ)| < 1 / 2 := by simpa using w15
     have w17 : n = 0 := by
      have v14 : (n : ℝ) < 1 := by linarith [(abs_lt.mp q12).2]
      have w13 : (-1 : ℝ) < (n : ℝ) := by linarith [(abs_lt.mp q12).1]
      have w20 : n < 1 := by exact_mod_cast v14
      have v20 : -1 < n := by exact_mod_cast w13
      omega
     simp [w17]
   rw [v19]
   exact zc3 w10 hc isOpen_Iio
  have v3 : ∀ z ∈ w4, h z = zb1 (fun w => G w / (w - z)) a L := by
   intro z ⟨q10, hzW⟩
   by_cases hzU : z ∈ U
   ·simp only [h, hzU, ↓reduceIte]
    have w3 : zb1 (fun w => dslope G z w) a L =
      zb1 (fun w => G w / (w - z) - G z * (w - z)⁻¹) a L := by
     refine zb12 fun w hw => ?_
     have v7 : w ≠ z := fun w8 => q10 (w8 ▸ hw)
     rw [dslope_of_ne _ v7, slope_def_field]
     ring
    have q17 : ContinuousOn (fun w => G w / (w - z)) (za1 a L) := by
     refine (hG.continuousOn.mono v8).div (continuousOn_id.sub continuousOn_const) ?_
     intro w hw h0
     have w14 : w = z := sub_eq_zero.mp h0
     exact q10 (w14 ▸ hw)
    have q21 : ContinuousOn (fun w => G z * (w - z)⁻¹) (za1 a L) := by
     refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ ?_)
     intro w hw h0
     have w14 : w = z := sub_eq_zero.mp h0
     exact q10 (w14 ▸ hw)
    rw [w3, zb22 q17 q21, ze16]
    have q15 : zb1 (fun w => (w - z)⁻¹) a L = 0 := by
     have v21 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
     have := congrArg ((2 * π * I : ℂ) * ·) hzW
     simpa [winding, mul_inv_cancel_left₀ v21] using this
    rw [q15, mul_zero, sub_zero]
   ·simp only [h, hzU, ↓reduceIte]
  have q9 : Differentiable ℂ h := by
   intro z
   by_cases hzU : z ∈ U
   ·have w8 : h =ᶠ[𝓝 z] fun ζ => zb1 (fun w => dslope G ζ w) a L := by
     filter_upwards [v15.mem_nhds hzU] with ζ hζ
     simp [h, hζ]
    exact (ze8 v15 hG v8 hzU).congr_of_eventuallyEq w8
   ·have v9 : z ∈ w4 := ⟨fun hc => hzU (v8 hc), q13 z hzU⟩
    have w8 : h =ᶠ[𝓝 z] fun ζ => zb1 (fun w => G w / (w - ζ)) a L := by
     filter_upwards [w5.mem_nhds v9] with ζ hζ
     exact v3 ζ hζ
    have hd := (zd4 (hG.continuousOn.mono v8)).differentiableAt
     (((ze3 a L).isClosed.isOpen_compl).mem_nhds v9.1)
    exact hd.congr_of_eventuallyEq w8
  have v6 : Tendsto h (cocompact ℂ) (𝓝 0) := by
   obtain ⟨w9, w11, w12⟩ := zc5 q5
   obtain ⟨q4, v12⟩ := (ze3 a L).isBounded.subset_closedBall (0 : ℂ)
   obtain ⟨v18, q14⟩ := (ze3 a L).exists_bound_of_continuousOn
    (hG.continuousOn.mono v8)
   let v10 : ℝ := max v18 0
   rw [Metric.tendsto_nhds]
   intro ε w19
   let q8 : ℝ := max w9 (max q4 0 + (v10 * zc4 a L) / ε + 1)
   have w7 : (closedBall (0 : ℂ) q8)ᶜ ∈ cocompact ℂ :=
    mem_cocompact.mpr ⟨closedBall 0 q8, isCompact_closedBall 0 q8, subset_rfl⟩
   filter_upwards [w7] with z hz
   rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
   have v11 : w9 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hz
   have v9 : z ∈ w4 := w12 z v11
   rw [v3 z v9, dist_zero_right]
   have q6 : 0 < ‖z‖ - max q4 0 := by
    have w16 := le_max_right w9 (max q4 0 + (v10 * zc4 a L) / ε + 1)
    have v16 := zg7 a L
    have : 0 ≤ (v10 * zc4 a L) / ε := by positivity
    linarith
   have q18 : ∀ w ∈ za1 a L, ‖G w / (w - z)‖ ≤ v10 / (‖z‖ - max q4 0) := by
    intro w hw
    have w21 : ‖w‖ ≤ max q4 0 :=
     (by simpa [mem_closedBall_zero_iff] using v12 hw : ‖w‖ ≤ q4).trans (le_max_left _ _)
    have q16 : ‖z‖ - max q4 0 ≤ ‖w - z‖ := by
     have h1 : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
     rw [norm_sub_rev] at h1
     linarith
    rw [norm_div]
    exact div_le_div₀ (le_max_right _ _) ((q14 w hw).trans (le_max_left _ _)) q6 q16
   have w18 := zf13 q18
   calc
    ‖zb1 (fun w => G w / (w - z)) a L‖
     ≤ (v10 / (‖z‖ - max q4 0)) * zc4 a L := w18
    _ = (v10 * zc4 a L) / (‖z‖ - max q4 0) := by ring
    _ < ε := by
     rw [div_lt_iff₀ q6]
     have w16 := le_max_right w9 (max q4 0 + (v10 * zc4 a L) / ε + 1)
     have v17 : (v10 * zc4 a L) / ε < ‖z‖ - max q4 0 := by linarith
     have := (div_lt_iff₀ w19).mp v17
     linarith
  intro z
  exact q9.apply_eq_of_tendsto_cocompact z v6
 obtain ⟨R, hR, w6⟩ := zc5 q5
 let v2 : ℂ := ((R + 1 : ℝ) : ℂ)
 have v5 : R < ‖v2‖ := by
  simp only [v2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R + 1)]
  linarith
 have v4 : v2 ∉ za1 a L := (w6 v2 v5).1
 have q11 : winding a L v2 = 0 := (w6 v2 v5).2
 let G : ℂ → ℂ := fun w => (w - v2) * F w
 have q19 : DifferentiableOn ℂ G U := ((differentiable_id.sub_const v2).differentiableOn).mul hF
 have q7 := v13 G q19 v2
 by_cases hz₁U : v2 ∈ U
 ·simp only [hz₁U, ↓reduceIte] at q7
  have w3 : zb1 (fun w => dslope G v2 w) a L = zb1 F a L := by
   refine zb12 fun w hw => ?_
   have v7 : w ≠ v2 := fun w8 => v4 (w8 ▸ hw)
   have q20 : G v2 = 0 := by simp [G]
   rw [dslope_of_ne _ v7, slope_def_field, q20, sub_zero]
   simp only [G]
   exact mul_div_cancel_left₀ (F w) (sub_ne_zero.mpr v7)
  rwa [w3] at q7
 ·simp only [hz₁U, ↓reduceIte] at q7
  have w3 : zb1 (fun w => G w / (w - v2)) a L = zb1 F a L := by
   refine zb12 fun w hw => ?_
   have v7 : w ≠ v2 := fun w8 => v4 (w8 ▸ hw)
   simp only [G]
   exact mul_div_cancel_left₀ (F w) (sub_ne_zero.mpr v7)
  rwa [w3] at q7
lemma ze6 {U : Set ℂ} (w6 : IsOpen U) (v5 : IsPreconnected U)
  {v2 z : ℂ} (w3 : v2 ∈ U) (hz : z ∈ U) :
  ∃ L : List ℂ, zf1 v2 L = z ∧ za1 v2 L ⊆ U := by
 let S : Set ℂ := {w ∈ U | ∃ L : List ℂ, zf1 v2 L = w ∧ za1 v2 L ⊆ U}
 let T : Set ℂ := {w ∈ U | ¬ ∃ L : List ℂ, zf1 v2 L = w ∧ za1 v2 L ⊆ U}
 have w4 : IsOpen S := by
  rw [Metric.isOpen_iff]
  intro w ⟨hwU, L, v4, q4⟩
  obtain ⟨r, hr, v3⟩ := Metric.isOpen_iff.mp w6 w hwU
  refine ⟨r, hr, fun x hx => ⟨v3 hx, L ++ [x], ?_, ?_⟩⟩
  ·simp [zb5, zf1]
  ·rw [za8, v4]
   refine Set.union_subset q4 ?_
   simp only [za1, Set.union_subset_iff, Set.singleton_subset_iff]
   refine ⟨?_, v3 hx⟩
   exact ((convex_ball w r).segment_subset (mem_ball_self hr) hx).trans v3
 have q5 : IsOpen T := by
  rw [Metric.isOpen_iff]
  intro w ⟨hwU, hno⟩
  obtain ⟨r, hr, v3⟩ := Metric.isOpen_iff.mp w6 w hwU
  refine ⟨r, hr, fun x hx => ⟨v3 hx, ?_⟩⟩
  rintro ⟨L, v4, q4⟩
  apply hno
  refine ⟨L ++ [w], ?_, ?_⟩
  ·simp [zb5, zf1]
  ·rw [za8, v4]
   refine Set.union_subset q4 ?_
   simp only [za1, Set.union_subset_iff, Set.singleton_subset_iff]
   refine ⟨?_, hwU⟩
   exact ((convex_ball w r).segment_subset hx (mem_ball_self hr)).trans v3
 have w5 : U ⊆ S ∪ T := fun w hw => by
  by_cases h : ∃ L : List ℂ, zf1 v2 L = w ∧ za1 v2 L ⊆ U
  ·exact Or.inl ⟨hw, h⟩
  ·exact Or.inr ⟨hw, h⟩
 have v6 : (U ∩ S).Nonempty := ⟨v2, w3, w3, [], rfl, by simpa [za1] using w3⟩
 by_contra hno
 have q6 : (U ∩ T).Nonempty := ⟨z, hz, hz, hno⟩
 obtain ⟨w, _, v7, q7⟩ := v5 S T w4 q5 w5 v6 q6
 exact q7.2 v7.2
lemma zb7 {U : Set ℂ} (v10 : IsOpen U) (w5 : IsConnected U)
  {F : ℂ → ℂ} (hF : ContinuousOn F U)
  (w10 : ∀ a L, zf1 a L = a → za1 a L ⊆ U → zb1 F a L = 0) :
  ∃ P : ℂ → ℂ, ∀ z ∈ U, HasDerivAt P (F z) z := by
 obtain ⟨v3, w7⟩ := w5.nonempty
 classical
 let q4 : ∀ z, z ∈ U → List ℂ := fun z hz =>
  (ze6 v10 w5.isPreconnected w7 hz).choose
 have q5 : ∀ z (hz : z ∈ U), zf1 v3 (q4 z hz) = z := fun z hz =>
  (ze6 v10 w5.isPreconnected w7 hz).choose_spec.1
 have w4 : ∀ z (hz : z ∈ U), za1 v3 (q4 z hz) ⊆ U := fun z hz =>
  (ze6 v10 w5.isPreconnected w7 hz).choose_spec.2
 let P : ℂ → ℂ := fun z => if hz : z ∈ U then zb1 F v3 (q4 z hz) else 0
 refine ⟨P, fun z hz => ?_⟩
 obtain ⟨r, hr, v8⟩ := Metric.isOpen_iff.mp v10 z hz
 have q7 : ∀ w ∈ ball z r, P w - P z = segInt F z w := by
  intro w hw
  have w9 : w ∈ U := v8 hw
  simp only [P, w9, hz, ↓reduceDIte]
  let q11 := q4 z hz
  let q9 := q4 w w9
  let v4 := q11 ++ [w] ++ zb9 v3 q9
  have v5 : zf1 v3 q11 = z := q5 z hz
  have v2 : zf1 v3 q9 = w := q5 w w9
  have w3 : segment ℝ z w ⊆ U :=
   ((convex_ball z r).segment_subset (mem_ball_self hr) hw).trans v8
  have w6 : zf1 v3 v4 = v3 := by
   simp [v4, zb5, zf1, ← v2, zg8]
  have v6 : za1 v3 v4 ⊆ U := by
   simp only [v4, za8, zb5, v5, zf1]
   refine Set.union_subset (Set.union_subset (w4 z hz) ?_) ?_
   ·simp only [za1, Set.union_subset_iff, Set.singleton_subset_iff]
    exact ⟨w3, w9⟩
   ·rw [← v2, zf17]
    exact w4 w w9
  have h0 := w10 v3 v4 w6 v6
  simp only [v4, ze14, zb5, v5, zf1, zb1, add_zero] at h0
  have w11 : zb1 F w (zb9 v3 q9) = -zb1 F v3 q9 := by
   rw [← v2, zg17]
  rw [w11] at h0
  linear_combination -h0
 rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
 intro c hc
 have w8 : ContinuousAt F z := hF.continuousAt (v10.mem_nhds hz)
 obtain ⟨δ, v12, q8⟩ := Metric.continuousAt_iff.mp w8 c hc
 filter_upwards [ball_mem_nhds z (lt_min hr v12)] with w hw
 have q12 : w ∈ ball z r := ball_subset_ball (min_le_left _ _) hw
 have v11 : dist w z < δ := mem_ball.mp (ball_subset_ball (min_le_right _ _) hw)
 have q6 : segInt (fun _ => F z) z w = (w - z) * F z := by
  simp [segInt, mul_comm]
 have v9 : P w - P z - (w - z) • F z = segInt (fun ζ => F ζ - F z) z w := by
  rw [q7 w q12, smul_eq_mul, ← q6]
  have w3 : segment ℝ z w ⊆ U :=
   ((convex_ball z r).segment_subset (mem_ball_self hr) q12).trans v8
  exact (zd15 (hF.mono w3) continuousOn_const).symm
 rw [v9]
 have w12 : ∀ ζ ∈ segment ℝ z w, ‖F ζ - F z‖ ≤ c := by
  intro ζ q13
  have v7 : dist ζ z < δ := by
   have q10 : ζ ∈ ball z δ :=
    (convex_ball z δ).segment_subset (mem_ball_self v12) (mem_ball.mpr v11) q13
   exact mem_ball.mp q10
  have v13 : ‖F ζ - F z‖ < c := by simpa [dist_eq_norm] using q8 v7
  exact v13.le
 exact za12 w12
theorem zf2 {U : Set ℂ} (v5 : IsOpen U)
  (v3 : IsConnected U) (w10 : za5 U)
  {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (v4 : ∀ z ∈ U, g z ≠ 0) :
  ∃ s : ℂ → ℂ, DifferentiableOn ℂ s U ∧ ∀ z ∈ U, s z ^ 2 = g z := by
 let F : ℂ → ℂ := fun z => deriv g z / g z
 have q9 : DifferentiableOn ℂ F U := (hg.deriv v5).div hg v4
 obtain ⟨P, hP⟩ := zb7 v5 v3 q9.continuousOn
  (fun a L w8 q7 => zc14 v5 q9 w8 q7
   (zd6 v5 w10 w8 q7))
 let h : ℂ → ℂ := fun z => g z * Complex.exp (-P z)
 have q4 : ∀ z ∈ U, HasDerivAt h 0 z := by
  intro z hz
  have h1 : HasDerivAt g (deriv g z) z := (hg.differentiableAt (v5.mem_nhds hz)).hasDerivAt
  have h2 : HasDerivAt (fun w => Complex.exp (-P w)) (Complex.exp (-P z) * (-F z)) z :=
   (hP z hz).neg.cexp
  have v6 := h1.fun_mul h2
  have h0 : deriv g z * Complex.exp (-P z) + g z * (Complex.exp (-P z) * (-F z)) = 0 := by
   have q10 : g z ≠ 0 := v4 z hz
   simp only [F]
   field_simp [q10]
   ring
  rwa [h0] at v6
 have w4 : ∃ c : ℂ, ∀ z ∈ U, h z = c := by
  obtain ⟨v2, w3⟩ := v3.nonempty
  refine ⟨h v2, fun z hz => ?_⟩
  have v10 : DifferentiableOn ℂ h U := fun w hw =>
   (q4 w hw).differentiableAt.differentiableWithinAt
  have v9 : AnalyticOnNhd ℂ h U := v10.analyticOnNhd v5
  obtain ⟨r, hr, w6⟩ := Metric.isOpen_iff.mp v5 v2 w3
  have w7 : ∀ᶠ w in 𝓝 v2, h w = h v2 := by
   filter_upwards [ball_mem_nhds v2 hr] with w hw
   have q8 : segment ℝ v2 w ⊆ U :=
    ((convex_ball v2 r).segment_subset (mem_ball_self hr) hw).trans w6
   have q5 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
     HasDerivAt (fun τ : ℝ => h (v2 + (τ : ℂ) * (w - v2))) 0 t := by
    intro t ht
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have w9 : HasDerivAt (fun τ : ℝ => v2 + (τ : ℂ) * (w - v2)) (w - v2) t := by
     have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
     simpa using (h1.mul_const (w - v2)).const_add v2
    have q6 := za10 (γ := fun τ : ℝ => v2 + (τ : ℂ) * (w - v2))
     (q4 _ (q8 (zd3 v2 w ht))) w9
    simpa using q6
   have w5 := intervalIntegral.integral_eq_sub_of_hasDerivAt q5 intervalIntegrable_const
   simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_mul, add_sub_cancel,
    Complex.ofReal_zero, zero_mul, add_zero] at w5
   exact sub_eq_zero.mp w5.symm
  exact v9.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const v3.isPreconnected
   w3 w7 hz
 obtain ⟨c, hc⟩ := w4
 obtain ⟨v2, w3⟩ := v3.nonempty
 have v7 : c ≠ 0 := by
  rw [← hc v2 w3]
  exact mul_ne_zero (v4 v2 w3) (Complex.exp_ne_zero _)
 let α : ℂ := Complex.exp (Complex.log c / 2)
 have v8 : α ^ 2 = c := by
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0), Complex.exp_log v7]
 let s : ℂ → ℂ := fun z => α * Complex.exp (P z / 2)
 refine ⟨s, ?_, fun z hz => ?_⟩
 ·intro z hz
  exact ((((hP z hz).div_const 2).cexp).const_mul α).differentiableAt.differentiableWithinAt
 ·calc
  s z ^ 2 = α ^ 2 * (Complex.exp (P z / 2)) ^ 2 := by simp only [s, mul_pow]
   _ = c * Complex.exp (P z) := by
     rw [v8, ← Complex.exp_nat_mul]
     congr 1
     push_cast
     ring
   _ = (g z * Complex.exp (-P z)) * Complex.exp (P z) := by rw [← hc z hz]
   _ = g z := by
     rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
theorem zd5 {U : Set ℂ} (w11 : IsOpen U) (q14 : IsConnected U)
  (w23 : U ≠ Set.univ)
  (q8 : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U → (∀ z ∈ U, g z ≠ 0) →
   ∃ s : ℂ → ℂ, DifferentiableOn ℂ s U ∧ ∀ z ∈ U, s z ^ 2 = g z) :
  ∃ (φ ψ : ℂ → ℂ),
   DifferentiableOn ℂ φ (ball 0 1) ∧
   DifferentiableOn ℂ ψ U ∧
   MapsTo φ (ball 0 1) U ∧
   MapsTo ψ U (ball 0 1) ∧
   LeftInvOn ψ φ (ball 0 1) ∧
   RightInvOn ψ φ U ∧
   InjOn φ (ball 0 1) ∧
   φ '' ball 0 1 = U := by
 obtain ⟨v2, v3⟩ := q14.nonempty
 let ℱ : Set (ℂ → ℂ) :=
  {f | DifferentiableOn ℂ f U ∧ MapsTo f U (ball 0 1) ∧ InjOn f U ∧ f v2 = 0}
 have hℱ_nonempty : ∃ f ∈ ℱ, deriv f v2 ≠ 0 := by
  rw [ne_univ_iff_exists_notMem] at w23
  obtain ⟨a, v37⟩ := w23
  obtain ⟨s, q26, w16⟩ := q8 (fun z => z - a)
   ((differentiable_id.sub_const a).differentiableOn)
   (fun z hz => sub_ne_zero.mpr (fun q18 => v37 (q18 ▸ hz)))
  have v19 : ∀ z ∈ U, s z ≠ 0 := fun z hz h0 =>
   v37 (sub_eq_zero.mp (by rw [← w16 z hz, h0]; norm_num) ▸ hz)
  have q13 : InjOn s U := by
   intro q11 v7 v11 w7 q18
   have h1 : q11 - a = v11 - a := by rw [← w16 q11 v7, ← w16 v11 w7, q18]
   exact sub_left_inj.mp h1
  have v14 : HasStrictDerivAt s (2 * s v2)⁻¹ v2 := by
   have q34 : ∀ᶠ w in 𝓝 v2, s w ^ 2 + a = w := by
    filter_upwards [w11.mem_nhds v3] with w hw
    rw [w16 w hw]; ring
   have q35 : HasStrictDerivAt (fun w : ℂ => w ^ 2 + a) (2 * s v2) (s v2) := by
    simpa using (hasStrictDerivAt_pow 2 (s v2)).add_const a
   exact HasStrictDerivAt.of_local_left_inverse
    (q26.continuousOn.continuousAt (w11.mem_nhds v3))
    q35 (mul_ne_zero two_ne_zero (v19 v2 v3)) q34
  have q10 : ¬ Dense (s '' U) := by
   simp only [Dense, not_forall, mem_closure_iff_frequently, not_frequently]
   refine ⟨-s v2, ?_⟩
   have v34 : s '' U ∈ 𝓝 (s v2) := by
    rw [← v14.map_nhds_eq (inv_ne_zero (mul_ne_zero two_ne_zero (v19 v2 v3)))]
    exact Filter.image_mem_map (w11.mem_nhds v3)
   rw [nhds_neg, eventually_neg]
   filter_upwards [v34]
   rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
   have v26 : u = v := by
    have h1 : u - a = v - a := by rw [← w16 u hu, ← w16 v hv, huv, neg_sq]
    exact sub_left_inj.mp h1
   subst v26
   exact v19 u hu (by linear_combination huv / 2)
  obtain ⟨x, ε, v17, v30⟩ : ∃ (x : ℂ) (ε : ℝ), 0 < ε ∧ ∀ u ∈ U, ε < dist (s u) x := by
   simpa [Dense, mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall] using q10
  have w31 : ∀ z ∈ U, s z - x ≠ 0 := fun z hz h0 => by
   have := v30 z hz
   rw [dist_eq_norm, h0, norm_zero] at this
   linarith
  let v16 : ℂ → ℂ := fun z => (ε : ℂ) / (s z - x)
  have w25 : DifferentiableOn ℂ v16 U :=
   (differentiableOn_const _).div (q26.sub_const x) w31
  have q5 : MapsTo v16 U (ball 0 1) := by
   intro z hz
   rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg v17.le,
    div_lt_one (norm_pos_iff.mpr (w31 z hz))]
   simpa [dist_eq_norm] using v30 z hz
  have q16 : InjOn v16 U := by
   intro q11 v7 v11 w7 q18
   have w33 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr v17.ne'
   have h1 : s q11 - x = s v11 - x := by
    have h := congrArg (· * ((s q11 - x) * (s v11 - x))) q18
    dsimp only [v16] at h
    field_simp [w31 q11 v7, w31 v11 w7, w33] at h
    exact h.symm
   exact q13 v7 w7 (sub_left_inj.mp h1)
  let w28 : ℂ := v16 v2
  have q17 : ‖w28‖ < 1 := mem_ball_zero_iff.mp (q5 v3)
  let w9 : ℂ → ℂ := fun z => mobius w28 (v16 z)
  have q19 : DifferentiableOn ℂ w9 U :=
   (ze5 q17).comp w25 q5
  have v12 : MapsTo w9 U (ball 0 1) := (mobius_mapsTo_ball q17).comp q5
  have v8 : InjOn w9 U := (zd14 q17).comp q16 q5
  have v22 : w9 v2 = 0 := zb19
  exact ⟨w9, ⟨q19, v12, v8, v22⟩, zf8 w11 q19 v8 v3⟩
 let S : Set ℝ := {t | ∃ f ∈ ℱ, ‖deriv f v2‖ = t}
 obtain ⟨w9, q24, w14⟩ := hℱ_nonempty
 have v10 : S.Nonempty := ⟨‖deriv w9 v2‖, w9, q24, rfl⟩
 obtain ⟨w26, q30, w8⟩ := Metric.isOpen_iff.mp w11 v2 v3
 have w12 : BddAbove S := by
  refine ⟨1 / w26, ?_⟩
  rintro t ⟨f, ⟨hfd, hfmaps, _, hf0⟩, rfl⟩
  have w19 : MapsTo f (ball v2 w26) (closedBall (f v2) 1) := by
   intro z hz
   rw [hf0, mem_closedBall_zero_iff]
   exact (mem_ball_zero_iff.mp (hfmaps (w8 hz))).le
  exact Complex.norm_deriv_le_div_of_mapsTo_ball (hfd.mono w8) w19 q30
 let M : ℝ := sSup S
 have v36 : 0 < M :=
  lt_of_lt_of_le (norm_pos_iff.mpr w14) (le_csSup w12 ⟨w9, q24, rfl⟩)
 have q23 : ∀ n : ℕ, ∃ f ∈ ℱ, M - 1 / ((n : ℝ) + 1) < ‖deriv f v2‖ := by
  intro n
  have q37 : M - 1 / ((n : ℝ) + 1) < M := by
   have : 0 < 1 / ((n : ℝ) + 1) := by positivity
   linarith
  obtain ⟨t, ⟨f, hf, rfl⟩, ht⟩ := exists_lt_of_lt_csSup v10 q37
  exact ⟨f, hf, ht⟩
 choose F hF_mem hF_gt using q23
 have v28 : ∀ n, ‖deriv (F n) v2‖ ≤ M := fun n =>
  le_csSup w12 ⟨F n, hF_mem n, rfl⟩
 have w13 : Tendsto (fun n => ‖deriv (F n) v2‖) atTop (𝓝 M) := by
  rw [Metric.tendsto_atTop]
  intro ε v30
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (v28 n)), neg_sub]
  have h1 : 1 / ((n : ℝ) + 1) < ε := by
   rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
   have q38 : 1 / ε < (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
   have := (div_lt_iff₀ v30).mp q38
   linarith
  linarith [hF_gt n]
 obtain ⟨σ, ψ, w17, q20, q6⟩ := ze15 w11 (M := 1)
  (fun n => (hF_mem n).1)
  (fun n z hz => (mem_ball_zero_iff.mp ((hF_mem n).2.1 hz)).le)
 have v24 : ψ v2 = 0 := by
  have v41 : Tendsto (fun n => F (σ n) v2) atTop (𝓝 (ψ v2)) := q6.tendsto_at v3
  have v38 : Tendsto (fun n => F (σ n) v2) atTop (𝓝 0) := by
   simp_rw [(hF_mem _).2.2.2]
   exact tendsto_const_nhds
  exact tendsto_nhds_unique v41 v38
 have v5 : ‖deriv ψ v2‖ = M := by
  have q22 : Tendsto (fun n => deriv (F (σ n)) v2) atTop (𝓝 (deriv ψ v2)) :=
   (q6.deriv (Eventually.of_forall fun n => (hF_mem (σ n)).1) w11).tendsto_at v3
  have q40 : Tendsto (fun n => ‖deriv (F (σ n)) v2‖) atTop (𝓝 ‖deriv ψ v2‖) :=
   q22.norm
  have w41 : Tendsto (fun n => ‖deriv (F (σ n)) v2‖) atTop (𝓝 M) :=
   w13.comp w17.tendsto_atTop
  exact tendsto_nhds_unique q40 w41
 have w5 : ¬ ∃ c, ∀ z ∈ U, ψ z = c := by
  rintro ⟨c, hc⟩
  have q18 : ψ =ᶠ[𝓝 v2] fun _ => c := by
   filter_upwards [w11.mem_nhds v3] with z hz
   exact hc z hz
  have w40 : deriv ψ v2 = 0 := by
   rw [q18.deriv_eq, deriv_const]
  rw [w40, norm_zero] at v5
  linarith
 have v9 : InjOn ψ U :=
  (zb14 w11 q14.isPreconnected
   (fun n => (hF_mem (σ n)).1) (fun n => (hF_mem (σ n)).2.2.1) q6).resolve_left
   w5
 have v6 : ∀ z ∈ U, ‖ψ z‖ ≤ 1 := by
  intro z hz
  have ht : Tendsto (fun n => ‖F (σ n) z‖) atTop (𝓝 ‖ψ z‖) := (q6.tendsto_at hz).norm
  exact le_of_tendsto ht (Eventually.of_forall fun n =>
   (mem_ball_zero_iff.mp ((hF_mem (σ n)).2.1 hz)).le)
 have v4 : MapsTo ψ U (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_ne (v6 z hz) fun v27 => ?_
  have w24 : AnalyticOnNhd ℂ ψ U := q20.analyticOnNhd w11
  have w15 : IsOpen (ψ '' U) :=
   (w24.is_constant_or_isOpen q14.isPreconnected).resolve_left w5 U subset_rfl w11
  obtain ⟨δ, q42, v21⟩ := Metric.isOpen_iff.mp w15 (ψ z) ⟨z, hz, rfl⟩
  let w : ℂ := ((1 + δ / 2 : ℝ) : ℂ) * ψ z
  have q21 : dist w (ψ z) < δ := by
   rw [dist_eq_norm]
   have q36 : w - ψ z = ((δ / 2 : ℝ) : ℂ) * ψ z := by dsimp only [w]; push_cast; ring
   rw [q36, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), v27, mul_one]
   linarith
  obtain ⟨u, v40, w29⟩ := v21 (mem_ball.mpr q21)
  have v31 : ‖ψ u‖ = 1 + δ / 2 := by
   rw [w29, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), v27, mul_one]
  linarith [v6 u v40]
 have q7 : ψ '' U = ball 0 1 := by
  apply Set.Subset.antisymm v4.image_subset
  intro α q41
  by_contra hα_not_img
  have w4 : ‖α‖ < 1 := mem_ball_zero_iff.mp q41
  let g : ℂ → ℂ := fun z => mobius α (ψ z)
  have w38 : DifferentiableOn ℂ g U := (ze5 w4).comp q20 v4
  have w20 : MapsTo g U (ball 0 1) := (mobius_mapsTo_ball w4).comp v4
  have q25 : InjOn g U := (zd14 w4).comp v9 v4
  have q28 : ∀ z ∈ U, g z ≠ 0 := by
   intro z hz h0
   have v29 : 1 - conj α * ψ z ≠ 0 :=
    mobius_denom_ne_zero w4 (mem_ball_zero_iff.mp (v4 hz))
   have q29 : ψ z - α = 0 := (div_eq_zero_iff.mp h0).resolve_right v29
   exact hα_not_img ⟨z, hz, sub_eq_zero.mp q29⟩
  obtain ⟨s, q26, w16⟩ := q8 g w38 q28
  have w6 : MapsTo s U (ball 0 1) := by
   intro z hz
   rw [mem_ball_zero_iff]
   have q37 : ‖s z‖ ^ 2 < 1 := by
    rw [← norm_pow, w16 z hz]
    exact mem_ball_zero_iff.mp (w20 hz)
   nlinarith [norm_nonneg (s z)]
  have q13 : InjOn s U := by
   intro q11 v7 v11 w7 q18
   exact q25 v7 w7 (by rw [← w16 q11 v7, ← w16 v11 w7, q18])
  let β : ℂ := s v2
  have w3 : ‖β‖ < 1 := mem_ball_zero_iff.mp (w6 v3)
  have v13 : β ^ 2 = -α := by
   dsimp only [β]
   rw [w16 v2 v3]
   dsimp only [g]
   rw [v24, za24]
  have q32 : 0 < ‖β‖ := by
   rw [norm_pos_iff]
   intro h0
   rw [h0] at v13
   have w36 : α = 0 := by
    have : -α = 0 := by simpa using v13.symm
    exact neg_eq_zero.mp this
   exact hα_not_img ⟨v2, v3, v24.trans w36.symm⟩
  have q12 : ‖α‖ = ‖β‖ ^ 2 := by
   have := congrArg norm v13
   simpa [norm_pow, norm_neg] using this.symm
  let q4 : ℂ → ℂ := fun z => mobius β (s z)
  have v18 : q4 ∈ ℱ :=
   ⟨(ze5 w3).comp q26 w6,
    (mobius_mapsTo_ball w3).comp w6,
    (zd14 w3).comp q13 w6,
    zb19⟩
  have w35 : deriv g v2 = (1 - (‖α‖ ^ 2 : ℝ)) * deriv ψ v2 := by
   have h1 : HasDerivAt (mobius α) (1 - (‖α‖ ^ 2 : ℝ)) (ψ v2) := by
    rw [v24, ← zd17 w4]
    have w37 := za4 w4 (by simp : ‖(0 : ℂ)‖ < 1)
    rw [w37.deriv]
    exact w37
   have h2 : HasDerivAt ψ (deriv ψ v2) v2 := (q20.differentiableAt (w11.mem_nhds v3)).hasDerivAt
   exact (h1.comp v2 h2).deriv
  have w27 : 2 * β * deriv s v2 = deriv g v2 := by
   have q18 : (fun z => s z ^ 2) =ᶠ[𝓝 v2] g := by
    filter_upwards [w11.mem_nhds v3] with z hz
    exact w16 z hz
   have h1 : HasDerivAt (fun z => s z ^ 2) (2 * s v2 * deriv s v2) v2 := by
    have v39 : HasDerivAt s (deriv s v2) v2 :=
     (q26.differentiableAt (w11.mem_nhds v3)).hasDerivAt
    simpa [pow_one] using v39.fun_pow 2
   rw [← q18.deriv_eq, h1.deriv]
  have v25 : deriv q4 v2 = ((1 - (‖β‖ ^ 2 : ℝ) : ℂ))⁻¹ * deriv s v2 := by
   have h1 : HasDerivAt (mobius β) (((1 - (‖β‖ ^ 2 : ℝ) : ℂ))⁻¹) (s v2) := by
    change HasDerivAt (mobius β) _ β
    rw [← ze17 w3]
    exact (za4 w3 w3).deriv ▸ za4 w3 w3
   have h2 : HasDerivAt s (deriv s v2) v2 :=
    (q26.differentiableAt (w11.mem_nhds v3)).hasDerivAt
   exact (h1.comp v2 h2).deriv
  have w32 : 2 * β * ((1 - (‖β‖ ^ 2 : ℝ) : ℂ)) * deriv q4 v2 =
    ((1 - (‖α‖ ^ 2 : ℝ) : ℂ)) * deriv ψ v2 := by
   have w39 : ((1 - (‖β‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    have v33 : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
    exact_mod_cast v33.ne'
   rw [v25, ← w35, ← w27]
   field_simp [w39]
  have q9 := congrArg norm w32
  have q27 : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have v35 : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  have v15 : ‖2 * β * ((1 - (‖β‖ ^ 2 : ℝ) : ℂ)) * deriv q4 v2‖ =
    2 * ‖β‖ * (1 - ‖β‖ ^ 2) * ‖deriv q4 v2‖ := by
   have v20 : ((1 - (‖β‖ ^ 2 : ℝ) : ℂ)) = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
   rw [v20, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg q27.le]
  have q15 : ‖((1 - (‖α‖ ^ 2 : ℝ) : ℂ)) * deriv ψ v2‖ =
    (1 - ‖α‖ ^ 2) * M := by
   have v20 : ((1 - (‖α‖ ^ 2 : ℝ) : ℂ)) = ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
   rw [v20, norm_mul, Complex.norm_real, Real.norm_of_nonneg v35.le, v5]
  rw [v15, q15, q12] at q9
  have q33 : 1 - (‖β‖ ^ 2) ^ 2 = (1 - ‖β‖ ^ 2) * (1 + ‖β‖ ^ 2) := by ring
  rw [q33] at q9
  have q31 : 2 * ‖β‖ * ‖deriv q4 v2‖ = (1 + ‖β‖ ^ 2) * M := by
   have v32 : (1 - ‖β‖ ^ 2) * (2 * ‖β‖ * ‖deriv q4 v2‖) =
     (1 - ‖β‖ ^ 2) * ((1 + ‖β‖ ^ 2) * M) := by linarith
   exact mul_left_cancel₀ q27.ne' v32
  have w42 : M < ‖deriv q4 v2‖ := by
   have w30 : 0 < (1 - ‖β‖) ^ 2 := sq_pos_of_pos (by linarith)
   have q39 : 2 * ‖β‖ < 1 + ‖β‖ ^ 2 := by nlinarith
   have h1 : 2 * ‖β‖ * M < 2 * ‖β‖ * ‖deriv q4 v2‖ := by nlinarith
   exact lt_of_mul_lt_mul_left h1 (by positivity)
  have v42 : ‖deriv q4 v2‖ ≤ M := le_csSup w12 ⟨q4, v18, rfl⟩
  linarith
 let φ : ℂ → ℂ := Function.invFunOn ψ U
 have w34 : DifferentiableOn ℂ φ (ball 0 1) :=
  zf7 w11 q20 v9 q7
 have w10 : MapsTo φ (ball 0 1) U := fun w hw =>
  Function.invFunOn_mem (show w ∈ ψ '' U by rwa [q7])
 have v23 : LeftInvOn ψ φ (ball 0 1) := fun w hw =>
  Function.invFunOn_eq (show w ∈ ψ '' U by rwa [q7])
 have w18 : RightInvOn ψ φ U := fun z hz =>
  v9.leftInvOn_invFunOn hz
 have w21 : InjOn φ (ball 0 1) := v23.injOn
 have w22 : φ '' ball 0 1 = U := by
  apply Set.Subset.antisymm w10.image_subset
  intro z hz
  exact ⟨ψ z, v4 hz, w18 hz⟩
 exact ⟨φ, ψ, w34, q20, w10, v4, v23, w18, w21, w22⟩
lemma ze2 {U : Set ℂ}
  (v7 : IsConnected ((((↑) : ℂ → OnePoint ℂ) '' U)ᶜ)) :
  za5 U := by
 rintro ⟨K, F, v5, ⟨a, q10⟩, w5, w4, q6⟩
 let w3 : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' K
 let q4 : Set (OnePoint ℂ) := (((↑) : ℂ → OnePoint ℂ) '' F) ∪ {∞}
 have v3 : IsOpen w3ᶜ := by
  have v4 : (∞ : OnePoint ℂ) ∈ w3ᶜ := by
   rintro ⟨z, _, hz⟩
   exact OnePoint.coe_ne_infty z hz
  rw [OnePoint.isOpen_iff_of_mem v4]
  have w6 : ((↑) : ℂ → OnePoint ℂ) ⁻¹' w3ᶜ = Kᶜ := by
   ext z
   simp [w3]
  rw [w6, compl_compl]
  exact ⟨v5.isClosed, v5⟩
 have v2 : IsOpen q4ᶜ := by
  have v4 : (∞ : OnePoint ℂ) ∉ q4ᶜ := fun h => h (Or.inr rfl)
  rw [OnePoint.isOpen_iff_of_notMem v4]
  have w6 : ((↑) : ℂ → OnePoint ℂ) ⁻¹' q4ᶜ = Fᶜ := by
   ext z
   simp [q4, OnePoint.coe_ne_infty]
  rw [w6]
  exact w5.isOpen_compl
 have v9 : (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ ⊆ q4ᶜ ∪ w3ᶜ := by
  intro x _
  by_cases hx1 : x ∈ w3
  ·left
   rintro (⟨z, hzF, rfl⟩ | v4)
   ·obtain ⟨w, q11, v11⟩ := hx1
    have q7 : w = z := OnePoint.coe_injective v11
    exact Set.disjoint_left.mp w4 q11 (q7 ▸ hzF)
   ·obtain ⟨w, _, w7⟩ := hx1
    exact OnePoint.coe_ne_infty w (w7.trans v4)
  ·exact Or.inr hx1
 have q8 : ((((↑) : ℂ → OnePoint ℂ) '' U)ᶜ ∩ q4ᶜ).Nonempty := by
  refine ⟨(a : OnePoint ℂ), ?_, ?_⟩
  ·rintro ⟨z, v8, w9⟩
   have q7 : z = a := OnePoint.coe_injective w9
   have w10 : a ∈ Uᶜ := q6.symm ▸ Or.inl q10
   exact w10 (q7 ▸ v8)
  ·rintro (⟨z, hzF, w9⟩ | v4)
   ·have q7 : z = a := OnePoint.coe_injective w9
    exact Set.disjoint_left.mp w4 q10 (q7 ▸ hzF)
   ·exact OnePoint.coe_ne_infty a v4
 have w8 : ((((↑) : ℂ → OnePoint ℂ) '' U)ᶜ ∩ w3ᶜ).Nonempty := by
  refine ⟨∞, ?_, ?_⟩
  ·rintro ⟨z, _, hz⟩
   exact OnePoint.coe_ne_infty z hz
  ·rintro ⟨z, _, hz⟩
   exact OnePoint.coe_ne_infty z hz
 obtain ⟨x, v10, q5, v6⟩ :=
  v7.isPreconnected q4ᶜ w3ᶜ v2 v3 v9 q8 w8
 cases x with
 | infty => exact q5 (Or.inr rfl)
 | coe z =>
  have q9 : z ∈ Uᶜ := fun v8 => v10 ⟨z, v8, rfl⟩
  rcases (q6 ▸ q9 : z ∈ K ∪ F) with hzK | hzF
  ·exact v6 ⟨z, hzK, rfl⟩
  ·exact q5 (Or.inl ⟨z, hzF, rfl⟩)
end OMA.S_mo_428998.ModRiemann
section
open MeasureTheory Metric Set Filter Topology Real
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
namespace OMA.S_mo_428998.ModHardy
private lemma zg5 {g : ℂ → ℂ} {r : ℝ}
  (hg : AnalyticOnNhd ℂ g (ball 0 1))
  (q5 : ∃ v6 ∈ ball (0 : ℂ) 1, g v6 ≠ 0)
  (v8 : 0 < r) (q9 : r < 1) :
  volume {θ : ℝ | g (circleMap 0 r θ) = 0} = 0 := by
 have q7 : closedBall (0 : ℂ) r ⊆ ball 0 1 :=
  Metric.closedBall_subset_ball q9
 have w6 : AnalyticOnNhd ℂ g (closedBall 0 r) := hg.mono q7
 have v4 : ({z ∈ closedBall (0 : ℂ) r | g z = 0}).Finite := by
  have q4 := (MeromorphicOn.divisor g (closedBall 0 r)).finiteSupport
   (isCompact_closedBall 0 r)
  refine q4.subset fun z hz => ?_
  simp only [Function.mem_support, ne_eq]
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply w6 hz.1]
  have v2 : analyticOrderAt g z ≠ ⊤ := by
   intro q8
   obtain ⟨v6, v5, w3⟩ := q5
   have v9 : ∀ᶠ w in 𝓝 z, g w = 0 := analyticOrderAt_eq_top.mp q8
   have q6 := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected (q7 hz.1) v9
   exact w3 (q6 v5)
  have v3 : 0 < analyticOrderNatAt g z := by
   rw [Nat.pos_iff_ne_zero]
   intro h0
   have w5 : analyticOrderAt g z = 0 := by
    rw [← Nat.cast_analyticOrderNatAt v2, h0, Nat.cast_zero]
   have v7 : g z ≠ 0 := (hg z (q7 hz.1)).analyticOrderAt_eq_zero.mp w5
   exact v7 hz.2
  rw [← Nat.cast_analyticOrderNatAt v2]
  simpa using v3.ne'
 have w7 : {θ : ℝ | g (circleMap 0 r θ) = 0} ⊆
   circleMap 0 r ⁻¹' {z ∈ closedBall (0 : ℂ) r | g z = 0} := by
  intro θ w8
  refine ⟨?_, w8⟩
  simp [mem_closedBall, norm_circleMap_zero, abs_of_pos v8]
 have w4 : ({θ : ℝ | g (circleMap 0 r θ) = 0}).Countable :=
  (v4.countable.preimage_circleMap 0 v8.ne').mono w7
 exact w4.measure_zero volume
theorem zg13 {f : ℂ → ℂ} {M : ℝ} {c : ℂ} {E : Set ℝ}
  (hf : DifferentiableOn ℂ f (ball 0 1))
  (hM : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M)
  (w15 : E ⊆ Ioo 0 (2 * π))
  (q15 : 0 < MeasureTheory.volume E)
  (q22 : ∀ θ ∈ E, Tendsto (fun r : ℝ => f ((r : ℂ) * Complex.exp (θ * Complex.I)))
   (nhdsWithin 1 (Iio 1)) (nhds c)) :
  ∀ z ∈ ball 0 1, f z = c := by
 by_contra hnot
 push Not at hnot
 obtain ⟨w16, v12, v15⟩ := hnot
 let g : ℂ → ℂ := fun z => f z - c
 have q8 : g w16 ≠ 0 := sub_ne_zero.mpr v15
 have w5 : DifferentiableOn ℂ g (ball 0 1) :=
  hf.sub (differentiableOn_const c)
 have q5 : AnalyticOnNhd ℂ g (ball 0 1) :=
  w5.analyticOnNhd isOpen_ball
 let K : ℝ := max (M + ‖c‖) 1
 have v22 : 1 ≤ K := le_max_right _ _
 have v17 : 0 < K := lt_of_lt_of_le zero_lt_one v22
 have q14 : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ K := fun z hz => by
  calc
   ‖f z - c‖ ≤ ‖f z‖ + ‖c‖ := norm_sub_le _ _
   _ ≤ M + ‖c‖ := by linarith [hM z hz]
   _ ≤ K := le_max_left _ _
 have q4 : analyticOrderAt g 0 ≠ ⊤ := by
  intro q21
  have w21 : ∀ᶠ w in 𝓝 (0 : ℂ), g w = 0 := analyticOrderAt_eq_top.mp q21
  have q19 := q5.eqOn_zero_of_preconnected_of_eventuallyEq_zero
   (convex_ball (0 : ℂ) 1).isPreconnected (by simp) w21
  exact q8 (q19 v12)
 have v5 : meromorphicOrderAt g 0 ≠ ⊤ := by
  rw [(q5 0 (by simp)).meromorphicOrderAt_eq]
  simp [q4]
 let v14 : ℂ := meromorphicTrailingCoeffAt g 0
 have q17 : v14 ≠ 0 :=
  (q5 0 (by simp)).meromorphicAt.meromorphicTrailingCoeffAt_ne_zero v5
 let k : ℕ := analyticOrderNatAt g 0
 let B : ℝ := Real.log K - (k : ℝ) * Real.log (1 / 2) - Real.log ‖v14‖
 have v11 : ∀ r : ℝ, 1 / 2 < r → r < 1 →
   circleAverage (fun z => Real.log K - Real.log ‖g z‖) 0 r ≤ B := by
  intro r q12 w24
  have q13 : 0 < r := by linarith
  have w17 : |r| = r := abs_of_pos q13
  have v19 : closedBall (0 : ℂ) |r| ⊆ ball 0 1 := by
   rw [w17]
   exact Metric.closedBall_subset_ball w24
  have q6 : AnalyticOnNhd ℂ g (closedBall 0 |r|) := q5.mono v19
  have w8 := q6.meromorphicOn.circleAverage_log_norm q13.ne'
  have w12 :
    0 ≤ ∑ᶠ u, MeromorphicOn.divisor g (closedBall 0 |r|) u *
     Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
   apply finsum_nonneg
   intro u
   by_cases hu : u ∈ closedBall (0 : ℂ) |r|
   ·by_cases hu0 : u = 0
    ·subst hu0; simp
    ·refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg q6 u) ?_
     apply Real.log_nonneg
     have q7 : 0 < ‖(0 : ℂ) - u‖ := by
      simp [norm_pos_iff, hu0]
     have w7 : ‖(0 : ℂ) - u‖ ≤ r := by
      rw [w17, mem_closedBall, dist_zero_right] at hu
      simpa using hu
     rw [← div_eq_mul_inv, one_le_div q7]
     exact w7
   ·rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
    simp
  have v18 : (MeromorphicOn.divisor g (closedBall 0 |r|) 0 : ℝ) = (k : ℝ) := by
   rw [MeromorphicOn.AnalyticOnNhd.divisor_apply q6 (by simp)]
   rw [← Nat.cast_analyticOrderNatAt q4]
   simp [k]
  have w20 : (k : ℝ) * Real.log (1 / 2) ≤ (k : ℝ) * Real.log r :=
   mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) q12.le) (Nat.cast_nonneg k)
  have q11 : (k : ℝ) * Real.log (1 / 2) + Real.log ‖v14‖ ≤
    circleAverage (fun z => Real.log ‖g z‖) 0 r := by
   rw [w8, v18]
   linarith
  have v4 : CircleIntegrable (fun z => Real.log ‖g z‖) 0 r :=
   (q6.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have q10 :
    circleAverage (fun z => Real.log K - Real.log ‖g z‖) 0 r =
     Real.log K - circleAverage (fun z => Real.log ‖g z‖) 0 r := by
   rw [circleAverage_fun_sub (circleIntegrable_const _ _ _) v4, circleAverage_const]
  rw [q10]
  linarith [q11]
 let v2 : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 3)
 have w3 : ∀ n, 1 / 2 < v2 n := fun n => by
  dsimp only [v2]
  have h1 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have h2 : (1 : ℝ) / ((n : ℝ) + 3) < 1 / 2 := by
   rw [one_div_lt_one_div h1 (by norm_num : (0 : ℝ) < 2)]
   linarith
  linarith
 have v3 : ∀ n, v2 n < 1 := fun n => by
  dsimp only [v2]
  have : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
  linarith
 have w4 : Tendsto v2 atTop (nhdsWithin 1 (Iio 1)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall v3⟩
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
  simpa [v2] using tendsto_const_nhds.sub h0
 let F : ℕ → ℝ → ℝ≥0∞ := fun n θ =>
  if g (circleMap 0 (v2 n) θ) = 0 then ⊤
  else ENNReal.ofReal (Real.log K - Real.log ‖g (circleMap 0 (v2 n) θ)‖)
 have w6 : ∀ n, Measurable (F n) := fun n => by
  have q13 : 0 < v2 n := by linarith [w3 n]
  have v6 : Continuous (fun θ : ℝ => g (circleMap 0 (v2 n) θ)) := by
   refine w5.continuousOn.comp_continuous (continuous_circleMap 0 (v2 n)) fun θ => ?_
   simp [mem_ball, norm_circleMap_zero, abs_of_pos q13, v3 n]
  refine Measurable.ite ?_ measurable_const ?_
  ·exact isClosed_singleton.preimage v6 |>.measurableSet
  ·exact ENNReal.measurable_ofReal.comp
    (measurable_const.sub (Real.measurable_log.comp v6.norm.measurable))
 have v9 : ∀ n,
   ∫⁻ θ in Ioo (0 : ℝ) (2 * π), F n θ ≤ ENNReal.ofReal (2 * π * B) := by
  intro n
  have q13 : 0 < v2 n := by linarith [w3 n]
  have w18 : volume {θ : ℝ | g (circleMap 0 (v2 n) θ) = 0} = 0 :=
   zg5 q5 ⟨w16, v12, q8⟩ q13 (v3 n)
  have q24 : F n =ᵐ[volume.restrict (Ioo (0 : ℝ) (2 * π))]
    (fun θ => ENNReal.ofReal (Real.log K - Real.log ‖g (circleMap 0 (v2 n) θ)‖)) := by
   have v13 : volume.restrict (Ioo (0 : ℝ) (2 * π))
     {θ : ℝ | g (circleMap 0 (v2 n) θ) = 0} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans w18.le) bot_le
   filter_upwards [measure_eq_zero_iff_ae_notMem.mp v13] with θ v10
   simp only [F] at v10 ⊢
   simp [v10]
  rw [lintegral_congr_ae q24]
  have v19 : closedBall (0 : ℂ) |v2 n| ⊆ ball 0 1 := by
   rw [abs_of_pos q13]
   exact Metric.closedBall_subset_ball (v3 n)
  have v4 : CircleIntegrable (fun z => Real.log ‖g z‖) 0 (v2 n) :=
   ((q5.mono v19).mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have w19 : IntervalIntegrable (fun θ => Real.log K - Real.log ‖g (circleMap 0 (v2 n) θ)‖)
    volume 0 (2 * π) :=
   (intervalIntegrable_const).sub v4
  have w9 : ∀ θ, 0 ≤ Real.log K - Real.log ‖g (circleMap 0 (v2 n) θ)‖ := fun θ => by
   have q20 : circleMap 0 (v2 n) θ ∈ ball (0 : ℂ) 1 := by
    simp [mem_ball, norm_circleMap_zero, abs_of_pos q13, v3 n]
   by_cases h0 : g (circleMap 0 (v2 n) θ) = 0
   ·simp [h0, Real.log_nonneg v22]
   ·have w13 : 0 < ‖g (circleMap 0 (v2 n) θ)‖ := norm_pos_iff.mpr h0
    linarith [Real.log_le_log w13 (q14 _ q20)]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
   (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le |>.mp w19)
   (Eventually.of_forall w9)]
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  apply ENNReal.ofReal_le_ofReal
  have hB := v11 (v2 n) (w3 n) (v3 n)
  rw [circleAverage_def, smul_eq_mul] at hB
  have v16 : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have v23 : ∫ θ in (0 : ℝ)..2 * π,
    (Real.log K - Real.log ‖g (circleMap 0 (v2 n) θ)‖) ≤ 2 * π * B := by
   have := mul_le_mul_of_nonneg_left hB v16.le
   rwa [← mul_assoc, mul_inv_cancel₀ v16.ne', one_mul] at this
  exact v23
 have q16 : ∀ θ ∈ E, Filter.liminf (fun n => F n θ) atTop = ⊤ := by
  intro θ v10
  have v24 : Tendsto (fun n => g (circleMap 0 (v2 n) θ)) atTop (𝓝 0) := by
   have h1 := (q22 θ v10).comp w4
   have h2 := h1.sub (tendsto_const_nhds (x := c))
   simpa [g, circleMap] using h2
  by_contra hne
  set L : ℝ≥0∞ := Filter.liminf (fun n => F n θ) atTop
  set C : ℝ := L.toReal
  have q25 : 0 ≤ C := ENNReal.toReal_nonneg
  have q18 : ENNReal.ofReal C = L := ENNReal.ofReal_toReal hne
  have q23 : 0 < K * Real.exp (-C - 1) := by positivity
  have w21 : ∀ᶠ n in atTop, ‖g (circleMap 0 (v2 n) θ)‖ < K * Real.exp (-C - 1) := by
   have := (Metric.tendsto_nhds.mp v24) (K * Real.exp (-C - 1)) q23
   simpa [dist_zero_right] using this
  have w23 : ENNReal.ofReal (C + 1) ≤ L := by
   refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
   filter_upwards [w21] with n hn
   dsimp only [F]
   split_ifs with h0
   ·exact le_top
   ·apply ENNReal.ofReal_le_ofReal
    have w13 : 0 < ‖g (circleMap 0 (v2 n) θ)‖ := norm_pos_iff.mpr h0
    have v21 := Real.log_lt_log w13 hn
    rw [Real.log_mul v17.ne' (Real.exp_pos _).ne', Real.log_exp] at v21
    linarith
  have w22 : L < ENNReal.ofReal (C + 1) := by
   rw [← q18]
   exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact not_lt.mpr w23 w22
 let E' : Set ℝ :=
  Ioo (0 : ℝ) (2 * π) ∩ {θ : ℝ | Filter.liminf (fun n => F n θ) atTop = ⊤}
 have v8 : MeasurableSet E' :=
  measurableSet_Ioo.inter ((Measurable.liminf w6) (measurableSet_singleton ⊤))
 have v7 : E ⊆ E' := fun θ v10 => ⟨w15 v10, q16 θ v10⟩
 have w10 : 0 < volume E' := lt_of_lt_of_le q15 (measure_mono v7)
 have w14 :
   ∫⁻ θ in Ioo (0 : ℝ) (2 * π), Filter.liminf (fun n => F n θ) atTop ≤
    Filter.liminf (fun n => ∫⁻ θ in Ioo (0 : ℝ) (2 * π), F n θ) atTop :=
  MeasureTheory.lintegral_liminf_le w6
 have q9 : (⊤ : ℝ≥0∞) ≤
   ∫⁻ θ in Ioo (0 : ℝ) (2 * π), Filter.liminf (fun n => F n θ) atTop := by
  calc
   (⊤ : ℝ≥0∞) = ⊤ * volume E' := by
     rw [ENNReal.top_mul w10.ne']
   _ = ∫⁻ _ in E', (⊤ : ℝ≥0∞) := by rw [setLIntegral_const]
   _ = ∫⁻ θ in E', Filter.liminf (fun n => F n θ) atTop :=
     setLIntegral_congr_fun v8 (fun θ v10 => v10.2.symm)
   _ ≤ ∫⁻ θ in Ioo (0 : ℝ) (2 * π), Filter.liminf (fun n => F n θ) atTop :=
     MeasureTheory.lintegral_mono_set Set.inter_subset_left
 have v20 :
   Filter.liminf (fun n => ∫⁻ θ in Ioo (0 : ℝ) (2 * π), F n θ) atTop ≤
    ENNReal.ofReal (2 * π * B) :=
  Filter.liminf_le_of_frequently_le' (Eventually.of_forall v9).frequently
 have w11 : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (2 * π * B) :=
  q9.trans (w14.trans v20)
 exact ENNReal.ofReal_ne_top (top_unique w11)
private lemma zf9 (a : ℂ) :
  ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ).det = ‖a‖ ^ 2 := by
 let L : ℂ →ₗ[ℝ] ℂ := ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ).toLinearMap
 change L.det = ‖a‖ ^ 2
 rw [← LinearMap.det_toMatrix Complex.basisOneI L]
 have v2 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L =
   !![a.re, -a.im; a.im, a.re] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
   simp [L, LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
 rw [v2, Matrix.det_fin_two_of]
 rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
 ring
private lemma zf4 {u : ℝ → ℝ} {a b : ℝ}
  (v5 : a ≤ b) (hu : ContinuousOn u (Icc a b)) :
  (∫ x in a..b, u x) ^ 2 ≤ (b - a) * ∫ x in a..b, (u x) ^ 2 := by
 rcases eq_or_lt_of_le v5 with rfl | hlt
 ·simp
 let L : ℝ := b - a
 have hL : 0 < L := sub_pos.mpr hlt
 let S : ℝ := ∫ x in a..b, u x
 have w4 : IntervalIntegrable u volume a b :=
  hu.intervalIntegrable_of_Icc v5
 have w3 : IntervalIntegrable (fun x => (u x) ^ 2) volume a b :=
  (hu.pow 2).intervalIntegrable_of_Icc v5
 have v2 : 0 ≤ ∫ x in a..b, (L * u x - S) ^ 2 :=
  intervalIntegral.integral_nonneg v5 (fun x _ => sq_nonneg _)
 have v3 : (fun x => (L * u x - S) ^ 2) =
   fun x => L ^ 2 * (u x) ^ 2 - 2 * L * S * u x + S ^ 2 := by
  ext x; ring
 rw [v3] at v2
 have v4 : IntervalIntegrable (fun x => L ^ 2 * (u x) ^ 2) volume a b :=
  w3.const_mul (L ^ 2)
 have q4 : IntervalIntegrable (fun x => 2 * L * S * u x) volume a b :=
  w4.const_mul (2 * L * S)
 rw [intervalIntegral.integral_add (v4.sub q4) intervalIntegrable_const,
  intervalIntegral.integral_sub v4 q4,
  intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
  intervalIntegral.integral_const, smul_eq_mul] at v2
 have q5 : L ^ 2 * (∫ x in a..b, (u x) ^ 2) - 2 * L * S * S + L * S ^ 2 =
   L * (L * (∫ x in a..b, (u x) ^ 2) - S ^ 2) := by ring
 change 0 ≤ L ^ 2 * (∫ x in a..b, (u x) ^ 2) - 2 * L * S * S + L * S ^ 2 at v2
 rw [q5] at v2
 have w5 := nonneg_of_mul_nonneg_right v2 hL
 linarith
private lemma zc10 {g : ℂ → ℂ} {M δ : ℝ}
  (q4 : DifferentiableOn ℂ g (ball 0 1))
  (v7 : InjOn g (ball 0 1))
  (q7 : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M)
  (w9 : 0 ≤ M) (w8 : 0 < δ) :
  ∫⁻ r in Ioo δ (Real.sqrt δ),
   ∫⁻ θ in Ioo (-π) π,
    ENNReal.ofReal r *
     (ball (0 : ℂ) 1).indicator (fun z => ENNReal.ofReal (‖deriv g z‖ ^ 2))
      (-1 + Complex.polarCoord.symm (r, θ)) ≤
   ENNReal.ofReal (π * M ^ 2) := by
 classical
 let Φ : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z => ENNReal.ofReal (‖deriv g z‖ ^ 2))
 have q5 : Measurable Φ := by
  have v3 : ContinuousOn (deriv g) (ball 0 1) :=
   (q4.deriv isOpen_ball).continuousOn
  have v5 : ContinuousOn (fun z => ENNReal.ofReal (‖deriv g z‖ ^ 2)) (ball 0 1) :=
   ENNReal.continuous_ofReal.comp_continuousOn ((v3.norm).pow 2)
  have q10 := ContinuousOn.measurable_piecewise v5
   (continuous_const (y := (0 : ℝ≥0∞))).continuousOn isOpen_ball.measurableSet
  have v9 : Φ = (ball (0 : ℂ) 1).piecewise
    (fun z => ENNReal.ofReal (‖deriv g z‖ ^ 2)) (fun _ => 0) := by
   ext z
   by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [Φ, Set.piecewise, hz]
  rw [v9]
  exact q10
 let F2 : ℝ × ℝ → ℝ≥0∞ := fun p =>
  ENNReal.ofReal p.1 * Φ (-1 + Complex.polarCoord.symm p)
 have w5 : Measurable F2 :=
  (ENNReal.measurable_ofReal.comp measurable_fst).mul
   (q5.comp (measurable_const.add
    (Complex.equivRealProdCLM.symm.continuous.measurable.comp
     continuous_polarCoord_symm.measurable)))
 have v4 :
   ∫⁻ r in Ioo δ (Real.sqrt δ),
    ∫⁻ θ in Ioo (-π) π,
     ENNReal.ofReal r * Φ (-1 + Complex.polarCoord.symm (r, θ)) =
    ∫⁻ p in Ioo δ (Real.sqrt δ) ×ˢ Ioo (-π) π, F2 p := by
  have v8 : (volume : Measure (ℝ × ℝ)).restrict
    (Ioo δ (Real.sqrt δ) ×ˢ Ioo (-π) π) =
    (volume.restrict (Ioo δ (Real.sqrt δ))).prod
     (volume.restrict (Ioo (-π) π)) := by
   rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [v8]
  exact (MeasureTheory.lintegral_prod F2 w5.aemeasurable).symm
 change ∫⁻ r in Ioo δ (Real.sqrt δ),
   ∫⁻ θ in Ioo (-π) π,
    ENNReal.ofReal r * Φ (-1 + Complex.polarCoord.symm (r, θ)) ≤ _
 rw [v4]
 have v2 :
   Ioo δ (Real.sqrt δ) ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
  rintro ⟨r, θ⟩ ⟨hr, hθ⟩
  exact ⟨lt_trans w8 hr.1, hθ⟩
 have w6 :
   ∫⁻ p in polarCoord.target, F2 p = ∫⁻ z : ℂ, Φ (-1 + z) := by
  simpa [F2] using Complex.lintegral_comp_polarCoord_symm (fun z => Φ (-1 + z))
 have v6 : ∫⁻ z : ℂ, Φ (-1 + z) = ∫⁻ z : ℂ, Φ z := by
  have h1 : (fun z : ℂ => Φ (-1 + z)) = fun z : ℂ => Φ (z + (-1)) := by
   ext z; rw [add_comm]
  rw [h1]
  exact MeasureTheory.lintegral_add_right_eq_self Φ (-1)
 have w3 :
   ∫⁻ z : ℂ, Φ z = ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv g z‖ ^ 2) :=
  MeasureTheory.lintegral_indicator isOpen_ball.measurableSet _
 have q8 :
   ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv g z‖ ^ 2) ≤
    volume (g '' ball (0 : ℂ) 1) := by
  let g' : ℂ → ℂ →L[ℝ] ℂ := fun z =>
   (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g z)).restrictScalars ℝ
  have w4 : ∀ z ∈ ball (0 : ℂ) 1,
    HasFDerivWithinAt g (g' z) (ball 0 1) z := fun z hz =>
   ((q4.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have q6 : ∀ z, ENNReal.ofReal |(g' z).det| = ENNReal.ofReal (‖deriv g z‖ ^ 2) := fun z => by
   rw [zf9, abs_of_nonneg (sq_nonneg _)]
  calc
   ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv g z‖ ^ 2)
    = ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal |(g' z).det| := by
     simp_rw [q6]
   _ ≤ volume (g '' ball (0 : ℂ) 1) :=
     MeasureTheory.lintegral_abs_det_fderiv_le_addHaar_image volume
      isOpen_ball.measurableSet w4 v7
 have w7 : volume (g '' ball (0 : ℂ) 1) ≤ ENNReal.ofReal (π * M ^ 2) := by
  have q9 : g '' ball (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) M := by
   rintro _ ⟨z, hz, rfl⟩
   simpa [mem_closedBall, dist_zero_right] using q7 z hz
  calc
   volume (g '' ball (0 : ℂ) 1)
    ≤ volume (closedBall (0 : ℂ) M) := measure_mono q9
   _ = ENNReal.ofReal M ^ 2 * NNReal.pi := Complex.volume_closedBall 0 M
   _ = ENNReal.ofReal (π * M ^ 2) := by
     rw [← ENNReal.ofReal_pow w9, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (sq_nonneg M), mul_comm]
 calc
  ∫⁻ p in Ioo δ (Real.sqrt δ) ×ˢ Ioo (-π) π, F2 p
   ≤ ∫⁻ p in polarCoord.target, F2 p := MeasureTheory.lintegral_mono_set v2
  _ = ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv g z‖ ^ 2) := by
    rw [w6, v6, w3]
  _ ≤ ENNReal.ofReal (π * M ^ 2) := q8.trans w7
private lemma zc11 {g : ℂ → ℂ} {r ε : ℝ}
  (q5 : DifferentiableOn ℂ g (ball 0 1))
  (v20 : 0 < r) (v19 : r < 1 / 2) (v22 : 0 < ε)
  (w6 :
   ∫⁻ θ in Ioo (-(Real.arccos (r / 2))) (Real.arccos (r / 2)),
    ENNReal.ofReal (r * ‖deriv g (-1 + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) <
    ENNReal.ofReal (ε ^ 2 / (π * r))) :
   ∀ q12 ∈ ball (0 : ℂ) 1 ∩ sphere (-1 : ℂ) r,
   ∀ v11 ∈ ball (0 : ℂ) 1 ∩ sphere (-1 : ℂ) r,
    ‖g q12 - g v11‖ < ε := by
 let α : ℝ := Real.arccos (r / 2)
 let v2 : ℝ → ℂ := fun θ => -1 + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
 have q10 : 0 < α := by
  rw [← Real.arccos_one]
  exact Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
 have v16 : α < π / 2 := Real.arccos_lt_pi_div_two.mpr (by linarith)
 have q7 : ∀ θ : ℝ, ‖v2 θ‖ ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 := fun θ => by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [v2, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
   Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_im,
   Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, Complex.add_im, Complex.neg_im,
   Complex.one_im, Complex.mul_im, neg_zero, zero_add, add_zero]
  have q23 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith
 have v4 : ∀ θ ∈ Ioo (-α) α, v2 θ ∈ ball (0 : ℂ) 1 := by
  intro θ w12
  have w20 : |θ| < α := abs_lt.mpr w12
  have q22 : r / 2 < Real.cos θ := by
   rw [← Real.cos_abs, ← Real.cos_arccos (by linarith : -1 ≤ r / 2) (by linarith : r / 2 ≤ 1)]
   exact Real.strictAntiOn_cos ⟨abs_nonneg θ, by linarith [Real.pi_pos]⟩
    ⟨q10.le, by linarith [Real.pi_pos]⟩ w20
  rw [mem_ball, dist_zero_right]
  have w22 : ‖v2 θ‖ ^ 2 < 1 := by
   rw [q7]
   nlinarith
  nlinarith [norm_nonneg (v2 θ)]
 let φ : ℝ → ℂ := fun θ =>
  deriv g (v2 θ) * ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))
 have v6 : ∀ θ : ℝ,
   HasDerivAt v2 ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ := fun θ => by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I θ := by
   simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
  have h2 : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
    (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ :=
   (Complex.hasDerivAt_exp _).comp θ h1
  simpa [v2] using (h2.const_mul (r : ℂ)).const_add (-1 : ℂ)
 have q6 : ∀ θ ∈ Ioo (-α) α, HasDerivAt (fun x => g (v2 x)) (φ θ) θ := by
  intro θ w12
  have q18 : HasDerivAt g (deriv g (v2 θ)) (v2 θ) :=
   (q5.differentiableAt (isOpen_ball.mem_nhds (v4 θ w12))).hasDerivAt
  exact q18.comp θ (v6 θ)
 have q13 : ContinuousOn φ (Ioo (-α) α) := by
  have h1 : ContinuousOn (fun θ => deriv g (v2 θ)) (Ioo (-α) α) :=
   (q5.deriv isOpen_ball).continuousOn.comp
    (by fun_prop : Continuous v2).continuousOn v4
  exact h1.mul (by fun_prop : Continuous (fun θ : ℝ =>
   (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))).continuousOn
 have q14 : ∀ θ : ℝ, ‖φ θ‖ = ‖deriv g (v2 θ)‖ * r := fun θ => by
  simp [φ, Complex.norm_exp_ofReal_mul_I, abs_of_pos v20]
 have v10 : ∀ w ∈ ball (0 : ℂ) 1 ∩ sphere (-1 : ℂ) r,
   ∃ θ ∈ Ioo (-α) α, w = v2 θ := by
  intro w hw
  let u : ℂ := w + 1
  have w10 : ‖u‖ = r := by
   have hs := hw.2
   rw [mem_sphere, dist_eq_norm, sub_neg_eq_add] at hs
   exact hs
  have w18 : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw.1
  have v14 : r ^ 2 / 2 < u.re := by
   have h1 : ‖u - 1‖ ^ 2 < 1 := by
    have : u - 1 = w := by simp [u]
    rw [this]
    nlinarith [norm_nonneg w]
   rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
   have h2 : u.re * u.re + u.im * u.im = r ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, w10]
   simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h1
   nlinarith
  have w11 : 0 < u.re := by nlinarith [sq_pos_of_pos v20]
  let θ : ℝ := Complex.arg u
  have w16 : |θ| < π / 2 :=
   Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl w11)
  have q16 : u = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
   have := Complex.norm_mul_exp_arg_mul_I u
   rw [w10] at this
   exact this.symm
  have q19 : Real.cos α < Real.cos |θ| := by
   rw [Real.cos_abs, Real.cos_arccos (by linarith) (by linarith)]
   have q15 : u.re = r * Real.cos θ := by
    have := congr_arg Complex.re q16
    simpa [Complex.mul_re, Complex.exp_ofReal_mul_I_re] using this
   rw [q15] at v14
   nlinarith
  have q11 : |θ| < α := by
   by_contra hle
   push Not at hle
   have w19 : Real.cos |θ| ≤ Real.cos α :=
    Real.strictAntiOn_cos.antitoneOn
     ⟨q10.le, by linarith [Real.pi_pos]⟩
     ⟨abs_nonneg θ, by linarith [Real.pi_pos]⟩ hle
   linarith
  refine ⟨θ, abs_lt.mp q11, ?_⟩
  have : w = -1 + u := by simp [u]
  rw [this, q16]
 have q17 : ∀ q12 ∈ ball (0 : ℂ) 1 ∩ sphere (-1 : ℂ) r,
   ∀ v11 ∈ ball (0 : ℂ) 1 ∩ sphere (-1 : ℂ) r,
    ‖g q12 - g v11‖ < ε := by
  intro q12 w17 v11 v18
  obtain ⟨w8, w5, q9⟩ := v10 q12 w17
  obtain ⟨v9, v5, q8⟩ := v10 v11 v18
  let w3 : ℝ := min w8 v9
  let v3 : ℝ := max w8 v9
  have w4 : w3 ≤ v3 := min_le_max
  have w7 : w3 ∈ Ioo (-α) α := by
   rcases le_total w8 v9 with h | h
   ·simpa [w3, min_eq_left h] using w5
   ·simpa [w3, min_eq_right h] using v5
  have v8 : v3 ∈ Ioo (-α) α := by
   rcases le_total w8 v9 with h | h
   ·simpa [v3, max_eq_right h] using v5
   ·simpa [v3, max_eq_left h] using w5
  have q4 : Icc w3 v3 ⊆ Ioo (-α) α := fun θ w12 =>
   ⟨lt_of_lt_of_le w7.1 w12.1, lt_of_le_of_lt w12.2 v8.2⟩
  have v13 : ‖g q12 - g v11‖ = ‖g (v2 v3) - g (v2 w3)‖ := by
   rcases le_total w8 v9 with h | h
   ·simp only [w3, v3, min_eq_left h, max_eq_right h, q9, q8, norm_sub_rev]
   ·simp only [w3, v3, min_eq_right h, max_eq_left h, q9, q8]
  rw [v13]
  have v21 : ∫ θ in w3..v3, φ θ = g (v2 v3) - g (v2 w3) :=
   intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ w12 => q6 θ (q4 (uIcc_of_le w4 ▸ w12)))
    ((q13.mono q4).intervalIntegrable_of_Icc w4)
  have w15 : ‖g (v2 v3) - g (v2 w3)‖ ≤ ∫ θ in w3..v3, ‖deriv g (v2 θ)‖ * r := by
   calc
    ‖g (v2 v3) - g (v2 w3)‖ = ‖∫ θ in w3..v3, φ θ‖ := by rw [v21]
    _ ≤ ∫ θ in w3..v3, ‖φ θ‖ := intervalIntegral.norm_integral_le_integral_norm w4
    _ = ∫ θ in w3..v3, ‖deriv g (v2 θ)‖ * r := by simp_rw [q14]
  have w14 : ContinuousOn (fun θ => ‖deriv g (v2 θ)‖ * r) (Icc w3 v3) := by
   have h1 : ContinuousOn (fun θ => deriv g (v2 θ)) (Icc w3 v3) :=
    (q5.deriv isOpen_ball).continuousOn.comp
     (by fun_prop : Continuous v2).continuousOn (fun θ w12 => v4 θ (q4 w12))
   exact h1.norm.mul continuousOn_const
  have w21 := zf4 w4 w14
  have q20 : v3 - w3 ≤ π := by linarith [w7.1, v8.2, v16]
  have v17 : ‖g (v2 v3) - g (v2 w3)‖ ^ 2 ≤
    (π * r) * ∫ θ in w3..v3, r * ‖deriv g (v2 θ)‖ ^ 2 := by
   have h1 : ‖g (v2 v3) - g (v2 w3)‖ ^ 2 ≤ (∫ θ in w3..v3, ‖deriv g (v2 θ)‖ * r) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (g (v2 v3) - g (v2 w3))]) w15
   have h2 : (∫ θ in w3..v3, (‖deriv g (v2 θ)‖ * r) ^ 2) =
     r * ∫ θ in w3..v3, r * ‖deriv g (v2 θ)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext θ; ring
   have v7 : 0 ≤ ∫ θ in w3..v3, (‖deriv g (v2 θ)‖ * r) ^ 2 :=
    intervalIntegral.integral_nonneg w4 (fun _ _ => sq_nonneg _)
   calc
    ‖g (v2 v3) - g (v2 w3)‖ ^ 2
     ≤ (v3 - w3) * ∫ θ in w3..v3, (‖deriv g (v2 θ)‖ * r) ^ 2 := le_trans h1 w21
    _ ≤ π * ∫ θ in w3..v3, (‖deriv g (v2 θ)‖ * r) ^ 2 :=
      mul_le_mul_of_nonneg_right q20 v7
    _ = (π * r) * ∫ θ in w3..v3, r * ‖deriv g (v2 θ)‖ ^ 2 := by rw [h2]; ring
  have v12 : IntervalIntegrable (fun θ => r * ‖deriv g (v2 θ)‖ ^ 2) volume w3 v3 := by
   have h1 : ContinuousOn (fun θ => deriv g (v2 θ)) (Icc w3 v3) :=
    (q5.deriv isOpen_ball).continuousOn.comp
     (by fun_prop : Continuous v2).continuousOn (fun θ w12 => v4 θ (q4 w12))
   exact (continuousOn_const.mul (h1.norm.pow 2)).intervalIntegrable_of_Icc w4
  have w13 : ENNReal.ofReal (‖g (v2 v3) - g (v2 w3)‖ ^ 2) < ENNReal.ofReal (ε ^ 2) := by
   have v15 : 0 < π * r := mul_pos Real.pi_pos v20
   have w9 :
     ENNReal.ofReal (∫ θ in w3..v3, r * ‖deriv g (v2 θ)‖ ^ 2) =
      ∫⁻ θ in Ioc w3 v3, ENNReal.ofReal (r * ‖deriv g (v2 θ)‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le w4]
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
     (intervalIntegrable_iff_integrableOn_Ioc_of_le w4 |>.mp v12)
     (Eventually.of_forall fun _ => by positivity)
   calc
    ENNReal.ofReal (‖g (v2 v3) - g (v2 w3)‖ ^ 2)
     ≤ ENNReal.ofReal ((π * r) * ∫ θ in w3..v3, r * ‖deriv g (v2 θ)‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal v17
    _ = ENNReal.ofReal (π * r) *
       ∫⁻ θ in Ioc w3 v3, ENNReal.ofReal (r * ‖deriv g (v2 θ)‖ ^ 2) := by
      rw [ENNReal.ofReal_mul v15.le, w9]
    _ ≤ ENNReal.ofReal (π * r) *
       ∫⁻ θ in Ioo (-α) α, ENNReal.ofReal (r * ‖deriv g (v2 θ)‖ ^ 2) := by
      gcongr
      exact Set.Ioc_subset_Icc_self.trans q4
    _ < ENNReal.ofReal (π * r) * ENNReal.ofReal (ε ^ 2 / (π * r)) :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr v15).ne' ENNReal.ofReal_ne_top
       w6
    _ = ENNReal.ofReal (ε ^ 2) := by
      rw [← ENNReal.ofReal_mul v15.le, mul_div_cancel₀ _ v15.ne']
  have q21 : ‖g (v2 v3) - g (v2 w3)‖ ^ 2 < ε ^ 2 :=
   (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos v22)).mp w13
  nlinarith [norm_nonneg (g (v2 v3) - g (v2 w3))]
 exact q17
theorem za14 {f : ℂ → ℂ} {M : ℝ}
  (hf : DifferentiableOn ℂ f (ball 0 1))
  (v10 : InjOn f (ball 0 1))
  (hM : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M)
  {ζ : ℂ} (v20 : ‖ζ‖ = 1) {δ ε : ℝ} (w3 : 0 < δ) (w20 : δ < 1 / 4) (w21 : 0 < ε)
  (v18 : 2 * π * (π * M ^ 2) / Real.log (1 / δ) < ε ^ 2) :
  ∃ r ∈ Ioo δ (Real.sqrt δ),
    ∀ v6 ∈ ball (0 : ℂ) 1 ∩ sphere ζ r,
    ∀ q6 ∈ ball (0 : ℂ) 1 ∩ sphere ζ r,
     ‖f v6 - f q6‖ < ε := by
 have v21 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 (by simp))
 have q5 : (-ζ) ≠ 0 := by
  intro h0
  have : ‖-ζ‖ = 0 := by rw [h0, norm_zero]
  rw [norm_neg, v20] at this
  exact one_ne_zero this
 have v2 : ‖-ζ‖ = 1 := by rw [norm_neg, v20]
 let g : ℂ → ℂ := fun z => f (-ζ * z)
 have v7 : DifferentiableOn ℂ g (ball 0 1) := by
  have v15 : MapsTo (fun z : ℂ => -ζ * z) (ball 0 1) (ball 0 1) := by
   intro z hz
   simp only [mem_ball, dist_zero_right, norm_mul, v2, one_mul] at hz ⊢
   exact hz
  exact hf.comp (differentiable_const (-ζ) |>.mul differentiable_id).differentiableOn v15
 have w12 : InjOn g (ball 0 1) := by
  intro v6 w6 q6 q7 v16
  have h1 : -ζ * v6 ∈ ball (0 : ℂ) 1 := by
   simp only [mem_ball, dist_zero_right, norm_mul, v2, one_mul] at w6 ⊢; exact w6
  have h2 : -ζ * q6 ∈ ball (0 : ℂ) 1 := by
   simp only [mem_ball, dist_zero_right, norm_mul, v2, one_mul] at q7 ⊢; exact q7
  exact mul_left_cancel₀ q5 (v10 h1 h2 v16)
 have q12 : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M := fun z hz => by
  apply hM
  simp only [mem_ball, dist_zero_right, norm_mul, v2, one_mul] at hz ⊢
  exact hz
 have v3 : δ < Real.sqrt δ := by
  have h1 : δ < 1 := by linarith
  have q16 : δ ^ 2 < (Real.sqrt δ) ^ 2 := by
   rw [Real.sq_sqrt w3.le]
   nlinarith
  nlinarith [Real.sqrt_nonneg δ]
 have w4 : Real.sqrt δ < 1 / 2 := by
  have q16 : (Real.sqrt δ) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
   rw [Real.sq_sqrt w3.le]
   linarith
  nlinarith [Real.sqrt_nonneg δ]
 let Φ : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z => ENNReal.ofReal (‖deriv g z‖ ^ 2))
 have v5 :
   ∫⁻ r in Ioo δ (Real.sqrt δ),
    ∫⁻ θ in Ioo (-π) π,
     ENNReal.ofReal r * Φ (-1 + Complex.polarCoord.symm (r, θ)) ≤
    ENNReal.ofReal (π * M ^ 2) :=
  zc10 v7 w12 q12 v21 w3
 have w5 : ∃ r ∈ Ioo δ (Real.sqrt δ),
   ∫⁻ θ in Ioo (-π) π,
    ENNReal.ofReal r * Φ (-1 + Complex.polarCoord.symm (r, θ)) <
    ENNReal.ofReal (ε ^ 2 / (π * r)) := by
  by_contra hnot
  push Not at hnot
  have v14 :
    ∫⁻ r in Ioo δ (Real.sqrt δ), ENNReal.ofReal (ε ^ 2 / (π * r)) =
     ENNReal.ofReal (ε ^ 2 / π * (Real.log (1 / δ) / 2)) := by
   rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
   have w14 : ContinuousOn (fun r : ℝ => ε ^ 2 / (π * r)) (Icc δ (Real.sqrt δ)) := by
    refine continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun r hr => ?_
    exact mul_ne_zero Real.pi_pos.ne' (by linarith [hr.1])
   have q17 : IntervalIntegrable (fun r : ℝ => ε ^ 2 / (π * r)) volume δ (Real.sqrt δ) :=
    w14.intervalIntegrable_of_Icc v3.le
   rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (intervalIntegrable_iff_integrableOn_Ioc_of_le v3.le |>.mp q17)
    (by
     filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
     exact div_nonneg (sq_nonneg ε) (mul_nonneg Real.pi_pos.le (lt_trans w3 hr.1).le))]
   rw [← intervalIntegral.integral_of_le v3.le]
   have h1 : (fun r : ℝ => ε ^ 2 / (π * r)) = fun r : ℝ => (ε ^ 2 / π) * (1 / r) := by
    ext r; ring
   rw [h1, intervalIntegral.integral_const_mul,
    integral_one_div_of_pos w3 (Real.sqrt_pos.mpr w3)]
   have w16 : Real.log (Real.sqrt δ / δ) = Real.log (1 / δ) / 2 := by
    have q16 : (Real.sqrt δ / δ) ^ 2 = 1 / δ := by
     rw [div_pow, Real.sq_sqrt w3.le]
     field_simp [w3.ne']
    have := congr_arg Real.log q16
    rw [Real.log_pow] at this
    push_cast at this
    linarith
   rw [w16]
  have v13 :
    ENNReal.ofReal (ε ^ 2 / π * (Real.log (1 / δ) / 2)) ≤
     ENNReal.ofReal (π * M ^ 2) := by
   calc
    ENNReal.ofReal (ε ^ 2 / π * (Real.log (1 / δ) / 2))
     = ∫⁻ r in Ioo δ (Real.sqrt δ), ENNReal.ofReal (ε ^ 2 / (π * r)) := v14.symm
    _ ≤ ∫⁻ r in Ioo δ (Real.sqrt δ),
       ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal r * Φ (-1 + Complex.polarCoord.symm (r, θ)) := by
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hnot r hr
    _ ≤ ENNReal.ofReal (π * M ^ 2) := v5
  have w8 : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div w3 (by linarith))
  have v11 : ε ^ 2 / π * (Real.log (1 / δ) / 2) ≤ π * M ^ 2 :=
   (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp v13
  have q14 : ε ^ 2 * Real.log (1 / δ) ≤ 2 * π * (π * M ^ 2) := by
   have v9 : 0 < π := Real.pi_pos
   have h2 := mul_le_mul_of_nonneg_left v11 (by positivity : (0 : ℝ) ≤ 2 * π)
   have w15 : 2 * π * (ε ^ 2 / π * (Real.log (1 / δ) / 2)) =
     ε ^ 2 * Real.log (1 / δ) := by
    field_simp [v9.ne']
   linarith
  have w18 : ε ^ 2 ≤ 2 * π * (π * M ^ 2) / Real.log (1 / δ) :=
   (le_div_iff₀ w8).mpr q14
  linarith
 obtain ⟨r, hr, w7⟩ := w5
 have q19 : 0 < r := lt_trans w3 hr.1
 have w9 : r < 1 / 2 := lt_trans hr.2 w4
 let α : ℝ := Real.arccos (r / 2)
 let q10 : ℝ → ℂ := fun θ => -1 + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
 have q9 : 0 < α := by
  rw [← Real.arccos_one]
  exact Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
 have v8 : α < π / 2 := Real.arccos_lt_pi_div_two.mpr (by linarith)
 have q4 : ∀ θ ∈ Ioo (-α) α, q10 θ ∈ ball (0 : ℂ) 1 := by
  intro θ w13
  have q18 : |θ| < α := abs_lt.mpr w13
  have q21 : r / 2 < Real.cos θ := by
   rw [← Real.cos_abs, ← Real.cos_arccos (by linarith : -1 ≤ r / 2) (by linarith : r / 2 ≤ 1)]
   exact Real.strictAntiOn_cos ⟨abs_nonneg θ, by linarith [Real.pi_pos]⟩
    ⟨q9.le, by linarith [Real.pi_pos]⟩ q18
  rw [mem_ball, dist_zero_right]
  have q16 : ‖q10 θ‖ ^ 2 < 1 := by
   rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
   simp only [q10, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, Complex.add_im, Complex.neg_im,
    Complex.one_im, Complex.mul_im, neg_zero, zero_add, add_zero]
   have q22 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
   have q20 : r * r < 2 * r * Real.cos θ := by nlinarith
   nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  nlinarith [norm_nonneg (q10 θ)]
 have v4 :
   ∫⁻ θ in Ioo (-α) α, ENNReal.ofReal (r * ‖deriv g (q10 θ)‖ ^ 2) <
    ENNReal.ofReal (ε ^ 2 / (π * r)) := by
  have w17 : Ioo (-α) α ⊆ Ioo (-π) π := fun θ w13 =>
   ⟨by linarith [w13.1, v8, Real.pi_pos], by linarith [w13.2, v8, Real.pi_pos]⟩
  have v16 :
    ∫⁻ θ in Ioo (-α) α, ENNReal.ofReal (r * ‖deriv g (q10 θ)‖ ^ 2) =
     ∫⁻ θ in Ioo (-α) α,
      ENNReal.ofReal r * Φ (-1 + Complex.polarCoord.symm (r, θ)) := by
   refine setLIntegral_congr_fun measurableSet_Ioo fun θ w13 => ?_
   have v17 : -1 + Complex.polarCoord.symm (r, θ) = q10 θ := by
    simp [q10, Complex.polarCoord_symm_apply, Complex.exp_ofReal_mul_I]
   rw [v17, ENNReal.ofReal_mul q19.le]
   simp [Φ, q4 θ w13]
  rw [v16]
  exact lt_of_le_of_lt (MeasureTheory.lintegral_mono_set w17) w7
 have q13 :=
  zc11 v7 q19 w9 w21 v4
 refine ⟨r, hr, ?_⟩
 ·intro v6 w6 q6 q7
  let w10 : ℂ := (-ζ)⁻¹ * v6
  let q11 : ℂ := (-ζ)⁻¹ * q6
  have q8 : ∀ z ∈ ball (0 : ℂ) 1 ∩ sphere ζ r,
    (-ζ)⁻¹ * z ∈ ball (0 : ℂ) 1 ∩ sphere (-1 : ℂ) r := by
   intro z hz
   refine ⟨?_, ?_⟩
   ·have v19 := hz.1
    simp only [mem_ball, dist_zero_right, norm_mul, norm_inv, v2, inv_one, one_mul] at v19 ⊢
    exact v19
   ·have w19 := hz.2
    rw [mem_sphere, dist_eq_norm] at w19 ⊢
    have q15 : (-ζ)⁻¹ * z - (-1 : ℂ) = (-ζ)⁻¹ * (z - ζ) := by
     rw [mul_sub]
     congr 1
     rw [eq_inv_mul_iff_mul_eq₀ q5]
     ring
    rw [q15, norm_mul, norm_inv, v2, inv_one, one_mul]
    exact w19
  have w11 : g w10 = f v6 := by
   dsimp only [g, w10]
   rw [← mul_assoc, mul_inv_cancel₀ q5, one_mul]
  have v12 : g q11 = f q6 := by
   dsimp only [g, q11]
   rw [← mul_assoc, mul_inv_cancel₀ q5, one_mul]
  rw [← w11, ← v12]
  exact q13 w10 (q8 v6 w6) q11 (q8 q6 q7)
end OMA.S_mo_428998.ModHardy
end
section
open OMA.S_mo_428998
open scoped Topology unitInterval OnePoint Real
open Set Filter
namespace OMA.S_mo_428998.Pair
noncomputable def zb2 : ℂ := Real.pi * Complex.I
lemma half_ne : zb2 ≠ 0 := by
 unfold zb2
 exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
lemma zf25 : Complex.exp zb2 = -1 := Complex.exp_pi_mul_I
lemma za13 (z : ℂ) : Complex.exp (z + zb2) = - Complex.exp z := by
 rw [Complex.exp_add, zf25, mul_neg_one]
structure Lift (h : ℂ ≃ₜ ℂ) where
 L : ℂ × ℂ → ℂ
 cont : Continuous L
 lift : ∀ x u, Complex.exp (L (x,u)) = h (x + Complex.exp u) - h x
lemma zg25 (h : ℂ ≃ₜ ℂ) : Nonempty (Lift h) := by
 let f : ℂ × ℂ → ℂ := fun q => h (q.1 + Complex.exp q.2) - h q.1
 have fc : Continuous f := by unfold f; fun_prop
 have nz (q : ℂ × ℂ) : f q ≠ 0 := by
  intro he
  have hq : q.1 + Complex.exp q.2 = q.1 := h.injective (sub_eq_zero.mp he)
  exact Complex.exp_ne_zero _ (add_left_cancel (hq.trans (add_zero q.1).symm))
 obtain ⟨L, ⟨_,he⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
  (⟨f,fc⟩ : C(ℂ × ℂ, ℂ)) (a₀ := (0,0)) (Complex.exp_log (nz (0,0))) nz
 exact ⟨⟨L, L.continuous, fun x u => congrFun he (x,u)⟩⟩
variable {h : ℂ ≃ₜ ℂ}
lemma Lift.swap (F : Lift h) : ∃ k : ℤ, ∀ x u : ℂ,
  F.L (x + Complex.exp u, u + zb2) = F.L (x,u) + k * zb2 := by
 let d : ℂ × ℂ → ℂ := fun q =>
  F.L (q.1 + Complex.exp q.2, q.2 + zb2) - F.L q
 have dc : Continuous d :=
  (F.cont.comp ((continuous_fst.add continuous_snd.cexp).prodMk
   (continuous_snd.add continuous_const))).sub F.cont
 have de (q : ℂ × ℂ) : Complex.exp (d q) = -1 := by
  obtain ⟨x,u⟩ := q
  have hn : h (x + Complex.exp u) - h x ≠ 0 :=
   F.lift x u ▸ Complex.exp_ne_zero (F.L (x,u))
  simp only [d, Complex.exp_sub, F.lift, za13, add_neg_cancel_right]
  rw [← neg_sub, neg_div, div_self hn]
 obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp ((de (0,0)).trans zf25.symm)
 refine ⟨1 + 2*n, fun x u => ?_⟩
 have hd : d (x,u) = d (0,0) := Complex.isCoveringMap_exp.const_of_comp dc
  (fun a b => Subtype.ext ((de a).trans (de b).symm)) _ _
 rw [hn] at hd
 dsimp only [d, zb2] at hd ⊢
 push_cast
 linear_combination hd
lemma Lift.period (F : Lift h) {k : ℤ} (s : ∀ x u : ℂ,
  F.L (x + Complex.exp u, u + zb2) = F.L (x,u) + k * zb2)
  (x u : ℂ) (n : ℤ) :
  F.L (x, u + n * (2 * zb2)) = F.L (x,u) + n * (2 * zb2) * k := by
 have v2 (u : ℂ) : F.L (x,u + 2 * zb2) = F.L (x,u) + 2 * zb2 * k := by
  have e := s (x + Complex.exp u) (u + zb2)
  rw [za13, add_neg_cancel_right, s, add_assoc u, ← two_mul] at e
  rw [e]; ring
 induction n using Int.induction_on with
 | zero => simp
 | succ n ih =>
  push_cast at ih ⊢
  rw [add_mul, one_mul, ← add_assoc, v2, ih]
  ring
 | pred n ih =>
  push_cast at ih ⊢
  have e := v2 (u + (-(n : ℂ) - 1) * (2 * zb2))
  rw [show u + (-(n : ℂ) - 1) * (2 * zb2) + 2 * zb2 =
   u + -(n : ℂ) * (2 * zb2) by ring, ih] at e
  linear_combination -e
lemma Lift.sign (F : Lift h) {k : ℤ} (s : ∀ x u : ℂ,
  F.L (x + Complex.exp u, u + zb2) = F.L (x,u) + k * zb2) :
  k = 1 ∨ k = -1 := by
 obtain ⟨G⟩ := zg25 h.symm
 obtain ⟨m,t⟩ := G.swap
 let d : ℂ → ℂ := fun u => G.L (h 0, F.L (0,u)) - u
 have dc : Continuous d :=
  (G.cont.comp (continuous_const.prodMk (F.cont.comp
   (continuous_const.prodMk continuous_id)))).sub continuous_id
 have de (u : ℂ) : Complex.exp (d u) = 1 := by
  simp [d, Complex.exp_sub, G.lift, F.lift, Complex.exp_ne_zero]
 have hd : d (2 * zb2) = d 0 := Complex.isCoveringMap_exp.const_of_comp dc
  (fun a b => Subtype.ext ((de a).trans (de b).symm)) _ _
 have p := F.period s 0 0 1
 simp only [Int.cast_one, one_mul, zero_add] at p
 dsimp only [d] at hd
 rw [p, mul_comm (2 * zb2), G.period t] at hd
 have e : (k : ℂ) * m = 1 := by
  apply mul_right_cancel₀ half_ne
  linear_combination hd / 2
 have ek : k * m = 1 := by exact_mod_cast e
 exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨m,ek.symm⟩)
lemma Lift.branch (F : Lift h) {k : ℤ} (s : ∀ x u : ℂ,
  F.L (x + Complex.exp u, u + zb2) = F.L (x,u) + k * zb2) :
  ∃ B : ℂ × ℂ → ℂ, (∀ q, q.2 ≠ 0 → ContinuousAt B q) ∧
   ∀ x u, B (x, Complex.exp u) = F.L (x,u) - k*u := by
 let B : ℂ × ℂ → ℂ := fun q => F.L (q.1, Complex.log q.2) - k * Complex.log q.2
 have hb (x u : ℂ) : B (x, Complex.exp u) = F.L (x,u) - k*u := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero u))
  rw [mul_assoc (2 : ℂ) _ Complex.I] at hn
  change Complex.log (Complex.exp u) = u + n * (2 * zb2) at hn
  dsimp only [B]
  rw [hn, F.period s]; ring
 refine ⟨B, ?_, hb⟩
 rintro ⟨x,v⟩ hv
 obtain ⟨u,rfl⟩ : ∃ u, Complex.exp u = v := ⟨_,Complex.exp_log hv⟩
 let P := Prod.map (id : ℂ → ℂ) Complex.exp
 have op : IsOpenMap P := IsOpenMap.id.prodMap Complex.isOpenMap_exp
 have v2 : Continuous (B ∘ P) := by
  have b : B ∘ P = fun q => F.L q - k * q.2 := funext fun q => hb _ _
  rw [b]
  exact F.cont.sub (continuous_const.mul continuous_snd)
 exact (tendsto_map'_iff.mpr (v2.tendsto (x,u))).mono_left (op.nhds_le (x,u))
structure Selection (X : Type*) [TopologicalSpace X] where
 R : X → X → Prop
 op : IsOpen {q : X × X | R q.1 q.2}
 asymm : ∀ {x y}, R x y → ¬R y x
 total : ∀ {x y}, x ≠ y → R x y ∨ R y x
lemma Lift.selection (F : Lift h) (s : ∀ x u : ℂ,
  F.L (x + Complex.exp u, u + zb2) = F.L (x,u) + (-1 : ℤ) * zb2)
  {X : Type*} [TopologicalSpace X] [T2Space X] (f : X → ℂ) (cf : Continuous f)
  (fi : Function.Injective f) (v3 : ∀ x, h (f x) = f x) : Nonempty (Selection X) := by
 obtain ⟨B,bc,hb⟩ := F.branch s
 let a : X × X → ℂ × ℂ := fun q => (f q.1, f q.2 - f q.1)
 have ac : Continuous a := by unfold a; fun_prop
 let r : X × X → ℂ := fun q => Complex.exp (B (a q) / 2) / (a q).2
 have nz {x y : X} (ne : x ≠ y) : (a (x,y)).2 ≠ 0 :=
  sub_ne_zero.mpr (fi.ne ne.symm)
 have v2 {x y : X} (ne : x ≠ y) : r (y,x) = - r (x,y) := by
  obtain ⟨u,hu⟩ : ∃ u, Complex.exp u = f y - f x := ⟨_, Complex.exp_log (nz ne)⟩
  have w3 : B (f y, f x - f y) = B (f x, f y - f x) := by
   have he := hb (f x + Complex.exp u) (u + zb2)
   rw [s, za13, hu, add_sub_cancel, neg_sub] at he
   rw [he, ← hu, hb]
   push_cast
   ring
  dsimp only [r,a]
  rw [w3, ← neg_sub (f y) (f x), div_neg]
 have q4 {x y : X} (ne : x ≠ y) : r (x,y) = 1 ∨ r (x,y) = -1 := by
  obtain ⟨u,hu⟩ : ∃ u, Complex.exp u = f y - f x := ⟨_,Complex.exp_log (nz ne)⟩
  have e : r (x,y) ^ 2 = (1 : ℂ) ^ 2 := by
   dsimp only [r,a]
   rw [div_pow, ← Complex.exp_nat_mul, show (↑(2 : ℕ) : ℂ) = 2 by norm_num, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
    ← hu, hb]
   push_cast
   rw [neg_one_mul, sub_neg_eq_add, Complex.exp_add, F.lift, hu,
    add_sub_cancel, v3, v3, sq, div_self (mul_ne_zero (nz ne) (nz ne)), one_pow]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp e
 refine ⟨⟨fun x y => x ≠ y ∧ 0 < (r (x,y)).re, ?_, ?_, ?_⟩⟩
 ·apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,y⟩ ⟨ne,hpos⟩
  have rc : ContinuousAt r (x,y) :=
   (((bc _ (nz ne)).comp ac.continuousAt).div_const 2).cexp.div
    ac.snd.continuousAt (nz ne)
  have hn : {q : X × X | q.1 ≠ q.2} ∈ 𝓝 (x,y) := (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds ne
  exact Filter.inter_mem hn
   ((Complex.continuous_re.continuousAt.comp rc) (Ioi_mem_nhds hpos))
 ·rintro x y ⟨ne,hx⟩ ⟨_,hy⟩
  rw [v2 ne, Complex.neg_re] at hy
  exact (not_lt_of_ge (neg_nonpos.mpr hx.le)) hy
 ·intro x y ne
  rcases q4 ne with e|e
  ·exact Or.inl ⟨ne,by simp [e]⟩
  ·exact Or.inr ⟨ne.symm,by simp [v2 ne,e]⟩
lemma zb27 (z w : ℂ) (t : I) :
  min ‖z‖ ‖z * Complex.exp w‖ ≤ ‖z * Complex.exp ((t : ℝ) * w)‖ ∧
  ‖z * Complex.exp ((t : ℝ) * w)‖ ≤ max ‖z‖ ‖z * Complex.exp w‖ := by
 simp only [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
 have H (x y : ℝ) (le : x ≤ y) :
   ‖z‖ * Real.exp x ≤ ‖z‖ * Real.exp y :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le) (norm_nonneg _)
 rcases le_total 0 w.re with hw|hw
 ·have a := H 0 ((t : ℝ) * w.re) (mul_nonneg t.2.1 hw)
  rw [Real.exp_zero, mul_one] at a
  exact ⟨(min_le_left _ _).trans a, (H _ _ (mul_le_of_le_one_left hw t.2.2)).trans
   (le_max_right _ _)⟩
 ·have a := H ((t : ℝ) * w.re) 0 (mul_nonpos_of_nonneg_of_nonpos t.2.1 hw)
  rw [Real.exp_zero, mul_one] at a
  exact ⟨(min_le_right _ _).trans (H _ _ (by nlinarith [t.2.2])), a.trans (le_max_left _ _)⟩
lemma zc24 (F : I × ℂ → ℂ) (c : Continuous F)
  (v2 : ∀ t : I, Tendsto F (𝓝 t ×ˢ cocompact ℂ) (cocompact ℂ)) :
  Continuous (fun p : I × OnePoint ℂ => OnePoint.map (fun x => F (p.1,x)) p.2) := by
 apply continuous_iff_continuousAt.mpr
 rintro ⟨t,q⟩
 cases q with
 | coe z =>
  rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_coe_eq, prod_map_right, tendsto_map'_iff]
  have ht := (OnePoint.continuous_coe.comp c).tendsto (t,z)
  rw [nhds_prod_eq] at ht
  exact ht
 | infty =>
  rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_infty_eq, prod_sup, tendsto_sup,
   prod_map_right, prod_pure, tendsto_map'_iff, tendsto_map'_iff]
  refine ⟨?_, tendsto_const_nhds⟩
  have e : Tendsto ((↑) : ℂ → OnePoint ℂ) (cocompact ℂ) (𝓝 ∞) := by
   simpa only [coclosedCompact_eq_cocompact] using (OnePoint.tendsto_coe_infty (X := ℂ))
  rw [coclosedCompact_eq_cocompact]
  exact e.comp (v2 t)
lemma zc22 (h : ℂ ≃ₜ ℂ) (b : ℂ → ℂ) (bc : ∀ z ≠ 0, ContinuousAt b z)
  (e : ∀ z, z * Complex.exp (b z) = h z - h 0) :
  ContinuousMap.Homotopic (ContinuousMap.id (OnePoint ℂ))
   (⟨h.onePointCongr, h.onePointCongr.continuous⟩ : C(OnePoint ℂ, OnePoint ℂ)) := by
 let g : I × ℂ → ℂ := fun p => p.2 * Complex.exp ((p.1 : ℝ) * b p.2)
 have bound (p : I × ℂ) : min ‖p.2‖ ‖h p.2 - h 0‖ ≤ ‖g p‖ ∧
   ‖g p‖ ≤ max ‖p.2‖ ‖h p.2 - h 0‖ := by
  rw [← e]
  exact zb27 p.2 _ p.1
 have gc : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,z⟩
  by_cases hz : z = 0
  ·subst z
   have ac : Continuous (fun p : I × ℂ => max ‖p.2‖ ‖h p.2 - h 0‖) := by fun_prop
   have al := ac.tendsto (t,0)
   simp only [norm_zero, sub_self, max_self] at al
   change Tendsto g _ (𝓝 (g (t,0)))
   rw [show g (t,0) = 0 by simp [g]]
   exact squeeze_zero_norm (fun p => (bound p).2) al
  ·have c1 : Continuous (fun p : I × ℂ => ((p.1 : ℝ) : ℂ)) := by fun_prop
   exact continuousAt_snd.mul (c1.continuousAt.mul ((bc z hz).comp (f := @Prod.snd I ℂ) continuousAt_snd)).cexp
 let f : I × ℂ → ℂ := fun p => g p + (p.1 : ℝ) * h 0
 have fc : Continuous f := by unfold f; fun_prop
 have v2 (t : I) : Tendsto f (𝓝 t ×ˢ cocompact ℂ) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded,
   Metric.cobounded_eq_cocompact]
  have hh : Tendsto h (cocompact ℂ) (cocompact ℂ) := h.isClosedEmbedding.tendsto_cocompact
  refine tendsto_atTop.2 fun r => ?_
  have st : Tendsto (@Prod.snd I ℂ) (𝓝 t ×ˢ cocompact ℂ) (cocompact ℂ) := tendsto_snd
  filter_upwards [(tendsto_norm_cocompact_atTop.comp st).eventually_ge_atTop (r + ‖h 0‖),
   (tendsto_norm_cocompact_atTop.comp (hh.comp st)).eventually_ge_atTop (r + 2 * ‖h 0‖)]
   with p a d
  have lo : r + ‖h 0‖ ≤ ‖g p‖ := by
   refine le_trans (le_min a ?_) (bound p).1
   change r + 2 * ‖h 0‖ ≤ ‖h p.2‖ at d
   linarith [norm_sub_norm_le (h p.2) (h 0)]
  have up : ‖((p.1 : ℝ) : ℂ) * h 0‖ ≤ ‖h 0‖ := by
   rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.1.2.1]
   exact mul_le_of_le_one_left (norm_nonneg _) p.1.2.2
  have v3 := norm_sub_norm_le (g p) (-((p.1 : ℝ) * h 0))
  rw [norm_neg, sub_neg_eq_add] at v3
  change r ≤ ‖g p + (p.1 : ℝ) * h 0‖
  linarith
 refine ⟨{
  toFun := fun p => OnePoint.map (fun z => f (p.1,z)) p.2
  continuous_toFun := zc24 f fc v2
  map_zero_left := ?_
  map_one_left := ?_ }⟩
 ·intro x
  cases x with
  | infty => rfl
  | coe z => simp [f,g]
 ·intro x
  cases x with
  | infty => rfl
  | coe z =>
   change (↑(f (1,z)) : OnePoint ℂ) = ↑(h z)
   simp [f,g,e]
noncomputable def zb8 : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ where
 toFun v := ⟨v 0, v 1⟩
 invFun z := (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => match i with | 0 => z.re | 1 => z.im)
 left_inv v := by
  ext i
  fin_cases i <;> rfl
 right_inv z := by
  apply Complex.ext <;> rfl
 continuous_toFun := by
  have h1 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1)) :=
   (EuclideanSpace.proj (0 : Fin 2)).continuous.prodMk (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact Complex.equivRealProdCLM.symm.continuous.comp h1
 continuous_invFun := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  ·exact Complex.continuous_re
  ·exact Complex.continuous_im
noncomputable def za9 (p : S2) : ({p}ᶜ : Set S2) ≃ₜ ℂ := by
 haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  Fact.mk (by simp)
 let st := stereographic' 2 p
 have v3 : st.source = ({p}ᶜ : Set S2) := stereographic'_source p
 have v2 : st.target = Set.univ := stereographic'_target p
 exact (Homeomorph.setCongr v3.symm).trans
  ((st.toHomeomorphSourceTarget).trans
   ((Homeomorph.setCongr v2).trans ((Homeomorph.Set.univ _).trans zb8)))
lemma Lift.plus (F : Lift h) (s : ∀ x u : ℂ,
  F.L (x + Complex.exp u, u + zb2) = F.L (x,u) + (1 : ℤ) * zb2) :
  ContinuousMap.Homotopic (ContinuousMap.id (OnePoint ℂ))
   (⟨h.onePointCongr, h.onePointCongr.continuous⟩ : C(OnePoint ℂ, OnePoint ℂ)) := by
 obtain ⟨B,bc,hb⟩ := F.branch s
 refine zc22 h (fun z => B (0,z))
  (fun z hz => (bc (0,z) hz).comp (f := fun z => (0,z)) (by fun_prop)) ?_
 intro z
 by_cases hz : z = 0
 ·simp [hz]
 obtain ⟨u,rfl⟩ : ∃ u, Complex.exp u = z := ⟨_,Complex.exp_log hz⟩
 rw [hb, Int.cast_one, one_mul, Complex.exp_sub, F.lift, zero_add,
  mul_div_cancel₀ _ (Complex.exp_ne_zero u)]
theorem zb21 (H : S2 ≃ₜ S2) (v3 : IsOrientationReversing H) (p : S2) (hp : H p = p)
  {X : Type*} [TopologicalSpace X] [T2Space X] (f : X → S2) (cf : Continuous f) (fi : Function.Injective f)
  (w4 : ∀ x, H (f x) = f x) (q4 : ∀ x, f x ≠ p) : Nonempty (Selection X) := by
 let P := ({p}ᶜ : Set S2)
 let e : P ≃ₜ ℂ := za9 p
 let i : ℂ → S2 := fun z => (e.symm z).1
 have hi : Topology.IsEmbedding i := Topology.IsEmbedding.subtypeVal.comp e.symm.isEmbedding
 have ri : range i = P := by
  ext x
  exact ⟨by rintro ⟨z,rfl⟩; exact (e.symm z).2, fun hx =>
   ⟨e ⟨x,hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩⟩
 let E : OnePoint ℂ ≃ₜ S2 := OnePoint.equivOfIsEmbeddingOfRangeEq p i hi ri
 let K : P ≃ₜ P := H.subtype (p := fun x => x ∈ P) (q := fun x => x ∈ P)
  (fun x => by
   change x ≠ p ↔ H x ≠ p
   conv_rhs => rhs; rw [← hp]
   exact H.injective.ne_iff.symm)
 let g := e.symm.trans (K.trans e)
 have v2 (z : OnePoint ℂ) : E (g.onePointCongr z) = H (E z) := by
  cases z with
  | infty => exact hp.symm
  | coe z => exact congrArg Subtype.val (e.symm_apply_apply (K (e.symm z)))
 obtain ⟨G⟩ := zg25 g
 obtain ⟨k,hk⟩ := G.swap
 rcases G.sign hk with rfl | rfl
 ·exfalso
  apply v3
  let u : C(OnePoint ℂ,S2) := ⟨E,E.continuous⟩
  let v : C(S2,OnePoint ℂ) := ⟨E.symm,E.symm.continuous⟩
  let w : C(OnePoint ℂ,OnePoint ℂ) := ⟨g.onePointCongr,g.onePointCongr.continuous⟩
  have w3 : (u.comp (w.comp v)).Homotopic (u.comp ((ContinuousMap.id _).comp v)) :=
   (ContinuousMap.Homotopic.refl u).comp ((G.plus hk).symm.comp (ContinuousMap.Homotopic.refl v))
  have eq : u.comp (w.comp v) = (⟨H,H.continuous⟩ : C(S2,S2)) :=
   ContinuousMap.ext fun x => (v2 (E.symm x)).trans (congrArg H (E.apply_symm_apply x))
  have v4 : u.comp ((ContinuousMap.id _).comp v) = ContinuousMap.id S2 :=
   ContinuousMap.ext fun x => E.apply_symm_apply x
  rwa [eq,v4] at w3
 ·let j : X → P := fun x => ⟨f x,q4 x⟩
  have jc : Continuous j := cf.subtype_mk _
  have ji : Function.Injective j := fun _ _ he => fi (congrArg Subtype.val he)
  refine G.selection hk (e ∘ j) (e.continuous.comp jc) (e.injective.comp ji) ?_
  intro x
  change e (K (e.symm (e (j x)))) = e (j x)
  rw [e.symm_apply_apply]
  exact congrArg e (Subtype.ext (w4 x))
end OMA.S_mo_428998.Pair
namespace OMA.S_mo_428998.Pair
namespace Selection
variable {X : Type*} [TopologicalSpace X] (s : Selection X) (p : ℕ → X)
def dual : Selection X where
 R x y := s.R y x
 op := s.op.preimage continuous_swap
 asymm := fun h => s.asymm h
 total := fun h => (s.total h).symm
lemma irr (x : X) : ¬ s.R x x := fun h => s.asymm h h
lemma near {x y : X} (h : s.R x y) : ∀ᶠ w in 𝓝 x, s.R w y :=
 (s.op.preimage (continuous_id.prodMk (continuous_const (y := y)))).mem_nhds h
open scoped Classical in
noncomputable def side (x y : X) : ℤ :=
 if s.R x y then -1 else if s.R y x then 1 else 0
lemma side_self (x : X) : s.side x x = 0 := by simp [side,s.irr]
lemma side_left {x y : X} (h : s.R x y) : s.side x y = -1 := by simp [side,h]
lemma side_right {x y : X} (h : s.R y x) : s.side x y = 1 := by simp [side,h,s.asymm h]
lemma side_bounds (x y : X) : -1 ≤ s.side x y ∧ s.side x y ≤ 1 := by
 unfold side
 split_ifs <;> decide
lemma ze28 (x y : X) : s.dual.side x y = -s.side x y := by
 rcases eq_or_ne x y with rfl|h
 ·rw [side_self,side_self,neg_zero]
 rcases s.total h with a|a
 ·rw [s.side_left a, s.dual.side_right a]; norm_num
 ·rw [s.side_right a, s.dual.side_left a]
noncomputable def key : ℕ → X → ℤ
 | 0 => fun _ => 0
 | n+1 => fun x => 3 * key n x + if key n x = key n (p n) then s.side x (p n) else 0
lemma zf16 (n : ℕ) (x : X) : s.dual.key p n x = -s.key p n x := by
 induction n generalizing x with
 | zero => simp [key]
 | succ n ih =>
  simp only [key,ih,neg_inj,ze28]
  split <;> ring
lemma span (n : ℕ) (x : X) :
  3 * s.key p n x - 1 ≤ s.key p (n+1) x ∧ s.key p (n+1) x ≤ 3 * s.key p n x + 1 := by
 have := s.side_bounds x (p n)
 simp only [key]
 split <;> omega
lemma preserve {x y : X} {i j : ℕ} (ij : i ≤ j)
  (h : s.key p i x < s.key p i y) : s.key p j x < s.key p j y := by
 induction j, ij using Nat.le_induction with
 | base => exact h
 | succ n _ ih =>
  have a := s.span p n x
  have b := s.span p n y
  omega
lemma prior {x y : X} {i j : ℕ} (ij : i ≤ j)
  (h : s.key p j x = s.key p j y) : s.key p i x = s.key p i y := by
 exact le_antisymm (le_of_not_gt fun lt => (s.preserve p ij lt).ne h.symm)
  (le_of_not_gt fun lt => (s.preserve p ij lt).ne h)
lemma update {x : X} {i : ℕ} (h : s.key p i x = s.key p i (p i)) :
  s.key p (i+1) x = 3 * s.key p i (p i) + s.side x (p i) := by
 simp only [key,h,if_true]
lemma pivot {x : X} {i j : ℕ} (ij : i < j)
  (h : s.key p j x = s.key p j (p i)) : x = p i := by
 have e := s.prior p ij h
 rw [s.update p (s.prior p ij.le h), s.update p rfl, s.side_self] at e
 by_contra ne
 rcases s.total ne with a|a
 ·rw [s.side_left a] at e; omega
 ·rw [s.side_right a] at e; omega
lemma first {x y : X} (h : ∃ n, s.key p n x < s.key p n y) :
  ∃ i, s.key p i x = s.key p i (p i) ∧ s.key p i y = s.key p i (p i) ∧
   s.side x (p i) < s.side y (p i) ∧ s.key p (i+1) x < s.key p (i+1) y := by
 classical
 obtain ⟨n,hn⟩ := h
 induction n with
 | zero => simp [key] at hn
 | succ i ih =>
  rcases lt_trichotomy (s.key p i x) (s.key p i y) with a|a|a
  ·exact ih a
  ·have e : s.key p i x = s.key p i (p i) := by
    by_contra ne
    simp only [key, ← a, if_neg ne] at hn
    exact lt_irrefl _ hn
   refine ⟨i,e,a.symm.trans e,?_,hn⟩
   rw [s.update p e, s.update p (a.symm.trans e)] at hn
   omega
  ·exact ((s.preserve p (Nat.le_succ i) a).not_ge hn.le).elim
lemma stable (x : X) (i : ℕ) (h : ∀ j < i, x ≠ p j) :
  ∀ᶠ w in 𝓝 x, s.key p i w = s.key p i x := by
 induction i with
 | zero => exact Eventually.of_forall fun _ => rfl
 | succ i ih =>
  have b : ∀ᶠ w in 𝓝 x, s.side w (p i) = s.side x (p i) := by
   rcases s.total (h i (Nat.lt_succ_self i)) with l|l
   ·filter_upwards [s.near l] with w hw
    rw [s.side_left hw, s.side_left l]
   ·filter_upwards [s.dual.near l] with w hw
    rw [s.side_right hw, s.side_right l]
  filter_upwards [ih (fun j hj => h j (by omega)), b] with w e e'
  simp only [key,e,e']
lemma shield [CompactSpace X] {x y : X} (h : s.R x y) :
  ∀ᶠ w in 𝓝 x, ∀ q, ¬s.R q x → ¬s.R q y → s.R w q := by
 let C : Set (X × X) := {u | ¬s.R u.2 x ∧ ¬s.R u.2 y ∧ ¬s.R u.1 u.2}
 have cl : IsClosed C :=
  (s.op.preimage (continuous_snd.prodMk (continuous_const (y := x)))).isClosed_compl.inter
   ((s.op.preimage (continuous_snd.prodMk (continuous_const (y := y)))).isClosed_compl.inter
    s.op.isClosed_compl)
 have v2 : x ∉ Prod.fst '' C := by
  rintro ⟨⟨w,q⟩, ⟨qx,qy,wq⟩, rfl⟩
  rcases eq_or_ne w q with rfl|ne
  ·exact qy h
  ·exact wq ((s.total ne).resolve_right qx)
 filter_upwards [(isClosedMap_fst_of_compactSpace C cl).isOpen_compl.mem_nhds v2]
  with w hw q qx qy
 exact by_contra fun hq => hw ⟨(w,q),⟨qx,qy,hq⟩,rfl⟩
def Tie (x y : X) : Prop := ∀ n, s.key p n x = s.key p n y
def Before (x y : X) : Prop :=
 (∃ n, s.key p n x < s.key p n y) ∨ s.Tie p x y ∧ s.R x y
lemma zd24 (x y : X) : s.dual.Before p x y ↔ s.Before p y x := by
 simp only [Before,Tie,zf16,neg_lt_neg_iff,neg_inj]
 simp only [dual,eq_comm]
lemma tie_le [CompactSpace X] {x y : X} (h : s.R x y) (e : s.Tie p x y) :
  ∀ᶠ w in 𝓝 x, ∀ n, s.key p n w ≤ s.key p n y := by
 filter_upwards [s.shield h] with w hw n
 by_contra! bad
 obtain ⟨i,ey,_,lt,_⟩ := s.first p ⟨n,bad⟩
 have qy : ¬s.R (p i) y := by
  intro a
  rw [s.side_right a] at lt
  exact (s.side_bounds w (p i)).2.not_gt lt
 have qx : ¬s.R (p i) x := by
  intro a
  have eq := e (i+1)
  rw [s.update p ((e i).trans ey), s.update p ey,s.side_right a] at eq
  have := s.side_bounds w (p i)
  omega
 rw [s.side_left (hw _ qx qy)] at lt
 exact (s.side_bounds y (p i)).1.not_gt lt
lemma tied_trans [CompactSpace X] (hd : DenseRange p) {x y z : X}
  (e : s.Tie p x y) (d : s.Tie p y z) (xy : s.R x y) (yz : s.R y z) : s.R x z := by
 by_contra bad
 have zx : s.R z x := (s.total (show x ≠ z from fun eq => s.asymm xy (eq ▸ yz))).resolve_left bad
 have ez : s.dual.Tie p x z := fun n => by rw [zf16,zf16,e n,d n]
 obtain ⟨_, ⟨i,rfl⟩,a,b⟩ := hd.inter_nhds_nonempty
  (Filter.inter_mem (s.tie_le p xy e) (s.dual.tie_le p zx ez))
 have eq (n : ℕ) : s.key p n x = s.key p n (p i) := by
  have l := a n
  have r := b n
  rw [zf16,zf16,neg_le_neg_iff,← d n, ← e n] at r
  rw [← e n] at l
  exact le_antisymm r l
 have hx := s.pivot p (Nat.lt_succ_self i) (eq _)
 have hy := s.pivot p (Nat.lt_succ_self i) ((e _).symm.trans (eq _))
 exact s.irr _ ((hx.trans hy.symm) ▸ xy)
lemma before_le {x y : X} (h : s.Before p x y) (i : ℕ) : s.key p i x ≤ s.key p i y := by
 rcases h with ⟨j,l⟩|⟨t,_⟩
 ·rcases le_total j i with a|a
  ·exact (s.preserve p a l).le
  exact le_of_not_gt fun h => l.not_ge (s.preserve p a h).le
 ·exact (t i).le
lemma trich (x y : X) : s.Before p x y ∨ x = y ∨ s.Before p y x := by
 by_cases xy : ∃ n, s.key p n x < s.key p n y
 ·exact Or.inl (Or.inl xy)
 by_cases yx : ∃ n, s.key p n y < s.key p n x
 ·exact Or.inr (Or.inr (Or.inl yx))
 have e : s.Tie p x y := fun n => le_antisymm (le_of_not_gt fun lt => yx ⟨n,lt⟩)
  (le_of_not_gt fun lt => xy ⟨n,lt⟩)
 rcases eq_or_ne x y with rfl|ne
 ·exact Or.inr (Or.inl rfl)
 rcases s.total ne with a|a
 ·exact Or.inl (Or.inr ⟨e,a⟩)
 ·exact Or.inr (Or.inr (Or.inr ⟨fun n => (e n).symm,a⟩))
lemma strict [CompactSpace X] (hd : DenseRange p) : IsStrictTotalOrder X (s.Before p) where
 irrefl x := by
  rintro (⟨n,h⟩|⟨_,h⟩)
  ·exact lt_irrefl _ h
  ·exact s.irr _ h
 trans x y z a b := by
  have v2 := s.before_le p a
  have v3 := s.before_le p b
  rcases a with ⟨n,l⟩|⟨t,r⟩
  ·exact Or.inl ⟨n,l.trans_le (v3 n)⟩
  rcases b with ⟨n,l⟩|⟨u,q⟩
  ·exact Or.inl ⟨n,(v2 n).trans_lt l⟩
  exact Or.inr ⟨fun n => (t n).trans (u n),s.tied_trans p hd t u r q⟩
 trichotomous a b u v := ((s.trich p a b).resolve_left u).resolve_right v
lemma lower [CompactSpace X] (y : X) : IsOpen {x | s.Before p x y} := by
 apply isOpen_iff_mem_nhds.mpr
 intro x hxy
 have v2 (w : X) (r : s.R w y) (le : ∀ n, s.key p n w ≤ s.key p n y) :
   s.Before p w y := by
  by_cases t : ∃ n, s.key p n w < s.key p n y
  ·exact Or.inl t
  exact Or.inr ⟨fun n => (le n).eq_of_not_lt (fun a => t ⟨n,a⟩), r⟩
 rcases hxy with dif | ⟨e,r⟩
 ·obtain ⟨i,ex,ey,lt,w3⟩ := s.first p dif
  have v3 : ∀ j < i, x ≠ p j := by
   intro j l he
   have eq : s.key p i y = s.key p i (p j) := (ey.trans ex.symm).trans (congrArg _ he)
   have dy := s.pivot p l eq
   rw [he,dy] at lt
   exact lt_irrefl _ lt
  rcases eq_or_ne x (p i) with rfl|ne
  ·rw [s.side_self] at lt
   have r : s.R (p i) y := by
    by_contra no
    unfold side at lt
    split_ifs at lt <;> omega
   filter_upwards [s.near r, s.shield r, s.stable p (p i) i v3] with w hw sw ew
   apply v2 w hw
   intro n
   by_contra! bad
   obtain ⟨j,dy,_,lj,dj⟩ := s.first p ⟨n,bad⟩
   have qy : ¬s.R (p j) y := by
    intro a
    rw [s.side_right a] at lj
    exact (s.side_bounds w _).2.not_gt lj
   have ij : i < j := by
    rcases lt_trichotomy i j with a|a|a
    ·exact a
    ·exact (qy (a ▸ r)).elim
    ·exact ((s.preserve p a dj).ne (ey.trans ew.symm)).elim
   have ep := s.prior p ij dy
   rw [s.update p ey,s.update p ((s.prior p ij.le dy).symm.trans ey)] at ep
   have qp : ¬s.R (p j) (p i) := by
    intro f
    rw [s.side_left f] at ep
    omega
   rw [s.side_left (sw _ qp qy)] at lj
   exact (s.side_bounds y _).1.not_gt lj
  ·have no : ∀ j < i+1, x ≠ p j := fun j hj => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with a|rfl
    ·exact v3 j a
    ·exact ne
   filter_upwards [s.stable p x (i+1) no] with w hw
   exact Or.inl ⟨i+1, hw.trans_lt w3⟩
 ·filter_upwards [s.near r,s.tie_le p r e] with w hw le
  exact v2 w hw le
end Selection
end OMA.S_mo_428998.Pair
open OMA.S_mo_428998
open scoped Topology unitInterval OnePoint Real
open Set Filter TopologicalSpace
namespace OMA.S_mo_428998.Pair
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
lemma zc21 [LinearOrder X] [ClosedIicTopology X] [ClosedIciTopology X]
  (x y : X) (l : x < y) :
  ∃ f : C(X,ℝ), Monotone f ∧ (∀ z, f z ∈ Icc (0:ℝ) 1) ∧ f x < f y := by
 obtain ⟨g,hg,v2,gb⟩ := exists_continuous_zero_one_of_isClosed
  (isClosed_Iic (a := x)) (isClosed_Ici (a := y))
  (disjoint_left.mpr fun z hx hy => l.not_ge (hy.trans hx))
 choose m le mx using fun z : X =>
  (isClosed_Iic (a := z)).isCompact.exists_isMaxOn nonempty_Iic g.continuous.continuousOn
 change ∀ z, m z ≤ z at le
 have H (z u : X) (hu : u ≤ z) : g u ≤ g (m z) := mx z hu
 have c : Continuous (fun z => g (m z)) := by
  refine continuous_iff_continuousAt.mpr fun z => tendsto_order.2 ⟨?_,?_⟩
  ·intro b hb
   change b < g (m z) at hb
   rcases (le z).eq_or_lt with e|lt
   ·rw [e] at hb
    filter_upwards [g.continuous.continuousAt (x := z) (Ioi_mem_nhds hb)] with w hw
    exact lt_of_lt_of_le hw (H w w le_rfl)
   ·filter_upwards [Ioi_mem_nhds lt] with w hw
    exact hb.trans_le (H w (m z) (le_of_lt hw))
  ·intro b hb
   change g (m z) < b at hb
   let A := {u | b ≤ g u}
   have ca : IsCompact A := (isClosed_le continuous_const g.continuous).isCompact
   rcases A.eq_empty_or_nonempty with he | ne
   ·exact Eventually.of_forall fun w => lt_of_not_ge fun hw =>
     (show m w ∈ A from hw) |> fun h => (notMem_empty _ (he ▸ h))
   obtain ⟨u,hu⟩ := ca.exists_isLeast ne
   have lz : z < u := lt_of_not_ge fun h => hb.not_ge (le_trans hu.1 (H z u h))
   filter_upwards [Iio_mem_nhds lz] with w hw
   exact lt_of_not_ge fun d => (not_le_of_gt hw) ((hu.2 (show m w ∈ A from d)).trans (le w))
 refine ⟨⟨_,c⟩, fun a b h => H b _ ((le a).trans h), fun z => gb _, ?_⟩
 change g (m x) < g (m y)
 have a : g (m x) = 0 := hg (le x)
 have b : g y = 1 := v2 (mem_Ici.mpr le_rfl)
 exact lt_of_lt_of_le (by rw [a,b]; norm_num : g (m x) < g y) (H y y le_rfl)
lemma zd22 [LinearOrder X] [ClosedIicTopology X] [ClosedIciTopology X]
  [SecondCountableTopology X] : ∃ f : X → ℝ, Continuous f ∧ StrictMono f := by
 let A := {f : C(X,ℝ) | Monotone f ∧ ∀ x, f x ∈ Icc (0:ℝ) 1}
 have : Nonempty A := ⟨⟨0,monotone_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩⟩
 let U : A → Set (X × X) := fun f => {q | f.1 q.1 < f.1 q.2}
 have op (f : A) : IsOpen (U f) :=
  isOpen_lt (f.1.continuous.comp continuous_fst) (f.1.continuous.comp continuous_snd)
 obtain ⟨g,hg⟩ := eq_open_union_nat U op
 let c (n : ℕ) := (1 / 2 : ℝ)^n
 have cs : Summable c := summable_geometric_of_lt_one (by norm_num) (by norm_num)
 have cp (n : ℕ) : 0 < c n := by unfold c; positivity
 let F (n : ℕ) (x : X) := c n * (g n).1 x
 have b (n : ℕ) (x : X) : 0 ≤ F n x ∧ F n x ≤ c n :=
  ⟨mul_nonneg (cp n).le ((g n).2.2 x).1, mul_le_of_le_one_right (cp n).le ((g n).2.2 x).2⟩
 refine ⟨fun x => ∑' n, F n x, continuous_tsum (f := F)
  (fun n => continuous_const.mul (g n).1.continuous) cs
  (fun n x => by rw [Real.norm_eq_abs,abs_of_nonneg (b n x).1]; exact (b n x).2), ?_⟩
 intro x y l
 obtain ⟨f,m,t,d⟩ := zc21 x y l
 have v2 : (x,y) ∈ ⋃ n, U (g n) := by
  rw [hg]
  exact mem_iUnion.mpr ⟨⟨f,m,t⟩,d⟩
 obtain ⟨i,hi⟩ := mem_iUnion.mp v2
 have le (n : ℕ) : F n x ≤ F n y := mul_le_mul_of_nonneg_left ((g n).2.1 l.le) (cp n).le
 have lt : F i x < F i y := mul_lt_mul_of_pos_left hi (cp i)
 exact Summable.tsum_lt_tsum_of_nonneg (fun n => (b n x).1) le lt
  (.of_nonneg_of_le (fun n => (b n y).1) (fun n => (b n y).2) cs)
end OMA.S_mo_428998.Pair
namespace OMA.S_mo_428998.Pair
open TopologicalSpace
theorem Selection.embeds {X : Type*} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [SecondCountableTopology X] (s : Selection X) :
  ∃ f : X → ℝ, Topology.IsEmbedding f := by
 classical
 cases isEmpty_or_nonempty X with
 | inl h => exact ⟨fun _ => 0, (continuous_const.isClosedEmbedding
   (fun x => (h.false x).elim)).isEmbedding⟩
 | inr h =>
  obtain ⟨p,hp⟩ := exists_dense_seq X
  let := s.strict p hp
  let := linearOrderOfSTO (s.Before p)
  have v2 (y : X) : IsOpen (Iio y) := s.lower p y
  have v3 (x : X) : IsOpen (Ioi x) := by
   have a := s.dual.lower p x
   simp only [zd24] at a
   exact a
  let : ClosedIicTopology X := ⟨fun y => by simpa using (v3 y).isClosed_compl⟩
  let : ClosedIciTopology X := ⟨fun y => by simpa using (v2 y).isClosed_compl⟩
  obtain ⟨f,c,m⟩ := zd22 (X := X)
  exact ⟨f,(c.isClosedEmbedding m.injective).isEmbedding⟩
end OMA.S_mo_428998.Pair
namespace OMA.S_mo_428998.Pair
open TopologicalSpace
variable {X : Type*} [TopologicalSpace X]
def zd7 (X : Type*) [TopologicalSpace X] : Prop :=
 ∀ A : Set X, IsClosed A → Aᶜ.Nonempty → ∃ f : X → ℝ, Continuous f ∧ InjOn f A
structure Split (D A B : Set X) : Prop where
 ca : IsClosed A
 cb : IsClosed B
 cover : ∀ x, x ∈ A ∨ x ∈ B
 meet : ∀ x, x ∈ A ∧ x ∈ B ↔ x ∈ D
 na : Aᶜ.Nonempty
 nb : Bᶜ.Nonempty
lemma zf14 {D : Set X} (c : IsClosed D) (v2 : ¬IsPreconnected Dᶜ) :
  ∃ A B, Split D A B := by
 rw [IsPreconnected] at v2
 push Not at v2
 obtain ⟨u,v,cu,cv,v3,⟨x,hx,ux⟩,⟨y,hy,vy⟩,w3⟩ := v2
 refine ⟨D ∪ vᶜ,D ∪ uᶜ,c.union cv.isClosed_compl,c.union cu.isClosed_compl,
  ?_,?_,⟨y,?_⟩,⟨x,?_⟩⟩
 ·intro z
  by_cases d : z ∈ D
  ·exact Or.inl (Or.inl d)
  by_cases a : z ∈ v
  ·exact Or.inr (Or.inr (fun b => nonempty_iff_ne_empty.mp (show (Dᶜ ∩ (u ∩ v)).Nonempty from ⟨z,d,b,a⟩) w3))
  ·exact Or.inl (Or.inr a)
 ·intro z
  refine ⟨fun h => ?_, fun d => ⟨Or.inl d,Or.inl d⟩⟩
  by_contra d
  exact (v3 d).elim (h.2.resolve_left d) (h.1.resolve_left d)
 ·exact fun h => h.elim hy (fun n => n vy)
 ·exact fun h => h.elim hx (fun n => n ux)
variable {D A B : Set X}
lemma Split.flip (S : Split D A B) : Split D B A :=
 ⟨S.cb,S.ca,fun x => (S.cover x).symm,fun x => and_comm.trans (S.meet x),S.nb,S.na⟩
lemma Split.paste (S : Split D A B) {f g : X → ℝ}
  (cf : Continuous f) (cg : Continuous g) (eq : EqOn f g D) :
  ∃ t : X → ℝ, Continuous t ∧ EqOn t f A ∧ EqOn t g B := by
 classical
 have fa : EqOn (A.piecewise f g) f A := fun _ ha => piecewise_eq_of_mem _ _ _ ha
 have fb : EqOn (A.piecewise f g) g B := by
  intro x hx
  by_cases a : x ∈ A
  ·exact (fa a).trans (eq ((S.meet x).mp ⟨a,hx⟩))
  ·exact piecewise_eq_of_notMem _ _ _ a
 refine ⟨_,?_,fa,fb⟩
 have c := (cf.continuousOn.congr fa).union_of_isClosed (cg.continuousOn.congr fb) S.ca S.cb
 rwa [show A ∪ B = univ from eq_univ_of_forall S.cover,continuousOn_univ] at c
lemma za18 (v2 : zd7 X) (v3 : ¬ IsPreconnected (univ : Set X)) :
  ∃ t : X → ℝ, Continuous t ∧ Function.Injective t := by
 obtain ⟨A,B,S⟩ := zf14 (D := (∅ : Set X)) isClosed_empty (by simpa)
 obtain ⟨f,cf,fi⟩ := v2 A S.ca S.na
 obtain ⟨g,cg,gi⟩ := v2 B S.cb S.nb
 obtain ⟨t,ct,ta,tb⟩ := S.paste cf.rexp cg.rexp.neg (fun _ e => e.elim)
 refine ⟨t,ct,?_⟩
 intro x y e
 rcases S.cover x with a|a <;> rcases S.cover y with b|b
 ·rw [ta a,ta b] at e
  exact fi a b (Real.exp_injective e)
 ·rw [ta a,tb b] at e
  change Real.exp (f x) = -Real.exp (g y) at e
  linarith [Real.exp_pos (g y), Real.exp_pos (f x)]
 ·rw [tb a,ta b] at e
  change -Real.exp (g x) = Real.exp (f y) at e
  linarith [Real.exp_pos (g x), Real.exp_pos (f y)]
 ·rw [tb a,tb b] at e
  exact gi a b (Real.exp_injective (neg_injective e))
variable [T2Space X] [CompactSpace X]
lemma ze22 {p : X} (w3 : zd7 X) (v2 : IsPreconnected (univ : Set X))
  (S : Split {p} A B) :
  ∃ f : X → ℝ, Continuous f ∧ InjOn f A ∧ (∀ x, 0 ≤ f x) ∧ ∀ x ∈ B, f x = 0 := by
 obtain ⟨ap,bp⟩ := (S.meet p).mpr rfl
 obtain ⟨q,hq⟩ := S.na
 have pq : p ≠ q := fun e => hq (e ▸ ap)
 obtain ⟨C,nh,cl,q4⟩ := exists_mem_nhds_isClosed_subset (isOpen_compl_singleton.mem_nhds pq)
 obtain ⟨u,cu,ui⟩ := w3 (A ∪ C) (S.ca.union cl)
  ⟨q,fun h => h.elim hq (fun k => q4 k rfl)⟩
 let g := fun x => u x - u p
 have gc : Continuous g := cu.sub continuous_const
 have gi : InjOn g (A ∪ C) := fun _ a _ b e => ui a b (sub_left_inj.mp e)
 have gp : g p = 0 := sub_self _
 obtain ⟨t,ct,ta,tb⟩ := S.paste gc (continuous_const (y := (0:ℝ)))
  (by rintro z (rfl : z = p); exact gp)
 have ti : InjOn t A := fun _ a _ b e =>
  gi (Or.inl a) (Or.inl b) ((ta a).symm.trans (e.trans (ta b)))
 have v3 : p ∈ closure Aᶜ := by
  obtain ⟨r,_,ar,cr⟩ := isPreconnected_closed_iff.mp v2 A (closure Aᶜ)
   S.ca isClosed_closure (fun x _ => (em (x ∈ A)).imp_right (fun h => subset_closure h))
   ⟨p,mem_univ _,ap⟩ ⟨q,mem_univ _,subset_closure hq⟩
  have br : r ∈ B := closure_minimal (fun x hx => (S.cover x).resolve_left hx) S.cb cr
  have e : r = p := (S.meet r).mp ⟨ar,br⟩
  exact e ▸ cr
 have sign : (∀ x, 0 ≤ t x) ∨ ∀ x, t x ≤ 0 := by
  by_contra! bad
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := bad
  have n : g ⁻¹' Ioo (t x) (t y) ∈ 𝓝 p :=
   gc.continuousAt (Ioo_mem_nhds (gp.symm ▸ hx) (gp.symm ▸ hy))
  obtain ⟨w,⟨wc,hw⟩,wa⟩ := mem_closure_iff_nhds.mp v3 _ (inter_mem nh n)
  have nw : g w ≠ 0 := fun h => wa ((gi (Or.inl ap) (Or.inr wc) (gp.trans h.symm)) ▸ ap)
  obtain ⟨r,_,er⟩ := v2.intermediate_value (mem_univ x) (mem_univ y) ct.continuousOn
   (show g w ∈ Icc (t x) (t y) from ⟨hw.1.le,hw.2.le⟩)
  rcases S.cover r with ar|br
  ·have e := gi (Or.inl ar) (Or.inr wc) ((ta ar).symm.trans er)
   exact wa (e ▸ ar)
  ·exact nw (er.symm.trans (tb br))
 rcases sign with l|r
 ·exact ⟨t,ct,ti,l,fun _ hx => tb hx⟩
 ·exact ⟨fun x => -t x,ct.neg,fun _ a _ b e => ti a b (neg_injective e),
   fun z => neg_nonneg.mpr (r z), fun _ hx => neg_eq_zero.mpr (tb hx)⟩
lemma zb30 {p : X} (w3 : zd7 X) (v3 : IsPreconnected (univ : Set X))
  (q4 : ¬ IsPreconnected ({p}ᶜ : Set X)) :
  ∃ t : X → ℝ, Continuous t ∧ Function.Injective t := by
 obtain ⟨A,B,S⟩ := zf14 isClosed_singleton q4
 obtain ⟨f,cf,fi,fn,fz⟩ := ze22 w3 v3 S
 obtain ⟨g,cg,gi,gn,gz⟩ := ze22 w3 v3 S.flip
 obtain ⟨ap,bp⟩ := (S.meet p).mpr rfl
 have v2 (x y : X) (a : x ∈ A) (b : y ∈ B) (e : f x - g x = f y - g y) : x = y := by
  rw [gz x a,fz y b] at e
  have ex : x = p := fi a ap (by rw [fz p bp]; linarith [fn x,gn y])
  have ey : y = p := gi b bp (by rw [gz p ap]; linarith [fn x,gn y])
  exact ex.trans ey.symm
 refine ⟨_,cf.sub cg,?_⟩
 intro x y e
 change f x - g x = f y - g y at e
 rcases S.cover x with a|a <;> rcases S.cover y with b|b
 ·rw [gz x a,gz y b] at e
  exact fi a b (sub_left_inj.mp e)
 ·exact v2 x y a b e
 ·exact (v2 y x b a e.symm).symm
 ·rw [fz x a,fz y b] at e
  exact gi a b (sub_right_inj.mp e)
end OMA.S_mo_428998.Pair
namespace OMA.S_mo_428998.Pair
open TopologicalSpace
variable {X : Type*} [TopologicalSpace X]
lemma Selection.median (s : Selection X) (x y z : X) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
  ∃ a b c, s.R a b ∧ s.R b c := by
 rcases s.total xy with a|a
 ·rcases s.total yz with b|b
  ·exact ⟨x,y,z,a,b⟩
  rcases s.total xz with c|c
  ·exact ⟨x,z,y,c,b⟩
  ·exact ⟨z,x,y,c,a⟩
 ·rcases s.total xz with b|b
  ·exact ⟨y,x,z,a,b⟩
  rcases s.total yz with c|c
  ·exact ⟨y,z,x,c,b⟩
  ·exact ⟨z,y,x,c,a⟩
lemma zf28 [T2Space X] (p : X) (v3 : (univ : Set X).Infinite)
  (s : Selection ({p}ᶜ : Set X)) :
  ∃ q : X, p ≠ q ∧ ∃ A B, Split {p,q} A B := by
 obtain ⟨x,_,hx⟩ := v3.exists_notMem_finite (finite_singleton p)
 obtain ⟨y,_,hy⟩ := v3.exists_notMem_finite ((finite_singleton p).insert x)
 obtain ⟨z,_,hz⟩ := v3.exists_notMem_finite (((finite_singleton p).insert x).insert y)
 simp only [mem_insert_iff,mem_singleton_iff,not_or] at hx hy hz
 obtain ⟨a,b,c,ab,bc⟩ := s.median ⟨x,hx⟩ ⟨y,hy.2⟩ ⟨z,hz.2.2⟩
  (fun e => hy.1 (congrArg Subtype.val e.symm)) (fun e => hz.1 (congrArg Subtype.val e.symm))
  (fun e => hz.2.1 (congrArg Subtype.val e.symm))
 refine ⟨b.1,Ne.symm (show b.1 ≠ p from b.2),zf14
  ((finite_singleton b.1).insert p).isClosed ?_⟩
 let U := {w | s.R w b}
 let V := {w | s.R b w}
 have ou : IsOpen U := s.op.preimage (continuous_id.prodMk continuous_const)
 have ov : IsOpen V := s.op.preimage (continuous_const.prodMk continuous_id)
 have oo := (isOpen_compl_singleton (x := p)).isOpenMap_subtype_val
 have hd : Disjoint (Subtype.val '' U) (Subtype.val '' V) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
  cases Subtype.ext e
  exact s.asymm hu hv
 have w3 : ({p,b.1}ᶜ : Set X) ⊆ Subtype.val '' U ∪ Subtype.val '' V := by
  intro r hr
  simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at hr
  let w : ({p}ᶜ : Set X) := ⟨r,hr.1⟩
  rcases s.total (show w ≠ b from fun e => hr.2 (congrArg Subtype.val e)) with l|l
  ·exact Or.inl ⟨w,l,rfl⟩
  ·exact Or.inr ⟨w,l,rfl⟩
 have ne {u : ({p}ᶜ : Set X)} (n : u ≠ b) : u.1 ∈ ({p,b.1}ᶜ : Set X) :=
  fun h => h.elim u.2 (fun e => n (Subtype.ext e))
 intro v2
 rcases v2.subset_or_subset (oo _ ou) (oo _ ov) hd w3 with h|h
 ·exact disjoint_left.mp hd (h (ne (fun e => s.irr _ (e ▸ bc)))) ⟨c,bc,rfl⟩
 ·exact disjoint_left.mp hd ⟨a,ab,rfl⟩ (h (ne (fun e => s.irr _ (e ▸ ab))))
lemma Split.lo {p q : X} (S : Split {p,q} A B)
  (v3 : IsPreconnected ({p}ᶜ : Set X)) {f : X → ℝ}
  (cf : Continuous f) (fi : InjOn f A) (l : f p < f q) :
  ∀ x ∈ A, f p ≤ f x := by
 intro x ax
 by_contra! lt
 let L := A ∩ {z | f z ≤ f p}
 let R := B ∪ (A ∩ {z | f p ≤ f z})
 have cl : IsClosed L := S.ca.inter (isClosed_le cf continuous_const)
 have cr : IsClosed R := S.cb.union (S.ca.inter (isClosed_le continuous_const cf))
 have v2 : ({p}ᶜ : Set X) ⊆ L ∪ R := by
  intro z _
  rcases S.cover z with a|b
  ·rcases le_total (f z) (f p) with h|h
   ·exact Or.inl ⟨a,h⟩
   ·exact Or.inr (Or.inr ⟨a,h⟩)
  ·exact Or.inr (Or.inl b)
 have hp : p ∈ A := ((S.meet p).mpr (Or.inl rfl)).1
 have hq : q ∈ B := ((S.meet q).mpr (Or.inr rfl)).2
 obtain ⟨z,zp,⟨az,lz⟩,bz|⟨_,rz⟩⟩ := isPreconnected_closed_iff.mp v3 L R cl cr v2
  ⟨x,fun e => lt.ne (congrArg f e),ax,lt.le⟩ ⟨q,fun e => l.ne (congrArg f e.symm),Or.inl hq⟩
 ·have e : z = q := ((S.meet z).mp ⟨az,bz⟩).resolve_left zp
  exact l.not_ge (e ▸ lz)
 ·exact zp (fi az hp (le_antisymm lz rz))
lemma zf22 {p q : X} (pq : p ≠ q) (v3 : zd7 X)
  (v2 : ∀ z : X, IsPreconnected ({z}ᶜ : Set X)) (S : Split {p,q} A B) :
  ∃ f : X → ℝ, Continuous f ∧ InjOn f A ∧ f p = -1 ∧ f q = 1 ∧
   ∀ z ∈ A, f z ∈ Icc (-1:ℝ) 1 := by
 have ap : p ∈ A := ((S.meet p).mpr (Or.inl rfl)).1
 have aq : q ∈ A := ((S.meet q).mpr (Or.inr rfl)).1
 obtain ⟨u,cu,ui⟩ := v3 A S.ca S.na
 have ne : u q - u p ≠ 0 := sub_ne_zero.mpr (fun e => pq (ui ap aq e.symm))
 let f := fun x => 2 * (u x - u p) / (u q - u p) - 1
 have cf : Continuous f := by unfold f; fun_prop
 have fi : InjOn f A := by
  intro x ax y ay e
  unfold f at e
  have t := (div_left_inj' ne).mp (sub_left_inj.mp e)
  exact ui ax ay (by linarith)
 have ep : f p = -1 := by simp [f]
 have eq : f q = 1 := by unfold f; rw [mul_div_assoc,div_self ne]; norm_num
 have S' : Split {q,p} A B := by rwa [pair_comm]
 have l := S.lo (v2 p) cf fi (by rw [ep,eq]; norm_num)
 have r := S'.lo (v2 q) cf.neg (fun _ a _ b e => fi a b (neg_injective e))
  (by simp [eq,ep])
 exact ⟨f,cf,fi,ep,eq,fun z hz => ⟨ep ▸ l z hz,by simpa [eq] using r z hz⟩⟩
lemma zg22 [CompactSpace X] {u v : X → ℝ} (cu : Continuous u) (cv : Continuous v)
  (eq : ∀ x, u x ^ 2 + v x ^ 2 = 1)
  (v2 : ∀ x y, u x = u y → v x = v y → x = y) :
  ∃ f : X → S1, Topology.IsEmbedding f := by
 let g (x : X) : ℂ := ⟨u x,v x⟩
 have cg : Continuous g := Complex.equivRealProdCLM.symm.continuous.comp (cu.prodMk cv)
 let F (x : X) := zb8.symm (g x)
 have hF (x : X) : F x ∈ S1 := by
  have sq : ‖F x‖ ^ 2 = 1 := by
   rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
   simpa only [Real.norm_eq_abs,sq_abs] using (show F x 0 ^ 2 + F x 1 ^ 2 = 1 from eq x)
  simp only [S1,Metric.mem_sphere,dist_zero_right]
  nlinarith [norm_nonneg (F x)]
 have c : Continuous (fun x => (⟨F x,hF x⟩ : S1)) :=
  (zb8.symm.continuous.comp cg).subtype_mk _
 refine ⟨_, (c.isClosedEmbedding ?_).isEmbedding⟩
 intro x y e
 have eg : g x = g y := zb8.symm.injective (congrArg Subtype.val e)
 exact v2 x y (congrArg Complex.re eg) (congrArg Complex.im eg)
lemma zc19 [CompactSpace X] (r : ∃ t : X → ℝ, Continuous t ∧ Function.Injective t) :
  ∃ f : X → S1, Topology.IsEmbedding f := by
 obtain ⟨f,cf,fi⟩ := r
 have c := Real.continuous_arctan.comp cf
 refine zg22 (Real.continuous_cos.comp c) (Real.continuous_sin.comp c) (fun x => Real.cos_sq_add_sin_sq _) ?_
 intro x y d e
 apply fi
 change Real.cos (Real.arctan (f x)) = Real.cos (Real.arctan (f y)) at d
 change Real.sin (Real.arctan (f x)) = Real.sin (Real.arctan (f y)) at e
 calc
  f x = Real.tan (Real.arctan (f x)) := (Real.tan_arctan _).symm
  _ = Real.tan (Real.arctan (f y)) := by rw [Real.tan_eq_sin_div_cos,Real.tan_eq_sin_div_cos,e,d]
  _ = f y := Real.tan_arctan _
lemma zc27 [CompactSpace X] {p q : X} (pq : p ≠ q) (w3 : zd7 X)
  (q4 : ∀ z : X, IsPreconnected ({z}ᶜ : Set X)) (S : Split {p,q} A B) :
  ∃ f : X → S1, Topology.IsEmbedding f := by
 obtain ⟨f,cf,fi,fp,fq,fb⟩ := zf22 pq w3 q4 S
 obtain ⟨g,cg,gi,gp,gq,gb⟩ := zf22 pq w3 q4 S.flip
 have v3 : EqOn f g {p,q} := by
  intro x hx
  rcases hx with (rfl|rfl)
  ·exact fp.trans gp.symm
  ·exact fq.trans gq.symm
 obtain ⟨u,cu,ua,ub⟩ := S.paste cf cg v3
 have ai : InjOn u A := fun _ a _ b e => fi a b ((ua a).symm.trans (e.trans (ua b)))
 have bi : InjOn u B := fun _ a _ b e => gi a b ((ub a).symm.trans (e.trans (ub b)))
 have ap := (S.meet p).mpr (Or.inl rfl)
 have aq := (S.meet q).mpr (Or.inr rfl)
 have up := (ua ap.1).trans fp
 have uq := (ua aq.1).trans fq
 let r := fun x => Real.sqrt (1 - u x ^ 2)
 have cr : Continuous r := by unfold r; fun_prop
 have rs (x : X) : r x ^ 2 = 1 - u x ^ 2 := by
  have bx : u x ∈ Icc (-1:ℝ) 1 := by
   rcases S.cover x with a|b
   ·rw [ua a]; exact fb _ a
   ·rw [ub b]; exact gb _ b
  exact Real.sq_sqrt (by nlinarith [bx.1,bx.2])
 have rz : EqOn r (fun x => -r x) {p,q} := by
  intro x hx
  rcases hx with (rfl|rfl) <;> simp [r,up,uq]
 obtain ⟨v,cv,va,vb⟩ := S.paste cr cr.neg rz
 have sq (x : X) : u x ^ 2 + v x ^ 2 = 1 := by
  rcases S.cover x with a|b
  ·rw [va a,rs]; ring
  ·rw [vb b,Pi.neg_apply,neg_sq,rs]; ring
 have v2 (x y : X) (a : x ∈ A) (b : y ∈ B) (e : u x = u y) (d : v x = v y) : x = y := by
  rw [va a,vb b,Pi.neg_apply] at d
  have z : r x = 0 := by
   have h : r x = r y := by simp [r,e]
   linarith
  have h : u x ^ 2 = (1 : ℝ)^2 := by nlinarith [rs x]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  ·exact (ai a aq.1 (h.trans uq.symm)).trans (bi aq.2 b (uq.trans (h.symm.trans e)))
  ·exact (ai a ap.1 (h.trans up.symm)).trans (bi ap.2 b (up.trans (h.symm.trans e)))
 refine zg22 cu cv sq ?_
 intro x y e d
 rcases S.cover x with a|a <;> rcases S.cover y with b|b
 ·exact ai a b e
 ·exact v2 x y a b e d
 ·exact (v2 y x b a e.symm d.symm).symm
 ·exact bi a b e
end OMA.S_mo_428998.Pair
namespace OMA.S_mo_428998.Pair
open TopologicalSpace
theorem zf15 {Z : Set S2} (cz : IsClosed Z)
  (q4 : IsAmbientlyReversible Z) : ∃ f : Z → S1, Topology.IsEmbedding f := by
 have : CompactSpace Z := isCompact_iff_compactSpace.mp cz.isCompact
 obtain ⟨H,rh,v3⟩ := q4
 have w3 (p : Z) (A : Set Z) (off : p ∉ A) : Nonempty (Selection A) := by
  refine zb21 H rh p.1 (v3 _ p.2) (fun x : A => x.1.1)
   (continuous_subtype_val.comp continuous_subtype_val)
   (Subtype.val_injective.comp Subtype.val_injective) (fun x => v3 _ x.1.2) ?_
  exact fun x e => off ((show x.1 = p from Subtype.ext e) ▸ x.2)
 have v2 : zd7 Z := by
  rintro A ca ⟨p,hp⟩
  have : CompactSpace A := isCompact_iff_compactSpace.mp ca.isCompact
  obtain ⟨s⟩ := w3 p A hp
  obtain ⟨f,hf⟩ := s.embeds
  obtain ⟨g,e⟩ := ContinuousMap.exists_restrict_eq ca (⟨f,hf.continuous⟩ : C(A,ℝ))
  refine ⟨g,g.continuous,?_⟩
  intro x a y b eq
  have fe : f ⟨x,a⟩ = f ⟨y,b⟩ :=
   (DFunLike.congr_fun e ⟨x,a⟩).symm.trans (eq.trans (DFunLike.congr_fun e ⟨y,b⟩))
  exact congrArg Subtype.val (hf.injective fe)
 by_cases co : IsPreconnected (univ : Set Z)
 ·rcases subsingleton_or_nontrivial Z with h|h
  ·exact zc19 ⟨fun _ => 0,continuous_const,fun x y _ => Subsingleton.elim x y⟩
  by_cases cut : ∃ p : Z, ¬IsPreconnected ({p}ᶜ : Set Z)
  ·obtain ⟨p,v4⟩ := cut
   exact zc19 (zb30 v2 co v4)
  push Not at cut
  obtain ⟨p⟩ := (inferInstance : Nonempty Z)
  obtain ⟨s⟩ := w3 p {p}ᶜ (fun h => h rfl)
  obtain ⟨q,pq,A,B,S⟩ := zf28 p (co.infinite_of_nontrivial nontrivial_univ) s
  exact zc27 pq v2 cut S
 ·exact zc19 (za18 v2 co)
end OMA.S_mo_428998.Pair
end
section
open OMA.S_mo_428998
open scoped Topology unitInterval
namespace OMA.S_mo_428998.Aux
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)
lemma ze1 {x : E3} : x ∈ S2 ↔ ‖x‖ = 1 := by
 simp [S2]
lemma zd27 {x : E2} : x ∈ S1 ↔ ‖x‖ = 1 := by
 simp [S1]
lemma norm_S2 (x : S2) : ‖(x : E3)‖ = 1 :=
 ze1.mp x.2
lemma norm_S1 (x : S1) : ‖(x : E2)‖ = 1 :=
 zd27.mp x.2
noncomputable def mkE3 (a b c : ℝ) : E3 :=
 (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => match i with | 0 => a | 1 => b | 2 => c)
noncomputable def mkE2 (a b : ℝ) : E2 :=
 (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => match i with | 0 => a | 1 => b)
@[simp] lemma zd10 (a b c : ℝ) : mkE3 a b c 0 = a := rfl
@[simp] lemma zb13 (a b c : ℝ) : mkE3 a b c 1 = b := rfl
@[simp] lemma zc13 (a b c : ℝ) : mkE3 a b c 2 = c := rfl
@[simp] lemma ze32 (a b : ℝ) : mkE2 a b 0 = a := rfl
@[simp] lemma zg32 (a b : ℝ) : mkE2 a b 1 = b := rfl
lemma za3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
 simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
lemma zd20 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
 simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
lemma zd19 {α : Type*} [TopologicalSpace α] {a b c : α → ℝ}
  (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
  Continuous (fun x => mkE3 (a x) (b x) (c x)) := by
 refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
 fin_cases i
 ·exact ha
 ·exact hb
 ·exact hc
noncomputable def reflE3 : E3 ≃ₗᵢ[ℝ] E3 :=
 LinearIsometryEquiv.ofBounds
  {toFun := fun x => mkE3 (x 0) (x 1) (-x 2)
   map_add' := fun x y => by
    ext i; fin_cases i <;> simp [add_comm]
   map_smul' := fun r x => by
    ext i; fin_cases i <;> simp
   invFun := fun x => mkE3 (x 0) (x 1) (-x 2)
   left_inv := fun x => by
    ext i; fin_cases i <;> simp
   right_inv := fun x => by
    ext i; fin_cases i <;> simp }
  (fun x => by
   change ‖mkE3 (x 0) (x 1) (-x 2)‖ ≤ ‖x‖
   have v2 : ‖mkE3 (x 0) (x 1) (-x 2)‖ ^ 2 = ‖x‖ ^ 2 := by
    simp [za3]
   nlinarith [norm_nonneg x, norm_nonneg (mkE3 (x 0) (x 1) (-x 2))])
  (fun x => by
   change ‖mkE3 (x 0) (x 1) (-x 2)‖ ≤ ‖x‖
   have v2 : ‖mkE3 (x 0) (x 1) (-x 2)‖ ^ 2 = ‖x‖ ^ 2 := by
    simp [za3]
   nlinarith [norm_nonneg x, norm_nonneg (mkE3 (x 0) (x 1) (-x 2))])
@[simp] lemma zb32 (x : E3) : reflE3 x 0 = x 0 := rfl
@[simp] lemma zc32 (x : E3) : reflE3 x 1 = x 1 := rfl
@[simp] lemma zd32 (x : E3) : reflE3 x 2 = -x 2 := rfl
noncomputable def eqRefl : S2 ≃ₜ S2 where
 toFun x := ⟨reflE3 x.1, ze1.mpr (by simp)⟩
 invFun x := ⟨reflE3 x.1, ze1.mpr (by simp)⟩
 left_inv x := by
  ext i; fin_cases i <;> simp
 right_inv x := by
  ext i; fin_cases i <;> simp
 continuous_toFun :=
  (reflE3.continuous.comp continuous_subtype_val).subtype_mk (fun x => ze1.mpr (by simp))
 continuous_invFun :=
  (reflE3.continuous.comp continuous_subtype_val).subtype_mk (fun x => ze1.mpr (by simp))
noncomputable def zc7 : S2 ≃ₜ S2 where
 toFun x := ⟨-x.1, ze1.mpr (by simp)⟩
 invFun x := ⟨-x.1, ze1.mpr (by simp)⟩
 left_inv x := by ext i; simp
 right_inv x := by ext i; simp
 continuous_toFun :=
  (continuous_neg.comp continuous_subtype_val).subtype_mk (fun x => ze1.mpr (by simp))
 continuous_invFun :=
  (continuous_neg.comp continuous_subtype_val).subtype_mk (fun x => ze1.mpr (by simp))
def toC (h : S2 ≃ₜ S2) : C(S2, S2) := ⟨h, h.continuous⟩
@[simp]
lemma toC_id : toC (Homeomorph.refl S2) = ContinuousMap.id S2 := rfl
@[simp]
lemma zf32 (v2 v3 : S2 ≃ₜ S2) : toC (v2.trans v3) = (toC v3).comp (toC v2) := rfl
lemma zf6 {v2 v3 : S2 ≃ₜ S2}
  (H : ContinuousMap.Homotopic (toC v2) (toC v3)) :
  IsOrientationReversing v2 ↔ IsOrientationReversing v3 := by
 constructor <;> intro h h'
 ·exact h (H.trans h')
 ·exact h (H.symm.trans h')
lemma zg6 (Φ h : S2 ≃ₜ S2) :
  IsOrientationReversing (Φ.symm.trans (h.trans Φ)) ↔ IsOrientationReversing h := by
 constructor <;> intro w3 q4
 ·apply w3
  have h1 := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (toC Φ))
   (ContinuousMap.Homotopic.comp q4 (ContinuousMap.Homotopic.refl (toC Φ.symm)))
  have v2 : (toC Φ).comp ((toC h).comp (toC Φ.symm)) =
    toC (Φ.symm.trans (h.trans Φ)) := ContinuousMap.ext fun _ => rfl
  have v3 : (toC Φ).comp ((ContinuousMap.id S2).comp (toC Φ.symm)) = ContinuousMap.id S2 :=
   ContinuousMap.ext fun x => Φ.apply_symm_apply x
  change ((toC Φ).comp ((toC h).comp (toC Φ.symm))).Homotopic _ at h1
  rw [v2, v3] at h1
  exact h1
 ·apply w3
  have h1 := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (toC Φ.symm))
   (ContinuousMap.Homotopic.comp q4 (ContinuousMap.Homotopic.refl (toC Φ)))
  have v2 : (toC Φ.symm).comp ((toC (Φ.symm.trans (h.trans Φ))).comp (toC Φ)) = toC h :=
   ContinuousMap.ext fun x => by simp [toC]
  have v3 : (toC Φ.symm).comp ((ContinuousMap.id S2).comp (toC Φ)) = ContinuousMap.id S2 :=
   ContinuousMap.ext fun x => Φ.symm_apply_apply x
  change ((toC Φ.symm).comp ((toC (Φ.symm.trans (h.trans Φ))).comp (toC Φ))).Homotopic _ at h1
  rw [v2, v3] at h1
  exact h1
def equator : Set S2 := {x : S2 | x.1 2 = 0}
lemma zf11 {x : S2} (hx : x ∈ equator) : eqRefl x = x := by
 have h2 : x.1 2 = 0 := hx
 ext i
 fin_cases i
 ·simp [eqRefl]
 ·simp [eqRefl]
 ·simp [eqRefl, h2]
lemma zb4
  (hR : IsOrientationReversing eqRefl) {Z : Set S2}
  (v2 : ∃ Φ : S2 ≃ₜ S2, ∀ z ∈ Z, Φ z ∈ equator) :
  IsAmbientlyReversible Z := by
 rcases v2 with ⟨Φ, hZ⟩
 refine ⟨Φ.trans (eqRefl.trans Φ.symm), ?_, fun z hz => ?_⟩
 ·have := (zg6 Φ.symm eqRefl).mpr hR
  simpa [Homeomorph.symm_symm] using this
 ·simp [zf11 (hZ z hz)]
instance locallyConnectedSpace_S2 : LocallyConnectedSpace S2 := by
 have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
 exact ChartedSpace.locallyConnectedSpace (H := E2) (M := S2)
def det3 (u v w : E3) : ℝ :=
 u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)
def dot3 (u v : E3) : ℝ :=
 u 0 * v 0 + u 1 * v 1 + u 2 * v 2
lemma zg15 (u : E3) : dot3 u u = ‖u‖ ^ 2 := by
 rw [za3]; dsimp [dot3]; ring
lemma zb6 {u a b c : E3} (hu : dot3 u u = 1)
  (ha : dot3 u a = 0) (hb : dot3 u b = 0) (hc : dot3 u c = 0) :
  det3 a b c = 0 := by
 have h0 : u 0 * det3 a b c = 0 := by
  have q4 : u 0 * det3 a b c =
    dot3 u a * (b 1 * c 2 - b 2 * c 1) - dot3 u b * (a 1 * c 2 - a 2 * c 1) +
    dot3 u c * (a 1 * b 2 - a 2 * b 1) := by dsimp [det3, dot3]; ring
  rw [q4, ha, hb, hc]; ring
 have h1 : u 1 * det3 a b c = 0 := by
  have w3 : u 1 * det3 a b c =
    -dot3 u a * (b 0 * c 2 - b 2 * c 0) + dot3 u b * (a 0 * c 2 - a 2 * c 0) -
    dot3 u c * (a 0 * b 2 - a 2 * b 0) := by dsimp [det3, dot3]; ring
  rw [w3, ha, hb, hc]; ring
 have h2 : u 2 * det3 a b c = 0 := by
  have v3 : u 2 * det3 a b c =
    dot3 u a * (b 0 * c 1 - b 1 * c 0) - dot3 u b * (a 0 * c 1 - a 1 * c 0) +
    dot3 u c * (a 0 * b 1 - a 1 * b 0) := by dsimp [det3, dot3]; ring
  rw [v3, ha, hb, hc]; ring
 have v2 : dot3 u u * det3 a b c = 0 := by
  dsimp [dot3]
  linear_combination u 0 * h0 + u 1 * h1 + u 2 * h2
 rw [hu, one_mul] at v2
 exact v2
lemma ze24 (u v w : E3) : det3 u v w = -det3 u w v := by
 dsimp [det3]; ring
lemma zg14 (u v : E3) : det3 u v 0 = 0 := by
 simp [det3]
lemma zf24 (u v w : E3) : det3 (reflE3 u) (reflE3 v) (reflE3 w) = -det3 u v w := by
 dsimp [det3]; ring
lemma zg2 {α : Type*} [TopologicalSpace α] {u v w : α → E3}
  (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
  Continuous (fun x => det3 (u x) (v x) (w x)) := by
 have c : ∀ (f : α → E3) (i : Fin 3), Continuous f → Continuous (fun x => f x i) :=
  fun f i hf => (EuclideanSpace.proj i).continuous.comp hf
 dsimp [det3]
 fun_prop
lemma zc1 {f : ℝ → E3} {f' : E3} {s : ℝ} (hf : HasDerivAt f f' s) (i : Fin 3) :
  HasDerivAt (fun x => f x i) (f' i) s :=
 (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hf
lemma ze10 {u v : ℝ → E3} {u' v' : E3} {s : ℝ}
  (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
  HasDerivAt (fun x => dot3 (u x) (v x)) (dot3 u' (v s) + dot3 (u s) v') s := by
 have h0 := (zc1 hu 0).mul (zc1 hv 0)
 have h1 := (zc1 hu 1).mul (zc1 hv 1)
 have h2 := (zc1 hu 2).mul (zc1 hv 2)
 have v2 := (h0.add h1).add h2
 have v3 : (u' 0 * v s 0 + u s 0 * v' 0 + (u' 1 * v s 1 + u s 1 * v' 1) +
   (u' 2 * v s 2 + u s 2 * v' 2)) = dot3 u' (v s) + dot3 (u s) v' := by
  dsimp [dot3]; ring
 rw [v3] at v2
 exact v2
lemma zf10 {u v w : ℝ → E3} {u' v' w' : E3} {s : ℝ}
  (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) (hw : HasDerivAt w w' s) :
  HasDerivAt (fun x => det3 (u x) (v x) (w x))
   (det3 u' (v s) (w s) + det3 (u s) v' (w s) + det3 (u s) (v s) w') s := by
 have h0 := (zc1 hu 0).fun_mul
  (((zc1 hv 1).fun_mul (zc1 hw 2)).fun_sub
   ((zc1 hv 2).fun_mul (zc1 hw 1)))
 have h1 := (zc1 hu 1).fun_mul
  (((zc1 hv 0).fun_mul (zc1 hw 2)).fun_sub
   ((zc1 hv 2).fun_mul (zc1 hw 0)))
 have h2 := (zc1 hu 2).fun_mul
  (((zc1 hv 0).fun_mul (zc1 hw 1)).fun_sub
   ((zc1 hv 1).fun_mul (zc1 hw 0)))
 have v2 := (h0.fun_sub h1).fun_add h2
 have v3 :
   u' 0 * (v s 1 * w s 2 - v s 2 * w s 1) +
     u s 0 * (v' 1 * w s 2 + v s 1 * w' 2 - (v' 2 * w s 1 + v s 2 * w' 1)) -
    (u' 1 * (v s 0 * w s 2 - v s 2 * w s 0) +
     u s 1 * (v' 0 * w s 2 + v s 0 * w' 2 - (v' 2 * w s 0 + v s 2 * w' 0))) +
    (u' 2 * (v s 0 * w s 1 - v s 1 * w s 0) +
     u s 2 * (v' 0 * w s 1 + v s 0 * w' 1 - (v' 1 * w s 0 + v s 1 * w' 0))) =
   det3 u' (v s) (w s) + det3 (u s) v' (w s) + det3 (u s) (v s) w' := by
  dsimp [det3]; ring
 rw [v3] at v2
 exact v2
noncomputable def sph (θ φ : ℝ) : E3 :=
 mkE3 (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) (Real.cos θ)
lemma zb18 (θ φ : ℝ) : sph θ φ ∈ S2 := by
 rw [ze1]
 have v2 : ‖sph θ φ‖ ^ 2 = 1 := by
  rw [za3]
  simp only [sph, zd10, zb13, zc13]
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (Real.sin θ)]
 nlinarith [norm_nonneg (sph θ φ)]
lemma zc30 (φ : ℝ) : sph 0 φ = mkE3 0 0 1 := by
 ext i; fin_cases i <;> simp [sph]
lemma sph_pi (φ : ℝ) : sph Real.pi φ = mkE3 0 0 (-1) := by
 ext i; fin_cases i <;> simp [sph]
lemma za20 (θ φ : ℝ) : sph θ (φ + 2 * Real.pi) = sph θ φ := by
 ext i; fin_cases i <;> simp [sph, Real.cos_add_two_pi, Real.sin_add_two_pi]
lemma zg16 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
  {a b c : E → ℝ} (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) (hc : ContDiff ℝ n c) :
  ContDiff ℝ n (fun x => mkE3 (a x) (b x) (c x)) := by
 change ContDiff ℝ n ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap ∘
  fun x i => match i with | 0 => a x | 1 => b x | 2 => c x)
 refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp ?_
 rw [contDiff_pi]
 intro i
 fin_cases i
 ·exact ha
 ·exact hb
 ·exact hc
lemma zg11 : ContDiff ℝ 2 (fun p : ℝ × ℝ => sph p.1 p.2) := by
 refine zg16 ?_ ?_ ?_
 ·exact (Real.contDiff_sin.of_le le_top |>.comp contDiff_fst).mul
   (Real.contDiff_cos.of_le le_top |>.comp contDiff_snd)
 ·exact (Real.contDiff_sin.of_le le_top |>.comp contDiff_fst).mul
   (Real.contDiff_sin.of_le le_top |>.comp contDiff_snd)
 ·exact Real.contDiff_cos.of_le le_top |>.comp contDiff_fst
noncomputable def zc2 (t : ℝ) : ℝ :=
 (1 - Real.cos (Real.pi * t)) / 2
lemma zf5 (t : ℝ) : zc2 t ∈ Set.Icc (0 : ℝ) 1 := by
 dsimp [zc2]
 constructor <;> linarith [Real.neg_one_le_cos (Real.pi * t), Real.cos_le_one (Real.pi * t)]
lemma zg9 : zc2 0 = 0 := by simp [zc2]
lemma zg10 : zc2 1 = 1 := by simp [zc2]
lemma zf3 : ContDiff ℝ 2 zc2 :=
 (contDiff_const.sub ((Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul contDiff_id))).div_const 2
noncomputable def za2 (F : E3 → E3) : ℝ :=
 ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
  det3 (F (sph θ φ))
   (fderiv ℝ (fun p : ℝ × ℝ => F (sph p.1 p.2)) (θ, φ) (1, 0))
   (fderiv ℝ (fun p : ℝ × ℝ => F (sph p.1 p.2)) (θ, φ) (0, 1))
lemma za16 (θ φ : ℝ) :
  HasDerivAt (fun s => sph s φ)
   (mkE3 (Real.cos θ * Real.cos φ) (Real.cos θ * Real.sin φ) (-Real.sin θ)) θ := by
 have h0 : HasDerivAt (fun s => Real.sin s * Real.cos φ) (Real.cos θ * Real.cos φ) θ :=
  (Real.hasDerivAt_sin θ).mul_const _
 have h1 : HasDerivAt (fun s => Real.sin s * Real.sin φ) (Real.cos θ * Real.sin φ) θ :=
  (Real.hasDerivAt_sin θ).mul_const _
 have h2 : HasDerivAt (fun s => Real.cos s) (-Real.sin θ) θ := Real.hasDerivAt_cos θ
 have v2 : HasDerivAt (fun s (i : Fin 3) => match i with
   | 0 => Real.sin s * Real.cos φ | 1 => Real.sin s * Real.sin φ | 2 => Real.cos s)
   (fun i : Fin 3 => match i with
   | 0 => Real.cos θ * Real.cos φ | 1 => Real.cos θ * Real.sin φ | 2 => -Real.sin θ) θ := by
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  ·exact h0
  ·exact h1
  ·exact h2
 exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ v2
lemma za17 (θ φ : ℝ) :
  HasDerivAt (fun s => sph θ s)
   (mkE3 (-Real.sin θ * Real.sin φ) (Real.sin θ * Real.cos φ) 0) φ := by
 have h0 : HasDerivAt (fun s => Real.sin θ * Real.cos s) (-Real.sin θ * Real.sin φ) φ := by
  simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
 have h1 : HasDerivAt (fun s => Real.sin θ * Real.sin s) (Real.sin θ * Real.cos φ) φ :=
  (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
 have h2 : HasDerivAt (fun _ : ℝ => Real.cos θ) 0 φ := hasDerivAt_const φ (Real.cos θ)
 have v2 : HasDerivAt (fun s (i : Fin 3) => match i with
   | 0 => Real.sin θ * Real.cos s | 1 => Real.sin θ * Real.sin s | 2 => Real.cos θ)
   (fun i : Fin 3 => match i with
   | 0 => -Real.sin θ * Real.sin φ | 1 => Real.sin θ * Real.cos φ | 2 => 0) φ := by
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  ·exact h0
  ·exact h1
  ·exact h2
 exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt φ v2
lemma zd18 : za2 id = 4 * Real.pi := by
 dsimp [za2]
 have q4 : ∀ θ φ : ℝ,
   det3 (sph θ φ)
    (fderiv ℝ (fun p : ℝ × ℝ => sph p.1 p.2) (θ, φ) (1, 0))
    (fderiv ℝ (fun p : ℝ × ℝ => sph p.1 p.2) (θ, φ) (0, 1)) = Real.sin θ := by
  intro θ φ
  have v2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => sph p.1 p.2) (θ, φ) :=
   zg11.differentiable (by norm_num) (θ, φ)
  have v3 : fderiv ℝ (fun p : ℝ × ℝ => sph p.1 p.2) (θ, φ) (1, 0) =
    mkE3 (Real.cos θ * Real.cos φ) (Real.cos θ * Real.sin φ) (-Real.sin θ) := by
   have h1 := v2.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ φ))
   exact h1.unique (za16 θ φ)
  have w3 : fderiv ℝ (fun p : ℝ × ℝ => sph p.1 p.2) (θ, φ) (0, 1) =
    mkE3 (-Real.sin θ * Real.sin φ) (Real.sin θ * Real.cos φ) 0 := by
   have h1 := v2.hasFDerivAt.comp_hasDerivAt φ ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id' φ))
   exact h1.unique (za17 θ φ)
  rw [v3, w3]
  simp only [det3, sph, zd10, zb13, zc13]
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq θ
  linear_combination Real.sin θ ^ 3 * h1 + Real.sin θ * Real.cos θ ^ 2 * h1 + Real.sin θ * h2
 simp_rw [q4]
 simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
  intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
 ring
lemma zg18 : za2 reflE3 = -(4 * Real.pi) := by
 have v3 : ∀ θ φ : ℝ,
   fderiv ℝ (fun p : ℝ × ℝ => reflE3 (sph p.1 p.2)) (θ, φ) =
    reflE3.toContinuousLinearEquiv.toContinuousLinearMap.comp
     (fderiv ℝ (fun p : ℝ × ℝ => sph p.1 p.2) (θ, φ)) := by
  intro θ φ
  have v2 := zg11.differentiable (by norm_num) (θ, φ)
  exact (reflE3.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp (θ, φ)
   v2.hasFDerivAt).fderiv
 dsimp [za2]
 simp_rw [v3, ContinuousLinearMap.comp_apply]
 have w3 : ∀ θ φ : ℝ,
   det3 (reflE3 (sph θ φ))
    (reflE3.toContinuousLinearEquiv.toContinuousLinearMap
     (fderiv ℝ (fun p : ℝ × ℝ => sph p.1 p.2) (θ, φ) (1, 0)))
    (reflE3.toContinuousLinearEquiv.toContinuousLinearMap
     (fderiv ℝ (fun p : ℝ × ℝ => sph p.1 p.2) (θ, φ) (0, 1))) =
   -det3 (sph θ φ)
    (fderiv ℝ (fun p : ℝ × ℝ => sph p.1 p.2) (θ, φ) (1, 0))
    (fderiv ℝ (fun p : ℝ × ℝ => sph p.1 p.2) (θ, φ) (0, 1)) :=
  fun θ φ => zf24 _ _ _
 simp_rw [w3, intervalIntegral.integral_neg]
 exact congrArg Neg.neg zd18
theorem zg3 {H : ℝ × E3 → E3} (hH : ContDiff ℝ 2 H)
  (q26 : ∀ (t : ℝ) (x : E3), x ∈ S2 → H (t, x) ∈ S2) :
  za2 (fun x => H (1, x)) = za2 (fun x => H (0, x)) := by
 let K : ℝ × ℝ × ℝ → E3 := fun q => H (q.1, sph q.2.1 q.2.2)
 have hK : ContDiff ℝ 2 K :=
  hH.comp (contDiff_fst.prodMk (zg11.comp contDiff_snd))
 have w6 : ∀ q, DifferentiableAt ℝ K q := fun q => hK.differentiable (by norm_num) q
 have v3 : ContDiff ℝ 1 (fderiv ℝ K) :=
  hK.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
 have v2 : ∀ q, DifferentiableAt ℝ (fderiv ℝ K) q :=
  fun q => v3.differentiable (by norm_num) q
 let et : ℝ × ℝ × ℝ := (1, 0, 0)
 let q12 : ℝ × ℝ × ℝ := (0, 1, 0)
 let v12 : ℝ × ℝ × ℝ := (0, 0, 1)
 let Kt : ℝ × ℝ × ℝ → E3 := fun q => fderiv ℝ K q et
 let v10 : ℝ × ℝ × ℝ → E3 := fun q => fderiv ℝ K q q12
 let w10 : ℝ × ℝ × ℝ → E3 := fun q => fderiv ℝ K q v12
 let D2 : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] E3 :=
  fun q => fderiv ℝ (fderiv ℝ K) q
 have q16 : ∀ q v w, D2 q v w = D2 q w v := fun q v w =>
  second_derivative_symmetric (fun y => (w6 y).hasFDerivAt) (v2 q).hasFDerivAt v w
 have v16 : ∀ (t θ φ : ℝ), HasDerivAt (fun s => K (s, θ, φ)) (Kt (t, θ, φ)) t := by
  intro t θ φ
  have h := (w6 (t, θ, φ)).hasFDerivAt.comp_hasDerivAt t
   ((hasDerivAt_id' t).prodMk ((hasDerivAt_const t θ).prodMk (hasDerivAt_const t φ)))
  exact h
 have w8 : ∀ (t θ φ : ℝ), HasDerivAt (fun s => K (t, s, φ)) (v10 (t, θ, φ)) θ := by
  intro t θ φ
  have h := (w6 (t, θ, φ)).hasFDerivAt.comp_hasDerivAt θ
   ((hasDerivAt_const θ t).prodMk ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ φ)))
  exact h
 have q9 : ∀ (t θ φ : ℝ), HasDerivAt (fun s => K (t, θ, s)) (w10 (t, θ, φ)) φ := by
  intro t θ φ
  have h := (w6 (t, θ, φ)).hasFDerivAt.comp_hasDerivAt φ
   ((hasDerivAt_const φ t).prodMk ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id' φ)))
  exact h
 have v21 : ∀ (v : ℝ × ℝ × ℝ) (t θ φ : ℝ),
   HasDerivAt (fun s => fderiv ℝ K (s, θ, φ) v) (D2 (t, θ, φ) et v) t := by
  intro v t θ φ
  have h := ((ContinuousLinearMap.apply ℝ E3 v).hasFDerivAt.comp (t, θ, φ)
   (v2 (t, θ, φ)).hasFDerivAt).comp_hasDerivAt t
   ((hasDerivAt_id' t).prodMk ((hasDerivAt_const t θ).prodMk (hasDerivAt_const t φ)))
  exact h
 have q18 : ∀ (v : ℝ × ℝ × ℝ) (t θ φ : ℝ),
   HasDerivAt (fun s => fderiv ℝ K (t, s, φ) v) (D2 (t, θ, φ) q12 v) θ := by
  intro v t θ φ
  have h := ((ContinuousLinearMap.apply ℝ E3 v).hasFDerivAt.comp (t, θ, φ)
   (v2 (t, θ, φ)).hasFDerivAt).comp_hasDerivAt θ
   ((hasDerivAt_const θ t).prodMk ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ φ)))
  exact h
 have w16 : ∀ (v : ℝ × ℝ × ℝ) (t θ φ : ℝ),
   HasDerivAt (fun s => fderiv ℝ K (t, θ, s) v) (D2 (t, θ, φ) v12 v) φ := by
  intro v t θ φ
  have h := ((ContinuousLinearMap.apply ℝ E3 v).hasFDerivAt.comp (t, θ, φ)
   (v2 (t, θ, φ)).hasFDerivAt).comp_hasDerivAt φ
   ((hasDerivAt_const φ t).prodMk ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id' φ)))
  exact h
 have w5 : ∀ q, dot3 (K q) (K q) = 1 := by
  intro q
  rw [zg15]
  have h1 : ‖K q‖ = 1 := ze1.mp (q26 q.1 (sph q.2.1 q.2.2) (zb18 q.2.1 q.2.2))
  rw [h1]; ring
 have w9 : ∀ q, dot3 (K q) (Kt q) = 0 := by
  rintro ⟨t, θ, φ⟩
  have hd := ze10 (v16 t θ φ) (v16 t θ φ)
  have w4 : (fun s => dot3 (K (s, θ, φ)) (K (s, θ, φ))) = fun _ => (1 : ℝ) :=
   funext fun s => w5 (s, θ, φ)
  rw [w4] at hd
  have q21 := hd.unique (hasDerivAt_const t (1 : ℝ))
  have w20 : dot3 (Kt (t, θ, φ)) (K (t, θ, φ)) = dot3 (K (t, θ, φ)) (Kt (t, θ, φ)) := by
   dsimp [dot3]; ring
  linarith
 have q7 : ∀ q, dot3 (K q) (v10 q) = 0 := by
  rintro ⟨t, θ, φ⟩
  have hd := ze10 (w8 t θ φ) (w8 t θ φ)
  have w4 : (fun s => dot3 (K (t, s, φ)) (K (t, s, φ))) = fun _ => (1 : ℝ) :=
   funext fun s => w5 (t, s, φ)
  rw [w4] at hd
  have q21 := hd.unique (hasDerivAt_const θ (1 : ℝ))
  have w20 : dot3 (v10 (t, θ, φ)) (K (t, θ, φ)) = dot3 (K (t, θ, φ)) (v10 (t, θ, φ)) := by
   dsimp [dot3]; ring
  linarith
 have v7 : ∀ q, dot3 (K q) (w10 q) = 0 := by
  rintro ⟨t, θ, φ⟩
  have hd := ze10 (q9 t θ φ) (q9 t θ φ)
  have w4 : (fun s => dot3 (K (t, θ, s)) (K (t, θ, s))) = fun _ => (1 : ℝ) :=
   funext fun s => w5 (t, θ, s)
  rw [w4] at hd
  have q21 := hd.unique (hasDerivAt_const φ (1 : ℝ))
  have w20 : dot3 (w10 (t, θ, φ)) (K (t, θ, φ)) = dot3 (K (t, θ, φ)) (w10 (t, θ, φ)) := by
   dsimp [dot3]; ring
  linarith
 let A : ℝ × ℝ × ℝ → ℝ := fun q => det3 (K q) (v10 q) (w10 q)
 let B : ℝ × ℝ × ℝ → ℝ := fun q => det3 (K q) (Kt q) (w10 q)
 let C : ℝ × ℝ × ℝ → ℝ := fun q => det3 (K q) (v10 q) (Kt q)
 let v15 : ℝ × ℝ × ℝ → ℝ := fun q =>
  det3 (Kt q) (v10 q) (w10 q) + det3 (K q) (D2 q et q12) (w10 q) + det3 (K q) (v10 q) (D2 q et v12)
 let w7 : ℝ × ℝ × ℝ → ℝ := fun q =>
  det3 (v10 q) (Kt q) (w10 q) + det3 (K q) (D2 q q12 et) (w10 q) + det3 (K q) (Kt q) (D2 q q12 v12)
 let q13 : ℝ × ℝ × ℝ → ℝ := fun q =>
  det3 (w10 q) (v10 q) (Kt q) + det3 (K q) (D2 q v12 q12) (Kt q) + det3 (K q) (v10 q) (D2 q v12 et)
 have w15 : ∀ t θ φ, HasDerivAt (fun s => A (s, θ, φ)) (v15 (t, θ, φ)) t :=
  fun t θ φ => zf10 (v16 t θ φ) (v21 q12 t θ φ) (v21 v12 t θ φ)
 have w12 : ∀ t θ φ, HasDerivAt (fun s => B (t, s, φ)) (w7 (t, θ, φ)) θ :=
  fun t θ φ => zf10 (w8 t θ φ) (q18 et t θ φ) (q18 v12 t θ φ)
 have q14 : ∀ t θ φ, HasDerivAt (fun s => C (t, θ, s)) (q13 (t, θ, φ)) φ :=
  fun t θ φ => zf10 (q9 t θ φ) (w16 q12 t θ φ) (w16 et t θ φ)
 have v13 : ∀ q, v15 q = w7 q + q13 q := by
  intro q
  dsimp [v15, w7, q13]
  have h1 : det3 (Kt q) (v10 q) (w10 q) = 0 :=
   zb6 (w5 q) (w9 q) (q7 q) (v7 q)
  have h2 : det3 (v10 q) (Kt q) (w10 q) = 0 :=
   zb6 (w5 q) (q7 q) (w9 q) (v7 q)
  have h3 : det3 (w10 q) (v10 q) (Kt q) = 0 :=
   zb6 (w5 q) (v7 q) (q7 q) (w9 q)
  rw [h1, h2, h3, q16 q q12 et, q16 q v12 et, q16 q v12 q12,
   ze24 (K q) (D2 q q12 v12) (Kt q)]
  ring
 have q5 : Continuous K := hK.continuous
 have v5 : Continuous Kt :=
  (ContinuousLinearMap.apply ℝ E3 et).continuous.comp v3.continuous
 have w3 : Continuous v10 :=
  (ContinuousLinearMap.apply ℝ E3 q12).continuous.comp v3.continuous
 have q4 : Continuous w10 :=
  (ContinuousLinearMap.apply ℝ E3 v12).continuous.comp v3.continuous
 have v4 : ∀ v w, Continuous (fun q => D2 q v w) := by
  intro v w
  have w26 : ContDiff ℝ 0 (fun q => fderiv ℝ (fderiv ℝ K) q) :=
   v3.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
  exact (ContinuousLinearMap.apply ℝ E3 w).continuous.comp
   ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ × ℝ) →L[ℝ] E3) v).continuous.comp w26.continuous)
 have v9 : Continuous A := zg2 q5 w3 q4
 have q8 : Continuous v15 :=
  ((zg2 v5 w3 q4).add
   (zg2 q5 (v4 et q12) q4)).add
   (zg2 q5 w3 (v4 et v12))
 have q6 : Continuous w7 :=
  ((zg2 w3 v5 q4).add
   (zg2 q5 (v4 q12 et) q4)).add
   (zg2 q5 v5 (v4 q12 v12))
 have v8 : Continuous q13 :=
  ((zg2 q4 w3 v5).add
   (zg2 q5 (v4 v12 q12) v5)).add
   (zg2 q5 w3 (v4 v12 et))
 have w14 : ∀ t φ, w10 (t, 0, φ) = 0 := by
  intro t φ
  have w4 : (fun s => K (t, 0, s)) = fun _ => H (t, mkE3 0 0 1) :=
   funext fun s => by simp [K, zc30]
  have hd := q9 t 0 φ
  rw [w4] at hd
  exact hd.unique (hasDerivAt_const φ _)
 have q20 : ∀ t φ, w10 (t, Real.pi, φ) = 0 := by
  intro t φ
  have w4 : (fun s => K (t, Real.pi, s)) = fun _ => H (t, mkE3 0 0 (-1)) :=
   funext fun s => by simp [K, sph_pi]
  have hd := q9 t Real.pi φ
  rw [w4] at hd
  exact hd.unique (hasDerivAt_const φ _)
 have w19 : ∀ t φ, B (t, 0, φ) = 0 := fun t φ => by
  dsimp [B]; rw [w14 t φ, zg14]
 have w25 : ∀ t φ, B (t, Real.pi, φ) = 0 := fun t φ => by
  dsimp [B]; rw [q20 t φ, zg14]
 have w13 : ∀ t θ φ, K (t, θ, φ + 2 * Real.pi) = K (t, θ, φ) :=
  fun t θ φ => by simp [K, za20]
 have v22 : ∀ t θ, C (t, θ, 2 * Real.pi) = C (t, θ, 0) := by
  intro t θ
  have q25 : K (t, θ, 2 * Real.pi) = K (t, θ, 0) := by
   simpa using w13 t θ 0
  have q22 : Kt (t, θ, 2 * Real.pi) = Kt (t, θ, 0) := by
   have h1 := v16 t θ (2 * Real.pi)
   have h2 : (fun s => K (s, θ, 2 * Real.pi)) = (fun s => K (s, θ, 0)) :=
    funext fun s => by simpa using w13 s θ 0
   rw [h2] at h1
   exact h1.unique (v16 t θ 0)
  have v19 : v10 (t, θ, 2 * Real.pi) = v10 (t, θ, 0) := by
   have h1 := w8 t θ (2 * Real.pi)
   have h2 : (fun s => K (t, s, 2 * Real.pi)) = (fun s => K (t, s, 0)) :=
    funext fun s => by simpa using w13 t s 0
   rw [h2] at h1
   exact h1.unique (w8 t θ 0)
  dsimp [C]; rw [q25, q22, v19]
 let g : ℝ → ℝ := fun t => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), A (t, θ, φ)
 have q11 : ∀ t : ℝ, HasDerivAt g 0 t := by
  intro t
  let q29 : Set (ℝ × ℝ × ℝ) :=
   Set.Icc (t - 1) (t + 1) ×ˢ (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
  have q15 : IsCompact q29 :=
   isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := q15.exists_bound_of_continuousOn q8.continuousOn
  have v24 : 0 ≤ max M 0 := le_max_right M 0
  let M' := max M 0
  have v18 : ∀ s ∈ Set.Icc (t - 1) (t + 1), ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
    ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖v15 (s, θ, φ)‖ ≤ M' :=
   fun s hs θ v17 φ v20 => (hM (s, θ, φ) ⟨hs, v17, v20⟩).trans (le_max_left M 0)
  have w21 : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ s ∈ Set.Ioo (t - 1) (t + 1),
    HasDerivAt (fun u => ∫ φ in (0 : ℝ)..(2 * Real.pi), A (u, θ, φ))
     (∫ φ in (0 : ℝ)..(2 * Real.pi), v15 (s, θ, φ)) s := by
   intro θ v17 s hs
   have w27 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u φ => A (u, θ, φ)) (F' := fun u φ => v15 (u, θ, φ))
    (bound := fun _ => M') (s := Set.Ioo (t - 1) (t + 1)) (x₀ := s)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (isOpen_Ioo.mem_nhds hs)
    (Filter.Eventually.of_forall fun u =>
     (v9.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    ((v9.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    ((q8.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun φ v20 u hu => by
     rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at v20
     exact v18 u ⟨hu.1.le, hu.2.le⟩ θ v17 φ ⟨v20.1.le, v20.2⟩)
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (Filter.Eventually.of_forall fun φ _ u _ => w15 u θ φ)
   exact w27.2
  have v6 : ∀ u : ℝ, Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), A (u, θ, φ)) := by
   intro u
   have q28 : Continuous (Function.uncurry fun θ φ => A (u, θ, φ)) :=
    v9.comp (continuous_const.prodMk continuous_id)
   exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' q28 _ _
  have q10 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), v15 (t, θ, φ)) := by
   have v28 : Continuous (Function.uncurry fun θ φ => v15 (t, θ, φ)) :=
    q8.comp (continuous_const.prodMk continuous_id)
   exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' v28 _ _
  have w18 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (μ := MeasureTheory.volume)
   (F := fun u θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), A (u, θ, φ))
   (F' := fun u θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), v15 (u, θ, φ))
   (bound := fun _ => (2 * Real.pi) * M') (s := Set.Ioo (t - 1) (t + 1)) (x₀ := t)
   (a := (0 : ℝ)) (b := Real.pi)
   (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
   (Filter.Eventually.of_forall fun u => (v6 u).aestronglyMeasurable)
   ((v6 t).intervalIntegrable _ _)
   q10.aestronglyMeasurable
   (Filter.Eventually.of_forall fun θ v17 u hu => by
    rw [Set.uIoc_of_le Real.pi_pos.le] at v17
    have w28 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M')
     (a := (0 : ℝ)) (b := 2 * Real.pi) (f := fun φ => v15 (u, θ, φ))
     (fun φ v20 => by
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at v20
      exact v18 u ⟨hu.1.le, hu.2.le⟩ θ ⟨v17.1.le, v17.2⟩ φ ⟨v20.1.le, v20.2⟩)
    have q27 : |2 * Real.pi - 0| = 2 * Real.pi := by
     rw [sub_zero, abs_of_nonneg (by positivity)]
    rw [q27] at w28
    linarith)
   (intervalIntegrable_const (μ := MeasureTheory.volume))
   (Filter.Eventually.of_forall fun θ v17 u hu => by
    rw [Set.uIoc_of_le Real.pi_pos.le] at v17
    exact w21 θ ⟨v17.1.le, v17.2⟩ u hu)
  have v14 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), v15 (t, θ, φ)) = 0 := by
   have v23 : ∀ θ : ℝ,
     (∫ φ in (0 : ℝ)..(2 * Real.pi), v15 (t, θ, φ)) =
     (∫ φ in (0 : ℝ)..(2 * Real.pi), w7 (t, θ, φ)) +
     (∫ φ in (0 : ℝ)..(2 * Real.pi), q13 (t, θ, φ)) := by
    intro θ
    simp_rw [v13]
    exact intervalIntegral.integral_add
     ((q6.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
     ((v8.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
   have w11 : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), q13 (t, θ, φ)) = 0 := by
    intro θ
    have w22 := intervalIntegral.integral_eq_sub_of_hasDerivAt
     (a := (0 : ℝ)) (b := 2 * Real.pi)
     (f := fun φ => C (t, θ, φ)) (f' := fun φ => q13 (t, θ, φ))
     (fun φ _ => q14 t θ φ)
     ((v8.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    rw [w22, v22 t θ, sub_self]
   simp_rw [v23, w11, add_zero]
   have v25 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), w7 (t, θ, φ)) =
     ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, w7 (t, θ, φ) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have v26 : MeasureTheory.Integrable (Function.uncurry fun θ φ => w7 (t, θ, φ))
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod
       (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
     have w24 : IsCompact (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
     have v27 : Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆
       Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
     have q23 : Continuous (Function.uncurry fun θ φ => w7 (t, θ, φ)) :=
      q6.comp (continuous_const.prodMk continuous_id)
     rw [MeasureTheory.Measure.prod_restrict]
     exact (q23.continuousOn.integrableOn_compact w24).mono_set v27
    rw [MeasureTheory.integral_integral_swap v26]
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
   rw [v25]
   have v11 : ∀ φ : ℝ, (∫ θ in (0 : ℝ)..Real.pi, w7 (t, θ, φ)) = 0 := by
    intro φ
    have w22 := intervalIntegral.integral_eq_sub_of_hasDerivAt
     (a := (0 : ℝ)) (b := Real.pi)
     (f := fun θ => B (t, θ, φ)) (f' := fun θ => w7 (t, θ, φ))
     (fun θ _ => w12 t θ φ)
     ((q6.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
    rw [w22, w25 t φ, w19 t φ, sub_self]
   simp_rw [v11, intervalIntegral.integral_zero]
  rw [v14] at w18
  exact w18.2
 have w17 : g 1 = g 0 :=
  is_const_of_deriv_eq_zero (fun t => (q11 t).differentiableAt)
   (fun t => (q11 t).deriv) 1 0
 have q17 : ∀ t : ℝ, g t = za2 (fun x => H (t, x)) := by
  intro t
  dsimp [g, za2, A]
  congr 1; ext θ; congr 1; ext φ
  have q19 : DifferentiableAt ℝ (fun p : ℝ × ℝ => H (t, sph p.1 p.2)) (θ, φ) :=
   (hH.comp (contDiff_const.prodMk zg11)).differentiable (by norm_num) (θ, φ)
  have q24 : v10 (t, θ, φ) =
    fderiv ℝ (fun p : ℝ × ℝ => H (t, sph p.1 p.2)) (θ, φ) (1, 0) := by
   have h1 := q19.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ φ))
   exact (w8 t θ φ).unique h1
  have w23 : w10 (t, θ, φ) =
    fderiv ℝ (fun p : ℝ × ℝ => H (t, sph p.1 p.2)) (θ, φ) (0, 1) := by
   have h1 := q19.hasFDerivAt.comp_hasDerivAt φ ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id' φ))
   exact (q9 t θ φ).unique h1
  rw [q24, w23]
 rw [← q17 1, ← q17 0]
 exact w17
lemma ze4 (f : I × S2 → ℝ) (hf : Continuous f) {ε : ℝ} (v5 : 0 < ε) :
  ∃ F : ℝ × E3 → ℝ, ContDiff ℝ 2 F ∧ ∀ (t : I) (x : S2), |F (t, x.1) - f (t, x)| < ε := by
 let v2 : Subalgebra ℝ C(I × S2, ℝ) :=
  {carrier := {g : C(I × S2, ℝ) | ∃ F : ℝ × E3 → ℝ, ContDiff ℝ 2 F ∧
    ∀ p : I × S2, g p = F (p.1, p.2.1)}
   mul_mem' := by
    rintro _ _ ⟨F₁, hF₁, rfl_1⟩ ⟨F₂, hF₂, rfl_2⟩
    exact ⟨fun q => F₁ q * F₂ q, hF₁.mul hF₂, fun p => by simp [rfl_1 p, rfl_2 p]⟩
   add_mem' := by
    rintro _ _ ⟨F₁, hF₁, rfl_1⟩ ⟨F₂, hF₂, rfl_2⟩
    exact ⟨fun q => F₁ q + F₂ q, hF₁.add hF₂, fun p => by simp [rfl_1 p, rfl_2 p]⟩
   algebraMap_mem' := fun r =>
    ⟨fun _ => r, contDiff_const, fun _ => rfl⟩ }
 have q4 : v2.SeparatesPoints := by
  rintro ⟨v4, v3⟩ ⟨t₂, x₂⟩ hne
  by_cases ht : (v4 : ℝ) ≠ (t₂ : ℝ)
  ·refine ⟨fun p : I × S2 => (p.1 : ℝ), ?_, ht⟩
   refine ⟨⟨fun p => (p.1 : ℝ), continuous_subtype_val.comp continuous_fst⟩, ?_, rfl⟩
   exact ⟨Prod.fst, contDiff_fst, fun _ => rfl⟩
  ·push Not at ht
   have hx : v3.1 ≠ x₂.1 := by
    intro q5
    apply hne
    exact Prod.ext (Subtype.ext ht) (Subtype.ext q5)
   have hi : ∃ i : Fin 3, v3.1 i ≠ x₂.1 i := by
    by_contra hall
    push Not at hall
    exact hx (by ext i; exact hall i)
   obtain ⟨i, hi⟩ := hi
   refine ⟨fun p : I × S2 => p.2.1 i, ?_, hi⟩
   refine ⟨⟨fun p => p.2.1 i,
    (EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_snd)⟩, ?_, rfl⟩
   exact ⟨fun q => q.2 i, ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.of_le le_top).comp contDiff_snd,
    fun _ => rfl⟩
 obtain ⟨⟨g, ⟨F, hF, w4⟩⟩, w3⟩ :=
  ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints v2 q4 f hf ε v5
 refine ⟨F, hF, fun t x => ?_⟩
 simpa [Real.norm_eq_abs, w4 (t, x)] using w3 (t, x)
theorem za6 : IsOrientationReversing eqRefl := by
 rintro ⟨H⟩
 have v5 : Continuous (fun p : I × S2 => (H p : E3)) :=
  continuous_subtype_val.comp H.continuous
 obtain ⟨P0, w17, h0⟩ := ze4 (fun p => (H p : E3) 0)
  ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp v5) (by norm_num : (0 : ℝ) < 1 / 6)
 obtain ⟨P1, v15, h1⟩ := ze4 (fun p => (H p : E3) 1)
  ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp v5) (by norm_num : (0 : ℝ) < 1 / 6)
 obtain ⟨P2, v16, h2⟩ := ze4 (fun p => (H p : E3) 2)
  ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp v5) (by norm_num : (0 : ℝ) < 1 / 6)
 let P : ℝ × E3 → E3 := fun q => mkE3 (P0 q) (P1 q) (P2 q)
 have v6 : ContDiff ℝ 2 P := zg16 w17 v15 v16
 have q5 : ∀ (t : I) (x : S2), ‖P (t, x.1) - (H (t, x) : E3)‖ < 1 / 3 := by
  intro t x
  have q18 : ‖P (t, x.1) - (H (t, x) : E3)‖ ^ 2 < (1 / 3 : ℝ) ^ 2 := by
   rw [za3]
   have c0 := h0 t x
   have c1 := h1 t x
   have c2 := h2 t x
   have s0 : (P0 (t, x.1) - (H (t, x) : E3) 0) ^ 2 < (1 / 6) ^ 2 := by
    nlinarith [abs_lt.mp c0]
   have s1 : (P1 (t, x.1) - (H (t, x) : E3) 1) ^ 2 < (1 / 6) ^ 2 := by
    nlinarith [abs_lt.mp c1]
   have s2 : (P2 (t, x.1) - (H (t, x) : E3) 2) ^ 2 < (1 / 6) ^ 2 := by
    nlinarith [abs_lt.mp c2]
   change (P0 (t, x.1) - (H (t, x) : E3) 0) ^ 2 +
       (P1 (t, x.1) - (H (t, x) : E3) 1) ^ 2 +
       (P2 (t, x.1) - (H (t, x) : E3) 2) ^ 2 < (1 / 3 : ℝ) ^ 2
   linarith
  nlinarith [norm_nonneg (P (t, x.1) - (H (t, x) : E3))]
 have v4 : ∀ (u v : E3) (s : ℝ), ‖u‖ = 1 → ‖v - u‖ < 1 / 3 → s ∈ Set.Icc (0 : ℝ) 1 →
   (1 - s) • u + s • v ≠ 0 := by
  intro u v s hu w16 hs q8
  have h1 : (1 - s) • u + s • v = u + s • (v - u) := by
   ext i; simp; ring
  rw [h1] at q8
  have h2 : ‖u‖ = ‖s • (v - u)‖ := by
   have v12 : u = -(s • (v - u)) := eq_neg_of_add_eq_zero_left q8
   calc
    ‖u‖ = ‖-(s • (v - u))‖ := congrArg norm v12
    _ = ‖s • (v - u)‖ := norm_neg _
  rw [hu, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at h2
  have h3 : s * ‖v - u‖ ≤ 1 * (1 / 3) := by
   nlinarith [hs.1, hs.2, norm_nonneg (v - u), w16]
  linarith
 have w7 : ∀ (t : ℝ) (x : E3), x ∈ S2 → P (zc2 t, x) ≠ 0 := by
  intro t x hx q8
  let tI : I := ⟨zc2 t, zf5 t⟩
  let xS : S2 := ⟨x, hx⟩
  have q15 := q5 tI xS
  change ‖P (zc2 t, x) - (H (tI, xS) : E3)‖ < 1 / 3 at q15
  rw [q8, zero_sub, norm_neg, norm_S2] at q15
  linarith
 let Q1 : ℝ × E3 → E3 := fun q => (1 - zc2 q.1) • reflE3 q.2 + zc2 q.1 • P (0, q.2)
 have q9 : ContDiff ℝ 2 Q1 :=
  ((contDiff_const.sub (zf3.comp contDiff_fst)).smul
   (reflE3.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp contDiff_snd)).add
  ((zf3.comp contDiff_fst).smul
   (v6.comp (contDiff_const.prodMk contDiff_snd)))
 have q6 : ∀ (t : ℝ) (x : E3), x ∈ S2 → Q1 (t, x) ≠ 0 := by
  intro t x hx
  have v13 : ‖reflE3 x‖ = 1 := by simp [ze1.mp hx]
  have w8 : ‖P (0, x) - reflE3 x‖ < 1 / 3 := by
   have w15 : (H (0, ⟨x, hx⟩) : E3) = reflE3 x := congrArg Subtype.val (H.map_zero_left ⟨x, hx⟩)
   rw [← w15]
   exact q5 0 ⟨x, hx⟩
  exact v4 (reflE3 x) (P (0, x)) (zc2 t) v13 w8 (zf5 t)
 let v3 (Q : ℝ × E3 → E3) (q : ℝ × E3) : ℝ :=
  Real.sqrt (‖Q q‖ ^ 2 + (‖q.2‖ ^ 2 - 1) ^ 2)
 have w4 : ∀ {Q : ℝ × E3 → E3}, ContDiff ℝ 2 Q →
   (∀ t x, x ∈ S2 → Q (t, x) ≠ 0) →
   ContDiff ℝ 2 (fun q => (v3 Q q)⁻¹ • Q q) := by
  intro Q hQ w9
  have v8 : ContDiff ℝ 2 (fun q : ℝ × E3 => ‖Q q‖ ^ 2 + (‖q.2‖ ^ 2 - 1) ^ 2) :=
   ((contDiff_norm_sq ℝ).of_le le_top |>.comp hQ).add
    ((((contDiff_norm_sq ℝ).of_le le_top |>.comp contDiff_snd).sub contDiff_const).pow 2)
  have w11 : ∀ q : ℝ × E3, 0 < ‖Q q‖ ^ 2 + (‖q.2‖ ^ 2 - 1) ^ 2 := by
   intro q
   by_cases hx : ‖q.2‖ = 1
   ·have w14 : Q q ≠ 0 := w9 q.1 q.2 (ze1.mpr hx)
    have : 0 < ‖Q q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr w14)
    positivity
   ·have w14 : ‖q.2‖ ^ 2 - 1 ≠ 0 := by
     intro h0
     apply hx
     nlinarith [norm_nonneg q.2]
    have : 0 < (‖q.2‖ ^ 2 - 1) ^ 2 := sq_pos_of_ne_zero w14
    positivity
  have w10 : ContDiff ℝ 2 (v3 Q) :=
   v8.sqrt (fun q => ne_of_gt (w11 q))
  exact (w10.inv (fun q => ne_of_gt (Real.sqrt_pos.mpr (w11 q)))).smul hQ
 have w3 : ∀ {Q : ℝ × E3 → E3}, (∀ t x, x ∈ S2 → Q (t, x) ≠ 0) →
   ∀ t x, x ∈ S2 → (v3 Q (t, x))⁻¹ • Q (t, x) ∈ S2 := by
  intro Q w9 t x hx
  rw [ze1]
  have v17 : ‖x‖ = 1 := ze1.mp hx
  have q17 : v3 Q (t, x) = ‖Q (t, x)‖ := by
   dsimp [v3]
   rw [v17]
   simp [Real.sqrt_sq (norm_nonneg _)]
  rw [q17, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
   inv_mul_cancel₀ (norm_ne_zero_iff.mpr (w9 t x hx))]
 have v2 : ∀ (Q : ℝ × E3 → E3) (t : ℝ) (x : E3), x ∈ S2 →
   (v3 Q (t, x))⁻¹ • Q (t, x) = (‖Q (t, x)‖)⁻¹ • Q (t, x) := by
  intro Q t x hx
  dsimp [v3]
  rw [ze1.mp hx]
  simp [Real.sqrt_sq (norm_nonneg _)]
 let H1 : ℝ × E3 → E3 := fun q => (v3 Q1 q)⁻¹ • Q1 q
 have q12 := zg3 (w4 q9 q6) (w3 q6)
 let Q2 : ℝ × E3 → E3 := fun q => P (zc2 q.1, q.2)
 have v9 : ContDiff ℝ 2 Q2 := v6.comp ((zf3.comp contDiff_fst).prodMk contDiff_snd)
 let H2 : ℝ × E3 → E3 := fun q => (v3 Q2 q)⁻¹ • Q2 q
 have v11 := zg3 (w4 v9 w7) (w3 w7)
 let Q3 : ℝ × E3 → E3 := fun q => (1 - zc2 q.1) • P (1, q.2) + zc2 q.1 • q.2
 have v10 : ContDiff ℝ 2 Q3 :=
  ((contDiff_const.sub (zf3.comp contDiff_fst)).smul
   (v6.comp (contDiff_const.prodMk contDiff_snd))).add
  ((zf3.comp contDiff_fst).smul contDiff_snd)
 have w5 : ∀ (t : ℝ) (x : E3), x ∈ S2 → Q3 (t, x) ≠ 0 := by
  intro t x hx
  have v13 : ‖x‖ = 1 := ze1.mp hx
  have q10 : ‖P (1, x) - x‖ < 1 / 3 := by
   have q16 : (H (1, ⟨x, hx⟩) : E3) = x := congrArg Subtype.val (H.map_one_left ⟨x, hx⟩)
   calc
    ‖P (1, x) - x‖ = ‖P (1, x) - (H (1, ⟨x, hx⟩) : E3)‖ := by rw [q16]
    _ < 1 / 3 := q5 1 ⟨x, hx⟩
  have h1 := v4 x (P (1, x)) (1 - zc2 t) v13 q10
   ⟨by linarith [(zf5 t).2], by linarith [(zf5 t).1]⟩
  convert h1 using 1
  dsimp [Q3]; ext i; simp; ring
 let H3 : ℝ × E3 → E3 := fun q => (v3 Q3 q)⁻¹ • Q3 q
 have w12 := zg3 (w4 v10 w5) (w3 w5)
 have q4 : ∀ {q7 v7 : E3 → E3}, (∀ x ∈ S2, q7 x = v7 x) → za2 q7 = za2 v7 := by
  intro q7 v7 q8
  have w13 : (fun p : ℝ × ℝ => q7 (sph p.1 p.2)) = (fun p : ℝ × ℝ => v7 (sph p.1 p.2)) :=
   funext fun p => q8 (sph p.1 p.2) (zb18 p.1 p.2)
  dsimp [za2]
  simp_rw [w13]
  congr 1; ext θ; congr 1; ext φ
  rw [q8 (sph θ φ) (zb18 θ φ)]
 have v14 : za2 (fun x => H1 (0, x)) = za2 reflE3 :=
  q4 fun x hx => by
   dsimp [H1]; rw [v2 Q1 0 x hx]
   simp [Q1, zg9, ze1.mp hx]
 have q11 : za2 (fun x => H1 (1, x)) = za2 (fun x => H2 (0, x)) :=
  q4 fun x hx => by
   dsimp [H1, H2]; rw [v2 Q1 1 x hx, v2 Q2 0 x hx]
   simp [Q1, Q2, zg10, zg9]
 have q13 : za2 (fun x => H2 (1, x)) = za2 (fun x => H3 (0, x)) :=
  q4 fun x hx => by
   dsimp [H2, H3]; rw [v2 Q2 1 x hx, v2 Q3 0 x hx]
   simp [Q2, Q3, zg10, zg9]
 have q14 : za2 (fun x => H3 (1, x)) = za2 id :=
  q4 fun x hx => by
   dsimp [H3]; rw [v2 Q3 1 x hx]
   simp [Q3, zg10, ze1.mp hx]
 have w6 : za2 id = za2 reflE3 := by
  calc
   za2 id = za2 (fun x => H3 (1, x)) := q14.symm
   _ = za2 (fun x => H3 (0, x)) := w12
   _ = za2 (fun x => H2 (1, x)) := q13.symm
   _ = za2 (fun x => H2 (0, x)) := v11
   _ = za2 (fun x => H1 (1, x)) := q11.symm
   _ = za2 (fun x => H1 (0, x)) := q12
   _ = za2 reflE3 := v14
 rw [zd18, zg18] at w6
 linarith [Real.pi_pos]
lemma ze9 (p : S2) : IsConnected ({p}ᶜ : Set S2) := by
 have v3 : ‖(p : E3)‖ = 1 := norm_S2 p
 have v2 : Set.range (stereographic v3).symm = ({p}ᶜ : Set S2) := by
  have h := range_stereographic_symm v3 (ze1.mpr v3)
  have w3 : (⟨(p : E3), ze1.mpr v3⟩ : S2) = p := Subtype.ext rfl
  rw [w3] at h
  exact h
 rw [← v2]
 exact isConnected_range (continuous_stereoInvFun v3)
instance connectedSpace_S2 : ConnectedSpace S2 := by
 let p0 : S2 := ⟨mkE3 1 0 0, ze1.mpr (by
  have hsq : ‖mkE3 1 0 0‖ ^ 2 = 1 := by rw [za3]; simp
  nlinarith [norm_nonneg (mkE3 1 0 0)])⟩
 have hconn := ze9 p0
 have hcl : closure ({p0}ᶜ : Set S2) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  by_cases hxp : x = p0
  ·subst hxp
   rw [Metric.mem_closure_iff]
   intro ε hε
   let t := min (ε / 2) 1
   have htpos : 0 < t := lt_min (by positivity) one_pos
   have htle : t ≤ 1 := min_le_right _ _
   let y : E3 := mkE3 (Real.cos t) (Real.sin t) 0
   have hy_mem : y ∈ S2 := by
    rw [ze1]
    have hsq : ‖y‖ ^ 2 = 1 := by
     rw [za3]; simp only [y, zd10, zb13, zc13]
     linarith [Real.sin_sq_add_cos_sq t]
    nlinarith [norm_nonneg y]
   refine ⟨⟨y, hy_mem⟩, ?_, ?_⟩
   ·intro heq
    have hsin : Real.sin t = 0 := by
     have := congrArg (fun z : S2 => z.1 1) heq
     simpa [y, p0] using this
    have hsin_pos : 0 < Real.sin t :=
     Real.sin_pos_of_pos_of_lt_pi htpos (lt_of_le_of_lt htle (by linarith [Real.pi_gt_three]))
    linarith
   ·rw [Subtype.dist_eq, dist_eq_norm]
    have hsq : ‖(p0 : E3) - y‖ ^ 2 = 2 * (1 - Real.cos t) := by
     rw [za3]
     change (1 - Real.cos t) ^ 2 + (0 - Real.sin t) ^ 2 + (0 - 0 : ℝ) ^ 2 = 2 * (1 - Real.cos t)
     nlinarith [Real.sin_sq_add_cos_sq t]
    have hcos : 1 - Real.cos t ≤ t ^ 2 / 2 := by
     have := Real.one_sub_sq_div_two_le_cos (x := t)
     linarith
    have hnorm_le : ‖(p0 : E3) - y‖ ≤ t := by
     nlinarith [norm_nonneg ((p0 : E3) - y), hsq, hcos]
    have ht_lt : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact lt_of_le_of_lt hnorm_le ht_lt
  ·exact subset_closure hxp
 have huniv : IsConnected (Set.univ : Set S2) := hcl ▸ hconn.closure
 exact connectedSpace_iff_univ.mpr huniv
lemma zd1 {K : Set S2} (hK : IsClosed K)
  (v2 : IsConnected K) {w : S2} (hw : w ∈ Kᶜ) :
  IsConnected (connectedComponentIn Kᶜ w)ᶜ := by
 let W := connectedComponentIn Kᶜ w
 have v4 : IsOpen W := hK.isOpen_compl.connectedComponentIn
 have v7 : K ⊆ Wᶜ := fun x hx w8 => connectedComponentIn_subset Kᶜ w w8 hx
 have v3 : ∀ y ∈ Kᶜ, (closure (connectedComponentIn Kᶜ y) ∩ K).Nonempty := by
  intro y hy
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have w4 : IsOpen (connectedComponentIn Kᶜ y) := hK.isOpen_compl.connectedComponentIn
  have w3 : IsClosed (connectedComponentIn Kᶜ y) := by
   refine isClosed_of_closure_subset ?_
   have v5 : closure (connectedComponentIn Kᶜ y) ⊆ Kᶜ := fun z hz v11 =>
    Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, v11⟩
   exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hy)) v5
  have q5 : IsClopen (connectedComponentIn Kᶜ y) := ⟨w3, w4⟩
  have w10 : (connectedComponentIn Kᶜ y).Nonempty := ⟨y, mem_connectedComponentIn hy⟩
  have w7 := q5.eq_univ w10
  obtain ⟨k, hk⟩ := v2.nonempty
  have : k ∈ connectedComponentIn Kᶜ y := w7 ▸ Set.mem_univ k
  exact connectedComponentIn_subset Kᶜ y this hk
 have q7 : Wᶜ = K ∪ ⋃ y ∈ Kᶜ \ W, closure (connectedComponentIn Kᶜ y) := by
  ext x
  constructor
  ·intro hx
   by_cases hxK : x ∈ K
   ·exact Or.inl hxK
   ·refine Or.inr (Set.mem_iUnion₂.mpr ⟨x, ⟨hxK, hx⟩, subset_closure (mem_connectedComponentIn hxK)⟩)
  ·rintro (hxK | hxU)
   ·exact v7 hxK
   ·obtain ⟨y, ⟨q12, w6⟩, hxy⟩ := Set.mem_iUnion₂.mp hxU
    intro w8
    obtain ⟨z, w11, q11⟩ := mem_closure_iff.mp hxy W v4 w8
    have w9 : connectedComponentIn Kᶜ y = W :=
     (connectedComponentIn_eq q11).trans (connectedComponentIn_eq w11).symm
    exact w6 (w9 ▸ mem_connectedComponentIn q12)
 rw [q7]
 obtain ⟨q9, w5⟩ := v2.nonempty
 have q8 : IsPreconnected (K ∪ ⋃ y ∈ Kᶜ \ W, closure (connectedComponentIn Kᶜ y)) := by
  let v8 : Set (Set S2) :=
   {K} ∪ (fun y => K ∪ closure (connectedComponentIn Kᶜ y)) '' (Kᶜ \ W)
  have q6 : K ∪ ⋃ y ∈ Kᶜ \ W, closure (connectedComponentIn Kᶜ y) = ⋃₀ v8 := by
   ext x
   simp only [v8, Set.mem_union, Set.mem_iUnion, Set.mem_sUnion, Set.mem_singleton_iff,
    Set.mem_image, exists_prop]
   constructor
   ·rintro (hxK | ⟨y, hy, hxy⟩)
    ·exact ⟨K, Or.inl rfl, hxK⟩
    ·exact ⟨K ∪ closure (connectedComponentIn Kᶜ y), Or.inr ⟨y, hy, rfl⟩, Or.inr hxy⟩
   ·rintro ⟨A, (rfl | ⟨y, hy, rfl⟩), v9⟩
    ·exact Or.inl v9
    ·rcases v9 with hxK | hxy
     ·exact Or.inl hxK
     ·exact Or.inr ⟨y, hy, hxy⟩
  rw [q6]
  refine isPreconnected_sUnion q9 v8 ?_ ?_
  ·rintro A (rfl | ⟨y, _, rfl⟩)
   ·exact w5
   ·exact Or.inl w5
  ·rintro A (rfl | ⟨y, hy, rfl⟩)
   ·exact v2.isPreconnected
   ·have v6 : (K ∩ closure (connectedComponentIn Kᶜ y)).Nonempty := by
     rcases v3 y hy.1 with ⟨z, v10, q10⟩; exact ⟨z, q10, v10⟩
    exact v2.isPreconnected.union' v6
     isPreconnected_connectedComponentIn.closure
 have q4 : (K ∪ ⋃ y ∈ Kᶜ \ W, closure (connectedComponentIn Kᶜ y)).Nonempty :=
  v2.nonempty.mono Set.subset_union_left
 exact ⟨q4, q8⟩
end OMA.S_mo_428998.Aux
end
section
open OMA.S_mo_428998
open scoped Topology unitInterval
namespace OMA.S_mo_428998.Aux
lemma zd13 {v : E3} (hv : ‖v‖ = 1) (w : (ℝ ∙ v)ᗮ) :
  ‖(stereoInvFun hv w : E3) - v‖ ^ 2 = 16 / (‖(w : E3)‖ ^ 2 + 4) := by
 have v2 : (0 : ℝ) < ‖(w : E3)‖ ^ 2 + 4 := by positivity
 have q4 : inner ℝ (w : E3) v = 0 := by
  rw [real_inner_comm]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
 have v3 : (stereoInvFun hv w : E3) - v =
   (‖(w : E3)‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • (w : E3) - (8 : ℝ) • v) := by
  have h1 : (‖(w : E3)‖ ^ 2 + 4)⁻¹ • ((‖(w : E3)‖ ^ 2 + 4) • v) = v := by
   rw [smul_smul, inv_mul_cancel₀ v2.ne', one_smul]
  calc
   (stereoInvFun hv w : E3) - v
    = (‖(w : E3)‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • (w : E3) + (‖(w : E3)‖ ^ 2 - 4) • v) -
     (‖(w : E3)‖ ^ 2 + 4)⁻¹ • ((‖(w : E3)‖ ^ 2 + 4) • v) := by
      rw [stereoInvFun_apply, h1]; rfl
   _ = (‖(w : E3)‖ ^ 2 + 4)⁻¹ •
     (((4 : ℝ) • (w : E3) + (‖(w : E3)‖ ^ 2 - 4) • v) - (‖(w : E3)‖ ^ 2 + 4) • v) := by
      rw [← smul_sub]
   _ = (‖(w : E3)‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • (w : E3) - (8 : ℝ) • v) := by
      congr 1; ext i; simp; ring
 rw [v3, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos v2, mul_pow, inv_pow]
 have w3 : ‖(4 : ℝ) • (w : E3) - (8 : ℝ) • v‖ ^ 2 = 16 * (‖(w : E3)‖ ^ 2 + 4) := by
  rw [norm_sub_sq_real]
  simp [norm_smul, inner_smul_left, inner_smul_right, q4, hv]
  ring
 rw [w3]
 field_simp [v2.ne']
lemma zd11 {v : E3} (hv : ‖v‖ = 1) :
  ∀ ε > 0, ∃ R > 0, ∀ w : (ℝ ∙ v)ᗮ, R ≤ ‖w‖ →
   dist (stereoInvFun hv w) ⟨v, ze1.mpr hv⟩ < ε := by
 intro ε w3
 refine ⟨4 / ε + 1, by positivity, fun w hw => ?_⟩
 rw [Subtype.dist_eq, dist_eq_norm]
 have q4 := zd13 hv w
 have w4 : 4 / ε < ‖(w : E3)‖ := by
  have : ‖(w : E3)‖ = ‖w‖ := rfl
  linarith
 have v3 : (0 : ℝ) < ‖(w : E3)‖ ^ 2 + 4 := by positivity
 have v4 : 16 / (‖(w : E3)‖ ^ 2 + 4) < ε ^ 2 := by
  rw [div_lt_iff₀ v3]
  have h1 : (4 / ε) ^ 2 < ‖(w : E3)‖ ^ 2 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) w3]
  have h2 : 16 / ε ^ 2 = (4 / ε) ^ 2 := by ring
  rw [← h2] at h1
  have h3 : 16 < ‖(w : E3)‖ ^ 2 * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos w3)).mp h1
  nlinarith [sq_pos_of_pos w3]
 have v2 : ‖(stereoInvFun hv w : E3) - v‖ ^ 2 < ε ^ 2 := q4 ▸ v4
 nlinarith [norm_nonneg ((stereoInvFun hv w : E3) - v)]
theorem zd12 {h : S2 ≃ₜ S2} {p : S2} {U : Set S2}
  (hU : U ∈ 𝓝 p) (q13 : ∀ x ∈ U, h x = x) :
  ContinuousMap.Homotopic (toC h) (ContinuousMap.id S2) := by
 have v10 : ‖(p : E3)‖ = 1 := norm_S2 p
 let st := stereographic v10
 have w14 : (⟨(p : E3), by simp [v10]⟩ : S2) = p := Subtype.ext rfl
 have v4 : h p = p := q13 p (mem_of_mem_nhds hU)
 let V := (ℝ ∙ (p : E3))ᗮ
 have v2 : ∀ x : S2, x ≠ p ↔ x ∈ st.source := by
  intro x; simp [st, stereographic_source, w14]
 let w6 : V → V := fun w => st (h (st.symm w))
 let q9 : V → V := fun w => st (h.symm (st.symm w))
 have q8 : ∀ w : V, h (st.symm w) ≠ p := by
  intro w q12
  have h1 : st.symm w = p := by
   have := congrArg h.symm q12
   simpa [h.symm_apply_eq.mpr v4.symm] using this
  exact (v2 _).mpr (st.map_target (Set.mem_univ w)) h1
 have q4 : ∀ w : V, h.symm (st.symm w) ≠ p := by
  intro w q12
  have h1 : st.symm w = p := by
   have := congrArg h q12
   simpa [v4] using this
  exact (v2 _).mpr (st.map_target (Set.mem_univ w)) h1
 have w8 : Continuous w6 := by
  refine st.continuousOn.comp_continuous (h.continuous.comp (continuous_stereoInvFun v10)) ?_
  intro w; exact (v2 _).mp (q8 w)
 have q6 : Continuous q9 := by
  refine st.continuousOn.comp_continuous (h.symm.continuous.comp (continuous_stereoInvFun v10)) ?_
  intro w; exact (v2 _).mp (q4 w)
 let g : V ≃ₜ V :=
  {toFun := w6
   invFun := q9
   left_inv := fun w => by
    dsimp [w6, q9]
    rw [st.left_inv ((v2 _).mp (q8 w)), h.symm_apply_apply, st.right_inv (Set.mem_univ w)]
   right_inv := fun w => by
    dsimp [w6, q9]
    rw [st.left_inv ((v2 _).mp (q4 w)), h.apply_symm_apply, st.right_inv (Set.mem_univ w)]
   continuous_toFun := w8
   continuous_invFun := q6 }
 obtain ⟨ε, v17, v12⟩ := Metric.mem_nhds_iff.mp hU
 obtain ⟨R, hR, q11⟩ := zd11 v10 ε v17
 have w4 : ∀ w : V, R ≤ ‖w‖ → g w = w := by
  intro w hw
  have w12 : dist (st.symm w) p < ε := by
   have h1 := q11 w hw
   have h2 : (⟨(p : E3), ze1.mpr v10⟩ : S2) = p := Subtype.ext rfl
   simpa [st, stereographic, h2] using h1
  have v11 : st.symm w ∈ U := v12 w12
  dsimp [g, w6]
  rw [q13 _ v11, st.right_inv (Set.mem_univ w)]
 have v7 : ∀ w : V, ‖g w‖ ≤ max R ‖w‖ := by
  intro w
  by_cases hw : R ≤ ‖w‖
  ·rw [w4 w hw]; exact le_max_right _ _
  ·push Not at hw
   have q18 : ‖g w‖ < R := by
    by_contra hge
    push Not at hge
    have h1 : g (g w) = g w := w4 (g w) hge
    have h2 : g w = w := g.injective h1
    rw [h2] at hge
    linarith
   exact (le_of_lt q18).trans (le_max_left _ _)
 let G : I × V → V := fun q =>
  if (q.1 : ℝ) = 0 then q.2 else (q.1 : ℝ) • g ((q.1 : ℝ)⁻¹ • q.2)
 have w10 : ∀ (t : I) (w : V), R ≤ ‖w‖ → G (t, w) = w := by
  intro t w hw
  dsimp [G]
  split_ifs with ht
  ·rfl
  ·have v8 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
   have w15 : (t : ℝ) ≤ 1 := t.2.2
   have h1 : 1 ≤ (t : ℝ)⁻¹ := (one_le_inv₀ v8).mpr w15
   have w5 : R ≤ ‖(t : ℝ)⁻¹ • w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr v8)]
    nlinarith [norm_nonneg w]
   rw [w4 _ w5, smul_smul, mul_inv_cancel₀ v8.ne', one_smul]
 have v9 : Continuous G := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, w⟩
  by_cases ht : (t : ℝ) ≠ 0
  ·have w3 : ContinuousAt (fun q : I × V => (q.1 : ℝ) • g ((q.1 : ℝ)⁻¹ • q.2)) (t, w) := by
    have h1 : ContinuousAt (fun q : I × V => (q.1 : ℝ)) (t, w) :=
     (continuous_subtype_val.comp continuous_fst).continuousAt
    have h2 : ContinuousAt (fun q : I × V => (q.1 : ℝ)⁻¹) (t, w) := h1.inv₀ ht
    exact h1.smul (g.continuous.continuousAt.comp (h2.smul continuous_snd.continuousAt))
   refine w3.congr ?_
   have v5 : IsOpen {q : I × V | (q.1 : ℝ) ≠ 0} :=
    isOpen_ne.preimage (continuous_subtype_val.comp continuous_fst)
   filter_upwards [v5.mem_nhds ht] with q hq
   change (q.1 : ℝ) • g ((q.1 : ℝ)⁻¹ • q.2) =
    if (q.1 : ℝ) = 0 then q.2 else (q.1 : ℝ) • g ((q.1 : ℝ)⁻¹ • q.2)
   rw [if_neg hq]
  ·push Not at ht
   by_cases hw : w ≠ 0
   ·have w13 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have v5 : IsOpen {q : I × V | (q.1 : ℝ) * R < ‖q.2‖} :=
     isOpen_lt ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
      (continuous_norm.comp continuous_snd)
    have v11 : (t, w) ∈ {q : I × V | (q.1 : ℝ) * R < ‖q.2‖} := by
     change (t : ℝ) * R < ‖w‖
     rw [ht, zero_mul]
     exact w13
    refine continuous_snd.continuousAt.congr ?_
    filter_upwards [v5.mem_nhds v11] with q hq
    dsimp [G]
    split_ifs with hq0
    ·rfl
    ·have v3 : 0 < (q.1 : ℝ) := lt_of_le_of_ne q.1.2.1 (Ne.symm hq0)
     have w5 : R ≤ ‖(q.1 : ℝ)⁻¹ • q.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr v3)]
      rw [inv_mul_eq_div, le_div_iff₀ v3]
      have v18 : (q.1 : ℝ) * R < ‖q.2‖ := hq
      linarith
     rw [w4 _ w5, smul_smul, mul_inv_cancel₀ v3.ne', one_smul]
   ·push Not at hw
    rw [Metric.continuousAt_iff]
    intro δ w18
    refine ⟨min (δ / (2 * R)) (δ / 2), lt_min (by positivity) (by positivity), ?_⟩
    intro q hq
    have v13 : (q.1 : ℝ) < δ / (2 * R) := by
     have h1 : dist q.1 t < min (δ / (2 * R)) (δ / 2) :=
      (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using hq)
     have h2 : dist q.1 t < δ / (2 * R) := lt_of_lt_of_le h1 (min_le_left _ _)
     rw [Subtype.dist_eq, ht, Real.dist_eq, sub_zero, abs_of_nonneg q.1.2.1] at h2
     exact h2
    have v14 : ‖q.2‖ < δ / 2 := by
     have h1 : dist q.2 w < min (δ / (2 * R)) (δ / 2) :=
      (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using hq)
     have h2 : dist q.2 w < δ / 2 := lt_of_lt_of_le h1 (min_le_right _ _)
     simpa [hw, dist_zero_right] using h2
    have w17 : G (t, w) = 0 := by simp [G, ht, hw]
    rw [w17, dist_zero_right]
    dsimp [G]
    split_ifs with hq0
    ·exact lt_trans (show ‖(q.2 : E3)‖ < δ / 2 from v14) (by linarith)
    ·have v3 : 0 < (q.1 : ℝ) := lt_of_le_of_ne q.1.2.1 (Ne.symm hq0)
     change ‖(q.1 : ℝ) • g ((q.1 : ℝ)⁻¹ • q.2)‖ < δ
     rw [norm_smul, Real.norm_eq_abs, abs_of_pos v3]
     have w16 := v7 ((q.1 : ℝ)⁻¹ • q.2)
     rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr v3)] at w16
     have q15 : (q.1 : ℝ) * ‖g ((q.1 : ℝ)⁻¹ • q.2)‖ ≤ (q.1 : ℝ) * max R ((q.1 : ℝ)⁻¹ * ‖q.2‖) :=
      mul_le_mul_of_nonneg_left w16 v3.le
     have v15 : (q.1 : ℝ) * max R ((q.1 : ℝ)⁻¹ * ‖q.2‖) < δ := by
      rw [mul_max_of_nonneg _ _ v3.le, ← mul_assoc, mul_inv_cancel₀ v3.ne', one_mul]
      refine max_lt ?_ (by linarith)
      have : (q.1 : ℝ) * R < (δ / (2 * R)) * R := mul_lt_mul_of_pos_right v13 hR
      have v16 : (δ / (2 * R)) * R = δ / 2 := by field_simp [hR.ne']
      linarith
     exact lt_of_le_of_lt q15 v15
 let H : I × S2 → S2 := fun q =>
  if q.2 = p then p else st.symm (G (q.1, st q.2))
 have q5 : ∃ Vp ∈ 𝓝 p, ∀ (t : I) (x : S2), x ∈ Vp → H (t, x) = x := by
  let K : Set S2 := st.symm '' Metric.closedBall (0 : V) R
  have v6 : IsClosed K :=
   (isCompact_closedBall (0 : V) R).image (continuous_stereoInvFun v10) |>.isClosed
  have w7 : p ∉ K := by
   rintro ⟨w, _, hw⟩
   exact (v2 _).mpr (st.map_target (Set.mem_univ w)) hw
  refine ⟨Kᶜ, v6.isOpen_compl.mem_nhds w7, fun t x hx => ?_⟩
  dsimp [H]
  split_ifs with hxp
  ·exact hxp.symm
  ·have w5 : R ≤ ‖st x‖ := by
    by_contra hlt
    push Not at hlt
    apply hx
    refine ⟨st x, by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le, ?_⟩
    exact st.left_inv ((v2 x).mp hxp)
   rw [w10 t (st x) w5]
   exact st.left_inv ((v2 x).mp hxp)
 have w9 : Continuous H := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases hxp : x ≠ p
  ·have v5 : IsOpen {q : I × S2 | q.2 ≠ p} := isOpen_compl_singleton.preimage continuous_snd
   have w11 : ContinuousAt (fun q : I × S2 => st q.2) (t, x) :=
    (st.continuousOn.continuousAt (st.open_source.mem_nhds ((v2 x).mp hxp))).comp
     continuous_snd.continuousAt
   have w3 : ContinuousAt (fun q : I × S2 => st.symm (G (q.1, st q.2))) (t, x) :=
    (continuous_stereoInvFun v10).continuousAt.comp
     (v9.continuousAt.comp (continuous_fst.continuousAt.prodMk w11))
   refine w3.congr ?_
   filter_upwards [v5.mem_nhds hxp] with q hq
   change st.symm (G (q.1, st q.2)) = if q.2 = p then p else st.symm (G (q.1, st q.2))
   rw [if_neg hq]
  ·push Not at hxp
   rcases q5 with ⟨Vp, q17, q10⟩
   refine continuous_snd.continuousAt.congr ?_
   have q14 : Prod.snd ⁻¹' Vp ∈ 𝓝 (t, x) :=
    continuous_snd.continuousAt.preimage_mem_nhds (hxp ▸ q17)
   filter_upwards [q14] with q hq
   exact (q10 q.1 q.2 hq).symm
 have q7 : ContinuousMap.Homotopic (ContinuousMap.id S2) (toC h) := by
  refine ⟨{
   toFun := H
   continuous_toFun := w9
   map_zero_left := fun x => by
    dsimp [H, G]
    by_cases hxp : x = p
    ·rw [if_pos hxp]; exact hxp.symm
    ·rw [if_neg hxp, if_pos rfl]
     exact st.left_inv ((v2 x).mp hxp)
   map_one_left := fun x => by
    by_cases hxp : x = p
    ·simp [H, hxp, v4, toC]
    ·have q16 : ((1 : I) : ℝ) ≠ 0 := one_ne_zero
     change (if x = p then p else st.symm (if ((1 : I) : ℝ) = 0 then st x else
      ((1 : I) : ℝ) • g (((1 : I) : ℝ)⁻¹ • st x))) = h x
     rw [if_neg hxp, if_neg q16, Set.Icc.coe_one, inv_one, one_smul, one_smul]
     dsimp [g, w6]
     rw [st.left_inv ((v2 x).mp hxp)]
     exact st.left_inv ((v2 _).mp (fun q12 => hxp (h.injective (q12.trans v4.symm))))
  }⟩
 exact q7.symm
lemma zc8 {v3 v2 : S2 ≃ₜ S2} {U : Set S2}
  (q5 : IsOpen U) (v4 : U.Nonempty) (w4 : ∀ x ∈ U, v3 x = v2 x) :
  ContinuousMap.Homotopic (toC v3) (toC v2) := by
 obtain ⟨p, hp⟩ := v4
 have q4 : ContinuousMap.Homotopic (toC (v3.trans v2.symm)) (ContinuousMap.id S2) :=
  zd12 (q5.mem_nhds hp) (fun x hx => by
   simp [Homeomorph.trans_apply, w4 x hx])
 have w3 := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (toC v2)) q4
 have h1 : (toC v2).comp (toC (v3.trans v2.symm)) = toC v3 := by
  ext x; simp [toC]
 have h2 : (toC v2).comp (ContinuousMap.id S2) = toC v2 := by
  ext x; rfl
 rw [h1, h2] at w3
 exact w3
lemma zg4 {v2 v3 : S2 ≃ₜ S2} {U : Set S2}
  (v4 : IsOpen U) (w3 : U.Nonempty) (q4 : ∀ x ∈ U, v2 x = v3 x) :
  IsOrientationReversing v2 ↔ IsOrientationReversing v3 :=
 zf6 (zc8 v4 w3 q4)
end OMA.S_mo_428998.Aux
end
section
namespace OMA.S_mo_428998.Disk
open Set Filter Topology Metric
def Logs (X : Type*) [TopologicalSpace X] : Prop :=
 ∀ f : X → ℂ, Continuous f → (∀ x, f x ≠ 0) →
  ∃ g : X → ℂ, Continuous g ∧ ∀ x, Complex.exp (g x) = f x
lemma zb3 {X : Type*} [TopologicalSpace X] [ContractibleSpace X]
  [LocallyPathConnectedSpace X] : Logs X := by
 intro f c h
 obtain ⟨x⟩ : Nonempty X := inferInstance
 obtain ⟨L, ⟨_,he⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
  (⟨f,c⟩ : C(X, ℂ)) (a₀ := x) (Complex.exp_log (h x)) h
 exact ⟨L, L.continuous, fun a => congrFun he a⟩
lemma Logs.transfer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (h : Logs X) (e : X ≃ₜ Y) : Logs Y := by
 intro f c n
 obtain ⟨g,d,m⟩ := h (f ∘ e) (c.comp e.continuous) (fun x => n _)
 exact ⟨g ∘ e.symm, d.comp e.symm.continuous, fun y => by simp [m]⟩
lemma zb17 {X : Type*} [TopologicalSpace X] {A : Set X} (a : IsPreconnected A)
  {f g : X → ℂ} (cf : ContinuousOn f A) (cg : ContinuousOn g A)
  (e : ∀ x ∈ A, Complex.exp (f x) = Complex.exp (g x))
  {x y : X} (hx : x ∈ A) (hy : y ∈ A) : f x - g x = f y - g y := by
 have := isPreconnected_iff_preconnectedSpace.mp a
 have v2 (z : A) : Complex.exp (f z - g z) = 1 := by
  rw [Complex.exp_sub, e z z.2, div_self (Complex.exp_ne_zero _)]
 exact Complex.isCoveringMap_exp.const_of_comp
  (g := fun z : A => f z - g z)
  ((cf.sub cg).comp_continuous continuous_subtype_val (fun z => z.2))
  (fun p q => Subtype.ext ((v2 p).trans (v2 q).symm)) ⟨x,hx⟩ ⟨y,hy⟩
lemma bridge {X : Type*} [TopologicalSpace X] [NormalSpace X] (h : Logs X)
  {U V P A B : Set X} (o : IsOpen U) (v : IsOpen V) (w3 : ∀ z, z ∈ U ∨ z ∈ V)
  (v2 : ∀ z ∈ frontier P, z ∈ U → z ∉ V)
  (ca : IsPreconnected A) (cb : IsPreconnected B) (au : A ⊆ U) (bv : B ⊆ V)
  {x y : X} (ax : x ∈ A) (ay : y ∈ A) (bx : x ∈ B) (v3 : y ∈ B)
  (px : x ∈ P) : y ∈ P := by
 classical
 by_contra py
 obtain ⟨t,zt,ot,_⟩ := exists_continuous_zero_one_of_isClosed o.isClosed_compl v.isClosed_compl
  (disjoint_left.mpr fun z u w => (w3 z).elim u w)
 let d : ℂ := 2 * Real.pi * Complex.I
 have dn : d ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
  (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
 have de : Complex.exp d = 1 := Complex.exp_two_pi_mul_I
 let w : X → ℂ := fun z => (t z : ℂ) * d
 have cw : Continuous w := (Complex.continuous_ofReal.comp t.continuous).mul continuous_const
 have wz {z} (m : z ∉ U) : w z = 0 := by
  have ez : t z = 0 := zt (show z ∈ Uᶜ from m)
  simp [w,ez]
 have wo {z} (m : z ∉ V) : w z = d := by
  have ez : t z = 1 := ot (show z ∈ Vᶜ from m)
  simp [w,ez]
 let f := P.piecewise (fun z => Complex.exp (w z)) (fun _ => (1:ℂ))
 have cf : Continuous f := by
  refine continuous_if ?_ cw.cexp.continuousOn continuousOn_const
  intro z hz
  by_cases u : z ∈ U
  ·exact (congrArg Complex.exp (wo (v2 z hz u))).trans de
  ·exact (congrArg Complex.exp (wz u)).trans Complex.exp_zero
 obtain ⟨L,cL,eL⟩ := h f cf (fun z => by
  simp only [f,piecewise]; split
  ·exact Complex.exp_ne_zero _
  ·exact one_ne_zero)
 let a := P.piecewise (fun z => w z - d) (fun _ => (0:ℂ))
 let b := P.piecewise w (fun _ => (0:ℂ))
 have c1 : ContinuousOn a A := ContinuousOn.piecewise
  (fun z hz => sub_eq_zero.mpr (wo (v2 z hz.2 (au hz.1))))
  (cw.sub continuous_const).continuousOn continuousOn_const
 have c2 : ContinuousOn b B := ContinuousOn.piecewise
  (fun z hz => wz (fun m => v2 z hz.2 m (bv hz.1))) cw.continuousOn continuousOn_const
 have ha := zb17 ca cL.continuousOn c1 (fun z _ => by
  rw [eL]; simp only [f,a,piecewise]; split <;> simp [Complex.exp_sub,de]) ax ay
 have hb := zb17 cb cL.continuousOn c2 (fun z _ => by
  rw [eL]; simp only [f,b,piecewise]; split <;> simp) bx v3
 simp only [a,b,piecewise,px,py,if_true,if_false] at ha hb
 exact dn (by linear_combination ha - hb)
lemma za26 {M : Set S2} (h : Logs M)
  {U V P A B : Set S2} (o : IsOpen U) (v : IsOpen V) (v2 : M ⊆ U ∪ V)
  (v3 : ∀ z ∈ frontier P, z ∈ U → z ∉ V)
  (ca : IsPreconnected A) (cb : IsPreconnected B) (au : A ⊆ U) (bv : B ⊆ V)
  (am : A ⊆ M) (bm : B ⊆ M)
  {x y : S2} (ax : x ∈ A) (ay : y ∈ A) (bx : x ∈ B) (w3 : y ∈ B)
  (px : x ∈ P) : y ∈ P := by
 let i := (Subtype.val : M → S2)
 have c {T : Set S2} (tm : T ⊆ M) (ct : IsPreconnected T) : IsPreconnected (i ⁻¹' T) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [image_preimage_eq_of_subset (by simpa [i] using tm)]
  exact ct
 exact bridge (P := i ⁻¹' P) h (o.preimage continuous_subtype_val)
  (v.preimage continuous_subtype_val) (fun z => v2 z.2)
  (fun z hz => v3 z (continuous_subtype_val.frontier_preimage_subset _ hz))
  (c am ca) (c bm cb) (preimage_mono au) (preimage_mono bv)
  (x := ⟨x, am ax⟩) (y := ⟨y, am ay⟩) ax ay bx w3 px
end OMA.S_mo_428998.Disk
end
section
namespace OMA.S_mo_428998.Disk
open Set Metric Topology Filter Aux
open scoped OnePoint Real unitInterval
abbrev D := ball (0 : ℂ) 1
abbrev CD := closedBall (0 : ℂ) 1
abbrev T := sphere (0 : ℂ) 1
noncomputable def proj (p : S2) : OnePoint ℂ ≃ₜ S2 := by
 let P := ({p}ᶜ : Set S2)
 let e : P ≃ₜ ℂ := Pair.za9 p
 let i : ℂ → S2 := fun z => (e.symm z).1
 have hi : IsEmbedding i := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
 have ri : range i = P := by
  ext x
  exact ⟨by rintro ⟨z,rfl⟩; exact (e.symm z).2, fun hx =>
   ⟨e ⟨x,hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩⟩
 exact OnePoint.equivOfIsEmbeddingOfRangeEq p i hi ri
lemma zd30 (p : S2) : proj p ∞ = p := rfl
noncomputable def plane (p : S2) (z : ℂ) := proj p z
lemma zg1 (p : S2) : IsOpenEmbedding (plane p) :=
 (proj p).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
lemma za7 (p : S2) : range (plane p) = {p}ᶜ := by
 ext x
 constructor
 ·rintro ⟨z,rfl⟩ e
  exact OnePoint.coe_ne_infty z ((proj p).injective e)
 ·intro ne
  cases h : (proj p).symm x with
  | infty => exact (ne (show x = p from ((proj p).apply_symm_apply x).symm.trans
    (congrArg (proj p) h))).elim
  | coe z => exact ⟨z, (congrArg (proj p) h.symm).trans ((proj p).apply_symm_apply x)⟩
lemma za15 {p : S2} {U : Set S2} (hp : p ∉ U) :
  plane p '' (plane p ⁻¹' U) = U := by
 apply image_preimage_eq_of_subset
 rw [za7]
 exact fun z hz ez => hp ((show z = p from ez) ▸ hz)
lemma ze27 {p : S2} {U : Set S2} (hp : p ∉ U) (c : IsConnected U) :
  IsConnected (plane p ⁻¹' U) := by
 have h := za15 hp
 rw [← h] at c
 exact ⟨c.nonempty.of_image, (zg1 p).isEmbedding.isInducing.isPreconnected_image.mp
  c.isPreconnected⟩
lemma zg24 {p : S2} {U : Set S2} (hp : p ∉ U) (c : IsConnected Uᶜ) :
  IsConnected (((↑) : ℂ → OnePoint ℂ) '' (plane p ⁻¹' U))ᶜ := by
 have he : ((↑) : ℂ → OnePoint ℂ) '' (plane p ⁻¹' U) = proj p ⁻¹' U := by
  ext z
  cases z with
  | infty => simp [zd30, hp]
  | coe x => simp [plane]
 rw [he, ← preimage_compl]
 exact (proj p).isConnected_preimage.mpr c
lemma za11 {p : S2} {U : Set S2} (hp : p ∉ U) :
  ∃ e : (plane p ⁻¹' U) ≃ₜ U, ∀ z, (e z).1 = plane p z.1 :=
 ⟨((zg1 p).isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr (za15 hp)),
  fun _ => rfl⟩
lemma zb15 {p : S2} {U : Set S2} (hp : p ∉ closure U) :
  ∃ M, ∀ z : ℂ, plane p z ∈ U → ‖z‖ ≤ M := by
 have c : IsCompact (plane p ⁻¹' closure U) := by
  rw [(zg1 p).isEmbedding.isCompact_iff, za15 hp]
  exact isClosed_closure.isCompact
 obtain ⟨M,m⟩ := c.isBounded.exists_norm_le
 exact ⟨M,fun z hz => m z (subset_closure hz)⟩
structure Param (U : Set S2) (p : S2) where
 e : D ≃ₜ U
 f : ℂ → ℂ
 diff : DifferentiableOn ℂ f D
 inj : InjOn f D
 eq : ∀ z : D, (e z).1 = plane p (f z)
lemma riemann {p : S2} {U : Set S2} (hp : p ∉ U) (o : IsOpen U) (c : IsConnected U)
  (cc : IsConnected Uᶜ) (ne : plane p ⁻¹' U ≠ univ) : Nonempty (Param U p) := by
 let W := plane p ⁻¹' U
 have wo : IsOpen W := o.preimage (zg1 p).continuous
 have wc := ze27 hp c
 obtain ⟨f,g,df,dg,mf,mg,l,r,i,_⟩ := ModRiemann.zd5 wo wc ne
  (fun _ d n => ModRiemann.zf2 wo wc
   (ModRiemann.ze2 (zg24 hp cc)) d n)
 let e : D ≃ₜ W := {
  toFun := fun z => ⟨f z, mf z.2⟩
  invFun := fun z => ⟨g z, mg z.2⟩
  left_inv := fun z => Subtype.ext (l z.2)
  right_inv := fun z => Subtype.ext (r z.2)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp df.continuousOn).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp dg.continuousOn).subtype_mk _
 }
 obtain ⟨a,ha⟩ := za11 hp
 exact ⟨⟨e.trans a,f,df,i,fun z => ha (e z)⟩⟩
lemma ze19 {U : Set S2} (o : IsOpen U) (c : IsConnected U) (cc : IsConnected Uᶜ) :
  Logs U := by
 obtain ⟨p,hp⟩ := cc.nonempty
 by_cases he : plane p ⁻¹' U = univ
 ·obtain ⟨a,_⟩ := za11 (p := p) (U := U) hp
  exact (zb3 (X := ℂ)).transfer
   (((Homeomorph.Set.univ ℂ).symm.trans (Homeomorph.setCongr he.symm)).trans a)
 obtain ⟨r⟩ := riemann hp o c cc he
 have : ContractibleSpace D := (convex_ball (0:ℂ) 1).contractibleSpace
  ⟨0,mem_ball_self zero_lt_one⟩
 have : LocallyPathConnectedSpace D := isOpen_ball.locallyPathConnectedSpace
 exact zb3.transfer r.e
lemma zb20 {K : Set S2} (ck : IsClosed K) (k : IsConnected K)
  {x : S2} (hx : x ∉ K) : Logs (connectedComponentIn Kᶜ x) :=
 ze19 ck.isOpen_compl.connectedComponentIn
  ⟨⟨_,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩
  (zd1 ck k hx)
end OMA.S_mo_428998.Disk
end
section
namespace OMA.S_mo_428998.Disk
open Set Metric Topology Filter Aux
open scoped OnePoint Real unitInterval InnerProductSpace
lemma ze12 (a : S2) {η : ℝ} (w4 : 0 < η) (w8 : η < 1) :
  IsConnected ((Metric.ball a η)ᶜ : Set S2) := by
 have ha : ‖(a : E3)‖ = 1 := norm_S2 a
 let st := stereographic ha
 have v2 : ∀ w : (ℝ ∙ (a : E3))ᗮ, dist (stereoInvFun ha w) a ^ 2 = 16 / (‖(w : E3)‖ ^ 2 + 4) := by
  intro w
  rw [Subtype.dist_eq, dist_eq_norm]
  have v3 : (0 : ℝ) < ‖(w : E3)‖ ^ 2 + 4 := by positivity
  have w7 : inner ℝ (w : E3) (a : E3) = 0 := by
   rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  have v5 : (stereoInvFun ha w : E3) - (a : E3) =
    (‖(w : E3)‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • (w : E3) - (8 : ℝ) • (a : E3)) := by
   have h1 : (‖(w : E3)‖ ^ 2 + 4)⁻¹ • ((‖(w : E3)‖ ^ 2 + 4) • (a : E3)) = (a : E3) := by
    rw [smul_smul, inv_mul_cancel₀ v3.ne', one_smul]
   calc
    (stereoInvFun ha w : E3) - (a : E3)
     = (‖(w : E3)‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • (w : E3) + (‖(w : E3)‖ ^ 2 - 4) • (a : E3)) -
      (‖(w : E3)‖ ^ 2 + 4)⁻¹ • ((‖(w : E3)‖ ^ 2 + 4) • (a : E3)) := by
       rw [stereoInvFun_apply, h1]; rfl
    _ = (‖(w : E3)‖ ^ 2 + 4)⁻¹ • (((4 : ℝ) • (w : E3) + (‖(w : E3)‖ ^ 2 - 4) • (a : E3)) -
      (‖(w : E3)‖ ^ 2 + 4) • (a : E3)) := by rw [← smul_sub]
    _ = (‖(w : E3)‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • (w : E3) - (8 : ℝ) • (a : E3)) := by
       congr 1; ext i; simp; ring
  rw [v5, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos v3, mul_pow, inv_pow]
  have v6 : ‖(4 : ℝ) • (w : E3) - (8 : ℝ) • (a : E3)‖ ^ 2 = 16 * (‖(w : E3)‖ ^ 2 + 4) := by
   rw [norm_sub_sq_real]
   simp [norm_smul, inner_smul_left, inner_smul_right, w7, ha]; ring
  rw [v6]; field_simp [v3.ne']
 let R : ℝ := Real.sqrt (16 / η ^ 2 - 4)
 have v4 : 0 < 16 / η ^ 2 - 4 := by
  have : η ^ 2 < 1 := by nlinarith
  have : 4 < 16 / η ^ 2 := by rw [lt_div_iff₀ (sq_pos_of_pos w4)]; nlinarith
  linarith
 have w3 : 0 < R := Real.sqrt_pos.mpr v4
 have v7 : R ^ 2 = 16 / η ^ 2 - 4 := Real.sq_sqrt v4.le
 have v8 : stereoInvFun ha '' Metric.closedBall (0 : (ℝ ∙ (a : E3))ᗮ) R = (Metric.ball a η)ᶜ := by
  ext x
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, Set.mem_compl_iff, Metric.mem_ball, not_lt]
  constructor
  ·rintro ⟨w, hw, rfl⟩
   have q7 := v2 w
   have q6 : ‖(w : E3)‖ ^ 2 ≤ R ^ 2 := by
    have : ‖(w : E3)‖ ≤ R := hw
    nlinarith [norm_nonneg (w : E3), w3]
   have v3 : 0 < ‖(w : E3)‖ ^ 2 + 4 := by positivity
   have q9 : η ^ 2 ≤ 16 / (‖(w : E3)‖ ^ 2 + 4) := by
    rw [le_div_iff₀ v3]
    have h1 : ‖(w : E3)‖ ^ 2 + 4 ≤ 16 / η ^ 2 := by linarith
    have := (le_div_iff₀ (sq_pos_of_pos w4)).mp h1
    linarith
   nlinarith [dist_nonneg (x := stereoInvFun ha w) (y := a)]
  ·intro hx
   have q8 : x ≠ a := by intro h; subst h; rw [dist_self] at hx; linarith
   have q5 : Set.range (stereographic ha).symm = ({a}ᶜ : Set S2) := by
    have h := range_stereographic_symm ha (ze1.mpr ha)
    have w6 : (⟨(a : E3), ze1.mpr ha⟩ : S2) = a := Subtype.ext rfl
    rwa [w6] at h
   have w5 : x ∈ Set.range (stereographic ha).symm := q5 ▸ q8
   obtain ⟨w, q4⟩ := w5
   refine ⟨w, ?_, q4⟩
   have q7 := v2 w
   change stereoInvFun ha w = x at q4
   rw [q4] at q7
   have v3 : 0 < ‖(w : E3)‖ ^ 2 + 4 := by positivity
   have v9 : ‖(w : E3)‖ ^ 2 + 4 ≤ 16 / η ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos w4)]
    have h1 : η ^ 2 ≤ dist x a ^ 2 := by nlinarith
    have h2 : η ^ 2 ≤ 16 / (‖(w : E3)‖ ^ 2 + 4) := by linarith
    have := (le_div_iff₀ v3).mp h2
    linarith
   have q6 : ‖(w : E3)‖ ^ 2 ≤ R ^ 2 := by linarith
   change ‖(w : E3)‖ ≤ R
   nlinarith [norm_nonneg (w : E3), w3]
 rw [← v8]
 exact ((convex_closedBall (0 : (ℝ ∙ (a : E3))ᗮ) R).isConnected
  ⟨0, Metric.mem_closedBall_self w3.le⟩).image _ (continuous_stereoInvFun ha).continuousOn
lemma Param.shell {p : S2} {U : Set S2} (R : Param U p) (hp : p ∉ closure U)
  {ζ : ℂ} (v8 : ‖ζ‖ = 1) {v3 ε : ℝ} (q7 : 0 < v3) (q8 : 0 < ε) :
  ∃ r ∈ Ioo (0:ℝ) v3, ∀ z w : D, dist z.1 ζ = r → dist w.1 ζ = r →
   dist (R.e z).1 (R.e w).1 < ε := by
 obtain ⟨M,hM⟩ := zb15 hp
 have b (z : ℂ) (hz : z ∈ D) : ‖R.f z‖ ≤ M :=
  hM _ ((R.eq ⟨z,hz⟩) ▸ (R.e ⟨z,hz⟩).2)
 have v7 : UniformContinuousOn (plane p) (closedBall 0 M) :=
  (isCompact_closedBall (0 : ℂ) M).uniformContinuousOn_of_continuous
   (zg1 p).continuous.continuousOn
 rw [Metric.uniformContinuousOn_iff] at v7
 obtain ⟨η, v4, w7⟩ := v7 ε q8
 let C : ℝ := 2 * Real.pi * (Real.pi * M ^ 2) / η ^ 2 + 1
 have w5 : 0 < C := by positivity
 let δ : ℝ := min (1 / 8) (min (v3 ^ 2 / 4) (Real.exp (-C)))
 have v2 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (Real.exp_pos _))
 have v5 : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
 have w3 : δ ≤ Real.exp (-C) := le_trans (min_le_right _ _) (min_le_right _ _)
 have q5 : Real.sqrt δ < v3 := by
  have h1 : δ ≤ v3 ^ 2 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : δ < v3 ^ 2 := by nlinarith
  have h3 : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt v2.le
  nlinarith [Real.sqrt_nonneg δ]
 have q4 : C ≤ Real.log (1 / δ) := by
  have h1 : Real.exp C ≤ 1 / δ := by
   rw [le_div_iff₀ v2]
   calc
    Real.exp C * δ ≤ Real.exp C * Real.exp (-C) :=
      mul_le_mul_of_nonneg_left w3 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
   C = Real.log (Real.exp C) := (Real.log_exp C).symm
   _ ≤ Real.log (1 / δ) := Real.log_le_log (Real.exp_pos C) h1
 have w4 : 0 < Real.log (1 / δ) := lt_of_lt_of_le w5 q4
 have q6 : 2 * Real.pi * (Real.pi * M ^ 2) / Real.log (1 / δ) < η ^ 2 := by
  rw [div_lt_iff₀ w4]
  have v6 : 0 ≤ 2 * Real.pi * (Real.pi * M ^ 2) := by positivity
  have h1 : 2 * Real.pi * (Real.pi * M ^ 2) / η ^ 2 < Real.log (1 / δ) := by
   dsimp [C] at q4; linarith
  have := (div_lt_iff₀ (sq_pos_of_pos v4)).mp h1
  nlinarith
 obtain ⟨r, hr, w6⟩ :=
  ModHardy.za14 R.diff R.inj b v8 v2 v5 v4 q6
 refine ⟨r, ⟨lt_trans v2 hr.1, lt_trans hr.2 q5⟩, fun z w hz hw => ?_⟩
 rw [R.eq,R.eq]
 exact w7 _ (by simpa [mem_closedBall] using b z z.2)
  _ (by simpa [mem_closedBall] using b w w.2)
  (by rw [dist_eq_norm]; exact w6 z ⟨z.2,hz⟩ w ⟨w.2,hw⟩)
end OMA.S_mo_428998.Disk
end
section
namespace OMA.S_mo_428998.Disk
open Set Metric Topology Filter Aux
open scoped OnePoint Real unitInterval ComplexConjugate
def Shell (e : D → S2) : Prop := ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ δ > (0:ℝ), ∀ ε > (0:ℝ),
 ∃ r ∈ Ioo (0:ℝ) δ, ∀ z w : D, dist z.1 ζ = r → dist w.1 ζ = r → dist (e z) (e w) < ε
def lside (a b : ℂ) : Set ℂ := {z | 0 < ((z - a) * conj (b - a)).im}
end OMA.S_mo_428998.Disk
end
section
namespace OMA.S_mo_428998.Flat
open Set Metric Topology Filter
open scoped ComplexConjugate
def Good (Y : Set ℂ) : Prop := IsCompact Y ∧ ∃ e : ℂ → ℝ, ContinuousOn e Y ∧ InjOn e Y
abbrev Ext : Set ℂ := {w | 1 < ‖w‖}
structure Collar (Y A : Set ℂ) where
 q : ℂ → ℂ
 c : ℂ
 R : ℝ
 hc : c ≠ 0
 hR : 1 < R
 cont : ContinuousOn q Ext
 inj : InjOn q Ext
 img : q '' Ext = Aᶜ
 lin : ∀ w, R ≤ ‖w‖ → q w = c * w
 toA : ∀ ε > 0, ∃ δ > 0, ∀ w, 1 < ‖w‖ → ‖w‖ < 1 + δ → infDist (q w) A < ε
 offA : ∀ δ > 0, ∃ ε > 0, ∀ w, 1 + δ ≤ ‖w‖ → ε ≤ infDist (q w) A
 kind : ((∀ ε > 0, ∃ δ > 0, ∀ w w', 1 < ‖w‖ → ‖w‖ < 1 + δ → ‖w'‖ = ‖w‖ → ‖w' - conj w‖ < δ →
    ‖q w' - q w‖ < ε) ∧
   (∀ ε > 0, ∃ δ > 0, ∀ w, 1 < ‖w‖ → ‖w‖ < 1 + δ → q w ∈ Y → |w.im| < ε)) ∨
  (∀ ε > 0, ∃ δ > 0, ∀ w w', 1 < ‖w‖ → ‖w‖ < 1 + δ → ‖w'‖ = ‖w‖ → ‖q w' - q w‖ < ε)
structure Discs (Y : Set ℂ) (R : ℝ) (k : ℂ ≃ₜ ℂ) (J : Type) (ψ : J → ℂ → ℂ) : Prop where
 far : ∀ z, R ≤ ‖z‖ → k z = conj z
 emb : ∀ j, IsOpenEmbedding (ψ j)
 disj : Pairwise fun i j => Disjoint (range (ψ i)) (range (ψ j))
 bdd : ∀ j, range (ψ j) ⊆ ball 0 R
 cj : ∀ j z, k (ψ j z) = ψ j (conj z)
 cpt : ∀ j, IsCompact (ψ j ⁻¹' Y)
 cover : ∀ y ∈ Y, k y = y ∨ ∃ j, y ∈ range (ψ j)
 null : ∀ ε > 0, {j | ε ≤ diam (range (ψ j))}.Finite
end OMA.S_mo_428998.Flat
end
section
namespace OMA.S_mo_428998.Disk
open Set Metric Topology Filter Aux
open scoped OnePoint Real unitInterval ComplexConjugate
lemma h1_emb {U : Set S2} (e : D ≃ₜ U) (oU : IsOpen U) :
  IsOpenEmbedding (fun z : D => (e z).1) :=
 oU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
lemma h1_rng {U : Set S2} (e : D ≃ₜ U) : range (fun z : D => (e z).1) = U := by
 ext y
 exact ⟨by rintro ⟨z,rfl⟩; exact (e z).2, fun h =>
  ⟨e.symm ⟨y,h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y,h⟩)⟩⟩
lemma h1_conn {U : Set S2} (e : D ≃ₜ U) : IsPreconnected U := by
 rw [← h1_rng e]
 have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp
  (convex_ball (0:ℂ) 1).isPreconnected
 exact isPreconnected_range (continuous_subtype_val.comp e.continuous)
lemma h1_fr {U : Set S2} (e : D ≃ₜ U) (oU : IsOpen U) {O : Set ℂ} (oO : IsOpen O) {w : D}
  (h : (e w).1 ∈ frontier ((fun z : D => (e z).1) '' {z | z.1 ∈ O})) :
  w.1 ∈ closure O ∧ w.1 ∉ O := by
 have em := h1_emb e oU
 have h2 : w ∈ frontier {z : D | z.1 ∈ O} := by
  have := em.isOpenMap.preimage_frontier_eq_frontier_preimage em.continuous
   ((fun z : D => (e z).1) '' {z | z.1 ∈ O})
  rw [preimage_image_eq _ em.injective] at this
  rw [← this]; exact h
 have h3 := continuous_subtype_val.frontier_preimage_subset O h2
 rw [mem_preimage, oO.frontier_eq] at h3
 exact h3
lemma ze30 {K : Set S2} (cK : IsClosed K) (lK : LocallyConnectedSpace K) {ε : ℝ}
  (v3 : 0 < ε) : ∃ δ > 0, ∀ s ∈ K, ∃ κ ⊆ K, IsClosed κ ∧ IsConnected κ ∧
   K ∩ ball s δ ⊆ κ ∧ κ ⊆ closedBall s ε := by
 have : CompactSpace K := isCompact_iff_compactSpace.mp cK.isCompact
 have h1 (x : K) : ∃ V ⊆ ball x (ε/2), IsOpen V ∧ x ∈ V ∧ IsConnected V :=
  locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp lK x _ (ball_mem_nhds x (half_pos v3))
 choose V Vs Vo Vx Vc using h1
 obtain ⟨δ,v2,H⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := K)) Vo
  (fun x _ => mem_iUnion.mpr ⟨x,Vx x⟩)
 refine ⟨δ,v2,fun s hs => ?_⟩
 obtain ⟨x,hx⟩ := H ⟨s,hs⟩ (mem_univ _)
 refine ⟨closure (Subtype.val '' V x), ?_, isClosed_closure,
  ((Vc x).image _ continuous_subtype_val.continuousOn).closure, ?_, ?_⟩
 ·exact closure_minimal (by rintro _ ⟨y,_,rfl⟩; exact y.2) cK
 ·rintro y ⟨yK,yb⟩
  exact subset_closure ⟨⟨y,yK⟩, hx (show dist y s < δ from yb), rfl⟩
 ·refine closure_minimal ?_ isClosed_closedBall
  rintro _ ⟨y,hy,rfl⟩
  have a1 := Vs x hy
  have a2 := Vs x (hx (mem_ball_self v2))
  rw [mem_ball] at a1 a2
  have := dist_triangle_right y ⟨s,hs⟩ x
  rw [mem_closedBall]
  change dist y ⟨s,hs⟩ ≤ ε
  linarith
lemma h1_sph {ζ : ℂ} (v2 : ‖ζ‖ = 1) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
  ¬ IsClosed {z : ℂ | z ∈ D ∧ dist z ζ = r} := by
 intro h
 have pc : IsPreconnected (sphere ζ r) :=
  isPreconnected_sphere (by simp [Complex.rank_real_complex]) ζ r
 have m1 : ζ * (1 - r) ∈ sphere ζ r ∩ D := by
  constructor
  ·rw [mem_sphere, dist_eq_norm, show ζ * (1 - r) - ζ = ζ * ((-r : ℝ) : ℂ) by push_cast; ring,
    norm_mul, v2, Complex.norm_real]
   simp [abs_of_pos r0]
  ·rw [mem_ball_zero_iff, show ζ * (1 - r) = ζ * ((1-r : ℝ) : ℂ) by push_cast; ring,
    norm_mul, v2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
   linarith
 have m2 : ζ * (1 + r) ∈ sphere ζ r ∧ ζ * (1 + r) ∉ D := by
  constructor
  ·rw [mem_sphere, dist_eq_norm, show ζ * (1 + r) - ζ = ζ * ((r : ℝ) : ℂ) by ring,
    norm_mul, v2, Complex.norm_real]
   simp [abs_of_pos r0]
  ·rw [mem_ball_zero_iff, show ζ * (1 + r) = ζ * ((1+r : ℝ) : ℂ) by push_cast; ring,
    norm_mul, v2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
   linarith
 obtain ⟨z,hz,hD,hn⟩ := pc D _ isOpen_ball h.isOpen_compl (fun z hz => by
  by_cases hd : z ∈ D
  ·exact Or.inl hd
  ·exact Or.inr fun hh => hd hh.1) ⟨_,m1⟩ ⟨_,m2.1,fun hh => m2.2 hh.1⟩
 exact hn ⟨hD,hz⟩
lemma h1_osc {U K : Set S2} (e : D ≃ₜ U) (oU : IsOpen U) (cK : IsClosed K)
  (lK : LocallyConnectedSpace K) (fr : frontier U ⊆ K) (dj : Disjoint U K)
  (sh : Shell (fun z => (e z).1)) {ζ : ℂ} (v2 : ‖ζ‖ = 1) {ε : ℝ} (v7 : 0 < ε) :
  ∃ r > 0, ∀ z w : D, dist z.1 ζ < r → dist w.1 ζ < r → dist (e z).1 (e w).1 < ε := by
 let i : D → S2 := fun z => (e z).1
 have em : IsOpenEmbedding i := h1_emb e oU
 let o : D := ⟨0, mem_ball_self zero_lt_one⟩
 obtain ⟨ρ,w7,q7⟩ := Metric.isOpen_iff.mp oU (i o) (e o).2
 obtain ⟨η,w3,v5,q6,w6⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η ≤ ρ ∧ 2 * η ≤ ε :=
  ⟨min (1/2) (min ρ (ε/2)), by positivity, (min_le_left _ _).trans_lt (by norm_num),
   (min_le_right _ _).trans (min_le_left _ _), by
    have := (min_le_right (1/2) (min ρ (ε/2))).trans (min_le_right _ _)
    linarith⟩
 obtain ⟨δ,q8,q4⟩ := ze30 cK lK (half_pos w3)
 obtain ⟨r,⟨r0,r1⟩,hr⟩ := sh ζ v2 1 zero_lt_one (min (δ/2) (η/2)) (by positivity)
 let C : Set D := {z | dist z.1 ζ = r}
 let Q := closure (i '' C)
 have cC : IsClosed C := isClosed_eq (continuous_subtype_val.dist continuous_const)
  continuous_const
 have QU : ∀ y ∈ Q, y ∈ U → y ∈ i '' C := by
  intro y hy hU
  rw [← h1_rng e] at hU
  obtain ⟨z,rfl⟩ := hU
  refine ⟨z, ?_, rfl⟩
  rw [← cC.closure_eq, em.isEmbedding.closure_eq_preimage_closure_image]
  exact hy
 have QK : ∀ y ∈ Q, y ∉ U → y ∈ K := by
  intro y hy hU
  refine fr ⟨closure_mono (by rintro _ ⟨z,_,rfl⟩; exact (e z).2) hy, ?_⟩
  rwa [oU.interior_eq]
 obtain ⟨s,sQ,sK⟩ : ∃ s ∈ Q, s ∈ K := by
  by_contra hn
  push Not at hn
  have QC : Q = i '' C := Subset.antisymm (fun y hy => QU y hy (by
   by_contra hU
   exact hn y hy (QK y hy hU))) subset_closure
  have c1 : IsCompact (i '' C) := QC ▸ isClosed_closure.isCompact
  have c2 : IsCompact C := em.isEmbedding.isCompact_iff.mpr c1
  refine h1_sph v2 r0 r1 ?_
  convert (c2.image continuous_subtype_val).isClosed using 1
  ext z
  constructor
  ·rintro ⟨hz,h⟩; exact ⟨⟨z,hz⟩,h,rfl⟩
  ·rintro ⟨z,h,rfl⟩; exact ⟨z.2,h⟩
 have dQ : ∀ y ∈ Q, dist y s ≤ min (δ/2) (η/2) := by
  have h1 : ∀ x ∈ i '' C, ∀ y ∈ i '' C, dist x y ≤ min (δ/2) (η/2) := by
   rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
   exact (hr z w hz hw).le
  intro y hy
  have h2 : ∀ x ∈ i '' C, dist x s ≤ min (δ/2) (η/2) := fun x hx =>
   closure_minimal (s := i '' C) (t := {y | dist x y ≤ min (δ/2) (η/2)}) (h1 x hx)
    (isClosed_le (continuous_const.dist continuous_id) continuous_const) sQ
  exact closure_minimal (s := i '' C) (t := {x | dist x s ≤ min (δ/2) (η/2)}) h2
   (isClosed_le (continuous_id.dist continuous_const) continuous_const) hy
 obtain ⟨κ,v3,v6,v4,q5,w5⟩ := q4 s sK
 have w4 : i o ∉ κ := fun h => disjoint_left.mp dj (e o).2 (v3 h)
 have ob : i o ∉ ball s η := by
  intro h
  have : s ∈ U := q7 (by rw [mem_ball] at h ⊢; rw [dist_comm]; linarith)
  exact disjoint_left.mp dj this sK
 let M := connectedComponentIn κᶜ (i o)
 have UM : U ⊆ M := (h1_conn e).subset_connectedComponentIn (e o).2
  (fun y hy h => disjoint_left.mp dj hy (v3 h))
 have Ac : IsPreconnected (ball s η)ᶜ := (ze12 s w3 v5).isPreconnected
 have AM : (ball s η)ᶜ ⊆ M := Ac.subset_connectedComponentIn ob
  (fun y hy h => hy (by
   have := w5 h
   rw [mem_closedBall] at this
   rw [mem_ball]; linarith))
 have PB : ∀ z : D, dist z.1 ζ < r → i z ∈ ball s η := by
  intro z hz
  by_contra hb
  have := za26 (M := M) (zb20 v6 v4 w4)
   (U := Qᶜ) (V := U) (P := i '' {z | z.1 ∈ ball ζ r}) (A := (ball s η)ᶜ) (B := U)
   isClosed_closure.isOpen_compl oU
   (fun y hy => by
    by_cases hU : y ∈ U
    ·exact Or.inr hU
    ·refine Or.inl fun hQ => connectedComponentIn_subset _ _ hy (q5 ⟨QK y hQ hU, ?_⟩)
     have := (dQ y hQ).trans (min_le_left _ _)
     rw [mem_ball]; linarith)
   (fun y hy hQ hU => by
    rw [← h1_rng e] at hU
    obtain ⟨w,rfl⟩ := hU
    have hh := h1_fr e oU isOpen_ball hy
    refine hQ (subset_closure ⟨w, ?_, rfl⟩)
    have h1 := closure_ball_subset_closedBall hh.1
    have h2 := hh.2
    rw [mem_closedBall] at h1
    rw [mem_ball] at h2
    exact le_antisymm h1 (not_lt.mp h2))
   Ac (h1_conn e)
   (fun y hy hQ => hy (by
    have := (dQ y hQ).trans (min_le_right _ _)
    rw [mem_ball]; linarith))
   Subset.rfl AM UM (x := i z) (y := i o) hb ob (e z).2 (e o).2 ⟨z,hz,rfl⟩
  obtain ⟨w,hw,ew⟩ := this
  have : w = o := em.injective ew
  subst this
  have : dist (0:ℂ) ζ < r := hw
  rw [dist_zero_left, v2] at this
  linarith
 refine ⟨r,r0,fun z w hz hw => ?_⟩
 have h1 := PB z hz
 have h2 := PB w hw
 rw [mem_ball] at h1 h2
 have := dist_triangle_right (i z) (i w) s
 change dist (i z) (i w) < ε
 linarith
theorem ze20 {U K : Set S2} (e : D ≃ₜ U) (oU : IsOpen U) (cK : IsClosed K)
  (lK : LocallyConnectedSpace K) (fr : frontier U ⊆ K) (dj : Disjoint U K)
  (sh : Shell (fun z => (e z).1)) :
  ∃ E : ℂ → S2, ContinuousOn E CD ∧ (∀ z : D, E z = (e z).1) ∧ (∀ z ∈ T, E z ∈ frontier U) ∧
   frontier U ⊆ E '' T := by
 classical
 let i : D → S2 := fun z => (e z).1
 have em : IsOpenEmbedding i := h1_emb e oU
 let o : D := ⟨0, mem_ball_self zero_lt_one⟩
 let f : ℂ → S2 := fun z => if h : z ∈ D then i ⟨z,h⟩ else i o
 have fi (z : D) : f z = i z := by simp only [f]; rw [dif_pos z.2]
 have cl : closure D = CD := closure_ball 0 one_ne_zero
 have cf : ContinuousOn f D := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert em.continuous using 1
  exact funext fi
 have lim : ∀ x ∈ CD, ∃ y, Tendsto f (𝓝[D] x) (𝓝 y) := by
  intro x hx
  by_cases hD : x ∈ D
  ·exact ⟨_, cf x hD⟩
  have hT : ‖x‖ = 1 := by
   rw [mem_closedBall_zero_iff] at hx
   rw [mem_ball_zero_iff] at hD
   exact le_antisymm hx (not_lt.mp hD)
  have : NeBot (𝓝[D] x) := mem_closure_iff_nhdsWithin_neBot.mp (cl ▸ hx)
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε v3 => ?_⟩)
  obtain ⟨r,r0,hr⟩ := h1_osc e oU cK lK fr dj sh hT v3
  refine ⟨f '' (ball x r ∩ D), image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds
   (ball_mem_nhds x r0)) self_mem_nhdsWithin), ?_⟩
  rintro _ ⟨z,⟨hz,zD⟩,rfl⟩ _ ⟨w,⟨hw,wD⟩,rfl⟩
  rw [fi ⟨z,zD⟩, fi ⟨w,wD⟩]
  exact hr ⟨z,zD⟩ ⟨w,wD⟩ hz hw
 let E := extendFrom D f
 have cE : ContinuousOn E CD := continuousOn_extendFrom cl.ge lim
 have hE (z : D) : E z = i z := by
  rw [← fi z]
  exact extendFrom_eq (subset_closure z.2) (cf z z.2)
 have v2 : IsCompact CD := isCompact_closedBall 0 1
 have ET : ∀ z ∈ T, E z ∈ frontier U := by
  intro z hz
  have zc : z ∈ CD := sphere_subset_closedBall hz
  have nb : NeBot (𝓝[D] z) := mem_closure_iff_nhdsWithin_neBot.mp (cl ▸ zc)
  have t1 : Tendsto E (𝓝[D] z) (𝓝 (E z)) :=
   (cE z zc).mono_left (nhdsWithin_mono _ ball_subset_closedBall)
  have t2 : Tendsto i (comap Subtype.val (𝓝 z)) (𝓝 (E z)) := by
   have h3 : Tendsto (Subtype.val : D → ℂ) (comap Subtype.val (𝓝 z)) (𝓝[D] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap, Eventually.of_forall fun w => w.2⟩
   exact (t1.comp h3).congr hE
  have w3 : NeBot (comap (Subtype.val : D → ℂ) (𝓝 z)) :=
   mem_closure_iff_comap_neBot.mp (cl ▸ zc)
  rw [oU.frontier_eq]
  refine ⟨mem_closure_of_tendsto t2 (Eventually.of_forall fun w => (e w).2), fun hU => ?_⟩
  rw [← h1_rng e] at hU
  obtain ⟨w,hw⟩ := hU
  have t3 : Tendsto id (comap (Subtype.val : D → ℂ) (𝓝 z)) (𝓝 w) :=
   em.isEmbedding.tendsto_nhds_iff.mpr (by rw [show i w = E z from hw]; exact t2)
  have t4 := tendsto_nhds_unique ((continuous_subtype_val.tendsto w).comp t3) tendsto_comap
  have : z ∈ D := t4 ▸ w.2
  rw [mem_ball_zero_iff] at this
  rw [mem_sphere_zero_iff_norm] at hz
  linarith
 refine ⟨E,cE,hE,ET,fun y hy => ?_⟩
 have h1 : closure U ⊆ E '' CD := closure_minimal (fun y hy => by
  rw [← h1_rng e] at hy
  obtain ⟨w,rfl⟩ := hy
  exact ⟨w,ball_subset_closedBall w.2,hE w⟩) (v2.image_of_continuousOn cE).isClosed
 obtain ⟨z,hz,rfl⟩ := h1 hy.1
 refine ⟨z, ?_, rfl⟩
 by_contra hT
 have zD : z ∈ D := by
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_sphere_zero_iff_norm] at hT
  rw [mem_ball_zero_iff]
  exact lt_of_le_of_ne hz hT
 rw [oU.frontier_eq] at hy
 exact hy.2 (by rw [hE ⟨z,zD⟩]; exact (e _).2)
end OMA.S_mo_428998.Disk
end
section
namespace OMA.S_mo_428998.Disk
open Set Metric Topology Filter Aux
open scoped OnePoint Real unitInterval ComplexConjugate
lemma h1b_emb {U : Set S2} (e : D ≃ₜ U) (oU : IsOpen U) :
  IsOpenEmbedding (fun z : D => (e z).1) :=
 oU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
lemma h1b_rng {U : Set S2} (e : D ≃ₜ U) : range (fun z : D => (e z).1) = U := by
 ext y
 exact ⟨by rintro ⟨z,rfl⟩; exact (e z).2, fun h =>
  ⟨e.symm ⟨y,h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y,h⟩)⟩⟩
lemma zf30 {U : Set S2} (e : D ≃ₜ U) : IsPreconnected U := by
 rw [← h1b_rng e]
 have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp
  (convex_ball (0:ℂ) 1).isPreconnected
 exact isPreconnected_range (continuous_subtype_val.comp e.continuous)
lemma h1b_fr {U : Set S2} (e : D ≃ₜ U) (oU : IsOpen U) {O : Set ℂ} (oO : IsOpen O) {w : D}
  (h : (e w).1 ∈ frontier ((fun z : D => (e z).1) '' {z | z.1 ∈ O})) :
  w.1 ∈ closure O ∧ w.1 ∉ O := by
 have em := h1b_emb e oU
 have h2 : w ∈ frontier {z : D | z.1 ∈ O} := by
  have := em.isOpenMap.preimage_frontier_eq_frontier_preimage em.continuous
   ((fun z : D => (e z).1) '' {z | z.1 ∈ O})
  rw [preimage_image_eq _ em.injective] at this
  rw [← this]; exact h
 have h3 := continuous_subtype_val.frontier_preimage_subset O h2
 rw [mem_preimage, oO.frontier_eq] at h3
 exact h3
lemma zg28 (p : S2) : Logs ({p}ᶜ : Set S2) :=
 (zb3 (X := ℂ)).transfer (Pair.za9 p).symm
lemma zg30 {a b z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z‖ = 1) (ab : a ≠ b)
  (h : ((z - a) * conj (b - a)).im = 0) : z = a ∨ z = b := by
 have n (w : ℂ) (hw : ‖w‖ = 1) : w.re^2 + w.im^2 = 1 := by
  have := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at this
  nlinarith
 have na := n a ha
 have nb := n b hb
 have nz := n z hz
 simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] at h
 by_contra hn
 push Not at hn
 obtain ⟨h1,h2⟩ := hn
 have p : 0 < (b.re-a.re)^2 + (b.im-a.im)^2 := by
  by_contra hh
  apply ab
  apply Complex.ext <;> nlinarith [sq_nonneg (b.re-a.re), sq_nonneg (b.im-a.im)]
 obtain ⟨t,ht⟩ : ∃ t : ℝ, t * ((b.re-a.re)^2 + (b.im-a.im)^2) =
   (z.re-a.re)*(b.re-a.re) + (z.im-a.im)*(b.im-a.im) := ⟨_, div_mul_cancel₀ _ p.ne'⟩
 have e1 : z.re - a.re = t * (b.re - a.re) := by
  apply mul_right_cancel₀ p.ne'
  linear_combination (b.re-a.re) * (-ht) + (-(b.im-a.im)) * h
 have e2 : z.im - a.im = t * (b.im - a.im) := by
  apply mul_right_cancel₀ p.ne'
  linear_combination (b.im-a.im) * (-ht) + (b.re-a.re) * h
 have e3 : t * (t - 1) * ((b.re-a.re)^2 + (b.im-a.im)^2) = 0 := by
  have r1 : z.re = a.re + t * (b.re - a.re) := by linarith
  have r2 : z.im = a.im + t * (b.im - a.im) := by linarith
  rw [r1, r2] at nz
  linear_combination nz - (1 - t) * na - t * nb
 rcases mul_eq_zero.mp ((mul_eq_zero.mp e3).resolve_right p.ne') with h3 | h3
 ·subst h3
  apply h1; apply Complex.ext <;> linarith
 ·have : t = 1 := by linarith
  subst this
  apply h2; apply Complex.ext <;> linarith
lemma za31 (a b z : ℂ) : ((z - b) * conj (a - b)).im = - ((z - a) * conj (b - a)).im := by
 simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
 ring
lemma zd21 (a b : ℂ) : IsOpen (lside a b) :=
 isOpen_lt continuous_const (Complex.continuous_im.comp
  ((continuous_id.sub continuous_const).mul continuous_const))
theorem ze18 {U K : Set S2} (e : D ≃ₜ U) (oU : IsOpen U) (cK : IsClosed K)
  (fr : frontier U ⊆ K) (dj : Disjoint U K) {E : ℂ → S2} (cE : ContinuousOn E CD)
  (hE : ∀ z : D, E z = (e z).1) (hT : ∀ z ∈ T, E z ∈ frontier U)
  {a b : ℂ} (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b) (w3 : E a = E b)
  {B : Set S2} (BK : B ⊆ K) (cB : IsPreconnected B) (nB : E a ∉ B) :
  ¬ ((B ∩ E '' (T ∩ lside a b)).Nonempty ∧ (B ∩ E '' (T ∩ lside b a)).Nonempty) := by
 rintro ⟨⟨_,v3,s1,⟨q4,w4⟩,rfl⟩,⟨_,w5,s2,⟨v5,q6⟩,rfl⟩⟩
 let i : D → S2 := fun z => (e z).1
 have em : IsOpenEmbedding i := h1b_emb e oU
 have cg : Continuous fun z : ℂ => ((z - a) * conj (b - a)).im := Complex.continuous_im.comp
  ((continuous_id.sub continuous_const).mul continuous_const)
 let L : Set ℂ := {z | ((z - a) * conj (b - a)).im = 0}
 have cL : IsClosed L := isClosed_eq cg continuous_const
 let Q : Set S2 := E '' (CD ∩ L)
 have cQ : IsClosed Q := (((isCompact_closedBall 0 1).inter_right cL).image_of_continuousOn
  (cE.mono inter_subset_left)).isClosed
 have q5 : E a ∈ Q := ⟨a,⟨sphere_subset_closedBall ha, by simp [L]⟩,rfl⟩
 have v2 : ∀ z ∈ CD, z ∈ D ∨ z ∈ T := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm]
  exact lt_or_eq_of_le hz
 have Q1 : ∀ y ∈ Q, y ∈ U ∨ y = E a := by
  rintro _ ⟨z,⟨hz,zL⟩,rfl⟩
  rcases v2 z hz with h | h
  ·left; rw [hE ⟨z,h⟩]; exact (e _).2
  ·right
   rcases zg30 (mem_sphere_zero_iff_norm.mp ha) (mem_sphere_zero_iff_norm.mp hb)
    (mem_sphere_zero_iff_norm.mp h) ab zL with rfl | rfl
   ·rfl
   ·exact w3.symm
 have BQ : B ⊆ Qᶜ := fun y hy hq => (Q1 y hq).elim
  (fun h => disjoint_left.mp dj h (BK hy)) (fun h => nB (h ▸ hy))
 have v4 : E a ∉ U := by
  have := hT a ha
  rw [oU.frontier_eq] at this
  exact this.2
 let A := connectedComponentIn Qᶜ (E s1)
 have oA : IsOpen A := cQ.isOpen_compl.connectedComponentIn
 have BA : B ⊆ A := cB.subset_connectedComponentIn v3 BQ
 have AQ : A ⊆ Qᶜ := connectedComponentIn_subset _ _
 have near : ∀ s ∈ T, E s ∈ A → ∀ O : Set ℂ, IsOpen O → s ∈ O → ∃ z : D, z.1 ∈ O ∧ i z ∈ A := by
  intro s hs sA O oO sO
  have sc : s ∈ closure D := by
   rw [closure_ball 0 one_ne_zero]; exact sphere_subset_closedBall hs
  have nb : NeBot (𝓝[D] s) := mem_closure_iff_nhdsWithin_neBot.mp sc
  have t1 : Tendsto E (𝓝[D] s) (𝓝 (E s)) :=
   (cE s (sphere_subset_closedBall hs)).mono_left (nhdsWithin_mono _ ball_subset_closedBall)
  obtain ⟨z,⟨h1,h2⟩,h3⟩ := ((t1.eventually (oA.mem_nhds sA)).and
   (mem_nhdsWithin_of_mem_nhds (oO.mem_nhds sO))|>.and self_mem_nhdsWithin).exists
  exact ⟨⟨z,h3⟩,h2,by change (e ⟨z,h3⟩).1 ∈ A; rw [← hE]; exact h1⟩
 obtain ⟨z1,l1,A1⟩ := near s1 q4 (BA v3) _ (zd21 a b) w4
 obtain ⟨z2,l2,A2⟩ := near s2 v5 (BA w5) _ (zd21 b a) q6
 have := za26 (M := {E a}ᶜ) (zg28 _)
  (U := Qᶜ) (V := U) (P := i '' {z | z.1 ∈ lside a b}) (A := A) (B := U)
  cQ.isOpen_compl oU
  (fun y hy => by
   by_cases hU : y ∈ U
   ·exact Or.inr hU
   ·exact Or.inl fun hQ => (Q1 y hQ).elim hU hy)
  (fun y hy hQ hU => by
   rw [← h1b_rng e] at hU
   obtain ⟨w,rfl⟩ := hU
   have hh := h1b_fr e oU (zd21 a b) hy
   refine hQ ⟨w, ⟨ball_subset_closedBall w.2, ?_⟩, hE w⟩
   have h1 := closure_lt_subset_le continuous_const cg hh.1
   exact le_antisymm (not_lt.mp hh.2) h1)
  isPreconnected_connectedComponentIn (zf30 e) AQ Subset.rfl
  (fun y hy h => AQ hy (h ▸ q5)) (fun y hy h => v4 (h ▸ hy))
  (x := i z1) (y := i z2) A1 A2 (e z1).2 (e z2).2 ⟨z1,l1,rfl⟩
 obtain ⟨w,hw,ew⟩ := this
 have : w = z2 := em.injective ew
 subst this
 have h1 : 0 < ((w.1 - a) * conj (b - a)).im := hw
 have h2 : 0 < ((w.1 - b) * conj (a - b)).im := l2
 rw [za31] at h2
 linarith
end OMA.S_mo_428998.Disk
end
section
namespace OMA.S_mo_428998.Flat
open Set Metric Topology Filter Disk
lemma ze21 {K : Set ℝ} {F : ℝ → ℂ} {t s : ℝ} (ts : t ≤ s)
  (cF : ContinuousOn F K) (n : ∀ x ∈ K, F x ≠ 0)
  (sm : ∀ x ∈ K, ∀ c ∈ K, t ≤ x → x ≤ s → t ≤ c → c ≤ s → ‖F x / F c - 1‖ < 1)
  (h : ∃ g : ℝ → ℂ, ContinuousOn g (K ∩ Iic t) ∧ ∀ x ∈ K ∩ Iic t, Complex.exp (g x) = F x) :
  ∃ g : ℝ → ℂ, ContinuousOn g (K ∩ Iic s) ∧ ∀ x ∈ K ∩ Iic s, Complex.exp (g x) = F x := by
 classical
 obtain ⟨g, cg, eg⟩ := h
 by_cases hc : ∃ c ∈ K, t ≤ c ∧ c ≤ s
 ·obtain ⟨c, cK, tc, cs⟩ := hc
  let l : ℝ → ℂ := fun x => Complex.log (F x / F c) + Complex.log (F c)
  have el : ∀ x ∈ K, t ≤ x → x ≤ s → Complex.exp (l x) = F x := by
   intro x hx _ _
   simp only [l]
   rw [Complex.exp_add, Complex.exp_log (div_ne_zero (n x hx) (n c cK)), Complex.exp_log (n c cK),
    div_mul_cancel₀ _ (n c cK)]
  have cl : ContinuousOn l (K ∩ Icc t s) := by
   refine ContinuousOn.add (ContinuousOn.clog ((cF.mono inter_subset_left).div_const _) ?_)
    continuousOn_const
   intro x hx
   have := sm x hx.1 c cK hx.2.1 hx.2.2 tc cs
   have h2 := Complex.mem_slitPlane_of_norm_lt_one this
   simpa using h2
  let d : ℂ := if t ∈ K then g t - l t else 0
  have ed : Complex.exp d = 1 := by
   simp only [d]
   split_ifs with ht
   ·rw [Complex.exp_sub, eg t ⟨ht, le_refl t⟩, el t ht le_rfl ts, div_self (n t ht)]
   ·exact Complex.exp_zero
  refine ⟨fun x => if x ≤ t then g x else l x + d, ?_, ?_⟩
  ·refine ContinuousOn.if ?_ ?_ ?_
   ·intro x hx
    have xt : x = t := by
     have := frontier_Iic_subset t hx.2
     simpa using this
    subst xt
    simp only [d, if_pos hx.1.1]
    ring
   ·refine cg.mono ?_
    intro x hx
    refine ⟨hx.1.1, ?_⟩
    have : x ∈ closure (Iic t) := hx.2
    rwa [closure_Iic] at this
   ·refine (cl.add continuousOn_const).mono ?_
    intro x hx
    refine ⟨hx.1.1, ?_, hx.1.2⟩
    have : x ∈ closure (Ioi t) := closure_mono (fun y hy => not_le.mp hy) hx.2
    rwa [closure_Ioi] at this
  ·intro x hx
   by_cases xt : x ≤ t
   ·simp only [if_pos xt]
    exact eg x ⟨hx.1, xt⟩
   ·simp only [if_neg xt]
    rw [Complex.exp_add, ed, mul_one]
    exact el x hx.1 (not_le.mp xt).le hx.2
 ·have e : K ∩ Iic s ⊆ K ∩ Iic t := by
   intro x hx
   refine ⟨hx.1, ?_⟩
   by_contra q
   exact hc ⟨x, hx.1, (not_le.mp q).le, hx.2⟩
  exact ⟨g, cg.mono e, fun x hx => eg x (e hx)⟩
lemma zb31 {K : Set ℝ} (hK : IsCompact K) {F : ℝ → ℂ} (cF : ContinuousOn F K)
  (n : ∀ x ∈ K, F x ≠ 0) :
  ∃ g : ℝ → ℂ, ContinuousOn g K ∧ ∀ x ∈ K, Complex.exp (g x) = F x := by
 obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (cF.inv₀ n)
 obtain ⟨δ, q4, v3⟩ := Metric.uniformContinuousOn_iff.mp
  (hK.uniformContinuousOn_of_continuous cF) (1 / (|C| + 1)) (by positivity)
 obtain ⟨α, w3⟩ := hK.bddBelow
 obtain ⟨β, v2⟩ := hK.bddAbove
 have key : ∀ m : ℕ, ∃ g : ℝ → ℂ, ContinuousOn g (K ∩ Iic (α - 1 + m * (δ / 2))) ∧
   ∀ x ∈ K ∩ Iic (α - 1 + m * (δ / 2)), Complex.exp (g x) = F x := by
  intro m
  induction m with
  | zero =>
   have em : K ∩ Iic (α - 1 + ((0:ℕ):ℝ) * (δ / 2)) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hx
    have := w3 hx
    push_cast
    linarith
   rw [em]
   exact ⟨fun _ => 0, continuousOn_empty _, fun x hx => hx.elim⟩
  | succ m ih =>
   refine ze21 (t := α - 1 + m * (δ / 2)) (by push_cast; linarith) cF n ?_ ih
   intro x hx c hc h1 h2 h3 h4
   push_cast at h2 h4
   have hd : dist x c < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
   have h5 := v3 x hx c hc hd
   rw [dist_eq_norm] at h5
   have h6 := hC c hc
   have h7 : F x / F c - 1 = (F x - F c) * (F c)⁻¹ := by
    field_simp [n c hc]
   rw [h7, norm_mul]
   have h8 : (0:ℝ) < |C| + 1 := by positivity
   have h9 : ‖(F c)⁻¹‖ ≤ |C| := h6.trans (le_abs_self C)
   calc
    ‖F x - F c‖ * ‖(F c)⁻¹‖ ≤ (1 / (|C| + 1)) * |C| :=
      mul_le_mul h5.le h9 (norm_nonneg _) (by positivity)
    _ < 1 := by
      rw [one_div, inv_mul_lt_iff₀ h8]
      linarith
 obtain ⟨m, hm⟩ := exists_nat_gt ((β - (α - 1)) / (δ / 2))
 obtain ⟨g, cg, eg⟩ := key m
 have hs : K ⊆ K ∩ Iic (α - 1 + m * (δ / 2)) := by
  intro x hx
  refine ⟨hx, ?_⟩
  have h1 := v2 hx
  rw [div_lt_iff₀ (by positivity)] at hm
  simp only [mem_Iic]
  linarith
 exact ⟨g, cg.mono hs, fun x hx => eg x (hs hx)⟩
theorem za23 {Y : Set ℂ} (g : Good Y) : Logs Y := by
 obtain ⟨cY, e, ce, ie⟩ := g
 have : CompactSpace Y := isCompact_iff_compactSpace.mp cY
 let i : Y → ℝ := fun y => e y
 have ci : Continuous i := ce.comp_continuous continuous_subtype_val (fun y => y.2)
 have hi : IsEmbedding i := (ci.isClosedEmbedding (fun x y h => Subtype.ext (ie x.2 y.2 h))).isEmbedding
 have lr : Logs (range i) := by
  intro f cf nf
  classical
  let F : ℝ → ℂ := fun x => if h : x ∈ range i then f ⟨x, h⟩ else 1
  have eF : ∀ x : range i, F x = f x := fun x => by simp only [F, dif_pos x.2]
  have cF : ContinuousOn F (range i) := by
   rw [continuousOn_iff_continuous_domRestrict]
   exact cf.congr (fun x => (eF x).symm)
  obtain ⟨g, cg, eg⟩ := zb31 (isCompact_range ci) cF
   (fun x hx => by rw [eF ⟨x, hx⟩]; exact nf _)
  exact ⟨fun x => g x, cg.comp_continuous continuous_subtype_val (fun y => y.2),
   fun x => (eg x x.2).trans (eF x)⟩
 exact lr.transfer hi.toHomeomorph.symm
end OMA.S_mo_428998.Flat
namespace OMA.S_mo_428998.Flat
open Set Metric Topology Filter Disk
lemma zf27 : Logs ℂ := zb3
lemma zf21 {L : ℂ → ℂ} (cL : Continuous L) {a : ℂ} {r : ℝ} (r0 : 0 < r)
  (h : ∀ z, ‖z - a‖ = r → Complex.exp (L z) = z - a) : False := by
 let c : ℝ → ℂ := fun θ => a + r * Complex.exp (θ * Complex.I)
 have cc : Continuous c := by fun_prop
 have hc : ∀ θ, ‖c θ - a‖ = r := by
  intro θ
  simp only [c, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
   Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0]
 have cg : Continuous (fun θ : ℝ => Complex.log r + θ * Complex.I) := by fun_prop
 have := zb17 (isPreconnected_univ (α := ℝ)) (cL.comp cc).continuousOn cg.continuousOn
  (fun θ _ => by
   simp only [Function.comp]
   rw [h _ (hc θ), Complex.exp_add, Complex.exp_log (Complex.ofReal_ne_zero.mpr r0.ne')]
   simp only [c, add_sub_cancel_left]) (mem_univ 0) (mem_univ (2 * Real.pi))
 have e : c 0 = c (2 * Real.pi) := by
  simp only [c]
  push_cast
  rw [Complex.exp_two_pi_mul_I]
  simp
 simp only [Function.comp, e] at this
 have h2 : (2 * Real.pi : ℂ) * Complex.I = 0 := by
  push_cast at this
  linear_combination this
 exact Complex.two_pi_I_ne_zero h2
lemma zb23 {E W V : Set ℂ} (cE : IsClosed E) (h : Logs E) (oW : IsOpen W) (oV : IsOpen V)
  (dj : Disjoint W V) (v2 : Eᶜ = W ∪ V) {a : ℂ} (ha : a ∈ W) {M : ℝ}
  (hM : ∀ z ∈ W, ‖z‖ ≤ M) : False := by
 classical
 have aE : a ∉ E := by
  have : a ∈ Eᶜ := v2 ▸ Or.inl ha
  exact this
 obtain ⟨g, cg, eg⟩ := h (fun z => z.1 - a) (by fun_prop)
  (fun z => sub_ne_zero.mpr (fun q => aE (q ▸ z.2)))
 obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq cE ⟨g, cg⟩
 have eG : ∀ z ∈ E, Complex.exp (G z) = z - a := by
  intro z hz
  have : G z = g ⟨z, hz⟩ := DFunLike.congr_fun hG ⟨z, hz⟩
  rw [this, eg]
 let F := Vᶜ.piecewise (fun z => Complex.exp (G z)) (fun z => z - a)
 have fr : ∀ z ∈ frontier Vᶜ, z ∈ E := by
  intro z hz
  rw [frontier_compl, oV.frontier_eq] at hz
  by_contra q
  have : z ∈ W ∪ V := v2 ▸ q
  rcases this with w | v
  ·exact (dj.closure_right oW).le_bot ⟨w, hz.1⟩
  ·exact hz.2 v
 have cF : Continuous F := by
  refine continuous_if ?_ (by fun_prop) (by fun_prop)
  intro z hz
  exact eG z (fr z hz)
 have aV : a ∉ V := fun v => dj.le_bot ⟨ha, v⟩
 obtain ⟨L, cL, eL⟩ := zf27 F cF (fun z => by
  simp only [F, piecewise]
  split_ifs with q
  ·exact Complex.exp_ne_zero _
  ·refine sub_ne_zero.mpr (fun e => q ?_)
   rw [e]
   exact aV)
 have M0 : 0 ≤ M := (norm_nonneg a).trans (hM a ha)
 refine zf21 cL (a := a) (r := M + ‖a‖ + 1) (by positivity) ?_
 intro z hz
 rw [eL]
 by_cases q : z ∈ V
 ·simp [F, q]
 ·have : F z = Complex.exp (G z) := by simp [F, q]
  rw [this]
  refine eG z ?_
  by_contra e
  have : z ∈ W ∪ V := v2 ▸ e
  rcases this with w | v
  ·have h1 := hM z w
   have h2 := norm_sub_le z a
   linarith
  ·exact q v
theorem borsuk {E : Set S2} (cE : IsClosed E) (h : Logs E) : IsPreconnected Eᶜ := by
 intro u v ou ov v3 ⟨a, aE, au⟩ ⟨b, bE, bv⟩
 by_contra ne
 rw [not_nonempty_iff_eq_empty] at ne
 let W := Eᶜ ∩ u
 let V := Eᶜ ∩ v
 have oW : IsOpen W := cE.isOpen_compl.inter ou
 have oV : IsOpen V := cE.isOpen_compl.inter ov
 have dj : Disjoint W V := by
  rw [disjoint_left]
  intro z hz w3
  have : z ∈ Eᶜ ∩ (u ∩ v) := ⟨hz.1, hz.2, w3.2⟩
  rw [ne] at this
  exact this
 have v2 : b ∉ closure W := fun q => (dj.closure_left oV).le_bot ⟨q, bE, bv⟩
 obtain ⟨M, hM⟩ := zb15 v2
 have ab : a ∈ range (plane b) := by
  rw [za7]
  intro q
  have q : a = b := q
  exact v2 (subset_closure ⟨q ▸ aE, q ▸ au⟩)
 obtain ⟨a', rfl⟩ := ab
 obtain ⟨e, _⟩ := za11 (p := b) (U := E) bE
 have cp : Continuous (plane b) := (zg1 b).continuous
 refine zb23 (E := plane b ⁻¹' E) (W := plane b ⁻¹' W) (V := plane b ⁻¹' V)
  (cE.preimage cp) (h.transfer e.symm) (oW.preimage cp) (oV.preimage cp) (dj.preimage _) ?_
  (a := a') ⟨aE, au⟩ hM
 ext z
 simp only [mem_compl_iff, mem_preimage, mem_union, W, V, mem_inter_iff]
 constructor
 ·intro hz
  rcases v3 hz with q | q
  ·exact Or.inl ⟨hz, q⟩
  ·exact Or.inr ⟨hz, q⟩
 ·rintro (q | q) <;> exact q.1
end OMA.S_mo_428998.Flat
namespace OMA.S_mo_428998.Flat
open Set Metric Topology Filter Disk
lemma zd16 {X : Type*} [TopologicalSpace X] {F : Set X} {w x : X}
  (h : x ∈ closure (connectedComponentIn F w)) (hx : x ∈ F) : x ∈ connectedComponentIn F w := by
 have ne : (connectedComponentIn F w).Nonempty := closure_nonempty_iff.mp ⟨x, h⟩
 have wF : w ∈ F := connectedComponentIn_nonempty_iff.mp ne
 have c : IsPreconnected (insert x (connectedComponentIn F w)) :=
  isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
   (insert_subset h subset_closure)
 exact c.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn wF))
  (insert_subset hx (connectedComponentIn_subset F w)) (mem_insert _ _)
lemma zd8 {X : Type*} [TopologicalSpace X] {F : Set X} (cF : IsClosed F) (w : X) :
  IsClosed (connectedComponentIn F w) := by
 rw [← closure_subset_iff_isClosed]
 intro x hx
 exact zd16 hx (cF.closure_subset_iff.mpr (connectedComponentIn_subset F w) hx)
lemma za25 {Y : Set ℂ} (cY : IsCompact Y) {y : ℂ} (hy : y ∈ Y) {U : Set ℂ} (oU : IsOpen U)
  (h : connectedComponentIn Y y ⊆ U) : ∃ O ⊆ Y, IsCompact O ∧ IsCompact (Y \ O) ∧
   connectedComponentIn Y y ⊆ O ∧ O ⊆ U := by
 have : CompactSpace Y := isCompact_iff_compactSpace.mp cY
 let y' : Y := ⟨y, hy⟩
 let ι := { s : Set Y // IsClopen s ∧ y' ∈ s }
 have : Nonempty ι := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
 have e : connectedComponentIn Y y = Subtype.val '' connectedComponent y' :=
  connectedComponentIn_eq_image hy
 obtain ⟨⟨s, cs, ys⟩, hs⟩ := exists_subset_nhds_of_isCompact' (V := fun s : ι => s.1)
  (fun s t => ⟨⟨s.1 ∩ t.1, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left, inter_subset_right⟩)
  (fun s => s.2.1.isClosed.isCompact) (fun s => s.2.1.isClosed)
  (U := (Subtype.val ⁻¹' U : Set Y)) (by
   intro x hx
   rw [← connectedComponent_eq_iInter_isClopen] at hx
   exact (oU.preimage continuous_subtype_val).mem_nhds (h (e ▸ mem_image_of_mem _ hx)))
 refine ⟨Subtype.val '' s, ?_, cs.isClosed.isCompact.image continuous_subtype_val, ?_, ?_, ?_⟩
 ·rintro _ ⟨x, _, rfl⟩
  exact x.2
 ·have : Y \ (Subtype.val '' s) = Subtype.val '' sᶜ := by
   ext x
   constructor
   ·rintro ⟨a, b⟩
    exact ⟨⟨x, a⟩, fun q => b ⟨_, q, rfl⟩, rfl⟩
   ·rintro ⟨x, a, rfl⟩
    refine ⟨x.2, ?_⟩
    rintro ⟨z, b, c⟩
    exact a (Subtype.ext c ▸ b)
  rw [this]
  exact cs.compl.isClosed.isCompact.image continuous_subtype_val
 ·rw [e]
  exact image_mono (cs.connectedComponent_subset ys)
 ·rintro _ ⟨x, hx, rfl⟩
  exact hs hx
lemma hull {U : Set S2} (oU : IsOpen U) (cU : IsPreconnected U) {Q : Set S2} (cQ : IsCompact Q)
  (QU : Q ⊆ U) (ne : Q.Nonempty) : ∃ H, IsCompact H ∧ IsConnected H ∧ Q ⊆ H ∧ H ⊆ U := by
 have nb : ∀ x ∈ U, ∃ N ∈ 𝓝 x, IsCompact N ∧ IsPreconnected N ∧ N ⊆ U := by
  intro x hx
  obtain ⟨N, hN, cN, NU⟩ := exists_mem_nhds_isClosed_subset (oU.mem_nhds hx)
  exact ⟨connectedComponentIn N x, connectedComponentIn_mem_nhds hN, (zd8 cN x).isCompact,
   isPreconnected_connectedComponentIn, (connectedComponentIn_subset N x).trans NU⟩
 obtain ⟨x0, v2⟩ := ne
 have key : ∀ x ∈ U, ∃ H, IsCompact H ∧ IsPreconnected H ∧ x0 ∈ H ∧ x ∈ H ∧ H ⊆ U := by
  intro x hx
  refine cU.induction₂ (fun x y => ∃ H, IsCompact H ∧ IsPreconnected H ∧ x ∈ H ∧ y ∈ H ∧ H ⊆ U)
   ?_ ?_ ?_ (QU v2) hx
  ·intro z hz
   obtain ⟨N, hN, a, b, c⟩ := nb z hz
   filter_upwards [mem_nhdsWithin_of_mem_nhds hN] with w hw
   exact ⟨N, a, b, mem_of_mem_nhds hN, hw, c⟩
  ·rintro a b c _ _ _ ⟨H, h1, h2, h3, h4, h5⟩ ⟨G, g1, g2, g3, g4, g5⟩
   exact ⟨H ∪ G, h1.union g1, h2.union b h4 g3 g2, Or.inl h3, Or.inr g4, union_subset h5 g5⟩
  ·rintro a b _ _ ⟨H, h1, h2, h3, h4, h5⟩
   exact ⟨H, h1, h2, h4, h3, h5⟩
 obtain ⟨H, h1, h2, h3, h4, h5⟩ := cQ.induction_on
  (p := fun S => ∃ H, IsCompact H ∧ IsPreconnected H ∧ x0 ∈ H ∧ S ⊆ H ∧ H ⊆ U)
  ⟨{x0}, isCompact_singleton, isPreconnected_singleton, rfl, empty_subset _,
   singleton_subset_iff.mpr (QU v2)⟩
  (fun s t st ⟨H, h1, h2, h3, h4, h5⟩ => ⟨H, h1, h2, h3, st.trans h4, h5⟩)
  (fun s t ⟨H, h1, h2, h3, h4, h5⟩ ⟨G, g1, g2, g3, g4, g5⟩ =>
   ⟨H ∪ G, h1.union g1, h2.union x0 h3 g3 g2, Or.inl h3, union_subset_union h4 g4,
    union_subset h5 g5⟩)
  (fun x hx => by
   obtain ⟨N, hN, a, b, c⟩ := nb x (QU hx)
   obtain ⟨H, h1, h2, h3, h4, h5⟩ := key x (QU hx)
   exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, H ∪ N, h1.union a,
    h2.union x h4 (mem_of_mem_nhds hN) b, Or.inl h3, subset_union_right, union_subset h5 c⟩)
 exact ⟨H, h1, ⟨⟨x0, h3⟩, h2⟩, h4, h5⟩
lemma za19 (p : S2) (z : ℂ) : plane p z ≠ p := by
 have : plane p z ∈ ({p}ᶜ : Set S2) := za7 p ▸ mem_range_self z
 exact this
lemma side {p : S2} {M : Set ℂ} (oM : IsOpen M) (bM : Bornology.IsBounded M) {S : Set S2}
  (cS : IsPreconnected S) (h : ∀ z ∈ frontier M, plane p z ∉ S) :
  S ⊆ plane p '' M ∨ S ⊆ (plane p '' closure M)ᶜ := by
 have hf : ∀ z ∈ closure M, plane p z ∈ S → z ∈ M := by
  intro z hz hs
  by_contra q
  exact h z (oM.frontier_eq ▸ ⟨hz, q⟩) hs
 by_cases q : (S ∩ plane p '' M).Nonempty
 ·left
  refine cS.subset_left_of_subset_union ((zg1 p).isOpenMap M oM)
   ((bM.isCompact_closure.image (zg1 p).continuous).isClosed.isOpen_compl) ?_ ?_ q
  ·exact disjoint_compl_right.mono_left (image_mono subset_closure)
  ·intro x hx
   by_cases r : x ∈ plane p '' closure M
   ·obtain ⟨z, hz, rfl⟩ := r
    exact Or.inl ⟨z, hf z hz hx, rfl⟩
   ·exact Or.inr r
 ·right
  rintro x hx ⟨z, hz, rfl⟩
  exact q ⟨_, hx, z, hf z hz hx, rfl⟩
structure Nice (p : S2) (Y M : Set ℂ) : Prop where
 op : IsOpen M
 conn : IsConnected M
 bdd : Bornology.IsBounded M
 fc : IsConnected (frontier M)
 fy : Disjoint (frontier M) Y
 cc : IsConnected (plane p '' M)ᶜ
theorem nice (p : S2) {Y : Set ℂ} (g : Good Y) {y : ℂ} (hy : y ∈ Y) {ρ : ℝ} (q6 : 0 < ρ) :
  ∃ M, Nice p Y M ∧ connectedComponentIn Y y ⊆ M ∧
   M ⊆ thickening ρ (connectedComponentIn Y y) := by
 obtain ⟨cY, e, ce, ie⟩ := g
 obtain ⟨O, OY, cO, v6, CO, OW⟩ := za25 cY hy (isOpen_thickening (δ := ρ))
  (self_subset_thickening q6 (connectedComponentIn Y y))
 have bW : Bornology.IsBounded (thickening ρ (connectedComponentIn Y y)) :=
  (cY.isBounded.subset (connectedComponentIn_subset Y y)).thickening
 set W := thickening ρ (connectedComponentIn Y y) with hW
 have oW : IsOpen W := isOpen_thickening
 have pi : Function.Injective (plane p) := (zg1 p).injective
 have PO : IsCompact (plane p '' O) := cO.image (zg1 p).continuous
 have lO : Logs (plane p '' O) := (za23 ⟨cO, e, ce.mono OY, ie.mono OY⟩).transfer
  ((zg1 p).isEmbedding.homeomorphImage O)
 let Q := (plane p '' W)ᶜ ∪ plane p '' (Y \ O)
 have pQ : p ∈ Q := Or.inl (by rintro ⟨z, _, h⟩; exact za19 p z h)
 obtain ⟨H, cH, hH, QH, HO⟩ := hull PO.isClosed.isOpen_compl (borsuk PO.isClosed lO)
  (Q := Q) ((((zg1 p).isOpenMap W oW).isClosed_compl.isCompact).union
   (v6.image (zg1 p).continuous)) (by
   rintro x (hx | ⟨z, hz, rfl⟩)
   ·exact fun q => hx (image_mono OW q)
   ·rintro ⟨z', v2, q⟩
    exact hz.2 (pi q ▸ v2)) ⟨p, pQ⟩
 have wH : plane p y ∈ Hᶜ := fun q => HO q ⟨y, CO (mem_connectedComponentIn hy), rfl⟩
 have oV : IsOpen (connectedComponentIn Hᶜ (plane p y)) := cH.isClosed.isOpen_compl.connectedComponentIn
 have cV : IsConnected (connectedComponentIn Hᶜ (plane p y)) :=
  ⟨⟨_, mem_connectedComponentIn wH⟩, isPreconnected_connectedComponentIn⟩
 have v5 := Aux.zd1 cH.isClosed hH wH
 have VH := connectedComponentIn_subset Hᶜ (plane p y)
 have CV : plane p '' connectedComponentIn Y y ⊆ connectedComponentIn Hᶜ (plane p y) :=
  (isPreconnected_connectedComponentIn.image _ (zg1 p).continuous.continuousOn).subset_connectedComponentIn
   ⟨y, mem_connectedComponentIn hy, rfl⟩ ((image_mono CO).trans (fun x hx q => HO q hx))
 have w4 : ∀ x ∈ closure (connectedComponentIn Hᶜ (plane p y)), x ∈ Hᶜ →
   x ∈ connectedComponentIn Hᶜ (plane p y) := fun x h h' => zd16 h h'
 set V := connectedComponentIn Hᶜ (plane p y) with hV
 have VW : V ⊆ plane p '' W := by
  intro x hx
  by_contra q
  exact VH hx (QH (Or.inl q))
 have pV : p ∉ V := fun q => VH q (QH pQ)
 have ne : plane p ⁻¹' V ≠ univ := by
  intro q
  refine NormedSpace.unbounded_univ ℝ ℂ (bW.subset ?_)
  intro z _
  have : z ∈ plane p ⁻¹' V := q ▸ mem_univ z
  obtain ⟨z', h1, h2⟩ := VW this
  exact pi h2 ▸ h1
 obtain ⟨r⟩ := riemann pV oV cV v5 ne
 have cK : IsCompact (plane p '' O ∩ V) := by
  have : plane p '' O ∩ V = plane p '' O ∩ closure V := by
   apply Subset.antisymm (inter_subset_inter_right _ subset_closure)
   rintro x ⟨h1, h2⟩
   exact ⟨h1, w4 x h2 (fun q => HO q h1)⟩
  rw [this]
  exact PO.inter_right isClosed_closure
 have cB : IsCompact (Subtype.val '' (r.e ⁻¹' (Subtype.val ⁻¹' (plane p '' O ∩ V))) : Set ℂ) := by
  refine IsCompact.image ?_ continuous_subtype_val
  rw [r.e.isCompact_preimage, Subtype.isCompact_iff, Subtype.image_preimage_coe]
  rwa [inter_eq_right.mpr inter_subset_right]
 obtain ⟨s, ⟨s0, s1⟩, hs⟩ := exists_pos_lt_subset_ball one_pos cB.isClosed (x := (0:ℂ)) (by
  rintro _ ⟨z, _, rfl⟩
  exact z.2)
 have sD : closedBall (0:ℂ) s ⊆ D := closedBall_subset_ball s1
 have bD : ball (0:ℂ) s ⊆ D := ball_subset_closedBall.trans sD
 have cf : ContinuousOn r.f (closedBall 0 s) := r.diff.continuousOn.mono sD
 have q5 : closure (r.f '' ball 0 s) = r.f '' closedBall 0 s := by
  have h1 := closure_ball (0:ℂ) s0.ne'
  rw [← image_closure_of_isCompact (by rw [h1]; exact isCompact_closedBall _ _) (by rw [h1]; exact cf),
   h1]
 have w5 : IsOpenEmbedding (fun z : D => r.f z) := by
  refine IsOpenEmbedding.of_comp _ (zg1 p) ?_
  have : (plane p ∘ fun z : D => r.f z) = Subtype.val ∘ r.e := funext fun z => (r.eq z).symm
  rw [this]
  exact oV.isOpenEmbedding_subtypeVal.comp r.e.isOpenEmbedding
 have oM : IsOpen (r.f '' ball 0 s) := by
  have : r.f '' ball 0 s = (fun z : D => r.f z) '' (Subtype.val ⁻¹' ball 0 s) := by
   ext x
   constructor
   ·rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, bD hz⟩, hz, rfl⟩
   ·rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  rw [this]
  exact w5.isOpenMap _ (isOpen_ball.preimage continuous_subtype_val)
 have q4 : frontier (r.f '' ball 0 s) = r.f '' sphere 0 s := by
  rw [oM.frontier_eq, q5]
  ext x
  constructor
  ·rintro ⟨⟨z, hz, rfl⟩, q⟩
   refine ⟨z, ?_, rfl⟩
   rw [mem_sphere]
   refine le_antisymm hz (not_lt.mp fun h => q ⟨z, h, rfl⟩)
  ·rintro ⟨z, hz, rfl⟩
   refine ⟨⟨z, sphere_subset_closedBall hz, rfl⟩, ?_⟩
   rintro ⟨z', v2, q⟩
   have := r.inj (bD v2) (sD (sphere_subset_closedBall hz)) q
   rw [this] at v2
   exact absurd (mem_ball.mp v2) (not_lt.mpr (mem_sphere.mp hz).ge)
 have mV : ∀ z ∈ D, plane p (r.f z) ∈ V := fun z hz => r.eq ⟨z, hz⟩ ▸ (r.e ⟨z, hz⟩).2
 have MW : r.f '' ball 0 s ⊆ W := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨z', h1, h2⟩ := VW (mV z (bD hz))
  exact pi h2 ▸ h1
 have v3 : IsConnected (frontier (r.f '' ball 0 s)) := by
  rw [q4]
  refine (isConnected_sphere ?_ 0 s0.le).image _ (cf.mono sphere_subset_closedBall)
  rw [Complex.rank_real_complex]
  exact Nat.one_lt_ofNat
 have w3 : IsConnected (r.f '' ball 0 s) :=
  ((convex_ball (0:ℂ) s).isConnected ⟨0, mem_ball_self s0⟩).image _ (cf.mono ball_subset_closedBall)
 have v4 : ∀ z ∈ D, r.f z ∈ O → z ∈ ball (0:ℂ) s := fun z hz hO =>
  hs ⟨⟨z, hz⟩, ⟨(r.eq ⟨z, hz⟩).symm ▸ ⟨_, hO, rfl⟩, (r.e ⟨z, hz⟩).2⟩, rfl⟩
 refine ⟨r.f '' ball 0 s, ⟨oM, w3, bW.subset MW, v3, ?_, ?_⟩, ?_, MW⟩
 ·rw [q4, disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hY
  have zD := sD (sphere_subset_closedBall hz)
  by_cases q : r.f z ∈ O
  ·exact absurd (mem_ball.mp (v4 z zD q)) (not_lt.mpr (mem_sphere.mp hz).ge)
  ·exact VH (mV z zD) (QH (Or.inr ⟨_, ⟨hY, q⟩, rfl⟩))
 ·have dj : ∀ z ∈ r.f '' ball 0 s, z ∉ frontier (r.f '' ball 0 s) := fun z hz q =>
   (oM.frontier_eq ▸ q).2 hz
  have wK : plane p (r.f 0) ∈ (plane p '' frontier (r.f '' ball 0 s))ᶜ := by
   rintro ⟨z, hz, q⟩
   exact dj _ ⟨0, mem_ball_self s0, rfl⟩ (pi q ▸ hz)
  have cl : IsClosed (plane p '' frontier (r.f '' ball 0 s)) :=
   (((bW.subset MW).isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).image (zg1 p).continuous).isClosed
  have := Aux.zd1 cl
   (v3.image _ (zg1 p).continuous.continuousOn) wK
  have eq : connectedComponentIn (plane p '' frontier (r.f '' ball 0 s))ᶜ (plane p (r.f 0)) =
    plane p '' (r.f '' ball 0 s) := by
   apply Subset.antisymm
   ·rcases side (p := p) oM (bW.subset MW) (isPreconnected_connectedComponentIn
     (F := (plane p '' frontier (r.f '' ball 0 s))ᶜ) (x := plane p (r.f 0)))
     (fun z hz q => connectedComponentIn_subset _ _ q ⟨z, hz, rfl⟩) with h | h
    ·exact h
    ·exact (h (mem_connectedComponentIn wK)
      ⟨_, subset_closure ⟨0, mem_ball_self s0, rfl⟩, rfl⟩).elim
   ·refine (w3.image _ (zg1 p).continuous.continuousOn).isPreconnected.subset_connectedComponentIn
     ⟨_, ⟨0, mem_ball_self s0, rfl⟩, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', v2, q⟩
    exact dj z hz (pi q ▸ v2)
  rwa [eq] at this
 ·intro c hc
  have h1 := CV ⟨c, hc, rfl⟩
  let z := r.e.symm ⟨_, h1⟩
  have h2 : plane p c = plane p (r.f z) := by
   rw [← r.eq, r.e.apply_symm_apply]
  have h3 := pi h2
  exact ⟨z, v4 z z.2 (h3 ▸ CO hc), h3.symm⟩
end OMA.S_mo_428998.Flat
namespace OMA.S_mo_428998.Flat
open Set Metric Topology Filter Disk
lemma zf20 {Y : Set ℂ} (g : Good Y) {a : ℂ} (ha : a ∈ Y) {ε : ℝ} (w4 : 0 < ε) :
  ∃ η > 0, ∀ y ∈ Y, y ∉ connectedComponentIn Y a → infDist y (connectedComponentIn Y a) < η →
   ∀ z ∈ connectedComponentIn Y y, dist y z < ε := by
 obtain ⟨cY, e, ce, ie⟩ := g
 by_contra h
 have h' : ∀ n : ℕ, ∃ q : ℂ × ℂ, q.1 ∈ Y ∧ q.1 ∉ connectedComponentIn Y a ∧
   infDist q.1 (connectedComponentIn Y a) < 1 / ((n:ℝ) + 1) ∧
   q.2 ∈ connectedComponentIn Y q.1 ∧ ε ≤ dist q.1 q.2 := by
  intro n
  by_contra q
  refine h ⟨1 / ((n:ℝ) + 1), by positivity, fun y hy hA hd z hz => ?_⟩
  by_contra r
  exact q ⟨(y, z), hy, hA, hd, hz, not_lt.mp r⟩
 choose q h1 h2 h3 h4 h5 using h'
 obtain ⟨⟨y, z⟩, ⟨hy, hz⟩, φ, v4, lim⟩ := (cY.prod cY).tendsto_subseq (x := q)
  (fun n => ⟨h1 n, connectedComponentIn_subset _ _ (h4 n)⟩)
 have ly : Tendsto (fun n => (q (φ n)).1) atTop (𝓝 y) := (continuous_fst.tendsto (y, z)).comp lim
 have lz : Tendsto (fun n => (q (φ n)).2) atTop (𝓝 z) := (continuous_snd.tendsto (y, z)).comp lim
 have hd : ε ≤ dist y z := ge_of_tendsto' (ly.dist lz) (fun n => h5 _)
 have ne : e y ≠ e z := by
  intro h
  have : y = z := ie hy hz h
  rw [this, dist_self] at hd
  linarith
 have q4 : IsClosed (connectedComponentIn Y a) := zd8 cY.isClosed a
 have yA : y ∈ connectedComponentIn Y a := by
  rw [q4.mem_iff_infDist_zero ⟨a, mem_connectedComponentIn ha⟩]
  refine le_antisymm ?_ infDist_nonneg
  exact le_of_tendsto_of_tendsto' (((continuous_infDist_pt _).tendsto y).comp ly)
   (tendsto_one_div_add_atTop_nhds_zero_nat.comp v4.tendsto_atTop) (fun n => (h3 (φ n)).le)
 have w3 : Tendsto (fun n => e (q (φ n)).1) atTop (𝓝 (e y)) :=
  (ce y hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ly, Eventually.of_forall fun n => h1 _⟩)
 have v3 : Tendsto (fun n => e (q (φ n)).2) atTop (𝓝 (e z)) :=
  (ce z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
   ⟨lz, Eventually.of_forall fun n => connectedComponentIn_subset _ _ (h4 _)⟩)
 have cC : ∀ n, ContinuousOn e (connectedComponentIn Y (q (φ n)).1) :=
  fun n => ce.mono (connectedComponentIn_subset _ _)
 have key : ∀ᶠ n in atTop, (e y + e z) / 2 ∈ e '' connectedComponentIn Y (q (φ n)).1 := by
  rcases lt_or_gt_of_ne ne with l | l
  ·filter_upwards [w3.eventually_lt_const (show e y < (e y + e z) / 2 by linarith),
    v3.eventually_const_lt (show (e y + e z) / 2 < e z by linarith)] with n u v
   exact isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn (h1 _)) (h4 _) (cC n) ⟨u.le, v.le⟩
  ·filter_upwards [w3.eventually_const_lt (show (e y + e z) / 2 < e y by linarith),
    v3.eventually_lt_const (show e z < (e y + e z) / 2 by linarith)] with n u v
   exact isPreconnected_connectedComponentIn.intermediate_value
    (h4 _) (mem_connectedComponentIn (h1 _)) (cC n) ⟨v.le, u.le⟩
 obtain ⟨n0, w, hw, ew⟩ := key.exists
 have wY := connectedComponentIn_subset _ _ hw
 have v2 : ∀ᶠ n in atTop, (q (φ n)).1 ∈ connectedComponentIn Y w := by
  filter_upwards [key] with n ⟨w', hw', ew'⟩
  have : w' = w := ie (connectedComponentIn_subset _ _ hw') wY (ew'.trans ew.symm)
  rw [this] at hw'
  rw [← connectedComponentIn_eq hw']
  exact mem_connectedComponentIn (h1 _)
 have yw := (zd8 cY.isClosed w).mem_of_tendsto ly v2
 refine h2 (φ n0) ?_
 rw [connectedComponentIn_eq yA, ← connectedComponentIn_eq yw, ← connectedComponentIn_eq hw]
 exact mem_connectedComponentIn (h1 _)
lemma nest {p : S2} {Y M M' : Set ℂ} (h : Nice p Y M) (h' : Nice p Y M')
  (d : Disjoint (frontier M) (frontier M')) : M ⊆ M' ∨ M' ⊆ M ∨ Disjoint M M' := by
 have pi : Function.Injective (plane p) := (zg1 p).injective
 have pc := (zg1 p).continuous
 rcases side (p := p) h'.op h'.bdd (h.fc.isPreconnected.image _ pc.continuousOn) (by
  rintro z hz ⟨z', hz', q⟩
  exact d.le_bot ⟨pi q ▸ hz', hz⟩) with s | s
 ·left
  rcases side (p := p) h.op h.bdd h'.cc.isPreconnected (fun z hz q => q (s ⟨z, hz, rfl⟩)) with r | r
  ·obtain ⟨z, _, hz⟩ := r (show p ∈ (plane p '' M')ᶜ from fun ⟨z, _, hz⟩ => za19 p z hz)
   exact (za19 p z hz).elim
  ·intro x hx
   by_contra q
   exact r (show plane p x ∈ (plane p '' M')ᶜ from fun ⟨z, hz, e⟩ => q (pi e ▸ hz))
    ⟨x, subset_closure hx, rfl⟩
 ·right
  rcases side (p := p) h.op h.bdd (h'.conn.isPreconnected.image _ pc.continuousOn) (by
   rintro z hz ⟨z', hz', q⟩
   exact s ⟨z, hz, rfl⟩ ⟨z', subset_closure hz', q⟩) with r | r
  ·left
   intro x hx
   obtain ⟨z, hz, e⟩ := r ⟨x, hx, rfl⟩
   exact pi e ▸ hz
  ·right
   rw [disjoint_left]
   intro x hx v2
   exact r ⟨x, v2, rfl⟩ ⟨x, subset_closure hx, rfl⟩
lemma zb26 {p : S2} {Y M : Set ℂ} (cY : IsCompact Y) (h : Nice p Y M) : IsCompact (Y ∩ M) := by
 have : Y ∩ M = Y ∩ closure M := by
  apply Subset.antisymm (inter_subset_inter_right _ subset_closure)
  rintro x ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  by_contra q
  exact h.fy.le_bot ⟨h.op.frontier_eq ▸ ⟨h2, q⟩, h1⟩
 rw [this]
 exact cY.inter_right isClosed_closure
theorem zc23 {Y : Set ℂ} (g : Good Y) {a : ℂ} (ha : a ∈ Y) {R δ : ℝ} (hR : Y ⊆ ball 0 R)
  (q10 : 0 < δ) : ∃ (J : Type) (V : J → Set ℂ), (∀ j, IsOpen (V j)) ∧ (∀ j, V j ⊆ ball 0 R) ∧
   (Pairwise fun i j => Disjoint (V i) (V j)) ∧ (∀ j, Disjoint (V j) (connectedComponentIn Y a)) ∧
   (Y \ connectedComponentIn Y a ⊆ ⋃ j, V j) ∧ (∀ j, Nonempty (ℂ ≃ₜ V j)) ∧
   (∀ j, IsCompact (Y ∩ V j)) ∧ (∀ j, (Y ∩ V j).Nonempty) ∧
   (∀ j, ∃ y ∈ Y, y ∉ connectedComponentIn Y a ∧ V j ⊆ thickening δ (connectedComponentIn Y y)) ∧
   (∀ ε > 0, {j | ¬ (diam (V j) < ε ∧ V j ⊆ thickening ε (connectedComponentIn Y a))}.Finite) := by
 classical
 have cY := g.1
 have w4 := fun {ε : ℝ} (v5 : 0 < ε) => zf20 g ha v5
 have AY : connectedComponentIn Y a ⊆ Y := connectedComponentIn_subset Y a
 have w9 : IsClosed (connectedComponentIn Y a) := zd8 cY.isClosed a
 have aA : a ∈ connectedComponentIn Y a := mem_connectedComponentIn ha
 have pA : IsPreconnected (connectedComponentIn Y a) := isPreconnected_connectedComponentIn
 have v4 : ∀ y ∈ Y, y ∉ connectedComponentIn Y a → a ∉ connectedComponentIn Y y := by
  intro y hy h q
  rw [← connectedComponentIn_eq q] at h
  exact h (mem_connectedComponentIn hy)
 set A := connectedComponentIn Y a with hA
 have w3 : ∀ y, y ∉ A → 0 < infDist y A := fun y hy => (w9.notMem_iff_infDist_pos ⟨a, aA⟩).mp hy
 have q5 : ∀ y ∈ A, infDist y A = 0 := fun y hy => infDist_zero_of_mem hy
 let p : S2 := ⟨EuclideanSpace.single 0 1, by simp [S2]⟩
 have pi : Function.Injective (plane p) := (zg1 p).injective
 have pc := (zg1 p).continuous
 obtain ⟨w11, q6, v6⟩ := cY.exists_thickening_subset_open isOpen_ball hR
 have hM : ∀ y, ∃ M : Set ℂ, y ∈ Y \ A → Nice p Y M ∧ connectedComponentIn Y y ⊆ M ∧
   M ⊆ thickening (infDist y A) (connectedComponentIn Y y) ∧
   M ⊆ thickening δ (connectedComponentIn Y y) ∧ M ⊆ ball 0 R ∧ a ∉ M := by
  intro y
  by_cases hy : y ∈ Y \ A
  ·have h1 : 0 < infDist a (connectedComponentIn Y y) :=
    ((zd8 cY.isClosed y).notMem_iff_infDist_pos ⟨y, mem_connectedComponentIn hy.1⟩).mp
     (v4 y hy.1 hy.2)
   obtain ⟨M, m1, m2, m3⟩ := nice p g hy.1
    (lt_min (lt_min q10 q6) (lt_min (w3 y hy.2) h1))
   refine ⟨M, fun _ => ⟨m1, m2, m3.trans (thickening_mono ((min_le_right _ _).trans (min_le_left _ _)) _),
    m3.trans (thickening_mono ((min_le_left _ _).trans (min_le_left _ _)) _),
    (m3.trans (thickening_mono ((min_le_left _ _).trans (min_le_right _ _)) _)).trans
     ((thickening_subset_of_subset _ (connectedComponentIn_subset _ _)).trans v6), ?_⟩⟩
   intro q
   have := thickening_mono ((min_le_right _ _).trans (min_le_right _ _)) _ (m3 q)
   rw [mem_thickening_iff_infDist_lt ⟨y, mem_connectedComponentIn hy.1⟩] at this
   exact lt_irrefl _ this
  ·exact ⟨∅, fun h => (hy h).elim⟩
 choose M hM using hM
 have sm : ∀ ε > 0, ∃ η > 0, ∀ y ∈ Y \ A, infDist y A < η →
   diam (M y) < ε ∧ M y ⊆ thickening ε A := by
  intro ε v5
  obtain ⟨η, v3, q4⟩ := w4 (show 0 < ε / 8 by positivity)
  refine ⟨min η (ε / 8), lt_min v3 (by positivity), fun y hy hd => ?_⟩
  have h1 : M y ⊆ closedBall y (ε / 4) := by
   intro x hx
   obtain ⟨z, hz, q7⟩ := mem_thickening_iff.mp ((hM y hy).2.2.1 hx)
   have h2 := q4 y hy.1 hy.2 (hd.trans_le (min_le_left _ _)) z hz
   have h3 := hd.trans_le (min_le_right _ _)
   have h4 := dist_triangle_right x y z
   rw [mem_closedBall]
   linarith
  refine ⟨?_, ?_⟩
  ·have := diam_le_of_subset_closedBall (by positivity) h1
   linarith
  ·intro x hx
   rw [mem_thickening_iff_infDist_lt ⟨a, aA⟩]
   have h2 := infDist_le_infDist_add_dist (s := A) (x := x) (y := y)
   have h3 := mem_closedBall.mp (h1 hx)
   have h4 := hd.trans_le (min_le_right _ _)
   linarith
 have AM : ∀ y ∈ Y \ A, Disjoint A (M y) := by
  intro y hy
  obtain ⟨m1, _, _, _, _, m6⟩ := hM y hy
  rcases side (p := p) m1.op m1.bdd (pA.image _ pc.continuousOn) (by
   rintro z hz ⟨z', q7, q⟩
   exact m1.fy.le_bot ⟨hz, AY (pi q ▸ q7)⟩) with s | s
  ·obtain ⟨z, hz, q⟩ := s ⟨a, aA, rfl⟩
   exact (m6 (pi q ▸ hz)).elim
  ·rw [disjoint_left]
   intro x hx v2
   exact s ⟨x, hx, rfl⟩ ⟨x, subset_closure v2, rfl⟩
 let L : ℕ → Set ℂ := fun n => Y ∩ ({y | (n:ℝ) * infDist y A ≤ 1} ∩ {y | 1 ≤ ((n:ℝ) + 1) * infDist y A})
 have cL : ∀ n, IsCompact (L n) := by
  intro n
  refine cY.inter_right ((isClosed_le ?_ continuous_const).inter (isClosed_le continuous_const ?_))
  ·exact continuous_const.mul (continuous_infDist_pt A)
  ·exact continuous_const.mul (continuous_infDist_pt A)
 have LA : ∀ n, L n ⊆ Y \ A := by
  intro n y hy
  refine ⟨hy.1, fun q => ?_⟩
  have : 1 ≤ ((n:ℝ) + 1) * infDist y A := hy.2.2
  rw [q5 y q] at this
  linarith
 have ht : ∀ n, ∃ t, t ⊆ L n ∧ t.Finite ∧ L n ⊆ ⋃ i ∈ t, M i := fun n =>
  (cL n).elim_finite_subcover_image (fun i hi => (hM i (LA n hi)).1.op) (fun x hx =>
   mem_biUnion hx ((hM x (LA n hx)).2.1 (mem_connectedComponentIn hx.1)))
 choose t t1 t2 t3 using ht
 let I := ⋃ n, t n
 have IA : ∀ y ∈ I, y ∈ Y \ A := by
  intro y hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  exact LA n (t1 n hn)
 have Ic : ∀ x ∈ Y \ A, ∃ i ∈ I, x ∈ M i := by
  intro x hx
  have h0 := w3 x hx.2
  have : x ∈ L ⌊1 / infDist x A⌋₊ := by
   refine ⟨hx.1, ?_, ?_⟩
   ·have := Nat.floor_le (show 0 ≤ 1 / infDist x A by positivity)
    rwa [le_div_iff₀ h0] at this
   ·have := (Nat.lt_floor_add_one (1 / infDist x A)).le
    rwa [div_le_iff₀ h0] at this
  obtain ⟨i, hi, v2⟩ := mem_iUnion₂.mp (t3 _ this)
  exact ⟨i, mem_iUnion.mpr ⟨_, hi⟩, v2⟩
 have If : ∀ η > 0, {y | y ∈ I ∧ η ≤ infDist y A}.Finite := by
  intro η v3
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  refine ((finite_lt_nat N).biUnion (fun n _ => t2 n)).subset ?_
  rintro y ⟨hy, hd⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  refine mem_biUnion (show n < N from ?_) hn
  have h1 := (t1 n hn).2.1
  have h2 : (n:ℝ) * η ≤ 1 := (mul_le_mul_of_nonneg_left hd n.cast_nonneg).trans h1
  have h3 : (n:ℝ) ≤ 1 / η := by rwa [le_div_iff₀ v3]
  exact_mod_cast h3.trans_lt hN
 let I' := {y | y ∈ I ∧ ∀ x ∈ I, M y ⊆ M x → M x ⊆ M y}
 have v11 : ∀ x, ∃ i, x ∈ Y \ A → i ∈ I' ∧ x ∈ M i := by
  intro x
  by_cases hx : x ∈ Y \ A
  ·obtain ⟨η, v3, q4⟩ := sm (infDist x A) (w3 x hx.2)
   have w8 : {y | y ∈ I ∧ x ∈ M y}.Finite := by
    refine (If η v3).subset ?_
    rintro y ⟨hy, hxy⟩
    refine ⟨hy, ?_⟩
    by_contra q
    have := (q4 y (IA y hy) (not_le.mp q)).2 hxy
    rw [mem_thickening_iff_infDist_lt ⟨a, aA⟩] at this
    exact lt_irrefl _ this
   obtain ⟨i0, q8, q11⟩ := Ic x hx
   obtain ⟨i, hi, w5⟩ := Set.Finite.exists_maximalFor M _ w8 ⟨i0, q8, q11⟩
   exact ⟨i, fun _ => ⟨⟨hi.1, fun z hz h => w5 ⟨hz, h hi.2⟩ h⟩, hi.2⟩⟩
  ·exact ⟨x, fun h => (hx h).elim⟩
 choose i hi using v11
 let B := ⋃ y ∈ I', frontier (M y)
 have v8 : ∀ x ∈ Y \ A, x ∉ closure B := by
  intro x hx q
  have h0 := w3 x hx.2
  obtain ⟨η, v3, q4⟩ := sm (infDist x A / 2) (by positivity)
  have h1 : IsClosed ((⋃ y ∈ {y | y ∈ I ∧ η ≤ infDist y A}, frontier (M y)) ∪
    {z | infDist z A ≤ infDist x A / 2}) :=
   ((If η v3).isClosed_biUnion (fun _ _ => isClosed_frontier)).union
    (isClosed_le (continuous_infDist_pt A) continuous_const)
  have h2 : B ⊆ (⋃ y ∈ {y | y ∈ I ∧ η ≤ infDist y A}, frontier (M y)) ∪
    {z | infDist z A ≤ infDist x A / 2} := by
   intro z hz
   obtain ⟨y, hy, hz⟩ := mem_iUnion₂.mp hz
   by_cases r : η ≤ infDist y A
   ·exact Or.inl (mem_biUnion (show y ∈ {y | y ∈ I ∧ η ≤ infDist y A} from ⟨hy.1, r⟩) hz)
   ·right
    refine closure_minimal ?_ (isClosed_le (continuous_infDist_pt A) continuous_const)
     (frontier_subset_closure hz)
    intro w hw
    have := (q4 y (IA y hy.1) (not_le.mp r)).2 hw
    rw [mem_thickening_iff_infDist_lt ⟨a, aA⟩] at this
    exact this.le
  rcases closure_minimal h2 h1 q with r | r
  ·obtain ⟨y, hy, hz⟩ := mem_iUnion₂.mp r
   exact (hM y (IA y hy.1)).1.fy.le_bot ⟨hz, hx.1⟩
  ·have : infDist x A ≤ infDist x A / 2 := r
   linarith
 have bB : Bornology.IsBounded B := by
  refine (isBounded_closedBall (x := (0:ℂ)) (r := R)).subset ?_
  refine iUnion₂_subset fun y hy => frontier_subset_closure.trans ?_
  exact closure_minimal ((hM y (IA y hy.1)).2.2.2.2.1.trans ball_subset_closedBall) isClosed_closedBall
 have hb : ∀ y, ∃ b, y ∈ I' → b ∈ frontier (M y) := by
  intro y
  by_cases hy : y ∈ I'
  ·obtain ⟨b, hb⟩ := (hM y (IA y hy.1)).1.fc.nonempty
   exact ⟨b, fun _ => hb⟩
  ·exact ⟨0, fun h => (hy h).elim⟩
 choose b hb using hb
 let Γ : ℂ → Set ℂ := fun y => connectedComponentIn B (b y)
 have fB : ∀ y ∈ I', frontier (M y) ⊆ B := fun y hy => subset_biUnion_of_mem (u := fun y => frontier (M y)) hy
 have w6 : ∀ y ∈ I', frontier (M y) ⊆ Γ y := fun y hy =>
  (hM y (IA y hy.1)).1.fc.isPreconnected.subset_connectedComponentIn (hb y hy) (fB y hy)
 let K : ℂ → Set S2 := fun y => plane p '' closure (Γ y)
 have cK : ∀ y, IsClosed (K y) := fun y =>
  ((bB.subset (connectedComponentIn_subset B (b y))).isCompact_closure.image pc).isClosed
 have nK : ∀ y ∈ I', IsConnected (K y) := fun y hy =>
  (IsConnected.closure (s := Γ y) ⟨⟨b y, mem_connectedComponentIn (fB y hy (hb y hy))⟩,
   isPreconnected_connectedComponentIn⟩).image _ pc.continuousOn
 have xK : ∀ x ∈ Y \ A, ∀ y, plane p x ∈ (K y)ᶜ := by
  rintro x hx y ⟨z, hz, q⟩
  exact v8 x hx (closure_mono (connectedComponentIn_subset B (b y)) (pi q ▸ hz))
 let S : ℂ → Set S2 := fun x => connectedComponentIn (K (i x))ᶜ (plane p x)
 let V : ℂ → Set ℂ := fun x => plane p ⁻¹' S x
 have xV : ∀ x ∈ Y \ A, x ∈ V x := fun x hx => mem_connectedComponentIn (xK x hx (i x))
 have iA : ∀ x ∈ Y \ A, i x ∈ Y \ A := fun x hx => IA _ (hi x hx).1.1
 have SM : ∀ x ∈ Y \ A, S x ⊆ plane p '' M (i x) := by
  intro x hx
  have hN := (hM _ (iA x hx)).1
  rcases side (p := p) hN.op hN.bdd (isPreconnected_connectedComponentIn (F := (K (i x))ᶜ)
   (x := plane p x)) (fun z hz q => connectedComponentIn_subset _ _ q
    ⟨z, subset_closure (w6 _ (hi x hx).1 hz), rfl⟩) with s | s
  ·exact s
  ·exact (s (mem_connectedComponentIn (xK x hx (i x)))
    ⟨x, subset_closure (hi x hx).2, rfl⟩).elim
 have VM : ∀ x ∈ Y \ A, V x ⊆ M (i x) := by
  intro x hx z hz
  obtain ⟨z', h1, h2⟩ := SM x hx hz
  exact pi h2 ▸ h1
 have oS : ∀ x, IsOpen (S x) := fun x => (cK _).isOpen_compl.connectedComponentIn
 have oV : ∀ x, IsOpen (V x) := fun x => (oS x).preimage pc
 have w7 : ∀ x ∈ Y \ A, ∀ x' ∈ Y \ A, V x = V x' ∨ Disjoint (V x) (V x') := by
  intro x hx x' v2
  by_cases h : (Γ (i x) ∩ Γ (i x')).Nonempty
  ·obtain ⟨z, h1, h2⟩ := h
   have e1 : Γ (i x) = Γ (i x') := (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
   have e2 : K (i x) = K (i x') := by simp only [K, e1]
   by_cases r : (S x ∩ S x').Nonempty
   ·obtain ⟨w, r1, r2⟩ := r
    left
    have e3 : S x = S x' := by
     have r3 := connectedComponentIn_eq r1
     have r4 := connectedComponentIn_eq r2
     simp only [S]
     rw [r3, r4, e2]
    simp only [V, e3]
   ·right
    exact (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp r)).preimage _
  ·right
   have d1 : Disjoint (frontier (M (i x))) (frontier (M (i x'))) :=
    (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)).mono
     (w6 _ (hi x hx).1) (w6 _ (hi x' v2).1)
   have v7 : M (i x) = M (i x') → False := by
    intro e
    rw [e] at d1
    obtain ⟨z, hz⟩ := (hM _ (iA x' v2)).1.fc.nonempty
    exact d1.le_bot ⟨hz, hz⟩
   rcases nest (hM _ (iA x hx)).1 (hM _ (iA x' v2)).1 d1 with r | r | r
   ·exact (v7 (Subset.antisymm r ((hi x hx).1.2 _ (hi x' v2).1.1 r))).elim
   ·exact (v7 (Subset.antisymm ((hi x' v2).1.2 _ (hi x hx).1.1 r) r)).elim
   ·exact r.mono (VM x hx) (VM x' v2)
 have w10 : ∀ x ∈ Y \ A, IsCompact (Y ∩ V x) := by
  intro x hx
  have : Y ∩ V x = (Y ∩ M (i x)) ∩ closure (V x) := by
   apply Subset.antisymm
   ·exact fun z hz => ⟨⟨hz.1, VM x hx hz.2⟩, subset_closure hz.2⟩
   ·rintro z ⟨⟨h1, h2⟩, h3⟩
    have zA : z ∉ A := fun q => (AM _ (iA x hx)).le_bot ⟨q, h2⟩
    exact ⟨h1, zd16 (pc.closure_preimage_subset _ h3) (xK z ⟨h1, zA⟩ (i x))⟩
  rw [this]
  exact (zb26 cY (hM _ (iA x hx)).1).inter_right isClosed_closure
 have v10 : ∀ x ∈ Y \ A, Nonempty (ℂ ≃ₜ V x) := by
  intro x hx
  have pS : p ∉ S x := by
   intro q
   obtain ⟨z, _, hz⟩ := SM x hx q
   exact za19 p z hz
  have ne : plane p ⁻¹' S x ≠ univ := by
   intro q
   refine NormedSpace.unbounded_univ ℝ ℂ ((hM _ (iA x hx)).1.bdd.subset ?_)
   rw [← q]
   exact VM x hx
  obtain ⟨r⟩ := riemann pS (oS x)
   ⟨⟨_, mem_connectedComponentIn (xK x hx (i x))⟩, isPreconnected_connectedComponentIn⟩
   (Aux.zd1 (cK _) (nK _ (hi x hx).1) (xK x hx (i x))) ne
  obtain ⟨e, _⟩ := za11 pS
  exact ⟨Homeomorph.unitBall.trans (r.e.trans e.symm)⟩
 refine ⟨{W : Set ℂ // ∃ x ∈ Y \ A, W = V x}, Subtype.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·rintro ⟨_, x, hx, rfl⟩
  exact oV x
 ·rintro ⟨_, x, hx, rfl⟩
  exact (VM x hx).trans (hM _ (iA x hx)).2.2.2.2.1
 ·rintro ⟨_, x, hx, rfl⟩ ⟨_, x', v2, rfl⟩ ne
  rcases w7 x hx x' v2 with q | q
  ·exact (ne (Subtype.ext q)).elim
  ·exact q
 ·rintro ⟨_, x, hx, rfl⟩
  exact ((AM _ (iA x hx)).mono_right (VM x hx)).symm
 ·intro x hx
  exact mem_iUnion.mpr ⟨⟨V x, x, hx, rfl⟩, xV x hx⟩
 ·rintro ⟨_, x, hx, rfl⟩
  exact v10 x hx
 ·rintro ⟨_, x, hx, rfl⟩
  exact w10 x hx
 ·rintro ⟨_, x, hx, rfl⟩
  exact ⟨x, hx.1, xV x hx⟩
 ·rintro ⟨_, x, hx, rfl⟩
  exact ⟨i x, (iA x hx).1, (iA x hx).2, (VM x hx).trans (hM _ (iA x hx)).2.2.2.1⟩
 ·intro ε v5
  obtain ⟨η, v3, q4⟩ := sm ε v5
  have q9 : IsCompact (⋃ y ∈ {y | y ∈ I ∧ η ≤ infDist y A}, (Y ∩ M y)) :=
   (If η v3).isCompact_biUnion (fun y hy => zb26 cY (hM y (IA y hy.1)).1)
  obtain ⟨s, hs⟩ := q9.elim_finite_subcover
   (fun j : {W : Set ℂ // ∃ x ∈ Y \ A, W = V x} => j.1) (by
    rintro ⟨_, x, hx, rfl⟩
    exact oV x) (by
    intro x hx
    obtain ⟨y, hy, h1, h2⟩ := mem_iUnion₂.mp hx
    have xA : x ∈ Y \ A := ⟨h1, fun q => (AM y (IA y hy.1)).le_bot ⟨q, h2⟩⟩
    exact mem_iUnion.mpr ⟨⟨V x, x, xA, rfl⟩, xV x xA⟩)
  refine s.finite_toSet.subset ?_
  rintro ⟨_, x, hx, rfl⟩ hj
  have h1 : η ≤ infDist (i x) A := by
   by_contra q
   obtain ⟨h2, h3⟩ := q4 _ (iA x hx) (not_le.mp q)
   exact hj ⟨(diam_mono (VM x hx) (hM _ (iA x hx)).1.bdd).trans_lt h2, (VM x hx).trans h3⟩
  have h2 := hs (mem_biUnion (show i x ∈ {y | y ∈ I ∧ η ≤ infDist y A} from
   ⟨(hi x hx).1.1, h1⟩) ⟨hx.1, (hi x hx).2⟩)
  obtain ⟨⟨_, x', v2, rfl⟩, js, v9⟩ := mem_iUnion₂.mp h2
  rcases w7 x hx x' v2 with q | q
  ·have : (⟨V x, x, hx, rfl⟩ : {W : Set ℂ // ∃ x ∈ Y \ A, W = V x}) = ⟨V x', x', v2, rfl⟩ :=
    Subtype.ext q
   rw [this]
   exact js
  ·exact (q.le_bot ⟨xV x hx, v9⟩).elim
end OMA.S_mo_428998.Flat
end
section
namespace OMA.S_mo_428998.Disk
open Set Metric Topology Filter Aux
open scoped OnePoint Real unitInterval ComplexConjugate
lemma f1_S1 : Nonempty (S1 ≃ₜ T) := by
 have n (v : E2) : ‖Pair.zb8 v‖ = ‖v‖ := by
  have h1 := Complex.sq_norm (Pair.zb8 v)
  have h2 := zd20 v
  rw [Complex.normSq_apply] at h1
  change _ = v 0 * v 0 + v 1 * v 1 at h1
  have : ‖Pair.zb8 v‖ ^ 2 = ‖v‖ ^ 2 := by rw [h1, h2]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
 exact ⟨Pair.zb8.subtype (fun v => by
  rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, n])⟩
lemma f1_lc : LocallyConnectedSpace S1 := by
 have : Fact (Module.finrank ℝ E2 = 1 + 1) := ⟨by simp [E2]⟩
 exact ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin 1)) (M := S1)
lemma f1_neg {a z : ℂ} (ha : a ∈ T) (hz : z ∈ T) (ne : z ≠ a) :
  -z / a ∈ Complex.slitPlane ∧ z = -a * Complex.exp (Complex.arg (-z / a) * Complex.I) := by
 have a0 : a ≠ 0 := ne_of_mem_sphere ha one_ne_zero
 rw [mem_sphere_zero_iff_norm] at ha hz
 have n1 : ‖-z / a‖ = 1 := by rw [norm_div, norm_neg, ha, hz, div_one]
 have e1 := Complex.norm_mul_exp_arg_mul_I (-z / a)
 rw [n1, Complex.ofReal_one, one_mul] at e1
 constructor
 ·rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun h => ne ?_, fun h => by rw [h, norm_zero] at n1; exact zero_ne_one n1⟩
  rw [h, Complex.exp_pi_mul_I, eq_div_iff a0] at e1
  linear_combination e1
 ·rw [e1]; field_simp
lemma zc31 {a : ℂ} (ha : a ∈ T) : IsPreconnected (T \ {a}) := by
 have a0 : a ≠ 0 := ne_of_mem_sphere ha one_ne_zero
 have : T \ {a} = (fun θ : ℝ => -a * Complex.exp (θ * Complex.I)) '' Ioo (-π) π := by
  ext z
  constructor
  ·rintro ⟨hz,ne⟩
   obtain ⟨h1,h2⟩ := f1_neg ha hz ne
   exact ⟨_, ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
    (Complex.mem_slitPlane_iff_arg.mp h1).1⟩, h2.symm⟩
  ·rintro ⟨θ,v2,rfl⟩
   constructor
   ·rw [mem_sphere_zero_iff_norm] at ha ⊢
    rw [norm_mul, norm_neg, ha, Complex.norm_exp_ofReal_mul_I, one_mul]
   ·intro h
    have h1 : Complex.exp (θ * Complex.I) = -1 := by
     apply mul_left_cancel₀ (neg_ne_zero.mpr a0)
     rw [show -a * Complex.exp (θ * Complex.I) = a from h]; ring
    have h2 := Complex.arg_exp_mul_I θ
    rw [h1, Complex.arg_neg_one, toIocMod_eq_self (hp := Real.two_pi_pos)|>.mpr
     ⟨v2.1, by linarith [v2.2]⟩] at h2
    exact v2.2.ne h2.symm
 rw [this]
 exact isPreconnected_Ioo.image _ (by fun_prop)
lemma f1_conn : IsPreconnected T := isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1
lemma f1_full {g : ℂ → ℂ} (cg : ContinuousOn g T) (mg : MapsTo g T T) (ig : InjOn g T) :
  SurjOn g T T := by
 intro a ha
 by_contra hn
 have ne : ∀ z ∈ T, g z ≠ a := fun z hz h => hn ⟨z,hz,h⟩
 let φ : ℂ → ℝ := fun z => Complex.arg (-g z / a)
 have v2 : ContinuousOn φ T := fun z hz =>
  (Complex.continuousAt_arg (f1_neg ha (mg hz) (ne z hz)).1).comp_continuousWithinAt
   (f := fun z => -g z / a) ((cg z hz).neg.div_const a)
 have mn : MapsTo (fun z : ℂ => -z) T T := fun z hz => by
  rw [mem_sphere_zero_iff_norm] at hz ⊢; rwa [norm_neg]
 have v3 : ContinuousOn (fun z => φ z - φ (-z)) T :=
  v2.sub (v2.comp continuous_neg.continuousOn mn)
 have o1 : (1:ℂ) ∈ T := by simp
 obtain ⟨z,hz,h0⟩ : ∃ z ∈ T, φ z - φ (-z) = 0 := by
  rcases le_total (φ 1 - φ (-1)) 0 with h | h
  ·exact f1_conn.intermediate_value o1 (mn o1) v3 ⟨h, by simp only [neg_neg]; linarith⟩
  ·exact f1_conn.intermediate_value (mn o1) o1 v3 ⟨by simp only [neg_neg]; linarith, h⟩
 have h1 : g z = g (-z) := by
  rw [(f1_neg ha (mg hz) (ne z hz)).2, (f1_neg ha (mg (mn hz)) (ne _ (mn hz))).2]
  have : φ z = φ (-z) := by linarith
  simp only [φ] at this
  rw [this]
 have h2 := ig hz (mn hz) h1
 have h3 : z = 0 := self_eq_neg.mp h2
 exact ne_of_mem_sphere hz one_ne_zero h3
lemma zg20 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : Logs Y)
  {r : Y → X} {s : X → Y} (cr : Continuous r) (cs : Continuous s) (rs : ∀ x, r (s x) = x) :
  Logs X := by
 intro f c n
 obtain ⟨g,d,m⟩ := h (f ∘ r) (c.comp cr) (fun x => n _)
 exact ⟨g ∘ s, d.comp cs, fun x => by simp [m, rs]⟩
lemma f1_CD : Logs CD := by
 have m (z : ℂ) : ((max 1 ‖z‖)⁻¹ : ℝ) • z ∈ CD := by
  have h : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
   inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _
 refine zg20 (zb3 (X := ℂ)) (r := fun z => ⟨_,m z⟩) (s := Subtype.val)
  (Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀
   (fun z => (lt_max_of_lt_left one_pos).ne')).smul continuous_id) _) continuous_subtype_val ?_
 intro x
 apply Subtype.ext
 have := mem_closedBall_zero_iff.mp x.2
 simp [max_eq_left this]
lemma f1_half {k : ℝ} (hk : k ^ 2 = 1) : ∃ r : ℝ → {z : T | 0 ≤ k * z.1.im},
  Continuous r ∧ ∀ z, r z.1.1.re = z := by
 let u : ℝ → ℝ := fun t => max (-1) (min 1 t)
 have cu : Continuous u := continuous_const.max (continuous_const.min continuous_id)
 have u1 (t : ℝ) : 0 ≤ 1 - u t ^ 2 := by
  have h1 : -1 ≤ u t := le_max_left _ _
  have h2 : u t ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  nlinarith
 let q : ℝ → ℂ := fun t => ⟨u t, k * √(1 - u t ^ 2)⟩
 have cq : Continuous q := by
  have : q = fun t => ((u t : ℝ) : ℂ) + ((k * √(1 - u t ^ 2) : ℝ) : ℂ) * Complex.I := by
   funext t; apply Complex.ext <;> simp [q]
  rw [this]; fun_prop
 have mq (t : ℝ) : q t ∈ T := by
  rw [mem_sphere_zero_iff_norm]
  have h1 := Complex.sq_norm (q t)
  rw [Complex.normSq_apply] at h1
  have h2 := Real.sq_sqrt (u1 t)
  have : ‖q t‖ ^ 2 = 1 := by
   rw [h1]; change u t * u t + k * √(1 - u t ^ 2) * (k * √(1 - u t ^ 2)) = 1
   linear_combination k^2 * h2 + (1 - u t ^ 2) * hk
  nlinarith [norm_nonneg (q t)]
 have ms (t : ℝ) : (⟨q t, mq t⟩ : T) ∈ {z : T | 0 ≤ k * z.1.im} := by
  change 0 ≤ k * (k * √(1 - u t ^ 2))
  have := Real.sqrt_nonneg (1 - u t ^ 2)
  nlinarith
 refine ⟨fun t => ⟨⟨q t, mq t⟩, ms t⟩, (cq.subtype_mk mq).subtype_mk ms, ?_⟩
 ·rintro ⟨⟨z,hz⟩,hs⟩
  apply Subtype.ext; apply Subtype.ext
  change q z.re = z
  rw [mem_sphere_zero_iff_norm] at hz
  have h1 := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h1
  have e1 : u z.re = z.re := by
   have a1 : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
   have a2 : -1 ≤ z.re := by nlinarith [sq_nonneg z.im]
   simp only [u]; rw [min_eq_right a1, max_eq_right a2]
  apply Complex.ext
  ·exact e1
  ·change k * √(1 - u z.re ^ 2) = z.im
   have v2 : 0 ≤ k * z.im := hs
   rw [e1, show 1 - z.re ^ 2 = (k * z.im) ^ 2 by
    linear_combination h1 - z.im^2 * hk, Real.sqrt_sq v2]
   linear_combination z.im * hk
lemma f2_on {X : Type*} [TopologicalSpace X] {O : Set X} (h : Logs O) {f : X → ℂ}
  (cf : ContinuousOn f O) (n : ∀ x ∈ O, f x ≠ 0) :
  ∃ g : X → ℂ, ContinuousOn g O ∧ ∀ x ∈ O, Complex.exp (g x) = f x := by
 classical
 obtain ⟨g,cg,eg⟩ := h (fun x => f x) (continuousOn_iff_continuous_domRestrict.mp cf)
  (fun x => n x x.2)
 let G : X → ℂ := fun x => if h : x ∈ O then g ⟨x,h⟩ else 0
 have hG (x : O) : G x = g x := by simp only [G]; rw [dif_pos x.2]
 refine ⟨G, ?_, fun x hx => by rw [hG ⟨x,hx⟩]; exact eg ⟨x,hx⟩⟩
 rw [continuousOn_iff_continuous_domRestrict]
 convert cg using 1
 exact funext hG
lemma zd31 {x : ℂ} {g : ℂ → ℂ} (cg : ContinuousOn g {x}ᶜ)
  (eg : ∀ z ∈ ({x}ᶜ : Set ℂ), Complex.exp (g z) = z - x) : False := by
 have m (t : ℝ) : x + Complex.exp (t * Complex.I) ∈ ({x}ᶜ : Set ℂ) := by
  intro h
  exact Complex.exp_ne_zero (t * Complex.I) (add_eq_left.mp h)
 have h := zb17 (X := ℝ) (A := univ) isPreconnected_univ
  (f := fun t => g (x + Complex.exp (t * Complex.I))) (g := fun t => t * Complex.I)
  (cg.comp (by fun_prop) (fun t _ => m t)) (by fun_prop)
  (fun t _ => by rw [eg _ (m t)]; ring) (mem_univ 0) (mem_univ (2*π))
 have e : Complex.exp (((2*π : ℝ) : ℂ) * Complex.I) = Complex.exp (((0:ℝ):ℂ) * Complex.I) := by
  push_cast
  rw [Complex.exp_two_pi_mul_I, zero_mul, Complex.exp_zero]
 beta_reduce at h
 rw [e] at h
 have h2 : ((2*π : ℝ) : ℂ) * Complex.I = 0 := by
  have h3 : ((0:ℝ):ℂ) * Complex.I = 0 := by simp
  linear_combination h + h3
 have := Real.pi_ne_zero
 simp [Complex.I_ne_zero] at h2
lemma f2_glue {O1 O2 : Set ℂ} {x : ℂ} (o1 : IsOpen O1) (o2 : IsOpen O2) (l1 : Logs O1)
  (l2 : Logs O2) (c : IsPreconnected (O1 ∩ O2)) (u : O1 ∪ O2 = {x}ᶜ) : False := by
 classical
 have n1 : ∀ z ∈ O1, z - x ≠ 0 := fun z hz h => (u.le (Or.inl hz)) (sub_eq_zero.mp h)
 have n2 : ∀ z ∈ O2, z - x ≠ 0 := fun z hz h => (u.le (Or.inr hz)) (sub_eq_zero.mp h)
 obtain ⟨g1,c1,e1⟩ := f2_on l1 (f := fun z => z - x) (by fun_prop) n1
 obtain ⟨g2,c2,e2⟩ := f2_on l2 (f := fun z => z - x) (by fun_prop) n2
 obtain ⟨d,hd,ed⟩ : ∃ d : ℂ, Complex.exp d = 1 ∧ ∀ z ∈ O1 ∩ O2, g1 z = g2 z + d := by
  rcases (O1 ∩ O2).eq_empty_or_nonempty with h | ⟨z0,h0⟩
  ·exact ⟨0, Complex.exp_zero, fun z hz => (h.le hz).elim⟩
  ·refine ⟨g1 z0 - g2 z0, ?_, fun z hz => ?_⟩
   ·rw [Complex.exp_sub, e1 z0 h0.1, e2 z0 h0.2, div_self (n1 z0 h0.1)]
   ·have := zb17 c (c1.mono inter_subset_left) (c2.mono inter_subset_right)
     (fun z hz => by rw [e1 z hz.1, e2 z hz.2]) hz h0
    linear_combination this
 let G : ℂ → ℂ := fun z => if z ∈ O1 then g1 z else g2 z + d
 have G1 : ∀ z ∈ O1, G z = g1 z := fun z hz => if_pos hz
 have G2 : ∀ z ∈ O2, G z = g2 z + d := fun z hz => by
  by_cases h : z ∈ O1
  ·rw [G1 z h]; exact ed z ⟨h,hz⟩
  ·exact if_neg h
 refine zd31 (x := x) (g := G) (fun z hz => ?_) (fun z hz => ?_)
 ·rcases u.ge hz with h | h
  ·exact ((c1.continuousAt (o1.mem_nhds h)).congr
    (eventually_of_mem (o1.mem_nhds h) (fun y hy => (G1 y hy).symm))).continuousWithinAt
  ·exact (((c2.continuousAt (o2.mem_nhds h)).add continuousAt_const).congr
    (eventually_of_mem (o2.mem_nhds h) (fun y hy => (G2 y hy).symm))).continuousWithinAt
 ·rcases u.ge hz with h | h
  ·rw [G1 z h, e1 z h]
  ·rw [G2 z h, Complex.exp_add, hd, mul_one, e2 z h]
lemma f2_sep {K : Set S2} {γ : T → S2} (v2 : IsEmbedding γ) (w3 : range γ = K) :
  ¬ IsPreconnected Kᶜ := by
 intro pc
 let A : ℝ → Set S2 := fun k => γ '' {z | 0 ≤ k * z.1.im}
 let y : S2 := γ ⟨1, by simp⟩
 let x : S2 := γ ⟨-1, by simp⟩
 have yA (k : ℝ) : y ∈ A k := ⟨_, by simp, rfl⟩
 have xy : x ≠ y := fun h => by
  have h1 : (-1:ℂ) = 1 := congrArg Subtype.val (v2.injective h)
  norm_num at h1
 have key (k : ℝ) (hk : k ^ 2 = 1) : IsClosed (A k) ∧ Logs (plane y ⁻¹' (A k)ᶜ) := by
  obtain ⟨r,cr,hr⟩ := f1_half hk
  have rs : Function.Surjective r := fun z => ⟨_,hr z⟩
  have c0 : IsClosed {z : T | 0 ≤ k * z.1.im} := isClosed_le continuous_const
   (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val))
  have cA : IsClosed (A k) := (c0.isCompact.image v2.continuous).isClosed
  have lA : Logs (A k) := (zg20 (zb3 (X := ℝ)) cr
   (s := fun z => z.1.1.re) (by fun_prop) hr).transfer (v2.homeomorphImage _)
  have q4 : IsConnected (A k) := by
   have h1 : IsConnected (range fun t => (r t).1) := isConnected_range (by fun_prop)
   have h2 : range (fun t => (r t).1) = {z : T | 0 ≤ k * z.1.im} := by
    ext z
    exact ⟨by rintro ⟨t,rfl⟩; exact (r t).2, fun hz => ⟨_, congrArg Subtype.val (hr ⟨z,hz⟩)⟩⟩
   rw [h2] at h1
   exact h1.image _ v2.continuous.continuousOn
  have ne : (A k)ᶜ.Nonempty := by
   have m : (((-k : ℝ) : ℂ) * Complex.I) ∈ T := by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
     norm_neg, Real.norm_eq_abs]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp (by rw [sq_abs, hk])
   refine ⟨γ ⟨_,m⟩, ?_⟩
   rintro ⟨z,hz,ez⟩
   have := v2.injective ez
   subst this
   have h1 : 0 ≤ k * (((-k : ℝ) : ℂ) * Complex.I).im := hz
   simp at h1
   nlinarith
  have lc : Logs ((A k)ᶜ : Set S2) := ze19 cA.isOpen_compl ⟨ne, Flat.borsuk cA lA⟩
   (by rwa [compl_compl])
  obtain ⟨e,_⟩ := za11 (p := y) (U := (A k)ᶜ) (fun h => h (yA k))
  exact ⟨cA, lc.transfer e.symm⟩
 obtain ⟨c1,l1⟩ := key 1 (by norm_num)
 obtain ⟨c2,l2⟩ := key (-1) (by norm_num)
 obtain ⟨x0,v3⟩ : x ∈ range (plane y) := by rw [za7]; exact xy
 have AK (k : ℝ) : A k ⊆ K := by rw [← w3]; exact image_subset_range _ _
 have KA : K ⊆ A 1 ∪ A (-1) := by
  rw [← w3]
  rintro _ ⟨z,rfl⟩
  rcases le_total 0 z.1.im with h | h
  ·exact Or.inl ⟨z, by simpa using h, rfl⟩
  ·exact Or.inr ⟨z, by simpa using h, rfl⟩
 have AA : A 1 ∩ A (-1) ⊆ {x,y} := by
  rintro _ ⟨⟨z,hz,rfl⟩,⟨w,hw,ew⟩⟩
  have := v2.injective ew
  subst this
  have h0 : w.1.im = 0 := by
   have h1 : 0 ≤ 1 * w.1.im := hz
   have h2 : 0 ≤ -1 * w.1.im := hw
   linarith
  have h1 := Complex.sq_norm w.1
  rw [mem_sphere_zero_iff_norm.mp w.2, Complex.normSq_apply, h0] at h1
  have h2 : (w.1.re - 1) * (w.1.re + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h | h
  ·right
   exact congrArg γ (Subtype.ext (Complex.ext (by simp; linarith) (by simpa using h0)))
  ·left
   exact congrArg γ (Subtype.ext (Complex.ext (by simp; linarith) (by simpa using h0)))
 have xA (k : ℝ) : x ∈ A k := ⟨_, by simp, rfl⟩
 refine f2_glue (O1 := plane y ⁻¹' (A 1)ᶜ) (O2 := plane y ⁻¹' (A (-1))ᶜ) (x := x0)
  (c1.isOpen_compl.preimage (zg1 y).continuous)
  (c2.isOpen_compl.preimage (zg1 y).continuous) l1 l2 ?_ ?_
 ·rw [← preimage_inter, ← compl_union, Subset.antisymm (union_subset (AK _) (AK _)) KA]
  apply (zg1 y).isEmbedding.isInducing.isPreconnected_image.mp
  rw [za15 (U := Kᶜ) (fun h => h (AK 1 (yA 1)))]
  exact pc
 ·ext z
  constructor
  ·rintro (h | h) (rfl : z = x0)
   ·exact h (v3 ▸ xA _)
   ·exact h (v3 ▸ xA _)
  ·intro hz
   by_contra hn
   simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hn
   rcases AA hn with h | h
   ·exact hz ((zg1 y).injective (h.trans v3.symm))
   ·have : plane y z ∈ ({y}ᶜ : Set S2) := za7 y ▸ mem_range_self z
    exact this h
lemma f3_arc {a b : ℂ} (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b) : ∃ z ∈ T, z ∈ lside a b := by
 have n (w : ℂ) (hw : w ∈ T) : w.re^2 + w.im^2 = 1 := by
  have := Complex.sq_norm w
  rw [mem_sphere_zero_iff_norm.mp hw, Complex.normSq_apply] at this
  nlinarith
 have na := n a ha
 have nb := n b hb
 let m : ℝ := ‖b - a‖
 have m0 : 0 < m := norm_pos_iff.mpr (sub_ne_zero.mpr ab.symm)
 have m2 : m ^ 2 = (b.re-a.re)^2 + (b.im-a.im)^2 := by
  have := Complex.sq_norm (b - a)
  rw [Complex.normSq_apply] at this
  simp only [Complex.sub_re, Complex.sub_im] at this
  change ‖b - a‖ ^ 2 = _
  rw [this]; ring
 refine ⟨Complex.I * (b - a) * ((m⁻¹ : ℝ) : ℂ), ?_, ?_⟩
 ·rw [mem_sphere_zero_iff_norm, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
   Real.norm_of_nonneg (inv_nonneg.mpr m0.le)]
  exact mul_inv_cancel₀ m0.ne'
 ·have e : ((Complex.I * (b - a) * ((m⁻¹ : ℝ) : ℂ) - a) * conj (b - a)).im =
    m - (a.im * b.re - a.re * b.im) := by
   have h' : m^2 * m⁻¹ = m := by field_simp
   simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
   linear_combination h' - m⁻¹ * m2
  refine lt_of_lt_of_eq (b := m - (a.im * b.re - a.re * b.im)) ?_ e.symm
  have c1 : a.re*b.re + a.im*b.im < 1 := by nlinarith [sq_pos_of_pos m0]
  have : (a.im * b.re - a.re * b.im)^2 < m^2 := by
   have h1 : (a.im * b.re - a.re * b.im)^2 = 1 - (a.re*b.re + a.im*b.im)^2 := by
    linear_combination (b.re^2+b.im^2) * na + nb
   have h2 : m^2 = 2 - 2 * (a.re*b.re + a.im*b.im) := by rw [m2]; linear_combination na + nb
   rw [h1, h2]
   nlinarith [sq_pos_of_pos (sub_pos.mpr c1)]
  linarith [lt_of_pow_lt_pow_left₀ 2 m0.le this]
lemma f3_open (a b : ℂ) : IsOpen {θ : ℝ | Complex.exp (θ * Complex.I) ∈ lside a b} := by
 have : IsOpen (lside a b) := isOpen_lt continuous_const (Complex.continuous_im.comp
  ((continuous_id.sub continuous_const).mul continuous_const))
 exact this.preimage (by fun_prop)
lemma f3_ang {a b : ℂ} (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b) :
  ∃ θ ∈ Ioo (0:ℝ) (2*π), Complex.exp (θ * Complex.I) ∈ lside a b := by
 obtain ⟨z,hz,hl⟩ := f3_arc ha hb ab
 have e1 := Complex.norm_mul_exp_arg_mul_I z
 rw [mem_sphere_zero_iff_norm.mp hz, Complex.ofReal_one, one_mul] at e1
 have hp := Real.pi_pos
 rcases lt_trichotomy (Complex.arg z) 0 with h | h | h
 ·refine ⟨Complex.arg z + 2*π, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
  have : Complex.exp (((Complex.arg z + 2*π : ℝ) : ℂ) * Complex.I) = z := by
   push_cast
   rw [add_mul, Complex.exp_add, e1, Complex.exp_two_pi_mul_I, mul_one]
  rw [this]; exact hl
 ·have h0 : (0:ℝ) ∈ {θ : ℝ | Complex.exp (θ * Complex.I) ∈ lside a b} := by
   change Complex.exp (((0:ℝ):ℂ) * Complex.I) ∈ lside a b
   rw [← h, e1]; exact hl
  obtain ⟨ε,v2,H⟩ := Metric.isOpen_iff.mp (f3_open a b) 0 h0
  refine ⟨min (ε/2) 1, ⟨by positivity, (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])⟩, H ?_⟩
  rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]
  exact (min_le_left _ _).trans_lt (by linarith)
 ·exact ⟨Complex.arg z, ⟨h, by linarith [Complex.arg_le_pi z]⟩, by rw [e1]; exact hl⟩
lemma zc26 {p : S2} {U : Set S2} (R : Param U p) (hp : p ∉ closure U) {E : ℂ → S2}
  (cE : ContinuousOn E CD) (hE : ∀ z : D, E z = (R.e z).1) {a b : ℂ} (ha : a ∈ T) (hb : b ∈ T)
  (ab : a ≠ b) {x : S2} (h : ∀ z ∈ T, z ∈ lside a b → E z = x) : False := by
 have tT (θ : ℝ) : Complex.exp (θ * Complex.I) ∈ T := by
  rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
 have rD (θ : ℝ) : ∀ r ∈ Ioo (0:ℝ) 1, (r:ℂ) * Complex.exp (θ * Complex.I) ∈ D := by
  intro r hr
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
   Real.norm_of_nonneg hr.1.le]
  exact hr.2
 have lt (θ : ℝ) : Tendsto (fun r : ℝ => E ((r:ℂ) * Complex.exp (θ * Complex.I))) (𝓝[<] 1)
   (𝓝 (E (Complex.exp (θ * Complex.I)))) := by
  have h1 := cE _ (sphere_subset_closedBall (tT θ))
  refine h1.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  ·have : Continuous fun r : ℝ => (r:ℂ) * Complex.exp (θ * Complex.I) := by fun_prop
   have h2 := this.tendsto 1
   rw [Complex.ofReal_one, one_mul] at h2
   exact h2.mono_left nhdsWithin_le_nhds
  ·filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
   exact ball_subset_closedBall (rD θ r hr)
 obtain ⟨v2,h0,l0⟩ := f3_ang ha hb ab
 have xU : x ∈ closure U := by
  rw [← h _ (tT v2) l0]
  refine mem_closure_of_tendsto (lt v2) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  rw [hE ⟨_,rD v2 r hr⟩]; exact (R.e _).2
 obtain ⟨c,rfl⟩ : x ∈ range (plane p) := by
  rw [za7]; rintro rfl; exact hp xU
 obtain ⟨M,hM⟩ := zb15 hp
 have fc := ModHardy.zg13 (f := R.f) (M := M) (c := c)
  (E := Ioo 0 (2*π) ∩ {θ : ℝ | Complex.exp (θ * Complex.I) ∈ lside a b}) R.diff
  (fun z hz => hM _ (by rw [← R.eq ⟨z,hz⟩]; exact (R.e _).2)) inter_subset_left
  ((isOpen_Ioo.inter (f3_open a b)).measure_pos _ ⟨v2,h0,l0⟩)
  (fun θ v3 => by
   refine (zg1 p).isEmbedding.tendsto_nhds_iff.mpr ?_
   have h1 := lt θ
   rw [h _ (tT θ) v3.2] at h1
   refine h1.congr' ?_
   filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
   exact (hE ⟨_,rD θ r hr⟩).trans (R.eq ⟨_,rD θ r hr⟩))
 have d0 : (0:ℂ) ∈ D := mem_ball_self one_pos
 have d1 : (1/2:ℂ) ∈ D := by rw [mem_ball_zero_iff]; norm_num
 have := R.inj d0 d1 ((fc _ d0).trans (fc _ d1).symm)
 norm_num at this
lemma za29 {q : T → T} (cq : Continuous q) (iq : Function.Injective q)
  (sq : Function.Surjective q) : ∃ ρ : ℂ → ℂ, Continuous ρ ∧ Function.Injective ρ ∧
   Function.Surjective ρ ∧ (∀ z, ‖ρ z‖ = ‖z‖) ∧ ∀ z : T, ρ z = q z := by
 classical
 let s : ℂ → ℂ := fun z => if h : z ∈ T then q ⟨z,h⟩ else 0
 have hs (z : T) : s z = q z := by simp only [s]; rw [dif_pos z.2]
 have cs : ContinuousOn s T := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert continuous_subtype_val.comp cq using 1
  exact funext hs
 let u : ℂ → ℂ := fun z => ((‖z‖⁻¹ : ℝ) : ℂ) * z
 have uT : ∀ z ≠ 0, u z ∈ T := fun z hz => by
  rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
 have uz : ∀ z ≠ 0, z = ((‖z‖ : ℝ) : ℂ) * u z := fun z hz => by
  have : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  simp only [u]; push_cast; field_simp
 let ρ : ℂ → ℂ := fun z => ((‖z‖ : ℝ) : ℂ) * s (u z)
 have v3 (z : ℂ) : ‖ρ z‖ = ‖z‖ := by
  by_cases hz : z = 0
  ·simp [ρ, hz]
  ·simp only [ρ]
   rw [norm_mul, Complex.norm_real, norm_norm, hs ⟨_,uT z hz⟩,
    mem_sphere_zero_iff_norm.mp (q _).2, mul_one]
 have v2 (r : ℝ) (hr : 0 < r) (v : T) : ρ ((r:ℂ) * v) = (r:ℂ) * q v := by
  have n1 : ‖(r:ℂ) * v‖ = r := by
   rw [norm_mul, Complex.norm_real, mem_sphere_zero_iff_norm.mp v.2, mul_one,
    Real.norm_of_nonneg hr.le]
  have n2 : u ((r:ℂ) * v) = v := by
   have : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
   simp only [u]; rw [n1]; push_cast; field_simp
  simp only [ρ]; rw [n1, n2, hs]
 refine ⟨ρ, ?_, ?_, ?_, v3, ?_⟩
 ·rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  ·subst hz
   have h0 : ρ 0 = 0 := by rw [← norm_eq_zero, v3, norm_zero]
   rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
   simp only [v3]
   simpa using (continuous_norm (E := ℂ)).tendsto 0
  ·have h1 : ContinuousAt u z := by
    refine ContinuousAt.mul ?_ continuousAt_id
    exact Complex.continuous_ofReal.continuousAt.comp
     (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz))
   have h2 : ContinuousAt (fun z => s (u z)) z := by
    have h3 : Tendsto u (𝓝 z) (𝓝[T] (u z)) := tendsto_nhdsWithin_iff.mpr ⟨h1, by
     filter_upwards [isOpen_ne.mem_nhds hz] with w hw using uT w hw⟩
    exact (cs _ (uT z hz)).tendsto.comp h3
   exact ContinuousAt.mul (by fun_prop) h2
 ·intro z w h
  have hn : ‖z‖ = ‖w‖ := by rw [← v3, h, v3]
  by_cases hz : z = 0
  ·subst hz; exact (norm_eq_zero.mp (hn.symm.trans norm_zero)).symm
  ·have hw : w ≠ 0 := fun h0 => hz (norm_eq_zero.mp (hn.trans (by rw [h0, norm_zero])))
   have r0 : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
   simp only [ρ] at h
   rw [hn, hs ⟨_,uT z hz⟩, hs ⟨_,uT w hw⟩] at h
   have := congrArg Subtype.val (iq (Subtype.ext (mul_left_cancel₀ r0 h)))
   change u z = u w at this
   rw [uz z hz, uz w hw, this, hn]
 ·intro z
  by_cases hz : z = 0
  ·exact ⟨0, by rw [hz, ← norm_eq_zero, v3, norm_zero]⟩
  ·obtain ⟨v,hv⟩ := sq ⟨_,uT z hz⟩
   exact ⟨_, by rw [v2 _ (norm_pos_iff.mpr hz) v, hv]; exact (uz z hz).symm⟩
 ·intro z
  have := v2 1 one_pos z
  simpa using this
lemma ze31 {E1 E2 : ℂ → S2} (c1 : ContinuousOn E1 CD) (c2 : ContinuousOn E2 CD)
  (i1 : InjOn E1 CD) (i2 : InjOn E2 CD) (h : E1 '' T = E2 '' T) :
  ∃ E : ℂ → S2, ContinuousOn E CD ∧ InjOn E CD ∧ E '' D = E2 '' D ∧ ∀ z ∈ T, E z = E1 z := by
 have TC : T ⊆ CD := sphere_subset_closedBall
 have ex (z : T) : ∃ w : T, E2 w = E1 z := by
  obtain ⟨w,hw,e⟩ := h.le ⟨z.1,z.2,rfl⟩
  exact ⟨⟨w,hw⟩,e⟩
 choose q hq using ex
 have v4 : Continuous (fun w : T => E2 w) := c2.comp_continuous continuous_subtype_val
  (fun w => TC w.2)
 have v3 : IsClosedEmbedding (fun w : T => E2 w) := v4.isClosedEmbedding
  (fun x y e => Subtype.ext (i2 (TC x.2) (TC y.2) e))
 have cq : Continuous q := by
  rw [v3.isEmbedding.continuous_iff]
  convert c1.comp_continuous continuous_subtype_val (fun w : T => TC w.2) using 1
  exact funext hq
 have iq : Function.Injective q := fun x y e => Subtype.ext (i1 (TC x.2) (TC y.2) (by
  rw [← hq x, ← hq y, e]))
 have sq : Function.Surjective q := fun w => by
  obtain ⟨z,hz,e⟩ := h.ge ⟨w.1,w.2,rfl⟩
  exact ⟨⟨z,hz⟩, Subtype.ext (i2 (TC (q _).2) (TC w.2) ((hq ⟨z,hz⟩).trans e))⟩
 obtain ⟨ρ,w4,q4,w3,v2,q5⟩ := za29 cq iq sq
 have mC : MapsTo ρ CD CD := fun z hz => by
  rw [mem_closedBall_zero_iff] at hz ⊢; rwa [v2]
 refine ⟨E2 ∘ ρ, c2.comp w4.continuousOn mC, i2.comp q4.injOn mC, ?_, fun z hz => ?_⟩
 ·rw [image_comp]
  congr 1
  ext z
  constructor
  ·rintro ⟨w,hw,rfl⟩; rw [mem_ball_zero_iff] at hw ⊢; rwa [v2]
  ·intro hz
   obtain ⟨w,rfl⟩ := w3 z
   exact ⟨w, by rw [mem_ball_zero_iff] at hz ⊢; rwa [v2] at hz, rfl⟩
 ·change E2 (ρ z) = _
  rw [q5 ⟨z,hz⟩, hq]
lemma f5_glue {K U1 U2 : Set S2} {E1 E2 : ℂ → S2} (c1 : ContinuousOn E1 CD)
  (c2 : ContinuousOn E2 CD) (i1 : InjOn E1 CD) (i2 : InjOn E2 CD) (d1 : E1 '' D = U1)
  (d2 : E2 '' D = U2) (t1 : E1 '' T = K) (t2 : E2 '' T = K) (k1 : Disjoint K U1)
  (k2 : Disjoint K U2) (u : Disjoint U1 U2) (w6 : ∀ x, x ∈ K ∨ x ∈ U1 ∨ x ∈ U2) :
  ∃ Φ : S2 ≃ₜ S2, ∀ z ∈ K, Φ z ∈ equator := by
 classical
 obtain ⟨E,cE,iE,dE,tE⟩ := ze31 c1 c2 i1 i2 (t1.trans t2.symm)
 rw [d2] at dE
 let v2 : S2 → ℂ := fun x => ⟨x.1 0, x.1 1⟩
 have co (i : Fin 3) : Continuous fun x : S2 => x.1 i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
 have q5 : Continuous v2 := by
  have : v2 = fun x => ((x.1 0 : ℝ) : ℂ) + ((x.1 1 : ℝ) : ℂ) * Complex.I := by
   funext x; apply Complex.ext <;> simp [v2]
  rw [this]
  exact (Complex.continuous_ofReal.comp (co 0)).add
   ((Complex.continuous_ofReal.comp (co 1)).mul continuous_const)
 have v4 (x : S2) : ‖v2 x‖ ^ 2 + x.1 2 ^ 2 = 1 := by
  have h1 := za3 x.1
  rw [norm_S2] at h1
  rw [Complex.sq_norm, Complex.normSq_apply]
  change x.1 0 * x.1 0 + x.1 1 * x.1 1 + x.1 2 ^ 2 = 1
  linarith
 have v3 (x : S2) : v2 x ∈ CD := by
  rw [mem_closedBall_zero_iff]
  nlinarith [v4 x, sq_nonneg (x.1 2), norm_nonneg (v2 x)]
 have v5 (x : S2) (h : x.1 2 ≠ 0) : v2 x ∈ D := by
  rw [mem_ball_zero_iff]
  have := sq_pos_of_ne_zero h
  nlinarith [v4 x, norm_nonneg (v2 x)]
 have w5 (x : S2) (h : x.1 2 = 0) : v2 x ∈ T := by
  rw [mem_sphere_zero_iff_norm]
  have := v4 x
  rw [h] at this
  nlinarith [norm_nonneg (v2 x)]
 have q4 (x y : S2) (h : v2 x = v2 y) (h2 : x.1 2 = y.1 2) : x = y := by
  have a0 : x.1 0 = y.1 0 := congrArg Complex.re h
  have a1 : x.1 1 = y.1 1 := congrArg Complex.im h
  apply Subtype.ext; ext i; fin_cases i
  ·exact a0
  ·exact a1
  ·exact h2
 have q6 (x y : S2) (h : v2 x = v2 y) : x.1 2 ^ 2 = y.1 2 ^ 2 := by
  have h1 := v4 x
  have h2 := v4 y
  rw [h] at h1; linarith
 have w3 (z : ℂ) (hz : z ∈ CD) (k : ℝ) (hk : k ^ 2 = 1) :
   ∃ x : S2, v2 x = z ∧ x.1 2 = k * √(1 - ‖z‖^2) := by
  rw [mem_closedBall_zero_iff] at hz
  have h1 : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  refine ⟨⟨mkE3 z.re z.im (k * √(1 - ‖z‖^2)), ?_⟩, rfl, rfl⟩
  rw [ze1]
  have h2 := za3 (mkE3 z.re z.im (k * √(1 - ‖z‖^2)))
  simp only [zd10, zb13, zc13] at h2
  have h3 := Complex.sq_norm z
  rw [Complex.normSq_apply] at h3
  have h4 := Real.sq_sqrt h1
  have : ‖mkE3 z.re z.im (k * √(1 - ‖z‖^2))‖ ^ 2 = 1 := by
   rw [h2]; linear_combination k^2 * h4 + (1 - ‖z‖^2) * hk - h3
  nlinarith [norm_nonneg (mkE3 z.re z.im (k * √(1 - ‖z‖^2)))]
 let Ψ : S2 → S2 := fun x => if 0 ≤ x.1 2 then E1 (v2 x) else E (v2 x)
 have v6 : Continuous Ψ := by
  refine Continuous.if_le (c1.comp_continuous q5 v3) (cE.comp_continuous q5 v3)
   continuous_const (co 2) (fun x hx => (tE _ (w5 x hx.symm)).symm)
 have P0 (x : S2) (h : x.1 2 = 0) : Ψ x = E1 (v2 x) ∧ Ψ x ∈ K := by
  have : Ψ x = E1 (v2 x) := if_pos h.ge
  exact ⟨this, by rw [this, ← t1]; exact ⟨_,w5 x h,rfl⟩⟩
 have P1 (x : S2) (h : 0 < x.1 2) : Ψ x = E1 (v2 x) ∧ Ψ x ∈ U1 := by
  have : Ψ x = E1 (v2 x) := if_pos h.le
  exact ⟨this, by rw [this, ← d1]; exact ⟨_,v5 x h.ne',rfl⟩⟩
 have P2 (x : S2) (h : x.1 2 < 0) : Ψ x = E (v2 x) ∧ Ψ x ∈ U2 := by
  have : Ψ x = E (v2 x) := if_neg (not_le.mpr h)
  exact ⟨this, by rw [this, ← dE]; exact ⟨_,v5 x h.ne,rfl⟩⟩
 have q7 : Function.Injective Ψ := by
  intro x y e
  rcases lt_trichotomy (x.1 2) 0 with hx | hx | hx <;>
   rcases lt_trichotomy (y.1 2) 0 with hy | hy | hy
  ·have h1 := iE (v3 x) (v3 y) ((P2 x hx).1.symm.trans (e.trans (P2 y hy).1))
   exact q4 x y h1 (by nlinarith [q6 x y h1])
  ·exact (disjoint_left.mp k2 (P0 y hy).2 (e ▸ (P2 x hx).2)).elim
  ·exact (disjoint_left.mp u (P1 y hy).2 (e ▸ (P2 x hx).2)).elim
  ·exact (disjoint_left.mp k2 (P0 x hx).2 (e ▸ (P2 y hy).2)).elim
  ·have h1 := i1 (v3 x) (v3 y) ((P0 x hx).1.symm.trans (e.trans (P0 y hy).1))
   exact q4 x y h1 (hx.trans hy.symm)
  ·exact (disjoint_left.mp k1 (P0 x hx).2 (e ▸ (P1 y hy).2)).elim
  ·exact (disjoint_left.mp u (P1 x hx).2 (e ▸ (P2 y hy).2)).elim
  ·exact (disjoint_left.mp k1 (P0 y hy).2 (e ▸ (P1 x hx).2)).elim
  ·have h1 := i1 (v3 x) (v3 y) ((P1 x hx).1.symm.trans (e.trans (P1 y hy).1))
   exact q4 x y h1 (by nlinarith [q6 x y h1])
 have KE : ∀ y ∈ K, ∃ x ∈ equator, Ψ x = y := by
  intro y hy
  rw [← t1] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨x,h1,h2⟩ := w3 z (sphere_subset_closedBall hz) 1 (by norm_num)
  rw [mem_sphere_zero_iff_norm.mp hz] at h2
  have h3 : x.1 2 = 0 := by rw [h2]; norm_num
  exact ⟨x, h3, by rw [(P0 x h3).1, h1]⟩
 have v7 : Function.Surjective Ψ := by
  intro y
  have w4 : ∀ z ∈ D, 0 < √(1 - ‖z‖^2) := fun z hz => by
   rw [mem_ball_zero_iff] at hz
   exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg z])
  rcases w6 y with hy | hy | hy
  ·obtain ⟨x,_,h⟩ := KE y hy; exact ⟨x,h⟩
  ·rw [← d1] at hy
   obtain ⟨z,hz,rfl⟩ := hy
   obtain ⟨x,h1,h2⟩ := w3 z (ball_subset_closedBall hz) 1 (by norm_num)
   exact ⟨x, by rw [(P1 x (by rw [h2, one_mul]; exact w4 z hz)).1, h1]⟩
  ·rw [← dE] at hy
   obtain ⟨z,hz,rfl⟩ := hy
   obtain ⟨x,h1,h2⟩ := w3 z (ball_subset_closedBall hz) (-1) (by norm_num)
   exact ⟨x, by rw [(P2 x (by rw [h2]; linarith [w4 z hz])).1, h1]⟩
 let Θ : S2 ≃ₜ S2 := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨q7,v7⟩) v6
 refine ⟨Θ.symm, fun y hy => ?_⟩
 obtain ⟨x,hx,rfl⟩ := KE y hy
 rw [show Θ.symm (Ψ x) = x from Θ.symm_apply_apply x]
 exact hx
lemma f4_side {K : Set S2} (cK : IsClosed K) (h : K ≃ₜ T) (lK : LocallyConnectedSpace K)
  {u p : S2} (hu : u ∈ Kᶜ) (hp : p ∈ Kᶜ) (pu : p ∉ connectedComponentIn Kᶜ u) :
  ∃ E : ℂ → S2, ContinuousOn E CD ∧ InjOn E CD ∧ E '' D = connectedComponentIn Kᶜ u ∧
   E '' T = K := by
 classical
 let U := connectedComponentIn Kᶜ u
 have oU : IsOpen U := cK.isOpen_compl.connectedComponentIn
 have UK : U ⊆ Kᶜ := connectedComponentIn_subset _ _
 have dj : Disjoint U K := disjoint_left.mpr UK
 let i : ℂ → S2 := fun z => if h' : z ∈ T then (h.symm ⟨z,h'⟩).1 else u
 have hi (z : T) : i z = (h.symm z).1 := by simp only [i]; rw [dif_pos z.2]
 have ci : ContinuousOn i T := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert continuous_subtype_val.comp h.symm.continuous using 1
  exact funext hi
 let g : S2 → ℂ := fun y => if h' : y ∈ K then (h ⟨y,h'⟩).1 else 0
 have hg (y : K) : g y = (h y).1 := by simp only [g]; rw [dif_pos y.2]
 have cg : ContinuousOn g K := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert continuous_subtype_val.comp h.continuous using 1
  exact funext hg
 have mg : MapsTo g K T := fun y hy => by rw [hg ⟨y,hy⟩]; exact (h _).2
 have mi : MapsTo i T K := fun z hz => by rw [hi ⟨z,hz⟩]; exact (h.symm _).2
 have gi : ∀ z ∈ T, g (i z) = z := fun z hz => by
  rw [hi ⟨z,hz⟩, hg]; exact congrArg Subtype.val (h.apply_symm_apply ⟨z,hz⟩)
 have ig : ∀ y ∈ K, i (g y) = y := fun y hy => by
  rw [hg ⟨y,hy⟩, hi]; exact congrArg Subtype.val (h.symm_apply_apply ⟨y,hy⟩)
 have iT : i '' T = K := Subset.antisymm (image_subset_iff.mpr mi)
  (fun y hy => ⟨_,mg hy,ig y hy⟩)
 have o1 : (1:ℂ) ∈ T := by simp
 have w3 : IsConnected K := by
  rw [← iT]; exact ⟨⟨_,1,o1,rfl⟩, f1_conn.image _ ci⟩
 have v3 : ∀ x ∈ K, IsPreconnected (K \ {x}) := by
  intro x hx
  have : K \ {x} = i '' (T \ {g x}) := by
   ext y
   constructor
   ·rintro ⟨hy,ne⟩
    exact ⟨g y, ⟨mg hy, fun e => ne (by
     have : g y = g x := e
     rw [mem_singleton_iff, ← ig y hy, this, ig x hx])⟩, ig y hy⟩
   ·rintro ⟨z,⟨hz,ne⟩,rfl⟩
    exact ⟨mi hz, fun e => ne (by
     have : i z = x := e
     rw [mem_singleton_iff, ← this, gi z hz])⟩
  rw [this]
  exact (zc31 (mg hx)).image _ (ci.mono sdiff_subset)
 have fr : frontier U ⊆ K := by
  intro x hx
  by_contra hn
  have q5 : x ∈ Kᶜ := hn
  rw [oU.frontier_eq] at hx
  obtain ⟨y,y1,y2⟩ := mem_closure_iff.mp hx.1 _ (cK.isOpen_compl.connectedComponentIn (x := x))
   (mem_connectedComponentIn q5)
  apply hx.2
  change x ∈ connectedComponentIn Kᶜ u
  rw [connectedComponentIn_eq y2, ← connectedComponentIn_eq y1]
  exact mem_connectedComponentIn q5
 have q4 : p ∉ closure U := fun hh => by
  have : p ∈ frontier U := by rw [oU.frontier_eq]; exact ⟨hh,pu⟩
  exact hp (fr this)
 obtain ⟨k0,w4⟩ := w3.nonempty
 obtain ⟨R⟩ := riemann (p := p) (U := U) pu oU
  ⟨⟨u,mem_connectedComponentIn hu⟩,isPreconnected_connectedComponentIn⟩
  (zd1 cK w3 hu) (fun e => by
   obtain ⟨z,hz⟩ : k0 ∈ range (plane p) := by
    rw [za7]; rintro rfl; exact hp w4
   have : z ∈ plane p ⁻¹' U := e ▸ mem_univ z
   exact UK (hz ▸ this : k0 ∈ U) w4)
 obtain ⟨E,cE,hE,ET,w6⟩ := ze20 R.e oU cK lK fr dj
  (fun ζ q6 δ v6 ε w5 => R.shell q4 q6 v6 w5)
 have TC : T ⊆ CD := sphere_subset_closedBall
 have EK : ∀ z ∈ T, E z ∈ K := fun z hz => fr (ET z hz)
 have EU : ∀ z ∈ D, E z ∈ U := fun z hz => by rw [hE ⟨z,hz⟩]; exact (R.e _).2
 have v4 : InjOn E T := by
  intro a ha b hb v5
  by_contra ab
  have := ze18 R.e oU cK fr dj cE hE ET ha hb ab v5 (B := K \ {E a}) sdiff_subset
   (v3 _ (EK a ha)) (fun h => h.2 rfl)
  rw [not_and_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at this
  rcases this with h0 | h0
  ·refine zc26 R q4 cE hE ha hb ab (x := E a) (fun z hz hl => ?_)
   by_contra hn
   exact h0.le ⟨⟨EK z hz,hn⟩,z,⟨hz,hl⟩,rfl⟩
  ·refine zc26 R q4 cE hE hb ha (Ne.symm ab) (x := E a) (fun z hz hl => ?_)
   by_contra hn
   exact h0.le ⟨⟨EK z hz,hn⟩,z,⟨hz,hl⟩,rfl⟩
 have v2 : ∀ z ∈ CD, z ∈ D ∨ z ∈ T := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm]
  exact lt_or_eq_of_le hz
 refine ⟨E,cE,?_,?_,?_⟩
 ·intro a ha b hb e
  rcases v2 a ha with h1 | h1 <;> rcases v2 b hb with h2 | h2
  ·rw [hE ⟨a,h1⟩, hE ⟨b,h2⟩] at e
   exact congrArg Subtype.val (R.e.injective (Subtype.ext e))
  ·exact (UK (EU a h1) (e ▸ EK b h2)).elim
  ·exact (UK (EU b h2) (e ▸ EK a h1)).elim
  ·exact v4 h1 h2 e
 ·refine Subset.antisymm (image_subset_iff.mpr EU) (fun y hy => ?_)
  refine ⟨R.e.symm ⟨y,hy⟩, (R.e.symm _).2, ?_⟩
  rw [hE, R.e.apply_symm_apply]
 ·refine Subset.antisymm (image_subset_iff.mpr EK) (fun y hy => ?_)
  have gK : InjOn g K := fun x hx y hy e => by rw [← ig x hx, e, ig y hy]
  obtain ⟨z,hz,ez⟩ := f1_full (g := g ∘ E) (cg.comp (cE.mono TC) EK) (mg.comp EK)
   (gK.comp v4 EK) (mg hy)
  exact ⟨z,hz,gK (EK z hz) hy ez⟩
theorem zb25 {Z : Set S2} (cZ : IsClosed Z) (h : Nonempty (Z ≃ₜ S1)) :
  ∃ Φ : S2 ≃ₜ S2, ∀ z ∈ Z, Φ z ∈ equator := by
 obtain ⟨h0⟩ := h
 obtain ⟨h1⟩ := f1_S1
 let h : Z ≃ₜ T := h0.trans h1
 have lZ : LocallyConnectedSpace Z := by
  have := f1_lc
  exact h0.isOpenEmbedding.locallyConnectedSpace
 have ns : ¬ IsPreconnected Zᶜ := f2_sep (γ := fun z => (h.symm z).1)
  (IsEmbedding.subtypeVal.comp h.symm.isEmbedding) (by
   ext y
   exact ⟨by rintro ⟨z,rfl⟩; exact (h.symm z).2, fun hy =>
    ⟨h ⟨y,hy⟩, congrArg Subtype.val (h.symm_apply_apply ⟨y,hy⟩)⟩⟩)
 obtain ⟨u,hu,p,hp,pu⟩ : ∃ u ∈ Zᶜ, ∃ p ∈ Zᶜ, p ∉ connectedComponentIn Zᶜ u := by
  by_contra hn
  push Not at hn
  apply ns
  rcases (Zᶜ).eq_empty_or_nonempty with h2 | ⟨u,hu⟩
  ·rw [h2]; exact isPreconnected_empty
  ·rw [← Subset.antisymm (connectedComponentIn_subset _ u) (hn u hu)]
   exact isPreconnected_connectedComponentIn
 have up : u ∉ connectedComponentIn Zᶜ p := fun hh => pu (by
  rw [← connectedComponentIn_eq hh]; exact mem_connectedComponentIn hp)
 have ud : Disjoint (connectedComponentIn Zᶜ u) (connectedComponentIn Zᶜ p) := by
  rw [disjoint_left]
  intro x h1 h2
  apply pu
  rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq h2]
  exact mem_connectedComponentIn hp
 obtain ⟨E1,c1,i1,d1,t1⟩ := f4_side cZ h lZ hu hp pu
 obtain ⟨E2,c2,i2,d2,t2⟩ := f4_side cZ h lZ hp hu up
 have v2 : IsCompact CD := isCompact_closedBall 0 1
 have DT : CD = D ∪ T := ball_union_sphere.symm
 have im : E1 '' CD = connectedComponentIn Zᶜ u ∪ Z := by rw [DT, image_union, d1, t1]
 have cl : IsClosed (E1 '' CD) := (v2.image_of_continuousOn c1).isClosed
 have lg : Logs (E1 '' CD) := by
  have : CompactSpace CD := isCompact_iff_compactSpace.mp v2
  have ce : IsClosedEmbedding (fun z : CD => E1 z) :=
   (c1.comp_continuous continuous_subtype_val (fun z => z.2)).isClosedEmbedding
    (fun x y e => Subtype.ext (i1 x.2 y.2 e))
  have r : range (fun z : CD => E1 z) = E1 '' CD := by
   ext y; exact ⟨by rintro ⟨z,rfl⟩; exact ⟨z,z.2,rfl⟩, by rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩⟩
  exact f1_CD.transfer (ce.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr r))
 have pc := Flat.borsuk cl lg
 rw [im] at pc
 have v3 : (connectedComponentIn Zᶜ u ∪ Z)ᶜ ⊆ connectedComponentIn Zᶜ p :=
  pc.subset_connectedComponentIn (fun hh => hh.elim pu hp) (fun x hx hz => hx (Or.inr hz))
 refine f5_glue c1 c2 i1 i2 d1 d2 t1 t2 (disjoint_left.mpr fun x hx hh => ?_)
  (disjoint_left.mpr fun x hx hh => ?_) ud (fun x => ?_)
 ·exact connectedComponentIn_subset _ _ hh hx
 ·exact connectedComponentIn_subset _ _ hh hx
 ·by_cases h2 : x ∈ connectedComponentIn Zᶜ u ∪ Z
  ·exact h2.elim (fun h => Or.inr (Or.inl h)) Or.inl
  ·exact Or.inr (Or.inr (v3 h2))
end OMA.S_mo_428998.Disk
end
section
namespace OMA.S_mo_428998.Flat.Col
open Set Metric Topology Filter
open scoped ComplexConjugate NNReal
theorem zb16 {n : ℂ → ℂ} {K : ℝ≥0} (hK : K < 1) (h : LipschitzWith K n) :
  ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = z + n z := by
 have ha : ApproximatesLinearOn (fun z => z + n z)
   ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ K := by
  intro x _ y _
  have := h.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  simp
  ring
 refine ⟨ha.toHomeomorph _ (Or.inr ?_), fun z => rfl⟩
 refine lt_of_lt_of_le hK ?_
 have h1 : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ ≤ 1 := by
  have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℂ)
  exact this
 have h0 : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ ≠ 0 := by
  have := ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := ℂ)
  intro h
  have h2 : ‖ContinuousLinearMap.id ℝ ℂ‖ = 0 := congrArg NNReal.toReal h
  rw [this] at h2
  exact one_ne_zero h2
 exact (one_le_inv₀ (pos_iff_ne_zero.mpr h0)).mpr h1
lemma zc25 (p : ℂ) : ∃ τ : ℂ ≃ₜ ℂ, τ 0 = p ∧ (∀ z, 2 * ‖p‖ + 1 ≤ ‖z‖ → τ z = z) ∧
  (∀ z, ‖τ z - p‖ ≤ 2 * ‖z‖) ∧ ∀ z, ‖z‖ / 2 ≤ ‖τ z - p‖ := by
 let L := 2 * ‖p‖ + 1
 have hL : 0 < L := by positivity
 let s : ℂ → ℝ := fun z => max 0 (1 - ‖z‖ / L)
 have hs : ∀ x y, |s x - s y| ≤ ‖x - y‖ / L := by
  intro x y
  have h1 : |s x - s y| ≤ |(1 - ‖x‖ / L) - (1 - ‖y‖ / L)| := by
   simp only [s]
   rw [max_comm 0, max_comm 0]
   exact abs_max_sub_max_le_abs _ _ _
  refine h1.trans ?_
  have h2 : (1 - ‖x‖ / L) - (1 - ‖y‖ / L) = (‖y‖ - ‖x‖) / L := by ring
  rw [h2, abs_div, abs_of_pos hL]
  gcongr
  rw [norm_sub_rev]
  exact abs_norm_sub_norm_le y x
 have hl : ∀ x y, ‖(s x : ℂ) * p - (s y : ℂ) * p‖ ≤ 1 / 2 * ‖x - y‖ := by
  intro x y
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc
   |s x - s y| * ‖p‖ ≤ ‖x - y‖ / L * ‖p‖ := by gcongr; exact hs x y
   _ = ‖p‖ / L * ‖x - y‖ := by ring
   _ ≤ 1 / 2 * ‖x - y‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_le_iff₀ hL]
    simp only [L]; linarith
 have v2 : LipschitzWith (1 / 2 : ℝ≥0) (fun z => (s z : ℂ) * p) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  simpa using hl x y
 obtain ⟨e, he⟩ := zb16 (by
  rw [← NNReal.coe_lt_coe]; norm_num) v2
 have s0 : s 0 = 1 := by simp [s]
 have e0 : e 0 = p := by rw [he, s0]; simp
 refine ⟨e, e0, fun z hz => ?_, fun z => ?_, fun z => ?_⟩
 ·have : s z = 0 := by
   simp only [s]
   apply max_eq_left
   have : 1 ≤ ‖z‖ / L := (one_le_div hL).mpr hz
   linarith
  rw [he, this]; simp
 ·have h := hl z 0
  rw [s0] at h
  have h2 : e z - p = z + ((s z : ℂ) * p - ((1:ℝ) : ℂ) * p) := by rw [he]; push_cast; ring
  rw [h2]
  have := norm_add_le z ((s z : ℂ) * p - ((1:ℝ) : ℂ) * p)
  rw [sub_zero] at h
  have := norm_nonneg z
  linarith
 ·have h := hl z 0
  rw [s0] at h
  have h2 : z = (e z - p) - ((s z : ℂ) * p - ((1:ℝ) : ℂ) * p) := by rw [he]; push_cast; ring
  have h3 := norm_sub_le (e z - p) ((s z : ℂ) * p - ((1:ℝ) : ℂ) * p)
  rw [← h2] at h3
  rw [sub_zero] at h
  linarith
theorem zd23 (Y : Set ℂ) (p : ℂ) : Nonempty (Collar Y {p}) := by
 obtain ⟨τ, t0, tl, tu, td⟩ := zc25 p
 let g : ℝ → ℝ := fun r => min (2 * (r - 1)) r
 have gm : StrictMono g := by
  intro x y h
  exact min_lt_min (by linarith) h
 have gp : ∀ r, 1 < r → 0 < g r := fun r h => lt_min (by linarith) (by linarith)
 have gc : Continuous g := by fun_prop
 let ρ : ℂ → ℂ := fun w => ((g ‖w‖ / ‖w‖ : ℝ) : ℂ) * w
 have np : ∀ w ∈ Ext, 0 < ‖w‖ := fun w h => lt_trans one_pos h
 have v2 : ∀ w ∈ Ext, ‖ρ w‖ = g ‖w‖ := by
  intro w h
  have := np w h
  simp only [ρ]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (gp _ h) this)]
  field_simp
 have key : ∀ w ∈ Ext, ‖τ (ρ w) - p‖ ≤ 2 * (2 * (‖w‖ - 1)) := by
  intro w h
  refine (tu _).trans ?_
  rw [v2 w h]
  gcongr
  exact min_le_left _ _
 have v3 : ∀ z : ℂ, infDist z {p} = ‖z - p‖ := fun z => by
  rw [infDist_singleton, dist_eq_norm]
 refine ⟨{
  q := fun w => τ (ρ w)
  c := 1
  R := max 2 (2 * ‖p‖ + 1)
  hc := one_ne_zero
  hR := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  cont := ?_
  inj := ?_
  img := ?_
  lin := ?_
  toA := ?_
  offA := ?_
  kind := Or.inr ?_ }⟩
 ·refine τ.continuous.comp_continuousOn ?_
  refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_) continuousOn_id
  exact (gc.comp continuous_norm).continuousOn.div continuous_norm.continuousOn
   fun w h => (np w h).ne'
 ·intro x hx y hy h
  have h1 : ρ x = ρ y := τ.injective h
  have h2 : ‖x‖ = ‖y‖ := gm.injective (by rw [← v2 x hx, ← v2 y hy, h1])
  simp only [ρ] at h1
  rw [h2] at h1
  refine mul_left_cancel₀ ?_ h1
  exact Complex.ofReal_ne_zero.mpr (div_pos (gp _ hy) (np y hy)).ne'
 ·ext z
  constructor
  ·rintro ⟨w, hw, rfl⟩ h
   have h1 : ρ w = 0 := τ.injective (h.trans t0.symm)
   have := v2 w hw
   rw [h1, norm_zero] at this
   exact (gp _ hw).ne this
  ·intro hz
   have hy : τ.symm z ≠ 0 := fun h => hz (by
    have := τ.apply_symm_apply z
    rw [h, t0] at this
    exact this.symm)
   set y := τ.symm z
   have yp : 0 < ‖y‖ := norm_pos_iff.mpr hy
   let r := max (‖y‖ / 2 + 1) ‖y‖
   have r1 : 1 < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
   have gr : g r = ‖y‖ := by
    simp only [g, r]
    rcases le_total (‖y‖ / 2 + 1) ‖y‖ with h | h
    ·rw [max_eq_right h, min_eq_right (by linarith)]
    ·rw [max_eq_left h, min_eq_left (by linarith)]; ring
   have nw : ‖((r / ‖y‖ : ℝ) : ℂ) * y‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) yp)]
    field_simp
   refine ⟨((r / ‖y‖ : ℝ) : ℂ) * y, ?_, ?_⟩
   ·change 1 < ‖((r / ‖y‖ : ℝ) : ℂ) * y‖
    rw [nw]; exact r1
   ·have : ρ (((r / ‖y‖ : ℝ) : ℂ) * y) = y := by
     simp only [ρ]
     rw [nw, gr, ← mul_assoc, ← Complex.ofReal_mul]
     have : ‖y‖ / r * (r / ‖y‖) = 1 := by
      have : r ≠ 0 := by linarith
      field_simp
     rw [this]; simp
    change τ (ρ _) = z
    rw [this]
    exact τ.apply_symm_apply z
 ·intro w hw
  have h2 : 2 ≤ ‖w‖ := (le_max_left _ _).trans hw
  have h3 : ρ w = w := by
   simp only [ρ, g]
   rw [min_eq_right (by linarith), div_self (by linarith)]; simp
  change τ (ρ w) = 1 * w
  rw [h3, one_mul]
  exact tl w ((le_max_right _ _).trans hw)
 ·intro ε w3
  refine ⟨ε / 4, by positivity, fun w h1 h2 => ?_⟩
  rw [v3]
  have := key w h1
  linarith
 ·intro δ q4
  refine ⟨g (1 + δ) / 2, by have := gp (1 + δ) (by linarith); positivity, fun w h1 => ?_⟩
  rw [v3]
  refine le_trans ?_ (td _)
  rw [v2 w (lt_of_lt_of_le (by linarith) h1)]
  have := gm.monotone h1
  linarith
 ·intro ε w3
  refine ⟨ε / 8, by positivity, fun w w' h1 h2 h3 => ?_⟩
  have k1 := key w h1
  have k2 := key w' (by change 1 < ‖w'‖; rw [h3]; exact h1)
  rw [h3] at k2
  have : τ (ρ w') - τ (ρ w) = (τ (ρ w') - p) - (τ (ρ w) - p) := by ring
  change ‖τ (ρ w') - τ (ρ w)‖ < ε
  rw [this]
  refine (norm_sub_le _ _).trans_lt ?_
  linarith
end OMA.S_mo_428998.Flat.Col
namespace OMA.S_mo_428998.Flat.Col
open Set Metric Topology Filter Disk
open scoped ComplexConjugate Real
noncomputable def cis (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
lemma zd26 : Continuous cis := by unfold cis; fun_prop
lemma cis_T (t : ℝ) : cis t ∈ T := by
 simp [cis, T, Complex.norm_exp_ofReal_mul_I]
lemma cis_per (t : ℝ) : cis (t + 2 * π) = cis t := by
 unfold cis
 push_cast
 rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
lemma cis_ne {s t : ℝ} (h1 : s < t) (h2 : t < s + 2 * π) : cis t ≠ cis s := by
 intro h
 unfold cis at h
 obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
 have h3 : (t : ℂ) = s + n * (2 * π) := by
  have : (t : ℂ) * Complex.I = (s + n * (2 * π)) * Complex.I := by rw [hn]; ring
  exact mul_right_cancel₀ Complex.I_ne_zero this
 have h4 : t = s + n * (2 * π) := by exact_mod_cast h3
 have p := Real.pi_pos
 have h5 : (0:ℝ) < n := by
  by_contra h; rw [not_lt] at h
  nlinarith
 have h6 : (n:ℝ) < 1 := by
  by_contra h; rw [not_lt] at h
  nlinarith
 have h7 : (0:ℤ) < n := by exact_mod_cast h5
 have h8 : n < (1:ℤ) := by exact_mod_cast h6
 omega
lemma ze26 (s x t : ℝ) : ((cis x - cis t) * conj (cis s - cis t)).im
   = 4 * Real.sin ((x - s) / 2) * Real.sin ((t - x) / 2) * Real.sin ((t - s) / 2) := by
 have hc : ∀ y : ℝ, cis y = ⟨Real.cos y, Real.sin y⟩ := by
  intro y
  unfold cis
  apply Complex.ext
  ·simp [Complex.exp_ofReal_mul_I_re]
  ·simp [Complex.exp_ofReal_mul_I_im]
 rw [hc, hc, hc]
 simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, map_sub, Complex.conj_re,
  Complex.conj_im]
 obtain ⟨A, hA⟩ : ∃ A, A = (x - s) / 2 := ⟨_, rfl⟩
 obtain ⟨B, hB⟩ : ∃ B, B = (t - x) / 2 := ⟨_, rfl⟩
 have e1 : s = x - 2 * A := by rw [hA]; ring
 have e2 : t = x + 2 * B := by rw [hB]; ring
 have e3 : (t - s) / 2 = A + B := by rw [hA, hB]; ring
 rw [← hA, ← hB, e3, e1, e2, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add,
  Real.sin_add, Real.cos_two_mul, Real.cos_two_mul, Real.sin_two_mul, Real.sin_two_mul]
 have q1 := Real.sin_sq_add_cos_sq x
 have q2 := Real.sin_sq_add_cos_sq A
 have q3 := Real.sin_sq_add_cos_sq B
 have c1 : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith
 have c2 : Real.cos A ^ 2 = 1 - Real.sin A ^ 2 := by linarith
 have c3 : Real.cos B ^ 2 = 1 - Real.sin B ^ 2 := by linarith
 ring_nf
 simp only [c1, c2, c3]
 ring
lemma zf19 {s x t : ℝ} (h1 : s < x) (h2 : x < t) (h3 : t < s + 2 * π) :
  cis x ∈ T ∩ lside (cis t) (cis s) := by
 refine ⟨cis_T x, ?_⟩
 change 0 < ((cis x - cis t) * conj (cis s - cis t)).im
 rw [ze26]
 have p1 := Real.sin_pos_of_pos_of_lt_pi (x := (x - s) / 2) (by linarith) (by linarith)
 have p2 := Real.sin_pos_of_pos_of_lt_pi (x := (t - x) / 2) (by linarith) (by linarith)
 have p3 := Real.sin_pos_of_pos_of_lt_pi (x := (t - s) / 2) (by linarith) (by linarith)
 positivity
lemma cis_sub (x : ℝ) (n : ℤ) : cis (x - n * (2 * π)) = cis x := by
 have := (show Function.Periodic cis (2 * π) from cis_per).sub_zsmul_eq (x := x) n
 rwa [zsmul_eq_mul] at this
lemma zc15 {p : ℝ} (hp : 0 < p) (s x : ℝ) : ∃ n : ℤ, x - n * p ∈ Ico s (s + p) := by
 refine ⟨toIcoDiv hp s x, ?_⟩
 have := sub_toIcoDiv_zsmul_mem_Ico hp s x
 rwa [zsmul_eq_mul] at this
lemma ze7 (s : ℝ) {z : ℂ} (hz : z ∈ T) : ∃ x ∈ Ico s (s + 2 * π), cis x = z := by
 obtain ⟨n, hn⟩ := zc15 Real.two_pi_pos s z.arg
 refine ⟨_, hn, ?_⟩
 rw [cis_sub]
 have h1 : ‖z‖ = 1 := by simpa using hz
 have := Complex.norm_mul_exp_arg_mul_I z
 rw [h1] at this
 simpa [cis] using this
lemma zb29 {s t : ℝ} (h1 : s < t) (h3 : t < s + 2 * π) {z : ℂ}
  (hz : z ∈ T ∩ lside (cis t) (cis s)) : ∃ x ∈ Ioo s t, cis x = z := by
 obtain ⟨x, hx, rfl⟩ := ze7 s hz.1
 refine ⟨x, ?_, rfl⟩
 have h : 0 < ((cis x - cis t) * conj (cis s - cis t)).im := hz.2
 rw [ze26] at h
 have p3 := Real.sin_pos_of_pos_of_lt_pi (x := (t - s) / 2) (by linarith) (by linarith)
 have p1 := Real.sin_nonneg_of_nonneg_of_le_pi (x := (x - s) / 2) (by linarith [hx.1])
  (by linarith [hx.2])
 constructor
 ·refine lt_of_le_of_ne hx.1 fun e => ?_
  rw [e] at h; simp at h
 ·by_contra h'
  rw [not_lt] at h'
  have p2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := (x - t) / 2) (by linarith)
   (by linarith [hx.2])
  have e : (t - x) / 2 = -((x - t) / 2) := by ring
  rw [e, Real.sin_neg] at h
  have := mul_nonneg (mul_nonneg p1 p2) p3.le
  linarith
lemma zc29 {p x0 : ℝ} (hp : 0 < p) {W : ℝ → ℝ} (mo : StrictMonoOn W (Ico x0 (x0 + p)))
  (im : W '' Ico x0 (x0 + p) = Ico 0 p) :
  ∃ S : ℝ ≃ₜ ℝ, StrictMono S ∧ StrictMono S.symm ∧ (∀ x, S.symm (x + p) = S.symm x + p) ∧
   ∀ x, ∃ n : ℤ, x - n * p ∈ Ico x0 (x0 + p) ∧ S x = W (x - n * p) + n * p := by
 choose n hn using zc15 hp x0
 have v2 : ∀ x (m : ℤ), x - m * p ∈ Ico x0 (x0 + p) → n x = m := by
  intro x m hm
  have h1 := hn x
  have a1 : ((n x : ℝ) - m) * p < 1 * p := by nlinarith [h1.1, h1.2, hm.1, hm.2]
  have a2 : ((m : ℝ) - n x) * p < 1 * p := by nlinarith [h1.1, h1.2, hm.1, hm.2]
  have b1 := lt_of_mul_lt_mul_right a1 hp.le
  have b2 := lt_of_mul_lt_mul_right a2 hp.le
  have c1 : n x - m < 1 := by exact_mod_cast b1
  have c2 : m - n x < 1 := by exact_mod_cast b2
  omega
 let S : ℝ → ℝ := fun x => W (x - n x * p) + n x * p
 have Wm : ∀ x, W (x - n x * p) ∈ Ico 0 p := fun x => by rw [← im]; exact ⟨_, hn x, rfl⟩
 have mS : StrictMono S := by
  intro x y h
  rcases lt_trichotomy (n x) (n y) with h1 | h1 | h1
  ·have h2 : (n x : ℝ) + 1 ≤ n y := by exact_mod_cast h1
   have := mul_le_mul_of_nonneg_right h2 hp.le
   have a := (Wm x).2
   have b := (Wm y).1
   simp only [S]; linarith
  ·have := mo (hn x) (by have := hn y; rw [← h1] at this; exact this)
    (show x - n x * p < y - n x * p by linarith)
   simp only [S]; rw [← h1]; linarith
  ·have h2 : (n y : ℝ) + 1 ≤ n x := by exact_mod_cast h1
   have := mul_le_mul_of_nonneg_right h2 hp.le
   have a := (hn x).1
   have b := (hn y).2
   linarith
 have sS : Function.Surjective S := by
  intro y
  obtain ⟨m, hm⟩ := zc15 hp 0 y
  rw [zero_add, ← im] at hm
  obtain ⟨x, hx, e⟩ := hm
  have h1 : x + m * p - m * p = x := by ring
  have h2 : n (x + m * p) = m := v2 _ _ (by rw [h1]; exact hx)
  refine ⟨x + m * p, ?_⟩
  simp only [S]
  rw [h2, h1, e]; ring
 let O := StrictMono.orderIsoOfSurjective S mS sS
 have pS : ∀ x, S (x + p) = S x + p := by
  intro x
  have h2 : n (x + p) = n x + 1 := v2 _ _ (by
   have : x + p - ((n x + 1 : ℤ) : ℝ) * p = x - n x * p := by push_cast; ring
   rw [this]; exact hn x)
  simp only [S]
  rw [h2]
  have : x + p - ((n x + 1 : ℤ) : ℝ) * p = x - n x * p := by push_cast; ring
  rw [this]; push_cast; ring
 refine ⟨O.toHomeomorph, mS, O.symm.strictMono, fun x => ?_, fun x => ⟨n x, hn x, rfl⟩⟩
 apply mS.injective
 have e : ∀ y, S (O.symm y) = y := fun y => O.apply_symm_apply y
 change S (O.symm (x + p)) = S (O.symm x + p)
 rw [pS, e, e]
lemma zd29 {v : ℝ → ℝ} (cv : Continuous v) (v3 : ∀ x, v (x + 2 * π) = v x)
  (v2 : ∀ x, v x ∈ Icc (0:ℝ) 1) {x0 x1 : ℝ} (h0 : v x0 = 0) (h1 : v x1 = 1) (l1 : x0 < x1)
  (l2 : x1 < x0 + 2 * π)
  (nc : ∀ s t, s < t → t < s + 2 * π → ∃ m ∈ Ioo s t, v m ≠ v s)
  (w3 : ∀ s t, s < t → t < s + 2 * π → v s = v t → ∀ B ⊆ Icc (0:ℝ) 1 \ {v s}, IsPreconnected B →
   ∀ m ∈ Ioo s t, ∀ n ∈ Ioo t (s + 2 * π), v m ∈ B → v n ∈ B → False) :
  StrictMonoOn v (Icc x0 x1) ∧ StrictAntiOn v (Icc x1 (x0 + 2 * π)) := by
 have pp := Real.pi_pos
 have up : ∀ s t m n, s < t → t < s + 2 * π → v s = v t → m ∈ Ioo s t → n ∈ Ioo t (s + 2 * π) →
   v n = 1 → ¬ v s < v m := by
  intro s t m n a b c hm hn e h
  refine w3 s t a b c (Icc (v m) 1) (fun y hy => ⟨⟨(v2 m).1.trans hy.1, hy.2⟩, ?_⟩)
   isPreconnected_Icc m hm n hn ⟨le_rfl, (v2 m).2⟩ (by rw [e]; exact ⟨(v2 m).2, le_rfl⟩)
  intro h2
  have h3 : y = v s := h2
  have := hy.1
  linarith
 have dn : ∀ s t m n, s < t → t < s + 2 * π → v s = v t → m ∈ Ioo s t → n ∈ Ioo t (s + 2 * π) →
   v n = 0 → ¬ v m < v s := by
  intro s t m n a b c hm hn e h
  refine w3 s t a b c (Icc 0 (v m)) (fun y hy => ⟨⟨hy.1, hy.2.trans (v2 m).2⟩, ?_⟩)
   isPreconnected_Icc m hm n hn ⟨(v2 m).1, le_rfl⟩ (by rw [e]; exact ⟨le_rfl, (v2 m).1⟩)
  intro h2
  have h3 : y = v s := h2
  have := hy.2
  linarith
 have i1 : InjOn v (Icc x0 x1) := by
  have key : ∀ s ∈ Icc x0 x1, ∀ t ∈ Icc x0 x1, s < t → v s ≠ v t := by
   intro s hs t ht l e
   obtain ⟨m, hm, ne⟩ := nc s t l (by linarith [hs.1, ht.2])
   rcases lt_or_gt_of_ne ne with h | h
   ·have : x0 < s := by
     refine lt_of_le_of_ne hs.1 fun h' => ?_
     rw [← h', h0] at h
     linarith [(v2 m).1]
    exact dn s t m (x0 + 2 * π) l (by linarith [ht.2]) e hm
     ⟨by linarith [ht.2], by linarith⟩ (by rw [v3, h0]) h
   ·have : t < x1 := by
     refine lt_of_le_of_ne ht.2 fun h' => ?_
     rw [e, h', h1] at h
     linarith [(v2 m).2]
    exact up s t m x1 l (by linarith [hs.1]) e hm ⟨this, by linarith [hs.1]⟩ h1 h
  intro s hs t ht e
  rcases lt_trichotomy s t with h | h | h
  ·exact (key s hs t ht h e).elim
  ·exact h
  ·exact (key t ht s hs h e.symm).elim
 have i2 : InjOn v (Icc x1 (x0 + 2 * π)) := by
  have key : ∀ s ∈ Icc x1 (x0 + 2 * π), ∀ t ∈ Icc x1 (x0 + 2 * π), s < t → v s ≠ v t := by
   intro s hs t ht l e
   obtain ⟨m, hm, ne⟩ := nc s t l (by linarith [hs.1, ht.2])
   rcases lt_or_gt_of_ne ne with h | h
   ·have : t < x0 + 2 * π := by
     refine lt_of_le_of_ne ht.2 fun h' => ?_
     rw [e, h', v3, h0] at h
     linarith [(v2 m).1]
    exact dn s t m (x0 + 2 * π) l (by linarith [ht.2, hs.1]) e hm
     ⟨this, by linarith [hs.1]⟩ (by rw [v3, h0]) h
   ·have : x1 < s := by
     refine lt_of_le_of_ne hs.1 fun h' => ?_
     rw [← h', h1] at h
     linarith [(v2 m).2]
    exact up s t m (x1 + 2 * π) l (by linarith [ht.2, hs.1]) e hm
     ⟨by linarith [ht.2], by linarith⟩ (by rw [v3, h1]) h
  intro s hs t ht e
  rcases lt_trichotomy s t with h | h | h
  ·exact (key s hs t ht h e).elim
  ·exact h
  ·exact (key t ht s hs h e.symm).elim
 constructor
 ·rcases ContinuousOn.strictMonoOn_of_injOn_Icc' l1.le cv.continuousOn i1 with h | h
  ·exact h
  ·have := h (left_mem_Icc.mpr l1.le) (right_mem_Icc.mpr l1.le) l1
   rw [h0, h1] at this; linarith
 ·rcases ContinuousOn.strictMonoOn_of_injOn_Icc' l2.le cv.continuousOn i2 with h | h
  ·have := h (left_mem_Icc.mpr l2.le) (right_mem_Icc.mpr l2.le) l2
   rw [v3, h0, h1] at this; linarith
  ·exact h
theorem fold {u : ℂ → ℝ} (cu : ContinuousOn u T) (ui : u '' T = Icc 0 1)
  (nc : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ c, ∃ z ∈ T ∩ lside a b, u z ≠ c)
  (q5 : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → u a = u b → ∀ B ⊆ Icc (0:ℝ) 1 \ {u a}, IsPreconnected B →
   ¬ ((B ∩ u '' (T ∩ lside a b)).Nonempty ∧ (B ∩ u '' (T ∩ lside b a)).Nonempty)) :
  ∃ S : ℝ ≃ₜ ℝ, StrictMono S ∧ StrictMono S.symm ∧ (∀ t, S (t + 2 * π) = S t + 2 * π) ∧
   ∀ t, u (cis (S t)) = (1 - Real.cos t) / 2 := by
 have pp := Real.pi_pos
 let v : ℝ → ℝ := fun t => u (cis t)
 have cv : Continuous v := cu.comp_continuous zd26 cis_T
 have v2 : ∀ x, v (x + 2 * π) = v x := fun x => by simp only [v, cis_per]
 have q4 : ∀ x, v x ∈ Icc (0:ℝ) 1 := fun x => by rw [← ui]; exact ⟨_, cis_T x, rfl⟩
 obtain ⟨z0, v4, e0⟩ : (0:ℝ) ∈ u '' T := by rw [ui]; simp
 obtain ⟨z1, w4, e1⟩ : (1:ℝ) ∈ u '' T := by rw [ui]; simp
 obtain ⟨x0, -, rfl⟩ := ze7 0 v4
 obtain ⟨x1, ⟨l1, l2⟩, rfl⟩ := ze7 x0 w4
 have l1 : x0 < x1 := lt_of_le_of_ne l1 fun h => by
  rw [← h, e0] at e1; exact zero_ne_one e1
 obtain ⟨m1, m2⟩ := zd29 cv v2 q4 e0 e1 l1 l2 (by
   intro s t h1 h2
   obtain ⟨z, hz, ne⟩ := nc _ (cis_T t) _ (cis_T s) (cis_ne h1 h2) (v s)
   obtain ⟨x, hx, rfl⟩ := zb29 h1 h2 hz
   exact ⟨x, hx, ne⟩) (by
   intro s t h1 h2 e B hB pB m hm n hn a b
   refine q5 _ (cis_T t) _ (cis_T s) (cis_ne h1 h2) e.symm B ?_ pB
    ⟨⟨_, a, _, zf19 hm.1 hm.2 h2, rfl⟩, ⟨_, b, cis n, ?_, rfl⟩⟩
   ·have : u (cis t) = v s := e.symm
    rw [this]; exact hB
   ·have := zf19 hn.1 hn.2 (by linarith : s + 2 * π < t + 2 * π)
    rwa [cis_per] at this)
 have r1 : ∀ x, 1 - 2 * v x ∈ Icc (-1:ℝ) 1 := fun x => by
  have := q4 x
  constructor <;> linarith [this.1, this.2]
 let W : ℝ → ℝ := fun x => if x ≤ x1 then Real.arccos (1 - 2 * v x)
  else 2 * π - Real.arccos (1 - 2 * v x)
 have w3 : ∀ x, x1 < x → x ≤ x0 + 2 * π → Real.arccos (1 - 2 * v x) < π := by
  intro x h1 h2
  have h3 := m2 (left_mem_Icc.mpr l2.le) ⟨h1.le, h2⟩ h1
  have h4 : v x1 = 1 := e1
  have := Real.strictAntiOn_arccos (a := -1) (by simp) (r1 x) (by linarith)
  rwa [Real.arccos_neg_one] at this
 have mo : StrictMonoOn W (Ico x0 (x0 + 2 * π)) := by
  intro x hx y hy h
  simp only [W]
  split_ifs with h1 h2 h2
  ·have := m1 ⟨hx.1, h1⟩ ⟨hy.1, h2⟩ h
   exact Real.strictAntiOn_arccos (r1 y) (r1 x) (by linarith)
  ·have := w3 y (not_le.mp h2) hy.2.le
   have := Real.arccos_le_pi (1 - 2 * v x)
   linarith
  ·linarith
  ·have := m2 ⟨(not_le.mp h1).le, hx.2.le⟩ ⟨(not_le.mp h2).le, hy.2.le⟩ h
   have := Real.strictAntiOn_arccos (r1 x) (r1 y) (by linarith)
   linarith
 have im : W '' Ico x0 (x0 + 2 * π) = Ico 0 (2 * π) := by
  ext θ
  constructor
  ·rintro ⟨x, hx, rfl⟩
   simp only [W]
   have h3 := Real.arccos_nonneg (1 - 2 * v x)
   have h4 := Real.arccos_le_pi (1 - 2 * v x)
   split_ifs with h
   ·exact ⟨h3, by linarith⟩
   ·refine ⟨by linarith, ?_⟩
    have h5 := m2 ⟨(not_le.mp h).le, hx.2.le⟩ (right_mem_Icc.mpr l2.le) hx.2
    have h6 : v (x0 + 2 * π) = 0 := (v2 x0).trans e0
    have : 0 < Real.arccos (1 - 2 * v x) := Real.arccos_pos.mpr (by linarith)
    linarith
  ·intro v3
   have hc : (1 - Real.cos θ) / 2 ∈ Icc (0:ℝ) 1 := by
    have h1 := Real.cos_le_one θ
    have h2 := Real.neg_one_le_cos θ
    constructor <;> linarith
   rcases le_or_gt θ π with h | h
   ·have := intermediate_value_Icc l1.le cv.continuousOn
    rw [show v x0 = 0 from e0, show v x1 = 1 from e1] at this
    obtain ⟨x, hx, e⟩ := this hc
    refine ⟨x, ⟨hx.1, by linarith [hx.2]⟩, ?_⟩
    simp only [W]
    rw [if_pos hx.2, e, show 1 - 2 * ((1 - Real.cos θ) / 2) = Real.cos θ by ring,
     Real.arccos_cos v3.1 h]
   ·have := intermediate_value_Icc' l2.le cv.continuousOn
    rw [v2, show v x0 = 0 from e0, show v x1 = 1 from e1] at this
    obtain ⟨x, hx, e⟩ := this hc
    have e2 : Real.arccos (1 - 2 * v x) = 2 * π - θ := by
     rw [e, show 1 - 2 * ((1 - Real.cos θ) / 2) = Real.cos θ by ring, ← Real.cos_two_pi_sub,
      Real.arccos_cos (by linarith [v3.2]) (by linarith)]
    have n1 : x1 < x := by
     refine lt_of_le_of_ne hx.1 fun h' => ?_
     rw [← h', show v x1 = 1 from e1, show (1:ℝ) - 2 * 1 = -1 by norm_num,
      Real.arccos_neg_one] at e2
     linarith
    have n2 : x < x0 + 2 * π := by
     refine lt_of_le_of_ne hx.2 fun h' => ?_
     rw [h', v2, show v x0 = 0 from e0, mul_zero, sub_zero, Real.arccos_one] at e2
     linarith [v3.2]
    refine ⟨x, ⟨by linarith, n2⟩, ?_⟩
    simp only [W]
    rw [if_neg (not_le.mpr n1), e2]; ring
 obtain ⟨S, s1, s2, s3, s4⟩ := zc29 Real.two_pi_pos mo im
 refine ⟨S.symm, s2, s1, s3, fun t => ?_⟩
 obtain ⟨n, hn, e⟩ := s4 (S.symm t)
 rw [S.apply_symm_apply] at e
 set x := S.symm t - n * (2 * π)
 have e3 : u (cis (S.symm t)) = v x := by simp only [v, x, cis_sub]
 rw [e3, e]
 have e4 : Real.cos (W x + n * (2 * π)) = Real.cos (W x) := Real.cos_add_int_mul_two_pi _ _
 rw [e4]
 have e5 : Real.cos (W x) = 1 - 2 * v x := by
  simp only [W]
  split_ifs
  ·exact Real.cos_arccos (r1 x).1 (r1 x).2
  ·rw [Real.cos_two_pi_sub]; exact Real.cos_arccos (r1 x).1 (r1 x).2
 rw [e5]; ring
theorem radial {S : ℝ ≃ₜ ℝ} (mS : StrictMono S) (pS : ∀ t, S (t + 2 * π) = S t + 2 * π) :
  ∃ H : ℂ ≃ₜ ℂ, (∀ z, ‖H z‖ = ‖z‖) ∧ (∀ z, ‖z‖ ≤ 1 / 2 → H z = z) ∧
   ∀ t, H (cis t) = cis (S t) := by
 have pp := Real.pi_pos
 let d : ℝ → ℝ := fun t => S t - t
 have pd : Function.Periodic d (2 * π) := fun t => by simp only [d, pS]; ring
 have cd : Continuous d := S.continuous.sub continuous_id
 let dA : Real.Angle → ℝ := pd.lift
 have q4 : Continuous dA := cd.quotient_liftOn' _
 let l : ℝ → ℝ := fun r => max 0 (min 1 (2 * r - 1))
 have cl : Continuous l := by fun_prop
 have l0 : ∀ r, 0 ≤ l r := fun r => le_max_left _ _
 have l1 : ∀ r, l r ≤ 1 := fun r => max_le zero_le_one (min_le_left _ _)
 let F : ℂ → ℂ := fun z => z * cis (l ‖z‖ * dA (z.arg : Real.Angle))
 let G : ℝ → ℝ → ℝ := fun r t => t + l r * d t
 have v2 : ∀ t, ‖cis t‖ = 1 := fun t => by simpa using cis_T t
 have nF : ∀ z, ‖F z‖ = ‖z‖ := fun z => by simp only [F]; rw [norm_mul, v2, mul_one]
 have ca : ∀ a b, cis (a + b) = cis a * cis b := by
  intro a b
  unfold cis
  rw [← Complex.exp_add]; push_cast; ring_nf
 have F0 : ∀ z, ‖z‖ ≤ 1 / 2 → F z = z := by
  intro z hz
  have : l ‖z‖ = 0 := by
   simp only [l]
   exact max_eq_left ((min_le_right _ _).trans (by linarith))
  simp only [F]
  rw [this]; simp [cis]
 have FG : ∀ r t : ℝ, 0 < r → F (r * cis t) = r * cis (G r t) := by
  intro r t hr
  have h1 : ‖(r : ℂ) * cis t‖ = r := by
   rw [norm_mul, v2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have h2 : ((((r : ℂ) * cis t).arg : ℝ) : Real.Angle) = (t : Real.Angle) := by
   have h3 : cis t = Real.Angle.cos (t : Real.Angle) + Real.Angle.sin (t : Real.Angle) * Complex.I := by
    simp [cis, Complex.exp_mul_I, Real.Angle.cos_coe, Real.Angle.sin_coe]
   rw [h3]
   exact Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr (t : Real.Angle)
  have h4 : dA (t : Real.Angle) = d t := rfl
  simp only [F, G]
  rw [h1, h2, h4, ca]; ring
 have Ge : ∀ r t, G r t = (1 - l r) * t + l r * S t := fun r t => by simp only [G, d]; ring
 have Gm : ∀ r, StrictMono (G r) := by
  intro r x y h
  have h2 := mS h
  rw [Ge, Ge]
  rcases (l0 r).eq_or_lt with h3 | h3
  ·rw [← h3]; simpa using h
  ·have a1 := mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr (l1 r))
   have a2 := mul_lt_mul_of_pos_left h2 h3
   linarith
 have Gp : ∀ r t, G r (t + 2 * π) = G r t + 2 * π := fun r t => by rw [Ge, Ge, pS]; ring
 have Gs : ∀ r θ, ∃ t, G r t = θ := by
  intro r θ
  have cG : Continuous (G r) := continuous_id.add (continuous_const.mul cd)
  refine mem_range_of_exists_le_of_exists_ge cG ⟨min θ (S.symm θ), ?_⟩ ⟨max θ (S.symm θ), ?_⟩
  ·rw [Ge]
   have a1 := mul_le_mul_of_nonneg_left (min_le_left θ (S.symm θ)) (sub_nonneg.mpr (l1 r))
   have a2 := mul_le_mul_of_nonneg_left (mS.monotone (min_le_right θ (S.symm θ))) (l0 r)
   rw [S.apply_symm_apply] at a2
   linarith
  ·rw [Ge]
   have a1 := mul_le_mul_of_nonneg_left (le_max_left θ (S.symm θ)) (sub_nonneg.mpr (l1 r))
   have a2 := mul_le_mul_of_nonneg_left (mS.monotone (le_max_right θ (S.symm θ))) (l0 r)
   rw [S.apply_symm_apply] at a2
   linarith
 have v3 : ∀ z : ℂ, z = ‖z‖ * cis z.arg := fun z => (Complex.norm_mul_exp_arg_mul_I z).symm
 have iF : Function.Injective F := by
  intro z w h
  have h1 : ‖z‖ = ‖w‖ := by rw [← nF z, ← nF w, h]
  rcases (norm_nonneg z).eq_or_lt with h2 | h2
  ·rw [norm_eq_zero.mp h2.symm, norm_eq_zero.mp (h1.symm.trans h2.symm)]
  ·have h3 : cis w.arg ∈ T := cis_T _
   obtain ⟨s, hs, e⟩ := ze7 z.arg h3
   have hz := v3 z
   have hw := v3 w
   rw [← e, ← h1] at hw
   have h4 := h
   rw [hz, hw, FG _ _ h2, FG _ _ h2] at h4
   have h5 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h2.ne') h4
   rcases hs.1.eq_or_lt with h6 | h6
   ·rw [hz, hw, ← h6]
   ·refine (cis_ne (Gm ‖z‖ h6) ?_ h5.symm).elim
    rw [← Gp]; exact Gm _ hs.2
 have sF : Function.Surjective F := by
  intro z
  rcases (norm_nonneg z).eq_or_lt with h2 | h2
  ·refine ⟨0, ?_⟩
   rw [norm_eq_zero.mp h2.symm]; simp [F]
  ·obtain ⟨t, ht⟩ := Gs ‖z‖ z.arg
   refine ⟨‖z‖ * cis t, ?_⟩
   rw [FG _ _ h2, ht]; exact (v3 z).symm
 have cF : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  ·subst hz
   refine continuousAt_id.congr ?_
   filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1 / 2)] with w hw
   exact (F0 w (mem_ball_zero_iff.mp hw).le).symm
  ·refine continuousAt_id.mul (zd26.continuousAt.comp
    ((cl.comp continuous_norm).continuousAt.mul ?_))
   exact ContinuousAt.comp (g := dA) (f := fun z : ℂ => ((z.arg : ℝ) : Real.Angle))
    q4.continuousAt (Complex.continuousAt_arg_coe_angle hz)
 have w3 : IsClosedMap F := by
  refine IsProperMap.isClosedMap (isProperMap_iff_tendsto_cocompact.mpr ⟨cF, ?_⟩)
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  simpa only [nF] using tendsto_norm_cobounded_atTop
 refine ⟨(Equiv.ofBijective F ⟨iF, sF⟩).toHomeomorphOfContinuousClosed cF w3, nF, F0,
  fun t => ?_⟩
 have := FG 1 t one_pos
 have h1 : l 1 = 1 := by simp only [l]; norm_num
 rw [Ge, h1] at this
 change F (cis t) = _
 simpa using this
end OMA.S_mo_428998.Flat.Col
namespace OMA.S_mo_428998.Flat.Col
open Set Metric Topology Filter Disk
open scoped ComplexConjugate OnePoint
open Complex (sub_re sub_im mul_re mul_im conj_re conj_im one_re one_im)
noncomputable def mobius (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)
lemma mobius_denom_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
  1 - conj a * z ≠ 0 := by
 intro h
 have h1 : conj a * z = 1 := sub_eq_zero.mp h |>.symm
 have v2 : ‖conj a * z‖ = 1 := by rw [h1, norm_one]
 rw [norm_mul, Complex.norm_conj] at v2
 have v3 : ‖a‖ * ‖z‖ < 1 := by
  nlinarith [norm_nonneg a, norm_nonneg z]
 linarith
lemma mobius_norm_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
  ‖mobius a z‖ < 1 := by
 have hd : 1 - conj a * z ≠ 0 := mobius_denom_ne_zero ha hz
 rw [mobius, norm_div, div_lt_one (norm_pos_iff.mpr hd)]
 have q4 : ‖z - a‖ ^ 2 < ‖1 - conj a * z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have v2 : Complex.normSq (1 - conj a * z) - Complex.normSq (z - a) =
    (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
   simp only [Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
    conj_re, conj_im, one_re, one_im, ← Complex.normSq_eq_norm_sq]
   ring
  have v3 : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
   have v4 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
   have w3 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
   nlinarith
  linarith
 nlinarith [norm_nonneg (z - a), norm_nonneg (1 - conj a * z)]
lemma mobius_mapsTo_ball {a : ℂ} (ha : ‖a‖ < 1) :
  MapsTo (mobius a) (ball 0 1) (ball 0 1) := fun _ hz =>
 mem_ball_zero_iff.mpr (mobius_norm_lt_one ha (mem_ball_zero_iff.mp hz))
lemma mobius_neg_comp {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
  mobius (-a) (mobius a z) = z := by
 have v3 : 1 - conj a * z ≠ 0 := mobius_denom_ne_zero ha hz
 have q4 : (1 : ℂ) - conj a * a ≠ 0 := mobius_denom_ne_zero ha ha
 simp only [mobius, map_neg, neg_mul, sub_neg_eq_add]
 have v2 : (z - a) / (1 - conj a * z) + a = z * (1 - conj a * a) / (1 - conj a * z) := by
  rw [div_add' _ _ _ v3]
  congr 1
  ring
 have w3 : 1 + conj a * ((z - a) / (1 - conj a * z)) =
   (1 - conj a * a) / (1 - conj a * z) := by
  rw [mul_div_assoc', one_add_div v3]
  congr 1
  ring
 rw [v2, w3, div_div_div_cancel_right₀ v3, mul_div_cancel_right₀ z q4]
theorem ze23 (b : ℂ) : ∃ i : OnePoint ℂ ≃ₜ OnePoint ℂ, i ∞ = (b : OnePoint ℂ) ∧
  i ((0:ℂ) : OnePoint ℂ) = ∞ ∧ ∀ w : ℂ, w ≠ 0 → i (w : OnePoint ℂ) = ((b + w⁻¹ : ℂ) : OnePoint ℂ) := by
 classical
 let f : OnePoint ℂ → OnePoint ℂ := fun x =>
  x.elim (b : OnePoint ℂ) (fun w => if w = 0 then ∞ else ((b + w⁻¹ : ℂ) : OnePoint ℂ))
 let g : OnePoint ℂ → OnePoint ℂ := fun x =>
  x.elim ((0:ℂ) : OnePoint ℂ) (fun w => if w = b then ∞ else (((w - b)⁻¹ : ℂ) : OnePoint ℂ))
 have f1 : f ∞ = b := rfl
 have f2 : ∀ w : ℂ, f w = if w = 0 then ∞ else ((b + w⁻¹ : ℂ) : OnePoint ℂ) := fun w => rfl
 have g1 : g ∞ = ((0:ℂ) : OnePoint ℂ) := rfl
 have g2 : ∀ w : ℂ, g w = if w = b then ∞ else (((w - b)⁻¹ : ℂ) : OnePoint ℂ) := fun w => rfl
 have gf : ∀ x, g (f x) = x := by
  intro x
  induction x using OnePoint.rec with
  | infty => rw [f1, g2, if_pos rfl]
  | coe w =>
   by_cases h : w = 0
   ·rw [f2, if_pos h, g1, h]
   ·rw [f2, if_neg h, g2, if_neg (by simpa using h)]; simp
 have fg : ∀ x, f (g x) = x := by
  intro x
  induction x using OnePoint.rec with
  | infty => rw [g1, f2, if_pos rfl]
  | coe w =>
   by_cases h : w = b
   ·rw [g2, if_pos h, f1, h]
   ·rw [g2, if_neg h, f2, if_neg (by simpa using sub_ne_zero.mpr h)]; simp
 have cf : Continuous f := by
  rw [OnePoint.continuous_iff]
  constructor
  ·rw [f1, Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
   have h1 : Tendsto (fun w : ℂ => ((b + w⁻¹ : ℂ) : OnePoint ℂ)) (Bornology.cobounded ℂ)
     (𝓝 ((b + 0 : ℂ) : OnePoint ℂ)) :=
    (OnePoint.continuous_coe.tendsto _).comp (tendsto_const_nhds.add tendsto_inv₀_cobounded)
   rw [add_zero] at h1
   refine h1.congr' ?_
   filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (0:ℝ)] with w hw
   rw [f2, if_neg (norm_pos_iff.mp hw)]
  ·rw [continuous_iff_continuousAt]
   intro w
   by_cases h : w = 0
   ·subst h
    rw [continuousAt_iff_punctured_nhds]
    have h1 : Tendsto (fun w : ℂ => ((b + w⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 ∞) := by
     refine OnePoint.tendsto_coe_infty.comp ?_
     rw [Filter.coclosedCompact_eq_cocompact]
     refine (Homeomorph.addLeft b).isClosedEmbedding.tendsto_cocompact.comp ?_
     rw [← Metric.cobounded_eq_cocompact]
     exact tendsto_inv₀_nhdsNE_zero
    rw [f2, if_pos rfl]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [f2, if_neg (show w ≠ 0 from hw)]
   ·have h1 : ContinuousAt (fun w : ℂ => ((b + w⁻¹ : ℂ) : OnePoint ℂ)) w :=
     OnePoint.continuous_coe.continuousAt.comp (continuousAt_const.add (continuousAt_inv₀ h))
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with w hw
    rw [f2, if_neg hw]
 refine ⟨Continuous.homeoOfEquivCompactToT2 (f := ⟨f, g, gf, fg⟩) cf, f1,
  (f2 0).trans (if_pos rfl), fun w hw => (f2 w).trans (if_neg hw)⟩
theorem ext_map {A : Set ℂ} (cA : IsCompact A) (pA : IsPreconnected A) {b a1 : ℂ} (hb : b ∈ A)
  (v5 : a1 ∈ A) (ne : a1 ≠ b)
  (q4 : IsPreconnected (((↑) : ℂ → OnePoint ℂ) '' A)ᶜ) {i : OnePoint ℂ ≃ₜ OnePoint ℂ}
  (i1 : i ∞ = (b : OnePoint ℂ)) (i0 : i ((0:ℂ) : OnePoint ℂ) = ∞)
  (i2 : ∀ w : ℂ, w ≠ 0 → i (w : OnePoint ℂ) = ((b + w⁻¹ : ℂ) : OnePoint ℂ)) :
  ∃ (W : Set ℂ) (φ ψ s : ℂ → ℂ), W = {w : ℂ | i w ∈ (((↑) : ℂ → OnePoint ℂ) '' A)ᶜ} ∧
   IsOpen W ∧ (0:ℂ) ∈ W ∧
   DifferentiableOn ℂ φ D ∧ DifferentiableOn ℂ ψ W ∧ MapsTo φ D W ∧ MapsTo ψ W D ∧
   LeftInvOn ψ φ D ∧ RightInvOn ψ φ W ∧ φ 0 = 0 ∧ DifferentiableOn ℂ s W ∧
   (a1 - b)⁻¹ ∉ W ∧ ∀ w ∈ W, s w ^ 2 = w - (a1 - b)⁻¹ := by
 let A' : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' A
 have v4 : IsClosed A' := (cA.image OnePoint.continuous_coe).isClosed
 let W : Set ℂ := {w : ℂ | i w ∈ A'ᶜ}
 have oW : IsOpen W := v4.isOpen_compl.preimage (i.continuous.comp OnePoint.continuous_coe)
 have W0 : (0:ℂ) ∈ W := by
  change i _ ∉ A'
  rw [i0]; rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty x hx
 have eW : ((↑) : ℂ → OnePoint ℂ) '' W = i ⁻¹' A'ᶜ := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
   constructor
   ·rintro ⟨x, -, hx⟩; exact (OnePoint.coe_ne_infty x hx).elim
   ·intro h; exact (h (by rw [i1]; exact ⟨b, hb, rfl⟩)).elim
  | coe w =>
   constructor
   ·rintro ⟨x, hx, e⟩; rw [← OnePoint.coe_injective e]; exact hx
   ·intro h; exact ⟨w, h, rfl⟩
 have cW : IsConnected W := by
  refine ⟨⟨0, W0⟩, ?_⟩
  rw [← OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image, eW]
  exact i.isPreconnected_preimage.mpr q4
 have nc : ModRiemann.za5 W := by
  apply ModRiemann.ze2
  rw [eW, ← preimage_compl, compl_compl]
  exact i.isConnected_preimage.mpr ⟨⟨_, b, hb, rfl⟩,
   pA.image _ OnePoint.continuous_coe.continuousOn⟩
 have ab := sub_ne_zero.mpr ne
 have na : (a1 - b)⁻¹ ∉ W := by
  intro h
  refine h ?_
  rw [i2 _ (inv_ne_zero ab)]
  exact ⟨a1, v5, by simp⟩
 have sq := fun g (d : DifferentiableOn ℂ g W) n =>
  ModRiemann.zf2 oW cW nc d n
 obtain ⟨φ, ψ, q5, w4, w5, v3, l, r, -, -⟩ := ModRiemann.zd5 oW cW
  (fun h => na (by rw [h]; trivial)) sq
 obtain ⟨s, ds, hs⟩ := sq (fun w => w - (a1 - b)⁻¹) (by fun_prop)
  (fun w hw h => na (by rw [← sub_eq_zero.mp h]; exact hw))
 let z0 := ψ 0
 have w3 : ‖z0‖ < 1 := mem_ball_zero_iff.mp (v3 W0)
 have v2 : ‖-z0‖ < 1 := by rwa [norm_neg]
 have dm : ∀ a : ℂ, ‖a‖ < 1 → DifferentiableOn ℂ (mobius a) D := by
  intro a ha z hz
  unfold mobius
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.div (by fun_prop) (by fun_prop)
   (mobius_denom_ne_zero ha (mem_ball_zero_iff.mp hz)))
 have m0 : mobius (-z0) 0 = z0 := by simp [mobius]
 refine ⟨W, φ ∘ mobius (-z0), mobius z0 ∘ ψ, s, rfl, oW, W0,
  q5.comp (dm _ v2) (mobius_mapsTo_ball v2), (dm _ w3).comp w4 v3,
  w5.comp (mobius_mapsTo_ball v2), (mobius_mapsTo_ball w3).comp v3, ?_, ?_, ?_, ds, na, hs⟩
 ·intro z hz
  have h1 := mobius_mapsTo_ball v2 hz
  simp only [Function.comp]
  rw [l h1]
  have := mobius_neg_comp v2 (mem_ball_zero_iff.mp hz)
  rwa [neg_neg] at this
 ·intro w hw
  simp only [Function.comp]
  rw [mobius_neg_comp w3 (mem_ball_zero_iff.mp (v3 hw))]
  exact r hw
 ·simp only [Function.comp]
  rw [m0]; exact r W0
lemma away {W : Set ℂ} (oW : IsOpen W) (W0 : (0:ℂ) ∈ W) {s : ℂ → ℂ} (ds : DifferentiableOn ℂ s W)
  {a : ℂ} (na : a ∉ W) (hs : ∀ w ∈ W, s w ^ 2 = w - a) :
  ∃ ρ > 0, ∀ w ∈ W, ρ ≤ ‖s w + s 0‖ := by
 have a0 : a ≠ 0 := fun h => na (h ▸ W0)
 have c0 : s 0 ≠ 0 := by
  intro h
  have := hs 0 W0
  rw [h] at this
  apply a0
  linear_combination this
 have np : 0 < ‖s 0‖ / 2 := by have := norm_pos_iff.mpr c0; positivity
 have e0 : s 0 ^ 2 + a = 0 := by rw [hs 0 W0]; ring
 have ct : ContinuousAt (fun v : ℂ => v ^ 2 + a) (s 0) := by fun_prop
 have t1 : Tendsto (fun v : ℂ => v ^ 2 + a) (𝓝 (s 0)) (𝓝 0) := by
  have := ct.tendsto
  rwa [e0] at this
 have t2 : Tendsto (fun v : ℂ => s (v ^ 2 + a)) (𝓝 (s 0)) (𝓝 (s 0)) :=
  ((ds.differentiableAt (oW.mem_nhds W0)).continuousAt.tendsto).comp t1
 have ev := (t1.eventually (oW.mem_nhds W0)).and (t2.eventually (ball_mem_nhds (s 0) np))
 obtain ⟨ρ, v2, h⟩ := Metric.eventually_nhds_iff.mp (ev.and (ball_mem_nhds (s 0) np))
 refine ⟨ρ, v2, fun w hw => ?_⟩
 by_contra hc
 rw [not_le] at hc
 have e1 : (-s w) ^ 2 + a = w := by rw [neg_sq, hs w hw]; ring
 have h1 := h (y := -s w) (by
  rw [dist_eq_norm, show -s w - s 0 = -(s w + s 0) by ring, norm_neg]; exact hc)
 obtain ⟨⟨-, h2⟩, h3⟩ := h1
 rw [e1] at h2
 have h2 : ‖s w - s 0‖ < ‖s 0‖ / 2 := by rw [← dist_eq_norm]; exact h2
 have h3 : ‖-s w - s 0‖ < ‖s 0‖ / 2 := by rw [← dist_eq_norm]; exact h3
 have h4 := norm_add_le (s w - s 0) (-s w - s 0)
 rw [show s w - s 0 + (-s w - s 0) = -(2 * s 0) by ring, norm_neg, norm_mul] at h4
 simp at h4
 linarith
theorem coord {W : Set ℂ} (oW : IsOpen W) (W0 : (0:ℂ) ∈ W) {φ s : ℂ → ℂ}
  (v3 : DifferentiableOn ℂ φ D) (v2 : MapsTo φ D W) (q4 : InjOn φ D)
  (ds : DifferentiableOn ℂ s W) {a : ℂ} (na : a ∉ W) (hs : ∀ w ∈ W, s w ^ 2 = w - a)
  (i : OnePoint ℂ ≃ₜ OnePoint ℂ) :
  ∃ (Θ : ℂ → OnePoint ℂ) (H : ℂ → ℂ) (M : ℝ), Continuous Θ ∧ DifferentiableOn ℂ H D ∧
   InjOn H D ∧ (∀ z ∈ D, ‖H z‖ ≤ M) ∧ (∀ z ∈ D, Θ (H z) = i (φ z)) ∧
   ∀ x, ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ v, F v = 0 ↔ Θ v = x := by
 obtain ⟨ρ, w3, aw⟩ := away oW W0 ds na hs
 obtain ⟨k, -, k0, k2⟩ := ze23 0
 have k2 : ∀ w : ℂ, w ≠ 0 → k (w : OnePoint ℂ) = ((w⁻¹ : ℂ) : OnePoint ℂ) := fun w hw => by
  rw [k2 w hw, zero_add]
 let c := s 0
 let P : ℂ → ℂ := fun w => a + (w - c) ^ 2
 have cP : Continuous P := by fun_prop
 have cQ : Continuous (OnePoint.map P) := by
  refine OnePoint.continuous_map cP ?_
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun w : ℂ => ‖w - c‖) (Bornology.cobounded ℂ) atTop := by
   have := tendsto_dist_right_cobounded_atTop c
   simpa only [dist_eq_norm] using this
  have h2 : Tendsto (fun w : ℂ => ‖w - c‖ ^ 2 - ‖a‖) (Bornology.cobounded ℂ) atTop :=
   tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp h1)
  refine tendsto_atTop_mono (fun w => ?_) h2
  have := norm_sub_le (P w) a
  rw [show P w - a = (w - c) ^ 2 by simp only [P]; ring, norm_pow] at this
  linarith
 let Θ : ℂ → OnePoint ℂ := fun v => i (OnePoint.map P (k v))
 have nz : ∀ z ∈ D, s (φ z) + c ≠ 0 := fun z hz h => by
  have := aw _ (v2 hz)
  rw [h, norm_zero] at this
  linarith
 refine ⟨Θ, fun z => (s (φ z) + c)⁻¹, ρ⁻¹,
  i.continuous.comp (cQ.comp (k.continuous.comp OnePoint.continuous_coe)), ?_, ?_, ?_, ?_, ?_⟩
 ·exact ((ds.comp v3 v2).add_const c).inv nz
 ·intro x hx y hy h
  have h1 : s (φ x) = s (φ y) := add_right_cancel (inv_injective h)
  apply q4 hx hy
  have e1 := hs _ (v2 hx)
  have e2 := hs _ (v2 hy)
  rw [h1, e2] at e1
  linear_combination -e1
 ·intro z hz
  rw [norm_inv]
  exact inv_anti₀ w3 (aw _ (v2 hz))
 ·intro z hz
  simp only [Θ]
  rw [k2 _ (inv_ne_zero (nz z hz)), OnePoint.map_some, inv_inv]
  have : P (s (φ z) + c) = φ z := by
   simp only [P]
   rw [add_sub_cancel_right, hs _ (v2 hz)]; ring
  rw [this]
 ·intro x
  obtain ⟨y, rfl⟩ := i.surjective x
  induction y using OnePoint.rec with
  | infty =>
   refine ⟨fun v => v, differentiable_id, fun v => ?_⟩
   simp only [Θ]
   rw [i.injective.eq_iff]
   constructor
   ·rintro rfl; rw [k0]; rfl
   ·intro h
    by_contra hv
    rw [k2 v hv, OnePoint.map_some] at h
    exact OnePoint.coe_ne_infty _ h
  | coe q =>
   refine ⟨fun v => v ^ 2 * (a - q) + (1 - c * v) ^ 2, by fun_prop, fun v => ?_⟩
   simp only [Θ]
   rw [i.injective.eq_iff]
   by_cases hv : v = 0
   ·subst hv
    rw [k0]
    constructor
    ·intro h; simp at h
    ·intro h; exact (OnePoint.infty_ne_coe _ h).elim
   ·rw [k2 v hv, OnePoint.map_some, OnePoint.coe_injective.eq_iff]
    have e : v ^ 2 * (a - q) + (1 - c * v) ^ 2 = v ^ 2 * (P v⁻¹ - q) := by
     simp only [P]; field_simp; ring
    rw [e, mul_eq_zero, sub_eq_zero]
    simp [hv]
theorem zf31 {Θ : ℂ → S2} (w7 : Continuous Θ) {H : ℂ → ℂ} {M : ℝ}
  (dH : DifferentiableOn ℂ H D) (iH : InjOn H D) (b : ∀ z ∈ D, ‖H z‖ ≤ M) :
  Shell (fun z : D => Θ (H z)) := by
 intro ζ w8 v4 q7 ε v8
 have v7 : UniformContinuousOn Θ (closedBall 0 M) :=
  (isCompact_closedBall (0 : ℂ) M).uniformContinuousOn_of_continuous
   w7.continuousOn
 rw [Metric.uniformContinuousOn_iff] at v7
 obtain ⟨η, q4, q8⟩ := v7 ε v8
 let C : ℝ := 2 * Real.pi * (Real.pi * M ^ 2) / η ^ 2 + 1
 have w5 : 0 < C := by positivity
 let δ : ℝ := min (1 / 8) (min (v4 ^ 2 / 4) (Real.exp (-C)))
 have v2 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (Real.exp_pos _))
 have v5 : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
 have v3 : δ ≤ Real.exp (-C) := le_trans (min_le_right _ _) (min_le_right _ _)
 have q5 : Real.sqrt δ < v4 := by
  have h1 : δ ≤ v4 ^ 2 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : δ < v4 ^ 2 := by nlinarith
  have h3 : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt v2.le
  nlinarith [Real.sqrt_nonneg δ]
 have w3 : C ≤ Real.log (1 / δ) := by
  have h1 : Real.exp C ≤ 1 / δ := by
   rw [le_div_iff₀ v2]
   calc
    Real.exp C * δ ≤ Real.exp C * Real.exp (-C) :=
      mul_le_mul_of_nonneg_left v3 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
   C = Real.log (Real.exp C) := (Real.log_exp C).symm
   _ ≤ Real.log (1 / δ) := Real.log_le_log (Real.exp_pos C) h1
 have w4 : 0 < Real.log (1 / δ) := lt_of_lt_of_le w5 w3
 have q6 : 2 * Real.pi * (Real.pi * M ^ 2) / Real.log (1 / δ) < η ^ 2 := by
  rw [div_lt_iff₀ w4]
  have v6 : 0 ≤ 2 * Real.pi * (Real.pi * M ^ 2) := by positivity
  have h1 : 2 * Real.pi * (Real.pi * M ^ 2) / η ^ 2 < Real.log (1 / δ) := by
   dsimp [C] at w3; linarith
  have := (div_lt_iff₀ (sq_pos_of_pos q4)).mp h1
  nlinarith
 obtain ⟨r, hr, w6⟩ :=
  ModHardy.za14 dH iH b w8 v2 v5 q4 q6
 refine ⟨r, ⟨lt_trans v2 hr.1, lt_trans hr.2 q5⟩, fun z w hz hw => ?_⟩
 exact q8 _ (by simpa [mem_closedBall] using b z z.2)
  _ (by simpa [mem_closedBall] using b w w.2)
  (by rw [dist_eq_norm]; exact w6 z ⟨z.2,hz⟩ w ⟨w.2,hw⟩)
end OMA.S_mo_428998.Flat.Col
namespace OMA.S_mo_428998.Flat.Col
open Set Metric Topology Filter Disk
open scoped ComplexConjugate NNReal
theorem ze29 {g : ℂ → ℂ} {c : ℂ} (hg : HasStrictDerivAt g c 0) (g0 : g 0 = 0) (hc : c ≠ 0) :
  ∃ N : ℂ ≃ₜ ℂ, N 0 = 0 ∧ (∀ z, ‖N z‖ < 1 ↔ ‖z‖ < 1) ∧ (∀ z, 1 / 2 ≤ ‖z‖ → N z = z) ∧
   ∃ r > 0, ∀ z, ‖z‖ < r → g z = c * N z := by
 let m : ℂ → ℂ := fun z => c⁻¹ * g z - z
 have hm : HasStrictDerivAt m 0 0 := by
  have := (hg.const_mul c⁻¹).sub (hasStrictDerivAt_id (0:ℂ))
  rw [inv_mul_cancel₀ hc, sub_self] at this
  exact this
 have m0 : m 0 = 0 := by simp [m, g0]
 obtain ⟨V, hV, lV⟩ := hm.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt (1 / 6 : ℝ≥0)
  (by simp)
 obtain ⟨w4, q4, sV⟩ := Metric.mem_nhds_iff.mp hV
 let ρ := min w4 (1 / 2)
 have v2 : 0 < ρ := lt_min q4 (by norm_num)
 have ml : ∀ x y, ‖x‖ < ρ → ‖y‖ < ρ → ‖m x - m y‖ ≤ 1 / 6 * ‖x - y‖ := by
  intro x y hx hy
  have := lV.dist_le_mul x (sV (mem_ball_zero_iff.mpr (hx.trans_le (min_le_left _ _))))
   y (sV (mem_ball_zero_iff.mpr (hy.trans_le (min_le_left _ _))))
  rw [dist_eq_norm, dist_eq_norm] at this
  simpa using this
 have m1 : ∀ x, ‖x‖ < ρ → ‖m x‖ ≤ 1 / 6 * ‖x‖ := by
  intro x hx
  have := ml x 0 hx (by simpa using v2)
  rwa [m0, sub_zero, sub_zero] at this
 let χ : ℂ → ℝ := fun z => max 0 (min 1 (2 * (ρ - ‖z‖) / ρ))
 have q5 : ∀ z, 0 ≤ χ z := fun z => le_max_left _ _
 have q6 : ∀ z, χ z ≤ 1 := fun z => max_le zero_le_one (min_le_left _ _)
 have v3 : ∀ z, ρ ≤ ‖z‖ → χ z = 0 := by
  intro z hz
  refine max_eq_left ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) v2.le
 have v6 : ∀ z, ‖z‖ ≤ ρ / 2 → χ z = 1 := by
  intro z hz
  have : 1 ≤ 2 * (ρ - ‖z‖) / ρ := by rw [le_div_iff₀ v2]; linarith
  simp only [χ]
  rw [min_eq_left this]; exact max_eq_right zero_le_one
 have w5 : ∀ z, ‖z‖ ≤ ρ → χ z ≤ 2 * (ρ - ‖z‖) / ρ := by
  intro z hz
  exact max_le (div_nonneg (by linarith) v2.le) (min_le_right _ _)
 have v5 : ∀ x y, |χ x - χ y| ≤ 2 / ρ * ‖x - y‖ := by
  intro x y
  have h1 : |χ x - χ y| ≤ |2 * (ρ - ‖x‖) / ρ - 2 * (ρ - ‖y‖) / ρ| := by
   simp only [χ]
   rw [max_comm 0, max_comm 0]
   refine (abs_max_sub_max_le_abs _ _ _).trans ?_
   rw [min_comm 1, min_comm 1]
   exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
  refine h1.trans ?_
  have h2 : 2 * (ρ - ‖x‖) / ρ - 2 * (ρ - ‖y‖) / ρ = 2 / ρ * (‖y‖ - ‖x‖) := by ring
  rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 / ρ), norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y x) (by positivity)
 let n : ℂ → ℂ := fun z => (χ z : ℂ) * m z
 have nn : ∀ x : ℂ, ‖(χ x : ℂ)‖ = χ x := fun x => by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (q5 x)]
 have io : ∀ x y, ‖x‖ < ρ → ρ ≤ ‖y‖ → ‖n x - n y‖ ≤ 1 / 2 * ‖x - y‖ := by
  intro x y hx hy
  simp only [n]
  rw [v3 y hy, Complex.ofReal_zero, zero_mul, sub_zero, norm_mul, nn]
  have h1 := w5 x hx.le
  have h2 := m1 x hx
  have h3 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le y x
  calc
   χ x * ‖m x‖ ≤ (2 * (ρ - ‖x‖) / ρ) * (1 / 6 * ρ) :=
     mul_le_mul h1 (h2.trans (by linarith)) (norm_nonneg _)
      (div_nonneg (by linarith) v2.le)
   _ = 1 / 3 * (ρ - ‖x‖) := by field_simp; ring
   _ ≤ 1 / 2 * ‖x - y‖ := by linarith
 have ln : ∀ x y, ‖n x - n y‖ ≤ 1 / 2 * ‖x - y‖ := by
  intro x y
  rcases lt_or_ge ‖x‖ ρ with hx | hx <;> rcases lt_or_ge ‖y‖ ρ with hy | hy
  ·have e : n x - n y = (χ x : ℂ) * (m x - m y) + ((χ x - χ y : ℝ) : ℂ) * m y := by
    simp only [n]; push_cast; ring
   rw [e]
   refine (norm_add_le _ _).trans ?_
   rw [norm_mul, norm_mul, nn, Complex.norm_real, Real.norm_eq_abs]
   have h1 : χ x * ‖m x - m y‖ ≤ 1 * (1 / 6 * ‖x - y‖) :=
    mul_le_mul (q6 x) (ml x y hx hy) (norm_nonneg _) zero_le_one
   have h2 : |χ x - χ y| * ‖m y‖ ≤ (2 / ρ * ‖x - y‖) * (1 / 6 * ρ) :=
    mul_le_mul (v5 x y) ((m1 y hy).trans (by linarith)) (norm_nonneg _) (by positivity)
   have h3 : (2 / ρ * ‖x - y‖) * (1 / 6 * ρ) = 1 / 3 * ‖x - y‖ := by field_simp; ring
   linarith
  ·exact io x y hx hy
  ·rw [norm_sub_rev, norm_sub_rev x]; exact io y x hy hx
  ·simp only [n]
   rw [v3 y hy, v3 x hx]; simp
 have w3 : LipschitzWith (1 / 2 : ℝ≥0) n := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  simpa using ln x y
 obtain ⟨N, hN⟩ := zb16 (by rw [← NNReal.coe_lt_coe]; norm_num) w3
 have No : ∀ z, 1 / 2 ≤ ‖z‖ → N z = z := by
  intro z hz
  rw [hN]
  simp only [n]
  rw [v3 z ((min_le_right _ _).trans hz)]; simp
 have v4 : ∀ z, ‖z‖ < 1 → ‖N z‖ < 1 := by
  intro z hz
  by_contra h
  rw [not_lt] at h
  have h1 := N.injective (No (N z) (by linarith))
  rw [h1] at h; linarith
 refine ⟨N, by rw [hN]; simp [n, m0], fun z => ⟨fun h => ?_, v4 z⟩, No, ρ / 2, by positivity,
  fun z hz => ?_⟩
 ·by_contra h'
  rw [not_lt] at h'
  rw [No z (by linarith)] at h; linarith
 ·rw [hN]
  simp only [n, m]
  rw [v6 z hz.le]
  field_simp
  push_cast; ring
end OMA.S_mo_428998.Flat.Col
namespace OMA.S_mo_428998.Flat.Col
open Set Metric Topology Filter Disk
open scoped ComplexConjugate
theorem zg21 {Y A : Set ℂ} (cY : IsCompact Y) (cA : IsCompact A) (AY : A ⊆ Y)
  (nA : A.Nonempty) {e : ℂ → ℝ} (ce : ContinuousOn e Y) (ie : InjOn e Y) {α β : ℝ}
  (eA : e '' A = Icc α β) (N : S2) {G : ℂ → S2} (cG : ContinuousOn G CD) (iG : InjOn G D)
  (w4 : G '' D = (plane N '' A)ᶜ) (GT : ∀ z ∈ T, G z ∈ plane N '' A) {c : ℂ} (hc : c ≠ 0)
  {r : ℝ} (hr : 0 < r) (G0 : G 0 = N)
  (Gr : ∀ z, z ≠ 0 → ‖z‖ < r → G z = plane N (c / z))
  (q7 : ∀ z ∈ T, G (conj z) = G z)
  (en : ∀ z ∈ T, ∀ y ∈ A, G z = plane N y → (e y = α ∨ e y = β) → z.im = 0) :
  Nonempty (Collar Y A) := by
 let P := (zg1 N).toOpenPartialHomeomorph (plane N)
 have Pl : ∀ z, P.symm (plane N z) = z := fun z => P.left_inv (mem_univ z)
 have Pr : ∀ x ∈ range (plane N), plane N (P.symm x) = x := by
  rintro x ⟨z, rfl⟩; rw [Pl]
 have cP : ContinuousOn P.symm (range (plane N)) := by
  have := P.continuousOn_symm
  rwa [show P.target = range (plane N) from
   IsOpenEmbedding.toOpenPartialHomeomorph_target _ _] at this
 have ip : Function.Injective (plane N) := (zg1 N).injective
 let q : ℂ → ℂ := fun w => P.symm (G w⁻¹)
 have hD : ∀ w : ℂ, 1 < ‖w‖ → w⁻¹ ∈ D := fun w h => by
  rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ h
 have w6 : ∀ w : ℂ, 1 ≤ ‖w‖ → w⁻¹ ∈ CD := fun w h => by
  rw [mem_closedBall_zero_iff, norm_inv]; exact inv_le_one_of_one_le₀ h
 have hT : ∀ w : ℂ, ‖w‖ = 1 → w⁻¹ ∈ T := fun w h => by
  rw [mem_sphere_zero_iff_norm, norm_inv, h, inv_one]
 have w0 : ∀ w : ℂ, 1 ≤ ‖w‖ → w ≠ 0 := fun w h => norm_pos_iff.mp (by linarith)
 have q5 : ∀ w : ℂ, 1 ≤ ‖w‖ → G w⁻¹ ∈ range (plane N) := by
  intro w h
  rcases h.eq_or_lt with h1 | h1
  ·obtain ⟨y, -, hy⟩ := GT _ (hT w h1.symm); exact ⟨y, hy⟩
  ·rw [za7]
   intro h2
   have h3 : G w⁻¹ = G 0 := by rw [G0]; exact h2
   exact inv_ne_zero (w0 w h) (iG (hD w h1) (mem_ball_self one_pos) h3)
 have hq : ∀ w : ℂ, 1 ≤ ‖w‖ → plane N (q w) = G w⁻¹ := fun w h => Pr _ (q5 w h)
 let E1 : Set ℂ := {w | 1 ≤ ‖w‖}
 have q6 : IsClosed E1 := isClosed_le continuous_const continuous_norm
 have cq : ContinuousOn q E1 := by
  refine cP.comp (cG.comp ?_ (fun w h => w6 w h)) (fun w h => q5 w h)
  exact continuousOn_inv₀.mono fun w h => w0 w h
 have qT : ∀ w : ℂ, ‖w‖ = 1 → q w ∈ A := by
  intro w h
  obtain ⟨y, hy, e1⟩ := GT _ (hT w h)
  have := hq w h.ge
  rw [← e1] at this
  rw [ip this]; exact hy
 have qA : ∀ w : ℂ, 1 < ‖w‖ → q w ∉ A := by
  intro w h h1
  have h2 : G w⁻¹ ∈ G '' D := ⟨_, hD w h, rfl⟩
  rw [w4] at h2
  exact h2 ⟨_, h1, hq w h.le⟩
 let An : Set ℂ := closedBall 0 2 ∩ E1
 have v4 : IsCompact An := (isCompact_closedBall _ _).inter_right q6
 have uc := v4.uniformContinuousOn_of_continuous (cq.mono inter_subset_right)
 rw [Metric.uniformContinuousOn_iff] at uc
 have v2 : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 → w ∈ An := fun w h1 h2 =>
  ⟨mem_closedBall_zero_iff.mpr h2, h1⟩
 have rt : ∀ w : ℂ, 1 < ‖w‖ → ∃ v : ℂ, ‖v‖ = 1 ∧ dist w v = ‖w‖ - 1 := by
  intro w h
  have p : 0 < ‖w‖ := by linarith
  refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) * w, ?_, ?_⟩
  ·rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ p.ne']
  ·rw [dist_eq_norm, show w - ((‖w‖⁻¹ : ℝ) : ℂ) * w = ((1 - ‖w‖⁻¹ : ℝ) : ℂ) * w by push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
   ·field_simp
   ·have := inv_lt_one_of_one_lt₀ h; linarith
 let R := max 2 (r⁻¹ + 1)
 have q4 : ∀ w : ℂ, R ≤ ‖w‖ → q w = c * w := by
  intro w h
  have h1 : 2 ≤ ‖w‖ := (le_max_left _ _).trans h
  have h2 : r⁻¹ < ‖w‖ := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans h)
  apply ip
  rw [hq w (by linarith), Gr _ (inv_ne_zero (w0 w (by linarith))) (by
   rw [norm_inv]; exact inv_lt_of_inv_lt₀ hr h2), div_inv_eq_mul]
 have nc := norm_pos_iff.mpr hc
 refine ⟨{
  q := q
  c := c
  R := R
  hc := hc
  hR := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  cont := cq.mono fun w h => show 1 ≤ ‖w‖ from le_of_lt h
  inj := ?_
  img := ?_
  lin := q4
  toA := ?_
  offA := ?_
  kind := Or.inl ⟨?_, ?_⟩ }⟩
 ·intro x hx y hy h
  have h1 : G x⁻¹ = G y⁻¹ := by rw [← hq x (le_of_lt hx), ← hq y (le_of_lt hy), h]
  exact inv_injective (iG (hD x hx) (hD y hy) h1)
 ·ext z
  constructor
  ·rintro ⟨w, hw, rfl⟩; exact qA w hw
  ·intro hz
   have h1 : plane N z ∈ G '' D := by
    rw [w4]; rintro ⟨y, hy, e1⟩; exact hz (ip e1 ▸ hy)
   obtain ⟨v, hv, e1⟩ := h1
   have v0 : v ≠ 0 := by
    rintro rfl
    have : plane N z ∈ range (plane N) := ⟨z, rfl⟩
    rw [za7, ← e1, G0] at this
    exact this rfl
   have v5 : 1 < ‖v⁻¹‖ := by
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr v0)).mpr (mem_ball_zero_iff.mp hv)
   refine ⟨v⁻¹, v5, ip ?_⟩
   rw [hq _ v5.le, inv_inv, e1]
 ·intro ε w3
  obtain ⟨δ, v3, h⟩ := uc ε w3
  refine ⟨min δ 1, lt_min v3 one_pos, fun w h1 h2 => ?_⟩
  obtain ⟨v, hv, dv⟩ := rt w h1
  have a1 := min_le_left δ 1
  have a2 := min_le_right δ 1
  exact (infDist_le_dist_of_mem (qT v hv)).trans_lt
   (h w (v2 w h1.le (by linarith)) v (v2 v hv.ge (by linarith)) (by linarith))
 ·intro δ v3
  obtain ⟨B, hB⟩ := cA.isBounded.exists_norm_le
  let R1 := max R ((B + 1) / ‖c‖)
  let C : Set ℂ := closedBall 0 R1 ∩ {w | 1 + δ ≤ ‖w‖}
  have kC : IsCompact C := (isCompact_closedBall _ _).inter_right
   (isClosed_le continuous_const continuous_norm)
  have v7 : ∀ w : ℂ, 1 < ‖w‖ → 0 < infDist (q w) A := fun w h =>
   (cA.isClosed.notMem_iff_infDist_pos nA).mp (qA w h)
  have CC : ∃ ε > 0, ∀ w ∈ C, ε ≤ infDist (q w) A := by
   rcases C.eq_empty_or_nonempty with h | h
   ·exact ⟨1, one_pos, fun w hw => by rw [h] at hw; exact hw.elim⟩
   ·obtain ⟨w1, h1, h2⟩ := kC.exists_isMinOn h
     ((continuous_infDist_pt A).comp_continuousOn (cq.mono fun w hw => by
      have : 1 + δ ≤ ‖w‖ := hw.2
      change 1 ≤ ‖w‖; linarith))
    exact ⟨_, v7 w1 (lt_of_lt_of_le (by linarith) h1.2), fun w hw => h2 hw⟩
  obtain ⟨ε, w3, hC⟩ := CC
  refine ⟨min ε 1, lt_min w3 one_pos, fun w hw => ?_⟩
  rcases le_total ‖w‖ R1 with h | h
  ·exact (min_le_left _ _).trans (hC w ⟨mem_closedBall_zero_iff.mpr h, hw⟩)
  ·refine (min_le_right _ _).trans ((le_infDist nA).mpr fun y hy => ?_)
   rw [q4 w ((le_max_left _ _).trans h), dist_eq_norm]
   have h1 := norm_sub_norm_le (c * w) y
   rw [norm_mul] at h1
   have h2 := (div_le_iff₀ nc).mp ((le_max_right R _).trans h)
   have := hB y hy
   nlinarith
 ·intro ε w3
  obtain ⟨δ, v3, h⟩ := uc (ε / 3) (by positivity)
  refine ⟨min δ 1, lt_min v3 one_pos, fun w w' h1 h2 h3 h4 => ?_⟩
  obtain ⟨v, hv, dv⟩ := rt w h1
  have a1 := min_le_left δ 1
  have a2 := min_le_right δ 1
  have cn : ∀ x : ℂ, ‖conj x‖ = ‖x‖ := fun x => Complex.norm_conj x
  have b1 := h w' (v2 w' (by linarith) (by linarith)) (conj w)
   (v2 _ (by rw [cn]; linarith) (by rw [cn]; linarith)) (by rw [dist_eq_norm]; linarith)
  have b2 := h (conj w) (v2 _ (by rw [cn]; linarith) (by rw [cn]; linarith)) (conj v)
   (v2 _ (by rw [cn]; linarith) (by rw [cn]; linarith)) (by
    rw [dist_eq_norm, ← map_sub, cn, ← dist_eq_norm]; linarith)
  have b3 := h v (v2 v hv.ge (by linarith)) w (v2 w h1.le (by linarith)) (by
   rw [dist_comm]; linarith)
  have b4 : q (conj v) = q v := by
   apply ip
   rw [hq _ (by rw [cn]; exact hv.ge), hq _ hv.ge, ← map_inv₀]
   exact q7 _ (hT v hv)
  rw [b4] at b2
  have t1 := dist_triangle4 (q w') (q (conj w)) (q v) (q w)
  rw [← dist_eq_norm]
  linarith
 ·intro ε w3
  let Y' : Set ℂ := Y ∩ e ⁻¹' (Ioo α β)ᶜ
  have v6 : IsClosed Y' := ce.preimage_isClosed_of_isClosed cY.isClosed isOpen_Ioo.isClosed_compl
  let Z : Set ℂ := (An ∩ q ⁻¹' Y') ∩ {w | ε ≤ |w.im|}
  have kZ : IsCompact Z := by
   refine IsCompact.inter_right ?_ (isClosed_le continuous_const (by fun_prop))
   exact v4.of_isClosed_subset
    ((cq.mono inter_subset_right).preimage_isClosed_of_isClosed v4.isClosed v6)
    inter_subset_left
  have Z1 : ∀ w ∈ Z, 1 < ‖w‖ := by
   rintro w ⟨⟨h1, h2, h3⟩, h4⟩
   refine lt_of_le_of_ne h1.2 fun h => ?_
   have h5 := qT w h.symm
   have h6 : e (q w) ∈ Icc α β := by rw [← eA]; exact ⟨_, h5, rfl⟩
   have h7 : e (q w) = α ∨ e (q w) = β := by
    by_contra h'
    rw [not_or] at h'
    exact h3 ⟨lt_of_le_of_ne h6.1 (Ne.symm h'.1), lt_of_le_of_ne h6.2 h'.2⟩
   have h8 := en _ (hT w h.symm) _ h5 (hq w h1.2).symm h7
   have h9 : w.im = 0 := by
    rw [Complex.inv_im, Complex.normSq_eq_norm_sq, ← h] at h8
    simpa using h8
   have w5 : ε ≤ |w.im| := h4
   rw [h9, abs_zero] at w5
   linarith
  have CC : ∃ δ > 0, ∀ w ∈ Z, 1 + δ ≤ ‖w‖ := by
   rcases Z.eq_empty_or_nonempty with h | h
   ·exact ⟨1, one_pos, fun w hw => by rw [h] at hw; exact hw.elim⟩
   ·obtain ⟨w1, h1, h2⟩ := kZ.exists_isMinOn h continuous_norm.continuousOn
    refine ⟨‖w1‖ - 1, by have := Z1 w1 h1; linarith, fun w hw => ?_⟩
    have : ‖w1‖ ≤ ‖w‖ := h2 hw
    linarith
  obtain ⟨δ, v3, hZ⟩ := CC
  refine ⟨min δ 1, lt_min v3 one_pos, fun w h1 h2 h3 => ?_⟩
  have a1 := min_le_left δ 1
  have a2 := min_le_right δ 1
  by_contra h4
  rw [not_lt] at h4
  have := hZ w ⟨⟨v2 w h1.le (by linarith), h3, fun h5 => ?_⟩, h4⟩
  ·linarith
  ·have h6 : e (q w) ∈ e '' A := by rw [eA]; exact ⟨h5.1.le, h5.2.le⟩
   obtain ⟨y, hy, e1⟩ := h6
   exact qA w h1 (ie (AY hy) h3 e1 ▸ hy)
end OMA.S_mo_428998.Flat.Col
namespace OMA.S_mo_428998.Flat.Col
open Set Metric Topology Filter Disk
open scoped ComplexConjugate Real OnePoint
lemma zc17 {X : Type*} [TopologicalSpace X] {K : Set X} (cK : IsCompact K) {f : X → ℝ}
  (cf : ContinuousOn f K) (jf : InjOn f K) : ∃ h : K ≃ₜ (f '' K : Set ℝ), ∀ x, (h x).1 = f x := by
 have : CompactSpace K := isCompact_iff_compactSpace.mp cK
 have c : Continuous (jf.bijOn_image.equiv f) :=
  Continuous.subtype_mk (cf.comp_continuous continuous_subtype_val fun x => x.2) _
 exact ⟨c.homeoOfEquivCompactToT2, fun x => rfl⟩
lemma zf23 {X : Type*} [TopologicalSpace X] {K : Set X} (cK : IsCompact K) {f : X → ℝ}
  (cf : ContinuousOn f K) (jf : InjOn f K) {B : Set ℝ} (hB : B ⊆ f '' K) (pB : IsPreconnected B) :
  IsPreconnected (K ∩ f ⁻¹' B) := by
 obtain ⟨h, hh⟩ := zc17 cK cf jf
 have p1 : IsPreconnected ((↑) ⁻¹' B : Set (f '' K : Set ℝ)) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hB)]
  exact pB
 have p2 := (h.isPreconnected_preimage.mpr p1).image _ continuous_subtype_val.continuousOn
 convert p2 using 1
 ext x
 constructor
 ·rintro ⟨h1, h2⟩
  exact ⟨⟨x, h1⟩, by change (h _).1 ∈ B; rw [hh]; exact h2, rfl⟩
 ·rintro ⟨y, h1, rfl⟩
  refine ⟨y.2, ?_⟩
  have h1 : (h y).1 ∈ B := h1
  rw [hh] at h1; exact h1
lemma zd25 {A : Set ℂ} {e : ℂ → ℝ} (ce : ContinuousOn e A) (ie : InjOn e A) :
  interior A = ∅ := by
 by_contra h
 obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr h
 obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
 have hb : ball x r ⊆ A := hb.trans interior_subset
 have hs : IsPreconnected (sphere (0:ℂ) (r / 2)) :=
  isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0 _
 have m1 : ∀ z ∈ sphere (0:ℂ) (r / 2), x + z ∈ A := fun z hz => hb (by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, mem_sphere_zero_iff_norm.mp hz]; linarith)
 have m2 : ∀ z ∈ sphere (0:ℂ) (r / 2), x - z ∈ A := fun z hz => hb (by
  rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, mem_sphere_zero_iff_norm.mp hz]
  linarith)
 let k : ℂ → ℝ := fun z => e (x + z) - e (x - z)
 have ck : ContinuousOn k (sphere (0:ℂ) (r / 2)) :=
  (ce.comp (by fun_prop) m1).sub (ce.comp (by fun_prop) m2)
 have z1 : ((r / 2 : ℝ) : ℂ) ∈ sphere (0:ℂ) (r / 2) := by
  rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
 have z2 : -((r / 2 : ℝ) : ℂ) ∈ sphere (0:ℂ) (r / 2) := by
  rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp z1
 have od : k (-((r / 2 : ℝ) : ℂ)) = -k ((r / 2 : ℝ) : ℂ) := by
  simp only [k]; rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
 have zr : (0:ℝ) ∈ k '' sphere (0:ℂ) (r / 2) := by
  rcases le_total 0 (k ((r / 2 : ℝ) : ℂ)) with h | h
  ·exact hs.intermediate_value z2 z1 ck ⟨by rw [od]; linarith, h⟩
  ·exact hs.intermediate_value z1 z2 ck ⟨h, by rw [od]; linarith⟩
 obtain ⟨z, hz, h0⟩ := zr
 have h1 := ie (m1 z hz) (m2 z hz) (sub_eq_zero.mp h0)
 have h2 : z = 0 := by linear_combination h1 / 2
 rw [h2] at hz
 have := mem_sphere_zero_iff_norm.mp hz
 rw [norm_zero] at this
 linarith
lemma zf29 {Θ : ℂ → S2} (v2 : Continuous Θ) {F : ℂ → ℂ} (cF : Continuous F) {M : ℝ} {x : S2}
  (h : ∀ v, Θ v = x → F v = 0) {ι : Type*} {l : Filter ι} {v : ι → ℂ}
  (bv : ∀ᶠ t in l, v t ∈ closedBall (0:ℂ) M) (lv : Tendsto (fun t => Θ (v t)) l (𝓝 x)) :
  Tendsto (fun t => F (v t)) l (𝓝 0) := by
 rw [Metric.tendsto_nhds]
 intro ε v3
 let C : Set ℂ := closedBall 0 M ∩ {v | ε ≤ ‖F v‖}
 have kC : IsCompact C := (isCompact_closedBall _ _).inter_right
  (isClosed_le continuous_const cF.norm)
 have o : IsOpen (Θ '' C)ᶜ := (kC.image v2).isClosed.isOpen_compl
 have hx : x ∈ (Θ '' C)ᶜ := by
  rintro ⟨w, ⟨-, h2⟩, h3⟩
  have h2 : ε ≤ ‖F w‖ := h2
  rw [h w h3, norm_zero] at h2
  linarith
 filter_upwards [bv, lv.eventually (o.mem_nhds hx)] with t h1 h2
 rw [dist_zero_right]
 by_contra h3
 exact h2 ⟨_, ⟨h1, not_lt.mp h3⟩, rfl⟩
lemma zg31 {Θ : ℂ → S2} (q4 : Continuous Θ) {H : ℂ → ℂ} {M : ℝ}
  (dH : DifferentiableOn ℂ H D) (bH : ∀ z ∈ D, ‖H z‖ ≤ M)
  (FH : ∀ x, ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ v, F v = 0 ↔ Θ v = x)
  {E : ℂ → S2} (cE : ContinuousOn E CD) (hE : ∀ z ∈ D, E z = Θ (H z)) (iE : InjOn E D)
  {a b : ℂ} (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b) {x : S2} :
  ∃ z ∈ T ∩ lside a b, E z ≠ x := by
 by_contra hc
 have hc : ∀ z ∈ T ∩ lside a b, E z = x := fun z hz => by
  by_contra h; exact hc ⟨z, hz, h⟩
 have pp := Real.pi_pos
 obtain ⟨s, hs, rfl⟩ := ze7 0 hb
 obtain ⟨t, ht, rfl⟩ := ze7 s ha
 have st : s < t := lt_of_le_of_ne ht.1 fun h => ab (by rw [h])
 obtain ⟨F, dF, hF⟩ := FH x
 obtain ⟨M', w3⟩ := (isCompact_closedBall (0:ℂ) M).exists_bound_of_continuousOn
  dF.continuous.continuousOn
 have mH : ∀ z ∈ D, H z ∈ closedBall (0:ℂ) M := fun z hz => mem_closedBall_zero_iff.mpr (bH z hz)
 have v3 : s < min t (2 * π) := lt_min st (by linarith [hs.2])
 have key := ModHardy.zg13 (f := fun z => F (H z)) (M := M') (c := 0)
  (E := Ioo s (min t (2 * π))) (dF.comp_differentiableOn dH) (fun z hz => w3 _ (mH z hz))
  (fun θ v2 => ⟨lt_of_le_of_lt hs.1 v2.1, v2.2.trans_le (min_le_right _ _)⟩)
  (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr v3)) (by
   intro θ v2
   have h1 : E (cis θ) = x :=
    hc _ (zf19 v2.1 (v2.2.trans_le (min_le_left _ _)) ht.2)
   have n1 : ‖cis θ‖ = 1 := mem_sphere_zero_iff_norm.mp (cis_T θ)
   have ev : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * cis θ ∈ D := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with r hr
    rw [mem_ball_zero_iff, norm_mul, n1, mul_one, Complex.norm_real, Real.norm_eq_abs,
     abs_of_pos hr.1]
    exact hr.2
   have h2 : Tendsto (fun r : ℝ => (r : ℂ) * cis θ) (𝓝[<] 1) (𝓝[CD] (cis θ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ev.mono fun r hr => ball_subset_closedBall hr⟩
    have : Continuous (fun r : ℝ => (r : ℂ) * cis θ) := by fun_prop
    have h3 := this.tendsto 1
    simp only [Complex.ofReal_one, one_mul] at h3
    exact h3.mono_left nhdsWithin_le_nhds
   have h3 : Tendsto (fun r : ℝ => E ((r : ℂ) * cis θ)) (𝓝[<] 1) (𝓝 x) := by
    have := (cE (cis θ) (sphere_subset_closedBall (cis_T θ))).tendsto.comp h2
    rwa [h1] at this
   refine zf29 (M := M) q4 dF.continuous (fun v hv => (hF v).mpr hv)
    (ev.mono fun r hr => mH _ hr) (h3.congr' ?_)
   exact ev.mono fun r hr => hE _ hr)
 have c1 : ∀ z ∈ D, E z = x := fun z hz => by
  rw [hE z hz]; exact (hF _).mp (key z hz)
 have d0 : (0:ℂ) ∈ D := mem_ball_self one_pos
 have d1 : (1 / 2 : ℂ) ∈ D := by rw [mem_ball_zero_iff]; norm_num
 have := iE d0 d1 ((c1 _ d0).trans (c1 _ d1).symm)
 norm_num at this
end OMA.S_mo_428998.Flat.Col
namespace OMA.S_mo_428998.Flat
open Set Metric Topology Filter Disk
open scoped ComplexConjugate Real OnePoint
open Col
theorem za22 {Y : Set ℂ} (g : Good Y) {a : ℂ} (ha : a ∈ Y) :
  Nonempty (Collar Y (connectedComponentIn Y a)) := by
 obtain ⟨cY, e, ce, ie⟩ := g
 have aA : a ∈ connectedComponentIn Y a := mem_connectedComponentIn ha
 have AY : connectedComponentIn Y a ⊆ Y := connectedComponentIn_subset _ _
 have pA : IsPreconnected (connectedComponentIn Y a) := isPreconnected_connectedComponentIn
 have v10 : IsClosed (connectedComponentIn Y a) := closure_subset_iff_isClosed.mp
  (pA.closure.subset_connectedComponentIn (subset_closure aA) (closure_minimal AY cY.isClosed))
 generalize connectedComponentIn Y a = A at aA AY pA v10 ⊢
 have cA : IsCompact A := cY.of_isClosed_subset v10 AY
 by_cases hs : A = {a}
 ·rw [hs]; exact zd23 Y a
 obtain ⟨a1, w6, ne⟩ : ∃ a1 ∈ A, a1 ≠ a := by
  by_contra h
  exact hs (eq_singleton_iff_unique_mem.mpr ⟨aA, fun x hx => by
   by_contra h'; exact h ⟨x, hx, h'⟩⟩)
 have q4 := ce.mono AY
 have v4 := ie.mono AY
 obtain ⟨α, β, eA⟩ : ∃ α β, e '' A = Icc α β :=
  ⟨_, _, eq_Icc_of_connected_compact ⟨⟨_, a, aA, rfl⟩, pA.image _ q4⟩
   (cA.image_of_continuousOn q4)⟩
 have me : ∀ y ∈ A, e y ∈ Icc α β := fun y hy => by rw [← eA]; exact ⟨y, hy, rfl⟩
 have ab : α < β := by
  by_contra h
  rw [not_lt] at h
  have h1 := me a aA
  have h2 := me a1 w6
  exact ne (v4 w6 aA (by linarith [h1.1, h1.2, h2.1, h2.2]))
 have ba : 0 < β - α := sub_pos.mpr ab
 let N : S2 := ⟨Aux.mkE3 1 0 0, Aux.ze1.mpr (by
  have : ‖Aux.mkE3 1 0 0‖ ^ 2 = 1 := by rw [Aux.za3]; simp
  nlinarith [norm_nonneg (Aux.mkE3 1 0 0)])⟩
 have ij : Function.Injective (plane N) := (zg1 N).injective
 let K : Set S2 := plane N '' A
 have kK : IsCompact K := cA.image (zg1 N).continuous
 have v2 : IsClosed K := kK.isClosed
 let jA : A ≃ₜ K := (zg1 N).isEmbedding.homeomorphImage A
 have lK : LocallyConnectedSpace K := by
  obtain ⟨h, -⟩ := zc17 cA q4 v4
  have : LocallyPathConnectedSpace (Icc α β) := (convex_Icc α β).locallyPathConnectedSpace
  rw [← eA] at this
  exact (jA.symm.trans h).isOpenEmbedding.locallyConnectedSpace
 have LK : Logs K := (za23 ⟨cA, e, q4, v4⟩).transfer jA
 have pU : IsPreconnected Kᶜ := borsuk v2 LK
 have eK : (proj N) ⁻¹' Kᶜ = (((↑) : ℂ → OnePoint ℂ) '' A)ᶜ := by
  have : K = proj N '' (((↑) : ℂ → OnePoint ℂ) '' A) := by rw [image_image]; rfl
  rw [preimage_compl, this, (proj N).injective.preimage_image]
 have q12 : IsPreconnected (((↑) : ℂ → OnePoint ℂ) '' A)ᶜ := by
  rw [← eK]; exact (proj N).isPreconnected_preimage.mpr pU
 obtain ⟨i, i1, i0, i2⟩ := ze23 a
 obtain ⟨W, φ, ψ, s, eW, oW, W0, v6, v7, v8, q13, l, r, w3, ds, na, hs⟩ :=
  ext_map cA pA aA w6 ne q12 i1 i0 i2
 obtain ⟨v15, H, M, w5, dH, iH, bH, eH, FH⟩ := coord oW W0 v6 v8 l.injOn ds na hs i
 let ι : ℂ → S2 := fun w => proj N (i w)
 have q14 : IsEmbedding ι := (proj N).isEmbedding.comp
  (i.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding)
 have iW : ι '' W = Kᶜ := by
  ext x
  constructor
  ·rintro ⟨w, hw, rfl⟩
   rw [eW] at hw
   have : i w ∈ (proj N) ⁻¹' Kᶜ := by rw [eK]; exact hw
   exact this
  ·intro hx
   obtain ⟨y, rfl⟩ := (proj N).surjective x
   obtain ⟨w, rfl⟩ := i.surjective y
   have h1 : i w ∈ (((↑) : ℂ → OnePoint ℂ) '' A)ᶜ := by rw [← eK]; exact hx
   induction w using OnePoint.rec with
   | infty => rw [i1] at h1; exact (h1 ⟨a, aA, rfl⟩).elim
   | coe w => exact ⟨w, by rw [eW]; exact h1, rfl⟩
 let e1 : D ≃ₜ W := {
  toFun := fun z => ⟨φ z, v8 z.2⟩
  invFun := fun z => ⟨ψ z, q13 z.2⟩
  left_inv := fun z => Subtype.ext (l z.2)
  right_inv := fun z => Subtype.ext (r z.2)
  continuous_toFun := (v6.continuousOn.comp_continuous continuous_subtype_val
   fun z => z.2).subtype_mk _
  continuous_invFun := (v7.continuousOn.comp_continuous continuous_subtype_val
   fun z => z.2).subtype_mk _ }
 let ε : D ≃ₜ (Kᶜ : Set S2) :=
  e1.trans ((q14.homeomorphImage W).trans (Homeomorph.setCongr iW))
 have v12 : ∀ z : D, (ε z).1 = ι (φ z) := fun z => rfl
 let Θ : ℂ → S2 := fun v => proj N (v15 v)
 have w10 : Continuous Θ := (proj N).continuous.comp w5
 have v9 : ∀ z : D, (ε z).1 = Θ (H z) := fun z => by
  rw [v12]; simp only [Θ, ι]; rw [eH z z.2]
 have sh : Shell (fun z => (ε z).1) := by
  have := zf31 w10 dH iH bH
  rwa [show (fun z : D => Θ (H z)) = fun z => (ε z).1 from funext fun z => (v9 z).symm] at this
 have fr : frontier Kᶜ ⊆ K := by rw [frontier_compl]; exact v2.frontier_subset
 have dj : Disjoint Kᶜ K := disjoint_compl_left
 obtain ⟨E, cE, hE, hT, fE⟩ := ze20 ε v2.isOpen_compl v2 lK fr dj sh
 have w9 : ∀ z ∈ D, E z = ι (φ z) := fun z hz => hE ⟨z, hz⟩
 have KE : K ⊆ E '' T := by
  refine Subset.trans ?_ fE
  rw [frontier_compl, v2.frontier_eq]
  rintro x ⟨y, hy, rfl⟩
  refine ⟨⟨y, hy, rfl⟩, fun h => ?_⟩
  have h1 : y ∈ interior A := by
   refine mem_interior.mpr ⟨plane N ⁻¹' interior K, ?_,
    isOpen_interior.preimage (zg1 N).continuous, h⟩
   intro w hw
   obtain ⟨v, hv, e2⟩ := interior_subset hw
   rw [← ij e2]; exact hv
  rw [zd25 q4 v4] at h1
  exact h1
 have TK : ∀ z ∈ T, E z ∈ K := fun z hz => fr (hT z hz)
 have iE : InjOn E D := by
  intro x hx y hy h
  have h1 : ε ⟨x, hx⟩ = ε ⟨y, hy⟩ := Subtype.ext (by rw [← hE, ← hE]; exact h)
  exact congrArg Subtype.val (ε.injective h1)
 have DE : E '' D = Kᶜ := by
  ext x
  constructor
  ·rintro ⟨z, hz, rfl⟩; rw [show E z = _ from hE ⟨z, hz⟩]; exact (ε _).2
  ·intro hx
   refine ⟨ε.symm ⟨x, hx⟩, (ε.symm ⟨x, hx⟩).2, ?_⟩
   rw [hE, ε.apply_symm_apply]
 obtain ⟨h1, w14⟩ : ∃ p : S2 → ℂ, ContinuousOn p K ∧ ∀ y ∈ A, p (plane N y) = y := by
  let P := (zg1 N).toOpenPartialHomeomorph (plane N)
  refine ⟨P.symm, ?_, fun y _ => P.left_inv (mem_univ y)⟩
  have := P.continuousOn_symm
  rw [show P.target = range (plane N) from
   IsOpenEmbedding.toOpenPartialHomeomorph_target _ _] at this
  exact this.mono (image_subset_range _ _)
 obtain ⟨cp, hp⟩ := w14
 let U1 : S2 → ℝ := fun x => (e (h1 x) - α) / (β - α)
 have w4 : ∀ y ∈ A, U1 (plane N y) = (e y - α) / (β - α) := fun y hy => by
  simp only [U1]; rw [hp y hy]
 have w11 : ContinuousOn U1 K := by
  refine ContinuousOn.div_const (ContinuousOn.sub (q4.comp cp ?_) continuousOn_const) _
  rintro x ⟨y, hy, rfl⟩
  rw [hp y hy]; exact hy
 have q5 : InjOn U1 K := by
  rintro x ⟨y, hy, rfl⟩ x' ⟨y', hy', rfl⟩ h
  rw [w4 y hy, w4 y' hy', div_left_inj' ba.ne', sub_left_inj] at h
  rw [v4 hy hy' h]
 have q11 : U1 '' K = Icc 0 1 := by
  ext t
  constructor
  ·rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
   rw [w4 y hy]
   have := me y hy
   exact ⟨div_nonneg (by linarith [this.1]) ba.le, (div_le_one ba).mpr (by linarith [this.2])⟩
  ·intro ht
   have : α + t * (β - α) ∈ e '' A := by
    rw [eA]; constructor <;> nlinarith [ht.1, ht.2]
   obtain ⟨y, hy, e2⟩ := this
   refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
   rw [w4 y hy, e2]; field_simp; ring
 let u : ℂ → ℝ := fun z => U1 (E z)
 have cu : ContinuousOn u T := w11.comp (cE.mono sphere_subset_closedBall) TK
 have ui : u '' T = Icc 0 1 := by
  rw [← q11]
  ext t
  constructor
  ·rintro ⟨z, hz, rfl⟩; exact ⟨_, TK z hz, rfl⟩
  ·rintro ⟨x, hx, rfl⟩
   obtain ⟨z, hz, rfl⟩ := KE hx
   exact ⟨z, hz, rfl⟩
 have w12 : ∀ x, ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ v, F v = 0 ↔ Θ v = x := by
  intro x
  obtain ⟨y, rfl⟩ := (proj N).surjective x
  obtain ⟨F, dF, hF⟩ := FH y
  exact ⟨F, dF, fun v => (hF v).trans (proj N).injective.eq_iff.symm⟩
 have nc : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ c, ∃ z ∈ T ∩ lside a b, u z ≠ c := by
  intro a ha b hb ab c
  by_contra hc
  have hc : ∀ z ∈ T ∩ lside a b, u z = c := fun z hz => by
   by_contra h; exact hc ⟨z, hz, h⟩
  have nn := fun x => zg31 w10 dH bH w12 cE (fun z hz => (hE ⟨z, hz⟩).trans (v9 ⟨z, hz⟩)) iE
   ha hb ab (x := x)
  obtain ⟨z0, w8, -⟩ := nn N
  obtain ⟨z1, q10, h2⟩ := nn (E z0)
  exact h2 (q5 (TK z1 q10.1) (TK z0 w8.1) ((hc z1 q10).trans (hc z0 w8).symm))
 obtain ⟨S, mS, w15, pS, hS⟩ := fold cu ui nc (by
  intro a ha b hb ab v13 B hB pB
  have h2 := ze18 ε v2.isOpen_compl v2 fr dj cE hE hT ha hb ab
   (q5 (TK a ha) (TK b hb) v13) (B := K ∩ U1 ⁻¹' B) inter_subset_left
   (zf23 kK w11 q5 (by rw [q11]; exact fun t ht => (hB ht).1) pB)
   (fun h => (hB h.2).2 rfl)
  rintro ⟨⟨t, ht, z, hz, rfl⟩, ⟨t', v14, z', q8, rfl⟩⟩
  exact h2 ⟨⟨E z, ⟨TK z hz.1, ht⟩, z, hz, rfl⟩, ⟨E z', ⟨TK z' q8.1, v14⟩, z', q8, rfl⟩⟩)
 obtain ⟨Q, nQ, Q0, hQ⟩ := radial mS pS
 have d0 : (0:ℂ) ∈ D := mem_ball_self one_pos
 have v11 : AnalyticAt ℂ φ 0 := v6.analyticAt (isOpen_ball.mem_nhds d0)
 have c0 : deriv φ 0 ≠ 0 := by
  intro h
  have h2 : HasDerivAt φ (deriv φ 0) 0 := v11.differentiableAt.hasDerivAt
  rw [h] at h2
  have h3 : HasDerivAt ψ (deriv ψ 0) (φ 0) := by
   rw [w3]; exact (v7.differentiableAt (oW.mem_nhds W0)).hasDerivAt
  have h4 := h3.comp 0 h2
  rw [mul_zero] at h4
  have h5 : HasDerivAt (ψ ∘ φ) 1 0 := by
   refine (hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq ?_
   filter_upwards [isOpen_ball.mem_nhds d0] with z hz
   exact l hz
  exact zero_ne_one (h4.unique h5)
 let G0 : ℂ → ℂ := fun z => φ z / (1 + a * φ z)
 have hG : HasStrictDerivAt G0 (deriv φ 0) 0 := by
  have h2 : HasStrictDerivAt φ (deriv φ 0) 0 := v11.hasStrictDerivAt
  have h3 := h2.div ((h2.const_mul a).const_add 1) (by rw [w3]; simp)
  exact HasStrictDerivAt.congr_deriv (f := G0) h3 (by simp [w3])
 obtain ⟨n, n0, nD, nT, ρ, w13, hn⟩ := ze29 hG (by simp [G0, w3]) c0
 have q15 : ∀ z, ‖z‖ < 1 → ‖n.symm z‖ < 1 := fun z hz => by
  rw [← nD, n.apply_symm_apply]; exact hz
 have w7 : ∀ z, ‖z‖ = 1 → n.symm z = z := fun z hz => by
  rw [n.symm_apply_eq]; exact (nT z (by rw [hz]; norm_num)).symm
 have q9 : n.symm 0 = 0 := by rw [n.symm_apply_eq]; exact n0.symm
 let G : ℂ → S2 := fun z => E (n.symm (Q z))
 have mD : ∀ z ∈ D, n.symm (Q z) ∈ D := fun z hz =>
  mem_ball_zero_iff.mpr (q15 _ (by rw [nQ]; exact mem_ball_zero_iff.mp hz))
 have v5 : ∀ z ∈ T, G z = E (Q z) := fun z hz => by
  simp only [G]; rw [w7 _ (by rw [nQ]; exact mem_sphere_zero_iff_norm.mp hz)]
 have QT : ∀ z ∈ T, Q z ∈ T := fun z hz =>
  mem_sphere_zero_iff_norm.mpr (by rw [nQ]; exact mem_sphere_zero_iff_norm.mp hz)
 have uG : ∀ t, U1 (G (cis t)) = (1 - Real.cos t) / 2 := fun t => by
  rw [v5 _ (cis_T t), hQ]; exact hS t
 have v3 : ∀ t, cis t = ⟨Real.cos t, Real.sin t⟩ := by
  intro y
  unfold cis
  apply Complex.ext
  ·simp [Complex.exp_ofReal_mul_I_re]
  ·simp [Complex.exp_ofReal_mul_I_im]
 obtain ⟨q6, q7, hh⟩ := Metric.continuousAt_iff.mp (n.symm.continuous.continuousAt (x := 0))
  (min ρ 1) (lt_min w13 one_pos)
 refine zg21 cY cA AY ⟨a, aA⟩ ce ie eA N (G := G) (c := (deriv φ 0)⁻¹)
  (r := min q6 (1 / 2)) ?_ ?_ ?_ ?_ (inv_ne_zero c0) (lt_min q7 (by norm_num)) ?_ ?_ ?_ ?_
 ·refine cE.comp (n.symm.continuous.comp Q.continuous).continuousOn fun z hz => ?_
  rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with h | h
  ·exact ball_subset_closedBall (mD z (mem_ball_zero_iff.mpr h))
  ·rw [w7 _ (by rw [nQ, h])]
   exact mem_closedBall_zero_iff.mpr (by rw [nQ, h])
 ·intro x hx y hy h
  exact Q.injective (n.symm.injective (iE (mD x hx) (mD y hy) h))
 ·rw [← DE]
  ext x
  constructor
  ·rintro ⟨z, hz, rfl⟩; exact ⟨_, mD z hz, rfl⟩
  ·rintro ⟨z, hz, rfl⟩
   refine ⟨Q.symm (n z), ?_, ?_⟩
   ·rw [mem_ball_zero_iff, ← nQ, Q.apply_symm_apply, nD]; exact mem_ball_zero_iff.mp hz
   ·simp only [G]; rw [Q.apply_symm_apply, n.symm_apply_apply]
 ·intro z hz
  rw [v5 z hz]; exact TK _ (QT z hz)
 ·simp only [G]
  rw [Q0 0 (by simp), q9, w9 0 d0, w3]
  simp only [ι]
  rw [i0]; rfl
 ·intro z z0 hz
  have a1 := min_le_left q6 (1 / 2)
  have a2 := min_le_right q6 (1 / 2)
  simp only [G]
  rw [Q0 z (by linarith)]
  have h2 := hh (x := z) (by rw [dist_zero_right]; linarith)
  rw [q9, dist_zero_right] at h2
  have h3 := hn _ (h2.trans_le (min_le_left _ _))
  rw [n.apply_symm_apply] at h3
  have vD : n.symm z ∈ D := mem_ball_zero_iff.mpr (h2.trans_le (min_le_right _ _))
  have v0 : n.symm z ≠ 0 := fun h => z0 (by
   rw [n.symm_apply_eq, n0] at h; exact h)
  generalize n.symm z = v at h2 h3 vD v0 ⊢
  have p0 : φ v ≠ 0 := fun h => v0 (l.injOn vD d0 (h.trans w3.symm))
  rw [w9 v vD]
  simp only [ι]
  rw [i2 _ p0]
  change plane N _ = plane N _
  congr 1
  have h4 : (deriv φ 0)⁻¹ / z = (G0 v)⁻¹ := by rw [h3, mul_inv]; rfl
  rw [h4]
  simp only [G0]
  rw [inv_div]
  field_simp
  ring
 ·intro z hz
  obtain ⟨t, -, rfl⟩ := ze7 0 hz
  have h2 : conj (cis t) = cis (-t) := by
   rw [v3, v3]; apply Complex.ext <;> simp
  rw [h2]
  refine q5 ?_ ?_ ?_
  ·rw [v5 _ (cis_T _)]; exact TK _ (QT _ (cis_T _))
  ·rw [v5 _ (cis_T _)]; exact TK _ (QT _ (cis_T _))
  ·rw [uG, uG, Real.cos_neg]
 ·intro z hz y hy e2 h
  obtain ⟨t, -, rfl⟩ := ze7 0 hz
  have h2 := uG t
  rw [e2, w4 y hy] at h2
  rw [v3]
  change Real.sin t = 0
  have h4 := Real.sin_sq_add_cos_sq t
  have h5 : Real.sin t ^ 2 = 0 := by
   rcases h with h | h
   ·rw [h, sub_self, zero_div] at h2
    have : Real.cos t = 1 := by linarith
    rw [this] at h4; linarith
   ·rw [h, div_self ba.ne'] at h2
    have : Real.cos t = -1 := by linarith
    rw [this] at h4; linarith
  exact pow_eq_zero_iff two_ne_zero |>.mp h5
end OMA.S_mo_428998.Flat
end
section
namespace OMA.S_mo_428998.Flat.Stp
open Set Metric Topology Filter
open scoped ComplexConjugate Uniformity
lemma glue {J : Type} {V : J → Set ℂ} (w3 : Pairwise fun i j => Disjoint (V i) (V j))
  (bV : ∀ j, Bornology.IsBounded (V j)) (v2 : ∀ ε > 0, {j | ¬ diam (V j) < ε}.Finite)
  {f : J → ℂ → ℂ} (cf : ∀ j, Continuous (f j)) (v4 : ∀ j, ∀ z ∉ V j, f j z = z)
  (on : ∀ j, MapsTo (f j) (V j) (V j)) :
  ∃ g : ℂ → ℂ, Continuous g ∧ (∀ j, ∀ z ∈ V j, g z = f j z) ∧
   ∀ z, (∀ j, z ∉ V j) → g z = z := by
 classical
 have un : ∀ i j z, z ∈ V i → z ∈ V j → i = j := by
  intro i j z hi hj
  by_contra h
  exact disjoint_left.mp (w3 h) hi hj
 have w4 : ∀ F : Finset J, ∃ g : ℂ → ℂ, Continuous g ∧ (∀ j ∈ F, ∀ z ∈ V j, g z = f j z) ∧
   ∀ z, (∀ j ∈ F, z ∉ V j) → g z = z := by
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨id, continuous_id, by simp, fun z _ => rfl⟩
  | insert i F hi ih =>
   obtain ⟨g, cg, g1, g2⟩ := ih
   refine ⟨f i ∘ g, (cf i).comp cg, fun j hj z hz => ?_, fun z hz => ?_⟩
   ·rcases Finset.mem_insert.mp hj with rfl | hj
    ·have : g z = z := g2 z fun k hk q4 => hi (un _ _ z hz q4 ▸ hk)
     simp only [Function.comp, this]
    ·simp only [Function.comp]
     rw [g1 j hj z hz]
     exact v4 i _ fun h => hi (un _ _ _ (on j hz) h ▸ hj)
   ·have : g z = z := g2 z fun k hk => hz k (Finset.mem_insert_of_mem hk)
    simp only [Function.comp, this]
    exact v4 i z (hz i (Finset.mem_insert_self _ _))
 let g : ℂ → ℂ := fun z => if h : ∃ j, z ∈ V j then f h.choose z else z
 have g1 : ∀ j, ∀ z ∈ V j, g z = f j z := by
  intro j z hz
  have h : ∃ j, z ∈ V j := ⟨j, hz⟩
  simp only [g]
  rw [dif_pos h, un _ _ z h.choose_spec hz]
 have g2 : ∀ z, (∀ j, z ∉ V j) → g z = z := by
  intro z hz
  simp only [g]
  rw [dif_neg (by rintro ⟨j, hj⟩; exact hz j hj)]
 refine ⟨g, ?_, g1, g2⟩
 refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
 obtain ⟨ε, v3, hu⟩ := Metric.mem_uniformity_dist.mp hu
 obtain ⟨G, cG, G1, G2⟩ := w4 (v2 ε v3).toFinset
 refine ⟨G, cG, fun z => hu ?_⟩
 by_cases h : ∃ j, z ∈ V j
 ·obtain ⟨j, hj⟩ := h
  by_cases hF : j ∈ (v2 ε v3).toFinset
  ·rw [g1 j z hj, G1 j hF z hj, dist_self]; exact v3
  ·rw [g1 j z hj, G2 z fun k hk q4 => hF (un _ _ z q4 hj ▸ hk)]
   have : diam (V j) < ε := by
    by_contra h'; exact hF ((v2 ε v3).mem_toFinset.mpr h')
   exact (dist_le_diam_of_mem (bV j) (on j hj) hj).trans_lt this
 ·have h : ∀ j, z ∉ V j := fun j hj => h ⟨j, hj⟩
  rw [g2 z h, G2 z fun j _ => h j, dist_self]; exact v3
lemma transfer {V : Set ℂ} (oV : IsOpen V) (χ : ℂ ≃ₜ V) {τ : ℂ → ℂ} (v3 : Continuous τ) {M : ℝ}
  (v2 : ∀ z, M ≤ ‖z‖ → τ z = z) :
  ∃ g : ℂ → ℂ, Continuous g ∧ (∀ z, g (χ z).1 = (χ (τ z)).1) ∧ ∀ z ∉ V, g z = z := by
 classical
 let g : ℂ → ℂ := fun z => if h : z ∈ V then (χ (τ (χ.symm ⟨z, h⟩))).1 else z
 have g1 : ∀ z, g (χ z).1 = (χ (τ z)).1 := by
  intro z
  simp only [g]
  rw [dif_pos (χ z).2]
  have : (⟨(χ z).1, (χ z).2⟩ : V) = χ z := rfl
  rw [this, χ.symm_apply_apply]
 have g2 : ∀ z ∉ V, g z = z := fun z hz => dif_neg hz
 refine ⟨g, ?_, g1, g2⟩
 rw [continuous_iff_continuousAt]
 intro z
 by_cases hz : z ∈ V
 ·have : ContinuousOn g V := by
   rw [continuousOn_iff_continuous_domRestrict]
   have h1 : V.domRestrict g = fun x : V => (χ (τ (χ.symm x))).1 := by
    ext x
    have := g1 (χ.symm x)
    rw [χ.apply_symm_apply] at this
    exact this
   rw [h1]
   exact continuous_subtype_val.comp (χ.continuous.comp (v3.comp χ.symm.continuous))
  exact this.continuousAt (oV.mem_nhds hz)
 ·let C : Set ℂ := (fun x => (χ x).1) '' closedBall 0 M
  have cC : IsClosed C := ((isCompact_closedBall _ _).image
   (continuous_subtype_val.comp χ.continuous)).isClosed
  have hC : z ∈ Cᶜ := by rintro ⟨x, -, rfl⟩; exact hz (χ x).2
  refine continuousAt_id.congr ?_
  filter_upwards [cC.isOpen_compl.mem_nhds hC] with w hw
  by_cases h : w ∈ V
  ·obtain ⟨x, hx⟩ := χ.surjective ⟨w, h⟩
   have e : (χ x).1 = w := by rw [hx]
   rw [← e, g1, v2]
   ·rfl
   ·by_contra h'
    exact hw ⟨x, mem_closedBall_zero_iff.mpr (not_le.mp h').le, e⟩
  ·exact (g2 w h).symm
lemma radialH {h : ℝ ≃ₜ ℝ} (h0 : h 0 = 0) (mh : StrictMono h) :
  ∃ F : ℂ ≃ₜ ℂ, (∀ w, F w = ((h ‖w‖ / ‖w‖ : ℝ) : ℂ) * w) ∧ ∀ w, ‖F w‖ = h ‖w‖ := by
 have c : ∀ k : ℝ ≃ₜ ℝ, k 0 = 0 → StrictMono k →
   Continuous (fun w : ℂ => ((k ‖w‖ / ‖w‖ : ℝ) : ℂ) * w) ∧
   ∀ w : ℂ, ‖((k ‖w‖ / ‖w‖ : ℝ) : ℂ) * w‖ = k ‖w‖ := by
  intro k k0 mk
  have nn : ∀ w : ℂ, ‖((k ‖w‖ / ‖w‖ : ℝ) : ℂ) * w‖ = k ‖w‖ := by
   intro w
   rcases (norm_nonneg w).eq_or_lt with h | h
   ·rw [← h, k0]; simp
   ·have : 0 < k ‖w‖ := by rw [← k0]; exact mk h
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos this h)]
    field_simp
  refine ⟨?_, nn⟩
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  ·subst hw
   have : Tendsto (fun w : ℂ => k ‖w‖) (𝓝 0) (𝓝 0) := by
    have := (k.continuous.comp continuous_norm).tendsto (0:ℂ)
    simpa [Function.comp_def, k0] using this
   rw [ContinuousAt, mul_zero]
   exact squeeze_zero_norm (fun w => (nn w).le) this
  ·refine ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp ?_) continuousAt_id
   exact (k.continuous.comp continuous_norm).continuousAt.div continuous_norm.continuousAt
    (norm_ne_zero_iff.mpr hw)
 have v3 : h.symm 0 = 0 := by rw [h.symm_apply_eq, h0]
 have v2 : StrictMono h.symm := fun x y hxy => by
  by_contra h'
  have := mh.monotone (not_lt.mp h')
  rw [h.apply_symm_apply, h.apply_symm_apply] at this
  linarith
 obtain ⟨c1, n1⟩ := c h h0 mh
 obtain ⟨c2, n2⟩ := c h.symm v3 v2
 have w3 : ∀ k k' : ℝ ≃ₜ ℝ, k 0 = 0 → StrictMono k → (∀ x, k' (k x) = x) → ∀ w : ℂ,
   ((k' (k ‖w‖) / k ‖w‖ : ℝ) : ℂ) * (((k ‖w‖ / ‖w‖ : ℝ) : ℂ) * w) = w := by
  intro k k' k0 mk hk w
  rcases (norm_nonneg w).eq_or_lt with h | h
  ·rw [norm_eq_zero.mp h.symm]; simp
  ·have : 0 < k ‖w‖ := by rw [← k0]; exact mk h
   rw [hk, ← mul_assoc, ← Complex.ofReal_mul]
   have e : ‖w‖ / k ‖w‖ * (k ‖w‖ / ‖w‖) = 1 := by field_simp
   rw [e]; simp
 refine ⟨{
  toFun := fun w => ((h ‖w‖ / ‖w‖ : ℝ) : ℂ) * w
  invFun := fun w => ((h.symm ‖w‖ / ‖w‖ : ℝ) : ℂ) * w
  left_inv := fun w => by
   change ((h.symm ‖_‖ / ‖_‖ : ℝ) : ℂ) * _ = w
   rw [n1]; exact w3 h h.symm h0 mh h.symm_apply_apply w
  right_inv := fun w => by
   change ((h ‖_‖ / ‖_‖ : ℝ) : ℂ) * _ = w
   rw [n2]; exact w3 h.symm h v3 v2 h.apply_symm_apply w
  continuous_toFun := c1
  continuous_invFun := c2 }, fun w => rfl, n1⟩
lemma expand {B P : Set ℂ} (oB : IsOpen B) (nB : B.Nonempty) (kP : IsCompact P) :
  ∃ (τ : ℂ ≃ₜ ℂ) (M : ℝ), (∀ z, M ≤ ‖z‖ → τ z = z) ∧ P ⊆ τ '' B := by
 obtain ⟨b, hb⟩ := nB
 obtain ⟨η, v4, hB⟩ := Metric.isOpen_iff.mp oB b hb
 obtain ⟨M0, q4⟩ := kP.isBounded.exists_norm_le
 let M : ℝ := max M0 0 + ‖b‖ + 1
 have M1 : 1 ≤ M := by
  have := le_max_right M0 0
  have := norm_nonneg b
  simp only [M]; linarith
 have hP : ∀ z ∈ P, ‖z - b‖ < M := by
  intro z hz
  have h1 := norm_sub_le z b
  have h2 := q4 z hz
  have h3 := le_max_left M0 0
  simp only [M]; linarith
 let Λ : ℝ := max 1 (2 * M / η)
 have q5 : 1 ≤ Λ := le_max_left _ _
 have w3 : M ≤ Λ * (η / 2) := by
  have := (div_le_iff₀ v4).mp (le_max_right 1 (2 * M / η))
  simp only [Λ]; linarith
 let h : ℝ → ℝ := fun r => max (min (Λ * r) (M + r / 2)) r
 have mh : StrictMono h := by
  intro x y hxy
  exact max_lt_max (min_lt_min (mul_lt_mul_of_pos_left hxy (by linarith)) (by linarith)) hxy
 have ch : Continuous h := by fun_prop
 have v2 : ∀ r ≤ 0, h r = r := by
  intro r hr
  refine max_eq_right ((min_le_left _ _).trans ?_)
  nlinarith
 have v3 : ∀ r, 2 * M ≤ r → h r = r := by
  intro r hr
  exact max_eq_right ((min_le_right _ _).trans (by linarith))
 have sh : Function.Surjective h := by
  refine ch.surjective (tendsto_atTop_mono (fun r => le_max_right _ _) tendsto_id) ?_
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_le_atBot 0] with r hr
  exact (v2 r hr).symm
 let H : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective h mh sh).toHomeomorph
 obtain ⟨F, hF, nF⟩ := radialH (h := H) (v2 0 le_rfl) mh
 let s : ℂ ≃ₜ ℂ := Homeomorph.addRight b
 have es : ∀ z, s z = z + b := fun z => rfl
 have w4 : ∀ z, s.symm z = z - b := fun z => by rw [s.symm_apply_eq, es]; ring
 refine ⟨s.symm.trans (F.trans s), 2 * M + ‖b‖, fun z hz => ?_, fun z hz => ?_⟩
 ·have h1 : 2 * M ≤ ‖z - b‖ := by
   have := norm_sub_norm_le z b
   linarith
  change s (F (s.symm z)) = z
  rw [w4, hF]
  have : H ‖z - b‖ = ‖z - b‖ := v3 _ h1
  rw [this, div_self (by linarith), es]; simp
 ·refine ⟨s (F.symm (z - b)), hB ?_, ?_⟩
  ·rw [mem_ball, dist_eq_norm, es, add_sub_cancel_right]
   by_contra h'
   rw [not_lt] at h'
   have h1 := nF (F.symm (z - b))
   rw [F.apply_symm_apply] at h1
   have h2 : M ≤ h (η / 2) := by
    refine le_trans (le_min w3 (by linarith)) (le_max_left _ _)
   have h3 : h (η / 2) ≤ h ‖F.symm (z - b)‖ := mh.monotone (by linarith)
   have h4 : H ‖F.symm (z - b)‖ = h ‖F.symm (z - b)‖ := rfl
   have := hP z hz
   linarith
  ·change s (F (s.symm (s _))) = z
   rw [s.symm_apply_apply, F.apply_symm_apply, es]; ring
lemma engulf {V : Set ℂ} (oV : IsOpen V) (χ : ℂ ≃ₜ V) {B P : Set ℂ} (oB : IsOpen B)
  (nB : B.Nonempty) (BV : B ⊆ V) (kP : IsCompact P) (PV : P ⊆ V) :
  ∃ g g' : ℂ → ℂ, Continuous g ∧ Continuous g' ∧ (∀ z ∉ V, g z = z) ∧ (∀ z ∉ V, g' z = z) ∧
   MapsTo g V V ∧ MapsTo g' V V ∧ (∀ z ∈ V, g' (g z) = z) ∧ (∀ z ∈ V, g (g' z) = z) ∧
   P ⊆ g '' B := by
 let j : ℂ → ℂ := fun z => (χ z).1
 have ej : IsOpenEmbedding j := oV.isOpenEmbedding_subtypeVal.comp χ.isOpenEmbedding
 have rj : range j = V := by
  ext x
  constructor
  ·rintro ⟨z, rfl⟩; exact (χ z).2
  ·intro hx; exact ⟨χ.symm ⟨x, hx⟩, by simp only [j]; rw [χ.apply_symm_apply]⟩
 obtain ⟨τ, M, hM, w3⟩ := expand (B := j ⁻¹' B) (P := j ⁻¹' P) (oB.preimage ej.continuous)
  (by
    obtain ⟨x, hx⟩ := nB
    obtain ⟨z, rfl⟩ : x ∈ range j := by rw [rj]; exact BV hx
    exact ⟨z, hx⟩)
  (ej.isInducing.isCompact_preimage' kP (by rw [rj]; exact PV))
 obtain ⟨g, cg, g1, g2⟩ := transfer oV χ τ.continuous hM
 obtain ⟨g', v3, v2, q4⟩ := transfer oV χ τ.symm.continuous (M := M) (fun z hz => by
  rw [τ.symm_apply_eq]; exact (hM z hz).symm)
 have ex : ∀ z ∈ V, ∃ x, (χ x).1 = z := fun z hz => by rw [← rj] at hz; exact hz
 refine ⟨g, g', cg, v3, g2, q4, ?_, ?_, ?_, ?_, ?_⟩
 ·intro z hz
  obtain ⟨x, rfl⟩ := ex z hz
  rw [g1]; exact (χ _).2
 ·intro z hz
  obtain ⟨x, rfl⟩ := ex z hz
  rw [v2]; exact (χ _).2
 ·intro z hz
  obtain ⟨x, rfl⟩ := ex z hz
  rw [g1, v2, τ.symm_apply_apply]
 ·intro z hz
  obtain ⟨x, rfl⟩ := ex z hz
  rw [v2, g1, τ.apply_symm_apply]
 ·intro z hz
  obtain ⟨x, rfl⟩ := ex z (PV hz)
  obtain ⟨y, hy, rfl⟩ := w3 (show x ∈ j ⁻¹' P from hz)
  exact ⟨_, hy, g1 y⟩
theorem zg27 {J : Type} {V : J → Set ℂ} (oV : ∀ j, IsOpen (V j))
  (v3 : Pairwise fun i j => Disjoint (V i) (V j)) (bV : ∀ j, Bornology.IsBounded (V j))
  (v2 : ∀ ε > 0, {j | ¬ diam (V j) < ε}.Finite) (hV : ∀ j, Nonempty (ℂ ≃ₜ V j))
  {B P : J → Set ℂ} (oB : ∀ j, IsOpen (B j)) (nB : ∀ j, (B j).Nonempty) (BV : ∀ j, B j ⊆ V j)
  (kP : ∀ j, IsCompact (P j)) (PV : ∀ j, P j ⊆ V j) :
  ∃ σ : ℂ ≃ₜ ℂ, (∀ z, (∀ j, z ∉ V j) → σ z = z) ∧ (∀ j, MapsTo σ (V j) (V j)) ∧
   ∀ j, P j ⊆ σ '' B j := by
 choose g g' cg cg' o o' m m' l r c using
  fun j => engulf (oV j) (hV j).some (oB j) (nB j) (BV j) (kP j) (PV j)
 obtain ⟨G, cG, G1, G2⟩ := glue v3 bV v2 cg o m
 obtain ⟨G', v4, w3, q4⟩ := glue v3 bV v2 cg' o' m'
 refine ⟨{
  toFun := G
  invFun := G'
  left_inv := fun z => ?_
  right_inv := fun z => ?_
  continuous_toFun := cG
  continuous_invFun := v4 }, G2, fun j z hz => ?_, fun j z hz => ?_⟩
 ·by_cases h : ∃ j, z ∈ V j
  ·obtain ⟨j, hj⟩ := h
   rw [G1 j z hj, w3 j _ (m j hj), l j z hj]
  ·have h : ∀ j, z ∉ V j := fun j hj => h ⟨j, hj⟩
   rw [G2 z h, q4 z h]
 ·by_cases h : ∃ j, z ∈ V j
  ·obtain ⟨j, hj⟩ := h
   rw [w3 j z hj, G1 j _ (m' j hj), r j z hj]
  ·have h : ∀ j, z ∉ V j := fun j hj => h ⟨j, hj⟩
   rw [q4 z h, G2 z h]
 ·change G z ∈ V j
  rw [G1 j z hz]; exact m j hz
 ·obtain ⟨x, hx, rfl⟩ := c j hz
  exact ⟨x, hx, G1 j x (BV j hx)⟩
end OMA.S_mo_428998.Flat.Stp
namespace OMA.S_mo_428998.Flat.Stp
open Set Metric Topology Filter
open scoped ComplexConjugate
lemma moduli {J : Type} [Countable J] {O : J → Set ℂ} (oO : ∀ j, IsOpen (O j))
  (nO : ∀ j, (O j).Nonempty) (O1 : ∀ j, ∀ w ∈ O j, 1 < ‖w‖) :
  ∃ w : J → ℂ, (∀ j, w j ∈ O j) ∧ Function.Injective fun j => ‖w j‖ := by
 obtain ⟨n, hn⟩ := exists_injective_nat J
 have key : ∀ j, ∃ w ∈ O j, ∃ q : ℚ, ‖w‖ = q + n j * √2 := by
  intro j
  obtain ⟨v, hv⟩ := nO j
  obtain ⟨ρ, v2, hB⟩ := Metric.isOpen_iff.mp (oO j) v hv
  have v1 := O1 j v hv
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show ‖v‖ - n j * √2 < ‖v‖ + ρ - n j * √2 by linarith)
  let t : ℝ := q + n j * √2
  have t1 : ‖v‖ < t := by simp only [t]; linarith
  have t2 : t < ‖v‖ + ρ := by simp only [t]; linarith
  have v0 : 0 < ‖v‖ := by linarith
  refine ⟨((t / ‖v‖ : ℝ) : ℂ) * v, hB ?_, q, ?_⟩
  ·have e : ((t / ‖v‖ : ℝ) : ℂ) * v - v = ((t / ‖v‖ - 1 : ℝ) : ℂ) * v := by push_cast; ring
   have e2 : (t / ‖v‖ - 1) = (t - ‖v‖) / ‖v‖ := by field_simp
   rw [mem_ball, dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_eq_abs, e2,
    abs_of_pos (div_pos (by linarith) v0), div_mul_cancel₀ _ v0.ne']
   linarith
  ·rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) v0),
    div_mul_cancel₀ _ v0.ne']
 choose w hw q hq using key
 refine ⟨w, hw, fun i j h => hn ?_⟩
 have h : ‖w i‖ = ‖w j‖ := h
 rw [hq, hq] at h
 by_contra hne
 have h1 : ((n i : ℝ) - n j) * √2 = q j - q i := by linarith
 have h2 : ((n i : ℝ) - n j) ≠ 0 := by
  intro h3; exact hne (by exact_mod_cast sub_eq_zero.mp h3)
 have h3 : √2 = ((q j - q i) / ((n i : ℚ) - n j) : ℚ) := by
  push_cast
  rw [eq_div_iff h2]; linarith
 exact irrational_sqrt_two ⟨_, h3.symm⟩
theorem bumps {J : Type} {r : J → ℝ} (r1 : ∀ j, 1 < r j) (ri : Function.Injective r)
  (w4 : ∀ η > 0, {j | 1 + η ≤ r j}.Finite) {R : ℝ} (rR : ∀ j, r j < R) (t : J → ℝ) (t' : ℝ) :
  ∃ f : ℝ → ℝ, ContinuousOn f (Ioi 1) ∧ (∀ j, ∃ η > 0, ∀ x, |x - r j| < η → f x = t j) ∧
   (∀ x, R + 1 ≤ x → f x = t') ∧
   ((∀ ε > 0, {j | ε ≤ |t j|}.Finite) →
    ∀ ε > 0, ∃ δ > 0, ∀ x, 1 < x → x < 1 + δ → x < R → |f x| < ε) := by
 have key : ∀ j, ∃ η > 0, η ≤ (r j - 1) / 8 ∧ η ≤ 1 / 8 ∧ ∀ i, i ≠ j → 4 * η ≤ |r i - r j| := by
  intro j
  have hj := r1 j
  have fS : (r '' ({i | 1 + (r j - 1) / 2 ≤ r i} \ {j})).Finite :=
   ((w4 _ (by linarith)).sdiff).image r
  have nm : r j ∈ (r '' ({i | 1 + (r j - 1) / 2 ≤ r i} \ {j}))ᶜ := by
   rintro ⟨i, ⟨-, h1⟩, h2⟩; exact h1 (ri h2)
  obtain ⟨ε, v3, hB⟩ := Metric.isOpen_iff.mp fS.isClosed.isOpen_compl _ nm
  have a1 := min_le_left (ε / 4) (min ((r j - 1) / 8) (1 / 8))
  have a2 := (min_le_right (ε / 4) (min ((r j - 1) / 8) (1 / 8))).trans (min_le_left _ _)
  have a3 := (min_le_right (ε / 4) (min ((r j - 1) / 8) (1 / 8))).trans (min_le_right _ _)
  refine ⟨min (ε / 4) (min ((r j - 1) / 8) (1 / 8)),
   lt_min (by linarith) (lt_min (by linarith) (by norm_num)), a2, a3, fun i hi => ?_⟩
  by_cases h : 1 + (r j - 1) / 2 ≤ r i
  ·have : ε ≤ |r i - r j| := by
    by_contra h'
    exact hB (by rw [mem_ball, Real.dist_eq]; exact not_le.mp h') ⟨i, ⟨h, hi⟩, rfl⟩
   linarith
  ·rw [not_le] at h
   have := neg_abs_le (r i - r j)
   linarith
 choose η hη h1 h2 h3 using key
 let cl : ℝ → ℝ := fun x => max 0 (min 1 x)
 have v5 : Continuous cl := by fun_prop
 have v2 : ∀ x ≤ 0, cl x = 0 := fun x hx => max_eq_left ((min_le_right _ _).trans hx)
 have v4 : ∀ x, 1 ≤ x → cl x = 1 := fun x hx => by
  simp only [cl]; rw [min_eq_left hx]; exact max_eq_right zero_le_one
 have w5 : ∀ x, |cl x| ≤ 1 := fun x => by
  rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _)
 let b : J → ℝ → ℝ := fun j x => t j * cl (2 - |x - r j| / η j)
 have bs : ∀ j x, b j x ≠ 0 → |x - r j| < 2 * η j := by
  intro j x h
  by_contra h'
  rw [not_lt] at h'
  apply h
  simp only [b]
  rw [v2 _ (by have := (le_div_iff₀ (hη j)).mpr h'; linarith), mul_zero]
 have un : ∀ i j x, |x - r i| < 2 * η i → |x - r j| < 2 * η j → i = j := by
  intro i j x hi hj
  by_contra h
  have a1 := h3 j i h
  have a2 := h3 i j (Ne.symm h)
  rw [abs_sub_comm] at a2
  have a3 := abs_sub_le (r i) x (r j)
  rw [abs_sub_comm (r i) x] at a3
  linarith
 have sg : ∀ j x, |x - r j| < 2 * η j → ∑ᶠ i, b i x = b j x := by
  intro j x hx
  refine finsum_eq_single _ j fun i hi => ?_
  by_contra h
  exact hi (un _ _ x (bs i x h) hx)
 let f : ℝ → ℝ := fun x => ∑ᶠ i, b i x + t' * cl (2 * (x - R) - 1)
 have q4 : ∀ j x, |x - r j| < 2 * η j → x < R + 1 / 2 := by
  intro j x hx
  have := (abs_lt.mp hx).2
  have := rR j
  have := h2 j
  linarith
 refine ⟨f, ?_, fun j => ⟨η j, hη j, fun x hx => ?_⟩, fun x hx => ?_, fun hs ε v3 => ?_⟩
 ·refine ContinuousOn.add ?_ (by fun_prop)
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_finsum (f := fun j (x : Ioi (1:ℝ)) => b j x) (fun j => ?_) ?_
  ·have : Continuous (b j) := by
    refine continuous_const.mul (v5.comp ?_)
    exact continuous_const.sub (Continuous.div_const (by fun_prop) _)
   exact this.comp continuous_subtype_val
  ·intro x
   have hx : (1:ℝ) < x := x.2
   refine ⟨{y | 1 + (x - 1) / 2 < y.1}, (isOpen_lt continuous_const
    continuous_subtype_val).mem_nhds (show 1 + ((x:ℝ) - 1) / 2 < x by linarith), ?_⟩
   refine (w4 ((x - 1) / 4) (by linarith)).subset ?_
   rintro j ⟨y, hy1, hy2⟩
   have a1 := (abs_lt.mp (bs j y hy1)).2
   have a2 : 1 + ((x:ℝ) - 1) / 2 < y := hy2
   have a3 := h1 j
   have a4 := r1 j
   change 1 + ((x:ℝ) - 1) / 4 ≤ r j
   linarith
 ·have q5 : |x - r j| < 2 * η j := by have := hη j; linarith
  have a1 := q4 j x q5
  simp only [f]
  rw [sg j x q5, v2 (2 * (x - R) - 1) (by linarith)]
  simp only [b]
  rw [v4 _ (by have := (div_lt_one (hη j)).mpr hx; linarith)]; ring
 ·simp only [f]
  rw [v4 _ (by linarith)]
  have : ∀ i, b i x = 0 := by
   intro i
   by_contra h
   have := q4 i x (bs i x h)
   linarith
  simp only [this]
  rw [finsum_zero]; ring
 ·have fS := hs ε v3
  have : ∃ δ > 0, ∀ j ∈ {j | ε ≤ |t j|}, δ ≤ (r j - 1) / 2 := by
   have := (fS.image fun j => (r j - 1) / 2)
   have nm : (0:ℝ) ∈ ((fun j => (r j - 1) / 2) '' {j | ε ≤ |t j|})ᶜ := by
    rintro ⟨j, -, h⟩
    have := r1 j
    have h : (r j - 1) / 2 = 0 := h
    linarith
   obtain ⟨δ, w3, hB⟩ := Metric.isOpen_iff.mp this.isClosed.isOpen_compl _ nm
   refine ⟨δ, w3, fun j hj => ?_⟩
   by_contra h
   refine hB ?_ ⟨j, hj, rfl⟩
   have := r1 j
   rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
   exact not_le.mp h
  obtain ⟨δ, w3, hd⟩ := this
  refine ⟨δ, w3, fun x x1 x2 x3 => ?_⟩
  simp only [f]
  rw [v2 (2 * (x - R) - 1) (by linarith), mul_zero, add_zero]
  by_cases h : ∃ j, |x - r j| < 2 * η j
  ·obtain ⟨j, hj⟩ := h
   rw [sg j x hj]
   by_cases h4 : ε ≤ |t j|
   ·have a1 := hd j h4
    have a2 := (abs_lt.mp hj).1
    have a3 := h1 j
    have a4 := r1 j
    linarith
   ·refine lt_of_le_of_lt ?_ (not_le.mp h4)
    simp only [b]
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (w5 _)
  ·have : ∀ i, b i x = 0 := by
    intro i
    by_contra h5
    exact h ⟨i, bs i x h5⟩
   simp only [this]
   rw [finsum_zero, abs_zero]; exact v3
end OMA.S_mo_428998.Flat.Stp
namespace OMA.S_mo_428998.Flat.Stp
open Set Metric Topology Filter
open scoped ComplexConjugate
lemma za32 {K : Set ℂ} (kK : IsCompact K) {f p : ℂ → ℂ} (cf : ContinuousOn f K)
  (h : ∀ w ∈ K, p (f w) = w) : ContinuousOn p (f '' K) := by
 rw [continuousOn_iff_isClosed]
 intro t ht
 refine ⟨f '' (K ∩ t), ((kK.inter_right ht).image_of_continuousOn
  (cf.mono inter_subset_left)).isClosed, ?_⟩
 ext x
 constructor
 ·rintro ⟨h1, w, hw, rfl⟩
  have h1 : p (f w) ∈ t := h1
  rw [h w hw] at h1
  exact ⟨⟨w, ⟨hw, h1⟩, rfl⟩, ⟨w, hw, rfl⟩⟩
 ·rintro ⟨⟨w, ⟨hw, h1⟩, rfl⟩, h2⟩
  refine ⟨?_, h2⟩
  change p (f w) ∈ t
  rw [h w hw]; exact h1
lemma za21 {Y A : Set ℂ} (cA : IsCompact A) (nA : A.Nonempty) (C : Collar Y A) :
  ∃ p : ℂ → ℂ, ContinuousOn p Aᶜ ∧ (∀ w ∈ Ext, p (C.q w) = w) ∧
   ∀ z ∈ Aᶜ, p z ∈ Ext ∧ C.q (p z) = z := by
 classical
 let p := Function.invFunOn C.q Ext
 have p1 : ∀ z ∈ Aᶜ, p z ∈ Ext ∧ C.q (p z) = z := by
  intro z hz
  rw [← C.img] at hz
  exact ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
 have qA : ∀ w ∈ Ext, C.q w ∈ Aᶜ := fun w hw => by rw [← C.img]; exact ⟨w, hw, rfl⟩
 have p2 : ∀ w ∈ Ext, p (C.q w) = w := fun w hw =>
  C.inj (p1 _ (qA w hw)).1 hw (p1 _ (qA w hw)).2
 refine ⟨p, fun z0 w3 => ContinuousAt.continuousWithinAt ?_, p2, p1⟩
 have d0 : 0 < infDist z0 A := (cA.isClosed.notMem_iff_infDist_pos nA).mp w3
 obtain ⟨δ, q4, h1⟩ := C.toA (infDist z0 A / 2) (by linarith)
 have nc := norm_pos_iff.mpr C.hc
 let K : Set ℂ := closedBall 0 (max C.R ((‖z0‖ + 1) / ‖C.c‖)) ∩ {w | 1 + δ ≤ ‖w‖}
 have kK : IsCompact K := (isCompact_closedBall _ _).inter_right
  (isClosed_le continuous_const continuous_norm)
 have KE : K ⊆ Ext := fun w hw => by
  have : 1 + δ ≤ ‖w‖ := hw.2
  change 1 < ‖w‖; linarith
 have hc := za32 kK (C.cont.mono KE) (p := p) (fun w hw => p2 w (KE hw))
 refine hc.continuousAt ?_
 have o : IsOpen (ball z0 1 ∩ {z | infDist z0 A / 2 < infDist z A}) :=
  isOpen_ball.inter (isOpen_lt continuous_const (continuous_infDist_pt A))
 refine mem_of_superset (o.mem_nhds ⟨mem_ball_self one_pos, by
  change infDist z0 A / 2 < infDist z0 A; linarith⟩) ?_
 rintro z ⟨hz1, v2⟩
 have v2 : infDist z0 A / 2 < infDist z A := v2
 have v3 : z ∈ Aᶜ := fun h => by rw [infDist_zero_of_mem h] at v2; linarith
 obtain ⟨e1, e2⟩ := p1 z v3
 refine ⟨p z, ⟨?_, ?_⟩, e2⟩
 ·rw [mem_closedBall_zero_iff]
  rcases le_total C.R ‖p z‖ with h | h
  ·refine le_trans ?_ (le_max_right _ _)
   have h2 := C.lin _ h
   rw [e2] at h2
   have h3 : ‖z‖ = ‖C.c‖ * ‖p z‖ := by rw [← norm_mul, ← h2]
   rw [le_div_iff₀ nc]
   have h4 := norm_sub_norm_le z z0
   have h5 := mem_ball.mp hz1
   rw [dist_eq_norm] at h5
   linarith
  ·exact h.trans (le_max_left _ _)
 ·change 1 + δ ≤ ‖p z‖
  by_contra h
  have := h1 (p z) e1 (not_le.mp h)
  rw [e2] at this
  linarith
theorem za28 {Y A : Set ℂ} (cA : IsCompact A) (nA : A.Nonempty) (C : Collar Y A) {υ : ℝ → ℂ}
  (w3 : ContinuousOn υ (Ioi 1)) (v3 : ∀ x, ‖υ x‖ = 1)
  (h : ∀ ε > 0, ∃ δ > 0, ∀ w, 1 < ‖w‖ → ‖w‖ < 1 + δ →
   ‖C.q (υ ‖w‖ * conj w) - C.q w‖ < ε) :
  ∃ k : ℂ ≃ₜ ℂ, (∀ z ∈ A, k z = z) ∧ ∀ w ∈ Ext, k (C.q w) = C.q (υ ‖w‖ * conj w) := by
 classical
 obtain ⟨p, cp, p2, p1⟩ := za21 cA nA C
 have qA : ∀ w ∈ Ext, C.q w ∈ Aᶜ := fun w hw => by rw [← C.img]; exact ⟨w, hw, rfl⟩
 let S : ℂ → ℂ := fun w => υ ‖w‖ * conj w
 have nS : ∀ w, ‖S w‖ = ‖w‖ := fun w => by
  simp only [S]; rw [norm_mul, v3, one_mul, Complex.norm_conj]
 have SS : ∀ w, S (S w) = w := by
  intro w
  have h1 : S (S w) = υ ‖w‖ * conj (S w) := by
   change υ ‖S w‖ * conj (S w) = _
   rw [nS]
  rw [h1]
  simp only [S]
  rw [map_mul, Complex.conj_conj, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, v3]
  simp
 have mS : ∀ w ∈ Ext, S w ∈ Ext := fun w hw => by
  change 1 < ‖S w‖; rw [nS]; exact hw
 let k : ℂ → ℂ := fun z => if z ∈ A then z else C.q (S (p z))
 have k1 : ∀ z ∈ A, k z = z := fun z hz => if_pos hz
 have k2 : ∀ w ∈ Ext, k (C.q w) = C.q (S w) := fun w hw => by
  simp only [k]; rw [if_neg (qA w hw), p2 w hw]
 have kk : ∀ z, k (k z) = z := by
  intro z
  by_cases hz : z ∈ A
  ·rw [k1 z hz, k1 z hz]
  ·obtain ⟨e1, e2⟩ := p1 z hz
   rw [← e2, k2 _ e1, k2 _ (mS _ e1), SS]
 have ck : Continuous k := by
  rw [continuous_iff_continuousAt]
  intro z0
  by_cases hz : z0 ∈ A
  ·rw [Metric.continuousAt_iff]
   intro ε w4
   obtain ⟨δ, v4, h1⟩ := h (ε / 2) (by linarith)
   obtain ⟨q4, v2, h2⟩ := C.offA δ v4
   refine ⟨min q4 (ε / 2), lt_min v2 (by linarith), fun z hd => ?_⟩
   have d1 := hd.trans_le (min_le_left _ _)
   have d2 := hd.trans_le (min_le_right _ _)
   rw [k1 z0 hz]
   by_cases hzA : z ∈ A
   ·rw [k1 z hzA]; linarith
   ·obtain ⟨e1, e2⟩ := p1 z hzA
    have h3 : ‖p z‖ < 1 + δ := by
     by_contra h'
     have h4 := h2 _ (not_lt.mp h')
     rw [e2] at h4
     have := infDist_le_dist_of_mem (x := z) hz
     linarith
    have h4 := h1 _ e1 h3
    have h5 : k z = C.q (S (p z)) := if_neg hzA
    have h6 := dist_triangle (k z) z z0
    have h7 : dist (k z) z < ε / 2 := by
     rw [h5, dist_eq_norm]
     nth_rewrite 2 [← e2]
     exact h4
    linarith
  ·have c1 : ContinuousOn (fun z => C.q (S (p z))) Aᶜ := by
    refine C.cont.comp ?_ fun z hz => mS _ (p1 z hz).1
    exact (w3.comp (continuous_norm.comp_continuousOn cp) fun z hz => (p1 z hz).1).mul
     (Complex.continuous_conj.comp_continuousOn cp)
   refine (c1.continuousAt (cA.isClosed.isOpen_compl.mem_nhds hz)).congr ?_
   filter_upwards [cA.isClosed.isOpen_compl.mem_nhds hz] with z hz
   exact (if_neg hz).symm
 exact ⟨⟨⟨k, k, kk, kk⟩, ck, ck⟩, k1, k2⟩
theorem disc {Y A : Set ℂ} (cA : IsCompact A) (nA : A.Nonempty) (C : Collar Y A) {O : Set ℂ}
  (oO : IsOpen O) (OE : O ⊆ Ext) {w0 : ℂ} (w3 : w0 ∈ O) {υ : ℝ → ℂ} {υ0 : ℂ}
  (e0 : υ0 * conj w0 = w0) {η : ℝ} (w4 : 0 < η) (q4 : ∀ x, |x - ‖w0‖| < η → υ x = υ0)
  {k : ℂ → ℂ} (hk : ∀ w ∈ Ext, k (C.q w) = C.q (υ ‖w‖ * conj w)) :
  ∃ ψ : ℂ → ℂ, IsOpenEmbedding ψ ∧ range ψ ⊆ C.q '' O ∧ ∀ z, k (ψ z) = ψ (conj z) := by
 obtain ⟨p, cp, p2, p1⟩ := za21 cA nA C
 obtain ⟨v4, v3, hB⟩ := Metric.isOpen_iff.mp oO w0 w3
 let ρ := min v4 η
 have v2 : 0 < ρ := lt_min v3 w4
 have w1 : 0 < ‖w0‖ := lt_trans one_pos (OE w3)
 let l : ℂ := w0 / ‖w0‖
 have nl : ‖l‖ = 1 := by
  simp only [l]; rw [norm_div, Complex.norm_real, norm_norm, div_self w1.ne']
 have l0 : l ≠ 0 := norm_ne_zero_iff.mp (by rw [nl]; exact one_ne_zero)
 have el : υ0 * conj l = l := by
  simp only [l]; rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, e0]
 let m : ℂ → ℂ := OpenPartialHomeomorph.univUnitBall (E := ℂ)
 have em : IsOpenEmbedding m := OpenPartialHomeomorph.isOpenEmbedding _ rfl
 have nm : ∀ z, ‖m z‖ < 1 := fun z => by
  have := (OpenPartialHomeomorph.univUnitBall (E := ℂ)).map_source (mem_univ z)
  exact mem_ball_zero_iff.mp this
 have cm : ∀ z, m (conj z) = conj (m z) := by
  intro z
  simp only [m, OpenPartialHomeomorph.univUnitBall_apply, Complex.norm_conj, Complex.real_smul,
   map_mul, Complex.conj_ofReal]
 have q5 : (ρ : ℂ) * l ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr v2.ne') l0
 let g : ℂ → ℂ := fun z => w0 + (ρ * l) * m z
 have eg : IsOpenEmbedding g :=
  ((Homeomorph.mulLeft₀ _ q5).trans (Homeomorph.addLeft w0)).isOpenEmbedding.comp em
 have dg : ∀ z, ‖g z - w0‖ < ρ := by
  intro z
  simp only [g]
  rw [add_sub_cancel_left, norm_mul, norm_mul, nl, mul_one, Complex.norm_real, Real.norm_eq_abs,
   abs_of_pos v2]
  exact mul_lt_of_lt_one_right v2 (nm z)
 have gO : ∀ z, g z ∈ O := fun z => hB (by
  rw [mem_ball, dist_eq_norm]; exact (dg z).trans_le (min_le_left _ _))
 refine ⟨fun z => C.q (g z), ?_, ?_, fun z => ?_⟩
 ·refine IsOpenEmbedding.of_continuous_injective_isOpenMap
   (C.cont.comp_continuous eg.continuous fun z => OE (gO z))
   (fun x y h => eg.injective (C.inj (OE (gO x)) (OE (gO y)) h)) fun U hU => ?_
  have o := cp.isOpen_inter_preimage cA.isClosed.isOpen_compl (eg.isOpenMap U hU)
  convert o using 1
  ext x
  constructor
  ·rintro ⟨z, hz, rfl⟩
   refine ⟨by rw [← C.img]; exact ⟨_, OE (gO z), rfl⟩, ?_⟩
   change p (C.q (g z)) ∈ g '' U
   rw [p2 _ (OE (gO z))]; exact ⟨z, hz, rfl⟩
  ·rintro ⟨h1, z, hz, h2⟩
   refine ⟨z, hz, ?_⟩
   change C.q (g z) = x
   rw [h2]; exact (p1 x h1).2
 ·rintro _ ⟨z, rfl⟩; exact ⟨_, gO z, rfl⟩
 ·change k (C.q (g z)) = C.q (g (conj z))
  rw [hk _ (OE (gO z)), q4 _ (((abs_norm_sub_norm_le _ _).trans_lt (dg z)).trans_le
   (min_le_right _ _))]
  congr 1
  simp only [g]
  rw [cm, map_add, map_mul, map_mul, Complex.conj_ofReal]
  linear_combination e0 + (ρ : ℂ) * conj (m z) * el
end OMA.S_mo_428998.Flat.Stp
namespace OMA.S_mo_428998.Flat
open Set Metric Topology Filter
open scoped ComplexConjugate
open Stp
lemma Stp.sq_near {κ : ℝ} (v2 : 0 < κ) {v w : ℂ} {δ : ℝ} (d1 : δ ≤ 1 / 2) (d2 : δ ≤ κ / 40)
  (v1 : ‖v‖ < 1 + δ) (w1 : 1 < ‖w‖) (vw : ‖w - v‖ < ‖v‖ - 1) (vi : |v.im| < κ / 8) :
  ‖w ^ 2 - 1‖ < κ := by
 have h1 : ‖w‖ < 1 + 2 * δ := by have := norm_sub_norm_le w v; linarith
 have h2 : |w.im| < κ / 8 + δ := by
  have a1 : w.im = v.im + (w - v).im := by simp
  have a2 := Complex.abs_im_le_norm (w - v)
  have a3 := abs_add_le v.im (w - v).im
  rw [a1]; linarith
 have e : w ^ 2 - 1 = w * (2 * w.im * Complex.I) + ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) := by
  have h3 : w - conj w = 2 * w.im * Complex.I := by
   rw [Complex.sub_conj]; push_cast; ring
  have h4 : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
   rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← h3]
  push_cast at h4 ⊢
  linear_combination h4
 have n1 : ‖w * (2 * w.im * Complex.I)‖ = ‖w‖ * (2 * |w.im|) := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  simp
 have n2 : ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ)‖ = ‖w‖ ^ 2 - 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
 rw [e]
 refine (norm_add_le _ _).trans_lt ?_
 rw [n1, n2]
 have := abs_nonneg w.im
 nlinarith
theorem step {Y : Set ℂ} (g : Good Y) {a : ℂ} (ha : a ∈ Y) :
  ∃ R > 0, ∀ δ > 0, ∃ (k : ℂ ≃ₜ ℂ) (J : Type) (ψ : J → ℂ → ℂ), Discs Y R k J ψ ∧
   (∀ z ∈ connectedComponentIn Y a, k z = z) ∧
   (∀ j, Disjoint (range (ψ j)) (connectedComponentIn Y a)) ∧
   (∀ j, ∃ y ∈ Y, y ∉ connectedComponentIn Y a ∧
    range (ψ j) ⊆ thickening δ (connectedComponentIn Y y)) := by
 have cY : IsCompact Y := g.1
 have aA : a ∈ connectedComponentIn Y a := mem_connectedComponentIn ha
 have AY : connectedComponentIn Y a ⊆ Y := connectedComponentIn_subset _ _
 have q8 : IsClosed (connectedComponentIn Y a) := closure_subset_iff_isClosed.mp
  (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure aA)
   (closure_minimal AY cY.isClosed))
 obtain ⟨C⟩ := za22 g ha
 have w3 := fun (R δ : ℝ) (h1 : Y ⊆ ball 0 R) (h2 : 0 < δ) => zc23 g ha h1 h2
 generalize connectedComponentIn Y a = A at aA AY q8 C w3 ⊢
 have cA : IsCompact A := cY.of_isClosed_subset q8 AY
 have nA : A.Nonempty := ⟨a, aA⟩
 obtain ⟨R0, q9, YR⟩ : ∃ R0 > 0, Y ⊆ ball (0:ℂ) R0 := by
  obtain ⟨M, hM⟩ := cY.isBounded.exists_norm_le
  refine ⟨max M 0 + 1, by have := le_max_right M 0; linarith, fun y hy => ?_⟩
  have := le_max_left M 0
  have := hM y hy
  rw [mem_ball_zero_iff]; linarith
 have nc := norm_pos_iff.mpr C.hc
 let R' := max C.R (R0 / ‖C.c‖) + 1
 have RR : C.R < R' := by have := le_max_left C.R (R0 / ‖C.c‖); simp only [R']; linarith
 have R1 : 1 < R' := C.hR.trans RR
 have bd : ∀ w ∈ Ext, C.q w ∈ ball (0:ℂ) R0 → ‖w‖ < R' := by
  intro w _ h
  by_contra h'
  rw [not_lt] at h'
  rw [C.lin w (by linarith), mem_ball_zero_iff, norm_mul, mul_comm, ← lt_div_iff₀ nc] at h
  have := le_max_right C.R (R0 / ‖C.c‖)
  simp only [R'] at h'
  linarith
 refine ⟨max R0 (‖C.c‖ * (R' + 1)), lt_max_of_lt_left q9, fun δ w10 => ?_⟩
 obtain ⟨J, V, oV, VR, q4, VA, w8, hV, kV, nV, v8, q5⟩ := w3 R0 δ YR w10
 have cJ : Countable J := q4.countable_of_isOpen_disjoint oV fun j => (nV j).mono inter_subset_right
 choose y hy using nV
 have yA : ∀ j, y j ∉ A := fun j => disjoint_left.mp (VA j) (hy j).2
 have ev : ∀ j, ∃ v ∈ Ext, C.q v = y j := fun j => by
  have : y j ∈ Aᶜ := yA j
  rw [← C.img] at this; exact this
 choose v hv qv using ev
 have oE : IsOpen Ext := isOpen_lt continuous_const continuous_norm
 have oO : ∀ j, IsOpen (Ext ∩ C.q ⁻¹' V j) := fun j => C.cont.isOpen_inter_preimage oE (oV j)
 have q6 : ∀ η > 0, {j | 1 + η ≤ ‖v j‖}.Finite := by
  intro η q7
  obtain ⟨ε, v3, h⟩ := C.offA η q7
  refine (q5 ε v3).subset fun j hj hc => ?_
  have h1 := h (v j) hj
  have h2 := (mem_thickening_iff_infDist_lt nA).mp (hc.2 (hy j).2)
  rw [qv] at h1
  linarith
 obtain ⟨w, hw, iw⟩ := moduli (O := fun j => (Ext ∩ C.q ⁻¹' V j) ∩ ball (v j) (‖v j‖ - 1))
  (fun j => (oO j).inter isOpen_ball)
  (fun j => ⟨v j, ⟨hv j, by change C.q (v j) ∈ V j; rw [qv]; exact (hy j).2⟩,
   mem_ball_self (sub_pos.mpr (hv j))⟩)
  (fun j w hw => hw.1.1)
 have wE : ∀ j, 1 < ‖w j‖ := fun j => (hw j).1.1
 have wv : ∀ j, ‖w j - v j‖ < ‖v j‖ - 1 := fun j => by
  rw [← dist_eq_norm]; exact mem_ball.mp (hw j).2
 let t : J → ℝ := fun j => (w j ^ 2).arg
 obtain ⟨f, cf, f1, f2, f3⟩ := bumps (r := fun j => ‖w j‖) wE iw (fun η q7 => by
   refine (q6 (η / 2) (by linarith)).subset fun j hj => ?_
   have hj : 1 + η ≤ ‖w j‖ := hj
   have := norm_sub_norm_le (w j) (v j)
   have := wv j
   change 1 + η / 2 ≤ ‖v j‖
   linarith) (R := R') (fun j => bd _ (wE j) (VR j (hw j).1.2)) t (conj C.c / C.c).arg
 let υ : ℝ → ℂ := fun x => Complex.exp (f x * Complex.I)
 have v7 : ∀ x, ‖υ x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
 have v9 : ContinuousOn υ (Ioi 1) :=
  Complex.continuous_exp.comp_continuousOn
   ((Complex.continuous_ofReal.comp_continuousOn cf).mul continuousOn_const)
 have hk : ∀ ε > 0, ∃ δ > 0, ∀ w, 1 < ‖w‖ → ‖w‖ < 1 + δ →
   ‖C.q (υ ‖w‖ * conj w) - C.q w‖ < ε := by
  intro ε v3
  have nw : ∀ w, ‖υ ‖w‖ * conj w‖ = ‖w‖ := fun w => by
   rw [norm_mul, v7, one_mul, Complex.norm_conj]
  rcases C.kind with ⟨k1, k2⟩ | k1
  ·obtain ⟨w5, w4, h1⟩ := k1 ε v3
   have w6 : ∀ ε > 0, {j | ε ≤ |t j|}.Finite := by
    intro ε v3
    have ca : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg Complex.one_mem_slitPlane
    obtain ⟨κ, v10, h2⟩ := Metric.continuousAt_iff.mp ca ε v3
    obtain ⟨v2, v5, h3⟩ := k2 (κ / 8) (by linarith)
    have m1 := min_le_left v2 (min (1 / 2) (κ / 40))
    have m2 := (min_le_right v2 (min (1 / 2) (κ / 40))).trans (min_le_left _ _)
    have m3 := (min_le_right v2 (min (1 / 2) (κ / 40))).trans (min_le_right _ _)
    refine (q6 (min v2 (min (1 / 2) (κ / 40)))
     (lt_min v5 (lt_min (by norm_num) (by linarith)))).subset fun j hj => ?_
    by_contra h4
    have h4 : ‖v j‖ < 1 + min v2 (min (1 / 2) (κ / 40)) := not_le.mp h4
    have h5 := h3 (v j) (hv j) (by linarith) (by rw [qv]; exact (hy j).1)
    have h6 := sq_near v10 m2 m3 h4 (wE j) (wv j) h5
    have h7 := h2 (x := w j ^ 2) (by rw [dist_eq_norm]; exact h6)
    rw [Complex.arg_one, dist_zero_right, Real.norm_eq_abs] at h7
    exact absurd hj (not_le.mpr h7)
   obtain ⟨v2, v5, h2⟩ := f3 w6 (w5 / 2) (by linarith)
   refine ⟨min w5 (min v2 (min 1 (R' - 1))), lt_min w4 (lt_min v5 (lt_min one_pos
    (by linarith))), fun w w1 w2 => ?_⟩
   have m1 := min_le_left w5 (min v2 (min 1 (R' - 1)))
   have m2 := min_le_right w5 (min v2 (min 1 (R' - 1)))
   have m3 := min_le_left v2 (min 1 (R' - 1))
   have m4 := min_le_right v2 (min 1 (R' - 1))
   have m5 := min_le_left 1 (R' - 1)
   have m6 := min_le_right 1 (R' - 1)
   refine h1 w _ w1 (by linarith) (nw w) ?_
   have h3 := h2 ‖w‖ w1 (by linarith) (by linarith)
   have h4 : ‖υ ‖w‖ - 1‖ ≤ |f ‖w‖| := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := f ‖w‖)
    rwa [mul_comm, Real.norm_eq_abs] at this
   have h5 : υ ‖w‖ * conj w - conj w = (υ ‖w‖ - 1) * conj w := by ring
   rw [h5, norm_mul, Complex.norm_conj]
   have h6 := norm_nonneg (υ ‖w‖ - 1)
   nlinarith
  ·obtain ⟨w5, w4, h1⟩ := k1 ε v3
   exact ⟨w5, w4, fun w w1 w2 => h1 w _ w1 w2 (nw w)⟩
 obtain ⟨k0, w9, w7⟩ := za28 cA nA C v9 v7 hk
 have q11 : ∀ j, ∃ ψ : ℂ → ℂ, IsOpenEmbedding ψ ∧ range ψ ⊆ C.q '' (Ext ∩ C.q ⁻¹' V j) ∧
   ∀ z, k0 (ψ z) = ψ (conj z) := by
  intro j
  obtain ⟨η, q7, h1⟩ := f1 j
  refine disc cA nA C (oO j) inter_subset_left (hw j).1 (υ0 := Complex.exp (t j * Complex.I)) ?_ q7
   (fun x hx => by simp only [υ]; rw [h1 x hx]) w7
  have w0 : w j ≠ 0 := norm_pos_iff.mp (by linarith [wE j])
  have n0 : (‖w j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w0)
  have e1 := Complex.norm_mul_exp_arg_mul_I (w j ^ 2)
  rw [norm_pow] at e1
  push_cast at e1
  have e2 : w j * conj (w j) = (‖w j‖ : ℂ) ^ 2 := by
   rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  apply mul_left_cancel₀ (pow_ne_zero 2 n0)
  simp only [t]
  rw [← mul_assoc, e1, ← e2]; ring
 choose ψ eψ rψ cψ using q11
 have rV : ∀ j, range (ψ j) ⊆ V j := by
  intro j x hx
  obtain ⟨u, hu, rfl⟩ := rψ j hx
  exact hu.2
 obtain ⟨σ, s1, s2, s3⟩ := zg27 oV q4 (fun j => isBounded_ball.subset (VR j))
  (fun ε v3 => (q5 ε v3).subset fun j hj h => hj h.1) hV (B := fun j => range (ψ j))
  (P := fun j => Y ∩ V j) (fun j => (eψ j).isOpen_range) (fun j => range_nonempty _) rV kV
  (fun j => inter_subset_right)
 have sA : ∀ z ∈ A, σ z = z := fun z hz => s1 z fun j hj => disjoint_left.mp (VA j) hj hz
 have v6 : ∀ z, R0 ≤ ‖z‖ → σ z = z := fun z hz => s1 z fun j hj => by
  have := mem_ball_zero_iff.mp (VR j hj); linarith
 have v4 : ∀ j, range (σ ∘ ψ j) ⊆ V j := by
  rintro j _ ⟨z, rfl⟩
  exact s2 j (rV j ⟨z, rfl⟩)
 have cr : ∀ j, Y ∩ V j ⊆ range (σ ∘ ψ j) := by
  intro j x hx
  obtain ⟨_, ⟨z, rfl⟩, h⟩ := s3 j hx
  exact ⟨z, h⟩
 let k : ℂ ≃ₜ ℂ := σ.symm.trans (k0.trans σ)
 have ek : ∀ z, k (σ z) = σ (k0 z) := fun z => by
  change σ (k0 (σ.symm (σ z))) = _
  rw [σ.symm_apply_apply]
 have kA : ∀ z ∈ A, k z = z := fun z hz => by
  have := ek z
  rwa [sA z hz, w9 z hz, sA z hz] at this
 refine ⟨k, J, fun j => σ ∘ ψ j, ?_, kA, fun j => (VA j).mono_left (v4 j), fun j => ?_⟩
 ·refine ⟨fun z hz => ?_, fun j => σ.isOpenEmbedding.comp (eψ j), fun i j q10 =>
   (q4 q10).mono (v4 i) (v4 j), fun j => ?_, fun j z => ?_, fun j => ?_, fun x hx => ?_,
   fun ε v3 => ?_⟩
  ·have z1 : R0 ≤ ‖z‖ := (le_max_left _ _).trans hz
   have z2 : ‖C.c‖ * (R' + 1) ≤ ‖z‖ := (le_max_right _ _).trans hz
   have n1 : R' + 1 ≤ ‖z / C.c‖ := by
    rw [norm_div, le_div_iff₀ nc]; linarith
   have q1 : C.q (z / C.c) = z := by
    rw [C.lin _ (by linarith)]; exact mul_div_cancel₀ _ C.hc
   have h1 := ek z
   rw [v6 z z1] at h1
   rw [h1]
   have h2 := w7 (z / C.c) (show 1 < ‖z / C.c‖ by linarith)
   rw [q1] at h2
   have cc : ‖conj C.c / C.c‖ = 1 := by
    rw [norm_div, Complex.norm_conj, div_self nc.ne']
   have h3 : υ ‖z / C.c‖ = conj C.c / C.c := by
    simp only [υ]
    rw [f2 _ n1]
    have := Complex.norm_mul_exp_arg_mul_I (conj C.c / C.c)
    rwa [cc, Complex.ofReal_one, one_mul] at this
   have h4 : k0 z = conj z := by
    rw [h2, C.lin _ (by
     rw [norm_mul, v7, one_mul, Complex.norm_conj]; linarith), h3, map_div₀]
    have c1 := C.hc
    have c2 : conj C.c ≠ 0 := (map_ne_zero _).mpr c1
    field_simp
   rw [h4]
   exact v6 _ (by rw [Complex.norm_conj]; exact z1)
  ·exact (v4 j).trans ((VR j).trans (ball_subset_ball (le_max_left _ _)))
  ·change k (σ (ψ j z)) = σ (ψ j (conj z))
   rw [ek, cψ]
  ·have h1 : (σ ∘ ψ j) ⁻¹' Y = (σ ∘ ψ j) ⁻¹' (Y ∩ V j) := by
    ext z
    exact ⟨fun h => ⟨h, v4 j ⟨z, rfl⟩⟩, fun h => h.1⟩
   rw [h1]
   exact (σ.isOpenEmbedding.comp (eψ j)).isInducing.isCompact_preimage' (kV j) (cr j)
  ·by_cases h : x ∈ A
   ·exact Or.inl (kA x h)
   ·obtain ⟨j, hj⟩ := mem_iUnion.mp (w8 ⟨hx, h⟩)
    exact Or.inr ⟨j, cr j ⟨hx, hj⟩⟩
  ·refine (q5 ε v3).subset fun j hj h => ?_
   have := diam_mono (v4 j) (isBounded_ball.subset (VR j))
   have hj : ε ≤ diam (range (σ ∘ ψ j)) := hj
   linarith [h.1]
 ·obtain ⟨y, h1, h2, h3⟩ := v8 j
  exact ⟨y, h1, h2, (v4 j).trans h3⟩
end OMA.S_mo_428998.Flat
end
section
namespace OMA.S_mo_428998.Flat
open Set Metric Topology Filter
open scoped ComplexConjugate
lemma zb28 {Y : Set ℂ} (g : Good Y) {ε : ℝ} (w3 : 0 < ε) :
  {C | ∃ y ∈ Y, C = connectedComponentIn Y y ∧ ε ≤ diam C}.Finite := by
 have := g.1.induction_on
  (p := fun N => {C | ∃ y ∈ Y ∩ N, C = connectedComponentIn Y y ∧ ε ≤ diam C}.Finite) ?_ ?_ ?_ ?_
 ·refine this.subset ?_
  rintro C ⟨y, a, b⟩
  exact ⟨y, ⟨a, a⟩, b⟩
 ·refine finite_empty.subset ?_
  rintro C ⟨y, a, b⟩
  exact a.2.elim
 ·intro s t st h
  refine h.subset ?_
  rintro C ⟨y, a, b⟩
  exact ⟨y, ⟨a.1, st a.2⟩, b⟩
 ·intro s t hs ht
  refine (hs.union ht).subset ?_
  rintro C ⟨y, ⟨a, b | b⟩, c⟩
  ·exact Or.inl ⟨y, ⟨a, b⟩, c⟩
  ·exact Or.inr ⟨y, ⟨a, b⟩, c⟩
 ·intro x hx
  obtain ⟨η, v2, v3⟩ := zf20 g hx (show 0 < ε / 4 by positivity)
  refine ⟨ball x η, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x v2), ?_⟩
  refine (finite_singleton (connectedComponentIn Y x)).subset ?_
  rintro C ⟨y, ⟨yY, yb⟩, rfl, hd⟩
  by_cases h : y ∈ connectedComponentIn Y x
  ·exact (connectedComponentIn_eq h).symm
  ·exfalso
   have h1 := v3 y yY h ((infDist_le_dist_of_mem (mem_connectedComponentIn hx)).trans_lt yb)
   have h2 : connectedComponentIn Y y ⊆ closedBall y (ε / 4) := fun z hz => by
    rw [mem_closedBall, dist_comm]
    exact (h1 z hz).le
   have h3 := diam_le_of_subset_closedBall (by positivity) h2
   linarith
lemma zc20 {Y : Set ℂ} (g : Good Y) {Φ : ℂ → ℂ} (w3 : Continuous Φ) {ε : ℝ} (q4 : 0 < ε) :
  {C | ∃ y ∈ Y, C = connectedComponentIn Y y ∧ ε ≤ diam (Φ '' C)}.Finite := by
 obtain ⟨δ, v3, v2⟩ := Metric.uniformContinuousOn_iff.mp
  (g.1.uniformContinuousOn_of_continuous w3.continuousOn) (ε / 2) (by positivity)
 refine (zb28 g v3).subset ?_
 rintro C ⟨y, hy, rfl, hd⟩
 refine ⟨y, hy, rfl, ?_⟩
 by_contra q
 have cs := connectedComponentIn_subset Y y
 have : diam (Φ '' connectedComponentIn Y y) ≤ ε / 2 := by
  refine diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact (v2 u (cs hu) v (cs hv) ((dist_le_diam_of_mem (g.1.isBounded.subset cs) hu hv).trans_lt
   (not_le.mp q))).le
 linarith
lemma zc28 {Z : Set ℂ} {ψ : ℂ → ℂ} (v2 : IsOpenEmbedding ψ) (cZ : IsCompact (ψ ⁻¹' Z)) {z : ℂ}
  (hz : ψ z ∈ Z) : ψ '' connectedComponentIn (ψ ⁻¹' Z) z = connectedComponentIn Z (ψ z) := by
 apply Subset.antisymm
 ·refine (isPreconnected_connectedComponentIn.image _ v2.continuous.continuousOn).subset_connectedComponentIn
   ⟨z, mem_connectedComponentIn hz, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact connectedComponentIn_subset (ψ ⁻¹' Z) z hx
 ·have cs := connectedComponentIn_subset Z (ψ z)
  have hr : connectedComponentIn Z (ψ z) ⊆ range ψ := by
   have h1 := isPreconnected_iff_subset_of_disjoint.mp
    (isPreconnected_connectedComponentIn (F := Z) (x := ψ z)) (range ψ) (ψ '' (ψ ⁻¹' Z))ᶜ
    v2.isOpen_range (cZ.image v2.continuous).isClosed.isOpen_compl (by
     intro x hx
     by_cases r : x ∈ range ψ
     ·exact Or.inl r
     ·exact Or.inr (fun ⟨w, _, hw⟩ => r ⟨w, hw⟩)) (by
     rw [eq_empty_iff_forall_notMem]
     rintro x ⟨hx, ⟨w, rfl⟩, h2⟩
     exact h2 ⟨w, cs hx, rfl⟩)
   rcases h1 with h | h
   ·exact h
   ·exact (h (mem_connectedComponentIn hz) ⟨z, hz, rfl⟩).elim
  have h2 : ψ '' (ψ ⁻¹' connectedComponentIn Z (ψ z)) = connectedComponentIn Z (ψ z) :=
   image_preimage_eq_of_subset hr
  have h3 : IsPreconnected (ψ ⁻¹' connectedComponentIn Z (ψ z)) := by
   refine v2.isEmbedding.isInducing.isPreconnected_image.mp ?_
   rw [h2]
   exact isPreconnected_connectedComponentIn
  have h4 := h3.subset_connectedComponentIn (x := z) (F := ψ ⁻¹' Z)
   (mem_connectedComponentIn hz) (preimage_mono cs)
  rw [← h2]
  exact image_mono h4
lemma zg23 {Z : Set ℂ} {R : ℝ} {k : ℂ ≃ₜ ℂ} {J : Type} {ψ : J → ℂ → ℂ} (h : Discs Z R k J ψ)
  {Φ : ℂ → ℂ} (v3 : Continuous Φ) {ε : ℝ} (q4 : 0 < ε) :
  {j | ε ≤ diam (Φ '' range (ψ j))}.Finite := by
 obtain ⟨δ, w3, v2⟩ := Metric.uniformContinuousOn_iff.mp
  ((isCompact_closedBall (0:ℂ) R).uniformContinuousOn_of_continuous v3.continuousOn)
  (ε / 2) (by positivity)
 refine (h.null δ w3).subset ?_
 intro j hj
 by_contra q
 have cs := (h.bdd j).trans ball_subset_closedBall
 have : diam (Φ '' range (ψ j)) ≤ ε / 2 := by
  refine diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact (v2 u (cs hu) v (cs hv) ((dist_le_diam_of_mem (isBounded_ball.subset (h.bdd j)) hu hv).trans_lt
   (not_le.mp q))).le
 have h1 : ε ≤ diam (Φ '' range (ψ j)) := hj
 linarith
end OMA.S_mo_428998.Flat
namespace OMA.S_mo_428998.Flat
open Set Metric Topology Filter
open scoped ComplexConjugate
lemma glue {J : Type} {ψ : J → ℂ → ℂ} (v2 : ∀ j, IsOpenEmbedding (ψ j))
  (v3 : Pairwise fun i j => Disjoint (range (ψ i)) (range (ψ j))) {k : ℂ → ℂ} (ck : Continuous k)
  (hk : ∀ j z, k (ψ j z) = ψ j (conj z)) {κ : J → ℂ → ℂ} (q4 : ∀ j, Continuous (κ j)) {ρ : J → ℝ}
  (w3 : ∀ j z, ρ j ≤ ‖z‖ → κ j z = conj z) {S : Set J} (fS : S.Finite)
  (hS : ∀ j ∉ S, ∀ z, κ j z = conj z) :
  ∃ F : ℂ → ℂ, Continuous F ∧ (∀ j z, F (ψ j z) = ψ j (κ j z)) ∧
   ∀ x, (∀ j, x ∉ range (ψ j)) → F x = k x := by
 classical
 let F : ℂ → ℂ := fun x => if h : ∃ q : J × ℂ, ψ q.1 q.2 = x then
  ψ h.choose.1 (κ h.choose.1 h.choose.2) else k x
 have F1 : ∀ j z, F (ψ j z) = ψ j (κ j z) := by
  intro j z
  have h : ∃ q : J × ℂ, ψ q.1 q.2 = ψ j z := ⟨(j, z), rfl⟩
  have h1 : F (ψ j z) = ψ h.choose.1 (κ h.choose.1 h.choose.2) := dif_pos h
  rw [h1]
  have h2 := h.choose_spec
  generalize h.choose = q at h2
  obtain ⟨j', z'⟩ := q
  have e : j' = j := by
   by_contra ne
   exact (v3 ne).le_bot ⟨⟨z', h2⟩, ⟨z, rfl⟩⟩
  subst e
  have e2 : z' = z := (v2 j').injective h2
  subst e2
  rfl
 have F2 : ∀ x, (∀ j, x ∉ range (ψ j)) → F x = k x := by
  intro x hx
  exact dif_neg (fun ⟨q, hq⟩ => hx q.1 ⟨q.2, hq⟩)
 refine ⟨F, ?_, F1, F2⟩
 rw [continuous_iff_continuousAt]
 intro x
 have cE : IsClosed (⋃ j ∈ S, ψ j '' closedBall 0 (ρ j)) :=
  fS.isClosed_biUnion (fun j _ => ((isCompact_closedBall _ _).image (v2 j).continuous).isClosed)
 by_cases hx : x ∈ ⋃ j ∈ S, ψ j '' closedBall 0 (ρ j)
 ·obtain ⟨j, _, z, _, rfl⟩ := mem_iUnion₂.mp hx
  rw [← (v2 j).continuousAt_iff]
  have : F ∘ ψ j = ψ j ∘ κ j := funext (F1 j)
  rw [this]
  exact ((v2 j).continuous.comp (q4 j)).continuousAt
 ·refine ck.continuousAt.congr ?_
  filter_upwards [cE.isOpen_compl.mem_nhds hx] with w hw
  by_cases q : ∃ j, w ∈ range (ψ j)
  ·obtain ⟨j, z, rfl⟩ := q
   rw [F1, hk]
   by_cases jS : j ∈ S
   ·rw [w3 j z]
    by_contra r
    exact hw (mem_biUnion jS ⟨z, by rw [mem_closedBall_zero_iff]; exact (not_le.mp r).le, rfl⟩)
   ·rw [hS j jS]
  ·exact (F2 w (fun j h => q ⟨j, h⟩)).symm
lemma zf26 {J : Type} {ψ : J → ℂ → ℂ} {k k' F F' : ℂ → ℂ} {κ v3 : J → ℂ → ℂ}
  (v4 : ∀ j z, k' (ψ j z) = ψ j (conj z)) (kk : ∀ x, k' (k x) = x) (v2 : ∀ j x, v3 j (κ j x) = x)
  (F1 : ∀ j z, F (ψ j z) = ψ j (κ j z)) (F2 : ∀ x, (∀ j, x ∉ range (ψ j)) → F x = k x)
  (w3 : ∀ j z, F' (ψ j z) = ψ j (v3 j z)) (q4 : ∀ x, (∀ j, x ∉ range (ψ j)) → F' x = k' x)
  (x : ℂ) : F' (F x) = x := by
 by_cases q : ∃ j, x ∈ range (ψ j)
 ·obtain ⟨j, z, rfl⟩ := q
  rw [F1, w3, v2]
 ·have q' : ∀ j, x ∉ range (ψ j) := fun j h => q ⟨j, h⟩
  rw [F2 x q', q4, kk]
  rintro j ⟨z, hz⟩
  refine q' j ⟨conj z, ?_⟩
  rw [← v4, hz, kk]
structure Ref (Z : Set ℂ) (Ψ : ℂ → ℂ) (κ : ℂ ≃ₜ ℂ) (I : Type) (χ : I → ℂ → ℂ) : Prop where
 far : ∃ ρ : ℝ, ∀ z, ρ ≤ ‖z‖ → κ z = conj z
 emb : ∀ i, IsOpenEmbedding (χ i)
 disj : Pairwise fun i j => Disjoint (range (χ i)) (range (χ j))
 cj : ∀ i z, κ (χ i z) = χ i (conj z)
 cpt : ∀ i, IsCompact (χ i ⁻¹' Z)
 cover : ∀ y ∈ Z, κ y = y ∨ ∃ i, y ∈ range (χ i)
 nul : ∀ ε > 0, {i | ε ≤ diam (range (Ψ ∘ χ i))}.Finite
theorem repl {Y : Set ℂ} {R : ℝ} {k : ℂ ≃ₜ ℂ} {J : Type} {ψ : J → ℂ → ℂ} (h : Discs Y R k J ψ)
  {κ : J → (ℂ ≃ₜ ℂ)} {I : J → Type} {χ : ∀ j, I j → ℂ → ℂ}
  (H : ∀ j, Ref (ψ j ⁻¹' Y) (ψ j) (κ j) (I j) (χ j)) {S : Set J} (fS : S.Finite)
  (hS : ∀ j ∉ S, ∀ z, κ j z = conj z) :
  ∃ k' : ℂ ≃ₜ ℂ, Discs Y R k' (Σ j, I j) (fun q => ψ q.1 ∘ χ q.1 q.2) ∧
   ∀ x, k' x = k x ∨ ∃ j, x ∈ range (ψ j) ∧ k' x ∈ range (ψ j) := by
 have v2 := fun j => (H j).far
 choose ρ v2 using v2
 have ks : ∀ j z, k.symm (ψ j z) = ψ j (conj z) := by
  intro j z
  rw [k.symm_apply_eq, h.cj, Complex.conj_conj]
 have v4 : ∀ j z, κ j (conj z) = z → (κ j).symm z = conj z := by
  intro j z hz
  rw [(κ j).symm_apply_eq, hz]
 have w4 : ∀ j z, ρ j ≤ ‖z‖ → (κ j).symm z = conj z := by
  intro j z hz
  refine v4 j z ?_
  rw [v2 j _ (by rwa [Complex.norm_conj]), Complex.conj_conj]
 have q5 : ∀ j ∉ S, ∀ z, (κ j).symm z = conj z := by
  intro j hj z
  refine v4 j z ?_
  rw [hS j hj, Complex.conj_conj]
 obtain ⟨F, cF, F1, F2⟩ := glue h.emb h.disj k.continuous h.cj (fun j => (κ j).continuous) v2 fS hS
 obtain ⟨F', w5, v3, w3⟩ := glue h.emb h.disj k.symm.continuous ks
  (fun j => (κ j).symm.continuous) w4 fS q5
 let k' : ℂ ≃ₜ ℂ := {
  toFun := F
  invFun := F'
  left_inv := zf26 ks k.symm_apply_apply (fun j => (κ j).symm_apply_apply) F1 F2 v3 w3
  right_inv := zf26 h.cj k.apply_symm_apply (fun j => (κ j).apply_symm_apply) v3 w3 F1 F2
  continuous_toFun := cF
  continuous_invFun := w5 }
 have e : ∀ x, k' x = F x := fun _ => rfl
 refine ⟨k', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
 ·intro z hz
  rw [e, F2, h.far z hz]
  intro j q
  exact absurd (mem_ball_zero_iff.mp (h.bdd j q)) (not_lt.mpr hz)
 ·exact fun q => (h.emb q.1).comp ((H q.1).emb q.2)
 ·rintro ⟨j, i⟩ ⟨j', i'⟩ ne
  by_cases q : j = j'
  ·subst q
   have v5 : i ≠ i' := fun q => ne (by rw [q])
   change Disjoint (range (ψ j ∘ χ j i)) (range (ψ j ∘ χ j i'))
   rw [range_comp, range_comp]
   exact (disjoint_image_iff (h.emb j).injective).mpr ((H j).disj v5)
  ·exact (h.disj q).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
 ·exact fun q => (range_comp_subset_range _ _).trans (h.bdd q.1)
 ·intro q z
  change F (ψ q.1 (χ q.1 q.2 z)) = ψ q.1 (χ q.1 q.2 (conj z))
  rw [F1, (H q.1).cj]
 ·exact fun q => (H q.1).cpt q.2
 ·intro y hy
  by_cases q : ∃ j, y ∈ range (ψ j)
  ·obtain ⟨j, z, rfl⟩ := q
   rcases (H j).cover z hy with r | ⟨i, w, rfl⟩
   ·left
    rw [e, F1, r]
   ·exact Or.inr ⟨⟨j, i⟩, w, rfl⟩
  ·left
   rw [e, F2 y (fun j r => q ⟨j, r⟩)]
   exact (h.cover y hy).resolve_right q
 ·intro ε q4
  refine ((h.null ε q4).biUnion (fun j _ => ((H j).nul ε q4).image (Sigma.mk j))).subset ?_
  rintro ⟨j, i⟩ hq
  refine mem_biUnion (show j ∈ {j | ε ≤ diam (range (ψ j))} from ?_) ⟨i, hq, rfl⟩
  exact le_trans hq (diam_mono (range_comp_subset_range _ _) (isBounded_ball.subset (h.bdd j)))
 ·intro x
  by_cases q : ∃ j, x ∈ range (ψ j)
  ·obtain ⟨j, z, rfl⟩ := q
   exact Or.inr ⟨j, ⟨z, rfl⟩, by rw [e, F1]; exact ⟨_, rfl⟩⟩
  ·exact Or.inl (F2 x (fun j r => q ⟨j, r⟩))
end OMA.S_mo_428998.Flat
namespace OMA.S_mo_428998.Flat
open Set Metric Topology Filter
open scoped ComplexConjugate
noncomputable def conjH : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
lemma ze25 (z : ℂ) : conjH z = conj z := rfl
lemma ref_id {Z : Set ℂ} (cZ : IsCompact Z) (Ψ : ℂ → ℂ) : Ref Z Ψ conjH Unit (fun _ => id) where
 far := ⟨0, fun _ _ => rfl⟩
 emb := fun _ => IsOpenEmbedding.id
 disj := fun i j ne => (ne (Subsingleton.elim i j)).elim
 cj := fun _ _ => rfl
 cpt := fun _ => cZ
 cover := fun y _ => Or.inr ⟨(), y, rfl⟩
 nul := fun _ _ => toFinite _
lemma zg29 {Z : Set ℂ} {ρ : ℝ} {κ : ℂ ≃ₜ ℂ} {I : Type} {χ : I → ℂ → ℂ} (h : Discs Z ρ κ I χ)
  {Ψ : ℂ → ℂ} (v2 : Continuous Ψ) : Ref Z Ψ κ I χ where
 far := ⟨ρ, h.far⟩
 emb := h.emb
 disj := h.disj
 cj := h.cj
 cpt := h.cpt
 cover := h.cover
 nul := fun ε v3 => by
  have := zg23 h v2 v3
  simpa only [range_comp] using this
theorem fin_ref {Y : Set ℂ} {R : ℝ} {k : ℂ ≃ₜ ℂ} {J : Type} {ψ : J → ℂ → ℂ} (h : Discs Y R k J ψ)
  (G : Set ℂ → Prop) (fG : {j | ¬ G (range (ψ j))}.Finite)
  (v2 : ∀ j, ¬ G (range (ψ j)) → ∃ (ρ : ℝ) (κ : ℂ ≃ₜ ℂ) (I : Type) (χ : I → ℂ → ℂ),
   Discs (ψ j ⁻¹' Y) ρ κ I χ ∧ ∀ i, G (range (ψ j ∘ χ i))) :
  ∃ (k' : ℂ ≃ₜ ℂ) (J' : Type) (ψ' : J' → ℂ → ℂ), Discs Y R k' J' ψ' ∧ (∀ i, G (range (ψ' i))) ∧
   ∀ x, k' x = k x ∨ ∃ j, x ∈ range (ψ j) ∧ k' x ∈ range (ψ j) := by
 have H : ∀ j, ∃ (κ : ℂ ≃ₜ ℂ) (I : Type) (χ : I → ℂ → ℂ), Ref (ψ j ⁻¹' Y) (ψ j) κ I χ ∧
   (G (range (ψ j)) → ∀ z, κ z = conj z) ∧ ∀ i, G (range (ψ j ∘ χ i)) := by
  intro j
  by_cases q : G (range (ψ j))
  ·exact ⟨conjH, Unit, fun _ => id, ref_id (h.cpt j) _, fun _ _ => rfl, fun _ => q⟩
  ·obtain ⟨ρ, κ, I, χ, h1, h2⟩ := v2 j q
   exact ⟨κ, I, χ, zg29 h1 (h.emb j).continuous, fun h => (q h).elim, h2⟩
 choose κ I χ H1 H2 H3 using H
 obtain ⟨k', h1, h2⟩ := repl h H1 fG (fun j hj => H2 j (not_not.mp hj))
 exact ⟨k', _, _, h1, fun q => H3 q.1 q.2, h2⟩
lemma zg26 {Y : Set ℂ} (g : Good Y) {ψ : ℂ → ℂ} (v2 : IsOpenEmbedding ψ)
  (c : IsCompact (ψ ⁻¹' Y)) : Good (ψ ⁻¹' Y) := by
 obtain ⟨_, e, ce, ie⟩ := g
 exact ⟨c, e ∘ ψ, ce.comp v2.continuous.continuousOn (mapsTo_preimage _ _),
  ie.comp v2.injective.injOn (mapsTo_preimage _ _)⟩
theorem shrink : ∀ n : ℕ, ∀ {Z : Set ℂ} (_ : Good Z) {Φ : ℂ → ℂ} (_ : Continuous Φ) {ε : ℝ} (_ : 0 < ε),
  {C | ∃ y ∈ Z, C = connectedComponentIn Z y ∧ ε / 2 ≤ diam (Φ '' C)}.ncard < n →
  ∃ (ρ : ℝ) (k : ℂ ≃ₜ ℂ) (J : Type) (ψ : J → ℂ → ℂ), Discs Z ρ k J ψ ∧
   ∀ j, diam (range (Φ ∘ ψ j)) < ε := by
 intro n
 induction n with
 | zero => exact fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim
 | succ n ih =>
  intro Z g Φ v2 ε v3 hn
  rcases Z.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
  ·exact ⟨1, conjH, Empty, fun e => e.elim, ⟨fun _ _ => rfl, fun e => e.elim, fun e => e.elim,
    fun e => e.elim, fun e => e.elim, fun e => e.elim, fun _ h => h.elim, fun _ _ => toFinite _⟩,
    fun e => e.elim⟩
  have fC := zc20 g v2 (half_pos v3)
  set 𝒞 := {C | ∃ y ∈ Z, C = connectedComponentIn Z y ∧ ε / 2 ≤ diam (Φ '' C)} with h𝒞
  obtain ⟨a, ha, aC⟩ : ∃ a ∈ Z, 𝒞.Nonempty → connectedComponentIn Z a ∈ 𝒞 := by
   by_cases q : 𝒞.Nonempty
   ·obtain ⟨C, y, hy, rfl, hd⟩ := q
    exact ⟨y, hy, fun _ => ⟨y, hy, rfl, hd⟩⟩
   ·exact ⟨a0, ha0, fun h => (q h).elim⟩
  obtain ⟨R, R0, st⟩ := step g ha
  obtain ⟨M, hM⟩ := g.1.isBounded.exists_norm_le
  obtain ⟨δ, w4, q4⟩ := Metric.uniformContinuousOn_iff.mp
   ((isCompact_closedBall (0:ℂ) (max R M)).uniformContinuousOn_of_continuous v2.continuousOn)
   (ε / 8) (by positivity)
  obtain ⟨k, J, ψ, h, _, dj, sm⟩ := st δ w4
  have w5 : ∀ j, ε ≤ diam (Φ '' range (ψ j)) →
    ∃ y ∈ Z, ε / 2 ≤ diam (Φ '' connectedComponentIn Z y) := by
   intro j hj
   obtain ⟨y, hy, _, hs⟩ := sm j
   refine ⟨y, hy, ?_⟩
   by_contra q
   have cs := connectedComponentIn_subset Z y
   have bC : Bornology.IsBounded (Φ '' connectedComponentIn Z y) :=
    (g.1.image v2).isBounded.subset (image_mono cs)
   have mR : ∀ u ∈ range (ψ j), u ∈ closedBall (0:ℂ) (max R M) := fun u hu =>
    closedBall_subset_closedBall (le_max_left _ _) (ball_subset_closedBall (h.bdd j hu))
   have mZ : ∀ u ∈ connectedComponentIn Z y, u ∈ closedBall (0:ℂ) (max R M) := fun u hu =>
    mem_closedBall_zero_iff.mpr ((hM u (cs hu)).trans (le_max_right _ _))
   have : diam (Φ '' range (ψ j)) ≤ 3 * ε / 4 := by
    refine diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨u', w3, du⟩ := mem_thickening_iff.mp (hs hu)
    obtain ⟨v', v4, dv⟩ := mem_thickening_iff.mp (hs hv)
    have h1 := q4 u (mR u hu) u' (mZ u' w3) du
    have h2 := q4 v (mR v hv) v' (mZ v' v4) dv
    have h3 := dist_le_diam_of_mem bC (mem_image_of_mem Φ w3) (mem_image_of_mem Φ v4)
    have h4 := dist_triangle4 (Φ u) (Φ u') (Φ v') (Φ v)
    rw [dist_comm (Φ v') (Φ v)] at h4
    linarith [not_le.mp q]
   linarith
  obtain ⟨k', J', v5, h1, h2, _⟩ := fin_ref h (fun T => diam (Φ '' T) < ε)
   ((zg23 h v2 v3).subset (fun j hj => not_lt.mp hj)) (by
   intro j hj
   obtain ⟨y, hy, hd⟩ := w5 j (not_lt.mp hj)
   have q5 := aC ⟨_, y, hy, rfl, hd⟩
   have lt : {C | ∃ y ∈ ψ j ⁻¹' Z, C = connectedComponentIn (ψ j ⁻¹' Z) y ∧
     ε / 2 ≤ diam ((Φ ∘ ψ j) '' C)}.ncard < n := by
    have l1 : {C | ∃ y ∈ ψ j ⁻¹' Z, C = connectedComponentIn (ψ j ⁻¹' Z) y ∧
      ε / 2 ≤ diam ((Φ ∘ ψ j) '' C)}.ncard ≤ (𝒞 \ {connectedComponentIn Z a}).ncard := by
     refine ncard_le_ncard_of_injOn (fun C => ψ j '' C) ?_
      ((image_injective.mpr (h.emb j).injective).injOn) (fC.subset sdiff_subset)
     rintro _ ⟨z, hz, rfl, hd⟩
     have e := zc28 (h.emb j) (h.cpt j) hz
     rw [image_comp, e] at hd
     change ψ j '' _ ∈ _
     rw [e]
     refine ⟨⟨ψ j z, hz, rfl, hd⟩, ?_⟩
     intro q
     have q : connectedComponentIn Z (ψ j z) = connectedComponentIn Z a := q
     exact (dj j).le_bot ⟨⟨z, rfl⟩, q ▸ mem_connectedComponentIn hz⟩
    have l2 := ncard_sdiff_singleton_lt_of_mem q5 fC
    omega
   obtain ⟨ρ, κ, I, χ, h1, h2⟩ := ih (zg26 g (h.emb j) (h.cpt j))
    (v2.comp (h.emb j).continuous) v3 lt
   refine ⟨ρ, κ, I, χ, h1, fun i => ?_⟩
   rw [← range_comp]
   exact h2 i)
  refine ⟨R, k', J', v5, h1, fun i => ?_⟩
  rw [range_comp]
  exact h2 i
theorem next {Y : Set ℂ} (g : Good Y) {R : ℝ} {k : ℂ ≃ₜ ℂ} {J : Type} {ψ : J → ℂ → ℂ}
  (h : Discs Y R k J ψ) {ε : ℝ} (v2 : 0 < ε) :
  ∃ (k' : ℂ ≃ₜ ℂ) (J' : Type) (ψ' : J' → ℂ → ℂ), Discs Y R k' J' ψ' ∧
   (∀ i, diam (range (ψ' i)) < ε) ∧
   ∀ x, k' x = k x ∨ ∃ j, x ∈ range (ψ j) ∧ k' x ∈ range (ψ j) :=
 fin_ref h (fun T => diam T < ε) ((h.null ε v2).subset (fun _ hj => not_lt.mp hj))
  (fun _ _ => shrink _ (zg26 g (h.emb _) (h.cpt _)) (h.emb _).continuous v2 (Nat.lt_succ_self _))
end OMA.S_mo_428998.Flat
namespace OMA.S_mo_428998.Flat
open Set Metric Topology Filter
open scoped ComplexConjugate
lemma start {Y : Set ℂ} (cY : IsCompact Y) {R : ℝ} (R0 : 0 < R) (hR : Y ⊆ ball 0 R) :
  ∃ ψ : Unit → ℂ → ℂ, Discs Y R conjH Unit ψ := by
 have Rn : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr R0.ne'
 let ψ : ℂ → ℂ := fun z => (R:ℂ) * (Homeomorph.unitBall z : ball (0:ℂ) 1).1
 have v2 : IsOpenEmbedding ψ := (Homeomorph.mulLeft₀ (R:ℂ) Rn).isOpenEmbedding.comp
  (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
 have rs : ball (0:ℂ) R ⊆ range ψ := by
  intro y hy
  have h1 : y / R ∈ ball (0:ℂ) 1 := by
   rw [mem_ball_zero_iff] at hy ⊢
   rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos R0, div_lt_one R0]
   exact hy
  refine ⟨Homeomorph.unitBall.symm ⟨y / R, h1⟩, ?_⟩
  simp only [ψ, Homeomorph.apply_symm_apply]
  exact mul_div_cancel₀ y Rn
 refine ⟨fun _ => ψ, ⟨fun _ _ => rfl, fun _ => v2, fun i j ne => (ne (Subsingleton.elim i j)).elim,
  ?_, ?_, ?_, fun y hy => Or.inr ⟨(), rs (hR hy)⟩, fun _ _ => toFinite _⟩⟩
 ·rintro _ _ ⟨z, rfl⟩
  have h1 := mem_ball_zero_iff.mp (Homeomorph.unitBall z : ball (0:ℂ) 1).2
  rw [mem_ball_zero_iff]
  simp only [ψ]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos R0]
  exact mul_lt_of_lt_one_right R0 h1
 ·intro _ z
  rw [ze25]
  simp only [ψ, Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
   Complex.norm_conj]
 ·intro _
  exact (v2.isEmbedding.isInducing.isCompact_preimage_iff (hR.trans rs)).mpr cY
lemma lim {K : ℕ → ℂ → ℂ} (cK : ∀ n, Continuous (K n))
  (h : ∀ n x, dist (K n x) (K (n + 1) x) ≤ 1 * (1 / 2 : ℝ) ^ n) :
  ∃ L : ℂ → ℂ, Continuous L ∧ TendstoUniformly K L atTop := by
 have H : ∀ x, ∃ l, Tendsto (fun n => K n x) atTop (𝓝 l) := fun x =>
  cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) (fun n => h n x))
 choose L hL using H
 have u : TendstoUniformly K L atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε v2
  have h1 : Tendsto (fun n : ℕ => 1 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
   have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul
    1).div_const (1 - 1 / 2 : ℝ)
   simpa using this
  filter_upwards [h1.eventually_lt_const v2] with n hn x
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto (1 / 2 : ℝ) 1 (by norm_num) (fun n => h n x) (hL x) n).trans_lt hn
 exact ⟨L, u.continuous (Eventually.of_forall cK).frequently, u⟩
theorem flat {Y : Set ℂ} (g : Good Y) : ∃ k : ℂ ≃ₜ ℂ, (∀ y ∈ Y, k y = y) ∧
  ∃ R, ∀ z, R ≤ ‖z‖ → k z = conj z := by
 obtain ⟨M, hM⟩ := g.1.isBounded.exists_norm_le
 have R0 : 0 < |M| + 1 := by positivity
 have hR : Y ⊆ ball 0 (|M| + 1) := fun y hy => by
  rw [mem_ball_zero_iff]
  linarith [hM y hy, le_abs_self M]
 generalize |M| + 1 = R at R0 hR
 obtain ⟨v4, h0⟩ := start g.1 R0 hR
 let v2 := {q : (ℂ ≃ₜ ℂ) × (Σ J : Type, J → ℂ → ℂ) // Discs Y R q.1 q.2.1 q.2.2}
 have nx : ∀ (q : v2) (n : ℕ), ∃ q' : v2, (∀ i, diam (range (q'.1.2.2 i)) < (1 / 2 : ℝ) ^ n) ∧
   ∀ x, q'.1.1 x = q.1.1 x ∨ ∃ j, x ∈ range (q.1.2.2 j) ∧ q'.1.1 x ∈ range (q.1.2.2 j) := by
  intro q n
  obtain ⟨k', J', q4, h1, h2, h3⟩ := next g q.2 (show (0:ℝ) < (1 / 2) ^ n by positivity)
  exact ⟨⟨(k', ⟨J', q4⟩), h1⟩, h2, h3⟩
 choose N N1 N2 using nx
 let T : ℕ → v2 := fun n => Nat.rec (⟨(conjH, ⟨Unit, v4⟩), h0⟩ : v2) (fun n q => N q n) n
 have T1 : ∀ n i, diam (range ((T (n + 1)).1.2.2 i)) < (1 / 2 : ℝ) ^ n := fun n => N1 (T n) n
 have T2 : ∀ n x, (T (n + 1)).1.1 x = (T n).1.1 x ∨ ∃ j, x ∈ range ((T n).1.2.2 j) ∧
   (T (n + 1)).1.1 x ∈ range ((T n).1.2.2 j) := fun n => N2 (T n) n
 have D : ∀ n, Discs Y R (T n).1.1 (T n).1.2.1 (T n).1.2.2 := fun n => (T n).2
 generalize T = T at T1 T2 D
 have bd : ∀ n j u v, u ∈ range ((T (n + 1)).1.2.2 j) → v ∈ range ((T (n + 1)).1.2.2 j) →
   dist u v ≤ 1 * (1 / 2 : ℝ) ^ n := by
  intro n j u v hu hv
  rw [one_mul]
  exact (dist_le_diam_of_mem (isBounded_ball.subset ((D (n + 1)).bdd j)) hu hv).trans (T1 n j).le
 have p0 : ∀ n : ℕ, (0:ℝ) ≤ 1 * (1 / 2) ^ n := fun n => by positivity
 have d1 : ∀ n x, dist ((T (n + 1)).1.1 x) ((T (n + 1 + 1)).1.1 x) ≤ 1 * (1 / 2 : ℝ) ^ n := by
  intro n x
  rcases T2 (n + 1) x with h | ⟨j, ⟨z, rfl⟩, h2⟩
  ·rw [h, dist_self]
   exact p0 n
  ·exact bd n j _ _ ⟨conj z, ((D (n + 1)).cj j z).symm⟩ h2
 have d2 : ∀ n x, dist ((T (n + 1)).1.1.symm x) ((T (n + 1 + 1)).1.1.symm x) ≤ 1 * (1 / 2 : ℝ) ^ n := by
  intro n y
  obtain ⟨x, rfl⟩ := (T (n + 1 + 1)).1.1.surjective y
  rw [Homeomorph.symm_apply_apply]
  rcases T2 (n + 1) x with h | ⟨j, h1, ⟨z, hz⟩⟩
  ·rw [h, Homeomorph.symm_apply_apply, dist_self]
   exact p0 n
  ·refine bd n j _ _ ⟨conj z, ?_⟩ h1
   rw [← hz, Homeomorph.eq_symm_apply, (D (n + 1)).cj, Complex.conj_conj]
 obtain ⟨L, cL, uL⟩ := lim (K := fun n => (T (n + 1)).1.1) (fun n => (T (n + 1)).1.1.continuous) d1
 obtain ⟨L', w3, v3⟩ := lim (K := fun n => (T (n + 1)).1.1.symm)
  (fun n => (T (n + 1)).1.1.symm.continuous) d2
 let k : ℂ ≃ₜ ℂ := {
  toFun := L
  invFun := L'
  left_inv := fun x => by
   have h1 := v3.tendsto_comp w3.continuousAt (uL.tendsto_at x)
   simp only [Homeomorph.symm_apply_apply] at h1
   exact tendsto_nhds_unique h1 tendsto_const_nhds
  right_inv := fun x => by
   have h1 := uL.tendsto_comp cL.continuousAt (v3.tendsto_at x)
   simp only [Homeomorph.apply_symm_apply] at h1
   exact tendsto_nhds_unique h1 tendsto_const_nhds
  continuous_toFun := cL
  continuous_invFun := w3 }
 refine ⟨k, ?_, R, ?_⟩
 ·intro y hy
  refine tendsto_nhds_unique (uL.tendsto_at y) ?_
  rw [tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun n : ℕ => 1 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
   have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul 1
   simpa using this
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h1
  rcases (D (n + 1)).cover y hy with h | ⟨j, z, rfl⟩
  ·rw [h, dist_self]
   exact p0 n
  ·exact bd n j _ _ ⟨conj z, ((D (n + 1)).cj j z).symm⟩ ⟨z, rfl⟩
 ·intro z hz
  refine tendsto_nhds_unique (uL.tendsto_at z) ?_
  simp only [fun n => (D (n + 1)).far z hz]
  exact tendsto_const_nhds
end OMA.S_mo_428998.Flat
end
section
namespace OMA.S_mo_428998.Disk
open Set Metric Topology Filter Aux
open scoped OnePoint Real unitInterval ComplexConjugate
lemma g_neg {a z : ℂ} (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) (ne : z ≠ a) :
  -z / a ∈ Complex.slitPlane ∧ z = -a * Complex.exp (Complex.arg (-z / a) * Complex.I) := by
 have a0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
 have n1 : ‖-z / a‖ = 1 := by rw [norm_div, norm_neg, ha, hz, div_one]
 have e1 := Complex.norm_mul_exp_arg_mul_I (-z / a)
 rw [n1, Complex.ofReal_one, one_mul] at e1
 constructor
 ·rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun h => ne ?_, fun h => by rw [h, norm_zero] at n1; exact zero_ne_one n1⟩
  rw [h, Complex.exp_pi_mul_I, eq_div_iff a0] at e1
  linear_combination e1
 ·rw [e1]; field_simp
lemma g_line {X : Type*} [TopologicalSpace X] {f : X → S1} (ef : IsEmbedding f) {q : S1}
  (hq : q ∉ range f) : ∃ φ : X → ℝ, Continuous φ ∧ Function.Injective φ := by
 let m : S1 → ℂ := fun v => Pair.zb8 v.1
 have cm : Continuous m := Pair.zb8.continuous.comp continuous_subtype_val
 have im : Function.Injective m := Pair.zb8.injective.comp Subtype.val_injective
 have n (v : S1) : ‖m v‖ = 1 := by
  have h1 := Complex.sq_norm (m v)
  have h2 := zd20 v.1
  rw [norm_S1] at h2
  rw [Complex.normSq_apply] at h1
  change _ = v.1 0 * v.1 0 + v.1 1 * v.1 1 at h1
  have : ‖m v‖ ^ 2 = 1 := by rw [h1]; linarith
  nlinarith [norm_nonneg (m v)]
 have ne (x : X) : m (f x) ≠ m q := fun h => hq ⟨x, im h⟩
 refine ⟨fun x => Complex.arg (-m (f x) / m q), ?_, fun x y h => ?_⟩
 ·rw [continuous_iff_continuousAt]
  intro x
  exact (Complex.continuousAt_arg (g_neg (n q) (n _) (ne x)).1).comp
   (f := fun x => -m (f x) / m q) (((cm.comp ef.continuous).neg.div_const _).continuousAt)
 ·have h1 := (g_neg (n q) (n (f x)) (ne x)).2
  have h2 := (g_neg (n q) (n (f y)) (ne y)).2
  beta_reduce at h
  rw [h, ← h2] at h1
  exact ef.injective (im h1)
lemma g_full {φ : S2 → ℝ} (c : Continuous φ) (i : Function.Injective φ) : False := by
 have : ConnectedSpace S2 := Subtype.connectedSpace
  (isConnected_sphere (by
   have h : 1 < Module.finrank ℝ E3 := by simp [E3]
   rw [← Module.finrank_eq_rank]; exact_mod_cast h) (0 : E3) zero_le_one)
 let v : S2 := ⟨mkE3 1 0 0, by
  rw [ze1]
  have := za3 (mkE3 1 0 0)
  simp only [zd10, zb13, zc13] at this
  nlinarith [norm_nonneg (mkE3 1 0 0)]⟩
 have v2 : Continuous fun x => φ x - φ (zc7 x) := c.sub (c.comp zc7.continuous)
 have aa (x : S2) : zc7 (zc7 x) = x := by ext i; simp [zc7]
 obtain ⟨x,hx⟩ : ∃ x, φ x - φ (zc7 x) = 0 := by
  rcases le_total (φ v - φ (zc7 v)) 0 with h | h
  ·exact mem_range_of_exists_le_of_exists_ge v2 ⟨v,h⟩ ⟨zc7 v, by rw [aa]; linarith⟩
  ·exact mem_range_of_exists_le_of_exists_ge v2 ⟨zc7 v, by rw [aa]; linarith⟩ ⟨v,h⟩
 have h1 : x = zc7 x := i (by linarith)
 have h2 : x.1 = -x.1 := congrArg Subtype.val h1
 have h3 : x.1 = 0 := by
  ext i
  have h4 : x.1 i = -x.1 i := congrArg (fun y : E3 => y i) h2
  change x.1 i = 0
  linarith
 have := norm_S2 x
 rw [h3, norm_zero] at this
 exact zero_ne_one this
noncomputable def gN : S2 := ⟨mkE3 0 1 0, by
  rw [ze1]
  have := za3 (mkE3 0 1 0)
  simp only [zd10, zb13, zc13] at this
  nlinarith [norm_nonneg (mkE3 0 1 0)]⟩
lemma g_ne {x : S2} (hx : x ∈ ({gN}ᶜ : Set S2)) : 0 < 1 - x.1 1 := by
 have h := za3 x.1
 rw [norm_S2] at h
 by_contra hn
 have h1 : x.1 1 = 1 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 2)]
 rw [h1] at h
 have h0 : x.1 0 = 0 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 2)]
 have h2 : x.1 2 = 0 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 2)]
 apply hx
 apply Subtype.ext; ext i; fin_cases i
 ·exact h0
 ·exact h1
 ·exact h2
noncomputable def gfun (z : ℂ) : S2 := ⟨mkE3 (2 * z.re / (1 + z.re^2 + z.im^2))
  ((z.re^2 + z.im^2 - 1) / (1 + z.re^2 + z.im^2)) (2 * z.im / (1 + z.re^2 + z.im^2)), by
 rw [ze1]
 have h := za3 (mkE3 (2 * z.re / (1 + z.re^2 + z.im^2))
  ((z.re^2 + z.im^2 - 1) / (1 + z.re^2 + z.im^2)) (2 * z.im / (1 + z.re^2 + z.im^2)))
 simp only [zd10, zb13, zc13] at h
 have p : 1 + z.re^2 + z.im^2 ≠ 0 := by positivity
 have h1 : (2 * z.re / (1 + z.re^2 + z.im^2))^2 + ((z.re^2 + z.im^2 - 1) / (1 + z.re^2 + z.im^2))^2
   + (2 * z.im / (1 + z.re^2 + z.im^2))^2 = 1 := by field_simp; ring
 rw [h1] at h
 exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h]; norm_num)⟩
lemma gfun_ne (z : ℂ) : gfun z ∈ ({gN}ᶜ : Set S2) := by
 intro h
 have h1 : (gfun z).1 1 = gN.1 1 := by rw [show gfun z = gN from h]
 change (z.re^2 + z.im^2 - 1) / (1 + z.re^2 + z.im^2) = 1 at h1
 have p : 1 + z.re^2 + z.im^2 ≠ 0 := by positivity
 rw [div_eq_one_iff_eq p] at h1
 linarith
lemma za30 : Continuous gfun := by
 have p (z : ℂ) : 1 + z.re^2 + z.im^2 ≠ 0 := by positivity
 have c0 : Continuous fun z : ℂ => 1 + z.re^2 + z.im^2 := by fun_prop
 exact (zd19 (Continuous.div (by fun_prop) c0 p) (Continuous.div (by fun_prop) c0 p)
  (Continuous.div (by fun_prop) c0 p)).subtype_mk _
noncomputable def gHomeo : ℂ ≃ₜ ({gN}ᶜ : Set S2) where
 toFun z := ⟨gfun z, gfun_ne z⟩
 invFun x := ⟨x.1.1 0 / (1 - x.1.1 1), x.1.1 2 / (1 - x.1.1 1)⟩
 left_inv z := by
  have p : 1 + z.re^2 + z.im^2 ≠ 0 := by positivity
  have e : 1 - (z.re^2 + z.im^2 - 1) / (1 + z.re^2 + z.im^2) = 2 / (1 + z.re^2 + z.im^2) := by
   field_simp; ring
  apply Complex.ext
  ·change 2 * z.re / (1 + z.re^2 + z.im^2) /
    (1 - (z.re^2 + z.im^2 - 1) / (1 + z.re^2 + z.im^2)) = z.re
   rw [e]; field_simp
  ·change 2 * z.im / (1 + z.re^2 + z.im^2) /
    (1 - (z.re^2 + z.im^2 - 1) / (1 + z.re^2 + z.im^2)) = z.im
   rw [e]; field_simp
 right_inv x := by
  have p := g_ne x.2
  have h := za3 x.1.1
  rw [norm_S2] at h
  have e : 1 + (x.1.1 0 / (1 - x.1.1 1))^2 + (x.1.1 2 / (1 - x.1.1 1))^2 = 2 / (1 - x.1.1 1) := by
   field_simp; linear_combination -h
  have p' := p.ne'
  apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i
  ·change 2 * (x.1.1 0 / (1 - x.1.1 1)) /
    (1 + (x.1.1 0 / (1 - x.1.1 1))^2 + (x.1.1 2 / (1 - x.1.1 1))^2) = x.1.1 0
   rw [e]; field_simp
  ·change ((x.1.1 0 / (1 - x.1.1 1))^2 + (x.1.1 2 / (1 - x.1.1 1))^2 - 1) /
    (1 + (x.1.1 0 / (1 - x.1.1 1))^2 + (x.1.1 2 / (1 - x.1.1 1))^2) = x.1.1 1
   have e2 : (x.1.1 0 / (1 - x.1.1 1))^2 + (x.1.1 2 / (1 - x.1.1 1))^2 - 1 =
    2 / (1 - x.1.1 1) - 2 := by linarith
   rw [e, e2]; field_simp; ring
  ·change 2 * (x.1.1 2 / (1 - x.1.1 1)) /
    (1 + (x.1.1 0 / (1 - x.1.1 1))^2 + (x.1.1 2 / (1 - x.1.1 1))^2) = x.1.1 2
   rw [e]; field_simp
 continuous_toFun := za30.subtype_mk _
 continuous_invFun := by
  have co (i : Fin 3) : Continuous fun x : ({gN}ᶜ : Set S2) => x.1.1 i :=
   (EuclideanSpace.proj i).continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)
  have c1 : Continuous fun x : ({gN}ᶜ : Set S2) => x.1.1 0 / (1 - x.1.1 1) :=
   (co 0).div (continuous_const.sub (co 1)) (fun x => (g_ne x.2).ne')
  have c2 : Continuous fun x : ({gN}ᶜ : Set S2) => x.1.1 2 / (1 - x.1.1 1) :=
   (co 2).div (continuous_const.sub (co 1)) (fun x => (g_ne x.2).ne')
  exact Complex.equivRealProdCLM.symm.continuous.comp (c1.prodMk c2)
noncomputable def gC : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
lemma g_st : ∃ Θ : OnePoint ℂ ≃ₜ S2, ∀ w, Θ (gC.onePointCongr w) = eqRefl (Θ w) := by
 have hi : IsEmbedding gfun := IsEmbedding.subtypeVal.comp gHomeo.isEmbedding
 have ri : range gfun = {gN}ᶜ := by
  ext x
  exact ⟨by rintro ⟨z,rfl⟩; exact gfun_ne z, fun hx =>
   ⟨gHomeo.symm ⟨x,hx⟩, congrArg Subtype.val (gHomeo.apply_symm_apply ⟨x,hx⟩)⟩⟩
 refine ⟨OnePoint.equivOfIsEmbeddingOfRangeEq gN gfun hi ri, fun w => ?_⟩
 cases w with
 | infty =>
  change gN = eqRefl gN
  refine (zf11 ?_).symm
  change (0:ℝ) = 0
  rfl
 | coe z =>
  change gfun (conj z) = eqRefl (gfun z)
  apply Subtype.ext; ext i; fin_cases i
  ·change 2 * z.re / (1 + z.re^2 + (-z.im)^2) = 2 * z.re / (1 + z.re^2 + z.im^2)
   rw [neg_sq]
  ·change (z.re^2 + (-z.im)^2 - 1) / (1 + z.re^2 + (-z.im)^2) =
    (z.re^2 + z.im^2 - 1) / (1 + z.re^2 + z.im^2)
   rw [neg_sq]
  ·change 2 * (-z.im) / (1 + z.re^2 + (-z.im)^2) = -(2 * z.im / (1 + z.re^2 + z.im^2))
   rw [neg_sq]; ring
lemma g_main {Z : Set S2} (cZ : IsClosed Z)
  (h : ∃ f : Z → S1, Topology.IsEmbedding f) : IsAmbientlyReversible Z := by
 classical
 obtain ⟨f,ef⟩ := h
 by_cases sf : Function.Surjective f
 ·exact zb4 za6
   (zb25 cZ ⟨ef.toHomeomorphOfSurjective sf⟩)
 obtain ⟨q,hq⟩ : ∃ q, q ∉ range f := by
  by_contra hn
  push Not at hn
  exact sf hn
 obtain ⟨φ,v2,v3⟩ := g_line ef hq
 obtain ⟨p,hp⟩ : ∃ p, p ∉ Z := by
  by_contra hn
  push Not at hn
  exact g_full (φ := fun x => φ ⟨x,hn x⟩) (v2.comp (continuous_id.subtype_mk hn))
   (fun x y e => congrArg Subtype.val (v3 e))
 let P := proj p
 let Y : Set ℂ := plane p ⁻¹' Z
 have gY : Flat.Good Y := by
  constructor
  ·rw [(zg1 p).isEmbedding.isCompact_iff, za15 hp]
   exact cZ.isCompact
  ·let e : ℂ → ℝ := fun z => if h : plane p z ∈ Z then φ ⟨plane p z,h⟩ else 0
   have he (z : Y) : e z = φ ⟨plane p z,z.2⟩ := by
    simp only [e]; rw [dif_pos (show plane p z ∈ Z from z.2)]
   refine ⟨e, ?_, fun x hx y hy hxy => ?_⟩
   ·rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun z : Y => φ ⟨plane p z,z.2⟩ :=
     v2.comp (((zg1 p).continuous.comp continuous_subtype_val).subtype_mk _)
    convert this using 1
    exact funext he
   ·rw [he ⟨x,hx⟩, he ⟨y,hy⟩] at hxy
    have h5 := congrArg (fun y : Z => (y : S2)) (v3 hxy)
    exact (zg1 p).injective h5
 obtain ⟨k,kY,R,kR⟩ := Flat.flat gY
 obtain ⟨Θ,w3⟩ := g_st
 let c' : S2 ≃ₜ S2 := P.symm.trans (gC.onePointCongr.trans P)
 let k' : S2 ≃ₜ S2 := P.symm.trans (k.onePointCongr.trans P)
 have rc : IsOrientationReversing c' := by
  let Φ : S2 ≃ₜ S2 := Θ.symm.trans P
  have : c' = Φ.symm.trans (eqRefl.trans Φ) := by
   ext1 x
   change P (gC.onePointCongr (P.symm x)) = P (Θ.symm (eqRefl (Θ (P.symm x))))
   rw [← w3, Θ.symm_apply_apply]
  rw [this]
  exact (zg6 Φ eqRefl).mpr za6
 let O : Set S2 := (plane p '' closedBall 0 R)ᶜ
 have oO : IsOpen O := (((isCompact_closedBall (0:ℂ) R).image (zg1 p).continuous).isClosed).isOpen_compl
 have pO : p ∈ O := by
  rintro ⟨z,_,hz⟩
  have : plane p z ∈ ({p}ᶜ : Set S2) := za7 p ▸ mem_range_self z
  exact this hz
 have eO : ∀ x ∈ O, k' x = c' x := by
  intro x hx
  obtain ⟨w,rfl⟩ := P.surjective x
  change P (k.onePointCongr (P.symm (P w))) = P (gC.onePointCongr (P.symm (P w)))
  rw [P.symm_apply_apply]
  cases w with
  | infty => rfl
  | coe z =>
   have hz : R ≤ ‖z‖ := by
    by_contra hn
    exact hx ⟨z, by rw [mem_closedBall_zero_iff]; exact (not_le.mp hn).le, rfl⟩
   change P (k z : ℂ) = P (conj z : ℂ)
   rw [kR z hz]
 refine ⟨k', (zg4 oO ⟨p,pO⟩ eO).mpr rc, fun x hx => ?_⟩
 obtain ⟨z,rfl⟩ : x ∈ range (plane p) := by rw [za7]; rintro rfl; exact hp hx
 change P (k.onePointCongr (P.symm (P z))) = P z
 rw [P.symm_apply_apply]
 change P (k z : ℂ) = P z
 rw [kY z hx]
end OMA.S_mo_428998.Disk
theorem OMA.S_mo_428998.backward {Z : Set S2} (cZ : IsClosed Z)
  (h : ∃ f : Z → S1, Topology.IsEmbedding f) : IsAmbientlyReversible Z :=
 OMA.S_mo_428998.Disk.g_main cZ h
end
open OMA.S_mo_428998 in
theorem OMA.solution : type_of% @OMA.S_mo_428998.main := by
 intro Z cZ
 exact ⟨Pair.zf15 cZ, OMA.S_mo_428998.backward cZ⟩
