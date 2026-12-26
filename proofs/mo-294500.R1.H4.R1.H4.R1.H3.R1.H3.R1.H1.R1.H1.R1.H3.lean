import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1

-- Credit: @Brian-Otten
-- Uniform epsilon removal for the graph extension operator of reduction #370044.
-- Source: https://mathoverflow.net/questions/294500

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ENNReal FourierTransform RealInnerProductSpace ContDiff

namespace EpsilonCover

/-- Upgrade a single ball estimate to a sparse union. The separation power
is fixed before choosing the loss exponent. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q₀ q : ℝ≥0∞,
    (2 * (((d : ℝ≥0∞) + 1))) / (d : ℝ≥0∞) < q₀ →
    q₀ < q → q < (2 * (((d : ℝ≥0∞) + 2))) / (d : ℝ≥0∞) →
    ∀ N : ℕ,
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
        ∀ E : Space d → ℝ,
          ContDiffOn ℝ ∞ E (Metric.ball 0 2) →
          E 0 = 0 → fderiv ℝ E 0 = 0 → fderiv ℝ (fderiv ℝ E) 0 = 0 →
          (∀ u ∈ Metric.ball (0 : Space d) 2, ‖fderiv ℝ (fderiv ℝ E) u‖ ≤ (1 : ℝ) / 10) →
          (∀ j ≤ N, ∀ u ∈ Metric.ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j E u‖ ≤ (1 : ℝ) / 100) →
          ∀ R : ℝ, 1 ≤ R →
            ∀ g : Space d → ℂ, Measurable g → (∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
              eLpNorm (fun x : Space (d + 1) =>
                ∫ u in Metric.ball (0 : Space d) (1 / 2),
                  (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                    ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u))⟫) : ℂ) * g u)
                q₀ (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) ≤
              ENNReal.ofReal (C * R ^ δ)) →
      ∃ M B : ℕ, 1 ≤ B ∧ ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ E : Space d → ℝ, ContDiffOn ℝ ∞ E (ball 0 2) →
          E 0 = 0 → fderiv ℝ E 0 = 0 → fderiv ℝ (fderiv ℝ E) 0 = 0 →
          (∀ u ∈ ball (0 : Space d) 2, ‖fderiv ℝ (fderiv ℝ E) u‖ ≤ (1 : ℝ) / 10) →
          (∀ l ≤ M, ∀ u ∈ ball (0 : Space d) 1, ‖iteratedFDeriv ℝ l E u‖ ≤ (1 : ℝ) / 100) →
          ∀ g : Space d → ℂ, Measurable g → (∀ u ∈ ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
          ∀ R : ℝ, 2 ≤ R → ∀ s : Finset (Space (d + 1)), (s.card : ℝ) ≤ R →
            (↑s : Set (Space (d + 1))).Pairwise (fun x y => R ^ B ≤ dist x y) →
            (∫⁻ x in (⋃ y ∈ s, ball y R),
              ‖∫ u in ball (0 : Space d) (1 / 2),
                (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                  ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u))⟫) : ℂ) * g u‖ₑ ^ q₀.toReal) ≤
              C * ENNReal.ofReal (R ^ (j : ℝ)⁻¹)

/-- Convert small power losses in the number of unit balls to a global bound.
Only a continuous bounded graph is needed here. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ p q : ℝ≥0∞, 0 < p → p < q → q < ⊤ →
    ∀ A : ℕ → ℝ≥0∞, (∀ k, A k ≠ ⊤) → ∃ C : ℝ, 0 < C ∧
      ∀ φ : Space d → ℝ, ContinuousOn φ (ball (0 : Space d) (1 / 2)) →
      (∀ u ∈ ball (0 : Space d) (1 / 2), ‖φ u‖ ≤ 1) →
      ∀ g : Space d → ℂ, Measurable g → (∀ u ∈ ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
      let f := fun x : Space (d + 1) =>
        ∫ u in ball (0 : Space d) (1 / 2),
          (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))⟫) : ℂ) * g u
      (∀ k m : ℕ, 2 ≤ m → ∀ s : Finset (Space (d + 1)), s.card < m ^ (k + 1) →
        (∫⁻ x in (⋃ y ∈ s, ball y 1), ‖f x‖ₑ ^ p.toReal) ≤ A k * (m : ℝ≥0∞) ^ 2) →
      eLpNorm f q volume ≤ ENNReal.ofReal C

section Cover

variable {X : Type*} [MetricSpace X]

-- Maximal separated subsets cover the original finite set.
private lemma net (s : Finset X) {D : ℝ} (hd : 0 < D) :
    ∃ t : Finset X, t ⊆ s ∧ (↑t : Set X).Pairwise (fun x y => D ≤ dist x y) ∧
      ∀ x ∈ s, ∃ y ∈ t, dist x y < D := by
  classical
  let P := fun t : Finset X => (↑t : Set X).Pairwise (fun x y => D ≤ dist x y)
  let F := s.powerset.filter P
  have hn : F.Nonempty := ⟨∅, by simp [F, P]⟩
  obtain ⟨t, ht, hmax⟩ := F.exists_max_image Finset.card hn
  obtain ⟨hts, htp⟩ := Finset.mem_filter.mp ht
  have hs := Finset.mem_powerset.mp hts
  refine ⟨t, hs, htp, ?_⟩
  intro x hx
  by_contra! h
  have hxt : x ∉ t := fun hx' => by simpa using hd.trans_le (h x hx')
  have hi : insert x t ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hs), ?_⟩
    unfold P
    rw [Finset.coe_insert, Set.pairwise_insert]
    exact ⟨htp, fun y hy _ => ⟨h y hy, by rw [dist_comm]; exact h y hy⟩⟩
  have hc := hmax _ hi
  rw [Finset.card_insert_of_notMem hxt] at hc
  omega

variable [MeasurableSpace X] {μ : Measure X} {w : X → ℝ≥0∞}

-- After m greedy layers every remaining point has at least m original neighbours.
private lemma layers (s : Finset X) (m : ℕ) {R D : ℝ} (hd : 0 < D)
    {A : ℝ≥0∞} (h : ∀ t : Finset X, t ⊆ s →
      (↑t : Set X).Pairwise (fun x y => D ≤ dist x y) →
        (∫⁻ x in (⋃ y ∈ t, ball y R), w x ∂μ) ≤ A) :
    ∃ t : Finset X, t ⊆ s ∧
      (∫⁻ x in (⋃ y ∈ s, ball y R), w x ∂μ) ≤
        m * A + (∫⁻ x in (⋃ y ∈ t, ball y R), w x ∂μ) ∧
      ∀ x ∈ t, m ≤ (s.filter fun y => dist x y < D).card := by
  classical
  induction m generalizing s with
  | zero => exact ⟨s, Finset.Subset.refl _, by simp, fun _ _ => Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨u, hus, hsep, hnet⟩ := net s hd
    have hr : s \ u ⊆ s := Finset.sdiff_subset
    obtain ⟨t, ht, hcost, hdense⟩ := ih (s \ u) (fun v hv => h v (hv.trans hr))
    refine ⟨t, ht.trans hr, ?_, ?_⟩
    · have hcov : (⋃ y ∈ s, ball y R) ⊆
          (⋃ y ∈ u, ball y R) ∪ (⋃ y ∈ s \ u, ball y R) := by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
        by_cases hyu : y ∈ u
        · exact Or.inl (mem_iUnion₂.mpr ⟨y, hyu, hxy⟩)
        · exact Or.inr (mem_iUnion₂.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyu⟩, hxy⟩)
      refine (lintegral_mono_set hcov).trans ?_
      refine (lintegral_union_le w _ _).trans ?_
      refine (add_le_add (h u hus hsep) hcost).trans ?_
      rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * A) A, add_assoc]
    · intro x hx
      obtain ⟨y, hyu, hxy⟩ := hnet x (hr (ht hx))
      let v := (s \ u).filter fun z => dist x z < D
      have hy : y ∉ v := fun hmem => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 hyu
      have hv : insert y v ⊆ s.filter (fun z => dist x z < D) := by
        refine Finset.insert_subset (Finset.mem_filter.mpr ⟨hus hyu, hxy⟩) ?_
        intro z hz
        obtain ⟨hz', hz''⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hr hz', hz''⟩
      have hc := Finset.card_le_card hv
      rw [Finset.card_insert_of_notMem hy] at hc
      exact (Nat.succ_le_succ (hdense x hx)).trans hc

private lemma thin (s t : Finset X) {D : ℝ} (hd : 0 < D) {m : ℕ}
    (h : ∀ x ∈ t, m ≤ (s.filter fun y => dist x y < D).card) :
    ∃ u : Finset X, u ⊆ t ∧ u.card * m ≤ s.card ∧
      ∀ x ∈ t, ∃ y ∈ u, dist x y < 2 * D := by
  classical
  obtain ⟨u, hut, hsep, hnet⟩ := net t (by positivity : 0 < 2 * D)
  let f (x : X) := s.filter fun z => dist x z < D
  have hp : (↑u : Set X).PairwiseDisjoint f := by
    intro x hx y hy hne
    refine Finset.disjoint_left.mpr ?_
    intro z hzx hzy
    have hxz : dist x z < D := (Finset.mem_filter.mp hzx).2
    have hyz : dist y z < D := (Finset.mem_filter.mp hzy).2
    have ht := dist_triangle x z y
    rw [dist_comm z y] at ht
    linarith [hsep hx hy hne]
  have hs : u.biUnion f ⊆ s := by
    intro z hz
    obtain ⟨x, _, hzx⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hzx).1
  refine ⟨u, hut, ?_, hnet⟩
  calc
    _ = ∑ _x ∈ u, m := by simp
    _ ≤ ∑ x ∈ u, (f x).card := Finset.sum_le_sum fun x hx => h x (hut hx)
    _ = (u.biUnion f).card := (Finset.card_biUnion hp).symm
    _ ≤ s.card := Finset.card_le_card hs

-- At each step we replace R by R^(B+2), independently of the size of the set.
set_option maxHeartbeats 600000 in
private lemma cover_cost (k m B : ℕ) (hb : 1 ≤ B) {A : ℝ≥0∞}
    (s : Finset X) (R : ℝ) (hr : 2 ≤ R) (hs : (s.card : ℝ) ≤ R)
    (hn : s.card < m ^ k)
    (h : ∀ r : ℝ, R ≤ r → r ≤ R ^ ((B + 2) ^ k) →
      ∀ t : Finset X, (t.card : ℝ) ≤ r →
        (↑t : Set X).Pairwise (fun x y => r ^ B ≤ dist x y) →
        (∫⁻ x in (⋃ y ∈ t, ball y r), w x ∂μ) ≤ A) :
    (∫⁻ x in (⋃ y ∈ s, ball y R), w x ∂μ) ≤ (k : ℝ≥0∞) * m * A := by
  classical
  induction k generalizing s R with
  | zero =>
    have he : s = ∅ := Finset.card_eq_zero.mp (by simpa only [pow_zero, Nat.lt_one_iff] using hn)
    simp [he]
  | succ k ih =>
    have hr1 : 1 ≤ R := by linarith
    have hr0 : 0 < R := by linarith
    have hpow : R ≤ R ^ B := by simpa using pow_le_pow_right₀ hr1 hb
    let r := R ^ (B + 2)
    have hstep : 3 * R ^ B ≤ r := by
      unfold r
      rw [pow_add, mul_comm (R ^ B)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hrr : R ≤ r := by linarith
    have htop : R ^ ((B + 2) ^ (k + 1)) = r ^ ((B + 2) ^ k) := by
      rw [pow_succ', pow_mul]
    have hrmax : R ≤ R ^ ((B + 2) ^ (k + 1)) := by
      have hh : 1 ≤ (B + 2) ^ (k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      simpa only [pow_one] using pow_le_pow_right₀ hr1 hh
    obtain ⟨t, hts, hc, hmany⟩ := layers (μ := μ) (w := w) s m
      (R := R) (by positivity : 0 < R ^ B) (A := A)
      (fun u hu => h R le_rfl hrmax u
        (le_trans (Nat.cast_le.mpr (Finset.card_le_card hu)) hs))
    obtain ⟨u, hut, hu, hcov⟩ := thin s t (by positivity : 0 < R ^ B) hmany
    have hun : u.card < m ^ k := by
      rw [pow_succ] at hn
      exact lt_of_mul_lt_mul_right (hu.trans_lt hn) (Nat.zero_le m)
    have hus : (u.card : ℝ) ≤ r :=
      (Nat.cast_le.mpr (Finset.card_le_card (hut.trans hts))).trans (hs.trans hrr)
    have hc' := ih u r (hr.trans hrr) hus hun
      (fun r' hr' htop' => h r' (hrr.trans hr') (by rw [htop]; exact htop'))
    have hinc : (⋃ y ∈ t, ball y R) ⊆ ⋃ y ∈ u, ball y r := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
      obtain ⟨z, hz, hyz⟩ := hcov y hy
      refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
      rw [mem_ball] at hxy ⊢
      linarith [dist_triangle x y z]
    refine hc.trans ((add_le_add le_rfl ((lintegral_mono_set hinc).trans hc')).trans ?_)
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, add_comm ((k : ℝ≥0∞) * m * A)]

end Cover

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro sparse globalize d hd p q hp hpq hq N hlocal
  obtain ⟨M, B, hb, h⟩ := sparse d hd p q hp hpq hq N hlocal
  let j := fun k : ℕ => (k + 1) * (B + 2) ^ (k + 1)
  have hj (k) : 1 ≤ j k := by unfold j; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  choose C hc hbound using fun k => h (j k) (hj k)
  let A := fun k : ℕ => ((k + 1 : ℕ) : ℝ≥0∞) * C k
  have ha (k) : A k ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) (hc k)
  have hp0 : 0 < p := lt_of_le_of_lt zero_le hp
  have hqt : q < ⊤ := hq.trans_le le_top
  obtain ⟨D, hdpos, hD⟩ := globalize d hd p q hp0 hpq hqt A ha
  refine ⟨M, D, hdpos, ?_⟩
  intro E hE he0 he1 he2 hess hjet g hg hg1
  let φ := fun u : Space d => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u
  have hφ : ContinuousOn φ (ball (0 : Space d) (1 / 2)) := by
    have hcE : ContinuousOn E (ball (0 : Space d) (1 / 2)) :=
      hE.continuousOn.mono (ball_subset_ball (by norm_num))
    have hh : Continuous (fun u : Space d => (1 / 2 : ℝ) * ‖u‖ ^ 2) := by fun_prop
    exact hh.continuousOn.add hcE
  have hφ1 (u) (hu : u ∈ ball (0 : Space d) (1 / 2)) : ‖φ u‖ ≤ 1 := by
    have hEu := hjet 0 (Nat.zero_le _) u (ball_subset_ball (by norm_num) hu)
    rw [norm_iteratedFDeriv_zero] at hEu
    rw [mem_ball, dist_zero_right] at hu
    unfold φ
    refine (norm_add_le _ _).trans ?_
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2)]
    nlinarith [norm_nonneg u]
  refine hD φ hφ hφ1 g hg hg1 ?_
  intro k m hm s hs
  let R : ℝ := (m : ℝ) ^ (k + 1)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : 2 ≤ R := by
    refine hm'.trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ m)
      (Nat.succ_pos k : 1 ≤ k + 1)
  have hsr : (s.card : ℝ) ≤ R := by unfold R; exact_mod_cast hs.le
  let f := fun x : Space (d + 1) =>
    ∫ u in ball (0 : Space d) (1 / 2),
      (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))⟫) : ℂ) * g u
  have hinc : (⋃ y ∈ s, ball y 1) ⊆ ⋃ y ∈ s, ball y R := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨y, hy, ball_subset_ball (by linarith) hxy⟩
  change (∫⁻ x in (⋃ y ∈ s, ball y 1), ‖f x‖ₑ ^ p.toReal) ≤ _
  refine (lintegral_mono_set hinc).trans ?_
  refine (cover_cost (μ := volume) (w := fun x => ‖f x‖ₑ ^ p.toReal)
    (k + 1) m B hb (A := C k * (m : ℝ≥0∞)) s R hr hsr hs ?_).trans ?_
  · intro r hr' hrmax t ht hsep
    refine (hbound k E hE he0 he1 he2 hess hjet g hg hg1 r (hr.trans hr') t ht hsep).trans ?_
    refine mul_le_mul_right ?_ _
    have hmax : r ≤ (m : ℝ) ^ (j k) := by
      unfold j
      rw [pow_mul]
      exact hrmax
    have he := Real.rpow_le_rpow (by linarith : 0 ≤ r) hmax
      (by positivity : 0 ≤ (j k : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (Nat.ne_of_gt (hj k))] at he
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal he
  · unfold A
    exact le_of_eq (by ring)

end EpsilonCover

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace EpsilonMass

variable {n : ℕ}

-- If no N mutually separated points can be selected, fewer than N unit balls suffice.
private lemma finite_net (S : Set (Space n)) (N : ℕ)
    (h : ∀ s : Finset (Space n), (↑s : Set (Space n)) ⊆ S →
      (↑s : Set (Space n)).Pairwise (fun x y => 1 ≤ dist x y) → s.card = N → False) :
    ∃ s : Finset (Space n), s.card < N ∧ S ⊆ ⋃ x ∈ s, ball x 1 := by
  classical
  by_contra hbad
  have aux (k : ℕ) (hk : k ≤ N) : ∃ t : Finset (Space n), (↑t : Set (Space n)) ⊆ S ∧
      (↑t : Set (Space n)).Pairwise (fun x y => 1 ≤ dist x y) ∧ t.card = k := by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨t, hts, ht, hc⟩ := ih (by omega)
      have hn : ¬ S ⊆ ⋃ x ∈ t, ball x 1 :=
        fun hcov => hbad ⟨t, by omega, hcov⟩
      obtain ⟨x, hx, hout⟩ := Set.not_subset.mp hn
      have hfar (y) (hy : y ∈ t) : 1 ≤ dist x y := by
        exact le_of_not_gt fun hxy => hout (mem_iUnion₂.mpr ⟨y, hy, mem_ball.mpr hxy⟩)
      have hxt : x ∉ t := fun ht' => by
        have hh := hfar x ht'
        norm_num at hh
      refine ⟨insert x t, ?_, ?_, by rw [Finset.card_insert_of_notMem hxt, hc]⟩
      · rw [Finset.coe_insert]
        exact insert_subset hx hts
      · rw [Finset.coe_insert, Set.pairwise_insert]
        exact ⟨ht, fun y hy _ => ⟨hfar y hy, by rw [dist_comm]; exact hfar y hy⟩⟩
  obtain ⟨s, hs, hsep, hc⟩ := aux N le_rfl
  exact h s hs hsep hc

private lemma lower_mass {p L : ℝ} (hp : 0 < p) (hL : 1 ≤ L)
    {f : Space n → ℂ} (hlip : ∀ x y, ‖f x - f y‖ ≤ L * dist x y)
    {r : ℝ} (hr : 0 < r) (hr2 : r + r ≤ 1) {N : ℕ} (hN : p ≤ N)
    (s : Finset (Space n)) (hs : ∀ x ∈ s, L * (r + r) < ‖f x‖)
    (hsep : (↑s : Set (Space n)).Pairwise (fun x y => 1 ≤ dist x y)) :
    (s.card : ℝ≥0∞) * ENNReal.ofReal (r ^ (N + Module.finrank ℝ (Space n))) *
      volume (ball (0 : Space n) 1) ≤
        ∫⁻ y in (⋃ x ∈ s, ball x 1), ‖f y‖ₑ ^ p := by
  have hr1 : r ≤ 1 := by linarith
  have hd : (↑s : Set (Space n)).PairwiseDisjoint (fun x => ball x r) := by
    intro x hx y hy hne
    exact ball_disjoint_ball (hr2.trans (hsep hx hy hne))
  have hsub : (⋃ x ∈ s, ball x r) ⊆ ⋃ x ∈ s, ball x 1 := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨x, hx, ball_subset_ball hr1 hzx⟩
  refine le_trans ?_ (lintegral_mono_set hsub)
  rw [lintegral_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet), mul_assoc,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  have he : ENNReal.ofReal (r ^ (N + Module.finrank ℝ (Space n))) *
      volume (ball (0 : Space n) 1) = ∫⁻ _ in ball x r, ENNReal.ofReal (r ^ N) := by
    rw [setLIntegral_const, Measure.addHaar_ball_of_pos volume x hr, pow_add,
      ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [he]
  refine setLIntegral_mono' isOpen_ball.measurableSet fun y hy => ?_
  have hxy : dist x y < r := by rw [dist_comm]; exact mem_ball.mp hy
  have hfy : r ≤ ‖f y‖ := by
    have hu := norm_sub_norm_le (f x) (f y)
    nlinarith [hlip x y, hs x hx, mul_le_mul_of_nonneg_left hxy.le (by linarith : 0 ≤ L)]
  change ENNReal.ofReal (r ^ N) ≤ ‖f y‖ₑ ^ p
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    ← Real.rpow_natCast]
  exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_ge hr hr1 hN).trans
    (Real.rpow_le_rpow hr.le hfy hp.le))

private lemma count_gap {b v A : ℝ} (hb : 1 < b) (hv : 0 < v) (ha : 0 ≤ A)
    {D k : ℕ} (hk : b ^ D ≤ (2 : ℝ) ^ k) {M : ℕ}
    (hm : 2 ≤ M) (hbig : 4 * A * 2 ^ D < (M : ℝ) * v) (i : ℕ) :
    let m : ℝ := (M : ℝ) * 2 ^ i
    A * (2 * m) ^ 2 < m ^ (k + 3) * ((2 * b ^ i)⁻¹) ^ D * v := by
  intro m
  have hm' : (2 : ℝ) ≤ M := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ M := by linarith
  have hb0 : 0 < b := by linarith
  have hmp : 0 < m := by unfold m; positivity
  have hmi : (2 : ℝ) ^ i ≤ m := le_mul_of_one_le_left (by positivity) hm1
  have hmi' : (M : ℝ) ≤ m := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hpow : (b ^ i) ^ D ≤ m ^ k := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    refine (pow_le_pow_left₀ (by positivity) hk i).trans ?_
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hmi _
  have lt : 4 * A * (2 * b ^ i) ^ D < m ^ (k + 1) * v := by
    rw [mul_pow, ← mul_assoc, pow_succ]
    calc
      _ < (M : ℝ) * v * (b ^ i) ^ D := mul_lt_mul_of_pos_right hbig (by positivity)
      _ ≤ m * v * m ^ k := by gcongr
      _ = _ := by ring
  rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div₀, lt_div_iff₀ (by positivity)]
  calc
    _ = 4 * A * (2 * b ^ i) ^ D * m ^ 2 := by ring
    _ < m ^ (k + 1) * v * m ^ 2 := mul_lt_mul_of_pos_right lt (by positivity)
    _ = _ := by ring

private def Cost (p : ℝ) (A : ℕ → ℝ≥0∞) (f : Space n → ℂ) : Prop :=
  ∀ k m : ℕ, 2 ≤ m → ∀ s : Finset (Space n), s.card < m ^ (k + 1) →
    (∫⁻ x in (⋃ y ∈ s, ball y 1), ‖f x‖ₑ ^ p) ≤ A k * (m : ℝ≥0∞) ^ 2

-- The constants are selected before the function and before the level.
set_option maxHeartbeats 600000 in
private lemma level_mass (n : ℕ) {p L b : ℝ} (hp : 0 < p) (hL : 1 ≤ L) (hb : 1 < b)
    {A : ℕ → ℝ≥0∞} (ha : ∀ k, A k ≠ ⊤) :
    ∃ k M : ℕ, ∀ f : Space n → ℂ, (∀ x y, ‖f x - f y‖ ≤ L * dist x y) → Cost p A f →
      ∀ i : ℕ, (∫⁻ x in {x | L / b ^ i < ‖f x‖}, ‖f x‖ₑ ^ p) ≤
        A k * ((↑(2 * (M * 2 ^ i) : ℕ) : ℝ≥0∞) ^ 2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt p
  let D := N + Module.finrank ℝ (Space n)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b ^ D) (by norm_num : (1 : ℝ) < 2)
  let v := (volume (ball (0 : Space n) 1)).toReal
  have hv : 0 < v := ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne
  obtain ⟨M, hM⟩ := exists_nat_gt (max 2 (4 * (A (k + 2)).toReal * 2 ^ D / v))
  have hm : 2 ≤ M := by
    exact_mod_cast ((le_max_left _ _).trans hM.le : (2 : ℝ) ≤ M)
  have hbig := (div_lt_iff₀ hv).mp ((le_max_right _ _).trans_lt hM)
  refine ⟨k + 2, M, ?_⟩
  intro f hflip hcost i
  let m := M * 2 ^ i
  have hm2 : 2 ≤ m := hm.trans (Nat.le_mul_of_pos_right _ (by positivity))
  let r := (2 * b ^ i)⁻¹
  have hb0 : 0 < b := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hr' : r + r = 1 / b ^ i := by unfold r; field_simp <;> ring
  have hr2 : r + r ≤ 1 := by
    rw [hr', div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ hb.le
  let S := {x : Space n | L / b ^ i < ‖f x‖}
  have large (s : Finset (Space n)) (hs : (↑s : Set (Space n)) ⊆ S)
      (hsep : (↑s : Set (Space n)).Pairwise (fun x y => 1 ≤ dist x y))
      (hc : s.card = m ^ (k + 3)) : False := by
    have hu := hcost (k + 2) (2 * m) (by omega) s (by
      rw [hc]
      exact Nat.pow_lt_pow_left (by omega) (by omega))
    have ht (x) (hx : x ∈ s) : L * (r + r) < ‖f x‖ := by
      rw [hr', ← mul_div_assoc, mul_one]
      exact hs hx
    have hlo := lower_mass hp hL hflip hr hr2 hN.le s ht hsep
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ha _) (by finiteness))
      (hlo.trans hu)
    rw [hc] at hreal
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ (N + Module.finrank ℝ (Space n)))] at hreal
    unfold m at hreal
    push_cast at hreal
    exact (count_gap hb hv ENNReal.toReal_nonneg hk.le hm hbig i).not_ge hreal
  obtain ⟨s, hs, hcov⟩ := finite_net S _ large
  refine (lintegral_mono_set hcov).trans (hcost (k + 2) (2 * m) (by omega) s ?_)
  exact hs.trans_le (Nat.pow_le_pow_left (by omega : m ≤ 2 * m) _)

private lemma layer_calc {L b a : ℝ} (hL : 0 < L) (hb : 0 < b) (he : b ^ a = 8)
    (M i : ℕ) (A : ℝ≥0∞) :
    ENNReal.ofReal ((L / b ^ i) ^ a) *
      (A * ((↑(2 * (M * 2 ^ (i + 1)) : ℕ) : ℝ≥0∞) ^ 2)) =
    (A * ENNReal.ofReal (L ^ a * (4 * (M : ℝ)) ^ 2)) * (2⁻¹ : ℝ≥0∞) ^ i := by
  let m := 2 * (M * 2 ^ (i + 1))
  have hr : (L / b ^ i) ^ a * (m : ℝ) ^ 2 =
      L ^ a * (4 * (M : ℝ)) ^ 2 * ((2 : ℝ)⁻¹) ^ i := by
    rw [Real.div_rpow hL.le (by positivity), ← Real.rpow_natCast_mul hb.le,
      mul_comm (i : ℝ), Real.rpow_mul_natCast hb.le, he]
    have hm : (m : ℝ) = 4 * (M : ℝ) * 2 ^ i := by
      unfold m
      push_cast
      rw [pow_succ]
      ring
    rw [hm, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, div_eq_mul_inv, ← inv_pow]
    calc
      _ = L ^ a * (4 * (M : ℝ)) ^ 2 * ((2 : ℝ) ^ 2 * 8⁻¹) ^ i := by
        rw [mul_pow ((2 : ℝ) ^ 2) (8⁻¹ : ℝ) i]
        ring
      _ = _ := by norm_num
  have hh := congrArg ENNReal.ofReal hr
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity : 0 ≤ (m : ℝ)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] at hh
  rw [mul_left_comm, mul_assoc A, hh]

set_option maxHeartbeats 600000 in
private lemma global_mass (n : ℕ) {p q L : ℝ} (hp : 0 < p) (hpq : p < q) (hL : 1 ≤ L)
    {A : ℕ → ℝ≥0∞} (ha : ∀ k, A k ≠ ⊤) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f : Space n → ℂ, Continuous f → (∀ x, ‖f x‖ ≤ L) →
      (∀ x y, ‖f x - f y‖ ≤ L * dist x y) → Cost p A f →
      (∫⁻ x, ‖f x‖ₑ ^ q) ≤ B := by
  let a := q - p
  have ha0 : 0 < a := sub_pos.mpr hpq
  let b := (8 : ℝ) ^ a⁻¹
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by positivity)
  have he : b ^ a = 8 := Real.rpow_inv_rpow (by norm_num) ha0.ne'
  have hb0 : 0 < b := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨k, M, hu⟩ := level_mass n hp hL hb ha
  let C := A k * ENNReal.ofReal (L ^ a * (4 * (M : ℝ)) ^ 2)
  have hc : C ≠ ⊤ := ENNReal.mul_ne_top (ha _) ENNReal.ofReal_ne_top
  refine ⟨C * 2, ENNReal.mul_ne_top hc (by finiteness), ?_⟩
  intro f hf hmax hlip hcost
  let S := fun i : ℕ => {x | L / b ^ (i + 1) < ‖f x‖ ∧ ‖f x‖ ≤ L / b ^ i}
  have hsupport : Function.support (fun x => ‖f x‖ₑ ^ q) ⊆ ⋃ i, S i := by
    intro x hx
    have hx0 : 0 < ‖f x‖ := by
      apply norm_pos_iff.mpr
      intro hzero
      exact hx (by simp [hzero, ENNReal.zero_rpow_of_pos (hp.trans hpq)])
    obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near ((one_le_div hx0).mpr (hmax x)) hb
    refine mem_iUnion.mpr ⟨i, (div_lt_iff₀ (by positivity)).mpr ?_,
      (le_div_iff₀ (by positivity)).mpr ?_⟩
    · rw [mul_comm]
      exact (div_lt_iff₀ hx0).mp hi'
    · rw [mul_comm]
      exact (le_div_iff₀ hx0).mp hi
  rw [← setLIntegral_eq_of_support_subset hsupport]
  refine (lintegral_iUnion_le S _).trans ?_
  have hsum : ∑' i : ℕ, C * (2⁻¹ : ℝ≥0∞) ^ i = C * 2 := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  rw [← hsum]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have hs : MeasurableSet (S i) :=
    (measurableSet_lt measurable_const hf.norm.measurable).inter
      (measurableSet_le hf.norm.measurable measurable_const)
  let c := ENNReal.ofReal ((L / b ^ i) ^ a)
  calc
    _ ≤ ∫⁻ x in S i, c * ‖f x‖ₑ ^ p := by
      refine setLIntegral_mono' hs fun x hx => ?_
      have eq : q = a + p := (sub_add_cancel q p).symm
      unfold c
      rw [eq, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
        Real.rpow_add_of_nonneg (norm_nonneg _) ha0.le hp.le,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg _) hx.2 ha0.le)) _
    _ = c * (∫⁻ x in S i, ‖f x‖ₑ ^ p) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ c * (A k * ((↑(2 * (M * 2 ^ (i + 1)) : ℕ) : ℝ≥0∞) ^ 2)) :=
      mul_le_mul_right ((lintegral_mono_set (s := S i) (fun _ hx => hx.1)).trans
        (hu f hlip hcost (i + 1))) _
    _ = _ := layer_calc hL0 hb0 he M i (A k)

private lemma char_bound (s t : ℝ) :
    ‖(Real.fourierChar s : ℂ) - (Real.fourierChar t : ℂ)‖ ≤ 2 * Real.pi * |s - t| := by
  have he : (Real.fourierChar s : ℂ) =
      (Real.fourierChar (s - t) : ℂ) * (Real.fourierChar t : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_add_cancel]
  rw [he, ← sub_one_mul, norm_mul, Circle.norm_coe, mul_one, Real.fourierChar_apply,
    mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

private noncomputable def graphPt {d : ℕ} (φ : Space d → ℝ) (u : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))

private lemma graph_small {d : ℕ} {φ : Space d → ℝ} {u : Space d}
    (hu : u ∈ ball (0 : Space d) (1 / 2)) (h : ‖φ u‖ ≤ 1) :
    ‖graphPt φ u‖ ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [graphPt, PiLp.toLp_apply, Fin.snoc_castSucc, Fin.snoc_last]
  have hu' := EuclideanSpace.real_norm_sq_eq u
  rw [mem_ball, dist_zero_right] at hu
  rw [← hu']
  rw [Real.norm_eq_abs, abs_le] at h
  nlinarith [norm_nonneg u, h.1, h.2]

private lemma graph_cont {d : ℕ} {φ : Space d → ℝ}
    {S : Set (Space d)} (h : ContinuousOn φ S) :
    ContinuousOn (graphPt φ) S := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).comp_continuousOn
    (f := fun u : Space d => Fin.snoc (WithLp.ofLp u) (φ u))
  refine continuousOn_pi.mpr fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact h
  · simp only [Fin.snoc_castSucc]
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).continuousOn

set_option maxHeartbeats 600000 in
theorem upgrade : EpsilonCover.H2 := by
  intro d _ p q hp hpq hq A ha
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp.ne' (hpq.trans hq).ne
  have hpq' : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal (hpq.trans hq).ne hq.ne).mpr hpq
  let U := ball (0 : Space d) (1 / 2)
  let V := volume.real U
  have hv : 0 ≤ V := measureReal_nonneg
  let L := 1 + V + 4 * Real.pi * V
  have hL : 1 ≤ L := by unfold L; linarith [mul_nonneg Real.pi_pos.le hv]
  obtain ⟨B, hb, hB⟩ := global_mass (d + 1) hp0 hpq' hL ha
  let D := B ^ (1 / q.toReal)
  have hd : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hb
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro φ hφ hφ1 g hg hg1 f hcost
  have hmeas : MeasurableSet U := isOpen_ball.measurableSet
  have hfin : volume U < ⊤ := measure_ball_lt_top
  let F := fun (x : Space (d + 1)) (u : Space d) =>
    (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u
  have hF (x) (u) (hu : u ∈ U) : ‖F x u‖ ≤ 1 := by
    unfold F
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact hg1 u hu
  have hint (x) : IntegrableOn (F x) U := by
    refine IntegrableOn.of_bound hfin ?_ 1 ((ae_restrict_iff' hmeas).mpr
      (Filter.Eventually.of_forall (hF x)))
    have hh : ContinuousOn (fun u => (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ)) U := by
      have hh' : Continuous (fun t => (Real.fourierChar t : ℂ)) :=
        continuous_subtype_val.comp Real.continuous_fourierChar
      exact hh'.comp_continuousOn ((continuousOn_const (c := x)).inner (𝕜 := ℝ) (graph_cont hφ)).neg
    exact (hh.aestronglyMeasurable hmeas).mul hg.aestronglyMeasurable
  have hmax (x) : ‖f x‖ ≤ L := by
    refine (norm_setIntegral_le_of_norm_le_const hfin (hF x)).trans ?_
    change 1 * V ≤ L
    unfold L
    linarith [mul_nonneg Real.pi_pos.le hv]
  have hlip (x y) : ‖f x - f y‖ ≤ L * dist x y := by
    change ‖(∫ u in U, F x u) - ∫ u in U, F y u‖ ≤ _
    rw [← integral_sub (hint x) (hint y)]
    refine (norm_setIntegral_le_of_norm_le_const (C := 4 * Real.pi * dist x y) hfin ?_).trans ?_
    · intro u hu
      unfold F
      rw [← sub_mul, norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hg1 u hu)).trans ?_
      refine (char_bound _ _).trans ?_
      rw [neg_sub_neg, ← inner_sub_left]
      have h := abs_real_inner_le_norm (y - x) (graphPt φ u)
      rw [← dist_eq_norm, dist_comm] at h
      have hu' := h.trans (mul_le_mul_of_nonneg_left (graph_small hu (hφ1 u hu)) dist_nonneg)
      exact (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by ring)
    · change 4 * Real.pi * dist x y * V ≤ L * dist x y
      unfold L
      calc
        _ = 4 * Real.pi * V * dist x y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  have hf : Continuous f := by
    have hh : LipschitzWith (Real.toNNReal L) f := by
      rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ (by linarith : 0 ≤ L)]
      intro x y
      rw [dist_eq_norm]
      exact hlip x y
    exact hh.continuous
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (hp.trans hpq).ne' hq.ne]
  refine (ENNReal.rpow_le_rpow (hB f hf hmax hlip hcost) (by positivity)).trans ?_
  change D ≤ ENNReal.ofReal (D.toReal + 1)
  exact (ENNReal.ofReal_toReal hd).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

end EpsilonMass

open MeasureTheory
open scoped ENNReal NNReal

namespace SparseSigns

noncomputable section

-- Clarkson's inequality in the scalar range used here.
private lemma clarkson {p : ℝ} (hp : 2 ≤ p) (x y : ℂ) :
    2 * (‖x‖ₑ ^ p + ‖y‖ₑ ^ p) ≤ ‖x + y‖ₑ ^ p + ‖x - y‖ₑ ^ p := by
  let r := p / 2
  have hr : 1 ≤ r := by unfold r; linarith
  have he (z : ℂ) : (‖z‖ₑ ^ (2 : ℕ)) ^ r = ‖z‖ₑ ^ p := by
    rw [← ENNReal.rpow_natCast_mul]
    congr 1
    unfold r
    push_cast
    ring
  have hpar : ‖x + y‖ₑ ^ 2 + ‖x - y‖ₑ ^ 2 = 2 * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
    simp only [enorm_eq_nnnorm]
    exact_mod_cast parallelogram_law_with_nnnorm ℝ x y
  have htwo : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by finiteness)
  have hh : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by rw [← two_mul, htwo]
  have hj := ENNReal.rpow_arith_mean_le_arith_mean2_rpow 2⁻¹ 2⁻¹
    (‖x + y‖ₑ ^ (2 : ℕ)) (‖x - y‖ₑ ^ (2 : ℕ)) hh hr
  rw [← mul_add, hpar, ← mul_assoc, mul_comm (2⁻¹ : ℝ≥0∞) 2, htwo, one_mul,
    he, he, ← mul_add] at hj
  have hs := ENNReal.add_rpow_le_rpow_add (‖x‖ₑ ^ (2 : ℕ)) (‖y‖ₑ ^ (2 : ℕ)) hr
  rw [he, he] at hs
  exact (mul_le_mul_right (hs.trans hj) 2).trans_eq (by rw [← mul_assoc, htwo, one_mul])

private lemma exp_factor (a : ℝ) :
    ‖1 + Complex.I * (a : ℂ)‖ ≤ Real.exp (a ^ 2) := by
  have he : ‖1 + Complex.I * (a : ℂ)‖ ^ 2 = 1 + a ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hx := Real.add_one_le_exp (a ^ 2)
  have hy : 1 ≤ Real.exp (a ^ 2) := by linarith [sq_nonneg a]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [he]
  nlinarith

variable {κ ι : Type*}

private def zv (z : ι → κ → ℝ) (i : ι) : κ → ℂ := fun u => z i u

-- Simultaneously control the constant and all linear coefficients. At each step
-- the two signs multiply the current input by 1 ± I z_i pointwise.
private lemma signs (J : (κ → ℂ) → ℝ≥0∞)
    (hc : ∀ a b, 2 * (J a + J b) ≤ J (a + b) + J (a - b))
    (hi : ∀ a, J (Complex.I • a) = J a)
    {A : ℝ≥0∞} {K : ℝ} (hb : ∀ a, (∀ u, ‖a u‖ ≤ K) → J a ≤ A)
    (z : ι → κ → ℝ) (s : Finset ι) (g : κ → ℂ)
    (hg : ∀ u, ‖g u‖ * Real.exp (∑ i ∈ s, z i u ^ 2) ≤ K) :
    J g + ∑ i ∈ s, J (g * zv z i) ≤ A := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    exact hb g (by simpa using hg)
  | @insert a s ha ih =>
    let h := Complex.I • (g * zv z a)
    have hstep (u : κ) (w : ℂ) (t : ℝ)
        (hw : w = g u * (1 + Complex.I * (t : ℂ))) (ht : t ^ 2 = z a u ^ 2) :
        ‖w‖ * Real.exp (∑ i ∈ s, z i u ^ 2) ≤ K := by
      have hh := hg u
      rw [Finset.sum_insert ha, Real.exp_add, ← mul_assoc] at hh
      rw [hw, norm_mul]
      have ht' := exp_factor t
      rw [ht] at ht'
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (norm_nonneg _))
        (Real.exp_pos _).le).trans hh
    have hu := ih (g + h) fun u => hstep u ((g + h) u) (z a u) (by
      simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, zv]
      ring) rfl
    have hv := ih (g - h) fun u => hstep u ((g - h) u) (-z a u) (by
      simp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, zv, Complex.ofReal_neg]
      ring) (neg_sq _)
    have ht (i : ι) : 2 * J (g * zv z i) ≤ J ((g + h) * zv z i) + J ((g - h) * zv z i) := by
      rw [add_mul, sub_mul]
      exact (mul_le_mul_right (le_add_of_nonneg_right zero_le) 2).trans (hc _ _)
    have hh := hc g h
    change 2 * (J g + J (Complex.I • (g * zv z a))) ≤ _ at hh
    rw [hi] at hh
    have hs := Finset.sum_le_sum (s := s) (fun i _ => ht i)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
    apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness)).mp
    rw [Finset.sum_insert ha, ← add_assoc, mul_add, two_mul A]
    exact (add_le_add hh hs).trans (by rw [add_add_add_comm]; exact add_le_add hu hv)

variable {Y : Type*} [MeasurableSpace Y]

-- A local integral bound for scalar inputs controls the sum for vector inputs.
theorem vector_bound (μ : Measure Y) {p : ℝ} (hp : 2 ≤ p)
    (T : (κ → ℂ) →ₗ[ℂ] Y → ℂ) (hm : ∀ a, Measurable (T a))
    {A : ℝ≥0∞} {D : ℝ}
    (hb : ∀ a, (∀ u, ‖a u‖ ≤ Real.exp D) → (∫⁻ y, ‖T a y‖ₑ ^ p ∂μ) ≤ A)
    (s : Finset ι) (z : ι → κ → ℂ)
    (hz : ∀ u, ∑ i ∈ s, ‖z i u‖ ^ 2 ≤ D) :
    (∑ i ∈ s, ∫⁻ y, ‖T (z i) y‖ₑ ^ p ∂μ) ≤ (2 : ℝ≥0∞) ^ (p - 1) * (A + A) := by
  let J := fun a => ∫⁻ y, ‖T a y‖ₑ ^ p ∂μ
  have hm' (a) : Measurable (fun y => ‖T a y‖ₑ ^ p) := (hm a).enorm.pow_const _
  have hc (a b) : 2 * (J a + J b) ≤ J (a + b) + J (a - b) := by
    unfold J
    rw [← lintegral_add_left (hm' a), ← lintegral_const_mul' _ _ (by finiteness),
      ← lintegral_add_left (hm' (a + b))]
    apply lintegral_mono
    intro y
    simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply]
    exact clarkson hp _ _
  have hi (a) : J (Complex.I • a) = J a := by
    unfold J
    apply lintegral_congr
    intro y
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, ← ofReal_norm, norm_mul,
      Complex.norm_I, one_mul]
  have hr (w : ι → κ → ℝ) (hw : ∀ i u, |w i u| ≤ ‖z i u‖) :
      ∑ i ∈ s, J (zv w i) ≤ A := by
    have hg (u : κ) : ‖(1 : κ → ℂ) u‖ * Real.exp (∑ i ∈ s, w i u ^ 2) ≤ Real.exp D := by
      rw [Pi.one_apply, norm_one, one_mul, Real.exp_le_exp]
      refine (Finset.sum_le_sum fun i _ => ?_).trans (hz u)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hw i u) _
    have hh := signs J hc hi hb w s 1 hg
    simp only [one_mul] at hh
    exact (le_add_of_nonneg_left zero_le).trans hh
  let r := fun i u => (z i u).re
  let t := fun i u => (z i u).im
  have h₁ := hr r fun i u => Complex.abs_re_le_norm _
  have h₂ := hr t fun i u => Complex.abs_im_le_norm _
  let C := (2 : ℝ≥0∞) ^ (p - 1)
  have he (i) : z i = zv r i + Complex.I • zv t i := by
    funext u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zv, r, t]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hj (i) : J (z i) ≤ C * (J (zv r i) + J (zv t i)) := by
    rw [he, ← hi (zv t i)]
    unfold J
    rw [← lintegral_add_left (hm' (zv r i)), ← lintegral_const_mul' C _
      (ENNReal.rpow_ne_top_of_nonneg (by linarith : 0 ≤ p - 1) (by finiteness))]
    apply lintegral_mono
    intro y
    simp only [map_add, Pi.add_apply]
    exact (ENNReal.rpow_le_rpow (enorm_add_le _ _) (by linarith : 0 ≤ p)).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith))
  refine (Finset.sum_le_sum (s := s) (fun i _ => hj i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact mul_le_mul_right (add_le_add h₁ h₂) _

end
end SparseSigns

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace SparseCells

variable {X : Type*} [MetricSpace X]

-- Maximal separated subsets cover the original finite set.
private lemma net (s : Finset X) {D : ℝ} (hd : 0 < D) :
    ∃ t : Finset X, t ⊆ s ∧ (↑t : Set X).Pairwise (fun x y => D ≤ dist x y) ∧
      ∀ x ∈ s, ∃ y ∈ t, dist x y < D := by
  classical
  let P := fun t : Finset X => (↑t : Set X).Pairwise (fun x y => D ≤ dist x y)
  let F := s.powerset.filter P
  have hn : F.Nonempty := ⟨∅, by simp [F, P]⟩
  obtain ⟨t, ht, hmax⟩ := F.exists_max_image Finset.card hn
  obtain ⟨hts, htp⟩ := Finset.mem_filter.mp ht
  have hs := Finset.mem_powerset.mp hts
  refine ⟨t, hs, htp, ?_⟩
  intro x hx
  by_contra! h
  have hxt : x ∉ t := fun hx' => by simpa using hd.trans_le (h x hx')
  have hi : insert x t ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hs), ?_⟩
    unfold P
    rw [Finset.coe_insert, Set.pairwise_insert]
    exact ⟨htp, fun y hy _ => ⟨h y hy, by rw [dist_comm]; exact h y hy⟩⟩
  have hc := hmax _ hi
  rw [Finset.card_insert_of_notMem hxt] at hc
  omega


variable {d : ℕ}

-- Assign all of U to small pieces, each with a separate output ball inside U.
private lemma cells {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) :
    let U := ball (0 : Space d) (1 / 2)
    ∃ n : ℕ, ∃ t : Fin n → Space d, ∃ E : Fin n → Set (Space d),
      (∀ i, MeasurableSet (E i)) ∧ (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
      (⋃ i, E i) = U ∧ (∀ i, E i ⊆ ball (t i) (4 * h)) ∧
      (∀ i, ball (t i) h ⊆ U) ∧
      (∀ i j, i ≠ j → Disjoint (ball (t i) h) (ball (t j) h)) := by
  classical
  intro U
  let V := closedBall (0 : Space d) (1 / 2 - h)
  let ε : ℝ≥0 := ⟨h, hh.le⟩
  have he : ε ≠ 0 := ne_of_gt (show 0 < ε from hh)
  obtain ⟨T, ht, hfin, hcov⟩ := Metric.exists_finite_isCover_of_isCompact he
    (isCompact_closedBall (0 : Space d) (1 / 2 - h))
  obtain ⟨s, hs, hsep, hnet⟩ := net hfin.toFinset (D := 2 * h) (by positivity)
  let t := fun i : Fin s.card => (s.equivFin.symm i).val
  have ht' (i) : t i ∈ s := (s.equivFin.symm i).property
  have ht0 (i) : ‖t i‖ ≤ 1 / 2 - h := by
    have hu := ht (hfin.mem_toFinset.mp (hs (ht' i)))
    rwa [mem_closedBall, dist_zero_right] at hu
  let W := fun i => U ∩ ball (t i) (4 * h)
  have hw (i) : MeasurableSet (W i) :=
    isOpen_ball.measurableSet.inter isOpen_ball.measurableSet
  refine ⟨s.card, t, disjointed W, ?_, fun _ _ hne => disjoint_disjointed W hne, ?_,
    fun i => (disjointed_subset W i).trans inter_subset_right, ?_, ?_⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact (hw i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hw j).compl)
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    have hx0 : ‖x‖ < 1 / 2 := by simpa [U, mem_ball] using hx
    let y := (1 - 2 * h) • x
    have hy : y ∈ V := by
      rw [mem_closedBall, dist_zero_right]
      unfold y
      rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - 2 * h)]
      nlinarith
    have hxy : dist x y < h := by
      rw [dist_eq_norm]
      unfold y
      rw [sub_smul, one_smul, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcov.subset_iUnion_closedBall hy)
    have hyz' : dist y z ≤ h := mem_closedBall.mp hyz
    obtain ⟨w, hw', hzw⟩ := hnet z (hfin.mem_toFinset.mpr hz)
    let i := s.equivFin ⟨w, hw'⟩
    have hi : t i = w := by simp [t, i]
    refine mem_iUnion.mpr ⟨i, hx, mem_ball.mpr ?_⟩
    rw [hi]
    linarith [dist_triangle x y z, dist_triangle x z w]
  · intro i x hx
    have hxt := mem_ball.mp hx
    have hd := dist_triangle x (t i) 0
    rw [dist_zero_right, dist_zero_right] at hd
    rw [mem_ball, dist_zero_right]
    linarith [ht0 i]
  · intro i j hij
    have hne : t i ≠ t j := fun h => hij (s.equivFin.symm.injective (Subtype.ext h))
    have hdist := hsep (ht' i) (ht' j) hne
    exact ball_disjoint_ball (by linarith)

end SparseCells

open MeasureTheory Set
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace SparseBessel

variable {ι : Type*}

private lemma gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (e : ι → H) (g : H) {V δ : ℝ} (hv : 0 ≤ V) (hd : 0 ≤ δ)
    (hsmall : (s.card : ℝ) ^ 2 * δ ≤ V) (hg : ‖g‖ ^ 2 ≤ V)
    (he : ∀ i ∈ s, ‖e i‖ ^ 2 ≤ V)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖⟪e i, e j⟫_ℂ‖ ≤ δ) :
    ∑ i ∈ s, ‖⟪e i, g⟫_ℂ‖ ^ 2 ≤ 2 * V ^ 2 := by
  classical
  let z := fun i => ⟪e i, g⟫_ℂ
  let S := ∑ i ∈ s, ‖z i‖ ^ 2
  let w := ∑ i ∈ s, z i • e i
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn (i) (hi : i ∈ s) : ‖z i‖ ^ 2 ≤ S :=
    Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun _ _ => sq_nonneg _) hi
  have hdiag (x : H) : ‖⟪x, x⟫_ℂ‖ = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  have hw : ‖w‖ ^ 2 ≤ 2 * V * S := by
    rw [← hdiag]
    unfold w
    rw [sum_inner]
    refine (norm_sum_le _ _).trans ?_
    have hrow (i) (hi : i ∈ s) :
        ‖⟪z i • e i, ∑ j ∈ s, z j • e j⟫_ℂ‖ ≤ ‖z i‖ ^ 2 * V + s.card * (S * δ) := by
      rw [inner_sum]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ j ∈ s, ((if j = i then ‖z i‖ ^ 2 * V else 0) + S * δ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj]
          by_cases h : j = i
          · subst j
            rw [if_pos rfl, hdiag, ← mul_assoc, ← sq]
            exact (mul_le_mul_of_nonneg_left (he i hi) (sq_nonneg _)).trans
              (le_add_of_nonneg_right (by positivity))
          · rw [if_neg h, zero_add, ← mul_assoc]
            have hprod : ‖z i‖ * ‖z j‖ ≤ S := by
              nlinarith [hn i hi, hn j hj, sq_nonneg (‖z i‖ - ‖z j‖)]
            exact mul_le_mul hprod (hoff i hi j hj (Ne.symm h)) (norm_nonneg _) hs
        _ = _ := by simp [Finset.sum_add_distrib, hi]
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    change S * V + (s.card : ℝ) * (s.card * (S * δ)) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hsmall hs]
  have hwg : ⟪w, g⟫_ℂ = (S : ℂ) := by
    unfold w S
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self] <;> rfl
  have hcs := norm_inner_le_norm (𝕜 := ℂ) w g
  rw [hwg, Complex.norm_real, Real.norm_of_nonneg hs] at hcs
  have hsq := pow_le_pow_left₀ hs hcs 2
  rw [mul_pow] at hsq
  have hh := hsq.trans (mul_le_mul hw hg (sq_nonneg _) (by positivity))
  change S ≤ 2 * V ^ 2
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_right h (by linarith [sq_nonneg V] : 0 < S)]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma inner_int {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ x, conj (f x) * g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply']

private lemma bounded_sq [IsFiniteMeasure μ] {f : X → ℂ} (hf : MemLp f 2 μ)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) : ‖hf.toLp f‖ ^ 2 ≤ μ.real univ := by
  have hn : ‖⟪hf.toLp f, hf.toLp f⟫_ℂ‖ = ‖hf.toLp f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  rw [← hn, inner_int]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (one_mul _)
  filter_upwards [hb] with x hx
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_one₀ hx (norm_nonneg _) hx

-- Estimate coefficients on an arbitrary measurable piece E using pairwise
-- oscillation only on the enclosing patch B.
theorem patch {B E : Set X} (hB : μ B < ⊤) (hE : MeasurableSet E) (hsub : E ⊆ B)
    (s : Finset ι) (e : ι → X → ℂ)
    (hm : ∀ i, AEStronglyMeasurable (e i) (μ.restrict B))
    (he : ∀ i x, ‖e i x‖ = 1)
    {g : X → ℂ} (hg : Measurable g) (hg1 : ∀ x ∈ E, ‖g x‖ ≤ 1)
    {δ : ℝ} (hd : 0 ≤ δ) {W : ℝ} (hw : μ.real B ≤ W)
    (hsmall : (s.card : ℝ) ^ 2 * δ ≤ W)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖∫ x in B, conj (e i x) * e j x ∂μ‖ ≤ δ) :
    ∑ i ∈ s, ‖∫ x in E, conj (e i x) * g x ∂μ‖ ^ 2 ≤ 2 * W ^ 2 := by
  let ν := μ.restrict B
  haveI : IsFiniteMeasure ν := ⟨by simpa [ν] using hB⟩
  have hv : ν.real univ = μ.real B := by simp [ν, Measure.real]
  have h₁ (i) : ∀ᵐ x ∂ν, ‖e i x‖ ≤ 1 := Filter.Eventually.of_forall fun x => (he i x).le
  have h₂ : ∀ᵐ x ∂ν, ‖E.indicator g x‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases h : x ∈ E
    · rw [indicator_of_mem h]; exact hg1 x h
    · simp [h]
  have hf (i) : MemLp (e i) 2 ν := MemLp.of_bound (hm i) 1 (h₁ i)
  have hg' : MemLp (E.indicator g) 2 ν :=
    MemLp.of_bound (hg.indicator hE).aestronglyMeasurable 1 h₂
  let F := fun i => (hf i).toLp (e i)
  let G := hg'.toLp (E.indicator g)
  have ho (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hne : i ≠ j) : ‖⟪F i, F j⟫_ℂ‖ ≤ δ := by
    unfold F
    rw [inner_int]
    exact hoff i hi j hj hne
  have hi (i) : ⟪F i, G⟫_ℂ = ∫ x in E, conj (e i x) * g x ∂μ := by
    unfold F G
    rw [inner_int]
    have eq (x) : conj (e i x) * E.indicator g x =
        E.indicator (fun y => conj (e i y) * g y) x := by
      by_cases h : x ∈ E <;> simp [h]
    simp_rw [eq]
    unfold ν
    rw [setIntegral_indicator hE, inter_eq_self_of_subset_right hsub]
  simp_rw [← hi]
  exact gram s F G (measureReal_nonneg.trans hw) hd hsmall (((bounded_sq hg' h₂).trans_eq hv).trans hw)
    (fun i _ => ((bounded_sq (hf i) (h₁ i)).trans_eq hv).trans hw) ho

end SparseBessel

open OMA.S_mo_294500 MeasureTheory Metric Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff

noncomputable section

namespace SparseGraph

variable {d : ℕ}

abbrev U (d : ℕ) := ball (0 : Space d) (1 / 2)

def pt (E : Space d → ℝ) (u : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u))

def horiz (x : Space (d + 1)) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => x i.castSucc)

def last (x : Space (d + 1)) : ℝ := x (Fin.last d)

def slope (E : Space d → ℝ) (u : Space d) :=
  u + (toDual ℝ (Space d)).symm (fderiv ℝ E u)

def grad (E : Space d → ℝ) (w : Space (d + 1)) (u : Space d) :=
  horiz w + last w • slope E u

structure Small (E : Space d → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ E (ball 0 2)
  flat : fderiv ℝ E 0 = 0
  hess : ∀ u ∈ ball (0 : Space d) 2, ‖fderiv ℝ (fderiv ℝ E) u‖ ≤ (1 : ℝ) / 10

variable {E : Space d → ℝ}

lemma split_norm (w : Space (d + 1)) :
    ‖w‖ ^ 2 = ‖horiz w‖ ^ 2 + |last w| ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.real_norm_sq_eq,
    sq_abs]
  rfl

lemma last_le (w : Space (d + 1)) : |last w| ≤ ‖w‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [split_norm w]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma split_inner (E : Space d → ℝ) (w : Space (d + 1)) (u : Space d) :
    ⟪w, pt E u⟫ = ⟪horiz w, u⟫ + last w * ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u) := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp only [pt, horiz, last, PiLp.toLp_apply, Fin.snoc_castSucc, Fin.snoc_last, Real.inner_apply]

lemma Small.diff (h : Small E) (x) (hx : x ∈ ball (0 : Space d) 2) :
    DifferentiableAt ℝ E x :=
  (h.smooth.differentiableOn (by simp) x hx).differentiableAt (isOpen_ball.mem_nhds hx)

lemma Small.lip (h : Small E) {x y : Space d}
    (hx : x ∈ ball (0 : Space d) 2) (hy : y ∈ ball (0 : Space d) 2) :
    ‖fderiv ℝ E x - fderiv ℝ E y‖ ≤ (1 / 10 : ℝ) * ‖x - y‖ := by
  have hc : ContDiffOn ℝ ∞ (fderiv ℝ E) (ball 0 2) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mp h.smooth).2
  have hd : ∀ x ∈ ball (0 : Space d) 2, DifferentiableAt ℝ (fderiv ℝ E) x :=
    fun x hx => (hc.differentiableOn (by simp) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  exact (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le hd h.hess hy hx

lemma Small.slope_bound (h : Small E) {x : Space d} (hx : x ∈ U d) : ‖slope E x‖ ≤ 1 := by
  have hx2 := ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 2) hx
  have he := h.lip hx2 (mem_ball_self (by norm_num))
  rw [h.flat, sub_zero, sub_zero] at he
  unfold slope
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  rw [U, mem_ball, dist_zero_right] at hx
  linarith

lemma Small.slope_sep (h : Small E) {x y : Space d} (hx : x ∈ U d) (hy : y ∈ U d) :
    ‖x - y‖ ≤ 2 * ‖slope E x - slope E y‖ := by
  have hxy := h.lip (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 2) hx)
    (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 2) hy)
  unfold slope
  rw [add_sub_add_comm, ← map_sub]
  have hi := norm_sub_norm_le (x - y)
    (-(toDual ℝ (Space d)).symm (fderiv ℝ E x - fderiv ℝ E y))
  rw [sub_neg_eq_add, norm_neg, LinearIsometryEquiv.norm_map] at hi
  linarith [norm_nonneg (x - y)]

-- Two points with small gradient for one nonzero frequency must be close.
lemma Small.diameter (h : Small E) {w : Space (d + 1)} (hw : 0 < ‖w‖)
    {η : ℝ} (hη : η ≤ 1 / 2) {x y : Space d} (hx : x ∈ U d) (hy : y ∈ U d)
    (ha : ‖grad E w x‖ < η * ‖w‖) (hb : ‖grad E w y‖ < η * ‖w‖) :
    dist x y < 16 * η := by
  have hsplit : ‖w‖ ≤ ‖horiz w‖ + |last w| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [split_norm w]
    nlinarith [mul_nonneg (norm_nonneg (horiz w)) (abs_nonneg (last w))]
  have hl : ‖w‖ ≤ 4 * |last w| := by
    have hc := norm_sub_norm_le (horiz w) (-(last w • slope E x))
    rw [norm_neg, norm_smul, Real.norm_eq_abs, sub_neg_eq_add] at hc
    unfold grad at ha
    nlinarith [mul_le_mul_of_nonneg_left (h.slope_bound hx) (abs_nonneg (last w))]
  have hh := norm_sub_le (grad E w x) (grad E w y)
  unfold grad at hh
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs] at hh
  unfold grad at ha hb
  rw [dist_eq_norm]
  apply lt_of_mul_lt_mul_left _ hw.le
  calc
    ‖w‖ * ‖x - y‖ ≤ 4 * |last w| * (2 * ‖slope E x - slope E y‖) :=
      mul_le_mul hl (h.slope_sep hx hy) (norm_nonneg _) (by positivity)
    _ < _ := by linarith

lemma Small.linearize (h : Small E) (w : Space (d + 1)) {t x y : Space d}
    {r : ℝ} (ht : t ∈ U d) (hr : r ≤ 1) (hx : x ∈ ball t r) (hy : y ∈ ball t r) :
    |⟪w, pt E y⟫ - ⟪w, pt E x⟫ - ⟪grad E w t, y - x⟫| ≤
      ‖w‖ * (2 * r * ‖y - x‖) := by
  have ht2 : t ∈ ball (0 : Space d) 2 := ball_subset_ball (by norm_num) ht
  have hsub : ball t r ⊆ ball (0 : Space d) 2 := by
    intro z hz
    rw [U, mem_ball] at ht
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z t 0]
  have hdiff : ∀ z ∈ ball t r, DifferentiableAt ℝ E z := fun z hz => h.diff _ (hsub hz)
  have he : ∀ z ∈ ball t r, ‖fderiv ℝ E z - fderiv ℝ E t‖ ≤ r := by
    intro z hz
    have hu := h.lip (hsub hz) ht2
    rw [mem_ball, dist_eq_norm] at hz
    linarith [norm_nonneg (z - t)]
  have he' := (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le' hdiff he hx hy
  rw [Real.norm_eq_abs] at he'
  have hv (z) (hz : z ∈ ball t r) : |⟪z - t, y - x⟫| ≤ r * ‖y - x‖ := by
    rw [mem_ball, dist_eq_norm] at hz
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _))
  have hq : |(1 / 2 : ℝ) * ‖y‖ ^ 2 - 1 / 2 * ‖x‖ ^ 2 - ⟪t, y - x⟫| ≤ r * ‖y - x‖ := by
    have hvx := abs_le.mp (hv x hx)
    have hvy := abs_le.mp (hv y hy)
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq] at hvx hvy
    rw [inner_sub_right, abs_le]
    constructor <;> linarith [real_inner_comm x y, hvx.1, hvx.2, hvy.1, hvy.2]
  rw [split_inner, split_inner]
  unfold grad slope
  rw [inner_add_left, real_inner_smul_left, inner_add_left, toDual_symm_apply,
    inner_sub_right]
  have hid :
      ⟪horiz w, y⟫ + last w * (1 / 2 * ‖y‖ ^ 2 + E y) -
      (⟪horiz w, x⟫ + last w * (1 / 2 * ‖x‖ ^ 2 + E x)) -
      (⟪horiz w, y⟫ - ⟪horiz w, x⟫ + last w * (⟪t, y - x⟫ + fderiv ℝ E t (y - x))) =
      last w * ((1 / 2 * ‖y‖ ^ 2 - 1 / 2 * ‖x‖ ^ 2 - ⟪t, y - x⟫) +
        (E y - E x - fderiv ℝ E t (y - x))) := by ring
  rw [hid, abs_mul]
  exact mul_le_mul (last_le _) ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (norm_nonneg _)

lemma Small.flip (h : Small E) {w : Space (d + 1)} {t : Space d} (ht : t ∈ U d)
    {η r a : ℝ} (hη : 0 < η) (hr : r ≤ 1)
    (ha : 0 < a) (hw : 1 ≤ η * ‖w‖ * a)
    (hg : η * ‖w‖ ≤ ‖grad E w t‖) :
    ∃ v : Space d, ‖v‖ ≤ a ∧ ∀ x ∈ ball t r, x + v ∈ ball t r →
      |⟪w, pt E (x + v)⟫ - ⟪w, pt E x⟫ - 1 / 2| ≤ r / η := by
  let G := grad E w t
  have hp : 0 < ‖G‖ := by
    have hh := hw.trans (mul_le_mul_of_nonneg_right hg ha.le)
    exact pos_of_mul_pos_left (zero_lt_one.trans_le hh) ha.le
  let v := (2 * ‖G‖ ^ 2)⁻¹ • G
  have hv : ‖v‖ = 1 / (2 * ‖G‖) := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have he : ⟪G, v⟫ = 1 / 2 := by
    unfold v
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨v, ?_, ?_⟩
  · rw [hv, div_le_iff₀ (by positivity)]
    have hh : 1 ≤ ‖G‖ * a := hw.trans (mul_le_mul_of_nonneg_right hg ha.le)
    linarith
  · intro x hx hy
    have hh := h.linearize w ht hr hx hy
    rw [add_sub_cancel_left, hv, he] at hh
    refine hh.trans ?_
    have hr0 := (dist_nonneg.trans_lt (mem_ball.mp hx))
    field_simp
    change η * ‖w‖ ≤ ‖G‖ at hg
    nlinarith [mul_le_mul_of_nonneg_right hg hr0.le]

end SparseGraph
end

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace SparseOsc

variable {d : ℕ}

lemma translate (f : Space d → ℂ) (c v : Space d) (r : ℝ) :
    (∫ x in ball c r, f (x + v)) = ∫ y in ball (c + v) r, f y := by
  have he : (fun x => x + v) ⁻¹' ball (c + v) r = ball c r := by
    ext x
    simp [mem_ball, dist_add_right]
  have hi := (measurePreserving_add_right volume v).setIntegral_preimage_emb
    (Homeomorph.addRight v).isClosedEmbedding.measurableEmbedding f (ball (c + v) r)
  rw [he] at hi
  exact hi

lemma scale (c t : Space d) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    volume.real (ball t (b * r)) = b ^ d * volume.real (ball c r) := by
  rw [Measure.addHaar_real_ball_center volume c r]
  simp only [measureReal_def, Measure.addHaar_ball_mul_of_pos volume t hb,
    ENNReal.toReal_mul, finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (by positivity : 0 ≤ b ^ d)]

-- A near sign reversal on a translated inner ball gives cancellation.
set_option maxHeartbeats 600000 in
lemma cancel (c : Space d) {r ε L : ℝ} (hr : 0 < r) (he : 0 < ε) (he' : ε < 1)
    (hl : 0 ≤ L) {v : Space d} (hv : ‖v‖ ≤ ε * r)
    {f : Space d → ℂ} (hc : ContinuousOn f (ball c r)) (hn : ∀ x, ‖f x‖ ≤ 1)
    (hf : ∀ x ∈ ball c r, x + v ∈ ball c r → ‖f x + f (x + v)‖ ≤ L * ε) :
    ‖∫ x in ball c r, f x‖ ≤ ((d : ℝ) + L) * ε * volume.real (ball c r) := by
  let a := (1 - ε) * r
  let V := volume.real (ball c r)
  have hV : 0 ≤ V := measureReal_nonneg
  have hsub : ball c a ⊆ ball c r := ball_subset_ball (by unfold a; nlinarith)
  have hshift : ball (c + v) a ⊆ ball c r := by
    intro x hx
    rw [mem_ball] at hx ⊢
    have hh := dist_triangle x (c + v) c
    rw [dist_eq_norm (c + v) c, add_sub_cancel_left] at hh
    unfold a at hx
    linarith
  have hs (x) (hx : x ∈ ball c a) : x + v ∈ ball c r :=
    hshift (by simpa only [mem_ball, dist_add_right] using hx)
  have hint : IntegrableOn f (ball c r) :=
    IntegrableOn.of_bound measure_ball_lt_top
      (hc.aestronglyMeasurable isOpen_ball.measurableSet) 1 (Filter.Eventually.of_forall hn)
  have hb (t) (ht : ball t a ⊆ ball c r) :
      ‖(∫ x in ball c r, f x) - ∫ x in ball t a, f x‖ ≤ (d : ℝ) * ε * V := by
    rw [← setIntegral_sdiff isOpen_ball.measurableSet hint ht]
    have hfin : volume (ball c r \ ball t a) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
    refine (norm_setIntegral_le_of_norm_le_const hfin (fun x _ => hn x)).trans ?_
    rw [one_mul, measureReal_sdiff ht isOpen_ball.measurableSet measure_ball_lt_top.ne]
    unfold a
    rw [scale c t (sub_pos.mpr he')]
    have hh : 1 - (d : ℝ) * ε ≤ (1 - ε) ^ d := by
      simpa only [mul_neg, sub_eq_add_neg] using one_add_mul_le_pow (by linarith : -2 ≤ -ε) d
    change V - _ * V ≤ _
    linarith [mul_le_mul_of_nonneg_right hh hV]
  have htv : ContinuousOn (fun x => f (x + v)) (ball c a) :=
    hc.comp (continuous_id.add continuous_const).continuousOn (fun _ hx => hs _ hx)
  have hint' : IntegrableOn (fun x => f (x + v)) (ball c a) :=
    IntegrableOn.of_bound measure_ball_lt_top
      (htv.aestronglyMeasurable isOpen_ball.measurableSet) 1
      (Filter.Eventually.of_forall fun x => hn _)
  have hsum : ‖(∫ x in ball c a, f x) + ∫ x in ball (c + v) a, f x‖ ≤ L * ε * V := by
    rw [← translate, ← integral_add (hint.mono_set hsub) hint']
    exact (norm_setIntegral_le_of_norm_le_const measure_ball_lt_top
      (fun x hx => hf x (hsub hx) (hs x hx))).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub measure_ball_lt_top.ne) (by positivity))
  let I := ∫ x in ball c r, f x
  let J := ∫ x in ball c a, f x
  let K := ∫ x in ball (c + v) a, f x
  have hi : ‖I + I‖ ≤ ‖I - J‖ + ‖I - K‖ + ‖J + K‖ := by
    rw [show I + I = I - J + (I - K) + (J + K) by abel]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [← two_mul, norm_mul, Complex.norm_two] at hi
  change ‖I‖ ≤ _ * ε * V
  change ‖J + K‖ ≤ _ at hsum
  have hc' : ‖I - J‖ ≤ (d : ℝ) * ε * V := hb c hsub
  have hv' : ‖I - K‖ ≤ (d : ℝ) * ε * V := hb (c + v) hshift
  linarith [show 0 ≤ L * ε * V by positivity]

end SparseOsc

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace ComplexConjugate

noncomputable section

namespace SparseGraph

variable {d : ℕ} {E : Space d → ℝ}

def ch (t : ℝ) : ℂ := Real.fourierChar t

lemma ch_cont : Continuous ch := by
  unfold ch
  simp only [Real.fourierChar_apply]
  fun_prop

lemma ch_norm (t : ℝ) : ‖ch t‖ = 1 := Circle.norm_coe _

lemma ch_add (s t : ℝ) : ch (s + t) = ch s * ch t := by
  simp only [ch, AddChar.map_add_eq_mul, Circle.coe_mul]

lemma ch_neg (t : ℝ) : ch (-t) = conj (ch t) := by
  simp only [ch, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma ch_lip (s t : ℝ) :
    ‖ch s - ch t‖ ≤ 2 * Real.pi * |s - t| := by
  unfold ch
  have he : (Real.fourierChar s : ℂ) =
      (Real.fourierChar (s - t) : ℂ) * (Real.fourierChar t : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_add_cancel]
  rw [he, ← sub_one_mul, norm_mul, Circle.norm_coe, mul_one, Real.fourierChar_apply,
    mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

lemma ch_half (s : ℝ) : ch (s + 1 / 2) = -ch s := by
  have hh : ch (1 / 2) = -1 := by
    unfold ch
    rw [Real.fourierChar_apply, show 2 * Real.pi * (1 / 2) = Real.pi by ring,
      Complex.exp_pi_mul_I]
  rw [ch_add, hh, mul_neg_one]

lemma Small.pt_cont (h : Small E) : ContinuousOn (pt E) (ball (0 : Space d) 2) := by
  let φ := fun u : Space d => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u
  have hc : ContinuousOn φ (ball (0 : Space d) 2) :=
    (show Continuous (fun u : Space d => (1 / 2 : ℝ) * ‖u‖ ^ 2) by
      fun_prop).continuousOn.add h.smooth.continuousOn
  exact EpsilonMass.graph_cont hc

def wave (E : Space d → ℝ) (w : Space (d + 1)) (u : Space d) : ℂ := ch ⟪w, pt E u⟫

lemma Small.wave_cont (h : Small E) (w : Space (d + 1)) :
    ContinuousOn (wave E w) (ball (0 : Space d) 2) :=
  ch_cont.comp_continuousOn ((continuousOn_const (c := w)).inner (𝕜 := ℝ) h.pt_cont)

lemma wave_norm (E : Space d → ℝ) (w : Space (d + 1)) (u : Space d) :
    ‖wave E w u‖ = 1 := ch_norm _

lemma wave_sub (E : Space d → ℝ) (w z : Space (d + 1)) (u : Space d) :
    wave E (z - w) u = conj (wave E w u) * wave E z u := by
  unfold wave
  rw [inner_sub_left, sub_eq_neg_add, ch_add, ch_neg]

lemma patch_sub {c : Space d} (hc : c ∈ U d) {ρ : ℝ} (hρ : 8 * ρ ≤ 1) :
    ball c (4 * ρ) ⊆ ball (0 : Space d) 2 := by
  intro u hu
  rw [U, mem_ball] at hc
  rw [mem_ball] at hu ⊢
  linarith [dist_triangle u c 0]

-- ε = R^(-2), ρ = η ε. Use a nonstationary point t anywhere in the input cell.
set_option maxHeartbeats 600000 in
lemma Small.osc (h : Small E) {c t : Space d} (hc : c ∈ U d) (ht : t ∈ U d)
    {η ε ρ : ℝ} (hη : 0 < η) (he : 0 < ε) (he' : ε < 1)
    (hρ : ρ = η * ε) (hr : 8 * ρ ≤ 1) (htc : t ∈ ball c (4 * ρ))
    {w : Space (d + 1)} (hw : 1 ≤ η * ‖w‖ * (ε * (4 * ρ)))
    (hg : η * ‖w‖ ≤ ‖grad E w t‖) :
    ‖∫ u in ball c (4 * ρ), wave E w u‖ ≤
      ((d : ℝ) + 16 * Real.pi) * ε * volume.real (ball c (4 * ρ)) := by
  have hr0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨v, hv, hflip⟩ := h.flip ht hη hr (by positivity) hw hg
  refine SparseOsc.cancel c (by positivity) he he' (by positivity) hv
    ((h.wave_cont w).mono (patch_sub hc hr)) (fun x => (wave_norm _ _ _).le) ?_
  have hs : ball c (4 * ρ) ⊆ ball t (8 * ρ) := by
    intro x hx
    rw [mem_ball, dist_comm] at htc
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle x c t]
  intro x hx hx'
  have hh := hflip x (hs hx) (hs hx')
  rw [hρ, show 8 * (η * ε) / η = 8 * ε by field_simp] at hh
  unfold wave
  rw [add_comm, ← sub_neg_eq_add, ← ch_half]
  refine (ch_lip _ _).trans ?_
  rw [← sub_sub]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by ring)

lemma Small.remove (h : Small E) (s : Finset (Space (d + 1))) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 2) :
    ∃ B : Set (Space d), MeasurableSet B ∧ B ⊆ U d ∧
      volume.real B ≤ (s.card : ℝ) ^ 2 * (η ^ d * volume.real (ball (0 : Space d) 16)) ∧
      ∀ t ∈ U d, t ∉ B → ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        η * ‖j - i‖ ≤ ‖grad E (j - i) t‖ := by
  classical
  have one (w : Space (d + 1)) :
      ∃ c : Space d, w ≠ 0 → ∀ t ∈ U d, ‖grad E w t‖ < η * ‖w‖ → t ∈ ball c (16 * η) := by
    by_cases hbad : ∃ t ∈ U d, ‖grad E w t‖ < η * ‖w‖
    · obtain ⟨x, hx, hbad⟩ := hbad
      exact ⟨x, fun hw t ht ht' => mem_ball.mpr
        (h.diameter (norm_pos_iff.mpr hw) hη' ht hx ht' hbad)⟩
    · exact ⟨0, fun _ t ht ht' => (hbad ⟨t, ht, ht'⟩).elim⟩
  choose c hc using one
  let W := fun z : Space (d + 1) × Space (d + 1) => U d ∩ ball (c (z.2 - z.1)) (16 * η)
  let P := s ×ˢ s
  refine ⟨⋃ z ∈ P, W z, ?_, ?_, ?_, ?_⟩
  · exact P.measurableSet_biUnion (fun _ _ =>
      isOpen_ball.measurableSet.inter isOpen_ball.measurableSet)
  · exact iUnion₂_subset fun _ _ => inter_subset_left
  · have hb (z) : volume.real (W z) ≤ η ^ d * volume.real (ball (0 : Space d) 16) := by
      refine (measureReal_mono (show W z ⊆ ball (c (z.2 - z.1)) (16 * η)
        from inter_subset_right) measure_ball_lt_top.ne).trans_eq ?_
      rw [mul_comm (16 : ℝ), SparseOsc.scale 0 _ hη]
    refine (measureReal_biUnion_finset_le P W).trans ((Finset.sum_le_sum
      (fun z _ => hb z)).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, sq]
  · intro t ht hout i hi j hj hne
    by_contra! hbad
    exact hout (mem_iUnion₂.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩,
      ht, hc (j - i) (sub_ne_zero.mpr hne.symm) t ht hbad⟩)

def patchFactor (d : ℕ) : ℝ := ((d : ℝ) + 16 * Real.pi + 1) * 4 ^ d

-- The bound is independent of R and the number of centers.
set_option maxHeartbeats 600000 in
lemma Small.coeff (h : Small E) (s : Finset (Space (d + 1)))
    {η ε ρ : ℝ} (hη : 0 < η) (he : 0 < ε) (he' : ε < 1)
    (hρ : ρ = η * ε) (hr : 8 * ρ ≤ 1) (hs : (s.card : ℝ) ^ 2 * ε ≤ 1)
    (hw : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ η * ‖j - i‖ * (ε * (4 * ρ)))
    {c : Space d} (hc : c ∈ U d) {F : Set (Space d)} (hf : MeasurableSet F)
    (hu : F ⊆ U d) (hb : F ⊆ ball c (4 * ρ))
    (hgood : ∀ t ∈ F, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → η * ‖j - i‖ ≤ ‖grad E (j - i) t‖)
    {g : Space d → ℂ} (hg : Measurable g) (hg1 : ∀ u ∈ F, ‖g u‖ ≤ 1) :
    ∑ i ∈ s, ‖(∫ u in F, conj (wave E i u) * g u) /
      (volume.real (ball (0 : Space d) ρ) : ℂ)‖ ^ 2 ≤ 2 * patchFactor d ^ 2 := by
  rcases F.eq_empty_or_nonempty with h0 | ⟨t, ht⟩
  · simp [h0] <;> positivity
  have hr0 : 0 < ρ := by rw [hρ]; positivity
  let V := volume.real (ball (0 : Space d) ρ)
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ hr0).ne' measure_ball_lt_top.ne
  let L := (d : ℝ) + 16 * Real.pi
  have hL : 0 ≤ L := by unfold L; positivity
  let Q := ball c (4 * ρ)
  let W := volume.real Q
  have hW : 0 ≤ W := measureReal_nonneg
  have hδ : 0 ≤ L * ε * W := by positivity
  have hmax : W ≤ (L + 1) * W := le_mul_of_one_le_left hW (by linarith)
  have hsmall : (s.card : ℝ) ^ 2 * (L * ε * W) ≤ (L + 1) * W := by
    calc
      _ = ((s.card : ℝ) ^ 2 * ε) * (L * W) := by ring
      _ ≤ 1 * (L * W) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ _ := by linarith
  have hm (i) : AEStronglyMeasurable (wave E i) (volume.restrict Q) :=
    ((h.wave_cont i).mono (patch_sub hc hr)).aestronglyMeasurable isOpen_ball.measurableSet
  have ho (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hne : i ≠ j) :
      ‖∫ u in Q, conj (wave E i u) * wave E j u‖ ≤ L * ε * W := by
    simp_rw [← wave_sub]
    exact h.osc hc (hu ht) hη he he' hρ hr (hb ht) (hw i hi j hj hne)
      (hgood t ht i hi j hj hne)
  have hh := SparseBessel.patch (μ := volume) measure_ball_lt_top hf hb s (wave E) hm
    (wave_norm E) hg hg1 hδ hmax hsmall ho
  have hscale : W = 4 ^ d * V := SparseOsc.scale 0 c (by norm_num : (0 : ℝ) < 4) ρ
  have heq : (L + 1) * W = patchFactor d * V := by rw [hscale, ← mul_assoc] <;> rfl
  rw [heq, mul_pow, ← mul_assoc] at hh
  simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, div_pow]
  rw [← Finset.sum_div]
  exact (div_le_iff₀ (by positivity : 0 < V ^ 2)).mpr hh

end SparseGraph
end

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace ComplexConjugate

noncomputable section
namespace SparseGraph

variable {d n : ℕ} {E : Space d → ℝ}

def K (E : Space d → ℝ) (x : Space (d + 1)) (u : Space d) : ℂ := ch (-⟪x, pt E u⟫)

def extn (E : Space d → ℝ) (g : Space d → ℂ) (x : Space (d + 1)) :=
  ∫ u in U d, K E x u * g u

lemma K_norm (E : Space d → ℝ) (x : Space (d + 1)) (u : Space d) :
    ‖K E x u‖ = 1 := ch_norm _

lemma K_add (E : Space d → ℝ) (x y : Space (d + 1)) (u : Space d) :
    K E (x + y) u = K E x u * conj (wave E y u) := by
  unfold K wave
  rw [inner_add_left, neg_add, ch_add, ch_neg ⟪y, pt E u⟫]

lemma Small.kcont (h : Small E) (x : Space (d + 1)) : ContinuousOn (K E x) (U d) :=
  ch_cont.comp_continuousOn (((continuousOn_const (c := x)).inner (𝕜 := ℝ)
    (h.pt_cont.mono (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 2)))).neg)

lemma Small.oscK (h : Small E) {t : Space d} (ht : t ∈ U d)
    {ρ R : ℝ} (hρ : 0 < ρ) (hr : 8 * ρ ≤ 1) {x : Space (d + 1)} (hx : ‖x‖ ≤ R)
    {u : Space d} (hu : u ∈ ball t (4 * ρ)) :
    ‖K E x u - K E x t‖ ≤ 32 * Real.pi * R * ρ := by
  have hh : ‖horiz x‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [split_norm x]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hg : ‖grad E x t‖ ≤ 2 * R := by
    unfold grad
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [last_le x, mul_le_of_le_one_right (abs_nonneg (last x)) (h.slope_bound ht)]
  have he := h.linearize x ht (by linarith : 4 * ρ ≤ 1) (mem_ball_self (by positivity)) hu
  have hb : |⟪x, pt E u⟫ - ⟪x, pt E t⟫| ≤ 16 * R * ρ := by
    have ha := abs_real_inner_le_norm (grad E x t) (u - t)
    have hR : 0 ≤ R := (norm_nonneg _).trans hx
    rw [mem_ball, dist_eq_norm] at hu
    have hh' : 2 * (4 * ρ) * ‖u - t‖ ≤ 2 * (4 * ρ) :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    have hc := he.trans (mul_le_mul hx hh' (by positivity) hR)
    have hd := ha.trans (mul_le_mul hg hu.le (norm_nonneg _) (by positivity))
    rw [abs_le] at hc hd ⊢
    constructor <;> linarith
  refine (ch_lip _ _).trans ?_
  rw [neg_sub_neg, abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by ring)

def model (E : Space d → ℝ) (t : Fin n → Space d) (ρ : ℝ) :
    (Fin n → ℂ) →ₗ[ℂ] Space (d + 1) → ℂ where
  toFun a x := ∑ i, (∫ u in ball (t i) ρ, K E x u) * a i
  map_add' a b := by
    funext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    funext x
    simp [Finset.mul_sum, mul_left_comm]

def dataMap (t : Fin n → Space d) (ρ : ℝ) (a : Fin n → ℂ) (u : Space d) :=
  ∑ i, (ball (t i) ρ).indicator (fun _ => a i) u

lemma data_meas (t : Fin n → Space d) (ρ : ℝ) (a : Fin n → ℂ) :
    Measurable (dataMap t ρ a) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator isOpen_ball.measurableSet

lemma data_small {t : Fin n → Space d} {ρ : ℝ}
    (hd : ∀ i j, i ≠ j → Disjoint (ball (t i) ρ) (ball (t j) ρ))
    {a : Fin n → ℂ} {M : ℝ} (hm : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) (u : Space d) :
    ‖dataMap t ρ a u‖ ≤ M := by
  classical
  unfold dataMap
  by_cases hu : ∃ i, u ∈ ball (t i) ρ
  · obtain ⟨i, hi⟩ := hu
    rw [Finset.sum_eq_single i, indicator_of_mem hi]
    · exact ha i
    · intro j _ hji
      exact indicator_of_notMem (fun hj => Set.disjoint_left.mp (hd j i hji) hj hi) _
    · simp
  · push Not at hu
    simp [hu, hm]

lemma Small.model_eq (h : Small E) {t : Fin n → Space d} {ρ : ℝ}
    (ht : ∀ i, ball (t i) ρ ⊆ U d) (a : Fin n → ℂ) :
    model E t ρ a = extn E (dataMap t ρ a) := by
  funext x
  let f := fun i : Fin n => fun u => (ball (t i) ρ).indicator (fun v => K E x v * a i) u
  have hf (i) : IntegrableOn (f i) (U d) := by
    have hc : ContinuousOn (fun v => K E x v * a i) (ball (t i) ρ) :=
      ((h.kcont x).mono (ht i)).mul continuousOn_const
    have hi : IntegrableOn (fun v => K E x v * a i) (ball (t i) ρ) := by
      refine IntegrableOn.of_bound measure_ball_lt_top
        (hc.aestronglyMeasurable isOpen_ball.measurableSet) ‖a i‖ ?_
      exact Filter.Eventually.of_forall fun u => by rw [norm_mul, K_norm, one_mul]
    exact (hi.integrable_indicator isOpen_ball.measurableSet).integrableOn
  have eq (u) : K E x u * dataMap t ρ a u = ∑ i, f i u := by
    unfold dataMap
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : u ∈ ball (t i) ρ <;> simp [f, hx]
  unfold extn
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  change (∑ i, (∫ u in ball (t i) ρ, K E x u) * a i) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [setIntegral_indicator isOpen_ball.measurableSet, inter_eq_self_of_subset_right (ht i),
    integral_mul_const]

lemma Small.model_meas (h : Small E) {t : Fin n → Space d} {ρ : ℝ}
    (ht : ∀ i, ball (t i) ρ ⊆ U d) (a : Fin n → ℂ) : Measurable (model E t ρ a) := by
  have hi (i) : Continuous (fun x => ∫ u in ball (t i) ρ, K E x u) := by
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun x => ((h.kcont x).mono (ht i)).aestronglyMeasurable isOpen_ball.measurableSet)
      (fun x => Filter.Eventually.of_forall fun u => (K_norm E x u).le)
      (integrableOn_const measure_ball_lt_top.ne) ?_
    exact Filter.Eventually.of_forall fun u => ch_cont.comp
      (continuous_id.inner (𝕜 := ℝ) (continuous_const (y := pt E u))).neg
  exact (continuous_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => (hi i).mul (continuous_const (y := a i))).measurable

lemma Small.mean_error (h : Small E) {t : Space d} (ht : t ∈ U d)
    {ρ R : ℝ} (hρ : 0 < ρ) (hr : 8 * ρ ≤ 1) (ht' : ball t ρ ⊆ U d)
    {x : Space (d + 1)} (hx : ‖x‖ ≤ R) {u : Space d} (hu : u ∈ ball t (4 * ρ)) :
    ‖K E x u - (∫ v in ball t ρ, K E x v) / (volume.real (ball (0 : Space d) ρ) : ℂ)‖ ≤
      64 * Real.pi * R * ρ := by
  let V := volume.real (ball (0 : Space d) ρ)
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ hρ).ne' measure_ball_lt_top.ne
  have hc : volume.real (ball t ρ) = V := Measure.addHaar_real_ball_center _ _ _
  have hi : IntegrableOn (K E x) (ball t ρ) :=
    IntegrableOn.of_bound measure_ball_lt_top
      (((h.kcont x).mono ht').aestronglyMeasurable isOpen_ball.measurableSet)
      1 (Filter.Eventually.of_forall fun v => (K_norm E x v).le)
  have he : K E x u - (∫ v in ball t ρ, K E x v) / (V : ℂ) =
      (∫ v in ball t ρ, K E x u - K E x v) / (V : ℂ) := by
    have hu' : IntegrableOn (fun _ => K E x u) (ball t ρ) := integrableOn_const measure_ball_lt_top.ne
    rw [integral_sub hu' hi, setIntegral_const, hc, Complex.real_smul]
    field_simp [Complex.ofReal_ne_zero.mpr hv.ne']
  rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hv.le, div_le_iff₀ hv]
  rw [← hc]
  refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun v hv' => ?_
  have h₁ := h.oscK ht hρ hr hx hu
  have h₂ := h.oscK ht hρ hr hx (ball_subset_ball (by linarith : ρ ≤ 4 * ρ) hv')
  have hh := dist_triangle (K E x u) (K E x t) (K E x v)
  rw [dist_comm (K E x t) (K E x v)] at hh
  simp only [dist_eq_norm] at hh
  linarith

lemma Small.ext_int (h : Small E) {g : Space d → ℂ} (hg : Measurable g)
    (hg1 : ∀ u ∈ U d, ‖g u‖ ≤ 1) (x : Space (d + 1)) :
    IntegrableOn (fun u => K E x u * g u) (U d) := by
  have hm : MeasurableSet (U d) := isOpen_ball.measurableSet
  refine IntegrableOn.of_bound measure_ball_lt_top
    (((h.kcont x).aestronglyMeasurable hm).mul hg.aestronglyMeasurable) 1 ?_
  filter_upwards [ae_restrict_mem hm] with u hu
  rw [norm_mul, K_norm, one_mul]
  exact hg1 u hu

def cellCoeff (E : Space d → ℝ) (g : Space d → ℂ) (F : Fin n → Set (Space d)) (ρ : ℝ)
    (y : Space (d + 1)) (i : Fin n) :=
  (∫ u in F i, conj (wave E y u) * g u) / (volume.real (ball (0 : Space d) ρ) : ℂ)

set_option maxHeartbeats 600000 in
lemma Small.approx (h : Small E) {g : Space d → ℂ} (hg : Measurable g)
    (hg1 : ∀ u ∈ U d, ‖g u‖ ≤ 1) {ρ R : ℝ} (hρ : 0 < ρ) (hr : 8 * ρ ≤ 1)
    {t : Fin n → Space d} (ht : ∀ i, ball (t i) ρ ⊆ U d)
    {F : Fin n → Set (Space d)} (hf : ∀ i, MeasurableSet (F i))
    (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hb : ∀ i, F i ⊆ ball (t i) (4 * ρ))
    {B : Set (Space d)} (hm : MeasurableSet B) (hbu : B ⊆ U d) (hu : (⋃ i, F i) = U d \ B)
    {x : Space (d + 1)} (hx : ‖x‖ ≤ R) (y : Space (d + 1)) :
    ‖extn E g (x + y) - model E t ρ (cellCoeff E g F ρ y) x‖ ≤
      volume.real B + 64 * Real.pi * R * ρ * volume.real (U d) := by
  let H := fun u => K E (x + y) u * g u
  have hi : IntegrableOn H (U d) := h.ext_int hg hg1 _
  have hfu (i) : F i ⊆ U d := (subset_iUnion F i).trans (by rw [hu]; exact sdiff_subset)
  have hfin (i) : volume (F i) < ⊤ := (measure_mono (hfu i)).trans_lt measure_ball_lt_top
  have hbad : ‖(∫ u in U d, H u) - ∫ u in (⋃ i, F i), H u‖ ≤ volume.real B := by
    rw [hu, setIntegral_sdiff hm hi hbu, sub_sub_cancel]
    refine (norm_setIntegral_le_of_norm_le_const
      ((measure_mono hbu).trans_lt measure_ball_lt_top) (C := 1) ?_).trans_eq (one_mul _)
    intro u hu'
    unfold H
    rw [norm_mul, K_norm, one_mul]
    exact hg1 u (hbu hu')
  let A := fun i => ∫ u in ball (t i) ρ, K E x u
  let V := (volume.real (ball (0 : Space d) ρ) : ℂ)
  let Z := cellCoeff E g F ρ y
  let C := 64 * Real.pi * R * ρ
  have he (i) : ‖(∫ u in F i, H u) - A i * Z i‖ ≤ C * volume.real (F i) := by
    have hz : A i * Z i = ∫ u in F i, A i / V * (K E y u * g u) := by
      unfold Z cellCoeff K wave V
      simp_rw [ch_neg]
      rw [integral_const_mul]
      ring
    rw [hz, ← integral_sub (hi.mono_set (hfu i))
      (Integrable.const_mul ((h.ext_int hg hg1 y).mono_set (hfu i)) _)]
    refine norm_setIntegral_le_of_norm_le_const (hfin i) fun u hu' => ?_
    have heq : H u - A i / V * (K E y u * g u) =
        (K E x u - A i / V) * (K E y u * g u) := by
      unfold H
      rw [K_add]
      unfold K wave
      simp_rw [ch_neg]
      ring
    rw [heq, norm_mul, norm_mul, K_norm, one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg1 _ (hfu i hu'))).trans
      (h.mean_error (ht i (mem_ball_self hρ)) hρ hr (ht i) hx (hb i hu'))
  let W := ⋃ i, F i
  have hs : W ⊆ U d := iUnion_subset hfu
  have he' : ‖(∫ u in W, H u) - ∑ i, A i * Z i‖ ≤ C * volume.real (U d) := by
    unfold W
    rw [integral_iUnion_fintype hf (fun {i j} hij => hd i j hij)
      (fun i => hi.mono_set (hfu i)), ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => he i)).trans ?_)
    rw [← Finset.mul_sum, ← measureReal_iUnion_fintype (fun {i j} hij => hd i j hij)
      hf (fun i => (hfin i).ne)]
    have hR : 0 ≤ R := (norm_nonneg _).trans hx
    exact mul_le_mul_of_nonneg_left (measureReal_mono hs measure_ball_lt_top.ne)
      (by unfold C; positivity)
  change ‖(∫ u in U d, H u) - ∑ i, A i * Z i‖ ≤ _
  rw [show (∫ u in U d, H u) - ∑ i, A i * Z i =
      ((∫ u in U d, H u) - ∫ u in W, H u) + ((∫ u in W, H u) - ∑ i, A i * Z i) by abel]
  exact (norm_add_le _ _).trans (add_le_add hbad he')

end SparseGraph
end

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace ComplexConjugate

noncomputable section
namespace SparseGraph

variable {d n : ℕ} {E : Space d → ℝ}

def cost (d : ℕ) : ℝ :=
  volume.real (ball (0 : Space d) 16) + 64 * Real.pi * volume.real (U d)

def power (d : ℕ) := (d + 4) * 2 + 4

-- Choose the same exponents for all requested local losses.
set_option maxHeartbeats 800000 in
lemma Small.approx_all (h : Small E) (hd : 2 ≤ d) {g : Space d → ℂ}
    (hg : Measurable g) (hg1 : ∀ u ∈ U d, ‖g u‖ ≤ 1) {R : ℝ} (hR : 2 ≤ R)
    (s : Finset (Space (d + 1))) (hs : (s.card : ℝ) ≤ R)
    (hsep : (↑s : Set (Space (d + 1))).Pairwise (fun i j => R ^ power d ≤ dist i j)) :
    ∃ n : ℕ, ∃ t : Fin n → Space d, ∃ ρ : ℝ, ∃ z : Space (d + 1) → Fin n → ℂ,
      (∀ i, ball (t i) ρ ⊆ U d) ∧
      (∀ i j, i ≠ j → Disjoint (ball (t i) ρ) (ball (t j) ρ)) ∧
      (∀ i, ∑ y ∈ s, ‖z y i‖ ^ 2 ≤ 2 * patchFactor d ^ 2) ∧
      ∀ y, ∀ x ∈ ball (0 : Space (d + 1)) R,
        ‖extn E g (x + y) - model E t ρ (z y) x‖ ≤ cost d / R ^ (d + 2) := by
  classical
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  let η := (R ^ (d + 4))⁻¹
  let ε := (R ^ 2)⁻¹
  let ρ := η * ε
  have hη : 0 < η := by unfold η; positivity
  have he : 0 < ε := by unfold ε; positivity
  have hρ : 0 < ρ := mul_pos hη he
  have hη' : η ≤ 1 / 2 := by
    unfold η
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hR.trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hR1 (by omega : 1 ≤ d + 4)))
  have he4 : ε ≤ 1 / 4 := by
    unfold ε
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have he' : ε < 1 := by linarith
  have hr : 8 * ρ ≤ 1 := by
    unfold ρ
    nlinarith [mul_le_mul hη' he4 he.le (by norm_num)]
  have hs' : (s.card : ℝ) ^ 2 * ε ≤ 1 := by
    unfold ε
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ (by positivity) hs _
  have hw (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hne : i ≠ j) :
      1 ≤ η * ‖j - i‖ * (ε * (4 * ρ)) := by
    have hh : R ^ power d ≤ dist j i := hsep hj hi hne.symm
    rw [dist_eq_norm] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh hη.le) (by positivity : 0 ≤ ε * (4 * ρ)))
    unfold ρ η ε power
    rw [pow_add R ((d + 4) * 2), pow_mul]
    field_simp
    norm_num
  obtain ⟨B, hm, hbu, hvol, hgood⟩ := h.remove s hη hη'
  obtain ⟨n, t, F, hf, hfd, hfu, hfb, ht, htd⟩ :=
    SparseCells.cells (d := d) hρ (by linarith)
  let G := fun i => F i \ B
  have hg' (i) : MeasurableSet (G i) := (hf i).diff hm
  have hgU (i) : G i ⊆ U d := sdiff_subset.trans ((subset_iUnion F i).trans hfu.subset)
  have hgb (i) : G i ⊆ ball (t i) (4 * ρ) := sdiff_subset.trans (hfb i)
  have hgd (i j) (hij : i ≠ j) : Disjoint (G i) (G j) :=
    (hfd i j hij).mono sdiff_subset sdiff_subset
  have hu : (⋃ i, G i) = U d \ B := by
    unfold G
    rw [← iUnion_sdiff, hfu]
  refine ⟨n, t, ρ, cellCoeff E g G ρ, ht, htd, ?_, ?_⟩
  · intro i
    exact h.coeff s hη he he' rfl hr hs' hw (ht i (mem_ball_self hρ)) (hg' i)
      (hgU i) (hgb i) (fun u hu => hgood u (hgU i hu) hu.2) hg (fun u hu => hg1 u (hgU i hu))
  · intro y x hx
    rw [mem_ball, dist_zero_right] at hx
    refine (h.approx hg hg1 hρ hr ht hg' hgd hgb hm hbu hu hx.le y).trans ?_
    have hηd : η ^ d ≤ η := by
      simpa only [pow_one] using pow_le_pow_of_le_one hη.le (by linarith : η ≤ 1)
        (by omega : 1 ≤ d)
    have hvol' : volume.real B ≤ R ^ 2 * η * volume.real (ball (0 : Space d) 16) := by
      rw [mul_assoc]
      exact hvol.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hs 2)
        (mul_le_mul_of_nonneg_right hηd measureReal_nonneg)
        (mul_nonneg (by positivity) measureReal_nonneg) (sq_nonneg _))
    have hr' : R * ρ ≤ R ^ 2 * η := by
      exact mul_le_mul (by nlinarith) (mul_le_of_le_one_right hη.le he'.le) hρ.le (by positivity)
    have hx' : R ^ 2 * η = 1 / R ^ (d + 2) := by
      unfold η
      rw [show d + 4 = d + 2 + 2 by omega, pow_add R (d + 2)]
      field_simp
    calc
      _ ≤ R ^ 2 * η * volume.real (ball (0 : Space d) 16) +
          64 * Real.pi * (R ^ 2 * η) * volume.real (U d) := by
        rw [mul_assoc (64 * Real.pi) R ρ]
        exact add_le_add hvol' (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hr' (by positivity)) measureReal_nonneg)
      _ = _ := by rw [hx']; unfold cost; ring

def errorMass (d : ℕ) (p : ℝ) :=
  ENNReal.ofReal (cost d ^ p) * volume (ball (0 : Space (d + 1)) 1)

lemma cost_nonneg (d : ℕ) : 0 ≤ cost d :=
  add_nonneg measureReal_nonneg (mul_nonneg (by positivity) measureReal_nonneg)

lemma error_sum {p R : ℝ} (hp : 2 ≤ p) (hR : 2 ≤ R)
    (s : Finset (Space (d + 1))) (hs : (s.card : ℝ) ≤ R) :
    (s.card : ℝ≥0∞) * (ENNReal.ofReal (cost d / R ^ (d + 2)) ^ p *
      volume (ball (0 : Space (d + 1)) R)) ≤ errorMass d p := by
  have hc := cost_nonneg d
  have hR0 : 0 < R := by linarith
  have hx : 0 < (R ^ (d + 2))⁻¹ := by positivity
  have hx' : (R ^ (d + 2))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have he : (cost d / R ^ (d + 2)) ^ p ≤ cost d ^ p * (R ^ (d + 2))⁻¹ := by
    rw [div_eq_mul_inv, Real.mul_rpow hc hx.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx'
      (by linarith : 1 ≤ p)
  unfold errorMass
  rw [Measure.addHaar_ball_of_pos volume _ hR0, finrank_euclideanSpace_fin,
    ← mul_assoc, ← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ R * (cost d ^ p * (R ^ (d + 2))⁻¹) * R ^ (d + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hs he (by positivity) hR0.le) (by positivity)
    _ = _ := by rw [pow_succ R (d + 1)]; field_simp

lemma shift_mass (w : Space (d + 1) → ℝ≥0∞) (y : Space (d + 1)) (R : ℝ) :
    (∫⁻ x in ball y R, w x) = ∫⁻ x in ball 0 R, w (x + y) := by
  have hi := (measurePreserving_add_right volume y).setLIntegral_comp_preimage_emb
    (Homeomorph.addRight y).isClosedEmbedding.measurableEmbedding w (ball y R)
  have he : (fun x => x + y) ⁻¹' ball y R = ball 0 R := by
    ext x
    simp [mem_ball, dist_eq_norm]
  rw [he] at hi
  exact hi.symm

def cP (p : ℝ) := (2 : ℝ≥0∞) ^ (p - 1)

lemma cost_transfer {p : ℝ} (hp : 2 ≤ p) {R : ℝ} (hR : 2 ≤ R)
    (s : Finset (Space (d + 1))) (hs : (s.card : ℝ) ≤ R)
    (hsep : (↑s : Set (Space (d + 1))).Pairwise (fun i j => R ^ power d ≤ dist i j))
    (f : Space (d + 1) → ℂ) (P : Space (d + 1) → Space (d + 1) → ℂ)
    (hm : ∀ y, Measurable (P y))
    (ha : ∀ y, ∀ x ∈ ball (0 : Space (d + 1)) R, ‖f (x + y) - P y x‖ ≤ cost d / R ^ (d + 2))
    {A : ℝ≥0∞}
    (hv : (∑ y ∈ s, ∫⁻ x in ball (0 : Space (d + 1)) R, ‖P y x‖ₑ ^ p) ≤ A) :
    (∫⁻ x in (⋃ y ∈ s, ball y R), ‖f x‖ₑ ^ p) ≤ cP p * (A + errorMass d p) := by
  have hR0 : 0 < R := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hd : (↑s : Set (Space (d + 1))).PairwiseDisjoint (fun y => ball y R) := by
    intro i hi j hj hne
    refine ball_disjoint_ball (le_trans ?_ (hsep hi hj hne))
    exact (show R + R ≤ R ^ 2 by nlinarith).trans
      (pow_le_pow_right₀ (by linarith) (by unfold power; omega))
  let C := ENNReal.ofReal (cost d / R ^ (d + 2)) ^ p
  let V := ball (0 : Space (d + 1)) R
  have ht (y) :
      (∫⁻ x in ball y R, ‖f x‖ₑ ^ p) ≤
        cP p * ((∫⁻ x in V, ‖P y x‖ₑ ^ p) + C * volume V) := by
    rw [shift_mass (fun x => ‖f x‖ₑ ^ p) y R]
    calc
      _ ≤ ∫⁻ x in V, cP p * (‖P y x‖ₑ ^ p + C) := by
        refine setLIntegral_mono' isOpen_ball.measurableSet fun x hx => ?_
        have hh : ‖f (x + y)‖ₑ ≤ ‖P y x‖ₑ + ENNReal.ofReal (cost d / R ^ (d + 2)) := by
          have hc := cost_nonneg d
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          linarith [norm_sub_norm_le (f (x + y)) (P y x), ha y x hx]
        exact (ENNReal.rpow_le_rpow hh hp0).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith))
      _ = _ := by
        rw [lintegral_const_mul' (cP p) _ (ENNReal.rpow_ne_top_of_nonneg
          (by linarith : 0 ≤ p - 1) (by finiteness)),
          lintegral_add_left ((hm y).enorm.pow_const p), setLIntegral_const]
  rw [lintegral_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)]
  refine (Finset.sum_le_sum (fun y _ => ht y)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_right (add_le_add hv (error_sum hp hR s hs)) _

def inputSize (d : ℕ) := Real.exp (2 * patchFactor d ^ 2)

lemma Local_scaled {p : ℝ≥0∞} (hp : 0 < p.toReal) {R C σ : ℝ} (hR : 2 ≤ R)
    (hc : 0 < C) (hlocal : ∀ a : Space d → ℂ, Measurable a → (∀ u ∈ U d, ‖a u‖ ≤ 1) →
      eLpNorm (extn E a) p (volume.restrict (ball 0 R)) ≤
        ENNReal.ofReal (C * R ^ (σ / p.toReal)))
    (f : Space d → ℂ) (hf : Measurable f) (hf1 : ∀ u ∈ U d, ‖f u‖ ≤ inputSize d) :
    (∫⁻ x in ball (0 : Space (d + 1)) R, ‖extn E f x‖ₑ ^ p.toReal) ≤
      ENNReal.ofReal ((inputSize d * C) ^ p.toReal) * ENNReal.ofReal (R ^ σ) := by
  let M := inputSize d
  have hm : 0 < M := Real.exp_pos _
  have hR0 : 0 < R := by linarith
  let a := fun u => f u / (M : ℂ)
  have ha (u) (hu : u ∈ U d) : ‖a u‖ ≤ 1 := by
    unfold a
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le, div_le_iff₀ hm, one_mul]
    exact hf1 u hu
  have he : extn E f = (M : ℂ) • extn E a := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul]
    unfold extn
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    unfold a
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne']
  have hnorm : eLpNorm (extn E f) p (volume.restrict (ball 0 R)) ≤
      ENNReal.ofReal (M * C * R ^ (σ / p.toReal)) := by
    rw [he, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hm.le,
      mul_assoc, ENNReal.ofReal_mul hm.le]
    exact mul_le_mul_right (hlocal a (hf.div_const _) ha) _
  have hp0 : p ≠ 0 := by intro hh; simp [hh] at hp
  have hpt : p ≠ ⊤ := by intro hh; simp [hh] at hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt, one_div,
    ENNReal.rpow_inv_le_iff hp, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR0.le,
    div_mul_cancel₀ _ hp.ne', ENNReal.ofReal_mul (by positivity)] at hnorm
  exact hnorm

def sparseCost (d : ℕ) (p C : ℝ) : ℝ≥0∞ :=
  let A := ENNReal.ofReal ((inputSize d * C) ^ p)
  cP p * (cP p * (A + A) + errorMass d p)

lemma sparseCost_fin (d : ℕ) {p : ℝ} (hp : 2 ≤ p) (C : ℝ) : sparseCost d p C ≠ ⊤ := by
  have hc : cP p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by finiteness)
  have he : errorMass d p ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  unfold sparseCost
  exact ENNReal.mul_ne_top hc (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hc (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩), he⟩)

set_option maxHeartbeats 600000 in
lemma Small.sparse (h : Small E) (hd : 2 ≤ d) {p : ℝ≥0∞} (hp : 2 ≤ p.toReal)
    {R C σ : ℝ} (hR : 2 ≤ R) (hc : 0 < C) (hσ : 0 ≤ σ)
    (hlocal : ∀ a : Space d → ℂ, Measurable a → (∀ u ∈ U d, ‖a u‖ ≤ 1) →
      eLpNorm (extn E a) p (volume.restrict (ball 0 R)) ≤
        ENNReal.ofReal (C * R ^ (σ / p.toReal)))
    {g : Space d → ℂ} (hg : Measurable g) (hg1 : ∀ u ∈ U d, ‖g u‖ ≤ 1)
    (s : Finset (Space (d + 1))) (hs : (s.card : ℝ) ≤ R)
    (hsep : (↑s : Set (Space (d + 1))).Pairwise (fun i j => R ^ power d ≤ dist i j)) :
    (∫⁻ x in (⋃ y ∈ s, ball y R), ‖extn E g x‖ₑ ^ p.toReal) ≤
      sparseCost d p.toReal C * ENNReal.ofReal (R ^ σ) := by
  obtain ⟨n, t, ρ, z, ht, htd, hz, ha⟩ := h.approx_all hd hg hg1 hR s hs hsep
  let A := ENNReal.ofReal ((inputSize d * C) ^ p.toReal)
  let L := ENNReal.ofReal (R ^ σ)
  have hv := SparseSigns.vector_bound (volume.restrict (ball (0 : Space (d + 1)) R)) hp
    (model E t ρ) (h.model_meas ht) (A := A * L) (D := 2 * patchFactor d ^ 2)
    (fun a hbound => by
      rw [h.model_eq ht]
      exact Local_scaled (by linarith : 0 < p.toReal) hR hc hlocal _ (data_meas _ _ _)
        (fun u _ => data_small htd (Real.exp_pos _).le hbound u)) s z hz
  refine (cost_transfer hp hR s hs hsep (extn E g) (fun y => model E t ρ (z y))
    (fun y => h.model_meas ht _) ha hv).trans ?_
  have hL : 1 ≤ L := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith) hσ)
  change cP p.toReal * (cP p.toReal * (A * L + A * L) + errorMass d p.toReal) ≤
    cP p.toReal * (cP p.toReal * (A + A) + errorMass d p.toReal) * L
  rw [mul_assoc (cP p.toReal) _ L, add_mul, mul_assoc (cP p.toReal) (A + A), add_mul]
  exact mul_le_mul_right (add_le_add le_rfl (le_mul_of_one_le_right zero_le hL)) _

set_option maxHeartbeats 600000 in
theorem sparse_input : EpsilonCover.H1 := by
  intro d hd p q hp hpq _ N hlocal
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h2 : (2 : ℝ≥0∞) ≤ p := by
    refine le_trans ?_ hp.le
    rw [ENNReal.le_div_iff_mul_le (.inl hd0) (.inl (by finiteness))]
    exact mul_le_mul_right (le_add_of_nonneg_right zero_le) _
  have hp' : 2 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono (hpq.trans_le le_top).ne h2
  have hp0 : 0 < p.toReal := by linarith
  refine ⟨N, power d, by unfold power; omega, ?_⟩
  intro j hj
  have hj0 : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  obtain ⟨C, hc, hbound⟩ := hlocal ((j : ℝ)⁻¹ / p.toReal) (by positivity)
  refine ⟨sparseCost d p.toReal C, sparseCost_fin d hp' C, ?_⟩
  intro E hE he0 he1 he2 hess hjet g hg hg1 R hR s hs hsep
  have h : Small E := ⟨hE, he1, hess⟩
  exact h.sparse hd hp' hR hc (show 0 ≤ (j : ℝ)⁻¹ by positivity)
    (hbound E hE he0 he1 he2 hess hjet R (by linarith)) hg hg1 s hs hsep

end SparseGraph
end

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 :=
  EpsilonCover.main SparseGraph.sparse_input EpsilonMass.upgrade
