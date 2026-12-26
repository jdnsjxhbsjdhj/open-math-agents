import OMAReductions.R_mo_506044_R3_H1_R1
import Mathlib

/-!
# Attainment for two-class pair weights

Step mo-506044.R3.H1.R1.H2. Credit: @istamenkovic.
Source: https://mathoverflow.net/questions/506044

Compactify each family by allowing all three pair weights to vary. A maximizer
with a nonzero inside or outside coefficient rescales into the required family.
For a cross-only maximizer, stationarity in the constant direction forces its
nonnegative scores to be constant on their support. A single crossing pair has
smaller support and at least as large a moment ratio. A finite maximum over
vertex subsets completes the attainment argument.
-/

noncomputable section
open Finset OMA.S_mo_506044
namespace PairAttainment
variable {ι : Type*} [Fintype ι] {v k : ℕ}

def M (f : ι → ℝ) (p : ℕ) : ℝ := ∑ i, f i ^ p

def ratio (f : ι → ℝ) : ℝ := M f 4 / M f 2 ^ 2

theorem M_smul (f : ι → ℝ) (c : ℝ) (p : ℕ) : M (c • f) p = c ^ p * M f p := by
  simp [M, mul_pow, mul_sum]

theorem sq_le_M (x : ι → ℝ) (i : ι) : x i ^ 2 ≤ M x 2 :=
  single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e23041919ee/reductions/mo-506044.R1.lean (via LTS Wiki)
/-- The homogeneous fourth-moment bound is attained on the unit sphere.
Testing the extremum along the constant direction gives the cubic identity. -/
theorem exists_optimizer [Nonempty ι] (S : Submodule ℝ (ι → ℝ)) (h1 : 1 ∈ S) :
    ∃ y ∈ S, M y 2 = 1 ∧ (∀ z ∈ S, M z 4 ≤ M y 4 * M z 2 ^ 2) ∧ M y 3 = M y 4 * M y 1 := by
  have positive (x : ι → ℝ) (hx : x ≠ 0) : 0 < M x 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact (sq_pos_iff.2 hi).trans_le (sq_le_M x i)
  have unit (x) (hx : x ∈ S) (p : 0 < M x 2) : (√(M x 2))⁻¹ • x ∈ (S : Set (ι → ℝ)) ∩ {x | M x 2 = 1} :=
    ⟨S.smul_mem _ hx, by simp [M_smul, p.le, p.ne']⟩
  have K : IsCompact ((S : Set (ι → ℝ)) ∩ {x | M x 2 = 1}) :=
    Metric.isCompact_of_isClosed_isBounded
      (S.closed_of_finiteDimensional.inter (isClosed_eq (by unfold M; fun_prop) continuous_const))
      (isBounded_iff_forall_norm_le.2 ⟨1, fun x hx => (pi_norm_le_iff_of_nonneg zero_le_one).2
        fun i => (sq_le_one_iff_abs_le_one _).1 ((sq_le_M x i).trans_eq hx.2)⟩)
  obtain ⟨y, ⟨hy, hq : M y 2 = 1⟩, hM⟩ := K.exists_isMaxOn ⟨_, unit 1 h1 (positive 1 one_ne_zero)⟩
    (by unfold M; fun_prop : Continuous (M · 4)).continuousOn
  have upper (z) (hz : z ∈ S) : M z 4 ≤ M y 4 * M z 2 ^ 2 := by
    by_cases h : z = 0
    · simp [h, M]
    have p := positive z h
    have := hM (unit z hz p)
    simp only [Set.mem_ofPred_eq, M_smul, inv_pow, ← div_eq_inv_mul] at this
    rwa [div_le_iff₀ (by positivity), show √(M z 2) ^ 4 = M z 2 ^ 2 by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt p.le]] at this
  have d (p : ℕ) : HasDerivAt (fun t : ℝ => M (y + t • 1) p) (p * M y (p - 1)) 0 := by
    simpa [M, mul_sum] using HasDerivAt.fun_sum (u := univ) fun i _ =>
      ((hasDerivAt_id (0 : ℝ)).const_add (y i)).fun_pow p
  have := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_)
    ((d 4).sub (((d 2).fun_pow 2).const_mul (M y 4)))
  · refine ⟨y, hy, hq, upper, ?_⟩
    simp [hq] at this
    linarith
  · simpa [hq] using upper _ (S.add_mem hy (S.smul_mem t h1))

/-- Rescaling a normalized stationary point. -/
theorem scaled {f g : ι → ℝ} {c : ℝ} (h : f = c • g) (hq : M f 2 = 1)
    (hs : M f 3 = M f 4 * M f 1) :
    0 < M g 2 ∧ M f 4 = ratio g ∧ M g 4 * M g 1 = M g 3 * M g 2 := by
  subst h
  simp only [M_smul, ratio] at *
  have hc : c ≠ 0 := by rintro rfl; simp at hq
  refine ⟨by nlinarith [sq_nonneg c], ?_, mul_left_cancel₀ (pow_ne_zero 3 hc) ?_⟩
  · rw [eq_div_iff (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one hq))]
    linear_combination M g 4 * (c ^ 2 * M g 2 + 1) * hq
  · linear_combination -(c ^ 3 * M g 4 * M g 1) * hq - M g 2 * hs

/-- Nonnegative scores with the stationarity identity are constant on their support, so an
indicator of part of the support has at least as large a ratio. -/
theorem indicator {P : ι → Prop} [DecidablePred P] {f b : ι → ℝ} (j : ι)
    (hm : M f 4 * M f 1 = M f 3 * M f 2) (hf : ∀ i, 0 ≤ f i)
    (hb : ∀ i, b i = if P i then 1 else 0) (hP : ∀ i, P i → 0 < f i) (hj : P j) :
    0 < M b 2 ∧ ratio f ≤ ratio b := by
  have hj' := hP j hj
  have nonneg (a c : ι) : 0 ≤ f a * f c * (f a - f c) ^ 2 * (f a + f c) := by
    have := hf a; have := hf c; positivity
  have total : ∑ a, ∑ c, f a * f c * (f a - f c) ^ 2 * (f a + f c) = 0 :=
    calc _ = ∑ a, ∑ c, (f a ^ 4 * f c + f c ^ 4 * f a - f a ^ 3 * f c ^ 2 - f c ^ 3 * f a ^ 2) :=
          sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
      _ = 2 * (M f 4 * M f 1 - M f 3 * M f 2) := by
          simp only [M, pow_one, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum]; ring
      _ = 0 := by rw [hm]; ring
  have point (i) : f i = 0 ∨ f i = f j := by
    have h0 := (sum_eq_zero_iff_of_nonneg fun c _ => nonneg j c).1
      ((sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun c _ => nonneg a c).1 total j
        (mem_univ _)) i (mem_univ _)
    have := hf i
    simp only [mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at h0
    rcases h0 with ((h | h) | h) | h <;> first | exact .inl h | exact .inr h.symm | linarith
  have fpos : 0 < M f 2 := lt_of_lt_of_le (by positivity) (sq_le_M f j)
  have bpos : 0 < M b 2 := lt_of_lt_of_le (by simp [hb, hj]) (sq_le_M b j)
  have e4 : M f 4 = f j ^ 2 * M f 2 := by
    simp only [M, mul_sum]
    exact sum_congr rfl fun i _ => by rcases point i with h | h <;> rw [h] <;> ring
  have eb : M b 4 = M b 2 := sum_congr rfl fun i _ => by rw [hb]; split_ifs <;> simp
  have cmp : f j ^ 2 * M b 2 ≤ M f 2 := by
    simp only [M, mul_sum]
    exact sum_le_sum fun i _ => by
      rw [hb]; split_ifs with h
      · rw [(point i).resolve_left (hP i h).ne']; simp
      · simp [sq_nonneg]
  refine ⟨bpos, ?_⟩
  rw [ratio, ratio, e4, eb, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right cmp (mul_pos fpos bpos).le]

abbrev Slice (v k : ℕ) := ↥((univ : Finset (Fin v)).powersetCard k)

def score (k) (w : Finset (Fin v) → ℝ) (W : Slice v k) : ℝ := ∑ e ∈ W.1.powersetCard 2, w e

theorem M_score (w : Finset (Fin v) → ℝ) (p : ℕ) : M (score k w) p = moment k p w :=
  sum_coe_sort _ fun W : Finset (Fin v) => (∑ e ∈ W.powersetCard 2, w e) ^ p

/-- Scores of the three-class weights, linear in the three pair weights. -/
def L (k) (A : Finset (Fin v)) : (Fin 3 → ℝ) →ₗ[ℝ] Slice v k → ℝ where
  toFun t := score k fun e => t (if e ⊆ A then 0 else if Disjoint e A then 2 else 1)
  map_add' _ _ := by ext; simp [score, sum_add_distrib]
  map_smul' _ _ := by ext; simp [score, mul_sum]

theorem L_eq (A : Finset (Fin v)) (t : Fin 3 → ℝ) (c : ℝ) (w : Finset (Fin v) → ℝ)
    (h : ∀ e : Finset (Fin v), e.card = 2 →
      t (if e ⊆ A then 0 else if Disjoint e A then 2 else 1) = c * w e) :
    L k A t = c • score k w := by
  ext W
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, score, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun e he => h e (mem_powersetCard.1 he).2

/-- A cross-only stationary point is dominated by a single crossing pair. -/
theorem cross {w : Finset (Fin v) → ℝ} (hw : ∀ e, 0 ≤ w e) (hq : 0 < M (score k w) 2)
    (hm : M (score k w) 4 * M (score k w) 1 = M (score k w) 3 * M (score k w) 2) :
    ∃ B : Finset (Fin v), 0 < M (score k (twoClass B 0 0)) 2 ∧
      ratio (score k w) ≤ ratio (score k (twoClass B 0 0)) := by
  obtain ⟨W, -, hW⟩ := exists_ne_zero_of_sum_ne_zero hq.ne'
  obtain ⟨B, hB, hBw⟩ := exists_ne_zero_of_sum_ne_zero ((pow_ne_zero_iff two_ne_zero).1 hW)
  obtain ⟨hBW, hB2⟩ := mem_powersetCard.1 hB
  have bT (T : Slice v k) : score k (twoClass B 0 0) T = if B ⊆ T.1 then 1 else 0 :=
    calc _ = ∑ e ∈ T.1.powersetCard 2, if e = B then (1 : ℝ) else 0 := sum_congr rfl fun e he => by
          simp [twoClass, subset_iff_eq_of_card_le (hB2.trans (mem_powersetCard.1 he).2.symm).le]
      _ = if B ⊆ T.1 then 1 else 0 := by simp [mem_powersetCard, hB2]
  exact ⟨B, indicator W hm (fun T => sum_nonneg fun e _ => hw e) bT (fun T h =>
    (lt_of_le_of_ne (hw B) (Ne.symm hBw)).trans_le
      (single_le_sum (fun e _ => hw e) (mem_powersetCard.2 ⟨h, hB2⟩))) hBW⟩

theorem local_candidate (hk : 3 ≤ k) (hv : 2 * k ≤ v) (A : Finset (Fin v)) :
    ∃ (B : Finset (Fin v)) (c d : ℝ), 0 < moment k 2 (twoClass B c d) ∧ ∀ a b, 0 < moment k 2 (twoClass A a b) →
      ratio (score k (twoClass A a b)) ≤ ratio (score k (twoClass B c d)) := by
  obtain ⟨W, hW⟩ := powersetCard_nonempty.2 (show k ≤ (univ : Finset (Fin v)).card by simp; omega)
  have : Nonempty (Slice v k) := ⟨⟨W, hW⟩⟩
  obtain ⟨_, ⟨t, rfl⟩, hq, hbound, hs⟩ := exists_optimizer (L k A).range
    ⟨fun _ => (k.choose 2 : ℝ)⁻¹, by
      ext T; simp [L, score, (mem_powersetCard.1 T.2).2, (Nat.choose_pos (by omega : 2 ≤ k)).ne']⟩
  have key : ∃ (B : Finset (Fin v)) (c d : ℝ), 0 < M (score k (twoClass B c d)) 2 ∧
      M (L k A t) 4 ≤ ratio (score k (twoClass B c d)) := by
    by_cases h0 : t 0 = 0
    · by_cases h2 : t 2 = 0
      · obtain ⟨p, e, m⟩ := scaled (L_eq A t (t 1)
          (fun e => if e ⊆ A then 0 else if Disjoint e A then 0 else 1)
          fun e _ => by split_ifs <;> simp [h0, h2]) hq hs
        obtain ⟨B, hB, hle⟩ := cross (fun e => by positivity) p m
        exact ⟨B, 0, 0, hB, e.trans_le hle⟩
      · obtain ⟨p, e, -⟩ := scaled (L_eq A t (t 2) (twoClass Aᶜ (t 1 / t 2) (t 0 / t 2))
          fun e he => by
            simp only [twoClass, subset_compl_iff_disjoint_right, disjoint_compl_right_iff]
            split_ifs with h1 h3 <;> first | simp [h3.eq_bot_of_le h1] at he | field_simp) hq hs
        exact ⟨_, _, _, p, e.le⟩
    · obtain ⟨p, e, -⟩ := scaled (L_eq A t (t 0) (twoClass A (t 1 / t 0) (t 2 / t 0))
        fun e _ => by rw [twoClass]; split_ifs <;> field_simp) hq hs
      exact ⟨_, _, _, p, e.le⟩
  obtain ⟨B, c, d, p, key⟩ := key
  refine ⟨B, c, d, by rwa [← M_score], fun a b hab => ?_⟩
  rw [← M_score] at hab
  exact (div_le_iff₀ (by positivity)).2 ((hbound (score k (twoClass A a b)) ⟨![1, a, b], by
    simpa using L_eq A ![1, a, b] 1 (twoClass A a b) fun e _ => by
      rw [twoClass]; split_ifs <;> simp⟩).trans (mul_le_mul_of_nonneg_right key (by positivity)))

end PairAttainment

theorem OMA.solution : OMA.R_mo_506044_R3_H1_R1.H2 := by
  intro v k hk hv
  choose B c d hpos hmax using PairAttainment.local_candidate hk hv
  obtain ⟨A₀, hA₀⟩ := Finite.exists_max fun A =>
    PairAttainment.ratio (PairAttainment.score k (twoClass (B A) (c A) (d A)))
  exact ⟨B A₀, c A₀, d A₀, hpos A₀, fun A a b hp => by
    simpa only [PairAttainment.ratio, PairAttainment.M_score] using (hmax A a b hp).trans (hA₀ A)⟩

end
