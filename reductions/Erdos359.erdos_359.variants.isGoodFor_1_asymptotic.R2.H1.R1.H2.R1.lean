import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1

-- Reduction Erdos359.erdos_359.variants.isGoodFor_1_asymptotic.R2.H1.R1.H2.R1 of step Erdos359.erdos_359.variants.isGoodFor_1_asymptotic.R2.H1.R1.H2
-- Credit: @erubboli

/-!
Separate the behavior within one dyadic block from the variation between
blocks. Write r(i) = i log(i) / A(i). The two inputs concern r only at
individual indices; neither specifies its size or its limit. In particular
we do not assume the conjectural equivalent for A.

Every integer through A(k) is a consecutive sum, giving a quadratic
bound. Thus all indices of the reciprocal window have binary logarithm
comparable to that of k. The mass of the kernel 1/(i log i) over the
window tends to log 2 by telescoping log log. Extremizing r in each window
then transfers the two input estimates to the reciprocal sum.
-/

namespace OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1_H2_R1

open Filter Asymptotics Finset
open scoped Topology

/-- Interpolate the normalized density from the lower dyadic endpoint. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    let r := fun i : ℕ => (i : ℝ) * Real.log i / A i
    r ~[atTop] (fun i : ℕ => r (2 ^ Nat.log 2 i))

/-- Slow variation at powers of two, for comparable exponents. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    let d := fun b : ℕ => ((2 ^ b : ℕ) : ℝ) * Real.log (2 ^ b : ℕ) / A (2 ^ b)
    ∀ b c : ℕ → ℕ, Tendsto b atTop atTop → Tendsto c atTop atTop →
      (∀ᶠ k in atTop, b k ≤ 3 * c k ∧ c k ≤ 3 * b k) →
      (fun k => d (b k)) ~[atTop] (fun k => d (c k))

lemma quadratic (A : ℕ → ℕ) (ha : Erdos359.IsGoodFor A 1) (k : ℕ) : A k ≤ (k+1)^2 := by
  suffices h : Icc 1 (A k) ⊆ (range (k+1) ×ˢ range (k+1)).image
      (fun ij : ℕ × ℕ => ∑ i ∈ Icc ij.1 ij.2, A i) by
    simpa [Nat.card_Icc, sq] using (card_le_card h).trans card_image_le
  intro x hxmem
  obtain ⟨hx, hxk⟩ := mem_Icc.mp hxmem
  clear hxmem
  induction k with
  | zero =>
    have he : x = 1 := le_antisymm (hxk.trans_eq ha.1) hx
    exact mem_image.mpr ⟨(0,0), by simp, by simp [ha.1, he]⟩
  | succ k ih =>
    by_cases h : x ≤ A k
    · obtain ⟨⟨i,j⟩, hij, hs⟩ := mem_image.mp (ih h)
      refine mem_image.mpr ⟨(i,j), ?_, hs⟩
      simp only [mem_product, mem_range] at hij ⊢
      omega
    rcases hxk.eq_or_lt with rfl | hlt
    · exact mem_image.mpr ⟨(k+1,k+1), by simp, by simp⟩
    by_contra hmiss
    apply hlt.not_ge
    refine (ha.2.2 k).2 ⟨lt_of_not_ge h, ?_⟩
    intro i j hsub heq
    by_cases hij : i ≤ j
    · have hj : j ≤ k := mem_Iic.mp (hsub (right_mem_Icc.mpr hij))
      exact hmiss (mem_image.mpr ⟨(i,j), by simp only [mem_product, mem_range]; omega, heq.symm⟩)
    simp [Icc_eq_empty_of_lt (lt_of_not_ge hij)] at heq
    omega

lemma sqrt_top : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (n*n)] with k hk
  exact Nat.le_sqrt.mpr hk

lemma log_top : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (2^n)] with k hk
  exact Nat.le_log_of_pow_le (by decide) hk

lemma log_compare {a b : ℕ} (hb : 4 ≤ b) (h : a ≤ (b+1)^2) :
    Nat.log 2 a ≤ 3 * Nat.log 2 b := by
  have h2 : 2 ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by decide) hb
  have hp : b+1 ≤ 2^(Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
  have hl := Nat.log_mono_right (b := 2) (h.trans (Nat.pow_le_pow_left hp 2))
  rw [← pow_mul, Nat.log_pow (by decide : 1 < 2)] at hl
  omega

lemma on_window (h1 : H1) (h2 : H2) {A : ℕ → ℕ} (ha : Erdos359.IsGoodFor A 1)
    (i : ℕ → ℕ) (hi : ∀ k, i k ∈ Icc (A k).sqrt (A k)) :
    (fun k => (i k : ℝ) * Real.log (i k) / A (i k)) ~[atTop]
      (fun k : ℕ => (k : ℝ) * Real.log k / A k) := by
  have hiTop : Tendsto i atTop atTop := tendsto_atTop_mono
    (fun k => (mem_Icc.mp (hi k)).1) (sqrt_top.comp ha.2.1.tendsto_atTop)
  refine ((h1 A ha).comp_tendsto hiTop).trans (IsEquivalent.trans ?_ (h1 A ha).symm)
  refine h2 A ha (fun k => Nat.log 2 (i k)) (Nat.log 2) (log_top.comp hiTop) log_top ?_
  filter_upwards [eventually_ge_atTop 4, hiTop.eventually (eventually_ge_atTop 4)] with k hk hi4
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp (hi k)
  refine ⟨log_compare hk (hhi.trans (quadratic A ha k)), log_compare hi4 ?_⟩
  have hlt := Nat.lt_succ_sqrt (A k)
  rw [← sq] at hlt
  exact (ha.2.1.id_le k).trans (hlt.le.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hlo) 2))

lemma log_gap (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log y - Real.log x ≤ (y - x) / x := by
  rw [← Real.log_div hy.ne' hx.ne', sub_div, div_self hx.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hy hx)

lemma kernel_step (j : ℕ) (hj : 2 ≤ j) :
    let F := fun n : ℕ => Real.log (Real.log n)
    let w := fun n : ℕ => ((n : ℝ) * Real.log n)⁻¹
    w (j+1) ≤ F (j+1) - F j ∧ F (j+1) - F j ≤ w j := by
  have hj' : 1 < (j : ℝ) := by exact_mod_cast hj
  have hj1 : 1 < ((j+1 : ℕ) : ℝ) := by push_cast; linarith
  have x := Real.log_pos hj'
  have y := Real.log_pos hj1
  have x' : 0 < (j : ℝ) := by linarith
  have y' : 0 < ((j+1 : ℕ) : ℝ) := by linarith
  constructor
  · have h := (log_gap _ _ y x).trans (div_le_div_of_nonneg_right (log_gap _ _ y' x') y.le)
    dsimp only
    push_cast at h ⊢
    rw [mul_inv_rev]
    linear_combination h
  · refine (log_gap _ _ x y).trans ((div_le_div_of_nonneg_right (log_gap _ _ x' y') x.le).trans ?_)
    push_cast
    exact le_of_eq (by ring)

lemma kernel_bounds (n : ℕ) (hs : 3 ≤ n.sqrt) :
    let w := fun i : ℕ => ((i : ℝ) * Real.log i)⁻¹
    Real.log 2 ≤ ∑ i ∈ Icc n.sqrt n, w i ∧
    ∑ i ∈ Icc n.sqrt n, w i ≤ Real.log (2 + 2 * Real.log 2 / Real.log (n.sqrt-1 : ℕ)) := by
  let F := fun i : ℕ => Real.log (Real.log i)
  let w := fun i : ℕ => ((i : ℝ) * Real.log i)⁻¹
  have hsn := Nat.sqrt_le_self n
  have hs' : 1 < (n.sqrt : ℝ) := by exact_mod_cast (show 1 < n.sqrt by omega)
  have hsm : 1 < ((n.sqrt - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n.sqrt - 1 by omega)
  have hn : 1 < (n : ℝ) := hs'.trans_le (by exact_mod_cast hsn)
  have hn' : 1 < ((n+1 : ℕ) : ℝ) := by push_cast; linarith
  constructor
  · calc
      Real.log 2 ≤ F (n+1) - F n.sqrt := by
        dsimp only [F]
        rw [← Real.log_div (Real.log_pos hn').ne' (Real.log_pos hs').ne']
        apply Real.log_le_log (by norm_num)
        rw [le_div_iff₀ (Real.log_pos hs')]
        have hpow : (n.sqrt : ℝ) ^ 2 ≤ ((n+1 : ℕ) : ℝ) := by
          exact_mod_cast (show n.sqrt ^ 2 ≤ n + 1 by rw [sq]; exact (Nat.sqrt_le n).trans (by omega))
        have h := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at h
        norm_num at h
        simpa using h
      _ = ∑ i ∈ Icc n.sqrt n, (F (i+1) - F i) := (sum_Icc_sub hsn F).symm
      _ ≤ _ := sum_le_sum fun i hi => (kernel_step i (by have := (mem_Icc.mp hi).1; omega)).2
  · calc
      ∑ i ∈ Icc n.sqrt n, w i ≤ ∑ i ∈ Icc n.sqrt n, (F i - F (i-1)) := by
        refine sum_le_sum fun i hi => ?_
        have hi' := (mem_Icc.mp hi).1
        have h := (kernel_step (i-1) (by omega)).1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
        exact h
      _ = F n - F (n.sqrt-1) := by
        have h := sum_Icc_sub hsn (fun i => F (i-1))
        simpa using h
      _ ≤ _ := by
        dsimp only [F]
        rw [← Real.log_div (Real.log_pos hn).ne' (Real.log_pos hsm).ne']
        apply Real.log_le_log (div_pos (Real.log_pos hn) (Real.log_pos hsm))
        rw [div_le_iff₀ (Real.log_pos hsm), add_mul, div_mul_cancel₀ _ (Real.log_pos hsm).ne']
        have hpow : (n : ℝ) ≤ (2 * ((n.sqrt-1 : ℕ) : ℝ)) ^ 2 := by
          have hlt := Nat.lt_succ_sqrt n
          rw [← sq] at hlt
          exact_mod_cast hlt.le.trans (Nat.pow_le_pow_left (show n.sqrt + 1 ≤ 2 * (n.sqrt-1) by omega) 2)
        have h := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h
        push_cast at h
        linarith

lemma kernel_limit : Tendsto (fun n : ℕ => ∑ i ∈ Icc n.sqrt n,
    ((i : ℝ) * Real.log i)⁻¹) atTop (𝓝 (Real.log 2)) := by
  have hs : Tendsto (fun n : ℕ => n.sqrt - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [sqrt_top.eventually (eventually_ge_atTop (b+1))] with k hk
    omega
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hs)
  have hlim : Tendsto (fun n : ℕ => 2 + 2 * Real.log 2 / Real.log (n.sqrt-1 : ℕ)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
      ((tendsto_const_nhds (x := 2 * Real.log 2)).div_atTop hlog)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim.log (by norm_num))
  · filter_upwards [sqrt_top.eventually (eventually_ge_atTop 3)] with n hn using (kernel_bounds n hn).1
  · filter_upwards [sqrt_top.eventually (eventually_ge_atTop 3)] with n hn using (kernel_bounds n hn).2

lemma weighted_transfer (A : ℕ → ℕ) (ha : Erdos359.IsGoodFor A 1)
    (r : ℕ → ℝ) (hr : ∀ i : ℕ, r i = (i : ℝ) * Real.log i / A i)
    (h : ∀ i : ℕ → ℕ, (∀ k, i k ∈ Icc (A k).sqrt (A k)) → (fun k => r (i k)) ~[atTop] r) :
    (fun k : ℕ => (∑ i ∈ range (A k+1), if (A k).sqrt ≤ i then (A i : ℝ)⁻¹ else 0) /
      Real.log 2) ~[atTop] r := by
  let W (k : ℕ) := Icc (A k).sqrt (A k)
  let w (i : ℕ) := ((i : ℝ) * Real.log i)⁻¹
  have hw (k : ℕ) : (W k).Nonempty := ⟨A k, mem_Icc.mpr ⟨Nat.sqrt_le_self _, le_rfl⟩⟩
  choose lo hlo hmin using fun k => exists_min_image (W k) r (hw k)
  choose hi hhi hmax using fun k => exists_max_image (W k) r (hw k)
  have hrp : ∀ᶠ k in atTop, 0 < r k := by
    filter_upwards [eventually_gt_atTop 1] with k hk
    have hl : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
    have hA : 0 < A k := (ha.1.symm ▸ (by decide : 0 < 1) : 0 < A 0).trans_le
      (ha.2.1.monotone (Nat.zero_le _))
    rw [hr]
    positivity
  have hrn : ∀ᶠ k in atTop, r k ≠ 0 := hrp.mono fun _ hpos => hpos.ne'
  have log2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have lim (i : ℕ → ℕ) (hi : ∀ k, i k ∈ W k) :
      Tendsto (fun k => r (i k) / r k * (∑ j ∈ W k, w j) / Real.log 2) atTop (𝓝 1) := by
    have hl := (isEquivalent_iff_tendsto_one hrn).mp (h i hi)
    have hk := kernel_limit.comp ha.2.1.tendsto_atTop
    simpa only [one_mul, div_self log2.ne', W, w, Pi.div_apply, Function.comp_apply] using (hl.mul hk).div_const (Real.log 2)
  have hb : ∀ᶠ k in atTop,
      r (lo k) * (∑ i ∈ W k, w i) ≤ (∑ i ∈ range (A k+1),
        if (A k).sqrt ≤ i then (A i : ℝ)⁻¹ else 0) ∧
      (∑ i ∈ range (A k+1), if (A k).sqrt ≤ i then (A i : ℝ)⁻¹ else 0) ≤
        r (hi k) * (∑ i ∈ W k, w i) := by
    filter_upwards [(sqrt_top.comp ha.2.1.tendsto_atTop).eventually (eventually_ge_atTop 2)] with k hk
    have hset : ((range (A k+1)).filter fun i => (A k).sqrt ≤ i) = W k := by
      ext i
      simp only [W, mem_filter, mem_range, mem_Icc]
      omega
    have point (i : ℕ) (hiw : i ∈ W k) : 0 ≤ w i ∧ (A i : ℝ)⁻¹ = r i * w i := by
      have hi2 : 2 ≤ i := hk.trans (mem_Icc.mp hiw).1
      have hl : 0 < Real.log i := Real.log_pos (by exact_mod_cast hi2)
      have hi' : 0 < (i : ℝ) := by positivity
      unfold w
      rw [hr, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (by positivity : (i : ℝ) * Real.log i ≠ 0), one_mul]
      exact ⟨by positivity, rfl⟩
    rw [← sum_filter, hset, mul_sum, mul_sum]
    constructor
    · refine sum_le_sum fun i hiw => ?_
      rw [(point i hiw).2]
      exact mul_le_mul_of_nonneg_right (hmin k i hiw) (point i hiw).1
    · refine sum_le_sum fun i hiw => ?_
      rw [(point i hiw).2]
      exact mul_le_mul_of_nonneg_right (hmax k i hiw) (point i hiw).1
  apply (isEquivalent_iff_tendsto_one hrn).mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim lo hlo) (lim hi hhi)
  · filter_upwards [hb, hrp] with k hk hp
    simp only [Pi.div_apply]
    rw [div_mul_eq_mul_div, div_right_comm]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hk.1 log2.le) hp.le
  · filter_upwards [hb, hrp] with k hk hp
    simp only [Pi.div_apply]
    rw [div_mul_eq_mul_div, div_right_comm _ (r k)]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hk.2 log2.le) hp.le

theorem main : H1 → H2 → OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1.H2 := by
  intro h1 h2 A ha
  let r := fun i : ℕ => (i : ℝ) * Real.log i / A i
  refine (weighted_transfer A ha r (fun i => rfl) (on_window h1 h2 ha)).trans ?_
  have hn : (fun k : ℕ => (k : ℝ)) ~[atTop] (fun k => (k : ℝ) + 1) :=
    (IsEquivalent.refl.add_const_of_norm_tendsto_atTop (by
      simpa [Real.norm_eq_abs, Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)))).symm
  have hl : (fun k : ℕ => Real.log k) ~[atTop] (fun k => Real.log k) := IsEquivalent.refl
  have hA : (fun k : ℕ => (A k : ℝ)) ~[atTop] (fun k => (A k : ℝ)) := IsEquivalent.refl
  apply ((hn.mul hl).div hA).congr_right
  exact Eventually.of_forall fun k => by simp only [Pi.div_apply, Pi.mul_apply, div_div_eq_mul_div]; ring

end OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1_H2_R1
