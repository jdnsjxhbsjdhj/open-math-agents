import OMAReductions.R_mo_295430_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_295430_R1_H2_R1_H1_R1_H2

open OMA.S_mo_295430 Set Filter Topology

private lemma norm_z_gt_one {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    (1 : ℝ) < ‖z‖ := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

private lemma z_period_int {S : Set ℂ} {p : ℂ} (hp : (fun x => p + x) '' S = S) :
    ∀ m : ℤ, ∀ x : ℂ, x ∈ S ↔ (m : ℂ) * p + x ∈ S := by
  have hstep : ∀ x : ℂ, x ∈ S ↔ p + x ∈ S := by
    intro x
    constructor
    · intro hx
      rw [← hp]
      exact ⟨x, hx, rfl⟩
    · intro hpx
      rw [← hp] at hpx
      rcases hpx with ⟨y, hy, hyx⟩
      have : y = x := add_left_cancel hyx
      rwa [← this]
  have hnat : ∀ k : ℕ, ∀ x : ℂ, x ∈ S ↔ (k : ℂ) * p + x ∈ S := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have h1 : ((k + 1 : ℕ) : ℂ) * p + x = p + ((k : ℂ) * p + x) := by
        push_cast; ring
      rw [h1, ← hstep, ← ih]
  intro m x
  cases m with
  | ofNat k =>
    simpa using hnat k x
  | negSucc k =>
    have h1 := hnat (k + 1) ((-(k + 1 : ℕ) : ℂ) * p + x)
    have h2 : ((k + 1 : ℕ) : ℂ) * p + ((-(k + 1 : ℕ) : ℂ) * p + x) = x := by ring
    rw [h2] at h1
    have hcast : ((Int.negSucc k : ℤ) : ℂ) = -((k + 1 : ℕ) : ℂ) := by
      simp [Int.negSucc_eq]
    rw [hcast]
    exact h1.symm

private lemma tile_isCompact {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    IsCompact (tile n z) := by
  have h1 : (1 : ℝ) < ‖z‖ := norm_z_gt_one hn hz
  have hinv_nonneg : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_lt : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hgeom : Summable (fun j : ℕ => (n : ℝ) * ‖z‖⁻¹ * (‖z‖⁻¹) ^ j) :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_left ((n : ℝ) * ‖z‖⁻¹)
  have hcont : Continuous (digits (n := n) z) := by
    refine continuous_tsum (fun j => ?_) hgeom (fun j d => ?_)
    · exact ((continuous_of_discreteTopology (f := fun a : Fin n => (a.val : ℂ))).comp
        (continuous_apply j)).mul continuous_const
    · rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      have hd : ((d j).val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (d j).isLt.le
      have hp : (‖z‖⁻¹) ^ (j + 1) = ‖z‖⁻¹ * (‖z‖⁻¹) ^ j := by rw [pow_succ']
      rw [hp]
      have hnn : 0 ≤ ‖z‖⁻¹ * (‖z‖⁻¹) ^ j := by positivity
      calc ((d j).val : ℝ) * (‖z‖⁻¹ * (‖z‖⁻¹) ^ j)
          ≤ (n : ℝ) * (‖z‖⁻¹ * (‖z‖⁻¹) ^ j) := mul_le_mul_of_nonneg_right hd hnn
        _ = (n : ℝ) * ‖z‖⁻¹ * (‖z‖⁻¹) ^ j := by ring
  exact isCompact_range hcont

private lemma U0_isClosed {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖) :
    IsClosed (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z) := by
  have h1 : (1 : ℝ) < ‖z‖ := norm_z_gt_one hn hz
  have hcomp : IsCompact (tile n z) := tile_isCompact hn hz
  have hcl_tile : IsClosed (tile n z) := hcomp.isClosed
  rcases hcomp.isBounded.subset_closedBall (0 : ℂ) with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_bound : ∀ t ∈ tile n z, ‖t‖ ≤ R := by
    intro t ht
    have hmem : t ∈ Metric.closedBall (0 : ℂ) R₀ := hR₀ ht
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact le_trans hmem (le_max_left R₀ 1)
  rcases hsep with ⟨δ, hδ, hδ_sep⟩
  set U₀ : Set ℂ := ⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z
  rw [← closure_subset_iff_isClosed]
  intro x₀ hx₀
  let S : Set ℂ :=
    {w | w ∈ (fun y => z * y) '' integers n z ∧
      (((fun t => w + t) '' tile n z) ∩ Metric.ball x₀ 1).Nonempty}
  have hS_sub : S ⊆ Metric.closedBall x₀ (R + 1) := by
    rintro w ⟨_, u, ⟨t, ht, rfl⟩, hu_ball⟩
    rw [Metric.mem_ball, dist_eq_norm] at hu_ball
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htR := hR_bound t ht
    have htri : ‖w - x₀‖ ≤ ‖w + t - x₀‖ + ‖t‖ := by
      have : w - x₀ = (w + t - x₀) - t := by ring
      rw [this]
      exact norm_sub_le _ _
    linarith
  have hS_sep : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → δ ≤ ‖w₁ - w₂‖ := by
    rintro w₁ ⟨⟨y₁, hy₁, rfl⟩, _⟩ w₂ ⟨⟨y₂, hy₂, rfl⟩, _⟩ hne
    have hyne : y₁ ≠ y₂ := fun h => hne (by rw [h])
    have hdy := hδ_sep y₁ hy₁ y₂ hy₂ hyne
    calc δ = 1 * δ := by ring
      _ ≤ ‖z‖ * ‖y₁ - y₂‖ := mul_le_mul h1.le hdy hδ.le (by linarith)
      _ = ‖z * (y₁ - y₂)‖ := (norm_mul z (y₁ - y₂)).symm
      _ = ‖z * y₁ - z * y₂‖ := by ring_nf
  have hS_fin : S.Finite := by
    have hcov : Metric.closedBall x₀ (R + 1) ⊆
        ⋃ c ∈ Metric.closedBall x₀ (R + 1), Metric.ball c (δ / 2) := by
      intro c hc
      exact mem_biUnion hc (Metric.mem_ball_self (by linarith))
    rcases (isCompact_closedBall x₀ (R + 1)).elim_finite_subcover_image
        (fun c _ => Metric.isOpen_ball) hcov with ⟨C, _, hCfin, hCcov⟩
    have hchoice : ∀ w : S, ∃ c : C, w.1 ∈ Metric.ball c.1 (δ / 2) := by
      intro w
      have hw : w.1 ∈ ⋃ c ∈ C, Metric.ball c (δ / 2) := hCcov (hS_sub w.2)
      rcases mem_iUnion₂.mp hw with ⟨c, hc, hball⟩
      exact ⟨⟨c, hc⟩, hball⟩
    let f : S → C := fun w => Classical.choose (hchoice w)
    have hf_inj : Function.Injective f := by
      intro w₁ w₂ hfeq
      by_contra hne
      have h1_ball : w₁.1 ∈ Metric.ball (f w₁).1 (δ / 2) := Classical.choose_spec (hchoice w₁)
      have h2_ball : w₂.1 ∈ Metric.ball (f w₁).1 (δ / 2) := by
        rw [hfeq]
        exact Classical.choose_spec (hchoice w₂)
      have hlt : dist w₁.1 w₂.1 < δ := by
        calc dist w₁.1 w₂.1 ≤ dist w₁.1 (f w₁).1 + dist (f w₁).1 w₂.1 := dist_triangle _ _ _
          _ = dist w₁.1 (f w₁).1 + dist w₂.1 (f w₁).1 := by rw [dist_comm (f w₁).1 w₂.1]
          _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp h1_ball) (Metric.mem_ball.mp h2_ball)
          _ = δ := by ring
      rw [dist_eq_norm] at hlt
      have hge := hS_sep w₁.1 w₁.2 w₂.1 w₂.2 (fun h => hne (Subtype.ext h))
      linarith
    have : Finite C := hCfin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)
  let F : Set ℂ := ⋃ w ∈ S, (fun t => w + t) '' tile n z
  have hF_closed : IsClosed F := by
    refine hS_fin.isClosed_biUnion (fun w _ => ?_)
    have heq : (fun t => w + t) '' tile n z = (fun t => -w + t) ⁻¹' tile n z := by
      ext u
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨t, ht, rfl⟩
        simpa using ht
      · intro hu
        exact ⟨-w + u, hu, by ring⟩
    rw [heq]
    exact hcl_tile.preimage (continuous_const.add continuous_id)
  have hx₀_F : x₀ ∈ closure F := by
    rw [Metric.mem_closure_iff] at hx₀ ⊢
    intro ε hε
    rcases hx₀ (min ε 1) (lt_min hε zero_lt_one) with ⟨u, huU, hdist⟩
    rcases mem_iUnion₂.mp huU with ⟨w, hwz, huw⟩
    have hu_ball : u ∈ Metric.ball x₀ 1 := by
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_lt_of_le hdist (min_le_right ε 1)
    have hwS : w ∈ S := ⟨hwz, u, huw, hu_ball⟩
    refine ⟨u, mem_iUnion₂.mpr ⟨w, hwS, huw⟩, lt_of_lt_of_le hdist (min_le_left ε 1)⟩
  rw [hF_closed.closure_eq] at hx₀_F
  rcases mem_iUnion₂.mp hx₀_F with ⟨w, hwS, hx₀w⟩
  exact mem_iUnion₂.mpr ⟨w, hwS.1, hx₀w⟩

end OMA.P_mo_295430_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_295430_R1_H2_R1_H1_R1.H2 := by
  open OMA.S_mo_295430 OMA.P_mo_295430_R1_H2_R1_H1_R1_H2 Set Filter Topology in
  intro n z hn hz _hc _him _hvol _hdisj hsep _hzero hper hloc hA
  set U₀ : Set ℂ := ⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z
  have hU₀_closed : IsClosed U₀ := U0_isClosed hn hz hsep
  have h1 : (1 : ℝ) < ‖z‖ := norm_z_gt_one hn hz
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rcases hloc with ⟨r, hr, hloc⟩
  rcases hA with ⟨M₀, _hM₀, hM₀_ex⟩
  let M : ℝ := max M₀ 2
  have hM2 : (2 : ℝ) ≤ M := le_max_right M₀ 2
  have hM_pos : 0 < M := by linarith
  have hstep_ex : ∀ m : ℕ, ∃ k ≥ m + 1, ∃ y₁ ∈ integers n z, ∃ y₂ ∈ integers n z,
      0 < |(z ^ k * (y₁ - y₂)).im| ∧ |(z ^ k * (y₁ - y₂)).im| ≤ M := by
    intro m
    rcases hM₀_ex (m + 1) with ⟨k, hk, y₁, hy₁, y₂, hy₂, hpos, hle⟩
    exact ⟨k, hk, y₁, hy₁, y₂, hy₂, hpos, le_trans hle (le_max_left M₀ 2)⟩
  choose k_seq hk_ge y₁ hy₁ y₂ hy₂ him_pos him_le using hstep_ex
  let w : ℕ → ℂ := fun m => z ^ (k_seq m) * (y₁ m - y₂ m)
  let q : ℕ → ℕ := fun m => if |(w m).im| < 1 then Nat.ceil (1 / |(w m).im|) else 1
  have hq_im_ge : ∀ m : ℕ, 1 ≤ (q m : ℝ) * |(w m).im| := by
    intro m
    have hp : 0 < |(w m).im| := him_pos m
    dsimp only [q]
    split_ifs with hlt
    · have hceil : 1 / |(w m).im| ≤ (Nat.ceil (1 / |(w m).im|) : ℝ) := Nat.le_ceil _
      have := mul_le_mul_of_nonneg_right hceil hp.le
      rwa [one_div_mul_cancel hp.ne'] at this
    · push Not at hlt
      rw [Nat.cast_one, one_mul]
      exact hlt
  have hq_im_le : ∀ m : ℕ, (q m : ℝ) * |(w m).im| ≤ M := by
    intro m
    have hp : 0 < |(w m).im| := him_pos m
    dsimp only [q]
    split_ifs with hlt
    · have hceil : (Nat.ceil (1 / |(w m).im|) : ℝ) < 1 / |(w m).im| + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hmul := mul_lt_mul_of_pos_right hceil hp
      have hcalc : (1 / |(w m).im| + 1) * |(w m).im| = 1 + |(w m).im| := by
        field_simp [hp.ne']
      rw [hcalc] at hmul
      linarith
    · rw [Nat.cast_one, one_mul]
      exact him_le m
  let s : ℕ → ℤ := fun m => -⌊(((q m : ℂ) * w m).re) / (n : ℝ)⌋
  let v : ℕ → ℂ := fun m => (q m : ℂ) * w m + (s m : ℂ) * (n : ℂ)
  let K_box : Set ℂ := {c : ℂ | 0 ≤ c.re ∧ c.re ≤ (n : ℝ) ∧ 1 ≤ |c.im| ∧ |c.im| ≤ M}
  have hv_mem : ∀ m : ℕ, v m ∈ K_box := by
    intro m
    have hre : (v m).re = ((q m : ℂ) * w m).re -
        (⌊(((q m : ℂ) * w m).re) / (n : ℝ)⌋ : ℝ) * (n : ℝ) := by
      simp [v, s]
      ring
    have him : (v m).im = (q m : ℝ) * (w m).im := by
      simp [v]
    have habsim : |(v m).im| = (q m : ℝ) * |(w m).im| := by
      rw [him, abs_mul, abs_of_nonneg (Nat.cast_nonneg (q m))]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hre]
      have hfl := Int.floor_le ((((q m : ℂ) * w m).re) / (n : ℝ))
      have := mul_le_mul_of_nonneg_right hfl hn_pos.le
      rw [div_mul_cancel₀ _ hn_pos.ne'] at this
      linarith
    · rw [hre]
      have hfl := Int.lt_floor_add_one ((((q m : ℂ) * w m).re) / (n : ℝ))
      have := mul_lt_mul_of_pos_right hfl hn_pos
      rw [div_mul_cancel₀ _ hn_pos.ne'] at this
      linarith
    · rw [habsim]; exact hq_im_ge m
    · rw [habsim]; exact hq_im_le m
  have hK_compact : IsCompact K_box := by
    have hK_closed : IsClosed K_box := by
      have h1c : IsClosed {c : ℂ | (0 : ℝ) ≤ c.re} :=
        isClosed_le continuous_const Complex.continuous_re
      have h2c : IsClosed {c : ℂ | c.re ≤ (n : ℝ)} :=
        isClosed_le Complex.continuous_re continuous_const
      have h3c : IsClosed {c : ℂ | (1 : ℝ) ≤ |c.im|} :=
        isClosed_le continuous_const (continuous_abs.comp Complex.continuous_im)
      have h4c : IsClosed {c : ℂ | |c.im| ≤ M} :=
        isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
      exact h1c.inter (h2c.inter (h3c.inter h4c))
    have hK_bdd : Bornology.IsBounded K_box := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨(n : ℝ) + M, fun c hc => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
      rw [abs_of_nonneg hc.1] at hle
      linarith [hc.2.1, hc.2.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  rcases hK_compact.tendsto_subseq hv_mem with ⟨v₀, hv₀_mem, φ, hφ_mono, hφ_tend⟩
  have hlocal_v : ∀ m : ℕ, ∀ x : ℂ, |x.im| + (n : ℝ) + M < r * ‖z‖ ^ (k_seq m) →
      x ∈ U₀ → (v m + x ∈ U₀ ∧ -v m + x ∈ U₀) := by
    intro m x hx_strip hxU
    have hk1 : 1 ≤ k_seq m := by have := hk_ge m; omega
    have hstep_pos : ∀ j : ℕ, j ≤ q m → x + (j : ℂ) * w m ∈ U₀ := by
      intro j
      induction j with
      | zero => intro _; simpa using hxU
      | succ j ih =>
        intro hj
        have hprev : x + (j : ℂ) * w m ∈ U₀ := ih (Nat.le_of_succ_le hj)
        set u : ℂ := x + (j : ℂ) * w m
        have hu_im : |u.im| + (n : ℝ) < r * ‖z‖ ^ (k_seq m) := by
          have him1 : u.im = x.im + (j : ℝ) * (w m).im := by simp [u]
          have htri : |u.im| ≤ |x.im| + (j : ℝ) * |(w m).im| := by
            rw [him1]
            calc |x.im + (j : ℝ) * (w m).im| ≤ |x.im| + |(j : ℝ) * (w m).im| := abs_add_le _ _
              _ = |x.im| + (j : ℝ) * |(w m).im| := by
                  rw [abs_mul, Nat.abs_cast]
          have hjle : (j : ℝ) * |(w m).im| ≤ M := by
            calc (j : ℝ) * |(w m).im| ≤ (q m : ℝ) * |(w m).im| :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_succ_le hj)) (abs_nonneg _)
              _ ≤ M := hq_im_le m
          linarith
        have huw_im : |(u + w m).im| + (n : ℝ) < r * ‖z‖ ^ (k_seq m) := by
          have him1 : (u + w m).im = x.im + ((j + 1 : ℕ) : ℝ) * (w m).im := by
            simp [u]; ring
          have htri : |(u + w m).im| ≤ |x.im| + ((j + 1 : ℕ) : ℝ) * |(w m).im| := by
            rw [him1]
            calc |x.im + ((j + 1 : ℕ) : ℝ) * (w m).im|
                ≤ |x.im| + |((j + 1 : ℕ) : ℝ) * (w m).im| := abs_add_le _ _
              _ = |x.im| + ((j + 1 : ℕ) : ℝ) * |(w m).im| := by
                  rw [abs_mul, Nat.abs_cast]
          have hjle : ((j + 1 : ℕ) : ℝ) * |(w m).im| ≤ M := by
            calc ((j + 1 : ℕ) : ℝ) * |(w m).im| ≤ (q m : ℝ) * |(w m).im| :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (abs_nonneg _)
              _ ≤ M := hq_im_le m
          linarith
        have h1_u := (hloc (k_seq m) hk1 (y₁ m) (hy₁ m) u hu_im).mp hprev
        have hrew : z ^ (k_seq m) * y₂ m + (u + w m) = z ^ (k_seq m) * y₁ m + u := by
          dsimp only [w]; ring
        have h2_u : u + w m ∈ U₀ :=
          (hloc (k_seq m) hk1 (y₂ m) (hy₂ m) (u + w m) huw_im).mpr (by rw [hrew]; exact h1_u)
        have hnext : x + ((j + 1 : ℕ) : ℂ) * w m = u + w m := by
          dsimp only [u]; push_cast; ring
        rw [hnext]
        exact h2_u
    have hstep_neg : ∀ j : ℕ, j ≤ q m → x - (j : ℂ) * w m ∈ U₀ := by
      intro j
      induction j with
      | zero => intro _; simpa using hxU
      | succ j ih =>
        intro hj
        have hprev : x - (j : ℂ) * w m ∈ U₀ := ih (Nat.le_of_succ_le hj)
        set u : ℂ := x - (j : ℂ) * w m
        have hu_im : |u.im| + (n : ℝ) < r * ‖z‖ ^ (k_seq m) := by
          have him1 : u.im = x.im - (j : ℝ) * (w m).im := by simp [u]
          have htri : |u.im| ≤ |x.im| + (j : ℝ) * |(w m).im| := by
            rw [him1]
            calc |x.im - (j : ℝ) * (w m).im| ≤ |x.im| + |(j : ℝ) * (w m).im| := abs_sub _ _
              _ = |x.im| + (j : ℝ) * |(w m).im| := by
                  rw [abs_mul, Nat.abs_cast]
          have hjle : (j : ℝ) * |(w m).im| ≤ M := by
            calc (j : ℝ) * |(w m).im| ≤ (q m : ℝ) * |(w m).im| :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_succ_le hj)) (abs_nonneg _)
              _ ≤ M := hq_im_le m
          linarith
        have huw_im : |(u - w m).im| + (n : ℝ) < r * ‖z‖ ^ (k_seq m) := by
          have him1 : (u - w m).im = x.im - ((j + 1 : ℕ) : ℝ) * (w m).im := by
            simp [u]; ring
          have htri : |(u - w m).im| ≤ |x.im| + ((j + 1 : ℕ) : ℝ) * |(w m).im| := by
            rw [him1]
            calc |x.im - ((j + 1 : ℕ) : ℝ) * (w m).im|
                ≤ |x.im| + |((j + 1 : ℕ) : ℝ) * (w m).im| := abs_sub _ _
              _ = |x.im| + ((j + 1 : ℕ) : ℝ) * |(w m).im| := by
                  rw [abs_mul, Nat.abs_cast]
          have hjle : ((j + 1 : ℕ) : ℝ) * |(w m).im| ≤ M := by
            calc ((j + 1 : ℕ) : ℝ) * |(w m).im| ≤ (q m : ℝ) * |(w m).im| :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (abs_nonneg _)
              _ ≤ M := hq_im_le m
          linarith
        have h2_u := (hloc (k_seq m) hk1 (y₂ m) (hy₂ m) u hu_im).mp hprev
        have hrew : z ^ (k_seq m) * y₁ m + (u - w m) = z ^ (k_seq m) * y₂ m + u := by
          dsimp only [w]; ring
        have h1_u : u - w m ∈ U₀ :=
          (hloc (k_seq m) hk1 (y₁ m) (hy₁ m) (u - w m) huw_im).mpr (by rw [hrew]; exact h2_u)
        have hnext : x - ((j + 1 : ℕ) : ℂ) * w m = u - w m := by
          dsimp only [u]; push_cast; ring
        rw [hnext]
        exact h1_u
    constructor
    · have hqU := hstep_pos (q m) le_rfl
      have hrew : v m + x = (s m : ℂ) * (n : ℂ) + (x + (q m : ℂ) * w m) := by
        dsimp only [v]; ring
      rw [hrew]
      exact (z_period_int hper (s m) (x + (q m : ℂ) * w m)).mp hqU
    · have hqU := hstep_neg (q m) le_rfl
      have hrew : -v m + x = (-(s m) : ℤ) * (n : ℂ) + (x - (q m : ℂ) * w m) := by
        dsimp only [v]; push_cast; ring
      rw [hrew]
      exact (z_period_int hper (-(s m)) (x - (q m : ℂ) * w m)).mp hqU
  have hmem_add : ∀ x ∈ U₀, v₀ + x ∈ U₀ ∧ -v₀ + x ∈ U₀ := by
    intro x hxU
    have htend_pow : Tendsto (fun j : ℕ => r * ‖z‖ ^ j) atTop atTop :=
      Tendsto.const_mul_atTop hr (tendsto_pow_atTop_atTop_of_one_lt h1)
    rcases (tendsto_atTop.mp htend_pow (|x.im| + (n : ℝ) + M + 1)).exists_forall_of_atTop with
      ⟨J, hJ⟩
    have hev : ∀ j ≥ J, v (φ j) + x ∈ U₀ ∧ -v (φ j) + x ∈ U₀ := by
      intro j hj
      have hkj : j ≤ k_seq (φ j) := le_trans (hφ_mono.id_le j) (Nat.le_of_succ_le (hk_ge (φ j)))
      have hpow_le : r * ‖z‖ ^ j ≤ r * ‖z‖ ^ (k_seq (φ j)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hkj) hr.le
      have hstrip : |x.im| + (n : ℝ) + M < r * ‖z‖ ^ (k_seq (φ j)) := by
        have := hJ j hj
        linarith
      exact hlocal_v (φ j) x hstrip hxU
    constructor
    · have htend1 : Tendsto (fun j => v (φ j) + x) atTop (nhds (v₀ + x)) :=
        hφ_tend.add tendsto_const_nhds
      exact hU₀_closed.mem_of_tendsto htend1 (eventually_atTop.mpr ⟨J, fun j hj => (hev j hj).1⟩)
    · have htend2 : Tendsto (fun j => -v (φ j) + x) atTop (nhds (-v₀ + x)) :=
        hφ_tend.neg.add tendsto_const_nhds
      exact hU₀_closed.mem_of_tendsto htend2 (eventually_atTop.mpr ⟨J, fun j hj => (hev j hj).2⟩)
  refine ⟨v₀, ?_, ?_⟩
  · intro h0
    have hge := hv₀_mem.2.2.1
    rw [h0, abs_zero] at hge
    linarith
  · ext x
    simp only [mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hmem_add u hu).1
    · intro hx
      exact ⟨-v₀ + x, (hmem_add x hx).2, by ring⟩
