import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2

section Hermite

open Complex Metric Set Filter Topology

private theorem exists_eq_prod_mul : ∀ (s : Multiset ℂ) {F : ℂ → ℂ}, Differentiable ℂ F →
    (∀ c, (s.count c : ℕ∞) ≤ analyticOrderAt F c) →
      ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = (s.map fun b => z - b).prod * G z := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro F hF _
    exact ⟨F, hF, fun z => by simp⟩
  | cons b s ih =>
    intro F hF h
    have hFb : F b = 0 := by
      apply apply_eq_zero_of_analyticOrderAt_ne_zero
      intro h0
      have := h b
      rw [h0, Multiset.count_cons_self] at this
      simp at this
    have hG₁ : Differentiable ℂ (dslope F b) := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope (isOpen_univ.mem_nhds (mem_univ b))).mpr
        hF.differentiableOn
    have heq : ∀ z, F z = (z - b) * dslope F b z := fun z => by
      have := sub_smul_dslope F b z
      rw [hFb, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hfun : F = (· - b) * dslope F b := funext heq
    have hord : ∀ c, (s.count c : ℕ∞) ≤ analyticOrderAt (dslope F b) c := by
      intro c
      have hmul : analyticOrderAt F c
          = analyticOrderAt (· - b) c + analyticOrderAt (dslope F b) c := by
        conv_lhs => rw [hfun]
        exact analyticOrderAt_mul (by fun_prop) (hG₁.analyticAt c)
      have hc := h c
      rw [hmul] at hc
      by_cases hcb : c = b
      · subst hcb
        rw [Multiset.count_cons_self, analyticOrderAt_id_sub_const_self] at hc
        push_cast at hc
        rw [add_comm] at hc
        exact (ENat.add_le_add_iff_left ENat.one_ne_top).mp hc
      · rw [Multiset.count_cons_of_ne hcb, analyticOrderAt_id_sub_const_of_ne hcb, zero_add]
          at hc
        exact hc
    obtain ⟨G, hG, hGeq⟩ := ih hG₁ hord
    refine ⟨G, hG, fun z => ?_⟩
    rw [heq z, hGeq z, Multiset.map_cons, Multiset.prod_cons]
    ring

private theorem norm_prod_sub (s : Multiset ℂ) (w : ℂ) :
    ‖(s.map fun b => w - b).prod‖ = (s.map fun b => ‖w - b‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, Multiset.map_cons,
      Multiset.prod_cons]

private theorem pow_card_le_prod_norm_sub (s : Multiset ℂ) (w : ℂ) {d : ℝ} (hd : 0 < d)
    (h : ∀ b ∈ s, d ≤ ‖w - b‖) : d ^ Multiset.card s ≤ (s.map fun b => ‖w - b‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, mul_comm]
    exact mul_le_mul (h b (Multiset.mem_cons_self b s))
      (ih fun c hc => h c (Multiset.mem_cons_of_mem hc)) (by positivity)
      (hd.le.trans (h b (Multiset.mem_cons_self b s)))

private theorem norm_le_of_zeros {F : ℂ → ℂ} (hF : Differentiable ℂ F) (s : Multiset ℂ)
    (hs : ∀ c, (s.count c : ℕ∞) ≤ analyticOrderAt F c) {r M d : ℝ} (hd : 0 < d)
    (hM : ∀ w ∈ sphere (0 : ℂ) r, ‖F w‖ ≤ M)
    (hdist : ∀ w ∈ sphere (0 : ℂ) r, ∀ b ∈ s, d ≤ ‖w - b‖) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖F z‖ * d ^ Multiset.card s ≤ (s.map fun b => ‖z - b‖).prod * M := by
  obtain ⟨G, hG, hGeq⟩ := exists_eq_prod_mul s hF hs
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have hM0 : 0 ≤ M := by
    have hw : (r : ℂ) ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact (norm_nonneg _).trans (hM _ hw)
  have hnp : ∀ w : ℂ, ‖(s.map fun b => w - b).prod‖ = (s.map fun b => ‖w - b‖).prod :=
    norm_prod_sub s
  have hGs : ∀ w ∈ sphere (0 : ℂ) r, ‖G w‖ ≤ M / d ^ Multiset.card s := by
    intro w hw
    have hprod : d ^ Multiset.card s ≤ (s.map fun b => ‖w - b‖).prod :=
      pow_card_le_prod_norm_sub s w hd (hdist w hw)
    have h1 := hM w hw
    rw [hGeq w, norm_mul, hnp] at h1
    rw [le_div_iff₀ (by positivity)]
    calc ‖G w‖ * d ^ Multiset.card s ≤ ‖G w‖ * (s.map fun b => ‖w - b‖).prod :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = (s.map fun b => ‖w - b‖).prod * ‖G w‖ := mul_comm _ _
      _ ≤ M := h1
  have hGz : ‖G z‖ ≤ M / d ^ Multiset.card s := by
    rcases hr.eq_or_lt with h0 | h0
    · have hz0 : z = 0 := by
        rw [← norm_eq_zero]
        exact le_antisymm (h0 ▸ hz) (norm_nonneg _)
      exact hGs z (by rw [mem_sphere_zero_iff_norm, hz0, norm_zero, h0])
    · exact norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) isBounded_ball
        hG.diffContOnCl (fun w hw => hGs w (frontier_ball_subset_sphere hw))
        (by rw [closure_ball _ h0.ne']; exact mem_closedBall_zero_iff.mpr hz)
  rw [hGeq z, norm_mul, hnp]
  have hpz : 0 ≤ (s.map fun b => ‖z - b‖).prod :=
    Multiset.prod_nonneg fun x hx => by
      obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx
      exact norm_nonneg _
  calc (s.map fun b => ‖z - b‖).prod * ‖G z‖ * d ^ Multiset.card s
      = (s.map fun b => ‖z - b‖).prod * (‖G z‖ * d ^ Multiset.card s) := by ring
    _ ≤ (s.map fun b => ‖z - b‖).prod * M := by
        refine mul_le_mul_of_nonneg_left ?_ hpz
        rw [← le_div_iff₀ (by positivity)]
        exact hGz

private noncomputable def taylorAt (g : ℂ → ℂ) (a : ℂ) (T : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range T, (z - a) ^ i / i.factorial * iteratedDeriv i g a

private theorem differentiable_taylorAt (g : ℂ → ℂ) (a : ℂ) (T : ℕ) :
    Differentiable ℂ (taylorAt g a T) := by
  unfold taylorAt
  fun_prop

private theorem exists_taylor_remainder {g : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ g a) (T : ℕ) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F a ∧ ∀ z, g z = taylorAt g a T z + (z - a) ^ T * F z := by
  have hg₀ : AnalyticAt ℂ (fun w => g (a + w)) 0 := by
    have h1 : AnalyticAt ℂ (fun w : ℂ => a + w) 0 := by fun_prop
    exact AnalyticAt.comp_of_eq hg h1 (by simp)
  obtain ⟨F₀, hF₀, hF⟩ := hg₀.exists_eq_sum_add_pow_mul T
  refine ⟨fun z => F₀ (z - a), ?_, fun z => ?_⟩
  · have h1 : AnalyticAt ℂ (fun z : ℂ => z - a) a := by fun_prop
    exact AnalyticAt.comp_of_eq hF₀ h1 (by simp)
  · have := hF (z - a)
    rw [show a + (z - a) = z by ring] at this
    rw [this]
    unfold taylorAt
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, iteratedDeriv_comp_const_add]
    simp

private def VanishTo (T : ℕ) (a : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ ∀ᶠ z in 𝓝 a, f z = (z - a) ^ T * g z

private theorem VanishTo.add {T : ℕ} {a : ℂ} {f₁ f₂ : ℂ → ℂ} (h₁ : VanishTo T a f₁)
    (h₂ : VanishTo T a f₂) : VanishTo T a fun z => f₁ z + f₂ z := by
  obtain ⟨g₁, hg₁, e₁⟩ := h₁
  obtain ⟨g₂, hg₂, e₂⟩ := h₂
  refine ⟨fun z => g₁ z + g₂ z, hg₁.add hg₂, ?_⟩
  filter_upwards [e₁, e₂] with z h1 h2
  rw [h1, h2]
  ring

private theorem VanishTo.sub {T : ℕ} {a : ℂ} {f₁ f₂ : ℂ → ℂ} (h₁ : VanishTo T a f₁)
    (h₂ : VanishTo T a f₂) : VanishTo T a fun z => f₁ z - f₂ z := by
  obtain ⟨g₁, hg₁, e₁⟩ := h₁
  obtain ⟨g₂, hg₂, e₂⟩ := h₂
  refine ⟨fun z => g₁ z - g₂ z, hg₁.sub hg₂, ?_⟩
  filter_upwards [e₁, e₂] with z h1 h2
  rw [h1, h2]
  ring

private theorem VanishTo.sum {T : ℕ} {a : ℂ} {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, VanishTo T a (f i)) : VanishTo T a fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, analyticAt_const, Filter.Eventually.of_forall fun z => by simp⟩
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have := h1.add h2
    simpa only [Finset.sum_insert hi] using this

private theorem VanishTo.le_order {T : ℕ} {a : ℂ} {f : ℂ → ℂ} (h : VanishTo T a f)
    (hf : AnalyticAt ℂ f a) : (T : ℕ∞) ≤ analyticOrderAt f a := by
  obtain ⟨g, hg, e⟩ := h
  exact (natCast_le_analyticOrderAt hf).mpr ⟨g, hg, by simpa only [smul_eq_mul] using e⟩

variable {ι : Type*} [DecidableEq ι] (I : Finset ι) (a : ι → ℂ) (T : ℕ)

private noncomputable def hermQ (x : ι) (z : ℂ) : ℂ := ∏ x' ∈ I.erase x, (z - a x') ^ T

private theorem differentiable_hermQ (x : ι) : Differentiable ℂ (hermQ I a T x) := by
  unfold hermQ
  fun_prop

private noncomputable def hermV (φ : ℂ → ℂ) (x : ι) : ℂ → ℂ :=
  taylorAt (fun z => taylorAt φ (a x) T z / hermQ I a T x z) (a x) T

private noncomputable def hermH (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ x ∈ I, hermQ I a T x z * hermV I a T φ x z

private theorem differentiable_hermH (φ : ℂ → ℂ) : Differentiable ℂ (hermH I a T φ) := by
  unfold hermH
  have h1 : ∀ x, Differentiable ℂ (hermV I a T φ x) := fun x => differentiable_taylorAt _ _ _
  have h2 : ∀ x, Differentiable ℂ (hermQ I a T x) := differentiable_hermQ I a T
  fun_prop

private theorem vanishTo_sub_hermH {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) {x : ι} (hx : x ∈ I)
    (hQ : hermQ I a T x (a x) ≠ 0) :
    VanishTo T (a x) fun z => φ z - hermH I a T φ z := by
  obtain ⟨F₁, hF₁, e₁⟩ := exists_taylor_remainder (hφ.analyticAt (a x)) T
  have h1 : VanishTo T (a x) fun z => φ z - taylorAt φ (a x) T z :=
    ⟨F₁, hF₁, Filter.Eventually.of_forall fun z => by dsimp only; rw [e₁ z]; ring⟩
  have hψ : AnalyticAt ℂ (fun z => taylorAt φ (a x) T z / hermQ I a T x z) (a x) :=
    ((differentiable_taylorAt φ (a x) T).analyticAt _).div
      ((differentiable_hermQ I a T x).analyticAt _) hQ
  obtain ⟨F₂, hF₂, e₂⟩ := exists_taylor_remainder hψ T
  have h2 : VanishTo T (a x) fun z =>
      taylorAt φ (a x) T z - hermQ I a T x z * hermV I a T φ x z := by
    refine ⟨fun z => hermQ I a T x z * F₂ z,
      ((differentiable_hermQ I a T x).analyticAt _).mul hF₂, ?_⟩
    have hne : ∀ᶠ z in 𝓝 (a x), hermQ I a T x z ≠ 0 :=
      (differentiable_hermQ I a T x).continuous.continuousAt.eventually_ne hQ
    filter_upwards [hne] with z hz
    have e := e₂ z
    have hτ : taylorAt φ (a x) T z
        = hermQ I a T x z * (taylorAt φ (a x) T z / hermQ I a T x z) := by
      rw [mul_div_cancel₀ _ hz]
    rw [hτ, e]
    unfold hermV
    ring
  have h3 : VanishTo T (a x) fun z =>
      ∑ x' ∈ I.erase x, hermQ I a T x' z * hermV I a T φ x' z := by
    refine VanishTo.sum _ fun x' hx' => ?_
    have hmem : x ∈ I.erase x' :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hx').symm, hx⟩
    refine ⟨fun z => (∏ x'' ∈ (I.erase x').erase x, (z - a x'') ^ T) * hermV I a T φ x' z,
      ?_, Filter.Eventually.of_forall fun z => ?_⟩
    · have hd : Differentiable ℂ fun z : ℂ =>
          (∏ x'' ∈ (I.erase x').erase x, (z - a x'') ^ T) * hermV I a T φ x' z := by
        have h1 : Differentiable ℂ (hermV I a T φ x') := differentiable_taylorAt _ _ _
        fun_prop
      exact hd.analyticAt _
    · unfold hermQ
      dsimp only
      rw [← Finset.mul_prod_erase (I.erase x') (fun x'' => (z - a x'') ^ T) hmem]
      ring
  have := (h1.add h2).sub h3
  refine (show (fun z => φ z - hermH I a T φ z) = _ from ?_) ▸ this
  funext z
  unfold hermH
  rw [← Finset.add_sum_erase I _ hx]
  ring

variable {I a T}

private theorem norm_taylorAt_le {φ : ℂ → ℂ} {c : ℂ} {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ i < T, ‖iteratedDeriv i φ c‖ ≤ δ) {ξ : ℂ} (hξ : ‖ξ - c‖ ≤ ρ) :
    ‖taylorAt φ c T ξ‖ ≤ δ * Real.exp ρ := by
  unfold taylorAt
  calc ‖∑ i ∈ Finset.range T, (ξ - c) ^ i / i.factorial * iteratedDeriv i φ c‖
      ≤ ∑ i ∈ Finset.range T, ρ ^ i / i.factorial * δ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        exact mul_le_mul (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hξ i) (Nat.cast_nonneg _))
          (hδ i (Finset.mem_range.mp hi)) (norm_nonneg _) (by positivity)
    _ = δ * ∑ i ∈ Finset.range T, ρ ^ i / i.factorial := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ δ * Real.exp ρ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hρ T) hδ0

private theorem norm_hermH_le {φ : ℂ → ℂ} {ρ D δ L : ℝ} (hρ : 0 < ρ) (hD0 : 0 < D)
    (hD : ∀ x ∈ I, ∀ ξ ∈ closedBall (a x) ρ, D ≤ ‖hermQ I a T x ξ‖) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x ∈ I, ∀ i < T, ‖iteratedDeriv i φ (a x)‖ ≤ δ) (hL : ρ ≤ L) {w : ℂ}
    (hw : ∀ x ∈ I, ‖w - a x‖ ≤ L) :
    ‖hermH I a T φ w‖ ≤ I.card
      * (L ^ (T * (I.card - 1)) * (T * (δ * Real.exp ρ / D) * (L / ρ) ^ T)) := by
  have hL0 : 0 ≤ L := hρ.le.trans hL
  have hB : 1 ≤ L / ρ := (one_le_div hρ).mpr hL
  set C : ℝ := δ * Real.exp ρ / D with hC
  have hC0 : 0 ≤ C := by positivity
  unfold hermH
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [norm_mul]
  have hQw : ‖hermQ I a T x w‖ ≤ L ^ (T * (I.card - 1)) := by
    unfold hermQ
    have hpow : L ^ (T * (I.card - 1)) = ∏ _x' ∈ I.erase x, L ^ T := by
      rw [Finset.prod_const, Finset.card_erase_of_mem hx, ← pow_mul]
    rw [norm_prod, hpow]
    refine Finset.prod_le_prod (fun x' _ => norm_nonneg ((w - a x') ^ T)) fun x' hx' => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw x' (Finset.mem_of_mem_erase hx')) T
  set ψ : ℂ → ℂ := fun z => taylorAt φ (a x) T z / hermQ I a T x z with hψ
  have hQne : ∀ ξ ∈ closedBall (a x) ρ, hermQ I a T x ξ ≠ 0 := fun ξ hξ h0 => by
    have := hD x hx ξ hξ
    rw [h0, norm_zero] at this
    linarith
  have hdiff : DifferentiableOn ℂ ψ (closedBall (a x) ρ) := fun ξ hξ =>
    (((differentiable_taylorAt φ (a x) T).differentiableAt).div
      ((differentiable_hermQ I a T x).differentiableAt) (hQne ξ hξ)).differentiableWithinAt
  have hsphere : ∀ ξ ∈ sphere (a x) ρ, ‖ψ ξ‖ ≤ C := by
    intro ξ hξ
    have hξ' : ξ ∈ closedBall (a x) ρ := sphere_subset_closedBall hξ
    rw [hψ, norm_div]
    exact div_le_div₀ (by positivity)
      (norm_taylorAt_le hρ.le hδ0 (hδ x hx) (by simpa [dist_eq_norm] using hξ')) hD0
      (hD x hx ξ hξ')
  have hcauchy : ∀ j, ‖iteratedDeriv j ψ (a x)‖ ≤ j.factorial * C / ρ ^ j := fun j =>
    norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ
      (hdiff.diffContOnCl_ball subset_rfl) hsphere
  have hVw : ‖hermV I a T φ x w‖ ≤ T * C * (L / ρ) ^ T := by
    unfold hermV taylorAt
    calc ‖∑ j ∈ Finset.range T, (w - a x) ^ j / j.factorial * iteratedDeriv j ψ (a x)‖
        ≤ ∑ _j ∈ Finset.range T, C * (L / ρ) ^ T := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
          have hj' := Finset.mem_range.mp hj
          have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
          have h1 : ‖w - a x‖ ^ j / j.factorial * ‖iteratedDeriv j ψ (a x)‖
              ≤ ‖w - a x‖ ^ j / j.factorial * (j.factorial * C / ρ ^ j) :=
            mul_le_mul_of_nonneg_left (hcauchy j) (by positivity)
          have h2 : ‖w - a x‖ ^ j / j.factorial * (j.factorial * C / ρ ^ j)
              = C * (‖w - a x‖ / ρ) ^ j := by
            rw [div_pow]
            field_simp
          have h3 : (‖w - a x‖ / ρ) ^ j ≤ (L / ρ) ^ T :=
            (pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right (hw x hx) hρ.le) j).trans
              (pow_le_pow_right₀ hB hj'.le)
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left h3 hC0)
      _ = T * C * (L / ρ) ^ T := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  exact mul_le_mul hQw hVw (norm_nonneg _) (by positivity)

private theorem prod_norm_sub_le_pow (s : Multiset ℂ) (z : ℂ) {L : ℝ} (h : ∀ b ∈ s, ‖z - b‖ ≤ L) :
    (s.map fun b => ‖z - b‖).prod ≤ L ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, mul_comm]
    have hprod : 0 ≤ (s.map fun b => ‖z - b‖).prod :=
      Multiset.prod_nonneg fun y hy => by
        obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp hy
        exact norm_nonneg _
    exact mul_le_mul (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))
      (h b (Multiset.mem_cons_self b s)) (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans (h b (Multiset.mem_cons_self b s))) _)

private theorem norm_le_of_small_jets {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (hinj : Set.InjOn a I)
    {ρ D δ L r d M Lz : ℝ} (hρ : 0 < ρ) (hD0 : 0 < D)
    (hD : ∀ x ∈ I, ∀ ξ ∈ closedBall (a x) ρ, D ≤ ‖hermQ I a T x ξ‖) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x ∈ I, ∀ i < T, ‖iteratedDeriv i φ (a x)‖ ≤ δ) (hL : ρ ≤ L)
    (hLr : ∀ w : ℂ, ‖w‖ ≤ r → ∀ x ∈ I, ‖w - a x‖ ≤ L) (hd : 0 < d)
    (hdr : ∀ w ∈ sphere (0 : ℂ) r, ∀ x ∈ I, d ≤ ‖w - a x‖)
    (hM : ∀ w ∈ sphere (0 : ℂ) r, ‖φ w‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r)
    (hLz : ∀ x ∈ I, ‖z - a x‖ ≤ Lz) :
    ‖φ z‖ ≤ I.card * (L ^ (T * (I.card - 1)) * (T * (δ * Real.exp ρ / D) * (L / ρ) ^ T))
      + (Lz / d) ^ (T * I.card) * (M + I.card
        * (L ^ (T * (I.card - 1)) * (T * (δ * Real.exp ρ / D) * (L / ρ) ^ T))) := by
  set E : ℝ := I.card * (L ^ (T * (I.card - 1)) * (T * (δ * Real.exp ρ / D) * (L / ρ) ^ T))
    with hE
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have hH : ∀ w : ℂ, ‖w‖ ≤ r → ‖hermH I a T φ w‖ ≤ E := fun w hw =>
    norm_hermH_le hρ hD0 hD hδ0 hδ hL (hLr w hw)
  set F : ℂ → ℂ := fun z => φ z - hermH I a T φ z with hF
  have hFd : Differentiable ℂ F := hφ.sub (differentiable_hermH I a T φ)
  set s : Multiset ℂ := T • (I.val.map a) with hs
  have hnd : (I.val.map a).Nodup :=
    Multiset.Nodup.map_on (fun x hx y hy h => hinj hx hy h) I.nodup
  have hcount : ∀ c, (s.count c : ℕ∞) ≤ analyticOrderAt F c := by
    intro c
    rw [hs, Multiset.count_nsmul]
    by_cases hc : c ∈ I.val.map a
    · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hc
      rw [Multiset.count_eq_one_of_mem hnd hc, mul_one]
      have hQ : hermQ I a T x (a x) ≠ 0 := fun h0 => by
        have := hD x hx (a x) (mem_closedBall_self hρ.le)
        rw [h0, norm_zero] at this
        linarith
      exact (vanishTo_sub_hermH I a T hφ hx hQ).le_order (hFd.analyticAt _)
    · rw [Multiset.count_eq_zero_of_notMem hc, mul_zero]
      simp
  have hcard : Multiset.card s = T * I.card := by
    rw [hs, Multiset.card_nsmul, Multiset.card_map, Finset.card_val]
  have hmem : ∀ b ∈ s, ∃ x ∈ I, a x = b := fun b hb => by
    have := Multiset.mem_of_mem_nsmul hb
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp this
    exact ⟨x, hx, rfl⟩
  have hFs : ∀ w ∈ sphere (0 : ℂ) r, ‖F w‖ ≤ M + E := fun w hw => by
    have hwn : ‖w‖ ≤ r := (mem_sphere_zero_iff_norm.mp hw).le
    exact (norm_sub_le _ _).trans (add_le_add (hM w hw) (hH w hwn))
  have hME : 0 ≤ M + E := by
    have hw : (r : ℂ) ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact (norm_nonneg _).trans (hFs _ hw)
  have hmain := norm_le_of_zeros hFd s hcount hd hFs
    (fun w hw b hb => by
      obtain ⟨x, hx, rfl⟩ := hmem b hb
      exact hdr w hw x hx) hz
  have hprod := prod_norm_sub_le_pow s z (L := Lz) fun b hb => by
    obtain ⟨x, hx, rfl⟩ := hmem b hb
    exact hLz x hx
  rw [hcard] at hmain hprod
  have hFz : ‖F z‖ ≤ (Lz / d) ^ (T * I.card) * (M + E) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact hmain.trans (mul_le_mul_of_nonneg_right hprod hME)
  have hφz : φ z = F z + hermH I a T φ z := by rw [hF]; ring
  rw [hφz]
  exact (norm_add_le _ _).trans (by linarith [hH z hz])

end Hermite

section Liouville

open Polynomial

private noncomputable abbrev toC (p : Polynomial ℤ) : Polynomial ℂ :=
  p.map (Int.castRingHom ℂ)

private theorem aeval_eq_eval_toC (p : Polynomial ℤ) (z : ℂ) :
    aeval z p = (toC p).eval z := by
  rw [aeval_def, eval₂_eq_eval_map]
  rfl

private theorem natDegree_toC (p : Polynomial ℤ) : (toC p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective Int.cast_injective p

private theorem norm_coeff_toC (p : Polynomial ℤ) (i : ℕ) :
    ‖(toC p).coeff i‖ = |(p.coeff i : ℝ)| := by
  rw [coeff_map, eq_intCast, Complex.norm_intCast]

private theorem one_le_prod_map {α : Type*} (s : Multiset α) (f : α → ℝ) (hf : ∀ a, 1 ≤ f a) :
    1 ≤ (s.map f).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hf a) ih

private theorem prod_map_nonneg {α : Type*} (s : Multiset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ (s.map f).prod :=
  Multiset.prod_nonneg fun x hx => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
    exact hf a

private theorem prod_map_le_prod_map {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hfg : ∀ a, f a ≤ g a) : (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (hfg a) ih (prod_map_nonneg s f hf) ((hf a).trans (hfg a))

private theorem prod_map_le_of_le {α : Type*} {s t : Multiset α} (h : s ≤ t) (f : α → ℝ)
    (hf : ∀ a, 1 ≤ f a) : (s.map f).prod ≤ (t.map f).prod := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.map_add, Multiset.prod_add]
  exact le_mul_of_one_le_right (prod_map_nonneg s f fun a => zero_le_one.trans (hf a))
    (one_le_prod_map u f hf)

private theorem prod_map_const_mul_pow {α : Type*} (s : Multiset α) (c : ℝ) (f : α → ℝ) (M : ℕ) :
    (s.map fun a => c * f a ^ M).prod = c ^ Multiset.card s * (s.map f).prod ^ M := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, Multiset.map_cons,
      Multiset.prod_cons]
    ring

private theorem norm_prod_map {α : Type*} (s : Multiset α) (f : α → ℂ) :
    ‖(s.map f).prod‖ = (s.map fun a => ‖f a‖).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, Multiset.map_cons,
      Multiset.prod_cons]

private theorem norm_aeval_le_l1 (R : Polynomial ℤ) {M : ℕ} (hM : R.natDegree ≤ M) {A : ℝ}
    (hA : ∑ i ∈ Finset.range (M + 1), |(R.coeff i : ℝ)| ≤ A) (z : ℂ) :
    ‖aeval z R‖ ≤ A * max 1 ‖z‖ ^ M := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hM)]
  calc ‖∑ i ∈ Finset.range (M + 1), R.coeff i • z ^ i‖
      ≤ ∑ i ∈ Finset.range (M + 1), |(R.coeff i : ℝ)| * max 1 ‖z‖ ^ M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast, norm_pow]
        have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : ‖z‖ ^ i ≤ max 1 ‖z‖ ^ M :=
          (pow_le_pow_left₀ (norm_nonneg z) (le_max_right _ _) i).trans
            (pow_le_pow_right₀ (le_max_left _ _) hi')
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (M + 1), |(R.coeff i : ℝ)|) * max 1 ‖z‖ ^ M := by
        rw [Finset.sum_mul]
    _ ≤ A * max 1 ‖z‖ ^ M := mul_le_mul_of_nonneg_right hA (by positivity)

private theorem aeval_ne_zero_of_root {p R : Polynomial ℤ} (hp : Irreducible p)
    (hn : p.natDegree ≠ 0) {ξ : ℂ} (hξ : aeval ξ p = 0) (hR : aeval ξ R ≠ 0)
    {η : ℂ} (hη : aeval η p = 0) : aeval η R ≠ 0 := by
  have hprim : p.IsPrimitive := hp.isPrimitive hn
  have hq : Irreducible (p.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hp
  have hev : ∀ (q : Polynomial ℤ) (z : ℂ), aeval z (q.map (Int.castRingHom ℚ)) = aeval z q :=
    fun q z => aeval_map_algebraMap ℚ z q
  have hcop : IsCoprime (p.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) := by
    rw [hq.coprime_iff_not_dvd]
    rintro ⟨c, hc⟩
    apply hR
    rw [← hev R ξ, hc, map_mul, hev p ξ, hξ, zero_mul]
  obtain ⟨u, v, huv⟩ := hcop
  intro h0
  have := congrArg (aeval η) huv
  rw [map_add, map_mul, map_mul, hev p η, hev R η, hη, h0, mul_zero, mul_zero, add_zero,
    map_one] at this
  exact zero_ne_one this

private theorem liouville_mahler {p R : Polynomial ℤ} (hp : Irreducible p) (hn : p.natDegree ≠ 0)
    {ξ : ℂ} (hξ : aeval ξ p = 0) (hR : aeval ξ R ≠ 0) {M : ℕ} (hM : R.natDegree ≤ M) {A : ℝ}
    (hA : ∑ i ∈ Finset.range (M + 1), |(R.coeff i : ℝ)| ≤ A) :
    1 ≤ ‖aeval ξ R‖ * (A ^ (p.natDegree - 1) * (toC p).mahlerMeasure ^ M) := by
  have hA0 : 0 ≤ A := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hA
  have hsplit : (toC p).Splits := IsAlgClosed.splits _
  have hp0 : toC p ≠ 0 := fun h => hn (by rw [← natDegree_toC, h, natDegree_zero])
  have hres := resultant_eq_prod_eval (toC p) (toC R) M (natDegree_map_le.trans hM) hsplit
  rw [natDegree_toC, resultant_map_map] at hres
  have hne : ((p.resultant R p.natDegree M : ℤ) : ℂ) ≠ 0 := by
    rw [eq_intCast] at hres
    rw [hres]
    refine mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp0)) (Multiset.prod_ne_zero ?_)
    intro h0
    obtain ⟨η, hη, hη0⟩ := Multiset.mem_map.mp h0
    have hη' : aeval η p = 0 := by
      rw [aeval_eq_eval_toC]
      exact (mem_roots hp0).mp hη
    exact aeval_ne_zero_of_root hp hn hξ hR hη' (by rw [aeval_eq_eval_toC]; exact hη0)
  have hge : (1 : ℝ) ≤ ‖((p.resultant R p.natDegree M : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have : (p.resultant R p.natDegree M : ℤ) ≠ 0 := fun h => hne (by rw [h, Int.cast_zero])
    exact_mod_cast Int.one_le_abs this
  rw [eq_intCast] at hres
  rw [hres, norm_mul, norm_pow] at hge
  have hmem : ξ ∈ (toC p).roots := by
    rw [mem_roots hp0, IsRoot, ← aeval_eq_eval_toC]
    exact hξ
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  have hcard : Multiset.card t = p.natDegree - 1 := by
    have := hsplit.natDegree_eq_card_roots
    rw [natDegree_toC, ht, Multiset.card_cons] at this
    omega
  have hnorm : ‖((toC p).roots.map (toC R).eval).prod‖
      = ‖aeval ξ R‖ * (t.map fun η => ‖aeval η R‖).prod := by
    rw [ht, Multiset.map_cons, Multiset.prod_cons, norm_mul, ← aeval_eq_eval_toC, norm_prod_map]
    simp only [aeval_eq_eval_toC]
  rw [hnorm] at hge
  have hrest : (t.map fun η => ‖aeval η R‖).prod
      ≤ A ^ (p.natDegree - 1) * (t.map fun η => max 1 ‖η‖).prod ^ M := by
    rw [← hcard, ← prod_map_const_mul_pow]
    exact prod_map_le_prod_map _ _ _ (fun η => norm_nonneg _) fun η => norm_aeval_le_l1 R hM hA η
  have hmahler : ‖(toC p).leadingCoeff‖ * (t.map fun η => max 1 ‖η‖).prod ≤ (toC p).mahlerMeasure := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact prod_map_le_of_le (by rw [ht]; exact Multiset.le_cons_self t ξ) _ fun a => le_max_left _ _
  have ht0 : 0 ≤ (t.map fun η => max 1 ‖η‖).prod := prod_map_nonneg _ _ fun a => by positivity
  calc (1 : ℝ) ≤ ‖(toC p).leadingCoeff‖ ^ M
        * (‖aeval ξ R‖ * (t.map fun η => ‖aeval η R‖).prod) := hge
    _ ≤ ‖(toC p).leadingCoeff‖ ^ M * (‖aeval ξ R‖
        * (A ^ (p.natDegree - 1) * (t.map fun η => max 1 ‖η‖).prod ^ M)) := by gcongr
    _ = ‖aeval ξ R‖ * (A ^ (p.natDegree - 1)
        * (‖(toC p).leadingCoeff‖ * (t.map fun η => max 1 ‖η‖).prod) ^ M) := by
        rw [mul_pow]; ring
    _ ≤ ‖aeval ξ R‖ * (A ^ (p.natDegree - 1) * (toC p).mahlerMeasure ^ M) := by gcongr

private theorem eq_zero_of_aeval_eq_zero {p R : Polynomial ℤ} (hp : Irreducible p)
    (hn : p.natDegree ≠ 0) {ξ : ℂ} (hξ : aeval ξ p = 0) (hR : aeval ξ R = 0)
    (hdeg : R.natDegree < p.natDegree) : R = 0 := by
  by_contra hR0
  have hq : Irreducible (p.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hp.isPrimitive hn)).mp hp
  have hev : ∀ (q : Polynomial ℤ) (z : ℂ), aeval z (q.map (Int.castRingHom ℚ)) = aeval z q :=
    fun q z => aeval_map_algebraMap ℚ z q
  have hRq : R.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hR0
  by_cases hdvd : p.map (Int.castRingHom ℚ) ∣ R.map (Int.castRingHom ℚ)
  · have h1 := natDegree_le_of_dvd hdvd hRq
    rw [natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_map_eq_of_injective Int.cast_injective] at h1
    omega
  · obtain ⟨u, v, huv⟩ := (hq.coprime_iff_not_dvd).mpr hdvd
    have := congrArg (aeval ξ) huv
    rw [map_add, map_mul, map_mul, hev p ξ, hev R ξ, hξ, hR, mul_zero, mul_zero, add_zero,
      map_one] at this
    exact zero_ne_one this

private theorem l1_le_two_pow_mul_mahler (p : Polynomial ℤ) :
    ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)| ≤
      (2 : ℝ) ^ p.natDegree * (toC p).mahlerMeasure := by
  calc ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
          ((p.natDegree.choose i : ℕ) : ℝ) * (toC p).mahlerMeasure := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← norm_coeff_toC, ← natDegree_toC]
        exact norm_coeff_le_choose_mul_mahlerMeasure i (toC p)
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), ((p.natDegree.choose i : ℕ) : ℝ)) *
          (toC p).mahlerMeasure := by rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ p.natDegree * (toC p).mahlerMeasure := by
        congr 1
        exact_mod_cast Nat.sum_range_choose p.natDegree

end Liouville

section Siegel

open Finset

private theorem box_index_bounds {N : ℕ} (hN : 0 < N) {t : ℝ} (h0 : 0 ≤ t) (hN' : t ≤ N) :
    (min (N - 1) ⌊t⌋₊ : ℕ) ≤ t ∧ t ≤ (min (N - 1) ⌊t⌋₊ : ℕ) + 1 := by
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le h0
  have hlt : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  rcases le_total ⌊t⌋₊ (N - 1) with h | h
  · rw [min_eq_right h]
    exact ⟨hfl, hlt.le⟩
  · rw [min_eq_left h]
    refine ⟨le_trans (by exact_mod_cast h) hfl, ?_⟩
    have : ((N - 1 : ℕ) : ℝ) + 1 = N := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [this]
    exact hN'

private theorem dirichlet_box {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → κ → ℝ) (z N : ℕ)
    (A : ℝ) (hN : 0 < N) (hcard : N ^ Fintype.card ι < (z + 1) ^ Fintype.card κ)
    (hA : ∀ x : κ → ℕ, (∀ j, x j ≤ z) → ∀ i, |∑ j, a i j * (x j : ℝ)| ≤ A) :
    ∃ x : κ → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ z) ∧
      ∀ i, |∑ j, a i j * (x j : ℝ)| ≤ 2 * A / N := by
  classical
  set L : (κ → Fin (z + 1)) → ι → ℝ := fun x i => ∑ j, a i j * ((x j : ℕ) : ℝ) with hL
  have hLA : ∀ x i, |L x i| ≤ A := fun x i =>
    hA (fun j => (x j : ℕ)) (fun j => Nat.lt_succ_iff.mp (x j).isLt) i
  set t : (κ → Fin (z + 1)) → ι → ℝ := fun x i => (L x i + A) * N / (2 * A) with ht
  let φ : (κ → Fin (z + 1)) → (ι → Fin N) := fun x i =>
    ⟨min (N - 1) ⌊t x i⌋₊, lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  have hc : Fintype.card (ι → Fin N) < Fintype.card (κ → Fin (z + 1)) := by
    simpa using hcard
  obtain ⟨x, y, hxy, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hc
  refine ⟨fun j => ((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro h
    apply hxy
    funext j
    have := congrFun h j
    simp only [Pi.zero_apply] at this
    exact Fin.ext (by omega)
  · intro j
    have h1 := (x j).isLt
    have h2 := (y j).isLt
    change |((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ)| ≤ (z : ℤ)
    rw [abs_le]
    constructor <;> omega
  · intro i
    have hdiff : ∑ j, a i j * (((((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ) : ℤ)) : ℝ) = L x i - L y i := by
      simp only [hL, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hdiff]
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hLA x i)
    rcases hA0.eq_or_lt with hA' | hA'
    · have h1 := hLA x i
      have h2 := hLA y i
      rw [← hA'] at h1 h2 ⊢
      rw [abs_nonpos_iff.mp h1, abs_nonpos_iff.mp h2]
      simp
    · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hrange : ∀ w, 0 ≤ t w i ∧ t w i ≤ N := fun w => by
        have := abs_le.mp (hLA w i)
        simp only [ht]
        constructor
        · apply div_nonneg (mul_nonneg (by linarith) hNr.le) (by linarith)
        · rw [div_le_iff₀ (by linarith)]
          nlinarith
      have hk : (min (N - 1) ⌊t x i⌋₊ : ℕ) = min (N - 1) ⌊t y i⌋₊ := by
        have := congrFun hφ i
        simpa [φ] using this
      obtain ⟨hx1, hx2⟩ := box_index_bounds hN (hrange x).1 (hrange x).2
      obtain ⟨hy1, hy2⟩ := box_index_bounds hN (hrange y).1 (hrange y).2
      rw [hk] at hx1 hx2
      have habs : |t x i - t y i| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have he : L x i - L y i = (t x i - t y i) * (2 * A / N) := by
        simp only [ht]
        field_simp
        ring
      rw [he, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * A / N)]
      calc |t x i - t y i| * (2 * A / N) ≤ 1 * (2 * A / N) := by gcongr
        _ = 2 * A / N := one_mul _

private theorem siegel_int_double {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → ℤ) (R : ℕ) (hR : 1 ≤ R)
    (hcard : Fintype.card κ = 2 * Fintype.card ι) (hpos : 0 < Fintype.card ι)
    (hrow : ∀ i, ∑ j : κ, (a i j).natAbs ≤ R) :
    ∃ x : κ → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ (2 * R : ℤ)) ∧ ∀ i, ∑ j : κ, a i j * x j = 0 := by
  let z : ℕ := 2 * R
  let N : ℕ := 2 * z * R + 1
  have hN : 0 < N := by omega
  have hlt_base : N < (z + 1) ^ 2 := by
    dsimp [N, z]
    nlinarith
  have hlt : N ^ Fintype.card ι < (z + 1) ^ Fintype.card κ := by
    rw [hcard, pow_mul]
    exact Nat.pow_lt_pow_left hlt_base hpos.ne'
  have hA : ∀ x : κ → ℕ, (∀ j, x j ≤ z) → ∀ i,
      |∑ j, (a i j : ℝ) * (x j : ℝ)| ≤ (z * R : ℝ) := by
    intro x hx i
    calc |∑ j, (a i j : ℝ) * (x j : ℝ)|
        ≤ ∑ j, |(a i j : ℝ) * (x j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, ((a i j).natAbs : ℝ) * (z : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hx0 : (0 : ℝ) ≤ (x j : ℝ) := Nat.cast_nonneg _
          rw [abs_mul, abs_of_nonneg hx0, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hx j) (Nat.cast_nonneg _)
      _ = (∑ j, ((a i j).natAbs : ℝ)) * (z : ℝ) := by rw [Finset.sum_mul]
      _ ≤ (R : ℝ) * (z : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact_mod_cast hrow i
      _ = (z * R : ℝ) := by ring
  obtain ⟨x, hx0, hxz, hxi⟩ := dirichlet_box (fun i j => (a i j : ℝ)) z N (z * R : ℝ) hN hlt hA
  refine ⟨x, hx0, fun j => by simpa [z] using hxz j, fun i => ?_⟩
  have h1 := hxi i
  have hlt1 : 2 * (z * R : ℝ) / (N : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hN)]
    dsimp [N]
    push_cast
    linarith
  have hsum_cast : (∑ j, (a i j : ℝ) * (x j : ℝ)) = ((∑ j, a i j * x j : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hsum_cast] at h1
  have habs_lt : |((∑ j, a i j * x j : ℤ) : ℝ)| < 1 := lt_of_le_of_lt h1 hlt1
  have habs_int : |∑ j, a i j * x j| < 1 := by exact_mod_cast habs_lt
  exact Int.abs_lt_one_iff.mp habs_int

end Siegel

section FeldmanPoly

open Polynomial Finset

private noncomputable def deltaPoly (m : ℕ) : Polynomial ℚ :=
  ((m.factorial : ℚ)⁻¹) • ∏ t ∈ Finset.range m, (X + C ((t + 1 : ℕ) : ℚ))

private lemma deltaPoly_zero : deltaPoly 0 = 1 := by
  simp [deltaPoly]

private lemma deltaPoly_eq_prod (m : ℕ) :
    deltaPoly m = ∏ t ∈ Finset.range m, ((1 : Polynomial ℚ) + C (((t + 1 : ℕ) : ℚ)⁻¹) * X) := by
  unfold deltaPoly
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.factorial_succ]
    have hfac : (((m + 1) * m.factorial : ℕ) : ℚ)⁻¹ = (m.factorial : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ)⁻¹ := by
      push_cast; rw [mul_inv, mul_comm]
    rw [hfac, ← smul_eq_mul, smul_assoc, ← mul_smul_comm, ← smul_mul_assoc, ih]
    congr 1
    ext k
    simp only [coeff_smul, coeff_add, coeff_X, coeff_C, coeff_one, coeff_C_mul, smul_eq_mul]
    rcases k with _ | _ | k
    · simp only [one_ne_zero, ↓reduceIte, zero_add, mul_zero, add_zero]
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
    · simp only [one_ne_zero, ↓reduceIte, add_zero, mul_one, zero_add]
    · simp

private lemma natDegree_deltaPoly (m : ℕ) : (deltaPoly m).natDegree = m := by
  unfold deltaPoly
  have hfac : ((m.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero m)
  rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hfac]
  have hmon : ∀ t ∈ Finset.range m, (X + C ((t + 1 : ℕ) : ℚ)).Monic :=
    fun t _ => monic_X_add_C _
  rw [natDegree_prod_of_monic _ _ hmon]
  rw [Finset.sum_congr rfl fun t _ => natDegree_X_add_C _]
  simp

private lemma deltaPoly_comp_add_one (m : ℕ) :
    (deltaPoly (m + 1)).comp (X + 1) = deltaPoly (m + 1) + (deltaPoly m).comp (X + 1) := by
  unfold deltaPoly
  rw [smul_comp, smul_comp, Polynomial.prod_comp, Polynomial.prod_comp]
  have hprod1 : ∏ t ∈ Finset.range (m + 1), (X + C ((t + 1 : ℕ) : ℚ)).comp (X + 1) =
      (∏ t ∈ Finset.range m, (X + C ((t + 1 : ℕ) : ℚ)).comp (X + 1)) * (X + C ((m + 2 : ℕ) : ℚ)) := by
    rw [Finset.prod_range_succ]
    congr 1
    simp only [add_comp, X_comp, C_comp, one_comp, show (m + 2 : ℕ) = (m + 1) + 1 by omega,
      Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring
  have hprod2 : ∏ t ∈ Finset.range (m + 1), (X + C ((t + 1 : ℕ) : ℚ)) =
      (X + 1) * ∏ t ∈ Finset.range m, (X + C ((t + 1 : ℕ) : ℚ)).comp (X + 1) := by
    rw [Finset.prod_range_succ', mul_comm, show X + C ((0 + 1 : ℕ) : ℚ) = X + 1 by simp]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [add_comp, X_comp, C_comp, one_comp, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring
  rw [hprod1, hprod2, Nat.factorial_succ]
  set P := ∏ t ∈ Finset.range m, (X + C ((t + 1 : ℕ) : ℚ)).comp (X + 1)
  have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hfac : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hlin : X + C ((m + 2 : ℕ) : ℚ) = (X + 1) + C ((m + 1 : ℕ) : ℚ) := by
    rw [show (m + 2 : ℕ) = (m + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring
  rw [hlin, mul_add, mul_comm P (X + 1), mul_comm P (C ((m + 1 : ℕ) : ℚ)), smul_add]
  congr 1
  rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
  congr 2
  push_cast
  field_simp

private lemma deltaPoly_comp_add_one_eq_sum (m : ℕ) :
    (deltaPoly m).comp (X + 1) = ∑ u ∈ Finset.range (m + 1), deltaPoly u := by
  induction m with
  | zero => simp [deltaPoly_zero]
  | succ m ih =>
    rw [deltaPoly_comp_add_one, ih, Finset.sum_range_succ (n := m + 1), add_comm]

private def HasIntScaledCoeff (D : ℕ) (p : Polynomial ℚ) : Prop :=
  ∀ j : ℕ, ∃ z : ℤ, ((D : ℚ) ^ j) * p.coeff j = (z : ℚ)

private lemma hasIntScaledCoeff_zero (D : ℕ) : HasIntScaledCoeff D 0 :=
  fun _ => ⟨0, by simp⟩

private lemma hasIntScaledCoeff_one (D : ℕ) : HasIntScaledCoeff D 1 := by
  intro j
  rcases j with _ | j
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp [Polynomial.coeff_one]⟩

private lemma hasIntScaledCoeff_add {D : ℕ} {p q : Polynomial ℚ}
    (hp : HasIntScaledCoeff D p) (hq : HasIntScaledCoeff D q) :
    HasIntScaledCoeff D (p + q) := by
  intro j
  obtain ⟨z1, hz1⟩ := hp j
  obtain ⟨z2, hz2⟩ := hq j
  refine ⟨z1 + z2, ?_⟩
  rw [coeff_add, mul_add, hz1, hz2]
  push_cast
  rfl

private lemma hasIntScaledCoeff_sum {D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, HasIntScaledCoeff D (f i)) :
    HasIntScaledCoeff D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasIntScaledCoeff_zero D
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hasIntScaledCoeff_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma hasIntScaledCoeff_mul {D : ℕ} {p q : Polynomial ℚ}
    (hp : HasIntScaledCoeff D p) (hq : HasIntScaledCoeff D q) :
    HasIntScaledCoeff D (p * q) := by
  intro j
  choose zp hzp using hp
  choose zq hzq using hq
  refine ⟨∑ i ∈ Finset.range (j + 1), zp i * zq (j - i), ?_⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b) j,
    Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsum : i + (j - i) = j := Nat.add_sub_cancel' hij
  conv_lhs => arg 1; rw [← hsum]
  rw [pow_add, ← hzp i, ← hzq (j - i)]
  ring

private lemma hasIntScaledCoeff_prod {D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, HasIntScaledCoeff D (f i)) :
    HasIntScaledCoeff D (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasIntScaledCoeff_one D
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact hasIntScaledCoeff_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma hasIntScaledCoeff_pow {D : ℕ} {p : Polynomial ℚ}
    (hp : HasIntScaledCoeff D p) (n : ℕ) : HasIntScaledCoeff D (p ^ n) := by
  induction n with
  | zero => simpa using hasIntScaledCoeff_one D
  | succ n ih =>
    rw [pow_succ]
    exact hasIntScaledCoeff_mul ih hp

private lemma hasIntScaledCoeff_deltaPoly {B m : ℕ} (hm : m ≤ B) :
    HasIntScaledCoeff (Nat.lcmUpto B) (deltaPoly m) := by
  rw [deltaPoly_eq_prod]
  refine hasIntScaledCoeff_prod _ _ fun t ht => ?_
  have ht1 : 1 ≤ t + 1 := by omega
  have htB : t + 1 ≤ B := by
    have := Finset.mem_range.mp ht
    omega
  have hdvd : t + 1 ∣ Nat.lcmUpto B := by
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨ht1, htB⟩)
  obtain ⟨c, hc⟩ := hdvd
  intro j
  rcases j with _ | _ | j
  · exact ⟨1, by simp⟩
  · refine ⟨(c : ℤ), ?_⟩
    simp only [pow_one, coeff_add, coeff_one, one_ne_zero, ↓reduceIte, zero_add, coeff_C_mul,
      coeff_X, mul_one]
    have hne : ((t + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hq : (Nat.lcmUpto B : ℚ) = ((t + 1 : ℕ) : ℚ) * (c : ℚ) := by exact_mod_cast hc
    rw [hq, Int.cast_natCast]
    field_simp
  · refine ⟨0, ?_⟩
    simp [Polynomial.coeff_one]

private lemma hasIntScaledCoeff_deltaPoly_shift {B : ℕ} (a : ℕ) :
    ∀ m ≤ B, HasIntScaledCoeff (Nat.lcmUpto B) ((deltaPoly m).comp (X + C (a : ℚ))) := by
  induction a with
  | zero =>
    intro m hm
    simpa using hasIntScaledCoeff_deltaPoly hm
  | succ a ih =>
    intro m hm
    have hcomp : (deltaPoly m).comp (X + C ((a + 1 : ℕ) : ℚ)) =
        ((deltaPoly m).comp (X + 1)).comp (X + C (a : ℚ)) := by
      rw [Polynomial.comp_assoc]
      congr 1
      simp only [add_comp, X_comp, one_comp, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
    rw [hcomp, deltaPoly_comp_add_one_eq_sum, Polynomial.sum_comp]
    refine hasIntScaledCoeff_sum _ _ fun u hu => ?_
    have hu' : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    exact ih u (hu'.trans hm)

private noncomputable def feldmanPoly (B k : ℕ) : Polynomial ℚ :=
  (deltaPoly B) ^ (k / B) * deltaPoly (k % B)

private lemma natDegree_feldmanPoly {B : ℕ} (hB : 0 < B) (k : ℕ) :
    (feldmanPoly B k).natDegree = k := by
  unfold feldmanPoly
  have h1 : deltaPoly B ≠ 0 := by
    intro h0
    have := natDegree_deltaPoly B
    rw [h0, natDegree_zero] at this
    omega
  have h2 : deltaPoly (k % B) ≠ 0 := by
    rw [deltaPoly_eq_prod]
    refine Finset.prod_ne_zero_iff.mpr fun t _ h0 => ?_
    have := congrArg (fun p : Polynomial ℚ => p.coeff 0) h0
    simp at this
  rw [natDegree_mul (pow_ne_zero _ h1) h2, natDegree_pow, natDegree_deltaPoly, natDegree_deltaPoly]
  rw [mul_comm]
  exact Nat.div_add_mod k B

private lemma hasIntScaledCoeff_feldmanPoly_shift {B : ℕ} (hB : 0 < B) (k a : ℕ) :
    HasIntScaledCoeff (Nat.lcmUpto B) ((feldmanPoly B k).comp (X + C (a : ℚ))) := by
  unfold feldmanPoly
  rw [mul_comp, pow_comp]
  exact hasIntScaledCoeff_mul
    (hasIntScaledCoeff_pow (hasIntScaledCoeff_deltaPoly_shift a B le_rfl) (k / B))
    (hasIntScaledCoeff_deltaPoly_shift a (k % B) (Nat.mod_lt k hB).le)

private lemma coeff_nonneg_deltaPoly (m : ℕ) (j : ℕ) : 0 ≤ (deltaPoly m).coeff j := by
  rw [deltaPoly_eq_prod]
  have hprod : ∀ (s : Finset ℕ), (∀ t ∈ s, ∀ i, 0 ≤ ((1 : Polynomial ℚ) + C (((t + 1 : ℕ) : ℚ)⁻¹) * X).coeff i) →
      ∀ i, 0 ≤ (∏ t ∈ s, ((1 : Polynomial ℚ) + C (((t + 1 : ℕ) : ℚ)⁻¹) * X)).coeff i := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rcases i with _ | i <;> simp [Polynomial.coeff_one]
    | insert t s ht ih =>
      intro i
      rw [Finset.prod_insert ht, coeff_mul]
      refine Finset.sum_nonneg fun x _ => mul_nonneg (hs t (Finset.mem_insert_self t s) x.1)
        (ih (fun u hu => hs u (Finset.mem_insert_of_mem hu)) x.2)
  refine hprod _ (fun t _ i => ?_) j
  rcases i with _ | _ | i
  · simp [Polynomial.coeff_one]
  · simp only [coeff_add, Polynomial.coeff_one, one_ne_zero, ↓reduceIte, zero_add, coeff_C_mul,
      Polynomial.coeff_X, mul_one]
    positivity
  · simp [Polynomial.coeff_one]

private lemma coeff_nonneg_mul {p q : Polynomial ℚ}
    (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) (j : ℕ) :
    0 ≤ (p * q).coeff j := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

private lemma coeff_nonneg_pow {p : Polynomial ℚ} (hp : ∀ i, 0 ≤ p.coeff i) (n : ℕ) (j : ℕ) :
    0 ≤ (p ^ n).coeff j := by
  induction n generalizing j with
  | zero =>
    rcases j with _ | j <;> simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ]
    exact coeff_nonneg_mul ih hp j

private lemma coeff_nonneg_comp_X_add_nat {p : Polynomial ℚ} (hp : ∀ i, 0 ≤ p.coeff i) (a : ℕ)
    (j : ℕ) : 0 ≤ (p.comp (X + C (a : ℚ))).coeff j := by
  rw [comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [coeff_C_mul]
  refine mul_nonneg (hp i) ?_
  refine coeff_nonneg_pow (fun k => ?_) i j
  rcases k with _ | _ | k
  · simp [Polynomial.coeff_X]
  · simp [Polynomial.coeff_X]
  · simp [Polynomial.coeff_X]

private lemma coeff_nonneg_feldmanPoly_shift (B k a j : ℕ) :
    0 ≤ ((feldmanPoly B k).comp (X + C (a : ℚ))).coeff j := by
  refine coeff_nonneg_comp_X_add_nat (fun i => ?_) a j
  unfold feldmanPoly
  exact coeff_nonneg_mul (coeff_nonneg_pow (coeff_nonneg_deltaPoly B) _)
    (coeff_nonneg_deltaPoly _) i

private lemma coeff_le_eval_one {p : Polynomial ℚ} (hp : ∀ i, 0 ≤ p.coeff i) (j : ℕ) :
    p.coeff j ≤ p.eval 1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (fun i _ => hp i) hj
  · rw [notMem_support_iff.mp hj]
    exact Finset.sum_nonneg fun i _ => hp i

private lemma choose_mul_factorial_eq_desc (N m : ℕ) :
    Nat.choose (N + m) m * m.factorial = Nat.descFactorial (N + m) m := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m N)
  have h2 := Nat.factorial_mul_descFactorial (Nat.le_add_left m N)
  rw [Nat.add_sub_cancel] at h1 h2
  have h3 : (Nat.choose (N + m) m * m.factorial) * N.factorial =
      Nat.descFactorial (N + m) m * N.factorial := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos N) h3

private lemma norm_aeval_deltaPoly_le (m N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ (N : ℝ)) :
    ‖aeval z (deltaPoly m)‖ ≤ ((Nat.choose (N + m) m : ℕ) : ℝ) := by
  unfold deltaPoly
  rw [map_smul, Algebra.smul_def, map_prod, norm_mul, norm_prod]
  have hfac_cast : ((algebraMap ℚ ℂ) ((m.factorial : ℚ)⁻¹)) = ((m.factorial : ℂ)⁻¹) := by
    simp
  rw [hfac_cast, norm_inv, Complex.norm_natCast]
  have hprod : ∏ t ∈ Finset.range m, ‖aeval z (X + C ((t + 1 : ℕ) : ℚ))‖ ≤
      ((Nat.descFactorial (N + m) m : ℕ) : ℝ) := by
    have hdesc : ∏ t ∈ Finset.range m, ((N + t + 1 : ℕ) : ℝ) =
        ((Nat.descFactorial (N + m) m : ℕ) : ℝ) := by
      clear hz z hfac_cast
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih]
        have h1 : Nat.descFactorial (N + (m + 1)) (m + 1) =
            (N + m + 1) * Nat.descFactorial (N + m) m := by
          rw [show N + (m + 1) = (N + m) + 1 by omega, Nat.succ_descFactorial_succ]
        rw [h1]
        push_cast
        ring
    rw [← hdesc]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun t _ => ?_
    simp only [map_add, aeval_X, aeval_C]
    have hq : ((algebraMap ℚ ℂ) ((t + 1 : ℕ) : ℚ)) = ((t + 1 : ℕ) : ℂ) := by simp
    rw [hq]
    calc ‖z + ((t + 1 : ℕ) : ℂ)‖ ≤ ‖z‖ + ‖((t + 1 : ℕ) : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ + ((t + 1 : ℕ) : ℝ) := by rw [Complex.norm_natCast]
      _ ≤ (N : ℝ) + ((t + 1 : ℕ) : ℝ) := by linarith
      _ = ((N + t + 1 : ℕ) : ℝ) := by push_cast; ring
  have hchoose : ((Nat.choose (N + m) m : ℕ) : ℝ) =
      ((Nat.descFactorial (N + m) m : ℕ) : ℝ) / (m.factorial : ℝ) := by
    rw [eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero m)]
    exact_mod_cast choose_mul_factorial_eq_desc N m
  rw [hchoose, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hprod (Nat.cast_nonneg _)

private lemma choose_le_exp_pow {B : ℕ} (hB : 0 < B) (N : ℕ) :
    ((Nat.choose (N + B) B : ℕ) : ℝ) ≤ (Real.exp 1 * ((N : ℝ) + B) / B) ^ B := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hfac_pos : (0 : ℝ) < B.factorial := by exact_mod_cast Nat.factorial_pos B
  have hchoose : ((Nat.choose (N + B) B : ℕ) : ℝ) =
      ((Nat.descFactorial (N + B) B : ℕ) : ℝ) / (B.factorial : ℝ) := by
    rw [eq_div_iff hfac_pos.ne']
    exact_mod_cast choose_mul_factorial_eq_desc N B
  have hdesc : ((Nat.descFactorial (N + B) B : ℕ) : ℝ) ≤ ((N : ℝ) + B) ^ B := by
    have : Nat.descFactorial (N + B) B ≤ (N + B) ^ B := Nat.descFactorial_le_pow (N + B) B
    exact_mod_cast this
  have hexp : (B : ℝ) ^ B / (B.factorial : ℝ) ≤ Real.exp (B : ℝ) :=
    Real.pow_div_factorial_le_exp (B : ℝ) hBpos.le B
  rw [hchoose]
  calc ((Nat.descFactorial (N + B) B : ℕ) : ℝ) / (B.factorial : ℝ)
      ≤ ((N : ℝ) + B) ^ B / (B.factorial : ℝ) := div_le_div_of_nonneg_right hdesc hfac_pos.le
    _ = (((N : ℝ) + B) / B) ^ B * ((B : ℝ) ^ B / (B.factorial : ℝ)) := by
        rw [div_pow]; field_simp
    _ ≤ (((N : ℝ) + B) / B) ^ B * Real.exp (B : ℝ) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (((N : ℝ) + B) / B) ^ B * (Real.exp 1) ^ B := by
        rw [← Real.exp_nat_mul, mul_one]
    _ = (Real.exp 1 * ((N : ℝ) + B) / B) ^ B := by
        rw [← mul_pow]; congr 1; ring

private lemma choose_add_mono (N : ℕ) {m B : ℕ} (hm : m ≤ B) :
    Nat.choose (N + m) m ≤ Nat.choose (N + B) B := by
  induction hm with
  | refl => exact le_rfl
  | @step k hk ih =>
    refine ih.trans ?_
    rw [show N + (k + 1) = (N + k) + 1 by omega, Nat.choose_succ_succ]
    omega

private lemma norm_aeval_feldmanPoly_le {B K N k : ℕ} (hB : 0 < B) (hBK : B ∣ K) (hk : k < K)
    {z : ℂ} (hz : ‖z‖ ≤ (N : ℝ)) :
    ‖aeval z (feldmanPoly B k)‖ ≤ (Real.exp 1 * ((N : ℝ) + B) / B) ^ K := by
  unfold feldmanPoly
  rw [map_mul, map_pow, norm_mul, norm_pow]
  have h1 := norm_aeval_deltaPoly_le B N hz
  have h2 := (norm_aeval_deltaPoly_le (k % B) N hz).trans
    (by exact_mod_cast choose_add_mono N (Nat.mod_lt k hB).le :
      ((Nat.choose (N + k % B) (k % B) : ℕ) : ℝ) ≤ ((Nat.choose (N + B) B : ℕ) : ℝ))
  have h3 := choose_le_exp_pow hB N
  set C : ℝ := Real.exp 1 * ((N : ℝ) + B) / B
  have hC1 : 1 ≤ C := by
    dsimp [C]
    rw [le_div_iff₀ (by exact_mod_cast hB)]
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) B]
  have hq_le : k / B + 1 ≤ K / B := by
    obtain ⟨q, rfl⟩ := hBK
    rw [Nat.mul_div_cancel_left q hB]
    have : k / B < q := Nat.div_lt_of_lt_mul (by linarith)
    omega
  have hmul : (k / B + 1) * B ≤ K := by
    calc (k / B + 1) * B ≤ (K / B) * B := Nat.mul_le_mul_right B hq_le
      _ = K := Nat.div_mul_cancel hBK
  calc ‖aeval z (deltaPoly B)‖ ^ (k / B) * ‖aeval z (deltaPoly (k % B))‖
      ≤ (C ^ B) ^ (k / B) * (C ^ B) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h1.trans h3) _) (h2.trans h3)
          (norm_nonneg _) (by positivity)
    _ = C ^ ((k / B + 1) * B) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ C ^ K := pow_le_pow_right₀ hC1 hmul

private lemma iteratedDeriv_aeval_eq (p : Polynomial ℚ) (m : ℕ) (j : ℕ) :
    iteratedDeriv j (fun z : ℂ => aeval z p) (m : ℂ) =
      (j.factorial : ℂ) * (((p.comp (X + C (m : ℚ))).coeff j : ℚ) : ℂ) := by
  have hshift : (fun z : ℂ => aeval z p) = fun z => aeval (z - (m : ℂ)) (p.comp (X + C (m : ℚ))) := by
    funext z
    rw [aeval_comp, map_add, aeval_X, aeval_C]
    have hq : (algebraMap ℚ ℂ) (m : ℚ) = (m : ℂ) := by simp
    rw [hq, sub_add_cancel]
  rw [hshift]
  have hcomp := congrFun (iteratedDeriv_comp_sub_const (n := j)
    (f := fun w : ℂ => aeval w (p.comp (X + C (m : ℚ)))) (s := (m : ℂ))) (m : ℂ)
  rw [hcomp, sub_self]
  set q := p.comp (X + C (m : ℚ))
  have hpoly : (fun w : ℂ => aeval w q) = fun w => (q.map (algebraMap ℚ ℂ)).eval w := by
    funext w
    rw [aeval_def, eval₂_eq_eval_map]
  rw [hpoly]
  have hderiv : ∀ (r : Polynomial ℂ) (n : ℕ),
      iteratedDeriv n (fun w : ℂ => r.eval w) 0 = (n.factorial : ℂ) * r.coeff n := by
    intro r n
    induction n generalizing r with
    | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
    | succ n ih =>
      rw [iteratedDeriv_succ']
      have hd : deriv (fun w : ℂ => r.eval w) = fun w => (Polynomial.derivative r).eval w := by
        funext w
        exact (r.hasDerivAt w).deriv
      rw [hd, ih (Polynomial.derivative r), Polynomial.coeff_derivative, Nat.factorial_succ]
      push_cast
      ring
  rw [hderiv, Polynomial.coeff_map]
  rfl

private lemma log_lcmUpto_le_two_mul {B : ℕ} (hB : 100000 ≤ B) :
    Real.log (Nat.lcmUpto B : ℝ) ≤ 2 * (B : ℝ) := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
  have hpsi := Chebyshev.psi_le hB1
  have hlog4 : Real.log 4 < 7 / 5 := by
    have h4 : (4 : ℝ) < Real.exp (7 / 5) := by
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hpow : (4 : ℝ) ^ 5 < (Real.exp (7 / 5)) ^ 5 := by
        rw [← Real.exp_nat_mul]
        have h7 : (Real.exp 1) ^ 7 = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
        rw [show (5 : ℕ) * (7 / 5 : ℝ) = 7 by norm_num, ← h7]
        have h27 : (2.71 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
          pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
        linarith [show (4 : ℝ) ^ 5 < (2.71 : ℝ) ^ 7 by norm_num]
      exact lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le hpow
    calc Real.log 4 < Real.log (Real.exp (7 / 5)) := Real.log_lt_log (by norm_num) h4
      _ = 7 / 5 := Real.log_exp _
  have hlogB : Real.log (B : ℝ) ≤ (B : ℝ) ^ ((1 : ℝ) / 4) * 4 := by
    have h1 := Real.log_le_rpow_div (x := (B : ℝ)) (ε := 1 / 4) (by linarith) (by norm_num)
    linarith
  have hsqrt : 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) ≤ (3 / 5 : ℝ) * (B : ℝ) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
    have hB100k : (100000 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have h14 : (14 : ℝ) ≤ (B : ℝ) ^ ((1 : ℝ) / 4) := by
      have : (14 : ℝ) ^ 4 ≤ ((B : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
        rw [← Real.rpow_natCast ((B : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hB_pos.le]
        norm_num
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hB_pos.le _) this
    have hB_eq : (B : ℝ) = Real.sqrt (B : ℝ) * ((B : ℝ) ^ ((1 : ℝ) / 4) * (B : ℝ) ^ ((1 : ℝ) / 4)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]
      norm_num
    have hprod : 8 * Real.sqrt (B : ℝ) * (B : ℝ) ^ ((1 : ℝ) / 4) ≤ (3 / 5 : ℝ) * (B : ℝ) := by
      have hsq : 0 ≤ Real.sqrt (B : ℝ) * (B : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      conv_rhs => rw [hB_eq]
      nlinarith
    calc 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ)
        ≤ 2 * Real.sqrt (B : ℝ) * ((B : ℝ) ^ ((1 : ℝ) / 4) * 4) := by gcongr
      _ = 8 * Real.sqrt (B : ℝ) * (B : ℝ) ^ ((1 : ℝ) / 4) := by ring
      _ ≤ (3 / 5 : ℝ) * (B : ℝ) := hprod
  nlinarith

end FeldmanPoly

section ZeroEstimate

open Polynomial Finset
open scoped Matrix

private lemma iteratedDeriv_cos_mul_pi (l m s : ℕ) :
    iteratedDeriv s (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * (l : ℂ) * z)) (m : ℂ) =
      if Even s then
        ((-1 : ℂ) ^ (l * m)) * ((-1 : ℂ) ^ (s / 2)) * (((Real.pi : ℂ) * (l : ℂ)) ^ s)
      else 0 := by
  have hfun : (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * (l : ℂ) * z)) =
      fun z => Complex.cos (((Real.pi : ℂ) * (l : ℂ)) * z) := rfl
  rw [hfun, iteratedDeriv_comp_const_mul (Complex.contDiff_cos.of_le le_top)]
  have harg : (Real.pi : ℂ) * (l : ℂ) * (m : ℂ) = ((l * m : ℕ) : ℂ) * (Real.pi : ℂ) := by
    push_cast; ring
  rcases Nat.even_or_odd s with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [if_pos ⟨r, rfl⟩, show r + r = 2 * r by omega, Nat.mul_div_right r (by omega)]
    rw [Complex.iteratedDeriv_even_cos r]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, harg]
    have hcos : Complex.cos (((l * m : ℕ) : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ (l * m) := by
      rw [show ((l * m : ℕ) : ℂ) * (Real.pi : ℂ) = (((l * m : ℕ) * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
      push_cast
      rfl
    rw [hcos]
    ring
  · have hodd : ¬ Even (2 * r + 1) := by
      rintro ⟨k, hk⟩; omega
    rw [if_neg hodd, Complex.iteratedDeriv_odd_cos r]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, harg, Complex.sin_nat_mul_pi,
      mul_zero]

private lemma iteratedDeriv_eval_poly (P : Polynomial ℂ) (s : ℕ) (z : ℂ) :
    iteratedDeriv s (fun w : ℂ => P.eval w) z = (Polynomial.derivative^[s] P).eval z := by
  induction s generalizing P with
  | zero => simp
  | succ s ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (fun w : ℂ => P.eval w) = fun w => (Polynomial.derivative P).eval w := by
      funext w
      exact (P.hasDerivAt w).deriv
    rw [hd, ih (Polynomial.derivative P)]

private lemma poly_eq_zero_of_nat_roots {P : Polynomial ℂ} {K : ℕ} (hdeg : P.natDegree < K)
    {c : ℕ} (hroots : ∀ j < K, P.eval ((2 * j + c : ℕ) : ℂ) = 0) : P = 0 := by
  by_contra hP
  let S : Finset ℂ := (Finset.range K).image fun j => ((2 * j + c : ℕ) : ℂ)
  have hcard : S.card = K := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range K
    · intro i j hij
      dsimp only at hij
      have : (2 * i + c : ℕ) = 2 * j + c := by exact_mod_cast hij
      omega
  have hsub : S.val ⊆ P.roots := by
    intro x hx
    rw [Finset.mem_val] at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact (Polynomial.mem_roots hP).mpr (hroots j (Finset.mem_range.mp hj))
  have hle : S.card ≤ P.roots.card := Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hsub)
  have hle2 := P.card_roots'
  omega

private lemma vandermonde_zero_of_sum_pow_eq_zero {n : ℕ} (v u : Fin n → ℂ)
    (hv : Function.Injective v) (hsum : ∀ r : Fin n, ∑ i : Fin n, v i ^ (r : ℕ) * u i = 0) :
    ∀ i : Fin n, u i = 0 := by
  have hdet : (Matrix.vandermonde v)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hmul : (Matrix.vandermonde v)ᵀ.mulVec u = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    exact hsum r
  have hu : u = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  intro i
  exact congrFun hu i

private theorem alg_zero_estimate {K L' S₀ : ℕ} (hL' : L' ≤ S₀) {ζ : ℂ} (hζ : ζ ≠ 0)
    (Q : ℕ → Polynomial ℂ) (hdeg : ∀ l < L', (Q l).natDegree < K)
    (hzero : ∀ m < 2 * K, ∀ r : ℕ, 2 * r < S₀ →
      ∑ l ∈ Finset.range L',
        ∑ t ∈ Finset.range (r + 1),
          ((2 * r).choose (2 * t) : ℂ) * (-1 : ℂ) ^ t * ζ ^ (2 * t) *
            ((-1 : ℂ) ^ (l * m) * ((l : ℂ) ^ (2 * t) *
              (Polynomial.derivative^[2 * r - 2 * t] (Q l)).eval (m : ℂ))) = 0) :
    ∀ l < L', Q l = 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · intro l hl; have := hdeg l hl; omega
  let A : ℕ → Polynomial ℂ := fun r =>
    ∑ l ∈ (Finset.range L').filter Even, C ((l : ℂ) ^ (2 * r)) * Q l
  let B : ℕ → Polynomial ℂ := fun r =>
    ∑ l ∈ (Finset.range L').filter Odd, C ((l : ℂ) ^ (2 * r)) * Q l
  have hdegA : ∀ r, (A r).natDegree < K := by
    intro r
    have hle : (A r).natDegree ≤ K - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
      have hl' := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
      have h1 := lt_of_le_of_lt (Polynomial.natDegree_C_mul_le ((l : ℂ) ^ (2 * r)) (Q l)) (hdeg l hl')
      omega
    omega
  have hdegB : ∀ r, (B r).natDegree < K := by
    intro r
    have hle : (B r).natDegree ≤ K - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
      have hl' := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
      have h1 := lt_of_le_of_lt (Polynomial.natDegree_C_mul_le ((l : ℂ) ^ (2 * r)) (Q l)) (hdeg l hl')
      omega
    omega
  have hAB : ∀ r, 2 * r < S₀ → A r = 0 ∧ B r = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr
      have heval_zero : ∀ m < 2 * K,
          (A r).eval (m : ℂ) + (-1 : ℂ) ^ m * (B r).eval (m : ℂ) = 0 := by
        intro m hm
        have hzm := hzero m hm r hr
        rw [Finset.sum_comm] at hzm
        have hsplit_t : ∀ t ∈ Finset.range (r + 1),
            ∑ l ∈ Finset.range L',
              ((2 * r).choose (2 * t) : ℂ) * (-1 : ℂ) ^ t * ζ ^ (2 * t) *
                ((-1 : ℂ) ^ (l * m) * ((l : ℂ) ^ (2 * t) * (Polynomial.derivative^[2 * r - 2 * t] (Q l)).eval (m : ℂ))) =
            ((2 * r).choose (2 * t) : ℂ) * (-1 : ℂ) ^ t * ζ ^ (2 * t) *
              ((Polynomial.derivative^[2 * r - 2 * t] (A t)).eval (m : ℂ) +
                (-1 : ℂ) ^ m * (Polynomial.derivative^[2 * r - 2 * t] (B t)).eval (m : ℂ)) := by
          intro t _
          rw [← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L') Even]
          have hnot_even : (Finset.range L').filter (fun l => ¬ Even l) = (Finset.range L').filter Odd := by
            ext l; simp [Nat.not_even_iff_odd]
          rw [hnot_even]
          have hiter_sum : ∀ (S : Finset ℕ) (f : ℕ → Polynomial ℂ) (n : ℕ),
              Polynomial.derivative^[n] (∑ l ∈ S, f l) = ∑ l ∈ S, Polynomial.derivative^[n] (f l) := by
            intro S f n
            induction n with
            | zero => simp
            | succ n ih' =>
              rw [Function.iterate_succ_apply', ih', map_sum]
              refine Finset.sum_congr rfl fun l _ => (Function.iterate_succ_apply' _ _ _).symm
          have hiter_C_mul : ∀ (c : ℂ) (P : Polynomial ℂ) (n : ℕ),
              Polynomial.derivative^[n] (C c * P) = C c * Polynomial.derivative^[n] P := by
            intro c P n
            induction n with
            | zero => simp
            | succ n ih' =>
              rw [Function.iterate_succ_apply', ih', Polynomial.derivative_C_mul]
              exact (congrArg (C c * ·) (Function.iterate_succ_apply' _ _ _).symm)
          congr 1
          · dsimp [A]
            rw [hiter_sum, Polynomial.eval_finsetSum]
            refine Finset.sum_congr rfl fun l hl => ?_
            rw [hiter_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
            rcases (Finset.mem_filter.mp hl).2 with ⟨u, hu⟩
            have hsign : (-1 : ℂ) ^ (l * m) = 1 := by
              rw [hu, show (u + u) * m = 2 * (u * m) by ring, pow_mul]
              norm_num
            rw [hsign, one_mul]
          · dsimp [B]
            rw [hiter_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l hl => ?_
            rw [hiter_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
            rcases (Finset.mem_filter.mp hl).2 with ⟨u, hu⟩
            have hsign : (-1 : ℂ) ^ (l * m) = (-1 : ℂ) ^ m := by
              rw [hu, show (2 * u + 1) * m = 2 * (u * m) + m by ring, pow_add, pow_mul]
              norm_num
            rw [hsign]
        rw [Finset.sum_congr rfl hsplit_t, Finset.sum_range_succ] at hzm
        have hlow : ∑ t ∈ Finset.range r,
            ((2 * r).choose (2 * t) : ℂ) * (-1 : ℂ) ^ t * ζ ^ (2 * t) *
              ((Polynomial.derivative^[2 * r - 2 * t] (A t)).eval (m : ℂ) +
                (-1 : ℂ) ^ m * (Polynomial.derivative^[2 * r - 2 * t] (B t)).eval (m : ℂ)) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have htr : t < r := Finset.mem_range.mp ht
          obtain ⟨hAt, hBt⟩ := ih t htr (by omega)
          have hiter0 : ∀ n, Polynomial.derivative^[n] (0 : Polynomial ℂ) = 0 := by
            intro n; induction n with
            | zero => simp
            | succ n ih0 => rw [Function.iterate_succ_apply', ih0, Polynomial.derivative_zero]
          rw [hAt, hBt, hiter0, Polynomial.eval_zero, mul_zero, add_zero, mul_zero]
        rw [hlow, zero_add, Nat.choose_self, Nat.sub_self] at hzm
        simp only [Nat.cast_one, one_mul, Function.iterate_zero, id_eq] at hzm
        have hfac_ne : (-1 : ℂ) ^ r * ζ ^ (2 * r) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hζ)
        exact (mul_eq_zero.mp hzm).resolve_left hfac_ne
      have hAB_add : A r + B r = 0 := by
        refine poly_eq_zero_of_nat_roots (K := K) (c := 0)
          (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt (hdegA r) (hdegB r))) ?_
        intro j hj
        have h1 := heval_zero (2 * j) (by omega)
        have hsign : (-1 : ℂ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
        rw [hsign, one_mul] at h1
        simpa [Polynomial.eval_add] using h1
      have hAB_sub : A r - B r = 0 := by
        refine poly_eq_zero_of_nat_roots (K := K) (c := 1)
          (lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (hdegA r) (hdegB r))) ?_
        intro j hj
        have h1 := heval_zero (2 * j + 1) (by omega)
        have hsign : (-1 : ℂ) ^ (2 * j + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
        rw [hsign] at h1
        simpa [Polynomial.eval_sub, sub_eq_add_neg] using h1
      constructor
      · have h2A : (2 : ℂ) • A r = 0 := by
          calc (2 : ℂ) • A r = (A r + B r) + (A r - B r) := by
                ext k; simp [two_mul]
            _ = 0 := by rw [hAB_add, hAB_sub, add_zero]
        exact (smul_eq_zero.mp h2A).resolve_left (by norm_num)
      · have h2B : (2 : ℂ) • B r = 0 := by
          calc (2 : ℂ) • B r = (A r + B r) - (A r - B r) := by
                ext k; simp [two_mul]
            _ = 0 := by rw [hAB_add, hAB_sub, sub_zero]
        exact (smul_eq_zero.mp h2B).resolve_left (by norm_num)
  -- Now apply Vandermonde to even and odd indices
  intro l hl
  rcases Nat.even_or_odd l with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · let ne : ℕ := (L' + 1) / 2
    have hj_lt : j < ne := by omega
    ext k
    have hv_inj : Function.Injective (fun i : Fin ne => ((2 * i.1 : ℂ) ^ 2)) := by
      intro i₁ i₂ h
      have h1 : ((2 * i₁.1 : ℕ) : ℂ) ^ 2 = ((2 * i₂.1 : ℕ) : ℂ) ^ 2 := by
        simpa [Nat.cast_mul] using h
      have h2 : (2 * i₁.1) ^ 2 = (2 * i₂.1) ^ 2 := by exact_mod_cast h1
      ext
      nlinarith
    have hsum : ∀ r : Fin ne, ∑ i : Fin ne, ((2 * i.1 : ℂ) ^ 2) ^ (r : ℕ) * (Q (2 * i.1)).coeff k = 0 := by
      intro r
      have hr : 2 * r.1 < S₀ := by omega
      have hAr := (hAB r.1 hr).1
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff k) hAr
      rw [Polynomial.coeff_zero] at hc
      dsimp [A] at hc
      rw [Polynomial.finsetSum_coeff] at hc
      rw [← hc]
      refine Finset.sum_bij (fun i _ => 2 * i.1) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨i.1, by ring⟩⟩
      · intro i₁ _ i₂ _ h; ext; omega
      · intro b hb
        have hb1 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        rcases (Finset.mem_filter.mp hb).2 with ⟨u, hu⟩
        exact ⟨⟨u, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro i _
        rw [Polynomial.coeff_C_mul, ← pow_mul]
        congr 1
        push_cast
        ring
    have hz := vandermonde_zero_of_sum_pow_eq_zero _ _ hv_inj hsum ⟨j, hj_lt⟩
    simpa [two_mul] using hz
  · let no : ℕ := L' / 2
    have hj_lt : j < no := by omega
    ext k
    have hv_inj : Function.Injective (fun i : Fin no => ((2 * i.1 + 1 : ℂ) ^ 2)) := by
      intro i₁ i₂ h
      have h1 : ((2 * i₁.1 + 1 : ℕ) : ℂ) ^ 2 = ((2 * i₂.1 + 1 : ℕ) : ℂ) ^ 2 := by
        simpa [Nat.cast_add, Nat.cast_mul] using h
      have h2 : (2 * i₁.1 + 1) ^ 2 = (2 * i₂.1 + 1) ^ 2 := by exact_mod_cast h1
      ext
      nlinarith
    have hsum : ∀ r : Fin no, ∑ i : Fin no, ((2 * i.1 + 1 : ℂ) ^ 2) ^ (r : ℕ) * (Q (2 * i.1 + 1)).coeff k = 0 := by
      intro r
      have hr : 2 * r.1 < S₀ := by omega
      have hBr := (hAB r.1 hr).2
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff k) hBr
      rw [Polynomial.coeff_zero] at hc
      dsimp [B] at hc
      rw [Polynomial.finsetSum_coeff] at hc
      rw [← hc]
      refine Finset.sum_bij (fun i _ => 2 * i.1 + 1) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨i.1, rfl⟩⟩
      · intro i₁ _ i₂ _ h; ext; omega
      · intro b hb
        have hb1 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        rcases (Finset.mem_filter.mp hb).2 with ⟨u, hu⟩
        exact ⟨⟨u, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro i _
        rw [Polynomial.coeff_C_mul, ← pow_mul]
        congr 1
        push_cast
        ring
    exact vandermonde_zero_of_sum_pow_eq_zero _ _ hv_inj hsum ⟨j, hj_lt⟩

end ZeroEstimate

section ExtrapolateNat

open Complex Metric Finset

private lemma prod_abs_sub_nat_ge (M x : ℕ) (hx : x < M) :
    ((x.factorial * (M - 1 - x).factorial : ℕ) : ℝ) ≤
      ∏ x' ∈ (Finset.range M).erase x, |(x : ℝ) - (x' : ℝ)| := by
  have hpart : (Finset.range M).erase x =
      Finset.range x ∪ (Finset.Ioo x M) := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]
    omega
  have hdisj : Disjoint (Finset.range x) (Finset.Ioo x M) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have := Finset.mem_range.mp hy1
    have := Finset.mem_Ioo.mp hy2
    omega
  rw [hpart, Finset.prod_union hdisj]
  have h1 : (x.factorial : ℝ) = ∏ x' ∈ Finset.range x, |(x : ℝ) - (x' : ℝ)| := by
    have heq : ∏ x' ∈ Finset.range x, |(x : ℝ) - (x' : ℝ)| =
        ∏ k ∈ Finset.range x, ((k + 1 : ℕ) : ℝ) := by
      refine Finset.prod_bij (fun x' _ => x - 1 - x') ?_ ?_ ?_ ?_
      · intro y hy; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hy; omega)
      · intro y₁ hy₁ y₂ hy₂ h
        have := Finset.mem_range.mp hy₁; have := Finset.mem_range.mp hy₂; omega
      · intro k hk
        have := Finset.mem_range.mp hk
        exact ⟨x - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro y hy
        have hy' : y < x := Finset.mem_range.mp hy
        have hpos : (0 : ℝ) ≤ (x : ℝ) - (y : ℝ) := by
          have : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hy'.le
          linarith
        rw [abs_of_nonneg hpos]
        have hnat : x - 1 - y + 1 = x - y := by omega
        rw [hnat, Nat.cast_sub hy'.le]
    rw [heq]
    clear heq hpart hdisj hx M
    induction x with
    | zero => simp
    | succ x ih =>
      rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
      push_cast; ring
  have h2 : ((M - 1 - x).factorial : ℝ) = ∏ x' ∈ Finset.Ioo x M, |(x : ℝ) - (x' : ℝ)| := by
    have heq : ∏ x' ∈ Finset.Ioo x M, |(x : ℝ) - (x' : ℝ)| =
        ∏ k ∈ Finset.range (M - 1 - x), ((k + 1 : ℕ) : ℝ) := by
      refine Finset.prod_bij (fun x' _ => x' - x - 1) ?_ ?_ ?_ ?_
      · intro y hy
        have := Finset.mem_Ioo.mp hy
        exact Finset.mem_range.mpr (by omega)
      · intro y₁ hy₁ y₂ hy₂ h
        have := Finset.mem_Ioo.mp hy₁; have := Finset.mem_Ioo.mp hy₂; omega
      · intro k hk
        have := Finset.mem_range.mp hk
        exact ⟨x + k + 1, Finset.mem_Ioo.mpr (by omega), by omega⟩
      · intro y hy
        have hy' := Finset.mem_Ioo.mp hy
        have hneg : (x : ℝ) - (y : ℝ) ≤ 0 := by
          have : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy'.1.le
          linarith
        rw [abs_of_nonpos hneg, neg_sub]
        have hnat : y - x - 1 + 1 = y - x := by omega
        rw [hnat, Nat.cast_sub hy'.1.le]
    rw [heq]
    generalize M - 1 - x = n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
      push_cast; ring
  rw [← h1, ← h2]
  push_cast
  exact le_rfl

private theorem extrapolate_nat {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) {M T : ℕ}
    (hM : 1 ≤ M) (hT : 1 ≤ T) {δ U : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ x < M, ∀ i < T, ‖iteratedDeriv i φ (x : ℂ)‖ ≤ δ)
    (hU : ∀ w : ℂ, ‖w‖ = 15 * (M : ℝ) → ‖φ w‖ ≤ U)
    {m : ℕ} (hm : m < 2 * M) (s : ℕ) :
    let E : ℝ := (M : ℝ) * (T : ℝ) * Real.exp (1 / 3) * (48 * Real.exp 1) ^ (T * M) *
        (48 * (M : ℝ)) ^ T * δ
    ‖iteratedDeriv s φ (m : ℂ)‖ ≤ s.factorial * (E + (1 / 7 : ℝ) ^ (T * M) * (U + E)) := by
  intro E
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  let D : ℝ := (((M - 1).factorial : ℝ) / (3 : ℝ) ^ M) ^ T
  have hDpos : 0 < D := by
    dsimp [D]
    have : (0 : ℝ) < ((M - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (M - 1)
    positivity
  have hD : ∀ x ∈ Finset.range M, ∀ ξ ∈ closedBall (x : ℂ) (1 / 3),
      D ≤ ‖hermQ (Finset.range M) (fun k : ℕ => (k : ℂ)) T x ξ‖ := by
    intro x hx ξ hξ
    have hxM : x < M := Finset.mem_range.mp hx
    unfold hermQ
    rw [norm_prod]
    have hpull : ∏ x' ∈ (Finset.range M).erase x, ‖(ξ - (x' : ℂ)) ^ T‖ =
        (∏ x' ∈ (Finset.range M).erase x, ‖ξ - (x' : ℂ)‖) ^ T := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun x' _ => norm_pow _ _
    rw [hpull]
    dsimp [D]
    refine pow_le_pow_left₀ (by positivity) ?_ T
    have hprod_ge : ((2 / 3 : ℝ) ^ (M - 1)) * ∏ x' ∈ (Finset.range M).erase x, |(x : ℝ) - (x' : ℝ)| ≤
        ∏ x' ∈ (Finset.range M).erase x, ‖ξ - (x' : ℂ)‖ := by
      have hcard : ((Finset.range M).erase x).card = M - 1 := by
        rw [Finset.card_erase_of_mem hx, Finset.card_range]
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun x' hx' => ?_
      have hne : x' ≠ x := Finset.ne_of_mem_erase hx'
      have h1 : (1 : ℝ) ≤ |(x : ℝ) - (x' : ℝ)| := by
        have hneZ : (x : ℤ) ≠ (x' : ℤ) := by exact_mod_cast hne.symm
        have : (1 : ℤ) ≤ |(x : ℤ) - (x' : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hneZ)
        exact_mod_cast this
      have hdist : ‖(x : ℂ) - ξ‖ ≤ 1 / 3 := by
        rw [← dist_eq_norm, dist_comm]
        exact mem_closedBall.mp hξ
      have htri : ‖(x : ℂ) - (x' : ℂ)‖ ≤ ‖(x : ℂ) - ξ‖ + ‖ξ - (x' : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hreal : ‖(x : ℂ) - (x' : ℂ)‖ = |(x : ℝ) - (x' : ℝ)| := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hreal] at htri
      linarith
    have hfac_ge := prod_abs_sub_nat_ge M x hxM
    have hchoose_le : ((M - 1).choose x : ℝ) ≤ (2 : ℝ) ^ (M - 1) := by
      exact_mod_cast Nat.choose_le_two_pow (M - 1) x
    have hchoose_eq : ((M - 1).choose x : ℝ) * ((x.factorial * (M - 1 - x).factorial : ℕ) : ℝ) =
        ((M - 1).factorial : ℝ) := by
      have hnat : (M - 1).choose x * (x.factorial * (M - 1 - x).factorial) = (M - 1).factorial := by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial (by omega : x ≤ M - 1)
      exact_mod_cast hnat
    have hprod_fac : ((M - 1).factorial : ℝ) / (2 : ℝ) ^ (M - 1) ≤
        ((x.factorial * (M - 1 - x).factorial : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      rw [← hchoose_eq, mul_comm ((x.factorial * (M - 1 - x).factorial : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_right hchoose_le (Nat.cast_nonneg _)
    calc ((M - 1).factorial : ℝ) / (3 : ℝ) ^ M
        ≤ ((M - 1).factorial : ℝ) / (3 : ℝ) ^ (M - 1) := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le M 1)
      _ = (2 / 3 : ℝ) ^ (M - 1) * (((M - 1).factorial : ℝ) / (2 : ℝ) ^ (M - 1)) := by
          rw [div_pow]; field_simp
      _ ≤ (2 / 3 : ℝ) ^ (M - 1) * ((x.factorial * (M - 1 - x).factorial : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_fac (by positivity)
      _ ≤ (2 / 3 : ℝ) ^ (M - 1) * ∏ x' ∈ (Finset.range M).erase x, |(x : ℝ) - (x' : ℝ)| :=
          mul_le_mul_of_nonneg_left hfac_ge (by positivity)
      _ ≤ ∏ x' ∈ (Finset.range M).erase x, ‖ξ - (x' : ℂ)‖ := hprod_ge
  have hE_le : ((Finset.range M).card : ℝ) *
      ((16 * (M : ℝ)) ^ (T * ((Finset.range M).card - 1)) *
        ((T : ℝ) * (δ * Real.exp (1 / 3) / D) * (16 * (M : ℝ) / (1 / 3)) ^ T)) ≤ E := by
    rw [Finset.card_range]
    have hratio : (16 * (M : ℝ)) ^ (T * (M - 1)) / D ≤ (48 * Real.exp 1) ^ (T * M) := by
      dsimp [D]
      rw [mul_comm T (M - 1), pow_mul, mul_comm T M, pow_mul, ← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ T
      have hM_fac : (M : ℝ) ^ (M - 1) / ((M - 1).factorial : ℝ) ≤ Real.exp (M : ℝ) := by
        have hstep : (M : ℝ) ^ (M - 1) / ((M - 1).factorial : ℝ) = (M : ℝ) ^ M / (M.factorial : ℝ) := by
          have h1 : M.factorial = M * (M - 1).factorial :=
            (Nat.mul_factorial_pred (by omega : M ≠ 0)).symm
          have h2 : (M : ℝ) ^ M = (M : ℝ) * (M : ℝ) ^ (M - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hM]
          rw [h1, h2]
          push_cast
          have : (M : ℝ) ≠ 0 := hMpos.ne'
          field_simp
        rw [hstep]
        exact Real.pow_div_factorial_le_exp (M : ℝ) hMpos.le M
      have h16 : (16 : ℝ) ^ (M - 1) ≤ (16 : ℝ) ^ M :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le M 1)
      have hM_eq : (16 * (M : ℝ)) ^ (M - 1) / (((M - 1).factorial : ℝ) / (3 : ℝ) ^ M) =
          (16 : ℝ) ^ (M - 1) * (3 : ℝ) ^ M * ((M : ℝ) ^ (M - 1) / ((M - 1).factorial : ℝ)) := by
        rw [mul_pow]
        field_simp
      rw [hM_eq]
      calc (16 : ℝ) ^ (M - 1) * (3 : ℝ) ^ M * ((M : ℝ) ^ (M - 1) / ((M - 1).factorial : ℝ))
          ≤ (16 : ℝ) ^ M * (3 : ℝ) ^ M * Real.exp (M : ℝ) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right h16 (by positivity)) hM_fac (by positivity) (by positivity)
        _ = (16 : ℝ) ^ M * (3 : ℝ) ^ M * (Real.exp 1) ^ M := by
            rw [← Real.exp_nat_mul, mul_one]
        _ = (48 * Real.exp 1) ^ M := by
            rw [← mul_pow, ← mul_pow]; congr 1; ring
    have h48 : (16 * (M : ℝ)) / (1 / 3 : ℝ) = 48 * (M : ℝ) := by ring
    rw [h48]
    have hrearr :
        (M : ℝ) * ((16 * (M : ℝ)) ^ (T * (M - 1)) * ((T : ℝ) * (δ * Real.exp (1 / 3) / D) * (48 * (M : ℝ)) ^ T)) =
        (M : ℝ) * (T : ℝ) * Real.exp (1 / 3) * ((16 * (M : ℝ)) ^ (T * (M - 1)) / D) *
          (48 * (M : ℝ)) ^ T * δ := by ring
    rw [hrearr]
    dsimp [E]
    gcongr
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hball : ∀ z ∈ sphere (m : ℂ) 1, ‖φ z‖ ≤ E + (1 / 7 : ℝ) ^ (T * M) * (U + E) := by
    intro z hz
    have hzm : ‖z - (m : ℂ)‖ = 1 := mem_sphere_iff_norm.mp hz
    have hznorm : ‖z‖ ≤ 15 * (M : ℝ) := by
      have h1 : ‖z‖ ≤ ‖z - (m : ℂ)‖ + ‖(m : ℂ)‖ := by
        have := norm_add_le (z - (m : ℂ)) (m : ℂ)
        rwa [sub_add_cancel] at this
      rw [hzm, Complex.norm_natCast] at h1
      have hmR : (m : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * M)
      linarith
    have hmain := norm_le_of_small_jets (I := Finset.range M) (a := fun k : ℕ => (k : ℂ))
      (T := T) hφ (fun i _ j _ h => by dsimp only at h; exact_mod_cast h)
      (ρ := 1 / 3) (D := D) (δ := δ) (L := 16 * (M : ℝ)) (r := 15 * (M : ℝ))
      (d := 14 * (M : ℝ)) (M := U) (Lz := 2 * (M : ℝ))
      (by norm_num) hDpos hD hδ0
      (fun x hx i hi => hδ x (Finset.mem_range.mp hx) i hi)
      (by linarith)
      (fun w hw x hx => by
        have hxM : (x : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hx).le
        calc ‖w - (x : ℂ)‖ ≤ ‖w‖ + ‖(x : ℂ)‖ := norm_sub_le _ _
          _ = ‖w‖ + (x : ℝ) := by rw [Complex.norm_natCast]
          _ ≤ 16 * (M : ℝ) := by linarith)
      (by positivity)
      (fun w hw x hx => by
        have hw1 : ‖w‖ = 15 * (M : ℝ) := mem_sphere_zero_iff_norm.mp hw
        have hxM : (x : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hx).le
        have htri := norm_sub_norm_le w (x : ℂ)
        rw [hw1, Complex.norm_natCast] at htri
        linarith)
      (fun w hw => hU w (mem_sphere_zero_iff_norm.mp hw))
      hznorm
      (fun x hx => by
        have hxM : x < M := Finset.mem_range.mp hx
        have hmx : |(m : ℝ) - (x : ℝ)| ≤ 2 * (M : ℝ) - 1 := by
          rw [abs_le]
          have hm1 : (m : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * M)
          have hx1 : (x : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : x + 1 ≤ M)
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) x]
        calc ‖z - (x : ℂ)‖ ≤ ‖z - (m : ℂ)‖ + ‖(m : ℂ) - (x : ℂ)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = 1 + |(m : ℝ) - (x : ℝ)| := by
              rw [hzm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
                Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 2 * (M : ℝ) := by linarith)
    have hdiv7 : (2 * (M : ℝ)) / (14 * (M : ℝ)) = 1 / 7 := by
      have : (M : ℝ) ≠ 0 := hMpos.ne'
      field_simp
      ring
    rw [hdiv7, Finset.card_range] at hmain
    rw [Finset.card_range] at hE_le
    exact hmain.trans (add_le_add hE_le (mul_le_mul_of_nonneg_left (add_le_add_right hE_le U) (by positivity)))
  have hcauchy := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s one_pos
    (c := (m : ℂ)) hφ.diffContOnCl hball
  simpa using hcauchy

end ExtrapolateNat

section MainProof

open Polynomial Finset

private lemma pow_reduction_exists (q : Polynomial ℤ) (hd : 1 ≤ q.natDegree) {ξ : ℂ}
    (hξ : aeval ξ q = 0) :
    ∀ n : ℕ, ∃ v : Fin q.natDegree → ℤ,
      (q.leadingCoeff : ℂ) ^ n * ξ ^ n = ∑ ν : Fin q.natDegree, (v ν : ℂ) * ξ ^ (ν : ℕ) ∧
      ∑ ν : Fin q.natDegree, (v ν).natAbs ≤
        (∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i).natAbs) ^ n := by
  set d := q.natDegree
  set a := q.leadingCoeff
  set q1 := ∑ i ∈ Finset.range (d + 1), (q.coeff i).natAbs
  have ha_le_q1 : a.natAbs ≤ q1 := by
    have hmem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
    have h1 := Finset.single_le_sum (f := fun i => (q.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hmem
    change (q.coeff d).natAbs ≤ q1 at h1
    exact h1
  have hq_sum_le : ∑ ν : Fin d, (q.coeff ν.1).natAbs ≤ q1 := by
    have h1 : ∑ ν : Fin d, (q.coeff ν.1).natAbs = ∑ i ∈ Finset.range d, (q.coeff i).natAbs :=
      Fin.sum_univ_eq_sum_range (fun i => (q.coeff i).natAbs) d
    rw [h1]
    dsimp [q1]
    rw [Finset.sum_range_succ]
    omega
  have ha_pow_d : (a : ℂ) * ξ ^ d = -(∑ ν : Fin d, (q.coeff ν.1 : ℂ) * ξ ^ (ν : ℕ)) := by
    have h0 := hξ
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ] at h0
    have hsum : ∑ i ∈ Finset.range d, q.coeff i • ξ ^ i = ∑ ν : Fin d, (q.coeff ν.1 : ℂ) * ξ ^ (ν : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => q.coeff i • ξ ^ i) d]
      refine Finset.sum_congr rfl fun ν _ => by rw [zsmul_eq_mul]
    rw [hsum, zsmul_eq_mul] at h0
    change (∑ ν : Fin d, (q.coeff ν.1 : ℂ) * ξ ^ (ν : ℕ)) + (a : ℂ) * ξ ^ d = 0 at h0
    exact eq_neg_of_add_eq_zero_right h0
  intro n
  induction n with
  | zero =>
    refine ⟨fun ν => if ν.1 = 0 then 1 else 0, ?_, ?_⟩
    · simp only [pow_zero, mul_one]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro ν _ hne
        have h0 : ν.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [pow_zero, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro ν _ hne
        have h0 : ν.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    obtain ⟨v, hv_eq, hv_bound⟩ := ih
    let last : Fin d := ⟨d - 1, by omega⟩
    let v' : Fin d → ℤ := fun ν =>
      (if h : 0 < ν.1 then a * v ⟨ν.1 - 1, by omega⟩ else 0) - v last * q.coeff ν.1
    refine ⟨v', ?_, ?_⟩
    · have hmul : (a : ℂ) ^ (n + 1) * ξ ^ (n + 1) = (a : ℂ) * ξ * ((a : ℂ) ^ n * ξ ^ n) := by
        rw [pow_succ, pow_succ]; ring
      rw [hmul, hv_eq, Finset.mul_sum]
      have hsplit : ∑ ν : Fin d, (a : ℂ) * ξ * ((v ν : ℂ) * ξ ^ (ν : ℕ)) =
          (∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (a : ℂ) * (v ν : ℂ) * ξ ^ (ν.1 + 1)) +
          (v last : ℂ) * ((a : ℂ) * ξ ^ d) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun ν _ => by rw [pow_succ]; ring
        · have hlast : last.1 + 1 = d := by dsimp [last]; omega
          rw [show (a : ℂ) * ξ * ((v last : ℂ) * ξ ^ (last : ℕ)) = (v last : ℂ) * ((a : ℂ) * (ξ ^ (last : ℕ) * ξ)) by ring,
            ← pow_succ, hlast]
      rw [hsplit, ha_pow_d, mul_neg, Finset.mul_sum]
      have hshift : ∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (a : ℂ) * (v ν : ℂ) * ξ ^ (ν.1 + 1) =
          ∑ ν : Fin d, (if h : 0 < ν.1 then (a : ℂ) * (v ⟨ν.1 - 1, by omega⟩ : ℂ) else 0) * ξ ^ (ν : ℕ) := by
        symm
        rw [← Finset.sum_filter_of_ne (p := fun ν : Fin d => 0 < ν.1)]
        · refine Finset.sum_bij (fun ν hν => ⟨ν.1 - 1, by have := (Finset.mem_filter.mp hν).2; omega⟩) ?_ ?_ ?_ ?_
          · intro ν hν
            have h1 := (Finset.mem_filter.mp hν).2
            exact Finset.mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val heq; dsimp [last] at this; omega, Finset.mem_univ _⟩
          · intro ν₁ hν₁ ν₂ hν₂ h
            have h1 := (Finset.mem_filter.mp hν₁).2
            have h2 := (Finset.mem_filter.mp hν₂).2
            have hv := congrArg Fin.val h
            dsimp at hv
            exact Fin.ext (by omega)
          · intro μ hμ
            have hne : μ ≠ last := Finset.ne_of_mem_erase hμ
            have hlt : μ.1 + 1 < d := by
              have hne_val : μ.1 ≠ d - 1 := fun h => hne (Fin.ext (by simpa [last] using h))
              have hμlt : μ.1 < d := μ.isLt
              omega
            refine ⟨⟨μ.1 + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp)⟩
          · intro ν hν
            have h1 := (Finset.mem_filter.mp hν).2
            rw [dif_pos h1]
            congr 1
            have : ν.1 - 1 + 1 = ν.1 := by omega
            rw [this]
        · intro ν _ hne
          by_contra hnot
          rw [dif_neg hnot, zero_mul] at hne
          exact hne rfl
      rw [hshift, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [v']
      split_ifs <;> push_cast <;> ring
    · have htri : ∑ ν : Fin d, (v' ν).natAbs ≤
          (∑ ν : Fin d, (if h : 0 < ν.1 then a.natAbs * (v ⟨ν.1 - 1, by omega⟩).natAbs else 0)) +
          (v last).natAbs * ∑ ν : Fin d, (q.coeff ν.1).natAbs := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ν _ => ?_
        dsimp only [v']
        have h1 : ((if h : 0 < ν.1 then a * v ⟨ν.1 - 1, by omega⟩ else 0) - v last * q.coeff ν.1).natAbs ≤
            (if h : 0 < ν.1 then a * v ⟨ν.1 - 1, by omega⟩ else 0).natAbs + (v last * q.coeff ν.1).natAbs :=
          Int.natAbs_sub_le _ _
        refine h1.trans ?_
        rw [Int.natAbs_mul]
        split_ifs
        · rw [Int.natAbs_mul]
        · simp
      have hshift_nat : ∑ ν : Fin d, (if h : 0 < ν.1 then a.natAbs * (v ⟨ν.1 - 1, by omega⟩).natAbs else 0) =
          a.natAbs * ∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (v ν).natAbs := by
        rw [Finset.mul_sum, ← Finset.sum_filter_of_ne (p := fun ν : Fin d => 0 < ν.1)]
        · refine Finset.sum_bij (fun ν hν => ⟨ν.1 - 1, by have := (Finset.mem_filter.mp hν).2; omega⟩) ?_ ?_ ?_ ?_
          · intro ν hν
            have h1 := (Finset.mem_filter.mp hν).2
            exact Finset.mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val heq; dsimp [last] at this; omega, Finset.mem_univ _⟩
          · intro ν₁ hν₁ ν₂ hν₂ h
            have h1 := (Finset.mem_filter.mp hν₁).2
            have h2 := (Finset.mem_filter.mp hν₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
          · intro μ hμ
            have hne : μ ≠ last := Finset.ne_of_mem_erase hμ
            have hlt : μ.1 + 1 < d := by
              have hne_val : μ.1 ≠ d - 1 := fun h => hne (Fin.ext (by simpa [last] using h))
              have hμlt : μ.1 < d := μ.isLt
              omega
            refine ⟨⟨μ.1 + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp)⟩
          · intro ν hν; rw [dif_pos (Finset.mem_filter.mp hν).2]
        · intro ν _ hne
          by_contra hnot
          rw [dif_neg hnot] at hne
          exact hne rfl
      rw [hshift_nat] at htri
      have hsum_split : (∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (v ν).natAbs) + (v last).natAbs =
          ∑ ν : Fin d, (v ν).natAbs := by
        rw [add_comm]
        exact Finset.add_sum_erase Finset.univ (fun ν => (v ν).natAbs) (Finset.mem_univ last)
      calc ∑ ν : Fin d, (v' ν).natAbs
          ≤ a.natAbs * (∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (v ν).natAbs) +
              (v last).natAbs * (∑ ν : Fin d, (q.coeff ν.1).natAbs) := htri
        _ ≤ q1 * (∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (v ν).natAbs) +
              (v last).natAbs * q1 :=
            Nat.add_le_add (Nat.mul_le_mul_right _ ha_le_q1) (Nat.mul_le_mul_left _ hq_sum_le)
        _ = q1 * ((∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (v ν).natAbs) + (v last).natAbs) := by ring
        _ = q1 * ∑ ν : Fin d, (v ν).natAbs := by rw [hsum_split]
        _ ≤ q1 * q1 ^ n := Nat.mul_le_mul_left q1 hv_bound
        _ = q1 ^ (n + 1) := by rw [pow_succ, mul_comm]

private lemma pow_reduction_uniform (q : Polynomial ℤ) (hd : 1 ≤ q.natDegree) {ξ : ℂ}
    (hξ : aeval ξ q = 0) (S : ℕ) {n : ℕ} (hn : n ≤ S) :
    ∃ w : Fin q.natDegree → ℤ,
      (q.leadingCoeff : ℂ) ^ S * ξ ^ n = ∑ ν : Fin q.natDegree, (w ν : ℂ) * ξ ^ (ν : ℕ) ∧
      ∑ ν : Fin q.natDegree, (w ν).natAbs ≤
        (∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i).natAbs) ^ S := by
  obtain ⟨v, hv_eq, hv_b⟩ := pow_reduction_exists q hd hξ n
  set q1 := ∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i).natAbs
  have ha_le : q.leadingCoeff.natAbs ≤ q1 := by
    have hmem : q.natDegree ∈ Finset.range (q.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have h1 := Finset.single_le_sum (f := fun i => (q.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hmem
    change (q.coeff q.natDegree).natAbs ≤ q1 at h1
    exact h1
  refine ⟨fun ν => q.leadingCoeff ^ (S - n) * v ν, ?_, ?_⟩
  · have hpow : (q.leadingCoeff : ℂ) ^ S = (q.leadingCoeff : ℂ) ^ (S - n) * (q.leadingCoeff : ℂ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    rw [hpow, mul_assoc, hv_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by push_cast; ring
  · calc ∑ ν : Fin q.natDegree, (q.leadingCoeff ^ (S - n) * v ν).natAbs
        = q.leadingCoeff.natAbs ^ (S - n) * ∑ ν : Fin q.natDegree, (v ν).natAbs := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by rw [Int.natAbs_mul, Int.natAbs_pow]
      _ ≤ q1 ^ (S - n) * q1 ^ n :=
          Nat.mul_le_mul (Nat.pow_le_pow_left ha_le _) hv_b
      _ = q1 ^ S := by rw [← pow_add, Nat.sub_add_cancel hn]

private lemma exp_one_lt_272 : Real.exp 1 < 272 / 100 := by
  have := Real.exp_one_lt_d9
  linarith

private lemma exp_one_gt_271 : (271 / 100 : ℝ) < Real.exp 1 := by
  have := Real.exp_one_gt_d9
  linarith

private lemma one_div_seven_le_exp : (1 / 7 : ℝ) ≤ Real.exp (-(19 / 10 : ℝ)) := by
  have hlt : Real.exp (19 / 10 : ℝ) < 7 := by
    have hpow : (Real.exp (19 / 10 : ℝ)) ^ 10 < (7 : ℝ) ^ 10 := by
      rw [← Real.exp_nat_mul, show (10 : ℕ) * (19 / 10 : ℝ) = 19 by norm_num]
      have h19 : Real.exp 19 = (Real.exp 1) ^ 19 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h19]
      have h1 : (Real.exp 1) ^ 19 < (272 / 100 : ℝ) ^ 19 :=
        pow_lt_pow_left₀ exp_one_lt_272 (Real.exp_pos 1).le (by norm_num)
      linarith [show (272 / 100 : ℝ) ^ 19 < (7 : ℝ) ^ 10 by norm_num]
    exact lt_of_pow_lt_pow_left₀ 10 (by norm_num) hpow
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr hlt.le

private lemma forty_eight_exp_le_exp_five : 48 * Real.exp 1 ≤ Real.exp 5 := by
  have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h5]
  have h1 : (271 / 100 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
    pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
  have h2 := exp_one_lt_272
  linarith [show 48 * (272 / 100 : ℝ) < (271 / 100 : ℝ) ^ 5 by norm_num]

private lemma feldman_base_le_exp_50 :
    Real.exp 1 * (360000 * (3 * (10 : ℝ) ^ 14) + 2) ≤ Real.exp 50 := by
  have h5 : (140 : ℝ) < Real.exp 5 := by
    have h1 : (27 / 10 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ (by linarith [exp_one_gt_271]) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, mul_one] at h1
    linarith [show (140 : ℝ) < (27 / 10 : ℝ) ^ 5 by norm_num]
  have h50 : (140 : ℝ) ^ 10 < Real.exp 50 := by
    have h1 : (140 : ℝ) ^ 10 < (Real.exp 5) ^ 10 :=
      pow_lt_pow_left₀ h5 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * 5 = 50 by norm_num] at h1
    exact h1
  have h2 : Real.exp 1 * (360000 * (3 * (10 : ℝ) ^ 14) + 2) <
      (272 / 100 : ℝ) * (360000 * (3 * (10 : ℝ) ^ 14) + 2) :=
    mul_lt_mul_of_pos_right exp_one_lt_272 (by norm_num)
  linarith [show (272 / 100 : ℝ) * (360000 * (3 * (10 : ℝ) ^ 14) + 2) < (140 : ℝ) ^ 10 by norm_num]

private lemma pow_sub_pow_complex {a b : ℂ} {R : ℝ} (hR : 1 ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ∀ k : ℕ, ‖a ^ k - b ^ k‖ ≤ (k : ℝ) * R ^ k * ‖a - b‖
  | 0 => by simp
  | k + 1 => by
    have ih := pow_sub_pow_complex hR ha hb k
    have hR0 : 0 ≤ R := by linarith
    have hRk : R ^ k ≤ R ^ (k + 1) := by rw [pow_succ]; nlinarith [pow_nonneg hR0 k]
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
    rw [hsplit]
    have h1 : ‖(a - b) * a ^ k‖ ≤ R ^ (k + 1) * ‖a - b‖ := by
      rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) ha k).trans hRk) (norm_nonneg _)
    have h2 : ‖b * (a ^ k - b ^ k)‖ ≤ (k : ℝ) * R ^ (k + 1) * ‖a - b‖ := by
      rw [norm_mul]
      calc ‖b‖ * ‖a ^ k - b ^ k‖ ≤ R * ((k : ℝ) * R ^ k * ‖a - b‖) :=
            mul_le_mul hb ih (norm_nonneg _) hR0
        _ = (k : ℝ) * R ^ (k + 1) * ‖a - b‖ := by rw [pow_succ]; ring
    calc ‖(a - b) * a ^ k + b * (a ^ k - b ^ k)‖
        ≤ ‖(a - b) * a ^ k‖ + ‖b * (a ^ k - b ^ k)‖ := norm_add_le _ _
      _ ≤ R ^ (k + 1) * ‖a - b‖ + (k : ℝ) * R ^ (k + 1) * ‖a - b‖ := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) * ‖a - b‖ := by push_cast; ring

private lemma norm_cos_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (z * Complex.I).re ≤ ‖z * Complex.I‖ := Complex.re_le_norm _
      _ = ‖z‖ := by rw [norm_mul, Complex.norm_I, mul_one]
  have h2 : ‖Complex.exp (-(z * Complex.I))‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (-(z * Complex.I)).re ≤ ‖-(z * Complex.I)‖ := Complex.re_le_norm _
      _ = ‖z‖ := by rw [norm_neg, norm_mul, Complex.norm_I, mul_one]
  rw [norm_div, Complex.norm_ofNat, show -z * Complex.I = -(z * Complex.I) by ring]
  calc ‖Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I))‖ / 2
      ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-(z * Complex.I))‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / 2 := by linarith
    _ = Real.exp ‖z‖ := by ring

private noncomputable def cFeld {B : ℕ} (hB : 0 < B) (k m j : ℕ) : ℤ :=
  Classical.choose (hasIntScaledCoeff_feldmanPoly_shift hB k m j)

private lemma cFeld_spec {B : ℕ} (hB : 0 < B) (k m j : ℕ) :
    ((Nat.lcmUpto B : ℚ) ^ j) * ((feldmanPoly B k).comp (X + C (m : ℚ))).coeff j =
      (cFeld hB k m j : ℚ) :=
  Classical.choose_spec (hasIntScaledCoeff_feldmanPoly_shift hB k m j)

private noncomputable def cFeldScaled {B : ℕ} (hB : 0 < B) (k m s j : ℕ) : ℤ :=
  (Nat.lcmUpto B : ℤ) ^ (s - j) * cFeld hB k m j

private lemma cFeldScaled_spec {B : ℕ} (hB : 0 < B) (k m s j : ℕ) (hjs : j ≤ s) :
    ((Nat.lcmUpto B : ℂ) ^ s) * ((((feldmanPoly B k).comp (X + C (m : ℚ))).coeff j : ℚ) : ℂ) =
      (cFeldScaled hB k m s j : ℂ) := by
  have hq : ((Nat.lcmUpto B : ℚ) ^ s) * ((feldmanPoly B k).comp (X + C (m : ℚ))).coeff j =
      (cFeldScaled hB k m s j : ℚ) := by
    dsimp [cFeldScaled]
    conv_lhs => rw [show s = (s - j) + j by omega, pow_add, mul_assoc, cFeld_spec hB k m j]
    push_cast
    rfl
  have hc := congrArg (algebraMap ℚ ℂ) hq
  simpa using hc

private lemma abs_cFeldScaled_le {B K : ℕ} (hB : 0 < B) (hBK : B ∣ K) {k m s j : ℕ}
    (hk : k < K) (hjs : j ≤ s) :
    |(cFeldScaled hB k m s j : ℝ)| ≤
      (Nat.lcmUpto B : ℝ) ^ s * (Real.exp 1 * (((m + 1 : ℕ) : ℝ) + B) / B) ^ K := by
  have hq : ((Nat.lcmUpto B : ℚ) ^ s) * ((feldmanPoly B k).comp (X + C (m : ℚ))).coeff j =
      (cFeldScaled hB k m s j : ℚ) := by
    dsimp [cFeldScaled]
    conv_lhs => rw [show s = (s - j) + j by omega, pow_add, mul_assoc, cFeld_spec hB k m j]
    push_cast
    rfl
  have hnn : 0 ≤ ((feldmanPoly B k).comp (X + C (m : ℚ))).coeff j :=
    coeff_nonneg_feldmanPoly_shift B k m j
  have hle1 : ((feldmanPoly B k).comp (X + C (m : ℚ))).coeff j ≤ (feldmanPoly B k).eval ((m + 1 : ℕ) : ℚ) := by
    have h1 := coeff_le_eval_one (coeff_nonneg_feldmanPoly_shift B k m) j
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      show (1 : ℚ) + (m : ℚ) = ((m + 1 : ℕ) : ℚ) by push_cast; ring] at h1
    exact h1
  have hr : ((cFeldScaled hB k m s j : ℤ) : ℝ) =
      (Nat.lcmUpto B : ℝ) ^ s * ((((feldmanPoly B k).comp (X + C (m : ℚ))).coeff j : ℚ) : ℝ) := by
    have := congrArg (algebraMap ℚ ℝ) hq
    simpa using this.symm
  have hnn_r : 0 ≤ ((((feldmanPoly B k).comp (X + C (m : ℚ))).coeff j : ℚ) : ℝ) := by
    exact_mod_cast hnn
  have hle_r : ((((feldmanPoly B k).comp (X + C (m : ℚ))).coeff j : ℚ) : ℝ) ≤
      (((feldmanPoly B k).eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast hle1
  have heval_norm : (((feldmanPoly B k).eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) ≤
      ‖aeval (((m + 1 : ℕ) : ℂ)) (feldmanPoly B k)‖ := by
    have heq : aeval (((m + 1 : ℕ) : ℂ)) (feldmanPoly B k) =
        ((((feldmanPoly B k).eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) : ℂ) := by
      have h1 : (algebraMap ℚ ℂ) ((feldmanPoly B k).eval ((m + 1 : ℕ) : ℚ)) =
          aeval ((algebraMap ℚ ℂ) ((m + 1 : ℕ) : ℚ)) (feldmanPoly B k) := by
        change (algebraMap ℚ ℂ) ((feldmanPoly B k).eval₂ (RingHom.id ℚ) ((m + 1 : ℕ) : ℚ)) =
          aeval ((algebraMap ℚ ℂ) ((m + 1 : ℕ) : ℚ)) (feldmanPoly B k)
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
        simp
      simpa using h1.symm
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  have hbound := norm_aeval_feldmanPoly_le hB hBK hk (N := m + 1) (z := ((m + 1 : ℕ) : ℂ))
    (by rw [Complex.norm_natCast])
  rw [hr, abs_of_nonneg (mul_nonneg (by positivity) hnn_r)]
  exact mul_le_mul_of_nonneg_left (hle_r.trans (heval_norm.trans hbound)) (by positivity)

private noncomputable def W_int {B : ℕ} (hB : 0 < B) (k l m s t : ℕ) : ℤ :=
  (-1 : ℤ) ^ (l * m + t) * (Nat.descFactorial s (s - 2 * t) : ℤ) *
    cFeldScaled hB k m s (s - 2 * t) * ((l : ℤ) ^ (2 * t))

private noncomputable def F_aux (B K L' d : ℕ) (y : Fin K × Fin L' × Fin d → ℤ) (ξ z : ℂ) : ℂ :=
  ∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d,
    (y (k, l, τ) : ℂ) * ξ ^ (τ : ℕ) * aeval z (feldmanPoly B k.1) *
      Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * z)

private noncomputable def A_poly {B : ℕ} (hB : 0 < B) (K L' d : ℕ)
    (y : Fin K × Fin L' × Fin d → ℤ) (s m : ℕ) : Polynomial ℤ :=
  ∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d, ∑ t ∈ Finset.range (s / 2 + 1),
    C (y (k, l, τ) * W_int hB k.1 l.1 m s t) * X ^ (τ.1 + 2 * t)

private lemma differentiable_F_aux (B K L' d : ℕ) (y : Fin K × Fin L' × Fin d → ℤ) (ξ : ℂ) :
    Differentiable ℂ (F_aux B K L' d y ξ) := by
  unfold F_aux
  refine Differentiable.fun_sum fun k _ => Differentiable.fun_sum fun l _ =>
    Differentiable.fun_sum fun τ _ => ?_
  have hp : Differentiable ℂ (fun z : ℂ => aeval z (feldmanPoly B k.1)) := by
    have : (fun z : ℂ => aeval z (feldmanPoly B k.1)) =
        fun z => ((feldmanPoly B k.1).map (algebraMap ℚ ℂ)).eval z := by
      funext z; rw [aeval_def, eval₂_eq_eval_map]
    rw [this]
    exact ((feldmanPoly B k.1).map (algebraMap ℚ ℂ)).differentiable
  have hc : Differentiable ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * z)) :=
    Complex.differentiable_cos.comp (differentiable_const _ |>.mul differentiable_id)
  exact ((differentiable_const _).mul hp).mul hc

private lemma iteratedDeriv_F_aux_eq {B : ℕ} (hB : 0 < B) (K L' d : ℕ)
    (y : Fin K × Fin L' × Fin d → ℤ) (ξ : ℂ) (s m : ℕ) :
    ((Nat.lcmUpto B : ℂ) ^ s) * iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ) =
      ∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d,
        (y (k, l, τ) : ℂ) * ∑ t ∈ Finset.range (s / 2 + 1),
          (W_int hB k.1 l.1 m s t : ℂ) * ξ ^ (τ : ℕ) * (Real.pi : ℂ) ^ (2 * t) := by
  have hcd_poly : ∀ (p : Polynomial ℚ), ContDiff ℂ s (fun z : ℂ => aeval z p) := by
    intro p
    have : (fun z : ℂ => aeval z p) = fun z => ∑ i ∈ p.support, ((p.coeff i : ℚ) : ℂ) * z ^ i := by
      funext z
      rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
      refine Finset.sum_congr rfl fun i _ => rfl
    rw [this]
    exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)
  have hcd_cos : ∀ l : ℕ, ContDiff ℂ s (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * (l : ℂ) * z)) :=
    fun l => (Complex.contDiff_cos.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have hcd_term : ∀ (k : Fin K) (l : Fin L') (τ : Fin d),
      ContDiffAt ℂ s (fun z : ℂ => (y (k, l, τ) : ℂ) * ξ ^ (τ : ℕ) * aeval z (feldmanPoly B k.1) *
        Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * z)) (m : ℂ) :=
    fun k l τ => (((contDiff_const.mul (hcd_poly _)).mul (hcd_cos l.1)).contDiffAt)
  have hF_sum : F_aux B K L' d y ξ =
      ∑ x ∈ (Finset.univ : Finset (Fin K × Fin L' × Fin d)),
        fun z : ℂ => (y x : ℂ) * ξ ^ (x.2.2 : ℕ) * aeval z (feldmanPoly B x.1.1) *
          Complex.cos ((Real.pi : ℂ) * (x.2.1.1 : ℂ) * z) := by
    funext z
    unfold F_aux
    simp only [Finset.sum_apply]
    simp_rw [Fintype.sum_prod_type]
  rw [hF_sum, iteratedDeriv_sum (fun x _ => hcd_term x.1 x.2.1 x.2.2)]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hconst : (fun z : ℂ => (y (k, l, τ) : ℂ) * ξ ^ (τ : ℕ) * aeval z (feldmanPoly B k.1) *
      Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * z)) =
      fun z => ((y (k, l, τ) : ℂ) * ξ ^ (τ : ℕ)) *
        (aeval z (feldmanPoly B k.1) * Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * z)) := by
    funext z; ring
  rw [hconst, iteratedDeriv_const_mul (c := (y (k, l, τ) : ℂ) * ξ ^ (τ : ℕ))
    (f := fun z : ℂ => aeval z (feldmanPoly B k.1) * Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * z))
    (((hcd_poly _).mul (hcd_cos l.1)).contDiffAt)]
  have hmul := iteratedDeriv_mul (n := s) (x := (m : ℂ))
    (f := fun z : ℂ => aeval z (feldmanPoly B k.1))
    (g := fun z : ℂ => Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * z))
    (hcd_poly _).contDiffAt (hcd_cos l.1).contDiffAt
  change ((Nat.lcmUpto B : ℂ) ^ s) * (((y (k, l, τ) : ℂ) * ξ ^ (τ : ℕ)) *
      iteratedDeriv s ((fun z : ℂ => aeval z (feldmanPoly B k.1)) *
        (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * z))) (m : ℂ)) = _
  rw [hmul]
  have hfilt :
      ∑ i ∈ Finset.range (s + 1),
        (s.choose i : ℂ) * iteratedDeriv i (fun z : ℂ => aeval z (feldmanPoly B k.1)) (m : ℂ) *
          iteratedDeriv (s - i) (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * z)) (m : ℂ) =
      ∑ t ∈ Finset.range (s / 2 + 1),
        (s.choose (s - 2 * t) : ℂ) *
          iteratedDeriv (s - 2 * t) (fun z : ℂ => aeval z (feldmanPoly B k.1)) (m : ℂ) *
          iteratedDeriv (2 * t) (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * z)) (m : ℂ) := by
    rw [← Finset.sum_filter_of_ne (p := fun i => Even (s - i))]
    · refine Finset.sum_bij (fun i _ => (s - i) / 2) ?_ ?_ ?_ ?_
      · intro i hi
        have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := Finset.mem_filter.mp hi₁
        have h2 := Finset.mem_filter.mp hi₂
        rcases h1.2 with ⟨k1, hk1⟩; rcases h2.2 with ⟨k2, hk2⟩
        have := Finset.mem_range.mp h1.1; have := Finset.mem_range.mp h2.1
        omega
      · intro t ht
        have := Finset.mem_range.mp ht
        refine ⟨s - 2 * t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨t, by omega⟩⟩, by omega⟩
      · intro i hi
        have h1 := Finset.mem_filter.mp hi
        rcases h1.2 with ⟨k1, hk1⟩
        have := Finset.mem_range.mp h1.1
        have heq1 : 2 * ((s - i) / 2) = s - i := by omega
        have heq2 : s - 2 * ((s - i) / 2) = i := by omega
        rw [heq2, heq1]
    · intro i _ hne
      by_contra hnot
      rw [iteratedDeriv_cos_mul_pi, if_neg hnot, mul_zero] at hne
      exact hne rfl
  rw [hfilt]
  set S_inner : ℂ := ∑ t ∈ Finset.range (s / 2 + 1),
    (s.choose (s - 2 * t) : ℂ) *
      iteratedDeriv (s - 2 * t) (fun z : ℂ => aeval z (feldmanPoly B k.1)) (m : ℂ) *
      iteratedDeriv (2 * t) (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * z)) (m : ℂ)
  rw [show ((Nat.lcmUpto B : ℂ) ^ s) * (((y (k, l, τ) : ℂ) * ξ ^ (τ : ℕ)) * S_inner) =
      (y (k, l, τ) : ℂ) * (ξ ^ (τ : ℕ) * (((Nat.lcmUpto B : ℂ) ^ s) * S_inner)) by ring]
  congr 1
  dsimp only [S_inner]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : 2 * t ≤ s := by have := Finset.mem_range.mp ht; omega
  rw [iteratedDeriv_aeval_eq, iteratedDeriv_cos_mul_pi, if_pos ⟨t, by ring⟩,
    Nat.mul_div_right t (by omega)]
  have hdesc : (s.choose (s - 2 * t) : ℂ) * ((s - 2 * t).factorial : ℂ) =
      (Nat.descFactorial s (s - 2 * t) : ℂ) := by
    have hnat := choose_mul_factorial_eq_desc (2 * t) (s - 2 * t)
    rw [show 2 * t + (s - 2 * t) = s by omega] at hnat
    exact_mod_cast hnat
  have hcf := cFeldScaled_spec hB k.1 m s (s - 2 * t) (by omega)
  dsimp only [W_int]
  push_cast
  rw [mul_pow, pow_add]
  have hrearr :
      ξ ^ (τ : ℕ) * ((Nat.lcmUpto B : ℂ) ^ s *
        ((s.choose (s - 2 * t) : ℂ) * (((s - 2 * t).factorial : ℂ) *
            (((feldmanPoly B k.1).comp (X + C (m : ℚ))).coeff (s - 2 * t) : ℂ)) *
          ((-1 : ℂ) ^ (l.1 * m) * (-1 : ℂ) ^ t * ((Real.pi : ℂ) ^ (2 * t) * (l.1 : ℂ) ^ (2 * t))))) =
      ((-1 : ℂ) ^ (l.1 * m) * (-1 : ℂ) ^ t *
        ((s.choose (s - 2 * t) : ℂ) * ((s - 2 * t).factorial : ℂ)) *
        ((Nat.lcmUpto B : ℂ) ^ s * (((feldmanPoly B k.1).comp (X + C (m : ℚ))).coeff (s - 2 * t) : ℂ)) *
        (l.1 : ℂ) ^ (2 * t)) * ξ ^ (τ : ℕ) * (Real.pi : ℂ) ^ (2 * t) := by ring
  rw [hrearr, hdesc, hcf]

private lemma aeval_A_poly_eq {B : ℕ} (hB : 0 < B) (K L' d : ℕ)
    (y : Fin K × Fin L' × Fin d → ℤ) (ξ : ℂ) (s m : ℕ) :
    aeval ξ (A_poly hB K L' d y s m) =
      ∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d,
        (y (k, l, τ) : ℂ) * ∑ t ∈ Finset.range (s / 2 + 1),
          (W_int hB k.1 l.1 m s t : ℂ) * ξ ^ (τ : ℕ) * ξ ^ (2 * t) := by
  unfold A_poly
  simp only [map_sum, map_mul, map_intCast, map_pow, Polynomial.aeval_X, eq_intCast, pow_add]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring

private theorem vanish_all_implies_y_zero
    {q : Polynomial ℤ} {ξ : ℂ} (hq_irred : Irreducible q) (hd_ne : q.natDegree ≠ 0)
    (hξ : aeval ξ q = 0) (hξ_ne : ξ ≠ 0)
    {B K L' S₀ : ℕ} (hB_pos : 0 < B) (hL'_le_S₀ : L' ≤ S₀)
    (y : Fin K × Fin L' × Fin q.natDegree → ℤ)
    (hvanish : ∀ m < 2 * K, ∀ s < S₀, aeval ξ (A_poly hB_pos K L' q.natDegree y s m) = 0) :
    y = 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · funext ⟨k, _, _⟩
    exact Fin.elim0 k
  set D_B := Nat.lcmUpto B
  have hDB_pos : 0 < D_B := Nat.lcmUpto_pos B
  let Q_poly : ℕ → Polynomial ℂ := fun l =>
    if h : l < L' then
      ∑ k : Fin K, C (∑ τ : Fin q.natDegree, (y (k, ⟨l, h⟩, τ) : ℂ) * ξ ^ (τ : ℕ)) *
        (feldmanPoly B k.1).map (algebraMap ℚ ℂ)
    else 0
  have hdegQ : ∀ l < L', (Q_poly l).natDegree < K := by
    intro l hl
    dsimp only [Q_poly]
    rw [dif_pos hl]
    have hle : (∑ k : Fin K, C (∑ τ : Fin q.natDegree, (y (k, ⟨l, hl⟩, τ) : ℂ) * ξ ^ (τ : ℕ)) *
        (feldmanPoly B k.1).map (algebraMap ℚ ℂ)).natDegree ≤ K - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, natDegree_feldmanPoly hB_pos]
      omega
    omega
  have hQ_zero_hyp : ∀ m < 2 * K, ∀ r : ℕ, 2 * r < S₀ →
      ∑ l ∈ Finset.range L',
        ∑ t ∈ Finset.range (r + 1),
          ((2 * r).choose (2 * t) : ℂ) * (-1 : ℂ) ^ t * ξ ^ (2 * t) *
            ((-1 : ℂ) ^ (l * m) * ((l : ℂ) ^ (2 * t) *
              (Polynomial.derivative^[2 * r - 2 * t] (Q_poly l)).eval (m : ℂ))) = 0 := by
    intro m hm r hr
    have hA0 := hvanish m hm (2 * r) hr
    have hDB_ne : ((D_B : ℂ) ^ (2 * r)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hDB_pos.ne')
    suffices heq :
        aeval ξ (A_poly hB_pos K L' q.natDegree y (2 * r) m) =
        ((D_B : ℂ) ^ (2 * r)) *
          ∑ l ∈ Finset.range L',
            ∑ t ∈ Finset.range (r + 1),
              ((2 * r).choose (2 * t) : ℂ) * (-1 : ℂ) ^ t * ξ ^ (2 * t) *
                ((-1 : ℂ) ^ (l * m) * ((l : ℂ) ^ (2 * t) *
                  (Polynomial.derivative^[2 * r - 2 * t] (Q_poly l)).eval (m : ℂ))) by
      rw [heq] at hA0
      exact (mul_eq_zero.mp hA0).resolve_left hDB_ne
    rw [aeval_A_poly_eq, Nat.mul_div_right r (by omega)]
    have hiter_C : ∀ (j : ℕ) (c : ℂ) (P : Polynomial ℂ),
        Polynomial.derivative^[j] (C c * P) = C c * Polynomial.derivative^[j] P := by
      intro j c P
      induction j with
      | zero => simp
      | succ n ih' =>
        rw [Function.iterate_succ_apply', ih', Polynomial.derivative_C_mul]
        exact congrArg (C c * ·) (Function.iterate_succ_apply' _ _ _).symm
    have hiter_sum : ∀ (j : ℕ) (f : Fin K → Polynomial ℂ),
        Polynomial.derivative^[j] (∑ k : Fin K, f k) = ∑ k : Fin K, Polynomial.derivative^[j] (f k) := by
      intro j f
      induction j with
      | zero => simp
      | succ n ih' =>
        rw [Function.iterate_succ_apply', ih', map_sum]
        refine Finset.sum_congr rfl fun k _ => (Function.iterate_succ_apply' _ _ _).symm
    have hiter_Q : ∀ (l : Fin L') (j : ℕ),
        (Polynomial.derivative^[j] (Q_poly l.1)).eval (m : ℂ) =
        ∑ k : Fin K, (∑ τ : Fin q.natDegree, (y (k, l, τ) : ℂ) * ξ ^ (τ : ℕ)) *
          ((j.factorial : ℂ) * (((feldmanPoly B k.1).comp (X + C (m : ℚ))).coeff j : ℂ)) := by
      intro l j
      dsimp only [Q_poly]
      rw [dif_pos l.2, hiter_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hiter_C, Polynomial.eval_mul, Polynomial.eval_C]
      congr 1
      rw [← iteratedDeriv_eval_poly]
      have hfun : (fun w : ℂ => ((feldmanPoly B k.1).map (algebraMap ℚ ℂ)).eval w) =
          fun w => aeval w (feldmanPoly B k.1) := by
        funext w; rw [aeval_def, eval₂_eq_eval_map]
      rw [hfun, iteratedDeriv_aeval_eq]
    rw [← Fin.sum_univ_eq_sum_range _ L', Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    have hswap : ∑ k : Fin K, ∑ τ : Fin q.natDegree,
          (y (k, l, τ) : ℂ) * ∑ t ∈ Finset.range (r + 1),
            (W_int hB_pos k.1 l.1 m (2 * r) t : ℂ) * ξ ^ (τ : ℕ) * ξ ^ (2 * t) =
        ∑ t ∈ Finset.range (r + 1), ∑ k : Fin K,
          (∑ τ : Fin q.natDegree, (y (k, l, τ) : ℂ) * ξ ^ (τ : ℕ)) *
            ((W_int hB_pos k.1 l.1 m (2 * r) t : ℂ) * ξ ^ (2 * t)) := by
      conv_lhs =>
        arg 2; ext k; arg 2; ext τ
        rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext k
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ => by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [hiter_Q l (2 * r - 2 * t), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdesc : ((2 * r).choose (2 * t) : ℂ) * ((2 * r - 2 * t).factorial : ℂ) =
        (Nat.descFactorial (2 * r) (2 * r - 2 * t) : ℂ) := by
      rw [← Nat.choose_symm (by omega : 2 * t ≤ 2 * r)]
      have hnat := choose_mul_factorial_eq_desc (2 * t) (2 * r - 2 * t)
      rw [show 2 * t + (2 * r - 2 * t) = 2 * r by omega] at hnat
      exact_mod_cast hnat
    have hcf := cFeldScaled_spec hB_pos k.1 m (2 * r) (2 * r - 2 * t) (by omega)
    dsimp only [W_int]
    push_cast
    rw [pow_add]
    have hrearr :
        ((D_B : ℂ) ^ (2 * r)) *
          (((2 * r).choose (2 * t) : ℂ) * (-1 : ℂ) ^ t * ξ ^ (2 * t) *
            ((-1 : ℂ) ^ (l.1 * m) * ((l.1 : ℂ) ^ (2 * t) *
              ((∑ τ : Fin q.natDegree, (y (k, l, τ) : ℂ) * ξ ^ (τ : ℕ)) *
                (((2 * r - 2 * t).factorial : ℂ) *
                  (((feldmanPoly B k.1).comp (X + C (m : ℚ))).coeff (2 * r - 2 * t) : ℂ)))))) =
        (∑ τ : Fin q.natDegree, (y (k, l, τ) : ℂ) * ξ ^ (τ : ℕ)) *
          (((-1 : ℂ) ^ (l.1 * m) * (-1 : ℂ) ^ t *
            (((2 * r).choose (2 * t) : ℂ) * ((2 * r - 2 * t).factorial : ℂ)) *
            ((D_B : ℂ) ^ (2 * r) * (((feldmanPoly B k.1).comp (X + C (m : ℚ))).coeff (2 * r - 2 * t) : ℂ)) *
            (l.1 : ℂ) ^ (2 * t)) * ξ ^ (2 * t)) := by ring
    rw [hrearr, hdesc, hcf]
  have hQ_all_zero := alg_zero_estimate hL'_le_S₀ hξ_ne Q_poly hdegQ hQ_zero_hyp
  funext ⟨k, l, τ⟩
  have hc_zero : ∀ k' : Fin K, ∑ τ' : Fin q.natDegree, (y (k', l, τ') : ℂ) * ξ ^ (τ' : ℕ) = 0 := by
    have hdesc_ind : ∀ m : ℕ, ∀ k' : Fin K, K - 1 - k'.1 = m →
        ∑ τ' : Fin q.natDegree, (y (k', l, τ') : ℂ) * ξ ^ (τ' : ℕ) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro k' hk'
        have hQl := hQ_all_zero l.1 l.2
        dsimp only [Q_poly] at hQl
        rw [dif_pos l.2] at hQl
        have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff k'.1) hQl
        rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
        rw [Finset.sum_eq_single k'] at hcoeff
        · rw [Polynomial.coeff_C_mul] at hcoeff
          have hlead_ne : ((feldmanPoly B k'.1).map (algebraMap ℚ ℂ)).coeff k'.1 ≠ 0 := by
            rw [Polynomial.coeff_map]
            have hdeg := natDegree_feldmanPoly hB_pos k'.1
            have hp0 : feldmanPoly B k'.1 ≠ 0 := by
              unfold feldmanPoly
              have h1 : deltaPoly B ≠ 0 := fun h0 => by
                have := natDegree_deltaPoly B; rw [h0, natDegree_zero] at this; omega
              have h2 : deltaPoly (k'.1 % B) ≠ 0 := by
                rw [deltaPoly_eq_prod]
                refine Finset.prod_ne_zero_iff.mpr fun t _ h0 => ?_
                have := congrArg (fun p : Polynomial ℚ => p.coeff 0) h0
                simp at this
              exact mul_ne_zero (pow_ne_zero _ h1) h2
            have hl0 : (feldmanPoly B k'.1).coeff (feldmanPoly B k'.1).natDegree ≠ 0 :=
              Polynomial.leadingCoeff_ne_zero.mpr hp0
            rw [hdeg] at hl0
            exact (map_ne_zero (algebraMap ℚ ℂ)).mpr hl0
          exact (mul_eq_zero.mp hcoeff).resolve_right hlead_ne
        · intro j _ hjne
          by_cases hlt' : j.1 < k'.1
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
            rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, natDegree_feldmanPoly hB_pos]
            exact hlt'
          · have hgt' : k'.1 < j.1 := by
              have : j.1 ≠ k'.1 := fun h => hjne (Fin.ext h)
              omega
            rw [ih (K - 1 - j.1) (by omega) j rfl, map_zero, zero_mul, Polynomial.coeff_zero]
        · intro hnot; exact absurd (Finset.mem_univ k') hnot
    intro k'
    exact hdesc_ind (K - 1 - k'.1) k' rfl
  have hck := hc_zero k
  let R : Polynomial ℤ := ∑ τ' : Fin q.natDegree, C (y (k, l, τ')) * X ^ τ'.1
  have hR_eval : aeval ξ R = 0 := by
    dsimp only [R]
    simp only [map_sum, map_mul, map_intCast, map_pow, Polynomial.aeval_X, eq_intCast]
    exact hck
  have hR_deg : R.natDegree < q.natDegree := by
    dsimp only [R]
    have hle : (∑ τ' : Fin q.natDegree, C (y (k, l, τ')) * X ^ τ'.1).natDegree ≤ q.natDegree - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun τ' _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    omega
  have hR0 := eq_zero_of_aeval_eq_zero hq_irred hd_ne hξ hR_eval hR_deg
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff τ.1) hR0
  rw [Polynomial.coeff_zero] at hc
  dsimp only [R] at hc
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single τ] at hc
  · simpa [Polynomial.coeff_C_mul_X_pow] using hc
  · intro τ' _ hne'
    have hne_val : τ.1 ≠ τ'.1 := fun h => hne' (Fin.ext h.symm)
    simp [hne_val]
  · intro hnot; exact absurd (Finset.mem_univ τ) hnot

private theorem siegel_step
    {q : Polynomial ℤ} {ξ : ℂ} (hd1 : 1 ≤ q.natDegree) (hq_ne : q ≠ 0) (hξ : aeval ξ q = 0)
    {B M₀ K L' S₀ : ℕ} (hB_pos : 0 < B) (hM₀_pos : 1 ≤ M₀) (hK_pos : 1 ≤ K) (hL'_pos : 1 ≤ L')
    (hS₀_pos : 1 ≤ S₀) (hK_eq : K = 120 * M₀) (hS₀_eq : S₀ = 60 * L')
    (hq1_le_exp : ((∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i).natAbs : ℕ) : ℝ) ^ (q.natDegree + S₀) ≤
      Real.exp (11 * (B : ℝ) * (S₀ : ℝ)))
    (hW_bound : ∀ (k : Fin K) (l : Fin L') (m s t : ℕ), m < 4 * K → s < S₀ → t ≤ s / 2 →
      |(W_int hB_pos k.1 l.1 m s t : ℝ)| ≤
        (S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀)
    (htiny_le : (2 : ℝ) * ((q.natDegree : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
      ((L' : ℝ) ^ S₀) * (5 : ℝ) ^ (q.natDegree + S₀) * (S₀ : ℝ) * (2 * (K : ℝ))) ≤
      Real.exp ((B : ℝ) * (S₀ : ℝ))) :
    ∃ y : Fin K × Fin L' × Fin q.natDegree → ℤ,
      y ≠ 0 ∧
      (∀ j, |(y j : ℝ)| ≤ Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ))) ∧
      (∀ m < M₀, ∀ s < S₀, aeval ξ (A_poly hB_pos K L' q.natDegree y s m) = 0) := by
  set d := q.natDegree
  set q1 := ∑ i ∈ Finset.range (d + 1), (q.coeff i).natAbs
  have hd_pos : 0 < d := by omega
  have hred : ∀ n : ℕ, n ≤ d + S₀ → ∃ w : Fin d → ℤ,
      (q.leadingCoeff : ℂ) ^ (d + S₀) * ξ ^ n = ∑ ν : Fin d, (w ν : ℂ) * ξ ^ (ν : ℕ) ∧
      ∑ ν : Fin d, (w ν).natAbs ≤ q1 ^ (d + S₀) :=
    fun n hn => pow_reduction_uniform q hd1 hξ (d + S₀) hn
  let w_red : ℕ → Fin d → ℤ := fun n ν =>
    if h : n ≤ d + S₀ then Classical.choose (hred n h) ν else 0
  have hw_eq : ∀ (n : ℕ), n ≤ d + S₀ →
      (q.leadingCoeff : ℂ) ^ (d + S₀) * ξ ^ n = ∑ ν : Fin d, (w_red n ν : ℂ) * ξ ^ (ν : ℕ) := by
    intro n hn
    have hspec := (Classical.choose_spec (hred n hn)).1
    simpa [w_red, hn] using hspec
  have hw_bound : ∀ (n : ℕ), n ≤ d + S₀ → ∑ ν : Fin d, (w_red n ν).natAbs ≤ q1 ^ (d + S₀) := by
    intro n hn
    have hspec := (Classical.choose_spec (hred n hn)).2
    simpa [w_red, hn] using hspec
  let M_mat : (Fin S₀ × Fin M₀ × Fin d) → (Fin K × Fin L' × Fin d) → ℤ :=
    fun ⟨s, m, ν⟩ ⟨k, l, τ⟩ =>
      ∑ t ∈ Finset.range (s.1 / 2 + 1), W_int hB_pos k.1 l.1 m.1 s.1 t * w_red (τ.1 + 2 * t) ν
  let R_row : ℕ := max 1 (Finset.univ.sup fun i => ∑ j, (M_mat i j).natAbs)
  have hR_pos : 1 ≤ R_row := le_max_left _ _
  have hrow_le : ∀ i, ∑ j, (M_mat i j).natAbs ≤ R_row :=
    fun i => (Finset.le_sup (f := fun i => ∑ j, (M_mat i j).natAbs) (Finset.mem_univ i)).trans (le_max_right _ _)
  have h2R_le : (2 * (R_row : ℝ)) ≤ Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) := by
    have hsup_le : ∀ i : Fin S₀ × Fin M₀ × Fin d,
        2 * ((∑ j : Fin K × Fin L' × Fin d, (M_mat i j).natAbs : ℕ) : ℝ) ≤
          Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) := by
      rintro ⟨s, m, ν⟩
      have hcard_j : (Fintype.card (Fin K × Fin L' × Fin d) : ℝ) = (d : ℝ) * (K : ℝ) * (L' : ℝ) := by
        simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      have hentry : ∀ j : Fin K × Fin L' × Fin d,
          ((M_mat (s, m, ν) j).natAbs : ℝ) ≤
            ((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
              Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀ *
              Real.exp (11 * (B : ℝ) * (S₀ : ℝ)) := by
        rintro ⟨k, l, τ⟩
        have htri : ((M_mat (s, m, ν) (k, l, τ)).natAbs : ℝ) ≤
            ∑ t ∈ Finset.range (s.1 / 2 + 1),
              |(W_int hB_pos k.1 l.1 m.1 s.1 t : ℝ)| * ((w_red (τ.1 + 2 * t) ν).natAbs : ℝ) := by
          have h1 : |(M_mat (s, m, ν) (k, l, τ) : ℝ)| = ((M_mat (s, m, ν) (k, l, τ)).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [← h1]
          dsimp only [M_mat]
          push_cast
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          rw [abs_mul]
          conv_lhs => arg 2; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hterm : ∀ t ∈ Finset.range (s.1 / 2 + 1),
            |(W_int hB_pos k.1 l.1 m.1 s.1 t : ℝ)| * ((w_red (τ.1 + 2 * t) ν).natAbs : ℝ) ≤
              (S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
                (L' : ℝ) ^ S₀ * Real.exp (11 * (B : ℝ) * (S₀ : ℝ)) := by
          intro t ht
          have ht' : t ≤ s.1 / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have hwb : ((w_red (τ.1 + 2 * t) ν).natAbs : ℝ) ≤ Real.exp (11 * (B : ℝ) * (S₀ : ℝ)) := by
            have h1 : (w_red (τ.1 + 2 * t) ν).natAbs ≤ q1 ^ (d + S₀) :=
              (Finset.single_le_sum (f := fun μ => (w_red (τ.1 + 2 * t) μ).natAbs)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ ν)).trans (hw_bound _ (by omega))
            exact (by exact_mod_cast h1 : ((w_red _ ν).natAbs : ℝ) ≤ (q1 : ℝ) ^ (d + S₀)).trans hq1_le_exp
          exact mul_le_mul (hW_bound k l m.1 s.1 t (by omega) s.2 ht') hwb
            (Nat.cast_nonneg _) (by positivity)
        calc ((M_mat (s, m, ν) (k, l, τ)).natAbs : ℝ)
            ≤ ∑ _t ∈ Finset.range (s.1 / 2 + 1),
                (S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
                  (L' : ℝ) ^ S₀ * Real.exp (11 * (B : ℝ) * (S₀ : ℝ)) :=
              htri.trans (Finset.sum_le_sum hterm)
          _ = ((s.1 / 2 + 1 : ℕ) : ℝ) * ((S₀.factorial : ℝ) *
                Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
                (L' : ℝ) ^ S₀ * Real.exp (11 * (B : ℝ) * (S₀ : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((S₀ : ℝ) + 1) * ((S₀.factorial : ℝ) *
                Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
                (L' : ℝ) ^ S₀ * Real.exp (11 * (B : ℝ) * (S₀ : ℝ))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast (by omega : s.1 / 2 + 1 ≤ S₀ + 1)
          _ = ((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
                Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀ *
                Real.exp (11 * (B : ℝ) * (S₀ : ℝ)) := by ring
      have hsum_j : ((∑ j : Fin K × Fin L' × Fin d, (M_mat (s, m, ν) j).natAbs : ℕ) : ℝ) ≤
          (d : ℝ) * (K : ℝ) * (L' : ℝ) *
            (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
              Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀ *
              Real.exp (11 * (B : ℝ) * (S₀ : ℝ))) := by
        rw [Nat.cast_sum]
        calc ∑ j : Fin K × Fin L' × Fin d, ((M_mat (s, m, ν) j).natAbs : ℝ)
            ≤ ∑ _j : Fin K × Fin L' × Fin d,
                (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
                  Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀ *
                  Real.exp (11 * (B : ℝ) * (S₀ : ℝ))) :=
              Finset.sum_le_sum fun j _ => hentry j
          _ = (Fintype.card (Fin K × Fin L' × Fin d) : ℝ) * _ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = _ := by rw [hcard_j]
      have h1_le : (1 : ℝ) ≤ (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ)) := by
        have h5 : (1 : ℝ) ≤ (5 : ℝ) ^ (d + S₀) := one_le_pow₀ (by norm_num)
        have hS1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀_pos
        have hK1 : (1 : ℝ) ≤ 2 * (K : ℝ) := by
          have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
          linarith only [this]
        have h5S : (1 : ℝ) ≤ (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) := by nlinarith only [h5, hS1]
        nlinarith only [h5S, hK1]
      have hsmall :
          2 * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) * (L' : ℝ) ^ S₀) ≤
            Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
        calc 2 * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) * (L' : ℝ) ^ S₀)
            ≤ 2 * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) * (L' : ℝ) ^ S₀) *
                ((5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ))) :=
              le_mul_of_one_le_right (by positivity) h1_le
          _ = (2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
                ((L' : ℝ) ^ S₀) * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ))) := by ring
          _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := htiny_le
      calc 2 * ((∑ j : Fin K × Fin L' × Fin d, (M_mat (s, m, ν) j).natAbs : ℕ) : ℝ)
          ≤ (2 * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) * (L' : ℝ) ^ S₀)) *
              (Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * Real.exp (11 * (B : ℝ) * (S₀ : ℝ))) := by
            have := mul_le_mul_of_nonneg_left hsum_j (by norm_num : (0 : ℝ) ≤ 2)
            linarith only [this]
        _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) *
              (Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * Real.exp (11 * (B : ℝ) * (S₀ : ℝ))) :=
            mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ = Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hR_cases : R_row = 1 ∨ ∃ i, R_row = ∑ j, (M_mat i j).natAbs := by
      by_cases h1 : (Finset.univ.sup fun i => ∑ j, (M_mat i j).natAbs) ≤ 1
      · left; exact max_eq_left h1
      · right
        dsimp only [R_row]
        rw [max_eq_right (by omega : 1 ≤ _)]
        have hne : (Finset.univ : Finset (Fin S₀ × Fin M₀ × Fin d)).Nonempty :=
          ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i => ∑ j, (M_mat i j).natAbs)
        exact ⟨i, by simpa [Finset.sup'_eq_sup] using hi⟩
    rcases hR_cases with h1 | ⟨i, hi⟩
    · rw [h1, Nat.cast_one, mul_one]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [exp_one_gt_271]
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
      have hS1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀_pos
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
      exact h2e.trans (Real.exp_le_exp.mpr (by nlinarith only [hB1, hS1, hK0]))
    · rw [hi]; exact hsup_le i
  have hcard_eq : Fintype.card (Fin K × Fin L' × Fin d) = 2 * Fintype.card (Fin S₀ × Fin M₀ × Fin d) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [hK_eq, hS₀_eq]
    ring
  have hcard_pos : 0 < Fintype.card (Fin S₀ × Fin M₀ × Fin d) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hd_pos)
  obtain ⟨y, hy_ne, hy_abs, hy_zero⟩ :=
    siegel_int_double M_mat R_row hR_pos hcard_eq hcard_pos hrow_le
  refine ⟨y, hy_ne, fun j => (by exact_mod_cast hy_abs j : |(y j : ℝ)| ≤ 2 * (R_row : ℝ)).trans h2R_le, ?_⟩
  intro m hm s hs
  have ha_ne : (q.leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  suffices h : (q.leadingCoeff : ℂ) ^ (d + S₀) * aeval ξ (A_poly hB_pos K L' d y s m) = 0 from
    (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha_ne)
  rw [aeval_A_poly_eq, Finset.mul_sum]
  have hstep : ∑ k : Fin K, (q.leadingCoeff : ℂ) ^ (d + S₀) *
        ∑ l : Fin L', ∑ τ : Fin d, (y (k, l, τ) : ℂ) *
          ∑ t ∈ Finset.range (s / 2 + 1), (W_int hB_pos k.1 l.1 m s t : ℂ) * ξ ^ (τ : ℕ) * ξ ^ (2 * t) =
      ∑ ν : Fin d, ((∑ j : Fin K × Fin L' × Fin d, M_mat (⟨s, hs⟩, ⟨m, hm⟩, ν) j * y j : ℤ) : ℂ) * ξ ^ (ν : ℕ) := by
    calc ∑ k : Fin K, (q.leadingCoeff : ℂ) ^ (d + S₀) *
            ∑ l : Fin L', ∑ τ : Fin d, (y (k, l, τ) : ℂ) *
              ∑ t ∈ Finset.range (s / 2 + 1), (W_int hB_pos k.1 l.1 m s t : ℂ) * ξ ^ (τ : ℕ) * ξ ^ (2 * t)
        = ∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d, ∑ t ∈ Finset.range (s / 2 + 1),
            (y (k, l, τ) : ℂ) * (W_int hB_pos k.1 l.1 m s t : ℂ) *
              ((q.leadingCoeff : ℂ) ^ (d + S₀) * ξ ^ (τ.1 + 2 * t)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by rw [pow_add]; ring
      _ = ∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d, ∑ t ∈ Finset.range (s / 2 + 1),
            ∑ ν : Fin d, ((W_int hB_pos k.1 l.1 m s t * w_red (τ.1 + 2 * t) ν * y (k, l, τ) : ℤ) : ℂ) * ξ ^ (ν : ℕ) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun t ht => ?_
          have ht' : 2 * t ≤ s := by have := Finset.mem_range.mp ht; omega
          rw [hw_eq (τ.1 + 2 * t) (by omega), Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by push_cast; ring
      _ = ∑ ν : Fin d, ∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d,
            ((M_mat (⟨s, hs⟩, ⟨m, hm⟩, ν) (k, l, τ) * y (k, l, τ) : ℤ) : ℂ) * ξ ^ (ν : ℕ) := by
          conv_lhs =>
            arg 2; ext k; arg 2; ext l; arg 2; ext τ
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext k; arg 2; ext l
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext k
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun τ _ => ?_
          dsimp only [M_mat]
          rw [Finset.sum_mul, Int.cast_sum, Finset.sum_mul]
      _ = ∑ ν : Fin d, ((∑ j : Fin K × Fin L' × Fin d, M_mat (⟨s, hs⟩, ⟨m, hm⟩, ν) j * y j : ℤ) : ℂ) * ξ ^ (ν : ℕ) := by
          refine Finset.sum_congr rfl fun ν _ => ?_
          simp_rw [← Finset.sum_mul]
          congr 1
          simp_rw [Fintype.sum_prod_type]
          push_cast
          rfl
  rw [hstep]
  refine Finset.sum_eq_zero fun ν _ => ?_
  rw [hy_zero (⟨s, hs⟩, ⟨m, hm⟩, ν), Int.cast_zero, zero_mul]

private theorem extrapolation_step_vanish
    {d B M₀ K L' S₀ : ℕ} {L : ℝ} {ξ : ℂ}
    (hB_pos : 0 < B) (hd_r_ge1 : (1 : ℝ) ≤ (d : ℝ)) (hB_r_ge : (10 : ℝ) ^ 39 ≤ (B : ℝ))
    (hL_ge : (10 : ℝ) ^ 40 ≤ L) (hB_le_L : (B : ℝ) ≤ (11 / 100 : ℝ) * L)
    (hM₀_pos : 1 ≤ M₀) (hK_pos : 1 ≤ K) (hL'_pos : 1 ≤ L') (hS₀_pos : 1 ≤ S₀)
    (hS0_eq_r : (S₀ : ℝ) = 60000 * (d : ℝ)) (hM0_eq_r : (M₀ : ℝ) = 100 * (d : ℝ) * (B : ℝ))
    (hK_eq_r : (K : ℝ) = 12000 * (d : ℝ) * (B : ℝ)) (hK_le_B2 : (K : ℝ) ≤ (B : ℝ) ^ 2)
    (hlt : ‖(Real.pi : ℂ) - ξ‖ < Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L))
    (y : Fin K × Fin L' × Fin d → ℤ)
    (htiny_le : (2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
      ((L' : ℝ) ^ S₀) * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ))) ≤
      Real.exp ((B : ℝ) * (S₀ : ℝ)))
    (hinit : ∀ m < M₀, ∀ s < S₀, aeval ξ (A_poly hB_pos K L' d y s m) = 0)
    (hliouv : ∀ m < 4 * K, ∀ s < S₀, aeval ξ (A_poly hB_pos K L' d y s m) ≠ 0 →
      Real.exp (-(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) ≤
        ‖aeval ξ (A_poly hB_pos K L' d y s m)‖ / (Nat.lcmUpto B : ℝ) ^ s)
    (hdiff_bound : ∀ m < 4 * K, ∀ s < S₀,
      ‖iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ) -
        aeval ξ (A_poly hB_pos K L' d y s m) / ((Nat.lcmUpto B : ℂ) ^ s)‖ ≤
      Real.exp ((38 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) * ‖(Real.pi : ℂ) - ξ‖)
    (hU_bound : ∀ M : ℕ, M ≤ 2 * K → ∀ w : ℂ, ‖w‖ = 15 * (M : ℝ) →
      ‖F_aux B K L' d y ξ w‖ ≤
        Real.exp ((35 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (4 / 5 : ℝ) * (M : ℝ) * (S₀ : ℝ))) :
    ∀ M : ℕ, M ≤ 2 * K → ∀ m < M, ∀ s < S₀, aeval ξ (A_poly hB_pos K L' d y s m) = 0 := by
  set D_B := Nat.lcmUpto B
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro hM_le m hm s hs
    by_cases hle0 : M ≤ M₀
    · exact hinit m (by omega) s hs
    · set M' : ℕ := max M₀ ((M + 1) / 2) with hM'_def
      have hM0_le_M' : M₀ ≤ M' := le_max_left _ _
      have hM'_lt_M : M' < M := max_lt (by omega) (by omega)
      have hM'_le_2K : M' ≤ 2 * K := le_trans hM'_lt_M.le hM_le
      have hm_lt_2M' : m < 2 * M' := by
        have : (M + 1) / 2 ≤ M' := le_max_right _ _
        omega
      have hih := ih M' hM'_lt_M hM'_le_2K
      set δ : ℝ := Real.exp ((38 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) * ‖(Real.pi : ℂ) - ξ‖
      have hδ0 : 0 ≤ δ := by positivity
      have hδ_on : ∀ r < M', ∀ i < S₀, ‖iteratedDeriv i (F_aux B K L' d y ξ) (r : ℂ)‖ ≤ δ := by
        intro r hr i hi
        have h1 := hdiff_bound r (by omega) i hi
        rw [hih r hr i hi, zero_div, sub_zero] at h1
        exact h1
      set U : ℝ := Real.exp ((35 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (4 / 5 : ℝ) * (M' : ℝ) * (S₀ : ℝ))
      have hext := extrapolate_nat (differentiable_F_aux B K L' d y ξ) (by omega : 1 ≤ M') hS₀_pos
        hδ0 hδ_on (hU_bound M' hM'_le_2K) hm_lt_2M' s
      set E_nat : ℝ := (M' : ℝ) * (S₀ : ℝ) * Real.exp (1 / 3) * (48 * Real.exp 1) ^ (S₀ * M') *
          (48 * (M' : ℝ)) ^ S₀ * δ
      change ‖iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ)‖ ≤
        (s.factorial : ℝ) * (E_nat + (1 / 7 : ℝ) ^ (S₀ * M') * (U + E_nat)) at hext
      by_contra hAne
      have hLio := hliouv m (by omega) s hs hAne
      have hM0_r_le_M' : (M₀ : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM0_le_M'
      have hM'_r_le_2K : (M' : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hM'_le_2K
      have hM'S0_pos : (100000 : ℝ) ≤ (M' : ℝ) * (S₀ : ℝ) := by
        have hM0_ge : (100 : ℝ) ≤ (M₀ : ℝ) := by
          have hdB : (1 : ℝ) ≤ (d : ℝ) * (B : ℝ) := by nlinarith only [hd_r_ge1, hB_r_ge]
          linarith only [hM0_eq_r, hdB]
        have hS0_ge : (60000 : ℝ) ≤ (S₀ : ℝ) := by linarith only [hS0_eq_r, hd_r_ge1]
        have hM'_ge : (100 : ℝ) ≤ (M' : ℝ) := by linarith only [hM0_ge, hM0_r_le_M']
        nlinarith only [hM'_ge, hS0_ge]
      have hfac_exp : (s.factorial : ℝ) ≤ Real.exp ((1 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) := by
        have hf1 : (s.factorial : ℝ) ≤ (S₀.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hs.le
        have hf2 : (S₀.factorial : ℝ) ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
          have h1_le : (1 : ℝ) ≤ 2 * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) *
              (L' : ℝ) ^ S₀ * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ))) := by
            have hS1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀_pos
            have hL1 : (1 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hL'_pos
            have hLpow : (1 : ℝ) ≤ (L' : ℝ) ^ S₀ := one_le_pow₀ hL1
            have h5 : (1 : ℝ) ≤ (5 : ℝ) ^ (d + S₀) := one_le_pow₀ (by norm_num)
            have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
            have hdK : (1 : ℝ) ≤ (d : ℝ) * (K : ℝ) := by nlinarith only [hd_r_ge1, hK1]
            have ha : (1 : ℝ) ≤ (d : ℝ) * (K : ℝ) * (L' : ℝ) := by nlinarith only [hdK, hL1]
            have hb : (1 : ℝ) ≤ ((S₀ : ℝ) + 1) * (L' : ℝ) ^ S₀ := by nlinarith only [hS1, hLpow]
            have h5S : (1 : ℝ) ≤ (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) := by nlinarith only [h5, hS1]
            have hc : (1 : ℝ) ≤ (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ)) := by nlinarith only [h5S, hK1]
            have hbc : (1 : ℝ) ≤ (((S₀ : ℝ) + 1) * (L' : ℝ) ^ S₀) * ((5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ))) :=
              by nlinarith only [hb, hc]
            nlinarith only [ha, hbc]
          calc (S₀.factorial : ℝ)
              ≤ (S₀.factorial : ℝ) * (2 * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) *
                  (L' : ℝ) ^ S₀ * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ)))) :=
                le_mul_of_one_le_right (Nat.cast_nonneg _) h1_le
            _ = (2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
                  ((L' : ℝ) ^ S₀) * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ))) := by ring
            _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := htiny_le
        refine (hf1.trans hf2).trans (Real.exp_le_exp.mpr ?_)
        have hBS_nn : (0 : ℝ) ≤ (B : ℝ) * (S₀ : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [hM0_eq_r]
        nlinarith only [hd_r_ge1, hBS_nn]
      have hbig_lt : (s.factorial : ℝ) * ((1 / 7 : ℝ) ^ (S₀ * M') * U) <
          (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) := by
        have h7 : (1 / 7 : ℝ) ^ (S₀ * M') ≤ Real.exp (-(19 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) := by
          calc (1 / 7 : ℝ) ^ (S₀ * M')
              ≤ (Real.exp (-(19 / 10 : ℝ))) ^ (S₀ * M') :=
                pow_le_pow_left₀ (by norm_num) one_div_seven_le_exp _
            _ = Real.exp (-(19 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) := by
                rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have h4_lt : (4 : ℝ) < Real.exp ((1 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) := by
          have := Real.add_one_le_exp ((1 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ))
          linarith only [this, hM'S0_pos]
        have hexp_cmp :
            (1 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (-(19 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) +
              ((35 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (4 / 5 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) +
              (1 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ) ≤
            -(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) := by
          have hS0_nn : (0 : ℝ) ≤ (S₀ : ℝ) := Nat.cast_nonneg _
          nlinarith only [hM0_r_le_M', hS0_nn]
        have hprod : (s.factorial : ℝ) * ((1 / 7 : ℝ) ^ (S₀ * M') * U) ≤
            Real.exp ((1 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (-(19 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) +
              ((35 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (4 / 5 : ℝ) * (M' : ℝ) * (S₀ : ℝ))) := by
          calc (s.factorial : ℝ) * ((1 / 7 : ℝ) ^ (S₀ * M') * U)
              ≤ Real.exp ((1 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) *
                  (Real.exp (-(19 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) * U) :=
                mul_le_mul hfac_exp (mul_le_mul_of_nonneg_right h7 (by positivity))
                  (by positivity) (by positivity)
            _ = Real.exp ((1 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (-(19 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) +
                  ((35 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (4 / 5 : ℝ) * (M' : ℝ) * (S₀ : ℝ))) := by
                dsimp [U]; rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        have hmul4 : 4 * ((s.factorial : ℝ) * ((1 / 7 : ℝ) ^ (S₀ * M') * U)) <
            Real.exp (-(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) := by
          calc 4 * ((s.factorial : ℝ) * ((1 / 7 : ℝ) ^ (S₀ * M') * U))
              < Real.exp ((1 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) *
                  Real.exp ((1 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (-(19 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) +
                    ((35 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (4 / 5 : ℝ) * (M' : ℝ) * (S₀ : ℝ))) := by
                refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprod (by norm_num)) ?_
                exact mul_lt_mul_of_pos_right h4_lt (Real.exp_pos _)
            _ = Real.exp ((1 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (-(19 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) +
                  ((35 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (4 / 5 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) +
                  (1 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) := Real.exp_le_exp.mpr hexp_cmp
        linarith only [hmul4]
      have hE_amp : (s.factorial : ℝ) * (2 * E_nat) ≤
          Real.exp ((51 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) * δ := by
        have h48e : (48 * Real.exp 1) ^ (S₀ * M') ≤ Real.exp (5 * (M' : ℝ) * (S₀ : ℝ)) := by
          calc (48 * Real.exp 1) ^ (S₀ * M')
              ≤ (Real.exp 5) ^ (S₀ * M') := pow_le_pow_left₀ (by positivity) forty_eight_exp_le_exp_five _
            _ = Real.exp (5 * (M' : ℝ) * (S₀ : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have h48M : (48 * (M' : ℝ)) ^ S₀ ≤ Real.exp ((3 / 100 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) := by
          have h48M_le : 48 * (M' : ℝ) ≤ (B : ℝ) ^ 3 := by
            have h1 : 48 * (M' : ℝ) ≤ 96 * (K : ℝ) := by linarith only [hM'_r_le_2K]
            have h2 : 96 * (K : ℝ) ≤ (B : ℝ) ^ 3 := by
              have h96 : (96 : ℝ) ≤ (B : ℝ) := by linarith only [hB_r_ge]
              calc 96 * (K : ℝ) ≤ (B : ℝ) * (B : ℝ) ^ 2 :=
                    mul_le_mul h96 hK_le_B2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                _ = (B : ℝ) ^ 3 := by ring
            linarith only [h1, h2]
          have hB3_exp : (B : ℝ) ^ 3 ≤ Real.exp ((3 / 100 : ℝ) * (M' : ℝ)) := by
            have hB_le : (B : ℝ) ≤ Real.exp ((1 / 100 : ℝ) * (M' : ℝ)) := by
              have h1 : (B : ℝ) ≤ (1 / 100 : ℝ) * (M' : ℝ) := by
                have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
                have : (100 : ℝ) * (B : ℝ) ≤ (M₀ : ℝ) := by rw [hM0_eq_r]; nlinarith only [hd_r_ge1, hB_nn]
                linarith only [this, hM0_r_le_M']
              linarith only [h1, Real.add_one_le_exp ((1 / 100 : ℝ) * (M' : ℝ))]
            calc (B : ℝ) ^ 3 ≤ (Real.exp ((1 / 100 : ℝ) * (M' : ℝ))) ^ 3 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 3
              _ = Real.exp ((3 / 100 : ℝ) * (M' : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          calc (48 * (M' : ℝ)) ^ S₀
              ≤ (Real.exp ((3 / 100 : ℝ) * (M' : ℝ))) ^ S₀ :=
                pow_le_pow_left₀ (by positivity) (h48M_le.trans hB3_exp) S₀
            _ = Real.exp ((3 / 100 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
        have hpref : 2 * (M' : ℝ) * (S₀ : ℝ) * Real.exp (1 / 3) ≤
            Real.exp ((6 / 100 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) := by
          have he13 : Real.exp (1 / 3 : ℝ) ≤ 2 := by
            have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 < (2 : ℝ) ^ 3 := by
              rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num]
              linarith only [exp_one_lt_272]
            exact (lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow).le
          have h4 : 4 * (M' : ℝ) * (S₀ : ℝ) ≤ Real.exp ((6 / 100 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) := by
            have hsq : ((6 / 100 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) ^ 2 / 2 ≤
                Real.exp ((6 / 100 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) := by
              have := Real.pow_div_factorial_le_exp ((6 / 100 : ℝ) * (M' : ℝ) * (S₀ : ℝ))
                (by linarith only [hM'S0_pos]) 2
              simpa [Nat.factorial] using this
            nlinarith only [hsq, hM'S0_pos]
          have hMS_nn : (0 : ℝ) ≤ (M' : ℝ) * (S₀ : ℝ) := by linarith only [hM'S0_pos]
          nlinarith only [he13, h4, hMS_nn]
        have hrearr : (s.factorial : ℝ) * (2 * E_nat) =
            ((s.factorial : ℝ) * (2 * (M' : ℝ) * (S₀ : ℝ) * Real.exp (1 / 3)) *
              (48 * Real.exp 1) ^ (S₀ * M') * (48 * (M' : ℝ)) ^ S₀) * δ := by
          dsimp [E_nat]; ring
        rw [hrearr]
        refine mul_le_mul_of_nonneg_right ?_ hδ0
        calc (s.factorial : ℝ) * (2 * (M' : ℝ) * (S₀ : ℝ) * Real.exp (1 / 3)) *
                (48 * Real.exp 1) ^ (S₀ * M') * (48 * (M' : ℝ)) ^ S₀
            ≤ Real.exp ((1 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) *
                Real.exp ((6 / 100 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) *
                Real.exp (5 * (M' : ℝ) * (S₀ : ℝ)) *
                Real.exp ((3 / 100 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) := by gcongr
          _ = Real.exp ((1 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) +
                (6 / 100 : ℝ) * (M' : ℝ) * (S₀ : ℝ) + 5 * (M' : ℝ) * (S₀ : ℝ) +
                (3 / 100 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          _ ≤ Real.exp ((51 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hS0_nn : (0 : ℝ) ≤ (S₀ : ℝ) := Nat.cast_nonneg _
              nlinarith only [hM0_r_le_M', hS0_nn]
      have h6MS_lt : 6 * (M' : ℝ) * (S₀ : ℝ) + 10 ≤ 8 * (10 : ℝ) ^ 9 * (d : ℝ) ^ 2 * L := by
        have h1 : (M' : ℝ) * (S₀ : ℝ) ≤ (2 * (K : ℝ)) * (S₀ : ℝ) :=
          mul_le_mul_of_nonneg_right hM'_r_le_2K (Nat.cast_nonneg _)
        have h2 : (2 * (K : ℝ)) * (S₀ : ℝ) = 144 * (10 : ℝ) ^ 7 * (d : ℝ) ^ 2 * (B : ℝ) := by
          rw [hK_eq_r, hS0_eq_r]; ring
        have h3 : 6 * (144 * (10 : ℝ) ^ 7 * (d : ℝ) ^ 2 * (B : ℝ)) ≤
            6 * (144 * (10 : ℝ) ^ 7 * (d : ℝ) ^ 2 * ((11 / 100 : ℝ) * L)) := by
          have hd2_nn : (0 : ℝ) ≤ 6 * (144 * (10 : ℝ) ^ 7 * (d : ℝ) ^ 2) := by positivity
          have h3' := mul_le_mul_of_nonneg_left hB_le_L hd2_nn
          linarith only [h3']
        have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd_r_ge1]
        have hd2L : (10 : ℝ) ≤ (d : ℝ) ^ 2 * L := by nlinarith only [hd2_ge1, hL_ge]
        linarith only [h1, h2, h3, hd2L]
      have hE_lt : (s.factorial : ℝ) * (2 * E_nat) <
          (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) := by
        have h4_le : (4 : ℝ) ≤ Real.exp 10 := by linarith only [Real.add_one_le_exp (10 : ℝ)]
        have hmul4 : 4 * ((s.factorial : ℝ) * (2 * E_nat)) <
            Real.exp (-(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) := by
          calc 4 * ((s.factorial : ℝ) * (2 * E_nat))
              ≤ Real.exp 10 * (Real.exp ((51 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) *
                  (Real.exp ((38 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) * ‖(Real.pi : ℂ) - ξ‖)) := by
                refine mul_le_mul h4_le hE_amp (by positivity) (by positivity)
            _ < Real.exp 10 * (Real.exp ((51 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ)) *
                  (Real.exp ((38 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) *
                    Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L))) := by
                exact mul_lt_mul_of_pos_left
                  (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt (Real.exp_pos _)) (Real.exp_pos _))
                  (Real.exp_pos _)
            _ = Real.exp (10 + (51 / 10 : ℝ) * (M' : ℝ) * (S₀ : ℝ) +
                  (38 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) - 8 * (10 : ℝ) ^ 9 * (d : ℝ) ^ 2 * L) := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have hS0_nn : (0 : ℝ) ≤ (S₀ : ℝ) := Nat.cast_nonneg _
                nlinarith only [h6MS_lt, hM0_r_le_M', hS0_nn]
        linarith only [hmul4]
      have hdiff_lt : ‖iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ) -
            aeval ξ (A_poly hB_pos K L' d y s m) / ((D_B : ℂ) ^ s)‖ <
          (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) := by
        have h1 := hdiff_bound m (by omega) s hs
        have h4_le : (4 : ℝ) ≤ Real.exp 10 := by linarith only [Real.add_one_le_exp (10 : ℝ)]
        have hmul4 : 4 * (Real.exp ((38 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) * ‖(Real.pi : ℂ) - ξ‖) <
            Real.exp (-(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) := by
          calc 4 * (Real.exp ((38 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) * ‖(Real.pi : ℂ) - ξ‖)
              ≤ Real.exp 10 * (Real.exp ((38 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) * ‖(Real.pi : ℂ) - ξ‖) :=
                mul_le_mul_of_nonneg_right h4_le (by positivity)
            _ < Real.exp 10 * (Real.exp ((38 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) *
                  Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L)) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt (Real.exp_pos _)) (Real.exp_pos _)
            _ = Real.exp (10 + (38 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) -
                  8 * (10 : ℝ) ^ 9 * (d : ℝ) ^ 2 * L) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have hS0_nn : (0 : ℝ) ≤ (S₀ : ℝ) := Nat.cast_nonneg _
                nlinarith only [h6MS_lt, hM0_r_le_M', hS0_nn]
        dsimp only [δ] at h1
        linarith only [h1, hmul4]
      have h7_le1 : (1 / 7 : ℝ) ^ (S₀ * M') ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hE_nonneg : 0 ≤ E_nat := by dsimp [E_nat]; positivity
      have hext' : ‖iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ)‖ ≤
          (s.factorial : ℝ) * (2 * E_nat) + (s.factorial : ℝ) * ((1 / 7 : ℝ) ^ (S₀ * M') * U) := by
        have h1 : E_nat + (1 / 7 : ℝ) ^ (S₀ * M') * (U + E_nat) ≤
            2 * E_nat + (1 / 7 : ℝ) ^ (S₀ * M') * U := by
          have : (1 / 7 : ℝ) ^ (S₀ * M') * E_nat ≤ 1 * E_nat :=
            mul_le_mul_of_nonneg_right h7_le1 hE_nonneg
          linarith only [this]
        calc ‖iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ)‖
            ≤ (s.factorial : ℝ) * (E_nat + (1 / 7 : ℝ) ^ (S₀ * M') * (U + E_nat)) := hext
          _ ≤ (s.factorial : ℝ) * (2 * E_nat + (1 / 7 : ℝ) ^ (S₀ * M') * U) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (s.factorial : ℝ) * (2 * E_nat) + (s.factorial : ℝ) * ((1 / 7 : ℝ) ^ (S₀ * M') * U) := by ring
      have hnorm_div : ‖aeval ξ (A_poly hB_pos K L' d y s m) / ((D_B : ℂ) ^ s)‖ =
          ‖aeval ξ (A_poly hB_pos K L' d y s m)‖ / (D_B : ℝ) ^ s := by
        rw [norm_div, norm_pow, Complex.norm_natCast]
      have htri : ‖aeval ξ (A_poly hB_pos K L' d y s m)‖ / (D_B : ℝ) ^ s ≤
          ‖iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ)‖ +
            ‖iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ) -
              aeval ξ (A_poly hB_pos K L' d y s m) / ((D_B : ℂ) ^ s)‖ := by
        rw [← hnorm_div]
        have := norm_sub_le (iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ))
          (iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ) -
            aeval ξ (A_poly hB_pos K L' d y s m) / ((D_B : ℂ) ^ s))
        simpa using this
      have hexp_pos := Real.exp_pos (-(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ))
      linarith only [hLio, htri, hext', hbig_lt, hE_lt, hdiff_lt, hexp_pos]

theorem main_pi_measure :
    ∃ L₀ : ℝ, ∀ (q : Polynomial ℤ) (ξ : ℂ),
      Irreducible q →
      1 ≤ q.natDegree →
      q.natDegree ≤ 3 * 10 ^ 14 →
      Polynomial.aeval ξ q = 0 →
      L₀ ≤ Real.log (q.map (Int.castRingHom ℂ)).mahlerMeasure →
      Real.exp (-(8 * (10 : ℝ) ^ 9) * (q.natDegree : ℝ) ^ 2 *
          Real.log (q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤
        ‖(Real.pi : ℂ) - ξ‖ := by
  refine ⟨(10 : ℝ) ^ 40, ?_⟩
  intro q ξ hq_irred hd1 hd_max hξ hL_ge
  by_contra hlt
  rw [not_le] at hlt
  set d : ℕ := q.natDegree with hd_def
  set L : ℝ := Real.log (toC q).mahlerMeasure with hL_def
  have hd_pos : 0 < d := by omega
  have hd_ne : d ≠ 0 := by omega
  have hd_r_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hd_r_le : (d : ℝ) ≤ 3 * (10 : ℝ) ^ 14 := by exact_mod_cast hd_max
  have hL_pos : 0 < L := by linarith only [hL_ge]
  have hq_ne : q ≠ 0 := fun h0 => hd_ne (by rw [hd_def, h0, natDegree_zero])
  have hM_pos : 0 < (toC q).mahlerMeasure :=
    Polynomial.mahlerMeasure_pos_of_ne_zero ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hq_ne)
  have hM_eq_exp : (toC q).mahlerMeasure = Real.exp L := (Real.exp_log hM_pos).symm
  have hclose1 : ‖(Real.pi : ℂ) - ξ‖ < 1 := by
    refine lt_of_lt_of_le hlt ?_
    rw [Real.exp_le_one_iff]
    nlinarith only [sq_nonneg (d : ℝ), hL_pos]
  have hξ_norm : ‖ξ‖ ≤ 5 := by
    have htri : ‖ξ‖ ≤ ‖(Real.pi : ℂ)‖ + ‖(Real.pi : ℂ) - ξ‖ := by
      have := norm_sub_le (Real.pi : ℂ) ((Real.pi : ℂ) - ξ)
      simpa using this
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at htri
    linarith only [htri, hclose1, Real.pi_lt_four]
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    rw [h0, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hclose1
    linarith only [hclose1, Real.pi_gt_three]
  set B : ℕ := Nat.ceil (L / 10) with hB_def
  have hB_ge_nat : 10 ^ 39 ≤ B := by
    have h1 : ((10 ^ 39 : ℕ) : ℝ) ≤ L / 10 := by push_cast; linarith only [hL_ge]
    exact_mod_cast (h1.trans (Nat.le_ceil (L / 10)))
  have hB_pos : 0 < B := by omega
  have hB_100k : 100000 ≤ B := by omega
  have hL_le_10B : L ≤ 10 * (B : ℝ) := by
    have := Nat.le_ceil (L / 10)
    linarith only [this]
  have hB_le_L : (B : ℝ) ≤ (11 / 100 : ℝ) * L := by
    have h1 : (B : ℝ) < L / 10 + 1 := Nat.ceil_lt_add_one (by linarith only [hL_pos])
    linarith only [h1, hL_ge]
  have hB_r_ge : (10 : ℝ) ^ 39 ≤ (B : ℝ) := by exact_mod_cast hB_ge_nat
  set M₀ : ℕ := 100 * d * B with hM₀_def
  set K : ℕ := 120 * M₀ with hK_def
  set L' : ℕ := 1000 * d with hL'_def
  set S₀ : ℕ := 60 * L' with hS₀_def
  have hBK : B ∣ K := ⟨12000 * d, by dsimp [K, M₀]; ring⟩
  have hM₀_pos : 1 ≤ M₀ := Nat.mul_pos (by omega) hB_pos
  have hK_pos : 1 ≤ K := by omega
  have hL'_pos : 1 ≤ L' := by omega
  have hS₀_pos : 1 ≤ S₀ := by omega
  have hL'_le_S₀ : L' ≤ S₀ := by omega
  set D_B : ℕ := Nat.lcmUpto B with hDB_def
  have hDB_pos : 0 < D_B := Nat.lcmUpto_pos B
  have hDB_le_exp : (D_B : ℝ) ≤ Real.exp (2 * (B : ℝ)) := by
    have h1 := log_lcmUpto_le_two_mul hB_100k
    rw [← Real.exp_log (by exact_mod_cast hDB_pos : (0 : ℝ) < (D_B : ℝ))]
    exact Real.exp_le_exp.mpr h1
  set q1 : ℕ := ∑ i ∈ Finset.range (d + 1), (q.coeff i).natAbs with hq1_def
  have hq1_r : (q1 : ℝ) = ∑ i ∈ Finset.range (d + 1), |(q.coeff i : ℝ)| := by
    dsimp [q1]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hS0_eq_r : (S₀ : ℝ) = 60000 * (d : ℝ) := by dsimp [S₀, L']; push_cast; ring
  have hL'_eq_r : (L' : ℝ) = 1000 * (d : ℝ) := by dsimp [L']; push_cast; ring
  have hM0_eq_r : (M₀ : ℝ) = 100 * (d : ℝ) * (B : ℝ) := by dsimp [M₀]; push_cast; ring
  have hK_eq_r : (K : ℝ) = 12000 * (d : ℝ) * (B : ℝ) := by dsimp [K, M₀]; push_cast; ring
  have hq1_le_exp : (q1 : ℝ) ^ (d + S₀) ≤ Real.exp (11 * (B : ℝ) * (S₀ : ℝ)) := by
    have hq1_le : (q1 : ℝ) ≤ (2 : ℝ) ^ d * Real.exp L := by
      rw [hq1_r, ← hM_eq_exp]
      exact l1_le_two_pow_mul_mahler q
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [exp_one_gt_271]
    have hq1_exp : (q1 : ℝ) ≤ Real.exp ((d : ℝ) + L) := by
      calc (q1 : ℝ) ≤ (2 : ℝ) ^ d * Real.exp L := hq1_le
        _ ≤ (Real.exp 1) ^ d * Real.exp L :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2e d) (Real.exp_pos L).le
        _ = Real.exp ((d : ℝ) + L) := by rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
    calc (q1 : ℝ) ^ (d + S₀)
        ≤ (Real.exp ((d : ℝ) + L)) ^ (d + S₀) := pow_le_pow_left₀ (Nat.cast_nonneg _) hq1_exp _
      _ = Real.exp (((d + S₀ : ℕ) : ℝ) * ((d : ℝ) + L)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (11 * (B : ℝ) * (S₀ : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hdS0 : ((d + S₀ : ℕ) : ℝ) ≤ (60001 / 60000 : ℝ) * (S₀ : ℝ) := by
            push_cast; linarith only [hS0_eq_r]
          have hdL : (d : ℝ) + L ≤ (1001 / 100 : ℝ) * (B : ℝ) := by
            linarith only [hd_r_le, hB_r_ge, hL_le_10B]
          have hS0_nn : (0 : ℝ) ≤ (S₀ : ℝ) := Nat.cast_nonneg _
          have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
          nlinarith only [hdS0, hdL, hS0_nn, hB_nn]
  have hfeld_base : ∀ N : ℕ, N ≤ 30 * K + 1 →
      (Real.exp 1 * ((N : ℝ) + (B : ℝ)) / (B : ℝ)) ^ K ≤ Real.exp (50 * (K : ℝ)) := by
    intro N hN
    have hBpos_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    have hN_le : ((N : ℝ) + (B : ℝ)) / (B : ℝ) ≤ 360000 * (3 * (10 : ℝ) ^ 14) + 2 := by
      rw [div_le_iff₀ hBpos_r]
      have hNr : (N : ℝ) ≤ 30 * (K : ℝ) + 1 := by exact_mod_cast hN
      nlinarith only [hNr, hK_eq_r, hd_r_le, hB_r_ge]
    have hbase : Real.exp 1 * ((N : ℝ) + (B : ℝ)) / (B : ℝ) ≤ Real.exp 50 := by
      calc Real.exp 1 * ((N : ℝ) + (B : ℝ)) / (B : ℝ)
          = Real.exp 1 * (((N : ℝ) + (B : ℝ)) / (B : ℝ)) := by ring
        _ ≤ Real.exp 1 * (360000 * (3 * (10 : ℝ) ^ 14) + 2) :=
            mul_le_mul_of_nonneg_left hN_le (Real.exp_pos 1).le
        _ ≤ Real.exp 50 := feldman_base_le_exp_50
    calc (Real.exp 1 * ((N : ℝ) + (B : ℝ)) / (B : ℝ)) ^ K
        ≤ (Real.exp 50) ^ K := pow_le_pow_left₀ (by positivity) hbase K
      _ = Real.exp (50 * (K : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hS0_le_B : (S₀ : ℝ) + 1 ≤ (B : ℝ) := by linarith only [hS0_eq_r, hd_r_le, hB_r_ge]
  have hd_le_B : (d : ℝ) ≤ (B : ℝ) := by linarith only [hd_r_le, hB_r_ge]
  have hL'_le_B : (L' : ℝ) ≤ (B : ℝ) := by linarith only [hL'_eq_r, hd_r_le, hB_r_ge]
  have hK_le_B2 : (K : ℝ) ≤ (B : ℝ) ^ 2 := by
    have h12k : 12000 * (d : ℝ) ≤ (B : ℝ) := by linarith only [hd_r_le, hB_r_ge]
    calc (K : ℝ) = (12000 * (d : ℝ)) * (B : ℝ) := hK_eq_r
      _ ≤ (B : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_right h12k (Nat.cast_nonneg _)
      _ = (B : ℝ) ^ 2 := by ring
  have hB_exp : (B : ℝ) ≤ Real.exp (B : ℝ) := by linarith only [Real.add_one_le_exp (B : ℝ)]
  have htiny_le :
      (2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
        ((L' : ℝ) ^ S₀) * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ))) ≤
      Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
    have hfac_le : (S₀.factorial : ℝ) ≤ (S₀ : ℝ) ^ S₀ := by
      exact_mod_cast Nat.factorial_le_pow S₀
    have hbase_S0 : (S₀ : ℝ) * (L' : ℝ) * (25 : ℝ) ≤ Real.exp (100 : ℝ) := by
      have h5 : (140 : ℝ) < Real.exp 5 := by
        have h1 : (27 / 10 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
          pow_lt_pow_left₀ (by linarith only [exp_one_gt_271]) (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul, mul_one] at h1
        linarith only [h1, show (140 : ℝ) < (27 / 10 : ℝ) ^ 5 by norm_num]
      have h100 : (140 : ℝ) ^ 20 < Real.exp 100 := by
        have h1 : (140 : ℝ) ^ 20 < (Real.exp 5) ^ 20 :=
          pow_lt_pow_left₀ h5 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul, show ((20 : ℕ) : ℝ) * 5 = 100 by norm_num] at h1
        exact h1
      have hS0_le : (S₀ : ℝ) ≤ 2 * (10 : ℝ) ^ 19 := by linarith only [hS0_eq_r, hd_r_le]
      have hL'_le : (L' : ℝ) ≤ 2 * (10 : ℝ) ^ 19 := by linarith only [hL'_eq_r, hd_r_le]
      have hprod : (S₀ : ℝ) * (L' : ℝ) * 25 ≤ (2 * (10 : ℝ) ^ 19) * (2 * (10 : ℝ) ^ 19) * 25 := by
        have h1 : (S₀ : ℝ) * (L' : ℝ) ≤ (2 * (10 : ℝ) ^ 19) * (2 * (10 : ℝ) ^ 19) :=
          mul_le_mul hS0_le hL'_le (Nat.cast_nonneg _) (by positivity)
        linarith only [h1]
      have h140 : (2 * (10 : ℝ) ^ 19) * (2 * (10 : ℝ) ^ 19) * 25 ≤ (140 : ℝ) ^ 20 := by
        have h1 : (100 : ℝ) ^ 20 ≤ (140 : ℝ) ^ 20 := pow_le_pow_left₀ (by norm_num) (by norm_num) 20
        have h2 : (2 * (10 : ℝ) ^ 19) * (2 * (10 : ℝ) ^ 19) * 25 = (100 : ℝ) ^ 20 := by norm_num
        linarith only [h1, h2]
      linarith only [hprod, h140, h100]
    have h5d : (5 : ℝ) ^ (d + S₀) ≤ (25 : ℝ) ^ S₀ := by
      have hle : d + S₀ ≤ 2 * S₀ := by omega
      calc (5 : ℝ) ^ (d + S₀) ≤ (5 : ℝ) ^ (2 * S₀) := pow_le_pow_right₀ (by norm_num) hle
        _ = (25 : ℝ) ^ S₀ := by rw [pow_mul]; norm_num
    have hpow_part : (S₀.factorial : ℝ) * (L' : ℝ) ^ S₀ * (5 : ℝ) ^ (d + S₀) ≤
        Real.exp (100 * (S₀ : ℝ)) := by
      calc (S₀.factorial : ℝ) * (L' : ℝ) ^ S₀ * (5 : ℝ) ^ (d + S₀)
          ≤ (S₀ : ℝ) ^ S₀ * (L' : ℝ) ^ S₀ * (25 : ℝ) ^ S₀ := by gcongr
        _ = ((S₀ : ℝ) * (L' : ℝ) * 25) ^ S₀ := by rw [← mul_pow, ← mul_pow]
        _ ≤ (Real.exp 100) ^ S₀ := pow_le_pow_left₀ (by positivity) hbase_S0 S₀
        _ = Real.exp (100 * (S₀ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hpoly_part :
        (2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀ : ℝ) * (2 * (K : ℝ))) ≤
        Real.exp (9 * (B : ℝ)) := by
      have hB9 : 4 * (B : ℝ) ^ 8 ≤ (B : ℝ) ^ 9 := by
        have h4B : (4 : ℝ) ≤ (B : ℝ) := by linarith only [hB_r_ge]
        have h8 : (0 : ℝ) ≤ (B : ℝ) ^ 8 := by positivity
        calc 4 * (B : ℝ) ^ 8 ≤ (B : ℝ) * (B : ℝ) ^ 8 := mul_le_mul_of_nonneg_right h4B h8
          _ = (B : ℝ) ^ 9 := by ring
      have hprod_B :
          (2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀ : ℝ) * (2 * (K : ℝ))) ≤
          4 * (B : ℝ) ^ 8 := by
        have hre : (2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀ : ℝ) * (2 * (K : ℝ))) =
            4 * ((d : ℝ) * (L' : ℝ) * ((S₀ : ℝ) + 1) * (S₀ : ℝ) * (K : ℝ) * (K : ℝ)) := by ring
        rw [hre]
        have hB8 : (B : ℝ) ^ 8 = (B : ℝ) * (B : ℝ) * (B : ℝ) * (B : ℝ) * (B : ℝ) ^ 2 * (B : ℝ) ^ 2 := by ring
        rw [hB8]
        have hS0_le : (S₀ : ℝ) ≤ (B : ℝ) := by linarith only [hS0_le_B]
        gcongr
      calc (2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀ : ℝ) * (2 * (K : ℝ)))
          ≤ (B : ℝ) ^ 9 := hprod_B.trans hB9
        _ ≤ (Real.exp (B : ℝ)) ^ 9 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_exp 9
        _ = Real.exp (9 * (B : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hrearr :
        (2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
          ((L' : ℝ) ^ S₀) * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ))) =
        ((2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀ : ℝ) * (2 * (K : ℝ)))) *
          ((S₀.factorial : ℝ) * (L' : ℝ) ^ S₀ * (5 : ℝ) ^ (d + S₀)) := by ring
    rw [hrearr]
    calc ((2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀ : ℝ) * (2 * (K : ℝ)))) *
            ((S₀.factorial : ℝ) * (L' : ℝ) ^ S₀ * (5 : ℝ) ^ (d + S₀))
        ≤ Real.exp (9 * (B : ℝ)) * Real.exp (100 * (S₀ : ℝ)) :=
          mul_le_mul hpoly_part hpow_part (by positivity) (by positivity)
      _ = Real.exp (9 * (B : ℝ) + 100 * (S₀ : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hS0_ge : (60000 : ℝ) ≤ (S₀ : ℝ) := by linarith only [hS0_eq_r, hd_r_ge1]
          nlinarith only [hS0_ge, hB_r_ge]
  have hW_bound : ∀ (k : Fin K) (l : Fin L') (m s t : ℕ), m < 4 * K → s < S₀ → t ≤ s / 2 →
      |(W_int hB_pos k.1 l.1 m s t : ℝ)| ≤
        (S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀ := by
    intro k l m s t hm hs ht
    dsimp only [W_int]
    push_cast
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.descFactorial s (s - 2 * t))),
      abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l.1)]
    have hdesc_le : (Nat.descFactorial s (s - 2 * t) : ℝ) ≤ (S₀.factorial : ℝ) := by
      have h1 : Nat.descFactorial s (s - 2 * t) ≤ s.factorial := by
        have := Nat.factorial_mul_descFactorial (by omega : s - 2 * t ≤ s)
        exact Nat.le_of_mul_le_mul_left
          (by rw [this]; exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
          (Nat.factorial_pos _)
      exact_mod_cast h1.trans (Nat.factorial_le hs.le)
    have hcf_le : |(cFeldScaled hB_pos k.1 m s (s - 2 * t) : ℝ)| ≤
        Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) := by
      have h1 := abs_cFeldScaled_le hB_pos hBK (m := m) k.2 (by omega : s - 2 * t ≤ s)
      have hDB_pow : (D_B : ℝ) ^ s ≤ Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) := by
        calc (D_B : ℝ) ^ s ≤ (D_B : ℝ) ^ S₀ :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ D_B)) hs.le
          _ ≤ (Real.exp (2 * (B : ℝ))) ^ S₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hDB_le_exp S₀
          _ = Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hfb := hfeld_base (m + 1) (by omega)
      calc |(cFeldScaled hB_pos k.1 m s (s - 2 * t) : ℝ)|
          ≤ (D_B : ℝ) ^ s * (Real.exp 1 * (((m + 1 : ℕ) : ℝ) + B) / B) ^ K := h1
        _ ≤ Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) * Real.exp (50 * (K : ℝ)) :=
            mul_le_mul hDB_pow hfb (by positivity) (by positivity)
        _ = Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) := (Real.exp_add _ _).symm
    have hl_le : (l.1 : ℝ) ^ (2 * t) ≤ (L' : ℝ) ^ S₀ := by
      have h1 : (l.1 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast l.2.le
      have hL1 : (1 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hL'_pos
      calc (l.1 : ℝ) ^ (2 * t) ≤ (L' : ℝ) ^ (2 * t) := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
        _ ≤ (L' : ℝ) ^ S₀ := pow_le_pow_right₀ hL1 (by omega)
    exact mul_le_mul (mul_le_mul hdesc_le hcf_le (abs_nonneg _) (by positivity)) hl_le
      (by positivity) (by positivity)
  -- Step 1: Siegel Lemma
  obtain ⟨y, hy_ne, hy_exp, hinit⟩ := siegel_step hd1 hq_ne hξ hB_pos hM₀_pos hK_pos hL'_pos hS₀_pos
    hK_def hS₀_def hq1_le_exp hW_bound htiny_le
  -- Step 2a: Liouville lower bound
  have hliouv : ∀ m < 4 * K, ∀ s < S₀, aeval ξ (A_poly hB_pos K L' d y s m) ≠ 0 →
      Real.exp (-(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) ≤
        ‖aeval ξ (A_poly hB_pos K L' d y s m)‖ / (D_B : ℝ) ^ s := by
    intro m hm s hs hne
    have hdegA : (A_poly hB_pos K L' d y s m).natDegree ≤ d + S₀ := by
      unfold A_poly
      refine natDegree_sum_le_of_forall_le _ _ fun k _ =>
        natDegree_sum_le_of_forall_le _ _ fun l _ =>
          natDegree_sum_le_of_forall_le _ _ fun τ _ =>
            natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
      have ht' : 2 * t ≤ s := by have := Finset.mem_range.mp ht; omega
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hl1_A : ∑ i ∈ Finset.range (d + S₀ + 1), |((A_poly hB_pos K L' d y s m).coeff i : ℝ)| ≤
        Real.exp (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ)) := by
      have hterm_l1 : ∀ (k : Fin K) (l : Fin L') (τ : Fin d) (t : ℕ), t ∈ Finset.range (s / 2 + 1) →
          ∑ i ∈ Finset.range (d + S₀ + 1),
            |((C (y (k, l, τ) * W_int hB_pos k.1 l.1 m s t) * X ^ (τ.1 + 2 * t)).coeff i : ℝ)| ≤
          Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
            ((S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀) := by
        intro k l τ t ht
        have ht' : t ≤ s / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [Finset.sum_eq_single (τ.1 + 2 * t)]
        · rw [coeff_C_mul_X_pow, if_pos rfl, Int.cast_mul, abs_mul]
          exact mul_le_mul (hy_exp (k, l, τ)) (hW_bound k l m s t hm hs ht')
            (abs_nonneg _) (by positivity)
        · intro i _ hne'
          rw [coeff_C_mul_X_pow, if_neg hne', Int.cast_zero, abs_zero]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      have hsum_tri : ∑ i ∈ Finset.range (d + S₀ + 1), |((A_poly hB_pos K L' d y s m).coeff i : ℝ)| ≤
          ∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d, ∑ t ∈ Finset.range (s / 2 + 1),
            ∑ i ∈ Finset.range (d + S₀ + 1),
              |((C (y (k, l, τ) * W_int hB_pos k.1 l.1 m s t) * X ^ (τ.1 + 2 * t)).coeff i : ℝ)| := by
        unfold A_poly
        calc ∑ i ∈ Finset.range (d + S₀ + 1),
                |((∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d, ∑ t ∈ Finset.range (s / 2 + 1),
                    C (y (k, l, τ) * W_int hB_pos k.1 l.1 m s t) * X ^ (τ.1 + 2 * t)).coeff i : ℝ)|
            ≤ ∑ i ∈ Finset.range (d + S₀ + 1),
                ∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d, ∑ t ∈ Finset.range (s / 2 + 1),
                  |((C (y (k, l, τ) * W_int hB_pos k.1 l.1 m s t) * X ^ (τ.1 + 2 * t)).coeff i : ℝ)| := by
              refine Finset.sum_le_sum fun i _ => ?_
              simp only [finsetSum_coeff, Int.cast_sum]
              exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ =>
                    Finset.abs_sum_le_sum_abs _ _)))
          _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun τ _ => ?_
              rw [Finset.sum_comm]
      have htot : ∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d, ∑ t ∈ Finset.range (s / 2 + 1),
            ∑ i ∈ Finset.range (d + S₀ + 1),
              |((C (y (k, l, τ) * W_int hB_pos k.1 l.1 m s t) * X ^ (τ.1 + 2 * t)).coeff i : ℝ)| ≤
          ((d : ℝ) * (K : ℝ) * (L' : ℝ) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) * (L' : ℝ) ^ S₀)) *
            (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ))) := by
        have h1 : ∀ k : Fin K, ∀ l : Fin L', ∀ τ : Fin d,
            ∑ t ∈ Finset.range (s / 2 + 1),
              ∑ i ∈ Finset.range (d + S₀ + 1),
                |((C (y (k, l, τ) * W_int hB_pos k.1 l.1 m s t) * X ^ (τ.1 + 2 * t)).coeff i : ℝ)| ≤
            ((S₀ : ℝ) + 1) * (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
              ((S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀)) := by
          intro k l τ
          calc ∑ t ∈ Finset.range (s / 2 + 1), _
              ≤ ∑ _t ∈ Finset.range (s / 2 + 1),
                  (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
                    ((S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀)) :=
                Finset.sum_le_sum fun t ht => hterm_l1 k l τ t ht
            _ = ((s / 2 + 1 : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ ((S₀ : ℝ) + 1) * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : s / 2 + 1 ≤ S₀ + 1)) (by positivity)
        calc ∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d, _
            ≤ ∑ _k : Fin K, ∑ _l : Fin L', ∑ _τ : Fin d,
                (((S₀ : ℝ) + 1) * (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
                  ((S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀))) :=
              Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun τ _ => h1 k l τ
          _ = _ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hsmall_A :
          (d : ℝ) * (K : ℝ) * (L' : ℝ) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) * (L' : ℝ) ^ S₀) ≤
          Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
        have h1_le : (1 : ℝ) ≤ 2 * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ)) := by
          have h5 : (1 : ℝ) ≤ (5 : ℝ) ^ (d + S₀) := one_le_pow₀ (by norm_num)
          have hS1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀_pos
          have hK1 : (1 : ℝ) ≤ 2 * (K : ℝ) := by
            have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
            linarith only [this]
          have h5S : (1 : ℝ) ≤ (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) := by nlinarith only [h5, hS1]
          nlinarith only [h5S, hK1]
        calc (d : ℝ) * (K : ℝ) * (L' : ℝ) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) * (L' : ℝ) ^ S₀)
            ≤ ((d : ℝ) * (K : ℝ) * (L' : ℝ) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) * (L' : ℝ) ^ S₀)) *
                (2 * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ))) :=
              le_mul_of_one_le_right (by positivity) h1_le
          _ = (2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
                ((L' : ℝ) ^ S₀) * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ))) := by ring
          _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := htiny_le
      calc ∑ i ∈ Finset.range (d + S₀ + 1), |((A_poly hB_pos K L' d y s m).coeff i : ℝ)|
          ≤ _ := hsum_tri.trans htot
        _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) *
              (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ))) :=
            mul_le_mul_of_nonneg_right hsmall_A (by positivity)
        _ = Real.exp (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hLio := liouville_mahler hq_irred hd_ne hξ hne hdegA hl1_A
    have hD_pow : (D_B : ℝ) ^ s ≤ Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) := by
      calc (D_B : ℝ) ^ s ≤ (D_B : ℝ) ^ S₀ :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ D_B)) hs.le
        _ ≤ (Real.exp (2 * (B : ℝ))) ^ S₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hDB_le_exp S₀
        _ = Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hprod_le :
        (Real.exp (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ))) ^ (d - 1) *
          ((toC q).mahlerMeasure ^ (d + S₀)) * (D_B : ℝ) ^ s ≤
        Real.exp ((1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) := by
      rw [hM_eq_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      calc Real.exp (((d - 1 : ℕ) : ℝ) * (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ))) *
              Real.exp (((d + S₀ : ℕ) : ℝ) * L) * (D_B : ℝ) ^ s
          ≤ Real.exp (((d - 1 : ℕ) : ℝ) * (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ))) *
              Real.exp (((d + S₀ : ℕ) : ℝ) * L) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hD_pow (by positivity)
        _ = Real.exp (((d - 1 : ℕ) : ℝ) * (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ)) +
              ((d + S₀ : ℕ) : ℝ) * L + 2 * (B : ℝ) * (S₀ : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp ((1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hd_sub : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
            have h1 : ((d - 1 : ℕ) : ℝ) * (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ)) ≤
                (d : ℝ) * (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ)) :=
              mul_le_mul_of_nonneg_right hd_sub (by positivity)
            have h2 : ((d + S₀ : ℕ) : ℝ) * L ≤ 11 * (B : ℝ) * (S₀ : ℝ) := by
              have hds : ((d + S₀ : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * (S₀ : ℝ) := by
                push_cast; linarith only [hS0_eq_r, hd_r_ge1]
              have hS0_nn : (0 : ℝ) ≤ (S₀ : ℝ) := Nat.cast_nonneg _
              nlinarith only [hds, hL_le_10B, hL_pos, hS0_nn]
            have h3 : (d : ℝ) * (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ)) +
                11 * (B : ℝ) * (S₀ : ℝ) + 2 * (B : ℝ) * (S₀ : ℝ) ≤
                (1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) := by
              have hBS_nn : (0 : ℝ) ≤ (B : ℝ) * (S₀ : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              have hBS_le : (B : ℝ) * (S₀ : ℝ) ≤ (d : ℝ) * (B : ℝ) * (S₀ : ℝ) := by nlinarith only [hd_r_ge1, hBS_nn]
              have hM0S0 : (M₀ : ℝ) * (S₀ : ℝ) = 100 * (d : ℝ) * (B : ℝ) * (S₀ : ℝ) := by rw [hM0_eq_r]
              have hdK : 100 * (d : ℝ) * (K : ℝ) = (1 / 5 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) := by
                rw [hK_eq_r, hM0_eq_r, hS0_eq_r]; ring
              linarith only [hBS_le, hM0S0, hdK]
            linarith only [h1, h2, h3]
    have hD_pos_r : (0 : ℝ) < (D_B : ℝ) ^ s := by
      have : (0 : ℝ) < (D_B : ℝ) := by exact_mod_cast hDB_pos
      positivity
    rw [show -(1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) = -((1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) by ring]
    rw [le_div_iff₀ hD_pos_r, Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
    calc (D_B : ℝ) ^ s
        ≤ (‖aeval ξ (A_poly hB_pos K L' d y s m)‖ *
            ((Real.exp (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ))) ^ (d - 1) *
              (toC q).mahlerMeasure ^ (d + S₀))) * (D_B : ℝ) ^ s := by
          have := mul_le_mul_of_nonneg_right hLio hD_pos_r.le
          simpa [one_mul] using this
      _ = ‖aeval ξ (A_poly hB_pos K L' d y s m)‖ *
            ((Real.exp (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ))) ^ (d - 1) *
              (toC q).mahlerMeasure ^ (d + S₀) * (D_B : ℝ) ^ s) := by ring
      _ ≤ ‖aeval ξ (A_poly hB_pos K L' d y s m)‖ * Real.exp ((1 / 2 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
  -- Step 2b: Difference bound
  have hdiff_bound : ∀ m < 4 * K, ∀ s < S₀,
      ‖iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ) -
        aeval ξ (A_poly hB_pos K L' d y s m) / ((D_B : ℂ) ^ s)‖ ≤
      Real.exp ((38 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) * ‖(Real.pi : ℂ) - ξ‖ := by
    intro m hm s hs
    have hDB_c_ne : ((D_B : ℂ) ^ s) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hDB_pos.ne')
    have hsub_eq :
        ((D_B : ℂ) ^ s) * (iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ) -
          aeval ξ (A_poly hB_pos K L' d y s m) / ((D_B : ℂ) ^ s)) =
        ∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d,
          (y (k, l, τ) : ℂ) * ∑ t ∈ Finset.range (s / 2 + 1),
            (W_int hB_pos k.1 l.1 m s t : ℂ) * ξ ^ (τ : ℕ) * ((Real.pi : ℂ) ^ (2 * t) - ξ ^ (2 * t)) := by
      rw [mul_sub, mul_div_cancel₀ _ hDB_c_ne, iteratedDeriv_F_aux_eq hB_pos, aeval_A_poly_eq,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by ring
    have hpi_le5 : ‖(Real.pi : ℂ)‖ ≤ 5 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      linarith only [Real.pi_lt_four]
    have hnorm_scaled :
        ‖((D_B : ℂ) ^ s) * (iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ) -
          aeval ξ (A_poly hB_pos K L' d y s m) / ((D_B : ℂ) ^ s))‖ ≤
        Real.exp (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ)) * ‖(Real.pi : ℂ) - ξ‖ := by
      rw [hsub_eq]
      have hterm : ∀ (k : Fin K) (l : Fin L') (τ : Fin d) (t : ℕ), t ∈ Finset.range (s / 2 + 1) →
          ‖(y (k, l, τ) : ℂ)‖ * ‖(W_int hB_pos k.1 l.1 m s t : ℂ) * ξ ^ (τ : ℕ) *
            ((Real.pi : ℂ) ^ (2 * t) - ξ ^ (2 * t))‖ ≤
          Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
            ((S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀) *
            ((5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * ‖(Real.pi : ℂ) - ξ‖) := by
        intro k l τ t ht
        have ht' : t ≤ s / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hpow_diff := pow_sub_pow_complex (by norm_num : (1 : ℝ) ≤ 5) hpi_le5 hξ_norm (2 * t)
        have h2t_le : ((2 * t : ℕ) : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast (by omega : 2 * t ≤ S₀)
        have h5_le : (5 : ℝ) ^ τ.1 * (5 : ℝ) ^ (2 * t) ≤ (5 : ℝ) ^ (d + S₀) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_intCast]
        have hy1 := hy_exp (k, l, τ)
        have hW1 := hW_bound k l m s t hm hs ht'
        have hξp : ‖ξ‖ ^ (τ : ℕ) ≤ (5 : ℝ) ^ (τ : ℕ) := pow_le_pow_left₀ (norm_nonneg _) hξ_norm _
        have hprod5 : ‖ξ‖ ^ (τ : ℕ) * ‖(Real.pi : ℂ) ^ (2 * t) - ξ ^ (2 * t)‖ ≤
            (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * ‖(Real.pi : ℂ) - ξ‖ := by
          calc ‖ξ‖ ^ (τ : ℕ) * ‖(Real.pi : ℂ) ^ (2 * t) - ξ ^ (2 * t)‖
              ≤ (5 : ℝ) ^ (τ : ℕ) * (((2 * t : ℕ) : ℝ) * (5 : ℝ) ^ (2 * t) * ‖(Real.pi : ℂ) - ξ‖) :=
                mul_le_mul hξp hpow_diff (norm_nonneg _) (by positivity)
            _ = ((5 : ℝ) ^ (τ : ℕ) * (5 : ℝ) ^ (2 * t)) * ((2 * t : ℕ) : ℝ) * ‖(Real.pi : ℂ) - ξ‖ := by ring
            _ ≤ (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * ‖(Real.pi : ℂ) - ξ‖ := by gcongr
        calc |(y (k, l, τ) : ℝ)| * (|(W_int hB_pos k.1 l.1 m s t : ℝ)| * ‖ξ‖ ^ (τ : ℕ) *
                ‖(Real.pi : ℂ) ^ (2 * t) - ξ ^ (2 * t)‖)
            = |(y (k, l, τ) : ℝ)| * |(W_int hB_pos k.1 l.1 m s t : ℝ)| *
                (‖ξ‖ ^ (τ : ℕ) * ‖(Real.pi : ℂ) ^ (2 * t) - ξ ^ (2 * t)‖) := by ring
          _ ≤ Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
                ((S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀) *
                ((5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * ‖(Real.pi : ℂ) - ξ‖) :=
              mul_le_mul (mul_le_mul hy1 hW1 (abs_nonneg _) (by positivity)) hprod5 (by positivity) (by positivity)
      calc ‖∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d,
              (y (k, l, τ) : ℂ) * ∑ t ∈ Finset.range (s / 2 + 1),
                (W_int hB_pos k.1 l.1 m s t : ℂ) * ξ ^ (τ : ℕ) * ((Real.pi : ℂ) ^ (2 * t) - ξ ^ (2 * t))‖
          ≤ ∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d, ∑ t ∈ Finset.range (s / 2 + 1),
              ‖(y (k, l, τ) : ℂ)‖ * ‖(W_int hB_pos k.1 l.1 m s t : ℂ) * ξ ^ (τ : ℕ) *
                ((Real.pi : ℂ) ^ (2 * t) - ξ ^ (2 * t))‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)))
            rw [norm_mul, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
        _ ≤ ∑ _k : Fin K, ∑ _l : Fin L', ∑ _τ : Fin d, ∑ _t ∈ Finset.range (s / 2 + 1),
              (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
                ((S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀) *
                ((5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * ‖(Real.pi : ℂ) - ξ‖)) :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
              Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun t ht => hterm k l τ t ht
        _ = (d : ℝ) * (K : ℝ) * (L' : ℝ) * ((s / 2 + 1 : ℕ) : ℝ) *
              (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
                ((S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀) *
                ((5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * ‖(Real.pi : ℂ) - ξ‖)) := by
            simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ ((d : ℝ) * (K : ℝ) * (L' : ℝ) * ((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
              (L' : ℝ) ^ S₀ * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ)) *
              (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
                Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * ‖(Real.pi : ℂ) - ξ‖) := by
            have hs1 : ((s / 2 + 1 : ℕ) : ℝ) ≤ (S₀ : ℝ) + 1 := by exact_mod_cast (by omega : s / 2 + 1 ≤ S₀ + 1)
            have hre : (d : ℝ) * (K : ℝ) * (L' : ℝ) * ((s / 2 + 1 : ℕ) : ℝ) *
                  (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
                    ((S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (L' : ℝ) ^ S₀) *
                    ((5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * ‖(Real.pi : ℂ) - ξ‖)) =
                ((d : ℝ) * (K : ℝ) * (L' : ℝ) * ((s / 2 + 1 : ℕ) : ℝ) * (S₀.factorial : ℝ) *
                  (L' : ℝ) ^ S₀ * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ)) *
                  (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
                    Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * ‖(Real.pi : ℂ) - ξ‖) := by ring
            rw [hre]
            gcongr
        _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) *
              (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
                Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * ‖(Real.pi : ℂ) - ξ‖) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have h1_le : (1 : ℝ) ≤ 2 * (2 * (K : ℝ)) := by
              have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
              linarith only [this]
            calc (d : ℝ) * (K : ℝ) * (L' : ℝ) * ((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
                    (L' : ℝ) ^ S₀ * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ)
                ≤ ((d : ℝ) * (K : ℝ) * (L' : ℝ) * ((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
                    (L' : ℝ) ^ S₀ * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ)) * (2 * (2 * (K : ℝ))) :=
                  le_mul_of_one_le_right (by positivity) h1_le
              _ = (2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
                    ((L' : ℝ) ^ S₀) * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ))) := by ring
              _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := htiny_le
        _ = Real.exp (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ)) * ‖(Real.pi : ℂ) - ξ‖ := by
            rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have hDB_ge1 : (1 : ℝ) ≤ ‖(D_B : ℂ) ^ s‖ := by
      rw [norm_pow, Complex.norm_natCast]
      exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ D_B))
    have h38 : 17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ) ≤ (38 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) := by
      have hBS_nn : (0 : ℝ) ≤ (B : ℝ) * (S₀ : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hBS : (B : ℝ) * (S₀ : ℝ) ≤ (d : ℝ) * (B : ℝ) * (S₀ : ℝ) := by nlinarith only [hd_r_ge1, hBS_nn]
      have h100K : 100 * (K : ℝ) ≤ (20 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) := by
        rw [hK_eq_r, hM0_eq_r, hS0_eq_r]
        have hdB_nn : (0 : ℝ) ≤ (d : ℝ) * (B : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        nlinarith only [hd_r_ge1, hdB_nn]
      have h17 : 17 * (B : ℝ) * (S₀ : ℝ) ≤ (17 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) := by
        rw [hM0_eq_r]; linarith only [hBS]
      have hM0S0_nn : (0 : ℝ) ≤ (M₀ : ℝ) * (S₀ : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith only [h100K, h17, hM0S0_nn]
    calc ‖iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ) -
            aeval ξ (A_poly hB_pos K L' d y s m) / ((D_B : ℂ) ^ s)‖
        ≤ ‖(D_B : ℂ) ^ s‖ * ‖iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ) -
            aeval ξ (A_poly hB_pos K L' d y s m) / ((D_B : ℂ) ^ s)‖ :=
          le_mul_of_one_le_left (norm_nonneg _) hDB_ge1
      _ = ‖((D_B : ℂ) ^ s) * (iteratedDeriv s (F_aux B K L' d y ξ) (m : ℂ) -
            aeval ξ (A_poly hB_pos K L' d y s m) / ((D_B : ℂ) ^ s))‖ := (norm_mul _ _).symm
      _ ≤ Real.exp (17 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ)) * ‖(Real.pi : ℂ) - ξ‖ := hnorm_scaled
      _ ≤ Real.exp ((38 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ)) * ‖(Real.pi : ℂ) - ξ‖ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h38) (norm_nonneg _)
  -- Step 2c: Circle supremum bound
  have hU_bound : ∀ M : ℕ, M ≤ 2 * K → ∀ w : ℂ, ‖w‖ = 15 * (M : ℝ) →
      ‖F_aux B K L' d y ξ w‖ ≤
        Real.exp ((35 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (4 / 5 : ℝ) * (M : ℝ) * (S₀ : ℝ)) := by
    intro M hM w hw
    unfold F_aux
    have hfeld_w : ∀ k : Fin K, ‖aeval w (feldmanPoly B k.1)‖ ≤ Real.exp (50 * (K : ℝ)) := by
      intro k
      have h1 := norm_aeval_feldmanPoly_le hB_pos hBK k.2 (N := 15 * M) (z := w)
        (by rw [hw]; push_cast; rfl)
      exact h1.trans (hfeld_base (15 * M) (by omega))
    have hcos_w : ∀ l : Fin L', ‖Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * w)‖ ≤
        Real.exp ((4 / 5 : ℝ) * (M : ℝ) * (S₀ : ℝ)) := by
      intro l
      refine (norm_cos_le_exp _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_natCast, hw]
      have hpi : Real.pi ≤ 315 / 100 := by linarith only [Real.pi_lt_d2]
      have hl_le : (l.1 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast l.2.le
      have hS0_L' : (S₀ : ℝ) = 60 * (L' : ℝ) := by dsimp [S₀]; push_cast; ring
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      have hL'_nn : (0 : ℝ) ≤ (L' : ℝ) := Nat.cast_nonneg _
      have h1 : Real.pi * (l.1 : ℝ) ≤ (315 / 100 : ℝ) * (L' : ℝ) :=
        mul_le_mul hpi hl_le (Nat.cast_nonneg _) (by norm_num)
      have h2 : Real.pi * (l.1 : ℝ) * (15 * (M : ℝ)) ≤ ((315 / 100 : ℝ) * (L' : ℝ)) * (15 * (M : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by linarith only [hM_nn])
      have hML_nn : (0 : ℝ) ≤ (L' : ℝ) * (M : ℝ) := mul_nonneg hL'_nn hM_nn
      rw [hS0_L']
      linarith only [h2, hML_nn]
    have hterm : ∀ (k : Fin K) (l : Fin L') (τ : Fin d),
        ‖(y (k, l, τ) : ℂ) * ξ ^ (τ : ℕ) * aeval w (feldmanPoly B k.1) *
          Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * w)‖ ≤
        Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (5 : ℝ) ^ (d + S₀) *
          Real.exp (50 * (K : ℝ)) * Real.exp ((4 / 5 : ℝ) * (M : ℝ) * (S₀ : ℝ)) := by
      intro k l τ
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, norm_pow]
      have hy1 := hy_exp (k, l, τ)
      have hξp : ‖ξ‖ ^ (τ : ℕ) ≤ (5 : ℝ) ^ (d + S₀) :=
        (pow_le_pow_left₀ (norm_nonneg _) hξ_norm _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      exact mul_le_mul (mul_le_mul (mul_le_mul hy1 hξp (by positivity) (by positivity))
        (hfeld_w k) (norm_nonneg _) (by positivity)) (hcos_w l) (norm_nonneg _) (by positivity)
    have hsmall_U : (d : ℝ) * (K : ℝ) * (L' : ℝ) * (5 : ℝ) ^ (d + S₀) ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
      have h1_le : (1 : ℝ) ≤ 2 * ((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) * (L' : ℝ) ^ S₀ * (S₀ : ℝ) * (2 * (K : ℝ)) := by
        have hS1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀_pos
        have hL1 : (1 : ℝ) ≤ (L' : ℝ) ^ S₀ := one_le_pow₀ (by exact_mod_cast hL'_pos)
        have hf1 : (1 : ℝ) ≤ (S₀.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos S₀
        have hK1 : (1 : ℝ) ≤ 2 * (K : ℝ) := by
          have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
          linarith only [this]
        have ha : (1 : ℝ) ≤ 2 * ((S₀ : ℝ) + 1) := by linarith only [hS1]
        have hb : (1 : ℝ) ≤ (S₀.factorial : ℝ) * (L' : ℝ) ^ S₀ := by nlinarith only [hf1, hL1]
        have hc : (1 : ℝ) ≤ (S₀ : ℝ) * (2 * (K : ℝ)) := by nlinarith only [hS1, hK1]
        have hab : (1 : ℝ) ≤ (2 * ((S₀ : ℝ) + 1)) * ((S₀.factorial : ℝ) * (L' : ℝ) ^ S₀) := by nlinarith only [ha, hb]
        nlinarith only [hab, hc]
      calc (d : ℝ) * (K : ℝ) * (L' : ℝ) * (5 : ℝ) ^ (d + S₀)
          ≤ ((d : ℝ) * (K : ℝ) * (L' : ℝ) * (5 : ℝ) ^ (d + S₀)) *
              (2 * ((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) * (L' : ℝ) ^ S₀ * (S₀ : ℝ) * (2 * (K : ℝ))) :=
            le_mul_of_one_le_right (by positivity) h1_le
        _ = (2 : ℝ) * ((d : ℝ) * (K : ℝ) * (L' : ℝ)) * (((S₀ : ℝ) + 1) * (S₀.factorial : ℝ) *
              ((L' : ℝ) ^ S₀) * (5 : ℝ) ^ (d + S₀) * (S₀ : ℝ) * (2 * (K : ℝ))) := by ring
        _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := htiny_le
    have h35 : 15 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ) ≤ (35 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) := by
      have hBS_nn : (0 : ℝ) ≤ (B : ℝ) * (S₀ : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hBS : (B : ℝ) * (S₀ : ℝ) ≤ (d : ℝ) * (B : ℝ) * (S₀ : ℝ) := by nlinarith only [hd_r_ge1, hBS_nn]
      have h100K : 100 * (K : ℝ) ≤ (20 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) := by
        rw [hK_eq_r, hM0_eq_r, hS0_eq_r]
        have hdB_nn : (0 : ℝ) ≤ (d : ℝ) * (B : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        nlinarith only [hd_r_ge1, hdB_nn]
      have h15 : 15 * (B : ℝ) * (S₀ : ℝ) ≤ (15 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) := by
        rw [hM0_eq_r]; linarith only [hBS]
      linarith only [h100K, h15]
    calc ‖∑ k : Fin K, ∑ l : Fin L', ∑ τ : Fin d,
            (y (k, l, τ) : ℂ) * ξ ^ (τ : ℕ) * aeval w (feldmanPoly B k.1) *
              Complex.cos ((Real.pi : ℂ) * (l.1 : ℂ) * w)‖
        ≤ ∑ _k : Fin K, ∑ _l : Fin L', ∑ _τ : Fin d,
            (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) * (5 : ℝ) ^ (d + S₀) *
              Real.exp (50 * (K : ℝ)) * Real.exp ((4 / 5 : ℝ) * (M : ℝ) * (S₀ : ℝ))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => hterm k l τ)))
      _ = ((d : ℝ) * (K : ℝ) * (L' : ℝ) * (5 : ℝ) ^ (d + S₀)) *
            (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
              Real.exp (50 * (K : ℝ)) * Real.exp ((4 / 5 : ℝ) * (M : ℝ) * (S₀ : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) *
            (Real.exp (14 * (B : ℝ) * (S₀ : ℝ) + 50 * (K : ℝ)) *
              Real.exp (50 * (K : ℝ)) * Real.exp ((4 / 5 : ℝ) * (M : ℝ) * (S₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right hsmall_U (by positivity)
      _ = Real.exp ((15 * (B : ℝ) * (S₀ : ℝ) + 100 * (K : ℝ)) + (4 / 5 : ℝ) * (M : ℝ) * (S₀ : ℝ)) := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
      _ ≤ Real.exp ((35 / 100 : ℝ) * (M₀ : ℝ) * (S₀ : ℝ) + (4 / 5 : ℝ) * (M : ℝ) * (S₀ : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith only [h35])
  -- Step 3: Doubling extrapolation up to 2 * K
  have hvanish := extrapolation_step_vanish hB_pos hd_r_ge1 hB_r_ge hL_ge hB_le_L
    hM₀_pos hK_pos hL'_pos hS₀_pos hS0_eq_r hM0_eq_r hK_eq_r hK_le_B2 hlt y htiny_le
    hinit hliouv hdiff_bound hU_bound (2 * K) le_rfl
  -- Step 4: Contradiction via algebraic zero estimate
  exact hy_ne (vanish_all_implies_y_zero hq_irred hd_ne hξ hξ_ne hB_pos hL'_le_S₀ y hvanish)

end MainProof

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2


theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  exact OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.main_pi_measure
