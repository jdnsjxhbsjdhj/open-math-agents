import OMAStatements.S_mo_473650
import Mathlib

open Topology OMA.S_mo_473650

namespace OMA_Helpers

lemma flow_f (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (θ : ℝ) (x : ℂ × ℂ) :
    (milnorFlow p q (θ / ((p : ℝ) * (q : ℝ))) x).1 ^ p +
      (milnorFlow p q (θ / ((p : ℝ) * (q : ℝ))) x).2 ^ q =
    Complex.exp ((θ : ℂ) * Complex.I) * (x.1 ^ p + x.2 ^ q) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h1 : (p : ℂ) * (((q : ℝ) * (θ / ((p : ℝ) * (q : ℝ))) : ℝ) * Complex.I)
      = θ * Complex.I := by
    push_cast
    field_simp
  have h2 : (q : ℂ) * (((p : ℝ) * (θ / ((p : ℝ) * (q : ℝ))) : ℝ) * Complex.I)
      = θ * Complex.I := by
    push_cast
    field_simp
  simp only [milnorFlow, mul_pow, ← Complex.exp_nat_mul]
  rw [mul_add, h1, h2]

lemma flow_sphere (p q : ℕ) (θ : ℝ) (x : ℂ × ℂ) (hx : x ∈ sphere3) :
    milnorFlow p q θ x ∈ sphere3 := by
  simp only [sphere3, milnorFlow, Set.mem_setOf_eq, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul] at *
  exact hx

lemma flow_add (p q : ℕ) (a b : ℝ) (x : ℂ × ℂ) :
    milnorFlow p q a (milnorFlow p q b x) = milnorFlow p q (a + b) x := by
  simp only [milnorFlow, ← mul_assoc, ← Complex.exp_add]
  congr 3 <;> · congr 1; push_cast; ring

lemma flow_zero (p q : ℕ) (x : ℂ × ℂ) : milnorFlow p q 0 x = x := by
  simp [milnorFlow]

lemma flow_map (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (θ : ℝ) (x : ℂ × ℂ) :
    milnorMap p q (milnorFlow p q (θ / ((p : ℝ) * (q : ℝ))) x) =
    Complex.exp ((θ : ℂ) * Complex.I) * milnorMap p q x := by
  unfold milnorMap
  rw [flow_f p q hp hq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_div_assoc]

lemma flow_fiber (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (θ : ℝ) (x : ℂ × ℂ) (u : ℂ)
    (hx : x ∈ milnorFiber p q u) :
    milnorFlow p q (θ / ((p : ℝ) * (q : ℝ))) x ∈
      milnorFiber p q (Complex.exp ((θ : ℂ) * Complex.I) * u) := by
  refine ⟨flow_sphere _ _ _ _ hx.1, ?_, ?_⟩
  · rw [flow_f p q hp hq]
    exact mul_ne_zero (Complex.exp_ne_zero _) hx.2.1
  · rw [flow_map p q hp hq, hx.2.2]

lemma flow_iter (p q : ℕ) (a : ℝ) (n : ℕ) (x : ℂ × ℂ) :
    (milnorFlow p q a)^[n] x = milnorFlow p q (n * a) x := by
  induction n with
  | zero => simp [flow_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, flow_add]
    congr 1; push_cast; ring

lemma flow_period (p q : ℕ) (x : ℂ × ℂ) : milnorFlow p q (2 * Real.pi) x = x := by
  have h (n : ℕ) : Complex.exp (((n : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_nat_mul_two_pi_mul_I n]
    congr 1; push_cast; ring
  simp only [milnorFlow, h, one_mul]

lemma exp_ne (θ : ℝ) (h : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Complex.exp ((θ : ℂ) * Complex.I) ≠ -1 := by
  intro he
  have h1 := Complex.log_exp (x := (θ : ℂ) * Complex.I) (by simpa using h.1)
    (by simpa using h.2.le)
  rw [he, Complex.log_neg_one] at h1
  have := congrArg Complex.im h1
  simp at this
  linarith [h.2]

lemma fiber_union (p q : ℕ) (u : ℂ) : milnorFiber p q u ∪ torusKnot p q =
    {x | x ∈ sphere3 ∧ x.1 ^ p + x.2 ^ q = (‖x.1 ^ p + x.2 ^ q‖ : ℂ) * u} := by
  ext x
  simp only [milnorFiber, torusKnot, milnorMap, Set.mem_union, Set.mem_setOf_eq]
  by_cases h : x.1 ^ p + x.2 ^ q = 0
  · simp [h]
  · have h' : (‖x.1 ^ p + x.2 ^ q‖ : ℂ) ≠ 0 := by simpa using h
    rw [div_eq_iff h', mul_comm u]
    tauto

lemma cont_aux (p q : ℕ) (z k : ℂ) :
    Continuous (fun t : ℝ => ((t : ℂ) ^ q * z, (t : ℂ) ^ p * k)) := by
  fun_prop

set_option maxHeartbeats 1000000 in
lemma knot_closure (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (u : ℂ) (hu : ‖u‖ = 1)
    (x : ℂ × ℂ) (hx : x ∈ torusKnot p q) : x ∈ closure (milnorFiber p q u) := by
  obtain ⟨z, w⟩ := x
  obtain ⟨hs, hf⟩ := hx
  simp only [sphere3, Set.mem_setOf_eq] at hs hf
  have hw : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), add_zero] at hf
    rw [eq_zero_of_pow_eq_zero hf] at hs
    simp at hs
  have hq0 : q ≠ 0 := by omega
  have hp0 : p ≠ 0 := by omega
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hwq : w ^ q ≠ 0 := pow_ne_zero _ hw
  let b : ℝ → ℂ := fun e => 1 + e * u / w ^ q
  have hb : Continuous b := by unfold b; fun_prop
  have hb0 : b 0 = 1 := by simp [b]
  let c : ℝ → ℂ := fun e => Complex.exp (Complex.log (b e) / q)
  have hc : ContinuousAt c 0 := by
    have : ContinuousAt (fun e => Complex.log (b e)) 0 :=
      hb.continuousAt.clog (by rw [hb0]; simp)
    exact Complex.continuous_exp.continuousAt.comp (this.div_const _)
  have hc0 : c 0 = 1 := by simp [c, hb0]
  let H : ℝ × ℝ → ℂ × ℂ := fun a => ((a.1 : ℂ) ^ q * z, (a.1 : ℂ) ^ p * (w * c a.2))
  have hH (t : ℝ) : ContinuousAt H (t, 0) := by
    have h2 : ContinuousAt (fun a : ℝ × ℝ => c a.2) (t, 0) :=
      ContinuousAt.comp (f := Prod.snd) (g := c) hc continuousAt_snd
    have h1 : ContinuousAt (fun a : ℝ × ℝ => (a.1 : ℂ)) (t, 0) := by fun_prop
    exact ((h1.pow q).mul continuousAt_const).prodMk
      ((h1.pow p).mul (continuousAt_const.mul h2))
  let N : ℂ × ℂ → ℝ := fun y => ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2
  have hN : Continuous N := by unfold N; fun_prop
  have hN0 (t : ℝ) (ht : 0 ≤ t) :
      N (H (t, 0)) = (t ^ q) ^ 2 * ‖z‖ ^ 2 + (t ^ p) ^ 2 * ‖w‖ ^ 2 := by
    simp [N, H, hc0, mul_pow, abs_of_nonneg ht]
  have hwn : 0 < ‖w‖ ^ 2 := by positivity
  rw [mem_closure_iff_nhds]
  intro U hU
  have h10 : H (1, 0) = (z, w) := by simp [H, hc0]
  have hU' : H ⁻¹' U ∈ 𝓝 ((1 : ℝ), (0 : ℝ)) := (hH 1) (by rw [h10]; exact hU)
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.mp hU'
  let r := min d 1 / 2
  have hr : 0 < r := by unfold r; positivity
  have hrd : r < d := by have := min_le_left d 1; unfold r; linarith
  have hr1 : r < 1 := by have := min_le_right d 1; unfold r; linarith
  have hlo : N (H (1 - r, 0)) < 1 := by
    rw [hN0 _ (by linarith)]
    have h1 : ((1 - r) ^ q) ^ 2 ≤ 1 :=
      pow_le_one₀ (by have : 0 < 1 - r := by linarith
                      positivity) (pow_le_one₀ (by linarith) (by linarith))
    have h2 : ((1 - r) ^ p) ^ 2 < 1 := by
      rw [← pow_mul]
      exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
    nlinarith [sq_nonneg ‖z‖]
  have hhi : 1 < N (H (1 + r, 0)) := by
    rw [hN0 _ (by linarith)]
    have h1 : 1 ≤ ((1 + r) ^ q) ^ 2 := one_le_pow₀ (one_le_pow₀ (by linarith))
    have h2 : 1 < ((1 + r) ^ p) ^ 2 := by
      rw [← pow_mul]
      exact one_lt_pow₀ (by linarith) (by omega)
    nlinarith [sq_nonneg ‖z‖]
  have hcont (t : ℝ) : ContinuousAt (fun e : ℝ => N (H (t, e))) 0 := by
    have h3 : ContinuousAt (fun e : ℝ => (t, e)) 0 := by fun_prop
    exact hN.continuousAt.comp (ContinuousAt.comp (f := fun e : ℝ => (t, e)) (g := H) (hH t) h3)
  have e1 := (hcont (1 - r)).eventually (gt_mem_nhds hlo)
  have e2 := (hcont (1 + r)).eventually (lt_mem_nhds hhi)
  have e3 : ∀ᶠ e in 𝓝 (0 : ℝ), b e ≠ 0 :=
    hb.continuousAt.eventually_ne (by rw [hb0]; exact one_ne_zero)
  have e4 : ∀ᶠ e in 𝓝 (0 : ℝ), dist e 0 < d := Metric.ball_mem_nhds _ hd
  have e5 := (((e1.and e2).and (e3.and e4)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
  obtain ⟨e, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := e5.exists
  have h5 : 0 < e := h5
  have hct : ContinuousOn (fun t : ℝ => N (H (t, e))) (Set.Icc (1 - r) (1 + r)) :=
    (hN.comp (cont_aux p q z (w * c e))).continuousOn
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by linarith) hct ⟨h1.le, h2.le⟩
  have htpos : 0 < t := by linarith [ht.1]
  have hcq : (c e) ^ q = b e := by
    simp only [c]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hqc, Complex.exp_log h3]
  have hval : (H (t, e)).1 ^ p + (H (t, e)).2 ^ q = ((t ^ (p * q) * e : ℝ) : ℂ) * u := by
    have hz : z ^ p = - w ^ q := eq_neg_of_add_eq_zero_left hf
    simp only [H, mul_pow, hcq, hz, b]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm q p]
    field_simp
    ring
  have hpos : 0 < t ^ (p * q) * e := by positivity
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hc' : ((t ^ (p * q) * e : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ⟨H (t, e), ?_, hte, ?_, ?_⟩
  · apply hdU
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, h4⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> simp only <;> linarith [ht.1, ht.2]
  · rw [hval]
    exact mul_ne_zero hc' hu0
  · unfold milnorMap
    rw [hval, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      mul_div_cancel_left₀ _ hc']

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_473650.main := by
  refine ⟨fun p q hp hq => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro x ⟨hx, hk⟩
    have h : x.1 ^ p + x.2 ^ q ≠ 0 := fun h => hk ⟨hx, h⟩
    simp only [sphere1, milnorMap, Set.mem_setOf_eq, norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.mpr h)
  · unfold milnorMap
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · rintro x ⟨hx, hk⟩ h
      exact hk ⟨hx, by simpa using h⟩
  · intro u hu
    have hu : ‖u‖ = 1 := hu
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq u (by omega : 0 < p)
    have hzn : ‖z‖ = 1 := by
      have : ‖z‖ ^ p = 1 := by rw [← norm_pow, hz, hu]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp this
    have h0 : (0 : ℂ) ^ q = 0 := zero_pow (by omega)
    exact ⟨(z, 0), by simp [sphere3, hzn], by simpa [hz, h0] using hu0,
      by simp [milnorMap, hz, h0, hu]⟩
  · intro u₀ hu
    have hu : ‖u₀‖ = 1 := hu
    have hu0 : u₀ ≠ 0 := by rintro rfl; simp at hu
    constructor
    · intro θ hθ x hx
      have h := flow_fiber p q hp hq θ x u₀ hx
      refine ⟨⟨h.1, fun hk => h.2.1 hk.2⟩, h.2.2, ?_⟩
      rw [h.2.2]
      intro he
      apply exp_ne θ hθ
      apply mul_right_cancel₀ hu0
      rw [he]; ring
    · rintro y ⟨hy, hk⟩ hne
      have hf : y.1 ^ p + y.2 ^ q ≠ 0 := fun h => hk ⟨hy, h⟩
      have hn : ‖milnorMap p q y‖ = 1 := by
        simp only [milnorMap, norm_div, Complex.norm_real, norm_norm]
        exact div_self (norm_ne_zero_iff.mpr hf)
      let v := milnorMap p q y / u₀
      have hv : ‖v‖ = 1 := by simp [v, hn, hu]
      have hvu : v * u₀ = milnorMap p q y := div_mul_cancel₀ _ hu0
      have hexp : Complex.exp ((v.arg : ℂ) * Complex.I) = v := by
        have := Complex.norm_mul_exp_arg_mul_I v
        rwa [hv, Complex.ofReal_one, one_mul] at this
      have hlt : v.arg < Real.pi := by
        refine lt_of_le_of_ne (Complex.arg_le_pi v) fun h => hne ?_
        rw [h, Complex.exp_pi_mul_I] at hexp
        rw [← hvu, ← hexp]; ring
      refine ⟨(v.arg, milnorFlow p q (-v.arg / ((p : ℝ) * (q : ℝ))) y),
        ⟨⟨Complex.neg_pi_lt_arg v, hlt⟩, ?_, ?_⟩, ?_⟩
      · have h := flow_fiber p q hp hq (-v.arg) y _ ⟨hy, hf, rfl⟩
        have he : Complex.exp (((-v.arg : ℝ) : ℂ) * Complex.I) * milnorMap p q y = u₀ := by
          rw [← hvu, ← mul_assoc]
          nth_rw 2 [← hexp]
          rw [← Complex.exp_add]
          simp
        rwa [he] at h
      · simp only
        rw [flow_add, ← add_div, add_neg_cancel, zero_div, flow_zero]
      · rintro ⟨θ, x⟩ ⟨hθ, hx, hxy⟩
        simp only at hθ hx hxy
        have h := (flow_fiber p q hp hq θ x u₀ hx).2.2
        rw [hxy, ← hvu] at h
        have h := mul_right_cancel₀ hu0 h
        have h1 := Complex.log_exp (x := (θ : ℂ) * Complex.I) (by simpa using hθ.1)
          (by simpa using hθ.2.le)
        rw [← h] at h1
        have h2 : v.arg = θ := by simpa [Complex.log_im] using congrArg Complex.im h1
        rw [h2, ← hxy, flow_add, ← add_div, neg_add_cancel, zero_div, flow_zero]
  · intro u hu x hx
    constructor
    · have h := flow_fiber p q hp hq (2 * Real.pi) x u hx
      have he : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        push_cast; exact Complex.exp_two_pi_mul_I
      rwa [he, one_mul] at h
    · change (milnorFlow p q (2 * Real.pi / ((p : ℝ) * (q : ℝ))))^[p * q] x = x
      rw [flow_iter]
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      rw [Nat.cast_mul, mul_div_cancel₀ _ (mul_ne_zero hp' hq'), flow_period]
  · intro u hu
    apply Set.Subset.antisymm
    · apply closure_minimal Set.subset_union_left
      rw [fiber_union]
      apply IsClosed.inter
      · exact isClosed_eq (by fun_prop) (by fun_prop)
      · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact Set.union_subset subset_closure (fun x hx => knot_closure p q hp hq u hu x hx)
  · intro X p q n h u
    constructor
    · ext x
      simp [h]
    · intro a _ b _ hab
      refine Set.disjoint_left.mpr fun x hx hy => hab ?_
      exact (show q x = a from hx).symm.trans hy
