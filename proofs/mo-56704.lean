import OMAStatements.S_mo_56704
import Mathlib

namespace OMA_Helpers
open PowerSeries Filter Topology OMA.S_mo_56704

lemma hrec {K : Type} [NontriviallyNormedField K] {a : K} {f : PowerSeries K}
    (h : IsHorizontal a f) (n : ℕ) :
    ((n:K)+1) * coeff (n+1) f = (a - n) * coeff n f := by
  have h2 := congrArg (coeff n) h.2
  rw [add_mul, one_mul, map_add, coeff_C_mul, coeff_derivative] at h2
  cases n with
  | zero => simp at h2 ⊢; linear_combination h2
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative] at h2
    push_cast at h2 ⊢
    linear_combination h2

lemma fact_mul {K : Type} [NontriviallyNormedField K] {a : K} {f : PowerSeries K}
    (h : IsHorizontal a f) (n : ℕ) :
    (n.factorial : K) * coeff n f = ∏ i ∈ Finset.range n, (a - i) := by
  induction n with
  | zero => simp [h.1]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    push_cast
    linear_combination (n.factorial:K) * hrec h n

lemma prodnat {R : Type} [CommRing R] (m n : ℕ) :
    ∏ i ∈ Finset.range n, ((m:R) - i) = (m.descFactorial n : R) := by
  rw [← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial]

lemma padic_prod {p : ℕ} [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) :
    ‖∏ i ∈ Finset.range n, (x - i)‖ ≤ ‖(n.factorial : ℤ_[p])‖ := by
  have hc : IsClosed {x : ℤ_[p] | ‖∏ i ∈ Finset.range n, (x - i)‖ ≤ ‖(n.factorial : ℤ_[p])‖} :=
    isClosed_le (by fun_prop) continuous_const
  refine PadicInt.denseRange_natCast.induction_on (p := fun x : ℤ_[p] =>
    ‖∏ i ∈ Finset.range n, (x - i)‖ ≤ ‖(n.factorial : ℤ_[p])‖) x hc ?_
  intro m
  rw [prodnat, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K]

include p in
lemma cz : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective

lemma normnat (n : ℕ) : ‖(n:K)‖ = ‖(n:ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']

lemma coeff_le {x : ℤ_[p]} {f : PowerSeries K}
    (h : IsHorizontal (algebraMap ℚ_[p] K x) f) (n : ℕ) : ‖coeff n f‖ ≤ 1 := by
  haveI : CharZero K := cz (p := p)
  have h1 := congrArg norm (fact_mul h n)
  have h2 : ∏ i ∈ Finset.range n, (algebraMap ℚ_[p] K x - i)
      = algebraMap ℚ_[p] K ((∏ i ∈ Finset.range n, (x - i) : ℤ_[p]) : ℚ_[p]) := by
    have e : ((∏ i ∈ Finset.range n, (x - i) : ℤ_[p]) : ℚ_[p])
        = ∏ i ∈ Finset.range n, ((x : ℚ_[p]) - i) :=
      (map_prod (PadicInt.Coe.ringHom (p := p)) _ _).trans
        (Finset.prod_congr rfl fun i _ => by rw [map_sub, map_natCast]; rfl)
    rw [e, map_prod]
    simp
  have h3 := padic_prod n x
  rw [PadicInt.norm_def, PadicInt.norm_def, PadicInt.coe_natCast] at h3
  rw [h2, norm_algebraMap', norm_mul, normnat (p := p)] at h1
  have h4 : 0 < ‖(n.factorial : ℚ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast n.factorial_ne_zero)
  rw [← h1] at h3
  exact le_of_mul_le_mul_left (by simpa using h3) h4

include p in
lemma inv_le (n : ℕ) : ‖(n:K)⁻¹‖ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hp : p.Prime := Fact.out
  obtain ⟨v, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have h1 : ‖(m:ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  rw [norm_inv, normnat (p := p), h]
  push_cast
  rw [norm_mul, h1, norm_pow, Padic.norm_p, mul_one, inv_pow, inv_inv]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm0)

lemma exists_sec (x : ℤ_[p]) : ∃ f : PowerSeries K, IsHorizontal (algebraMap ℚ_[p] K x) f := by
  haveI : CharZero K := cz (p := p)
  set a := algebraMap ℚ_[p] K x
  refine ⟨mk fun n => (∏ i ∈ Finset.range n, (a - i)) / (n.factorial : K), by simp, ?_⟩
  ext n
  have key : ∀ n : ℕ, (∏ i ∈ Finset.range (n+1), (a - i)) / ((n+1).factorial : K) * ((n:K)+1)
      = (a - n) * ((∏ i ∈ Finset.range n, (a - i)) / (n.factorial : K)) := by
    intro n
    have h1 : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h2 : (n:K)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    field_simp
  rw [add_mul, one_mul, map_add, coeff_C_mul, coeff_derivative, coeff_mk, coeff_mk, key]
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_mk]
    push_cast
    ring

omit [NormedAlgebra ℚ_[p] K] [Fact p.Prime] in
lemma conv_of_le {f : PowerSeries K} (C : ℝ) (h : ∀ n, ‖coeff n f‖ ≤ C * n + 1) :
    ConvergesOnDisc f := by
  intro r h0 h1
  have t1 := (tendsto_self_mul_const_pow_of_lt_one h0.le h1).const_mul C
  have t2 := t1.add (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1)
  simp only [mul_zero, add_zero] at t2
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) t2
  have := mul_le_mul_of_nonneg_right (h n) (pow_nonneg h0.le n)
  linarith

variable [IsUltrametricDist K]

omit [NormedAlgebra ℚ_[p] K] [Fact p.Prime] in
lemma dvd_le {m n : ℕ} (h : m ∣ n) : ‖(n:K)‖ ≤ ‖(m:K)‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K c)

lemma block (a : K) (q : ℕ) (hq : ∀ i : ℕ, ‖(q:K)‖ < ‖a - i‖) (M : ℕ) :
    ‖∏ i ∈ Finset.range (q*M), (a - i)‖ = ‖∏ i ∈ Finset.range q, (a - i)‖ ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, norm_mul, ih, pow_succ, norm_prod, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : ‖-((q*M : ℕ):K)‖ < ‖a - i‖ := by
      rw [norm_neg]
      exact (dvd_le (dvd_mul_right q M)).trans_lt (hq i)
    have h2 : a - ((q*M+i : ℕ):K) = (a - i) + -((q*M : ℕ):K) := by push_cast; ring
    rw [h2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne', max_eq_left h1.le]

lemma low (a : K) (q : ℕ) (h0 : 0 < q) : ∃ i0 : ℕ,
    ‖a - i0‖ * ‖((q-1).factorial : K)‖ ≤ ‖∏ i ∈ Finset.range q, (a - i)‖ := by
  obtain ⟨i0, hi, hmin⟩ := Finset.exists_min_image (Finset.range q) (fun i : ℕ => ‖a - i‖) ⟨0, by simpa⟩
  have hd : ∀ i ∈ Finset.range q, ‖(i0:K) - i‖ ≤ ‖a - i‖ := by
    intro i hi'
    have h1 : (i0:K) - i = (a - i) + -(a - i0) := by ring
    rw [h1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_neg]
    exact hmin i hi'
  refine ⟨i0, ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, q = i0 + 1 + s := ⟨q - (i0+1), by have := Finset.mem_range.1 hi; omega⟩
  have e : i0 + 1 + s - 1 = i0 + s := by omega
  rw [e, Finset.prod_range_add, Finset.prod_range_succ, norm_mul, norm_mul]
  have A : ‖(i0.factorial:K)‖ ≤ ‖∏ i ∈ Finset.range i0, (a - i)‖ := by
    rw [← Nat.descFactorial_self, ← prodnat, norm_prod, norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => hd i ?_
    have := Finset.mem_range.1 hi
    exact Finset.mem_range.2 (by omega)
  have B : ‖(s.factorial:K)‖ ≤ ‖∏ i ∈ Finset.range s, (a - ((i0+1+i : ℕ):K))‖ := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, norm_prod, norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => ?_
    have := Finset.mem_range.1 hi
    refine le_trans (le_of_eq ?_) (hd (i0+1+i) (Finset.mem_range.2 (by omega)))
    rw [← norm_neg]
    congr 1
    push_cast
    ring
  have D : ‖((i0+s).factorial:K)‖ ≤ ‖(i0.factorial:K)‖ * ‖(s.factorial:K)‖ := by
    rw [← norm_mul, ← Nat.cast_mul]
    exact dvd_le (Nat.factorial_mul_factorial_dvd_factorial_add i0 s)
  calc _ ≤ ‖a - i0‖ * (‖(i0.factorial:K)‖ * ‖(s.factorial:K)‖) := by gcongr
    _ = ‖(i0.factorial:K)‖ * ‖a - i0‖ * ‖(s.factorial:K)‖ := by ring
    _ ≤ _ := by gcongr

lemma factpow (q M : ℕ) : q.factorial ^ M ∣ (q*M).factorial := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

include p in
lemma not_conv (a : K) (q : ℕ) (h0 : 0 < q) (hq : ∀ i : ℕ, ‖(q:K)‖ < ‖a - i‖)
    {f : PowerSeries K} (h : IsHorizontal a f) (hc : ConvergesOnDisc f) : False := by
  haveI : CharZero K := cz (p := p)
  obtain ⟨i0, hi⟩ := low a q h0
  have q0 : 0 < ‖(q:K)‖ := norm_pos_iff.2 (by exact_mod_cast h0.ne')
  set B := ‖a - i0‖ / ‖(q:K)‖ with hB
  have B1 : 1 < B := (one_lt_div q0).2 (hq i0)
  have hA : B * ‖(q.factorial:K)‖ ≤ ‖∏ i ∈ Finset.range q, (a - i)‖ := by
    refine le_trans (le_of_eq ?_) hi
    rw [← Nat.mul_factorial_pred h0.ne', Nat.cast_mul, norm_mul, hB]
    field_simp
  have key : ∀ M : ℕ, B ^ M ≤ ‖coeff (q*M) f‖ := by
    intro M
    have h1 := congrArg norm (fact_mul h (q*M))
    rw [block a q hq M, norm_mul] at h1
    have h2 : ‖((q*M).factorial:K)‖ ≤ ‖(q.factorial:K)‖ ^ M := by
      rw [← norm_pow, ← Nat.cast_pow]
      exact dvd_le (factpow q M)
    have h3 : 0 < ‖((q*M).factorial:K)‖ := norm_pos_iff.2 (by exact_mod_cast (q*M).factorial_ne_zero)
    refine le_of_mul_le_mul_left ?_ h3
    rw [h1]
    calc _ ≤ ‖(q.factorial:K)‖ ^ M * B ^ M := by gcongr
      _ = (B * ‖(q.factorial:K)‖) ^ M := by rw [mul_pow, mul_comm]
      _ ≤ _ := by gcongr
  have B0 : 0 < B := by linarith
  have hr : ((B⁻¹) ^ ((q:ℝ)⁻¹)) ^ q = B⁻¹ := Real.rpow_inv_natCast_pow (by positivity) h0.ne'
  have t := hc ((B⁻¹) ^ ((q:ℝ)⁻¹)) (by positivity)
    (Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ B1) (by positivity))
  have t2 := t.comp (tendsto_id.const_mul_atTop' h0 : Tendsto (fun M : ℕ => q * M) atTop atTop)
  have := ge_of_tendsto' t2 (b := 1) (fun M => by
    simp only [Function.comp]
    rw [pow_mul, hr, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact key M)
  linarith

lemma mem_of_conv (a : K) (h : Convergent a) : ∃ x : ℤ_[p], a = algebraMap ℚ_[p] K x := by
  by_contra hn
  obtain ⟨f, hf, hc⟩ := h
  have hcont : Continuous (fun x : ℤ_[p] => algebraMap ℚ_[p] K x) :=
    (algebraMap_isometry ℚ_[p] K).continuous.comp continuous_subtype_val
  have hcl := (isCompact_range hcont).isClosed
  have ha : a ∈ (Set.range (fun x : ℤ_[p] => algebraMap ℚ_[p] K x))ᶜ := by
    rintro ⟨x, hx⟩
    exact hn ⟨x, hx.symm⟩
  obtain ⟨e, e0, he⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl a ha
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := p))
  refine not_conv (p := p) a (p^k) (pow_pos hp.pos k) (fun i => ?_) hf hc
  have h1 : ‖((p^k:ℕ):K)‖ < e := by
    rw [normnat (p := p), Nat.cast_pow, norm_pow]
    exact hk
  refine h1.trans_le ?_
  by_contra hlt
  have hb : (i:K) ∈ Metric.ball a e := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact not_le.1 hlt
  exact he hb ⟨(i:ℤ_[p]), by simp⟩

omit [IsUltrametricDist K] in
lemma conv_of_mem (x : ℤ_[p]) : Convergent (algebraMap ℚ_[p] K x) := by
  obtain ⟨f, hf⟩ := exists_sec (K := K) x
  exact ⟨f, hf, conv_of_le 0 fun n => by simpa using coeff_le hf n⟩

omit [IsUltrametricDist K] in
include p in
lemma tend (a c : K) : Tendsto (fun n : ℕ => a + (p:K)^n * c) atTop (𝓝 a) := by
  have h : ‖(p:K)‖ < 1 := by
    rw [normnat (p := p)]
    exact Padic.norm_p_lt_one
  simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const c).const_add a

omit [IsUltrametricDist K] in
include p in
lemma log_eq : (1 + X) * derivative K (mk fun n : ℕ => (-1:K)^(n+1) * (n:K)⁻¹) = 1 := by
  haveI : CharZero K := cz (p := p)
  have key : ∀ n : ℕ, (-1:K)^(n+1+1) * ((n+1:ℕ):K)⁻¹ * ((n:K)+1) = (-1)^n := by
    intro n
    have h2 : (n:K)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    push_cast
    field_simp
    ring
  ext n
  rw [add_mul, one_mul, map_add, coeff_derivative, coeff_mk, key]
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, key, coeff_one]
    simp [pow_succ]

lemma deform (x : ℤ_[p]) (f : PowerSeries K) (hf : IsHorizontal (algebraMap ℚ_[p] K x) f) (b : K) :
    ∃ g : PowerSeries K, constantCoeff g = 0 ∧
      (1 + X) * derivative K g = C (algebraMap ℚ_[p] K x) * g + C b * f ∧ ConvergesOnDisc g := by
  set L : PowerSeries K := mk fun n : ℕ => (-1:K)^(n+1) * (n:K)⁻¹ with hL
  have hl : (1 + X) * derivative K L = 1 := log_eq (p := p)
  refine ⟨C b * (f * L), by simp [hL], ?_, ?_⟩
  · have h1 : derivative K (C b * (f * L)) = C b * (f * derivative K L + L * derivative K f) := by
      rw [Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, derivative_C, mul_zero, add_zero]
    rw [h1]
    linear_combination C b * f * hl + C b * L * hf.2
  · refine conv_of_le ‖b‖ fun n => ?_
    rw [coeff_C_mul, norm_mul, coeff_mul]
    have : ‖∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, coeff q.1 f * coeff q.2 L‖ ≤ n := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q hq => ?_
      have h2 : q.2 ≤ n := by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq; omega
      rw [norm_mul, hL, coeff_mk, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      calc _ ≤ 1 * (q.2:ℝ) := by
            gcongr
            · exact coeff_le hf _
            · exact inv_le (p := p) _
        _ ≤ n := by rw [one_mul]; exact_mod_cast h2
    have := mul_le_mul_of_nonneg_left this (norm_nonneg b)
    linarith
end
end OMA_Helpers

open OMA_Helpers Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_56704.main := by
  intro p _ K _ _ _
  haveI : CharZero K := cz (p := p)
  have hp0 : (p:K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨fun a => ⟨mem_of_conv a, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact conv_of_mem x
  · intro hs a ha hN
    apply hs
    intro c
    obtain ⟨n, hn⟩ := ((tend (p := p) a c).eventually hN).exists
    obtain ⟨x, hx⟩ := mem_of_conv (p := p) a ha
    obtain ⟨y, hy⟩ := mem_of_conv (p := p) _ hn
    refine ⟨((y:ℚ_[p]) - x) / (p:ℚ_[p])^n, ?_⟩
    rw [map_div₀, map_sub, ← hx, ← hy, map_pow, map_natCast]
    field_simp
    ring
  · intro a ha F hF hz
    refine hF.frequently_zero_iff_eventually_zero.1 ?_
    have t : Tendsto (fun n : ℕ => a + (p:K)^n * 1) atTop (𝓝[≠] a) :=
      tendsto_nhdsWithin_iff.2 ⟨tend (p := p) a 1, Eventually.of_forall fun n => by simp [hp0]⟩
    refine t.frequently (Eventually.frequently ?_)
    filter_upwards [(tend (p := p) a 1).eventually hz] with n hn
    apply hn
    obtain ⟨x, hx⟩ := mem_of_conv (p := p) a ha
    have := conv_of_mem (K := K) (x + (p:ℤ_[p])^n)
    simpa [hx] using this
  · intro a f hf hc b
    obtain ⟨x, rfl⟩ := mem_of_conv (p := p) a ⟨f, hf, hc⟩
    exact deform x f hf b
