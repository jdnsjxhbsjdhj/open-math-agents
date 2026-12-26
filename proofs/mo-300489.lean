import OMAStatements.S_mo_300489
import Mathlib

namespace OMA_Helpers
open Filter Topology

lemma strict_of_quad {K : Type} [NontriviallyNormedField K] (F : K → K)
    (h : ∀ x y : K, ‖x - y‖ < 1 → ‖F x - F y‖ ≤ ‖x - y‖ ^ 2) (x : K) :
    HasStrictDerivAt F 0 x := by
  rw [hasStrictDerivAt_iff_hasStrictFDerivAt, hasStrictFDerivAt_iff_isLittleO,
    Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : Tendsto (fun q : K × K => ‖q.1 - q.2‖) (𝓝 (x, x)) (𝓝 0) := by
    have : Continuous (fun q : K × K => ‖q.1 - q.2‖) := by fun_prop
    simpa using this.tendsto (x, x)
  filter_upwards [h1.eventually (gt_mem_nhds hc), h1.eventually (gt_mem_nhds one_pos)] with q hq hq1
  have h2 := h q.1 q.2 hq1
  have h3 := norm_nonneg (q.1 - q.2)
  have h4 : ‖F q.1 - F q.2‖ ≤ c * ‖q.1 - q.2‖ := by nlinarith
  simpa using h4

variable (p : ℕ) [Fact p.Prime]

noncomputable def d (x : ℤ_[p]) (n : ℕ) : ℕ := x.appr (n + 1) / p ^ n

lemma appr_modEq (x y : ℤ_[p]) (k m : ℕ) (hk : k ≤ m) (h : (p : ℤ_[p]) ^ k ∣ x - y) :
    x.appr m ≡ y.appr m [MOD p ^ k] := by
  have hx := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m x)
  have hy := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m y)
  have hkm : (p : ℤ_[p]) ^ k ∣ (p : ℤ_[p]) ^ m := pow_dvd_pow _ hk
  have h2 : (p : ℤ_[p]) ^ k ∣ (((y.appr m : ℤ) - (x.appr m : ℤ) : ℤ) : ℤ_[p]) := by
    have := (dvd_sub ((hkm.trans hx)) (hkm.trans hy))
    have := dvd_sub this h
    convert this using 1
    push_cast; ring
  rw [Nat.modEq_iff_dvd]
  have := (PadicInt.pow_p_dvd_int_iff k _).1 h2
  exact_mod_cast this

lemma d_eq (x y : ℤ_[p]) (N n : ℕ) (hn : n < N) (h : (p : ℤ_[p]) ^ N ∣ x - y) :
    d p x n = d p y n := by
  have h1 := appr_modEq p x y (n+1) (n+1) le_rfl ((pow_dvd_pow _ hn).trans h)
  have := Nat.ModEq.eq_of_lt_of_lt h1 (PadicInt.appr_lt x _) (PadicInt.appr_lt y _)
  rw [d, d, this]

lemma d_lt (x : ℤ_[p]) (n : ℕ) : d p x n < p := by
  rw [d, Nat.div_lt_iff_lt_mul (pow_pos (Fact.out : p.Prime).pos _), mul_comm, ← pow_succ]
  exact PadicInt.appr_lt x _

lemma d_ne (x y : ℤ_[p]) (N : ℕ) (h : (p : ℤ_[p]) ^ N ∣ x - y)
    (h' : ¬ (p : ℤ_[p]) ^ (N+1) ∣ x - y) : d p x N ≠ d p y N := by
  intro he
  apply h'
  have h1 : x.appr (N+1) % p ^ N = y.appr (N+1) % p ^ N := appr_modEq p x y N (N+1) (by omega) h
  have h2 : x.appr (N+1) = y.appr (N+1) := by
    rw [← Nat.div_add_mod (x.appr (N+1)) (p^N), ← Nat.div_add_mod (y.appr (N+1)) (p^N), h1]
    unfold d at he
    rw [he]
  have hx := Ideal.mem_span_singleton.1 (PadicInt.appr_spec (N+1) x)
  have hy := Ideal.mem_span_singleton.1 (PadicInt.appr_spec (N+1) y)
  rw [h2] at hx
  have := dvd_sub hx hy
  simpa using this

noncomputable def G (x : ℤ_[p]) : ℤ_[p] := ∑' n, (p : ℤ_[p]) ^ (2 * n) * (d p x n : ℤ_[p])

lemma summ (a : ℕ → ℤ_[p]) : Summable (fun n => (p : ℤ_[p]) ^ (2 * n) * a n) := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp1 : ((p:ℝ)⁻¹) ^ 2 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp) (by norm_num)
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hp1) ?_
  intro n
  rw [norm_mul, norm_pow, PadicInt.norm_p, pow_mul]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

lemma G_norm (x y : ℤ_[p]) : ‖G p x - G p y‖ = ‖x - y‖ ^ 2 := by
  by_cases hxy : x = y
  · simp [hxy]
  have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
  set N := (x - y).valuation with hN
  have hnorm : ‖x - y‖ = (p:ℝ) ^ (-(N:ℤ)) := PadicInt.norm_eq_zpow_neg_valuation hne
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hd : (p : ℤ_[p]) ^ N ∣ x - y := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, hnorm]
  have hd' : ¬ (p : ℤ_[p]) ^ (N+1) ∣ x - y := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, hnorm, not_le]
    apply zpow_lt_zpow_right₀ hp
    push_cast; omega
  set a : ℕ → ℤ_[p] := fun n => (d p x n : ℤ_[p]) - (d p y n : ℤ_[p]) with ha
  have h1 : G p x - G p y = ∑' n, (p : ℤ_[p]) ^ (2 * n) * a n := by
    rw [G, G, ← (summ p _).tsum_sub (summ p _)]
    simp only [ha, mul_sub]
  have h2 : G p x - G p y = (p : ℤ_[p]) ^ (2 * N) *
      (a N + p * (p * ∑' n, (p : ℤ_[p]) ^ (2 * n) * a (n + (N + 1)))) := by
    rw [h1, ← (summ p a).sum_add_tsum_nat_add (N+1), Finset.sum_range_succ,
      Finset.sum_eq_zero, zero_add, mul_add]
    · congr 1
      rw [← mul_assoc, ← mul_assoc, ← (summ p _).tsum_mul_left]
      congr 1; ext1 n
      ring
    · intro n hn
      simp [ha, d_eq p x y N n (Finset.mem_range.1 hn) hd]
  have h3 : ‖a N‖ = 1 := by
    have h4 := d_ne p x y N hd hd'
    have h5 : a N = (((d p x N : ℤ) - (d p y N : ℤ) : ℤ) : ℤ_[p]) := by simp [ha]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
    rw [h5, PadicInt.norm_int_lt_one_iff_dvd] at h
    have l1 := d_lt p x N
    have l2 := d_lt p y N
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
    omega
  have h6 : ∀ t : ℤ_[p], ‖a N + p * t‖ = 1 := by
    intro t
    have h7 : ‖(p : ℤ_[p]) * t‖ < 1 := by
      rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _)
        (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ hp) (PadicInt.norm_le_one _)
    rw [PadicInt.norm_add_eq_max_of_ne (by rw [h3]; exact h7.ne'), h3, max_eq_left h7.le]
  rw [h2, norm_mul, h6, mul_one, norm_pow, PadicInt.norm_p, hnorm, zpow_neg, zpow_natCast,
    mul_comm 2 N, pow_mul, inv_pow]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_300489.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
    classical
    refine ⟨fun n x => if ‖x‖ = ‖c‖ ^ n then 1 else 0, ?_, ?_⟩
    · intro n
      apply strict_of_quad
      intro x y hxy
      have h1 : (1:ℝ) ≤ ‖c‖ ^ n := one_le_pow₀ hc.le
      have key : ∀ u v : K, ‖u - v‖ < 1 → ‖u‖ = ‖c‖ ^ n → ‖v‖ = ‖c‖ ^ n := by
        intro u v huv hu
        have h2 := IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := u) (y := -v)
          (by rw [← sub_eq_add_neg]; exact lt_max_of_lt_left (by linarith))
        rw [← hu, h2, norm_neg]
      have h4 : (‖x‖ = ‖c‖ ^ n) = (‖y‖ = ‖c‖ ^ n) :=
        propext ⟨key x y hxy, key y x (by rwa [norm_sub_rev])⟩
      simp only [h4, sub_self, norm_zero]
      positivity
    · rw [linearIndependent_iff']
      intro s g hg i hi
      have h := congrFun hg (c ^ i)
      have hinj : ∀ j, (‖c‖ ^ i = ‖c‖ ^ j) = (i = j) := fun j =>
        propext (pow_right_injective₀ (by linarith) hc.ne').eq_iff
      simpa [Finset.sum_apply, norm_pow, hinj, hi] using h
  · intro K _ f hf x y
    exact is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt) (fun x => (hf x).deriv) x y
  · intro p _
    classical
    let F : ℚ_[p] → ℚ_[p] := fun x => if h : ‖x‖ ≤ 1 then ((G p ⟨x, h⟩ : ℤ_[p]) : ℚ_[p]) else 0
    have hF : ∀ x y : ℚ_[p], ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖F x - F y‖ = ‖x - y‖ ^ 2 := by
      intro x y hx hy
      have := G_norm p ⟨x, hx⟩ ⟨y, hy⟩
      simp only [F, dif_pos hx, dif_pos hy]
      exact this
    refine ⟨F, ?_, ?_, hF⟩
    · apply strict_of_quad
      intro x y hxy
      have key : ∀ u v : ℚ_[p], ‖u - v‖ < 1 → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 := by
        intro u v huv hu
        have h2 := IsUltrametricDist.norm_add_le_max u (v - u)
        rw [add_sub_cancel, norm_sub_rev v u] at h2
        exact h2.trans (max_le hu huv.le)
      by_cases hx : ‖x‖ ≤ 1
      · exact (hF x y hx (key x y hxy hx)).le
      · have hy : ¬ ‖y‖ ≤ 1 := fun hy => hx (key y x (by rwa [norm_sub_rev]) hy)
        simp only [F, dif_neg hx, dif_neg hy, sub_self, norm_zero]
        positivity
    · intro x hx y hy hxy
      have := hF x y hx hy
      rw [hxy, sub_self, norm_zero] at this
      exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this.symm))
