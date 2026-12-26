import OMAStatements.S_mo_240074
import Mathlib

namespace OMA_Helpers
open PowerSeries

variable {p : ℕ} [Fact p.Prime]

lemma no_inv (ν : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] ℚ_[p]) (f : PowerSeries ℤ_[p]) (a : ℤ_[p])
    (h : IsUnit (1 - a * constantCoeff f)) : (a : ℚ_[p]) * ν f ≠ 1 := by
  intro h1
  have hu : IsUnit (1 - C a * f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa using h
  have h2 := hu.map ν
  have h3 : ν (C a) = (a : ℚ_[p]) := ν.commutes a
  rw [map_sub, map_mul, map_one, h3, h1, sub_self] at h2
  exact not_isUnit_zero h2

lemma norm_le (ν : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] ℚ_[p]) (f : PowerSeries ℤ_[p]) : ‖ν f‖ ≤ 1 := by
  by_contra hc
  push Not at hc
  have h0 : ν f ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    linarith
  have hlt : ‖(ν f)⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hc
  obtain ⟨a, ha⟩ : ∃ a : ℤ_[p], (a : ℚ_[p]) = (ν f)⁻¹ := ⟨⟨(ν f)⁻¹, hlt.le⟩, rfl⟩
  refine no_inv ν f a ?_ (by rw [ha]; exact inv_mul_cancel₀ h0)
  have hm : a * constantCoeff f ∈ nonunits ℤ_[p] := by
    rw [PadicInt.mem_nonunits, norm_mul]
    refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ?_ (PadicInt.norm_le_one _)
    rw [PadicInt.norm_def, ha]
    exact hlt
  exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hm

lemma norm_X_lt (ν : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] ℚ_[p]) : ‖ν X‖ < 1 := by
  by_contra hc
  push Not at hc
  have h0 : ν X ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    linarith
  have hlt : ‖(ν X)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hc
  obtain ⟨a, ha⟩ : ∃ a : ℤ_[p], (a : ℚ_[p]) = (ν X)⁻¹ := ⟨⟨(ν X)⁻¹, hlt⟩, rfl⟩
  refine no_inv ν X a ?_ (by rw [ha]; exact inv_mul_cancel₀ h0)
  rw [constantCoeff_X, mul_zero, sub_zero]
  exact isUnit_one

lemma summ (f : PowerSeries ℤ_[p]) {x : ℚ_[p]} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => ‖((coeff n f : ℤ_[p]) : ℚ_[p]) * x ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg x) hx)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

lemma split (f : PowerSeries ℤ_[p]) (n : ℕ) :
    ∃ g : PowerSeries ℤ_[p], f = ∑ i ∈ Finset.range n, C (coeff i f) * X ^ i + X ^ n * g := by
  have : (X : PowerSeries ℤ_[p]) ^ n ∣ f - ∑ i ∈ Finset.range n, C (coeff i f) * X ^ i := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    simp [coeff_C_mul, coeff_X_pow, hm]
  obtain ⟨g, hg⟩ := this
  exact ⟨g, by rw [← hg]; ring⟩

lemma hasSum (ν : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] ℚ_[p]) (f : PowerSeries ℤ_[p]) :
    HasSum (fun n : ℕ => ((coeff n f : ℤ_[p]) : ℚ_[p]) * ν X ^ n) (ν f) := by
  have hs := (summ f (norm_X_lt ν)).of_norm
  have ht : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n,
      ((coeff i f : ℤ_[p]) : ℚ_[p]) * ν X ^ i) Filter.atTop (nhds (ν f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (ν X)) (norm_X_lt ν))
    obtain ⟨g, hg⟩ := split f n
    have h3 : ∀ a : ℤ_[p], ν (C a) = (a : ℚ_[p]) := ν.commutes
    have h4 : ν f = ∑ i ∈ Finset.range n, ((coeff i f : ℤ_[p]) : ℚ_[p]) * ν X ^ i
        + ν X ^ n * ν g := by
      conv_lhs => rw [hg]
      simp only [map_add, map_sum, map_mul, map_pow, h3]
    rw [h4, sub_add_cancel_left, norm_neg, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (norm_le ν g)
  have := tendsto_nhds_unique ht hs.hasSum.tendsto_sum_nat
  rw [this]
  exact hs.hasSum

lemma ext_X {ν μ : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] ℚ_[p]} (h : ν X = μ X) : ν = μ := by
  ext f
  have h1 := hasSum ν f
  rw [h] at h1
  exact h1.unique (hasSum μ f)

lemma eval_mul {x : ℚ_[p]} (hx : ‖x‖ < 1) (f g : PowerSeries ℤ_[p]) :
    ∑' n : ℕ, ((coeff n (f * g) : ℤ_[p]) : ℚ_[p]) * x ^ n =
      (∑' n : ℕ, ((coeff n f : ℤ_[p]) : ℚ_[p]) * x ^ n) *
        ∑' n : ℕ, ((coeff n g : ℤ_[p]) : ℚ_[p]) * x ^ n := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summ f hx) (summ g hx)]
  refine tsum_congr fun n => ?_
  rw [coeff_mul, PadicInt.coe_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, PadicInt.coe_mul, pow_add]
  ring

lemma exists_eval {x : ℚ_[p]} (hx : ‖x‖ < 1) :
    ∃ ν : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] ℚ_[p], ν X = x := by
  have hC : ∀ a : ℤ_[p], ∑' n : ℕ, ((coeff n (C a) : ℤ_[p]) : ℚ_[p]) * x ^ n = a := by
    intro a
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [coeff_C, hn]
  refine ⟨{ toFun := fun f => ∑' n : ℕ, ((coeff n f : ℤ_[p]) : ℚ_[p]) * x ^ n
            map_one' := by simpa using hC 1
            map_zero' := by simp
            map_add' := ?_
            map_mul' := eval_mul hx
            commutes' := hC }, ?_⟩
  · intro f g
    rw [← (summ f hx).of_norm.tsum_add (summ g hx).of_norm]
    refine tsum_congr fun n => ?_
    simp [add_mul]
  · change ∑' n : ℕ, ((coeff n (X : PowerSeries ℤ_[p]) : ℤ_[p]) : ℚ_[p]) * x ^ n = x
    rw [tsum_eq_single 1]
    · simp
    · intro n hn
      simp [coeff_X, hn]

lemma lip (ν μ : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] ℚ_[p]) (f : PowerSeries ℤ_[p]) :
    ‖ν f - μ f‖ ≤ ‖ν X - μ X‖ := by
  have h := ((hasSum ν f).sub (hasSum μ f)).tendsto_sum_nat.norm
  refine le_of_tendsto' h fun n => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  have hx : ν X ^ i - μ X ^ i
      = (∑ j ∈ Finset.range i, ν X ^ j * μ X ^ (i - 1 - j)) * (ν X - μ X) :=
    (geom_sum₂_mul _ _ _).symm
  rw [← mul_sub, hx, ← mul_assoc, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_mul]
  refine mul_le_one₀ (PadicInt.norm_le_one _) (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (norm_X_lt ν).le) (by positivity)
    (pow_le_one₀ (norm_nonneg _) (norm_X_lt μ).le)

lemma wt (k : ℕ) : ‖(1 + (p : ℚ_[p])) ^ k - 1‖ < 1 := by
  obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one (1 + (p : ℤ_[p])) k
  have h : (1 + (p : ℚ_[p])) ^ k - 1 = (p : ℚ_[p]) * (c : ℚ_[p]) := by
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hc
    simpa using this
  rw [h, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) Padic.norm_p_lt_one
    (PadicInt.norm_le_one _)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_240074.main := by
  intro p _
  refine ⟨fun ν => ⟨norm_X_lt ν, norm_le ν, hasSum ν⟩, fun x hx => ?_, lip, fun ν νs => ?_,
    fun k => ?_⟩
  · obtain ⟨ν, h⟩ := exists_eval hx
    exact ⟨ν, h, fun μ hμ => ext_X (hμ.trans h.symm)⟩
  · refine ⟨fun h => h _, fun h f => ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => lip (νs k) ν f) h
  · obtain ⟨ν, h⟩ := exists_eval (wt (p := p) k)
    refine ⟨ν, ?_, fun μ hμ => ext_X ?_⟩
    · change ν (1 + PowerSeries.X) = _
      rw [map_add, map_one, h]
      ring
    · change μ (1 + PowerSeries.X) = _ at hμ
      rw [map_add, map_one] at hμ
      rw [h, ← hμ]
      ring
