import OMAStatements.S_arxiv_2607_26439

namespace OMA.P_arxiv_2607_26439

open OMA.S_arxiv_2607_26439 Real MeasureTheory Filter Topology

theorem alg (d v A B : ℝ) (hd : 0 < d) :
    v / (2 * π) * ((A - B) / (-d / 2)) = v / (π * d) * (B - A) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hd' : d ≠ 0 := hd.ne'
  field_simp
  ring

theorem mass_formula (d v t₀ ε : ℝ) (hd : 0 < d) (ht : 0 < t₀) (hε : 0 < ε) :
    rootMass d v t₀ ε = v / (π * d) * (ε ^ (-d) - t₀ ^ (-d / 2)) := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hcongr : Set.EqOn (fun t : ℝ => v * t ^ ((2 - d) / 2) / (2 * π * t ^ 2))
      (fun t : ℝ => v / (2 * π) * t ^ (-1 - d / 2)) (Set.uIcc (ε ^ 2) t₀) := by
    intro t htmem
    have htpos : 0 < t := by
      rcases Set.mem_uIcc.1 htmem with ⟨h, -⟩ | ⟨h, -⟩
      · exact lt_of_lt_of_le hε2 h
      · exact lt_of_lt_of_le ht h
    have hexp : (-1 - d / 2) = (2 - d) / 2 - ((2 : ℕ) : ℝ) := by
      push_cast
      ring
    have e : t ^ (-1 - d / 2) = t ^ ((2 - d) / 2) / t ^ 2 := by
      rw [hexp, Real.rpow_sub htpos, Real.rpow_natCast]
    show v * t ^ ((2 - d) / 2) / (2 * π * t ^ 2) = v / (2 * π) * t ^ (-1 - d / 2)
    rw [e]
    have ht2 : t ^ 2 ≠ 0 := by positivity
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
  have hx : ((2 : ℕ) : ℝ) * (-d / 2) = -d := by
    push_cast
    ring
  have e1 : (-1 - d / 2 + 1) = -d / 2 := by ring
  have e2 : (ε ^ 2) ^ (-d / 2) = ε ^ (-d) := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le, hx]
  unfold rootMass
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_rpow]
  · rw [e1, e2]
    exact alg d v _ _ hd
  · right
    exact ⟨fun h => by linarith, Set.notMem_uIcc_of_lt hε2 ht⟩

theorem cancel (d ε : ℝ) (hε : 0 < ε) : ε ^ d * ε ^ (-d) = 1 := by
  rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]

theorem limit (d v t₀ : ℝ) (hd : 0 < d) (ht : 0 < t₀) :
    Tendsto (fun ε : ℝ => ε ^ d * rootMass d v t₀ ε) (𝓝[>] 0) (𝓝 (v / (π * d))) := by
  have h0 : Tendsto (fun ε : ℝ => ε ^ d) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const hd.le).tendsto 0
    rw [Real.zero_rpow hd.ne'] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have h1 : Tendsto (fun ε : ℝ => v / (π * d) * (1 - ε ^ d * t₀ ^ (-d / 2))) (𝓝[>] 0)
      (𝓝 (v / (π * d) * (1 - 0 * t₀ ^ (-d / 2)))) :=
    (tendsto_const_nhds.sub (h0.mul tendsto_const_nhds)).const_mul _
  have h2 : v / (π * d) * (1 - 0 * t₀ ^ (-d / 2)) = v / (π * d) := by ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  rw [mass_formula d v t₀ ε hd ht hε']
  linear_combination (-(v / (π * d))) * cancel d ε hε'

theorem limit_sle (v t₀ : ℝ) (ht : 0 < t₀) :
    Tendsto (fun ε : ℝ => ε ^ ((5 : ℝ) / 4) * rootMass (5 / 4) v t₀ ε) (𝓝[>] 0) (𝓝 (4 / (5 * π) * v)) := by
  have h := limit (5 / 4) v t₀ (by norm_num) ht
  have e : v / (π * (5 / 4)) = 4 / (5 * π) * v := by ring
  rw [e] at h
  exact h

theorem octave (d v ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ε ^ d * rootMass d v ((2 * ε) ^ 2) ε = v / (π * d) * (1 - (2 : ℝ) ^ (-d)) := by
  have h2ε : 0 < 2 * ε := by positivity
  have hx : ((2 : ℕ) : ℝ) * (-d / 2) = -d := by
    push_cast
    ring
  have e2 : ((2 * ε) ^ 2) ^ (-d / 2) = (2 : ℝ) ^ (-d) * ε ^ (-d) := by
    rw [← Real.rpow_natCast (2 * ε) 2, ← Real.rpow_mul h2ε.le, hx, Real.mul_rpow (by norm_num) hε.le]
  rw [mass_formula d v _ ε hd (by positivity) hε, e2]
  linear_combination (v / (π * d) * (1 - (2 : ℝ) ^ (-d))) * cancel d ε hε

end OMA.P_arxiv_2607_26439

open OMA.P_arxiv_2607_26439 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_26439.main := by
  exact ⟨mass_formula, limit, limit_sle, octave⟩
