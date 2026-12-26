import OMAStatements.S_mo_466072
import Mathlib

open OMA.S_mo_466072

theorem OMA.solution : type_of% @OMA.S_mo_466072.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Umbilical ADM Hamiltonian constraint
    intro n lam
    have h1 : (∑ _i : Fin n, lam ^ 2) = (n : ℝ) * lam ^ 2 := by simp
    have h2 : (∑ _i : Fin n, lam) = (n : ℝ) * lam := by simp
    rw [h1, h2]
    refine ⟨by ring, ?_⟩
    by_cases hn : n = 0
    · subst hn; simp
    · have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * lam ^ 2 :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) (sq_nonneg lam)
      linarith
  · -- (2) Momentum constraint CMC rigidity for n >= 2
    intro n g i hn
    have hge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    constructor
    · intro h; nlinarith
    · intro h; rw [h]; ring
  · -- (3) ADM volume element evolution: d/dt log sqrt(prod H_i) = -N sum k_i / h_i
    intro n h h' k N t H hh hHt hd hADM
    have hlog_eq : ∀ᶠ s in nhds t,
        Real.log (Real.sqrt (∏ i : Fin n, H i s)) = (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (H i s) := by
      have hev_all : ∀ᶠ s in nhds t, ∀ i : Fin n, 0 < H i s := by
        rw [Filter.eventually_all]
        intro i
        have hc : ContinuousAt (H i) t := (hd i).continuousAt
        have hpos : 0 < H i t := by rw [hHt i]; exact hh i
        exact hc.eventually (isOpen_Ioi.mem_nhds hpos)
      filter_upwards [hev_all] with s hs
      have hprod_pos : 0 < ∏ i : Fin n, H i s := Finset.prod_pos fun i _ => hs i
      rw [Real.log_sqrt hprod_pos.le, Real.log_prod fun i _ => (hs i).ne']
      ring
    have hsum_d : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (H i s))
        ((1 / 2 : ℝ) * ∑ i : Fin n, h' i / h i) t := by
      have h1 : HasDerivAt (fun s : ℝ => ∑ i : Fin n, Real.log (H i s))
          (∑ i : Fin n, h' i / h i) t :=
        HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
          have := (hd i).log (by rw [hHt i]; exact (hh i).ne')
          simpa [hHt i] using this
      exact h1.const_mul (1 / 2 : ℝ)
    have htot := hsum_d.congr_of_eventuallyEq hlog_eq
    have hv : (1 / 2 : ℝ) * ∑ i : Fin n, h' i / h i = -N * ∑ i : Fin n, k i / h i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hADM i]; ring
    rwa [hv] at htot
  · -- (4) Kasner vacuum Hamiltonian constraint
    intro p t ht hp1 hp2
    dsimp only
    have hratio : ∀ i : Fin 3, (-(1 / 2 : ℝ) * (2 * p i * t ^ (2 * p i - 1))) / t ^ (2 * p i) =
        -p i / t := fun i => by
      have htp : 0 < t ^ (2 * p i) := Real.rpow_pos_of_pos ht _
      have hp : t ^ (2 * p i - 1) * t = t ^ (2 * p i) := by
        conv_lhs => arg 2; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht]; congr 1; ring
      field_simp [ht.ne', htp.ne']; rw [mul_assoc, hp]
    simp_rw [hratio]
    have hsum1 : (∑ i : Fin 3, (-p i / t) ^ 2) = (∑ i : Fin 3, p i ^ 2) / t ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    have hsum2 : (∑ i : Fin 3, -p i / t) = -(∑ i : Fin 3, p i) / t := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_div]
    rw [hsum1, hsum2, hp1, hp2]
    field_simp [ht.ne']; ring
  · -- (5) Concrete Kasner exponents (-1/3, 2/3, 2/3)
    dsimp only
    exact ⟨by simp [Fin.sum_univ_three]; norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
