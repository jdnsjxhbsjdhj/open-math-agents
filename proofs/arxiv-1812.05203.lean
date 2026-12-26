import OMAStatements.S_arxiv_1812_05203
import Mathlib

namespace OMA_Helpers
open Filter Topology OMA.S_arxiv_1812_05203

lemma freq {n : ℕ} (α : Fin n → ℂ) :
    ∃ᶠ k : ℕ in atTop, ∀ i, ‖α i‖ ^ k / 2 ≤ ((α i) ^ k).re := by
  let u : Fin n → Circle := fun i => Circle.exp (Complex.arg (α i))
  have h := mapClusterPt_one_atTop_pow u
  have hU : {w : Fin n → Circle | ∀ i, 1 / 2 < ((w i : Circle) : ℂ).re} ∈ 𝓝 (1 : Fin n → Circle) := by
    apply IsOpen.mem_nhds
    · simp only [Set.setOf_forall]
      refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
      fun_prop
    · intro i
      norm_num
  refine (h.frequently hU).mono fun k hk i => ?_
  have h1 : 1 / 2 < (((u i : Circle) : ℂ) ^ k).re := by simpa using hk i
  have h2 : α i = ((‖α i‖ : ℝ) : ℂ) * (u i : ℂ) := by
    simp [u, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have h3 : ((α i) ^ k).re = ‖α i‖ ^ k * (((u i : Circle) : ℂ) ^ k).re := by
    conv_lhs => rw [h2, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [h3]
  have := pow_nonneg (norm_nonneg (α i)) k
  nlinarith

lemma bound {n : ℕ} (α : Fin n → ℂ) (h : HasSubexponentialPowerSums α) (i : Fin n) :
    ‖α i‖ ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨R, hR1, hRa⟩ := exists_between hc
  obtain ⟨C, hC⟩ := h R hR1
  have ha : 0 < ‖α i‖ := by linarith
  have ht : Tendsto (fun k : ℕ => C * (R / ‖α i‖) ^ k) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one ha).2 hRa)).const_mul C
  have he := ht.eventually (gt_mem_nhds (show C * 0 < 1 / 2 by norm_num))
  obtain ⟨k, hk, hk2⟩ := ((freq α).and_eventually he).exists
  have h1 : ‖α i‖ ^ k / 2 ≤ C * R ^ k := by
    calc ‖α i‖ ^ k / 2 ≤ ∑ j, ‖α j‖ ^ k / 2 :=
          Finset.single_le_sum (f := fun j => ‖α j‖ ^ k / 2)
            (fun j _ => by positivity) (Finset.mem_univ i)
      _ ≤ ∑ j, ((α j) ^ k).re := Finset.sum_le_sum fun j _ => hk j
      _ = (powerSum α k).re := by simp [powerSum]
      _ ≤ ‖powerSum α k‖ := Complex.re_le_norm _
      _ ≤ _ := hC k
  have hp : 0 < ‖α i‖ ^ k := by positivity
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ hp] at hk2
  linarith

lemma temp {n : ℕ} (α : Fin n → ℂ) (hp : (∏ i : Fin n, ‖α i‖) = 1)
    (h : ∀ i, ‖α i‖ ≤ 1) : IsTempered α := by
  intro i
  have h1 := Finset.mul_prod_erase Finset.univ (fun j => ‖α j‖) (Finset.mem_univ i)
  have h2 : ∏ j ∈ Finset.univ.erase i, ‖α j‖ ≤ 1 :=
    Finset.prod_le_one (fun j _ => norm_nonneg _) (fun j _ => h j)
  have h3 := norm_nonneg (α i)
  have h4 := h i
  simp only [hp] at h1
  nlinarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_05203.main := by
  intro n α hp
  refine ⟨⟨fun h R hR => ⟨n, fun k => ?_⟩, fun h => ?_⟩, fun h i => (h i).le, ?_⟩
  · have h1 : ‖OMA.S_arxiv_1812_05203.powerSum α k‖ ≤ n := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_pow, show ∀ i, ‖α i‖ = 1 from h]
    have h2 : 1 ≤ R ^ k := one_le_pow₀ hR.le
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · exact OMA_Helpers.temp α hp (OMA_Helpers.bound α h)
  · exact OMA_Helpers.temp α hp
