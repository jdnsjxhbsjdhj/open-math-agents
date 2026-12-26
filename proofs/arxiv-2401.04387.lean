import OMAStatements.S_arxiv_2401_04387

open OMA.S_arxiv_2401_04387

namespace OMA.P_arxiv_2401_04387

lemma weight_nonneg (i : ℕ) : 0 ≤ weight i := by
  unfold weight
  positivity

lemma weight_telescope (i : ℕ) :
    weight i ≤ 1 / (1 + (i : ℝ)) - 1 / (2 + (i : ℝ)) := by
  have h₁ : 0 < 1 + (i : ℝ) := by positivity
  have h₂ : 0 < 2 + (i : ℝ) := by positivity
  have h : (i : ℝ) * (2 + (i : ℝ)) ≤ (1 + (i : ℝ)) ^ 3 := by
    have hp : 0 ≤ (i : ℝ) ^ 3 := by positivity
    have hs : 0 ≤ (i : ℝ) ^ 2 := by positivity
    have hi : 0 ≤ (i : ℝ) := by positivity
    nlinarith only [hp, hs, hi]
  calc
    weight i = ((i : ℝ) / (1 + (i : ℝ)) ^ 3) / (1 + (i : ℝ)) := by
      unfold weight
      field_simp
      <;> ring
    _ ≤ (1 / (2 + (i : ℝ))) / (1 + (i : ℝ)) := by
      apply div_le_div_of_nonneg_right _ h₁.le
      apply (div_le_div_iff₀ (pow_pos h₁ 3) h₂).2
      simpa using h
    _ = 1 / (1 + (i : ℝ)) - 1 / (2 + (i : ℝ)) := by
      field_simp
      <;> ring

lemma sum_weight (n : ℕ) :
    (∑ i ∈ Finset.range n, weight (i + 1)) ≤ 1 / 2 - 1 / (2 + (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := weight_telescope (n + 1)
    push_cast at h ⊢
    rw [show (1 : ℝ) + ((n : ℝ) + 1) = 2 + (n : ℝ) by ring] at h
    linarith only [ih, h]

lemma large_weight (i k : ℕ) (h : 1 + (k : ℝ) ≤ 2 * (1 + (i : ℝ))) :
    (1 + (k : ℝ)) ^ 3 * weight i ≤ 8 := by
  have h₁ : 0 < 1 + (i : ℝ) := by positivity
  have hp : (1 + (k : ℝ)) ^ 3 ≤ (2 * (1 + (i : ℝ))) ^ 3 := by
    gcongr
  have hi : (i : ℝ) ≤ 1 + (i : ℝ) := by linarith
  calc
    (1 + (k : ℝ)) ^ 3 * weight i ≤ (2 * (1 + (i : ℝ))) ^ 3 * weight i :=
      mul_le_mul_of_nonneg_right hp (weight_nonneg i)
    _ = 8 * ((i : ℝ) / (1 + (i : ℝ))) := by
      unfold weight
      field_simp
      <;> ring
    _ ≤ 8 := by
      have hu : (i : ℝ) / (1 + (i : ℝ)) ≤ 1 := (div_le_one h₁).2 hi
      linarith only [hu]

lemma convolution_term (k i : ℕ) (hi : i < k - 1) :
    (1 + (k : ℝ)) ^ 3 * (weight (i + 1) * weight (k - (i + 1))) ≤
      8 * (weight (i + 1) + weight (k - (i + 1))) := by
  have hn : i + 1 + (k - (i + 1)) = k := by omega
  have he : ((i + 1 : ℕ) : ℝ) + ((k - (i + 1) : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast hn
  let a := i + 1
  let b := k - (i + 1)
  change (a : ℝ) + (b : ℝ) = (k : ℝ) at he
  change (1 + (k : ℝ)) ^ 3 * (weight a * weight b) ≤ 8 * (weight a + weight b)
  by_cases hab : (a : ℝ) ≤ (b : ℝ)
  · have h := large_weight b k (by linarith only [he, hab])
    calc
      _ = ((1 + (k : ℝ)) ^ 3 * weight b) * weight a := by ring
      _ ≤ 8 * weight a := mul_le_mul_of_nonneg_right h (weight_nonneg a)
      _ ≤ _ := by linarith only [weight_nonneg b]
  · have h := large_weight a k (by linarith only [he, lt_of_not_ge hab])
    calc
      _ = ((1 + (k : ℝ)) ^ 3 * weight a) * weight b := by ring
      _ ≤ 8 * weight b := mul_le_mul_of_nonneg_right h (weight_nonneg b)
      _ ≤ _ := by linarith only [weight_nonneg a]

end OMA.P_arxiv_2401_04387

open OMA.P_arxiv_2401_04387

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04387.main := by
  refine ⟨24, by norm_num, ?_⟩
  intro k hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < (k : ℝ) - 1 := by linarith
  have hp : 0 < 1 + (k : ℝ) := by positivity
  have hr :
      (∑ i ∈ Finset.range (k - 1), weight (k - (i + 1))) =
        ∑ i ∈ Finset.range (k - 1), weight (i + 1) := by
    calc
      _ = ∑ i ∈ Finset.range (k - 1), weight ((k - 1 - 1 - i) + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hh := Finset.mem_range.mp hi
        congr 1
        omega
      _ = _ := Finset.sum_range_reflect (fun i => weight (i + 1)) (k - 1)
  let s := ∑ i ∈ Finset.range (k - 1), weight (i + 1) * weight (k - (i + 1))
  have hs : (1 + (k : ℝ)) ^ 3 * s ≤ 8 := by
    unfold s
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range (k - 1), 8 * (weight (i + 1) + weight (k - (i + 1))) :=
        Finset.sum_le_sum fun i hi => convolution_term k i (Finset.mem_range.mp hi)
      _ ≤ 8 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hr]
        have h := sum_weight (k - 1)
        have hn : 0 ≤ (1 : ℝ) / (2 + ((k - 1 : ℕ) : ℝ)) := by positivity
        linarith only [h, hn]
  change s / ((k : ℝ) - 1) ≤ 24 / (1 + (k : ℝ)) ^ 4
  apply (div_le_div_iff₀ hd (pow_pos hp 4)).2
  calc
    _ = ((1 + (k : ℝ)) ^ 3 * s) * (1 + (k : ℝ)) := by ring
    _ ≤ 8 * (1 + (k : ℝ)) := mul_le_mul_of_nonneg_right hs hp.le
    _ ≤ _ := by linarith only [hk']
