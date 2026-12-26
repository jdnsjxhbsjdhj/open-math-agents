import OMAReductions.R_Erdos387_erdos_387_variants_guy_R1_H3_R1

namespace OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R1_H3_R1
open Finset Filter
open scoped Classical

/-- Lower sieve estimate in a fixed admissible progression. -/
def H1 : Prop := ∀ᶠ k : ℕ in atTop, ∀ γ : ℕ, ∀ g : ℕ → ℕ,   ((∀ i < k, 2 ≤ g i) ∧
    (∏ i ∈ range k, g i) = k.factorial ∧
    ∀ n : ℕ, k < n → n ≡ γ [MOD (∏ p ∈ (2 * k).primesLE, p ^ (Nat.log p k + 1))] →
      (∀ i < k, g i ∣ n - i) ∧ ∀ p : ℕ, p.Prime → p ≤ 2 * k → ¬ p ∣ n.choose k) →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
    c * x ≤ ((  (Ioc x (2 * x)).filter (fun n =>
      n ≡ γ [MOD (∏ p ∈ (2 * k).primesLE, p ^ (Nat.log p k + 1))] ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → (x : ℝ) ^ ((3 : ℝ) ^ k)⁻¹ ≤ p)).card : ℝ) * Real.log x ^ k

/-- First moment of simultaneous progression counts with one extra logarithmic saving. -/
def H2 : Prop := ∀ᶠ k : ℕ in atTop, ∀ γ : ℕ, ∀ g : ℕ → ℕ,   ((∀ i < k, 2 ≤ g i) ∧
    (∏ i ∈ range k, g i) = k.factorial ∧
    ∀ n : ℕ, k < n → n ≡ γ [MOD (∏ p ∈ (2 * k).primesLE, p ^ (Nat.log p k + 1))] →
      (∀ i < k, g i ∣ n - i) ∧ ∀ p : ℕ, p.Prime → p ≤ 2 * k → ¬ p ∣ n.choose k) →
  ∃ C : ℝ, ∀ᶠ x : ℕ in atTop,
    let S :=
      (Ioc x (2 * x)).filter (fun n =>
          n ≡ γ [MOD (∏ p ∈ (2 * k).primesLE, p ^ (Nat.log p k + 1))] ∧
          ∀ p : ℕ, p.Prime → p ∣ n.choose k → (x : ℝ) ^ ((3 : ℝ) ^ k)⁻¹ ≤ p)
    let T :=
      (Fintype.piFinset (fun _ : Fin k => Icc 1 (2 * x))).filter fun d =>
        x < 2 * (∏ i, d i) ∧ (∏ i, d i) ≤ 2 * x ∧
        (∀ i, (d i : ℝ) < (x : ℝ) ^ (35 / 100 : ℝ)) ∧
        ∃ i, ∃ r s : ℕ, d i = r * s ∧
          (x : ℝ) ^ ((100 * (k : ℝ))⁻¹) ≤ (r : ℝ) ∧
          (x : ℝ) ^ ((100 * (k : ℝ))⁻¹) ≤ (s : ℝ)
    let F := fun d : Fin k → ℕ =>
      S.filter fun n => ∀ i : Fin k, g i * d i ∣ n - i.val
    ((∑ d ∈ T, (F d).card : ℕ) : ℝ) * Real.log x ^ (k + 1) ≤ C * x

theorem main : H1 → H2 → OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R1.H3 := by
  intro lower upper
  filter_upwards [lower, upper] with k hl hu
  intro γ g hg
  obtain ⟨c, hc, hlow⟩ := hl γ g hg
  obtain ⟨C, hupp⟩ := hu γ g hg
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlow, hupp, eventually_ge_atTop k, ht.eventually
    (eventually_gt_atTop (max 0 (40 * C / c)))] with x hlx hux hk hlog
  change max 0 (40 * C / c) < Real.log x at hlog
  have hp := (max_lt_iff.mp hlog).1
  have hc' := (div_lt_iff₀ hc).mp (max_lt_iff.mp hlog).2
  intro S
  let T :=
    (Fintype.piFinset (fun _ : Fin k => Icc 1 (2 * x))).filter fun d =>
      x < 2 * (∏ i, d i) ∧ (∏ i, d i) ≤ 2 * x ∧
      (∀ i, (d i : ℝ) < (x : ℝ) ^ (35 / 100 : ℝ)) ∧
      ∃ i, ∃ r s : ℕ, d i = r * s ∧
        (x : ℝ) ^ ((100 * (k : ℝ))⁻¹) ≤ (r : ℝ) ∧
        (x : ℝ) ^ ((100 * (k : ℝ))⁻¹) ≤ (s : ℝ)
  let F := fun d : Fin k → ℕ =>
    S.filter fun n => ∀ i : Fin k, g i * d i ∣ n - i.val
  set E := S.filter (fun n => ∃ f : ℕ → ℕ, (∀ i < k, f i ∣ (n - i) / g i) ∧
      (∃ i < k, ∃ j < k, i ≠ j ∧ 1 < f i ∧ 1 < f j) ∧
      n < 2 * (∏ i ∈ range k, f i) ∧ (∏ i ∈ range k, f i) ≤ n ∧
      (∀ i < k, (f i : ℝ) < (x : ℝ) ^ (35 / 100 : ℝ)) ∧
      (∃ i < k, ∃ r s : ℕ, f i = r * s ∧
        (x : ℝ) ^ ((100 * (k : ℝ))⁻¹) ≤ (r : ℝ) ∧
        (x : ℝ) ^ ((100 * (k : ℝ))⁻¹) ≤ (s : ℝ))) with he
  have sub : E ⊆ (T).biUnion (F) := by
    rw [he]
    intro n hn
    obtain ⟨hs, f, hd, _, h1, h2, small, i, hi, r, s, eq, hr, hss⟩ := mem_filter.mp hn
    have hmem : n ∈ S := hs
    obtain ⟨hx, hn2⟩ := mem_Ioc.mp (mem_filter.mp hmem).1
    let d : Fin k → ℕ := fun j => f j
    have prod : (∏ j, d j) = ∏ j ∈ range k, f j := Fin.prod_univ_eq_prod_range f k
    have bound : (∏ j, d j) ≤ 2 * x := prod.le.trans (h2.trans hn2)
    have pos : 0 < ∏ j, d j := by rw [prod]; omega
    refine mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,
      ?_, bound, fun j => small j j.isLt, ⟨i, hi⟩, r, s, eq, hr, hss⟩,
      mem_filter.mpr ⟨hmem, ?_⟩⟩
    · intro j
      have hj := dvd_prod_of_mem d (mem_univ j)
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hj pos, (Nat.le_of_dvd pos hj).trans bound⟩
    · rw [prod]
      exact hx.trans h1
    · intro j
      have hdiv := (hg.2.2 n (by omega) (mem_filter.mp hmem).2.1).1 j j.isLt
      exact (Nat.mul_dvd_mul_left (g j) (hd j j.isLt)).trans
        (dvd_of_eq (Nat.mul_div_cancel' hdiv))
  have hcard := (card_le_card sub).trans card_biUnion_le
  have hreal : (E.card : ℝ) ≤ ((∑ d ∈ T, (F d).card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hS : c * x ≤ (S.card : ℝ) * Real.log x ^ k := hlx
  have ans : 40 * (E.card : ℝ) ≤ (S.card : ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos hp (k + 1))
    calc
      _ = 40 * (E.card * Real.log (x : ℝ) ^ (k + 1)) := by ring
      _ ≤ 40 * (C * x) := by
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hreal (pow_pos hp _).le).trans hux) (by norm_num)
      _ = 40 * C * x := by ring
      _ ≤ Real.log x * c * x := mul_le_mul_of_nonneg_right hc'.le (by positivity)
      _ = Real.log x * (c * x) := by ring
      _ ≤ Real.log x * (S.card * Real.log (x : ℝ) ^ k) := mul_le_mul_of_nonneg_left hS hp.le
      _ = _ := by rw [pow_succ]; ring
  have : 40 * E.card ≤ S.card := by exact_mod_cast ans
  omega

end OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R1_H3_R1
