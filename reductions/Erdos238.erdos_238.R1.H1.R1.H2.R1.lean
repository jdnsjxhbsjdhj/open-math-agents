import OMAReductions.R_Erdos238_erdos_238_R1_H1_R1

/-!
Count close prime pairs once in a common dyadic interval. Summing their
cumulative counts over the gap cutoff accounts for the possible translations
of each pair. A uniform additive error allows small cutoffs to be irregular.
-/

open Finset Filter
namespace OMA.R_Erdos238_erdos_238_R1_H1_R1_H2_R1

/-- Cumulative positive-gap estimate with error measured at the full scale. -/
def H1 : Prop := ∀ A > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
  let N := ⌊x⌋₊
  let T := ⌊A * (Real.log x)^2⌋₊
  ∀ k ≤ T, (((((Ico (N / 2) N) ×ˢ (Ico (N / 2) N)).filter fun pq =>
        pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧ pq.2 ≤ pq.1 + k)).card : ℝ) ≤
    (k + δ * (T + 1 : ℝ)) * ((Ico (N / 2) N).card / (Real.log x)^2 : ℝ)

/-- Elementary normalization using T = o(N) and T + 1 ∼ A log² x. -/
def H2 : Prop := ∀ A > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
  let N := ⌊x⌋₊
  let T := ⌊A * (Real.log x)^2⌋₊
  (1 + η / 2) * (T + 1 : ℝ)^2 * ((Ico (N / 2) N).card / (Real.log x)^2 : ℝ) <
    (1 + η) * (A * Real.log x)^2 * (Ico (N / 2) (N - T)).card

lemma translations (N T : ℕ) :
    (∑ ab ∈ (range (T + 1)).offDiag,
      ((Ico (N / 2) (N - T)).filter fun u =>
        (u + ab.1).Prime ∧ (u + ab.2).Prime).card) ≤
      2 * ∑ k ∈ range (T + 1), ((((Ico (N / 2) N) ×ˢ (Ico (N / 2) N)).filter fun pq =>
        pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧ pq.2 ≤ pq.1 + k)).card := by
  let F (ab : ℕ × ℕ) := (Ico (N / 2) (N - T)).filter fun u =>
    (u + ab.1).Prime ∧ (u + ab.2).Prime
  let enc (z : (ab : ℕ × ℕ) × ℕ) : Bool × ((k : ℕ) × (ℕ × ℕ)) :=
    if z.1.1 < z.1.2 then (true, ⟨T - z.1.1, z.2 + z.1.1, z.2 + z.1.2⟩)
    else (false, ⟨T - z.1.2, z.2 + z.1.2, z.2 + z.1.1⟩)
  suffices h : (((range (T+1)).offDiag).sigma F).card ≤
      ((univ : Finset Bool) ×ˢ ((range (T+1)).sigma (fun k => ((Ico (N / 2) N) ×ˢ (Ico (N / 2) N)).filter fun pq =>
        pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧ pq.2 ≤ pq.1 + k))).card by
    simpa [card_sigma, card_product, F] using h
  apply card_le_card_of_injOn enc
  · rintro ⟨⟨a,b⟩,u⟩ hz
    simp only [Set.mem_setOf_eq, mem_coe, mem_sigma, mem_offDiag, mem_range, F,
      mem_filter, mem_Ico] at hz
    rcases hz with ⟨⟨ha,hb,hab⟩,⟨hl,hr⟩,hp,hq⟩
    simp only [enc, mem_coe]
    split <;> simp only [mem_product, mem_univ, mem_sigma, mem_range,
      mem_filter, mem_Ico, hp, hq, true_and] <;> omega
  · rintro ⟨⟨a,b⟩,u⟩ hz ⟨⟨c,d⟩,v⟩ hw he
    simp only [mem_coe, mem_sigma, mem_offDiag, mem_range] at hz hw
    simp only [enc] at he
    split at he <;> split at he <;> simp_all only [Prod.mk.injEq, Sigma.mk.injEq,
      heq_eq_eq, Bool.false_eq_true, Bool.true_eq_false, false_and] <;> omega

theorem main : H1 → H2 → OMA.R_Erdos238_erdos_238_R1_H1_R1.H2 := by
  intro h1 h2 A hA η hη
  filter_upwards [h1 A hA (η / 4) (by positivity), h2 A hA η hη] with x hx hy
  let N := ⌊x⌋₊
  let T := ⌊A * (Real.log x)^2⌋₊
  let D : ℝ := (Ico (N / 2) N).card / (Real.log x)^2
  have ht := Nat.cast_le (α := ℝ) |>.mpr (translations N T)
  push_cast at ht
  rw [← Nat.cast_sum] at ht
  refine lt_of_le_of_lt (ht.trans ?_) hy
  have hs : (∑ k ∈ range (T+1), (k : ℝ)) * 2 = (T + 1 : ℝ) * T := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ k ∈ range (T+1), k) * 2 = (T+1)*T by
      rw [sum_range_id_mul_two, Nat.add_sub_cancel])
  calc
    _ ≤ 2 * ∑ k ∈ range (T+1), ((k : ℝ) + η / 4 * (T + 1 : ℝ)) * D :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => hx k (Nat.le_of_lt_succ (mem_range.mp hk))) (by norm_num)
    _ = ((T + 1 : ℝ) * T + η / 2 * (T + 1 : ℝ)^2) * D := by
      rw [← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      push_cast
      linear_combination D * hs
    _ ≤ (1 + η / 2) * (T + 1 : ℝ)^2 * D := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [D]; positivity)
      nlinarith [(Nat.cast_nonneg (α := ℝ) T)]

end OMA.R_Erdos238_erdos_238_R1_H1_R1_H2_R1
