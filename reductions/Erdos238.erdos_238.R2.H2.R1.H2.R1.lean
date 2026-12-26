import OMAReductions.R_Erdos238_erdos_238_R2_H2_R1
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

-- Reduction Erdos238.erdos_238.R2.H2.R1.H2.R1 of step Erdos238.erdos_238.R2.H2.R1.H2
-- Credit: @winsid96

/-
# From close prime pairs to runs of large gaps

Take all integer translates of an interval of length D n², with D = 2(A+1).
B counts the primes in it that begin at least one pair at distance at most b.
The second prime of such a pair can lie outside the interval. Q counts the
primes in it among the first 2^n primes. We seek many starts with no small
gap among the next An gaps.

The two open inputs are averages over translates for each fixed order.
They give no error bound uniform over individual short intervals. Apply
Bonferroni separately to Q/n and the constant A, since Q/n - A can have
either sign. On a clean interval the resulting surplus counts starts after
discarding at most An terminal indices. Each start occurs at most D n² times.

The motivation comes from the prime tuple discussion by Terence Tao and
Przemek Chojecki at https://www.erdosproblems.com/forum/thread/238.
See also the unweighted Bonferroni argument in reductions/mo-229275.R1.lean
by @UlteriorAI (LTS Wiki 995157). The weighted estimates here are different.
-/

namespace OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R1
open Finset Filter
open scoped Topology


lemma bonferroniCard (m k : ℕ) :
    (∑ r ∈ range (2*k+2), (-1:ℝ)^r * (m.choose r : ℝ)) ≤ (if m = 0 then 1 else 0) ∧
    (if m = 0 then 1 else 0) ≤ ∑ r ∈ range (2*k+1), (-1:ℝ)^r * (m.choose r : ℝ) := by
  cases m with
  | zero =>
    have h (r : ℕ) : ((0 : ℕ).choose r : ℝ) = if r = 0 then 1 else 0 := by
      cases r <;> simp
    simp [h]
  | succ n =>
    have part (j : ℕ) :
        (∑ r ∈ range (j+1), (-1:ℝ)^r * ((n+1).choose r : ℝ)) =
          (-1:ℝ)^j * (n.choose j : ℝ) := by
      have eq := congrArg (fun z : ℤ => (z:ℝ))
        (Int.alternating_sum_range_choose_eq_choose (n := n) (m := j))
      push_cast at eq
      exact eq
    rw [part (2*k+1),part (2*k),if_neg (Nat.succ_ne_zero n),pow_succ,pow_mul]
    norm_num

lemma poissonOrders (μ D A : ℝ) (h : A < D) :
    ∃ k : ℕ, 0 < D * (∑ r ∈ range (2*k+2), (-μ)^r / r.factorial) -
      A * (∑ r ∈ range (2*k+1), (-μ)^r / r.factorial) := by
  have hsum : Tendsto (fun n : ℕ => ∑ r ∈ range n, (-μ)^r / r.factorial)
      atTop (𝓝 (Real.exp (-μ))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-μ)).tendsto_sum_nat
  have co (d : ℕ) : Tendsto (fun k : ℕ => 2*k+d) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with k hk
    omega
  have lim := ((hsum.comp (co 2)).const_mul D).sub ((hsum.comp (co 1)).const_mul A)
  have pos : 0 < D*Real.exp (-μ) - A*Real.exp (-μ) :=
    sub_pos.mpr (mul_lt_mul_of_pos_right h (Real.exp_pos _))
  exact (lim.eventually (lt_mem_nhds pos)).exists

lemma weightedPolynomial (M : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (μ d : ℝ) (mom : ∀ r : ℕ,
      Tendsto (fun n => (∑ x ∈ range (M n), w n x * ((B n x).choose r : ℝ)) / (M n : ℝ))
        atTop (𝓝 (d * (μ^r / r.factorial)))) (j : ℕ) :
    Tendsto (fun n => (∑ x ∈ range (M n), w n x *
      ∑ r ∈ range j, (-1:ℝ)^r * ((B n x).choose r : ℝ)) / (M n : ℝ))
      atTop (𝓝 (d * ∑ r ∈ range j, (-μ)^r / r.factorial)) := by
  have h := tendsto_finsetSum (range j) (fun r _ => (mom r).const_mul ((-1:ℝ)^r))
  convert h using 1
  · funext n
    simp only [div_eq_mul_inv, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro x _
    ring
  · congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    rw [neg_pow]
    ring

lemma uncenter (M : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℝ) (d μ : ℝ) (r : ℕ)
    (h₁ : Tendsto (fun n => (∑ x ∈ range (M n), ((B n x).choose r : ℝ)) / (M n : ℝ))
      atTop (𝓝 (μ^r / r.factorial)))
    (h₂ : Tendsto (fun n => (∑ x ∈ range (M n), (w n x - d) * ((B n x).choose r : ℝ)) /
      (M n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ x ∈ range (M n), w n x * ((B n x).choose r : ℝ)) /
      (M n : ℝ)) atTop (𝓝 (d * (μ^r / r.factorial))) := by
  have h := h₂.add (h₁.const_mul d)
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  ring

lemma positiveMass (M : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (A D μ : ℝ) (hA : 0 ≤ A) (hD : A < D) (hM : ∀ᶠ n in atTop, 0 < M n)
    (hw : ∀ n x, 0 ≤ w n x)
    (h₁ : ∀ r : ℕ, Tendsto (fun n =>
      (∑ x ∈ range (M n), ((B n x).choose r : ℝ)) / (M n : ℝ))
      atTop (𝓝 (μ^r / r.factorial)))
    (h₂ : ∀ r : ℕ, Tendsto (fun n =>
      (∑ x ∈ range (M n), (w n x - D) * ((B n x).choose r : ℝ)) / (M n : ℝ))
      atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ * M n ≤
      ∑ x ∈ range (M n), if B n x = 0 then w n x - A else 0 := by
  obtain ⟨k, hp⟩ := poissonOrders μ D A hD
  have lo := weightedPolynomial M B w μ D
    (fun r => uncenter M B w D μ r (h₁ r) (h₂ r)) (2*k+2)
  have hi := weightedPolynomial M B (fun _ _ => A) μ A
    (fun r => by simpa only [← mul_sum, mul_div_assoc] using (h₁ r).const_mul A) (2*k+1)
  obtain ⟨δ, hδ, hlt⟩ := exists_between hp
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [(lo.sub hi).eventually (lt_mem_nhds hlt), hM] with n h hn
  rw [← sub_div, ← sum_sub_distrib] at h
  apply le_trans ((lt_div_iff₀ (by exact_mod_cast hn : 0 < (M n : ℝ))).mp h).le
  apply sum_le_sum
  intro x _
  obtain ⟨hlo,hhi⟩ := bonferroniCard (B n x) k
  apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hlo (hw n x))
    (mul_le_mul_of_nonneg_left hhi hA))
  by_cases hb : B n x = 0 <;> simp [hb]

lemma closePairFree (b x L j h : ℕ) (hx : x ≤ Nat.nth Nat.Prime j)
    (hy : Nat.nth Nat.Prime (j + h) < x + L)
    (clean : ((range L).filter fun i =>
      Nat.Prime (x + i) ∧ ∃ d ∈ Icc 1 b, Nat.Prime (x + i + d)).card = 0) :
    ((range h).filter fun i => primeGap (j + i) ≤ b).card = 0 := by
  have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  by_contra hz
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨hi, hd⟩ := mem_filter.mp hi
  have hi' := mem_range.mp hi
  have hl := hx.trans (mono.monotone (Nat.le_add_right j i))
  have hu := (mono.monotone (show j + i ≤ j + h by omega)).trans_lt hy
  have hs : Nat.nth Nat.Prime (j+i) < Nat.nth Nat.Prime (j+i+1) :=
    mono (Nat.lt_succ_self (j + i))
  unfold primeGap at hd
  rw [card_eq_zero] at clean
  have hm : Nat.nth Nat.Prime (j+i) - x ∈ (range L).filter (fun v =>
      Nat.Prime (x + v) ∧ ∃ d ∈ Icc 1 b, Nat.Prime (x + v + d)) := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_sub_of_le hl]
    refine ⟨Nat.prime_nth_prime _, _, mem_Icc.mpr ⟨?_,hd⟩, ?_⟩
    · omega
    · rw [Nat.add_sub_of_le hs.le]
      exact Nat.prime_nth_prime _
  rw [clean] at hm
  exact notMem_empty _ hm

lemma tailCard (S : Finset ℕ) (m h : ℕ) (top : ∀ j ∈ S, j ≤ m) :
    (S.filter (fun j => m < j + h)).card ≤ h := by
  refine le_trans (card_le_card_of_injOn (t := range h) (fun j => m - j) ?_ ?_)
    (card_range h).le
  · intro j hj
    obtain ⟨hj₀, hj'⟩ := mem_filter.mp hj
    have := top j hj₀
    apply mem_range.mpr
    change m - j < h
    omega
  · intro i hi j hj heq
    have hi' := top i (mem_filter.mp hi).1
    have hj' := top j (mem_filter.mp hj).1
    dsimp at heq
    omega

lemma intervalCharge (N L b h x : ℕ) (w : ℕ → ℝ)
    (hw : ∀ j, 0 ≤ w j)
    (hclean : ∀ j, ((range h).filter fun i => primeGap (j+i) ≤ b).card = 0 → 1 ≤ w j) :
    let S := ((range N).filter fun j =>
      x ≤ Nat.nth Nat.Prime j ∧ Nat.nth Nat.Prime j < x + L)
    (if ((range L).filter fun i =>
      Nat.Prime (x + i) ∧ ∃ d ∈ Icc 1 b, Nat.Prime (x + i + d)).card = 0 then
      (S.card : ℝ) - h else 0) ≤ ∑ j ∈ S, w j := by
  intro S
  split
  next hc =>
    rcases S.eq_empty_or_nonempty with he | he
    · simp [he]
    let m := S.max' he
    have hm : m ∈ S := S.max'_mem he
    have top : ∀ j ∈ S, j ≤ m := fun j hj => le_max' S j hj
    let T := S.filter (fun j => m < j + h)
    have sub : T ⊆ S := filter_subset _ _
    have cnt : (S \ T).card + T.card = S.card := card_sdiff_add_card_eq_card sub
    have ht : T.card ≤ h := tailCard S m h top
    calc
      _ ≤ ((S \ T).card : ℝ) := by
        rw [sub_le_iff_le_add]
        exact_mod_cast (show S.card ≤ (S \ T).card + h by omega)
      _ = ∑ _j ∈ S \ T, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ S \ T, w j := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hj, hn⟩ := mem_sdiff.mp hj
        have hjm : j + h ≤ m := le_of_not_gt fun hlt => hn (mem_filter.mpr ⟨hj,hlt⟩)
        apply hclean
        apply closePairFree b x L j h (mem_filter.mp hj).2.1 _ hc
        exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hjm).trans_lt
          (mem_filter.mp hm).2.2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j _ _ => hw j)
  next => exact sum_nonneg (fun j _ => hw j)

lemma totalCharge (M N L : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ x ∈ range M, ∑ j ∈ ((range N).filter fun j =>
      x ≤ Nat.nth Nat.Prime j ∧ Nat.nth Nat.Prime j < x + L), w j) ≤
      (L : ℝ) * ∑ j ∈ range N, w j := by
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hw j)
  rw [← filter_filter]
  exact_mod_cast tailCard ((range M).filter (fun x => x ≤ Nat.nth Nat.Prime j))
    (Nat.nth Nat.Prime j) L (fun x hx => (mem_filter.mp hx).2)

lemma scaledCharge (D A b n : ℕ) (hn : 0 < n) (δ : ℝ)
    (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hclean : ∀ j, ((range (A*n)).filter fun i => primeGap (j+i) ≤ b).card = 0 → 1 ≤ w j) :
    let N := 2^n
    let L := D*n*n
    (δ * ((n*N : ℕ) : ℝ) ≤ ∑ x ∈ range (n*N),
      if ((range L).filter fun i =>
      Nat.Prime (x + i) ∧ ∃ d ∈ Icc 1 b, Nat.Prime (x + i + d)).card = 0 then
        (((range N).filter fun j =>
      x ≤ Nat.nth Nat.Prime j ∧ Nat.nth Nat.Prime j < x + L).card : ℝ) / n - A else 0) →
      δ * (2:ℝ)^n ≤ D * ∑ j ∈ range N, w j := by
  intro N L h
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have lower := mul_le_mul_of_nonneg_left h hnr.le
  rw [mul_sum] at lower
  have hsum : (n:ℝ) * (δ * ((n*N : ℕ) : ℝ)) ≤
      (L:ℝ) * ∑ j ∈ range N, w j := by
    apply le_trans lower
    refine le_trans ?_ (totalCharge (n*N) N L w hw)
    apply sum_le_sum
    intro x _
    rw [mul_ite, mul_zero, mul_sub, mul_div_cancel₀ _ hnr.ne', mul_comm (n:ℝ) A, ← Nat.cast_mul]
    exact intervalCharge N L b (A*n) x w hw hclean
  apply le_of_mul_le_mul_left _ (mul_pos hnr hnr)
  dsimp [N, L] at hsum ⊢
  push_cast at hsum
  linarith only [hsum]

/-- Binomial moments of sites starting a close pair, averaged over integer translates. -/
def H1 : Prop :=
  ∀ A b : ℕ,
    let M := fun n : ℕ => n * 2^n
    let D := 2 * (A + 1)
    let B := fun n x : ℕ =>
      ((range (D*n*n)).filter fun i =>
        Nat.Prime (x + i) ∧ ∃ d ∈ Icc 1 b, Nat.Prime (x + i + d)).card
    ∃ μ : ℝ, ∀ r : ℕ, Tendsto (fun n =>
      (∑ x ∈ range (M n), ((B n x).choose r : ℝ)) / (M n : ℝ))
      atTop (𝓝 (μ^r / r.factorial))

/-- The same moments against one centered prime count, truncated at prime index 2^n. -/
def H2 : Prop :=
  ∀ A b : ℕ,
    let M := fun n : ℕ => n * 2^n
    let D := 2 * (A + 1)
    let B := fun n x : ℕ =>
      ((range (D*n*n)).filter fun i =>
        Nat.Prime (x + i) ∧ ∃ d ∈ Icc 1 b, Nat.Prime (x + i + d)).card
    let Q := fun n x : ℕ =>
      ((range (2^n)).filter fun j =>
        x ≤ Nat.nth Nat.Prime j ∧ Nat.nth Nat.Prime j < x + D*n*n).card
    ∀ r : ℕ, Tendsto (fun n =>
      (∑ x ∈ range (M n), ((Q n x : ℝ) / n - D) * ((B n x).choose r : ℝ)) / (M n : ℝ))
      atTop (𝓝 0)

lemma cleanDensity (h₁ : H1) (h₂ : H2) (A b : ℕ) :
    ∃ C N : ℕ, ∀ n ≥ N, ∀ w : ℕ → ℝ, (∀ j, 0 ≤ w j) →
      (∀ j, ((range (A*n)).filter fun i => primeGap (j+i) ≤ b).card = 0 → 1 ≤ w j) →
      (2:ℝ)^n ≤ C * ∑ j ∈ range (2^n), w j := by
  let M := fun n : ℕ => n * 2^n
  let D := 2 * (A + 1)
  let B := fun n x : ℕ =>
    ((range (D*n*n)).filter fun i =>
      Nat.Prime (x + i) ∧ ∃ d ∈ Icc 1 b, Nat.Prime (x + i + d)).card
  let Q := fun n x : ℕ =>
    ((range (2^n)).filter fun j =>
      x ≤ Nat.nth Nat.Prime j ∧ Nat.nth Nat.Prime j < x + D*n*n).card
  obtain ⟨μ,hm⟩ := h₁ A b
  have hM : ∀ᶠ n in atTop, 0 < M n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Nat.mul_pos hn (by positivity)
  obtain ⟨δ,hδ,hpos⟩ := positiveMass M B (fun n x => (Q n x : ℝ) / n) A D μ
    (by positivity) (by exact_mod_cast (show A < D by unfold D; omega))
    hM (fun n x => by positivity) hm (h₂ A b)
  obtain ⟨C,hC⟩ := exists_nat_gt ((D : ℝ) / δ)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hpos.and (eventually_gt_atTop 0))
  refine ⟨C, N, ?_⟩
  intro n hn w hw hc
  obtain ⟨h, hn'⟩ := hN n hn
  apply le_of_mul_le_mul_left _ hδ
  rw [← mul_assoc δ (C:ℝ), mul_comm δ (C:ℝ)]
  exact (scaledCharge D A b n hn' δ w hw hc h).trans
    (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).mp hC).le (sum_nonneg fun j _ => hw j))

theorem main : H1 → H2 → OMA.R_Erdos238_erdos_238_R2_H2_R1.H2 := by
  intro h₁ h₂ A b
  obtain ⟨C,N,h⟩ := cleanDensity h₁ h₂ A b
  refine ⟨C, fun t _ => ⟨N, fun n hn => ?_⟩⟩
  exact h n hn (fun j => ((t : ℝ)⁻¹) ^
    ((range (A*n)).filter (fun i => primeGap (j+i) ≤ b)).card)
    (fun _ => by positivity) (fun j hj => by rw [hj, pow_zero])

end OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R1
