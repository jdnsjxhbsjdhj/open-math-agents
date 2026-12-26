import OMAReductions.R_oeis_a238695_R1
import Mathlib

/-!
# A decorrelation test for the decimal factorial product

Credit: @Zihanbubu. F. Reckless, https://oeis.org/A238695.
Use finite cyclic translations of the centered word indicators.
All starting positions are tested in the original digit stream.
Only the vector of indicators is rotated. Fixed, distinct multiples
of the word length separate the words away from the wraparound.
The arithmetic decorrelation hypothesis is open.
-/

namespace OMA.R_oeis_a238695_R1_H3_R1
open Filter Finset OMA.S_oeis_a238695
open scoped Topology

def H1 : Prop :=
  ∀ (f : ∀ N : ℕ, Fin (N+1) → ℝ) (d : ℕ), (∀ N i, |f N i| ≤ 1) →
    (∀ a b : ℕ, a ≠ b →
      Tendsto (fun N : ℕ => (∑ i : Fin (N+1),
        f N (i + Fin.ofNat (N+1) (a*d)) * f N (i + Fin.ofNat (N+1) (b*d))) /
          ((N+1 : ℕ) : ℝ)) atTop (𝓝 0)) →
    Tendsto (fun N : ℕ => (∑ i : Fin (N+1), f N i) / ((N+1 : ℕ) : ℝ)) atTop (𝓝 0)

def H2 : Prop :=
  ∀ c : ℝ,
    Tendsto (fun N : ℕ => ∏ k ∈ range N, (1 + 1 / (k.factorial : ℝ))) atTop (𝓝 c) →
    ∀ k : ℕ, 1 ≤ k → ∀ w : Fin k → ℕ, (∀ j, w j < 10) →
      let f (N : ℕ) (i : Fin (N+1)) :=
        (if ∀ j : Fin k, digit c (i.val + j.val) = w j then (1:ℝ) else 0) - 1/(10:ℝ)^k
      ∀ a b : ℕ, a ≠ b →
        Tendsto (fun N : ℕ => (∑ i : Fin (N+1),
          f N (i + Fin.ofNat (N+1) (a*k)) * f N (i + Fin.ofNat (N+1) (b*k))) /
            ((N+1 : ℕ) : ℝ)) atTop (𝓝 0)

theorem differencing : H1 := by
  intro f d hb hc
  let X (N a : ℕ) (i : Fin (N+1)) := f N (i + Fin.ofNat (N+1) (a*d))
  let E (N a b : ℕ) := if a = b then 0 else
    (∑ i : Fin (N+1), X N a i * X N b i) / ((N+1:ℕ) : ℝ)
  have van (a b : ℕ) : Tendsto (fun N => E N a b) atTop (𝓝 0) := by
    by_cases h : a = b
    · simp only [E, if_pos h]; exact tendsto_const_nhds
    · simp only [E, if_neg h]; exact hc a b h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (2/ε^2)
  have kp : 0 < (K:ℝ) := lt_trans (by positivity) hK
  have off := tendsto_finsetSum (range K) (fun a _ =>
    tendsto_finsetSum (range K) (fun b _ => van a b))
  simp only [sum_const_zero] at off
  filter_upwards [off.eventually (gt_mem_nhds kp)] with N hn
  let n : ℝ := ((N+1:ℕ) : ℝ)
  have np : 0 < n := by unfold n; positivity
  let Y (i : Fin (N+1)) := ∑ a ∈ range K, X N a i
  have row (a b : ℕ) : (∑ i, X N a i * X N b i) / n ≤
      (if a = b then (1:ℝ) else 0) + E N a b := by
    by_cases h : a = b
    · subst b
      simp only [E, if_true, add_zero]
      apply (div_le_one np).mpr
      calc
        _ ≤ ∑ _i : Fin (N+1), (1:ℝ) := by
          apply sum_le_sum
          intro i _
          have v : |X N a i| ≤ 1 := hb _ _
          nlinarith [sq_abs (X N a i), abs_nonneg (X N a i)]
        _ = n := by simp [n]
    · simp [E,h,n]
  have energy : (∑ i, Y i ^ 2) / n < 2 * K := by
    calc
      _ = ∑ a ∈ range K, ∑ b ∈ range K, (∑ i, X N a i * X N b i) / n := by
        simp only [Y, sq, sum_mul, mul_sum, ← sum_div]
        congr 1
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
        exact sum_congr rfl (fun b _ => sum_congr rfl (fun i _ => mul_comm _ _))
      _ ≤ ∑ a ∈ range K, ∑ b ∈ range K,
          ((if a = b then (1:ℝ) else 0) + E N a b) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => row a b
      _ < 2 * K := by
        simp only [sum_add_distrib]
        have first : (∑ a ∈ range K, ∑ b ∈ range K, if a = b then (1:ℝ) else 0) = K := by
          calc
            _ = ∑ _a ∈ range K, (1:ℝ) := sum_congr rfl (fun a ha => by simp [ha])
            _ = K := by simp
        rw [first]
        linarith
  have identity : (∑ i, Y i) = (K : ℝ) * ∑ i, f N i := by
    unfold Y
    rw [sum_comm]
    have shift (a : ℕ) : ∑ i, X N a i = ∑ i, f N i :=
      Equiv.sum_comp (Equiv.addRight (Fin.ofNat (N+1) (a*d))) (f N)
    simp [shift]
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := Y)
  rw [identity, card_univ, Fintype.card_fin] at cs
  have v : ((K:ℝ) * ((∑ i, f N i) / n))^2 < 2*K := by
    apply lt_of_le_of_lt _ energy
    rw [← mul_div_assoc, div_pow, sq n, div_le_div_iff₀ (by positivity) np]
    unfold n at *
    nlinarith only [mul_le_mul_of_nonneg_right cs np.le]
  rw [Real.dist_eq, sub_zero]
  change |(∑ i, f N i) / n| < ε
  have k' := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hK
  rw [mul_pow] at v
  have t := mul_lt_mul_of_pos_left k' kp
  have h : ((∑ i, f N i) / n)^2 < ε^2 :=
    by
      apply lt_of_mul_lt_mul_left _ (sq_nonneg (K:ℝ))
      nlinarith
  exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp (by rwa [sq_abs])

theorem main : H1 → H2 → OMA.R_oeis_a238695_R1.H3 := by
  intro diff h c hc k hk w hw
  let p := 1/(10:ℝ)^k
  let g (i : ℕ) := if ∀ j : Fin k, digit c (i + j.val) = w j then (1:ℝ) else 0
  let f (N : ℕ) (i : Fin (N+1)) := g i.val - p
  have bound (N : ℕ) (i : Fin (N+1)) : |f N i| ≤ 1 := by
    have hp : 0 ≤ p := by unfold p; positivity
    have hq : p ≤ 1 := by
      unfold p
      exact (div_le_one (by positivity : 0 < (10:ℝ)^k)).mpr (one_le_pow₀ (by norm_num))
    unfold f g
    split <;> rw [abs_le] <;> constructor <;> linarith
  have lim := (diff f k bound (h c hc k hk w hw)).add_const p
  rw [zero_add] at lim
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply lim.congr'
  filter_upwards with N
  have eq : (∑ i : Fin (N+1), f N i) =
      (∑ i ∈ range (N+1), g i) - ((N+1 : ℕ) : ℝ) * p := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [f, sum_sub_distrib]
  rw [eq]
  unfold g
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hp : ((N+1:ℕ) : ℝ) ≠ 0 := by positivity
  rw [sub_div, mul_div_cancel_left₀ _ hp, sub_add_cancel]

end OMA.R_oeis_a238695_R1_H3_R1
