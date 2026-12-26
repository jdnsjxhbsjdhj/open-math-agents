import OMAReductions.R_Erdos145_erdos_145_R1
import Mathlib

/-! The open tail alpha >= 11/3. The density of each fixed squarefree gap
determines all truncated moments, and a bounded moment of a higher order
controls the discarded long gaps uniformly as the cutoff grows. -/
-- Credit: @bigdegenenergy (adapted from the merged lt_eleven_thirds R1 reduction by @marcusbuffett)
namespace OMA.R_Erdos145_erdos_145_R1_H2_R1
open Filter Finset Erdos145
open scoped Topology BigOperators

/-- The frequency per unit length of any fixed gap between consecutive squarefree integers exists. -/
def H1 : Prop := ∀ k : ℕ, ∃ d : ℝ,
  Tendsto (fun x : ℝ => 1/x * ((A x).filter fun n => s (n+1) - s n = k).card) atTop (𝓝 d)

/-- Bounded squarefree-gap moments of every order at or beyond 11/3 (open). -/
def H2 : Prop := ∀ q : ℝ, 11/3 ≤ q → ∃ B : ℝ, ∀ᶠ x : ℝ in atTop,
  (1/x) * (∑ n ∈ A x, ((s (n+1) - s n : ℕ) : ℝ)^q) ≤ B

private lemma truncated (D : Finset ℕ) (g : ℕ → ℕ) (a : ℝ) (K : ℕ) :
    (∑ k ∈ range K, ((D.filter fun n => g n=k).card : ℝ) * (k:ℝ)^a) =
    ∑ n ∈ D.filter (fun n => g n < K), (g n:ℝ)^a := by
  calc
    _ = ∑ k ∈ range K, ∑ n ∈ D.filter (fun n => g n=k), (g n:ℝ)^a := by
      apply sum_congr rfl
      intro k _
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro n hn
      rw [(mem_filter.mp hn).2]
    _ = _ := by simpa only [mem_range] using sum_fiberwise_eq_sum_filter D (range K) g (fun n => (g n:ℝ)^a)

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R1.H2 := by
  classical
  intro freq bounded a ha
  let g (n : ℕ) := s (n+1) - s n
  have hg (n : ℕ) : ((g n : ℕ) : ℝ) = (s (n+1) : ℝ) - s n :=
    Nat.cast_sub ((Nat.nth_strictMono Nat.squarefree_infinite).monotone (Nat.le_succ n))
  let f (x : ℝ) := (1/x) * ∑ n ∈ A x, (g n:ℝ)^a
  suffices h : ∃ β, Tendsto f atTop (𝓝 β) by simpa only [f,hg] using h
  let q := a + 1
  have aq : a < q := by dsimp [q]; linarith
  obtain ⟨B,hB⟩ := bounded q (by dsimp [q]; linarith)
  choose d hd using freq
  let T (K : ℕ) (x : ℝ) := ∑ k ∈ range K, (1/x * ((A x).filter fun n => g n=k).card) * (k:ℝ)^a
  have tend (K : ℕ) : Tendsto (T K) atTop (𝓝 (∑ k ∈ range K,d k*(k:ℝ)^a)) :=
    tendsto_finsetSum _ (fun k _ => (hd k).mul_const _)
  have terr (K : ℕ) (hK : 0 < K) : ∀ᶠ x : ℝ in atTop,
      |f x - T K x| ≤ B * (K:ℝ)^(a-q) := by
    filter_upwards [hB,eventually_gt_atTop (0:ℝ)] with x hb hx
    have te : T K x = (1/x) * ∑ n ∈ (A x).filter (fun n => g n < K), (g n:ℝ)^a := by
      unfold T
      rw [← truncated (A x) g a K,mul_sum]
      exact sum_congr rfl (fun k _ => by ring)
    let D := (A x).filter (fun n => ¬ g n < K)
    have split := sum_filter_add_sum_filter_not (A x) (fun n => g n < K) (fun n => (g n:ℝ)^a)
    have diff : f x - T K x = (1/x) * ∑ n ∈ D, (g n:ℝ)^a := by
      rw [te]
      unfold f
      dsimp [D]
      rw [← split,mul_add]
      ring
    rw [diff, abs_of_nonneg (by positivity)]
    have hKr : (0:ℝ) < K := by exact_mod_cast hK
    have sumBound : ∑ n ∈ D, (g n:ℝ)^a ≤ (∑ n ∈ A x, (g n:ℝ)^q) * (K:ℝ)^(a-q) := by
      rw [sum_mul]
      apply (sum_le_sum (g := fun n => (g n:ℝ)^q*(K:ℝ)^(a-q)) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
      intro n hn
      have h : (K:ℝ) ≤ g n := by exact_mod_cast (le_of_not_gt (mem_filter.mp hn).2 : K ≤ g n)
      have pos := hKr.trans_le h
      calc
        (g n:ℝ)^a = (g n:ℝ)^q * (g n:ℝ)^(a-q) := by rw [← Real.rpow_add pos]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hKr h (by linarith)) (by positivity)
    change 1/x * (∑ n ∈ A x, (g n:ℝ)^q) ≤ B at hb
    calc
      _ ≤ (1/x) * ((∑ n ∈ A x, (g n:ℝ)^q) * (K:ℝ)^(a-q)) :=
        mul_le_mul_of_nonneg_left sumBound (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb (by positivity)
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have lim : Tendsto (fun K : ℕ => B*(K:ℝ)^(a-q)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_const_nhds (x := B)).mul
      ((tendsto_rpow_neg_atTop (by linarith : 0 < q-a)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨K,hK,hsmall⟩ := ((eventually_gt_atTop 0).and (lim.eventually_lt_const (by linarith : 0 < ε/4))).exists
  have cauch := Metric.cauchySeq_iff.mp (tend K).cauchySeq (ε/4) (by linarith)
  obtain ⟨N,hN⟩ := cauch
  obtain ⟨M,hM⟩ := eventually_atTop.mp (terr K hK)
  refine ⟨max N M,?_⟩
  intro x hx y hy
  have ht := hN x (le_trans (le_max_left _ _) hx) y (le_trans (le_max_left _ _) hy)
  have h₁ := hM x (le_trans (le_max_right _ _) hx)
  have h₂ := hM y (le_trans (le_max_right _ _) hy)
  rw [Real.dist_eq] at ht ⊢
  rw [abs_le] at h₁ h₂
  rw [abs_lt] at ht ⊢
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,ht.1,ht.2]

end OMA.R_Erdos145_erdos_145_R1_H2_R1
