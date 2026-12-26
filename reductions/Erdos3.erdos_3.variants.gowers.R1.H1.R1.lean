import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Quantitative Szemeredi reduction for Erdos3.erdos_3.variants.gowers.R1.H1

This reduction decomposes the Leng-Sah-Sawhney quantitative Szemeredi bound
for progression lengths k >= 5 (arXiv:2402.17995) into four self-contained lemmas:

- H1: Quasipolynomial structured factor approximation with long arithmetic progression pieces.
- H2: Generalized von Neumann inequality for k-term progression counts on [1, N].
- H3: Separation between an AP-free indicator and the constant-density interval model.
- H4: Abstract density-increment iteration converting a gap drop and log-log loss into
  a stretched-exponential density bound.
-/

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1

open Finset Asymptotics Filter
open scoped Classical

/-- Quasipolynomial structured factor approximation together with disjoint long
arithmetic progression pieces on which the factor is constant and matches indicator mass. -/
def H1 : Prop := ∀ k : ℕ, 5 ≤ k → ∀ θ β : ℝ, 0 < θ → 0 < β →
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (A : Finset ℕ), 3 ≤ N → 0 < A.card → A ⊆ Icc 1 N →
      let S := Icc 1 N
      let δ := (A.card : ℝ) / N
      let loss := C * (1 + Real.log ((N : ℝ) / A.card)) ^ D
      let f (x : ℕ) : ℝ := if x ∈ A then 1 else 0
      let L := 2 ^ k * N + 1
      let r := k - 1
      let ap (p : ℕ × ℕ × ℕ) := (range p.2.2).image (fun i => p.1 + i * p.2.1)
      Real.exp (Real.exp loss) < (N : ℝ) →
      ∃ (g : ℕ → ℝ) (P : Finset (ℕ × ℕ × ℕ)),
        (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x ∉ S, g x = 0) ∧
        (∀ V : Set ℝ, ∑ x ∈ S.filter (fun x => g x ∈ V), f x =
          ∑ x ∈ S.filter (fun x => g x ∈ V), g x) ∧
        (P : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint ap ∧ P.biUnion ap ⊆ S ∧
        ((S \ P.biUnion ap).card : ℝ) ≤ β * δ ^ (k + 1) * N ∧
        (∀ p ∈ P, 0 < p.2.1 ∧ (N : ℝ) ^ Real.exp (-loss) ≤ (p.2.2 : ℝ) ∧
          ∀ x ∈ ap p, ∀ y ∈ ap p, g x = g y) ∧
        (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
          (f - g) (x + ∑ i : Fin r, if ω i then t i else 0).val) / ((L : ℝ) ^ k)
          ≤ θ * δ ^ (k * 2 ^ r)

/-- Generalized von Neumann inequality for two bounded functions supported on [1, N]. -/
def H2 : Prop := ∀ k : ℕ, 5 ≤ k → ∃ C : ℝ, 0 < C ∧
  ∀ (N : ℕ) (f g : ℕ → ℝ), 3 ≤ N →
    (∀ x, (0 ≤ f x ∧ f x ≤ 1) ∧ (0 ≤ g x ∧ g x ≤ 1)) →
    (∀ x ∉ Icc 1 N, f x = 0 ∧ g x = 0) →
    let L := 2 ^ k * N + 1
    let r := k - 1
    let count (h : ℕ → ℝ) := ∑ d ∈ range (N + 1), ∑ a ∈ range (N + 1),
      ∏ i ∈ range k, h (a + i * d)
    |count f / ((N : ℝ) + 1) ^ 2 - count g / ((N : ℝ) + 1) ^ 2| ^ (2 ^ r) ≤
      C * ((∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
        (f - g) (x + ∑ i : Fin r, if ω i then t i else 0).val) / ((L : ℝ) ^ k))

/-- Diagonal progressions in a k-AP-free set are separated from the constant-density model. -/
def H3 : Prop := ∀ (N k : ℕ) (A : Finset ℕ), 2 ≤ k → 2 * k ≤ N →
  A ⊆ Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
  let count (B : Finset ℕ) :=
    ((range (N + 1) ×ˢ range (N + 1)).filter
      (fun p => ∀ i < k, p.1 + i * p.2 ∈ B)).card
  let δ := (A.card : ℝ) / N
  let total := ((N : ℝ) + 1) ^ 2
  128 * (k : ℝ) ≤ N * δ ^ (k - 1) →
    δ ^ k / (128 * (k : ℝ)) ≤
      |(count A : ℝ) / total - δ ^ k * count (Icc 1 N) / total|

/-- Abstract density-increment iteration: a fixed gap drop with polynomial level loss
yields a stretched-exponential upper bound on exp(-gap). -/
def H4 : Prop :=
  ∀ (State : Type) (gap level : State → ℝ) (η C : ℝ) (D : ℕ),
    0 < η → 0 < C → (∀ s, 0 ≤ gap s) →
    (∀ s, level s ≤ C * (1 + gap s) ^ D ∨
      ∃ t, gap t ≤ gap s - η ∧ level s ≤ level t + C * (1 + gap s) ^ D) →
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ s, Real.exp (-gap s) ≤ K * Real.exp (-(max (level s) 0) ^ c)

section

private theorem abs_prod_sub_prod_le {M : ℝ} (hM : 0 ≤ M)
    (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ M) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ M)
    (k : ℕ) :
    |(∏ i ∈ range (k + 1), f i) - ∏ i ∈ range (k + 1), g i| ≤
      M ^ k * ∑ i ∈ range (k + 1), |f i - g i| := by
  induction k with
  | zero => simp
  | succ k ih =>
    let F := ∏ i ∈ range (k + 1), f i
    let G := ∏ i ∈ range (k + 1), g i
    let U := ∑ i ∈ range (k + 1), |f i - g i|
    have hG0 : 0 ≤ G := prod_nonneg (fun i _ => (hg i).1)
    have hG : G ≤ M ^ (k + 1) := by
      calc
        G ≤ ∏ _i ∈ range (k + 1), M :=
          prod_le_prod (fun i _ => (hg i).1) (fun i _ => (hg i).2)
        _ = _ := by simp
    have hU : 0 ≤ U := sum_nonneg (fun _ _ => abs_nonneg _)
    have hid : F * f (k + 1) - G * g (k + 1) =
        (F - G) * f (k + 1) + G * (f (k + 1) - g (k + 1)) := by ring
    rw [prod_range_succ f (k + 1), prod_range_succ g (k + 1), sum_range_succ]
    change |F * f (k + 1) - G * g (k + 1)| ≤
      M ^ (k + 1) * (U + |f (k + 1) - g (k + 1)|)
    rw [hid]
    calc
      _ ≤ |(F - G) * f (k + 1)| + |G * (f (k + 1) - g (k + 1))| := abs_add_le ..
      _ = |F - G| * f (k + 1) + G * |f (k + 1) - g (k + 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hf _).1, abs_of_nonneg hG0]
      _ ≤ (M ^ k * U) * M + M ^ (k + 1) * |f (k + 1) - g (k + 1)| := by
        exact add_le_add (mul_le_mul ih (hf _).2 (hf _).1 (mul_nonneg (pow_nonneg hM _) hU))
          (mul_le_mul_of_nonneg_right hG (abs_nonneg _))
      _ = _ := by rw [pow_succ]; ring

private theorem sum_shift_le (N shift : ℕ) (u : ℕ → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hs : ∀ a ∉ Icc 1 N, u a = 0) :
    (∑ a ∈ range (N + 1), u (a + shift)) ≤ ∑ a ∈ Icc 1 N, u a := by
  let T := (range (N + 1)).image (fun a => a + shift)
  have heq : (∑ a ∈ T, u a) = ∑ a ∈ range (N + 1), u (a + shift) :=
    sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)
  rw [← heq]
  calc
    _ = ∑ a ∈ T ∩ Icc 1 N, u a := by
      symm
      apply sum_subset inter_subset_left
      intro a ha hna
      exact hs a (fun h => hna (mem_inter.mpr ⟨ha, h⟩))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun a _ _ => hu a)

private theorem abs_average_sub_le (N k : ℕ) {M : ℝ} (hM : 0 ≤ M) (f g : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ M) (hg : ∀ n, 0 ≤ g n ∧ g n ≤ M)
    (hs : ∀ n ∉ Icc 1 N, f n = g n) :
    let average (N k : ℕ) (f : ℕ → ℝ) : ℝ :=
      (∑ d ∈ range (N + 1), ∑ a ∈ range (N + 1),
        ∏ i ∈ range k, f (a + i * d)) / ((N : ℝ) + 1) ^ 2
    |average N (k + 1) f - average N (k + 1) g| ≤
      ((k + 1 : ℕ) : ℝ) * M ^ k * (∑ n ∈ Icc 1 N, |f n - g n|) / ((N : ℝ) + 1) := by
  intro average
  let R := range (N + 1)
  let S := range (k + 1)
  let u (n : ℕ) := |f n - g n|
  have hden : 0 < ((N : ℝ) + 1) ^ 2 := by positivity
  have hu : ∀ n, 0 ≤ u n := fun _ => abs_nonneg _
  have hus : ∀ n ∉ Icc 1 N, u n = 0 := fun n hn => by simp [u, hs n hn]
  have hpoint (a d : ℕ) :
      |(∏ i ∈ S, f (a + i * d)) - ∏ i ∈ S, g (a + i * d)| ≤
        M ^ k * ∑ i ∈ S, u (a + i * d) :=
    abs_prod_sub_prod_le hM _ _ (fun _ => hf _) (fun _ => hg _) k
  dsimp only [average]
  rw [← sub_div, abs_div, abs_of_pos hden]
  change |(∑ d ∈ R, ∑ a ∈ R, ∏ i ∈ S, f (a + i * d)) -
      (∑ d ∈ R, ∑ a ∈ R, ∏ i ∈ S, g (a + i * d))| / _ ≤ _
  simp only [← sum_sub_distrib]
  calc
    _ ≤ (∑ d ∈ R, ∑ a ∈ R,
        |(∏ i ∈ S, f (a + i * d)) - ∏ i ∈ S, g (a + i * d)|) / ((N : ℝ) + 1) ^ 2 := by
      apply div_le_div_of_nonneg_right _ hden.le
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun d _ => abs_sum_le_sum_abs _ _
    _ ≤ (∑ d ∈ R, ∑ a ∈ R, M ^ k * ∑ i ∈ S, u (a + i * d)) / ((N : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_right
        (sum_le_sum <| fun d _ => sum_le_sum fun a _ => hpoint a d) hden.le
    _ = (M ^ k * ∑ d ∈ R, ∑ i ∈ S, ∑ a ∈ R, u (a + i * d)) / ((N : ℝ) + 1) ^ 2 := by
      congr 1
      rw [mul_sum]
      refine sum_congr rfl (fun d _ => ?_)
      rw [← mul_sum]
      congr 1
      exact sum_comm
    _ ≤ (M ^ k * ∑ _d ∈ R, ∑ _i ∈ S, ∑ n ∈ Icc 1 N, u n) / ((N : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sum_le_sum <| fun d _ => sum_le_sum fun i _ => sum_shift_le N (i * d) u hu hus)
        (pow_nonneg hM _)) hden.le
    _ = _ := by
      simp only [R, S, u, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp

private theorem average_indicator (N k : ℕ) (A : Finset ℕ) :
    let average (N k : ℕ) (f : ℕ → ℝ) : ℝ :=
      (∑ d ∈ range (N + 1), ∑ a ∈ range (N + 1),
        ∏ i ∈ range k, f (a + i * d)) / ((N : ℝ) + 1) ^ 2
    average N k (fun n => if n ∈ A then 1 else 0) =
      (((range (N + 1) ×ˢ range (N + 1)).filter
        (fun p => ∀ i < k, p.1 + i * p.2 ∈ A)).card : ℝ) / ((N : ℝ) + 1) ^ 2 := by
  intro average
  dsimp only [average]
  congr 1
  rw [← sum_comm, card_filter, Nat.cast_sum, Finset.sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
  by_cases h : ∀ i < k, a + i * d ∈ A
  · simp only [if_pos h, Nat.cast_one]
    exact prod_eq_one (fun i hi => if_pos (h i (mem_range.mp hi)))
  · push Not at h
    obtain ⟨i, hik, hi⟩ := h
    have hz := Finset.prod_eq_zero (mem_range.mpr hik)
      (f := fun j : ℕ => if a + j * d ∈ A then (1 : ℝ) else 0) (if_neg hi)
    rw [hz, if_neg (fun hh => hi (hh i hik)), Nat.cast_zero]

private theorem count_gap_le_high_mass (N k : ℕ) (δ γ : ℝ) (g : ℕ → ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hγ : 0 ≤ γ) (hγpow : (1 + γ) ^ k ≤ 2)
    (hg : ∀ n, 0 ≤ g n ∧ g n ≤ 1) (hs : ∀ n ∉ Icc 1 N, g n = 0)
    (hmean : ∑ n ∈ Icc 1 N, g n = δ * N) :
    let average (N k : ℕ) (f : ℕ → ℝ) : ℝ :=
      (∑ d ∈ range (N + 1), ∑ a ∈ range (N + 1),
        ∏ i ∈ range k, f (a + i * d)) / ((N : ℝ) + 1) ^ 2
    let S := Icc 1 N
    let heavy := S.filter (fun n => (1 + γ) * δ < g n)
    |average N (k + 1) g - average N (k + 1) (fun n => if n ∈ S then δ else 0)| ≤
      7 * ((k + 1 : ℕ) : ℝ) * heavy.card / ((N : ℝ) + 1) +
        4 * ((k + 1 : ℕ) : ℝ) * γ * δ ^ (k + 1) := by
  intro average S heavy
  let M := (1 + γ) * δ
  let K : ℝ := ((k + 1 : ℕ) : ℝ)
  let B : ℝ := heavy.card
  let D : ℝ := (N : ℝ) + 1
  let v (n : ℕ) := if n ∈ S then δ else 0
  let clip (n : ℕ) := if n ∈ heavy then 0 else g n
  have hM : 0 ≤ M := mul_nonneg (by linarith) hδ
  have hvbound : δ ≤ M := by dsimp [M]; nlinarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hheavy : heavy ⊆ S := filter_subset _ _
  have hcardS : S.card = N := by simp [S]
  have hindicator : (∑ n ∈ S, if n ∈ heavy then (1 : ℝ) else 0) = B := by
    rw [← sum_filter]
    have he : S.filter (fun n => n ∈ heavy) = heavy :=
      ext fun _ => (mem_filter).trans (and_iff_right_of_imp fun h => hheavy h)
    simp [he, B]
  have hclipOut : ∀ n ∉ S, clip n = 0 := fun n hn =>
    if_neg (fun h => hn (hheavy h)) |>.trans (hs n hn)
  have hclip0 (n : ℕ) : 0 ≤ clip n := by
    dsimp [clip]; split_ifs; exact le_rfl; exact (hg n).1
  have hclip1 (n : ℕ) : clip n ≤ 1 := by
    dsimp [clip]; split_ifs; exact zero_le_one; exact (hg n).2
  have hclipM (n : ℕ) : clip n ≤ M := by
    by_cases hn : n ∈ S
    · dsimp only [clip]
      split_ifs with hh
      · exact hM
      · exact le_of_not_gt (fun hc => hh (mem_filter.mpr ⟨hn, hc⟩))
    · simpa only [hclipOut n hn] using hM
  have hvM (n : ℕ) : 0 ≤ v n ∧ v n ≤ M := by
    dsimp only [v]; split_ifs; exact ⟨hδ, hvbound⟩; exact ⟨le_rfl, hM⟩
  have hU : ∑ n ∈ S, |g n - clip n| ≤ B := calc
    _ ≤ ∑ n ∈ S, if n ∈ heavy then (1 : ℝ) else 0 := by
      refine sum_le_sum (fun n _ => ?_)
      by_cases hn : n ∈ heavy
      · simpa [clip, hn, abs_of_nonneg (hg n).1] using (hg n).2
      · simp [clip, hn]
    _ = _ := hindicator
  have hpospart (n : ℕ) (hn : n ∈ S) :
      max (g n - δ) 0 ≤ γ * δ + (if n ∈ heavy then 1 else 0) := by
    apply max_le
    · by_cases h : n ∈ heavy
      · simp only [if_pos h]
        nlinarith [(hg n).2, mul_nonneg hγ hδ]
      · have hMle : g n ≤ M := le_of_not_gt (fun hc => h (mem_filter.mpr ⟨hn, hc⟩))
        simp only [if_neg h, add_zero]
        dsimp [M] at hMle
        nlinarith
    · exact add_nonneg (mul_nonneg hγ hδ) (by split_ifs <;> norm_num)
  have hzero : ∑ n ∈ S, (g n - δ) = 0 := by
    have hmeanS : ∑ n ∈ S, g n = δ * N := hmean
    rw [sum_sub_distrib, hmeanS, sum_const, nsmul_eq_mul, hcardS]
    ring
  have hpoint (n : ℕ) (hn : n ∈ S) :
      |g n - v n| = 2 * max (g n - δ) 0 - (g n - δ) := by
    rw [show v n = δ by simp [v, hn]]
    by_cases h : 0 ≤ g n - δ
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_neg (lt_of_not_ge h), max_eq_right (le_of_not_ge h)]; ring
  have hV : ∑ n ∈ S, |g n - v n| ≤ 2 * (γ * δ * N + B) := by
    calc
      _ = 2 * ∑ n ∈ S, max (g n - δ) 0 := by
        rw [sum_congr rfl hpoint, sum_sub_distrib, ← mul_sum, hzero, sub_zero]
      _ ≤ 2 * ∑ n ∈ S, (γ * δ + if n ∈ heavy then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hpospart) (by norm_num)
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcardS, hindicator, mul_comm (N : ℝ)]
  have hW : ∑ n ∈ S, |clip n - v n| ≤ 3 * B + 2 * γ * δ * N := by
    calc
      _ ≤ ∑ n ∈ S, (|g n - clip n| + |g n - v n|) := by
        refine sum_le_sum (fun n _ => ?_)
        rw [abs_sub_comm (g n) (clip n)]
        exact abs_sub_le (clip n) (g n) (v n)
      _ ≤ B + 2 * (γ * δ * N + B) := by
        rw [sum_add_distrib]
        exact add_le_add hU hV
      _ = _ := by ring
  have hbound₁ : |average N (k + 1) g - average N (k + 1) clip| ≤ K * B / D := by
    have hl := abs_average_sub_le N k zero_le_one g clip hg
      (fun n => ⟨hclip0 n, hclip1 n⟩) (fun n hn => (hs n hn).trans (hclipOut n hn).symm)
    rw [one_pow, mul_one] at hl
    exact hl.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU hK) hD.le)
  have hP : M ^ k ≤ 2 * δ ^ k := by
    dsimp only [M]; rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hγpow (pow_nonneg hδ _)
  have hbound₂ : |average N (k + 1) clip - average N (k + 1) v| ≤
      K * (2 * δ ^ k) * (3 * B + 2 * γ * δ * N) / D := by
    refine (abs_average_sub_le N k hM clip v (fun n => ⟨hclip0 n, hclipM n⟩) hvM
      (fun n hn => (hclipOut n hn).trans (if_neg hn).symm)).trans ?_
    apply div_le_div_of_nonneg_right _ hD.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hP hK) hW
      (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have hpow : δ ^ k ≤ 1 := pow_le_one₀ hδ hδ'
  have hnum : (N : ℝ) / D ≤ 1 := (div_le_one hD).2 (by dsimp [D]; linarith)
  change |average N (k + 1) g - average N (k + 1) v| ≤ 7 * K * B / D + 4 * K * γ * δ ^ (k + 1)
  calc
    _ ≤ K * B / D + K * (2 * δ ^ k) * (3 * B + 2 * γ * δ * N) / D :=
      (abs_sub_le _ _ _).trans (add_le_add hbound₁ hbound₂)
    _ = K * B / D + (6 * K * B / D) * δ ^ k + (4 * K * γ * δ ^ (k + 1)) * ((N : ℝ) / D) := by
      rw [pow_succ]; ring
    _ ≤ K * B / D + (6 * K * B / D) * 1 + (4 * K * γ * δ ^ (k + 1)) * 1 :=
      add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hpow (show 0 ≤ 6 * K * B / D by positivity)))
        (mul_le_mul_of_nonneg_left hnum (show 0 ≤ 4 * K * γ * δ ^ (k + 1) by positivity))
    _ = _ := by ring

private theorem exists_dense_piece {ι : Type} [DecidableEq ι] (S H : Finset ℕ)
    (P : Finset ι) (piece : ι → Finset ℕ) (f : ℕ → ℝ) (δ γ : ℝ)
    (hδ : 0 < δ) (hγ : 0 ≤ γ) (hH : H.Nonempty) (hHS : H ⊆ S)
    (hpair : (P : Set ι).PairwiseDisjoint piece)
    (hconst : ∀ p ∈ P, ∀ x ∈ piece p, ∀ y ∈ piece p, x ∈ H ↔ y ∈ H)
    (hbound : ∀ n ∈ H, f n ≤ 1)
    (hmass : (1 + γ) * δ * H.card ≤ ∑ n ∈ H, f n)
    (hbad : ((S \ P.biUnion piece).card : ℝ) ≤ γ * δ * H.card / 2) :
    ∃ p ∈ P, (piece p).Nonempty ∧ piece p ⊆ H ∧
      (1 + γ / 2) * δ * (piece p).card ≤ ∑ n ∈ piece p, f n := by
  let Q := P.filter (fun p => (piece p).Nonempty ∧ piece p ⊆ H)
  let U := Q.biUnion piece
  let μ := (1 + γ / 2) * δ
  have hμ : 0 < μ := mul_pos (by linarith) hδ
  have hUH : U ⊆ H := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hp).2.2 hx
  have hRem : H \ U ⊆ S \ P.biUnion piece := by
    intro n hn
    obtain ⟨hnH, hnU⟩ := mem_sdiff.mp hn
    refine mem_sdiff.mpr ⟨hHS hnH, ?_⟩
    intro hnP
    obtain ⟨p, hp, hnp⟩ := mem_biUnion.mp hnP
    have hpH : piece p ⊆ H := fun m hm => (hconst p hp n hnp m hm).mp hnH
    exact hnU (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, ⟨n, hnp⟩, hpH⟩, hnp⟩)
  have hRemMass : ∑ n ∈ H \ U, f n ≤ γ * δ * H.card / 2 := by
    calc
      _ ≤ ∑ _n ∈ H \ U, (1 : ℝ) := sum_le_sum fun n hn => hbound n (mem_sdiff.mp hn).1
      _ = ((H \ U).card : ℝ) := by simp
      _ ≤ ((S \ P.biUnion piece).card : ℝ) := by exact_mod_cast card_le_card hRem
      _ ≤ _ := hbad
  have hsum : (∑ n ∈ H \ U, f n) + (∑ n ∈ U, f n) = ∑ n ∈ H, f n :=
    sum_sdiff hUH
  have hsumU : μ * H.card ≤ ∑ n ∈ U, f n := by
    dsimp only [μ]
    linarith only [hmass, hRemMass, hsum]
  have hHcard : (0 : ℝ) < H.card := by exact_mod_cast card_pos.mpr hH
  have hUne : U.Nonempty := by
    by_contra hNo
    have he := not_nonempty_iff_eq_empty.mp hNo
    rw [he, sum_empty] at hsumU
    exact (mul_pos hμ hHcard).not_ge hsumU
  have hQne : Q.Nonempty := by
    obtain ⟨n, hn⟩ := hUne
    obtain ⟨p, hp, -⟩ := mem_biUnion.mp hn
    exact ⟨p, hp⟩
  have hpairQ : (Q : Set ι).PairwiseDisjoint piece := fun p hp q hq hpq =>
    hpair (mem_filter.mp hp).1 (mem_filter.mp hq).1 hpq
  have hmassU : μ * U.card ≤ ∑ n ∈ U, f n :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hUH) hμ.le).trans hsumU
  by_contra! hNo
  have hlt : (∑ p ∈ Q, ∑ n ∈ piece p, f n) < ∑ p ∈ Q, μ * ((piece p).card : ℝ) := by
    apply sum_lt_sum_of_nonempty hQne
    intro p hp
    obtain ⟨hP, hne, hsub⟩ := mem_filter.mp hp
    exact hNo p hP hne hsub
  rw [← sum_biUnion hpairQ, ← mul_sum, ← Nat.cast_sum, ← card_biUnion hpairQ] at hlt
  exact hlt.not_ge hmassU

private theorem no_positive_progression {A : Finset ℕ} {k a d : ℕ}
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) (hk : 2 ≤ k) (hd : 0 < d)
    (hmem : ∀ i < k, a + i * d ∈ A) : False := by
  let T := (range k).image (fun i : ℕ => a + i * d)
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := fun i j he =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  have hcard : T.card = k := by simp only [T, card_image_of_injective _ hinj, card_range]
  have hsubset : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hmem i (mem_range.mp hi)
  have hp : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hcard]
    · ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact ⟨i, by exact_mod_cast (mem_range.mp hi), by simp⟩
      · rintro ⟨i, hi, rfl⟩
        exact mem_image.mpr ⟨i, mem_range.mpr (by exact_mod_cast hi), by simp⟩
  have h : k ≤ 1 := by exact_mod_cast hfree (T : Set ℕ) hsubset hp
  omega

private theorem free_affine_restriction {A : Finset ℕ} {k a d M : ℕ}
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) (hd : 0 < d) :
    (((Icc 1 M).filter (fun i => a + (i - 1) * d ∈ A) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro T hT hprogression
  by_contra! hlength
  have hk : 2 ≤ k := by exact_mod_cast hlength
  obtain ⟨first, diff, hcard, hset⟩ := hprogression
  have hdiff : 0 < diff := by
    by_contra! hzero
    have hz : diff = 0 := by omega
    have hsingle : T = {first} := by
      rw [hset, hz]
      ext x
      simp only [nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, -, rfl⟩; rfl
      · rintro rfl; exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    rw [hsingle] at hcard
    have hone : (k : ℕ∞) = 1 := by simpa using hcard.symm
    exact hlength.not_ge hone.le
  have hfirst : 1 ≤ first := by
    have ht : first ∈ T := by
      rw [hset]; exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
    exact (mem_Icc.mp (mem_filter.mp (hT ht)).1).1
  apply no_positive_progression hfree hk (Nat.mul_pos hdiff hd) (a := a + (first - 1) * d)
  intro i hi
  have ht : first + i * diff ∈ T := by
    rw [hset]; exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hm := (mem_filter.mp (hT ht)).2
  have hshift : first + i * diff - 1 = (first - 1) + i * diff := by omega
  rw [hshift] at hm
  convert hm using 1
  ring

private theorem gap_drop_of_density_gain {N A M B gain : ℝ}
    (hN : 0 < N) (hA : 0 < A) (hM : 0 < M) (hB : 0 < B)
    (hgain : 0 < gain) (increase : gain * (A / N) ≤ B / M) :
    Real.log (M / B) ≤ Real.log (N / A) - Real.log gain := by
  have h := one_div_le_one_div_of_le (mul_pos hgain (div_pos hA hN)) increase
  have hl : 1 / (B / M) = M / B := one_div_div _ _
  have hr : 1 / (gain * (A / N)) = (N / A) / gain := by field_simp
  rw [hl, hr] at h
  have hb := Real.log_le_log (div_pos hM hB) h
  rwa [Real.log_div (div_ne_zero hN.ne' hA.ne') hgain.ne'] at hb

private theorem log_log_loss_of_progression_length {N M loss : ℝ}
    (hN : 1 < N) (hsize : N ^ Real.exp (-loss) ≤ M) :
    Real.log (Real.log N) ≤ Real.log (Real.log M) + loss := by
  have hn : 0 < N := zero_lt_one.trans hN
  have hfirst := Real.log_le_log (Real.rpow_pos_of_pos hn _) hsize
  rw [Real.log_rpow hn] at hfirst
  have hsecond := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.log_pos hN)) hfirst
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.log_pos hN).ne', Real.log_exp] at hsecond
  linarith

private theorem progression_length_ge_three {N M loss : ℝ}
    (hN : 1 < N)
    (large : Real.log (Real.log N) > Real.log (Real.log 3) + loss)
    (hsize : N ^ Real.exp (-loss) ≤ M) : 3 < M := by
  have hn : 0 < N := zero_lt_one.trans hN
  have hlogThree : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlarge : -loss + Real.log (Real.log N) > Real.log (Real.log 3) := by linarith
  rw [← Real.log_exp (-loss), ← Real.log_mul (Real.exp_pos _).ne' (Real.log_pos hN).ne'] at hlarge
  have hprod : Real.log 3 < Real.exp (-loss) * Real.log N :=
    (Real.log_lt_log_iff hlogThree (mul_pos (Real.exp_pos _) (Real.log_pos hN))).mp hlarge
  rw [← Real.log_rpow hn] at hprod
  exact ((Real.log_lt_log_iff (by norm_num) (Real.rpow_pos_of_pos hn _)).mp hprod).trans_le hsize

private theorem level_of_terminal_bound {N loss : ℝ}
    (hN : 1 < N) (hsmall : N ≤ Real.exp (Real.exp loss)) :
    Real.log (Real.log N) ≤ loss := by
  have hfirst := Real.log_le_log (zero_lt_one.trans hN) hsmall
  rw [Real.log_exp] at hfirst
  have hsecond := Real.log_le_log (Real.log_pos hN) hfirst
  rwa [Real.log_exp] at hsecond

private theorem count_threshold_from_log {N density : ℝ} {k : ℕ}
    (hN : 0 < N) (hdensity : 0 < density) (hk : 0 < k)
    (large : Real.log (128 * (k : ℝ)) + ((k - 1 : ℕ) : ℝ) * Real.log density⁻¹ ≤ Real.log N) :
    128 * (k : ℝ) ≤ N * density ^ (k - 1) := by
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  apply (Real.log_le_log_iff (by positivity) (mul_pos hN (pow_pos hdensity _))).mp
  rw [Real.log_mul hN.ne' (pow_ne_zero _ hdensity.ne'), Real.log_pow]
  rw [Real.log_inv] at large
  linarith only [large]

private theorem enlarge_loss_polynomial {C slope offset gap : ℝ} (D : ℕ)
    (hC : 0 ≤ C) (hslope : 0 ≤ slope) (hoffset : 0 ≤ offset) (hgap : 0 ≤ gap) :
    C * (1 + gap) ^ D + slope * gap + offset ≤
      (C + slope + offset) * (1 + gap) ^ (D + 1) := by
  have hbase : 1 ≤ 1 + gap := by linarith
  have hone : 1 ≤ (1 + gap) ^ (D + 1) := one_le_pow₀ hbase
  have hpow : (1 + gap) ^ D ≤ (1 + gap) ^ (D + 1) :=
    pow_le_pow_right₀ hbase (Nat.le_succ _)
  have hgap' : gap ≤ (1 + gap) ^ (D + 1) := by
    calc
      gap ≤ 1 + gap := by linarith
      _ = (1 + gap) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hbase (by omega)
  calc
    _ ≤ C * (1 + gap) ^ (D + 1) + slope * (1 + gap) ^ (D + 1) +
        offset * (1 + gap) ^ (D + 1) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hpow hC)
        (mul_le_mul_of_nonneg_left hgap' hslope))
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hone hoffset)
    _ = _ := by ring

private theorem sum_indicator_card (S A : Finset ℕ) :
    (∑ n ∈ S, if n ∈ A then (1 : ℝ) else 0) =
      ((S.filter (fun n => n ∈ A)).card : ℝ) := by
  rw [← sum_filter]; simp

private theorem average_smul (N k : ℕ) (δ : ℝ) (f : ℕ → ℝ) :
    let average (N k : ℕ) (f : ℕ → ℝ) : ℝ :=
      (∑ d ∈ range (N + 1), ∑ a ∈ range (N + 1),
        ∏ i ∈ range k, f (a + i * d)) / ((N : ℝ) + 1) ^ 2
    average N k (fun n => δ * f n) = δ ^ k * average N k f := by
  intro average
  simp only [average, prod_mul_distrib, prod_const, card_range, ← mul_sum, mul_div_assoc]

private theorem gain_power_bound (k : ℕ) :
    (1 + 1 / (4096 * (((k + 1 : ℕ) : ℝ)) ^ 2)) ^ k ≤ (2 : ℝ) := by
  let κ : ℝ := ((k + 1 : ℕ) : ℝ)
  let γ : ℝ := 1 / (4096 * κ ^ 2)
  have hκ : 1 ≤ κ := by dsimp [κ]; exact_mod_cast (show 1 ≤ k + 1 by omega)
  have hκp : 0 < κ := by linarith
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hkκ : (k : ℝ) ≤ κ := by dsimp [κ]; exact_mod_cast Nat.le_succ k
  have hγk : (k : ℝ) * γ ≤ 1 / 2 := by
    have hγκ : κ * γ = 1 / (4096 * κ) := by dsimp [γ]; field_simp
    calc
      _ ≤ κ * γ := mul_le_mul_of_nonneg_right hkκ hγ.le
      _ = _ := hγκ
      _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have hsquare : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2 : ℝ)]
  change (1 + γ) ^ k ≤ _
  calc
    _ ≤ (Real.exp γ) ^ k := pow_le_pow_left₀ (by linarith)
      (by simpa only [add_comm] using Real.add_one_le_exp γ) k
    _ = Real.exp ((k : ℝ) * γ) := (Real.exp_nat_mul γ k).symm
    _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hγk
    _ ≤ _ := hhalf

private theorem sum_affine_piece (a d M : ℕ) (hd : 0 < d) (A : Finset ℕ) :
    (∑ n ∈ (range M).image (fun i => a + i * d), if n ∈ A then (1 : ℝ) else 0) =
      (((Icc 1 M).filter (fun i => a + (i - 1) * d ∈ A)).card : ℝ) := by
  have hinj : Function.Injective (fun i : ℕ => a + i * d) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  rw [sum_image hinj.injOn]
  have hshift : (Icc 1 M).image (fun i => i - 1) = range M := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      have hj' := mem_Icc.mp hj
      exact mem_range.mpr (by omega)
    · intro hi
      have hi' := mem_range.mp hi
      exact mem_image.mpr ⟨i + 1, mem_Icc.mpr (by omega), by omega⟩
  have hshiftInj : Set.InjOn (fun i : ℕ => i - 1) (Icc 1 M : Finset ℕ) := by
    intro x hx y hy h
    have hx' := mem_Icc.mp (show x ∈ Icc 1 M from hx)
    have hy' := mem_Icc.mp (show y ∈ Icc 1 M from hy)
    change x - 1 = y - 1 at h
    omega
  rw [← hshift, sum_image hshiftInj, ← sum_filter]
  simp

set_option maxHeartbeats 800000 in
private theorem trichotomy_of_H1_H2 (h1 : H1) (h2 : H2) :
    ∀ k : ℕ, 5 ≤ k →
      ∃ gain C : ℝ, 1 < gain ∧ 0 < C ∧ ∃ D : ℕ,
        ∀ (N : ℕ) (A : Finset ℕ), 3 ≤ N → 0 < A.card → A ⊆ Icc 1 N →
          let count (B : Finset ℕ) :=
            ((range (N + 1) ×ˢ range (N + 1)).filter
              (fun p => ∀ i < k, p.1 + i * p.2 ∈ B)).card
          let δ := (A.card : ℝ) / N
          let loss := C * (1 + Real.log ((N : ℝ) / A.card)) ^ D
          let total := ((N : ℝ) + 1) ^ 2
          (N : ℝ) ≤ Real.exp (Real.exp loss) ∨
            |(count A : ℝ) / total - δ ^ k * count (Icc 1 N) / total| ≤ δ ^ k / (256 * k) ∨
            ∃ a d M : ℕ, 0 < d ∧
              (∀ i ∈ Icc 1 M, a + (i - 1) * d ∈ Icc 1 N) ∧
              (N : ℝ) ^ Real.exp (-loss) ≤ (M : ℝ) ∧
              gain * δ ≤ (((Icc 1 M).filter (fun i => a + (i - 1) * d ∈ A)).card : ℝ) / M := by
  intro j hj
  let average (N k : ℕ) (f : ℕ → ℝ) : ℝ :=
    (∑ d ∈ range (N + 1), ∑ a ∈ range (N + 1),
      ∏ i ∈ range k, f (a + i * d)) / ((N : ℝ) + 1) ^ 2
  cases j with
  | zero => omega
  | succ k =>
    let K : ℕ := k + 1
    let κ : ℝ := (K : ℝ)
    have hκ : 0 < κ := by dsimp [κ, K]; positivity
    have hK : 5 ≤ K := hj
    let σ : ℝ := 1 / (256 * κ)
    let γ : ℝ := 1 / (4096 * κ ^ 2)
    let α : ℝ := σ / (28 * κ)
    let β : ℝ := γ * α / 2
    let q : ℕ := 2 ^ k
    have hσ : 0 < σ := by dsimp [σ]; positivity
    have hγ : 0 < γ := by dsimp [γ]; positivity
    have hα : 0 < α := by dsimp [α]; positivity
    have hβ : 0 < β := by dsimp [β]; positivity
    have hγPow : (1 + γ) ^ k ≤ 2 := gain_power_bound k
    have hcoef : 4 * κ * γ = σ / 4 := by dsimp [σ, γ]; field_simp; ring
    obtain ⟨c, hc, hcount⟩ := h2 K hK
    let θ : ℝ := (σ / 2) ^ q / c
    have hθ : 0 < θ := by dsimp [θ]; positivity
    obtain ⟨C, hC, D, hstructure⟩ := h1 K hK θ β hθ hβ
    refine ⟨1 + γ / 2, C, by linarith, hC, D, ?_⟩
    intro N A hN hA hsub count δ loss total
    by_cases hsmall : (N : ℝ) ≤ Real.exp (Real.exp loss)
    · exact Or.inl hsmall
    right
    by_cases hclose : |(count A : ℝ) / total - δ ^ K * count (Icc 1 N) / total| ≤ δ ^ K / (256 * κ)
    · exact Or.inl hclose
    right
    let S := Icc 1 N
    let f (n : ℕ) : ℝ := if n ∈ A then 1 else 0
    let v (n : ℕ) : ℝ := if n ∈ S then δ else 0
    let ap (p : ℕ × ℕ × ℕ) := (range p.2.2).image (fun i => p.1 + i * p.2.1)
    let DN : ℝ := (N : ℝ) + 1
    have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA
    have hδ : 0 < δ := div_pos hApos hNr
    have hδone : δ ≤ 1 := by
      have hAN : A.card ≤ N := by simpa using card_le_card hsub
      exact (div_le_one hNr).2 (by exact_mod_cast hAN)
    obtain ⟨g, P, hg, hgZero, hmass, hpair, hsubset, hbad, hpiece, hMoment⟩ :=
      hstructure N A hN hA hsub (lt_of_not_ge hsmall)
    have hf (n : ℕ) : 0 ≤ f n ∧ f n ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
    have hfZero (n : ℕ) (hn : n ∉ S) : f n = 0 := if_neg (fun ha => hn (hsub ha))
    have hMean : ∑ n ∈ S, g n = δ * N := by
      have h := hmass Set.univ
      simp only [Set.mem_univ, filter_true] at h
      rw [← h, sum_indicator_card]
      have he : S.filter (fun n => n ∈ A) = A := by
        ext n
        exact mem_filter.trans (and_iff_right_of_imp fun hn => hsub hn)
      rw [he]
      exact (div_mul_cancel₀ _ hNr.ne').symm
    have hDifference : |average N K f - average N K g| ≤ σ * δ ^ K / 2 := by
      have h := hcount N f g hN (fun n => ⟨hf n, hg n⟩)
        (fun n hn => ⟨hfZero n hn, hgZero n hn⟩)
      apply le_of_pow_le_pow_left₀ (n := q) (by dsimp [q]; positivity) (by positivity)
      change |average N K f - average N K g| ^ q ≤ _ at h
      calc
        |average N K f - average N K g| ^ q ≤ c * (θ * δ ^ (K * q)) :=
          h.trans (mul_le_mul_of_nonneg_left hMoment hc.le)
        _ = (σ * δ ^ K / 2) ^ q := by
          dsimp [θ]
          rw [show σ * δ ^ K / 2 = (σ / 2) * δ ^ K by ring, mul_pow, ← pow_mul]
          field_simp
    have hDist : σ * δ ^ K < |average N K f - average N K v| := by
      have hff : average N K f = (count A : ℝ) / total := average_indicator N K A
      have hvv : average N K v = δ ^ K * count S / total := by
        have hv : v = fun n => δ * (if n ∈ S then 1 else 0) := by
          funext n; dsimp [v]; split_ifs <;> ring
        have hscale : average N K (fun n => δ * (if n ∈ S then 1 else 0)) =
            δ ^ K * average N K (fun n => if n ∈ S then 1 else 0) :=
          average_smul N K δ (fun n => if n ∈ S then 1 else 0)
        have hind : average N K (fun n => if n ∈ S then 1 else 0) =
            (count S : ℝ) / total := average_indicator N K S
        rw [hv, hscale, hind, mul_div_assoc]
      rw [hff, hvv, show σ * δ ^ K = δ ^ K / (256 * κ) by dsimp [σ]; ring]
      exact lt_of_not_ge hclose
    have hLarge : σ * δ ^ K / 2 < |average N K g - average N K v| := by
      linarith only [hDist, hDifference, abs_sub_le (average N K f) (average N K g) (average N K v)]
    let H := S.filter (fun n => (1 + γ) * δ < g n)
    have hUpper := count_gap_le_high_mass N k δ γ g hδ.le hδone hγ.le hγPow hg hgZero hMean
    change |average N K g - average N K v| ≤
      7 * κ * H.card / DN + 4 * κ * γ * δ ^ K at hUpper
    rw [hcoef] at hUpper
    have hDN : 0 < DN := by dsimp [DN]; positivity
    have hlowerRate : σ * δ ^ K / 4 ≤ 7 * κ * H.card / DN := by linarith only [hLarge, hUpper]
    have hlower : α * δ ^ K * DN ≤ (H.card : ℝ) := by
      have he : α * δ ^ K * DN = (σ * δ ^ K / 4 * DN) / (7 * κ) := by
        dsimp [α]; field_simp; ring
      rw [he, div_le_iff₀ (by positivity)]
      simpa only [mul_comm (H.card : ℝ) (7 * κ)] using (le_div_iff₀ hDN).mp hlowerRate
    have hH : H.Nonempty := by
      have hpos : (0 : ℝ) < H.card := (by positivity : 0 < α * δ ^ K * DN).trans_le hlower
      exact card_pos.mp (by exact_mod_cast hpos)
    have hbad' : ((S \ P.biUnion ap).card : ℝ) ≤ γ * δ * H.card / 2 := by
      apply hbad.trans
      calc
        β * δ ^ (K + 1) * N = (γ * δ / 2) * (α * δ ^ K * N) := by dsimp [β]; rw [pow_succ]; ring
        _ ≤ (γ * δ / 2) * (α * δ ^ K * DN) := by gcongr; dsimp [DN]; linarith
        _ ≤ _ := (mul_le_mul_of_nonneg_left hlower (by positivity)).trans_eq (by ring)
    have hHeavyMass : (1 + γ) * δ * H.card ≤ ∑ n ∈ H, f n := by
      have hEq : (∑ n ∈ H, f n) = ∑ n ∈ H, g n := hmass (Set.Ioi ((1 + γ) * δ))
      rw [hEq, mul_comm ((1 + γ) * δ), ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun n hn => (mem_filter.mp hn).2.le
    obtain ⟨p, hp, -, -, hdensity⟩ := exists_dense_piece S H P ap f δ γ hδ hγ.le hH
      (filter_subset _ _) hpair
      (fun p hp n hn m hm => by
        have hS (z : ℕ) (hz : z ∈ ap p) : z ∈ S :=
          hsubset (mem_biUnion.mpr ⟨p, hp, hz⟩)
        simp only [H, mem_filter, hS n hn, hS m hm, true_and, (hpiece p hp).2.2 n hn m hm])
      (fun n _ => (hf n).2) hHeavyMass hbad'
    obtain ⟨hd, hlength, -⟩ := hpiece p hp
    refine ⟨p.1, p.2.1, p.2.2, hd, ?_, hlength, ?_⟩
    · intro i hi
      have hi' : i - 1 < p.2.2 := by have hh := mem_Icc.mp hi; omega
      exact hsubset (mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨i - 1, mem_range.mpr hi', rfl⟩⟩)
    · have hinj : Function.Injective (fun i : ℕ => p.1 + i * p.2.1) :=
        fun _ _ h => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
      have hcard : (ap p).card = p.2.2 := by simp only [ap, card_image_of_injective _ hinj, card_range]
      have hsum := sum_affine_piece p.1 p.2.1 p.2.2 hd A
      change (∑ n ∈ ap p, f n) = _ at hsum
      rw [hcard, hsum] at hdensity
      have hM : (0 : ℝ) < p.2.2 := (Real.rpow_pos_of_pos hNr _).trans_le hlength
      exact (le_div_iff₀ hM).mpr hdensity

private theorem increment_of_H1_H2_H3 (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ k : ℕ, 5 ≤ k →
      ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∃ D : ℕ,
        ∀ (N : ℕ) (A : Finset ℕ), 3 ≤ N → 0 < A.card →
          A ⊆ Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
          let gap := Real.log ((N : ℝ) / A.card)
          let level := Real.log (Real.log (N : ℝ))
          level ≤ C * (1 + gap) ^ D ∨
            ∃ (M : ℕ) (B : Finset ℕ), 3 ≤ M ∧ 0 < B.card ∧
              B ⊆ Icc 1 M ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
              Real.log ((M : ℝ) / B.card) ≤ gap - η ∧
              level ≤ Real.log (Real.log (M : ℝ)) + C * (1 + gap) ^ D := by
  intro k hk
  obtain ⟨gain, C, hgain, hC, D, advance⟩ := trichotomy_of_H1_H2 h1 h2 k hk
  have hkpos : 0 < k := by omega
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hkpos
  let slope : ℝ := ((k - 1 : ℕ) : ℝ)
  let offset := max (Real.log (128 * (k : ℝ))) 0 + max (Real.log (Real.log 3)) 0
  have hslope : 0 ≤ slope := Nat.cast_nonneg _
  have hoffset : 0 ≤ offset := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hcountOffset : Real.log (128 * (k : ℝ)) ≤ offset :=
    (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))
  have hlengthOffset : Real.log (Real.log 3) ≤ offset :=
    (le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _))
  refine ⟨Real.log gain, C + slope + offset, Real.log_pos hgain,
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hC hslope) hoffset, D + 1,
    fun N A hN hApos hsub hfree => ?_⟩
  intro gap level
  let δ := (A.card : ℝ) / N
  let loss := C * (1 + gap) ^ D
  let budget := (C + slope + offset) * (1 + gap) ^ (D + 1)
  have hNgt : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNpos : 0 < (N : ℝ) := zero_lt_one.trans hNgt
  have hAreal : 0 < (A.card : ℝ) := by exact_mod_cast hApos
  have hcard : A.card ≤ N := by simpa using card_le_card hsub
  have hcardReal : (A.card : ℝ) ≤ N := by exact_mod_cast hcard
  have hδpos : 0 < δ := div_pos hAreal hNpos
  have hδle : δ ≤ 1 := (div_le_iff₀ hNpos).mpr (by simpa using hcardReal)
  have hinv : δ⁻¹ = (N : ℝ) / A.card := by dsimp [δ]; rw [inv_div]
  have hgap : 0 ≤ gap :=
    Real.log_nonneg ((le_div_iff₀ hAreal).mpr (by simpa using hcardReal))
  have hloss : 0 ≤ loss := mul_nonneg hC.le (pow_nonneg (by linarith) _)
  have hbudget : loss + slope * gap + offset ≤ budget :=
    enlarge_loss_polynomial D hC.le hslope hoffset hgap
  change level ≤ budget ∨ _
  by_cases small : level ≤ budget
  · exact Or.inl small
  have large : budget < level := lt_of_not_ge small
  have hlossBudget : loss ≤ budget := by nlinarith [mul_nonneg hslope hgap]
  rcases advance N A hN hApos hsub with terminal | close | ⟨a, d, M, hd, -, hsize, increase⟩
  · exact (small ((level_of_terminal_bound hNgt terminal).trans hlossBudget)).elim
  · have hLogN : level ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.log_pos hNgt)
      dsimp [level]
      linarith
    have hLogThreshold : Real.log (128 * (k : ℝ)) + slope * Real.log δ⁻¹ ≤ Real.log (N : ℝ) := by
      rw [hinv]
      change Real.log (128 * (k : ℝ)) + slope * gap ≤ _
      linarith
    have threshold := count_threshold_from_log hNpos hδpos hkpos hLogThreshold
    have hNlarge : 2 * k ≤ N := by
      have hp : δ ^ (k - 1) ≤ 1 := pow_le_one₀ hδpos.le hδle
      have h := threshold.trans (mul_le_of_le_one_right hNpos.le hp)
      exact_mod_cast (show 2 * (k : ℝ) ≤ N by linarith)
    have apart := h3 N k A (show 2 ≤ k by omega) hNlarge hsub hfree threshold
    have hstrict : δ ^ k / (256 * (k : ℝ)) < δ ^ k / (128 * (k : ℝ)) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hδpos _)
    exact (not_lt_of_ge (apart.trans close) hstrict).elim
  · let B := (Icc 1 M).filter (fun i => a + (i - 1) * d ∈ A)
    have hLargeLength : Real.log (Real.log 3) + loss < level := by
      nlinarith [mul_nonneg hslope hgap]
    have hMgt : (3 : ℝ) < (M : ℝ) :=
      progression_length_ge_three hNgt hLargeLength hsize
    have hMpos : 0 < (M : ℝ) := by linarith
    have hBreal : 0 < (B.card : ℝ) :=
      (div_pos_iff_of_pos_right hMpos).mp ((mul_pos (zero_lt_one.trans hgain) hδpos).trans_le increase)
    have hBpos : 0 < B.card := by exact_mod_cast hBreal
    refine Or.inr ⟨M, B, (show 3 ≤ M by exact_mod_cast hMgt.le), hBpos,
      filter_subset _ _, free_affine_restriction hfree hd, ?_, ?_⟩
    · exact gap_drop_of_density_gain hNpos hAreal hMpos hBreal (zero_lt_one.trans hgain) increase
    · exact (log_log_loss_of_progression_length hNgt hsize).trans
        (add_le_add_right hlossBudget _)

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos3_erdos_3_variants_gowers_R1.H1 := by
  intro h1 h2 h3 h4 k hk
  obtain ⟨η, C, hη, hC, D, advance⟩ := increment_of_H1_H2_H3 h1 h2 h3 k hk
  let State := {p : ℕ × Finset ℕ // 3 ≤ p.1 ∧ 0 < p.2.card ∧
    p.2 ⊆ Icc 1 p.1 ∧ (p.2 : Set ℕ).IsAPOfLengthFree k}
  let gap (s : State) : ℝ := Real.log ((s.1.1 : ℝ) / s.1.2.card)
  let level (s : State) : ℝ := Real.log (Real.log (s.1.1 : ℝ))
  have gap_nonnegative (s : State) : 0 ≤ gap s := by
    have hcard : s.1.2.card ≤ s.1.1 := by
      simpa using card_le_card s.2.2.2.1
    have hpos : (0 : ℝ) < (s.1.2.card : ℝ) := by exact_mod_cast s.2.2.1
    exact Real.log_nonneg ((le_div_iff₀ hpos).mpr (by
      simpa only [one_mul] using (show (s.1.2.card : ℝ) ≤ s.1.1 by exact_mod_cast hcard)))
  have step (s : State) : level s ≤ C * (1 + gap s) ^ D ∨
      ∃ t, gap t ≤ gap s - η ∧ level s ≤ level t + C * (1 + gap s) ^ D := by
    obtain ⟨⟨N, A⟩, hN, hcard, hsubset, hfree⟩ := s
    rcases advance N A hN hcard hsubset hfree with small | next
    · exact Or.inl small
    · obtain ⟨M, B, hM, hB, hsub, hBfree, hg, hl⟩ := next
      exact Or.inr ⟨⟨(M, B), hM, hB, hsub, hBfree⟩, hg, hl⟩
  obtain ⟨c, K, hc, hK, bound⟩ :=
    h4 State gap level η C D hη hC gap_nonnegative step
  refine ⟨c, hc, isBigO_iff.mpr ⟨K, ?_⟩⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 1 ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le hNpos).mpr (Real.exp_one_lt_three.le.trans (by exact_mod_cast hN))
  have hlevel : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hlog
  have hnonneg : 0 ≤ (N : ℝ) * Real.exp (-(Real.log (Real.log N) ^ c)) := by positivity
  have hboundNonneg : 0 ≤ K * ((N : ℝ) * Real.exp (-(Real.log (Real.log N) ^ c))) :=
    mul_nonneg hK.le hnonneg
  have hmax : Erdos3.r k N ≤
      ⌊K * ((N : ℝ) * Real.exp (-(Real.log (Real.log N) ^ c)))⌋₊ := by
    apply csSup_le'
    rintro _ ⟨A, hA, hfree, rfl⟩
    rw [Nat.le_floor_iff hboundNonneg]
    by_cases hApos : 0 < A.card
    · let s : State := ⟨(N, A), hN, hApos, hA, hfree⟩
      have hAreal : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
      have hratio : Real.exp (-gap s) = (A.card : ℝ) / N := by
        change Real.exp (-Real.log ((N : ℝ) / A.card)) = _
        rw [Real.exp_neg, Real.exp_log (div_pos hNpos hAreal), inv_div]
      have h := bound s
      rw [hratio, show level s = Real.log (Real.log (N : ℝ)) from rfl,
        max_eq_left hlevel] at h
      calc
        (A.card : ℝ) ≤ (K * Real.exp (-(Real.log (Real.log N) ^ c))) * N :=
          (div_le_iff₀ hNpos).mp h
        _ = _ := by ring
    · simpa [Nat.eq_zero_of_not_pos hApos] using hboundNonneg
  have hreal : (Erdos3.r k N : ℝ) ≤ K * ((N : ℝ) * Real.exp (-(Real.log (Real.log N) ^ c))) :=
    (show (Erdos3.r k N : ℝ) ≤ (⌊K * ((N : ℝ) * Real.exp (-(Real.log (Real.log N) ^ c)))⌋₊ : ℕ)
      by exact_mod_cast hmax).trans (Nat.floor_le hboundNonneg)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (Nat.cast_nonneg (Erdos3.r k N)), abs_of_nonneg hnonneg]
  exact hreal

end OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1
