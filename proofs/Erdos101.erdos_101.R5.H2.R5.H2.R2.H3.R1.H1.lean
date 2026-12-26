import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R5.H2.R5.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R5.H2.R2.H3.R1
-- H1 := kappa |V|^2 edges between X 0 and X 3 give >= delta |V|^4 ordered four-cycles with distinct
-- vertices on each side.
-- Proof: delta = kappa^4 / 2, N = ceil(4 / kappa^4). With deg(a) = #neighbours of a and
-- f(b,b') = #common neighbours, Cauchy-Schwarz twice gives
-- |E|^2 <= n sum_a deg(a)^2 = n sum_(b,b') f(b,b') and (sum f)^2 <= n^2 sum f^2 = n^2 K,
-- K = all (a,a',b,b') with four edges; so K >= kappa^4 n^4. Quadruples with a = a' or b = b'
-- number at most 2 n^3 <= kappa^4 n^4 / 2.

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R2_H3_R1.H1 := by
  intro κ hκ
  refine ⟨κ ^ 4 / 2, by positivity, ⌈4 / κ ^ 4⌉₊, ?_⟩
  intro V X E hN hX hE hEc
  set A := X 0
  set B := X 3
  set n := V.card
  have hA : A.card ≤ n := Finset.card_le_card (hX 0)
  have hB : B.card ≤ n := Finset.card_le_card (hX 3)
  let deg := fun a : ℝ² => (B.filter (fun b => (a, b) ∈ E)).card
  let f := fun p : ℝ² × ℝ² => (A.filter (fun a => (a, p.1) ∈ E ∧ (a, p.2) ∈ E)).card
  let K := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter (fun z =>
    (z.1.1, z.2.1) ∈ E ∧ (z.1.1, z.2.2) ∈ E ∧ (z.1.2, z.2.1) ∈ E ∧ (z.1.2, z.2.2) ∈ E)
  have I1 : ∑ a ∈ A, deg a = E.card := by
    have h : (A ×ˢ B).filter (fun x => x ∈ E) = E := by
      ext x
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hx => hE hx
    rw [← h, Finset.card_filter, Finset.sum_product]
    simp only [deg, Finset.card_filter]
  have I2 : ∑ p ∈ B ×ˢ B, f p = ∑ a ∈ A, deg a ^ 2 := by
    simp only [f, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.card_filter, sq]
    simp only [deg]
    rw [← Finset.card_product, Finset.filter_product (fun b => (a, b) ∈ E) (fun b => (a, b) ∈ E)]
  have I3 : K.card = ∑ p ∈ B ×ˢ B, f p ^ 2 := by
    simp only [K]
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter, sq]
    simp only [f]
    rw [← Finset.card_product]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  have CS1 : E.card ^ 2 ≤ n * ∑ p ∈ B ×ˢ B, f p := by
    rw [I2, ← I1]
    exact (sq_sum_le_card_mul_sum_sq (s := A) (f := deg)).trans
      (Nat.mul_le_mul_right _ hA)
  have CS2 : (∑ p ∈ B ×ˢ B, f p) ^ 2 ≤ n ^ 2 * K.card := by
    rw [I3]
    refine (sq_sum_le_card_mul_sum_sq (s := B ×ˢ B) (f := f)).trans
      (Nat.mul_le_mul_right _ ?_)
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul hB hB
  have hE4 : E.card ^ 4 ≤ n ^ 4 * K.card := by
    calc
      _ = (E.card ^ 2) ^ 2 := by ring
      _ ≤ (n * ∑ p ∈ B ×ˢ B, f p) ^ 2 := Nat.pow_le_pow_left CS1 2
      _ = n ^ 2 * (∑ p ∈ B ×ˢ B, f p) ^ 2 := mul_pow _ _ _
      _ ≤ n ^ 2 * (n ^ 2 * K.card) := Nat.mul_le_mul_left _ CS2
      _ = _ := by ring
  let Tg := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter (fun z =>
    z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2 ∧
    (z.1.1, z.2.1) ∈ E ∧ (z.1.1, z.2.2) ∈ E ∧
    (z.1.2, z.2.1) ∈ E ∧ (z.1.2, z.2.2) ∈ E)
  let D1 := A.diag ×ˢ (B ×ˢ B)
  let D2 := (A ×ˢ A) ×ˢ B.diag
  have hsub : K ⊆ Tg ∪ D1 ∪ D2 := by
    intro z hz
    simp only [K, Tg, D1, D2, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_diag] at hz ⊢
    tauto
  have hd (s : Finset ℝ²) : s.diag.card ≤ s.card := by
    refine le_trans (Finset.card_le_card ?_)
      (Finset.card_image_le (s := s) (f := fun a => (a, a)))
    rintro ⟨a, b⟩ h
    simp only [Finset.mem_diag] at h
    exact Finset.mem_image.2 ⟨a, h.1, Prod.ext rfl h.2⟩
  have hD1 : D1.card ≤ n ^ 3 := by
    simp only [D1, Finset.card_product]
    calc
      _ ≤ n * (n * n) := Nat.mul_le_mul ((hd A).trans hA) (Nat.mul_le_mul hB hB)
      _ = n ^ 3 := by ring
  have hD2 : D2.card ≤ n ^ 3 := by
    simp only [D2, Finset.card_product]
    calc
      _ ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul hA hA) ((hd B).trans hB)
      _ = n ^ 3 := by ring
  have hKle : K.card ≤ Tg.card + n ^ 3 + n ^ 3 := by
    have := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Tg ∪ D1) D2
    have h3 := Finset.card_union_le Tg D1
    omega
  have hnR : (4 / κ ^ 4 : ℝ) ≤ n := Nat.ceil_le.1 hN
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnR
  have hE4R : (E.card : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 * K.card := by exact_mod_cast hE4
  have hK : κ ^ 4 * (n : ℝ) ^ 4 ≤ K.card := by
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) ^ 4 by positivity)
    calc
      _ = (κ * (n : ℝ) ^ 2) ^ 4 := by ring
      _ ≤ _ := (pow_le_pow_left₀ (by positivity) hEc 4).trans hE4R
  have hKR : (K.card : ℝ) ≤ Tg.card + (n : ℝ) ^ 3 + (n : ℝ) ^ 3 := by
    exact_mod_cast hKle
  have hbig := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (show 0 < κ ^ 4 by positivity)).mp hnR)
    (show 0 ≤ (n : ℝ) ^ 3 by positivity)
  show κ ^ 4 / 2 * (n : ℝ) ^ 4 ≤ (Tg.card : ℝ)
  linarith only [hK, hKR, hbig]
