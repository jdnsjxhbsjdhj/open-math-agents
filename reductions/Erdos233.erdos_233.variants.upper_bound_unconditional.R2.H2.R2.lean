import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2

namespace OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2_H2_R2

/-- First moment, obtainable by telescoping and an upper bound for the nth prime. -/
def H1 : Prop :=
  ∃ A M : ℕ, ∀ N ≥ M, ∑ n ∈ Finset.range N, primeGap n ≤ A * N * Nat.log 2 N

/-- Only the frequency of unusually long gaps is needed, at one threshold at a time. -/
def H2 : Prop :=
  ∃ B M : ℕ, ∀ N ≥ M, ∀ h : ℕ, (Nat.log 2 N)^3 ≤ h →
    ((Finset.range N).filter (fun n => h < primeGap n)).card * h^2 ≤
      B * N * (Nat.log 2 N)^3

/-- Doubling the truncation costs at most four times the weighted tail count. -/
lemma double_bound (N h : ℕ) :
    ∑ n ∈ Finset.range N, (min (primeGap n) (h * 2))^2 ≤
      (∑ n ∈ Finset.range N, (min (primeGap n) h)^2) +
      4 * (((Finset.range N).filter (fun n => h < primeGap n)).card * h^2) := by
  classical
  have e : 4 * (((Finset.range N).filter (fun n => h < primeGap n)).card * h^2) =
      ∑ n ∈ Finset.range N, if h < primeGap n then (h * 2)^2 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    ring
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  split
  · exact le_add_left (Nat.pow_le_pow_left (min_le_right _ _) 2)
  · rename_i hn
    rw [min_eq_left (by omega : primeGap n ≤ h), min_eq_left (by omega : primeGap n ≤ h * 2)]
    simp

theorem main : H1 → H2 → OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2.H2 := by
  rintro ⟨A, M, ha⟩ ⟨B, P, hb⟩
  refine ⟨A + 24 * B, max (max M P) (max A 2), ?_⟩
  intro N hN
  let L := Nat.log 2 N
  have hl : 1 ≤ L := Nat.log_pos (by decide) (by omega)
  have hs : ∑ n ∈ Finset.range N, primeGap n ≤ A * N * L := ha N (by omega)
  have bound (k : ℕ) :
      ∑ n ∈ Finset.range N, (min (primeGap n) (L^3 * 2^k))^2 ≤
        A * N * L^4 + k * (4 * (B * N * L^3)) := by
    induction k with
    | zero =>
      simp only [pow_zero, mul_one, zero_mul, add_zero]
      calc
        _ ≤ ∑ n ∈ Finset.range N, primeGap n * L^3 := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [sq]
          exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
        _ ≤ A * N * L * L^3 := by
          rw [← Finset.sum_mul]
          exact Nat.mul_le_mul_right _ hs
        _ = _ := by ring
    | succ k ih =>
      rw [pow_succ 2, ← mul_assoc]
      have ht := hb N (by omega) (L^3 * 2^k)
        (Nat.le_mul_of_pos_right _ (by positivity))
      exact (double_bound N _).trans ((Nat.add_le_add ih (Nat.mul_le_mul_left 4 ht)).trans
        (by dsimp [L]; ring_nf; exact le_rfl))
  let k := (L + 1) * 3
  have hn : N ≤ 2^(L+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have cap : A * N * L ≤ L^3 * 2^k := by
    calc
      _ ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul_right N (by omega)) (Nat.log_le_self 2 N)
      _ = N^3 := by ring
      _ ≤ (2^(L+1))^3 := Nat.pow_le_pow_left hn 3
      _ = 2^k := (pow_mul 2 (L+1) 3).symm
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  calc
    _ = ∑ n ∈ Finset.range N, (min (primeGap n) (L^3 * 2^k))^2 := by
      refine Finset.sum_congr rfl fun n hn' => ?_
      rw [min_eq_left ((Finset.single_le_sum (f := primeGap)
        (fun _ _ => Nat.zero_le _) hn').trans (hs.trans cap))]
    _ ≤ _ := bound k
    _ ≤ A * N * L^4 + (6 * L) * (4 * (B * N * L^3)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by unfold k; omega)) _
    _ = (A + 24 * B) * N * L^4 := by ring

end OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2_H2_R2
