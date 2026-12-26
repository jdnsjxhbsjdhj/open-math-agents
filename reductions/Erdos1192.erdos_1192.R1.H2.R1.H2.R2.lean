import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R1

open Erdos1192 Filter Finset

namespace OMA.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R2

private lemma local_mono (A B : Set ℕ) (r n : ℕ)
    (h : ∀ a ∈ A, a ≤ n → a ∈ B) : f_r A r n ≤ f_r B r n := by
  have bound (v : Fin r → ℕ) (hv : ∑ i, v i = n) (i : Fin r) : v i ≤ n :=
    (single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hv
  unfold f_r
  apply Set.ncard_le_ncard
  · intro v hv
    exact ⟨fun i => h _ (hv.1 i) (bound v hv.2 i), hv.2⟩
  · exact (Set.finite_Iic (fun _ : Fin r => n)).subset (fun v hv => bound v hv.2)

/-- Finite union estimate. By Fourier orthogonality the (2r)-th root of
energy is an L^(2r) norm. Majorize the union indicator by the sum of
indicators before applying Minkowski and summing a geometric series. -/
def H1 : Prop := ∀ r : ℕ, 3 ≤ r → ∀ C : ℕ, ∃ K : ℕ,
  ∀ (j : ℕ) (B : ℕ → Finset ℕ),
    (∀ k ≤ j, (∀ x : ℕ, ∑ n ∈ range (x + 1), (f_r (B k : Set ℕ) r n)^2 ≤ C * 2^k)) →
    (∀ x : ℕ, ∑ n ∈ range (x + 1), (f_r {a | ∃ k ≤ j, a ∈ B k} r n)^2 ≤ K * 2^j)

/-- A single finite covering problem at each scale. The offset d allows
room for r summands above the lower cutoff. No compatibility or mixed
energy estimates between different scales are required. -/
def H2 : Prop := ∀ r : ℕ, 3 ≤ r → ∃ d C : ℕ, ∀ k : ℕ, ∃ B : Finset ℕ,
  (∀ a ∈ B, 2^k ≤ a) ∧ (∀ x : ℕ, ∑ n ∈ range (x + 1), (f_r (B : Set ℕ) r n)^2 ≤ C * 2^k) ∧
  ∀ n : ℕ, 2^(k+d) ≤ n → n < 2^(k+d+1) → f_r (B : Set ℕ) r n > 0

theorem main : H1 → H2 → OMA.R_Erdos1192_erdos_1192_R1_H2_R1.H2 := by
  intro hu hb r hr
  obtain ⟨d, C, blocks⟩ := hb r hr
  choose B hB using blocks
  obtain ⟨K, hK⟩ := hu r hr C
  let A : Set ℕ := {a | ∃ k, a ∈ B k}
  refine ⟨A, ?_, K, 0, ?_⟩
  · filter_upwards [eventually_ge_atTop (2^d : ℕ)] with n hn
    have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hn)
    have hd := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0).2 hn
    let k := Nat.log 2 n - d
    have hk : k + d = Nat.log 2 n := Nat.sub_add_cancel hd
    apply lt_of_lt_of_le _ (local_mono (B k : Set ℕ) A r n (fun _ ha _ => ⟨k, ha⟩))
    apply (hB k).2.2
    · rw [hk]
      exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0).1 le_rfl
    · rw [hk]
      exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hn0).1 (Nat.lt_succ_self _)
  · intro j _
    refine le_trans (sum_le_sum ?_) (hK j B (fun k _ => (hB k).2.1) (2^j))
    intro n hn
    apply Nat.pow_le_pow_left
    apply local_mono
    rintro a ⟨k, ha⟩ han
    have hp : 2^k ≤ 2^j :=
      ((hB k).1 a ha).trans (han.trans (Nat.le_of_lt_succ (mem_range.mp hn)))
    exact ⟨k, (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hp, ha⟩

end OMA.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R2
