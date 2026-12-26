import OMAStatements.S_mo_425677

section

open OMA.S_mo_425677

-- The weight `(-1)^(m-k) q^(m-k choose 2) / ((q;q)_(m-k) (q;q)_k)`.
private def qw {K : Type*} [Field K] (q : K) (m k : ℕ) : K :=
  (-1) ^ (m - k) * q ^ ((m - k).choose 2) / (qPoch q q (m - k) * qPoch q q k)

theorem OMA.solution : type_of% @OMA.S_mo_425677.main := by
  intro K _ a q α β hq haq
  have z : ∀ x, qPoch x q 0 = 1 := by simp [qPoch]
  have S : ∀ x n, qPoch x q (n + 1) = qPoch x q n * (1 - x * q ^ n) := by
    simp [qPoch, Finset.prod_range_succ]
  have D : ∀ x m k, qPoch x q (m + k) = qPoch x q m * qPoch (x * q ^ m) q k := by
    simp [qPoch, Finset.prod_range_add, pow_add, mul_assoc]
  have F : ∀ x n, qPoch x q (n + 1) = (1 - x) * qPoch (x * q) q n := by
    intro x n; rw [add_comm, D]; simp [qPoch]
  have Q : ∀ n, qPoch q q n ≠ 0 := fun n =>
    Finset.prod_ne_zero_iff.2 fun i _ => by simpa [pow_succ'] using hq i
  have A : ∀ n, qPoch (a * q) q n ≠ 0 := fun n =>
    Finset.prod_ne_zero_iff.2 fun i _ => by simpa [pow_succ', mul_assoc] using haq i
  -- The q-Pascal recurrence, summed against an arbitrary `g`.
  have P : ∀ (g : ℕ → K) (m : ℕ), (1 - q ^ (m + 1)) * ∑ k ∈ Finset.range (m + 2), qw q (m + 1) k * g k =
      ∑ k ∈ Finset.range (m + 1), qw q m k * (g (k + 1) - q ^ m * g k) := by
    intro g m
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => by rw [← sub_add_sub_cancel 1 (q ^ k)]]
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ', Finset.sum_range_succ _ (m + 1)]
    simp only [pow_zero, sub_self, zero_mul, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_range_succ_iff.1 hk)
    unfold qw
    rw [show j + k + 1 - (k + 1) = j by omega, show j + k + 1 - k = j + 1 by omega, Nat.add_sub_cancel,
      S, S, ← pow_succ', ← pow_succ']
    simp only [Nat.choose_succ_succ', Nat.choose_one_right]
    field [Q, hq]
  -- The weighted sum of `(c q^k; q)_m` over `k ≤ m + 1` vanishes.
  have V : ∀ m (c : K), ∑ k ∈ Finset.range (m + 2), qw q (m + 1) k * qPoch (c * q ^ k) q m = 0 := by
    intro m
    induction m with
    | zero =>
      intro c
      refine (mul_eq_zero.1 ?_).resolve_left (hq 0)
      rw [P]
      simp [z]
    | succ m ih =>
      intro c
      refine (mul_eq_zero.1 ?_).resolve_left (hq (m + 1))
      rw [P, ← mul_zero (1 - q ^ (m + 1)), ← ih (c * q), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [S, F, pow_succ', ← mul_assoc, mul_right_comm c (q ^ k)]; ring
  have C : ∀ n : ℕ, 1 ≤ n → (1 - a * q ^ (2 * n)) * ∑ j ∈ Finset.range (n + 1),
      qPoch (a * q) q (n + j - 1) * (-1 : K) ^ (n - j) * q ^ ((n - j).choose 2) *
        (∑ r ∈ Finset.range (j + 1), α r / (qPoch q q (j - r) * qPoch (a * q) q (j + r))) /
          qPoch q q (n - j) = α n := by
    intro n hn
    simp only [Finset.mul_sum, Finset.sum_div, Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm]
    simp only [Finset.sum_Ico_eq_sum_range, Nat.sub_zero, zero_add]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · have h : 1 - a * q ^ (2 * n) = qPoch (a * q) q (n + n) / qPoch (a * q) q (n + n - 1) := by
        rw [eq_div_iff (A _), two_mul, show n + n = n + n - 1 + 1 by omega, S, Nat.add_sub_cancel,
          pow_succ']
        ring
      simp [z, h]
      field [A]
    · intro i hi
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
      rw [show i + m + 1 + 1 - i = m + 2 by omega, ← mul_zero ((1 - a * q ^ (2 * (i + m + 1))) * α i),
        ← V m (a * q * q ^ (2 * i)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show i + m + 1 + (i + k) - 1 = i + k + i + m by omega,
        show i + m + 1 - (i + k) = m + 1 - k by omega, Nat.add_sub_cancel_left, D,
        show a * q * q ^ (2 * i) * q ^ k = a * q * q ^ (i + k + i) by ring, qw]
      field [Q, A]
  refine ⟨fun hβ => ⟨by simp [hβ, z], fun n hn => by simp_rw [hβ]; exact (C n hn).symm⟩, ?_⟩
  rintro ⟨h0, hα⟩ n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain _ | n := n
  · simp [h0, z]
  have h := (hα (n + 1) (by omega)).symm.trans (C (n + 1) (by omega)).symm
  rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1),
    Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.1 hj)]] at h
  simpa [A, z] using mul_left_cancel₀ (haq (2 * n + 1)) h

end
