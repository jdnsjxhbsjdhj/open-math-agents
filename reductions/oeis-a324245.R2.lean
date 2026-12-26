import OMAStatements.S_oeis_a324245

-- Reduction oeis-a324245.R2 of A324245: The modified Collatz map considered by Vaillant and Delarue.
-- Credit: @hafidh561
-- This strengthens the merged reduction R1 (#113482): its first hypothesis (the change of
-- coordinates intertwines every iterate of the two maps) is proved here, so only two steps
-- remain open, the descent outside twelve residue classes mod 64 and the Vaillant--Delarue
-- first descent inside them.

namespace OMA.R_oeis_a324245_R2

open OMA.S_oeis_a324245

/-- Positive inputs outside twelve residue classes descend within four steps. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    n % 64 ∉ ([13, 15, 19, 23, 31, 35, 45, 47, 51, 55, 61, 63] : List ℕ) →
    ∃ j : ℕ, j ≤ 4 ∧ a^[j] n < n

/-- First descent in the odd coordinates for the remaining residue classes. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 64 ∈ ([13, 15, 19, 23, 31, 35, 45, 47, 51, 55, 61, 63] : List ℕ) →
    ∃ j : ℕ,
      (fun m : ℕ => if m % 4 = 3 then (3*m+1)/2
        else if m % 8 = 1 then (3*m+1)/4 else (m-1)/4)^[j] (2*n+1) < 2*n+1

/-- One step of the change of coordinates. -/
lemma s_step (n : ℕ) :
    (fun m : ℕ => if m % 4 = 3 then (3*m+1)/2
      else if m % 8 = 1 then (3*m+1)/4 else (m-1)/4) (2*n+1) = 2 * a n + 1 := by
  beta_reduce
  unfold a
  split_ifs with h1 h2 h3 h4 <;> omega

/-- The change of coordinates intertwines every iterate of the two maps. -/
lemma s_iterate (n : ℕ) :
    ∀ k : ℕ,
      (fun m : ℕ => if m % 4 = 3 then (3*m+1)/2
        else if m % 8 = 1 then (3*m+1)/4 else (m-1)/4)^[k] (2*n+1)
      = 2 * a^[k] n + 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact s_step (a^[k] n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a324245.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · exact ⟨0, by simp [hz]⟩
    have hd : ∃ j : ℕ, a^[j] n < n := by
      by_cases hmem : n % 64 ∈ ([13, 15, 19, 23, 31, 35, 45, 47, 51, 55, 61, 63] : List ℕ)
      · obtain ⟨j, hj⟩ := h2 n hmem
        refine ⟨j, ?_⟩
        have hs := s_iterate n j
        rw [hs] at hj
        omega
      · obtain ⟨j, _, hj⟩ := h1 n (by omega) hmem
        exact ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hd
    obtain ⟨k, hk⟩ := ih _ hj
    exact ⟨k+j, by rw [Function.iterate_add_apply, hk]⟩

end OMA.R_oeis_a324245_R2
