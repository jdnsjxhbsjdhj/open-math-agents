import OMAReductions.R_oeis_a283225_R1_H2_R1

-- Step oeis-a283225.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a283225.R1.H2.R1
-- Credit: @wholien
-- H1 := ∀ k : ℕ, 0 < k → k ≤ 300 → pr k ≤ (pr (k + 2) - pr k) ^ 2 → pr k ^ 2 % pr (k + 2) ≠ pr (k + 2) ^ 2 % pr k →     pr k ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 43, 47, 53, 59, 61, 73, 79, 83, 89, 109,       113, 137, 139, 199, 211, 241, 283, 293, 313, 317, 523, 1321, 1327} : Finset ℕ)

open OMA.S_oeis_a283225

-- A composite below 2000 has a prime factor below 45.
private def test (n : ℕ) : Bool :=
  if n ≤ 44 then decide n.Prime else decide (n.gcd (Nat.factorial 44) = 1)

private theorem test_eq (n : ℕ) (hn : n < 2000) : test n = decide n.Prime := by
  unfold test
  split
  · rfl
  · apply decide_eq_decide.mpr
    constructor
    · intro h
      by_contra hc
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
      have hd := Nat.minFac_prime (by omega : n ≠ 1)
      have hb : n.minFac ≤ 44 := by nlinarith
      exact hd.not_dvd_one (h ▸ Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hd.pos hb))
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun h => by
        have := (hp.dvd_factorial).mp h
        omega)

private def p (i : ℕ) : ℕ := ((List.range 2000).filter test).getD i 0

private theorem nth_filter (n i : ℕ) (hi : i < ((List.range n).filter Nat.Prime).length) :
    Nat.nth Nat.Prime i = ((List.range n).filter Nat.Prime).getD i 0 := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    rw [List.range_succ, List.filter_append] at hi ⊢
    by_cases h : i < ((List.range n).filter Nat.Prime).length
    · rw [List.getD_append _ _ _ _ h, ih h]
    rw [List.getD_append_right _ _ _ _ (not_lt.mp h)]
    by_cases hp : n.Prime
    · simp [hp] at hi ⊢
      have he : i = ((List.range n).filter Nat.Prime).length := by omega
      rw [he, Nat.sub_self, ← List.countP_eq_length_filter]
      exact Nat.nth_count hp
    · simp [hp] at hi
      exact (h hi).elim

private theorem lookup (i : ℕ) (hi : i < 302) : Nat.nth Nat.Prime i = p i := by
  have he : (List.range 2000).filter test = (List.range 2000).filter Nat.Prime :=
    List.filter_congr fun n hn => test_eq n (List.mem_range.mp hn)
  unfold p
  rw [he]
  apply nth_filter
  rw [← he]
  exact hi.trans_le (by decide +kernel)

private theorem residues : (List.range 300).all (fun i => decide
    (p i ^ 2 % p (i+2) ≠ p (i+2) ^ 2 % p i →
      p i ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 43, 47, 53, 59, 61, 73, 79, 83, 89,
        109, 113, 137, 139, 199, 211, 241, 283, 293, 313, 317, 523, 1321, 1327} : Finset ℕ))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a283225_R1_H2_R1.H1 := by
  intro k hk hle _
  unfold pr
  rw [show k+2-1 = k-1+2 by omega, lookup (k-1) (by omega), lookup (k-1+2) (by omega)]
  exact of_decide_eq_true (List.all_eq_true.mp residues (k-1) (List.mem_range.mpr (by omega)))
