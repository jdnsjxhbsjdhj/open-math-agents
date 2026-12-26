import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1_H1_R2_H2_R1

-- Choose r and s first. The two linear equations then determine p and q.
private def pairs : List (ℕ × ℕ) :=
  [(3, 7), (5, 11), (5, 7), (5, 17), (11, 23), (11, 13), (17, 23), (23, 29),
   (13, 17), (23, 41), (17, 19), (29, 47), (29, 53), (17, 167), (19, 23)]

private def test (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p ≤ 5000) &&
    (List.range 71).all fun d => decide (d < 2) || decide (p < d*d) || p % d != 0

private theorem prime_of_test {p : ℕ} (h : test p) : p.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne] at h
  by_contra hn
  have hd := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hp := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hb : p.minFac < 71 := by nlinarith [h.1.2]
  have := h.2 p.minFac hb
  rw [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)] at this
  rw [sq] at hd
  omega

private def valid (n : ℕ) (t : ℕ × ℕ) : Bool :=
  let r := t.1
  let s := t.2
  let p := n + 1 - (r + s)
  let q := 2 * (r + s) - 1
  test p && test q && test r && test s && decide (q < p ∧ 2*n+1 = 2*p+q ∧
    2 < r ∧ r < s ∧ q+1 = 2*(r+s) ∧ (r-1)*(s-1) < p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cover : (List.range 500).all (fun i =>
    let n := 4002 + 2 * i
    n % 3 == 0 || pairs.any (valid n)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro n hlo hhi heven h3 _ _
  rw [Nat.even_iff] at heven
  let i := (n - 4002) / 2
  have hn : 4002 + 2 * i = n := by unfold i; omega
  have h := List.all_eq_true.mp cover i (List.mem_range.mpr (by unfold i; omega))
  simp only [hn, Bool.or_eq_true, beq_iff_eq, h3, false_or, List.any_eq_true] at h
  obtain ⟨t, _, ht⟩ := h
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨hp, hq⟩, hr⟩, hs⟩, hlt, he, hrest⟩ := ht
  exact ⟨_, _, _, _, prime_of_test hp, prime_of_test hq, hlt, he,
    prime_of_test hr, prime_of_test hs, hrest⟩
