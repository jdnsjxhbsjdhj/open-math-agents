import OMAReductions.R_oeis_a265652_R1_H2_R1_H2_R1

-- Adapt the factorial primality test from the R1.H2.R1 reduction (#207012).
-- For even m we need only squares and twice squares as small anchors.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a265652_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi heven hn _
  exfalso
  apply hn
  let anchors : List ℕ := [1, 2, 4, 8, 9, 16, 18, 25, 32, 36, 49, 50, 64, 72, 81, 98, 100, 121, 128, 144]
  let good (v k : ℕ) : Bool :=
    let s := ∑ a ∈ k.divisors, a
    let q := v - s
    decide (1 ≤ k ∧ k < q ∧ q.Coprime (72 : ℕ).factorial ∧ s + q = v)
  have checked : ∀ i : Fin 500, anchors.any (good (4248 + 2 * i.val)) = true := by
    decide +kernel
  let i : Fin 500 := ⟨(m - 4248) / 2, by omega⟩
  have h := checked i
  rw [show 4248 + 2 * i.val = m by dsimp [i]; omega, List.any_eq_true] at h
  obtain ⟨k, _, hk⟩ := h
  let s := ∑ a ∈ k.divisors, a
  let q := m - s
  change decide (1 ≤ k ∧ k < q ∧ q.Coprime (72 : ℕ).factorial ∧ s + q = m) = true at hk
  obtain ⟨hk, hlt, hcop, hsum⟩ := of_decide_eq_true hk
  have hp : q.Prime := by
    refine Nat.prime_def_le_sqrt.2 ⟨by omega, ?_⟩
    intro d hd hds hdiv
    have hroot : Nat.sqrt q < 73 := Nat.sqrt_lt.2 (by omega)
    have hf : d ∣ (72 : ℕ).factorial := Nat.dvd_factorial (by omega) (by omega)
    have hg := Nat.dvd_gcd hdiv hf
    rw [hcop.gcd_eq_one] at hg
    exact (by omega : d ≠ 1) (Nat.dvd_one.mp hg)
  refine ⟨q, k, hk, hlt.le, hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hlt), ?_⟩
  have hq : (∑ a ∈ q.divisors, a) = q + 1 := by
    simp [hp.divisors, hp.ne_one.symm, add_comm]
  rw [hq]
  change q + 1 + s = m + 1
  omega
