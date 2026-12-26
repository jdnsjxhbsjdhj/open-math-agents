import OMAReductions.R_oeis_a258661_R1_H2_R1_H2_R1

-- For each n = 100004 + 6*i only the base of the square needs storing.
private def bases : List ℕ :=
  [19, 7, 5, 11, 3, 59, 7, 13, 3, 3, 29, 13, 13, 5, 23, 5, 23, 7, 3, 3,
   11, 13, 23, 31, 17, 5, 3, 17, 13, 3, 19, 11, 17, 3, 5, 5, 19, 13, 5, 5,
   41, 11, 7, 5, 19, 11, 3, 7, 5, 13, 5, 11, 5, 3, 7, 11, 7, 7, 3, 5,
   19, 3, 13, 5, 3, 41, 3, 7, 3, 5, 61, 19, 5, 5, 13, 11, 7, 7, 5, 3,
   5, 19, 7, 3, 5, 11, 3, 3, 3, 11, 5, 7, 3, 5, 3, 5, 11, 7, 37, 7,
   11, 37, 5, 3, 13, 5, 7, 5, 13, 3, 29, 7, 47, 3, 13, 5, 17, 13, 3, 5,
   5, 11, 17, 3, 7, 19, 13, 5, 5, 3, 31, 7, 3, 29, 3, 11, 3, 5, 3, 3,
   19, 7, 3, 3, 11, 109, 17, 23, 23, 17, 41, 13, 3, 3, 37, 59, 3, 3, 3, 17,
   31, 13, 7, 5, 17, 29, 71]

private def remainders : List ℕ :=
  (List.range 167).map fun i => 100004 + 6*i - (bases.getD i 0)^2

private theorem sieve : (List.range' 2 316).all (fun d => remainders.prod % d != 0) = true := by
  decide +kernel

private def valid (i : ℕ) : Bool :=
  let n := 100004 + 6*i
  let p := bases.getD i 0
  let q := n - p^2
  decide (p.Prime ∧ 1 < q ∧ q < 318^2 ∧ n = p^2 + q)

set_option maxRecDepth 4096 in
private theorem checked : (List.range 167).all valid = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a258661_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hm
  obtain ⟨i,hi,rfl⟩ : ∃ i : ℕ, i < 167 ∧ n = 100004 + 6*i :=
    ⟨(n-100004)/6, by omega, by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  simp only [valid, decide_eq_true_eq] at h
  obtain ⟨hp,hl,hu,he⟩ := h
  let q := 100004 + 6*i - (bases.getD i 0)^2
  refine ⟨_, q, hp, ?_, he⟩
  have hm : q ∈ remainders := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  change 1 < q at hl
  change q < 318^2 at hu
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
  have hmin := (Nat.minFac_prime hl.ne').two_le
  have hmax : q.minFac < 318 := by nlinarith
  have hd := List.all_eq_true.mp sieve q.minFac (by rw [List.mem_range'_1]; omega)
  exact (bne_iff_ne.mp hd) (Nat.mod_eq_zero_of_dvd
    ((Nat.minFac_dvd q).trans (List.dvd_prod hm)))
