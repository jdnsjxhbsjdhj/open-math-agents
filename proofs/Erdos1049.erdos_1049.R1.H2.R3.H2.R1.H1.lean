import OMAReductions.R_Erdos1049_erdos_1049_R1_H2_R3_H2_R1

/-! Split each remaining row into a finite strip and a positive geometric tail. -/

theorem OMA.solution : OMA.R_Erdos1049_erdos_1049_R1_H2_R3_H2_R1.H1 := by
  intro q hq hq1 n
  dsimp only
  push_cast
  let r := (q : ℝ)
  have hr : 0 < r := by unfold r; exact_mod_cast hq
  have hl : r < 1 := by unfold r; exact_mod_cast hq1
  have lt (i : ℕ) : r^(i+1) < 1 := pow_lt_one₀ hr.le hl (by omega)
  have den (i : ℕ) := sub_pos.mpr (lt i)
  let F (i : ℕ) := r^(i+1)/(1-r^(i+1))
  let G (j i : ℕ) := (r^(j+1))^(n+1) * (r^(j+1))^i
  let T (i : ℕ) := (r^(i+n+1))^(n+1)/(1-r^(i+n+1))
  let B := r^((n+1)^2)/(1-r)
  have hd := sub_pos.mpr hl
  have tp (i : ℕ) : 0 < T i := div_pos (by positivity) (den _)
  have bound (i : ℕ) : T i ≤ B * r^i := by
    unfold T B
    rw [div_mul_eq_mul_div, ← pow_add, ← pow_mul]
    refine div_le_div₀ (by positivity) ?_ hd ?_
    · exact pow_le_pow_of_le_one hr.le hl.le (by nlinarith)
    · exact sub_le_sub_left (pow_le_pow_of_le_one hr.le hl.le (show 1 ≤ i+n+1 by omega) |>.trans (pow_one r).le) _
  have geo := summable_geometric_of_lt_one hr.le hl
  have ts := Summable.of_nonneg_of_le (fun i => (tp i).le) bound (geo.mul_left B)
  have gs (j : ℕ) : Summable (G j) :=
    (summable_geometric_of_lt_one (by positivity) (lt j)).mul_left _
  have strip : Summable (fun i => ∑ j ∈ Finset.range n, G j i) :=
    summable_sum (f := G) (fun j _ => gs j)
  have split (i : ℕ) : F (i+n) = (∑ j ∈ Finset.range n, G j i) + T i := by
    have eq (j : ℕ) : G j i = r^(i+n+1) * (r^(i+n+1))^j := by
      unfold G
      rw [← pow_add, ← pow_mul, ← pow_succ', ← pow_mul]
      congr 1
      ring
    simp_rw [eq]
    rw [← Finset.mul_sum, geom_sum_eq (lt (i+n)).ne, show r^(i+n+1) - 1 = -(1-r^(i+n+1)) by ring, div_neg_eq_neg_div]
    unfold F T
    rw [pow_succ (r^(i+n+1)) n]
    field_simp [(den (i+n)).ne']
    <;> ring
  have fs : Summable F := (summable_nat_add_iff n).mp (by
    simp_rw [split]
    exact strip.add ts)
  have identity : (∑' i, F i) -
      (∑ j ∈ Finset.range n, (r^(j+1)+(r^(j+1))^(n+1))/(1-r^(j+1))) =
      ∑' i, T i := by
    rw [← fs.sum_add_tsum_nat_add n]
    simp_rw [split]
    rw [strip.tsum_add ts, Summable.tsum_finsetSum (f := G) (fun j _ => gs j)]
    have eval (j : ℕ) : (∑' i, G j i) = (r^(j+1))^(n+1)/(1-r^(j+1)) := by
      unfold G
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (lt j), div_eq_mul_inv]
    simp_rw [eval, add_div]
    rw [Finset.sum_add_distrib]
    unfold F
    ring
  rw [identity]
  refine ⟨ts.tsum_pos (fun i => (tp i).le) 0 (tp 0), ?_⟩
  apply (ts.tsum_le_tsum bound (geo.mul_left B)).trans
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr.le hl]
  unfold B
  exact le_of_eq (by rw [← div_eq_mul_inv, div_div, sq (1-r)])
