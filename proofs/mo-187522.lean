import OMAStatements.S_mo_187522
import Mathlib

open OMA.S_mo_187522

private lemma sqNorm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma one_add_sqNorm_pos {k : ℕ} (v : Fin k → ℝ) : 0 < 1 + sqNorm v := by
  linarith [sqNorm_nonneg v]

private lemma sqNorm_snoc {n : ℕ} (v : Fin n → ℝ) (z : ℝ) :
    sqNorm (Fin.snoc v z) = sqNorm v + z ^ 2 := by
  unfold sqNorm
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem OMA.solution : type_of% @OMA.S_mo_187522.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n Q
    have hc : 1 + sqNorm Q ≠ 0 := ne_of_gt (one_add_sqNorm_pos Q)
    constructor
    · unfold stereoInv
      rw [sqNorm_snoc]
      have h1 : sqNorm (fun j => 2 * Q j / (1 + sqNorm Q)) =
          4 * sqNorm Q / (1 + sqNorm Q) ^ 2 := by
        unfold sqNorm
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _
        rw [div_pow]; ring
      rw [h1]
      field_simp [hc]
      ring
    · unfold stereoInv
      simp only [Fin.snoc_last]
      intro h
      have h2 := (div_eq_iff hc).mp h
      linarith
  · intro n
    have hmem : ∀ Q : Fin n → ℝ, sqNorm (stereoInv Q) = 1 ∧ stereoInv Q (Fin.last n) ≠ 1 := by
      intro Q
      have hc : 1 + sqNorm Q ≠ 0 := ne_of_gt (one_add_sqNorm_pos Q)
      refine ⟨?_, ?_⟩
      · unfold stereoInv
        rw [sqNorm_snoc]
        have h1 : sqNorm (fun j => 2 * Q j / (1 + sqNorm Q)) =
            4 * sqNorm Q / (1 + sqNorm Q) ^ 2 := by
          unfold sqNorm
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro j _; rw [div_pow]; ring
        rw [h1]; field_simp [hc]; ring
      · unfold stereoInv
        simp only [Fin.snoc_last]
        intro h
        have h2 := (div_eq_iff hc).mp h
        linarith
    refine ⟨?_, ?_⟩
    · intro q1 q2 heq
      have h1 : 1 - q1.1 (Fin.last n) ≠ 0 := sub_ne_zero.mpr q1.2.2.symm
      have h2 : 1 - q2.1 (Fin.last n) ≠ 0 := sub_ne_zero.mpr q2.2.2.symm
      have hsum1 : ∑ j : Fin n, (q1.1 j.castSucc) ^ 2 = 1 - (q1.1 (Fin.last n)) ^ 2 := by
        have hq := q1.2.1; unfold sqNorm at hq; rw [Fin.sum_univ_castSucc] at hq; linarith
      have hsum2 : ∑ j : Fin n, (q2.1 j.castSucc) ^ 2 = 1 - (q2.1 (Fin.last n)) ^ 2 := by
        have hq := q2.2.1; unfold sqNorm at hq; rw [Fin.sum_univ_castSucc] at hq; linarith
      have hn1 : sqNorm (stereoFwd q1) = (1 + q1.1 (Fin.last n)) / (1 - q1.1 (Fin.last n)) := by
        unfold sqNorm stereoFwd
        rw [show ∑ j : Fin n, (q1.1 j.castSucc / (1 - q1.1 (Fin.last n))) ^ 2 =
            (∑ j : Fin n, (q1.1 j.castSucc) ^ 2) / (1 - q1.1 (Fin.last n)) ^ 2 by
          rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; rw [div_pow]]
        rw [hsum1]; field_simp [h1]; ring
      have hn2 : sqNorm (stereoFwd q2) = (1 + q2.1 (Fin.last n)) / (1 - q2.1 (Fin.last n)) := by
        unfold sqNorm stereoFwd
        rw [show ∑ j : Fin n, (q2.1 j.castSucc / (1 - q2.1 (Fin.last n))) ^ 2 =
            (∑ j : Fin n, (q2.1 j.castSucc) ^ 2) / (1 - q2.1 (Fin.last n)) ^ 2 by
          rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; rw [div_pow]]
        rw [hsum2]; field_simp [h2]; ring
      have hns : sqNorm (stereoFwd q1) = sqNorm (stereoFwd q2) := congrArg sqNorm heq
      rw [hn1, hn2] at hns
      have hlast : q1.1 (Fin.last n) = q2.1 (Fin.last n) := by
        have hc := (div_eq_div_iff h1 h2).mp hns
        linarith
      apply Subtype.ext; funext i
      refine Fin.lastCases hlast ?_ i
      intro j
      have hj := congrFun heq j
      unfold stereoFwd at hj
      rw [hlast] at hj
      exact (div_left_inj' h2).mp hj
    · intro Q
      have hc : 1 + sqNorm Q ≠ 0 := ne_of_gt (one_add_sqNorm_pos Q)
      refine ⟨⟨stereoInv Q, hmem Q⟩, ?_⟩
      funext j
      unfold stereoFwd stereoInv
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      field_simp [hc]
      ring
  · intro n Q v
    have hc : 1 + sqNorm Q ≠ 0 := ne_of_gt (one_add_sqNorm_pos Q)
    unfold dStereo
    dsimp only
    rw [sqNorm_snoc]
    set c := 1 + sqNorm Q
    set dot := ∑ j : Fin n, Q j * v j
    have hsum1 :
        sqNorm (fun j => (2 * v j * c - 4 * Q j * dot) / c ^ 2) =
        (4 * c ^ 2 * sqNorm v - 16 * c * dot ^ 2 + 16 * sqNorm Q * dot ^ 2) / c ^ 4 := by
      unfold sqNorm
      have hterm : ∀ j : Fin n,
          ((2 * v j * c - 4 * Q j * dot) / c ^ 2) ^ 2 =
          (4 * c ^ 2 * (v j) ^ 2 - 16 * c * dot * (Q j * v j) + 16 * dot ^ 2 * (Q j) ^ 2) / c ^ 4 := by
        intro j; ring
      simp_rw [hterm]
      rw [← Finset.sum_div]
      congr 1
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change 4 * c ^ 2 * sqNorm v - 16 * c * dot * dot + 16 * dot ^ 2 * sqNorm Q = _
      unfold sqNorm; ring
    rw [hsum1]
    have hc_eq : sqNorm Q = c - 1 := by simp [c]
    rw [hc_eq]
    field_simp [hc]
    ring
  · intro n Q v p
    have hlin : ∀ j : Fin n,
        dStereo Q v = ∑ k : Fin n, v k • dStereo Q (Pi.single k 1) := by
      intro _
      funext i
      rw [Finset.sum_apply]
      have hdot : ∑ k : Fin n, Q k * v k =
          ∑ k : Fin n, v k * ∑ m : Fin n, Q m * (Pi.single (M := fun _ => ℝ) k (1 : ℝ) m) := by
        apply Finset.sum_congr rfl; intro k _
        have hsingle : ∑ m : Fin n, Q m * (Pi.single (M := fun _ => ℝ) k (1 : ℝ) m) = Q k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro m _ hm; simp [Pi.single_eq_of_ne hm]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hsingle, mul_comm]
      refine Fin.lastCases ?_ ?_ i
      · simp only [dStereo, Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
        rw [hdot, Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro k _; ring
      · intro j
        simp only [dStereo, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
        have hvj : v j = ∑ k : Fin n, v k * Pi.single (M := fun _ => ℝ) k (1 : ℝ) j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hdot]
        conv_lhs => rw [hvj]
        rw [show (2 * ∑ k : Fin n, v k * Pi.single (M := fun _ => ℝ) k (1 : ℝ) j) * (1 + sqNorm Q) =
              ∑ k : Fin n, 2 * (v k * Pi.single (M := fun _ => ℝ) k (1 : ℝ) j) * (1 + sqNorm Q) by
            rw [Finset.mul_sum, Finset.sum_mul]]
        rw [show 4 * Q j * ∑ k : Fin n, v k * ∑ m : Fin n, Q m * Pi.single (M := fun _ => ℝ) k (1 : ℝ) m =
              ∑ k : Fin n, 4 * Q j * (v k * ∑ m : Fin n, Q m * Pi.single (M := fun _ => ℝ) k (1 : ℝ) m) by
            rw [Finset.mul_sum]]
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro k _
        ring
    unfold cotangentPull
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨j0⟩ := hn
      rw [hlin j0]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro i _; ring
    · have hempty : IsEmpty (Fin n) := not_nonempty_iff.mp hn
      have hzero : dStereo Q v = 0 := by
        funext i
        refine Fin.lastCases ?_ (fun j => hempty.elim j) i
        simp [dStereo]
      rw [hzero]
      simp
  · intro n Q P hle
    set a := sqNorm Q
    set b := sqNorm P
    have ha : 0 ≤ a := sqNorm_nonneg Q
    have hb : 0 ≤ b := sqNorm_nonneg P
    have hkey : 4 * ((1 + a + b) / 3) ^ 3 - (1 + a) ^ 2 * b =
        (1 + a - 2 * b) ^ 2 * (4 * (1 + a) + b) / 27 := by ring
    have hnn : 0 ≤ (1 + a - 2 * b) ^ 2 * (4 * (1 + a) + b) / 27 := by positivity
    have hamgm : (1 + a) ^ 2 * b ≤ 4 * ((1 + a + b) / 3) ^ 3 := by linarith
    have hcube : ((1 + a + b) / 3) ^ 3 ≤ 1 := by
      have h1 : (1 + a + b) / 3 ≤ 1 := by linarith
      have h0 : 0 ≤ (1 + a + b) / 3 := by linarith
      exact pow_le_one₀ h0 h1
    linarith
  · intro n hn s hs
    let j0 : Fin n := ⟨0, by omega⟩
    let Q : Fin n → ℝ := Pi.single j0 (Real.sqrt ((2 * s - 1) / 3))
    let P : Fin n → ℝ := Pi.single j0 (Real.sqrt ((s + 1) / 3))
    have hsq : ∀ x : ℝ, 0 ≤ x → sqNorm (Pi.single j0 (Real.sqrt x)) = x := by
      intro x hx
      unfold sqNorm
      rw [Finset.sum_eq_single j0]
      · simp [Real.sq_sqrt hx]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hj0; exact absurd (Finset.mem_univ j0) hj0
    refine ⟨Q, P, ?_, ?_⟩
    · rw [hsq _ (by linarith), hsq _ (by linarith)]; ring
    · rw [hsq _ (by linarith), hsq _ (by linarith)]
      have hgt : 1 < (1 + s) / 3 := by linarith
      have hcube : 1 < ((1 + s) / 3) ^ 3 := one_lt_pow₀ hgt (by norm_num : 3 ≠ 0)
      have heq : (1 + (2 * s - 1) / 3) ^ 2 * ((s + 1) / 3) = 4 * ((1 + s) / 3) ^ 3 := by ring
      linarith
